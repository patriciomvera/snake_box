import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2579245 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3244331) (lf 548869) (lf 548869)) (node (lf 29140078370853) (lf 126458199326806) (lf 29140078370853) (lf 29140078370853)) (lf 117111747289221) (lf 140202699612375)) (node (node (lf 92918464454791) (lf 3318163) (lf 92918464454791) (lf 92918464454791)) (lf 1925307) (lf 1679437) (lf 1908905)) (node (node (lf 83418980840616371454885892) (lf 10939990040) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1387137825643986964) (lf 14698602707) (lf 2056419)) (node (node (lf 102814874558611) (lf 16644374568) (lf 102814874558611) (lf 102814874558611)) (lf 106115557187741) (lf 6241869851) (lf 2089185))) (node (node (node (lf 2483101701) (lf 3506487) (lf 2483101701) (lf 2483101701)) (node (lf 6912548903) (lf 139653412798566) (lf 6912548903) (lf 6912548903)) (lf 118210990497927) (lf 8302034753247350751392)) (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (lf 8707709976289488437388) (lf 1695823) (lf 2056427)) (node (node (lf 117110136283269) (lf 10940022812) (lf 117110136283269) (lf 117110136283269)) (lf 3422871575) (lf 8117540287063797563540) (lf 16443416757)) (node (node (lf 121508719763613) (lf 13087801408) (lf 121508719763613) (lf 121508719763613)) (lf 4362592315) (lf 68725718605909) (lf 3195139))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (lf 57727649128487) (lf 12101532530700077023300) (lf 61029808365607)) (node (node (lf 7674638256168252850312) (lf 3539315) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605737) (lf 16040845519) (lf 13503516619794991923246)) (node (node (lf 5838659591) (lf 12080021539) (lf 5838659591) (lf 5838659591)) (lf 136901614182553) (lf 9076798002144061571270) (lf 8523833435)) (node (node (lf 4362346521) (lf 14362894422) (lf 4362346521) (lf 4362346521)) (lf 139650863194286) (lf 121510733455517) (lf 3383707))) (node (node (node (lf 13355901063) (lf 3342673) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034123428) (lf 8560262138234951729288) (lf 57731273269289)) (node (node (lf 46730922074131) (lf 3539327) (lf 46730922074131) (lf 46730922074131)) (lf 12953460881) (lf 14027432137) (lf 1007715)) (node (node (lf 1261025489527685128) (lf 2031779) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1548349) (lf 123709622493385) (lf 16980353213)) (node (node (lf 123705863938201) (lf 123158724870216) (lf 123705863938201) (lf 123705863938201)) (lf 811075) (lf 69825498701915) (lf 3522845)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 138552827412566) (lf 99517413531813) (lf 99517413531813)) (lf 1630279) (lf 53332690051153)) (node (node (lf 110512261111943) (lf 3490145) (lf 110512261111943) (lf 110512261111943)) (lf 3288702989) (lf 6241755205) (lf 16712016073)) (node (node (lf 99516339626131) (lf 10201096216) (lf 99516339626131) (lf 99516339626131)) (lf 101716973740181) (lf 1744981) (lf 1859763)) (node (node (lf 18143888236565) (lf 12080144436) (lf 18143888236565) (lf 18143888236565)) (lf 106115557138605) (lf 16846135515) (lf 16980582625))) (node (node (node (lf 4630683653) (lf 3178813) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 16913358972) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 127007486173319) (lf 15235326117)) (node (node (lf 112710479093893) (lf 3178861) (lf 112710479093893) (lf 112710479093893)) (lf 3288719375) (lf 6375989319) (lf 1639370194860736556)) (node (node (lf 1677910035) (lf 10469531676) (lf 1677910035) (lf 1677910035)) (lf 170427658059798) (lf 9003002018649834291348) (lf 17114783975)) (node (node (lf 8117414155484147122316) (lf 123158187999296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8523358271) (lf 53332555767837) (lf 3260675))) (node (node (node (lf 4764803079) (lf 3408201) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331929636) (lf 12101532530700077006856) (lf 13208337187768711561254)) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (lf 11215908654132681342992) (lf 53331750412361) (lf 16040911023)) (node (node (lf 118207768879239) (lf 1335363) (lf 118207768879239) (lf 118207768879239)) (lf 4228358203) (lf 9076798002144061472918) (lf 16980598971)) (node (node (lf 6510092321) (lf 15436636262) (lf 6510092321) (lf 6510092321)) (lf 1441187619047702560) (lf 123709890928797) (lf 3277077))) (node (node (node (lf 22541666164743) (lf 3490133) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034107016) (lf 647235) (lf 1908967)) (node (node (lf 15944596496389) (lf 92368640737296) (lf 15944596496389) (lf 15944596496389)) (lf 3959857203) (lf 123709085524113) (lf 811059)) (node (node (lf 101715094462601) (lf 17046986878) (lf 101715094462601) (lf 101715094462601)) (lf 68723570860085) (lf 119311307448473) (lf 1720444884832075838)) (node (node (lf 123705863905425) (lf 16644636744) (lf 123705863905425) (lf 123705863905425)) (lf 1859779) (lf 6510338135) (lf 3178789)))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 1335431) (lf 1335431)) (node (lf 11342749829) (lf 15772418144) (lf 11342749829) (lf 11342749829)) (lf 47833655336967) (lf 12986944728738600452128)) (node (node (lf 110511187370117) (lf 3309923) (lf 110511187370117) (lf 110511187370117)) (lf 7315234829) (lf 14027432133) (lf 1925227)) (node (node (lf 99516339658901) (lf 117657945423896) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 1531270608053633044) (lf 2040053)) (node (node (lf 51129505521685) (lf 117659824472116) (lf 51129505521685) (lf 51129505521685)) (lf 103915996946589) (lf 14967070875) (lf 16980385985))) (node (node (node (lf 11074084997) (lf 3375425) (lf 11074084997) (lf 11074084997)) (node (lf 127005338427527) (lf 17047683198) (lf 127005338427527) (lf 127005338427527)) (lf 8486466157489704943750) (lf 1099008067021586628)) (node (node (lf 113811198713999) (lf 3211631) (lf 113811198713999) (lf 113811198713999)) (lf 11879702695) (lf 7449731087) (lf 16980484301)) (node (node (lf 204823) (lf 123155772080156) (lf 204823) (lf 204823)) (lf 106115288703129) (lf 1540282755446358038) (lf 16712114361)) (node (node (lf 10551960982613844508694) (lf 16644571200) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 516155) (lf 68725718556749) (lf 3350935))) (node (node (node (lf 79187223900077411688054791) (lf 3162443) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 97318121824421) (lf 119311039013063) (lf 131407143297191)) (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (lf 11879702673) (lf 53331750363153) (lf 16040960177)) (node (node (lf 117657878806662) (lf 14362001443) (lf 117657878806662) (lf 117657878806662)) (lf 94905178124558541550665754) (lf 136903762043093) (lf 9372081034554964132026)) (node (node (lf 35736342732817) (lf 2031683) (lf 35736342732817) (lf 35736342732817)) (lf 12953559225) (lf 139103053717661) (lf 3424537))) (node (node (node (lf 40133852209157) (lf 3424599) (lf 40133852209157) (lf 40133852209157)) (lf 10994736881380318609442) (lf 1794253) (lf 16712016103)) (node (node (lf 46730922074117) (lf 116557896908816) (lf 46730922074117) (lf 46730922074117)) (lf 12550840499) (lf 5839167571) (lf 2056437)) (node (node (lf 119309428007049) (lf 13087604776) (lf 119309428007049) (lf 119309428007049)) (lf 35738221912093) (lf 136904298930329) (lf 9408965512754617893054)) (node (node (lf 319523) (lf 123159530176596) (lf 319523) (lf 319523)) (lf 11953832472922519257092) (lf 69825364451415) (lf 3375401)))) (node (node (node (node (lf 873787397950718084) (lf 3359031) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 15435915366) (lf 1368103) (lf 1368103)) (lf 118211393167559) (lf 1585320401323032608)) (node (node (lf 110512261177481) (lf 3424615) (lf 110512261177481) (lf 110512261177481)) (lf 11611185293) (lf 15906480325) (lf 1007723)) (node (node (lf 117110136316053) (lf 15771828248) (lf 117110136316053) (lf 117110136316053)) (lf 9002839869819446395028) (lf 121510330785989) (lf 16980549845)) (node (node (lf 85837127663781805736230924) (lf 16644472884) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9298023808194401697964) (lf 1810525) (lf 1843393))) (node (node (node (lf 11074183301) (lf 3506497) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 44535120453641) (lf 1099008066618687652)) (node (node (lf 6493974569610265067656) (lf 3482023) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8781505959783715618958) (lf 14027448463) (lf 1957999)) (node (node (lf 5838675991) (lf 16644276252) (lf 5838675991) (lf 5838675991)) (lf 136901614280857) (lf 122610110881991) (lf 2056315)) (node (node (lf 2214830105) (lf 13423370312) (lf 2214830105) (lf 2214830105)) (lf 8523341871) (lf 105181121517887267174711324) (lf 3482023))) (node (node (node (lf 13355786375) (lf 3293515) (lf 13355786375) (lf 13355786375)) (lf 101716705222821) (lf 119310502109321) (lf 9076843046387410583718)) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460909) (lf 14027448521) (lf 1941681)) (node (node (lf 10330320810210796666888) (lf 15436374118) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819325107) (lf 123709622509721) (lf 1711436586065559612)) (node (node (lf 53330676293657) (lf 17046683715) (lf 53330676293657) (lf 53330676293657)) (lf 1597507) (lf 9298167940976811278492) (lf 3244315))) (node (node (node (lf 40134926016521) (lf 3178845) (lf 40134926016521) (lf 40134926016521)) (lf 1925293) (lf 1925327) (lf 136904835915945)) (node (node (lf 46732801187861) (lf 138548129792016) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 5839151123) (lf 2056439)) (node (node (lf 7969822186296669536392) (lf 123156577386536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570810909) (lf 9150593986187843141784) (lf 17114833089)) (node (node (lf 1368227) (lf 16644735060) (lf 1368227) (lf 1368227)) (lf 14295834821) (lf 8523604047) (lf 3506473))))) (node (node (node (node (node (lf 548883) (lf 3260715) (lf 548883) (lf 548883)) (node (lf 29139809902597) (lf 14362173526) (lf 29139809902597) (lf 29139809902597)) (lf 13758931077) (lf 140202699579599)) (node (node (lf 110510650499207) (lf 3375457) (lf 110510650499207) (lf 110510650499207)) (lf 1053944579064430754) (lf 5436448837) (lf 16712016073)) (node (node (lf 86321931657363) (lf 92369177608216) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136010772) (lf 14430134419) (lf 2056403)) (node (node (lf 120407060603027) (lf 138549740404776) (lf 120407060603027) (lf 120407060603027)) (lf 103916399665309) (lf 6376087635) (lf 2089153))) (node (node (node (lf 4630585349) (lf 3522871) (lf 4630585349) (lf 4630585349)) (node (lf 3154436103) (lf 2031723) (lf 3154436103) (lf 3154436103)) (lf 127007083520135) (lf 1859683)) (node (node (lf 86321394720901) (lf 3228009) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 5436465223) (lf 1941613)) (node (node (lf 6641530511650192507012) (lf 92369446043676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396149972701069334) (lf 9003002018649834406036) (lf 17114800375)) (node (node (lf 6936696433977169445004) (lf 109964048269376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823350956091) (lf 68725718605853) (lf 3219847))) (node (node (node (lf 1006706695) (lf 3227975) (lf 1006706695) (lf 1006706695)) (lf 57727649128485) (lf 12101424440460528091144) (lf 61029808136231)) (node (node (lf 7674638256168252833928) (lf 3252619) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 16040714383) (lf 13503584176538449985582)) (node (node (lf 712727) (lf 12080930868) (lf 712727) (lf 712727)) (lf 864792845361676440) (lf 8191327264458147414166) (lf 8523833403)) (node (node (lf 6509830169) (lf 15033172035) (lf 6509830169) (lf 6509830169)) (lf 1581121) (lf 139103053766813) (lf 3211529))) (node (node (node (lf 13356032135) (lf 3375445) (lf 13356032135) (lf 13356032135)) (lf 8560081976655523119240) (lf 8560262142083443769480) (lf 197919140266024)) (node (node (lf 29139004465171) (lf 83572547584016) (lf 29139004465171) (lf 29139004465171)) (lf 7084346957107568115856) (lf 15101206733) (lf 1007699)) (node (node (lf 1261025489527668744) (lf 16912449571) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738222026805) (lf 136904298930389) (lf 9335178535360133824700)) (node (node (lf 106113677893777) (lf 126457259802696) (lf 106113677893777) (lf 106113677893777)) (lf 1614019) (lf 6510338139) (lf 3359007)))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 1335429) (lf 1335429)) (node (lf 11611218085) (lf 139652339056726) (lf 11611218085) (lf 11611218085)) (lf 47834058006599) (lf 53332690051105)) (node (node (lf 84122371432581) (lf 3514795) (lf 84122371432581) (lf 84122371432581)) (lf 7315267629) (lf 7315497029) (lf 16712016041)) (node (node (lf 117108525670547) (lf 13087473688) (lf 117108525670547) (lf 117108525670547)) (lf 103915996995749) (lf 51132995510293) (lf 1728691)) (node (node (lf 51129505521691) (lf 13087703092) (lf 51129505521691) (lf 51129505521691)) (lf 106115557138589) (lf 14832853147) (lf 16980582593))) (node (node (node (lf 4630814725) (lf 3277117) (lf 4630814725) (lf 4630814725)) (node (lf 96218610196615) (lf 17046683755) (lf 96218610196615) (lf 96218610196615)) (lf 127008023044231) (lf 15637979301)) (node (node (lf 918828892453707908) (lf 3244397) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 7449731143) (lf 2072813)) (node (node (lf 1677910035) (lf 13087506460) (lf 1677910035) (lf 1677910035)) (lf 170428463366166) (lf 1761367) (lf 17114783959)) (node (node (lf 8117414157133615890572) (lf 126456722931776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4362592303) (lf 68725987057741) (lf 3293443))) (node (node (node (lf 1543626759) (lf 3424585) (lf 1543626759) (lf 1543626759)) (lf 10920940888539839889416) (lf 114912455614661) (lf 13208364209366475784230)) (node (node (lf 5570207763) (lf 3375485) (lf 5570207763) (lf 5570207763)) (lf 106114751783081) (lf 53331750412305) (lf 140203773452495)) (node (node (lf 83573018345606) (lf 1597603) (lf 83573018345606) (lf 83573018345606)) (lf 4094124083) (lf 9076798001593970114710) (lf 17114816731)) (node (node (lf 18143888220177) (lf 876611) (lf 18143888220177) (lf 18143888220177)) (lf 1441187619047604256) (lf 123709890863261) (lf 3293461))) (node (node (node (lf 40133852209159) (lf 3539285) (lf 40133852209159) (lf 40133852209159)) (lf 385069) (lf 12175328519692063703106) (lf 16712016103)) (node (node (lf 29139004497941) (lf 105562780467216) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 14027399313) (lf 679987)) (node (node (lf 119307280507017) (lf 98967321215016) (lf 119307280507017) (lf 119307280507017)) (lf 35738221977645) (lf 136903762026649) (lf 1720444884831944766)) (node (node (lf 123708011454617) (lf 138551887888456) (lf 123708011454617) (lf 123708011454617)) (lf 1613893) (lf 69825498701903) (lf 3227941)))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 1597575) (lf 1597575)) (node (lf 12148121765) (lf 16644833376) (lf 12148121765) (lf 12148121765)) (lf 56630687948871) (lf 1585320401457348640)) (node (node (lf 110512261111941) (lf 3342691) (lf 110512261111941) (lf 110512261111941)) (lf 11879686309) (lf 14832771277) (lf 893035)) (node (node (lf 117108525703317) (lf 123155503644696) (lf 117108525703317) (lf 117108525703317)) (lf 6936804533563976614036) (lf 12544200348022960848916) (lf 16712114389)) (node (node (lf 33537050976269) (lf 123157382692916) (lf 33537050976269) (lf 33537050976269)) (lf 139100905971885) (lf 14698569883) (lf 2040033))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13221568645) (lf 13221568645)) (node (lf 783718705347707014) (lf 139654889193596) (lf 783718705347707014) (lf 783718705347707014)) (lf 1646665) (lf 1099008067021586596)) (node (node (lf 113261375774854) (lf 3285391) (lf 113261375774854) (lf 113261375774854)) (lf 12819226791) (lf 14027448519) (lf 16980484301)) (node (node (lf 5838675991) (lf 126454307012636) (lf 5838675991) (lf 5838675991)) (lf 136902151184565) (lf 1540278906820018198) (lf 16712016089)) (node (node (lf 10551960982613844508686) (lf 138551351017536) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 8523341883) (lf 68725718556701) (lf 3416479))) (node (node (node (lf 9597689991) (lf 3195211) (lf 9597689991) (lf 9597689991)) (lf 101716168335525) (lf 114912455614601) (lf 9076870068535266394310)) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (lf 106114751766697) (lf 12396576851988690042896) (lf 1958097)) (node (node (lf 1253401) (lf 14362632278) (lf 1253401) (lf 1253401)) (lf 12685107379) (lf 119311441764505) (lf 2072701)) (node (node (lf 53330676293661) (lf 2031811) (lf 53330676293661) (lf 53330676293661)) (lf 12953559217) (lf 139103053652125) (lf 3473689))) (node (node (node (lf 40134925950981) (lf 3473751) (lf 40134925950981) (lf 40134925950981)) (lf 1433773) (lf 1925325) (lf 15638257865)) (node (node (lf 46732801155093) (lf 117657408552976) (lf 46732801155093) (lf 46732801155093)) (lf 12148170899) (lf 6107603027) (lf 2007267)) (node (node (lf 6789122479188201341064) (lf 109962437656616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723839311917) (lf 136903761928345) (lf 17114833145)) (node (node (lf 417827) (lf 126458065109076) (lf 417827) (lf 417827)) (lf 117111747322053) (lf 8523604059) (lf 3408169)))) (node (node (node (node (lf 1089541) (lf 3408183) (lf 1089541) (lf 1089541)) (node (lf 3154452519) (lf 15772467302) (lf 3154452519) (lf 3154452519)) (lf 127007486189767) (lf 123710025179297)) (node (node (lf 110512261243017) (lf 3457383) (lf 110512261243017) (lf 110512261243017)) (lf 15906218149) (lf 13758931085) (lf 1941739)) (node (node (lf 99516339626117) (lf 16644243480) (lf 99516339626117) (lf 99516339626117)) (lf 9002857884217955877012) (lf 119311307415701) (lf 16980549813)) (node (node (lf 88521223397525) (lf 138550545711156) (lf 88521223397525) (lf 88521223397525)) (lf 9298023808194401632412) (lf 53332555817045) (lf 1144052860462039232))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (lf 26940786663461) (lf 57729796874309) (lf 1099008067021340836)) (node (node (lf 7674566190327676371080) (lf 3359091) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450033) (lf 14966972615) (lf 69826438291535)) (node (node (lf 188435) (lf 138548935098396) (lf 188435) (lf 188435)) (lf 106115288604825) (lf 135804250415303) (lf 8523849851)) (node (node (lf 4362346525) (lf 14227767363) (lf 4362346525) (lf 4362346525)) (lf 1040447) (lf 123709890978005) (lf 3514795))) (node (node (node (lf 11208351879) (lf 3342667) (lf 11208351879) (lf 11208351879)) (lf 97318121808009) (lf 8560262142083443769540) (lf 9076870068535266164902)) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (lf 11879686289) (lf 15101206735) (lf 1908913)) (node (node (lf 10330320810210796666888) (lf 1335403) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550824091) (lf 136903762043081) (lf 1711436585126035516)) (node (node (lf 53330676293649) (lf 17047249022) (lf 53330676293649) (lf 53330676293649)) (lf 565315) (lf 9298167940976408625308) (lf 3326235))) (node (node (node (lf 40134926082057) (lf 3277149) (lf 40134926082057) (lf 40134926082057)) (lf 1532079) (lf 1794243) (lf 128108608430249)) (node (node (lf 46732801122309) (lf 139647641436176) (lf 46732801122309) (lf 46732801122309)) (lf 33538661720085) (lf 14430150867) (lf 2023651)) (node (node (lf 7969822190145161576584) (lf 126455112319016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 95507501207548606221221916) (lf 9150593986187708924056) (lf 2089209)) (node (node (lf 1466531) (lf 138552693194836) (lf 1466531) (lf 1466531)) (lf 117111478853765) (lf 123710025195735) (lf 3522857))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309867) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10773096719422698307588) (lf 15772336214) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 14295801989) (lf 1144037465621479630)) (node (node (lf 92919001325703) (lf 3408225) (lf 92919001325703) (lf 92919001325703)) (lf 3288703013) (lf 6241787981) (lf 16712016041)) (node (node (lf 99516071190675) (lf 98966247473176) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447603) (lf 14698569875) (lf 2056371)) (node (node (lf 119859250946194) (lf 139649252048936) (lf 119859250946194) (lf 119859250946194)) (lf 139100906021045) (lf 14967087323) (lf 17114603713))) (node (node (node (lf 4630618117) (lf 3359035) (lf 4630618117) (lf 4630618117)) (node (lf 6912598055) (lf 2031851) (lf 6912598055) (lf 6912598055)) (lf 127008023109831) (lf 13060772241828601151522)) (node (node (lf 95118293082253) (lf 3309929) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 6376005711) (lf 68726792233005)) (node (node (lf 7822122132367603810436) (lf 98966515908636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 170428463464486) (lf 9002984002601856041108) (lf 16712130791)) (node (node (lf 8117288054694580748428) (lf 116561118134336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4362592303) (lf 53332555767885) (lf 3227907))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1543577607) (lf 1543577607)) (lf 57727649128457) (lf 12101532526851584983048) (lf 13208364209916567371846)) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 8781650092566125265038) (lf 17114718439)) (node (node (lf 5838659591) (lf 12886237248) (lf 5838659591) (lf 5838659591)) (lf 1116998273120764072) (lf 9076798002144061571222) (lf 17114833147)) (node (node (lf 4362346513) (lf 15033983072) (lf 4362346513) (lf 4362346513)) (lf 35738356260897) (lf 123709890928845) (lf 3326223))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 8560262142083443753096) (lf 1621353597059530792)) (node (node (lf 46731190509587) (lf 85771570872336) (lf 46731190509587) (lf 46731190509587)) (lf 1466419) (lf 14027432081) (lf 1007667)) (node (node (lf 101715094462613) (lf 16912769148) (lf 101715094462613) (lf 101715094462613)) (lf 35738222026781) (lf 123709622493337) (lf 2089087)) (node (node (lf 123705863938193) (lf 13422649416) (lf 123705863938193) (lf 123705863938193)) (lf 1630403) (lf 53332690001999) (lf 3490079)))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 1597573) (lf 1597573)) (node (lf 99517145063557) (lf 126458870415456) (lf 99517145063557) (lf 99517145063557)) (lf 56630151028807) (lf 53332689952801)) (node (node (lf 110510650499205) (lf 3539297) (lf 110510650499205) (lf 110510650499205)) (lf 7315234853) (lf 7315628109) (lf 15638012073)) (node (node (lf 117110136283283) (lf 109961363914776) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447589) (lf 1531274456545771588) (lf 9224480056518695862450)) (node (node (lf 51129237069845) (lf 109963242962996) (lf 51129237069845) (lf 51129237069845)) (lf 139101174472885) (lf 14967070931) (lf 2072801))) (node (node (node (lf 78582687194285503361908741) (lf 3309885) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 127005338443943) (lf 17047576702) (lf 127005338443943) (lf 127005338443943)) (lf 7896134315035445444742) (lf 16443613381)) (node (node (lf 9961593105863934074886) (lf 3309933) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228243495) (lf 7449862223) (lf 1941709)) (node (node (lf 47830433718291) (lf 116558702215196) (lf 47830433718291) (lf 47830433718291)) (lf 1396149972701069334) (lf 52232641372183) (lf 16577781975)) (node (node (lf 4228079639) (lf 12885778496) (lf 4228079639) (lf 4228079639)) (lf 69823350956079) (lf 53332555702301) (lf 3318163))) (node (node (node (lf 2617434119) (lf 3457353) (lf 2617434119) (lf 2617434119)) (lf 10920940892388331929608) (lf 119310502125765) (lf 128108608413863)) (node (node (lf 1812127763) (lf 3391869) (lf 1812127763) (lf 1812127763)) (lf 11879702697) (lf 53331750395977) (lf 9372022478413690945710)) (node (node (lf 117657945956498) (lf 13423108168) (lf 117657945956498) (lf 117657945956498)) (lf 4094124059) (lf 123709622509781) (lf 17114816699)) (node (node (lf 35736342732825) (lf 1925187) (lf 35736342732825) (lf 35736342732825)) (lf 1441187618913386528) (lf 139103053717709) (lf 3375385))) (node (node (node (lf 13745036271621) (lf 3359063) (lf 13745036271621) (lf 13745036271621)) (lf 483373) (lf 1695949) (lf 15638257865)) (node (node (lf 46731190542357) (lf 9664225296) (lf 46731190542357) (lf 46731190542357)) (lf 483379) (lf 15101206673) (lf 1666398938913718322)) (node (node (lf 101715094446217) (lf 105564391079976) (lf 101715094446217) (lf 101715094446217)) (lf 35738221977629) (lf 136904298930377) (lf 1720444884026638398)) (node (node (lf 1008911880453062800) (lf 139651399532616) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 46734412161093) (lf 6510338127) (lf 3309861)))) (node (node (node (node (lf 1335443) (lf 3506485) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 138553498501216) (lf 12148056197) (lf 12148056197)) (lf 56630687883271) (lf 12986944728738600452128)) (node (node (lf 92919001391241) (lf 3359079) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 15906513101) (lf 909419)) (node (node (lf 99516071190661) (lf 126454038577176) (lf 99516071190661) (lf 99516071190661)) (lf 9002857885867424759972) (lf 1531274456545656852) (lf 16712114357)) (node (node (lf 51131384569877) (lf 12080472116) (lf 51131384569877) (lf 51131384569877)) (lf 139100905971869) (lf 16846119067) (lf 2040001))) (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (lf 1035920284480454790) (lf 57729259987013) (lf 1062977070576468132)) (node (node (lf 1187857) (lf 3309935) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 14966989007) (lf 16980484269)) (node (node (lf 1677910023) (lf 10469859356) (lf 1677910023) (lf 1677910023)) (lf 101716973658265) (lf 1540282755446259734) (lf 16711884985)) (node (node (lf 10551960982613844475918) (lf 139650862661696) (lf 10551960982613844475918) (lf 10551960982613844475918)) (lf 8523341883) (lf 68725718491165) (lf 3449251))) (node (node (node (lf 10134560903) (lf 3244363) (lf 10134560903) (lf 10134560903)) (lf 92919941079177) (lf 119310502125705) (lf 9076870068535266394278)) (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (lf 97318390276241) (lf 12396644407632502292496) (lf 1958065)) (node (node (lf 18143619768341) (lf 15033172003) (lf 18143619768341) (lf 18143619768341)) (lf 12685107355) (lf 123709622509769) (lf 1711436586065690716)) (node (node (lf 35736342700049) (lf 16912449603) (lf 35736342700049) (lf 35736342700049)) (lf 12953559201) (lf 9298167940976811344076) (lf 3490073))) (node (node (node (lf 22541666230281) (lf 3490135) (lf 22541666230281) (lf 22541666230281)) (lf 1417379) (lf 1695939) (lf 15638257833)) (node (node (lf 29139004465157) (lf 123154966773776) (lf 29139004465157) (lf 29139004465157)) (lf 12550824083) (lf 5704933395) (lf 2007251)) (node (node (lf 7969714099905612644488) (lf 116559507521576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311901) (lf 9150593986187843240136) (lf 2089213)) (node (node (lf 811043) (lf 14227955796) (lf 811043) (lf 811043)) (lf 13758963909) (lf 69825364418639) (lf 3424553)))) (node (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 16644882534) (lf 56628003282983) (lf 56628003282983)) (lf 113812943986823) (lf 123709890961617)) (node (node (lf 6198790635083801870468) (lf 3506535) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906349229) (lf 15906611405) (lf 1958123)) (node (node (lf 117108525670533) (lf 138548666662936) (lf 117108525670533) (lf 117108525670533)) (lf 9002857885867424645268) (lf 121510330671253) (lf 2007253)) (node (node (lf 103914654638235) (lf 139650057355316) (lf 103914654638235) (lf 103914654638235)) (lf 1564735) (lf 68725987057755) (lf 3162371))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (lf 22542605918217) (lf 44535120437257) (lf 1892455)) (node (node (lf 7674638247921714299016) (lf 3391859) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622121) (lf 16040714439) (lf 69826438291503)) (node (node (lf 5838659603) (lf 139648446742556) (lf 5838659603) (lf 5838659603)) (lf 136902151184553) (lf 119311441649815) (lf 8389615707)) (node (node (lf 6509830173) (lf 14228676692) (lf 6509830173) (lf 6509830173)) (lf 8523341871) (lf 123709890977949) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3391821) (lf 13355835527) (lf 13355835527)) (lf 101716168319113) (lf 7969930299079227113608) (lf 9076870067985174806694)) (node (node (lf 15944596496403) (lf 3441023) (lf 15944596496403) (lf 15944596496403)) (lf 12953460905) (lf 14027448465) (lf 1712305)) (node (node (lf 1261025489527685140) (lf 1925283) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16845856923) (lf 119311441666201) (lf 16980598973)) (node (node (lf 88521223381137) (lf 116561655005256) (lf 88521223381137) (lf 88521223381137)) (lf 581699) (lf 1826911) (lf 3391773))) (node (node (node (lf 79791760533807327459983364) (lf 3293533) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1925295) (lf 1925339) (lf 2040041)) (node (node (lf 83417800140907063963435012) (lf 85772107743256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1387141674136125476) (lf 14698586323) (lf 2023635)) (node (node (lf 7969822190145161560200) (lf 11275165736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 95509714816837451367415836) (lf 1794139) (lf 17114800353)) (node (node (lf 1859747) (lf 139652204838996) (lf 1859747) (lf 1859747)) (lf 13490495621) (lf 123710025162959) (lf 3162411))))) (node (node (node (node (node (lf 1106053) (lf 3326251) (lf 1106053) (lf 1106053)) (node (lf 10773132750418740527108) (lf 16644751446) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 7822338331541218279556) (lf 1843297)) (node (node (lf 110511187370119) (lf 3440993) (lf 110511187370119) (lf 110511187370119)) (lf 4094042157) (lf 7315529805) (lf 15638012073)) (node (node (lf 117108257235091) (lf 105563317338136) (lf 117108257235091) (lf 117108257235091)) (lf 101716973740197) (lf 8043744303020015894674) (lf 1859795)) (node (node (lf 1286173) (lf 105565196386356) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 14832853203) (lf 2072825))) (node (node (node (lf 2483200005) (lf 3522875) (lf 2483200005) (lf 2483200005)) (node (lf 6912532487) (lf 16912449643) (lf 6912532487) (lf 6912532487)) (lf 118211393151111) (lf 1892579)) (node (node (lf 112710479126669) (lf 3342697) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 7449747535) (lf 1639378441399517228)) (node (node (lf 1237015) (lf 105563585773596) (lf 1237015) (lf 1237015)) (lf 170428463464470) (lf 9003002017000365523092) (lf 16712130775)) (node (node (lf 8117414157133615939732) (lf 117660629778496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 532543) (lf 68725987057749) (lf 3252619))) (node (node (node (lf 2617319431) (lf 3375433) (lf 2617319431) (lf 2617319431)) (lf 10920688686960707141640) (lf 12101532530700077023240) (lf 13208364209916567371814)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (lf 11215841098488869093392) (lf 1712209) (lf 16040911055)) (node (node (lf 118207768879251) (lf 548899) (lf 118207768879251) (lf 118207768879251)) (lf 1116998273120665752) (lf 9076770979996205891734) (lf 16980599003)) (node (node (lf 6509830161) (lf 15435874371) (lf 6509830161) (lf 6509830161)) (lf 1441187619047702576) (lf 139103322218709) (lf 3178773))) (node (node (node (lf 13745036271623) (lf 3424597) (lf 13745036271623) (lf 13745036271623)) (lf 8560118009301034123400) (lf 647245) (lf 1621353597059530792)) (node (node (lf 46732801122323) (lf 10939924496) (lf 46732801122323) (lf 46732801122323)) (lf 434227) (lf 15101206729) (lf 811091)) (node (node (lf 101715631349911) (lf 17046683683) (lf 101715631349911) (lf 101715631349911)) (lf 68723839311931) (lf 136903762026697) (lf 1720444884832075870)) (node (node (lf 106113677861009) (lf 15772221512) (lf 106113677861009) (lf 106113677861009)) (lf 1728707) (lf 69825498701911) (lf 3522847)))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1204359) (lf 1204359)) (node (lf 12148088997) (lf 15033262176) (lf 12148088997) (lf 12148088997)) (lf 56630687899719) (lf 1585320401457348688)) (node (node (lf 92919001325701) (lf 3195235) (lf 92919001325701) (lf 92919001325701)) (lf 7315365933) (lf 100344827939109294114897932) (lf 136904835670185)) (node (node (lf 86321931657349) (lf 116558433779736) (lf 86321931657349) (lf 86321931657349)) (lf 101716973625493) (lf 1531274456545771540) (lf 16980582645)) (node (node (lf 33537319477269) (lf 116560312827956) (lf 33537319477269) (lf 33537319477269)) (lf 106115557073053) (lf 16846151899) (lf 2072769))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 127004935774343) (lf 16913465468) (lf 127004935774343) (lf 127004935774343)) (lf 8486430125394151096454) (lf 15906414757)) (node (node (lf 96216999387271) (lf 3342701) (lf 96216999387271) (lf 96216999387271)) (lf 7449600047) (lf 6375989263) (lf 1941677)) (node (node (lf 1677910023) (lf 117658213859356) (lf 1677910023) (lf 1677910023)) (lf 106115288703145) (lf 1540282755446358086) (lf 16712130745)) (node (node (lf 10551816850932691550222) (lf 15772155968) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 8523358271) (lf 68725987057693) (lf 3326211))) (node (node (node (lf 4764917767) (lf 3490121) (lf 4764917767) (lf 4764917767)) (lf 10920940892388331913224) (lf 110514274869385) (lf 127008828350631)) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (lf 12953460911) (lf 53331750395921) (lf 1958125)) (node (node (lf 117657945956486) (lf 14228414548) (lf 117657945956486) (lf 117657945956486)) (lf 8254890043) (lf 119311441764553) (lf 16846119099)) (node (node (lf 53328528777241) (lf 1597547) (lf 53328528777241) (lf 53328528777241)) (lf 12953575585) (lf 121510330736797) (lf 3408153))) (node (node (node (lf 22541666164741) (lf 3408215) (lf 22541666164741) (lf 22541666164741)) (lf 876591) (lf 1679555) (lf 15638257833)) (node (node (lf 29138736029701) (lf 13087408144) (lf 29138736029701) (lf 29138736029701)) (lf 417811) (lf 1728595) (lf 2023669)) (node (node (lf 119307280490633) (lf 11274838056) (lf 119307280490633) (lf 119307280490633)) (lf 68723839311925) (lf 123709622395033) (lf 17114816735)) (node (node (lf 303139) (lf 117661971955796) (lf 303139) (lf 303139)) (lf 46734143692805) (lf 8523620447) (lf 3211559)))) (node (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 139653010145376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 98531217785703672605851654) (lf 1585320401457250336)) (node (node (lf 110511187435657) (lf 3408231) (lf 110511187435657) (lf 110511187435657)) (lf 12684992677) (lf 14832738501) (lf 876643)) (node (node (lf 117108257235077) (lf 10201423896) (lf 117108257235077) (lf 117108257235077)) (lf 9002857885867424759956) (lf 119311307530437) (lf 2072821)) (node (node (lf 85837127663781805736280084) (lf 15772057652) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905906333) (lf 9224371956933029675162) (lf 16711950529))) (node (node (node (lf 13221601413) (lf 3473729) (lf 13221601413) (lf 13221601413)) (lf 1035923583015338118) (lf 40136939708425) (lf 1099005867595432100)) (node (node (lf 79724190736521) (lf 3342703) (lf 79724190736521) (lf 79724190736521)) (lf 16040452263) (lf 16040730831) (lf 15906480301)) (node (node (lf 47830433718279) (lf 15771861020) (lf 47830433718279) (lf 47830433718279)) (lf 136901614280873) (lf 119311441748167) (lf 9187586568371679461560)) (node (node (lf 1318945) (lf 13422362691) (lf 1318945) (lf 1318945)) (lf 516143) (lf 105180088500219139439820828) (lf 3457285))) (node (node (node (lf 11208302727) (lf 3260747) (lf 11208302727) (lf 11208302727)) (lf 101716168335497) (lf 119311039013061) (lf 8781695141208057757862)) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (lf 11879686313) (lf 123709085573321) (lf 1941713)) (node (node (lf 13745439023113) (lf 15033720928) (lf 13745439023113) (lf 13745439023113)) (lf 16845873339) (lf 136904298930391) (lf 1711436586065690684)) (node (node (lf 53328528744465) (lf 16913031292) (lf 53328528744465) (lf 53328528744465)) (lf 7121298999747529801888) (lf 9298167940976811344028) (lf 3522841))) (node (node (node (lf 40133852274697) (lf 3539287) (lf 40133852274697) (lf 40133852274697)) (lf 1532077) (lf 1794255) (lf 136904835915977)) (node (node (lf 46731190509573) (lf 16644177936) (lf 46731190509573) (lf 46731190509573)) (lf 837768498751226002) (lf 6107619411) (lf 2007219)) (node (node (lf 7969822190145161576596) (lf 117659019165736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570810925) (lf 8265118743802991411352) (lf 17114833121)) (node (node (lf 1351843) (lf 15772319828) (lf 1351843) (lf 1351843)) (lf 112713432342661) (lf 8523604055) (lf 3457321)))) (node (node (node (node (lf 1409359877) (lf 3473719) (lf 1409359877) (lf 1409359877)) (node (lf 2751782919) (lf 138553901154406) (lf 2751782919) (lf 2751782919)) (lf 127008023060679) (lf 15101305041)) (node (node (lf 7379454313395251101828) (lf 3539303) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218125) (lf 15906480269) (lf 1925347)) (node (node (lf 117110136348821) (lf 139648178307096) (lf 117110136348821) (lf 117110136348821)) (lf 4228276263) (lf 9003002018649834406084) (lf 2007221)) (node (node (lf 88521223348365) (lf 12885450816) (lf 88521223348365) (lf 88521223348365)) (lf 4362592315) (lf 53332555816989) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663433) (lf 57729796874249) (lf 61029942616103)) (node (node (lf 7674638256168252850316) (lf 3506547) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622097) (lf 13893165199) (lf 69826438094895)) (node (node (lf 188423) (lf 11275624488) (lf 188423) (lf 188423)) (lf 136902151184537) (lf 135804653068487) (lf 8389615675)) (node (node (lf 2214797329) (lf 14362001475) (lf 2214797329) (lf 2214797329)) (lf 139650863194298) (lf 139103053766869) (lf 3358983))) (node (node (node (lf 11208417415) (lf 3178833) (lf 11208417415) (lf 11208417415)) (lf 6789194545579406164104) (lf 8560226109437932765320) (lf 1908841)) (node (node (lf 29138736029715) (lf 3506559) (lf 29138736029715) (lf 29138736029715)) (lf 11879653521) (lf 123709085556937) (lf 1071986469257216176)) (node (node (lf 1261021641035644936) (lf 2031651) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9224227824150620029082) (lf 136903762043033) (lf 16980484317)) (node (node (lf 106113677893785) (lf 117661166649416) (lf 106113677893785) (lf 106113677893785)) (lf 680003) (lf 53332690034775) (lf 3440925))) (node (node (node (lf 84122371432583) (lf 3342685) (lf 84122371432583) (lf 84122371432583)) (lf 1532067) (lf 1053962173398220994) (lf 1908937)) (node (node (lf 83418980732527781374738436) (lf 10200834072) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387141674136125460) (lf 14295916691) (lf 2023603)) (node (node (lf 10404369013426366930962) (lf 15771959336) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115557187765) (lf 6376104027) (lf 17114800321)) (node (node (lf 1351717) (lf 123159664394326) (lf 1351717) (lf 1351717)) (lf 14295867589) (lf 140202833862871) (lf 3195179))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28d60dd83a70791 0x14ba51bc40f0a5d 0x24e251cc4130bca 0xd841b687630ba2) (w 0x28f646288869477 0x1bdc18e4a3f8fa2 0x46c10683138626 0x290e39d876a9483)) (q (w 0x13c42984a458776 0x1d54371850c948f 0x292e371876a9493 0x1f343e0886d0a69) (w 0x17a4527c161149b 0x294e2f4853494a3 0x295617380f305fd 0x295e39586030a81))) (q (q (w 0x211c52cc8d910d9 0x103c33084450a6a 0x1924374832894b7 0x1ee43dd889b1042) (w 0x88429a887310ea 0x20623dcc40f0cc2 0x297e3e68a5d91b2 0x2986173815d064e)) (q (w 0x17bc5224a6381e6 0x299e46788cc94cb 0x184c3aa8a69910a 0x126c24b81a894d7) (w 0x1a4037800494db 0x18d4379863a94df 0xee410d83248c6b 0x1fa4400820504e2)))) (q (q (q (w 0x1e743d2879f0f4e 0x4e40ae463b800a 0x6ac1aa818494e3 0x29643e64185834a) (w 0xc9a53ac53114e7 0x208453bc76b0dca 0x21d43da87bb11ba 0xb144c04a7990e2)) (q (w 0x29ee03f808511ee 0x6253ec6eb0a61 0x147c291803b0216 0x14a437a852094ff) (w 0x50c17383268a43 0x2a06278850e8a53 0x62541c72b0a89 0x10ba542c105022a))) (q (q (w 0x2a1e2a185450e5a 0x232c544c8d911ad 0x13c40a185329517 0x17dc53c8530951b) (w 0x1522547c4f10286 0x10642a1c5430dfa 0xfec29245498bfa 0x3ac17f4a918242)) (q (w 0x294e0998a529527 0x2a564d8834112d9 0x26a254bc3370e6d 0x26ca54cc78b0f12) (w 0x2a6654c8a150f2e 0x26c44d185671349 0x15ac2b989dc9537 0x27a42b489f8953b))))) (q (q (q (q (w 0x159c4874a9d953a 0x2a7654e891b121a 0x2a7e2b9857113c1 0x2a7c509856f13d1) (w 0x24342b68912953f 0x1f7254fca9f1236 0x46429147dd919e 0x21b446c88629543)) (q (w 0x2a9646788329547 0x26ca553c33f1529 0x26d2554c77f0ee6 0x2aa45198aab8f16) (w 0x214e46488529553 0x2a54553833b1301 0x2a5646c88828677 0x2ab630b8aa791ae))) (q (q (w 0x22ee3e088bb0dd9 0x2abe19a83391301 0x26c2558c8c51025 0x2aa45178a310ef2) (w 0x226c45c88728ef3 0x2aa652e880e90e7 0x2214559c8cf10c9 0x2ade3558630956b)) (q (w 0x21b255cc6870c61 0x2aee2978a95952a 0x222255ec41f0cb1 0x2b0641c8abf9116) (w 0x2a944084ac38c2e 0x2b1e55f8614958b 0x2b263d988110601 0x246a565c41f0a8d)))) (q (q (q (w 0xcec4818907067a 0x2b3e4628866959b 0x18da568c6e30ecd 0x234c3ac4ad3841e) (w 0x2b5e467888495ab 0x266256cc3f30a3d 0x2abe557896b0682 0x150a550c7211541)) (q (w 0xea43b54adb8842 0x2b7e46c883095bb 0xc94570ca5d1061 0x8241414ae38796) (w 0x249408c892c95cb 0x2ba637f831695cf 0x1482169c2d30505 0x20641924aeb87e6))) (q (q (w 0x2bbe173830095db 0x2bc639187271415 0x25ae4ba811912d5 0x2bce38a870f1335) (w 0x2bd6387871913f1 0x2bde4ce811913f9 0x216257cc20f04d1 0x9c423588051102)) (q (w 0x2bf6068801895f7 0x43457fc2f3062d 0x2c0e08680189603 0x62582c68f0e6d) (w 0x1ec44034b078842 0x13ec291480784e2 0x2c2e525852e9613 0x2c3630a8aa71489)))))) (q (q (q (q (q (w 0x2b9c0888113131d 0x17042e7847e95cf 0x11842488462961f 0x2c4e46788109623) (w 0x274e4b089d30031 0x2c56434888b1029 0x281a58bc5110602 0x277a58cc55d0ae6)) (q (w 0x2c6658c89e90abe 0x235a58dcab50c31 0x2c6c28a4adf95be 0x2c7644588689637) (w 0x2c1a58fc5a71239 0x7e41324b0787ca 0x17ec56d4b2183ee 0x2c9646c88949647))) (q (q (w 0x1442593c7410ed5 0x20141384b298dd6 0x25e41a08a129657 0x161424b847e965b) (w 0x14140c18596965f 0x2cc652585308b2f 0x2cce0a481470031 0xbda59ac5af0331)) (q (w 0xcf4199823304f6 0x2b841e44b3783f2 0x2cee55888d09673 0x16bc1bc875905fe) (w 0x2c3c53f4b3d81d6 0x2c3e59d875894ff 0x1d62581c1211605 0xc418d4b3f8b5e)))) (q (q (q (w 0x1734249839b08ca 0x11fc00c83f30a42 0x2d0638584fd09fe 0x11fc17985890e19) (w 0x148c1fd83f30032 0x2d065818b410a4a 0xfcc5a1c11d0a41 0x13fc23f80190b9e)) (q (w 0x2baa5a2ca7f09fa 0x13f423f8aeb8b9e 0x2d261fc8524968f 0x2d2e08b81070031) (w 0x282a5a6c09702e9 0xf241d48b4f8ef6 0x2d4e351863296a3 0xbf43ad8b5583fe))) (q (q (w 0x2d66202852496af 0x29fc20085890bb1 0x148a200c5250a46 0x2d2c597c525165e) (w 0x163c3b787509697 0x1c323b7c27d04f6 0x9f43b78b2f0612 0x28d457083228613)) (q (w 0x29744654323874e 0xdd409383228edf 0x29fc18488fd150e 0xd0c48e890f09f6) (w 0x1512184c27d0786 0xc92191c4fb1696 0x1cec1d487590ede 0x124424a86308edf))))) (q (q (q (q (w 0x243c19c898e96b7 0x5942008b3296bb 0xea4192416589f6 0x2cce41883c88803) (w 0xf5a5afc7110e6d 0x2a1a5b0c2b30562 0x2ce41924b63965e 0x28d25b3c3a916cb)) (q (w 0x1d6c46687b31066 0x1dcc48e85af16a6 0xdb41738b67123e 0x94c47e890503a6) (w 0x24644818a7f066e 0x2b3427d821903f2 0x2da639287130e6e 0xf24552caa51199))) (q (q (w 0x2db61b7876e96d7 0x20d25b7c10f02f9 0x18da5b8c7f5118a 0x2dd60ff8b7387f2) (w 0x11fc00c84991685 0x174427e84ff0ec6 0x247447e874914fe 0x24641b0836f06da)) (q (w 0x2dde3a7870c9687 0xfcc5bcc4e108c9 0x29fc08f8b4696f7 0x8cc139827b1682) (w 0x16bc58782fc9683 0x1cec48f4b4786f2 0x2dd41a18b470efe 0x241417387130472)))) (q (q (q (w 0x240c12b8b7a96eb 0x2d9a5bac56716ea 0x247c1b68b7b83a6 0x24743c58773120e) (w 0x241410c82e716ea 0x2df63b8891e96eb 0xcdc5a04b7f8bce 0x159c39b81f90666)) (q (w 0x2dd439b4b418e26 0xbfa5bac7130ace 0x204c2978b818dd6 0x23443e087b510da) (w 0x36c2f387591196 0x148c48f83790b5e 0x1d1c2c4874b123a 0x2d225c1c4fd0e72))) (q (q (w 0x2e1627e87130ace 0x74c2c28b6716f9 0x241c1ac8b430a3e 0x6459b82f707f6) (w 0x1c341728b8501a2 0x2dd423f84fd1706 0x2d1447e8b41120a 0x106c2b389110e6e)) (q (w 0x1c9420483e5083e 0x1934031821903f2 0x1c4c48c864f0ca2 0x241c5bd891e86b3) (w 0x2bf25a1c78b0ee6 0x176428f85230076 0x181c38682e51686 0x61c389821903f2))))))) (q (q (q (q (q (q (w 0x14bc1ce8b7e95fb 0x2dd640c886d064a 0x1f0440788cb16ad 0x2d0c48e85af16ea) (w 0xf9457e84ef05ce 0x1c4c03182190812 0x241c3c5891c95fb 0x14ba5abc36d06f2)) (q (w 0x204c17f86eb0bd2 0x23443e087b510da 0x148c3ac80db1196 0x1e1c48e85d90b5e) (w 0x12ec57e87030e72 0xf94295842d08ee 0x61c03186070812 0x6257ec71316ae))) (q (q (w 0x148c2a2803b019e 0x13ec2c4858f0a3e 0x34c0688b6296eb 0x1c3459bc343166e) (w 0x2da423f823916ea 0x2bf4488842509f6 0x194403181f907ca 0x1cdc1ac89190c9e)) (q (w 0x241432687250e26 0x13ec3898b3695fb 0x1dfc13d8750966f 0x8cc1738b4316c7) (w 0x8e459b870d0686 0x11c42168b6909f6 0xf945ab8afd08da 0x193c031821903f2)))) (q (q (q (w 0x1c9439b83591232 0x2bf648287130c9a 0x7e41a18b630465 0x2d5e0e486129687) (w 0x1b0423588531161 0x10b427d8a7e90a7 0x2d8e03181f907ca 0x1c9439b87950685)) (q (w 0x2da611c87130c9a 0x1eec46e88751615 0xc9440e88210f6a 0x247a585c3a90bce) (w 0xb9c5858b7b8ef6 0x10944888b69159a 0x241457e88fd16c6 0xd6448c82190812))) (q (q (w 0x193439287130e6e 0x2da6462887095fb 0x2b742978b7d91ba 0x179c58586e50dd6) (w 0x1c345ba87509617 0x13ec3c3830905ca 0x247c5858911084a 0x241c119827b0ef6)) (q (w 0x1cdc57e8333066e 0x7e4392840907ca 0x193c32680630432 0xd6438985091232) (w 0xd661d783ca8613 0x23144254afd8392 0x111c5bfc8871097 0x20725c2c6171707))))) (q (q (q (q (w 0x2e2646e8b87918a 0x29925c5c76b064a 0x1e925c6c7c111ae 0x144008b8f9186) (w 0x7e411c82329723 0xe4e1c982829727 0x2e5610c84091615 0xe4a5cbc8c50fe9)) (q (w 0xebc5214393870a 0x2e6e3e088d71733 0x11ac0028b8f10a9 0x2e763518756971f) (w 0x1e544838b951221 0x1d62184c3090aa2 0x1d625cac7b3119a 0x2b9418c4b9f94d2))) (q (q (w 0x1f0440c832895cb 0x2e8e17382fc9743 0x2dea5d2c8cd0ead 0x179c29743098612) (w 0x2bb63e08aec974f 0xa0a571c3a915c5 0x1acc3194ba985e2 0x2eae1b083168d67)) (q (w 0xa0a5d6c2e70649 0x18ca1c3c387072e 0x2a9c3b54baf841e 0x7242f786171763) (w 0x1ec43d74bb3875e 0x1ec617980d88f5f 0x9a2569c3eb15a5 0xcdc10786330db2)))) (q (q (q (w 0x241c5b6891e976b 0x2db617387950ef6 0x8645da8bb7920a 0x2ee6487891d0b4e) (w 0x14343718b530ea9 0x21243d98865119a 0x2ee403282550886 0x243c48e85a70812)) (q (w 0x9545698bb684ab 0x24742d382190e22 0x2e344654255921e 0x2b4e35187551093) (w 0xb7c48f86df0e76 0x131c26888e30ef6 0x193c328864d04aa 0xc24487891d0b4e))) (q (q (w 0x2d4e0fc823284ab 0x1e1c12a8b8d80c6 0x2ede46d8a6484ab 0x1ed446e86c10ed1) (w 0x2e2c19285eb103a 0x143c1f780fc9773 0x2ee437582ef0a1a 0x1e7c3d187c71162)) (q (w 0xdd413887fd0ffe 0x1d543ac828f06ce 0x1cec2d38865119a 0x1ecc5db47a38752) (w 0xa8c5b687a38f46 0x1dec483891f04aa 0x23fc10c863d0f2a 0x243c48e85a7122e)))))) (q (q (q (q (q (w 0xf2a12ac7870612 0x2afc30748ff8392 0x29942f788df16db 0x2ee64428612976f) (w 0x21d25ddca591195 0x2efe4108bbd9116 0x20fe3cf883f07e1 0x2bfa5e0c46b10a2)) (q (w 0x290400c8aff8212 0x1d641e28a429787 0x220c46588dd0c26 0x21b443887c10f6a) (w 0x1cec2d383c58a5e 0x241c48f891d0bce 0x13c43ca877b0f0e 0x954486841f1222))) (q (q (w 0x956184890f0812 0x169c39d84f10789 0xf161d48bac8613 0x21c62d480f90a1d) (w 0x2e2a5e2c73b0eb1 0x2f1e39d85ef0776 0x186256bcad71021 0x232c3ac4a6994d2)) (q (w 0x2f2e56083c89793 0x2aec3094bcd8c26 0x2f3e375850c9577 0x219c3da88d10ea9) (w 0x13c42974bd18a1e 0x2dae5b5875897a7 0xbfc5eacac50791 0x2e7e5cf861297af)))) (q (q (q (w 0x294c5ecca950c25 0x2efc29a4bdb8386 0x2f7e3a6828297bb 0x2d9a5f0caa50ead) (w 0x2f8e17381d906de 0x2f963e0886d14a5 0x14d45f3cbbf0651 0x2fa62f3813905ce)) (q (w 0x29460e1813314a1 0x213a5d2c7b31749 0x1f5a427c7f91116 0xb9c5e347d78f7a) (w 0x2fb6076892497d7 0x23425f7c4c70c31 0x1d5428a8bf1959e 0x18cc31b86a307d6))) (q (q (w 0x1d64371850e97e7 0x1eec468886917eb 0x204e40988150f6a 0x21a63d387a50009) (w 0x7fc5fbc71117e5 0x204c17f83030dca 0x143a5fcc5a706de 0x234437587b510ce)) (q (w 0x2fee409875905fe 0xfac5fec7110c61 0x7fc31a4bff8d46 0x1a8c5fe4c018d46) (w 0x301610c8bea9807 0x1d62603c5ef0c25 0x1b941944c0986c2 0x303603a81609817))))) (q (q (q (q (w 0x20644338bcf0649 0x232c46887c10f6a 0xf42488406979f 0x2dda607c6330dbe) (w 0xdbc5fd4c118a02 0x221c3094c1381e6 0x1b7a60ac7b50bba 0x1d542638c178d46)) (q (w 0x22144688c198c32 0x219443387b30f6a 0x232c60c4c1b8b4e 0x1e8260cc5a71106) (w 0x1b0400288b11192 0x7cc09a85eb0d2a 0xc941958add0ed2 0x307e2458754983b))) (q (q (w 0x21543d9846b119a 0x17841e587a71066 0x9bc15586bf0f4a 0x307400287690ed6) (w 0x143c3e080f111ae 0x169c39d8c1b1832 0x4ac09a83db03b2 0xc9437581f30656)) (q (w 0x2eae06d8baa983b 0x1b6411982510c69 0x8640fc8c1d0562 0xaec1e54c1d87d6) (w 0x1aa260cc8311832 0x11ac428879f1152 0x1f0440c8c1c9843 0x1cec0ec863d1832)))) (q (q (q (w 0x194432680630752 0x1c446078bfc983b 0xac41288232981f 0x1d543518633181e) (w 0x7e41f283a9179e 0x194432680630432 0x142420f873b0c9e 0x94660e87110b4e)) (q (w 0x1fd25e7c0db0a29 0x1ef43fd4a3d947a 0x208e3de88228ff7 0x110e30c8b7f0885) (w 0x2904607c2f30031 0x8b41414c1d862e 0x94612882549847 0x2ff2577c0f315dd))) (q (q (w 0x30962d3873b15a6 0x205a613c795130d 0x21ac57787bd8f7a 0x3cc5fb851503fe) (w 0xfac2d3873b184e 0x2e441384817984a 0x193c32688169723 0x303a128c25104aa)) (q (w 0x205e1898317042a 0xd84424c8490eb1 0x3096351875497ef 0x18dc0198499080d) (w 0x1c541078bb50c66 0x1d4413d82329853 0x140c17984710e1a 0x18cc01e8019080e)))))))) (q (q (q (q (q (q (q (w 0x18c0fc83e517fa 0x169c5694c2b8e22 0x11cc6154ad38e76 0x18cc01e820f080e) (w 0x1d941288ad317fa 0x193c326872507ca 0x1c443a9841f0a12 0x11cc3bd8c2a84a3)) (q (w 0x18cc01e820f080e 0x2b4e38883e517fa 0x58406d812701b1 0x11fc0ec859502c6) (w 0x1ec3ca86ad136a 0x1f3c3bd89ed130a 0x1ce43aa88cd0f66 0x6428182f30e1a))) (q (q (w 0x18c0fc83e5042a 0x30ae351869b0e22 0x1ec47d84d10885 0x27b44c280bd03b2) (w 0x1e543bd86d7136a 0xdc11982b50562 0xfac24c84070066 0x2b4c6148c2b0c6e)) (q (w 0x18c0fc840907ca 0x26d2221c7110ea6 0x3cc5fc8ad38f2a 0x204c17f4bf9933a) (w 0x3cc615c6e51027 0x2fe2609cc1306de 0x1dec4da4bf98ef6 0x30be3bd899c985b)))) (q (q (q (w 0x1c94128844317f1 0x142412a864f0c9a 0x9462d38425083e 0xc92221c80104e1) (w 0x1b8c3aa4bf98dd2 0x30c643188cb0a1e 0x30ce37286eb17a1 0x2f0a42ac85508d5)) (q (w 0xe0c1414c358716 0xcdc60e8c378722 0xc5c1068c0e983b 0x2a943ad431d863a) (w 0x1c141ab8ae4981f 0x134447d4ae58d42 0x30ee37187589873 0x21944668c3d8a1a))) (q (q (w 0x1e1c5194c3f8f66 0x260a621c77b1883 0x3cc03d899b066e 0x2c6a622c15d02c2) (w 0x1aac3194b1b8b52 0x204446787ce988f 0x219459483009893 0xc5a594c7b31022)) (q (w 0x3cc1804c4b852e 0x4c41dd8a62989b 0x213645c884c989f 0xbda5f6c0f317d9) (w 0x1b9456e40d581aa 0x206446b840118a3 0x220c629c7c111af 0x313a62ac1d90c2e))))) (q (q (q (q (w 0xdb45b34c578386 0x316e05181aa98b3 0x31763d988650a29 0xf2a62fc6b50ec5) (w 0x1dc4744c61906a 0x1ad431948e980f6 0x3196098832a98c7 0x297c0b14c679032)) (q (w 0x249a634c0f3175a 0x1daa635c1d9039e 0x166c5c74c6d8dca 0x184c07080f1026a) (w 0x1f34441816302c2 0x133426488d70f82 0x58246bc1d918aa 0x1f3a62ac32b14be))) (q (q (w 0x58c2888c6f9566 0x1432638c0f100e2 0x30a41194c738b4a 0xea410c8c6698eb) (w 0x1e7c3ce800498cf 0x311441481350f3f 0x36c076831706fa 0xb941b089d512c6)) (q (w 0x2bcc4cd82ef05da 0x30a44c14c4585ce 0x266c622816300f6 0x31164f5850905ce) (w 0x58c21d850b0c31 0x30a44c1807b0496 0x18dc0ff8c4d1336 0x27ac28483eb0e22)))) (q (q (q (w 0x1ec2f788d68877 0x142410c8c291306 0x27544b18a2713d6 0xcdc5e148d787ca) (w 0x9a439a8a869787 0x13bc52589830bba 0x19403d812703fe 0x31a45318c4d0a22)) (q (w 0x10ec46b899b01e6 0x100440e87b511ba 0x27ac031821907ca 0x31c221dc3a903b2) (w 0x10ec3758c4507de 0xf2c1e482bb050e 0x203c41888631106 0x319c3e087cd0fe2))) (q (q (w 0x1094327864d07ca 0xea40ec841f13d6 0x1e544d9443b9886 0x319221dc43b11af) (w 0x1e1c21d4a878776 0x8ca128c25504a2 0x24ec1c58c3516c2 0x6dc0ec81cf1366)) (q (w 0xea4621443b83f2 0xc5c49d838b1366 0x10ec0ae80db01da 0xccc1d389b28877) (w 0xcac19482e50876 0x1f043dd87cd1042 0x4e4299886d10ea 0x18c10c840907ca)))))) (q (q (q (q (q (w 0x944504825509e2 0x1eee52c880e8877 0x13c409c8aef0a66 0x1fde45c87f696c3) (w 0x20fc3ce4c298fa6 0x10245b0479d800a 0x2d865398532907f 0xfac2888be510c5)) (q (w 0x193c32684090c6e 0x20fc0ff80f309e2 0x944504843b1336 0x1024529443b84aa) (w 0x294e0e78612907f 0xb9c5f2cbe70a65 0x1c4421d4c358272 0xc262f383088877))) (q (q (w 0x2f7a5edc5e917b5 0x169c55d4bdf8d42 0x31bc0ae4c4589e2 0x143a634c50f189b) (w 0x10245ed4c7198de 0x2fac5054bdb8b4e 0x86460989a70efe 0x9541288bdb0b4e)) (q (w 0x300c6198bc698ef 0x100452e8c1898f3 0x30664d38a0b0752 0x1f0440c81310651) (w 0x30c62d38c031862 0x11346188c031865 0x1c9419b87370aee 0x193c32682190c0e)))) (q (q (q (w 0x264438885a70a12 0x94421d8bdb18ee 0x306c2874c3184aa 0x7642d386e50dd6) (w 0x7643bd8c189837 0x17745dc4c19934e 0x21943b88bb98f66 0x1ce439d850f1416)) (q (w 0x76460d8c190dc6 0x31e260cc5a7134e 0x1cdc5058577089a 0xac460c83330efe) (w 0x1c9461882330566 0x18c10c81f90c0e 0x142432786510c9a 0x31dc4c887110b4e))) (q (q (w 0x954128843b17b6 0x7e460e82329833 0x1fd460a87709837 0xb1457182471416) (w 0x282a3fac07503ae 0x1fd44d3877f178e 0x6401a80bd11e6 0xb9438282f303fe)) (q (w 0x8640fc83170626 0x1fd615882b3056a 0x1ecc4668c030eb5 0x269c0ec8b511066) (w 0x11343fa83610716 0x1cdc2bb845108aa 0x1146031860707ca 0x2ff422ac3eb0a19))))) (q (q (q (q (w 0x1d6c3ac86a30dc6 0x11523fac8cd10ca 0x121c2358c0309e6 0x1d5222aca03137e) (w 0x186425784551816 0x206444380510c26 0x1f443e087b50f7e 0x1409a81610f9a)) (q (w 0x1eb43d2885914de 0x9c440088050f4e 0x23343fa837306ce 0x25444df85a710ca) (w 0x582028c1d91406 0x29bc0028455826a 0x9c440087a70f4a 0x20cc5a8837306ce))) (q (q (w 0x76402887b30f9e 0x25dc2288333134e 0x24bc60d82a3045a 0x36c07080f101da) (w 0x281463b89911832 0x2f6c4df89511406 0x1c9420483e50e22 0x194432680630432)) (q (w 0x94428482550c9e 0x1f42028c43b0b4e 0x10ee41a8251918a 0x1002228c3a70655) (w 0x1e1c02844af8dd6 0x1e96624830080a3 0x1e9e06d85990a45 0xf223d6ca7302c1)))) (q (q (q (w 0x17a450547b5875e 0xf9420d8b408f7f 0x193c32680630e4a 0x1fd62b387368fa3) (w 0xbcc29380330031 0xa5418c82690e16 0xa56581831d0412 0x1c3410684ff0031)) (q (w 0xa545d48b030632 0x11dc23c8c1b0bb2 0x15442b3842d08da 0xcdc18e873715ca) (w 0x193c3268725045a 0x7e40318b030e2a 0x85400c429587ca 0xf9438684ff063b))) (q (q (w 0x220c30944798e2a 0x14cc37583289003 0x21963bd8750900b 0xf9421684770f0e) (w 0x101431b495180c6 0x13fc571c01914df 0xc1418689510e1a 0x1c54327864d0e4a)) (q (w 0x1f441f2827b03f2 0x2b8a182c06304fa 0x2c0c18c895185e6 0x11e2571c71507ca) (w 0x193c1828ae30616 0x1c940fc80630c9a 0x11e63758532860b 0x201640c886d1009))))))) (q (q (q (q (q (q (w 0x9ec3c388650609 0x1f441f2842d08ee 0xe6a182c06304fa 0x13ec53f87370666) (w 0xf9418284250aa2 0x193403181f90e4a 0x9ec13987150f0e 0xbcc0a5430584fa)) (q (w 0x125c23f85890e1a 0x2cbc29185250a8a 0x1c94212855109f6 0x18c58187150c9e) (w 0x219613e83e503f2 0x254240bc715102d 0x18bc36f4951860e 0x6427f852515c7))) (q (q (w 0x1cd44a8831b042a 0x193c328864d102e 0xac40fc8b030e2a 0x219421684b3060a) (w 0x18c13e87d107ca 0x1f4621d8160860b 0xc141194865879a 0x18c0fc8607052a)) (q (w 0xea45b542958f0e 0x1dec4fe83058e76 0xdd42d7825503b2 0x1e1c028829513f6) (w 0x2b963bd89fc92a3 0x7e41168c371785 0x4c40b04b038e2a 0x1ec63387c10f9a)))) (q (q (q (w 0x2c2c4f7841f13ba 0x864204877b13fa 0x2c0c4ba825503b2 0x18c4fb8951125a) (w 0x254614a805107ca 0x2692581c3a70795 0xa544a88b2f8f2a 0x16bc400429580a2)) (q (w 0x1c443194801839e 0x2d06077816292a3 0x1dec4d28be313f9 0x263c12a82190f2a) (w 0x1443c389fb052a 0x2ce659c8bac80a3 0x1e544d78a7f124d 0x1c4c03181f907ca))) (q (q (w 0x2ea459e88d69753 0x2dd45a148d785ce 0x2d0e19e8b370e1a 0x235e27d855111ad) (w 0x184c09385dd0a89 0xdb453f893a96eb 0xb9c5f18b671452 0x7e41f288d703b2)) (q (w 0x154438980630432 0x31644d948d789f6 0x29fc19e8c6b1276 0x1cec3868a29166e) (w 0x1cdc46b86e50e72 0x107c212855109f6 0x8640fc872507ca 0x954327864d00c6))))) (q (q (q (q (w 0x14438982950f0e 0x2fac5f48a0891af 0x86412a878711ae 0x159c5a248d78812) (w 0x18c0fc83e5085a 0x1b943ac4a7f8e26 0x23345a2c2ff166f 0xf225d4c7b31022)) (q (w 0x1dc43d9839d1066 0x2cf417f87391022 0x2f0e075836f03b2 0xbfc5e18bb91021) (w 0x16bc075836f03b2 0x107c2a88b629773 0x18ca53fc71314fe 0x1544129c73704a6))) (q (q (w 0x1c4c03183e5085a 0x2d8c2b3825296c7 0x29fc13e869b0466 0x193403181f90e4a) (w 0x2ce2129c7130c9e 0xaec60b4b3986de 0x20c446583cd0eae 0x4e437188050f82)) (q (w 0x10943bd8a0b186a 0x86420482530966 0x235c02886510c9a 0x94e1b7825503b2) (w 0x24f25b1c13108a1 0x94e12988d70ef6 0x154427d8b750651 0x1ecc5058819110a)))) (q (q (q (w 0x203c4088c350f82 0x2ee459e82ff0dc6 0xdbc12980eb0b5e 0x194410c87250812) (w 0x76417388d700a2 0x30b446b8c4304aa 0x185a129c79511ae 0x14823d9c535152a)) (q (w 0xfe423247c1880a 0x235e1fc851e9023 0x2dd64c38b0b185d 0x86412989910f2a) (w 0x2ee621282950812 0x73c1ba8305185d 0x261a5e1c99b0b5e 0x29fc4928bc31686))) (q (q (w 0x154439b8253132e 0xf940fc842d09f6 0xa543c382550c9e 0x19340288bb90e26) (w 0x20425a1c72500c6 0x58430c8065098e 0x73c2d787cd1106 0x29fc402892511b2)) (q (w 0x26444cd89970272 0x954204821904a6 0x107c5dc82950f0e 0x1443268b430ace) (w 0x234c40a8b4480a3 0x9563c3899a84a7 0x26ca14ac0510672 0x86462187951616)))))) (q (q (q (q (q (w 0x157c3c38a090812 0x193439282950e6e 0x1cda14acaf300a2 0x1cda402c56b0e26) (w 0x23643f84a7f8abe 0x2d0e2e8852295e7 0x2eb25a2c3bb151d 0x129c3604bb9874e)) (q (w 0x22c42f7876d0c2e 0xd8c13887ff1192 0x7241e58b670582 0xea41738a2712c6) (w 0x206446c88831062 0xf1440e88c511ba 0x8cc4c182a30432 0x28242af87370682))) (q (q (w 0x8643ca89b31616 0x2066031840903f2 0x310a40ec14317c9 0x1934392863d1032) (w 0x1c443c3829500a2 0xde407c8812852b 0x20665ea82fc9027 0x2f0e1bc81bd173d)) (q (w 0xc8a5eac3411009 0x1c32191c3e5084a 0x1cda1aec35d06b6 0x301414a4bdb8ae6) (w 0xe9c0e48b6497c7 0xcfc4da836f05ce 0x2f8c14a80510432 0x102410c881c96cb)))) (q (q (q (w 0xb9c4fe8a0b09e2 0x2d9440287370abe 0x1934392871117c6 0xd541cc481d80a2) (w 0x2d9604d817c8733 0x14325f1c5730682 0x20e41e64be997fe 0x222630c88891116)) (q (w 0x14ca5ffc2c50799 0xcb61968bbf977e 0xc8c5a581650ee1 0xd04119827d0566) (w 0x7e4389880509f6 0x193403183e50e4a 0xa543a986070ca2 0x2d2e21280510abe))) (q (q (w 0x1cda40ec77b1039 0x1e8a601c3390e2a 0x8641a082330546 0x25040a9806303f2) (w 0x26345af899d132a 0x2d7a119c55f1806 0x1dec1198987067e 0x2f1a119c55f1806)) (q (w 0x26740b2870d05ca 0x201427d8b4b0646 0x265c119898f0e26 0x107c2af84251806) (w 0x1c9431e81f90432 0x193c326806307ca 0xa543a980510c0e 0x17a46224165903a))))) (q (q (q (q (w 0xcfc5ba89908467 0x14420482190672 0x8ca191c165103a 0x263c14a84090392) (w 0x19340288323100a 0x20740b289910e4a 0x1d52119c81d184e 0x2364465886317d2)) (q (w 0x2b4c39d8ba710da 0x1e8e2d3840909e2 0x1e8c40ec795134d 0xa540b2864d0c9e) (w 0x21b610a83188f47 0x2014597877b0f45 0x144392864d0646 0x8645858ae48f47))) (q (q (w 0x20140b2840913de 0x1c9432680510646 0x7e440b49418f46 0x13c43b78a0a902f) (w 0xfac46288670a1a 0x1a8c3ad863711a2 0x1c1418587710dbe 0xc62433c36105ca)) (q (w 0xc7638a8a85063a 0x236c5468a651415 0x1d6c46688cf10de 0x101c5fe877b0d46) (w 0xacc433831d0012 0x193c20482190562 0x169c1b08715100a 0x12cc3d188171282)))) (q (q (q (w 0x15cc216846d0976 0x7e454281651806 0x1944191823300a2 0x1c941f280630c9a) (w 0x300c2b98c75052a 0x7e419188050466 0x193403183e50e4a 0xbfa028c0510c9e)) (q (w 0x2b8419541659552 0xd0c39b42338796 0x18dc24c8632852b 0xc8e2b88c02863b) (w 0x285a326c84f0889 0x1946028864f8f26 0x14923d1c1c102c1 0x1dec328481789f6))) (q (q (w 0xdd40e683cc8ca3 0x204e2d98812909f 0x1fd2433c5f715b9 0xcfc40247f58e26) (w 0x1c4c2a88736919b 0x2a160988c549283 0x1ec1264a8d8752 0x2d2e2d9850e9553)) (q (w 0x1c9433586270cb1 0x2fa62fe854096eb 0x301628085fb0a81 0x186e2a5861b0a8d) (w 0x302e5238aa30a1d 0xe061c0838f0505 0x2bea0adcc7102b5 0x19221c7c6bb0d7a))))))))) (q (q (q (q (q (q (q (q (w 0x19dc39b4c158dce 0x306e02b817a9833 0x103c5408aa30a65 0xc418c4c1d89e2) (w 0x2912613c11502fa 0x22743244c2d8bee 0xcb443a86e91116 0x22e444d48758a66)) (q (w 0x225657988949137 0x149244ec09116dd 0x19ac5af4af38c56 0x4441894c318e4a) (w 0x86420486589867 0x31162778532986b 0x291a60acc150a65 0xc41894c5996fa))) (q (q (w 0x1a8c31c4c67805e 0x17dc62c8c2c98e3 0x2d2c49c4c598286 0x196263ac0db0222) (w 0x4642924c7780b2 0x1bcc384831498f3 0x1bcc384831898f7 0x1c8427d8c7898fb)) (q (w 0x2ae24f80aa98ff 0x19523d7c7af0009 0x17fc2a14c818e52 0x19a439686589907) (w 0x1e42244c858c4e 0x21b638f886c990f 0x1db2644c27b0735 0x108c2314c8b95be)))) (q (q (q (w 0x312e6258318991b 0x542647c5ff1505 0x20ea0a8c009000e 0x13b4061483b907a) (w 0x219c5be85309923 0x118a649c73b0bee 0x53264ac4e70ce6 0x22620a6c14f001e)) (q (w 0x3e45a5414f918a 0x231631386529133 0x1492605c4f11815 0x20f43f34c978066) (w 0x326639d87688fcf 0x219a64ac4231929 0x7e411a48678e76 0xbde0fd82f6846b))) (q (q (w 0x1b323a8c6a10ea1 0xf9421846cd8d3a 0x10be1f2842e8863 0x141a216c3e50859) (w 0xf8c203450787ce 0x15262aa8548880f 0x85a11bc1f9046d 0xd6c06a421783ee)) (q (w 0xd6e393894081ab 0x1aa24a0c55318fd 0x1a4c35346a98d26 0x8a60f882288d4f) (w 0x105a1f8c3db07e1 0x1a54361441787ba 0x1b0634a86c08d87 0x812312c6970c49))))) (q (q (q (q (w 0x7bc103420583de 0x1a5e38b86b2840f 0x318a359c71d16e5 0x1c745374b738e2e) (w 0x318e3908c7894df 0x2a32228c14308a1 0x1c6451d4a8d8382 0x2f0e2d78bc29477)) (q (w 0x2ed21c7c695071d 0x7bc31d4bb58e2a 0x18ee3d5800483df 0x123d0c7a10009) (w 0x1edc01640058f52 0x1ea63fe8270805b 0x9c23d5c7ff04e1 0x20941a842719006))) (q (q (w 0xd4641383508f6f 0x11aa3fec85108d5 0x216423547ff90ae 0x11ae42d846a9007) (w 0x1892247c85d091d 0x223c31248259126 0x18964488624904f 0x1bb2428c8bd0dd9)) (q (w 0x22fc37648579182 0x1f8e46c87e28ddb 0x123a3dbc8d90f6d 0x233c428448f919e) (w 0xb645c802c90a3 0x1f923eac88b0fa9 0x20f43f047e59116 0xd4641e83508fc3)))) (q (q (q (w 0x1ff23d4c8c70f51 0x23243d047fd918e 0x1eae46487aa8f43 0x1faa413c8c9104d) (w 0x230c42147eb9186 0x210e46188a2907b 0x9c2002c8b30009 0x22cc3ff42719166)) (q (w 0x1f2e44087ca8fff 0x21f2420c8811081 0x220431d48599102 0x200e44088028c77) (w 0x1f6a3e2c82f0f89 0x11d400c47db905e 0xf9e1f3801888eb 0x621f1c3e30031))) (q (q (w 0xf6400c482f939e 0xf961f2801887b3 0x621f4c3e90031 0x11ec00c446f88de) (w 0x216e4b8801888f7 0x6242ec9b90031 0x268400c487d937a 0x222e4eb80189103)) (q (w 0x62447c9db0031 0x272400c48919382 0x228e48580189127 0x62459c9c50031) (w 0x23bc00c48b99316 0x664958018917b 0x11fa00bc01708fd 0x3423f48bf9296)))))) (q (q (q (q (q (w 0x4e009847e801b 0x35223fc95d117d 0x256c41740d583f6 0xf664a483d8905f) (w 0x20921f4c1fd07d1 0x7d4312482583ea 0x7d60fa88268c4b 0x2172413c93f10b5)) (q (w 0x253c43e485b929a 0x21f64a2888090bb 0x223a440c9651115 0x254c448488b92d2) (w 0x22464ac8892911f 0x22ca449c9011145 0x250c45c48a392ae 0x22e647388bc9167))) (q (q (w 0x2ed200cc9210031 0x31c43ad48bd8d0a 0x148429285990e0e 0x21c64a48bf8e3a) (w 0xdb41b7893a9183 0x204633f88109187 0x5c4e948c789ce 0x2326512800d0026)) (q (w 0x19fc27383fd08c9 0xe9c0a18326919f 0x239e411832691b3 0x1abc1cd48ef91c2) (w 0xc4c18c863305e2 0x1a04107871f18fa 0x312c1cd83169217 0xc62490c7050e9a)))) (q (q (q (w 0x118a495c20f05e6 0x23624a5c4e70d1a 0x1bc4490494d85ce 0xdbc1ba89248de3) (w 0xb9c0b285289243 0x29e45234165874e 0x25665b88248929f 0x256e27a84f3171d)) (q (w 0x25c60b18c6f0a29 0x2fea4c5c5a901da 0x4ac43449a19856 0xe761ce83d69373) (w 0xcaa4dec5e1164d 0x3a40b1423f847e 0x27162f186129383 0x184a092c03b0249))) (q (q (w 0x17844de89c9954e 0xbbc19349cf8b36 0x184a4edc12b13af 0x2e3e2cd8b278bc2) (w 0x2712015c02b0a29 0x4a40ae4bb58b36 0x143a615c0e117f7 0x220c5598a891496)) (q (w 0x232263cc613110a 0x1bac1934c7f8c02 0x2acc52e850f192b 0x4c40ae87cf0f9a) (w 0xdf4138882a9937 0x1600287c884e3 0x19221bec59f164d 0x47c29147c98442))))) (q (q (q (q (w 0x295e20c8a569057 0x148a56cc5cd15b1 0x5c43e4b278242 0xc9264ec00d0026) (w 0x87c1944c9f8dca 0x34009888a9943 0x2340614ca3945a 0xed43b5408d8146)) (q (w 0x32960348454876b 0x5824dcc1351371 0x8fc0b04ca780f6 0x32a60988326847f) (w 0x32ae47087e70361 0x220c4118a8914ed 0x169c30c4a77911a 0x1a643ab8a26995b))) (q (q (w 0x20a41bd4caf8d26 0x32c634c87549053 0x1d62659c54f0a45 0x1c845484cb58e7e) (w 0xa9c15587689523 0xf7c1ed850c996f 0xa9c155876c9973 0x32f606d81629977)) (q (w 0xa9c1528c9f196d 0x134c3fe885e993f 0x1cb420f854089a7 0x1a7415b839290bf) (w 0x1b043b44cbf83f2 0x330e37486489983 0x331615382a50655 0x1d6a658c6931961)))) (q (q (q (w 0xd9c65a4cc7850e 0x160028100996b 0x332603780f102c5 0x332e25484ad0c89) (w 0x33361c6838b1275 0x16e2667c17f0365 0x21a443d80e101ba 0x32ca668c8550ffe)) (q (w 0x1a543b34cb389f6 0x1d0c3b54cd38d32 0xaa40da4cd58746 0x107c3294cd7854e) (w 0x336e362867319b3 0x117a66ec4fb0a4d 0x129c3b34cdf89d6 0xf22670c5eb0c2e))) (q (q (w 0xf41f14ce38746 0x339e03d816299cb 0x33a61b383a10791 0x92a667c2a9199d) (w 0x1aa43aa4ceb804e 0x331e1458cc699db 0x2b2a677c6c50ee1 0x2202678c4fb0a9e)) (q (w 0x1b846704cf38242 0x13ec08f852699eb 0x33960fb8ce499ef 0x1daa64ec9af1939) (w 0xeac1e54cf98bd6 0x33f63a1876899f7 0x33fe29284970bb1 0x2922680c01707c9))))))) (q (q (q (q (q (q (w 0x1b02681c483090e 0xd9c67148b7916e 0xaf41608b2a99c7 0x34009888e9a0b) (w 0x1122683ca05002e 0x9325bfc61716fe 0x2f12684c3cb16e2 0x13ac47b4d0b86c2)) (q (w 0x1c840868b489a1b 0x13841f9845c9a1f 0x151c30080551192 0x13ec3958a570a82) (w 0x20ec1e44d118842 0x2e0e5c186189a27 0xfac3eb8cbd19b9 0x32f630b8b7f111a))) (q (q (w 0x143266accd515f5 0x20d41e44d1589e6 0x10ec0b14d1784a2 0x346e544876c9a33) (w 0x2322645cc8b0795 0x1d8a68ec5d30b86 0x314419347498e92 0x92a628ca5d1512)) (q (w 0x2a243b54895912a 0x3486110824a9a3f 0x217e2a784fb10bd 0x2a1a691c0b10181) (w 0x3496098816114be 0x349e339841f08c5 0x34a626c84e11191 0x2a1c695cb8914c9)))) (q (q (q (w 0x27264e48a429a5b 0xf2a697c5ef1465 0x33244344d319a32 0x2e7a699cca51856) (w 0x4c6724d358e76 0x34e6411889e9a6f 0x2dae2d7837516d5 0x200a5f0cbe10791)) (q (w 0xcaa69dc5eb0bc2 0x178442a4d3d94be 0x5c6514d3f8bd6 0x346c4414ca3945a) (w 0x13ec2a885229a37 0x350e470876c9a83 0x184a542c3a71509 0x30a40b04ac19582))) (q (q (w 0x12f43b84c29849a 0x351e2d386129a8b 0x184a6a4c4cf0c31 0xb3c1414d4b8b5e) (w 0x7dc18a42cf85b2 0x10242a542d983f6 0x48400c4d4d824e 0x10846804d4f823e)) (q (w 0x29741934d018832 0x4341f24d519062 0x108404184629aa7 0x353e0868d4e9aab) (w 0x2d4a628c3a918a1 0xade32c8653056e 0x185a5a9c25118c1 0x118a630c12714ee))))) (q (q (q (q (w 0x116a6abc08309d6 0xf2a6acc4630066 0x356e1d48c511062 0x8ca51eca3d0499) (w 0x4342924d5d8442 0x35861108d089abf 0x143a6b1c3610eb5 0x1d4255ac613156a)) (q (w 0x140c1f34d658b12 0x184c55387669acf 0x35ae39d87669ad3 0x6aa6b6c60b0ea9) (w 0xebc6454d6f814e 0x2a9c5214d718bde 0x35ce15f8cfa954f 0xc9a21cc43902c1))) (q (q (w 0x185a6bac131074e 0x21044564ccb9996 0x6d21f8c6a907e2 0xc92420c131074e) (w 0xca26bbc3a5044a 0x110c31d89b9044e 0x128c3224d799656 0x2eaa322cccb094e)) (q (w 0x22c43614bab85ca 0x332e2f686168d87 0x336a6bdc6010a81 0x194432a4cdb8e56) (w 0x1c8c3b286518ca6 0x35fe1b787569afb 0x175e2ed84710bad 0x176e37e83f918c5)))) (q (q (q (w 0x36060eb84d10c2d 0x236a6c1c4cf0c29 0x9ec1e04d8590a2 0x1c4c29243bf877e) (w 0x24408a817c8783 0x362602c842e9b0f 0x14c263bc05718ed 0x2a542984d8b8dc6)) (q (w 0x1cec5e14d8d8c26 0x2e5446d4bc38bde 0xde45218d8f8e76 0x1b8c5cf4d918b5e) (w 0x365633e87369b27 0x1cda6cbc40b10a9 0x21c1f34d998ce2 0x36763418b5e9b37))) (q (q (w 0x367e2a284bb085d 0x36860bb805502f9 0x1d6a6d1cc7d0c6d 0x1bec31b4a6994d2) (w 0x13f42934da58dde 0x1abc10986329b4f 0x1d8c31785269b53 0x18be18b87050e16)) (q (w 0x36ae32980510ca9 0x2ff26d6c6270c65 0x1a8c6d7c66b0c4e 0x13ec2a34db187d6) (w 0x36d61fc85209b67 0x2ec43094db78ace 0x19ac3138daa9763 0x21cc3244db98e4a)))))) (q (q (q (q (q (w 0x36ee27d851e90e7 0x36f6341855b0e6d 0x3062436c11b10d9 0x158446b4c198ab6) (w 0x37062a68b089b7f 0x177c6e1c4f71b19 0x331c1e64dc58b3a 0x143a6e3c373198f)) (q (w 0x14ca2c1c57f0b06 0x189c3864dc98272 0x27626e6c7111b97 0xb9c17f4dcf8ef6) (w 0x147c01d85229ba3 0x262a6eac7131ba7 0x734182498b839e 0x37660e786189baf))) (q (q (w 0x339265cc5a71971 0x376e189831705e6 0x29e26eec1d902b9 0x36e26efc5e70752) (w 0x1e1c4ea4de18d72 0xf7c1ee8dc89bc7 0x379e58a82fe9bcb 0x37a62f481bd1b19)) (q (w 0xfec2904deb8286 0x302418d4ded823a 0x37be45d8b329813 0x1b2c6f8c41b0ca5) (w 0x83c1894df38e52 0x22ec5e44df5866a 0xf841ef82e706de 0x2a605481849793)))) (q (q (q (w 0xbfa0c2c72d19b1 0x1c7c4954df781f2 0x37e639685469257 0x22fa6fdc29b042d) (w 0x1cb456548bf87f2 0xf841ee87c89597 0x83c19783129bfb 0x107c33682b69bff)) (q (w 0x17443b14e018e5a 0x239c43b4e038e32 0x38161a08b0491cf 0x381e2a284bb0a8d) (w 0x382639385510a89 0xe9c0988a770c25 0x6dc0d54e0b83b2 0x383e19c83169c1b))) (q (q (w 0x1492654c2e71951 0x148a708c523092e 0x1dfc4cf4cff99fe 0x38563308dfc9c27) (w 0xdbc70bcd510791 0x386e0e186129c33 0x383a70ec2c50795 0xe9c59c4e0f8e2a)) (q (w 0x388642684449c3f 0x361639d8d851731 0x2742711c2e710a1 0xeec6544e258f26) (w 0xf7c17386ec9953 0x271a376c73b07c2 0x1842a24e278cd6 0x37f471340618a82))))) (q (q (q (q (w 0x211e2228847164a 0x23fa6fec4270a85 0x154403048ff874e 0x384a713c72709f6) (w 0x1bb452a89d906de 0x14444358b1d0f7a 0x1bb61ed83df01e6 0x6c43f2c7e51041)) (q (w 0x384e0988d75074e 0x4a714c795133d 0x151c2a184b50a02 0x1c9c2ad84631622) (w 0x18da25ac05700be 0x151a34bc697080e 0x1adc10b4b1180be 0x27545cc899e8d6f))) (q (q (w 0x2ef446f87870f2a 0xf7c1ee85e7174e 0x38b64df8e2b9b9e 0x1002717c07702c1) (w 0x8845854e319046 0x38d62f38b989c67 0xbfa702c5731c09 0x1c745a44e3781b6)) (q (w 0x153c38c8ad89693 0x44c5a14ad989f6 0x2d0e27d85530e32 0x118271cc4d908c9) (w 0x1c0c0304e3b8846 0x8bc6424e3d8df2 0x137c3104e3f8856 0x137c1fa845c9c83)))) (q (q (q (w 0x39160e083c89c87 0x4646da4e47874e 0xbcc28180d89b6b 0x4a724c147020a) (w 0x148a591c5491646 0x2a245224e4b89fe 0x37f60a48dfc9c9b 0x2c8a467c091119d)) (q (w 0x21c0a484211c86 0x390e27f8b489647 0x116a727c6270c6d 0x1cec5e44e5187f2) (w 0xb9c1d483269ca7 0x395e4118b629cab 0x3732729ce5313b1 0x19e439b4dcd8e4a))) (q (q (w 0x37866f089c69cb3 0x242465c8aa31bc9 0x12d415b4aa39376 0xcdc31384b596ea) (w 0x26fc20f8727139a 0x208c6a14e5b8cee 0x2b2e2818aca9a87 0x19dc20f87270969)) (q (w 0x1db272ec627096b 0x49c1934e5f955a 0x398e1108d2c9cc3 0x27644b789c713aa) (w 0x242419b8e5b0f0e 0x1c5460187370ef6 0x14ac3448e251386 0x2f224e3c55b0e4e)))))))) (q (q (q (q (q (q (q (w 0x267c4ea873b0b4e 0x1dec3ca878713b2 0x267a5e4ce251386 0x394e3ca877b1ca6) (w 0x2f264e38bc91311 0x16643de8e371a81 0x1cec1b78e5310ae 0x1e1c4ec899f13aa)) (q (w 0x26ec389877b0f2a 0x271c4c482e71792 0x361242bc3e107be 0x270c1f083df0bce) (w 0x26fc6e782e71c4a 0x159c55149c790ae 0x26fc71289c30ae6 0x176c6014aa390ae))) (q (q (w 0x23745b48de51212 0x179c1848b991376 0x2624551877b13b2 0x38944e183dd138e) (w 0x378c42b89bf0d12 0x44c6a045db9c52 0x26ec49488578e26 0x394c2cc85a70b5e)) (q (w 0x270c3938c031312 0x1e1c4ea867d1c4a 0x24a671289c31c5a 0x270c494855f1c59) (w 0x146c18c49299c4a 0x139405380c2938f 0x389471589c29547 0x1bb41ad89ba9793)))) (q (q (q (w 0x24a448489890686 0x27543ca8bc9137e 0x1f2c08046ed8f0e 0xf2c0b183751a0a) (w 0x20ec3eb8ce30792 0xc00089cb128e 0x38546f087688003 0x176c4db889f11c2)) (q (w 0x1cec3ca899f0752 0x1dec4ec878713aa 0x3302001ce251386 0x2c9454488b11c2a) (w 0xdcc15e88630f56 0x338c1e483cb1972 0xbe4001883b0002 0xea40ec873b0dda))) (q (q (w 0x1dec4cf89d513b2 0x251c23487950f0e 0x8e471289c31396 0x24242ed89b700f6) (w 0x197c42340019252 0xf6c1ee807b0002 0x176c4db89291212 0xe65c8de28003)) (q (w 0x1cec173836f1bdd 0x27644c483a903b2 0x1dec19b899f13aa 0xf7c1ad87950f0e) (w 0x242471289c307c2 0x1a2c5e489bf1252 0x38a2080c00112de 0x1f5c079816303b2))))) (q (q (q (q (w 0x4044dd800310d6 0x38944e189291212 0x58c5d588ba88d3 0xea40ec873b0792) (w 0x1dec4cf89d513b2 0x1c5419b87950f0e 0xf841ef84691312 0x21ac3eb883b10c6)) (q (w 0x25bc08089bb0006 0x270c49489090002 0xcdc57c44699c4a 0x23b416f80650d16) (w 0x2d8c4cf46ed80ee 0x9a4131833d0432 0x1bb44c48aef03fe 0x19403b88ed05be))) (q (q (w 0x21ac41187bd08d2 0x1a2c08089bb0006 0x24a4484800112de 0x38944e185db136e) (w 0xe31386308003 0x106426c867f1ca1 0x11a60e983c88203 0x15022edc5e90c25)) (q (w 0x4446ff46ed885e 0x44e847cb8716 0x211e2b48db48003 0x2c22458c1c90791) (w 0x36ea476c1190aa6 0x14042a2490987f2 0x251e38386309253 0x1c1c31b8dfb0c61)))) (q (q (q (w 0x41c72149b78dea 0x26fe043817a9377 0xc624e5c717156d 0x181257cc1190e42) (w 0x41418c4b0988e2 0x85a5d5c71f041e 0x146c31b4bc98532 0x32e63138cda8a37)) (q (w 0xca2660c36f0791 0x5c42e4cdb94fa 0x36164fb8013001a 0x36d6082811510b9) (w 0x150c2a2842b1acd 0x31c5c84d678e5a 0xc946bb8329073e 0x1dbc3058b8a9723))) (q (q (w 0x36ee1d4873b16ce 0x373e10782f10629 0x10c2165c2cb05a5 0x116c23284bd00b2) (w 0x3786394865285a7 0x378e246857f08d5 0x196a678c72d19e1 0x85a6f2c6c50e52)) (q (w 0xe544934def807a 0x9a415882649c2b 0x38a639d8d689c4b 0xe1c3a44e2b8b4e) (w 0x3ec3d74e2d8506 0x169c61f4e3781ce 0x4c00b88929c87 0xc9a729c919001a)))))) (q (q (q (q (q (w 0x296452e813914fa 0x9c3d78de29cb7 0xbf43ac82ff0eae 0x242638e89089ccb) (w 0x35ee39585011af5 0x2cfe39d8379167d 0xddc17e828d0eb5 0x2cc2733ca671626)) (q (w 0x39ae1d48e698bce 0x50c4108bbd148d 0x7c45e34e6d8a52 0x1e1c4b141f183e6) (w 0x1dec4b341f183e2 0x1e4c4aa41f183e2 0x169c6c641f183e2 0x7ce2f481c909e2))) (q (q (w 0x25562d78375173d 0x29424b1cd1702b9 0x34c24b3c07b081e 0x2f268bc075058a) (w 0x19220cfc0c1033e 0x15ac6314d31881e 0x39c60dd83c89cdf 0x14c2739c1c302b9)) (q (w 0x171c4764ad195a2 0x1c2c18c45c78e36 0x39de10a84069ceb 0x2a125f3cbe70a61) (w 0x153c5a44e7980f6 0x1c1c3594e7b89f6 0x39fe08c8dfe9cfb 0x30c266cc62719b1)))) (q (q (q (w 0x3a0e19c8e818abe 0x101a742cb890ed1 0x36c5f94e878932 0x3a2e2d38bb69d13) (w 0x3a3640286ff15f1 0x3a3e39d85e70ecd 0x18da748c5a71501 0x1862749c6331d0e)) (q (w 0x13fc6874e9589a2 0x1c7c1bf8dce9a1f 0x15a45a44e97865e 0x3a6e25e842c9d33) (w 0x1c742934e9d8caa 0x70c2ed4e9f87f2 0x2012750cabf0bb7 0x35f2751c7250ce2))) (q (q (w 0x15bc5b24ea58d8a 0x5cc04d857496cb 0x26c0ba457582ee 0x3aa624285b89d4f) (w 0x338425186e3174d 0x3aae2638616974f 0x3a92756c3eb1b5d 0x23543ac4ea58ce2)) (q (w 0xdbc6dd4eaf8e76 0x3ace4198e469d63 0x2b2a75ac5a71341 0xf42034acb828e) (w 0x7c60f8895e9d6f 0x2360f284e90119 0x2092312c3e10c49 0xf840fa482587c2))))) (q (q (q (q (w 0xf863898d4083eb 0x36d24afc4fb1c11 0x153c4844d418232 0x26ee2b489ba9213) (w 0x2b2a476c72111d9 0x15844634acb8aba 0x23062b788c0918f 0x36aa67bc72119ed)) (q (w 0x1c9460c4dab8e4a 0x36d638e8dbe9833 0x2c9a467c56f119d 0x153c0804b278e42) (w 0x36fe3498de28203 0x2eaa6e7c71f1b9d 0xce47464bab866a 0x1bc63a286f09bc7))) (q (q (w 0x35ca3a2c1c11081 0x15745914841838a 0x2dae0e98b6a9647 0x35c2688c54f1a21) (w 0x7047094d718392 0x345e0ea8d169ae7 0x196a677c72919dd 0x2eaa32bc6570df6)) (q (w 0x16c4681465b85e6 0x260404c88f69757 0x260404489d29a07 0x166c2d2846a9c13) (w 0x34de00b8d369c27 0xc0a3cec1f10f39 0x296466d4b15962a 0x4344954cdb94ba)))) (q (q (q (w 0x3ae624b8eb69d1b 0x29ce0ae8a73148d 0x1bac3ac8bf11695 0x2fe43234bf18dca) (w 0x3aee09c815e97f3 0x14ca75ec12d0a61 0x4846a94ebf881e 0x11ac2d0850c9aa7)) (q (w 0x1e760f887af0f3a 0x2acc2d88c1f0a19 0x1f1c07e4c1f94ce 0x81a07ec1f10f3e) (w 0x4140bb4207850a 0x1a045374ec1828e 0xcc408c820d18fa 0xf8c2ec8526841b))) (q (q (w 0x1efa761c46f08f6 0xf4c12f47bf8bde 0x7ec3858ec300be 0x5ac32d820f0632) (w 0x83419881190e42 0x5ca1e9c38b071a 0x1c2c761808507aa 0x196c107831903f6)) (q (w 0x83419881190e42 0xf4e1e9838b071a 0x14d21eac4d1176d 0xf4c6ff4a95952a) (w 0x8ac12f43d38232 0x11f404282cb0506 0x1c2c1798cff1d86 0xe2c107831903f6))))))) (q (q (q (q (q (q (w 0x39fc1c4838d06fe 0x83419881190e42 0x71c472420d87a6 0xb9c75841c7837a) (w 0x4f40a280fc86ff 0xdcc3ac43898272 0xb9c6a883c687a7 0x1642a1447d8752)) (q (w 0x107c6024d5180aa 0x50c1954e7f8e5a 0x211420b4eb18776 0x1bcc3838526908b) (w 0x3b1609987a29d87 0x3b1e30b84850c25 0x1e7a1c7c1f1071d 0x7c43d0479f83e2))) (q (q (w 0x256e0f8895a8f43 0x21a23d7c1f10f5d 0x7c431d486983e2 0x2cae0f88b2a8c77) (w 0x110a403c1f1100d 0x7c43d4444383e2 0x1eae0f887aa8f53 0x2bea66ac1f119a9)) (q (w 0x7c46824afb83e2 0x9c60f882709a0b 0x3342699c1f11a65 0x7c40024cd183e2) (w 0x26e60f889b8800b 0x2e426bcc1f11af1 0x7c47324b9183e2 0x7c60f88e369ccb)))) (q (q (q (w 0x281a71bc3af1c89 0x2442722c91b0aa6 0x391672285510ad6 0x3b264f7855f121d) (w 0x274a765c78713f5 0x2f5a766c103021e 0xebc2f78c6d0392 0x1ffe3ff887a9d9f)) (q (w 0x12c3d7487b9d52 0x63407181b10366 0x12c0d94ed181ea 0x7c40bf804b8362) (w 0x21e47688ea901ce 0x129c23587fd0fb6 0x1a5430986171d8e 0x20e455f88310fc6))) (q (q (w 0x129e2c286048363 0x2caa66cc66d19b1 0xb0c57d4ea98c76 0x391476442c389a6) (w 0xf2400081b09d93 0x26f43b587431d9e 0xebc3b681c91486 0x134447c41b18bde)) (q (w 0x344c4704ecf93d6 0x7241d781b11a27 0xa6c14986de8363 0x81431d87ec9da3) (w 0x2cac3ec8cce840b 0x28823ecc63b10d2 0x228a3f6c7230e4a 0x284400b800d0026))))) (q (q (q (q (w 0x3b4e3d7846a999f 0xf241e6839f1a09 0x352e0e98d4a9dab 0xc5463382f31125) (w 0xee47428bac9daf 0x31c2742c2250d7a 0x308a638c7090dee 0x35440ba4c2383f2)) (q (w 0x21e42db4ed98292 0x9c10245b78ffa 0x1962102c2fd05fe 0x1ff6396822f0856) (w 0x3f243cc55d1699 0x177c42a4b4d818e 0xaac3604edb8bca 0x3b765708a348d83))) (q (q (w 0x37da76fc3a7064e 0xfb47694df786da 0x3b8e2d38b569dc3 0xfec08b85690a41) (w 0xb9c09c83269dcb 0x18c475b86329dcf 0x11ce34f869b08e6 0x194a75bc6690ca9)) (q (w 0x105a774c65500c6 0x11ca20bc855107a 0x33c0be483d8ae6 0x8845d64eeb82f6) (w 0x3192777c8231ddb 0x1a0c3194c658442 0x3bce0df81609de3 0x289277ac0f302bd)))) (q (q (q (w 0x1c446de4ef78f2a 0x13ec3764dbd8e4e 0x2842376c7271c4e 0x4e466d4ef98ada) (w 0x3bf609c85349df7 0x24da422c7af1089 0x372249bca291c06 0x333a77fc3290dd6)) (q (w 0x37bc3184f019b56 0x1a6c13c8def8c66 0x13e44284f038d3e 0x3c1e19f8c309e0b) (w 0xc6a60dc05f1835 0x1e4c5084f0986c2 0x1a7c34e8dab1e17 0x143401483889e1b))) (q (q (w 0x76409c8d5a8713 0x377c29a4d5b8bce 0x3c345124f0f8bce 0x1a6c5d74f0d8cd2) (w 0x9643194baf8d3e 0xdb41b7893684b3 0x24de34d86a106c2 0x265c5d7c71f175d)) (q (w 0x3c4e17983149e23 0x11ca78ac77b1449 0x15b45128f178e22 0x28a278cca250ac6) (w 0x103c1848f1b8f0e 0x157c2b98a0513ce 0x3c3450d8ef7135e 0x156c78b43099422)))))) (q (q (q (q (q (w 0xc2448c8d5b140a 0x3bdc4d78a110576 0xdac403430993ee 0x3c641844f1786c6) (w 0xc265128f15145a 0x29645448a4b146d 0x356c48c4a379062 0xc242a8856b140a)) (q (w 0xaec78c8a110613 0x28b45128ef7135e 0x2b141e34a4b9e2a 0x265c1b78a55158b) (w 0xaec38787151452 0x3c2a78ccef7135e 0x1cdc3938a051ab6 0x3c6477b89af0576))) (q (q (w 0x1a7c34d8f1904b2 0x24dc098847c84b3 0x3bdc4d782bb132e 0xea412c89f7175e) (w 0x3c545168a4b135e 0xe6a12ccef7144a 0x5f418b87610342 0x378c08c8aa104b6)) (q (w 0x1c4c77b828104f2 0xd0440286ff0dfa 0x2e642fa8e648503 0xb9c4e686910e76) (w 0x2a245898a671e36 0x20c4419813d028a 0x265c49b83c708fa 0xd6c50283a90502)))) (q (q (q (w 0xd0477b89af0576 0x11f63c38a248503 0x1aec348c1f11b7d 0xbfc3ab8bc5044e) (w 0x299c5d6876915ba 0x20cc52e8a891626 0xea417383c71062 0x11f4514836f0e76)) (q (w 0x286c4d782bb139a 0x28b414089f71e1a 0x3c5452582591232 0xe6a12ccef7144a) (w 0xa0618a83190222 0x118a12cc2591e21 0x103c48c89e7012e 0x28145858d5b0812))) (q (q (w 0x1e4c36e87271422 0x3bdc4d782bb0e6e 0x355a23ecf0d1436 0x13ec1f384730842) (w 0x28446ad8a050a06 0x2464397870d0f26 0x11f401e83070672 0x1c445fe86331e06)) (q (w 0x1a6c4ae86a10442 0x286c4d782bb0d3e 0x9e4171897f1e1a 0x304a13cc27d1dee) (w 0x96413c427d8b4e 0x76403d8d0884b3 0x26bc15d830884f3 0x96678582591dee))))) (q (q (q (q (w 0x2892171c71d0c65 0xdcc57d425984b2 0x23fa23ec3670613 0x51460a472f9076) (w 0x3c545164937882a 0x7641e5425984b2 0x96636d825892bb 0x273639e85a10ea9)) (q (w 0xc92525c2210649 0x2c2e4118b251986 0x305637786ff0629 0x330e2a38d8902e9) (w 0x1172588c0631621 0x18c2174d5b87f2 0x1a7c34d89509b13 0x29fe3938a7e92a3))) (q (q (w 0x39961a083391e05 0x377c53e88ef0ed9 0x3bde2f381390752 0x1c44402883d0e6d) (w 0x16645b6483d8e46 0x1bf45cc852311be 0x26bc2b588050232 0x1e1c36f84c71452)) (q (w 0x1a6c34e82590f2a 0x1c5453f8a050bce 0x220a5b6c83d145a 0x27dc2d3860f1736) (w 0x131c51489af16da 0x9643ca87870dbe 0x28142f3869b0d3a 0x20f4516871514fe)))) (q (q (q (w 0x2db61b781b094ff 0x1e544d787871452 0x29fc4cb883d145a 0x20f43988e64907b) (w 0x19845bf47319e16 0x179c03d8a1b098e 0x279c6d581d90dbe 0xd6c3fa8a11140a)) (q (w 0x1a7c34d869d0ac6 0x24643ca89af04b2 0x1b7a41eca2d0e62 0xfac41e847308ae) (w 0x1a745d78bfd12fe 0x1dec12c869f0d36 0x2b5c17e44578e6e 0x179c17284c70c2e))) (q (q (w 0x281438681d90dbe 0x158c1ad85171422 0x246412c869d0d42 0x28a41b78a2d0e62) (w 0x2ff43ca89af0f0e 0x25440ff869b0d3e 0x1dec39b8457132e 0x11cc13e8ef884b3)) (q (w 0x115c4cb825913ee 0x1e1c5148795135e 0x96639b87311232 0x3c3c53e86431715) (w 0xea477b85e71bbe 0x281478584578272 0x96439287271436 0x26bc3bd8a2d0e76)))))))))) (q (q (q (q (w 0x24643c38a290f2a 0x25fa12cc7110e62 0x1cc448c83371cc6 0x286c3c38a2904b2) (w 0x1dec516869d1b56 0xb9c40c42598d3e 0x9644cb836f0752 0x26bc0ec895103fe)) (q (w 0x24643c38a290f2a 0x3c2c3bd8a2d0e62 0x44c2ec42598cfa 0x5da239c51f0782) (w 0x2b041e645178226 0xf2c21d8ec48d37 0x1a7e53e88ee8d3b 0x4e45cc86a194f2))) (q (q (w 0xea46b047318752 0x10be02e842e907b 0xc92477c5e71df9 0x1aec3b3491985da) (w 0x1ea445447678bd6 0x25fe68283cc92a3 0x202a4cbc7191965 0xb1c038806b0f42)) (q (w 0x279e1d18cfc935f 0x18824fbc06f0c75 0x87c4344a0589d2 0x1cb466c4a118886) (w 0x4b409b87ae9437 0x1cfc1b487569453 0x29fe0ec8cc0945b 0x1862529c5af14a5)))) (q (q (q (w 0x11c77f4ac18b4a 0x1fba56bc1390092 0x2caa114c2290f56 0x307a3f7c3ad0746) (w 0x8646984b9b89e2 0x32ce08e87c0975f 0x236266cc6e10c8d 0x34c62f4814314fa)) (q (w 0x34c26a4c5ab1a91 0x89c49b4d3194b2 0x2eb411d82fc926f 0x20ec41187bd078e) (w 0x21042658afa9ac3 0x399633f86b29083 0x387228bc1df0a2d 0x1c5c3194ef783b6))) (w 0x3bf607d88689df3 0x57a12cc2591449 0x512c069026e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,1099008067021627588),(2,207993875794555023565875363844),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(21,12544200348019940556805),(22,128450877253388956818538501),(37,10551960982613844508679),(40,1121523314164293729),(48,9076798002144061571207),(70,8301940153461960220805),(84,544759511306622050728527675525),(85,1067447680156934276),(106,12081062043),(126,163423802254450952530827460612),(128,118211795869897),(146,7822306782151550607506),(166,14362542231),(167,3449191),(168,14362534021),(173,227806659927586938473215590408),(178,391848905736101908),(194,8781695141208057897161),(207,62870636581021727692275848),(216,572010483352567861),(227,85771571437601),(247,421971238626495623837598853285389619216388),(248,15089819494550180372486),(249,4612122915425703436310),(250,26374619235),(258,6247145584145743035067464222392326),(259,1315079681783144452),(262,8265100717857529208985),(267,810742502202318980),(276,262474118076930293647676858374),(281,2398355979149968146454),(282,126455112851590),(283,126455515504774),(287,767607451451925758543548063766),(296,3449113),(297,15790975927630359339028),(298,136901278269492),(300,235),(312,307041168527758110209454997532),(316,2109610781212689651809977171755033),(318,4612122914324849532953),(320,41875631250593337929468539871780176025),(330,5050929131561629601283781537628312),(347,74357498236005667501834374),(353,144294679032498808326202026140991415001134),(357,8633945523490613698722),(359,1053948428160475298),(361,591805464962424588981524570308),(364,1098981675520925859),(369,1062977070576607396),(379,102266662445202),(386,4686035995257544867872),(388,20771337592410081520240230993746149422),(393,846777897163456660),(398,1099005867595505828),(401,9187586561774139646105),(406,26297162157932335048474646),(413,101715093749800),(424,130870721258093759498174490),(428,1441221704109391904),(429,1121523864994226360),(430,9076897086833086128283),(446,12987079838376621506589),(447,4686035998006323879974),(448,8633945525139679756445),(451,9335106447525364908189),(452,56494056017969720086977076164397555733),(455,314470321470415540720478142508),(457,9335106447525834768546),(460,9298023808193998979227),(462,7121289990348714803263),(474,1720444884831944763),(479,17047224511),(480,9187451443338951557268),(482,1396185707835727910),(489,14020088513049064382509),(490,4686035998008135983121),(492,80273342496835),(496,1121517267924459668),(497,887298196832829572),(498,896305396087570564),(499,950348591616016516),(500,124804368744580),(504,4021732521227411881988),(512,1396185707835703334),(515,954875284611965060),(523,2150187984958800258232302042628102),(534,963883583378350214),(535,1035941177416278159),(536,1035945575865442438),(540,84627796074365790785314838),(541,2629913),(545,1783483730447679532),(552,170430141308966),(554,1261025489527570439),(555,38387896242242555199627289),(564,11806353092076257116189),(565,15053020595190753755202),(567,923326993851793540),(569,343046003027137383000660290911573294743705),(570,932334193106534532),(572,1540278906014556182),(573,986377388634980484),(574,2535563670948496279326200072478766),(575,119860593524899),(583,126034501605920164077404172),(595,1144037465621504206),(599,1396185709043785766),(602,75264266387692935362191528),(617,262470492148165809933201719312),(643,981902380739747986),(651,65289853441461269392728214),(653,73753035303675407981904021),(656,990910679573102740),(660,170430141284405),(673,999917878962077846),(676,1013428127551529110),(698,41210611658986026705938331489403060372),(705,1531276106215890964),(715,9224371956933029240979),(731,2150173130585465956269840052797468),(739,9335065929424987136153),(747,1135030266232471708),(749,1585320401323089945),(781,74357239909522245437104278),(786,27112816739),(791,5132053810961823121390707389276308),(794,129757942939812),(797,1823994134176776196),(802,886471457437845056170932953120),(806,10957834394281592782856),(807,139654687866976),(808,75264709141079201391853694),(811,1071984270166769830),(813,99517144965267),(840,2211017883516157902312198535028742),(843,626471412913706091757287276676),(845,29319919527907518755242016),(846,26296534932597334115295240),(847,14131746243216962732054),(848,14130777969297078075414),(851,200119438647340),(852,200118431744044),(857,1044959372659728548),(859,8744680027829260558468),(864,1648378493358686257),(865,1765480330611507246),(870,1144045712428351662),(886,616563660990074482535658275016),(888,77078282130749907755303060),(919,238050777505840),(920,4686035996358532931609),(930,1288081174836748302),(932,9335151509363249086651),(936,1144052860663316666),(947,14093884496543895789647),(951,38388006873149807557754918),(956,8456732736),(974,3791296842547661555304992802129661419673665540),(975,1751936540138848260),(976,1769950938648330244),(977,1261043631469543432),(978,1265540635704983572),(979,9002984002601855197205),(980,1751958533056086060),(981,1769972931565568044),(982,1544752266052026376),(983,1842008532686258180),(984,7748447747163028619411),(985,29319919505397767626555414),(986,1441221704109490208),(987,124826092160020613624643610),(988,3800452665382795550742),(989,2810165),(990,3547445),(991,139652338819167),(992,990910679572709509),(994,3350799),(996,13208337187768711561257),(997,869294245227503769),(1000,1445673074249875464),(1002,3514649),(1003,3547417),(1004,214020291254243630300654520572190951057104303491694596),(1005,3350811),(1006,3416349),(1008,3547421),(1009,3383583),(1010,2547999),(1011,3547423),(1013,3252517),(1014,136905774579814),(1015,14905541226988472623148),(1018,9187586561773334503608),(1019,3481897),(1021,3547433),(1022,8560329705974398263431),(1023,12876304794493026664514),(1024,15200680120022714261529),(1025,14942340130748496445506),(1026,9187586561773334364313),(1027,1842030525603495980),(1032,972894631460675720),(1033,562996686222671901),(1035,9002984003701568995476),(1036,19647332235247982129479712),(1038,136903559659584),(1041,3547447),(1042,27381252195),(1043,756685010740740136),(1044,117268165960611931365933084),(1045,73752592536779443454517405),(1047,80273342496875),(1053,3547457),(1054,314468205850118609733897420808),(1055,1540340480477945881),(1056,435579043897361968613270922097335309008913),(1057,3252585),(1058,252563344724350999821138575364),(1059,990909029500231833),(1060,4686036011752367030332),(1061,3449161),(1062,3481929),(1063,11806479192864883712025),(1064,1878068121400131634),(1065,274854729019115366590001463342),(1066,14610298737421724516418),(1067,9187469458837173674137),(1068,3318109),(1069,900800198816596040),(1070,954843394345042004),(1071,1040453574143418569),(1074,19647258394216945212899336),(1075,1720444885033214017),(1076,1787965337157812228),(1078,828761849185149061),(1080,12544222866021097578525),(1081,12654934865557425012774),(1082,257522661221316976362240917526),(1084,64987179116064012466552977),(1085,20605184100368234344513846969725632540),(1086,864771401797632064),(1088,1134987379439861884),(1092,29319845686888028388589600),(1093,1143994578694602878),(1095,963850593599782998),(1096,1035908187637710950),(1097,684627416702812184),(1098,13245230641827243393032),(1100,12544348966810663952413),(1101,3481959),(1102,65289410679057909577621637),(1105,1008886589873487968),(1112,1441205211435089980),(1113,810728206269186100),(1115,1837529677708247086),(1116,657604719426961424),(1117,1860053722890649650),(1118,1121520564177281160),(1119,940899719710366487994025615420),(1120,1040455222470844551),(1121,1134992872366907445),(1122,1108016365787996358),(1123,123709353959560),(1124,136354073264332),(1126,9187586561773334438041),(1127,123708548259973),(1131,9003002018649834406089),(1132,170430141308978),(1139,188570405322774),(1140,756683907134595081),(1142,990910129817165977),(1143,12618144956902162350105),(1151,175928370536496),(1156,120960709206217),(1157,76169411014207791055470740),(1164,170428463538214),(1168,810733703222796349),(1172,9076798003793396162710),(1173,828761848581095571),(1179,13209409045030117236743),(1184,968391031027835033),(1187,1099008067021463748),(1189,8302007721203017785480),(1190,170430141308981),(1191,4685896380921659506710),(1192,1643872141999194156),(1194,37783433305411992103944221),(1196,11843278096073809510436),(1197,262468981064678267941168398340),(1198,11806353092076257017881),(1199,1121518367436087446),(1201,19647332235236435579551764),(1203,3800466176181677662233),(1205,6198795141428650868776),(1208,27808430103891370167140360),(1215,1000352269719158943043914375200),(1221,3579051193653321211912),(1227,9335043411426850447508),(1232,4612100396326377136148),(1239,12130544221903226470881691335905116169),(1243,8560239617486827618436),(1244,1787965337627713540),(1245,117111478493331),(1246,1720444883154198590),(1247,65289410679057909309161607),(1248,10330320812410021150725),(1250,1585320401323122720),(1251,604180331256179953477579325604),(1252,38388006895683750760792096),(1253,139103792021700),(1254,1711436585126027349),(1255,4685909893919564873760),(1257,136349240836228),(1259,170428463235091),(1261,170428463259667),(1267,1720444884026400827),(1275,122406174390860263425384454),(1282,68010268698602296885641361),(1288,2150098843603384418182525842767876),(1293,130857387614409),(1298,10330568516986596392967),(1300,15089828501747556081668),(1302,1711436585125765173),(1306,175926223011869),(1307,97020982960991158001016894),(1308,12618036870511105556559),(1309,626473226892776360596723966005),(1310,13023869716791220813832),(1311,2892057),(1312,6936804533563372576901),(1313,1720444885033271358),(1314,210015244755038),(1315,1540282755446382614),(1316,114860497212369227316109380),(1317,1396172513494843433),(1318,1265563178176659478),(1319,28412966809682178847457288),(1320,436896997308571656),(1321,12987070831177568067609),(1322,1387155418501259289),(1323,9408812373322977894601),(1324,3383639),(1325,255044061059611549399232200712),(1326,3383607),(1327,2547993),(1328,2287634973514098982932),(1329,3136225744846726570006),(1330,210015244755041),(1331,3416445),(1332,37782916796576829731733536),(1333,37783433354953239219109920),(1334,7564052382712138514580),(1335,1044959372659425413),(1336,1261055726567235604),(1337,28412966877236173258014740),(1338,1265563178176757782),(1339,1589840493758890006),(1340,1544804497485185046),(1341,9150274186628532019249),(1342,1540282755446104086),(1343,96718677692073663508422681),(1344,1531274456680013844),(1345,9408839395470833500310),(1346,292754868647698440),(1347,170432825442329),(1348,3383679),(1349,3137917),(1350,571992889354297352),(1351,69824827531326),(1352,7969952822025367494789),(1353,11363464594523139842073),(1354,1589822351347335190),(1355,75264709168100798149075113),(1356,136897519943744),(1357,977386677893398592),(1358,119302649348120),(1359,119303454654488),(1360,8117540287063797440665),(1361,7563957791726800871560),(1362,3121473),(1363,1589840495839526974),(1364,89464347903039054343880729),(1365,1144053410284159040),(1366,1724931989905735712),(1367,101715093651496),(1368,3449141),(1369,3416405),(1370,29319919527918515347783700),(1371,1139544861714432196),(1372,9003074081740625051817),(1373,29319919527919614859722784),(1374,74357498236005668642955430),(1375,3514721),(1376,12986944723789992796192),(1377,1445708813008764960),(1378,1391648023146627120),(1379,15827743316089871400992),(1380,1878030185027371028),(1381,1040449724912705683),(1382,101709120864280),(1383,3449173),(1384,115465033918161135642271766),(1385,139654687866944),(1386,1927609368179343420),(1387,12618969110132251762695),(1388,1139528917520589001),(1389,8191327264457543041159),(1390,1720444884831944769),(1391,3137857),(1392,2629943),(1393,8781695128561727701157),(1394,136903425769556),(1395,689132662241525788),(1396,9113790554088039424148),(1397,7969952819276588228756),(1398,227053312294950),(1399,1387155418031357977),(1400,136905774579798),(1401,73753072152125359902728340),(1402,16980549716),(1403,9371635122109512581172),(1404,7859141737249454194841),(1405,262470492037476332793191841836),(1406,1441221706257014832),(1407,9002857885867424587923),(1408,9002970478057333629075),(1409,175926222913568),(1410,75264709168092001049444521),(1411,7933005284632488460420),(1412,1144037465621381325),(1413,130881457452319483045068838),(1414,38388006895683750760939552),(1415,1391681012522254396),(1416,9076770979996205637767),(1417,3416373),(1418,1535760461839237140),(1419,25692699239112873404039188),(1420,119307279974472),(1421,29319587432472643843104788),(1422,3514709),(1423,9297843613625530097688),(1424,1044936279962443912),(1425,8634089654623218638983),(1426,3383655),(1427,8117540287063797440645),(1428,15384967400829044949012),(1429,1819512527466643500),(1430,1008908031625003048),(1431,136903425425472),(1432,115465033918152339079282710),(1433,1855518784765788192),(1434,703187724824897537175839735820),(1435,1711436584052031539),(1436,4611978786491584528416),(1437,3121461),(1438,37783433305389451108917273),(1439,14020097521897922011165),(1440,10330415389651463372805),(1441,1139528917520195737),(1442,8523538517),(1443,37783433305389451108974621),(1444,972894631594893460),(1445,12544348966810663755796),(1446,163423802254450953630540414980),(1447,136903559987286),(1448,96723253011536644953047072),(1449,1265547233580154912),(1450,1099005867594719269),(1451,1585320401457348673),(1452,9002984002601855647877),(1453,1099005867595538637),(1454,9187433413538822389784),(1455,1121531562716496056),(1456,1265559329550417942),(1457,170428664692761),(1458,68009493773195773224362132),(1459,4685765761686709780512),(1460,3449175),(1461,4612235510912603635741),(1462,572025878662881333),(1463,65288783381671362859958405),(1464,2629929),(1465,1139538264241578148),(1466,136904701427878),(1467,74357940935341590908985522),(1468,8560262140434176311432),(1469,136899399237656),(1470,3137879),(1471,257520848090832965900827885576),(1472,1387154318989631508),(1473,257520848017045989606123896840),(1474,257520848090832965900962103304),(1475,3449143),(1476,3137847),(1477,4686022485557972975654),(1478,109413085282471),(1479,12987079838376621940768),(1480,421967749342159461738097653846165642330116),(1481,95668719894569),(1482,1878069772278267964),(1483,3449129),(1484,1720444885033271361),(1485,15385147574503235821645),(1486,1711498158918287420),(1487,37783433305411993916112928),(1488,227052506890262),(1489,169328817643556),(1490,1878069772278399036),(1491,7748752081750438496603893685411872),(1492,15385147558008749203476),(1493,14021056788617746849869),(1494,170428463489062),(1495,108205022536460922799185993),(1496,38387896215219308503482400),(1497,572024229395562561),(1498,1585320401255964704),(1499,572025878663102544),(1500,170428664815654),(1501,3121495),(1502,3514711),(1503,1400667318371532822),(1504,262470492037476336092465086468),(1505,572025878662783005),(1506,1711437685778513980),(1507,572025878662758438),(1508,810740302977540228),(1509,1589806406750928928),(1510,29319919527907518889558048),(1511,1531305793096949828),(1512,37783433354950489835978772),(1513,1540282755446382662),(1514,9187586561773334241433),(1515,19647332235247982129446932),(1516,1544788004811014176),(1517,75264709168100797142466713),(1518,1400671166997774358),(1519,1148555905367113890),(1520,37783433354935644885319712),(1521,9187383865151929393300),(1522,3210102802481169088534),(1523,3468379744108309430294),(1524,74357239914028594649227462),(1525,572025878662783014),(1526,810733700538114069),(1527,1585381974309830688),(1528,37782326446705681365180436),(1529,4949482415779595903190437416574996),(1530,114860497212360430753120276),(1531,6973441285742551375964),(1532,108210298332288151586324518),(1533,1261025489527668755),(1534,1121526065158439108),(1535,11806208974137992675345),(1536,127556503052325),(1537,9187586561773535666329),(1538,9076811514592278274246),(1539,1585336894333091872),(1540,7707919818837267143798028155961436),(1541,3468402264857574031380),(1542,10330361346455935041553),(1543,1445724207111176252),(1544,74357940935341591244529842),(1545,4612100396326712680473),(1546,1112492474403037348),(1547,1071984268623085677),(1548,9187577554024458166456),(1549,7969822193993922060423),(1550,31133234447846165530722324),(1551,15385147574503101579341),(1552,32947139699609123953328172),(1553,8634116660276118233255),(1554,1711498158918287452),(1555,604180027954741832651149353093),(1556,257506036793998641153001570312),(1557,1261054627055607827),(1558,210015244755031),(1559,136901278285876),(1560,136904701575352),(1561,6936804533563037032601),(1562,9076843046387409543207),(1563,8633927506343123763357),(1564,9371594577066536345673),(1565,1711436584052219964),(1566,114860497212360430753185852),(1567,15385147558010427047996),(1568,139654687867004),(1569,16711139452),(1570,1540347076876484630),(1571,1139544861714432164),(1572,2531609),(1573,9002839869819446468756),(1574,1535745066797285396),(1575,572003885477265433),(1576,1860056471401144342),(1577,1860056471401144358),(1578,2287567419519688425480),(1579,572010484694687769),(1580,69827377684565),(1581,66497856775238581375606917),(1582,1878051627853185044),(1583,9335178535359059820717),(1584,45641635600347819841929248),(1585,7969952822025031950489),(1586,1396172513494769689),(1587,846777897163235461),(1588,27808430166941764950343700),(1589,864776896871931929),(1590,1720444882952634419),(1591,2793753),(1592,107764153352301),(1593,12544222866021097775172),(1594,841874186793285181288087199826),(1595,9076843046387410083975),(1596,314466089898014508338383159316),(1597,1022420481855627428),(1598,1022418282630906004),(1599,9408956492909435797708),(1600,9408911461862038323366),(1601,9408852906269715513494),(1602,127008023036070),(1603,99135754491495030840434705),(1604,9298023808193663434908),(1605,38387453479834795660148768),(1606,70126220906302428157116551),(1607,9408852906269715611798),(1608,8301827554674377588872),(1609,4686035992509906690070),(1610,170429872848918),(1611,73752444949314401467441285),(1612,1720444885033402430),(1613,3394583749617892139028),(1614,981897982156210240),(1615,1720545490481061935),(1616,1396143375027191815),(1617,1144034165945630846),(1618,1261030437799796743),(1619,10330505466592283009046),(1620,170432825565209),(1621,14130629332913497522198),(1622,12987070831176964505632),(1623,208924121587772),(1624,208915598762076),(1625,990910679572783237),(1626,1711436584052072507),(1627,1720444884831576111),(1628,140203236450505),(1629,1720444882952527919),(1630,2720990398430949246601245379840721467725783048),(1631,1139542110049312935),(1632,11806479192865823432736),(1633,334876068736615116461166612390952561721492),(1634,170427591024662),(1635,940931148534558564588571697184),(1636,10330559509787811454981),(1637,1585320400517718048),(1638,869298644079050780),(1639,1008926177124515936),(1640,168797668150216573936684183442075429158916),(1641,210015244607582),(1642,519972560299795235629690440237428496515116),(1643,10551960975468025610262),(1644,13208422760010325221414),(1645,1860038328989302806),(1646,9003002018100078477460),(1647,8560194582591139094664),(1648,115465402853049207104331808),(1649,11806488233050628382752),(1650,108312969494662),(1651,10330505466592283009044),(1652,1441220604597854240),(1653,89464347758918367367462917),(1654,114861382656092461955907628),(1655,1148555359436914878),(1656,1040449725718405270),(1657,76170185763930494244798588),(1658,115465402853036562720612384),(1659,8117535783463230546077),(1660,14093884496543492988990),(1661,1441187618108071968),(1662,1720444884026376251),(1663,5111771402567281864138860839272596),(1664,579421832775745762476176982148),(1665,1117003217700716560),(1666,14905446628855839596585),(1667,981902380337037398),(1668,257511175503540295367743766536),(1669,1711471770773463132),(1670,136353469243408),(1671,972894630990749843),(1672,9408956488511255027847),(1673,1724914395572043808),(1674,1531274456948449348),(1675,2398355975300804935697),(1676,1445673074249859080),(1677,1589840494832894014),(1678,1139547059999326365),(1679,1860056473280430142),(1680,10920940922624901677064),(1681,62871780364736985262334088),(1682,571978045544669192),(1683,8523368657784785150088),(1684,136354073288905),(1685,170982581968993),(1686,572025878662660121),(1687,1144052852139499615),(1688,1860157076916592705),(1689,119996218156275477900427289),(1690,38388006895683750760775712),(1691,8634058124478226407589),(1692,2941239),(1693,122408425186410819356295234),(1694,154485544763414),(1695,119688342092277903713206338),(1696,815235655193903188),(1697,1400689310483333182),(1698,77078245480477032680317118),(1699,12987070831177568526368),(1700,12987070831176427241489),(1701,12987070831177568362525),(1702,9076798001593969074199),(1703,959366236432547868),(1704,999917878961578119),(1705,7859209291242790887558),(1706,70125667499476617243271303),(1707,8560262138234951311495),(1708,8560262142083443769477),(1709,7969952820925856006280),(1710,31132238211055851418157078),(1711,73752444949314404689027219),(1712,130868618329269356206637097),(1713,1711471770639106140),(1714,1144052860663341242),(1715,69823657410009289765077124),(1716,38387896273767753061204000),(1717,1720444885033402462),(1718,114852565098906733662429217),(1719,66498484090639526938181777),(1720,572017632325673008),(1721,423374102456385561),(1722,170428664791065),(1723,1396172513696170031),(1724,421967749342159459622477478531062644752388),(1725,1148538315999994054),(1726,9408961004756541432034),(1727,14020088513050138124341),(1728,12986944728737324933137),(1729,106389051217826614702506001),(1730,981901280825409620),(1731,65289410679069454651039877),(1732,1035941177416278183),(1733,1540298698834763798),(1734,29319919527919614859411478),(1735,1724948484660625468),(1736,38388006895683748747452445),(1737,37782510954696409440813088),(1738,1121531563521802424),(1739,980480550969046753614878007362),(1740,9187586568371612352696),(1741,63778253305456582278062212),(1742,1121531561642631352),(1743,4990042280206309504225034221305990),(1744,7969822190145161560199),(1745,73753035168549275071447188),(1746,135805256892580),(1747,9003002020299101733012),(1748,1099005867595309229),(1749,9187550532977523703905),(1750,1099008067021627556),(1751,136905037242564),(1752,136904700698693),(1753,9076770979996407218326),(1754,1013430876733325513),(1755,1121517267790143636),(1756,136905171460193),(1757,38388006895667805694607398),(1758,136903627710648),(1759,15053034108739421585474),(1760,9003024538847128756372),(1761,29319919527921814218211350),(1762,4612122917624860639254),(1763,114859759342597481028755488),(1764,1540278906820018201),(1765,9224480056519031406770),(1766,1126036811544150194),(1767,846779546632364201),(1768,169328817643540),(1769,9003002018649834406021),(1770,9187469459386929922181),(1771,38388006873149807557582873),(1772,12986944727638283100185),(1773,73751743860435318383739014),(1774,10330613566177009647636),(1775,12655038445049581412374),(1776,9408911461862038323398),(1777,9187523500931043066009),(1778,1148545463832068262),(1779,1535760461839351828),(1780,3579082729299630071830),(1781,436899747228958749),(1782,8117540287063193264261),(1783,73753182904654541010337960),(1784,74357719601440902302261449),(1785,9408884439714182586569),(1786,846776247090618516),(1787,11363577191111095369757),(1788,8523368657784919343254),(1789,1067452079008948356),(1790,8191327264457945718919),(1791,869298094323605652),(1792,8523413693780588822662),(1793,9335178530960543547549),(1794,9187586568369598701721),(1795,9076770979996205965462),(1796,9150490364358582894632),(1797,4685909895569302102041),(1798,8117414155483744403489),(1799,9187325324955051303060),(1800,9002984002601856114836),(1801,123314344747336099095494722),(1802,9334917296341484306460),(1803,2398355985747843219478),(1804,37781330218939061262090262),(1805,1585320401457348633),(1806,11806208975237504303121),(1807,562985691106295840),(1808,15680200877151237996552),(1809,1878068121400131637),(1810,8560118008751278293128),(1811,1121518367436087431),(1812,38388006954232195318513696),(1813,38388006954232195318456352),(1814,5132053815798301307210009802981533),(1815,10330505461644010897425),(1816,1950128462002274342),(1817,38387195238940657773453353),(1818,14093884498192760496193),(1819,1441221704109490201),(1820,8560262141533687939208),(1821,70126220906298579530875015),(1822,1130525566757953671),(1823,127008022798471),(1824,68010268698602297154412704),(1825,15385147560759206117436),(1826,119311306506264),(1827,175926223011865),(1828,968373436022988947),(1829,9003002018649833898131),(1830,227057674985566),(1831,1099005867930976420),(1832,8560262144832692625606),(1833,981897982155882520),(1834,1396185707835727894),(1835,238048629800985),(1836,75264709168100248393285801),(1837,1860038328989499417),(1838,9187532518028184461480),(1839,38387453493361538668937248),(1840,170434436251698),(1841,4686036001307006148633),(1842,124259109773476),(1843,15385147558008279416877),(1844,115465033918153988346724374),(1845,115465033918153988346748950),(1846,423386199433396277),(1847,9187437930889862357145),(1848,1441187619047702557),(1849,1261061223655587860),(1850,9002961468658854166676),(1851,7822338331541218173093),(1852,2693517391279912386585),(1853,118211795820692),(1854,1044952225699930276),(1855,8523409192380991725769),(1856,1121523315238174873),(1857,1121523315238150297),(1858,572024229797994543),(1859,1067469673342738564),(1860,4949482415779596011278479754231893),(1861,572025878663045200),(1862,959367887847760019),(1863,14093884498193632993367),(1864,12544348973408069525524),(1865,73753035303672658330419332),(1866,12986944727637813362705),(1867,106115422920873),(1868,959382182840967316),(1869,1076477972109123718),(1870,4990047236500344315685013342699654),(1871,990909030104375444),(1872,1932097572630618137),(1873,1121523315103957145),(1874,140204444541154),(1875,65289410611503914898604180),(1876,262463237744553761983627837444),(1877,1585381974309847072),(1878,136905037242437),(1879,1945624866401779772),(1880,170432825843750),(1881,228702781145113),(1882,4612122914324513988628),(1883,1108016365720846502),(1884,995412079304810661),(1885,1261055726097432584),(1886,12617996332616565071891),(1887,12618036865013211799574),(1888,65289927187903518518485139),(1889,1022438075987951764),(1890,1261055728781828104),(1891,1585320401457225760),(1892,1121515609998917656),(1893,136903425753172),(1894,1116979029519540358),(1895,9298059812248247607377),(1896,1071984268623061157),(1897,262470492037476332790507159556),(1898,122113314174702019414401056),(1899,4949373464363045048728027246149656),(1900,67103352950413652806238343),(1901,119687567288493311217205314),(1902,170978420686877),(1903,292766964483596310),(1904,17614096571487847391846150224063021060),(1905,12987070831177568526401),(1906,990909029500002437),(1907,1396163717401845785),(1908,9076870068535266394247),(1909,7969822190145161552008),(1910,1396172513494868009),(1911,1950115267661439017),(1912,9187577556773975433380),(1913,1261021641035620360),(1914,10330559516384411435016),(1915,11806353092076256960529),(1916,1139540463667921060),(1917,1860038328989302809),(1918,119989023840511190087385094),(1920,5050909320894186727920939218616524),(1922,15385134050510213890067),(1923,1121523315305357465),(1924,9002826357370357186621),(1927,4685909891719535009814),(1929,9002857885867424645267),(1931,15089914069593136472110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2579245,get4 s2579245 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2579245 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x385277fc10901b1 0xea43b44e15871a 0xf241a681ae9e07 0xaf468280ad0742) (w 0x92c103824c815b 0x8c21b8bc0835f 0x160c299815f0952 0x143c2888489148e)) (q (w 0xdb4181420789e2 0x1cec5cd846a869b 0x116a21bc5f10bea 0x2202785c67309ce) (w 0xc8445d4f0d810e 0x37963368de48643 0x3c461f7840b1da5 0xed2675c01f19d5))) (q (q (w 0x8040f743b58e86 0xd243b541ef85ce 0x189c6f047438e86 0x215278ac6690d8a) (w 0x18d278cc5b10b42 0x110a78dc6ab0cfe 0xc4a1d0c3a10756 0x104478843ab8662)) (q (w 0xd45e44f1187da 0x3c761b583c69793 0x3ada78fc1410a65 0x3ade39486270d8a) (w 0x18c278fc4111e3d 0x4f44eb4f218cd2 0x3c8e35a821693af 0x6560ca81910791)))) (q (q (q (w 0xa0a790c6271e41 0x9641c3428384b2 0x30de12c8c36870f 0xe4a1c0c2590701) (w 0x964006439384b2 0x4e12c8012801b 0xb3a00bc259002d 0x96468042cf84b2)) (q (w 0x2c8e12c8b229a03 0xb2a25ac2590969 0x96472e42cb84b2 0x38b612c8e2c9cbb) (w 0x308a69bc2591a6d 0x34459425984b2 0x3c961d28b2a9847 0x378633686c51bc1))) (q (q (w 0x2bea414c7a91051 0x5c4404f278762 0x5c00988909e53 0x31c43ad4f2b801a) (w 0x368a638c3610632 0x3cb610786810e3e 0x308a797c38b1279 0x18ca611c0170026)) (q (w 0x3cc6340820b0d5e 0xc4a799c7831309 0xc6a638c71f18e2 0x18d438486a31ac6) (w 0x23c1344d638c6e 0x1bbc5744f35880e 0xfe051803e95d3 0x1eba79bc36f0eb5))))) (q (q (q (q (w 0x1b9417e40e581ca 0x368e3438da29e73 0x3ca2727c66f1c9d 0x3a9a794c00d0026) (w 0xa141e34ea78ade 0x2caa102c2fd040a 0x248a79dc36306d6 0x7845b24f3d86ea)) (q (w 0x244c079899296cb 0x3ce679c87589e7f 0x252e2b7809b1295 0x3d060fd81f70631) (w 0x2fb447e80f91209 0x3d0e1078e4e97db 0x3d1e1f58f458e3e 0xa0a7a4c06702c1))) (q (q (w 0x627a5c2cd05ae 0x3d3600680170026 0x224a6d1c20f1b45 0x3d3e47e81090236) (w 0x3b1c51484a308d5 0x5540788617171e 0x2e72251c3dd0bce 0x9a25cec63306c2)) (q (w 0x83c74b86870596 0x3d4e34082669ea3 0x1eba770c3ef1dc1 0x2e727aac0e101e2) (w 0x2e7638f831318fa 0x3d5e117866f04c9 0xf1a7acc28d05f9 0x4445b24f5b996e)))) (q (q (q (w 0x3a7674e865896cb 0x3d7649c80ed1235 0x3d7e0f0857102ed 0x3d8649e80ed123d) (w 0x3d8e27881271925 0x2afc52384a30a5d 0x20a2251c4f1177a 0xd24157852f851e)) (q (w 0x290c6b587590eaa 0x99a7b2c73b0b4e 0x13c46494f678dba 0x6e00d863a9927) (w 0x1b86370862317e5 0x143c55988850bb5 0x3d927b4c5a70bb7 0x237c3ac8b99031e))) (q (q (w 0x36344378bbd14ce 0x179c2d38c0b148e 0x19520c7c73b09e2 0x16f44644f658d92) (w 0x14446378a709ed7 0x10e430c4f6d89e2 0x10e609c81d91b92 0x372274ac1db1d29)) (q (w 0x7246c6487390e6 0x3dc60a18f6f8bd2 0x31360e68c4d1695 0x3dce2f38ddf148d) (w 0x13c47bac1c31b19 0xb3479a4f779236 0x3cb461b86330932 0x2d94088831318fa)))))) (q (q (q (q (q (w 0x2d96340820f0e3e 0x7542078d0313d1 0xe9c0328c5510ea 0x98410c8259143a) (w 0xe0c1c882cd04d2 0x3cb64b08239186e 0x98479ac05713a5 0x29047a5810904d2)) (q (w 0x246c7968dcf0626 0x83c4b0868116ca 0x3de662c8a309e5b 0x1f547bdcbbd040d) (w 0x3df640d88211566 0x14242d98f2d1271 0x27a2796ca1309e2 0x18c50e840f1296))) (q (q (w 0x29641328f570a66 0x31d44e98863010a 0x1a045b2890b022a 0x83c4b084f10a12) (w 0x252e1e1865b0ea6 0x299c61f83eb18e1 0x391c4b1883301b6 0x83c1b083a70382)) (q (w 0x7046344b659236 0x246c5b2831301b6 0x83c2788f2d1296 0x7ca4a5c1431426) (w 0x252e4a581f38286 0x24e23c2c7851ef1 0x284c2d387cb1bd2 0x3d423e5c4f10f0a)))) (q (q (q (w 0x29044b082391c12 0x83c1c583130212 0x18e4179812496cb 0xd841898c7b062a) (w 0x14245e887590d46 0x17a47bb41258e3e 0x1f2c3c28a130b4e 0x1f2e0a1894b1362)) (q (w 0x28c24a5c78d145d 0xb9418a4bd18eee 0x30ce1ca8c3298e3 0x30cc49c85a91bd1) (w 0x28c263ac20f09e2 0x28bc7b98de98eea 0x97c04088f69e5b 0x27a44e9822b1b02))) (q (q (w 0x1ad45b28a410506 0x16a444187631272 0x291c7bb8a590b32 0x3a5c4b082cb1236) (w 0xe3418a82f30e0a 0x26c42f4820f0e3e 0x252c5098c751e5a 0x2dcc141425f945e)) (q (w 0x1f2c0a1825e8597 0x373c63d82ca84bf 0x99413482b10726 0x7341d489628597) (w 0x2d963458e248f97 0x9a45b9c0851115 0x31d6345877b1e96 0x373e3ca83751369))))) (q (q (q (q (w 0x389604780851101 0xbcc63a808f16c9 0xc4c18c8c370706 0x83c38a81111e82) (w 0xe6a5b2c25f18b2 0x18cc178829d0f2a 0x1c546fa8c7d0632 0x18ca14ec20f0d0a)) (q (w 0x1bec7494c759d0e 0x1c5428486850646 0x103c31186489d27 0x2c945068219117a) (w 0x2144318f5704ca 0x278449888a31696 0x28825a5c68509e2 0x2147ab8265175e))) (q (q (w 0x1b843bd89ed1116 0x169c2878863164a 0x3a4c3428c591696 0xa7406d8105022a) (w 0x97c5b2871509e2 0x30dc18946e1841e 0x1bec45e4b4b8222 0xc8e342832316cb)) (q (w 0x2c9432486231179 0x28542d4850f10c6 0x3d5c50f840f0646 0xa7406d81151102) (w 0x8641588b4b1276 0x196c712826904ca 0x25944f58685041e 0xa7612f84f10dc2)))) (q (q (q (w 0xa74702809b16c9 0xb2a14ec25f0e2a 0x1a5a165c20f1642 0xb2c047808507d2) (w 0x1424342820f0cb6 0xc8e14e825f0e2a 0xc8c347809b0595 0xc9a14ec25f053a)) (q (w 0x7347b643239036 0x1c9472c469781da 0x18cc01d8e868dc3 0x1bfc18c8b218c6e) (w 0x1e4c2bb4b658df6 0x83c5b28737175f 0x1c5429585090d0a 0x21d272cc29d04be))) (q (q (w 0xa0a43ac415044e 0xc5c18982f10412 0x2b5c0b04e87986e 0x3d2e2d38c689d27) (w 0x299c28780db1739 0x179c52188db1566 0x169c27883a90e76 0x31f422c88bc973b)) (q (w 0x1c5439b820f1b46 0x2e745bd44598d1e 0x83c347891d1226 0x1bfc22c4b9d8f26) (w 0x116610787150632 0x8ac1948c3718e1 0x228c04482650432 0x313449881090236))))))) (q (q (q (q (q (q (w 0x28544ab81391efa 0x313606d800109e2 0x28ca638c09911f1 0x3dcc7a58f578ef6) (w 0x2e7462681d90272 0x83c347871509e2 0x2e7622c80db0f26 0x1cec46981090249)) (q (w 0x24c48f8b1d1126 0x3d443bf850f0112 0x247448989070b4e 0x36c3c9820f1202) (w 0x72c0ad412588b2 0x23d408489310b66 0x22404980991146 0x26a409c8f5100ca))) (q (q (w 0x36c2788a1512ae 0x2bfc0448880989b 0x333449d8f511482 0x169c2d489651366) (w 0x3d440eb8c70999b 0x179c4b289b31b1a 0x63e09c84f1031e 0x2640ad81d711f5)) (q (w 0x25a44da8f5100ca 0x333409c818f0ef6 0x36c5ce8125189a 0x1c54278879308b2) (w 0x49612f8e59053a 0x244c2f385a91799 0x3d3c48383a903a2 0x238c4958361071a)))) (q (q (q (w 0x83c48f88931dae 0x24c43e589a882b7 0x36c0848361071a 0x4e4179892b062a) (w 0x63e1078a171146 0x3d046d1892b07c5 0x222c084893c88b3 0x37aa3e5c1391ee6)) (q (w 0x1f2e27887cb0b52 0x38544938aff10f9 0x1e2e38a85a90f16 0x22e247dc38d1e25) (w 0x75c70a88e515fe 0x23ec44548b9839e 0x22e46c685e7136a 0x11643e5878b0272))) (q (q (w 0x2643c4815b031e 0xb2c3b980890126 0x3964347820f024a 0xa7412f871509e2) (w 0x16f42e58016824b 0x266c62c8c2e82b7 0x276a0c7c1251332 0x21d443b8ee11046)) (q (w 0x97e09c84f11d7e 0x266214ec5e91ee9 0x4940c782cb8f0e 0x63e4698754824b) (w 0x116678f806b0f59 0x1e2e48d81391925 0x1e2c3d6c7811461 0x284c19b832f1362))))) (q (q (q (q (w 0x340c131478b866e 0xf241e381d50576 0x2d4c0b047cb8472 0x97c7a18a1c90eb) (w 0x1b94604425f87d6 0x3c243e548b985ca 0xcac193821905ca 0x358a3e5c83b1046)) (q (w 0x21ac46a850d07d6 0x1a1c107871f0f96 0x296444284388f97 0x21ac4318ab30fae) (w 0x10e412f850c8873 0x371438f87cb13d2 0x36342f28f4b01b6 0x169c09c84f103b2))) (q (q (w 0x143422c8ee084bf 0x7646c685e50872 0x211221cc13909e2 0x22e46e38ad71af2) (w 0x296446981611b92 0x2c7441d88230fae 0x116609c886b10c6 0x122c3848f0914d1)) (q (w 0xfac5e086370906 0x27a434384590a1a 0x97c1cf83a50872 0x36c07080f10bca) (w 0x169c6e28f4b1b1a 0x4278878b03b2 0x246c09c832f1362 0x97e107871f066e)))) (q (q (q (w 0x284a21cc94b1425 0x1dd451744598f1a 0x3cb23e5ca310f17 0x97c48d84390272) (w 0x2abc19783371362 0x267212fc239024a 0x264c09c877d1926 0x1e244cd44399332)) (q (w 0x241419e89870872 0x264c11c8125155e 0x266a21cc25f1332 0x3dcc4ce85a70ee6) (w 0x4e419e89870872 0x8e40928aaf120a 0x13c414e825f1332 0x2abc48281390872))) (q (q (w 0x49612f8239024a 0x18d212fc5cb1ed5 0x2c8221cc6ad07ea 0x3a923c4cdff18f6) (w 0x9647b248b98c4e 0x2df45e948fb8506 0x24ae2fa840b1732 0x5925a9c3ad1eb5)) (q (w 0x7040ae4b7d81b6 0x2f06035815e973b 0x118423284b30861 0x313635c86569813) (w 0x31c609c8f7d1dcd 0x3e45f181e11279 0xff431a4ccd81b6 0xbfa6b1c6870422)))))) (q (q (q (q (q (w 0x3c7c1024da394fa 0x29745898bbd1062 0xe9c073881b1042 0xb9c278816511b2) (w 0x20ec3de82049bd7 0x8e46f589e89bff 0x3856092836f13a2 0xbfc312893703e1)) (q (w 0x2e6c44d8bbd1006 0x17c4589843710a2 0x206c40f88210bea 0x1cec1d48327129e) (w 0x1eb4173836f09e2 0x28bc09289d1024e 0x7845be8ea6886f 0xb9c409893906de))) (q (q (w 0x1f5458e82068be3 0x81e407881514b2 0x2146079862594aa 0xdbc4e885f11236) (w 0x28bc70a84370286 0x37ac4f64437824a 0xdbc11c8f6313b2 0x33340b245f1824a)) (q (w 0x24dc428891e926f 0x49c2f880011ec6 0x324a2f8c12506de 0x2dcc0bd48518286) (w 0x3d7c0f0810f0206 0x189249bc3410ae2 0x24dc48f80f30272 0x21441738813127a)))) (q (q (q (w 0x4941b785f10002 0x2a3a2f8c4370efa 0x1df42f88a330752 0x169c7b84437886e) (w 0x13c45178a130be3 0x2eec5234625886e 0x2d5a428c5e7178a 0x31240ae49378bd2)) (q (w 0x38146f589e0929f 0x8e462c8a170e46 0x2a3e092836f0e22 0x244c17f8139040d) (w 0xbe41738a8f1e7e 0x4941b78625086e 0xac411b42078002 0x2a3e10c83288c4b))) (q (q (w 0x81a5b9c4f11ee1 0x39b2103c4f10be2 0x28542f8c5e9074e 0x81e0928207086e) (w 0x26c221bc1431ee5 0x26d23c2ca130f0a 0x1e5c3be8b7d98b2 0x1dfc62c8a169777)) (q (w 0x81c3c28bbb1352 0x16c42d08afa8f0b 0x324e3428b5e9777 0x81c3c28a99145d) (w 0x290c1b0839c8f0b 0x299c46f8acd0eb2 0x6dc4378bbd01e6 0x36345238c0b05ba))))) (q (q (q (q (w 0x8e4278873b0bce 0xe7651785a71362 0xe74666c7831461 0x1e1410389b1024e) (w 0x36c2ba439d824a 0x17a46c68c0b036e 0x181c278852b0a12 0xe743c28a2f0b4e)) (q (w 0x246c1038239159a 0x3cc2ed439d8286 0x169c09284f1073a 0x1aa21cec785145e) (w 0x2df44d9457592a2 0x81e1ce877b040e 0x1e1607984f11ed1 0x81e1ce8795040d))) (q (q (w 0xe765e28a8b1c69 0x5924a8cd190791 0x4e4634416586de 0x1f3452e894c96fb) (w 0x3cc09981c102ba 0x7041d38a629a33 0x7dc0fc826094c7 0x10542098ed29bd7)) (q (w 0x31362048c4c9c2b 0x1de43bb85f11425 0x1d4c0928b451462 0x2d145184125840e) (w 0x1dde4738a468be3 0x239e113841517c9 0x49272cc39f1e49 0x572092c2070f0e)))) (q (q (q (w 0x4cc5ce42078f9a 0x7be10181ee973b 0x1dda473c14511cd 0x10445f247778776) (w 0x13446434e6d843e 0x3a6e74d82b6990f 0x29ca606c1d71819 0x2dd2539c1330386)) (q (w 0x3b82753c4090432 0x17dc3bb43db87b6 0x3cc2f48a728eef 0x3afe363865694e7) (w 0x1dda769c1ef0601 0x18da3bbc2e70286 0x3b5e38b86311e46 0x18da770c08713a5))) (q (q (w 0x1962784c3fd042a 0x1c5c6234f1380be 0xff41088e4e988f 0x3c7e62483029c9f) (w 0x1e26197820f0f11 0x328a75fc41b1d7d 0x3b82791c6c50d8e 0x1b1c6f84ee18122)) (q (w 0x3c9656f8c6c9be3 0x3cb61d48b670792 0x18ca7a1c1cd1261 0x1d8a6f7cdef0526) (w 0x31322e1c7470b86 0x1e1c4c04c4d8432 0x38ce2078e329eb7 0x36b27afc2190cad)))))))) (q (q (q (q (q (q (q (w 0x18ec79d4dad8cd2 0x7be0f782fc9ec7 0x3b5a7b4c06902c1 0xb9c6fb4f6b880e) (w 0x3db61d7876c9bef 0xbf27bace5b0f99 0x43c62d4f778402 0x3c967928bd698b7)) (q (w 0x35e06b85930a0d 0x2a245898c6d05fd 0xebc1e388311066 0xea456282fe8b27) (w 0x1fc4e94ac585ce 0x39b60a28e6c9ef3 0x10e273fc5551cfd 0x19cc75f44398cfe))) (q (q (w 0x3c2638f8f089d7f 0x256a6f8c6731be1 0x407e43df87be 0x1bb62a886ec81fb) (w 0x21124adc0011699 0xcbc7a8484587ba 0x3a1e7a08e86969b 0x105a5f8c5b317e1)) (q (w 0xf74788441787ba 0x2d963778b649e23 0x298a1eec3dd1c29 0x1c7c3c44a638262) (w 0x1e761ef879c8f13 0x2bfa056c2c50159 0x18ba70ac71b072a 0x47c189871b0ba2)))) (q (q (q (w 0x4cc14e462f872a 0x3aee03d8eba853b 0x3d065a287531885 0x26d27a8c4b30ca5) (w 0x1c043b14f7f8f2e 0x2ade33f8ab69f03 0x327c1c1c11235 0x17c226bc4df09ae)) (q (w 0x2c2c43144df9e82 0x34e43244b0b90d6 0x137e3ba84de9a73 0xc025d0cba10f99) (w 0x3b340bb42038406 0x3c9679283c89e83 0x3e160e981d911f9 0x2f927c3c1391ee5))) (q (q (w 0x21ce09c88730dd2 0x21d603a81d510e9 0x9c24adc07312b5 0x19422f4f898e86) (w 0x22c0ba4f8b82c2 0x19ac3658d7c9f1b 0x9447494f8f8c4e 0x20c441a8a5d14b2)) (q (w 0x1af46a18d769d27 0x334c2514d438752 0x12442034cd38bce 0x3ec7b14f918896) (w 0x25a43628c809ec7 0xfa2640c1f903fa 0x3e4e0098017001a 0xc0253aca7502b9))))) (q (q (q (q (w 0x3e56175812d129e 0x4b627c812d14e9 0x36da526ca4d02b9 0x2ff476b875f0072) (w 0x148253ac3f90d66 0x10145378db78072 0x2e9e5d386169daf 0x3e5e313866d0d65)) (q (w 0x26c2734ce691461 0xebc7924f99973a 0x189c1088a6e9f37 0xd941b88b2a9f3b) (w 0x336c6268ad09f3f 0x42c4594c4d91de 0x3e8e08589d29f43 0xdac18182850799))) (q (q (w 0x29645448c4c9f4b 0x14d2626c5e70272 0x5c1f14fa79d4e 0x10141ff847f0026) (w 0x1ac2088a4e9f53 0x3eb602488449f57 0x3eaa7b4c1371ed1 0x4e47354fab826e)) (q (w 0x2ef447084591cd7 0x26c472a88211046 0x39a27d7c9990272 0x3b9c53c882311c2) (w 0xeec2f381390eca 0x26647d787911426 0x39a610082468f23 0x39546ef8b891661)))) (q (q (q (w 0x1e427d7c5e70752 0x75471747918f0e 0xf241d18d049f63 0x10246224fb3879a) (w 0x14cc2f28fac988b 0x1e446f44fad8a62 0x20ec72347918f0e 0x1e7c3e380fe9f6b)) (q (w 0x1e4448d40ff8002 0x3ede0a18fae8f8f 0x4a3e3c7870f8d 0x32827dcc491096e) (w 0x201c45b4145828a 0x32861a086e0916f 0x26d27ddc7171b59 0x2d227dec91f067e))) (q (q (w 0x1aac1fc867f128e 0xce44c349478e32 0x13f428f4fbf867e 0x3f0e38c85bf1f83) (w 0x3f160ae8c491ba1 0x1f345898a591b45 0x14a26d1c15d0f9e 0x14a61dd814317ba)) (q (w 0xb9c0a18bdd11b1 0x2f7609c8c0c91b3 0x27a2698ca5d1a61 0x1c327e3c8f700ee) (w 0x3246b94fc989fa 0x259c4f640c985de 0x3c7c0b14967923e 0x81e66d82069ae7)))))) (q (q (q (q (q (w 0x2f9419486e71a71 0x2a3e547865897cb 0x21ce43986eb17c9 0x3aa2294c5f70a51) (w 0x4e44394be585da 0x34e6110840f10e7 0x3b1278fc0cf0245 0x3aea7e5ce5b0f9a)) (q (w 0x103c50647a58f4a 0x3f3e23f83e69f9b 0x2e761d38f751739 0x3dd61d485f71f95) (w 0x34e27e5c2df04cd 0x13242354fd18cc2 0x200c6824fd3899a 0x3e7e7cf8ed49fab))) (q (q (w 0x3f5e26685ad0c31 0xe947ecc2bd0795 0x47c47e4f9f9f3e 0x29e434f8b309fb7) (w 0x24da34fc3bb0286 0x3f6253ccd311106 0x2afc49b4b31875a 0x3f7616882829fb3)) (q (w 0x2b727efc1cf14e1 0x15a428f4fe18e72 0xb644a14fe387f2 0x17de2fb869e85b3) (w 0x28a234fc7ff0b71 0x1bc4e047ff80de 0x3f960378b409383 0x2e9e5448a59174d)))) (q (q (q (w 0x3f9e1b882c10799 0x1db27f4c4cd08d5 0x1a1c23243bd877a 0x3fae1fc85690136) (w 0x14b6204852d151d 0x2a3e07780df0f5d 0x3fb634383f908bd 0x7dc0fe86870d65)) (q (w 0x3fc608b89b69fdf 0x3fce232805908b5 0x32738c36d1ce1 0x14d27fac4d909c2) (w 0x3af27fbc137082a 0x79450244f989f2 0x3af612e8464940b 0x5d20dcc1b902c1))) (q (q (w 0x7345384ff998ee 0x31e06380fe9ff7 0x3ff63c3878f1361 0x202616387a91011) (w 0x4e422b8ddf1b15 0xe8c57d44578bce 0x74c0ed88e49b17 0x17562c585d491cb)) (q (w 0x6ac0d184930c3a 0x15445ac461d8186 0x23125acc71309f6 0x20ec71b48c58d8e) (w 0x3ffe6bf836f11aa 0xf8a800c66b0ca5 0x2e0428750039ab2 0x401e079815ca00b))))) (q (q (q (q (w 0x73c2d78379173d 0x18c435685d8a013 0x2d24290870709fa 0x1b34768500b87f2) (w 0x1b36139846d09c2 0x37ea14ac7110529 0x1bec6d286310072 0x1c4480583f9052a)) (q (w 0x257c6e68430852b 0x176423b85850b12 0x13fc06780d10a3e 0x1194049805907ca) (w 0xfe436b86ad08b6 0x3fbc3c987112016 0x10c42c285449fdf 0x119425984e1002e))) (q (q (w 0x97400780cf08c2 0x1cdc702851f0246 0x18d437d8707041e 0x3fbc6b18daf17fa) (w 0x1e4c388900b07f2 0x26cc53289b49ac7 0x26427f7c3031186 0x3fbc4ce899b185a)) (q (w 0x223444187bd1512 0x71e3df81c70c2a 0x88417388c30edd 0x285450b89a91326) (w 0x13ac0e38b2d141a 0x11842328421098e 0xa54083816d07d2 0x1cdc28f830f0b32)))) (q (q (q (w 0x1bec38381ff0072 0x1dec6d78bfd0c6a 0x402c06d83f90f2a 0x71e6b187930e22) (w 0x26cc62188c30361 0x264c5328c2e852b 0x28d44188a890f26 0x24944c3899b06ea)) (q (w 0x2842596c339067e 0x1cfc5d68a118436 0x3c642d180fe985b 0x358e000886910aa) (w 0xcaa7f7c7931261 0x22a4508879f027e 0x12340c686a90f6e 0x3d46168d7f0eb2))) (q (q (w 0x39c44188a5d01c6 0xb9c0dd88190402 0x6ec1738bd7195e 0x30b6738883314ce) (w 0x2842805c7931429 0x20645b387b70402 0x6340ca81911062 0x64607a80e305ce)) (q (w 0x208c3de835103dd 0x1dbc46a8189043e 0x38c0c88bc5060a 0x2bea0c4c73b05ce) (w 0x12b4246818b0f6e 0x1da45e28d7f0afe 0xb0454488d51732 0x2b1440787bd057a))))))) (q (q (q (q (q (q (w 0x1cec0c48bd705fe 0x1e4c507877b142e 0x230c0008fef2016 0x25e20c4cb2d05ce) (w 0xd040c4818b8f26 0x14847f8851e8313 0x6261d381888323 0xc144c283a71859)) (q (w 0x24f20cac1d30b5e 0x1dec14a81950362 0x230c1a0833f0002 0x1aa20c4c189165a) (w 0x76c30b41958916 0xe9c0e0869c83df 0xcfe62c89a6852b 0xd4632a8b8d0ca5))) (q (q (w 0x1a763ea8b1d1ef5 0x1ede07c8de71131 0x22660fd81fd0e19 0x6fe0e081bf11d5) (w 0x17f42aa84190a81 0x2b1603a8ef29187 0x3cac1f18d011e15 0x15540098017001a)) (q (w 0x341c26f8d84965b 0x1504383865c971b 0x2c4c6e8465d8e5a 0x151c2c68604985b) (w 0x8c28a458d8a86 0x22343eb80f102c6 0x18d26c2c8851566 0x5726f3c3f90d0e)))) (q (q (q (w 0x1142779c161003e 0x10c02387450fca 0x3bcc0b08ee3000a 0x2e743e688830192) (w 0x10e09c85e91a62 0x4002023ccb50885 0x3ada228c7250c4e 0x147a3a2cf1500c6)) (q (w 0x3dda3f2cfa90b8a 0x31f45374f7786ee 0x16742354f7b842a 0x11401183de9fdf) (w 0x5740b185150a1e 0xafe15f84d28047 0x3706390811f1b81 0x16bc42e8cf70031))) (q (q (w 0x20c267bc5990b4e 0xdb40d84d1f9a3e 0x400633586369fe3 0x2ffa806cb6d13f9) (w 0x13c4634500f83aa 0x7f432c50118b66 0x254c396841f03f2 0x180c3008c22a027)) (q (w 0x116c58890029847 0x107c3968acb0aba 0x18dc6fd8bfca007 0x37aa6fdc67d0e22) (w 0x1c541404deb85ba 0x9fc0fb81fb04ea 0x6c43c989568503 0x22cc1b7877b12d2))))) (q (q (q (q (w 0x21f42af87271806 0x19f4008800b002a 0x40543c38964a02b 0xa0426f8d40a02b) (w 0x7ec38a83390632 0x40544a981f70022 0x1c9436786548503 0x7dc33e863303f2)) (q (w 0x255a6a0c1fd0e22 0x25a417382211b76 0x38143bd88270f26 0xdbc008800b002a) (w 0x19f431986ab12ca 0x36ee0fe871103ee 0x25a44138e3312ad 0x20143bd83410f26))) (q (q (w 0x546dd885b080e 0x18cc24c80110016 0x1c440fb867d0c6e 0x89c1024dbb83fa) (w 0x1ef41e289d71dda 0x1d5c46a883b1046 0x25a41d4873b05ce 0x35044488dbb0e46)) (q (w 0x1a8c355896506de 0x7dc388867d0c66 0x254c43e894903fa 0x258414088b3202a) (w 0x240400a800b0022 0xa063558fba840b 0x7f40fc80111d39 0x252633690129203)))) (q (q (q (w 0xb8e0fe81f705c5 0x7dc38b86ab0c71 0x172c72049d783fa 0x36ee0738efc9a83) (w 0x39060fe81f71cc9 0x81259fcb3b167d 0x5400589d30f2a 0x163c3764e658022)) (q (w 0x307274ec75108ee 0x1dec4b04c1d8286 0x7f40fb831c9dfb 0x250c6a7831a863b) (w 0x33f61d98cfc9f77 0x7f60fe81f71de1 0x3bc61938ae112b9 0x14823ddc7bb1b91))) (q (q (w 0x47c1cd50138b92 0x7ec13a82d90632 0x9d64a1827f03ee 0xd841b783751f75) (w 0xb660fb801103f6 0x39626e0c5c91b81 0xb9c70c4fbb86e6 0xc9c0358be49c33)) (q (w 0x2e1c0b08ef313b6 0x3c431d4b8784a2 0x15441e04be581c2 0x2c162ad8b04a02b) (w 0x152a77ac07b1de9 0x153428f50178c0a 0x406e390851ea033 0xada80ec66b056d)))))) (q (q (q (q (q (w 0x179457d501f8cee 0x149a810c5ab0b3a 0x1c842cc85af1a9e 0x353e392901e8a4f) (w 0x407280fc5670a3d 0x15ac239502387d2 0x17f403044738e26 0x409e2fd8060a04b)) (q (w 0x3f22814c6e30a65 0x17dc5184fc98e96 0x369e3908da6a057 0x223a816c1170a49) (w 0x2952817c085011e 0x1d6a3ddc4f10f76 0x34e43f6503194ce 0x18ac1e04d3995e2))) (q (q (w 0x1a143c450338626 0x2ffe0ed8bfe8f13 0x3ce65898a671e71 0x13c451983790f6d) (w 0xe7c81047b789be 0xf2430c8617054e 0x169c5195021879a 0x1d7418b503589be)) (q (w 0x1cda3aec71b0e0a 0x365281bc70b2066 0x40e62b587130dfa 0x1ee609387bf0f71) (w 0x5e4032864d0495 0x8843c98a170f72 0xd6c3308af1081e 0xfac31589ed0e6e)))) (q (q (q (w 0x288481c8e6f1692 0xce438981ff1862 0x1cda326c9850ad6 0x148437e87b98c56) (w 0x2bdc107864c9cdf 0x24f2326c99d13fa 0x83c4ce4af78b5e 0x1de41c58af6a073)) (q (w 0x40846214779936a 0x18643bc88650582 0xd8451889d91456 0x1f5c44687d51072) (w 0x3b523bcc13902c2 0x1e546e289b51006 0x1de426484cd1886 0x4e40b087d51072))) (q (q (w 0x27b450b8a0b00f6 0x30c42b385630aa2 0xd8451889d91456 0x1de648f830d130a) (w 0x73431590131279 0x1e5c2b189b50e6e 0x3cbc4da4af78e26 0x285a797c1d9039e)) (q (w 0x1c943bc8f2f15ee 0xc44186891f1462 0x166414e8a0a8ef3 0x149429084ef09f6) (w 0x2bde50b891f0e26 0x1cdc4f686611a71 0x1c4c57b862b07f2 0xc4448f8793130a))))) (q (q (q (q (w 0x259c5054af7861a 0x261457b85670aa2 0x1de45108793142e 0x1b3c6d747799462) (w 0x13342d5861892cf 0x3b1469887cc95ef 0x261403d8795136a 0x15444f68a0b142e)) (q (w 0x34e648f85670ac6 0x3bcc002863b1f3d 0x20c43e680c9194a 0x28ac2f48e5b173a) (w 0x23124ecc13113b2 0x3ea45108e5b884a 0x1c3462a85890442 0x27b4315862900f6))) (q (q (w 0xf8427d8e7b0a4a 0xe9c4ec8a0b15e2 0x247c4fe87130262 0xc3c18389850c9a) (w 0x34e44ce8333136a 0xc5a314c9fd0c9a 0x1c4c315cae9206e 0x28843f68d9893b3)) (q (w 0x16bc6e787589b33 0x8841948c430dca 0x1f345338a5d1b32 0x47c0ae893d0f9e) (w 0x4e438989d901b6 0x26144fe8a31133a 0x282c33e835a9b33 0x18a469c891f1b32)))) (q (q (q (w 0x267432690390ef2 0x18aa314c9fd1462 0x26d449e8333023e 0x1c4c31481d9039e) (w 0x40e43bc8d39123e 0x27f4518899d0c9a 0x1e92314ca310c9e 0xf46db462b85ce)) (q (w 0x1de61fc89b68c9b 0x193438988d70d06 0x30c25c80b88c9b 0x12e679c88848173) (w 0x4e45d18c4902c1 0x19f435686308f4b 0x1de63bc8b4891af 0x310c624c36f1031))) (q (q (w 0x7fc17381c9074e 0x28c43278795136a 0x179426487b29a73 0x89c5d081609b33) (w 0xaac3254db780d6 0x207c77886e71136 0x8946bb83a5065a 0x13ec80a432d8272)) (q (w 0x18a669c86288c97 0x151c2c284bb1f51 0x34e639684fb1ace 0x1cb432984c10a81) (w 0x12f426085429b9f 0x348603d8d209de3 0x2154434806b08a9 0x3c4e78982b688ab))))))))) (q (q (q (q (q (q (q (q (w 0x3cbe2e785c10019 0x2fa6396842517d1 0xc0a6afc7211abd 0x357a809c0eb06f2) (w 0xda45084d5f89fe 0x105e2548416a02b 0x202c09b8f49058d 0xa9c59587ab0c76)) (q (w 0x6aa09bc3cd0792 0x24a20d2c1a50732 0x189c80042c78bf6 0x157c60143998e22) (w 0xcbc16e82609017 0x3c2e20f8f0a9e93 0x1192800c3fb2059 0x170429150218dae))) (q (q (w 0x2d243838636a05b 0x40de2b383f90d06 0x148a81cc405007d 0x40ee39084ff021a) (w 0x194631387ed0ca1 0x1fb601c80d107c9 0xb9c0e680eb17ad 0x2e642568768a07b)) (q (w 0x38c0268a891ac6 0x385c2da8831004e 0xc141e48c4917ae 0x40f439d82e716ce) (w 0x387281fc3750752 0xaf44ae4e1d838a 0x2bec6828cfa857b 0x13342648cfb9006)))) (q (q (q (w 0x32d46e38619176a 0x1f5c5338839111a 0x41062d387cf0faa 0x1cf43aa83d30d51) (w 0x169c26684c910aa 0xf2a455ca671156 0x223441d8dc70742 0x32d468288ab0c32)) (q (w 0x3f4a455c5a714ce 0x22ac4428619176a 0x329c097863b0f5e 0x41046998c2b1992) (w 0x2caa455c5a703b2 0x151a699cb311a76 0x11dc2ec4fd3828e 0x1a0c728504188da))) (q (q (w 0x34d62f38d349ca3 0x340668084190019 0x296477d8c350a69 0x2b9c2914c358272) (w 0x3bee28485990b5e 0x3efc4908d8f1731 0x219c5c48eb09243 0x11c42e580a89b1f)) (q (w 0x172e3898fc08153 0x22ce0a481471165 0x262a7dfca770c29 0x29dc7554fc180f6) (w 0x410e00381229d57 0x2fe6411814f17f1 0x2e7a822c1c106b1 0x179c60550478bba))))) (q (q (q (q (w 0x13c42d3829ca093 0x413606b835ca097 0x2662827c2ed1421 0xee441450518f2a) (w 0x2fe446e43b38766 0x290a414c76911c2 0x179c09c86a18d42 0x1c342ca875097f3)) (q (w 0x31bc540459586ba 0xbd406c47519d76 0x15142c7870c81b3 0x1c32068c0cf01a2) (w 0x14942c48d3901a6 0x1c7427d80d10a46 0x396a069c6270e5a 0x1ab4790458f8e5a))) (q (q (w 0x34a637cfa91503 0x17bc7b64d398012 0x1c403588689cb7 0x3c543a2842c9edb) (w 0x2c362f78b0ca0a7 0xeca82ac61f1325 0x2a9c30a43b38752 0x1502553c5ef075e)) (q (w 0x415e393855109f6 0x2a9a82cca3915f5 0x261c3bd899d0b32 0x266412a84c720a2) (w 0x1bac60f4aa7a0aa 0xea47818327071e 0x724553505b8e76 0x2a9e828898720aa)))) (q (q (q (w 0x1b3c3b150559212 0x1c1c0c2870320bb 0x35438641858dea 0x417e680854281ab) (w 0x2c226cdc0911b35 0xfb46394b0988da 0x163e334858e98e7 0x41862f584c90c1d)) (q (w 0x3a7a6fcc42b1bf1 0x3fb2831c4ff0216 0x26627f6c089083a 0x10842a390658e4e) (w 0x18ea833c4fb0a9e 0xdcc66b8b2b1de6 0xf241e58ce313b6 0x20c43e688230fce))) (q (q (w 0x7045cc8c5111c2 0x26241dd9051130e 0x104165899b132a 0x17748338127120a) (w 0x26342a7906500c2 0x1c4c4cc42cb89f6 0xfcc22e8aa70a3e 0x184165899d1846)) (q (w 0x1084833805520ca 0xb2e27d898d0a9e 0xb2c04390551ab5 0xb2e4c6854f0842) (w 0x26621f9c117192d 0x1176459811716b2 0x148a459cc2f1331 0x129e2848ae7094e)))))) (q (q (q (q (q (w 0x61c49087131b29 0x3bec4598765094e 0x1e4c70385dd1326 0x954389872712be) (w 0x13ec2a9845d1332 0x129e08e8fa088bb 0x176478f85851251 0x71c232849d005e)) (q (w 0xfe416584a7154e 0x11742198e7b1212 0x1e4c12a87530e4e 0x33c1f241c78cfa) (w 0x33e82b8e2712be 0x184c4418a8915b9 0x76412a873b0597 0x2d5a459d051130e))) (q (q (w 0x49c1d485ef14ee 0x2486828898712be 0x166449085dd0595 0x261c0ec82550e76) (w 0x24143c9899320a2 0x1c43ec42cb88ba 0x5740b182870252 0x1f9c67190451c6e)) (q (w 0x2384020883b0fae 0xebc492876b094e 0x177445985af0b3a 0x37541f080cf01b6) (w 0x26240e3898d0596 0x1cec27d8943132a 0x1e4c4c981d904aa 0x41444c3845d120a)))) (q (q (q (w 0xa1e2f78e1a838f 0x2662165c00f2085 0x75c71741c7838e 0x71c2a8899888bb) (w 0x129e38e8cdc838f 0xf82459c713203d 0x13ec2a88dd5019e 0x24862648cca920b)) (q (w 0x4a4097886910aa 0x257e1d48ef6924b 0x1ef407c8b8110e1 0x21c64428ab3111a) (w 0x14e629c853b0ee1 0x2a229dce450a45 0x2a60f08009021e 0xde01b849b080d))) (q (q (w 0x26264c183411239 0x97432c844f0731 0x1c94313868304ae 0x19662f38ba684af) (w 0x3f2a4aac1d312a9 0x1a9a4c6c0950682 0x3512353c7a91152 0x2dda25dc42d0976)) (q (w 0xdd449647a98a0a 0x76471548a9934a 0x2a9e38f8da8932b 0x1b2e3658fc90025) (w 0x1f4682281c10fa1 0x2b7648784df1221 0x2d5e40980f917e1 0x24e25accfa90c61))))) (q (q (q (q (w 0x27e44cc8a2f1026 0x2d6638e8b589027 0x149428f85c10595 0x1adc1cc4b7789fa) (w 0x19ac3138fa916b2 0x127c24d8dae8d6f 0xf8c33984608937 0x121c57d449f87ca)) (q (w 0xf341e4875b054e 0x14ba5c0cdc7196a 0x3da4434452f8692 0x3ae41404ba79382) (w 0x30da611c6ab1e42 0x37d44858655045a 0x1c7c1078b2116ca 0x19d633a83350c4e))) (q (q (w 0x250a328c66b0ca1 0xb6616c836f0e42 0x250e355867f1df1 0x2bea64bc71d1b95) (w 0xa2c3ab4ccb95ee 0x144266bc373078e 0x17144644b15962a 0x2a945e24cdd8b76)) (q (w 0xf1e1d48375078e 0x13c409c8bbf0655 0x2efe3378f9c954b 0x202a0fec71103f9) (w 0x18f4328480b8e4e 0x2c063908b008ca3 0x316a3f6c1f70fd9 0x1c747f14c5b83ba)))) (q (q (q (w 0x356e0908f7a9a8b 0x409a462c6691189 0x1c4446b4d958a02 0x36a62b38e5091af) (w 0x3c2a6e5c5031fa5 0x1c4c81b4e1b8aaa 0x2636345898c9c4f 0x40e2326c5670c99)) (q (w 0x10946e74e2f823a 0x1a9e34986a69b9f 0x14ba5abc37916ad 0x1a5445b452f8d26) (w 0x2cb623f8b2c916f 0x36620fcc1f92005 0x19846904d998816 0x21d616288749a43))) (q (q (w 0x81a728c0df1f29 0x121443d42078272 0x64638e8190890b 0x330a137c26f057d) (w 0x3b480842bf9c0e 0x330e09a8db690f7 0x2e02137c26f0585 0x15bc23142c39962)) (q (w 0x2474079899a8adf 0x3cdc6008f389337 0xdbc53383eb0a16 0x69414b81aa9703) (w 0x9647a44c019792 0x189c553820f1d2e 0x36de1fa8a8084b3 0x1b7c32a82b106a1))))))) (q (q (q (q (q (q (w 0x2f7c15886549d2f 0x1312158c7290e02 0x83c63a44c589b6 0x136e313871f1e8a) (w 0x18cc01986d104d1 0x3d1410784db0cea 0xcd412c86270e3e 0x19d65a28a3284b3)) (q (w 0x163c73f83f51659 0x3222596c63d1c36 0x1c545824bdf84e6 0x1d62582c727066e) (w 0x38da63ac73d0afe 0x33b256fc86715be 0x20ec2d3873b19ae 0x322646d8a6711c2))) (q (q (w 0x58c0b081351ea9 0x11ac70dcf6d19db 0x2b0275cc5eb1a7e 0x3d545fd4ac1899a) (w 0x33b4038806b0f5e 0x76409c8d8c97f7 0x2a4e1bc8a9299db 0x3be633683fd0c6d)) (q (w 0xd261a58349064d 0x1cb4313866d1579 0x28347e889e08697 0x192c1cc8e2713fe) (w 0x192e10a84050242 0x235c00984291189 0x18246bc7250c4e 0x3c0a55ec72b0bfe)))) (q (q (q (w 0x344e0e683a91a26 0x3a5a725c10b1c95 0x194c10a820f1f22 0x3c846d686270e5a) (w 0x3c9a74bc71f0cd2 0xca429884a9055a 0x297452c8dc91dce 0x14c2773c13905ce)) (q (w 0x105e09c8dc9082e 0x1b8277dc3331861 0x3eec1e54f0b866e 0x29c45f28d051daa) (w 0x29c63eb883b1ed2 0x1be03780f102bd 0x1b9418f8cd71421 0x1ed218fc2ef05da))) (q (q (w 0x347e1d787b59a3e 0xea4193831f0655 0x181c805431f8002 0x3c9e1738bd69dab) (w 0x3c0a7a4c07b1ee9 0x414a7b4c6550d72 0xc3c7cb4f759f1e 0x287c7e889ea9ef7)) (q (w 0x35066a08d009f23 0x16ee27e85bb1b69 0x36d638386fd2039 0x1f343eb888d0cb1) (w 0x3e562fb8a328cb3 0x19d633a877b145d 0x1ef40af823d15dd 0x291c5f388770fae))))) (q (q (q (q (w 0xb9c278813901e6 0x10b621682b697cf 0x36b27cec6d708b5 0x3e863888db90d9e) (w 0x58465380e11f59 0x4e4278806f1bba 0x19dc5ed4fbb83b2 0x2447864bdb8e4a)) (q (w 0x3f261628d089e1b 0x242a7e5cbe51a09 0x27ec19a8ed5041a 0x2f7c141490b8cea) (w 0x1ec45808c4b06aa 0x28ba1aac4ff05e6 0x1e0c7ca490b9216 0xfcc3858c269897))) (q (q (w 0x361c6d0888087e7 0x2202613c5691a1e 0x29326c3c08b00fe 0x51c4404a4d8266) (w 0x27645174f958292 0x29744188a3506c2 0x19d44fd83a70656 0x287c6188a2e93b3)) (q (w 0x49c4ec82211fa7 0x3e54504890b1306 0xce451749d9830e 0x28ba4ecc9d91fc7) (w 0x389276aca151daa 0x46419a817d1d1a 0xfac52d8fd2a007 0x22045048d5f0bd2)))) (q (q (q (w 0x1941f989eb1f2a 0x36840be8c27024e 0x3b54390811902ee 0xfce7f190031306) (w 0x4640bc8d0f1e19 0x2c046c34a5b9fc6 0x3bdc1e488f906c2 0x6841aa4c279daa)) (q (w 0xd56390903b1602 0xd6c27d81a12065 0x7b46988a0911da 0x309c41883551b0e) (w 0x25941e183a7145e 0xfcc0db8ed50c0e 0x4647f181791306 0x27c2c28d5086ab))) (q (q (w 0x250427d803319fe 0x77c6258a0911da 0x3b54303872103ce 0x27e08c817907e6) (w 0x3f8c04f83551365 0x38940bc409f94b6 0x27c08c83351d1a 0x161475186ec813f)) (q (w 0x376c0d0904119fe 0x13ec0a48f9507f6 0x1c8408c88ed1282 0x27c0b38ed50c0e) (w 0xb1411941a187e6 0x287c0ee822111f2 0x5444ec8c311276 0x26cc1d38a2f0342)))))) (q (q (q (q (q (w 0x59c09381b70232 0x5464c183f3013e 0x59e4a084051f29 0x27c0a88c4b1412) (w 0x14841fc8ece82a3 0x29e444185990c2e 0x17a448581dd1a62 0x6dc08c81671412)) (q (w 0x8344d983f3013e 0x27e76a860702a2 0x27e04f856b145d 0x39d20a8c6eb1495) (w 0x13d41ed41678dea 0x68628a850f09e6 0x79e0a4855d137d 0x15640a38503191d))) (q (q (w 0x28bc33e880a841b 0x27c4fd86751412 0x34145088aa8813f 0x5743ff8162866b) (w 0xfce0ec8cac86ab 0x13ce3bd85f71339 0x385a27ac5e70e61 0x3a4a398c36705da)) (q (w 0x11e419347ff8272 0x3f7223cca5d14b2 0x2d8476248f985b6 0x16cc1e3490b8266) (w 0x26765f28b2a878f 0x416a4dfc5b30609 0x17bc5d849d99512 0x263c2d38a118392)))) (q (q (q (w 0x264c39d81c70752 0x41444c382550f26 0x9561d78a10838f 0x39f20e3c1c7185d) (w 0x1aca4c3c8b30c9a 0x263e38389b70062 0x9524c9c6c71b71 0x13cc4c84a118e76)) (q (w 0x16bc44441c7838e 0x1432279c1d306ea 0x24da444c5a709e2 0x2e524c8c5e9152a) (w 0x24dc55d88850dc6 0xea42344a5b8bd2 0x35606b80d4952b 0x1fba06bcdb10ea9))) (q (q (w 0x236c6448a6707a6 0x2aea1e9c8ad0e76 0x10a27bc5df09ee 0x26464c887ef8b5e) (w 0x22bc23586a91399 0x71e0e389988d53 0x9524ccc52f0eb1 0x317a554c73b0b4e)) (q (w 0x16bc6ec4b018e2e 0x11ac70d885496c3 0x132430b4b959856 0x2b044908b94984f) (w 0x43c7c64c2b976a 0x1bde37b8762985f 0x1d52625c59904a9 0x183e2d5860f090e))))) (q (q (q (q (w 0x1922615c1c31855 0x13bc37383291a9a 0xa7c05546e78dd6 0x22dc15183508157) (w 0x8de02b8236853f 0x325a5e0c1351781 0x15546a04c5f8e52 0x10be25f842e9913)) (q (w 0xd7a23fc47f1a01 0x1efc4e444bf8e9e 0x1c4c29d4c8f9416 0x2d1e39d8b46995b) (w 0x1254683c4b31a0d 0xe361c681c69a1f 0x4a679c10d19e5 0x2a9a6a0cd95204a))) (q (q (w 0x28226a6c6270cd2 0x1e545174d878bee 0x31ec28d83129b63 0x16a44fd451b8e42) (w 0x4ec09f80fe9bb3 0x31245eb8e17004e 0xf2207fc3a705ce 0x29f470b4e1b83b6)) (q (w 0x29f60ec8ddf0bce 0x30826efc1391f5d 0x290c3b48d7f095a 0x203c3de8a8911aa) (w 0x389683081a09487 0x327263fc60318fd 0x37e273ac71d18de 0x1bc40e34e7d8292)))) (q (q (q (w 0x3a36177904e8de3 0x3a4e504867513f5 0x143a767c64311dd 0x3cc75a4ed58b4e) (w 0x3c362fb89ee9d6b 0x4e466d87cd17b9 0x1b446f74bdd8bce 0x37be2f78c788da3)) (q (w 0x2a4a695cd2b1951 0x4c417380eb129e 0x3e361108bea929f 0x2b227e9c6f30969) (w 0x401c7a587cf0dd6 0xe3c45b4ac981e6 0x36343718bb09e97 0x8841034fdd8bce))) (q (q (w 0x2cfe59f9012840f 0x1d2c3008597160d 0xfc624583f08b2f 0x24a639586011251) (w 0x116a64ac8231929 0x376c40b4fe3883a 0xbac7824ddb8e42 0x19cc20f8d5885d7)) (q (w 0x400e04f891c9e0b 0x401e2d385af1259 0x3ffa49bc885126d 0x3c4c6fc4fff8e76) (w 0x3cec7d94df98856 0x1ea400b4fb39662 0x40465b6891e8f53 0x184a5c0cb81187d)))))))) (q (q (q (q (q (q (q (w 0x100c00644b98972 0x407e3728d7ea03b 0x234c31982ff0d46 0x21ac58e81ff0f7a) (w 0x3cc2788511162a 0x137c4ff4b1586de 0x2b7e1b78adea04b 0x3732813cb3b1afd)) (q (w 0x1d3e3a785878b0e 0x2e9a5eccbd90a69 0x3f4c60c503789f2 0x3f4e1b988069833) (w 0x1bac371902705fd 0x407c17f502786de 0x1b8c4aa8004a03f 0x3634779815d148e))) (q (q (w 0x296427c888d0fae 0x13e60ec86131106 0x55c7b68d9910a9 0x2b0c57e4a4781be) (w 0x2cec5e24ac38bde 0x3e6e0e08f9a95fb 0x19d281ccf2f1ba5 0x285c48f84df2096)) (q (w 0x247a821c5730ada 0x9642bb4a7394e6 0x137c28489690c0e 0x193c33c8a0b2086) (w 0x29541b78f7ea087 0x4e4079869d102a 0x28ac0008571123e 0x2dca34ec4df0cea)))) (q (q (q (w 0x285c5698f7fa06a 0x282c82181c70d3a 0x410e1a08c308d3b 0x10d43dd504594e6) (w 0x189c650891f162a 0x26d4092836f0e22 0x27b48228a170f2e 0x19e426f86751456)) (q (w 0x105c56b815e962b 0x168452e8a590faa 0x304c40788150b62 0x13c409c80f314aa) (w 0x2b5e26f867506de 0x18f456b9043123d 0x26d458a84331456 0x411450b4b158f2e))) (q (q (w 0x1a7450581c7162a 0x2c5438a8a96962b 0x1a7639286790d3a 0x18cc8268a6d1ced) (w 0x1b3c1418c3717fa 0x1c543928aa70d92 0x36c7b08a978c4e 0x19ac328850912d2)) (q (w 0x3c4258acc310672 0x14446e4852d05de 0x16845598a59186a 0x1d447be87cf0f9a) (w 0x27b43138b151d76 0x13c451580010e4a 0x1a744c284df0cea 0x247c3358a0b0272))))) (q (q (q (q (w 0x194258acc310672 0xbbc4224e7792ce 0x1bc6e484a90a5a 0x1f5c52c8c35144a) (w 0x3df4288886b10c6 0x4e427880010c7a 0x289636984628a23 0x189c5ba8d4f00ae)) (q (w 0x60c0a687b09d77 0x113c24f8ca30a0a 0x36c75d84230836 0xfd434b893d0a22) (w 0x19447848e7707d6 0x28ac4b487250c4e 0x19ac505869d130a 0xce448f8333136a))) (q (q (w 0x53658a84331862 0x40d40ec8cb514e1 0x137c33a8a2b0002 0x113e4378a6710ee) (w 0xfac5408f230ca1 0x27b403d890a8a0b 0x1a744c28a0b09e2 0x15b42278a168d2f)) (q (w 0x53427885330d2e 0x282c09c869d130a 0xfcc5d58afa8a67 0x22341d2839f1b8e) (w 0x1ffc62a8ab314ce 0x3eb43e787d7043e 0x3c40708fbb108a 0x31a46e2844f0952)))) (q (q (q (w 0x285c81a81d919da 0x431e84330ada 0x137c33a84f11456 0x282c09c869d130a) (w 0x2f9421a8334889f 0x32d46e380f101c2 0x13c400087510a1a 0x2acc20884df0cea)) (q (w 0x1f4c3fb87cf14ce 0xa5219ac7d51072 0x11ac40187c5015a 0x419a85b10b42) (w 0x1ec09c84df0cea 0x1f343f184110816 0x28ac0e087d51072 0x1a744c2807b1d8a))) (q (q (w 0x14cc2278a0b13da 0x3dfc50b40ad829a 0x2b046e38cfa852b 0xa5219accb50002) (w 0x534056891f0ae2 0x3b9a056cad31416 0x1f3410085b10b42 0x477a862b0ea2)) (q (w 0x4e426f867509e2 0x2b5c4da414d81e6 0x29cc50b814d0f2e 0x282c515863d123e) (w 0x1a744c280ad038e 0xdbc7de8c30829b 0x19d214ac2e705fe 0x26d2205c4df1d22)))))) (q (q (q (q (q (w 0x102c50b8797129a 0x203c40a8a5d163a 0x137c33a8573052a 0x54c05681c71416) (w 0x17540d14295829a 0x12640ef81ab0823 0x18cc59089b5006e 0x7fc1b0836f0732)) (q (w 0x21ac3de830105fe 0x19ac3c98a171daa 0x1edc49e87110c4e 0x19d42788509052a) (w 0x71c1738a0b09be 0x37ea14ac14d015a 0x1cf46cb4435880e 0x452c88bb17a6))) (q (q (w 0x113e26f867509e2 0x113c43185050a19 0x209424084711db6 0x36ec38881f10c7a) (w 0x414a82e71cda 0x2b40e3903513da 0x282c278869d130a 0x1c21a42959456)) (q (w 0x194414a866b1d36 0x1a7428487250c4e 0x29e47de40ad815a 0x54c50587251b3a) (w 0x53481a80ad0ae6 0x18ca056c64f1416 0xbf40ff814d8d9e 0x157c6188fbd06de)))) (q (q (q (w 0x1c4417380ad123e 0xa56328866b0c4e 0xd744b881b70345 0x285c28082830b4e) (w 0x1e4c3648f230d5e 0x2c841f580370932 0x7fc49e83990c66 0x29545778a9306c2)) (q (w 0x1c9414a80f300f6 0x27b4056850912d2 0x19ac313871105ce 0xfac61e41a38ca2) (w 0x1b3c7de8daf06de 0x194448f855f1862 0x2b43c98a170b4e 0xa540988ef4852b))) (q (q (w 0x205458e87d513da 0x31040d187bd11aa 0xa565898eb28347 0x2952227cabf1855) (w 0x9f46214295852a 0x3a0224cc795136a 0x126448f84a98682 0x193c0d18985015a)) (q (w 0x126638a8f0a8347 0x68c0e38e830159 0x1e1c4558a328a0b 0x247c4f68a2b0002) (w 0x2b4c3c98a170a0a 0x26d41c587888a67 0x26140d181c70a12 0x1944b845d58a66))))) (q (q (q (q (w 0xc5c36a80db04ce 0x1ff421587090cae 0x290457f888b045e 0xd847218eb28c57) (w 0x76438a80ad0c56 0xcdc282891f0baa 0x68c0e38c430b4e 0x285c29989850cf2)) (q (w 0x14cc4c28f470f26 0x22f2299c1a3038e 0x189c26d8f450066 0x1b3c32844db8cd6) (w 0x261403d898b1d5a 0x68c0e3850909b6 0x285c299893d13da 0x68e282891f0f26))) (q (q (w 0x3974282c2571449 0x156c20f86511b3a 0x1c9405681a30cee 0xbcc086831a815b) (w 0x148409083428347 0x53432845339dca 0x1c4c31486270cd6 0xf9a056c0ad13fa)) (q (w 0x17560ba8c2f00fe 0x15ac19c81670a45 0x154428f462b8e26 0x257234bc71309f6) (w 0x1dec056469d9a0a 0x1b561b78dd08d5f 0x1f545338839198d 0x1cc23a8c3730f9e)))) (q (q (q (w 0x83c28d4789873e 0x36e4107814c8f6f 0x244c33c87c58c4e 0x243c38986e10ac6) (w 0x13409e8dfe8ffb 0x38d41bf8faf11c2 0x1e5405689070752 0x1f1c173891d0ef6)) (q (w 0x158c48987fd038e 0x41ad86e11222 0x243c38986790472 0x1dec0d880ac827b) (w 0xcdc0e387fd86de 0x26223ffc239159a 0x1ffe11c87ff0f0e 0x20961b781c901fd))) (q (q (w 0x232c10c8a891ed1 0x1dbe39d8bc50ede 0x1ffc422c7931225 0x3b2461887ff8682) (w 0x20ec70d88f090c7 0x38d410c88e1131a 0xdbc3c989f106fe 0x4f45ea88630752)) (q (w 0x19e439287ff06de 0x22ee10c837e90c7 0x243a431c8630d5d 0x1d4c1e1820504b2) (w 0x126454e84330cf2 0x3d92478c863038e 0x3a1c18b822d0e12 0xd841ba88fd023e))))))) (q (q (q (q (q (q (w 0x1c544788bd5027a 0x19e43928863038e 0x1edc3e348638ffe 0x4f448e891106c2) (w 0x1c4c5ea835b0dc2 0x218c3ff86790e4a 0x2cbc09ec8631d96 0x1f1e3ca89068dc3)) (q (w 0x1c9409e86e117aa 0x3164056413d8cf2 0x17d446d8b988dc3 0x1dbc0fa8f191c46) (w 0x198c31388a11086 0x18f4173836f024a 0x19e411c80010e4a 0x2b439d84f1141e))) (q (q (w 0x381412c41f58ef6 0x26a40fa81c70e2a 0x1c943c9891313fe 0x81409e85090cf2) (w 0x385a0fac7530f2a 0x15c465045f5874e 0x1c3c26f8add13fe 0x4f428481f52016)) (q (w 0xdbc5c089a083eb 0xe7435745718b4e 0x1ffe62c86ae8e1f 0xc143574863827a) (w 0x2b2450c36f03b6 0x23cc3bd898d1176 0x269c2d381c71142 0x19e43a9886304b2)))) (q (q (q (w 0x1e54102813d0a12 0x966821857303ea 0x964431c7871d25 0x3a4212cc13d0a12) (w 0xdbc5598f730712 0x471a839d11b6 0x61c35785a709e2 0x2b7448e8795120e)) (q (w 0x24440fa813d0a12 0xdd4387438984b2 0x24742d3838911fa 0x9644838add1222) (w 0x4f4284879503ea 0x142458284da83eb 0x395212cc1f5027a 0x1774093876d1712))) (q (q (w 0xe261d485410a8e 0x24722a0ca891e05 0x4f42d3870f8f0e 0x189c3b7413d908a) (w 0x19e4392877d015a 0x9640e3836f05ce 0x1ff4489413d827a 0x4f612c81c7027a)) (q (w 0xbf4180813f1ec5 0x441187bd1caa 0x4f4387425985ce 0x1f1c09ec1f50952) (w 0x7d409e8acd1d02 0x1e5c489413d8472 0x155c48941f59e0e 0x1b820fac1f50abe))))) (q (q (q (q (w 0x1e5c0fa89ff0efe 0x244c46689f083eb 0x1c940fa866b0f2e 0x12a681289f083eb) (w 0x7d61e181f51531 0x1b86429826b1841 0x41938e8d0655 0x1ff61dd80ac8f2f)) (q (w 0x1ff43be83a71351 0x1ffc4ff47fd83ea 0x21142b589f10abe 0x214e1738d608fff) (w 0x15fc24684ad0dc1 0x1d5c370cb990ed2 0x214c46a88e1178a 0x18f43ff8c03038e))) (q (q (w 0x1ff442280010e4a 0x1cec09e8979141e 0x1dec05681f51352 0x1ae414f47fd8ce2) (w 0x86c403429f8c7a 0x299c5cd86a90802 0x3c0c47088db1046 0x24ac1728709053e)) (q (w 0x27fc54f8e0f13e2 0x202c60181111d46 0xd9c0e389310672 0xd841b7837506e6) (w 0x1c9439d86710ffa 0x26a450788450002 0x2b409e897903ea 0x1e1c80541f58ef6)))) (q (q (q (w 0x35fa0fac1f50d53 0x23845e28caf0dc2 0x439d885311aa 0x1e4c0fa46e186de) (w 0x41c73e83e283eb 0x13ec1f086971baa 0x1ff66ed81c6820f 0x1ffe00083772029)) (q (w 0xcfc80148a185fa 0x1cda19fc7871016 0x157c0618c0102da 0x316449389a703ba) (w 0x1e1c17389b3168e 0x7fc19f81c70da2 0x26943198497015a 0x1ab4540849b1d4a))) (q (q (w 0x1c443138db91cea 0x19c40fa813d0e4a 0xcfe272847108da 0x126e238846d1ce9) (w 0x13443c38e8b1365 0x36dc75289a3015a 0xcfc47587110c4e 0xcfe0fa849b134a)) (q (w 0x126e3bd85f70159 0x1b4c7af46d1934e 0x151c0b48d27178e 0x12d420f8c190e0e) (w 0x1e1c4d981f50e4a 0xb9c2af877b015a 0x19c4368880b038e 0x418461044b5827a)))))) (q (q (w 0x26942d3860f0eaa 0x49c2a28585020e 0x299c55f83271eee 0x236c46f88230f7a) (w 0x29942f783bb11c2 0x1b1c64e857d0a02 0x12d44d186271b56 0x26cc05682e70e76)) (w 0x202c3c3877b038e 0x19c419f86d10abe 0x1c94102896d135a 0x41e0fa813d0002))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,1099008067021627588),(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,1824030971037630470),(17,56497869158019043824780075127055523860),(21,12544200348019940556805),(22,128450877253388956818538501),(27,116561655931021),(31,59243416400319521383055493),(33,2535541387120652006365216280641561),(35,980563363679048018061489979436),(37,10551960982613844508679),(40,1121523314164293729),(48,9076798002144061571207),(55,10330559509787341668357),(70,8301940153461960220805),(79,138550613057660),(84,1013422626637553797),(85,130302598029444),(86,139654688727166),(92,7637744768020833730696),(99,25388475337674377253666820),(100,423374100778622995),(103,75263823593770421912248452),(104,4990076945549871644891738849583251),(105,571994494808431418821982707844),(106,619044377583625476291826188443),(107,114857140382338720541147205),(108,7748474768760792842387),(114,123615801299341883471872004),(126,15717068780756244143063044),(127,309510399661903950636539674648),(128,118211795869897),(131,9187518985784663736344),(146,761166618121920597),(150,3468379716618840866835),(155,239478005721006349672821270983615739864671376789094404),(158,136904701190168),(162,1396163716596441095),(166,1099009716289028260),(167,3449191),(168,1396172514904227881),(173,1013431426018943123),(178,562997786539630612),(179,950360688592978068),(194,626467786099326739774585774268),(196,9298280511172125073473),(197,136900472733736),(199,1927609368179474524),(200,574470677118448066485179187353),(202,200118431686700),(207,62870636581021727692275848),(208,841831266642862133021270769670),(209,9002970478057132163219),(210,5111711971772587458231506138464396),(215,732948758678933967724783665156),(216,572010483352567861),(220,1261023840260243464),(223,105562780213273),(227,1474612),(243,7933005276386017091719),(247,12986944728737795022865),(248,15089819494550180372486),(249,563003285574426689),(250,136904700592152),(252,574474001627545014367587459225),(254,136905036996771),(257,11363433067675876753413),(258,12886237208),(259,31133308234798268361678868),(262,1148541614467260563),(267,810742502202318980),(276,262474118076930293647676858374),(281,2398355979149968146454),(282,126455112851590),(283,126455515504777),(287,767607451451925758543548063766),(296,3449113),(297,15790975927630359339028),(298,572024229395660865),(299,9187518990734614405257),(300,8782597827190822239202303862407186),(303,1117016417478754461),(311,17614096561584327188257083269163991089),(312,307041168527758110209454997532),(314,76171329606201894363226164),(316,2109610781212689651809977171755033),(318,4612122914324849532953),(320,16980435108),(321,102266259734690),(323,1585336894333091865),(330,382841706481360921),(334,436899747228958745),(335,4990047236500344108470494095163436),(344,631425288912419899384035377314),(347,74357498236005667501834374),(350,96717644530288697423503385),(351,40878426359450087458611458900663386260),(353,517282369375186869726752533728843304239136),(355,9076811514592278274198),(357,810733705035423879),(359,106115355779234),(361,591805464962424588981524570308),(364,959356339216719933),(369,129757943079075),(373,15385134050510213914643),(379,102266662445202),(386,4686035995257544867872),(388,20771337592410081520240230993746149422),(393,846777897163456660),(398,134155989524643),(399,63144820938417884861338469122250555396),(400,15237560097920201842711),(401,228702579736598),(406,255044967753962747923567861785),(410,284381915163411142192508139686907117213823999194505248),(413,101715093749800),(420,170428396429334),(421,127008023060646),(422,11363487112520337170452),(424,74357719601440902301991080),(426,1012719580152844817852717539348),(428,1441221704109391904),(429,1121523864994226360),(430,9076897086833086128283),(446,12987079838376621506589),(447,4686035998006323879974),(448,869298643609600157),(451,1139514621251829917),(452,4990007617582793537149608980389941),(454,139101174472756),(455,314470321470415540720478142508),(457,1139514621721690274),(460,136904701411492),(462,38388006895682650913644604),(464,1783483730917580844),(469,7121289988698641997972),(473,38387305766268417840873500),(474,210015244501051),(478,1720444884026638383),(479,17047224511),(480,9187451443338951557268),(482,1396185707835727910),(483,4686035991409254072349),(489,67133782264491002992910818701006700609),(490,4686035998008135983121),(492,80273342496835),(493,262470492295739760873408970758),(494,262474421489161483201370275844),(495,32039670540121858879045636),(496,1121517267924459668),(497,887298196832829572),(498,896305396087570564),(499,950348591616016516),(500,124804368744580),(504,490931946432856068),(505,106390084249001693230407705),(512,1396185707835703334),(515,954875284611965060),(517,1531277205459083284),(520,41875225674209645930340890209701494924),(523,56826647007790112698964401252653539334),(534,4990047236500344315688311944708230),(535,126457260597391),(536,1035945575865442438),(538,616562451695265934988211978372),(539,572010484829167681),(540,13758963876),(541,2629913),(545,1783483730447679532),(551,1062237182425375939430101565465),(552,136905171460294),(554,381133865048005235161358487813151174836228),(555,4685936918815998222361),(556,16980574304),(558,10330613570575056158737),(564,11806353092076257116189),(565,15053020595190753755202),(567,923326993851793540),(569,5111783781967674704429161278636185),(570,932334193106534532),(572,1860034479557951510),(573,986377388634980484),(574,2535563670948496279326200072478766),(575,8043748803320638677191),(578,2515281262251981731508037960089628),(583,126034501605920164077404172),(588,1121523315305259177),(589,16711999575),(591,571993587560425658023180025988),(593,8701468188776658409987367395074069),(595,990910129817288852),(596,1139533865390080096),(599,1396185709043785766),(604,309514329740872973494287368224),(605,631424986976031819071848169606),(607,8080529691580627828890),(610,8781663611061588770958),(617,262470492148165809933201719312),(619,1013429776953188485),(621,9187518996782935089321),(623,16979255381),(633,4612122911576070422557),(634,4686035998007800373273),(635,3579082731498989207584),(636,170157302256692433843703631796592034627590),(642,5050911796774265253632847017091241),(643,981902380739747986),(648,2743307479841811742632444068132711643627069460),(651,65289853441461269392728214),(653,70125704383946569150800036),(656,990910679573102740),(659,527425932573040667241065750621),(660,69824827408437),(662,6288156113757567189795192640692274),(663,32945590051500394952376348),(665,4462664967283055145954878994841733),(668,77078245444445487419154622),(669,73752592523266991143436312),(672,1860056473280561217),(673,999917878962077846),(676,1013428127551529110),(695,70125999509340898131648648),(696,126039076547078578135113781),(698,4021867631414518071340),(705,1531276106215890964),(707,9224493560170416922802),(710,628947897159993720095716720790),(711,15503909071),(713,38386863053417298377703444),(714,628949711360505988119847649435),(715,5172559208745083154613084496306308),(731,2150173130585465956269840052797468),(733,123709756711113),(737,9335151509363181977757),(739,9335065929424987136153),(741,9187469461036398715076),(746,35893435875760034625076810092987433105),(747,1135030266232471708),(749,29319845718424222372667412),(760,139654620438613),(762,292766964483620886),(763,1040471),(781,74357239909522245437104278),(782,343040685466027991641699281211697637982344),(786,126455716831366),(788,139649050722388),(789,75263749797769335767507092),(791,1139527816062607517),(794,129757942939812),(797,1823994134176776196),(802,886471457437845056170932953120),(805,616561847269145996190336491545),(806,75263749797780331957649573),(807,139654687866976),(808,136905171460222),(811,1071984270166769830),(812,10367642179909597126688),(813,99517144965267),(814,71939609662750368669941926),(826,138546787311701),(840,2211017883516157902312198535028742),(843,1121517267924459716),(845,29319919527907518755242016),(846,8194885793540530675556662273974297),(847,2515281262251981731506388558430236),(848,4686035996358532907030),(851,558506281070346284),(852,16711123040),(855,16711999614),(857,1044959372659728548),(859,5050891985501732191076794517225604),(864,1648378493358686257),(865,1765480330611507246),(869,42374132442593672772134381995492262023),(870,76775349870719781553152165),(874,1387177409069359124),(880,623960167806749844353124311081),(883,7261870235288784176543076104953894),(886,75264118773201901591314632),(888,77078282130749906077515828),(891,9335178530961013309619),(903,136899399221272),(919,238050777505840),(920,4611978786491987132438),(929,1720444882952626235),(930,17114652807),(932,9335151509363249086651),(935,9187519001732012531890),(936,10367633169960086642720),(942,1139548706783535252),(947,14093884496543895789647),(951,40878466961410817424020331675230109746),(955,69824827531317),(956,574469468081893935421320233092),(962,4612122915425703338009),(964,562985691508899862),(965,17114792060),(968,139100301221913),(971,93695662009124756369096708),(974,462804790350056340991316879557594156417028),(975,1751936540138848260),(976,1769950938648330244),(977,1261043631469543432),(978,26296350424617603303677960),(979,9002984002601855197205),(980,609140252142259762632718696595),(981,1769972931565568044),(982,16644841598),(983,1842008532686258180),(984,7748447747163028619411),(985,29319919505397767626555414),(986,38387896201692564689485856),(987,70125704383946569150800041),(988,75264709168092000781009061),(989,3210116313280722411545),(990,3547445),(991,139652338819167),(992,990910679572709509),(994,75264635327080755677700193),(995,136899398729752),(996,13208337187768711561257),(997,16644030588),(1000,4685765755087962161160),(1002,3514649),(1003,3547417),(1004,214020291254243630300654520572190951057104303491694596),(1005,3350811),(1006,3416349),(1008,3547421),(1009,3383583),(1010,604182749292372207810809282765),(1011,3547423),(1013,3252517),(1014,896314743211597958),(1015,2535541388934815503549003639029785),(1018,9187586561773334503608),(1019,3481897),(1021,3547433),(1022,534855084593248318369779728436),(1023,309517048606306346713332465668),(1024,15200680120022714261529),(1025,14942340130748496445506),(1026,9187586561773334364313),(1027,1842030525603495980),(1028,32038674262801896899411984),(1029,1121523864993964185),(1032,972894631460675720),(1033,9298276022417515315250),(1035,9002984003701568995476),(1036,19647332235247982129479712),(1038,136903559659584),(1041,3547447),(1042,37782510909645567746605080),(1043,756685010740740136),(1044,38387896273771601955635238),(1045,73752592536779443454517405),(1047,80273342496875),(1053,3547457),(1054,314468205850118609733897420808),(1055,1540340480477945881),(1056,435579043897361968613270922097335309008913),(1057,3252585),(1058,136899398991896),(1059,990909029500231833),(1060,4686036011752367030332),(1061,3449161),(1062,3481929),(1063,11806479192864883712025),(1064,314474552489432276285918773270),(1065,15975173135897138208809),(1066,14610298737421724516418),(1067,9187469458837173674137),(1068,3318109),(1069,900800198816596040),(1070,954843394345042004),(1071,1040453574143418569),(1073,136903560691836),(1074,19647258394216945212899336),(1075,1720444885033214017),(1076,1787965337157812228),(1078,828761849185149061),(1080,13023838211936069525533),(1081,3837386685926659637273),(1082,2398355975300804952081),(1084,64987179116064012466552977),(1085,37782141979249549630447638),(1086,864771401797632064),(1088,1134987379439861884),(1092,12544348973408069525572),(1093,1143994578694602878),(1095,963850593599782998),(1096,1035908187637710950),(1097,684627416702812184),(1098,13245230641827243393032),(1100,1126035163149123747),(1101,3481959),(1102,65289410679057909577621637),(1104,51177813401379026006069153740953370628),(1105,1008886589873487968),(1108,7822284264151601283133),(1109,2535563673064374704558034179661849),(1112,1441205211435089980),(1113,9187469457737461080260),(1115,4095636594410358423596),(1116,17114800359),(1118,1121520564177281160),(1119,940899719710366487994025615420),(1120,1040455222470844551),(1121,9076811512392852299977),(1122,135255434059974),(1123,123709353959560),(1124,136354073264332),(1127,123708548259973),(1131,1121523315439599751),(1132,423386198426787893),(1138,702640713217089569),(1139,463918595878305799),(1140,756683907134595081),(1142,990910129817165977),(1143,12618144956902162350105),(1148,102266460979345),(1149,609136625549358421578226147490),(1151,175928370536496),(1152,9076843046386605293731),(1154,9187478468785342161058),(1156,120960709206217),(1164,170428463538214),(1168,1585320400450560032),(1170,479135186863242090425314916847728757760004),(1172,1148538315999994006),(1179,1873550777474801729),(1184,968391031027835033),(1185,139103389163684),(1187,1139529467276370068),(1188,127007083225174),(1189,16644841596),(1190,170430141308981),(1191,562979092627169305),(1192,19647332235236435579535368),(1194,4612235510914549817373),(1196,11843278096073809510436),(1197,1480744659223180397313852478398470),(1198,11806353092076257017881),(1199,11806488217657465446417),(1201,19647332235236435579551764),(1203,136905238569156),(1205,6198795141428650868776),(1208,27808430103891370167140360),(1215,1000352269719158943043914375200),(1219,616564265379183795058802852008),(1220,9298280511169976664088),(1221,3579051193653321211912),(1222,1121489227089125521),(1223,574468561313742256951499489417),(1224,20771155043293590198915512338150006806),(1225,136904701501537),(1226,314474552969070144048794705945),(1227,9335043411426850447508),(1228,63140865403074276630440289066939695132),(1229,9297969744653746610197),(1230,2150145887743171632728846970822662),(1232,4612100396326377136148),(1239,12130544221903226470881691335905116169),(1243,8560239617486827618436),(1244,1787965337627713540),(1245,117111478493331),(1246,1720444883154198590),(1247,38388006841624610166013981),(1248,10330361346456203501573),(1250,1585320401323122720),(1251,604180331256179953477579325604),(1252,38388006895683750760792096),(1253,139103792021700),(1254,1711436585126027349),(1255,4685909893919564873760),(1257,136349240836228),(1259,16980148387),(1260,38094991948791392891315286621077065663944371568662),(1261,170428463259667),(1267,1720444884026400827),(1275,122406174390860263425384454),(1282,68010268698602296885616785),(1288,572025878663102529),(1293,130857387614409),(1300,15089828501747556081668),(1302,1711436585125765173),(1306,175926223011869),(1307,97020982960991158001016894),(1308,12618036870511105556559),(1309,626473226892776360596723966005),(1310,13023869716791220813832),(1311,2892057),(1313,3445638017387039262688155848982774025055281196),(1314,210015244755038),(1315,1182071540036068061029989426087454395779424265),(1316,114860497212369227316109380),(1317,1396172513494843433),(1318,3468379737510031597588),(1319,28412966809682178847457288),(1320,436896997308571656),(1321,12987070831177568067609),(1322,1387155418501259289),(1323,9408812373322977894601),(1324,3383639),(1325,309514329667063484699675951136),(1326,3383607),(1327,2547993),(1328,2287634973514098982932),(1329,46733606690841),(1330,210015244755041),(1331,3416445),(1332,37782916796576829731733536),(1333,37783433354953239219109920),(1334,7564052382712138514580),(1335,1044959372659425413),(1338,626472924070980610593578713256),(1339,1589840493758890006),(1340,53332488675393),(1341,9150274186628532019249),(1342,314466089639638481471992438806),(1343,96718677692073663508422681),(1344,134155922415812),(1345,9408839395470833500310),(1346,292754868647698440),(1347,170432825442329),(1348,3383679),(1349,3137917),(1350,571992889354297352),(1351,15089733919008555704326),(1352,7969952822025367494789),(1353,11363757328498918924313),(1354,11806488217657465602077),(1355,338960952845719805001915163970088553652372),(1357,977386677893398592),(1358,119302649348120),(1360,8117540287063797440665),(1361,7563957791726800871560),(1362,3210116313280856506393),(1363,127558516908205),(1364,572025878663045185),(1365,1144053410284159040),(1366,1724931989905735712),(1367,101715093651496),(1368,3449141),(1369,3416405),(1370,29319919527918515347783700),(1371,1139544861311574212),(1372,9003074081740625051817),(1373,29319919527919614859722784),(1374,9408852906269715611783),(1375,3514721),(1376,12986944723789791436832),(1377,4685909887870908629024),(1378,1261030437330010129),(1379,15827743316089871400992),(1380,309514329408655926586499080214),(1381,1040449724912705683),(1382,101709120864280),(1383,3449173),(1384,115465033918161135642271766),(1385,139654687866944),(1386,1927609368179343420),(1388,1139528917520589001),(1389,8191327264457543041159),(1391,4686035992508765741081),(1392,2629943),(1393,8781695128561727701157),(1394,136903425769556),(1395,689132662241525788),(1396,1112492474403037332),(1397,7969952819276588228756),(1398,227053312294950),(1399,1387155418031357977),(1400,136905774579798),(1401,73753072152125359902728340),(1402,16980549716),(1403,12987070831176427577376),(1404,7859141737249454194841),(1405,262470492037476332793191841836),(1406,1391682112235208764),(1407,9002857885867424587923),(1408,1139548159443697837),(1409,175926222913568),(1410,1121514518205604009),(1411,7933005284632488460420),(1412,139653010940109),(1413,12581147889260707692582),(1414,4686035998008136040480),(1415,1391681012522254396),(1416,9076770979996205637767),(1417,3416373),(1419,25692699239112873404039188),(1420,119307279974472),(1421,29319587432472643843104788),(1422,3514709),(1423,9297843613625530097688),(1424,73753035303672658330419349),(1425,1013428127148482695),(1426,3383655),(1427,8117540287063797440645),(1428,15384967400829044949012),(1429,1819512527466643500),(1430,127008694264009),(1431,136903425425472),(1432,11806488200064071442464),(1433,1855518784765788192),(1434,703187724824897537175839735820),(1435,1711436584052031539),(1436,4611978786491584528416),(1437,3121461),(1438,37783433305389451108917273),(1439,38388006895661207014055961),(1440,10330415389651463372805),(1441,1139528917520195737),(1442,8523538517),(1444,972894631594893460),(1445,55617266207344130883035289),(1446,7416460411876467294344),(1447,136903559987286),(1448,96723253011536644953047072),(1449,115464222261428487545389103),(1450,1099005867594719269),(1451,68725181423645),(1452,8707908162163903733966),(1453,1099005867595538637),(1454,9187433413538822389784),(1455,1121531562716496056),(1456,12987070831176628543513),(1457,170428664692761),(1458,74659729605326637284892836),(1459,4685765761686709780512),(1460,3449175),(1461,4612235510912603635741),(1462,572025878662881333),(1463,65288783381671362859958405),(1464,2629929),(1465,436899747228983361),(1466,136904701427878),(1467,604180935829842289425464361095),(1468,8560262140434176311432),(1469,136899399237656),(1470,27808503967456346931142676),(1471,257520848090832965900827885576),(1473,257520848017045989606123896840),(1474,257520848090832965900962103304),(1475,69952773394358380187920401386791182358),(1477,4686022485557972975654),(1478,9335034403677772824780),(1479,12987079838376621940768),(1480,421967749342159461738097653846165642330116),(1481,95668719894569),(1482,46525130010744942251767835077227315225),(1483,3449129),(1484,1720444885033271361),(1486,423386198090915860),(1487,37783433305411993916112928),(1488,154484739457046),(1489,169328817643556),(1490,1878069772278399036),(1491,8052809885368284702762095335383058),(1492,15385147558008749203476),(1493,14021056788617746849869),(1494,170428463489062),(1495,9187455947488468992152),(1496,38387896215219308503482400),(1497,572024229395562561),(1498,1585320401255964704),(1499,572025878663102544),(1500,170428664815654),(1501,2535563671855448907461402672087084),(1502,3514711),(1503,127007888580741),(1504,1261048029516038151),(1505,572025878662783005),(1506,1711437685778513980),(1507,572025878662758438),(1508,98967322140813),(1509,1589806406750928928),(1510,29319919527907518889558048),(1511,1531305793096949828),(1512,139104865755262),(1515,19647332235247982129446932),(1516,29319919527919614054105110),(1517,9187577554023518503065),(1518,38386973832950486069878801),(1519,1135012671898640540),(1520,37783433354935644885319712),(1521,9187383865151929393300),(1522,14942245541958624911366),(1523,3468379745757778223129),(1524,8523409190731657134287),(1525,572025878662783014),(1526,810733705034899477),(1527,1585381974309830688),(1528,4612068857384486019092),(1529,4949482415779595903190437416574996),(1530,114860497212360430753120276),(1531,6973441285742551375964),(1532,4686035998007800348697),(1533,123622995615123215392964633),(1534,1121526065158439108),(1535,11806353092076122742801),(1537,9187586561773535666329),(1538,9076811514592278274246),(1539,1585336894333091872),(1540,574473699433001609407595872390),(1541,3468402264857574031380),(1542,10330613552982870114321),(1543,1445724207111176252),(1544,74357940935341591244529842),(1545,4612100396326712680473),(1546,1112492474403037348),(1547,1071984268623085677),(1549,7969822193993922060423),(1550,3800443658184346378260),(1551,15385147574503101579341),(1552,32947139699609123953328172),(1553,9335151506614537322696),(1554,1711498158918287452),(1555,12986944728737727979552),(1556,257506036793998641153001570312),(1557,871594416375427377095636434969),(1558,229252201357332),(1559,65287897924442826694860933),(1560,136904701575352),(1561,9334881263145278742681),(1562,1022612829947960112727198457881),(1563,851279847053607069),(1564,9371594577066536345673),(1565,1711436584052219964),(1567,15385147558010427047996),(1569,16711139452),(1570,1540347084392816662),(1571,139103792021668),(1572,37781330218939061262123040),(1573,995365344825319489),(1574,124830151204862002941583385),(1575,572003885477265433),(1576,1860056471401144342),(1577,1860056471401144358),(1578,2287567419519688425480),(1579,572010484694687769),(1581,8117414155484079988869),(1582,1878051627853185044),(1583,9408965504506602864818),(1584,45641635600347819841929248),(1585,7969952822025031950489),(1586,1396172513494769689),(1587,846777897163235461),(1588,27808430166941764950343700),(1589,864776896871931929),(1590,1720444882952634419),(1591,9003051559345247076557),(1592,262469585601321000657611857940),(1593,12544222866021097775177),(1594,1711436584253612092),(1595,9076843046387410083975),(1596,314466089898014508338383159316),(1597,1022420481855627428),(1598,1022418282630906004),(1599,1148554259388358860),(1600,127558852305022),(1601,9408852906269715513494),(1602,127008023036070),(1603,99135754568056224505733137),(1604,4564091872093458728512109260570781),(1605,38387453479834795660148768),(1606,70126220906302428157116551),(1607,628938222100445480484151476256),(1608,8301827554674377588872),(1609,1121531561642492073),(1610,238049837957142),(1611,9224480049370997866674),(1612,1720444885033402430),(1613,3394583749617892139028),(1614,981897982156210240),(1615,1720545490481061935),(1618,1261030437799796743),(1619,10330505466592283009046),(1620,170432825565209),(1621,14130629332913497522198),(1622,75263749797785277611819032),(1624,208915598762076),(1625,990910679572783237),(1626,1711436584052072507),(1627,1720444884831576111),(1628,140203236450505),(1629,1720444882952527919),(1630,2720990398430949246601245379840721467725783048),(1631,1139542110049312935),(1632,11806479192865823432736),(1633,3800358069446904061959),(1634,170427591024662),(1636,10330559509787811454981),(1637,3925101313739088702876491449669232917922283552),(1638,16644579454),(1639,1008926177124515936),(1640,168797668150216573936684183442075429158916),(1641,1062268010808539364670174339093),(1642,519972560299795235629690440237428496515116),(1643,114859759342613973703311405),(1644,13208422760010325221414),(1645,1860038328989302806),(1646,1117016417478811854),(1647,8560194582591139094664),(1648,115465402853049207104331808),(1649,11806488233050628382752),(1650,108312969494662),(1651,10330505466592283009044),(1652,1441220604597854240),(1653,10920940888539839766533),(1655,1148555359436914878),(1656,1040449725718405270),(1657,9298118379386046562428),(1658,115465402853036562720612384),(1659,4361203391989789400602839052197981),(1660,14093884496543492988990),(1662,210015244632123),(1663,5111771402567281864138860839272596),(1664,8043748802220925706402),(1665,1117003217700716560),(1666,14905446628855839596585),(1667,8043744301370278731862),(1668,257511175503540295367743766536),(1669,1711471770773463132),(1670,136353469243408),(1671,8744738593318865789014),(1672,9408956488511255027847),(1673,38387896273750158592942105),(1674,1531274456948449348),(1675,2398355975300804935697),(1676,391859901187923993),(1677,1589840494832894014),(1678,1139547059999326365),(1679,4686022485558174384160),(1680,10920936402532599889945),(1681,62871780364736985262334088),(1682,571978045544669192),(1683,8523368657784785150088),(1684,136354073288905),(1685,572025878662783001),(1686,572025878662660121),(1687,1144052852139499615),(1688,227055661408321),(1689,3568292112821534112498423335988793390680842272),(1690,38388006895682650913603616),(1691,981897982156251301),(1692,69823546729544850930417811),(1693,122408425186410819356295234),(1694,154485544763414),(1695,119688342092277903713206338),(1696,74357239914028594649202823),(1697,4685936917165254262831),(1698,990909030104375449),(1699,12987070831177568526368),(1700,12987070831176427241489),(1701,12987070831177568362525),(1702,15503630509),(1703,75264155684696749931561094),(1704,999917878961578119),(1705,7859209291242790887558),(1706,70125667499476617243271303),(1707,8560262138234951311495),(1708,8560262142083443769477),(1709,1044952223887827077),(1710,31132238211055851418157078),(1711,972894630655205523),(1713,20771337599837721755763337266649415684),(1714,1144052860663341242),(1715,69823657410009289765077124),(1716,38387896273767753061204000),(1717,1720444885033402462),(1718,114852565098906733662429217),(1719,66498484090639526938181777),(1720,572017632325673008),(1721,18135842811238431282331656),(1722,170428664791065),(1723,1396172513696170031),(1724,421967749342159459622477478531062644752388),(1725,1148538315999994054),(1726,9408961004756541432034),(1728,12986944728737324933137),(1729,106389051217826614702506001),(1730,13023815693936053395461),(1731,138552827437180),(1732,1035941177416278183),(1733,21103644591356310488466182758950354988),(1734,29319919527919614859411478),(1735,572025877991792678),(1736,38388006895683748747452445),(1737,37782510954696409440813088),(1738,9076811514592278274183),(1740,3579060206902842753046),(1741,7785431311701242953865),(1742,1121531561642631352),(1743,4990042280206309504225034221305990),(1744,7969822190145161560199),(1745,232759023736076107084845989908),(1746,135805256892580),(1747,8117553797861740028052),(1748,1121513419163902150),(1749,9187550532977523703905),(1750,134156258173092),(1751,136905037242564),(1752,16913014908),(1753,9076770979996407218326),(1754,9187518996233044951174),(1755,134155922415817),(1756,136905171460193),(1757,14647097636781151133702),(1758,136903627710648),(1759,15053034108739421585474),(1760,1013428127954018461),(1761,29319919527921814218211350),(1762,4612122917624860639254),(1763,114859759342597481028755488),(1764,1540278906820018201),(1765,9076770979995400216723),(1766,1126036811544150194),(1767,70126220951342823417462991),(1768,169328817643540),(1769,9003002018649834406021),(1770,9187469459386929922181),(1771,38388006873149807557582873),(1772,9298113844446847803421),(1774,10330613566177009647636),(1775,4685909891719199367193),(1776,1148544913740734662),(1777,9187523500931043066009),(1778,1148544912062988454),(1779,1062966623538061476),(1780,16980574334),(1781,1044941228771451043),(1782,8117540287063193264261),(1783,38386973855492675073212436),(1784,1108012517094449353),(1785,9408884439714182586569),(1786,846776247090618516),(1787,1387155418836803613),(1788,4990047236500344324700459672862855),(1789,9187496469987362930820),(1790,8191327264457945718919),(1792,8523413693780588822662),(1793,9335178530960543547549),(1794,9187586568369598701721),(1795,9076770979996205965462),(1796,9150490364358582894632),(1797,4685909895569302102041),(1798,8117414155483744403489),(1799,9187325324955051303060),(1800,9002984002601856114836),(1801,123314344747336099095494722),(1802,1139511872942481555),(1803,2398355985747843219478),(1804,4611978786491584479254),(1806,1441187619047546897),(1807,562985691106295840),(1808,15680200877151237996552),(1810,58492928148270350067500758414794063878),(1811,1121513418693836948),(1812,38388006954232195318513696),(1813,38388006954232195318456352),(1814,626471413061253001856599474333),(1815,7859051652060552429701),(1816,1950128462002274342),(1817,38387195238940657974779945),(1818,14093884498192760496193),(1819,1441221704109490201),(1820,8560262141533687939208),(1821,70126220906298579530875015),(1822,1130525566757953671),(1823,127008022798471),(1824,14295834787),(1825,15385147560759206117436),(1826,119311306506264),(1827,175926223011865),(1828,968373436022988947),(1829,9003002018649833971859),(1830,227057674985566),(1831,1099005316161675397),(1832,3209972179399069605907),(1833,981897982155882520),(1834,1396185707835727894),(1835,238048629800985),(1836,1819512527936544812),(1837,1720444884026662977),(1838,1121523315238314152),(1839,38387453493361538668937248),(1840,170434436251698),(1841,4686036001307006148633),(1842,1335320),(1843,15385147558008279416877),(1844,89462466222551896017911816),(1845,115465033918153988346748953),(1847,5050924172547327232764194934005908),(1848,1441187619047645213),(1849,1261061223655587860),(1852,2693517391279912386585),(1853,118211795820692),(1854,8523368657784918974599),(1855,1040455223679312073),(1858,572024229797994543),(1860,4949482415779596011278479754231893),(1863,14093884498193632993367),(1865,138552828133500),(1866,12986944727637813633041),(1867,8781713155605829157045),(1868,959382182840967316),(1869,4990064567963310287404148496597126),(1870,5152356036976606814653965145800890),(1871,990909030104375444),(1872,1932097572630618137),(1874,140204444541154),(1875,136904700387367),(1876,262463237744553761983627837444),(1877,63171059984759941666963478),(1879,1945624866401779772),(1880,170432825843750),(1882,4612122914324513988633),(1883,17114652838),(1884,25577694894906750154112539950533017660213428428818),(1885,616566381442171051468853395624),(1886,574469467897426503481458761893),(1887,127007486189734),(1888,65289927187903518518485139),(1889,1022438075987951764),(1891,1585320401457225760),(1892,1121515609998917656),(1893,136903425753172),(1894,1116979029519540358),(1895,846789374361613980964590247961),(1896,1071984268623061157),(1897,3457034754751937715054166334824410208079593478),(1898,12544348973407935283220),(1899,8560307184677793996933),(1900,67103352950413652806238343),(1901,119687567288493311217205314),(1902,170978420686877),(1903,292766964483596310),(1904,1117003218775326857),(1905,12987070831177568526401),(1908,9076870068535266394247),(1909,7969822190145161552008),(1910,1396172513494868009),(1911,1950115267661439017),(1912,1076479072627450006),(1913,1261025489527685125),(1915,11806353092076256960529),(1916,9003051563742487937157),(1917,1121523315305357493),(1918,2089123),(1919,63475284052849770200481939),(1920,5050909320894186727920939218616524),(1921,1720444884832075841),(1922,8523368657784785150085),(1924,1044959371854258309),(1926,117661972291668),(1927,4685909891719535009814),(1929,74357498236005667501834391),(1930,17114652870),(1931,15089914069593136472110),(1933,139101711401124),(1934,11806208975238309740589),(1935,6641530511650326749316),(1936,134156258173124),(1937,1076487319165960318),(1938,314465182133603519358027694100),(1939,2398355985748044546068),(1940,1135026966690889852),(1941,1035947774888738918),(1942,4685896368825353682976),(1943,995412629462950021),(1944,134155586609321),(1945,106114147401768),(1946,1116984526607818884),(1947,14020088505352482988085),(1948,15385147558008749203492),(1949,14905446628856040955950),(1950,6198808639032118452264),(1951,8264952076524132671509),(1952,614083548268930287712825688198),(1953,8264843959344669401113),(1954,127006747828393),(1956,4685864848026344169497),(1957,2576140869556192473976843096408108),(1958,981897982155915292),(1959,6678405983748827086872),(1960,74357719601440902302277839),(1961,828759099802173576),(1962,15089819494548301324294),(1963,138555176239228),(1964,11363685274753373192237),(1965,16979918888),(1966,1116978479696093205),(1970,9076843046387410395302),(1971,8560230603689764896904),(1973,5132024102214232180264296217116804),(1974,14647043593583743614985),(1975,3579082729299630366742),(1976,436899747228958785),(1978,1148554809681035464),(1979,11363757328498919055401),(1980,9150274191577006022788),(1981,8523355139287777976469),(1982,770030744179842629739735072788),(1984,9335151509363719110844),(1985,136349642924065),(1986,702645111263600673),(1987,4685909891720541642777),(1988,63473212971790566438557358302467293212),(1989,5679649156072255238051612384763926),(1990,4686036001307006246953),(1991,140204444541135),(1992,76170813038783645434060825),(1993,124809201172684),(1994,9298127371192272715900),(1995,127007888842916),(1996,10331293679543891730452),(1997,38386863053417298377515028),(1998,8744801644812623724740),(1999,122113314174702018139258909),(2000,136904701149281),(2001,9150544413602230616196),(2002,96725429056282854917668884),(2003,103372345095982698601963542),(2004,119861063303365),(2005,3468379739159299039239),(2008,10330505479785952755729),(2009,1000352270494106844472881258528),(2010,238048629981209),(2011,572010484829003829),(2012,1076480171736342663),(2015,314466089898014505589604089878),(2016,29319587400947447055491097),(2017,1139531116745236676),(2018,2213847997219260776468),(2019,1117002668414541833),(2020,257511175503508768520681955336),(2021,17613995112394178078243424549562654726),(2022,8486511133005321936967),(2023,65894242622850078675615876),(2024,463918595274252313),(2025,123617277219031559224901678),(2026,2150158270771006118245676664365097),(2027,12986944719391476154397),(2028,1932097572630618177),(2029,7859128210505706209304),(2030,38386973855493774584840214),(2031,10330613578271906013204),(2032,1720513054888411201),(2033,70125667467950870096281735),(2034,10330415394599735599109),(2035,11806208965891655467037),(2036,1010191112170163810792387452994),(2037,959381083329470617),(2038,7859249837935705792647),(2039,1010196854899879905402200621122),(2040,572010483352510493),(2041,8560262142083443753095),(2042,119860794826885),(2043,12618036868861837647879),(2044,40878466961410820707698436323297886343),(2045,10330568530181004402708),(2046,2072640),(2047,4686036004053637832729),(2048,73752444949314405024342149),(2049,138550612819992),(2050,102770058275970783923052564),(2051,954848891298914397),(2052,37783433305411991298613273),(2053,138555176222816),(2054,76774611528019490816663605),(2055,11806208974137992618001),(2056,76772397918730644395302936),(2057,11363757328497979400217),(2059,5152341173534742342002605775437974),(2060,73752777022235678772707524),(2061,8117540287063797563573),(2062,119860593467525),(2063,940927521757171778295085572116),(2064,8744801644812623708296),(2065,616568497025313243742816223364),(2067,4612172452821238980628),(2068,1540298698364862486),(2069,17047683159),(2070,73752555643291296035217556),(2071,7895967656007152246870),(2072,1878069771338743868),(2073,5050896936657426440795632455557268),(2075,65969876568185734030741041998471602201),(2076,73752444949314405359919237),(2077,990910679572979859),(2078,2398355985748044521497),(2079,38388006936200201871032349),(2080,1135030266232430748),(2083,67402226679026490905428000),(2084,38386973855493776128262164),(2092,3813571725788089097428966604677465285943738412),(2094,9335178535360335151292),(2095,549711271869839665271319838870),(2096,12987079838376689000521),(2097,990909029500035219)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2579245 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17bc1dd81bd1761 0x41e3ca8106867f 0x16642d78fdb1959 0x3daa25ac91109f6) (w 0x3441f1460f801a 0x3b5c6fc8dcf1f52 0x391427d869707c2 0x189c388813d0e4a)) (q (w 0x3ec3ff40d18cd6 0x41c3e346d181ce 0x1f1e27e902c820f 0x1b823ffc49b1221) (w 0x3e840fa48bb8752 0x203c5448e34919b 0xb9c1b782fd015a 0xbdc0e384350d96))) (q (q (w 0x4f439282770426 0x36e43138711020e 0xbf60ff800f03ea 0xce4402840712cd) (w 0x1c9446682fd042e 0x7d46dc866b027a 0x10d663b8c8c85fb 0x383c06d840b15cd)) (q (w 0x11c42838dcd06ae 0x2554007800705fa 0x20141418e9b05e2 0xbe419c8d4d17b6) (w 0xf0c102813d0e4a 0x1b2433587110ffe 0x236c559873b1b72 0x189c75280ad1c6a)))) (q (q (q (w 0x71a17ec1f5020e 0x1efc17e835796da 0x7d43138ea5015a 0x3a9464742fd820e) (w 0x189c08383a70392 0x7d417e8ec90b4e 0x19ac3ff87251806 0x3a9445d80ac8a0f)) (q (w 0x141c0e387530c7a 0x4f417e89770c4e 0xea435742fd820e 0x44c4914507820e) (w 0x1ffe3a988ba8d97 0x12d62d384b5121d 0x41c0fa880b06ad 0x200a1abc67105fa))) (q (q (w 0x243c1e990611a2a 0x12045408c6f07d6 0x237c7298ab3157e 0x1da41788c1111b6) (w 0x1b2448684b50506 0x39740e38aa70d72 0x1c443138db90b1e 0xd5c48b89030dc2)) (q (w 0x4392863d0e76 0x1d4c09e83c3040a 0xbf4295810703ea 0xbf635785070ce2) (w 0x13f464b830b0ec5 0x1c3a185c7470b7e 0x264c0fa435785fa 0x12d60e48ac287a7))))) (q (q (q (q (w 0x13ec3af849d08e5 0x181c0688fa916b2 0x41c1e1820503ea 0x3b2c295866b0c4e) (w 0x3461e9835705fa 0x141e45c8f0d0159 0x141c2b58c030d6d 0x34421680070026)) (q (w 0xf4c1ab813d0e4a 0x218a068c66b0c4e 0x10b6068850905fa 0x100c7ca8b091acd) (w 0x81430387871502 0x41c45c82fd0786 0xd5c2af81f50e22 0x100c3078f288807))) (q (q (w 0x344284842d1016 0x4f41e986270cd6 0x2e32068c35705fa 0x12f46db8f2914ea) (w 0x189c6dc8e5d1d76 0xbf40fa813d0e22 0x19dc2b98c030cee 0x3461ab872501a2)) (q (w 0x2b417e87871b0d 0x34c20342fd9172 0x18cc6d7803d19ca 0x39742808df90d9e) (w 0x19ac6dc82fd0abe 0x34423887110c4e 0x7d409e872506ae 0x34608383c3040a)))) (q (q (q (w 0x2c6a083cd050465 0x1744497413d83a6 0xbf624c8e5c83eb 0x169c3aa8a531331) (w 0x269446588830772 0x13d42f38c4d0d42 0x1abc1abc1390e76 0x1cdc19980d107a7)) (q (w 0x71c39287150cee 0x1b243d482828807 0xbcc25e8d4d1b6e 0x1c54392888f1a9e) (w 0x19dc3138f0912a6 0x10b42118eba885b 0x19dc24c84031b72 0x100e0e387871d26))) (q (q (w 0x10b633b8ebb08a1 0x3562280c79313fd 0x1bc18f44d789ae 0x20c446587cd1046) (w 0x4e46e4847910ee 0x10b218fc4f10752 0x283c4bc831f0812 0x2b43c989a913e2)) (q (w 0x19dc39b83330932 0x1e1c74987250e2a 0x3440e384030a02 0x141e0e6887a8807) (w 0x71c17e877b0805 0x100e1ba8d1285fb 0x183e8058a511411 0x1a862118c7708c1)))))) (q (q (q (q (q (w 0x19dc27086d31e01 0x1b860068fce8d6f 0x2b430787bf1c51 0x34463586b900ca) (w 0x375a307c6771b56 0x402c4d4893106ea 0x1b842e7860f0e1f 0x1dec05686b708ca)) (q (w 0x353c204841b0f0e 0x13ec27f85190d42 0x1264068870709fa 0x1c5433b87370666) (w 0x3c3a28cc5990e4a 0x228c4478c810272 0x357c6a9860f90fa 0xf92292c4090a4a))) (q (q (w 0x1492307c4090c1e 0x34420f842307f2 0x1c5433b87370666 0x146628c8a910e4a) (w 0x260a292c3a91fb9 0x126421646a19e7a 0x71c17e87930a32 0xfee1fd8532885b)) (q (w 0x1c1c27e8fb90ca5 0x1cdc7bd85230a42 0x36a433b87250e2a 0x14641f48d4e8a33) (w 0x1cdc19983fb2076 0x126439287150cee 0x107c211860e8a33 0x10b481d83fb0a32)))) (q (q (q (w 0x1cdc19982fd0f26 0x1c5406887250cee 0xb8a17ec1c70932 0x19c432a83338d9e) (w 0x228c1f483e500a2 0x4843e040518e4a 0x2c9a028d03b00a2 0x408c02884991b6a)) (q (w 0x40ec24c872500a2 0x268c27a89ea80a3 0x4e462687cd194e 0x148c187814c87f7) (w 0x189c39287150e6e 0x1b1c7d488d6829b 0x14841878398885b 0x53427e842c8a33))) (q (q (w 0x14ce028866b08a2 0x13f46188fa90a31 0x10a602885330852 0x189c335814d0ca9) (w 0x14429980630852 0x100c4d340518e4a 0x1420a6c73b125e 0x1a844b640518f26)) (q (w 0x269c1ba892e8807 0x14602881c68853 0x2d6414183070e9d 0x1b2436782e31b5a) (w 0x353431386710e2a 0x14646dc870e8a33 0x2b4820859901a2 0x1e4c61887870ef6))))) (q (q (q (q (w 0x14ce0e380511df6 0xbcc27f8d651b99 0x3ba41a888a304f6 0x25e43258ccf0d8e) (w 0x189c33880d10e4a 0x36e4363851884f7 0x19c43bd873704f6 0x1e4c24c87150e4a)) (q (w 0x4e40ec852484f7 0x17042e7827a86a3 0x71c02885330ba2 0x85480e839880a3) (w 0x11ac2648e5e84f7 0x273c0008bfb1d72 0x25741608d328a33 0x2a2441c8cfd0eda))) (q (q (w 0xea400087cd0faa 0x4ac28c452583b2 0x7641d48525194e 0x1dec2f780ac8a33) (w 0x1f3414f85408a4b 0x1f440b087890582 0x1cec09881c10bf2 0x402c4bc89a900f6)) (q (w 0x1e1c3c9852513c2 0x34439286710f2a 0x189c3bd80ad0932 0x149609887a2853f) (w 0x2e64299c8e10fae 0x402c4bc89a900f6 0x1e543c3879313c2 0x1dec056849901a2)))) (q (q (q (w 0x49c11f4541853e 0x208c3eb86051ace 0x7643b68c8b11c2 0x3834493423f8752) (w 0x268c4d98fc11c56 0xdc1f5823f134a 0x260a11fc407092e 0x8fc4b68975132a)) (q (w 0xc1c18682831822 0x36b40fb8215061e 0x1ae436486cf1b5e 0x163c14f85411b72) (w 0x1e5439b87870f26 0x126406887250ce2 0x189c38a877b015a 0xc3c54b423f9a9a))) (q (q (w 0x1ae4367814d1b5a 0x1e5439b83571b72 0x1c543bd80ad01a2 0x3a4c33887251202) (w 0x1440e382fd047e 0xc3c590429f8f0e 0x10244988451152e 0x26a409c831f0a0e)) (q (w 0x27fc4f88a0f12f2 0x8fc4808e93053e 0x1dec39b80ad0c4e 0x19c43ca87930f0e) (w 0x1c9424c82fd00a2 0x1460e3871501a2 0x2da41958ea71b91 0x3c0c47088dd1046))))))) (q (q (q (q (q (q (w 0x8fe06881390752 0x3c0c11f8c9511c1 0x8fe06881390752 0x1440688153175d) (w 0x8fe39d823e853f 0x195420482191549 0xea411f86b908a2 0x12a433a8ea5015a)) (q (w 0x15b44f889a913fe 0x1440688725053e 0x2a3211fc66b0c4e 0x1c9432886550432) (w 0x278403d866b0c4e 0x156c0e384db12f2 0xa7e06880510aae 0x2b439d85331e05))) (q (q (w 0x402c14f86b91d4a 0x25e44f0807b0c4e 0x155c2ad81c709b6 0x26a43c380d100a2) (w 0x8fe028823f0aae 0x276c6528cc91d51 0x208c3eb8ce31662 0xa7e1d480011076)) (q (w 0x158c2a8849b13fd 0x271a11fc051047e 0x3d1410788fb06a6 0xbf63138d4d0f6e) (w 0x260a11fc795047d 0x2b2021c96d0086 0x1ccc183c77b189a 0xc7e11f805101a2)))) (q (q (q (w 0xc7c3e68ca70085 0x71c00087350c5e 0x15dc09c81870f2a 0x14406881530a56) (w 0x70c219823f0c0e 0xbf2021c0d1047e 0x1c9433c83371202 0x54c29585770e2a)) (q (w 0x10cc11f860701a2 0x10e02181c700a2 0x13f4178835d097d 0x1b242168c370506) (w 0x189c6a68db91d36 0x1c54392855112a6 0x19c411f8051038e 0x163c3b2901685fb))) (q (q (w 0xa0c38a82f11822 0x36e436481c71a9a 0x54c2bb842b1e26 0x8fc303805101a2) (w 0x189c33887250866 0x23a40df8d24863f 0x1e54068819b0176 0x2ec39a83168177)) (q (w 0x16c18f870306be 0x2dd401b84910432 0x10ac46b8c770026 0x304461b858f0ce2) (w 0xbf42bb871505e2 0x14406881530086 0x353414184330c0e 0x8fc6dc86c9038e))))) (q (q (q (q (w 0x3bfa02dc7250c4e 0x14dc29e83e506ba 0x304413d805b056e 0x1c54392828305e2) (w 0x71c6a686270ce2 0x10c17e85770b1e 0x181c02880d102a6 0x8fc6dc86c90866)) (q (w 0xc74203839880b7 0x1c5402d800b03ee 0x10c17e8671038e 0x12bc28640438866) (w 0x1f3c3e68ab314ba 0x10e02186ae80b7 0x71c11f87150f89 0x10e02180bb8cf2))) (q (q (w 0xefa0cdc0130dc1 0x10e02187951172 0x329c3e68671060d 0x8fc3ca804318d6) (w 0x1aba0dfc0d10272 0x8fc52c8a891cd6 0x9ee3ca896d01a2 0x3fec0b080dd1ed9)) (q (w 0x442a827b0f9a 0x34409c823f18d6 0x248c4be879512da 0x167c6e1427b8086) (w 0xd4435742fd8bbe 0x366417e827b0b5a 0x4e40df896d1246 0x3443ca804318d6)))) (q (q (q (w 0x53450441bf847e 0x1ae47ba8787015a 0x8fc06881bf1b72 0x53602187950866) (w 0x22a426689350a31 0x2afc1e4861906ea 0x3c0c47088df1076 0xea4635873b200e)) (q (w 0x262c1f68518837f 0x6fc49d8a2713f6 0x1e5402186af00f6 0x8fc6dc86b901a2) (w 0x53402885510f0e 0xa0c1788c10837f 0x1b1c3648a81193a 0x262c1f583990426))) (q (q (w 0x6fc4a28927134a 0x1c9403d86271b72 0x1e5402181c70e2a 0x5342a8823f01a2) (w 0x1cec689414d80a2 0x1ae44c18403015a 0x189c6dc87871d4a 0x1e54491896d01a2)) (q (w 0x2ec0a6823f0086 0x27ac27a89de8087 0x14406885670aa2 0x27ba05dc043047e) (w 0x27ec582814d89ea 0x1e1c05680bb13ba 0x8fc0e380d10ef6 0x13d435740bb8086)))))) (q (q (q (q (q (w 0x156c4f780d1047e 0x3b2c028804313ba 0x14402187951536 0x9ee7ba80ac837f) (w 0x25cc4ef878707f6 0x7640df85670aa2 0x2ec33880d1047e 0x14402187951536)) (q (w 0x3a4c2ad89ea8177 0x1dec50880ac837f 0x14243c381bf0b4e 0x8fc05d80510086) (w 0x156c1e989a685fb 0x6fc17e89a30ce2 0x1e5405d85090f0e 0x10c11f805101a2))) (q (q (w 0x159c2a889de8087 0xdec1d282bc80a3 0x27ba05dc82d1656 0x8fe02889dd0ab6) (w 0x27aa15ecd1b0c25 0x40f20dfc1bf0ace 0xd8c5eb42fd86da 0xc7e1d482fc860f)) (q (w 0x286a114c2290789 0x19dc20f8e5d0a0a 0x40846d743519862 0x1e541a182570cee) (w 0x3440a9804305f2 0x1b4c22843539862 0xbd43d443578896 0x183c00a88fb05eb)))) (q (q (q (w 0xd4c1ab843508c6 0xd0c12b8e4f1e62 0xd443ca8db71be2 0x1c9438886271862) (w 0x34402182f902a6 0x14b461a42578cee 0x1eec52a880f14ba 0x1e4c12b435185ce)) (q (w 0x143c244841684af 0x5142c18a0f162e 0xb9c5f3878509e2 0x203c52c8a5d01e6) (w 0x5165778815163a 0x208c5b48fa70651 0x179c74788e111ba 0x27c46dc86af0d72))) (q (q (w 0x159c2b6804305ce 0x10cc3c38257037e 0x4921a9c0d10272 0xda422188430cca) (w 0xca4156835106ee 0x25e47be8c710c4e 0xd4c0798785141e 0x4392863d0272)) (q (w 0x15b433b80d105ce 0x10cc3c38257037e 0x315c05641258086 0x9f44d3877f055b) (w 0x10c09289ff13de 0x156c2b3856d01a2 0x10cc3c38257037e 0x235406b851486a3))))) (q (q (q (q (w 0xc0440a87bd163a 0x19dc1738bf303fe 0x189c38880f30b4e 0x10c068856713de) (w 0x6fc2ad856d13fe 0x35e219878704ae 0x27fc4f7827d1039 0x156c2b3856d01a2)) (q (w 0x10cc3c38257037e 0xfac28843538086 0x7fc50783990c4e 0x18f407981450f0a) (w 0x19dc06880430e4a 0x1e1c12b81bf0ada 0xd5e1a983510866 0xca441087d51ce5))) (q (q (w 0xb9c2268b750432 0x3441a981390086 0x159c1ab856d13e2 0x40a46b6435d84ae) (w 0x1f5446a840902ba 0x1ef415b8a59186a 0xc04003880f102a 0x1a8c14d81ff042e)) (q (w 0x1c941ae8daf0732 0x6fc33b82e705f2 0x8e402184330f0e 0x3441a9813906a2) (w 0xd5c313856d13e2 0xca21aec2570ace 0xb9c41187bd1142 0x1c41f82b686bf)))) (q (q (q (w 0x19dc17c8725042e 0x189c2b689f10472 0x3bc0ff835f10ee 0xd5c4fa835d01be) (w 0xd441a981390ace 0x10cc3c38257037e 0x6a21bdc04301a2 0x3c06a82f70b0e)) (q (w 0x113469b82b70e96 0x2b46d78f8f07ea 0x3a3c13b829b052e 0x2f241af88e106f6) (w 0x19dc17c872503fe 0x10cc3c381bf0ab6 0xd4c09c83510472 0x189c388892d13ea))) (q (q (w 0x15b44f88db90d72 0x36c12b856706ae 0x10c1ae80ef01be 0x3a3c35740d581a2) (w 0x864194882311c2 0x3541cc844d16ea 0xd5c4f88db90d72 0x10c17383530272)) (q (w 0x6fc2b3856d01a2 0x356219878704ae 0x57c4f8823d0289 0x4e40928fdf0652) (w 0x3ac2b3856d0c7a 0x20543ea880f14ba 0x6fc17380d51526 0x10c219878704ae)))))))) (q (q (q (q (q (q (q (w 0x1b8c76a412581a2 0x4944ff89ef01ae 0x3ac5498815163a 0x159c2ad81bf01aa) (w 0xb9c21982570ada 0x3563c380d10086 0x10a06bc7951345 0x49606881cf129e)) (q (w 0x58c28a843d0c31 0x1dfc51a89a8828b 0x2a4c589883306f2 0x10c17387872016) (w 0x32a405641a981a2 0x2a4c4078a5d0352 0x10c17387872016 0x26ca0d4c79301a2))) (q (q (w 0x1dec3ca80ad063e 0x34402181a9024a 0x34c5ac41258f0e 0x163c71f88810d9e) (w 0x25943138bbf1b72 0xbe43ca83430f0e 0x154433887370086 0x3440a987130e4a)) (q (w 0x40e40a58e068353 0x54c3928009000e 0x13ec2a8871301a2 0x10c75282ac8013) (w 0x1e1c0d489fb01a2 0x173c00b41a98c4e 0x3c8a11ec0d31c96 0xf94237847b0712)))) (q (q (q (w 0x8f627d86b9047a 0x3d345ac849d0d2d 0x8f400c80d31f52 0x13ec5df8dcf0666) (w 0x1c4402187250aa2 0x6671f866b0c4e 0x34e0b080df1ed9 0x6a40218d2b0d5d)) (q (w 0x37e411e41a981a2 0x154427d80090032 0x189c38880430e4a 0xa544f840198cd6) (w 0x3447c78d7d0032 0x24c44ab866b0c4e 0x10c3ca89a906de 0x335a00cc7872016))) (q (q (w 0x1ef4521883311aa 0x29542d885a11626 0xea439d836f0002 0xd0c71f83e2847b) (w 0x241ad86971c96 0x166411e89f10aa2 0xdbc00c80ad0ede 0x255c50789311352)) (q (w 0xb9c17c81530e4a 0x10c3c3900b01a2 0x19ac31387110f2a 0x2609281a90f26) (w 0xdbc5f08b551891 0x2b61d38e188033 0x6a60ec81258262 0x28240218d2b04f5))))) (q (q (q (q (w 0x3443c989ff0f0e 0x3742004c00901aa 0x3d643ab40439676 0x126c00440d186ee) (w 0x35619b81c68013 0x2f5a11ec3a91c31 0x10e212bc2e70752 0x9de27083f51d7a)) (q (w 0x300c60480070ef1 0x241e086fd1b36 0x26ec1fc86830ae6 0x36c0b2896a84f7) (w 0x14ac4ba893f04f6 0xa561c581c682cb 0x205a14bc8231759 0x149c0e342ad880a))) (q (q (w 0xbde0898e98856f 0xc7e11282271339 0x305a199c7951301 0x31d416143378d72) (w 0x15a41fc81908587 0x248c20189be8323 0x40fa1a8c75312da 0x7044b143538376)) (q (w 0x6ec1a843578262 0x27621a8c96d1246 0x1f3c3e685a114ba 0x1cc40ae8c9b06e6) (w 0x258a1abc1c106ae 0x8f40e3811f0806 0xeec06d87530262 0xdbc12b435d8786)))) (q (q (q (w 0x36c1ae890312d6 0x1b2c481435d92ea 0x25d41ae81c10376 0xd7e6e081c686bb) (w 0xd761ae833312d9 0x25ec09883bb06ad 0x36c4b789810012 0xd5e199896d06ba)) (q (w 0x2db44bc87931301 0xd5c4818111038e 0xd74199896d06a2 0xa440128ea88667) (w 0x35dc59a85130eb6 0x1f745598a670276 0x20c44198edf14ba 0x11a437286e30e7e))) (q (q (w 0x209c4bc804116d6 0x71c08281150efa 0x261406d897d12de 0x2604004897b074e) (w 0x25b40dd87530806 0x248c2d983331e66 0x248c20181bb1e4e 0x25b41d380db0ea6)) (q (w 0x25e2012c3331e66 0x2c4c419877d1162 0x71c173836f05fe 0x36c4c080250222) (w 0x3ccc4b683a7130a 0x169c64d40258666 0x26143be898086a3 0x7041a8897906af)))))) (q (q (q (q (q (w 0x25b41d380251206 0x9606d83331e66 0x71a1a8c33306ad 0x100c1b7811f823e) (w 0x258a1abc96d0ea6 0x7241d380db0262 0xd5c4b6835112f2 0xccc799802512ea)) (q (w 0x20cc616896a86bb 0xd5c1ae83c91206 0x25d41a889790392 0x3ccc4b683a7004a) (w 0x3c82012c0db0666 0xcce38e86ab1f52 0x2d021a8c59d09ed 0x179461343579eda))) (q (q (w 0xba4153905886bb 0x167453f83cd0dd6 0x296441c82ff1f4a 0x1f343ea8b131752) (w 0xa9e0ec836f0f9e 0xbfe2e783ff0a41 0x13c43ca8f7112d9 0x4440e3437b8b4e)) (q (w 0xe261b789a08223 0xe2e3bd8a111309 0x2ea2012c0251305 0xe663e782a70b56) (w 0xf4e0e3867d1805 0x169c3ca838b12d9 0x300a1c5c9751306 0x28444c143fba066)))) (q (q (q (w 0xf842cc879512da 0x1dec4c280250716 0xbce17981c68717 0xfea201cd931575) (w 0xd84557856b15d2 0x13bc09c84031206 0x25cc2078abb17b2 0xfee0e3800912f6)) (q (w 0x15ac3158e6f1541 0x100e0e38713155e 0x1bf429087b902cd 0x293a0b3c7130a46) (w 0x58a20bcda3148e 0x2e7a153c1d9054e 0xe82216c73d0b3a 0x2f3434d84b9050a))) (q (q (w 0x5046dd836f0392 0x169c1c484f11ede 0x16640b283fa8283 0x1e544b681c90806) (w 0xdee1bd89750bd2 0x7245ec841509f1 0x240c09c87ef0bd2 0x244bd896f06f6)) (q (w 0xdee3ca896d0392 0x299c2b3864d117d 0x14d420b886f12e6 0x25bc2cc85ab07ba) (w 0xbe4004897b12fa 0x368c07780df085a 0xe863ca896d06de 0x4cc1d08d930539))))) (q (q (q (q (w 0x5044ba836f0392 0x25b44b7897d0bd2 0x59448141338f2a 0x17a41bd81410266) (w 0x25bc4be879512da 0x25cc2078a5a82cb 0x724004897b02ca 0x1e544b6837b06de)) (q (w 0x5942d780fe82cb 0xdec1b781410266 0x25f44b781c90bd2 0x31ca099c79512da) (w 0x4cc4bb41419566 0x964c180250716 0x2dac0e986e517ad 0x1c74637413386da))) (q (q (w 0xa7619881c682cb 0xcc643588d517e9 0x16cc19887e10331 0xcc61c881c68333) (w 0x71a104c209038d 0xc540e343398672 0xc6618c81c6862b 0x71a18bc317038d)) (q (w 0xc6c0e341198232 0xc4e18981c68637 0x71a091c2f90245 0x46c0e3437b8e3e) (w 0x42608481c68237 0x71a082c105038d 0x4540e3410d821a 0x48609081c6822b)))) (q (q (q (w 0x71a187c30f038d 0x1c6c0e3438b8e2a 0xe8639081c68723 0x71a197c32f038d) (w 0xe0c0e342f185e2 0xe161c281c68707 0x71a107c20f038d 0x8540e342138426)) (q (w 0xd0e17c8342842b 0x85a1a2c2f90689 0xc340e3421785f2 0xc4618881c6861b) (w 0x71a1cac395038d 0x30dc0e343dd917a 0x100e63381c687f7 0x71a20bcc63038d))) (q (q (w 0xe4c0e3442d9282 0x10d663d81c68727 0x71a21ecc7d038d 0x32fc0e3444b9522) (w 0x114642381c6889b 0x71a248cdf5038d 0x21b40e344999c92 0x12a62e381c68937)) (q (w 0x71a257caf9038d 0xbe44db44bf8f62 0x13de47681c689b7 0x71a27cc65b038d) (w 0x3b040e345059bc6 0x14466a981c68a0f 0x3cfa289cc15038d 0x2d340e3451985f2))))))) (q (q (q (q (q (q (w 0x14b617c8bec8a4f 0x71a299cf4f038d 0x2d2c0e3453595d2 0x14f65b281c68a6f) (w 0x71a2a0cc33038d 0x38540e3455795fe 0x15b678481c68ad7 0x71a2bbc2f90f21)) (q (w 0x33dc0e345839ab6 0x171e17c8dfa8b0f 0x71a315c2f91e3d 0x202c0e343ab8756) (w 0x69617c81a48c5f 0x71a325d01b038d 0x357c0e3464d8eba 0x196e6d381c68ca3))) (q (q (w 0x266a332c2f91025 0x2a9c0e3466b85f2 0x19de17c8b768ce3 0x71a165c2f90595) (w 0x27c0e346799d2e 0x1a6e17c8986813f 0x71a350c2f9131d 0x146c0e346afa006)) (q (w 0x68e0d181c68a37 0x1de235bccf3038d 0x35340e346cb85f2 0xc2e18581c68d9f) (w 0x642369c82b038d 0x59c0e3419185f2 0x71e27280c282cf 0xbe64fc800913e5)))) (q (q (q (w 0x281a056c1430159 0x189c77c44e58be2 0xfe087803e8dc3 0x2cf2101c0ef0405) (w 0xbc438647038e76 0xe0c18d470d8e9a 0x10f431b470f85e2 0x88444a87c88e2b)) (q (w 0x1c7e67389e88e37 0x1c0a390c3671fa5 0x37b47d1470385ce 0x13ec2a78a568e4b) (w 0x296412890368e63 0x3352399c831106a 0x2a24446837d1d8e 0x3f9c3e687d70cb2))) (q (q (w 0x37409646599662 0x28c46a5878a825b 0x2e9c3eb8659111a 0x4b44e88a230e66) (w 0x19663718954825b 0x407a17ec3a705f9 0x151a399cb1314ce 0x35040a582c708fe)) (q (w 0x33720a5c5551186 0xb1e48487930202 0x1bfc38582f30295 0x11fe26f86748297) (w 0x19d637786ff0631 0x401239ac1bd180d 0xca239ecb131566 0x18c23a6c21f027e))))) (q (q (q (q (w 0x1d3e1fa86ad0cfe 0xf2472a834904e1 0x9c61d4883b1046 0x24bc0898be304f5) (w 0xd264a981b703a6 0x3fac1a0809b1ecd 0x2d9c10c822112ee 0xd2434180091402)) (q (w 0xd264f782e7169e 0xf0401c829b042d 0x1bec37e8da517fa 0xdb40fa8a088783) (w 0xb4c76841f586de 0x20cc80788f309d6 0x7fc10b83031626 0x90c32442d392ee))) (q (q (w 0x36a418184090476 0x235436b83cd0f7a 0x2ea479b8833112e 0x188c351875f1412) (w 0x2450086b30c6a 0x7d42cc83f90d06 0xe4169462393de 0x25dc00480db0c46)) (q (w 0x1a6c0fa8433047e 0xb4e4f7868307f2 0x389c00380311811 0x8fc00482d30d96) (w 0x27bc1fc86830866 0x136420e8da885a7 0x2ff4447849d0026 0x148438384fd042a)))) (q (q (q (w 0x19443418b491c4e 0x10cc11f89ef07f2 0x28242148304893b 0x2ff4325875f0b32) (w 0x1fd437d86fd15e2 0x1a0c1e18433047e 0x47c49781cd07f2 0x27bc24e81191222)) (q (w 0x10a46078b508c47 0x192c2cc875f1412 0x1acc31a87070d46 0x24440e68623061e) (w 0x127408f8119125e 0x1a0c1e18433047e 0x3cda214c9ef07f2 0x1e544d381f50086))) (q (q (w 0x147c2cc875f1412 0x1acc31a87070d46 0x1a0c3898433047e 0x341a021c9ef07f2) (w 0x119423086770926 0x24702825d1812 0x1724497423f8e6e 0xb4c0ec81cd13fe)) (q (w 0x187c4ff42d393de 0x24440b684650692 0x269c0fa823f05a6 0x27bc1fc87370f2a) (w 0x2ff20fac0db0086 0x1c1c23284611a1e 0x1a6c2e588b304ba 0x1cdc06d804303ea)))))) (q (q (q (q (q (w 0x2442021c9ef07f2 0x148411f82d304f6 0x269c4a980431c4e 0x10a44f783f90f2a) (w 0xdfa021c795134e 0x28244ff81f58442 0x1dec3c387931416 0x1e544d380091402)) (q (w 0x83c31a423f92ee 0x1e54503427b8d0e 0x13342f1880285a7 0x11921a4c6190c26) (w 0x281a214c67f1fea 0x226c66c449d8f26 0x28d45708bb88b97 0x8841d488288c3f))) (q (q (w 0x13e481783dc8c47 0x76c4c688f287bb 0xb9c1bf80190432 0x1cec1d4849d13fe) (w 0xf7450387110d16 0x2aa47644019940e 0x1c4400c86fb0e6e 0x12744ff834102a6)) (q (w 0x2d3c4d38a070d16 0x1e1c5034019940e 0x6600c837f9412 0x621eec7871411) (w 0x281a00cca070f2a 0xd2468244f98ef6 0x281c00c823e8c93 0x2cc47f38d8a8033)))) (q (q (q (w 0x59a11fc1d308d2 0x169c57389ef1d92 0x27fc0a985990b5e 0x28445038339093a) (w 0x282c24e89ff0032 0xc5a00cc37f09f2 0x269a0b3c3950222 0x212200cc01905a6)) (q (w 0x172c40f42d38e76 0x1276179831686ff 0x39046cd85691021 0x124c2ec44f99376) (w 0x17a456382528b97 0x66a0dec379037a 0x13e4129c49309b2 0x64234dc9bb09fa))) (q (q (w 0x66a0c8c69b0cfe 0x2ae423084950966 0x15a41fc871d0d0e 0x39046cd84fd0e0e) (w 0x6460c884f91376 0x13e40c8825308a1 0x38ea0c8c9bb09fa 0x6f451742538cda)) (q (w 0xf920deca131272 0x1146232845b010e 0xfa4230809b0b8d 0x26ec72083e513a6) (w 0x64480083f9082e 0x125633f871d0ad2 0x12ce1a086dd1ea5 0x26cc4d58f8d1351))))) (q (q (q (q (w 0x18d4314818912da 0x12cc1e087370dae 0x105c28487950ef6 0x16fc12984e705ee) (w 0x114426c84930026 0x39044dd871d2002 0x118403181911a8a 0xfe433f8569010e)) (q (w 0x6406d81bc84a7 0x11842df842104a6 0x105c24a80870026 0x131c2cc8b4905ee) (w 0x13642738d450926 0x644800867f08a2 0xfe44dd85690e3a 0x1aac5ac41919c82))) (q (q (w 0x1e920dec5d91f26 0x2ae2129c1cf06f2 0xbde1fc871d0dae 0x246c51782531271) (w 0x379c0ff825d1b3a 0x94e03281910dae 0x1c742848043140d 0x26a41828a168087)) (q (w 0x1e543bd83790396 0x285449888f51226 0x64402182531426 0x1bec27584e70cfe) (w 0x274315854305ee 0x16142df8b49005e 0x13ac26c81bd09fa 0x118422d849309ce)))) (q (q (q (w 0x166433f819107f2 0x2b647e181bc813b 0x406080867f07f2 0x24c01786a11691) (w 0x1b5c31a41cb87f2 0xbc01c846504a7 0xbe73d867f07f2 0x284c49c87031461)) (q (w 0x33c541891b145e 0x644720802f0c56 0xbe27d82c71cf6 0xe621c81ff167d) (w 0x65c09981ad02b1 0x20543ef89b10faa 0x1dec8098ab10f06 0x14240e780390c52))) (q (q (w 0x7fc73d80db0b32 0x119403285d90872 0xb1c08085850b96 0xe61bc83f90cfe) (w 0x1cdc3668277042d 0x33e21c867f0ef6 0x28bc49c80391425 0x119401880cf1236)) (q (w 0x14fc2ec85cb0872 0x107c080802f0b0a 0x6441fc871d058e 0x10c2017c09d0cfe) (w 0x3cda018c46d1b6e 0x1ef436f88d50d46 0x26c410b901304b6 0x410425e87991da2))))))))) (q (q (q (q (q (q (q (q (w 0x302421884530396 0x2742cc867f07f2 0x24e40c8891b005e 0x18a201cca2f03fe) (w 0x2d2469a87ed18be 0x284c27e8589039e 0xe420d8cdd037a 0x19fc2848a2f06f2)) (q (w 0x1c7404e80310b32 0x281c49c81911236 0x64448d8577005e 0x26c2018c02f140e) (w 0x10c4820879905fa 0x24e40188f971e36 0x2740c883f91236 0x1e1c8204031805e))) (q (q (w 0xc400484310f26 0x1762017c09d005e 0x1c1c044874f118e 0x19dc5a489470d96) (w 0x1c7401780070596 0xbe33f819107f2 0x1c1c27f8ed70245 0x1c74017851f0a42)) (q (w 0xbe33f819107f2 0x1d3c0448e390025 0x1c1c27e84db07ce 0x390428f8cb31c96) (w 0xbc33f83f90e3a 0xf9c26c8fec8063 0x390427f819b09b6 0x3f8a01cc67f07f2)))) (q (q (q (w 0x18c204ec01309b2 0xfa422d80cf8dae 0xe45a4810b07ca 0x170404e871d1c82) (w 0x19fc01780310b9e 0x72c214403987f2 0xbc01885c10072 0x11d2017c67f07f2)) (q (w 0x1c1c0cd809d0ada 0x47c5758b490f8e 0x194433f871d1c82 0x6f2018c3f9005e) (w 0xf9c22d864b09ce 0x39041f2846f08ea 0xfe401786510cfe 0x13847f940398062))) (q (q (w 0x1c1c225409d813a 0x27401c41018ada 0x19fc017810107f2 0x186451f8fde8073) (w 0x24e448d8a13039e 0x16ec01881910086 0x131c2cc8b4901b6 0x11ec37d80611fe6)) (q (w 0x1944720867f0202 0xfe4017864b0b0a 0x18d2018c03909fa 0xc439b86d7061e) (w 0x40423d8ff30df6 0x13f45a486511c82 0xfe433f802f0072 0x11ec7f980cf0e3a))))) (q (q (q (q (w 0xbc32881010072 0x19fc1fc871d1c82 0x13fc27e819a805f 0xe609c8fc48063) (w 0x29aa021c2311ec9 0x18639d8d69066e 0x333204ec0890a4d 0x78c05540cf97ba)) (q (w 0x117c02e80bd0182 0x33c47b82e10106 0x390404e89810442 0x284c2848433153a) (w 0x18d42a78a070ac2 0x3e5c50e867f07f2 0x2760178567000e 0x24e43e785af2061))) (q (q (w 0x36c08f83611bba 0x1a8c38e87150a36 0x10244c840ab8c6a 0x2ac1a3808908be) (w 0x4e404e8a9b03b2 0x14242198a9d0322 0x281c2b08a1313a2 0xfe4017854f0ace)) (q (w 0x3f64469409d8cfe 0x68c055c3610eb6 0x33e38382b713a6 0x33c09080ab0635) (w 0x1424219871d1536 0x1a8c384854f140e 0x284c04e82b70c6a 0xfe401785610ace)))) (q (q (q (w 0x2ae33f86b30e0e 0x68c08683d10631 0xf4418d40cf8e12 0x33c4e985830242) (w 0x159c38e809d0156 0x19fc3598709005e 0x2761fc867f04a6 0x284c2a785e9140d)) (q (w 0x2ae01785670ac2 0x1024067c7d71f15 0x4063098bd9111a 0x8641108eb71439) (w 0x73c2d781008243 0x48e50381390cfe 0x66c43b841d019d 0x13fc3a7853113a6))) (q (q (w 0x3a7c761865b09de 0x4e438e81010b32 0x8540918939023e 0x2741fc867f0156) (w 0x1584509854f140e 0x159c2848433153a 0x284c54e81c3005e 0x142401785670ac2)) (q (w 0x75c5f740ab8866 0x23dc60687d7111a 0x83c4c080ab09d6 0x153c5038139013a) (w 0x2a742b085671426 0x27601785090866 0x16bc74f811f1271 0x1364018809d0b32)))))) (q (q (q (q (q (w 0x159c50980ab09c2 0x1d8a04ec02f0ac2 0x2ae38e8e9f0622 0x110c1d1874308d1) (w 0x3ff47f3812d1662 0x2234441883b1512 0x73c51885e70c26 0x16642e889390eea)) (q (w 0x1c0438389810156 0x1aac78d863104f6 0xfe438e809d145e 0x14242198a9d0cfe) (w 0x281c2b08a131446 0x276017854f0ace 0x1ef4075834d1ff9 0x28c42f38613111a))) (q (q (w 0x7fc49c8775039e 0x2a741fc8f1b0ba2 0x158450985090866 0xbc2a78567140e) (w 0x234a055c599013a 0x33e3518f371d42 0x1cec2f381c314d5 0x33c4d887831462)) (q (w 0x19fc1fc86350d46 0x284c2848433153a 0x16642a78a070ac2 0xbc2b380ab145e) (w 0x394400d4101813a 0x2cac10b8a591fee 0xb7444182af116e 0x2ec46b4836906ee)))) (q (q (q (w 0x70c69a80610c26 0x1cec0ff8a2313a2 0x23242508d290bce 0x75c05f88f68037) (w 0xa6403084c3036e 0x232400d82931da2 0x24e42e085cf1a52 0x28c439d85e72012)) (q (w 0x2a7433f87830b32 0x158450985090866 0x28bc04e854f140e 0x40401785670156) (w 0x7642f484b88037 0x7fc00d8a9b06de 0x16640558a2f0202 0x284c2848433153a))) (q (q (w 0x153c2b38a070ac2 0xc200dc09d005e 0x1c7474f8ec30e9e 0x3b6a018c01b07f2) (w 0x2afc43486171a92 0x35cc40a806700da 0x23dc01880db0606 0x274426384eb09b2)) (q (w 0x764728836f1446 0x14242198a9d1536 0x159c50385611426 0xc604e802f0a9e) (w 0x3a7c22f8a591889 0x2e8c06d8065101e 0xfe409c8fc50f4a 0x6c2a78a070cfe))))) (q (q (q (q (w 0x159c5098a9d03b2 0x2a6c04e836f0ac2 0xc4219802f0a12 0xc42bb8a2e8063) (w 0x281c2848433153a 0x274017854f0ace 0x1e0c815406183fe 0x1842a78067940e)) (q (w 0x2a72030c02f0ace 0x284c28484330386 0x1b601785610ace 0x1e0c51885e7040d) (w 0x260406d8a1d140e 0x14242198a9d00da 0x3e5c2a785611426 0x19fc03086b31d86))) (q (q (w 0xbc2b3801b07f2 0x28e41aa846a8157 0x16742d5839910de 0x33c1b78733204e) (w 0x26040558a9b03b2 0x27442848433153a 0x281c2b08a131446 0x3e5c50e809d0a9e)) (q (w 0xbc2b38f1b145e 0x3b0c06d86350d46 0xfe433f80610d66 0x8451440ab8036) (w 0x28e4153815d08d6 0x16742d5839910de 0x33c1b78733204e 0x10cc54e8a9b0062)))) (q (q (q (w 0x284c51189d10a12 0x2742a78a070ac2 0x3c6c5178f97143a 0x18d4351802f0ace) (w 0x1843598ec301b6 0xc600d83f90cfe 0x98c0ae82191741 0x24e4831811d1c12)) (q (w 0x4e4173803906f2 0x10cc54e803105ba 0x153c503809d0a12 0xbc2b38f1b145e) (w 0x1843598ec301b6 0x8e400d83f90cfe 0x2b4200dc06d0156 0xbe5448a590bce))) (q (q (w 0xc62f985f90b6d 0xc6a030c0490f5d 0x13440f7406d8426 0x2ae3018fa8813b) (w 0x62a067c37d1249 0x964c08f5b004a 0x40603f814902e5 0x30842ba84ad13cd)) (q (w 0x32dc1528cd8823b 0x4b667286328247 0x4ce1dc82231759 0x175c01b84970821) (w 0x1454241802282b3 0x62e341862e8047 0x65e252836f0585 0x2df20cdcbcf0635))))))) (q (q (q (q (q (q (w 0x16cc27880ed039a 0x2479540ed88fe 0x17ec46441a39192 0x6f625b8f50835b) (w 0x14ac4f48b1915b5 0xeec53041cb8292 0x3eca0ebc1c30262 0x1d620f7cfe50c76)) (q (w 0x1e47e442078f4e 0x110400f80608463 0x12407e40618892 0x7e2248441003e) (w 0x12609581350f3d 0x3f68038dd91275 0x29220acc1590355 0x31a2129cab314ce))) (q (q (w 0x1c4067425b8dd6 0x2afc0b1815d1fae 0x83c01240cf8faa 0x976655876a841f) (w 0x161429a838d0bb1 0x7ac02c8d511b66 0x5246d081790a2e 0x125c2a98119053a)) (q (w 0x920f5c4f7085a 0x8541d5426984d2 0xa541894115822a 0x1bcc384831684ef) (w 0x1e643ca8a1284f7 0x1bd438583168527 0xabe17983188533 0x252424f42b7820a)))) (q (q (q (w 0x154c0f587fc8587 0xcfa0f5c29d0232 0xb8649c82c78b52 0xb1a17bc3c31ff9) (w 0x141c4e942c78e76 0x1272188c55d03ce 0xf5447b4337820a 0xd5614e8101069b)) (q (w 0x27a41aa811105c1 0x27e42d383cf0622 0xcdc4e9873b03d6 0x45608a829d06f6) (w 0x27e408882c71271 0x77c17042c783d6 0xc5c17882cf07ae 0x27c39d8115058e))) (q (q (w 0xa740f589f905ee 0x28c44b082930032 0x16bc169411586f6 0xe3404f82951272) (w 0xcfa0f5ca3106c2 0x7ac08a429d8b5e 0x5244e941158526 0x1e5408a41eb828e)) (q (w 0xa642a341158f06 0xa4e0a4817900b2 0x1344308872f1119 0x17744f481db0533) (w 0x35440438a7b11ee 0xb1414c408780fe 0xa660db8aaf1362 0x24e2163c3751799))))) (q (q (q (q (w 0xa6416388f703ba 0xa664d883a7036e 0x31fc14c874f13d1 0x1cac14985430bba) (w 0x26c40a4808702ea 0x4ec3c48106859f 0x2c2c401850d07b6 0xa641d385ed0bc6)) (q (w 0x287424086610442 0x2c1c21588c913d2 0x27c1678409084e 0x1bd427787070eea) (w 0x288c0a982050002 0x24a40208007001e 0x6dc3958293155e 0x5244d8808702ea))) (q (q (w 0x77477b88f6820f 0xb1c44689391076 0x27a14cc1b71dc6 0xe9c14c42cf8eea) (w 0x41c54185dd0533 0x26c40438175059e 0xa4c5578149022a 0x2a0a043c0190e56)) (q (w 0xe8427d8e1118fe 0x1fc43748aec820f 0x1e41d382490e36 0x88447b81ff058a) (w 0x28740f4831b0cc2 0x3b6437a870b0812 0x2af46418d670396 0x26c40a982050bfe)))) (q (q (q (w 0xa4c5578149000e 0x169c16741e98e56 0x27e40f48a13010e 0x640a48115020e) (w 0x29ec55188f6810f 0x20ec47f8ef70576 0x3b8c163888d1272 0xe9c16785a70532)) (q (w 0x31fc2ee89b10392 0x41c2488024820f 0x92c4ad8ab4820f 0xe9c16386e70656) (w 0x1d1450e86610442 0x724395804102a6 0x22343fd88230b4e 0x26c47718883164a))) (q (q (w 0x18ec675802a83d3 0x90c11d832b0276 0x7a41d388ff1a0a 0x299c65a8491004a) (w 0x20ec41187fb1566 0x169c771888d110a 0x10451189b10002 0x66407b80e48057)) (q (w 0x24e405e83750142 0x131c47b81dd11f2 0x2b0430c8e9508d6 0x2862d38a230002) (w 0x208c2488a4b0049 0x28740b980a1111a 0x152c215805900ba 0xc5c172870b05e2)))))) (q (q (q (q (q (w 0x1760a4804106f6 0x299c55f88310669 0x169c40d882114ba 0x1cc01382468143) (w 0x1ce195813b10d2 0x1cc11087451439 0x21546828835172e 0xe9c5608349066a)) (q (w 0x2acc0d081c90142 0x299c65a80411446 0x90400f40738b4e 0xfb437580cb064a) (w 0xdd44018bab18e6 0x212c47f83c91a0a 0x1cc44688871076 0x2acc53381a1196a))) (q (q (w 0xe9c2d380410002 0x7e51181c90142 0x2214674864911fd 0x174557801f1066) (w 0xac2f685e3074e 0x54c10280010392 0xb3c2d3872b1446 0x154c4fc81071362)) (q (w 0x21c58c85591426 0x11fa00fc1150032 0x1b945d2402b9112 0x1761e48e171066) (w 0x27e2039cc930049 0x17dc08a408789ca 0x1cec14e89388143 0x32e2fb8a16817b)))) (q (q (q (w 0x1e0c3ca80a11461 0x197c0018a1c8143 0xe123824f0442 0x2882042c0850049) (w 0x81c6e840e58bee 0x68a07bcb1314ce 0x1a1401241078fca 0x7a617b8a2e822b)) (q (w 0xb0a102c2650049 0x81e2ae852b1596 0xf341d182c1100d 0x8ee5988f170792) (w 0x1d34368813b1da5 0x419d8beb064e 0xb9c3ca8a230786 0x23843de88230776))) (q (q (w 0x906050836914ca 0x9040f38e2513d1 0x102c3ac8041140e 0x299c55f81df1d9a) (w 0x236c46f89391566 0x288c1dd8a651b22 0x28406d85ef0f2a 0x31a020c5a70e76)) (q (w 0x70448940c7804e 0x3d0c48941e78392 0x76447a42419f0a 0x76c489424391c6) (w 0x73448d424783aa 0x1a044e5424f9272 0x4b438b8ab684cb 0xfa438b86ab0cfe))))) (q (q (q (q (w 0x20cc5f280ba825b 0xdd41b9836717e6 0x1cec02d8253194a 0x222c1a181d9060a) (w 0x1e543bd8dbd128a 0x18b442e85a712c2 0x20bc351801b0cfe 0x2244110889307b2)) (q (w 0x220401283e91c02 0xf8c67283eb025a 0x16c0fe89d280b7 0x1e4c4b0405b87c6) (w 0x4b63c989d28177 0x95a05dc0bb07c5 0xdbc29181d901b6 0x3544458d65128a))) (q (q (w 0x1a2c1ad877b0f2a 0x154405d88a304fe 0x1c9c27d87131132 0x37aa0fec75307c6) (w 0xea45f04299867a 0x251416c81d90e76 0x224433080250532 0x1a8c4b080091cca)) (q (w 0xf8c72082e310b6 0x311c44080bb1146 0xa761f48ce50cbe 0x334c06a805b111d) (w 0x3cc46d88d30632 0x2fcc129875501b6 0x18cc0a984070d46 0xfac3888e65063a)))) (q (q (q (w 0x169c39d83e303f6 0x220405d88a310ba 0x16e1f48ce5188e 0x7ee32f829d13a6) (w 0x25a214ec1d90159 0x7ee1f181fb1dfa 0x251405d829d1145 0x39940fe888f0532)) (q (w 0x19f4623888107c6 0xd0a05dc3e919ca 0x3f44447835b0f2a 0x224433e80bb004a) (w 0x216c0048e6502a6 0x9d205dc3e31c82 0x1dec74e41fd8f2a 0x9fc27d87271132))) (q (q (w 0x88401242758012 0x7ec0fe80d510e6 0x9d4447840f1cca 0x1c441f48ce5188e) (w 0x216c00488910cfa 0x2ee05d83e31c82 0x2ec02d877b12d1 0x16e4e983e30cfa)) (q (w 0x171a05dc88113ae 0x1a3401241fb84ca 0xfa40fd88c883fb 0x11bc440847b00b6) (w 0x90a05dc0bb08ea 0x2437641fb848e 0x91e0ee8c2e8487 0x1b4a0b2c46d02c9)))))))) (q (q (q (q (q (q (w 0x22c01f42658742 0x59e1c88166807f 0x15d213ac7171845 0xdec38a427f8d26) (w 0xa760e08b028533 0x3082161c05b0b0d 0xea453e42c78d26 0x48e1558122859f)) (q (w 0x2d4a169c5e70945 0x7742ea42d98e76 0xb8e1c8830a85c3 0x3082083c71d020d) (w 0xd04012430b8516 0xb5616a8024862f 0x9216bc2d70049 0xb7401242098412))) (q (q (w 0xc76347802485bb 0x92193c6810049 0x19ec01243358cde 0xcf619e80248677) (w 0x92197c32f0049 0xb3401242df85be 0x25604a8024859b 0x9204cc0990049)) (q (w 0x23c012409b8136 0x2060408024811f 0x92044c0890049 0x8b4012422b8456) (w 0x8be1178024845b 0x92105c20b0049 0x24c01242118422 0x35606a80248127)))) (q (q (q (w 0x92130c2610049 0x98c012426784ce 0x8d611c8234804b 0xd1a10bc239042d) (w 0x8e41a242638472 0xcfe33e89d28473 0xfa402d86ab0c62 0x2ee05d88810722)) (q (w 0x18da1a0c59d1389 0x3e721a1c37b041e 0x1dec4e943458ab6 0xb0c508888b068f) (w 0x4b445142c38176 0x348444842c38586 0xf941258219190a 0xfa41bd863703fe))) (q (q (w 0x224c03d833f00b6 0xd26161887d0142 0x319410c8c851121 0x28444983bb150e) (w 0x222c3bf89d286ab 0xd243f88a5d06aa 0xb0e1f282c310fa 0x2ff431b829b042d)) (q (w 0xb0c4e9829b8e22 0xb0e19f805b07d2 0x90c0938ac910b9 0xf9c1f280bb0a96) (w 0x1812121c72708ea 0x7fc121c243068e 0x70c4e987110c6e 0x10cc23a847b1126))))) (q (q (q (q (w 0x16c19f83430c0e 0xc5c39b434787d2 0xd2638887270abe 0xd0a161c2c3068d) (w 0xb0c0e186610486 0x1e4c66781a31126 0x7fc237847508f6 0xd1442d87110c6e)) (q (w 0xcfc4e983e917fa 0xd22121c05b07ca 0x274c121862f0536 0x90e19f805b07d2) (w 0xb0e2ae809b08c1 0xcfe4d181911349 0xd0a159c2b31725 0x28444454343864e))) (q (q (w 0x169c3ca887d0ef6 0xf9c237847310ba 0x399423d875300b6 0x274c3c988a302a6) (w 0x1dec44543458176 0x274c33e829a868f 0x274a14dc3e900b6 0x90c0fb86370e22)) (q (w 0xa6c1f4805b064e 0x32041f286528537 0xd5644583e90d8a 0xd521b4c36f0609) (w 0x1e544e94355866a 0x1a94534437990fa 0xd1a1c6c4cd0b56 0xde41a2889309ea)))) (q (q (q (w 0x2ee05d812d1146 0xd52096c29b111e 0x4b44e943458e52 0x2ee05d89d2825b) (w 0x90c33e81f70c6d 0x274c1c583e900b6 0x16e05d888f025a 0x222a05dccb71011)) (q (w 0x79464841f7868a 0xc02121c0a305be 0x86077815f0042 0x71a0afc3a10635) (w 0xc9c36f41c785be 0x288c0048a188603 0xd1e3c389b2868b 0x17bc70543558f2a))) (q (q (w 0x185c2f58e1286f3 0x1e544d5438b8c32 0xa0a1ccc0090723 0x417a16bc2d7059a) (w 0x14ac4b089e91632 0x3cda1d1c47708da 0x7f423143ab8b4e 0x17f40d643c18136)) (q (w 0x1ab41ff8634835b 0xf4627d9018879f 0x3e621eac47102c9 0xdbc18188150faa) (w 0xc0e06d891b1362 0x28742b28fd11235 0xffc38e83d1140e 0x158c2b089e90b8a)))))) (q (q (w 0x1e341818a2e87af 0x18d476181ff041e 0x11b4356832716b2 0xf44503856508e2) (w 0x158c2e283ff0e3a 0x2fa181c3d70f32 0xc0a029c0c300a6 0x47c13b430387aa)) (q (w 0xf561fe846084ef 0x165a1ebcf2f1bd9 0x1cc41eb8d7b0b82 0x3660c080d887af) (w 0x3c9a1ecc3610625 0x4541a443e3874e 0x1c8c18b8b5e8693 0xf9e15d802487cb))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,6004207334693562736531824907157512),(2,207993875794555023565875363844),(4,2040039),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,14362550358),(13,1745097),(15,631424380373024951038085087284),(16,93097618525725993520513029),(17,56497869158019043824793587025449263124),(18,8560081975006121230376),(21,1531277205459083332),(22,128450877253388956818538501),(23,15237582622516415488022),(24,2576128491969815615465634470051868),(27,116561655931021),(28,3210003713942310035476),(31,7231862353554964619397),(32,58336316171198584658337877),(33,9076843046387410395271),(35,980563363679048018061489979436),(36,1751936540608749572),(37,10551960982613844508679),(40,1121515618521759816),(41,7674638256168252833927),(45,9798992004),(46,37782916652445147639054358),(48,8296317647994327530687072294838290),(51,16644751553),(54,9002857882568352759860),(55,10330559509787341668357),(57,1121531561642491944),(64,79723788034088),(66,84121834545192),(67,139654621479124),(68,110510113611816),(70,8301940153461960220805),(71,84121834528808),(73,110510113595432),(74,84122371432488),(76,110510650499112),(77,110511187370024),(78,12986944728737325260817),(79,138548733771828),(80,12953264180),(84,1013422626637553797),(85,9408843900169972523205),(86,562997786539630624),(92,7637744768020833730696),(93,7748194942241065057763209997778960),(94,1116978478018699361),(99,25388807397082652425232390),(100,423374100778622995),(101,139653009899607),(103,71282427402458384919758657875681157140),(104,114859316620756203868667949),(105,8052809881137044388154088483897365),(106,136901613223976),(107,136902620020800),(108,7748474770410060284051),(114,139653412601943),(118,391859901187727385),(123,8458368984751771350350179674325045),(126,1135023664799686749),(127,309510399661903950636539674648),(128,64986551926765506207555719),(130,84122639949876),(131,68010121106633660036661350),(132,86321663205428),(134,117107988783156),(136,86321931657268),(138,16712015912),(140,117108257234996),(141,86321663090740),(142,519972560360672176513188297011923326976044),(143,117108525670452),(144,140204375875623),(145,115465624213968196416708655),(146,562985691106246681),(150,80273342496821),(153,1396185707030372359),(155,239478005721006349672821270983615739864671376789094404),(158,29319587432472646057697300),(160,15385021453372368724041),(162,58492928527077281821234017083974688788),(165,68010010372119423100321844),(166,529902414568618331010683641881),(167,3449191),(168,1396172514904227881),(172,41875225651923098187490784342059417740),(173,1013431426018943123),(175,7859159749997756579892),(178,127008224485581),(179,9334881261495541506100),(194,626467786099326739774585774268),(196,9298280511172125073473),(197,1121514518205374516),(199,1927609368179474524),(200,14295834777),(202,200118431686700),(203,63144820480370397701593152072028954656),(204,37782068079683264107937804),(205,6896623436806820511134950149881908),(207,62870636581021727692275848),(208,841831266642862133021270769670),(209,119860593524838),(210,5111711971772292256281481385705525),(212,563003284097769497),(214,1117016417613045964),(215,732948758678933967724783665156),(216,572010483352567861),(220,1261023840260243464),(222,9076843046387410673871),(223,1135044009858662472),(227,7563885725885284810792),(229,9150584977884982599752),(235,572010482546974740),(243,123155503390753),(244,16644579452),(245,1117010915356762244),(247,3568500369119495685656052648375407914512433158),(248,15089819494550180372486),(249,563003285574426689),(250,38388006922706995980443689),(251,8523053361275547402280),(252,574474001627545014367587459225),(253,1008889889078911009),(254,15638011944),(257,11363433067675876794373),(258,8560118003803140194344),(259,69823399088004176815374468),(260,95118829191208),(261,11611185192),(262,1148541614467260563),(263,11073388584),(264,11074052136),(265,11611185204),(266,11074052148),(267,774709854475821097),(276,421971238626584757636342773433308958490630),(277,96218475716648),(278,127005338427432),(279,127004801294376),(280,257513593465923039463133675537),(281,2398355979149968146454),(282,126455045472297),(283,126455515504777),(284,1116998273119723561),(285,1012731670886960647221872500768),(286,4686035980413332357142),(287,3568292112821534100119627774984186879459794973),(288,1008892088639037473),(289,8301741978034516303912),(291,7969700589106730508421),(295,1116978479695929377),(296,3449113),(297,15385147566806989971524),(298,572024229395660865),(299,4685765761686911057940),(300,8782597827190822239202303862407186),(301,27808430027330176501858324),(302,38387896201690913408499734),(303,1117016417478754461),(304,8560118009300832780328),(305,1116998273120534569),(306,8117540287063797243956),(307,8560118009300832550952),(308,8560118009300698333224),(311,17614096561584327188257083269163991089),(312,71947041444919404058340413643203772438),(314,1139537714150539464),(315,7859182271294428389428),(316,2109610781212689651809977171755033),(317,1022420481855356980),(318,4612122914324849532953),(319,490934144717930540),(320,16980435108),(321,102266259734690),(323,1585336894333091865),(329,4990007617581981817374267178803252),(330,106115556941876),(331,238048428597286),(332,8560172056894273388596),(333,968354193227153461),(334,175926222913561),(335,71947041447395284874866505534908137497),(339,1393940871747516479141375800033539079272562696),(342,9002984003701568602245),(343,9002839860471584153652),(344,631425288912419899384035377314),(345,105014568730665),(347,9002839860471919697972),(350,38387453493361539474243616),(351,40878426359450087458611458900663386260),(353,70125630542932577147363368),(355,4021795574921199894572),(357,702645114753835061),(358,11879702568),(359,38386973832963681685807126),(361,1062190941012775680964485652501),(362,97318390079528),(363,102266460979240),(364,115464222261430136812830767),(366,12953460776),(367,11879456808),(368,4381522934052627903213456376086673),(369,626472017524212373508851015732),(373,15385134050510213914643),(376,12550823988),(377,12013690932),(378,74357940935334443680751763),(379,2072769),(380,14227914836),(382,35737684910105),(383,972894631258988692),(384,1071986467646341160),(385,123709622493389),(386,4686035995257544867872),(387,19647332230744382502076436),(388,20771337592410081520240230993746149422),(389,32947139699609123953328177),(390,103916265316404),(391,101715899752500),(392,614083246664772770601980952628),(393,846777896022474804),(394,9002857885867223318580),(395,136901614051368),(396,9002839868169239298100),(397,9002857882567748780084),(398,136904835670056),(399,2150190459327278751536607739977749),(400,15237560097920201842711),(401,228702579736598),(403,1908776),(406,255044967753962747923567861785),(407,106115287646248),(408,103915459944500),(409,1139537713949221070),(410,15638257704),(411,9002857885865545457716),(412,136901614051380),(413,128108608430120),(414,136902151184424),(415,864775246732394560),(416,1585335794821455904),(417,124257967702056),(418,876646),(419,136902083575872),(420,136903627317288),(421,127008023060646),(422,74958714050426115845750857),(424,4612122917624860950560),(425,4686036002954126204957),(426,16711123008),(427,8052809881137044388154088483864581),(428,1441221704109391904),(429,1121523864994226360),(430,12986944724889437282336),(431,1013428127953821748),(436,4686035995257544810528),(444,572010485164548121),(445,2007092),(446,12987079838376621506589),(447,11474428817081627369510),(448,869298643609600157),(449,103916399468596),(450,139100906020916),(451,1139514621251829917),(452,4612100396326712680468),(453,8276094666464844360088008698380320),(454,37782510878124768871424032),(455,314470321470415540720478142508),(456,136904633532480),(457,1139514621251829812),(458,139100905775156),(460,16710942784),(462,38388006895682650913644604),(464,16443416628),(465,74961592138863465479716936),(469,114852565035850290759737397),(473,38387305766268417840873500),(474,210015244501051),(478,1720444884026638383),(479,17047224511),(480,7969930299079226761256),(482,1396185707835727910),(483,4686035991409254072349),(487,127557644689572),(488,9003024538847128756420),(489,1121531561642238004),(490,8560262138234951237765),(491,631415616694129672019758039197),(492,828752501322260532),(493,262470492295739760873408970758),(494,136903559970902),(495,32039670540121858879045636),(496,1121517267924459668),(497,292766964684947476),(498,9408961001456932167720),(499,8560036937908456136744),(504,490931946432856068),(505,106390084249001693230407705),(509,851275997957562420),(512,1396185707835703334),(513,846777894210412596),(515,954875284611965060),(534,968391031027605556),(535,126457260597391),(538,1022420481855488052),(539,572010484829167681),(540,13758963876),(541,2629913),(542,1022418281489924148),(545,1783483730447679532),(550,1139542110049198132),(551,1062237182425375939430101565465),(554,381133865048005235161358487813151174836228),(555,4685936918815998222361),(556,16980574304),(558,10330613570575056158737),(564,11806353092076257116189),(565,15053020595190753755202),(570,932334193106534532),(572,1860034479557951510),(574,2535563670948496279326200072478766),(575,8322211925),(578,2515281262251981731508037960089628),(583,126034501605920164077404172),(588,968358592548855860),(589,828760198508224564),(595,990910129817288852),(596,9335065929424986906676),(599,7859141735599247138868),(602,572010484359241776),(605,631424986976031819071848169606),(607,7748326147773932134452),(610,8781663611061588770958),(617,262470492148165809933201719312),(619,70125999554385140944257157),(623,16979255381),(633,4612122911576070422557),(634,4686035998007800373273),(635,990910129816936500),(640,136903559741526),(642,9187523500929902125108),(648,7859209280796557885492),(649,1112492474402897972),(652,8264825944947502260245),(653,70125704383946569150660660),(658,153935990169608),(660,69824827408437),(662,702645110458195989),(663,32945590051500394952376348),(665,5608481308422950846488),(667,55617007907890002828402740),(668,77078245444445487419154622),(669,73752592523266991143436312),(670,74659729605326637284753460),(672,9334881253798960111668),(673,999917878962077846),(676,1013428127551529110),(683,9002857885865813893172),(693,1139511871331786804),(695,70125999509340898131648648),(696,126039076547078578135113781),(705,1044952223887433780),(710,628947897159993720095716720790),(711,15503909071),(713,38386863053417298377703444),(714,628949711360505988119847649435),(737,9335151509363181977757),(749,29319845718424222372667412),(760,139654620438613),(762,292766964483620886),(763,1040471),(775,38552297669042826323946995117030670361),(781,74357239909522245437104278),(782,343040685466027991641699281211697637982344),(783,292766964684996637),(785,38387896273771601955659817),(786,126455716831366),(788,139649050722388),(789,5756068781163868618805),(791,1121523864993734708),(794,129757942939812),(797,1823994134176776196),(802,886471457437845056170932953120),(806,1139548706783264820),(807,139654687866976),(808,972894630654926900),(811,1071984270166769830),(812,4612122919273859915805),(814,71939609662750368669941926),(818,9298276022415903858738),(821,9297843628468399939605),(824,127558516842548),(826,1112490274037334068),(828,8781713155605829156916),(840,2211017883516157902312198535028742),(843,1121517267924459716),(846,8194885793540530675556662273974297),(847,2515281262251981731506388558430236),(851,558506281070346284),(852,16711123040),(855,138546787024920),(859,9298118361792853803060),(864,1648378493358686257),(865,1765480330611507246),(871,15503564852),(872,309517049491786097645614063637),(874,1387177409069359124),(880,1099005316161634437),(888,77078282130749906077515828),(891,9335178530961013309619),(902,77078097897519442973646900),(903,9002853371271070253108),(911,84633957858827069777190932),(912,15089999660526313381934),(914,614084758375580238029186572422),(920,1148536116775346377),(922,1585336894333091869),(926,15384998935372755279892),(930,17114652807),(932,9335151509363249086651),(935,134155586871497),(936,10367633169960086642720),(947,14093884496543895789647),(955,69824827531317),(964,562985691508899862),(965,17114792060),(971,93695662009124756369096708),(974,462804790350056340991316879557594156417028),(976,1769950938648330244),(981,1769972931565568044),(982,16644841598),(983,1842008532686258180),(985,29319919505397767626555414),(986,38387896201692564689485856),(991,139652338819167),(995,9002997515050206601364),(996,13208337187768711561257),(997,16644030588),(1000,4685765755087962161160),(1002,3514649),(1003,3547417),(1004,214020291254243630300654520572190951057104303491694596),(1005,3350811),(1009,3383583),(1011,3547423),(1013,3252517),(1018,9187586561773334503608),(1019,3481897),(1021,3547433),(1022,534855084593248318369779728436),(1023,4686036000755102949417),(1024,15200680120022714261529),(1025,14942340130748496445506),(1028,32038674262801896899411984),(1036,19647332235247982129479712),(1038,136903559659584),(1041,3547447),(1042,37782510909645567746605080),(1053,3547457),(1054,314468205850118609733897420808),(1056,435579043897361968613270922097335309008913),(1058,136899398991896),(1061,3449161),(1062,3481929),(1063,11806479192864883712025),(1064,314474552489432276285918773270),(1065,15975173135897138208809),(1066,14610298737421724516418),(1067,9187469458837173674137),(1068,3318109),(1071,1040453574143418569),(1074,19647258394216945212899336),(1075,1720444885033214017),(1076,1787965337157812228),(1080,13023838211936069525533),(1081,3837386685926659637273),(1082,2398355975300804952081),(1084,64987179116064012466552977),(1102,65289410679057909577621637),(1109,2535563673064374704558034179661849),(1115,4095636594410358423596),(1120,1040455222470844551),(1122,135255434059974),(1124,136354073264332),(1127,123708548259973),(1132,423386198426787893),(1138,702640713217089569),(1139,463918595878305799),(1143,12618144956902162350105),(1148,102266460979345),(1151,175928370536496),(1154,9187478468785342161058),(1156,120960709206217),(1164,170428463538214),(1168,1585320400450560032),(1172,1148538315999994006),(1179,1873550777474801729),(1185,139103389163684),(1189,16644841596),(1190,170430141308981),(1192,19647332235236435579535368),(1196,11843278096073809510436),(1199,11806488217657465446417),(1201,19647332235236435579551764),(1208,27808430103891370167140360),(1215,1000352269719158943043914375200),(1220,9298280511169976664088),(1227,9335043411426850447508),(1239,12130544221903226470881691335905116169),(1244,1787965337627713540),(1246,1720444883154198590),(1247,38388006841624610166013981),(1248,10330361346456203501573),(1252,38388006895683750760792096),(1254,1711436585126027349),(1255,4685909893919564873760),(1257,136349240836228),(1261,170428463259667),(1275,122406174390860263425384454),(1282,68010268698602296885616785),(1288,572025878663102529),(1293,130857387614409),(1302,1711436585125765173),(1306,175926223011869),(1307,97020982960991158001016894),(1309,626473226892776360596723966005),(1310,13023869716791220813832),(1311,2892057),(1314,210015244755038),(1318,3468379737510031597588),(1320,436896997308571656),(1321,12987070831177568067609),(1322,1387155418501259289),(1323,9408812373322977894601),(1324,3383639),(1326,3383607),(1327,2547993),(1329,46733606690841),(1330,210015244755041),(1331,3416445),(1334,7564052382712138514580),(1335,1044959372659425413),(1339,1589840493758890006),(1340,53332488675393),(1343,96718677692073663508422681),(1345,9408839395470833500310),(1346,292754868647698440),(1347,170432825442329),(1348,3383679),(1349,3137917),(1350,571992889354297352),(1351,15089733919008555704326),(1354,11806488217657465602077),(1358,119302649348120),(1361,7563957791726800871560),(1362,3210116313280856506393),(1364,572025878663045185),(1365,1144053410284159040),(1366,1724931989905735712),(1367,101715093651496),(1369,3416405),(1373,29319919527919614859722784),(1375,3514721),(1376,12986944723789791436832),(1378,1261030437330010129),(1381,1040449724912705683),(1382,101709120864280),(1383,3449173),(1385,139654687866944),(1386,1927609368179343420),(1391,4686035992508765741081),(1392,2629943),(1393,8781695128561727701157),(1394,136903425769556),(1397,7969952819276588228756),(1398,227053312294950),(1401,73753072152125359902728340),(1402,16980549716),(1403,12987070831176427577376),(1405,262470492037476332793191841836),(1406,1391682112235208764),(1408,1139548159443697837),(1411,7933005284632488460420),(1414,4686035998008136040480),(1415,1391681012522254396),(1416,9076770979996205637767),(1417,3416373),(1420,119307279974472),(1422,3514709),(1423,9297843613625530097688),(1424,73753035303672658330419349),(1425,1013428127148482695),(1426,3383655),(1428,15384967400829044949012),(1430,127008694264009),(1431,136903425425472),(1432,11806488200064071442464),(1433,1855518784765788192),(1435,1711436584052031539),(1436,4611978786491584528416),(1441,1139528917520195737),(1442,8523538517),(1447,136903559987286),(1451,68725181423645),(1453,1099005867595538637),(1454,9187433413538822389784),(1456,12987070831176628543513),(1457,170428664692761),(1459,4685765761686709780512),(1461,4612235510912603635741),(1462,572025878662881333),(1463,65288783381671362859958405),(1464,2629929),(1465,436899747228983361),(1468,8560262140434176311432),(1469,136899399237656),(1471,257520848090832965900827885576),(1473,257520848017045989606123896840),(1474,257520848090832965900962103304),(1475,69952773394358380187920401386791182358),(1477,4686022485557972975654),(1479,12987079838376621940768),(1480,421967749342159461738097653846165642330116),(1481,95668719894569),(1482,46525130010744942251767835077227315225),(1483,3449129),(1484,1720444885033271361),(1486,423386198090915860),(1488,154484739457046),(1493,14021056788617746849869),(1497,572024229395562561),(1498,1585320401255964704),(1499,572025878663102544),(1500,170428664815654),(1501,2535563671855448907461402672087084),(1502,3514711),(1504,1261048029516038151),(1505,572025878662783005),(1506,1711437685778513980),(1507,572025878662758438),(1509,1589806406750928928),(1510,29319919527907518889558048),(1512,139104865755262),(1515,19647332235247982129446932),(1519,1135012671898640540),(1520,37783433354935644885319712),(1522,14942245541958624911366),(1524,8523409190731657134287),(1528,4612068857384486019092),(1531,6973441285742551375964),(1532,4686035998007800348697),(1533,123622995615123215392964633),(1535,11806353092076122742801),(1538,9076811514592278274246),(1539,1585336894333091872),(1541,3468402264857574031380),(1544,74357940935341591244529842),(1545,4612100396326712680473),(1549,7969822193993922060423),(1550,3800443658184346378260),(1551,15385147574503101579341),(1554,1711498158918287452),(1555,12986944728737727979552),(1556,257506036793998641153001570312),(1557,871594416375427377095636434969),(1564,9371594577066536345673),(1565,1711436584052219964),(1567,15385147558010427047996),(1569,16711139452),(1571,139103792021668),(1572,37781330218939061262123040),(1573,995365344825319489),(1575,572003885477265433),(1576,1860056471401144342),(1577,1860056471401144358),(1578,2287567419519688425480),(1579,572010484694687769),(1581,8117414155484079988869),(1582,1878051627853185044),(1584,45641635600347819841929248),(1586,1396172513494769689),(1588,27808430166941764950343700),(1590,1720444882952634419),(1596,314466089898014508338383159316),(1599,1148554259388358860),(1603,99135754568056224505733137),(1604,4564091872093458728512109260570781),(1605,38387453479834795660148768),(1612,1720444885033402430),(1613,3394583749617892139028),(1615,1720545490481061935),(1618,1261030437799796743),(1619,10330505466592283009046),(1624,208915598762076),(1626,1711436584052072507),(1628,140203236450505),(1629,1720444882952527919),(1630,2720990398430949246601245379840721467725783048),(1632,11806479192865823432736),(1633,3800358069446904061959),(1634,170427591024662),(1637,3925101313739088702876491449669232917922283552),(1638,16644579454),(1640,168797668150216573936684183442075429158916),(1643,114859759342613973703311405),(1645,1860038328989302806),(1646,1117016417478811854),(1647,8560194582591139094664),(1648,115465402853049207104331808),(1649,11806488233050628382752),(1652,1441220604597854240),(1653,10920940888539839766533),(1655,1148555359436914878),(1656,1040449725718405270),(1658,115465402853036562720612384),(1660,14093884496543492988990),(1662,210015244632123),(1663,5111771402567281864138860839272596),(1664,8043748802220925706402),(1665,1117003217700716560),(1666,14905446628855839596585),(1668,257511175503540295367743766536),(1669,1711471770773463132),(1670,136353469243408),(1672,9408956488511255027847),(1673,38387896273750158592942105),(1675,2398355975300804935697),(1676,391859901187923993),(1678,1139547059999326365),(1679,4686022485558174384160),(1680,10920936402532599889945),(1681,62871780364736985262334088),(1682,571978045544669192),(1683,8523368657784785150088),(1684,136354073288905),(1685,572025878662783001),(1686,572025878662660121),(1687,1144052852139499615),(1688,227055661408321),(1692,69823546729544850930417811),(1693,122408425186410819356295234),(1694,154485544763414),(1695,119688342092277903713206338),(1697,4685936917165254262831),(1699,12987070831177568526368),(1700,12987070831176427241489),(1706,70125667499476617243271303),(1707,8560262138234951311495),(1708,8560262142083443769477),(1710,31132238211055851418157078),(1713,20771337599837721755763337266649415684),(1715,69823657410009289765077124),(1717,1720444885033402462),(1719,66498484090639526938181777),(1720,572017632325673008),(1721,18135842811238431282331656),(1722,170428664791065),(1723,1396172513696170031),(1724,421967749342159459622477478531062644752388),(1725,1148538315999994054),(1728,12986944728737324933137),(1729,106389051217826614702506001),(1730,13023815693936053395461),(1732,1035941177416278183),(1734,29319919527919614859411478),(1735,572025877991792678),(1736,38388006895683748747452445),(1738,9076811514592278274183),(1740,3579060206902842753046),(1742,1121531561642631352),(1743,4990042280206309504225034221305990),(1746,135805256892580),(1750,134156258173092),(1752,16913014908),(1753,9076770979996407218326),(1755,134155922415817),(1758,136903627710648),(1759,15053034108739421585474),(1762,4612122917624860639254),(1763,114859759342597481028755488),(1765,9076770979995400216723),(1768,169328817643540),(1769,9003002018649834406021),(1770,9187469459386929922181),(1774,10330613566177009647636),(1775,4685909891719199367193),(1776,1148544913740734662),(1778,1148544912062988454),(1780,16980574334),(1783,38386973855492675073212436),(1785,9408884439714182586569),(1787,1387155418836803613),(1790,8191327264457945718919),(1793,9335178530960543547549),(1795,9076770979996205965462),(1796,9150490364358582894632),(1800,9002984002601856114836),(1801,123314344747336099095494722),(1803,2398355985747843219478),(1804,4611978786491584479254),(1806,1441187619047546897),(1807,562985691106295840),(1808,15680200877151237996552),(1814,626471413061253001856599474333),(1815,7859051652060552429701),(1816,1950128462002274342),(1817,38387195238940657974779945),(1818,14093884498192760496193),(1819,1441221704109490201),(1822,1130525566757953671),(1825,15385147560759206117436),(1826,119311306506264),(1827,175926223011865),(1830,227057674985566),(1835,238048629800985),(1836,1819512527936544812),(1837,1720444884026662977),(1839,38387453493361538668937248),(1840,170434436251698),(1841,4686036001307006148633),(1843,15385147558008279416877),(1844,89462466222551896017911816),(1848,1441187619047645213),(1852,2693517391279912386585),(1854,8523368657784918974599),(1855,1040455223679312073),(1858,572024229797994543),(1860,4949482415779596011278479754231893),(1866,12986944727637813633041),(1876,262463237744553761983627837444),(1877,63171059984759941666963478),(1879,1945624866401779772),(1880,170432825843750),(1882,4612122914324513988633),(1883,17114652838),(1887,127007486189734),(1891,1585320401457225760),(1892,1121515609998917656),(1893,136903425753172),(1894,1116979029519540358),(1895,846789374361613980964590247961),(1896,1071984268623061157),(1898,12544348973407935283220),(1901,119687567288493311217205314),(1902,170978420686877),(1903,292766964483596310),(1904,1117003218775326857),(1908,9076870068535266394247),(1909,7969822190145161552008),(1910,1396172513494868009),(1911,1950115267661439017),(1912,1076479072627450006),(1913,1261025489527685125),(1915,11806353092076256960529),(1921,1720444884832075841),(1922,8523368657784785150085),(1930,17114652870),(1931,15089914069593136472110),(1933,139101711401124),(1934,11806208975238309740589),(1936,134156258173124),(1938,314465182133603519358027694100),(1942,4685896368825353682976),(1946,1116984526607818884),(1948,15385147558008749203492),(1949,14905446628856040955950),(1952,614083548268930287712825688198),(1956,4685864848026344169497),(1957,2576140869556192473976843096408108),(1962,15089819494548301324294),(1963,138555176239228),(1966,1116978479696093205),(1970,9076843046387410395302),(1974,14647043593583743614985),(1976,436899747228958785),(1979,11363757328498919055401),(1980,9150274191577006022788),(1982,770030744179842629739735072788),(1984,9335151509363719110844),(1985,136349642924065),(1987,4685909891720541642777),(1988,63473212971790566438557358302467293212),(1992,76170813038783645434060825),(1997,38386863053417298377515028),(1999,122113314174702018139258909),(2004,119861063303365),(2005,3468379739159299039239),(2008,10330505479785952755729),(2010,238048629981209),(2011,572010484829003829),(2015,314466089898014505589604089878),(2019,1117002668414541833),(2021,17613995112394178078243424549562654726),(2022,8486511133005321936967),(2024,463918595274252313),(2026,2150158270771006118245676664365097),(2027,12986944719391476154397),(2032,1720513054888411201),(2035,11806208965891655467037),(2036,1010191112170163810792387452994),(2039,1010196854899879905402200621122),(2040,572010483352510493),(2044,40878466961410820707698436323297886343),(2046,2072640),(2047,4686036004053637832729),(2051,954848891298914397),(2053,138555176222816),(2054,76774611528019490816663605),(2056,76772397918730644395302936),(2079,38388006936200201871032349),(2083,67402226679026490905428000),(2084,38386973855493776128262164),(2094,9335178535360335151292),(2096,12987079838376689000521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2579245 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa6211822f0cad 0x36ca1ffc4050859 0x84453744059b3e 0x2782205c3350c4e) (w 0x374c31544118036 0xfd433f8b78882f 0x10761ba89be8837 0x18ca210c20f0a09)) (q (w 0xc62211c2690db2 0x13ec2024429841e 0x15402c8db2880b 0x2abc179842880b3) (w 0x45421044298742 0x9a431282048843 0x10b63bd8a168857 0x2852065c77b0195))) (q (q (w 0x284a218c6d50f0e 0x396448c40cb8196 0x1fd2220c2c11a0a 0x1af464c431d863a) (w 0x1b141f443ad875a 0x82413443e983fa 0x82611580570506 0x3d92224c01b13d9)) (q (w 0x19e2225c335045a 0x83c31a44518d56 0x2c8c02d4453864e 0x836106845b919e) (w 0x16a104c20904c1 0x3600b8013001a 0xa82009cc4f1465 0x5e10580a505aa)))) (q (q (q (w 0x1c5c35a820b0c65 0x214047812c814b 0x82e06589fe825b 0x186073850b00c1) (w 0x14541b080db02b1 0x2acc1f580371c86 0x23c02d41598b4e 0x1c3c166820904d2)) (q (w 0xadc19381110a6e 0xa861078aaf06f6 0x54005801100b5 0x460ef8b6e8017) (w 0x322200ac6b5002d 0x28140f284630b7a 0x155400584e90132 0xfac384819a802f))) (q (q (w 0x66e1bd86350c66 0x2acc5338c3b1da9 0x18c21541e58b4e 0xff41034063840a) (w 0x107c19d809b0586 0xc62103c34b045e 0x112c590828305e2 0x189c367820f06f6)) (q (w 0xc52161c3350016 0x8b413342d585e2 0x7da19dc335059a 0x112c6f9828305ea) (w 0x83c1bd8db70dc2 0x1ca43b286270d9e 0x35ba0fbc3e9066a 0x1c3414142f583ba))))) (q (q (q (q (w 0xec41db84428697 0xcc403643e98f2e 0x10d4590406d86f6 0x117e1788c108663) (w 0x1240ab87e9035d 0x2484401404999d6 0xeaa0abcbb51582 0x9fa230ce6707e2)) (q (w 0x6543ad446d8916 0x6562d38a671c86 0x390c3ad802907e1 0xa62d38a6703ca) (w 0x1d643ab85b104fd 0x11c606d81a488df 0xace75b87450565 0x11b2239c2e71eed))) (q (q (w 0x169c1d58e43196a 0x37721d5c36f14ce 0x431d8be50256 0x1d2c3008cee88db) (w 0xacc33c86ad001a 0x214a23bc6c50b1e 0xa4c3fe447b86de 0x154c27b81190ec2)) (q (w 0x1de03b89ae8527 0x152a240c5bf0019 0x92245cd8900be 0x154012c20f064e) (w 0x156213854b00be 0x9a2213c2111c5d 0x24e04981fd0422 0xd2a0e3c0a7038d)))) (q (q (q (w 0x3adc31386cf045a 0xb1c51642118016 0x1c74156422d84da 0x4c40dc4117822e) (w 0x9b67d484a68373 0x13ec2a981191c21 0x6c48642ad8742 0x6cc066817e8697)) (q (w 0x1a5478140cd836a 0x294716417f8d32 0xe867c08c46836b 0x17ac305823b1c25) (w 0x183411d846a8923 0x2bea11dc5e1099a 0xc1a1dec38f077a 0x94422742e985d2))) (q (q (w 0x2022183c8351072 0x397c6a18c8b0996 0xa5a227c3a90bd6 0x1db464588e1054a) (w 0xa5e1d485eb0d7e 0x2e1441180450451 0xe3c255888d14ee 0x34ec2648e5f0716)) (q (w 0xba478b8f3b15f6 0x8a612b836b0752 0x35dc112837f1d09 0x6d2152c2e7071e) (w 0x2c19a86ab0c4e 0x13c710881e836b 0x6d2022c133008a 0xa8c1528a1d0e2e)))))) (q (q (q (q (q (w 0x95c174836b0452 0x16943c389d11446 0x13e1d485990b36 0x964264888d0715) (w 0xd8c1b58f1715f6 0x1843048cba836b 0x208c119884d11c2 0x4cc1118045103e)) (q (w 0x6d414b8e1303e2 0x39c28581b105f6 0x1e1c4e88a23009e 0x1161d4859b0b4a) (w 0x1632027c38f089d 0x3182030c41f0e5a 0x28746938061098e 0x2bec69d84a1009e))) (q (q (w 0x274451186071e76 0x26c1d4876505ce 0xa9450e406186d6 0xdac1b1820700c2) (w 0x11458c89e90362 0x14ac62b891b0392 0x166c2d2878713a2 0x332022c7871bd2)) (q (w 0x322c47082a90fce 0x18613586bd077a 0x1aec72f40cd8bde 0x1bda099c5eb0992) (w 0x5471641f18e0a 0x5600587170d56 0x227c4708cf50c89 0x13c3314223911a)))) (q (q (q (w 0xdac78b8afb114e 0x2744511825705d2 0x6d2114c3a905ce 0x8a407381b105f6) (w 0x38b20dac9d11446 0x1ce438b8b010d56 0x2c15183871d0a 0xa5c40188a50cc6)) (q (w 0x288c2d2859b036a 0x1dd451881c913a2 0x2920dac599008a 0x1aac3b18e2d0e02) (w 0x29600583870e2e 0x2bec453804f0ccd 0x288c2d2859b1e2e 0xd8c1b582e713a2))) (q (q (w 0x17bc6a1404f8362 0xa5c40188a50cce 0x1dd41738a31009e 0x274451185a50b36) (w 0x1160da80450392 0x112027cd3d1bb9 0x3c5c5e540458f0e 0x132414b887f0c2e)) (q (w 0xea434f85b90bd6 0x20220dac9d11446 0xf2c04e836b06c6 0x237c41d8abf0792) (w 0x8a62f089bd11c2 0x23dc7e384d11979 0xa8c00a425993d2 0x6c41b08a230452))))) (q (q (q (q (w 0x2bd42f08259075e 0x27a43ba8a3103b2 0x564fc8b431236 0xd8c05a86bd1011) (w 0x12d412c8e5f06d6 0x76451185ef0362 0x2d0c48d8af5075e 0x2d64fc87751462)) (q (w 0xd8c12cc2ab116d 0x6c425a8e5f06d6 0x133405a85ef075e 0x27a400a81b508ce) (w 0x246c0ec81870ea6 0x27e43ba8a311686 0x28ea00ac599008a 0x1aac0d88bb30e72))) (q (q (w 0x27a426687751462 0x2d602289f90036 0x29415183af0451 0x6c4f48a311446) (w 0x2d0c48d81d90eea 0x59446440a58cbe 0x2d405281b482cb 0x28c400d89e9002a)) (q (w 0x61c3a985990eea 0x27e45a1891b03b2 0x20e200ac787008a 0x1160e98a95019e) (w 0x28c2052c6ab0601 0x24e405ac7751fe2 0x563c38015019f 0x18ac16589090809)))) (q (q (q (w 0x3fe1b780fe836b 0x17d2114c825145d 0x6a4114426b8262 0x5451785a70b5e) (w 0x34e06989628453 0x34c09483571371 0x94455f892110aa 0xdbc53f88351072)) (q (w 0x2bac46440d383b2 0x344452b83d70e4a 0xa5e00584fb0a9e 0x44e089871d0a75) (w 0x36f2152c36f07c5 0xf9c1e642a99312 0xa6c41980591622 0x1b5408581d91626))) (q (q (w 0xc5c49e8629123e 0x37541ad877b01b6 0x1c9c27d855107c2 0xf9202cc36f022a) (w 0x27f40d4890f1d92 0x4542cc852b00b2 0x1662d785a70452 0x162085c0f711b5)) (q (w 0x36c0eb405996da 0x3320ebc59907c2 0x4cc7098afb0fb6 0x6c41d7836b06c6) (w 0x61c066c5a50b36 0x7640eb80fd13f6 0x2450f8a2713aa 0x3320ebcc4313d6))))))) (q (q (q (q (q (q (w 0x3f44fd81870392 0x310c0eb898906b6 0x289c4ea811513d6 0x4a066c009143e) (w 0x27ec621876503b2 0xaa406685991212 0x541148059019a 0x562c781648027)) (q (w 0x169c2d781a91049 0x216468284b480b3 0x33634f85b90992 0x133472f82590969) (w 0x287207ec3af08ce 0x3f4066857d002a 0x288c0d8836b06c6 0x28c428481d913a2))) (q (q (w 0x16451785dd0eea 0x59600d801313d2 0x520d4c0590f15 0xd8c07e80cd0afa) (w 0x28c42f781b106d6 0x274451180590352 0x217c4f4850903b2 0x3f60098a1d02ca)) (q (w 0x334242848916fd 0x20ec3eb81ee819b 0x974470812f0252 0x3343a08581137a) (w 0x6c41d783630266 0x17bc330807b03b2 0x27a40d48a31019b 0x1644e88a230026)))) (q (q (q (w 0x3f600d80fd0a12 0x1ec6b981ff0501 0x3ac1b681d913d2 0x153c20b8cf08253) (w 0x13ec0a98129132e 0x8fa094c1870e32 0x1dd441c8a310446 0x19840b187d50fae)) (q (w 0x274451189e900f6 0x4a450e801b03b2 0x16b42cf836d01d6 0x28bc009859901fa) (w 0x315c51840fd80b2 0x28bc07e89f90eea 0x2d0c06740fd80b2 0x246c02c89f9145e))) (q (q (w 0xb146b8412981fa 0x2d6c76888f70d72 0x101c10b836105ea 0x3c84518803d0362) (w 0xa0433487750d56 0x142451787170c4e 0x3aac6ac412f81b6 0x39f42a3805b024e)) (q (w 0x157420f8acb0e5a 0x17bc1d78361030a 0x28c433981c90362 0x4c2cc812f0eea) (w 0x3f448d8059145e 0x3f609485a91272 0xe5c58084911fc1 0x2ca410b883311b6))))) (q (q (q (q (w 0x7fc51883eb007a 0xa043ba86ab1e42 0x288c00985990e2e 0x24e402c8a2f13a2) (w 0x287407e81290b52 0x3f60ee8878807b 0xe3c72d8eef11c1 0x6c41d7836b06c6)) (q (w 0x4c3ba8a3113a2 0x16942cd8059145e 0x287a01ec03d0252 0x2402c81298f0e) (w 0xb0478e412f807a 0x12441da876d071e 0x2974411883111c2 0x59611083a9078a))) (q (q (w 0x27aa0c2c2210789 0x27ec48e801b019a 0x61c3c389d5144e 0x16401e812f1886) (w 0x215c76540cd8026 0xf402c8599019a 0xf846ea81b4819b 0x240d4c4fb0aa2)) (q (w 0x6a44fd41b58e4e 0x6a639380090f0e 0x19f40c4c18906b5 0x3340d4878713f6) (w 0x33601e80590b32 0x166c3bd81651465 0x1e1c51380010b4a 0x16401e812f019a)))) (q (q (q (w 0x3e6c48940138026 0xf63c985dd06de 0x36c01e87930859 0xf6005890507c2) (w 0xf402cc79313e1 0xf442b8058807b 0x3361b78592807b 0x16643c3803d2015)) (q (w 0x298c489403d8026 0x11ba097c013007a 0xb6439d85f9045a 0x238421684731732) (w 0x208c5898a671062 0x8845dc881b14ba 0x2450689c306de 0x16c42d0812f0692))) (q (q (w 0xf400987872016 0x6d402c403d8f26 0x1dcc12b8a1680b3 0x9042d9836d2016) (w 0x1643c9852d1262 0x16601e80130b32 0x27c433e87870311 0x16cc354412f8f26)) (q (w 0x16409787931262 0xc201ec013007a 0xebc7ff87b5091a 0x246c4e88a231f06) (w 0x1e34517873b06de 0xf40098a13030e 0x4c01e8a130f5a 0xf2c21d871e8063)))))) (q (q (q (q (q (w 0xc47c18c4e80b3 0x28ba097c03d1236 0x4bc5e84165854a 0x59401e80131426) (w 0x246c01880f31f06 0x54c0894031807a 0x692097c4fb0a56 0x2fc0b680b304e6)) (q (w 0x2ce0538aa300a6 0xaec16d84710199 0x2cc7a040bf8786 0xf0c05380bf00a6) (w 0x7143da4053945e 0x7ac02980a791ee 0x2a4271873b075e 0x17f42ff81ad1462))) (q (q (w 0x1e34517836f0bba 0x1ffa029c55903c2 0x38744188a5d1dda 0x13b451888f7075e) (w 0x28bc02986210f02 0x14e2ac81e10f1a 0xebc0538095038d 0x17fc0d68a310e76)) (q (w 0x29e1b781e10bba 0x1ed402685f90d21 0x95c5b3823d17c2 0x1cec1d781c505ce) (w 0x1e042768a3111ee 0xdbc02980a70c42 0x4bc4fc878d145e 0xc40f0855913a2)))) (q (q (q (w 0xf42cc80131426 0x24e417e891a8063 0x1162026c03d0062 0x358a053c013007a) (w 0x6cc025876d0962 0x63441887e31512 0x3c9473880e301ea 0x288c2ee81bb075e)) (q (w 0x16d4026815306da 0xc449c80a7145e 0x13b447b404b807a 0x40fc0db81d10c42) (w 0x156451185990096 0x28bc0098a13009a 0xf40188939014e 0x4c01e8a130f5a))) (q (q (w 0x26cc69589068027 0x1e1c00987951352 0x26a42d389b28063 0x243a025c9a5007b) (w 0x1dcc555404d963e 0x180405540a78026 0x26d402589050d2e 0x29c3ca800b0b32)) (q (w 0x3ff2018c0310026 0x34ac51740a78026 0xc4509891b014e 0x13245568766814f) (w 0x26c40538ccc8157 0x1e64018c0310026 0x26c2053c0131362 0x2fe00980b38f32))))) (q (q (q (q (w 0xc60188793014d 0x381c2a285911191 0x3367fe8a2e814f 0x13ec08940e38026) (w 0x169c2d789f91272 0x16642958a1301c6 0x2fe05f803102a6 0x249c2d78ffd1365)) (q (w 0x2fc3ca80131352 0x215c3c3804a81c7 0x2fc3ca859901c6 0x2fc3c980130062) (w 0xc65878dd08027 0x2fe2e785c10019 0x1cc41eb85cf0019 0x38e005854f052e))) (q (q (w 0x284c48d8d2b1999 0x37ba089c2f7145e 0x133430c412f875e 0x26e441c8d3f157e) (w 0x76470b83c9179a 0x4c1bc41658752 0xe9c2f180d282db 0x288c009861315ee)) (q (w 0x1dd451781d913a2 0x34c7da888c81a7 0x28c43ba8a2f06de 0x27a450989b102da) (w 0x8a069c91b0226 0x20543e784a5163a 0x37dc39e86130c32 0x4c00d89f910e2)))) (q (q (q (w 0x26c41b681d91446 0x5b44d8402381d6 0x8c49c80e31462 0x1dd40978a308047) (w 0x27e4079827d145e 0x26c40ec80130046 0x44c509891b01a6 0x34e57b82c68047)) (q (w 0x28ba071cce912fd 0x80c1f840eb96da 0x143c28a87550dd6 0x3cc5898ab314ce) (w 0xddc143873b110a 0xebc63c41139d6a 0x28c439d8030825f 0x626005828282db))) (q (q (w 0xe020c6c00b07f5 0x2c1c941a58016 0x6ce00584748353 0x359a0dac00b1a01) (w 0x2c71641c78016 0x75e005851083a3 0xac20f7c00b1a71 0x2c47c42038016)) (q (w 0x8a600582e0842f 0xa82116c00b160d 0x2c16b423d8016 0x8260058208847f) (w 0x27e2005c00b03ed 0x2cc01141f796ae 0x93c135891a84af 0xb9c12b893906da)))))))) (q (q (q (q (q (q (q (w 0x97660989f884b3 0x148c3c080db02d9 0x13ec2a6871d0b92 0x95c1b780230026) (w 0x4c3c68a2f04ba 0x96448d82570046 0x5b60f7805a8047 0x7be3a3858b0ec5)) (q (w 0xe8a12bc8710c31 0x2afc60342598c06 0x9761dd8eed1042 0x24e47fe8bc3145d) (w 0x1e0c4d8426b9426 0x9ae1358a3104e7 0x39f400a811702d9 0x13ec29581531c8a))) (q (q (w 0x26c43cc826a822f 0x1cfc7338ea882db 0x4ec112883301ea 0x28d41f18b6b027e) (w 0x4c1d38edf0c3e 0xb9c1b689d11446 0x33c51740f583a6 0x5b4067c93901ea)) (q (w 0xa0e173866481eb 0x1e3451783530f59 0xa5e0b689391446 0x3d650e80f51426) (w 0x184c83088330475 0xdb4438873d04ae 0x27e207cc0f903a6 0x2d4509423b822e)))) (q (q (q (w 0x33fa05ac16d1272 0x86449486550de6 0x36c70b861f024e 0x154c27d83a707c6) (w 0xb9c396836d0046 0x28bc81f8a310d8a 0x24e450981d31446 0x3d40b680b50506)) (q (w 0x8ea05ac0f5066a 0x27440098a3101f2 0x24e40b689e91446 0x8c05a80f51426) (w 0x45c07a40b58eea 0x2d451781f70046 0xd4c51740b59272 0x2d614b80b481eb))) (q (q (w 0x7a207cc1bb0609 0x17bc49c83bb1b22 0x33c50e416d9462 0x284a067ca1304d6) (w 0x28c47f889b102da 0x7e20b6ca131272 0x37946bd87071a52 0x107c0b681bb9bc2)) (q (w 0x2d42ae80cf0ce6 0x5b63cc80cf8046 0x26c407a878d019d 0x24e45118a3102da) (w 0x2d40678023041a 0x5dc081812c816b 0x4b400840cf82f6 0x46067814703d6))))) (q (q (q (q (w 0x27e45a180ff145d 0x2d40c3802302a6 0x28c0f540cf8392 0x23dc04a80c302e6) (w 0x1045db84c709a2 0x27a4009855313f2 0x1e3c51782dd03be 0x42020c023016a)) (q (w 0x4601180b503be 0x2b3400880411999 0x1064d8802302a6 0x8841738bc703d1) (w 0x10602089b1143a 0x3d615f85030451 0x1064d880411999 0x221435e814115f5))) (q (q (w 0xdac1b181330dc6 0x9544e78613057a 0x7242f781b1075e 0x3aa096c9f901ff) (w 0x3ae05a80231686 0x288c4e88013025a 0x10450e8a3113d2 0x89473383aa825b)) (q (w 0xe9c1e48b391066 0x1e2c1b781c905ce 0x3ce410081948283 0x5b441980e282db) (w 0x38e1b781c9115a 0x4c0a080cf0081 0x284c0968041143a 0x54c56680108083)))) (q (q (q (w 0x332008c9b10046 0xb9c5098a31178e 0x1042ae80110442 0x33e1398a1d0046) (w 0x4b638b86ab0b85 0x43c11683c11a52 0xf02081c55d0206 0x43e2ae84d90832)) (q (w 0x4ee09f813b10d1 0x28bc0d883610259 0x1be482e414196da 0x8fc2a286df0dde) (w 0x29b44e981810a06 0x119435881cb07ee 0x50469488c90c0a 0xd84081855d0866))) (q (q (w 0x28bc0878d1d0362 0x8c04d80b516da 0x40e5098a3103fa 0x23dc26789bd1081) (w 0x316c30a883111c2 0x7ac53b8c5104e2 0x28bc68e8103024e 0x350c1b0836b06c6)) (q (w 0xea42f781b116da 0x288c4e880131462 0x2d40e482e7030e 0x40e011810f1426) (w 0x4ec5338e67008d 0x2f5c01382251066 0x312459c8e191982 0xe9c3ba8a2f06de)))))) (q (q (q (q (q (w 0x4c17381c90206 0x9e5098a2313a2 0x3bac231889d0459 0x19fc04b84eb03ba) (w 0x2974418895f11ee 0xb9c11082390802 0xf0c011855d016a 0x26f46c183bc808f)) (q (w 0x20e435d8a89157e 0xb1470e8d711062 0x40e1d785ef0392 0x9c50980471461) (w 0x11e0678a1d0082 0x2322087c2211c3d 0x43a09dc2591252 0x1dd4517810f8392))) (q (q (w 0x1040678027008e 0x1b52013ca1d1426 0x1e34517836f15fa 0x1564009817501b6) (w 0x7ac01180b503c2 0x71447b80950486 0x28bc008801306d2 0x2d401185590f1a)) (q (w 0x11e01380418f5a 0x612067c799004d 0x28c45e288d51046 0x1e34517878106de) (w 0x4c02380cf1362 0x3efa013c027143a 0x8bc13340478bde 0xd32067c16f1d9a)))) (q (q (q (w 0x77c0098173012a 0x1e0c518878f145e 0x2b344d882dd019e 0x9c19a801102a6) (w 0x23da04ac023016a 0x69401a84d10c3a 0x5ac19d8269176e 0x28c4067809503d6)) (q (w 0x1e3c3c18553145e 0x4456681df05ba 0x2d40a980131362 0x460138023066a) (w 0x20ec3f387d911fd 0x223407d80e7027e 0x31e453b836b06c6 0x17bc0d889cf0c26))) (q (q (w 0x72451189d11462 0x3ac4fc8035874e 0x2d40c380131462 0x31a04ac9e90022) (w 0x20cc70c813f0ae2 0xe9c5eb83c91032 0x1dd4517836f0392 0x2d40c38153012a)) (q (w 0x284c00882e7066a 0x46013802313d2 0x2560118117004d 0x299c0d086d10eb1) (w 0x87c26488db1566 0x2f1c5db8a650e76 0x288c0098ccd05ce 0x2544fc878f145e))))) (q (q (q (q (w 0x27a450980111362 0x61c3b28034818f 0x22140ab403593f2 0x1dd451780e30ae2) (w 0x288c4e880351462 0x19a44fc81c913d2 0x9c05a8013012a 0x4606380111426)) (q (w 0xad45c940358082 0x17f46fe84c50cba 0x14c12f86c7084a 0x15643cc89b1006a) (w 0x9c05a80230022 0x208c730858c8023 0x299410c88e11d7e 0xeec20f872d178e))) (q (q (w 0x11c2638f04806b 0x23142c6812703d6 0x28bc3c789b10392 0x28c417383bb006a) (w 0x107c2ae872d0026 0x284c0118011004e 0x107c2ae81ba806b 0x135c4e940418ce6)) (q (w 0x10401a8e7f1182 0x1574565841f0ce6 0x4601180270022 0x8e10e81230499) (w 0xc407b81550645 0xb9c39d83690752 0x304c4f8402786de 0x6cc0a48e068063)))) (q (q (q (w 0xdbc23d8eae806b 0x34ac4d940418752 0x1e544da87950f0e 0x1e4c3ca89071352) (w 0x2b3469589b4808f 0x11c0084053867a 0x98411b8268808f 0x443bd8046812b)) (q (w 0x2d63c989a8808f 0x76409283791465 0x285c013900a818f 0x13ec2a88787018e) (w 0x4a2013c7110f26 0x31e0048a2106d2 0xea40b2807112a1 0x40ec89f513fa))) (q (q (w 0x221458e8144819f 0x295439e88150f9e 0x33e17381d9019e 0x3bc4fa816513f9) (w 0x417380cf01e6 0x28cc51380fe819f 0x1e1c1b7800113f6 0x9c0ec80c7019e)) (q (w 0x33e3c389ea818f 0x9c06389dd04fa 0x1b8c35d8f02818f 0x2c745e0850f0342) (w 0x203c40a8a890faa 0x1e4c5068a0f0862 0x27844f885190012 0x1e4c01380c7142e))))))) (q (q (q (q (q (q (w 0x1e1c5b6891c804f 0x9c48f87931226 0x1dec02380110026 0x14c6de40278022) (w 0x2692023c01106aa 0x4c023801b0226 0x441aa8795136a 0x1e5405a80270866)) (q (w 0x34bc09740478022 0x7644fd8a330cd6 0x14c13e900c80a7 0xc2029c7870036) (w 0x14c805801b0f26 0x9c3c38013008e 0x404448e40278022 0x21143ca89070f0e))) (q (q (w 0x443bd8011004e 0x8845e38346804f 0xd2400489ab05ce 0x287a018c795136a) (w 0x72412e40478ffe 0x43c5194053808e 0x243c380531442 0x1e5405a40318062)) (q (w 0xc6018834880a7 0x1e1c80580410c9d 0x1dec1a4803100a6 0x460098011004e) (w 0x44009c5f7140d 0xc0c46440279462 0x2a3c1534031820e 0x179476d846b1eda)))) (q (q (q (w 0x14e20781d906a2 0x8432082eb1af1 0xb9c19483b501a2 0x866b58a670e76) (w 0x2d622e8a3f1b01 0x31e2d388511461 0x19e4d8801100cd 0x2760ed8bcb0139)) (q (w 0x3462f38a3708d1 0x12d2045c08b1ef1 0x2aea071c4d1058a 0x3ae0e985af0cb2) (w 0x9c3ba80ad145d 0x7240338011140e 0x2b3c015402780ce 0x65c13788d10906))) (q (q (w 0x33041e68619073e 0xdbc2d38833110a 0xae2f285df08fe 0xdbc5338461187d) (w 0x2b62d3838901f6 0x3de4fc81f308fd 0x208c47088670f59 0x281c3c68a2f129a)) (q (w 0x19c0138a130022 0x19e35c8c98804f 0x244207fc1911239 0x103c46c41078032) (w 0x3fe07f89ea821f 0x36643d98a8f1fd1 0xb9c09c8a4d1986 0x14c1c684428227))))) (q (q (q (q (w 0x1e2407780df10d2 0x4e401c8cc3065a 0xe60ec836f05ce 0x14e2d584cd1705) (w 0x37e01380111039 0x2e44220807d1cd1 0x206c3f987c317fe 0x2b431d87a11066)) (q (w 0x13c417388e70442 0x3ec073827d06de 0x2ae2f580aa80fb 0x9c1ee8b6d01bd) (w 0x4401385010022 0x2b60138011169e 0x14a206fc793004d 0x3b3c66d40e7881e))) (q (q (w 0xbe2f38a59005e 0x82077c355004d 0x1f34407882311be 0xbc43b886f177a) (w 0x179c742813911de 0x26b44cf840f0e76 0x26d401380091356 0x268a010c9a9015a)) (q (w 0x1e544d280210036 0x37c07780270ef6 0xf42ed89a88043 0x1e5407984f109be) (w 0x2b401380210f26 0x7646e281128043 0x28ac50b840f0072 0xe609c80011442)))) (q (q (q (w 0xf60568d190041 0x1e1c56f8ddf2015 0x3be01380ad0042 0x310c4fe80390891) (w 0x84004803d01de 0x2b401387930ef6 0xe63c984108043 0xf6004877b1441)) (q (w 0x2b4a056c77b0891 0x84083839901ce 0x392073c0270022 0x1efc013810f0012) (w 0x44010810701ce 0x2471989f281cb 0x9c3bd80e481cf 0xdbc39d810a81cb))) (q (q (w 0x6c06b40ef9732 0x179c22440f3804e 0x44010810701ca 0x843c380fe81f7) (w 0x3941a540ff804e 0x1b741e0410b8042 0x27b404d826900c6 0x1cdc37e80ef0c52)) (q (w 0x454004810b062e 0x3fc07980270e26 0x3940108a9d01f6 0x27f47db89a481df) (w 0x41c013879501de 0x9c3bd80110042 0x3ce07280fe81df 0x245448381f5123d)))))) (q (q (q (q (q (w 0xcfc01080270012 0x288207dc0270f2a 0x11e0138009008e 0x3ec02381f50891) (w 0x3bc07280f30ea6 0x3b2a079c0270ef6 0x244f989fd03ea 0x3cc4d2877b004e)) (q (w 0x3be013879501de 0x3bc079c7930415 0x3ca077c011004e 0x396013801101ca) (w 0x82c2d38571126d 0x241c486868901be 0x11fc01380e50f2a 0x44010810701de))) (q (q (w 0x1dec3bb8ad281bf 0x440108107004e 0x6c44f640fb81de 0x41c23f836f01ca) (w 0x3fe07780110042 0x49c6c685710055 0x26c0be8179036e 0x13c400080ff0ae6)) (q (w 0x9c18b811501ca 0x169c1c480db01be 0x44010810708fe 0xe74515402b81de) (w 0x11fc1b785a70056 0x44010810701de 0x11a015c0270ef6 0x8408380ef09be)))) (q (q (q (w 0x28ac03e40478022 0x39400080470082 0x11fc2d3802b0712 0x3bc0088021020e) (w 0x32c01380fb0ef6 0x1e4c0088021020e 0x17ec0064011804e 0x34ec61388028043)) (q (w 0x74c013cfd706fa 0x1062c783328057 0x3fba023c5cd0901 0x17f4010407d8b56) (w 0x7f404c80170836 0x2b2c02d40178aaa 0x130450d40218122 0x1c0a481c70b1a))) (q (q (w 0x1e20f872d0aba 0x16c20f867307a9 0x157400380211596 0x8603f805a800f) (w 0x2abc21486750069 0x13ec2a98119041e 0x16a01ac01107fe 0x1cb473e84251b96)) (q (w 0xaec4ac88fe80ff 0x2bcc47b84dd0dbe 0xd940af810303fe 0x17bc796836106e2) (w 0x27a433082211446 0x13ec000801103a6 0x3bc437f89b1143a 0x24e451881eb1c0e))))) (q (q (q (q (w 0xdec35587750f0e 0x2d0c0c880a10232 0x11c03f80350b32 0x154c27d83ff09ee) (w 0x1c9c14940358022 0x284a023c0110672 0x4402384a9006a 0x380a01ac011013e)) (q (w 0x1082023c011072a 0x1e1c6f4407f8022 0x27c01a80190bee 0x4422f40358022) (w 0xd0c7d481890123 0x189c367858f0896 0x27e008837b0e5a 0x102c10884ff0c1d))) (q (q (w 0x3c54394837b064e 0x16a065c0110e8a 0x9a402b86b7055e 0xc9c16e858304c2) (w 0x44197820f06f6 0x14740af40df9366 0x92072c0110ec6 0x44166822b0102)) (q (w 0x10417182808103 0x10600886ab0e5a 0x1ce00880d500e5 0x27ac077c07b1519) (w 0x154439380730442 0xd448e8009143e 0x3d5c4d9801b145e 0x1ca07dcdb1145e)))) (q (q (q (w 0x246c72280ff8e4e 0x27a2081c52b006a 0x3f5c22a410b8f0e 0x2a241288abf137a) (w 0x20d441c80dd01d2 0xd8423480451062 0x4cc02380e51272 0x311c50e87010e12)) (q (w 0x1aac193809f08a6 0x288c4d881d90752 0x42c000820f06f6 0x3fa022c0110036) (w 0x11451840478aa2 0x3ec08180470eea 0x11c22c80fb0f1e 0x1e1c48d404581f6))) (q (q (w 0x3492072c0fb006a 0x26c40ec807b0442 0x28743ba8a3101ca 0x6c4f480fb0082) (w 0x1e1c07d8459008a 0xbdc07d404181f6 0x1f2c00980418082 0x287c22b8f568027)) (q (w 0xf7406f900b0012 0x4c01a891d0082 0x2400d8f90808b 0x2474020801307ba) (w 0x4a01ac045006a 0xc72009c0350f0e 0x35410783f91b4a 0x278201ac011022a))))))))) (q (q (q (q (q (q (q (q (w 0xe6a020c9e308ae 0x44193823d0ce2 0x1d94303879a808b 0x3e206fc0130ea6) (w 0xd7c49c80e586ea 0x4c27b85991426 0x26c406f80190022 0xb940ff815e81bf)) (q (w 0x246c2fb80de81d3 0x37c050891a81bf 0xbc402240df8022 0x2abc257843d0626) (w 0x4640098753041e 0x2a0a022c0110142 0xab41ff8c7f03d6 0x440838e4509f6))) (q (q (w 0xd747ea83ca81f3 0x20c44418ec719d2 0x34c42f481c91b8a 0x50c29580010416) (w 0x2844d887ad074e 0x4c0c88a2313d2 0x85453740fb8022 0x3ec07c40ff8022)) (q (w 0x246c06f80451462 0xbcc0868318808b 0x44197827681bf 0x3ee098804481f3) (w 0x941778219178d 0x3bcc032806b000a 0x142407d816102ba 0x6c4f480010026)))) (q (q (q (w 0x1c3c11f804503b2 0x83c49c837b023e 0x335c66541038022 0x22341d689bd19c6) (w 0x1f5c5338a891072 0x40c3e787cd0faa 0x2ac1d48a230002 0x27c50e873b03b2)) (q (w 0x6c022801313d2 0xf2457b847c8207 0x20e444683ad137a 0x1f343ea87d71512) (w 0x40a085c73b0156 0x4c39d83a916d6 0x3e405e41039426 0x284c00981031362))) (q (q (w 0x122a07cc011041e 0x9406289d300aa 0x1ac7e38005084e 0x5840ae8ef300ca) (w 0x27a402280010a12 0x8fc04f84fb0036 0x24e41bd811f0e1e 0xc2202ac011041e)) (q (w 0x391c1a08921044a 0x76457b800116c6 0x1f5c52e8839111a 0x1e2402a87cd0faa) (w 0x6c4f48a2301f6 0x31fc395809f143a 0x4c1078327079e 0x156008804503b2))))) (q (q (q (q (w 0x11410c8edd16c5 0x92035c01306ea 0x440328fc705be 0x76407d8160818b) (w 0x6c02a806b018a 0xe9413f406b808a 0x1d6c2348af7073e 0x1d445338839111a)) (q (w 0x1ac3e787d50fae 0x76402a85af06ea 0x6c02289e90026 0x284c07c8a3104e6) (w 0xa34148802c80ab 0x1ebc06283eb01b6 0x89c1e88523023a 0x168c2da8dbf0432))) (q (q (w 0xc1402e832b0b32 0x297454489db0262 0x1aec35e8831106e 0xea468983c90f6a) (w 0x288c000837b0e76 0x93c2a684fb0036 0x26c41ba804502a6 0xd7c49c80130f32)) (q (w 0x281c04f8a1d00aa 0x281c02a87ad0022 0x3eac0388004805b 0x17a45288b9d0192) (w 0x142400881d90002 0x2bea002ca1313d2 0x3140b080530ea2 0x44398219044a)))) (q (q (q (w 0x36646e287891446 0x27a4207813903b2 0x4dc145875a80a7 0x2234442883b14ce) (w 0x10fc06e8b6109e6 0x40b08ef31bba 0x16bc09c81d90f12 0x34c3ad405586ea)) (q (w 0x1f5c3a88a67111a 0xdd402980550f9e 0x287420780050b5e 0x14ac51180010196) (w 0x371427a8a310786 0x4e40ec80131b32 0x6c4f48045005a 0x4406f40059426))) (q (q (w 0x9a479a826080a7 0x14c19382dd0b06 0x441bd820f065e 0x1eb2002c0051362) (w 0x11e459940558bee 0x1402a802c80bb 0xb624382c6800b 0x60c0c4804300b5)) (q (w 0x2fc13681a70122 0x1b3c1bd811f052a 0x163c313866901fe 0x34ea021c0110e5a) (w 0x314c55f844115ee 0x1243f887f914ba 0x20f40858c5502c6 0x1ec00082210cc2)))))) (q (q (q (q (q (w 0x15600883a903b2 0x4c3a987650f35 0x1ae00883c306be 0x1c603d82211509) (w 0x76400d800513d2 0x44022835f1426 0x1d2c29c87c6813f 0x5478a86c50566)) (q (w 0x1ac518809f143a 0x4408f800506f6 0xca40748d2080d7 0x1f343e98a5d0fee) (w 0x70c0b080110442 0x284c08f807b0262 0x4449c829506be 0x4c42f780b4813f))) (q (q (w 0x78c3c188f71462 0x26c404f8a1d0086 0x284c4f4800500d6 0x6c022893906be) (w 0x39e44f440438022 0x294a035c221039e 0x1fe455f8af71a7e 0x58c4e080491372)) (q (w 0x8840e7807b0002 0xb2204fc0110cc2 0x9c14284d1101a 0x8c690824d0c32) (w 0x2c9454487f7111a 0x43e687d30fae 0x198411081cf00f6 0x8c04f81608047)))) (q (q (q (w 0x8e2d781cf00f6 0x191c3d5840d0d85 0x348437482850f92 0x297459287f70652) (w 0x1f343e983b70762 0x4c40dc8c551852 0x288c009806b0046 0x11402181cf00f6)) (q (w 0x6c4f486610442 0x18043b84023800a 0x5436282b30e96 0x61c05e40158e5a) (w 0x9e50380430026 0x287401380151461 0x5650380050046 0x16d42bf830b17c1))) (q (q (w 0xc147968d09095a 0xdd40e683a90c46 0x2cc39d82210002 0x27a4330807b1446) (w 0x1402280130f5a 0x5450980430036 0x75c6024023940e 0x337401885231b2a)) (q (w 0x8c50e872d17d2 0x13ec00a8a130a9a 0x56008837b140e 0x14c328820315c5) (w 0x98c0de860f0976 0x1ca43a28f150566 0x3fc2fb8a310f06 0x189c36786690d8e))))) (q (q (q (q (w 0x27a40028fd1143a 0xbfc1bd87c7001a 0x5429586070af2 0x47c00d804502a6) (w 0x3d2451840238022 0x540118a130f02 0x6c4f48005008a 0x8e0118a130166)) (q (w 0x12ea013c5f70029 0xacc13181d70de2 0x1e0c39487451e2a 0x14ac0a980271462) (w 0x11400a8fd1143a 0x8c00d89e9000a 0x15c02d40058022 0x5613482610b06))) (q (q (w 0x8e3aa848704fd 0x14c19382dd0029 0x56008837b041e 0x1c82013c5ef1a3d) (w 0x1f41b387db00c2 0x95401385ab0b3a 0x9e39d85ef075e 0x4400283d31219)) (q (w 0x36cc20487c88063 0xcac19281270dd2 0x238446e8823029e 0xea4110866114ca) (w 0x1c9c004862f122a 0x1c9c01840438022 0x241a018c0050036 0x4433e87950c5e)))) (q (q (q (w 0x10c4894045800a 0x4c3c9867d0c5e 0x440188005008e 0x18bc48f4031808a) (w 0x10e008867d0ef6 0x142476481070062 0x398c4f04031800a 0x1a54311404593c6)) (q (w 0x15639d866100aa 0x4427d8c4b04c9 0x15c5b5893280af 0x15e1d4873b00aa) (w 0x15c50682211519 0x6c004804500f6 0x4c0028551008e 0x1c2022c0050f26))) (q (q (w 0x10b44f68a2103b2 0x6c00487930ef6 0x1160228005008e 0x47c5ef86d90129) (w 0x144c37d86750c66 0x83c06a811500e6 0x24009875306f6 0x140202bc011000a)) (q (w 0x1dec4ef8a0b00aa 0x2450080130036 0x1141e18057000a 0x1b6410440558062) (w 0x10f418c863305e2 0x34fc7b6895101b6 0x297455f89db15ee 0x1ed41e488311072))))))) (q (q (q (q (q (q (w 0x1dec505873b0752 0x16c0ec80131406 0x35402981150b06 0x441bd820f000a) (w 0x35408a851b06c2 0x27fc0288001041e 0x11400280550ac6 0x76403880110062)) (q (w 0x154028856313fe 0x1400480451402 0x544d340458062 0x44002804701aa) (w 0x26d473189aa808f 0x1e4c3bd87951352 0x1401880090026 0x632018c045008e))) (q (q (w 0x23f447180458102 0xea42f380d1013a 0x160c1bd805300b6 0x454107851b06c2) (w 0x2434004891501aa 0x14ac105807f006a 0x2dec00880050ac6 0xf0c02b807f0062)) (q (w 0x1140fd4047800a 0x14c02d807f0482 0x4542c1837b041e 0x116008800501aa) (w 0xb3c0208fcd00b9 0x822020c1390752 0x440c68383059a 0xb7c61c84f280a3)))) (q (q (q (w 0x24f45ef80950576 0x1dec0568a1700a2 0x146c00480130ea6 0x16c1e180570ac6) (w 0x160c1bd820f00a6 0x4400280d5022a 0xd401880090082 0x158c022804706c2)) (q (w 0xf0c02b820f0a36 0x4400280d5022a 0x1061108eb0806b 0x1412022c5f70061) (w 0x19f43bd891f0c52 0x11400880050a12 0x32403489f6808f 0x13c62a85e91a0a))) (q (q (w 0x4e400083a71aba 0x7647e889e50442 0x3f4401c81d90f12 0x11c00d81390026) (w 0xf40028031006a 0x249a01ac045000a 0x179c028802f1002 0x15c4da805b0a36)) (q (w 0x1dec02985831356 0xdec10780d5002a 0x4e401a80090026 0x1433e8031008e) (w 0x3f441c840138022 0x2400d801301ae 0xc40238035000a 0x14ac07980048027))))) (q (q (q (q (w 0x246a002c0130062 0x4f2009c011155e 0x2944878533098e 0x98402d844d020a) (w 0x36c01d82cd0412 0x10f41f581a9070a 0x1aac6238453086a 0x44193820f000a)) (q (w 0x355c0f68c1a802b 0x26c03182050856 0x8f4193820f040e 0x152a00dc55d0022) (w 0xd845908707208e 0x239417883150632 0x9a403182df047e 0x401c1bd80850292))) (q (q (w 0xc9c107853d0586 0x181c1e1823d0036 0xbe008873b000a 0xc602d808f0855) (w 0xb0c018802f1461 0xdec15b801b0a7a 0xf0c193820f000a 0x1abc48d80110c0e)) (q (w 0x440838013002a 0x221406d81e4805f 0x23dc1788e950632 0x21413482df047e) (w 0xdd44f482c30062 0x8f415b89390036 0x1cac4fc891b0b4e 0x4c00a86af005e)))) (q (q (q (w 0x181c002837b064e 0x44083820f0786 0x27e45548a308027 0x5600880050d5e) (w 0x6e0e9802b1f3d 0xc34017c7490311 0x114414086cf0d92 0x1aac002837b04ea)) (q (w 0x126411640358022 0xff40f580a70a8e 0x10e478d86fb0e0e 0xe6008855d1286) (w 0x2a2420085ef18d9 0x23dc4af883114ba 0x7ac1d480fd0077 0xf60088039042a))) (q (q (w 0x6d428181ef097d 0x13ac20d8463045a 0x1574355837b012e 0x7ac01d80110cfe) (w 0xe410a830f061a 0x181c0038a1d0442 0xee0088a310752 0xcc47b81dd0171)) (q (w 0xdc203884d190e 0x174c68e881f07d6 0x100462386390db6 0xc6c172870903e2) (w 0x1aac1bd8111072a 0xce008800513d2 0xde3728e311119 0x3172022c2550e6a)))))) (q (q (q (q (q (w 0x6c401888507da 0x74c4e785a91f3e 0x16a402240478752 0x144fc80331272) (w 0xce4f486610442 0x137407a81710181 0x3416880b10df2 0x77417a81d10ec6)) (q (w 0x95401b861280a7 0x38c47b80530b32 0x8844f481c90bde 0x1aac1bd812d143a) (w 0x7ac186830f0426 0xd450e8033042a 0x123a01bc0111462 0x22140c983ed099a))) (q (q (w 0x11c1b288030d4e 0x3e7c7f3801b1662 0x74c4e785a9152a 0xac220401b8752) (w 0x29745cb8abf0492 0x6c41888351072 0xdc49c81d30266 0x884330803303fe)) (q (w 0xec01a89e9143a 0x27e45118a310752 0x400280150ea6 0x10cc09d40158026) (w 0x3434232401b8aba 0x5a411983fd058a 0x19fc2ae812703d6 0x3bdc5b880028057)))) (q (q (q (w 0x19404b88f7058a 0x10e420d83f503fe 0xe9c015801b0d5a 0x441bd855d0392) (w 0xb1451e8e948007 0x56401f402b80f2 0xbcc192805b1036 0xdec18d801f05ca)) (q (w 0x44400289f90c0e 0xc92019c01103ba 0x20cc52e8a67166e 0xcc1b083c91062) (w 0x27e42d381c9074e 0x2bb2019c775000a 0x28d45b588310dca 0x24e401ac375074e))) (q (q (w 0x348a01dc033006f 0x5c4551800d09ba 0x3d40c182170312 0x140c25f80d903ba) (w 0x7c02d80370022 0x854187830d03d6 0xac47b803b0426 0x88400189e90cc2)) (q (w 0x1abc23b85a7143a 0x54395877513f2 0xe0088013000a 0xba006c22d08c5) (w 0x7aa00ac6c90352 0x10e414c801b07fa 0x12fa00fc0110cfe 0x3b84383827b033a))))) (q (q (q (q (w 0xc4400d81790e9e 0x44400f821503d6 0x287411080351272 0x442ae837b1972) (w 0x6c5088a308037 0x6e00289f90b4e 0x88451881110079 0x181c3ba8007143a)) (q (w 0xcdc116401f8022 0x25c275836108c6 0x181c2f781ed1e5a 0x440db855d0786) (w 0x28741888221003e 0xe45188007042a 0xdec00d86af0eea 0x1e008867f0c0e))) (q (q (w 0xe9c3fb88370791 0x1941b0824b0392 0x7ac02d8173066e 0x7740ff82150202) (w 0x28c41bd81110066 0x27a401588f71422 0x4400289f90b4e 0x28741108661006e)) (q (w 0x169c5088a3108ee 0x27e400389e90d5e 0x4400280130006 0x23dc0ee81008037) (w 0x287411086610056 0x7c402d859904ea 0xe540b3856b042a 0x144f481110a82)))) (q (q (q (w 0x11200fc0110d56 0x16a43ba8a310442 0x7c49c800513f2 0x11443678014803f) (w 0x1aac00f8a1d04ea 0xdec00180070036 0x281c0088013000a 0x2844d840039236)) (q (w 0x4400180079236 0xc00280f68007 0x67a001c011000e 0x338436040078106) (w 0x11041a78cfd0442 0x5fc1ac83c91a0a 0x4e45a81d90752 0x184c30c85e10059))) (q (q (w 0x100c02d401599c2 0x6e00882950aae 0xe8200fcb8f1729 0x169c51786ab072a) (w 0x144fc837b0b32 0xae0088327041e 0x2acc5338c250335 0x133c7a5402d8022)) (q (w 0xfcc7818c9f0176 0x206c44288db06b2 0x273c2f5802d1066 0xd841b383731392) (w 0x83c0ec83050752 0x3a22017c0110e76 0xcbc019c313086a 0x1cec01789b1052a)))))))) (q (q (q (q (q (w 0x288c00289f906f6 0x440158327041e 0x3d541138232806b 0x1e2464d846b04de) (w 0x129409883a7176a 0xde0ec861307e6 0x7644fc8a231a92 0x2c50e802b000a)) (q (w 0x4401a8a3113d2 0x120c129881a8073 0x86401b8b63090e 0x23dc68182df004a) (w 0x27a40058a1d0072 0xd4518802b1446 0x4400289f907e6 0x29746628afa804b))) (q (q (w 0xf2c3e6875119d2 0xe9c6158307176a 0x184c1f984a50262 0x27e401281d915ee) (w 0x960158a23000a 0x35dc6bc80e11da9 0x287401686e50dc6 0x27a4014800b06c2)) (q (w 0x2acc193820f1446 0x144fc8a67196a 0x1b946ba400b8022 0x22bc0ca8361005a) (w 0x299c6e3800b17f6 0x361441d88230fae 0x764012888d110a 0x27e40158327041e)))) (q (q (q (w 0x4401a8a31000a 0x6c0448b208017 0xcbc189843504d2 0x141bd829505ba) (w 0x6e0088327041e 0x28bc3ba83791461 0x6c4d8800b004b 0x34a4003400b8056)) (q (w 0x17745448f88800f 0x38f43e682c112a2 0x15ec38f805900f6 0xb44057800713d2) (w 0x345c0e888f70546 0x126c06d821300b6 0x7c41d4864d062a 0x15ac51885c30ec6))) (q (q (w 0x281c3ba86ab072a 0x16642d3847f145e 0x27e40a9860706f6 0x7640c38a23000a) (w 0x543aa40078022 0xa7c44688d511c2 0x76439d830506e6 0x441bd8032802b)) (q (w 0x48403a8a848037 0xa600181d91462 0x134c5598a671755 0x7645b18bb51036) (w 0x1294014802b87e6 0x4840ec83f30c26 0x98c00380151462 0x27e451181530786))))) (q (q (w 0x4001800b000a 0x396434e40298866 0x32942368cb51b8e 0x361441d87d714ce) (w 0xce0ec888d110a 0xcc01488ab13d1 0x1c511800513f2 0x2c0a983c304c6)) (w 0x14c0030002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,16643792920),(2,213),(3,614073875865965428732309348377),(4,2040039),(5,9150292179032178229273),(6,574469468155712448456945631364),(8,53),(9,67133762539213359679774424440383021081),(10,21104029996758604115360955343592300569),(11,8302003217600638754856),(12,14362550358),(13,574461004531078813316073357397),(15,3925312292295985732678952128024284103402848281),(16,689131017068421252),(17,940872213290171895770006274092),(18,9150143560246220038169),(19,21104029996760417688526292827058208796),(20,1116979027640066113),(21,3925101313739088690497091019921945869265608720),(22,1032512117398259228539347501141),(23,315803140532627652698126996652024492523545),(24,574473698252184782317181517864),(25,7160000107138974307237976592424985),(32,1396185710386143273),(33,136903627096088),(36,6003850754158260474279089695547413),(37,9298167936027263213632),(38,9298113859840010592280),(39,29318849481628409024135188),(40,70124671235660856270315560),(45,9798992004),(49,70126183936239890450153512),(51,1720506457818898494),(54,801735851965055028),(55,10330559509787341668357),(57,136905708208168),(59,1480779323962796200058800211902473),(66,84121834545192),(67,139654621479124),(69,1116976830026489993),(70,8301940153461960220805),(72,9076897086833690337467),(73,905324691983474728),(76,110510650499112),(77,110511187370024),(80,12953264180),(84,1013422626637553797),(85,38387896242242554662821920),(89,16644841536),(94,1116978478018699361),(98,9150485871747561365513),(99,628948497969912202083290284054),(102,16644014144),(103,136902620446792),(106,136901613223976),(107,136902620020800),(114,572025878327336989),(115,5050844916272896769773550717902889),(117,37782510954693659789369373),(118,391859901187727385),(119,4685801793231903834137),(126,64987179102553213584441489),(130,84122639949876),(131,14362001432),(132,86321663205428),(136,86321931657268),(138,16712015912),(141,86321663090740),(153,38387195238936259928244256),(165,68010010372119423100321844),(166,529902414568618331010683641881),(168,1396172514904227881),(173,1013431426018943123),(191,210015244607553),(196,12483674284),(197,1121514518205374516),(198,103915527053364),(199,1927609368179474524),(204,37782068079683264107937804),(209,119860593524838),(214,1117016417613045964),(215,732948758678933967724783665156),(223,1135044009858662472),(242,15385147560759206051860),(243,123155503390753),(245,1117010915356762244),(253,1008889889078911009),(254,15638011944),(258,8560118003803140194344),(260,574460400068223070638363279400),(261,15034138720),(262,1148541614467653785),(263,11073388584),(266,11074052148),(267,12483698833),(273,130568674459805665699946528),(280,257513593465923039463133675537),(282,126455045472297),(286,86321930862632),(287,12483698728),(288,1008892088639037473),(291,7969700589106730508421),(295,1116978479695929377),(296,3449113),(301,27808430027330176501858324),(303,1117016417478754461),(304,8560118009300832780328),(305,1116998273120534569),(308,8560118009300698333224),(313,17114792000),(316,2109610781212689651809977171755033),(323,1585336894333091865),(334,175926222913561),(335,71947041447395284874866505534908137497),(347,9002839860471919697972),(355,4021795574921199894572),(361,1062190941012775680964485652501),(362,9002857887516893413428),(376,12550823988),(377,12013690932),(380,14227914836),(384,1071986467646341160),(386,4686035995257544867872),(387,97020208170713515693719577),(393,846777896022474804),(396,9002839868169239298100),(397,9002857882567748780084),(399,2150190459327278751536607739977749),(400,15237560097920201842711),(403,1908776),(408,4949482411549683983873408609984564),(418,876646),(419,136902083575872),(420,136903627317288),(426,16711123008),(444,572010485164548121),(445,2007092),(449,103916399468596),(470,14093884498193162969135),(473,38387305766268417840873500),(479,17047224511),(483,4686035991409254072349),(492,828752501322260532),(493,262470492295739760873408970758),(494,136903559970902),(495,32039670540121858879045636),(500,119695093600579740726640644),(505,106390084249001693230407705),(526,4686035991409253941277),(529,73753035303657262751481896),(533,70126183868674899044253736),(534,136904231075936),(535,126457260597391),(539,572010484829167681),(540,13758963876),(544,122112945239820544485171238),(549,1108012517094187048),(553,129755525840936),(557,1013428127148482706),(564,11806353092076257116189),(565,15053020595190753755202),(567,940872213290140359027742588972),(575,8322211925),(588,968358592548855860),(658,153935990169608),(663,32945590051500394952376348),(670,74659729605326637284753460),(673,999917878962077846),(676,1013428127551529110),(683,9002857885865813893172),(695,70125999509340898131648648),(711,15503909071),(714,628949711360505988119847649435),(760,139654620438613),(763,1040471),(781,74357239909522245437104278),(785,38387896273771601955659817),(791,1121523864993734708),(828,8781713155605829156916),(855,138546787024920),(871,15503564852),(903,9002853371271070253108),(911,84633957858827069777190932),(912,15089999660526313381934),(964,562985691508899862),(965,17114792060),(974,462804790350056340991316879557594156417028),(982,16644841598),(983,1842008532686258180),(986,38387896201692564689485856),(1000,4685765755087962161160),(1002,3514649),(1013,3252517),(1019,3481897),(1021,3547433),(1025,14942340130748496445506),(1041,3547447),(1053,3547457),(1061,3449161),(1063,11806479192864883712025),(1074,19647258394216945212899336),(1082,2398355975300804952081),(1084,64987179116064012466552977),(1109,2535563673064374704558034179661849),(1189,16644841596),(1208,27808430103891370167140360),(1246,1720444883154198590),(1247,38388006841624610166013981),(1254,1711436585126027349),(1255,4685909893919564873760),(1261,170428463259667),(1288,572025878663102529),(1314,210015244755038),(1326,3383607),(1327,2547993),(1330,210015244755041),(1331,3416445),(1339,1589840493758890006),(1340,53332488675393),(1346,292754868647698440),(1347,170432825442329),(1348,3383679),(1349,3137917),(1350,571992889354297352),(1358,119302649348120),(1362,3210116313280856506393),(1367,101715093651496),(1369,3416405),(1376,12986944723789791436832),(1378,1261030437330010129),(1385,139654687866944),(1386,1927609368179343420),(1392,2629943),(1394,136903425769556),(1414,4686035998008136040480),(1424,73753035303672658330419349),(1425,1013428127148482695),(1430,127008694264009),(1431,136903425425472),(1432,11806488200064071442464),(1442,8523538517),(1454,9187433413538822389784),(1465,436899747228983361),(1469,136899399237656),(1475,69952773394358380187920401386791182358),(1477,4686022485557972975654),(1488,154484739457046),(1501,2535563671855448907461402672087084),(1520,37783433354935644885319712),(1528,4612068857384486019092),(1531,6973441285742551375964),(1532,4686035998007800348697),(1533,123622995615123215392964633),(1541,3468402264857574031380),(1549,7969822193993922060423),(1550,3800443658184346378260),(1551,15385147574503101579341),(1556,257506036793998641153001570312),(1557,871594416375427377095636434969),(1569,16711139452),(1576,1860056471401144342),(1577,1860056471401144358),(1578,2287567419519688425480),(1586,1396172513494769689),(1588,27808430166941764950343700),(1612,1720444885033402430),(1613,3394583749617892139028),(1619,10330505466592283009046),(1624,208915598762076),(1628,140203236450505),(1638,16644579454),(1640,168797668150216573936684183442075429158916),(1643,114859759342613973703311405),(1647,8560194582591139094664),(1652,1441220604597854240),(1660,14093884496543492988990),(1669,1711471770773463132),(1680,10920936402532599889945),(1686,572025878662660121),(1687,1144052852139499615),(1693,122408425186410819356295234),(1699,12987070831177568526368),(1706,70125667499476617243271303),(1710,31132238211055851418157078),(1724,421967749342159459622477478531062644752388),(1735,572025877991792678),(1742,1121531561642631352),(1750,134156258173092),(1758,136903627710648),(1796,9150490364358582894632),(1801,123314344747336099095494722),(1806,1441187619047546897),(1818,14093884498192760496193),(1819,1441221704109490201),(1827,175926223011865),(1830,227057674985566),(1835,238048629800985),(1841,4686036001307006148633),(1893,136903425753172),(1908,9076870068535266394247),(1966,1116978479696093205),(1976,436899747228958785),(1982,770030744179842629739735072788),(1985,136349642924065),(1987,4685909891720541642777),(2008,10330505479785952755729),(2021,17613995112394178078243424549562654726),(2024,463918595274252313),(2044,40878466961410820707698436323297886343),(2084,38386973855493776128262164),(2096,12987079838376689000521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2579245 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x297454488390025 0x7c69d87cd0faa 0x76430990611582 0x1c01480248027) (w 0x400583c304c6 0x332003c00302a6 0x7e00289f90b4e 0xee429782d3031d)) (q (w 0x4e45fc80c72092 0x4439d87651446 0x333400f8286804b 0x54450e40299362) (w 0x1ae41638679183e 0xecc4de8c9919f2 0x1d6450386a3051e 0x288c39d80250eaa))) (q (q (w 0x27e4517801f030e 0x299c4468823000a 0xa44418a89110a 0x4001800b000e) (w 0x1c4d88ccd0022 0x1e00389b10f1e 0x144fc85a906f1 0x4ac00e8d788017)) (q (w 0x28741d2839f0512 0x11a4427815d02c6 0x20cc40d87cf1972 0x7940cc8bf1140e) (w 0x1dd4517837501da 0x73c511800513f2 0x4ac38f8076803b 0x5740b183a50512)))) (q (q (q (w 0x20cc3e78469109e 0x1e2c1ba81e50332 0x2c518801d13d2 0x2e0e7800513f2) (w 0x26c43c780bd145d 0x3d7449c80010016 0x27e40018153000e 0x2c139401d800a)) (q (w 0x1c49c81531eba 0x7451880010006 0x2e82001c00513f2 0x1aba003c15d04b6) (w 0x2e00180110f0e 0xdec107809b0845 0x208c020801d8022 0x27f437d8e3511c2))) (q (q (w 0x62c3bd8d9d0032 0x2cbc4878b5d153a 0x1a0c219800505f2 0x1bec039401f8022) (w 0x3543418573003a 0x10dc48f401d8022 0x1dec083801d120e 0x4400180d51b7a)) (q (w 0x17dc53c8ad2803b 0x62c3bd80190b4e 0x44001800b003e 0x299c5988022804b) (w 0x2c3447088db1076 0x1cec2d381c914ca 0xc12011c37306ce 0x181c021802303ce))))) (q (q (q (q (w 0x1e54483801f0b4e 0x8c5b981068047 0x1e5400e8025120e 0x2c001801f0b4e) (w 0x8f4075892c803b 0x27f4073840f0bce 0x1417c8b2f13ba 0x1dec33e862f0032)) (q (w 0x3dc4569401f8022 0x13c42d3877b168a 0x64005801d003e 0x44001867d0c5e) (w 0x1e5450889068033 0x643a9804d0006 0x645bd800b000a 0x14765400b8006))) (q (q (w 0x208c1118cd08033 0x1bc2d28069048a 0x31943e68d5d009e 0x314c0988379150a) (w 0x273c1108a271a5e 0x287c51983a903b2 0x36f43c3877b01aa 0x6423f83dd06aa)) (q (w 0xc00080110012 0x1f34615401d8016 0x34bc0988a7718a2 0xb5200fc3a9144e) (w 0xc4a011c0110706 0x7c0df40258662 0x1dec03987871886 0x6423f83dd0e4e)))) (q (q (q (w 0x2fec52f8440803f 0x7642d28e131006 0x22343fd80488053 0xf6c014801312e2) (w 0x315413c812b026a 0x289c11086610266 0x7644e7807b143e 0x243c380110752)) (q (w 0x7c00c8c43019e 0x400e8795068e 0x27f2009c0030016 0x3543bd8dbd029a) (w 0xbe47318011000a 0x144d28ae5000a 0x3e1c501802e8033 0xbcc02d401d8b4e))) (q (q (w 0x8fc18c80930412 0x24f4634802301b6 0x282c09c80ed09e2 0x3543bd8dbd003a) (w 0x169c33e837b041e 0x440ec87950032 0x32c4545817e803b 0xaa00ac5a7002a)) (q (w 0x129409883a710ea 0x169c0198d4707e6 0x288400fc22103b2 0x7400a80091456) (w 0x1dec21987950032 0xd841698ad4802b 0x179c09c801b1816 0x36f44da89a70e76)))))) (q (q (q (q (q (w 0x19f410780d50ef6 0x7600889ad0b4e 0x8843bd8d2d1369 0x544d58019003a) (w 0x6a00ac7950012 0x400a401986c2 0x5600980030016 0x144fa85af004d)) (q (w 0x27f439d80ab1422 0x277417c81d90ef6 0xbc4f6401d800a 0xc12013c5a713ca) (w 0xf6200cc73b0032 0xe9c64d8e4701b6 0x28ac00881d9060e 0x3543bd80270032))) (q (q (w 0x169c0ec867d041e 0x278a013c011003a 0x9c00489e5003e 0x8841a2401f803a) (w 0x1ec0ec88ab150a 0x7600e8027003e 0x26d439d8bf70035 0x12c10780d50ef6)) (q (w 0x19f43ca89a50ea6 0x4400286070006 0xa143f583e88037 0x29743fb8d21035e) (w 0x30a43e687d301e2 0x1ec0988ca7000e 0x70c00886610442 0x26b44d5804b0036)))) (q (q (q (w 0x400e80d7134a 0x1e5400987530012 0x181c001800b002a 0xdec0124003800a) (w 0x35408a8011000a 0xf72005c011041e 0x1e34357401388fe 0x1e4c4fc40158022)) (q (w 0x6e001800513e2 0xc6a00ec0110631 0x44082401f8022 0x9e00882f2804b) (w 0xbc2014c01106f5 0x4410a402b8022 0xce008818c805f 0x14f201ac0110931))) (q (q (w 0x442ab40378022 0xee008862e8073 0x1b3a01ec0110d5d 0x44084403f8022) (w 0x10e00881108083 0x52a022c0110235 0x4438740478022 0x12e00880d48093)) (q (w 0x282026c011041d 0x44557404f8022 0x15600882b680a7 0x114a02bc0110479) (w 0x4403640598022 0x7f459180308023 0x134014805300aa 0x1e343c38a1280bb))))) (q (q (q (q (w 0x284a01ec03d0006 0x186a030c20b0692 0x306c01b8b210e0e 0x18c002855900ba) (w 0xc4042820500be 0x134029802900aa 0x176273856e806f 0x16cc02e8c1d13d1)) (q (w 0x1e4c01b81071272 0xac00e80db00c2 0x2141348063047e 0x14c02b80550062) (w 0x13431e80030052 0x1e4c48d401d864e 0x74001802b9226 0xea00ec01b007a))) (q (q (w 0xc1058a130cfa 0x177472688308063 0x56c47b86211c3a 0x942ac81e101fa) (w 0x26c41d481470a92 0x21e447b4037809e 0xf1c18282c5036e 0xdc49c85b306ea)) (q (w 0x940a389b11462 0x13c10684e708b6 0x91c01040258f26 0x8c2010c04302ea) (w 0x85c0614037838a 0x7ac01780a30092 0x10c014808b0042 0x299c66b846e8043)))) (q (q (q (w 0x238446d82ed1076 0x6ac5228b8b06c2 0x2c42a1815b0bba 0x85c15c842f016e) (w 0x440c081750312 0x9c01a8147046a 0x23dc2768021001e 0x27a42ac83bf006e)) (q (w 0x26c41d4873b0eca 0x10c0f0804f0f26 0x462d980e4801f 0x1ae435e800f1272) (w 0x88431e873b0c46 0x27a4330804f1362 0x1e4c3d68793004a 0x41c1108d8e801f))) (q (q (w 0x963c987ac8043 0x74018800f0042 0x26c2007c01b007a 0x13c018800f0f26) (w 0x284a007c0030056 0x3c0018a0d0012 0x16c0f58ff8803b 0x1b5c31040218e5a)) (q (w 0xbc0548dad035a 0x97c0f085590052 0x1652015c7930b1e 0x8401380350a06) (w 0x24e40f080430056 0x1cb43c08a310022 0x28744d886270cd2 0x1d4c01487930ab2))))))) (q (q (q (q (q (q (w 0x1e042f84011809e 0x5400881070f26 0x4600e800f0036 0x4448a80091235) (w 0xa2c5dd400f801e 0x2f8403288650bf2 0x4c43c487b5060a 0xcc0f3842b0546)) (q (w 0x283c0a9800100a2 0x134002800313e2 0x461b0873b0752 0x444988241137d) (w 0x36f450b800b06c2 0x240a9804b0ef6 0x1e544d48787142a 0x1400189f10cfa))) (q (q (w 0x38dc5708c648017 0x11ac39080118752 0x238200ac6bd0d76 0x6e1d48c991cae) (w 0x562d885a10029 0x35743c480691f95 0x4c40e08a8d000e 0x6c00a83a90442)) (q (w 0x283c00289f10002 0x24506800b0442 0x1e544d48787142a 0x3c0018a130006) (w 0x54c0f38a84800f 0x284c003842c8017 0x2644f040078006 0x315455281fb081e)))) (q (q (q (w 0x9a413080650432 0x8c50b823f0752 0xa4026804b0ef6 0x19f400289f102a6) (w 0x5609c8009141a 0x1941f58cdf11e9 0x16c4005850d158a 0x1f5407880e10f3a)) (q (w 0x102420984151566 0x2a9440d88211efa 0x3f444f083a70656 0x3b449880150442) (w 0x283433e8a0f0002 0x27c427881390012 0x26a2004c0050006 0x4c4ff80090f2a))) (q (q (w 0x144f88a13000e 0x252a003c00f0006 0x2e00380098f26 0x1140208e090019) (w 0x2a240338300801b 0xf245f088310d46 0x12400f823f06c2 0x11c47b81d5001a)) (q (w 0x139c2aa8439002e 0xc9c02681530052 0x391a006c7930e76 0x1af435d846b0e42) (w 0x2a1c1128b868027 0x335c1d481310382 0x236c46e882314ce 0x16840098c9911c2))))) (q (q (q (q (w 0x288c39d80010b62 0x344f4800513f2 0x1e4c007800b0752 0xc7c5464013800e) (w 0x33a41b980e100ee 0x7041828c9b053a 0x342c01640158752 0x3ec200bc73b14ce)) (q (w 0x273426a88cb0642 0x1ebc1ef86a310c2 0xfbc1f683db00b2 0x314222844707d6) (w 0x89c31f86430c82 0x288c00180010432 0x27a400289f9001e 0x41d680148007))) (q (q (w 0x144fc89e91446 0x3c00580070f26 0x34009801711b6 0xc9c00589f90752) (w 0x1e4c002800f009a 0xc5434013800e 0x9444ed8c990d76 0x20d452e8a891096)) (q (w 0xea400680131062 0x1e4c007800b0e76 0x93c20e4003800e 0x27e4001800d9272) (w 0x1e4c0078153000a 0x1e4c3d6800b000e 0x2440d14003800e 0x112c6d681890d5a)))) (q (q (q (w 0x189c01f858f0e5a 0xc0268029143a 0x16a001c0070f26 0xe447b8d55011a) (w 0x35741b082bb058a 0xea409881c10022 0x1e4c13180290aaa 0x139c33f81530786)) (q (w 0x2c07789e88017 0x144fc800d0442 0x1c3c980030012 0x3142005c00f02a6) (w 0xb043e68bbb0bf2 0x1f4429287890436 0x40e08131151a 0x2400289f91446))) (q (q (w 0x1e4c59689e900f6 0x23840338ee88003 0xbc01c829f00b6 0xc1400c836106e6) (w 0x3e0c31383a90052 0x2874334872d0002 0x27e4511800d0016 0xf0c3c98263000a)) (q (w 0x1c001800902a6 0x1c3c987ad001e 0x143c980868003 0x9400380010eca) (w 0x1e4c0594001800e 0x1000e 0x0 0x0)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h91 h114 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2579245 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3521,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z894,Z4126,Z894,Z894⟩,Z1756,Z2420⟩,⟨⟨Z173,Z3756,Z173,Z173⟩,(R u85 Z1073 85),Z1905,(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨Z484,Z3921,Z484,Z484⟩,(R (R Z1312 u28 28) u58 58),(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨⟨Z650,(R Z4031 u60 60),Z650,Z650⟩,Z1529,(R u37 Z2285 37),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z945 27),Z4153,(R u27 Z945 27),(R u27 Z945 27)⟩,Z1800,Z2483⟩,⟨⟨Z247,Z3794,Z247,Z247⟩,Z1128,Z1958,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z505,Z3942,Z505,Z505⟩,(R u27 Z1355 27),Z2165,(R u121 Z2982 121)⟩,⟨⟨Z713,Z4066,Z713,Z713⟩,(R u15 Z1556 15),Z2335,Z3319⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,Z996,(R Z1839 u44 44),Z2607⟩,⟨⟨Z404,Z3841,Z404,Z404⟩,Z1193,(R u101 Z1998 101),(R Z2829 u56 56)⟩,⟨⟨(R u15 Z530 15),Z3983,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1440,Z2217,(R u57 Z3117 57)⟩,⟨⟨(R u15 Z783 15),Z4084,(R u15 Z783 15),(R u15 Z783 15)⟩,(R (R Z1604 u79 79) u91 91),Z2362,Z3341⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3696,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1037,Z1868,Z2657⟩,⟨⟨Z463,Z3886,Z463,Z463⟩,(R u120 Z1228 120),(R u120 Z2049 120),(R u57 Z2923 57)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4012 u60 60),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1500,Z2260,(R u128 Z3200 128)⟩,⟨⟨Z816,Z4105,Z816,Z816⟩,(R u37 (R u1 Z1678 1) 37),Z2385,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z920,Z4131,Z920,Z920⟩,Z1765,Z2437⟩,⟨⟨Z177,Z3762,Z177,Z177⟩,(R u21 Z1079 21),(R u37 Z1910 37),(R u120 Z2690 120)⟩,⟨⟨Z491,Z3926,Z491,Z491⟩,Z1317,Z2117,(R u121 Z2943 121)⟩,⟨⟨Z672,Z4036,Z672,Z672⟩,Z1537,(R u101 Z2310 101),(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3598,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z959,Z4159,Z959,Z959⟩,Z1810,(R u114 Z2577 114)⟩,⟨⟨Z291,Z3810,Z291,Z291⟩,(R u21 Z1132 21),(R u37 Z1969 37),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨(R u15 Z513 15),Z3947,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2169,(R u121 Z3036 121)⟩,⟨⟨Z722,Z4070,Z722,Z722⟩,(R u27 Z1560 27),Z2342,Z3323⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3653,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1011 u28 28),(R Z1844 u44 44),(R Z2618 u59 59)⟩,⟨⟨(R u1 Z411 1),Z3868,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1206 u56 56),Z2016,(R u120 Z2839 120)⟩,⟨⟨Z547,Z3991,Z547,Z547⟩,(R u21 Z1449 21),Z2221,(R u121 Z3138 121)⟩,⟨⟨(R u15 Z787 15),Z4090,(R u15 Z787 15),(R u15 Z787 15)⟩,(R (R Z1629 u28 28) u64 64),Z2368,Z3417⟩⟩,⟨⟨⟨Z149,Z3713,Z149,Z149⟩,Z1041,(R u37 Z1878 37),(R u120 (R u114 Z2674 114) 120)⟩,⟨⟨Z470,Z3900,Z470,Z470⟩,(R u57 Z1242 57),Z2055,(R u57 Z2927 57)⟩,⟨⟨Z599,Z4016,Z599,Z599⟩,Z1507,Z2264,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z821,(R Z4111 u60 60),Z821,Z821⟩,(R u101 (R u65 Z1704 65) 101),(R u15 Z2389 15),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z925 114),Z4136,(R u114 Z925 114),(R u114 Z925 114)⟩,Z1774,(R Z2457 u44 44)⟩,⟨⟨Z182,Z3773,Z182,Z182⟩,(R u21 Z1086 21),(R u101 Z1932 101),Z2700⟩,⟨⟨Z497,Z3930,Z497,Z497⟩,Z1331,(R (R Z2141 u44 44) u58 58),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z684,Z4040,Z684,Z684⟩,Z1543,(R u101 Z2317 101),(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z981,(R Z4166 u60 60),Z981,Z981⟩,Z1817,(R u114 Z2588 114)⟩,⟨⟨Z336,Z3820,Z336,Z336⟩,(R u85 Z1156 85),(R u37 Z1974 37),(R u120 Z2793 120)⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z3952,(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,Z1432,(R (R Z2193 u44 44) u59 59),(R u128 Z3091 128)⟩,⟨⟨(R u15 Z747 15),(R Z4076 u60 60),(R u15 Z747 15),(R u15 Z747 15)⟩,(R u27 (R u15 Z1565 15) 27),Z2346,Z3328⟩⟩,⟨⟨⟨Z113,Z3661,Z113,Z113⟩,Z1016,Z1849,Z2639⟩,⟨⟨(R u65 Z440 65),Z3876,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1218 120),Z2029,(R u120 Z2889 120)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z3997,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1470,Z2252,Z3155⟩,⟨⟨Z791,(R Z4097 u60 60),Z791,Z791⟩,(R u128 Z1645 128),Z2374,Z3434⟩⟩,⟨⟨⟨Z156,Z3719,Z156,Z156⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R u120 Z2678 120)⟩,⟨⟨Z474,Z3907,Z474,Z474⟩,(R u121 Z1268 121),(R u57 Z2067 57),(R u121 Z2931 121)⟩,⟨⟨Z611,Z4021,Z611,Z611⟩,Z1514,Z2268,Z3263⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4115,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1735 u50 50),Z2394,Z3508⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3572,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z936,Z4148,Z936,Z936⟩,Z1796,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z186,Z3787,Z186,Z186⟩,(R u85 Z1108 85),(R u101 Z1937 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z501,Z3935,Z501,Z501⟩,Z1338,Z2148,(R u121 Z2978 121)⟩,⟨⟨Z697,(R Z4047 u60 60),Z697,Z697⟩,Z1548,Z2329,(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,Z1825,(R u114 Z2592 114)⟩,⟨⟨Z400,Z3830,Z400,Z400⟩,Z1180,(R u101 Z1988 101),Z2806⟩,⟨⟨(R u27 Z522 27),(R Z3958 u60 60),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1436,Z2201,Z3105⟩,⟨⟨(R u15 Z778 15),Z4080,(R u15 Z778 15),(R u15 Z778 15)⟩,(R u27 Z1571 27),Z2354,Z3335⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1026,Z1859,Z2644⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,(R u120 Z1223 120),(R u120 Z2043 120),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R Z586 u28 28),Z4004,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u85 Z1484 85),Z2256,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z796,Z4101,Z796,Z796⟩,Z1659,Z2379,Z3445⟩⟩,⟨⟨⟨Z160,Z3742,Z160,Z160⟩,(R u85 Z1064 85),(R u101 Z1896 101),Z2682⟩,⟨⟨Z478,Z3916,Z478,Z478⟩,Z1288,(R u57 Z2080 57),(R u121 Z2935 121)⟩,⟨⟨Z615,Z4025,Z615,Z615⟩,Z1519,Z2274,(R u128 Z3294 128)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4121 u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u114 Z1752 114),(R u15 Z2402 15),Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3522,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z4127,Z897,Z897⟩,(R u114 Z1757 114),Z2425⟩,⟨⟨Z174,Z3758,Z174,Z174⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1906 37),(R u114 Z2687 114)⟩,⟨⟨Z486,Z3922,Z486,Z486⟩,(R (R Z1314 u28 28) u58 58),(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨⟨Z651,Z4032,Z651,Z651⟩,Z1532,(R u37 Z2287 37),(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z953 27),(R Z4156 u60 60),(R u27 Z953 27),(R u27 Z953 27)⟩,Z1801,Z2488⟩,⟨⟨Z284,Z3795,Z284,Z284⟩,Z1129,(R u37 Z1959 37),Z2753⟩,⟨⟨Z506,Z3943,Z506,Z506⟩,(R (R u27 Z1362 27) u28 28),Z2166,(R u121 Z3026 121)⟩,⟨⟨Z718,Z4067,Z718,Z718⟩,Z1557,Z2339,Z3320⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1002,(R Z1840 u44 44),Z2613⟩,⟨⟨Z405,Z3854,Z405,Z405⟩,Z1196,(R u101 Z2000 101),(R Z2830 u56 56)⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z3984,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,(R Z1441 u91 91),Z2218,(R u57 Z3118 57)⟩,⟨⟨(R u15 Z784 15),Z4085,(R u15 Z784 15),(R u15 Z784 15)⟩,Z1606,Z2365,Z3352⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,Z1869,(R (R (R Z2669 u50 50) u56 56) u60 60)⟩,⟨⟨Z465,Z3895,Z465,Z465⟩,Z1229,(R u120 Z2051 120),(R u57 Z2924 57)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4013,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1501,Z2261,Z3209⟩,⟨⟨Z817,Z4107,Z817,Z817⟩,(R u101 (R u65 Z1692 65) 101),(R u15 Z2386 15),Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z922 114),Z4132,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1770,Z2439⟩,⟨⟨Z178,Z3763,Z178,Z178⟩,(R u21 Z1080 21),(R u37 Z1911 37),(R u120 Z2691 120)⟩,⟨⟨Z492,Z3927,Z492,Z492⟩,Z1319,Z2135,(R u121 Z2944 121)⟩,⟨⟨Z675,Z4037,Z675,Z675⟩,Z1538,(R u101 Z2311 101),(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3602,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z968,Z4160,Z968,Z968⟩,Z1811,(R u114 Z2583 114)⟩,⟨⟨(R Z298 u69 69),Z3813,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1133 21),(R u37 Z1970 37),(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨(R u27 Z515 27),Z3948,(R u27 Z515 27),(R u27 Z515 27)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2170,(R u121 Z3037 121)⟩,⟨⟨Z723,Z4072,Z723,Z723⟩,(R u15 Z1561 15),Z2343,Z3325⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3654,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1013 u28 28),Z1845,(R Z2620 u59 59)⟩,⟨⟨(R u1 Z415 1),Z3873,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1213,Z2020,Z2849⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z3992,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R u21 Z1452 21),Z2222,(R u121 Z3143 121)⟩,⟨⟨Z788,Z4091,Z788,Z788⟩,(R (R Z1631 u28 28) u64 64),Z2370,Z3418⟩⟩,⟨⟨⟨Z150,Z3715,Z150,Z150⟩,(R u21 Z1044 21),(R u37 (R Z1888 u5 5) 37),(R u114 Z2675 114)⟩,⟨⟨Z471,Z3903,Z471,Z471⟩,(R u57 Z1245 57),(R u120 Z2056 120),(R u57 Z2928 57)⟩,⟨⟨Z600,Z4017,Z600,Z600⟩,Z1511,Z2265,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z822,Z4112,Z822,Z822⟩,Z1712,Z2390,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z927 114),(R Z4138 u60 60),(R u114 Z927 114),(R u114 Z927 114)⟩,Z1782,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z183,Z3774,Z183,Z183⟩,(R u85 Z1103 85),(R u101 Z1933 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z498,Z3931,Z498,Z498⟩,Z1335,(R Z2142 u58 58),(R u121 Z2975 121)⟩,⟨⟨Z688,Z4041,Z688,Z688⟩,Z1544,(R u101 Z2320 101),(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z983 u91 91),Z4167,(R Z983 u91 91),(R Z983 u91 91)⟩,Z1818,(R u114 Z2589 114)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3823,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1166 85),(R u101 Z1985 101),(R u114 Z2796 114)⟩,⟨⟨(R u15 Z519 15),Z3954,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1433,(R (R Z2194 u44 44) u59 59),(R u128 Z3095 128)⟩,⟨⟨(R u15 Z748 15),Z4077,(R u15 Z748 15),(R u15 Z748 15)⟩,(R u27 Z1566 27),Z2348,Z3331⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1017,Z1851,Z2641⟩,⟨⟨(R u65 Z446 65),Z3878,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1219,(R Z2034 u56 56),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z565,Z3998,Z565,Z565⟩,(R u85 Z1478 85),Z2253,Z3158⟩,⟨⟨Z793,(R Z4098 u60 60),Z793,Z793⟩,(R u128 Z1647 128),Z2375,Z3436⟩⟩,⟨⟨⟨Z157,Z3721,Z157,Z157⟩,(R u85 Z1060 85),(R u101 Z1892 101),(R u120 Z2679 120)⟩,⟨⟨Z475,Z3908,Z475,Z475⟩,(R u121 Z1271 121),(R u57 Z2070 57),(R u121 Z2932 121)⟩,⟨⟨Z612,Z4022,Z612,Z612⟩,Z1515,Z2269,(R u128 Z3291 128)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4117,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1749,(R u15 Z2398 15),Z3509⟩⟩⟩,⟨⟨⟨⟨Z35,Z3574,Z35,Z35⟩,⟨(R u27 Z941 27),Z4149,(R u27 Z941 27),(R u27 Z941 27)⟩,Z1797,Z2468⟩,⟨⟨Z187,Z3789,Z187,Z187⟩,(R u85 Z1109 85),(R u101 Z1938 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z502,(R Z3937 u60 60),Z502,Z502⟩,Z1339,Z2158,(R u121 Z2979 121)⟩,⟨⟨Z698,Z4048,Z698,Z698⟩,Z1550,Z2330,(R u128 Z3313 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,Z990,Z1830,(R u114 Z2593 114)⟩,⟨⟨Z401,Z3833,Z401,Z401⟩,Z1182,(R u101 Z1995 101),Z2823⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z3959,(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,Z1437,Z2204,(R u57 Z3106 57)⟩,⟨⟨(R u15 Z780 15),Z4081,(R u15 Z780 15),(R u15 Z780 15)⟩,(R u27 (R u15 Z1572 15) 27),Z2356,Z3337⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1027,Z1865,Z2645⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,(R u120 Z1224 120),(R u120 Z2045 120),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R Z587 u44 44),Z4007,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u85 Z1490 85),Z2257,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z797,Z4102,Z797,Z797⟩,(R u37 (R u1 Z1666 1) 37),Z2381,Z3449⟩⟩,⟨⟨⟨Z161,Z3746,Z161,Z161⟩,(R u85 Z1066 85),(R u101 Z1898 101),Z2683⟩,⟨⟨Z479,Z3917,Z479,Z479⟩,Z1305,(R u121 Z2093 121),(R u121 Z2936 121)⟩,⟨⟨Z616,Z4027,Z616,Z616⟩,Z1521,Z2275,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4122,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1753,Z2409,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3524,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z906 u50 50),Z4128,(R Z906 u50 50),(R Z906 u50 50)⟩,(R u114 Z1758 114),(R Z2432 u79 79)⟩,⟨⟨Z175,Z3759,Z175,Z175⟩,(R u21 Z1077 21),(R u37 Z1907 37),(R u114 Z2688 114)⟩,⟨⟨Z488,Z3923,Z488,Z488⟩,Z1315,(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4033,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1533,(R u101 Z2304 101),(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z954 27),(R Z4157 u60 60),(R u27 Z954 27),(R u27 Z954 27)⟩,Z1808,(R Z2511 u50 50)⟩,⟨⟨Z287,Z3799,Z287,Z287⟩,(R u21 Z1130 21),(R u37 Z1960 37),Z2773⟩,⟨⟨Z507,Z3944,Z507,Z507⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2167,(R u121 Z3027 121)⟩,⟨⟨Z719,Z4068,Z719,Z719⟩,(R u27 Z1558 27),Z2340,Z3321⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1008,(R Z1842 u44 44),(R Z2615 u59 59)⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,Z1199,Z2009,(R u120 Z2837 120)⟩,⟨⟨(R u27 Z532 27),Z3988,(R u27 Z532 27),(R u27 Z532 27)⟩,(R Z1442 u91 91),Z2219,(R u121 Z3132 121)⟩,⟨⟨(R u15 Z785 15),Z4086,(R u15 Z785 15),(R u15 Z785 15)⟩,Z1609,Z2366,Z3390⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,Z1039,Z1870,(R (R Z2671 u50 50) u60 60)⟩,⟨⟨Z466,Z3896,Z466,Z466⟩,Z1235,(R u120 Z2053 120),(R u57 Z2925 57)⟩,⟨⟨Z594,Z4014,Z594,Z594⟩,Z1503,Z2262,Z3211⟩,⟨⟨Z818,Z4108,Z818,Z818⟩,(R u101 (R u65 Z1698 65) 101),Z2387,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z923,Z4134,Z923,Z923⟩,Z1771,Z2444⟩,⟨⟨Z180,Z3764,Z180,Z180⟩,(R u21 Z1083 21),(R u37 Z1913 37),(R u120 Z2692 120)⟩,⟨⟨Z495,Z3928,Z495,Z495⟩,Z1325,(R (R Z2138 u44 44) u58 58),(R u121 Z2945 121)⟩,⟨⟨Z678,Z4038,Z678,Z678⟩,Z1539,(R u101 Z2313 101),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨Z61,Z3603,Z61,Z61⟩,⟨Z969,Z4161,Z969,Z969⟩,Z1813,(R u114 Z2584 114)⟩,⟨⟨(R Z323 u5 5),Z3816,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1140 21),(R u37 Z1972 37),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z516,Z3950,Z516,Z516⟩,(R (R u27 Z1367 27) u59 59),Z2188,(R u121 Z3039 121)⟩,⟨⟨(R u15 Z736 15),Z4073,(R u15 Z736 15),(R u15 Z736 15)⟩,Z1562,Z2344,Z3326⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3656,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1014 u28 28),Z1846,Z2630⟩,⟨⟨(R u1 Z417 1),Z3874,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1215 120),Z2022,Z2858⟩,⟨⟨(R (R Z561 u79 79) u91 91),Z3994,(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,(R u21 Z1455 21),Z2250,(R u121 Z3144 121)⟩,⟨⟨Z789,Z4092,Z789,Z789⟩,(R (R Z1632 u28 28) u64 64),Z2372,Z3432⟩⟩,⟨⟨⟨Z152,Z3716,Z152,Z152⟩,(R u21 Z1046 21),(R u101 Z1889 101),(R u114 Z2676 114)⟩,⟨⟨Z472,Z3904,Z472,Z472⟩,(R u57 (R u27 Z1248 27) 57),(R u120 Z2057 120),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z605,Z4019,Z605,Z605⟩,Z1512,Z2266,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z827 u79 79),Z4113,(R Z827 u79 79),(R Z827 u79 79)⟩,Z1723,(R u15 Z2391 15),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3569,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z929 114),Z4139,(R u114 Z929 114),(R u114 Z929 114)⟩,Z1785,(R Z2459 u64 64)⟩,⟨⟨Z184,Z3784,Z184,Z184⟩,(R u85 Z1104 85),(R u101 Z1934 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z499,Z3933,Z499,Z499⟩,Z1336,(R (R Z2143 u44 44) u58 58),(R u121 Z2976 121)⟩,⟨⟨Z690,Z4044,Z690,Z690⟩,Z1545,(R u101 Z2322 101),(R u128 (R u120 Z3308 120) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z986 u91 91),Z1821,(R u114 Z2590 114)⟩,⟨⟨Z353,Z3824,Z353,Z353⟩,(R u85 Z1167 85),(R u101 Z1986 101),(R u114 Z2797 114)⟩,⟨⟨(R u27 Z520 27),Z3955,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1434,(R (R Z2195 u44 44) u59 59),(R u128 Z3097 128)⟩,⟨⟨(R u15 Z749 15),Z4078,(R u15 Z749 15),(R u15 Z749 15)⟩,(R u15 Z1569 15),Z2349,Z3333⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1018,Z1853,Z2642⟩,⟨⟨(R u65 Z449 65),Z3879,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1220,(R Z2035 u56 56),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z566,Z3999,Z566,Z566⟩,(R u85 Z1481 85),Z2254,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z794,Z4099,Z794,Z794⟩,(R u128 Z1648 128),Z2376,Z3437⟩⟩,⟨⟨⟨Z158,Z3722,Z158,Z158⟩,(R u85 Z1061 85),(R u101 Z1894 101),(R u120 Z2680 120)⟩,⟨⟨Z476,Z3909,Z476,Z476⟩,(R u121 Z1280 121),(R u57 Z2074 57),(R u121 Z2933 121)⟩,⟨⟨Z613,Z4023,Z613,Z613⟩,Z1516,Z2270,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4118,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u114 Z1750 114),Z2399,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R Z4151 u60 60),Z943,Z943⟩,Z1798,Z2472⟩,⟨⟨Z188,Z3791,Z188,Z188⟩,(R u85 Z1111 85),(R u101 Z1939 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z503,Z3938,Z503,Z503⟩,Z1340,Z2161,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z700,Z4049,Z700,Z700⟩,Z1553,Z2332,Z3317⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,Z992,Z1831,Z2594⟩,⟨⟨Z402,Z3835,Z402,Z402⟩,Z1187,(R u101 Z1996 101),Z2824⟩,⟨⟨(R u27 Z528 27),Z3960,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1438,Z2205,(R u57 Z3111 57)⟩,⟨⟨(R u15 Z781 15),Z4082,(R u15 Z781 15),(R u15 Z781 15)⟩,(R u15 Z1573 15),Z2359,Z3339⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1029,Z1866,Z2646⟩,⟨⟨Z460,Z3883,Z460,Z460⟩,(R u120 Z1226 120),(R u120 Z2047 120),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4008,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u85 Z1493 85),Z2258,(R u128 Z3188 128)⟩,⟨⟨Z814,Z4103,Z814,Z814⟩,(R u37 (R u1 Z1672 1) 37),Z2382,Z3452⟩⟩,⟨⟨⟨Z163,Z3747,Z163,Z163⟩,(R u85 Z1068 85),(R u101 Z1901 101),(R u120 (R u114 Z2684 114) 120)⟩,⟨⟨Z480,Z3918,Z480,Z480⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2096 121),(R u121 Z2937 121)⟩,⟨⟨Z617,Z4028,Z617,Z617⟩,Z1525,Z2276,(R u128 Z3296 128)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4123,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u114 Z1754 114),Z2413,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z908 u50 50),(R Z4130 u60 60),(R Z908 u50 50),(R Z908 u50 50)⟩,Z1760,Z2435⟩,⟨⟨Z176,Z3760,Z176,Z176⟩,(R u21 Z1078 21),(R u37 Z1908 37),(R u114 Z2689 114)⟩,⟨⟨Z489,Z3925,Z489,Z489⟩,Z1316,Z2112,(R u121 Z2942 121)⟩,⟨⟨Z671,Z4035,Z671,Z671⟩,Z1536,(R u101 Z2307 101),(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z956 27),Z4158,(R u27 Z956 27),(R u27 Z956 27)⟩,Z1809,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z288,Z3800,Z288,Z288⟩,(R u21 Z1131 21),(R u37 Z1961 37),(R (R Z2775 u50 50) u56 56)⟩,⟨⟨Z512,Z3946,Z512,Z512⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2168,(R u121 Z3028 121)⟩,⟨⟨Z720,Z4069,Z720,Z720⟩,(R u27 (R u15 Z1559 15) 27),Z2341,Z3322⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3652,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1010 u28 28),(R Z1843 u44 44),(R Z2616 u59 59)⟩,⟨⟨(R u1 Z408 1),Z3866,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1205 u56 56),Z2011,(R u120 Z2838 120)⟩,⟨⟨Z542,Z3989,Z542,Z542⟩,(R Z1445 u91 91),Z2220,(R u121 Z3137 121)⟩,⟨⟨(R u15 Z786 15),Z4089,(R u15 Z786 15),(R u15 Z786 15)⟩,(R (R Z1628 u28 28) u64 64),Z2367,Z3412⟩⟩,⟨⟨⟨Z146,Z3710,Z146,Z146⟩,Z1040,(R u37 Z1873 37),(R (R Z2672 u56 56) u60 60)⟩,⟨⟨Z469,Z3899,Z469,Z469⟩,(R u57 (R u27 Z1239 27) 57),(R u120 Z2054 120),(R u57 Z2926 57)⟩,⟨⟨Z597,Z4015,Z597,Z597⟩,Z1504,Z2263,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z820,Z4109,Z820,Z820⟩,(R u101 (R u65 Z1703 65) 101),Z2388,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z924 114),Z4135,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1773,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z181,Z3767,Z181,Z181⟩,(R u21 Z1085 21),Z1931,Z2693⟩,⟨⟨Z496,Z3929,Z496,Z496⟩,Z1328,(R (R Z2140 u44 44) u58 58),(R u121 Z2973 121)⟩,⟨⟨Z683,Z4039,Z683,Z683⟩,Z1540,(R u101 Z2316 101),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z972,(R Z4165 u60 60),Z972,Z972⟩,Z1814,(R u114 Z2586 114)⟩,⟨⟨Z332,Z3817,Z332,Z332⟩,(R u21 Z1144 21),(R u37 Z1973 37),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨(R u15 Z517 15),Z3951,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1431,(R (R Z2191 u44 44) u59 59),(R u128 Z3085 128)⟩,⟨⟨(R u15 Z745 15),Z4074,(R u15 Z745 15),(R u15 Z745 15)⟩,(R u15 Z1563 15),Z2345,Z3327⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3658,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1015 u28 28),Z1848,Z2636⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1217 120),Z2026,(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z3996,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,(R u21 Z1456 21),Z2251,(R u121 Z3150 121)⟩,⟨⟨Z790,Z4093,Z790,Z790⟩,(R u128 Z1642 128),Z2373,Z3433⟩⟩,⟨⟨⟨Z155,Z3718,Z155,Z155⟩,(R u21 Z1052 21),(R u101 Z1890 101),(R u114 Z2677 114)⟩,⟨⟨Z473,Z3905,Z473,Z473⟩,(R u57 (R u27 Z1251 27) 57),Z2064,(R u121 Z2930 121)⟩,⟨⟨Z606,Z4020,Z606,Z606⟩,Z1513,Z2267,(R u128 Z3240 128)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4114,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1727,(R u15 Z2392 15),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z930,Z4140,Z930,Z930⟩,Z1788,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z185,Z3786,Z185,Z185⟩,(R u85 Z1107 85),(R u101 Z1936 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z500,Z3934,Z500,Z500⟩,Z1337,Z2145,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z694,Z4045,Z694,Z694⟩,Z1546,Z2325,(R u128 Z3309 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z988 u91 91),Z1822,(R u114 Z2591 114)⟩,⟨⟨Z380,Z3825,Z380,Z380⟩,(R u85 Z1168 85),(R u101 Z1987 101),(R u114 Z2798 114)⟩,⟨⟨Z521,Z3956,Z521,Z521⟩,Z1435,Z2198,Z3102⟩,⟨⟨Z777,Z4079,Z777,Z777⟩,(R u27 (R u15 Z1570 15) 27),Z2351,Z3334⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1023,Z1855,Z2643⟩,⟨⟨(R u65 Z450 65),Z3880,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1221 120),Z2042,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z567,Z4000,Z567,Z567⟩,(R u85 Z1482 85),Z2255,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z795,Z4100,Z795,Z795⟩,Z1653,Z2378,Z3439⟩⟩,⟨⟨⟨Z159,Z3724,Z159,Z159⟩,(R u85 Z1062 85),(R u101 Z1895 101),Z2681⟩,⟨⟨Z477,(R Z3915 u60 60),Z477,Z477⟩,(R Z1282 u91 91),(R u57 Z2076 57),(R u121 Z2934 121)⟩,⟨⟨Z614,Z4024,Z614,Z614⟩,Z1518,Z2271,(R u128 Z3293 128)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4119,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1751,(R u15 Z2401 15),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3577,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z944 27),Z4152,(R u27 Z944 27),(R u27 Z944 27)⟩,Z1799,(R u128 Z2475 128)⟩,⟨⟨Z190,Z3792,Z190,Z190⟩,(R u85 Z1112 85),(R u101 Z1941 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z504,Z3939,Z504,Z504⟩,(R u27 Z1352 27),Z2164,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z708,Z4065,Z708,Z708⟩,(R u27 Z1554 27),Z2333,Z3318⟩⟩,⟨⟨⟨Z87,Z3632,Z87,Z87⟩,Z995,Z1837,Z2601⟩,⟨⟨Z403,Z3840,Z403,Z403⟩,Z1190,(R u101 Z1997 101),Z2826⟩,⟨⟨(R u27 (R u15 Z529 15) 27),Z3982,(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,Z1439,Z2213,(R u57 Z3112 57)⟩,⟨⟨(R u15 Z782 15),Z4083,(R u15 Z782 15),(R u15 Z782 15)⟩,(R (R Z1602 u79 79) u91 91),Z2361,Z3340⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3689,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1036,Z1867,Z2647⟩,⟨⟨Z462,Z3885,Z462,Z462⟩,(R u120 Z1227 120),Z2048,(R u120 Z2908 120)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4011 u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1496,Z2259,(R u128 Z3198 128)⟩,⟨⟨Z815,Z4104,Z815,Z815⟩,(R u37 (R u1 Z1677 1) 37),Z2383,Z3454⟩⟩,⟨⟨⟨Z172,Z3749,Z172,Z172⟩,(R u85 Z1069 85),(R u101 (R Z1904 u69 69) 101),(R u120 (R u114 Z2685 114) 120)⟩,⟨⟨Z481,Z3920,Z481,Z481⟩,(R (R Z1311 u28 28) u58 58),(R u121 Z2100 121),(R u121 Z2938 121)⟩,⟨⟨(R Z643 u5 5),Z4029,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1527,(R u37 Z2278 37),(R u128 Z3297 128)⟩,⟨⟨Z883,Z4124,Z883,Z883⟩,(R u114 Z1755 114),Z2414,Z3519⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
