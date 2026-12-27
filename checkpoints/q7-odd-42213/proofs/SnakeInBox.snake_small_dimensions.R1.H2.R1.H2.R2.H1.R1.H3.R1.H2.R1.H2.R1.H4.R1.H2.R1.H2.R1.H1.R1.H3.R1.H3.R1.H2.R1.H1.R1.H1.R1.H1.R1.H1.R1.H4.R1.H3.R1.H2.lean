import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2611941 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 35738221977645) (lf 3424537) (lf 141838207991812)) (node (lf 84672462880915) (lf 44535120437257) (lf 3187075) (lf 84672462880915)) (node (lf 85837127663781805736230924) (lf 119311307448473) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12483674284) (lf 1941709) (lf 12483674284) (lf 12483674284))) (node (node (lf 11208302727) (lf 139101174472885) (lf 3506485) (lf 11208302727)) (node (lf 46732801122309) (lf 7315529805) (lf 1179664) (lf 46732801122309)) (node (lf 4362346521) (lf 68725987057741) (lf 4362346521) (lf 4362346521)) (node (lf 12819226791) (lf 1007667) (lf 12819226791) (lf 12819226791))) (node (node (lf 110512261111943) (lf 1581121) (lf 3260747) (lf 110512261111943)) (node (lf 117110136283269) (lf 16040714439) (lf 117110136283269) (lf 117110136283269)) (node (lf 123708011454621) (lf 139103053717709) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953460909) (lf 140754468831420) (lf 12953460909) (lf 12953460909))) (node (node (lf 95118293082253) (lf 13758963909) (lf 3277149) (lf 95118293082253)) (node (lf 1261025489527685128) (lf 679955) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11745435815) (lf 9445746397715736690848) (lf 11745435815) (lf 11745435815)) (node (lf 12953526453) (lf 3227907) (lf 12953526453) (lf 12953526453)))) (node (node (node (lf 1089541) (lf 68723839311917) (lf 3326235) (lf 1089541)) (node (lf 29139004465171) (lf 114912455614601) (lf 3416479) (lf 29139004465171)) (node (lf 4228128791) (lf 119311240331416) (lf 4228128791) (lf 4228128791)) (node (lf 12685025453) (lf 909391) (lf 12685025453) (lf 12685025453))) (node (node (lf 13745036271623) (lf 139100905971885) (lf 3350935) (lf 13745036271623)) (node (lf 99516339626131) (lf 14832738501) (lf 1376296) (lf 99516339626131)) (node (lf 6510092321) (lf 68725718556701) (lf 6510092321) (lf 6510092321)) (node (lf 35737416622121) (lf 1024123) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 92919001325701) (lf 11806208975238779502624) (lf 3375445) (lf 92919001325701)) (node (lf 1677910035) (lf 53331750395921) (lf 1677910035) (lf 1677910035)) (node (lf 123708011454609) (lf 9298154428528259072156) (lf 123708011454609) (lf 123708011454609)) (node (lf 3557187603) (lf 25636585582) (lf 3557187603) (lf 3557187603))) (node (node (lf 5301739535) (lf 14295867589) (lf 3440993) (lf 5301739535)) (node (lf 7969714099905612644488) (lf 1531270608053633044) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 89464347790445215167578120) (lf 15570862244) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 12953526425) (lf 3326211) (lf 12953526425) (lf 12953526425)))) (node (node (node (lf 11074183301) (lf 95509714816837451367415836) (lf 3375401) (lf 11074183301)) (node (lf 29139004497941) (lf 8560262138234951729288) (lf 3359103) (lf 29139004497941)) (node (lf 1288063580436119566) (lf 53332555817045) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 15906349229) (lf 1153052362330144976) (lf 15906349229) (lf 15906349229))) (node (node (lf 22541666164741) (lf 4362592315) (lf 3506497) (lf 22541666164741)) (node (lf 99516339658901) (lf 5436465167) (lf 1736788) (lf 99516339658901)) (node (lf 35736342732817) (lf 139103322218715) (lf 35736342732817) (lf 35736342732817)) (node (lf 35737416572945) (lf 1007675) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 110512261243017) (lf 9445602264933595545776) (lf 3539285) (lf 110512261243017)) (node (lf 188423) (lf 14027432137) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 1585320401323032608) (lf 99517413531813) (lf 99517413531813)) (node (lf 1387137825643986964) (lf 17249050849) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 82209907356971112272592904) (lf 598087) (lf 3359079) (lf 82209907356971112272592904)) (node (lf 7969822190145161560200) (lf 118761551593620) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8560118009301034123428) (lf 7047028777) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4228358203) (lf 3514795) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 1543626759) (lf 139100906021045) (lf 3309867) (lf 1543626759)) (node (lf 46732801155093) (lf 1695949) (lf 3473791) (lf 46732801155093)) (node (lf 2214830097) (lf 51133398294557) (lf 2214830097) (lf 2214830097)) (node (lf 7449468943) (lf 1153052362061512880) (lf 7449468943) (lf 7449468943))) (node (node (lf 40134926016521) (lf 516155) (lf 3375433) (lf 40134926016521)) (node (lf 117110136316053) (lf 14966989007) (lf 117110136316053) (lf 117110136316053)) (node (lf 88521223381137) (lf 139103322218709) (lf 88521223381137) (lf 88521223381137)) (node (lf 106114751783057) (lf 1711436586065559612) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 24740152582149) (lf 1613893) (lf 3473751) (lf 24740152582149)) (node (lf 18143619768341) (lf 14027399313) (lf 18143619768341) (lf 18143619768341)) (node (lf 810742502202318980) (lf 1585320401323032608) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 103366442524820) (lf 141304157438144) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 7674638256168252833928) (lf 113812943986823) (lf 3285391) (lf 7674638256168252833928)) (node (lf 6107144219) (lf 188021991850006) (lf 6107144219) (lf 6107144219)) (node (lf 483373) (lf 15638012073) (lf 483373) (lf 483373)) (node (lf 1548349) (lf 3522833) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1106053) (lf 35738221977629) (lf 3522841) (lf 1106053)) (node (lf 1220629) (lf 12101532530700077023300) (lf 3219847) (lf 1220629)) (node (lf 121508719730829) (lf 123709622395033) (lf 121508719730829) (lf 121508719730829)) (node (lf 1417261) (lf 1941677) (lf 1417261) (lf 1417261))) (node (node (lf 13355786375) (lf 106115557073053) (lf 3522869) (lf 13355786375)) (node (lf 86321931657363) (lf 5436448781) (lf 1245208) (lf 86321931657363)) (node (lf 6509830169) (lf 68725987057693) (lf 6509830169) (lf 6509830169)) (node (lf 12819226767) (lf 811091) (lf 12819226767) (lf 12819226767))) (node (node (lf 84122371432581) (lf 11806208975238779502624) (lf 3293515) (lf 84122371432581)) (node (lf 6641530511650192507012) (lf 16040714383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106113677861009) (lf 121510330736797) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953460905) (lf 140754468700348) (lf 12953460905) (lf 12953460905))) (node (node (lf 918828892453707908) (lf 14295834821) (lf 3318163) (lf 918828892453707908)) (node (lf 1261025489527668744) (lf 1744981) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 96218610196615) (lf 9445746396616225063072) (lf 96218610196615) (lf 96218610196615)) (node (lf 12416622761) (lf 3252619) (lf 12416622761) (lf 12416622761)))) (node (node (node (lf 4630585349) (lf 68723839311901) (lf 3522845) (lf 4630585349)) (node (lf 46731190509587) (lf 8560262142083443769540) (lf 3441021) (lf 46731190509587)) (node (lf 4228046863) (lf 6241869851) (lf 4228046863) (lf 4228046863)) (node (lf 11611185293) (lf 909359) (lf 11611185293) (lf 11611185293))) (node (node (lf 22541666164743) (lf 139100905971869) (lf 3375425) (lf 22541666164743)) (node (lf 117108525670547) (lf 1695823) (lf 1474612) (lf 117108525670547)) (node (lf 18143888220177) (lf 68725718491165) (lf 18143888220177) (lf 18143888220177)) (node (lf 35737416622097) (lf 8389615707) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 110511187370117) (lf 1441187619047604256) (lf 3391829) (lf 110511187370117)) (node (lf 204823) (lf 53331750363153) (lf 204823) (lf 204823)) (node (lf 1351717) (lf 14967062734) (lf 1351717) (lf 1351717)) (node (lf 1482805) (lf 25636585534) (lf 1482805) (lf 1482805))) (node (node (lf 9961593105863934074886) (lf 954875284611965060) (lf 3490145) (lf 9961593105863934074886)) (node (lf 7969822190145161576596) (lf 121510599237781) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 10920940892388331913224) (lf 15839297700) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12416524441) (lf 3350935) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 13221798021) (lf 106115557187765) (lf 3424553) (lf 13221798021)) (node (lf 46731190542357) (lf 8560262142083443769480) (lf 3383707) (lf 46731190542357)) (node (lf 1288063580436086798) (lf 68725987057755) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 1433647) (lf 1153052362330144944) (lf 1433647) (lf 1433647))) (node (node (lf 40133852209157) (lf 4362592303) (lf 3522881) (lf 40133852209157)) (node (lf 117108525703317) (lf 7449731087) (lf 1835104) (lf 117108525703317)) (node (lf 53330676293661) (lf 139103053766869) (lf 53330676293661) (lf 53330676293661)) (node (lf 11215908654132681342992) (lf 2072701) (lf 11215908654132681342992) (lf 11215908654132681342992))) (node (node (lf 6198790635083801870468) (lf 9445602264933595545760) (lf 3359063) (lf 6198790635083801870468)) (node (lf 10268893331) (lf 15101206733) (lf 10268893331) (lf 10268893331)) (node (lf 12148088997) (lf 193520556802080) (lf 12148088997) (lf 12148088997)) (node (lf 1387141674136010772) (lf 17249050817) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 6493974569610265067656) (lf 4899528711) (lf 3424615) (lf 6493974569610265067656)) (node (lf 1269787) (lf 120960574849172) (lf 1269787) (lf 1269787)) (node (lf 8560118005452542083208) (lf 1908937) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 94905178124558541550665754) (lf 3547567) (lf 94905178124558541550665754) (lf 94905178124558541550665754)))) (node (node (node (lf 4764917767) (lf 139100906021021) (lf 3178801) (lf 4764917767)) (node (lf 29139004465157) (lf 1794255) (lf 3506559) (lf 29139004465157)) (node (lf 4362346525) (lf 68725718605853) (lf 4362346525) (lf 4362346525)) (node (lf 11879702695) (lf 1153051262549885104) (lf 11879702695) (lf 11879702695))) (node (node (lf 40134926082057) (lf 516143) (lf 3424585) (lf 40134926082057)) (node (lf 99516339626117) (lf 16040730831) (lf 99516339626117) (lf 99516339626117)) (node (lf 106113677893785) (lf 123709890928797) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953460911) (lf 14020088513050138345532) (lf 12953460911) (lf 12953460911))) (node (node (lf 24740957921293) (lf 46734412161093) (lf 3490135) (lf 24740957921293)) (node (lf 10330320810210796666888) (lf 15101206673) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1368103) (lf 141302345375905) (lf 1368103) (lf 1368103)) (node (lf 101167217803412) (lf 3162371) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 82814444134824463330082835) (lf 13826056326) (lf 3482023) (lf 82814444134824463330082835)) (node (lf 10404369013426366930962) (lf 22951804950) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 163831125229612) (lf 1941613) (lf 163831125229612) (lf 163831125229612)) (node (lf 35738222026805) (lf 3522835) (lf 35738222026805) (lf 35738222026805))))) (node (node (node (node (lf 1204359) (lf 68723839311925) (lf 3244315) (lf 1204359)) (node (lf 15944596496403) (lf 12101532526851584983048) (lf 3375485) (lf 15944596496403)) (node (lf 8117414157133615939732) (lf 123159866671304) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7315267629) (lf 16980484269) (lf 7315267629) (lf 7315267629))) (node (node (lf 13355901063) (lf 139101174472877) (lf 3391803) (lf 13355901063)) (node (lf 99516071190675) (lf 14832771277) (lf 98966515908636) (lf 99516071190675)) (node (lf 4362346513) (lf 68725718556749) (lf 4362346513) (lf 4362346513)) (node (lf 16040452239) (lf 811059) (lf 16040452239) (lf 16040452239))) (node (node (lf 92918464454789) (lf 1441187619047702576) (lf 3342667) (lf 92918464454789)) (node (lf 7822122132367603810436) (lf 1712209) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 123705863905425) (lf 139103053717661) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953460881) (lf 139104060407996) (lf 12953460881) (lf 12953460881))) (node (node (lf 1140973575) (lf 117111478853765) (lf 3375457) (lf 1140973575)) (node (lf 119307280507017) (lf 1531274456545771588) (lf 119307280507017) (lf 119307280507017)) (node (lf 11342766215) (lf 15839592644) (lf 11342766215) (lf 11342766215)) (node (lf 12416622745) (lf 3260675) (lf 12416622745) (lf 12416622745)))) (node (node (node (lf 10000343173) (lf 68723570810925) (lf 3359007) (lf 10000343173)) (node (lf 46732801122323) (lf 7969930299079227113608) (lf 3506557) (lf 46732801122323)) (node (lf 1288047087359016974) (lf 14967087323) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 15906218149) (lf 16040714415) (lf 15906218149) (lf 15906218149))) (node (node (lf 40133852209159) (lf 139100905906333) (lf 3408193) (lf 40133852209159)) (node (lf 117110136283283) (lf 5436465223) (lf 1572928) (lf 117110136283283)) (node (lf 35736342732825) (lf 105181121517887267174711324) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737416605737) (lf 8389615675) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 92919001391241) (lf 1441187618913386528) (lf 3424597) (lf 92919001391241)) (node (lf 1677910023) (lf 14027448521) (lf 1677910023) (lf 1677910023)) (node (lf 29140078370853) (lf 1843297) (lf 29140078370853) (lf 29140078370853)) (node (lf 1387141674136125476) (lf 25636487230) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 113261375774854) (lf 1630279) (lf 3514795) (lf 113261375774854)) (node (lf 7969822186296669536392) (lf 120960776315076) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97318121808009) (lf 1612349146718289990) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115288703129) (lf 3416479) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 1105927) (lf 106115557187741) (lf 3244331) (lf 1105927)) (node (lf 29138736029701) (lf 8560262142083443753096) (lf 3408255) (lf 29138736029701)) (node (lf 1318945) (lf 53332555816989) (lf 1318945) (lf 1318945)) (node (lf 4228243471) (lf 1071986469257216176) (lf 4228243471) (lf 4228243471))) (node (node (lf 22541666230281) (lf 4362592303) (lf 3547567) (lf 22541666230281)) (node (lf 99516071190661) (lf 12322920481182758518798) (lf 2064508) (lf 99516071190661)) (node (lf 53328528744465) (lf 121510733455517) (lf 53328528744465) (lf 53328528744465)) (node (lf 106114751783081) (lf 1711436586065690716) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 7379454313395251101828) (lf 9445602264933327044768) (lf 3408215) (lf 7379454313395251101828)) (node (lf 10268893319) (lf 15101206729) (lf 10268893319) (lf 10268893319)) (node (lf 11342749829) (lf 1585320401323032608) (lf 11342749829) (lf 11342749829)) (node (lf 103915996881045) (lf 141304224555201) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 7674638256168252850316) (lf 647239) (lf 3457383) (lf 7674638256168252850316)) (node (lf 1946378259) (lf 22951903302) (lf 1946378259) (lf 1946378259)) (node (lf 8560118009301034123400) (lf 1908905) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12819341499) (lf 3383707) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 9597689991) (lf 106115557138605) (lf 3391797) (lf 9597689991)) (node (lf 46731190509573) (lf 14631420108) (lf 3539327) (lf 46731190509573)) (node (lf 6509830173) (lf 68725987057749) (lf 6509830173) (lf 6509830173)) (node (lf 12819243183) (lf 1007715) (lf 12819243183) (lf 12819243183))) (node (node (lf 92919001325703) (lf 12953575611) (lf 3162443) (lf 92919001325703)) (node (lf 117108525670533) (lf 14027448463) (lf 117108525670533) (lf 117108525670533)) (node (lf 123705863938201) (lf 139103322218701) (lf 123705863938201) (lf 123705863938201)) (node (lf 106114751766697) (lf 1711436585126035516) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 86321394720901) (lf 46734143692805) (lf 3539287) (lf 86321394720901)) (node (lf 1261025489527685140) (lf 696403) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3154452519) (lf 9445746397716005191888) (lf 3154452519) (lf 3154452519)) (node (lf 103366241058964) (lf 3187075) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 10134659219) (lf 1646665) (lf 3252619) (lf 10134659219)) (node (lf 51129237069845) (lf 123709622493385) (lf 51129237069845) (lf 51129237069845)) (node (lf 1433773) (lf 200118431744044) (lf 1433773) (lf 1433773)) (node (lf 35738222026781) (lf 3375385) (lf 35738222026781) (lf 35738222026781))))) (node (node (node (node (lf 9798992004) (lf 35738221912093) (lf 3277083) (lf 9798992004)) (node (lf 29138736029715) (lf 12101532530700077023240) (lf 3391869) (lf 29138736029715)) (node (lf 8117414157133615890572) (lf 123159866671256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11879686309) (lf 1957999) (lf 11879686309) (lf 11879686309))) (node (node (lf 1122313) (lf 139101174472861) (lf 3277117) (lf 1122313)) (node (lf 117108257235091) (lf 14027432077) (lf 1277980) (lf 117108257235091)) (node (lf 6509830161) (lf 51132995575837) (lf 6509830161) (lf 6509830161)) (node (lf 1450033) (lf 679987) (lf 1450033) (lf 1450033))) (node (node (lf 110510650499205) (lf 1441187619047702560) (lf 3457359) (lf 110510650499205)) (node (lf 1237015) (lf 53331750412361) (lf 1237015) (lf 1237015)) (node (lf 123708011454617) (lf 9298167940976811278492) (lf 123708011454617) (lf 123708011454617)) (node (lf 3959857203) (lf 1153060608667254972) (lf 3959857203) (lf 3959857203))) (node (node (lf 3154255887) (lf 13490495621) (lf 3408225) (lf 3154255887)) (node (lf 6789122479188201341064) (lf 1531274456545771540) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1384489) (lf 15839592612) (lf 1384489) (lf 1384489)) (node (lf 12953526441) (lf 3293443) (lf 12953526441) (lf 12953526441)))) (node (node (node (lf 13221568645) (lf 68723570810909) (lf 3522847) (lf 13221568645)) (node (lf 15944596496389) (lf 8560226109437932765320) (lf 3539325) (lf 15944596496389)) (node (lf 1288063580436119574) (lf 1810525) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 12684992653) (lf 17248886993) (lf 12684992653) (lf 12684992653))) (node (node (lf 13745036271621) (lf 1564735) (lf 3440961) (lf 13745036271621)) (node (lf 86321931657349) (lf 7449747535) (lf 1638472) (lf 86321931657349)) (node (lf 53328528777241) (lf 123709890978005) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737416605713) (lf 1007707) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 110511187435657) (lf 7121298999747529801888) (lf 3490133) (lf 110511187435657)) (node (lf 188435) (lf 15101206735) (lf 188435) (lf 188435)) (node (lf 29139809902597) (lf 193520556802128) (lf 29139809902597) (lf 29139809902597)) (node (lf 1387141674136125460) (lf 210014909087806) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 1187857) (lf 5302198343) (lf 3539297) (lf 1187857)) (node (lf 7969822190145161576584) (lf 120960776315028) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 6789194545579406164104) (lf 1612345847780524070) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115288604825) (lf 3449251) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 1006706695) (lf 139101174472891) (lf 3260715) (lf 1006706695)) (node (lf 46730922074117) (lf 181425459019852) (lf 3441023) (lf 46730922074117)) (node (lf 2214830105) (lf 68725718605909) (lf 2214830105) (lf 2214830105)) (node (lf 7449600047) (lf 1153052362329948336) (lf 7449600047) (lf 7449600047))) (node (node (lf 40133852274697) (lf 532543) (lf 3178821) (lf 40133852274697)) (node (lf 117108257235077) (lf 14027448519) (lf 117108257235077) (lf 117108257235077)) (node (lf 53330676293657) (lf 139103053766813) (lf 53330676293657) (lf 53330676293657)) (node (lf 11879702697) (lf 1711436586065690684) (lf 11879702697) (lf 11879702697))) (node (node (lf 1155085) (lf 9445602263833815416992) (lf 3424599) (lf 1155085)) (node (lf 1253401) (lf 123709085524113) (lf 1253401) (lf 1253401)) (node (lf 12148056197) (lf 193520556703776) (lf 12148056197) (lf 12148056197)) (node (lf 103366442524836) (lf 17248821441) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 7674638256168252850312) (lf 581639) (lf 3178861) (lf 7674638256168252850312)) (node (lf 3959660571) (lf 22951903254) (lf 3959660571) (lf 3959660571)) (node (lf 8560118009301034107016) (lf 15638012073) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 104466222637210) (lf 3211535) (lf 104466222637210) (lf 104466222637210)))) (node (node (node (lf 10134560903) (lf 106115557138589) (lf 3424565) (lf 10134560903)) (node (lf 46732801187861) (lf 6241787981) (lf 85771570872336) (lf 46732801187861)) (node (lf 2214797329) (lf 53332555767837) (lf 2214797329) (lf 2214797329)) (node (lf 16040468655) (lf 1007699) (lf 16040468655) (lf 16040468655))) (node (node (lf 110511187370119) (lf 12953575599) (lf 3244363) (lf 110511187370119)) (node (lf 117110136348821) (lf 14966972615) (lf 117110136348821) (lf 117110136348821)) (node (lf 106113677893777) (lf 139103322218653) (lf 106113677893777) (lf 106113677893777)) (node (lf 106114751766673) (lf 140754468831452) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 95117487743109) (lf 1459208065542299652) (lf 3178845) (lf 95117487743109)) (node (lf 1261021641035644936) (lf 745555) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 2751782919) (lf 9445746397716005191840) (lf 2751782919) (lf 2751782919)) (node (lf 104465954029718) (lf 3195139) (lf 104465954029718) (lf 104465954029718))) (node (node (lf 10403094675) (lf 44535120453641) (lf 3449251) (lf 10403094675)) (node (lf 85837127663781805736280084) (lf 123709622493337) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1532077) (lf 2072813) (lf 1532077) (lf 1532077)) (node (lf 68723570860085) (lf 3408153) (lf 68723570860085) (lf 68723570860085))))))
set_option maxRecDepth 65536 in
private def p2611941 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a225bc27105e9 0xf2a25cc40108fe 0xb7417b44bb8752 0x12fe1cf83ca897b) (w 0xff41fa845305f5 0x762260c0e107eb 0x114a0f6c21f03da 0x10e621c84c38926)) (q (w 0x9c41b8828505f6 0x13162448486850b 0xd4c1da84c788ce 0x7760a981dc8993) (w 0xff2265c37f077d 0x133e17b84cd8986 0xb9a268c3a705ed 0x124c24844d385ba))) (q (q (w 0xf2c26bc48509ab 0x73a26cc3a90772 0xe9c10184db8122 0x137e06582fa89bb) (w 0x138625783010961 0xc0c25744e38946 0x2e417744e58966 0x114c249844889cf)) (q (w 0x13ae244842c89d3 0x12b40f7c1ef0951 0x13be249846489db 0x13ce1ab84f18922) (w 0x13d617a84e905d1 0x119c225c4890895 0x114e277845289ef 0x11b423544ef85ea)))) (q (q (q (w 0x13e6275841c88d7 0x128a1aac46b06a9 0x11fc22644fb89da 0x13f6249842a889b) (w 0xd8a0dec1bd0301 0x2e425844ff85aa 0xdfc1e345018956 0x106423184428a07)) (q (w 0x77a221c17b052e 0x8ac1e1450582ca 0x14261a282ee8a0f 0x1072285c1870301) (w 0x11b4210450d8912 0x8ac0ec450f889e 0x144e0b081de8a23 0x92c248c4fd0921))) (q (q (w 0x1456236844e89fb 0xf2a238c49308e1 0x10640bd43af875e 0xc34154829c8833) (w 0xaa61b08363057e 0x145e09d822704ad 0xbc228cc3230771 0x13c077451b84c6)) (q (w 0x147e18783b88a3b 0x121a26bc4d7076d 0x2bc07844eb89d6 0x148e13183688a43) (w 0x115a292c12906a5 0x149e24b845788fe 0x14a609482370495 0xa1c234847f0875))))) (q (q (q (q (w 0x11f41f0428786ae 0x60221dc001082a 0x11fc20942298452 0x8a610c82288827) (w 0xee2234c2370975 0xee21f6c3ed090e 0x8b40c0447d898e 0x13c41e5421b8436)) (q (w 0x8dc0948357045b 0xfa61f583e8890f 0x116a1f5c4c30909 0x10dc12f445b88da) (w 0x27c173425f87ba 0xea41dc4437863e 0x131e11e825288db 0x91a277c4ef06a5))) (q (q (w 0xd4a27cc1cf09f2 0x13ac1db452b88fa 0x1302275c205049a 0x14be091852d8196) (w 0x1292201c3f30805 0x113424544a58126 0xee41cf82e6889b 0xfbc1f8848b089e)) (q (w 0x21f7c41f0842 0xbd21f0c3e307c2 0xb7417383e389d2 0x107e1bd839487e3) (w 0x10f41ee847706f9 0xfcc211437d852e 0xfce21d817a87bb 0x5ea1f7c3ef039d)))) (q (q (q (w 0x10fc14b4415882a 0x84e10981808847 0x107620e848907fd 0xd6221dc0990949) (w 0xe841e543598972 0x113e22583fe887f 0x97e000825f07b5 0xd4a1edc31f06a5)) (q (w 0x113c06e4477825e 0x113c173448b85ce 0x100623f8400889f 0x91a252c03301c5) (w 0xe841dc44b9846e 0x114c1ab4531839e 0x98c14a453385f6 0x14de13182ec8a6b))) (q (q (w 0x108624684210a61 0x14c604f831f07e1 0xfbe107809f07dd 0x83c29cc11d0a55) (w 0x14f622b82f48a77 0x76a109c21d0425 0xca41f7453f82ae 0x150611b83ca87df)) (q (w 0xca4269844d0771 0xf3a2a1c20f013e 0xbea1cec36d073a 0xca4269454584e2) (w 0xca417345478126 0x3dc07c84428a93 0x12f427482e68a97 0x854111818089d3)))))) (q (q (q (q (q (w 0x88e22780da842b 0x113e1c4838b0885 0x8522a6c3a306dd 0x153e12a8257047e) (w 0x6ec0c08215098d 0xeea263c54f0382 0x11ec23a43bb889a 0x11d60258520889b)) (q (w 0x3d4032806707e5 0x464087811301ee 0x8fc0e0818080cb 0x3de1298257047a) (w 0xa32290c23d0301 0xdfc1e0428d84b2 0x142e0ce850a8aa3 0x22a9c0b905e1))) (q (q (w 0x16c2a543e987d2 0x16e08c80ff0202 0x84a08cc1bb0425 0x152e12b8255047e) (w 0xb542aac3730735 0x156611b84d88aaf 0x12ba2adc4910799 0xca42ac428d851a)) (q (w 0x10d4219455d8416 0x157e24e82490867 0xbda0cdc19b03bd 0x15861d485410a4e) (w 0xbba239c47f08e5 0x85c0c0447f8672 0x27c2a44225844a 0x13a616e84e88ac7)))) (q (q (q (w 0x2dc078800f05e1 0x14f629e8496801f 0x8dc1d4855f0a81 0x103e21a840e8abf) (w 0x13f226bc4d70975 0x3da27ec469046e 0x7b208cc54b0232 0x32c2a241ed8162)) (q (w 0x14ee191853a8a97 0x21f3c3e70001 0xf9400043df87be 0x1ee1fd807a8003) (w 0x7ca0bdc41702f5 0x10f414b41f3884a 0xfee220829687cb 0xad214bc445052d))) (q (q (w 0x124c20642b5888e 0x7ce24481f2881b 0x102a15ac47b0569 0x10d41fc440b886a) (w 0x1ee21a807a87f3 0xf7a1f2c48107c9 0x11e400043df8906 0x5ee23c817a8003)) (q (w 0xf9a1fdc47907f5 0x10a420443e788c6 0x7240e383f28813 0x105e0e981cf029e) (w 0x109616a83730a69 0xdcc16a82670529 0x35406980068853 0xb741f18562886b))))) (q (q (q (q (w 0xde414943e384e2 0x9cc1f0443d85aa 0x110617b82fb05c2 0x94c0dc81bf0a41) (w 0x8fc12a444584ae 0x111411281b9088f 0x6740d1807288c7 0x11ee00881d688f3)) (q (w 0x5760ae815f07e5 0x57e0df81b90301 0x38a240c22f049d 0x13c41a94483811e) (w 0xd4a244c311075e 0x12fc17343118622 0x119c232844b09aa 0x5ec213449386a6))) (q (q (w 0xc541a9417b8422 0xc5604283e68423 0x11e02e804700f1 0x43a11cc2390795) (w 0x762213c49d081e 0x1596110853583c2 0x75a2b3c2c70845 0xf2a2b4c1e10442)) (q (w 0xf222b5c2310762 0x92a2b6c357055e 0xb1414942338466 0x6a40d684188adf) (w 0x15ce11f82508ae3 0x110a2bac433048d 0x156c125456b8ad6 0x87c05f85348ab7)))) (q (q (q (w 0x15e626a83ca8aef 0x15ee16682d10539 0x124a2bec3a90a55 0x6ec0c0457f863a) (w 0x2b417841c18382 0x13de27b82e68b03 0x11ec0ec458386a6 0xd4c27883c888f7)) (q (w 0x16161d483c889e3 0x8ca2adc2370ab5 0x4cc1ed42338356 0xafe15f827a87b7) (w 0x85c11281c1088d 0x114c17b40f781ee 0xea429d41c186a6 0x83c1cf852a8a77))) (q (q (w 0xd4c233844b0ac6 0xf4c07b4587863a 0x162602180f081ef 0xd5a2a6c54d096d) (w 0x130c17b458b8252 0x306060853e8b1b 0x121c232839f0b19 0x8b41a9448786ae)) (q (w 0x163617e8536845b 0x118a2c7c2d50735 0xb7c0e044638292 0xb541b045918626) (w 0x165604880dc8b27 0x139a2cbc50f039d 0x27c0e744e785fe 0x166e1a283c48b33))))))) (q (q (q (q (q (q (w 0x91a284c0b30a11 0x70c1cd459d8242 0x12c214459f86fe 0x168627983cc8853) (w 0xaee1cd82bb0725 0xa521c9c133048d 0x29c28d439b85aa 0xc0c02880ee8b47)) (q (w 0x78c0a981da8b4b 0x6f60da81bc8b4f 0xa54160802304f5 0x4c0ac45a98516) (w 0xc741d484f08027 0x23405083e88b57 0x165608b85948b5b 0x14661d4820f0a31))) (q (q (w 0x16be165812706ad 0x16c601d82710a5d 0x134a2d9c03501c5 0x4ac07144d3863a) (w 0x16de180851a8b6b 0xd4a2dcc26305e5 0xc0c27f45bb8246 0x16f61e884ca89ff)) (q (w 0x3ac07380510609 0x170602880e88b7f 0xcb215cc2b906c5 0xe7c17a45c3853e) (w 0xb9a2b6c56d055a 0x7a407545c58a1e 0x168e18085a28b8f 0x10a2212c2fd0849)))) (q (q (q (w 0xccc26544298606 0x8ce09282328b93 0x156a08cc1e10231 0xf54231455b8252) (w 0x12a4020800688c7 0x23e04783148b97 0x74a18ac33f0a0d 0xc3c0fc82e70a1e)) (q (w 0x12f21dfc3bf0782 0xdb2287c0dd099a 0xbf41ae436d84e2 0x32417b435d85aa) (w 0xcec0a083628b9b 0x173e1eb82d505fa 0x162217cc27105f1 0x51c0784589816a))) (q (q (w 0x114c17d45d185fe 0x474093849e88a7 0xae615c835e893f 0xd7e1ab829f06a5) (w 0x5d22cec2370b39 0x2bc00345d382ca 0x4a427c40a38146 0x1182057c237087e)) (q (w 0x10fe2e183fb87f6 0x43c088801907d1 0x22604d80fd0112 0x3ec08780190221) (w 0x2242e1808d0b5a 0xa5c1f2840908be 0xd4c1ab835f055e 0x10c4235842b081a))))) (q (q (q (q (w 0x12ec1e68129048e 0x8dc1e583b1075e 0x15d424e4019815e 0x4a411b80190113) (w 0x6340c383948033 0x2be1f482968137 0x3f62a183a107dd 0x10c0af805f00e5)) (q (w 0x636065850e82bf 0x78c0eb42af8242 0x2d40f2853e83af 0x1026101859887df) (w 0x3c217bc0cb05ed 0x37a22fc0ef00fa 0x2dc2e844618132 0x14fe05b80f089f3))) (q (q (w 0x4e1b3801306c9 0x12da2bac099055d 0x12fe26184d5097e 0x9c42a645998856) (w 0x16b609b824a8a9b 0x14b22e1c3390995 0x11c42a6452d8242 0x81400c454d8986)) (q (w 0x175626182f88ba3 0xdb22ebc313089d 0x115c23984b70746 0x3aa1b6c585092e) (w 0x113c1e443a38166 0x17661c483c888e7 0xfa20aec15d06dd 0xeda1b7c0c9019a)))) (q (q (q (w 0x11da1d6c3ad03fe 0x71c0f944778646 0x176e04185a683e7 0x177611a82310831) (w 0xe8a2efc2db072d 0xf4418a43a38276 0x15a400880c4862b 0xdfc2aa45698aca)) (q (w 0x2c40f285108aab 0x97413780ae8a23 0x8e61d8823884bb 0xf2a0b5c18502d5) (w 0x13fa0f8c3b103e2 0xc5c21145e1827a 0x9cc12e45e3864a 0xc0c2c9425b84b6))) (q (q (w 0x164e19f85e084bb 0x1ea08cc3d70231 0x8f40de407b81ea 0x111a11ec25704a6) (w 0x8f410b8225037a 0x85e10283bc837b 0x17020e6c3a10399 0x80420c44478606)) (q (w 0x7341dc45c183f6 0xc0c028843c839b 0x17860a981d6887b 0x35428245e58456) (w 0x165606585948a0b 0x8f22f3c21f0bc1 0x17a60f38141044e 0xe6616a83790731)))))) (q (q (q (q (q (w 0xa5a03dc1c900f5 0xc441af836f055a 0x25e06c809706ae 0x70c1bc85a90731) (w 0xab61ea85e881b3 0x5ba11fc23f0a41 0x131a188c229033a 0xf842f1436f87ae)) (q (w 0xba4172808d0142 0x111e09e8446898f 0x8521b7c14106dd 0x8f611e854f036a) (w 0x83c1dd45218276 0x128a1ddc5630652 0xa3a2d4c4a70126 0x31c2b0428f84b2))) (q (q (w 0x12f404b82f48bc7 0x25e16e845b08d6 0x15822edc5db0955 0xc5425a45e98196) (w 0xa322f5c2dd0bd2 0xb1406d82e90502 0x115424384030896 0x7c01284bd08ba)) (q (w 0x9609b82dd018e 0x8bc2bf85e50969 0xc1c09b802503be 0x1c0b285eb0966) (w 0x2c405480bb0946 0x962ed82e30b4e 0xb741ed831f09ed 0x17840ea83108153)))) (q (q (q (w 0x14140b2855d096a 0x2d40528007007a 0xacc00b80ae814b 0xba41e6800b01ea) (w 0x126c06d810f0226 0x116c201840f0896 0xc9c18c845d08aa 0x8dc06584e9097a)) (q (w 0x169c05284a3025a 0x176c16e8025094e 0xc06a80c48017 0x179c256401780fa) (w 0x7e423640258016 0x145424681dd014b 0x159425a83290a92 0x123405285e08177))) (q (q (w 0x12d419485490a2a 0x5c00380b50ad2 0x129c05d82e300fa 0x144a00bc2dd095a) (w 0x1f610e8213047e 0x5940fb807f000d 0x8fc28981df0302 0x1f423d81d702a2)) (q (w 0x12b425380bb002e 0x176c005802505ba 0x5e29e84688017 0x16ea012c00907cd) (w 0x1f6173844b08ce 0x13a2005c00b0955 0x78c255407f863e 0x702005c00b014b))))) (q (q (q (q (w 0x48c0e040b58252 0xdfc1ba83668177 0x4b60a0823c818b 0x129a062c1530189) (w 0x7562d2813d0aba 0x9ea0ebc12101b9 0x7761488295056e 0x11a424b8457096d)) (q (w 0x10d20f1c2dd095e 0x78e0f181d50852 0xb740f185e90945 0xb742f441e3896a) (w 0x128c2f484b483ef 0x13440e7421383d6 0xb7410981e2843b 0x35413381dc83c7))) (q (q (w 0x84e0288377086a 0x20c04f8447094d 0x78c12083d8847b 0x11b41f584bc83c7) (w 0xa3620e80dc8503 0x5a148c09f0151 0xa0a159c27105ba 0xf5c25642838872)) (q (w 0x120215bc1e30966 0xc461dc84bb03f2 0x264262849b09f6 0x70c08a845508b6) (w 0xea40e084bd09d2 0xc74256816705ba 0xadc0f180c7096a 0x123418843198016)))) (q (q (q (w 0xb9c224851509aa 0xb7417185bf0106 0x161c25343118752 0x70c18881150276) (w 0x128c25a831d069a 0xadc005816709f6 0x78e18c81e3095a 0xb740f1809900f9)) (q (w 0xadc25a831d0016 0x9bc12d84c680fb 0xc5c225845705ea 0x33c0688495092e) (w 0x78e2b084690ab2 0x7ac2f181d5095e 0x2c25a820505ba 0x174425684a30966))) (q (q (w 0x75600584b5095a 0xff428684c30439 0x48410ec0dd07fe 0x2c0658099040a) (w 0x75625681d5096a 0xea42a18521094d 0x128c120816709f6 0x75425a807d0016)) (q (w 0x143c08f84a084b7 0x129c0a0836305b6 0x32c274830f0652 0x35c13e83090132) (w 0x45c245411f85c6 0x9fc1a842b78652 0x32c09184df0446 0x112422584c308ce)))))))) (q (q (q (q (q (q (q (w 0x47c259831d05ce 0x47e005809905ba 0xf3c11781e704a9 0x32c25e845b0936) (w 0xea41dd84a70282 0xe1c1bd81c305ba 0xde40e183990b1e 0x9b4013856e8283)) (q (w 0x48c26f822306a2 0x112c26184670196 0xc1c18e82e70892 0x12bc1bc81410966) (w 0x1f416e82e3023e 0x26406b81d5096a 0x4b203ec00b04b6 0xc3c1e2411f83ce))) (q (q (w 0x7e41bf827109de 0xb7425781290032 0xf4c256412d8966 0x2c1e8812d0283) (w 0x6642b5412d80fa 0x126c08983cd0562 0xa7c22e845b081e 0xb7424380b5097a)) (q (w 0x2d611b81290912 0x13d2089c3030425 0xa4c14a826d04b2 0x44c11e85a506b6) (w 0xddc02882dd0606 0xb942bd828e8227 0x119c225830f066e 0xc3c1a984ef04da)))) (q (q (q (w 0x4a400c81f9078a 0xdfc1bb805105ba 0x12b42598291094e 0x1f400583d30226) (w 0x128c0f584a3025a 0x12b42ba800a8227 0x44c03e84b307aa 0x26409b850e825b)) (q (w 0x44c09680cb0282 0xa72089c07d0016 0x2d2096c331067a 0x44205ac0190402) (w 0x3ee07d842b081a 0x106420280670466 0x7ec24483e707c2 0x6411b80d10402))) (q (q (w 0x129c08a81390942 0x19e050808d0522 0x12ba09cc33f0b79 0x130c21e82f504e2) (w 0xb9c1c884490582 0x129c14e809f059e 0xc3c19f8331067a 0xb741ba837f0b7a)) (q (w 0x10220eac4b30946 0xcfc253809f0b8a 0x7540054213861e 0x16fa0eac07d0226) (w 0x124c063808300ce 0x7e4281830f0382 0xb8c0948019046e 0x44c03e800b05ba))))) (q (q (q (q (w 0x128c0f581d5069a 0xb141ba859e80cf 0xc7c225846706a2 0x6f42538115086e) (w 0x12b427d82dd0a42 0x59c25181d500ce 0x19e089807d0016 0x97a0eac00b0aea)) (q (w 0xba4014802f006e 0x100c03d844b01b6 0x12f4193845d08aa 0x32c04c82dd09d2) (w 0xab425380670016 0x6f408a84630942 0x75425681e70226 0x942014c4b300fa))) (q (q (w 0x79c0e18385047e 0x89c274830f078e 0xbc03f84a6805f 0x12b401480990196) (w 0x2c089806703aa 0x32c0eb400b80fa 0xbe09a85b28053 0x19e06581170a1d)) (q (w 0x128a03dc41d01bd 0x51c07b407d83d2 0x1fe25184b303d2 0xda201fc03f000d) (w 0x1542089c26702ae 0xb2402d415787a6 0x4540a183510942 0x9d4205846701ee)))) (q (q (q (w 0x10dc29884510896 0x128c16e807f063e 0x7e40c9807d013e 0x12ac11384a7044a) (w 0x19a02dc1570442 0x88411384a70876 0x1f616a855480cf 0x12b40ab806700b5)) (q (w 0x14a40cc80fa80b7 0x15c420c84070ab6 0x122406883e70002 0x4a405a820103f6) (w 0x28414882370032 0x12c01f4001811a 0x19e0fc80188097 0x1fe255805b0aa2))) (q (q (w 0x1f4009818706cd 0x12bc1b9837f0966 0x4a42c1401380fe 0xf141e884b3061e) (w 0x16c16e806706fe 0x425583d10966 0x12ac1e884b300b6 0x113a009c4a90026)) (q (w 0x1fe1e583c90462 0x16c187800107e1 0x12a4138837f078a 0x19c00984b30956) (w 0x6255805b0966 0x9c40ae40678272 0x5340a7847106e2 0x7240e383bf0892)))))) (q (q (q (q (q (w 0xc3c10982e7074a 0xf441bf805b05ba 0x129c04f83d10996 0x12a400080670956) (w 0xac07040018026 0xae10d83c28027 0x1f2033c3d10b25 0x50c0af407d87a2)) (q (w 0x2ee06580ba816b 0x160a07dc2af00b5 0x3ec251413985ba 0x16c0ea800081f7) (w 0x144405484a682af 0x12cc07d805b02ae 0x48609084a28153 0xe440cf82290aa1))) (q (q (w 0x1f41bf837302bb 0x2a41e8815705aa 0xe5c285819a82bf 0xa741b582cf071a) (w 0x132c19e833104d6 0x10d42a882290432 0xdfc07d81e507de 0x55c17183d102be)) (q (w 0x7a407b40a98152 0x6b40f8817a81f7 0x4dc2d682470352 0x25c218849b046e) (w 0xecc25180990126 0x24e02d84a90152 0x8dc11c85710491 0x10cc26a801b07ce)))) (q (q (q (w 0x11bc23284ef0382 0xf6c099831f03f2 0x129c0ec809d0116 0x20c16e81e50a22) (w 0x24c000805b0152 0x12aa045c4a90966 0x16a404c833f0a0e 0x24e04580a90946)) (q (w 0xdcc03e82d502b9 0xe5a03ec37f095e 0x16f40d3812d059e 0x7940ec81f90486) (w 0x126c1ce838706fe 0x116422d8433089a 0xdc413884b708ba 0x129c08d823700fa))) (q (q (w 0x2a404182dd062a 0x404984a90116 0x31404583d100b6 0x32c267400182ae) (w 0x133c06e40298052 0x32414681d080b7 0x32402d407d8392 0xfd406e405b85c2)) (q (w 0x24e2b683568117 0x25e02e80bd020d 0x27619983410539 0x1062054c19d0301) (w 0x73a05ec1fd040e 0x9a414e40c5838e 0xb413984c08193 0x4e066801281bb))))) (q (q (q (q (w 0x110206ec0cd01b9 0x159a096c3e101a2 0x4ce1af83570422 0xae42e482d30539) (w 0xf4417f833906c6 0x5600a841682af 0x95412b81a10449 0x57e19982ec82bb)) (q (w 0xa41ff850d09b9 0x12ba014c0910b2a 0x8720bdc4a1006e 0x6ec11241998196) (w 0x6760a180fa8337 0x67e11a81a90495 0x686131830105d9 0x4b622080cf0259))) (q (q (w 0x120a0ddc3fb0659 0x130c04940318062 0x6b4126409389aa 0x21c1f441ad840e) (w 0xe7c25b41bd812a 0x71e26a84c30a82 0xa2a05ec08f0179 0xbea011c2950046)) (q (w 0x1732066c0cd04ee 0x45c07041c985c2 0x12941f340e18196 0x83c295408f811e) (w 0x158a08bc12f0646 0x12c20e7c09f0b2e 0x74600083d50b86 0x10aa0eac1e906dd)))) (q (q (q (w 0x80c00c41d78af2 0x7ee16f84b683e3 0x13f20fec03b08c1 0x2dc1784201824a) (w 0x84e05c81d8840f 0x73210dc08707bd 0x73a0e6c50d098a 0xaf403941cf841e)) (q (w 0x119a039c13f00f2 0x6e410a41cd839a 0x8c616385328447 0xd0c19a80730539) (w 0x24410781d28467 0x82c098824c846b 0x81e1328206847b 0x91e1d083a70775))) (q (q (w 0x92e14c829b068d 0x8020d2c1a500d9 0xc06142018362 0x4e618e81388187) (w 0x2ee16e831d0175 0x1112126c47d069d 0x692111c54f0446 0x2ac2dc41a58586)) (q (w 0x7141eb85de84b7 0x50c0e2807884bf 0x1600280c284cb 0x2a204ac0950435) (w 0x14b2054c1f50312 0x131428f40c38076 0x32606483648313 0x8f20fac0010961))))))) (q (q (q (q (q (q (w 0x2442da421b8362 0xc400983e0847b 0x9140c283b68027 0x65c2c240318412) (w 0x5fc05a42098976 0x5fe1e984ca816b 0x1f2118c26f0461 0xa7c21f407d810e)) (q (w 0xf5c0a3825c84cf 0x73e12381ce84bb 0x51c12e830d09fd 0x12442ce424787ae) (w 0x83c26d426988d2 0x75e0eb84b884d7 0xb7417c84cd03f9 0x9b6154839a83fb))) (q (q (w 0x24a137c32f0b19 0x24e1fe840308de 0x3c20c6c0990319 0x50c28e42738166) (w 0x9de229852484eb 0xc841a782a10769 0x1dc153806284ff 0x18e0be81b908f2)) (q (w 0x12aa03bc2d501b1 0xea426b40d98442 0xa3604c84e88373 0x7fc0cb801b07e5) (w 0x234050822d041a 0xea42be85ab0382 0xc7416e813909de 0x23613c828a8037)))) (q (q (q (w 0x8f2050c1e10955 0x7c0ef4035806a 0x15dc255401f8042 0x78611d84428383) (w 0xd4a11dc3210bad 0x26426941cd839a 0x7260e48012847b 0x7e4110857d0969)) (q (w 0x9e61f684548443 0x932136c2d504d9 0x9aa126c3130756 0x13aa03dc09100f6) (w 0x87c255426b8752 0xa3e05985b6843f 0x66e12a819b04a5 0x12aa129c387083d))) (q (q (w 0x2c425540bf817e 0x5460a884aa8163 0x12aa0edc1db0955 0x2e425541d983b2) (w 0x2b605684aa8173 0x12aa0f2c1e50955 0x54c25542198432 0x5660e5815882a7)) (q (w 0x12aa115c22b0955 0x8a425542918aa6 0xa7e29a84aa8453 0x12aa150c4e70955) (w 0xfbc25542a78b12 0xab628884aa8553 0x12aa0f6c1ed0955 0x46425542af8bc2))))) (q (q (q (q (w 0x44e08984aa8233 0x12aa109c2130955 0x72c00242b18b02 0x30606084aa800b) (w 0xa4a0e5c2210955 0x74a110c2d506e6 0x10040e441d3829a 0x726215842f0986)) (q (w 0x11bc108835f0ad5 0xff4201809309aa 0x16a049c19f035a 0x24c009405b810a) (w 0x12d2009c05b0392 0x16c425140018002 0x87c14f408583d2 0x128c2d4823d0127))) (q (q (w 0x72a0e4c0830002 0x7b414f84a7023a 0x16bc02184a08397 0x4ec2e380f1086a) (w 0x7240e5809f094e 0x11942698083010a 0x12dc22a84c30896 0xc74182800b0952)) (q (w 0xb7413e82e3069a 0x75425940858002 0xf8c253409f810a 0x464000809f01e3) (w 0x27e04284b3028e 0xf5c000811f01e1 0x12a2042c0850966 0x128c065808503fa)))) (q (q (q (w 0x24c2d44085813e 0x117420180df0106 0x2c254803b05f2 0x27c25180cb010a) (w 0x28c073400b85ba 0x24e0a6816a810b 0xa6414d83490571 0xe041b98364813f)) (q (w 0xf4c0cd40f184c2 0xdcc2bd8294823f 0x4741aa8420829b 0x12cc25384b5041e) (w 0xfc14a416b8106 0xa74199816a807f 0xc3c28d828f0522 0xb540d082a5058a))) (q (q (w 0x81c1b9803f059a 0xfe13185a30602 0x3261a3837f0191 0x129c097820f0af9) (w 0xfc25184b50966 0xb34064833305aa 0x98c14582a505aa 0x1da064c30f06e6)) (q (w 0x34029407787ae 0x1dc1b081490a36 0xb5401f8263057e 0x146a029c3d7084a) (w 0x5b40ac400d801a 0x123c1bd821680ef 0x8d40b683dd072a 0x14c04d84ad02b2)))))) (q (q (q (q (q (w 0xa24006824b0582 0xdcc13181dd04f6 0xfc25180c9061e 0x14e25a814b094e) (w 0x77404d80770729 0x2742bd80110582 0x14c0af851b06fe 0xda4064837304c6)) (q (w 0x146a029c37304c6 0xbb401f8053000a 0xb34046400584c6 0x2ac0034053853a) (w 0xd0c19a80530a36 0x98c1b980050a6e 0x1dc006814c80ef 0x98c0028537066a))) (q (q (w 0x1405f851a800b 0x141588006801b 0xb44011407784c6 0x44c131807700a6) (w 0xba029c373000a 0x12a409784a306b2 0x129c25184b30942 0xb1416c852302a6)) (q (w 0xbb4041830f0046 0x14c13780070a36 0x14158800d0226 0x161b9803f04c6) (w 0xea427882530991 0x98c1b98368801b 0x82c14f84ac8047 0x119c26283bd03f2)))) (q (q (q (w 0xc3c19a84a708ee 0x14e1d484c8805f 0x7042568077826e 0xc3c175802f068e) (w 0x12cc171827d09c6 0x138a017c3b305fa 0xdec171827d00ee 0x12cc131837306ca)) (q (w 0x16e203bc00505fa 0x1dc19184a7017e 0xdec01782fd0966 0xdcc00280f106ca) (w 0x4bc029402f84c6 0x12b40e084a70646 0x98c1b2837b005e 0xb8c13e84e306e6))) (q (q (w 0xbe00282fd0966 0x12d4029c37f06c9 0xdcc131802f00ef 0xdcc1318052805f) (w 0x33403e802480a7 0x65c20c81590986 0x7fc10681c308ca 0x341a9822d09e2)) (q (w 0xea40a581230afa 0x1d425040258af6 0x341618115026a 0x940c3809b0316) (w 0xcd41a1857b053a 0xc3c1d48117094e 0xb8c13e84e306e6 0x12d401782fd0966))))) (q (q (q (q (w 0x36011800500a6 0x12b410281370399 0x12d4011814b001a 0x9f4271830f00a6) (w 0x1417e84b305c6 0x20c0cc400d805e 0x138c09b800d0b72 0xbc10282fd0966)) (q (w 0x9f400282e3095a 0x8e1b9826300ee 0x59c00385cb0ba5 0x45c253825b03ce) (w 0x138c0aa81c30752 0xbf425982e304fa 0x8c0bf84b5005e 0x160028373001a))) (q (q (w 0xdcc0ac838306c9 0x16002802f04c6 0x3400280110b71 0x222002c3730a46) (w 0x2006c469046e 0x3f400040238aba 0xbe2a284ae804b 0x12a2029c15703e9)) (q (w 0xc3c2ac4077855e 0xb7410281e280fb 0x2360a984a88113 0xf2a04dc0690221) (w 0x5dc25440ab884e 0x32615384a0817f 0x12c2032c40f00c9 0xc8c25340cd800a)))) (q (q (q (w 0x3641d484b481e3 0x7e42538539053e 0x87c06c84b501e2 0x462078c4b3053e) (w 0x3c607880fd828e 0x140425a811d0271 0x20c25981f5094e 0x3f407880b90162)) (q (w 0xf601e84a88173 0x2d403c82bd00d9 0x10c0a1817d037e 0x1b60b984a88087) (w 0x1a05ac0c9000d 0x46c25340c981aa 0x139415984b081e3 0x45407582ff069a))) (q (q (w 0xab425a80b103ca 0xaa400340fd81e2 0x2d2088c0d301aa 0x34c0728115024a) (w 0x2d60f280fd01aa 0x45405a811101cd 0x2d60f280f10162 0x48405a81290965)) (q (w 0x3561bc84a8816b 0x2072c5470001 0x4fc11140f1847a 0x44629d800081fb) (w 0x8ca001c0030085 0x68c031404380ba 0x6e00d800080c7 0x12a2089c1510951))))))))) (q (q (q (q (q (q (q (w 0x70c2544117836a 0x4761ba84a88233 0x12a2097c1e70951 0x1342544135836e) (w 0x14602884a8809b 0x12a2024c0490951 0x1042544045808a 0x4e60f584a88083)) (q (w 0x12a2052c0a50951 0x58c254414b82c2 0x5460b284a8829b 0x12a20a9c1710951) (w 0x5d4254415582de 0x1560b3805482b3 0x562009c1370025 0x794109415f8232))) (q (q (w 0x57e097815e82c3 0x12ba0b1c11d0729 0x130c2a541658a96 0x1e400e807482cf) (w 0x5ae05385c6803b 0x3ba0b6c04909f1 0x5aa064c45f0192 0x7c00340ef81a6)) (q (w 0xf4003416b8192 0x4740ac416f8192 0x5c629f80c882b3 0xa0b9c08d03b5) (w 0x7fc062400380be 0x4640f7851680bf 0x3540a8815e818b 0x44c05f40418082)))) (q (q (q (w 0x860a680210302 0x54a05fc0d90781 0x3c0b540218042 0x5ba007c0ef03d2) (w 0x51c07781e902da 0x12400340d985fe 0x11d4064403d807a 0xc0c09e80510272)) (q (w 0x51c13682208093 0x32606a80510606 0x44e0bc837d0759 0x31205bc0b7000d) (w 0x52c11240c587a6 0x4ec0f7824e829b 0xb1c1c485a082d7 0x5be0c1837c82db))) (q (q (w 0x15ca0bac20d03a5 0x132a08bc117025e 0x13cc2ec41778282 0xe3c0af4179858e) (w 0x11410a80790296 0x4fc07e809700ba 0xdba022c12f0232 0xaec04e4097825e)) (q (w 0x4640bb811d06fe 0x94204ec2410282 0x3f609781df029a 0x4fe1a183350539) (w 0x7403a81a504bd 0x95411f818f0322 0xf5c16d8149088a 0x2c06c84b0803b))))) (q (q (q (q (w 0x36600584b080eb 0x554112801100c5 0x57408f825701ce 0x4608c8143009a) (w 0x12840bd812b01b5 0x47e00281f480c7 0x6f410e412b896a 0x50e06e8231052e)) (q (w 0x5261fe83a70ba9 0x12bc0bd806300f6 0x52406f414b8122 0x74097803b00f6) (w 0x12bc048814b038a 0x50407e407b8946 0xd425040fd8232 0xdec2018557038a))) (q (q (w 0xf5c07281cf08a2 0x128c16e81d1096a 0xa8c16380ae806b 0x4041a880f901ea) (w 0x12d4107832301fe 0x36c0168033013a 0x48c06584ad0122 0x45c015402d8946)) (q (w 0x2760a08227068a 0x8341db837b02c5 0x8e41c3823b058a 0xd4c2c285330752) (w 0xb4253809d096a 0x48c06584ad0232 0x16c425882710946 0x1314232849b01e2)))) (q (q (q (w 0x116c201840b0896 0x59422e84550986 0x332016c4af0946 0xb42518123031a) (w 0x2760b383fc805b 0x74253809100c6 0x128c065812f012e 0x464257802d0966)) (q (w 0xcec1794063895a 0x96420180df0106 0xec2a5828508ba 0x129c25781fd0962) (w 0x12cc0e884b500f6 0x128c0658063005a 0xb741dd4063895a 0x74425a83a9019a))) (q (q (w 0x18c06a858f06f6 0x25c253811907ae 0x1ee01684b3095a 0xb425980350199) (w 0xd603d8063095a 0x126c0ba805f08e5 0xc5c22e845b07ba 0xea414682f7064a)) (q (w 0x12c404c82dd0196 0x1ec01a84a70b9e 0x12cc0e884b50946 0xb603184ad005a) (w 0x434087819500d5 0x9dc1af81bb0616 0xd7c0a140358462 0xfdc01a82050b22)))))) (q (q (q (q (q (w 0xdc04a840f08ca 0x634045845d0986 0xa426f852f01ba 0x4dc25782710196) (w 0xd6251802d0966 0xf9c0c985c10b39 0xcc043802b0866 0x130404584a708ba)) (q (w 0x32c014816501ba 0xce4251802d0242 0x9c401a83d103ea 0x128a014c4af096a) (w 0xb4014820504d2 0xce41e8835c8053 0x4ac014402b83ea 0x128c09081988067))) (q (q (w 0xb60168033040a 0x128c01680990199 0x10d407340298052 0xce1388532805b) (w 0x67408a84a10596 0x47c01484af01f6 0xba01ac4ad096a 0xde28c84850986)) (q (w 0x16bc25080450869 0x12bc01784c308ca 0x11609d80b301ce 0x12840b5810300e5) (w 0x15f426c8127045e 0x464022830f027e 0xb2c0938032808b 0x13402280d88067)))) (q (q (q (w 0xdc25380330942 0x12f2022c029095e 0x33202fc31d04f2 0x9ca031c4a70222) (w 0x17c258406b8602 0xea4031813b00d6 0x13b4014804500a2 0x11601a84ad0052)) (q (w 0xa0202fc1e90051 0xe8c253406b863a 0xa0a039c4b109c2 0x9c41b8802f04b2) (w 0x10c13282c505e6 0x714073843500ba 0x12c4250813b0166 0xdc0358033094e))) (q (q (w 0xce02f84af0052 0x115412c818905e5 0x2cc257802f050a 0x1ac1d484a70962) (w 0xcc0138029006e 0x11d421a83a28067 0x12c427084a70276 0x9f4014806b0a76)) (q (w 0xd4022803300be 0x8bc25f4033895a 0x12842d780fd08ca 0x12d40a080c50022) (w 0x13b401980c7095a 0x1c2008c4af0052 0x824085844300b2 0x135425f8113025a))))) (q (q (q (q (w 0x108c1fc84c50986 0x11bc23384650642 0x16bc126857d02f2 0x13425082cb024e) (w 0x4ec05980e7004e 0x31c1d4853b094e 0x44014800b0962 0x13b401984ad095e)) (q (w 0x4ec04240118052 0x44028804100c6 0x31c256802909da 0x17c25640118066) (w 0x9c41b88286806b 0x128401c82cb006f 0x12d407b819d022a 0x6140d94041895a))) (q (q (w 0x121420883b702d2 0x56c02a854d00de 0xdc401381df003e 0x8fc0b781b8804f) (w 0x240a78027045e 0x108c1f283e10836 0xdc41b683890716 0x39c06780d10752)) (q (w 0x12c4253813b0166 0xc4c190831d0646 0xd425784ad0082 0xa401980c70022) (w 0x56c1b8854c804f 0x135425d822f03be 0xea401383b9090a 0x12bc06380290082)))) (q (q (q (w 0x460198011006a 0x9e18e832300e5 0x9d41d1849f0af9 0x31c13e80270602) (w 0x42400d40438052 0x135425d80430962 0xea401383b9090a 0x31c25680290256)) (q (w 0x4413e80350066 0x8fc1c283c08023 0x46425a814104a2 0xc0164027895a) (w 0x16bc05984a1009a 0x126c005846b0962 0x5ac117823f0976 0x9c10784a70276))) (q (q (w 0x7e425680290232 0xe01a84af0022 0x93a013c041095d 0xb60e28061047e) (w 0xce11881e10155 0x1354038810b0975 0x11bc232803307f2 0xe416581270b5e)) (q (w 0x3cc02b802d0942 0x12c40598105020e 0xc3c18e83130642 0xce09d83a9095e) (w 0xe41658127006d 0x41c01684a1006f 0x12bc00584b10166 0x9c10784a70276))))))) (q (q (q (q (q (q (w 0x440fc80350006 0xdf2020c029095a 0x11ac13f83b503f6 0x125c24d84c508ae) (w 0x93c11784bb092a 0xaac01b84a1038a 0x10400584b1027e 0x834253813b0066)) (q (w 0x9c1d4820f03fe 0x12b401480350006 0xe257801103f2 0x9e25a81f5000a) (w 0xc04077804b02e1 0xb403c403383d2 0x128402782d9038a 0xcc258801b024e))) (q (q (w 0x4ec00181f903d2 0x44013820f094e 0xe4a001c029095a 0x29c05b40118b32) (w 0xb60f88002804f 0xeba00cc0190005 0x162c13381fb0a4e 0x71c0b6846506a6)) (q (w 0x8140008129046e 0xc257802d0032 0x12c427085088033 0x7c400d84b5094e) (w 0xc01481290ba2 0xa2001c01904fa 0x6600184b300ea 0x3b4013815102b1)))) (q (q (q (w 0x117200dc2ff0272 0x10d4017800900ca 0x69c0d7801b018e 0x8dc25f842b0492) (w 0x80c0a284a1022a 0x4e40b8813d094e 0xa400184b305fe 0x262578019095a)) (q (w 0x103c04d81f30885 0xc6c19581ab035e 0xea42af849d092a 0x49411b84690ab2) (w 0x3cc09e84a7040a 0x11fc04080eb096a 0x13405380d30942 0x12cc17f8009007a))) (q (q (w 0x12b401481390006 0x12b2004c4af0032 0x416e8019002e 0x12bc13880090962) (w 0x5e1eb80c88013 0x12425380230199 0x12cc0148017095a 0x12b2004c0090006)) (q (w 0x4257800b0112 0xbfc01284b08003 0x2e00184b30052 0x6c412181c70855) (w 0x12b42508203046e 0xa408a8147028a 0x5e00184b30012 0xdf403483890569))))) (q (q (q (q (w 0x13141b183b7058a 0x1264187831b0656 0x12ec26c8183092a 0xf5c007822f047e) (w 0xea410782710016 0x942588157096a 0x12cc25784a7002e 0x1fa005c0290006)) (q (w 0x11b4049831b0656 0x10bc26a84c50826 0x86c135842b085a 0x2c25681b10262) (w 0x55c25a820f0752 0x12cc01480250962 0x129c00b83710006 0x128425780090072))) (q (q (w 0x7a40e2801c8017 0x6608d800c801f 0x12c40ab84b5041e 0x12bc2538017004a) (w 0x12cc005800f095a 0x12c2005c0290006 0x6425640018002 0x80425a400f801e)) (q (w 0x2cc17f82ee802f 0xc25980290016 0x12d4102807d0002 0x754256813d00a6) (w 0xa400184b30016 0xac00b84ac8003 0x47c000400b84ba 0xd2c019809e802f)))) (q (q (q (w 0x12b40a3824707ae 0x2c00b84b50402 0xa400083030012 0x2e25080030966) (w 0x12d410081d50959 0xa4250800b00ce 0x400184b30012 0x129c107800e8017)) (q (w 0x2c0a28053096a 0x3e01480030966 0x3a404180150145 0x69c0d48047086a) (w 0xf7426282450062 0x8dc24e84950866 0x754256820508d2 0x14c25a83a9001e))) (q (q (w 0x2c16b804f028a 0xa400083030012 0x166a000c0030966 0x42001c0010456) (w 0x58425381f9046e 0x401f84af055a 0x12cc19c82a08013 0x12d425680010012)) (q (w 0x1a004c0010172 0x86405681350042 0x5cc08e80c10452 0x404680a500ee) (w 0xec40eb400b896a 0x23c20a80bd0bba 0x100c0d6819f01c6 0x16c099846f0866)))))) (q (q (q (q (w 0x4dc01d80dd0026 0x12bc1bf8003094e 0x12d400484a3000a 0x16f2001c00b095a) (w 0x12d400184b30672 0xdfc0a080be8007 0x12d400180010482 0x405681da8007)) (q (w 0x1b4054801e8013 0x40a880a502a6 0x3040048007023a 0x40468077014a) (w 0x7e40068002800f 0x2e425680b502c2 0x1a001c0010946 0x12bc13880030186))) (q (q (w 0x2740704009800a 0x2425681c1094e 0x1425780070076 0x762001c0010006) (w 0x405040058002 0x2600081e4800f 0x2e2005c0010161 0x405a400f8002)) (q (w 0x460fa84b48003 0x35c25385a9056d 0x42009c2dd0022 0xc25840118006) (w 0x4405d84b2802b 0x2c0024017802a 0x8c00684a703f2 0x5425180090002)))) (q (w 0x7dc25840018022 0x600080030022 0x128c000800f0959 0x4a004c017000b) (w 0x1c25880cb06de 0x40018009095a 0xa 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2611941 : (runProg 5 (evenMask 217) (s2611941,get4 s2611941 0) p2611941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h91 h114 h120 h122 h123 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2611941 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1511,Z3434,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R Z455 u89 89) u105 105),Z1831,Z3866,(R (R Z455 u89 89) u105 105)⟩,⟨Z697,Z2264,Z697,Z697⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u120 (R u114 Z2791 114) 120),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z117 65),Z1539,Z3569,(R u65 Z117 65)⟩,⟨Z479,(R u37 Z1908 37),(R (R Z3915 u60 60) u124 124),Z479⟩,⟨(R u15 Z783 15),Z2343,(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R u85 Z1166 85),(R u57 Z2925 57),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z177,Z1606,Z3666,Z177⟩,⟨Z505,(R u101 Z1996 101),Z505,Z505⟩,⟨Z819,Z2372,Z819,Z819⟩,⟨(R u120 Z1223 120),(R (R Z3206 u122 122) u125 125),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨Z287,(R u114 Z1750 114),Z3746,Z287⟩,⟨(R (R Z590 u28 28) u44 44),(R u57 (R u43 Z2080 43) 57),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u91 Z967 91),Z2486,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1421 91),Z3321,(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩⟩,⟨⟨⟨Z35,Z1515,Z3449,Z35⟩,⟨Z465,Z1851,Z3875,Z465⟩,⟨(R u15 Z730 15),(R (R Z2273 u107 107) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u85 Z1104 85),(R u63 (R u51 Z2823 51) 63),(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨Z146,Z1544,Z3613,Z146⟩,⟨Z491,(R u101 Z1936 101),(R (R Z4031 u60 60) u124 124),Z491⟩,⟨(R u15 Z787 15),Z2348,(R u15 Z787 15),(R u15 Z787 15)⟩,⟨Z1187,(R u63 (R u57 Z3106 57) 63),Z1187,Z1187⟩⟩,⟨⟨Z181,(R Z1630 u64 64),Z3707,Z181⟩,⟨(R u43 Z516 43),Z2026,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z823,Z2380,Z823,Z823⟩,⟨(R u57 Z1245 57),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u15 Z309 15),(R u114 Z1755 114),Z3760,(R u15 Z309 15)⟩,⟨Z613,(R (R Z2141 u44 44) u58 58),Z613,Z613⟩,⟨Z1012,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z1012,Z1012⟩,⟨(R u91 Z1426 91),Z3327,(R u91 Z1426 91),(R u91 Z1426 91)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1525,Z3508,(R u65 Z69 65)⟩,⟨Z471,Z1868,Z3880,Z471⟩,⟨(R (R u15 Z748 15) u47 47),Z2330,(R (R u15 Z748 15) u47 47),(R (R u15 Z748 15) u47 47)⟩,⟨(R u85 Z1111 85),(R u120 Z2906 120),(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z155,(R u63 Z1557 63),Z3618,Z155⟩,⟨Z497,(R u37 Z1962 37),(R (R Z4121 u60 60) u124 124),Z497⟩,⟨Z791,Z2358,Z791,Z791⟩,⟨Z1199,(R u63 (R u57 Z3118 57) 63),Z1199,Z1199⟩⟩,⟨⟨Z187,Z1654,Z3715,Z187⟩,⟨(R u43 (R u15 Z530 15) 43),(R u120 Z2049 120),(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨Z920,(R (R Z2457 u44 44) u47 47),Z920,Z920⟩,⟨(R (R Z1312 u28 28) u58 58),(R u120 Z3304 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z375,(R u51 (R u43 Z1773 43) 51),Z3784,Z375⟩,⟨Z617,(R (R Z2167 u105 105) u122 122),Z617,Z617⟩,⟨Z1037,(R u51 Z2657 51),Z1037,Z1037⟩,⟨(R u21 Z1449 21),Z3337,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1533,Z3524,(R u1 Z99 1)⟩,⟨Z475,(R u101 Z1889 101),Z3884,Z475⟩,⟨(R u15 Z779 15),Z2336,(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R u21 Z1145 21),(R u120 Z2910 120),(R u21 Z1145 21),(R u21 Z1145 21)⟩⟩,⟨⟨Z160,(R u63 (R u15 Z1569 15) 63),Z3652,Z160⟩,⟨Z501,(R u101 Z1986 101),Z501,Z501⟩,⟨Z814,Z2367,Z814,Z814⟩,⟨Z1216,(R (R Z3181 u58 58) u64 64),Z1216,Z1216⟩⟩,⟨⟨Z259,Z1712,Z3721,Z259⟩,⟨Z566,(R u120 Z2056 120),Z566,Z566⟩,⟨(R Z930 u81 81),(R (R Z2461 u44 44) u64 64),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z3313 u124 124) u127 127),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨Z405,Z1798,Z3823,Z405⟩,⟨(R u15 Z622 15),(R (R (R u43 Z2194 43) u44 44) u59 59),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u21 Z1046 21),(R u120 Z2692 120),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1500,Z3399,Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1512,Z3439,(R u65 Z19 65)⟩,⟨Z459,(R Z1839 u44 44),Z3868,Z459⟩,⟨Z717,Z2267,Z717,Z717⟩,⟨Z1076,(R u120 (R u114 Z2792 114) 120),Z1076,Z1076⟩⟩,⟨⟨(R u65 Z118 65),Z1540,Z3570,(R u65 Z118 65)⟩,⟨Z486,(R u37 Z1909 37),(R (R Z3937 u60 60) u124 124),Z486⟩,⟨(R u15 Z784 15),Z2345,(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R u85 Z1169 85),(R u57 Z2926 57),(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨Z178,(R Z1627 u28 28),Z3668,Z178⟩,⟨Z506,(R u101 Z2000 101),Z506,Z506⟩,⟨Z820,Z2373,Z820,Z820⟩,⟨(R u120 Z1226 120),(R (R Z3207 u122 122) u125 125),(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨(R Z298 u69 69),(R u114 Z1752 114),Z3756,(R Z298 u69 69)⟩,⟨(R (R Z591 u28 28) u44 44),Z2117,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z968,Z2487,Z968,Z968⟩,⟨(R u91 Z1422 91),Z3322,(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1516,Z3458,(R u1 Z39 1)⟩,⟨Z466,Z1865,Z3876,Z466⟩,⟨(R u15 Z741 15),(R u37 Z2285 37),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u85 Z1108 85),(R u63 (R u51 Z2824 51) 63),(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨Z149,Z1545,Z3614,Z149⟩,⟨Z492,Z1958,(R (R Z4047 u60 60) u124 124),Z492⟩,⟨Z788,Z2349,Z788,Z788⟩,⟨Z1190,(R u57 Z3111 57),Z1190,Z1190⟩⟩,⟨⟨Z182,(R (R Z1631 u28 28) u64 64),Z3708,Z182⟩,⟨(R u43 (R u15 Z519 15) 43),Z2029,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨Z883,(R (R (R Z2434 u79 79) u107 107) u127 127),Z883,Z883⟩,⟨Z1288,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),Z1288,Z1288⟩⟩,⟨⟨(R Z323 u5 5),(R Z1760 u97 97),Z3762,(R Z323 u5 5)⟩,⟨Z614,Z2156,Z614,Z614⟩,⟨(R Z1015 u28 28),(R (R u114 (R Z2592 u113 113) 114) u122 122),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u91 Z1428 91),Z3328,(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1527,Z3510,(R u65 Z71 65)⟩,⟨Z472,Z1869,Z3881,Z472⟩,⟨(R (R u15 Z749 15) u47 47),Z2332,(R (R u15 Z749 15) u47 47),(R (R u15 Z749 15) u47 47)⟩,⟨Z1129,(R u120 Z2907 120),Z1129,Z1129⟩⟩,⟨⟨Z156,(R u15 Z1561 15),Z3619,Z156⟩,⟨Z498,(R u37 Z1974 37),(R (R Z4138 u60 60) u124 124),Z498⟩,⟨Z793,Z2361,Z793,Z793⟩,⟨(R Z1206 u56 56),Z3158,(R Z1206 u56 56),(R Z1206 u56 56)⟩⟩,⟨⟨Z188,Z1655,Z3716,Z188⟩,⟨(R u91 Z541 91),(R u120 Z2051 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u114 Z924 114),(R (R (R Z2458 u44 44) u47 47) u64 64),(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u120 Z3305 120),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z400,(R u43 Z1774 43),Z3787,Z400⟩,⟨Z618,(R (R Z2168 u105 105) u122 122),Z618,Z618⟩,⟨Z1039,(R u120 (R u114 Z2685 114) 120),Z1039,Z1039⟩,⟨Z1470,Z3339,Z1470,Z1470⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1536,Z3545,(R u1 Z103 1)⟩,⟨Z476,(R u101 Z1895 101),Z3885,Z476⟩,⟨(R u15 Z780 15),Z2339,(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R u85 Z1156 85),(R u120 Z2911 120),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z161,(R u63 (R u15 Z1573 15) 63),Z3654,Z161⟩,⟨Z502,(R u101 Z1987 101),Z502,Z502⟩,⟨Z815,Z2368,Z815,Z815⟩,⟨(R u120 Z1217 120),(R Z3183 u58 58),(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨Z261,Z1723,Z3722,Z261⟩,⟨(R Z587 u44 44),(R u120 Z2057 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z936,Z2481,Z936,Z936⟩,⟨(R (R Z1338 u89 89) u122 122),Z3317,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨Z429,(R (R (R Z1817 u97 97) u107 107) u115 115),Z3830,Z429⟩,⟨(R Z643 u5 5),(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2753,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1501,Z3410,Z1501,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1513,Z3445,(R u65 Z25 65)⟩,⟨Z460,(R Z1842 u44 44),Z3873,Z460⟩,⟨Z720,(R (R Z2270 u107 107) u124 124),Z720,Z720⟩,⟨(R u21 Z1080 21),(R u120 Z2794 120),(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1541,Z3591,(R u65 Z129 65)⟩,⟨Z488,(R u101 Z1933 101),Z3944,Z488⟩,⟨(R u15 Z785 15),Z2346,(R u15 Z785 15),(R u15 Z785 15)⟩,⟨(R u85 Z1171 85),(R u57 Z2927 57),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z179,(R (R Z1628 u28 28) u64 64),Z3670,Z179⟩,⟨Z507,Z2011,Z507,Z507⟩,⟨Z821,Z2374,Z821,Z821⟩,⟨(R u120 Z1228 120),(R (R Z3209 u122 122) u125 125),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨(R u15 Z305 15),Z1753,Z3758,(R u15 Z305 15)⟩,⟨Z600,(R (R Z2138 u44 44) u58 58),Z600,Z600⟩,⟨(R u91 Z970 91),(R (R u114 (R Z2588 u113 113) 114) u122 122),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1423 91),Z3323,(R u91 Z1423 91),(R u91 Z1423 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1518,Z3460,(R u65 Z63 65)⟩,⟨Z469,Z1866,Z3878,Z469⟩,⟨(R (R u15 Z746 15) u47 47),(R u101 Z2304 101),(R (R u15 Z746 15) u47 47),(R (R u15 Z746 15) u47 47)⟩,⟨(R u85 Z1109 85),(R u120 Z2842 120),(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨Z150,Z1546,Z3615,Z150⟩,⟨Z495,(R u37 Z1959 37),(R (R Z4076 u60 60) u124 124),Z495⟩,⟨Z789,Z2354,Z789,Z789⟩,⟨Z1193,(R u57 Z3112 57),Z1193,Z1193⟩⟩,⟨⟨Z184,(R (R Z1632 u28 28) u64 64),Z3710,Z184⟩,⟨(R u43 Z521 43),(R u120 Z2043 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z894,Z2435,Z894,Z894⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1765,Z3763,(R (R Z352 u69 69) u79 79)⟩,⟨Z615,(R (R Z2164 u105 105) u122 122),Z615,Z615⟩,⟨Z1027,(R (R u51 Z2615 51) u59 59),Z1027,Z1027⟩,⟨Z1432,Z3331,Z1432,Z1432⟩⟩⟩,⟨⟨⟨Z88,Z1529,Z3521,Z88⟩,⟨Z473,Z1870,Z3882,Z473⟩,⟨Z777,Z2333,Z777,Z777⟩,⟨(R u21 Z1143 21),(R u120 Z2908 120),(R u21 Z1143 21),(R u21 Z1143 21)⟩⟩,⟨⟨Z158,(R u63 Z1562 63),Z3620,Z158⟩,⟨Z499,(R Z1983 u47 47),(R (R Z4165 u60 60) u124 124),Z499⟩,⟨Z795,Z2362,Z795,Z795⟩,⟨Z1213,(R (R Z3179 u58 58) u64 64),Z1213,Z1213⟩⟩,⟨⟨Z190,Z1657,Z3718,Z190⟩,⟨(R u91 Z546 91),(R u120 Z2054 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u114 Z925 114),(R (R Z2459 u47 47) u64 64),(R u114 Z925 114),(R u114 Z925 114)⟩,⟨Z1331,Z3306,Z1331,Z1331⟩⟩,⟨⟨Z403,(R u51 (R u43 Z1782 43) 51),Z3789,Z403⟩,⟨(R u15 Z619 15),(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1040,(R u120 (R u114 Z2686 114) 120),Z1040,Z1040⟩,⟨(R u85 Z1475 85),Z3341,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1537,Z3564,(R u65 Z115 65)⟩,⟨Z477,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3886,Z477⟩,⟨(R u15 Z781 15),Z2341,(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R u85 Z1157 85),(R u57 Z2923 57),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z175,(R u91 Z1580 91),Z3661,Z175⟩,⟨Z503,(R u101 Z1988 101),Z503,Z503⟩,⟨Z816,Z2369,Z816,Z816⟩,⟨Z1219,(R (R Z3184 u58 58) u64 64),Z1219,Z1219⟩⟩,⟨⟨Z284,Z1727,Z3724,Z284⟩,⟨(R (R Z588 u28 28) u44 44),(R u57 (R u43 Z2067 43) 57),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u51 Z943 51),Z2482,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R (R Z1339 u89 89) u122 122),Z3318,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z434 65),Z1818,Z3854,(R u65 Z434 65)⟩,⟨Z678,Z2260,Z678,Z678⟩,⟨(R u85 Z1060 85),(R (R (R Z2776 u50 50) u53 53) u56 56),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1503,Z3432,Z1503,Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1514,Z3446,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z462,(R Z1843 u44 44),Z3874,Z462⟩,⟨Z723,(R (R Z2272 u107 107) u124 124),Z723,Z723⟩,⟨(R u85 Z1103 85),Z2806,(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨Z141,Z1542,Z3602,Z141⟩,⟨Z489,(R u101 Z1935 101),(R (R Z3958 u60 60) u124 124),Z489⟩,⟨(R u15 Z786 15),Z2347,(R u15 Z786 15),(R u15 Z786 15)⟩,⟨Z1182,(R u57 Z2928 57),Z1182,Z1182⟩⟩,⟨⟨Z180,(R (R Z1629 u28 28) u64 64),Z3684,Z180⟩,⟨Z512,Z2016,Z512,Z512⟩,⟨Z822,Z2379,Z822,Z822⟩,⟨(R u57 Z1242 57),(R Z3210 u122 122),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u15 Z308 15),(R u114 Z1754 114),Z3759,(R u15 Z308 15)⟩,⟨Z612,(R (R Z2140 u44 44) u58 58),Z612,Z612⟩,⟨Z989,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z989,Z989⟩,⟨(R u91 Z1425 91),Z3325,(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1519,Z3467,(R u65 Z65 65)⟩,⟨Z470,Z1867,Z3879,Z470⟩,⟨(R (R u15 Z747 15) u47 47),Z2329,(R (R u15 Z747 15) u47 47),(R (R u15 Z747 15) u47 47)⟩,⟨(R u85 Z1110 85),(R u120 Z2902 120),(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨Z152,Z1553,Z3616,Z152⟩,⟨Z496,(R u37 Z1961 37),(R (R Z4111 u60 60) u124 124),Z496⟩,⟨Z790,Z2356,Z790,Z790⟩,⟨Z1196,(R u63 (R u57 Z3117 57) 63),Z1196,Z1196⟩⟩,⟨⟨Z185,Z1653,Z3713,Z185⟩,⟨(R u43 (R u15 Z525 15) 43),(R u120 Z2045 120),(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨Z897,(R (R (R Z2456 u44 44) u47 47) u64 64),Z897,Z897⟩,⟨(R (R Z1311 u28 28) u58 58),(R u63 (R (R Z3237 u47 47) u59 59) 63),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z353,(R u43 Z1770 43),Z3764,Z353⟩,⟨Z616,(R (R Z2166 u105 105) u122 122),Z616,Z616⟩,⟨Z1036,(R (R u51 Z2618 51) u59 59),Z1036,Z1036⟩,⟨Z1437,Z3333,Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1530,Z3522,(R u1 Z89 1)⟩,⟨Z474,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3883,Z474⟩,⟨(R u15 Z778 15),Z2335,(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u21 Z1144 21),(R u120 Z2909 120),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨Z159,(R u63 (R u15 Z1563 15) 63),Z3632,Z159⟩,⟨Z500,(R u101 Z1985 101),Z500,Z500⟩,⟨Z796,Z2365,Z796,Z796⟩,⟨(R u120 Z1215 120),(R (R Z3180 u58 58) u64 64),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨Z247,Z1658,Z3719,Z247⟩,⟨Z565,Z2055,Z565,Z565⟩,⟨(R u114 Z929 114),(R (R (R Z2460 u44 44) u47 47) u64 64),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R (R Z1336 u89 89) u122 122),(R u120 Z3310 120),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨Z404,(R u51 (R u43 Z1785 43) 51),Z3810,Z404⟩,⟨(R u15 Z621 15),(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1041,(R u114 Z2689 114),Z1041,Z1041⟩,⟨(R (R Z1496 u89 89) u125 125),Z3384,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1538,Z3566,(R u65 Z116 65)⟩,⟨Z478,(R u37 Z1907 37),Z3896,Z478⟩,⟨(R u15 Z782 15),Z2342,(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u85 Z1159 85),(R u57 Z2924 57),(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨Z176,(R u91 Z1584 91),Z3665,Z176⟩,⟨Z504,(R u101 Z1995 101),Z504,Z504⟩,⟨Z817,Z2371,Z817,Z817⟩,⟨Z1222,(R (R Z3205 u122 122) u125 125),Z1222,Z1222⟩⟩,⟨⟨Z285,(R (R Z1735 u33 33) u50 50),Z3742,Z285⟩,⟨(R (R Z589 u28 28) u44 44),(R u57 (R u43 Z2076 43) 57),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u51 Z946 51),Z2484,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z3319,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩⟩,⟨⟨(R u65 Z437 65),Z1825,Z3861,(R u65 Z437 65)⟩,⟨Z694,Z2262,Z694,Z694⟩,⟨(R u85 Z1062 85),(R u120 (R u114 Z2790 114) 120),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1507,Z3433,Z1507,Z1507⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2611941 ok2611941)
