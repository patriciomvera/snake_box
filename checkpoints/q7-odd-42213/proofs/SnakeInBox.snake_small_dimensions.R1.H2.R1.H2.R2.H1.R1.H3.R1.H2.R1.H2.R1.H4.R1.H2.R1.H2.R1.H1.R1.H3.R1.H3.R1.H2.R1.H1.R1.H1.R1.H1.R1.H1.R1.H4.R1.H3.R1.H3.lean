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
private def s2298062 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 532541) (lf 14093884496544365527102) (lf 141838207991812)) (node (lf 82209907429036952849072136) (lf 12101424440460528091144) (lf 3424597) (lf 82209907429036952849072136)) (node (lf 6375612439) (lf 186922480205844) (lf 6375612439) (lf 6375612439)) (node (lf 4094042157) (lf 12986944728738600452128) (lf 4094042157) (lf 4094042157))) (node (node (lf 13355786375) (lf 140200686117051) (lf 3350935) (lf 13355786375)) (node (lf 86321931657363) (lf 6241755205) (lf 3539297) (lf 86321931657363)) (node (lf 35736342732825) (lf 123709622395033) (lf 35736342732825) (lf 35736342732825)) (node (lf 16040452239) (lf 1908967) (lf 16040452239) (lf 16040452239))) (node (node (lf 92919001325703) (lf 9445602264933595480224) (lf 3490077) (lf 92919001325703)) (node (lf 14429642887) (lf 14027448463) (lf 3383707) (lf 14429642887)) (node (lf 1008894837687255184) (lf 6510321693) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 106114751733905) (lf 61029808201775) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 42333143965709) (lf 56629748359175) (lf 3506497) (lf 42333143965709)) (node (lf 7969822190145161560200) (lf 15101206735) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1384489) (lf 8523620447) (lf 1384489) (lf 1384489)) (node (lf 12752191638) (lf 1007699) (lf 12752191638) (lf 12752191638)))) (node (node (node (lf 9798992004) (lf 499741) (lf 140754602934462) (lf 9798992004)) (node (lf 7674638256168252850316) (lf 8560262142083443769540) (lf 3408215) (lf 7674638256168252850316)) (node (lf 1318945) (lf 1540282755446358038) (lf 1318945) (lf 1318945)) (node (lf 11879686309) (lf 9445746397716005191888) (lf 11879686309) (lf 11879686309))) (node (node (lf 11208417415) (lf 17114325179) (lf 3547567) (lf 11208417415)) (node (lf 1677910035) (lf 15906513101) (lf 3342703) (lf 1677910035)) (node (lf 53330676293657) (lf 6376104027) (lf 53330676293657) (lf 53330676293657)) (node (lf 35737416605737) (lf 1908937) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 92918464454789) (lf 5167980613) (lf 3162411) (lf 92918464454789)) (node (lf 1261025489527685140) (lf 14966972559) (lf 3539327) (lf 1261025489527685140)) (node (lf 11611218085) (lf 123709890977949) (lf 11611218085) (lf 11611218085)) (node (lf 483379) (lf 16040911023) (lf 483379) (lf 483379))) (node (node (lf 112710479126669) (lf 127008023060679) (lf 3293509) (lf 112710479126669)) (node (lf 6107144219) (lf 123709085556881) (lf 6107144219) (lf 6107144219)) (node (lf 92919941079177) (lf 123710025195735) (lf 92919941079177) (lf 92919941079177)) (node (lf 12416524441) (lf 1007707) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 11074084997) (lf 103916332482716) (lf 141304358772929) (lf 11074084997)) (node (lf 1220629) (lf 181425459019852) (lf 3539287) (lf 1220629)) (node (lf 6509830173) (lf 122060287959238) (lf 6509830173) (lf 6509830173)) (node (lf 15906349229) (lf 9445746396616225063072) (lf 15906349229) (lf 15906349229))) (node (node (lf 22541666164743) (lf 1441187619047702576) (lf 3375385) (lf 22541666164743)) (node (lf 5838659603) (lf 15906611405) (lf 3187075) (lf 5838659603)) (node (lf 123705863938201) (lf 14832853147) (lf 123705863938201) (lf 123705863938201)) (node (lf 11879702697) (lf 1941613) (lf 11879702697) (lf 11879702697))) (node (node (lf 110512261111941) (lf 13490495621) (lf 3440943) (lf 110512261111941)) (node (lf 101715094446217) (lf 44535523123217) (lf 1376296) (lf 101715094446217)) (node (lf 56628003282983) (lf 53332690034775) (lf 56628003282983) (lf 56628003282983)) (node (lf 169328146415636) (lf 140203773452495) (lf 169328146415636) (lf 169328146415636))) (node (node (lf 1140973575) (lf 127008023044231) (lf 3539273) (lf 1140973575)) (node (lf 119859250946194) (lf 14027399313) (lf 119859250946194) (lf 119859250946194)) (node (lf 8560118009301034123400) (lf 140202833862863) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 104466222637210) (lf 208915397443644) (lf 104466222637210) (lf 104466222637210)))) (node (node (node (lf 1105927) (lf 8523358271) (lf 3187075) (lf 1105927)) (node (lf 1677893637) (lf 14631420108) (lf 3408225) (lf 1677893637)) (node (lf 4362346513) (lf 122060220711062) (lf 4362346513) (lf 4362346513)) (node (lf 91277957943850287122137102) (lf 130857454854310) (lf 91277957943850287122137102) (lf 91277957943850287122137102))) (node (node (lf 40133852274697) (lf 1441187618913386528) (lf 3490073) (lf 40133852274697)) (node (lf 10268893319) (lf 7449747535) (lf 3441021) (lf 10268893319)) (node (lf 106113677861009) (lf 6510321755) (lf 106113677861009) (lf 106113677861009)) (node (lf 11879686313) (lf 15906480301) (lf 11879686313) (lf 11879686313))) (node (node (lf 7379382255801213173892) (lf 47834058006599) (lf 3522869) (lf 7379382255801213173892)) (node (lf 7969714099905612644488) (lf 53331750363153) (lf 1835104) (lf 7969714099905612644488)) (node (lf 15503532199) (lf 69825498701911) (lf 15503532199) (lf 15503532199)) (node (lf 12819308695) (lf 1153052362330144944) (lf 12819308695) (lf 12819308695))) (node (node (lf 1187857) (lf 1646665) (lf 3359055) (lf 1187857)) (node (lf 6936696433977169445004) (lf 679955) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1532077) (lf 1843297) (lf 1532077) (lf 1532077)) (node (lf 4094124061) (lf 2089087) (lf 4094124061) (lf 4094124061))))) (node (node (node (node (lf 1106053) (lf 4362575917) (lf 140203773386943) (lf 1106053)) (node (lf 6493974569610265067656) (lf 12101532526851584983048) (lf 3490133) (lf 6493974569610265067656)) (node (lf 6375563287) (lf 186923151294484) (lf 6375563287) (lf 6375563287)) (node (lf 7315267629) (lf 1585320401457250336) (lf 7315267629) (lf 7315267629))) (node (node (lf 10134610055) (lf 12953575599) (lf 3416479) (lf 10134610055)) (node (lf 86321931657349) (lf 7315497029) (lf 3457383) (lf 86321931657349)) (node (lf 53328528777241) (lf 123159866687688) (lf 53328528777241) (lf 53328528777241)) (node (lf 1450033) (lf 15638257833) (lf 1450033) (lf 1450033))) (node (node (lf 110511187370119) (lf 9445602264933327044768) (lf 3359007) (lf 110511187370119)) (node (lf 1253401) (lf 14966972615) (lf 3408255) (lf 1253401)) (node (lf 1351717) (lf 6510321693) (lf 1351717) (lf 1351717)) (node (lf 12953460905) (lf 1648378493358686254) (lf 12953460905) (lf 12953460905))) (node (node (lf 86321394720901) (lf 56630687948871) (lf 3522881) (lf 86321394720901)) (node (lf 1269787) (lf 123709085556937) (lf 1269787) (lf 1269787)) (node (lf 10920688686960707141640) (lf 6376054863) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12349390998) (lf 1007667) (lf 12349390998) (lf 12349390998)))) (node (node (node (lf 4630814725) (lf 106115557187741) (lf 1153061708313116862) (lf 4630814725)) (node (lf 7674638256168252850312) (lf 8560262138234951729288) (lf 3424599) (lf 7674638256168252850312)) (node (lf 2214830105) (lf 1540278906820018198) (lf 2214830105) (lf 2214830105)) (node (lf 12685025453) (lf 9445746397716005191840) (lf 12685025453) (lf 12685025453))) (node (node (lf 13355901063) (lf 17114325167) (lf 3383707) (lf 13355901063)) (node (lf 1677910023) (lf 14832738501) (lf 3482023) (lf 1677910023)) (node (lf 53330676293649) (lf 6376087635) (lf 53330676293649) (lf 53330676293649)) (node (lf 26941055115281) (lf 1908905) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 110510650499205) (lf 4899512325) (lf 3244331) (lf 110510650499205)) (node (lf 1261021641035644936) (lf 16040714383) (lf 1179664) (lf 1261021641035644936)) (node (lf 11342749829) (lf 123709890863261) (lf 11342749829) (lf 11342749829)) (node (lf 417811) (lf 17114718415) (lf 417811) (lf 417811))) (node (node (lf 112711552868493) (lf 118210990497927) (lf 3408201) (lf 112711552868493)) (node (lf 102814874558611) (lf 14027432081) (lf 102814874558611) (lf 102814874558611)) (node (lf 128104447402121) (lf 140202833862875) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115288604825) (lf 1007675) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 13221568645) (lf 1564735) (lf 17248821441) (lf 13221568645)) (node (lf 172051) (lf 1695949) (lf 3391835) (lf 172051)) (node (lf 2214797329) (lf 999917878962077846) (lf 2214797329) (lf 2214797329)) (node (lf 8707709976289488437388) (lf 129757942939812) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 40134925950983) (lf 1441187619047702560) (lf 3408153) (lf 40134925950983)) (node (lf 5838659591) (lf 8707854109071898083468) (lf 3375485) (lf 5838659591)) (node (lf 106113677893777) (lf 122060556427418) (lf 106113677893777) (lf 106113677893777)) (node (lf 106114751783057) (lf 200118431744044) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 92919001391241) (lf 13758931077) (lf 3391797) (lf 92919001391241)) (node (lf 119307280490633) (lf 53331750412305) (lf 1572928) (lf 119307280490633)) (node (lf 56627600613383) (lf 69825498701915) (lf 56627600613383) (lf 56627600613383)) (node (lf 1387141673934684180) (lf 1144045712428351662) (lf 1387141673934684180) (lf 1387141673934684180))) (node (node (lf 3154255887) (lf 963883583378350214) (lf 3162443) (lf 3154255887)) (node (lf 1286173) (lf 15101206673) (lf 1286173) (lf 1286173)) (node (lf 8560118009301034107016) (lf 140202699612375) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1548349) (lf 208915397312572) (lf 1548349) (lf 1548349)))) (node (node (node (lf 4764917767) (lf 8523341883) (lf 3227907) (lf 4764917767)) (node (lf 204821) (lf 1679437) (lf 3440993) (lf 204821)) (node (lf 6509830161) (lf 123709622509769) (lf 6509830161) (lf 6509830161)) (node (lf 11879702695) (lf 127558852591782) (lf 11879702695) (lf 11879702695))) (node (node (lf 40134926016521) (lf 7121298999747529801888) (lf 3522841) (lf 40134926016521)) (node (lf 118207768879239) (lf 100949364644900102929432590) (lf 3506557) (lf 118207768879239)) (node (lf 123705863905425) (lf 761947) (lf 123705863905425) (lf 123705863905425)) (node (lf 106114751766673) (lf 1957999) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 7379454313395251101828) (lf 56630151028807) (lf 3359035) (lf 7379454313395251101828)) (node (lf 7969822190145161576596) (lf 12396576851988690042896) (lf 1884262) (lf 7969822190145161576596)) (node (lf 15503581351) (lf 6510338135) (lf 15503581351) (lf 15503581351)) (node (lf 12819161239) (lf 1153052362329948336) (lf 12819161239) (lf 12819161239))) (node (node (lf 44532435656713) (lf 44535120453641) (lf 3178833) (lf 44532435656713)) (node (lf 8117288054694580748428) (lf 6241689621) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1532079) (lf 1585320401457348688) (lf 1532079) (lf 1532079)) (node (lf 499771) (lf 1720444884832075870) (lf 499771) (lf 499771))))) (node (node (node (node (lf 1204357) (lf 4362575901) (lf 140754603065566) (lf 1204357)) (node (lf 7674566190327676371080) (lf 12101532530700077023240) (lf 3539285) (lf 7674566190327676371080)) (node (lf 10551960982613844508694) (lf 1761367) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 7315234853) (lf 1585320401323032608) (lf 7315234853) (lf 7315234853))) (node (node (lf 11208351879) (lf 17114341567) (lf 3449251) (lf 11208351879)) (node (lf 85771907383428) (lf 14027432133) (lf 3178861) (lf 85771907383428)) (node (lf 35736342700049) (lf 123159866687640) (lf 35736342700049) (lf 35736342700049)) (node (lf 35737416622121) (lf 15638257865) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 110512261111943) (lf 9445602263833815416992) (lf 3457321) (lf 110512261111943)) (node (lf 10330320810210796666888) (lf 16040714439) (lf 3441023) (lf 10330320810210796666888)) (node (lf 3020234789) (lf 761933) (lf 3020234789) (lf 3020234789)) (node (lf 11879653521) (lf 17114718439) (lf 11879653521) (lf 11879653521))) (node (node (lf 112709673787525) (lf 56630687883271) (lf 3547567) (lf 112709673787525)) (node (lf 1946378259) (lf 14027432137) (lf 1946378259) (lf 1946378259)) (node (lf 10920940892388331929608) (lf 8523604055) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12953526441) (lf 679987) (lf 12953526441) (lf 12953526441)))) (node (node (node (lf 9463472261) (lf 106115557073053) (lf 17249067233) (lf 9463472261)) (node (lf 7674638256168252833928) (lf 8560262142083443769480) (lf 3473751) (lf 7674638256168252833928)) (node (lf 2214830097) (lf 1540282755446259734) (lf 2214830097) (lf 2214830097)) (node (lf 12684992677) (lf 9445746397716005126304) (lf 12684992677) (lf 12684992677))) (node (node (lf 13356032135) (lf 1581121) (lf 3457297) (lf 13356032135)) (node (lf 5838675991) (lf 15906480325) (lf 3252619) (lf 5838675991)) (node (lf 88521223381137) (lf 104576584825608357357961242) (lf 88521223381137) (lf 88521223381137)) (node (lf 35737416572945) (lf 15638012073) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 92919001325701) (lf 1459208065542299652) (lf 3309867) (lf 92919001325701)) (node (lf 1261025489527685128) (lf 1712209) (lf 1245208) (lf 1261025489527685128)) (node (lf 11611185285) (lf 121510666272924) (lf 11611185285) (lf 11611185285)) (node (lf 169328817618980) (lf 17114718383) (lf 169328817618980) (lf 169328817618980))) (node (node (lf 112710479093893) (lf 127008023109831) (lf 3424585) (lf 112710479093893)) (node (lf 120407060603027) (lf 15101206729) (lf 120407060603027) (lf 120407060603027)) (node (lf 8560118009301034123428) (lf 123710025162959) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 94905178124558541550665754) (lf 8523833435) (lf 94905178124558541550665754) (lf 94905178124558541550665754)))) (node (node (node (lf 13221601413) (lf 4362592315) (lf 141304291655872) (lf 13221601413)) (node (lf 1946361877) (lf 1794253) (lf 3318163) (lf 1946361877)) (node (lf 4362346521) (lf 122060287959190) (lf 4362346521) (lf 4362346521)) (node (lf 4228259887) (lf 13208364209916567142438) (lf 4228259887) (lf 4228259887))) (node (node (lf 40133852209157) (lf 11806208975238779502624) (lf 3424537) (lf 40133852209157)) (node (lf 10268893331) (lf 1695823) (lf 3391869) (lf 10268893331)) (node (lf 123705863938193) (lf 1810525) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953460911) (lf 1941709) (lf 12953460911) (lf 12953460911))) (node (node (lf 110511187435657) (lf 112163609419908) (lf 3424565) (lf 110511187435657)) (node (lf 119309428007061) (lf 53331750395977) (lf 1638472) (lf 119309428007061)) (node (lf 11745435815) (lf 6510338139) (lf 11745435815) (lf 11745435815)) (node (lf 169328817504276) (lf 17248936145) (lf 169328817504276) (lf 169328817504276))) (node (node (lf 5301739535) (lf 1035941177416278150) (lf 3244363) (lf 5301739535)) (node (lf 85837127663781805736280084) (lf 712787) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 163831125229612) (lf 140202699579599) (lf 163831125229612) (lf 163831125229612)) (node (lf 4362575931) (lf 1711434935858593852) (lf 4362575931) (lf 4362575931)))) (node (node (node (lf 9597689991) (lf 8523341871) (lf 3252619) (lf 9597689991)) (node (lf 237589) (lf 7315529805) (lf 3490145) (lf 237589)) (node (lf 6510092321) (lf 123709622509721) (lf 6510092321) (lf 6510092321)) (node (lf 12819243183) (lf 1908841) (lf 12819243183) (lf 12819243183))) (node (node (lf 40134926082057) (lf 9445602264933595545776) (lf 3391773) (lf 40134926082057)) (node (lf 14429659287) (lf 14027448519) (lf 3539325) (lf 14429659287)) (node (lf 123708011454617) (lf 6510321741) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953460909) (lf 69826438291535) (lf 12953460909) (lf 12953460909))) (node (node (lf 1155085) (lf 56630687899719) (lf 3375425) (lf 1155085)) (node (lf 7969822186296669536392) (lf 123709085573321) (lf 2080894) (lf 7969822186296669536392)) (node (lf 15503515783) (lf 69825498701903) (lf 15503515783) (lf 15503515783)) (node (lf 104465954029718) (lf 1153052362061512880) (lf 104465954029718) (lf 104465954029718))) (node (node (lf 44533509398537) (lf 57729796874309) (lf 3375445) (lf 44533509398537)) (node (lf 8117414157133615890572) (lf 186923151409220) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12483674284) (lf 12986944728738600452128) (lf 12483674284) (lf 12483674284)) (node (lf 4362575917) (lf 1720444884831944766) (lf 4362575917) (lf 4362575917))))) (node (node (node (node (lf 1204359) (lf 499757) (lf 140754603065534) (lf 1204359)) (node (lf 7674638247921714299016) (lf 12101532530700077006856) (lf 3359063) (lf 7674638247921714299016)) (node (lf 10551960982613844475918) (lf 1540282755446358086) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 7315365933) (lf 123710025179297) (lf 7315365933) (lf 7315365933))) (node (node (lf 13355835527) (lf 140200686117039) (lf 3514795) (lf 13355835527)) (node (lf 1237015) (lf 14832771277) (lf 3309933) (lf 1237015)) (node (lf 53328528744465) (lf 119311374549144) (lf 53328528744465) (lf 53328528744465)) (node (lf 26941189333009) (lf 15638257833) (lf 26941189333009) (lf 26941189333009))) (node (node (lf 84122371432581) (lf 1613893) (lf 3522857) (lf 84122371432581)) (node (lf 10330320810210796666888) (lf 13893165199) (lf 3506559) (lf 10330320810210796666888)) (node (lf 2751766533) (lf 761885) (lf 2751766533) (lf 2751766533)) (node (lf 12953460881) (lf 16040911055) (lf 12953460881) (lf 12953460881))) (node (node (lf 95118293082253) (lf 118211393167559) (lf 3178821) (lf 95118293082253)) (node (lf 3959660571) (lf 15101206733) (lf 3959660571) (lf 3959660571)) (node (lf 10920940892388331913224) (lf 8523604047) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12953526425) (lf 1040507) (lf 12953526425) (lf 12953526425)))) (node (node (node (lf 10000343173) (lf 105565801365676) (lf 17249067201) (lf 10000343173)) (node (lf 84672462880915) (lf 8560262142083443753096) (lf 3490135) (lf 84672462880915)) (node (lf 4362346525) (lf 122610110881991) (lf 4362346525) (lf 4362346525)) (node (lf 12684992653) (lf 9445746397715736690848) (lf 12684992653) (lf 12684992653))) (node (node (lf 1122313) (lf 11806208975238779502624) (lf 3522833) (lf 1122313)) (node (lf 47830433718279) (lf 13758931085) (lf 3449251) (lf 47830433718279)) (node (lf 106113677893785) (lf 14967087323) (lf 106113677893785) (lf 106113677893785)) (node (lf 106114751783081) (lf 15638012073) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 110511187370117) (lf 13758963909) (lf 3326251) (lf 110511187370117)) (node (lf 1261025489527668744) (lf 53331750412361) (lf 1277980) (lf 1261025489527668744)) (node (lf 1368103) (lf 1826911) (lf 1368103) (lf 1368103)) (node (lf 169328817618964) (lf 16040714415) (lf 169328817618964) (lf 169328817618964))) (node (node (lf 112711552966797) (lf 118211393151111) (lf 3457353) (lf 112711552966797)) (node (lf 120409073885339) (lf 123709085524113) (lf 120409073885339) (lf 120409073885339)) (node (lf 8560118005452542083208) (lf 140202833862871) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12685107355) (lf 208915397443676) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 13221798021) (lf 4362592303) (lf 3162371) (lf 13221798021)) (node (lf 1946361877) (lf 1794255) (lf 3375457) (lf 1946361877)) (node (lf 6509830169) (lf 118761685827734) (lf 6509830169) (lf 6509830169)) (node (lf 7449600047) (lf 130857454854342) (lf 7449600047) (lf 7449600047))) (node (node (lf 22541666230281) (lf 1441187619047604256) (lf 3473689) (lf 22541666230281)) (node (lf 118207768879251) (lf 6376005711) (lf 3416479) (lf 118207768879251)) (node (lf 123708011454621) (lf 6510321755) (lf 123708011454621) (lf 123708011454621)) (node (lf 106114751766697) (lf 1941677) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 110512261243017) (lf 1630279) (lf 3506485) (lf 110512261243017)) (node (lf 6789122479188201341064) (lf 53331750395921) (lf 1753174) (lf 6789122479188201341064)) (node (lf 11342766215) (lf 53332690001999) (lf 11342766215) (lf 11342766215)) (node (lf 12819308711) (lf 1153052362330144976) (lf 12819308711) (lf 12819308711))) (node (node (lf 113261375774854) (lf 1035945575865442438) (lf 3293515) (lf 113261375774854)) (node (lf 85837127663781805736230924) (lf 745555) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1433773) (lf 1144036915530088654) (lf 1433773) (lf 1433773)) (node (lf 4362575931) (lf 208914457788476) (lf 4362575931) (lf 4362575931)))) (node (node (node (lf 11208302727) (lf 12953575611) (lf 3293443) (lf 11208302727)) (node (lf 172037) (lf 5436448781) (lf 3514795) (lf 172037)) (node (lf 18143888220177) (lf 119311441666201) (lf 18143888220177) (lf 18143888220177)) (node (lf 11745419407) (lf 57731273269289) (lf 11745419407) (lf 11745419407))) (node (node (lf 84122371432583) (lf 9445602264933595545760) (lf 3440925) (lf 84122371432583)) (node (lf 14429642899) (lf 14966989007) (lf 3359103) (lf 14429642899)) (node (lf 123708011454609) (lf 794717) (lf 123708011454609) (lf 123708011454609)) (node (lf 11879686289) (lf 69826438291503) (lf 11879686289) (lf 11879686289))) (node (node (lf 15944059559941) (lf 47833655336967) (lf 3408193) (lf 15944059559941)) (node (lf 7969822190145161576584) (lf 14027448521) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1035923583082487942) (lf 6510338127) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12752191654) (lf 1153051262549885104) (lf 12752191654) (lf 12752191654))) (node (node (lf 82209907356971112272592904) (lf 12101532530700077023300) (lf 3391829) (lf 82209907356971112272592904)) (node (lf 4228128791) (lf 186923151409172) (lf 4228128791) (lf 4228128791)) (node (lf 1417261) (lf 1585320401457348640) (lf 1417261) (lf 1417261)) (node (lf 4362575901) (lf 1720444884026638398) (lf 4362575901) (lf 4362575901))))))
set_option maxRecDepth 65536 in
private def p2298062 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126a26fc25d060d 0x13861bf8435095e 0xc22271c3e707f9 0x89c0be44e585ea) (w 0xf841fe42218442 0x10ac243830c89cf 0xd6c215c0cd0862 0x13ae1ad830c89d3)) (q (w 0x121a276c3750621 0x12dc25a44ef8982 0x3c2279c49909e3 0x13d607d80fd03de) (w 0xc2227bc4ef0861 0xbd417f44f987ca 0x13f626084be89f7 0xd941f983fd0966))) (q (q (w 0x99c18944ff87ce 0x2b4275450186da 0x136419084d489d7 0x10f2282c4cd0a07) (w 0x130423e443d896e 0x12dc22f4507890e 0x134c0f584d08a13 0x142e260849683d7)) (q (w 0x143e1c1850d897e 0x1264288c4b708fd 0x142e28584868a27 0x127c24e4515860e) (w 0x114a28bc461093b 0x9a418b45098a12 0x7ae0f584cc8a33 0xdf228dc4af0901)))) (q (q (q (w 0x130422e451d8a26 0x6de0db817c8a3f 0x1102290c2ed0721 0x125423b4441884e) (w 0x148e0ba8291089a 0x113a292c15703c5 0x5f2210c1750842 0x12dc22941898312)) (q (w 0x149e24f8456889f 0xc7c26b45298906 0x8a40be452b89aa 0x12fe28f84be8a5b) (w 0x127c241451f846e 0xfb61f683fc8a5f 0x5d2298c3e50601 0xaac14c444d889a))) (q (q (w 0xe3c1c882c3065e 0xcce07683328557 0x3da299c1c30485 0x28c07045358686) (w 0x14e6172828e8a6f 0x122a29dc11d06fd 0x14fe262853d895e 0x126c236c4af08d9)) (q (w 0x150e1c18541850a 0x112c256c4ad0835 0x86427145458002 0x425684748a8f) (w 0x12d41f944ad8522 0x13cc1f945498846 0xc1a2a6c3850a97 0x67c03b454f86b2))))) (q (q (q (q (w 0x154628683fc833f 0x932247c49f091d 0x11cc233c41908ce 0x27417f45538522) (w 0x13cc1c245558682 0x155e10f823e89e7 0x15661bf85170465 0xdfa28ac51506fd)) (q (w 0x1424119455b8a26 0x152c1bf4509839e 0x1576285837e8a97 0x13a608b80ad09d1) (w 0x12e221dc4290875 0xf8417f451b8a36 0x12e424183f30abf 0x115422b8425084e))) (q (q (w 0x107420d8000884f 0x109424082fe8837 0xfcc0e784b907ca 0x50c1c9441d884e) (w 0x138406744258762 0x26c100841c88ab 0x108621084a88907 0x11cc20c84a50765)) (q (w 0x10a422344198522 0x10a62148458888f 0x73a22cc54502e9 0x12a61f18427884e) (w 0x120e24182010136 0xa42225c44b02e9 0xf841f9447588ea 0x108c23f84b505fa)))) (q (q (q (w 0x114c25b84328973 0x151604d81d089c3 0xff2237c4ab08dd 0x1444219456187c6) (w 0x159619e82fc8ac7 0x10dc222c4ab0889 0x423384168acf 0x119e27b830a882f)) (q (w 0xbfc2b4c5630191 0x15b62b182fe8ad7 0x153a21ac4af0869 0x153a2aec3590aba) (w 0xaf41ee454f85ea 0x15c610c82328adf 0xfca2b9c0670111 0x12d42bac1cf07c6))) (q (q (w 0x73a211c42308a6 0x15d2229c4390a4e 0x109a22bc4bb08ae 0x152a213c209013a) (w 0xf0a25ac2090222 0x7ec15c81970842 0xdec1fd84e3030e 0x125c26283ef07e6)) (q (w 0x122c26084af0966 0xcfc1f3854f090e 0x14f4183418786b2 0x7be0f7820e8573) (w 0xff21e1c347084d 0xfca210c3650432 0xd1c27d84278a36 0xf62243c209013a)))))) (q (q (q (q (q (w 0xc32154c3dd0552 0x13ea1ecc25d06ca 0xbfa04bc097068e 0x109e1f38347084e) (w 0xc42245c34705fd 0x2fc18b452786d2 0x15d605f80088a9f 0x15de112836f0811)) (q (w 0x10441f983e709b9 0x139428382fe8af3 0x82c106817c8af7 0x15b62b680c68417) (w 0x15f61de83bf0a45 0x97427d85070615 0x88c105450785ea 0x155a2bfc243048a))) (q (q (w 0x6f40da817d0416 0x146c1fa45578afe 0x128e25584a28b03 0x160e170836d071d) (w 0x16161b483490715 0x11622c3c04f0a6d 0x39c072807100e6 0x3960868105020e)) (q (w 0x3e06f800f01b5 0x15da082c21f02f9 0x6740c441078822 0x626010839a821b) (w 0x13720cec3a10735 0xea41ef4427884e 0x40c07a457785da 0x12bc244843f060e)))) (q (q (q (w 0x40e23f8481096e 0x14b221fc21909fd 0xeec203422b8456 0x120625f83fe88ff) (w 0x814257c347087d 0x118e2328462840b 0x66c0ee4235846a 0x108429f83088337)) (q (w 0xa0a27fc3e706ca 0x274245428384ba 0x5dc0bd82108a5b 0x88c0cd82428423) (w 0x14fe17a857a8337 0x15ee183825d09b5 0xae626283650571 0x147a210c3e70841))) (q (q (w 0x67a28fc4210432 0xc6c280419f804a 0xf6605683d88a03 0x225ac3430969) (w 0x11240ba4001883e 0x666228819882eb 0xa420f6c45b03d9 0x11dc148441f88e6)) (q (w 0xaee23c82ba8523 0x110a196c4930659 0x13040f644438982 0xaee26082ba83db) (w 0x10b2196c4b70659 0x127c21c442d8956 0x10be232842e8873 0x107a0bac4b102e9))))) (q (q (q (q (w 0x1254234441f8962 0x624a80008893 0x1162148c4950521 0x51c228c1cb0392) (w 0xa3a22dc1d5039e 0x11961d482ed04a2 0x11a605c80b50011 0x141a239c1590735)) (q (w 0x274104852d0206 0x40e1a3825d05ea 0x11de1da82e707ad 0xa3223cc22b03c1) (w 0x432249c2ed075e 0x5c40b781df0452 0xe62086c159074e 0xe9e1d583c502b2))) (q (q (w 0x8fc0d981bb0209 0xbdc2564105848a 0x158c181449585f2 0x14c40e7449f819e) (w 0x1072255c44f0a22 0x54c22c441d8952 0x6cc0be44a982a2 0x84c11d41b38376)) (q (w 0xfb61a983ec8963 0x132a25bc35506fd 0x14341bf44c18366 0xcdc1a983ed0a0f) (w 0xcde19b84b686a7 0x144427e84e705fd 0x12de1bf8499092e 0x232298c3730531)))) (q (q (q (w 0x20a025c0630096 0xfac1f9406380ce 0x158e060857487d7 0xb6e16d841f08f5) (w 0xfaa0c0c18107ed 0xf141ee43eb83ee 0x11ee01e8284883f 0x33a2bac0170011)) (q (w 0x8541194589807a 0x60c0c041f783ee 0x162e166828c8303 0x11360d281a90899) (w 0x16361e4815b0731 0xe122c7c4630465 0x13f41ff45418a82 0x120624082368b23))) (q (q (w 0x164e20782210811 0x103c0de8221080d 0xff627e83fc8443 0x152a283c50709c5) (w 0x165e1b0859587ce 0x138a2c8c591092d 0x145c1bf459989fa 0x5942b380cc8a2f)) (q (w 0x159e19f837e819b 0x166e0de81b502f9 0xbfa2cec2670531 0xfea289c37f0a26) (w 0xfea286c37f0a1a 0x864240459f87ce 0x1124253448186c2 0x222126c3b3049a))))))) (q (q (q (q (q (q (w 0xe0a045c08b001a 0x8041f8444986be 0xb5e16b83808b43 0x1da16ec2dd071d) (w 0x36a011c2c90046 0xf1411045a3817a 0x169601082748443 0xe4a0c4c01f0311)) (q (w 0xed41ef45a7876a 0xdfc28583088b53 0x16ae05e83148a17 0x12d61b083e70969) (w 0x138c1f385490985 0x152a2d6c3430412 0x1444296820907c2 0x16be19f837f0932))) (q (q (w 0x16c604e8341096d 0x142a2d9c0bd062d 0xfda2dac54b07c2 0x97418644f389e6) (w 0x15462a8837e861b 0x13922dbc2ed07bd 0x60411c45b9869e 0xbb41c741818406)) (q (w 0xca419582fe8b77 0x14de02685368657 0x73a091c1230709 0xc6c1c445298a52) (w 0xbcc1c6438985da 0x16fe1e284048b7b 0x102a036c06d09e9 0xc5a205c3cb06e2)))) (q (q (q (w 0xdfa161c3150586 0x6b411b44f5822e 0x170609b838c846f 0x8ca137c26f0625) (w 0x2ec13745c3822a 0x1196027846484df 0x232287c50f07fd 0xf722e2c2eb00d2)) (q (w 0xd6c1bf45c785be 0x172e176828e8b93 0x7722e6c15902dd 0x5640f141dd844a) (w 0x174601085b28b9f 0x174e190805701bd 0x6da076c0ed011d 0x4442ad41b7835e))) (q (q (w 0x14322adc3410aaa 0x12e2286c33f07ce 0x11440e745d5867e 0xb6408d838288a3) (w 0x2f418e83128baf 0x11ce1d184728bb3 0x5ee0bb817b041d 0x83e01e825d09d1)) (q (w 0x1492274c2470725 0x44425b40c18182 0xdc06745db8682 0x17462e880de8bbb) (w 0xe122efc33f09f5 0x47c06745e185b2 0x14ce11285328bc7 0x179605c804101ad))))) (q (q (q (q (w 0x171a2e4c1170b91 0xc8429045c78796 0x35c02b83228a43 0xafc1c845e781b6) (w 0x17ae19f841c8bd3 0x36a28cc31f0a31 0xc8423245ed83ce 0x17960f485e488cb)) (q (w 0x16f2240c11d0901 0xbb419345bd881a 0x13922f7c38b071a 0x122a2f8c0c909ee) (w 0xf8c1f283f30a36 0x1c00180a48a37 0x17d612e830a8be7 0xe322f4c5e90715))) (q (q (w 0x149a2fbc2e70696 0x8642e1452784d2 0x1040ab81708b87 0x222fcc0090756) (w 0x151a2fdc0a10146 0xe8c1cc454786c2 0x163c26445fd82b2 0x47410c85470b1f)) (q (w 0x17fe09982408a8f 0xe42300c0bf0629 0xe4a301c13d063a 0x2b42f8414d829a) (w 0x181e055841a8c0b 0x14ea304c2490959 0x2b4184453b867e 0xe841cc430986ca)))) (q (q (q (w 0x182e05e81e28733 0x33a306c2550725 0x26c065460f8226 0x13a60a184e88c23) (w 0x168a309c0a301ad 0x28400445a383ce 0x4b42fd80d88c2b 0x186619f84828c2f)) (q (w 0x169618b85a501b1 0x17d230dc2010a8d 0x26c255461d89de 0x145e28b82388c3f) (w 0xfea013c02704e9 0x5d425243fb8afa 0x1136226823882eb 0xe12015c02b04e5))) (q (q (w 0xbcc1ed433d867a 0x184e0268612894b 0x106a009c01304a9 0x2bc0654621813e) (w 0x10342f740318062 0xe9417682888197 0x92c12c84ac8bdf 0x7760f381dc8c47)) (q (w 0x18960f3822503c1 0x5f2313c15d0735 0x784111c21f0446 0x18ae0d3844a8c53) (w 0x18b61d083c5072d 0x11d2317c1310a41 0x18aa23ac3450676 0x85c22541ab8356)))))) (q (q (q (q (q (w 0xa8420b4215842a 0x188a150c2ff0602 0x16ea12fc24904be 0xf141cc44178642) (w 0x112e11284088733 0x16ee02b83af0b95 0xe4a311c2250475 0xeac0a4862b876e)) (q (w 0x8fc10f81b68c63 0x8041fb41b7848a 0xfcc1f181cc848b 0xc8402b8492839b) (w 0x16ee19085ba8927 0x18ce02b832101b9 0xcb231ac0a70a7d 0xebc1ee432d87d2))) (q (q (w 0x92c304463785da 0x18e6170838c8c13 0x11d231dc4130aad 0xbf4049809f0836) (w 0x4dc31d43018602 0x15fc0d7820a8c7b 0x16020d7c12f036e 0x6de29683470412)) (q (w 0x13fa2bfc0a709fd 0xae42104581815a 0x144424c85c88573 0xd2414c45c985fe) (w 0xe2c2fb82e10c7f 0xa62170c40d071e 0x19061b8836b0696 0x103417982e10722)))) (q (q (q (w 0x4ac2f042e1826a 0xd6c08e850a8257 0x122e2b4848a8bc3 0xbcc1c845698242) (w 0x4ce099823a8c87 0x124c09e82ed0555 0xd2c31f45bb8b76 0xdac1b882988c7f)) (q (w 0x4c410284ce8c8b 0x11a406f45d38ba6 0x15c09885370c8f 0x140e26a83790a06) (w 0x9da29bc1150191 0xa2e145828f057a 0x13142e7853d0af5 0x13fc1b28421014e))) (q (q (w 0x11a2147c2f509aa 0xa3e14785d308ca 0xbd414785810999 0x40e0878102851f) (w 0xa14109823508e1 0xa3c20684dc821f 0xa3e2c084dc846b 0xa3c266446585ea)) (q (w 0xb8c14c428f83d2 0x11c627c81ce85c7 0xbd411a840d051d 0x9442e6828a846b) (w 0x7a423480b90296 0x1782128c057075a 0xa2e19f82f5014e 0x15c235828309a9))))) (q (q (q (q (w 0x91c0b985d5005e 0x136c0dc86310292 0xeac0f483a708f2 0x804266828b0507) (w 0x8b426c84150c32 0x104c2694235846a 0x12c2147c23509b2 0xeb61f984e303e6)) (q (w 0x26c27884c703d6 0x70c0848489091e 0xd6428584e50a7e 0x134c0b082f507ce) (w 0x103c26e4415867e 0x8d426980a7082a 0x12ec1d64415851e 0xbfc23e852f09fa))) (q (q (w 0xbd418285e70122 0x16bc26743ad87ce 0x70c1d68109025e 0xcfc1bc84dd06b2) (w 0x5840f584cd0c4a 0x105411a84d3051e 0xeb604d85c8846b 0xa3c19f82f5046a)) (q (w 0x5d60ba83b2846b 0xc1c12c825f0601 0x131419d85110a7a 0x10fc05880b30986) (w 0x2ce27f842106ca 0x7a42bf85d309aa 0x96626c820105ea 0x53c0ed847f0729)))) (q (q (q (w 0x128c1d5814b02de 0x136c12e85f5091a 0x7a405382f5021a 0x135212fc469009a) (w 0xc1412f850504a2 0x133412c84dd046a 0x2842fc425189a6 0x133c098861301ae)) (q (w 0x6e408684db0206 0x952050c1e908f2 0xedc31883df05ce 0x28402681e302d6) (w 0x9e40f484790372 0x1364269825909ba 0x171c13b40a1846a 0xebc249810d04bf))) (q (q (w 0x17cc02b81e90372 0x28426a85030c66 0xc140f4825108f2 0x96426e84d9046a) (w 0xf6a050c4d3099a 0x186c26e410d876e 0xa2c100828284a3 0x134c26680a104a2)) (q (w 0x17d41d384da8143 0x494064843109de 0x15a426782e10996 0x9e4193809b05ea) (w 0x119405680c3060a 0xd8c2a9425989b2 0x7540e7800b09f2 0xcec22784ab09de)))))))) (q (q (q (q (q (q (q (w 0x15ac2198431068a 0x80417a81150192 0x28412c80ad0136 0x134c050861909a6) (w 0x9742e784da8017 0x14fc27780a7060e 0x274296834708fa 0xd9417a863b099e)) (q (w 0x7ac09e853309ba 0x286266822d02c2 0x121c0d7c1af099d 0x8b40b081eb07ce) (w 0xb6428e4259899a 0x4e426784cb0aaa 0xd6c2998109025e 0x136419f825909ba))) (q (q (w 0x5840f582f50142 0x16ea050c4cd045a 0x135426684d90a0a 0x7ac25a81ae84b3) (w 0x6be266822d02c2 0x133c23c809d0c69 0x14cc11e812f031a 0x8b40b081eb044a)) (q (w 0x13741ad81c3099a 0x5cc12c833f035e 0x28426a8057075e 0x8b40b081eb0386) (w 0x2860058235099a 0xbcc2f881130995 0xd1c26781370722 0x2b41b2853f066a)))) (q (q (q (w 0x9e4193809b09ba 0x15aa0d7c0c3060a 0x7ae26783470216 0x15b212cc1e50a65) (w 0x133c26583470072 0x9640848137027e 0x26c17a81af015a 0x15b413d837c835f)) (q (w 0x2b41ad811709d6 0x11f428884ef0932 0x6bc26c833f05fe 0x90a12cc09b05ea) (w 0x131c200821303ca 0x2b41b284e5091e 0xf9c0db84cf026e 0xec40e182f509ba))) (q (q (w 0x32c201824084f7 0x7ac1e6863f0416 0x26c06182f5060a 0x133a065c0ad0386) (w 0x32c08481370916 0xeec13d85c7015a 0x26c17a86370b6e 0xf7a065c3af0386)) (q (w 0xbc2c541eb85ca 0x13ac2b6837d04ae 0x1264056835b022e 0xbfc23e851109de) (w 0x32c26c8325067e 0xc1412c84d5075e 0x30c005823505ea 0x12b2005c0a10136))))) (q (q (q (q (w 0x133a050c26504c6 0x2b429b40c38ab6 0x49e09385dc8197 0x7520e5c1cb0541) (w 0x12fc2b0423589c2 0x15840e742598a12 0x117422f84fd089e 0x149a131c2190462)) (q (w 0xdcc18c427b8636 0xa2e1a3851a8507 0xf72147c2f50a25 0x33a150c2df079e) (w 0xaa092c1250072 0x17f423985cf058a 0xb7e08a84cc8057 0x36a0e8c14703a1))) (q (q (w 0x96411940db8bf6 0xb861e483dc84b3 0x134a0d9c1b30111 0x86412c40cb8196) (w 0x7260e481ce84b3 0xa620b3c1ad02cd 0x6422d43018666 0xc9622980c8860f)) (q (w 0x10c422784ef08e1 0x1352064c0c90866 0x33a01cc4cb0072 0xdac2df4235846a) (w 0xd8e05680c88667 0x59a1cac2cf0521 0x79c12141678076 0x8741ff43a78272)))) (q (q (q (w 0x87e10f81f0879b 0x101a1e7c0bd0a31 0xf76112840f078a 0xe5a1ffc1350719) (w 0x104c2e043c7878e 0x12f423185c28807 0xeca20ac5a10402 0x14a429643b38546)) (q (w 0xdac225443f813a 0x99e133831088a7 0x99a162c2c507b5 0xb72133c36d0636) (w 0xe5a16ec31b06da 0xe62188c3d104da 0x18f2016c62d005a 0x2fc047439983ce))) (q (q (w 0xf461fe845c811f 0x18821edc20b047d 0xaf413a43fd8126 0x11ae01e861088cb) (w 0x732238c1190a3d 0x8e20e6c44f09e2 0x10fa239c1ad0232 0xb5419e443f8412)) (q (w 0x11fe13683c6867b 0xb0604682c10105 0x3c607e833101e1 0x3ee07d81ef01f9) (w 0xc520f7c1e70ba1 0x9a42f7433186d2 0xf8c1f281b684d3 0x8de08c823687c7)))))) (q (q (q (q (q (w 0x7aa20fc40d083d 0xd642ca41eb8772 0xa541a5806c890f 0xa560d0807680db) (w 0x11c2245c13b0c85 0x6d41e94471835a 0xcfc14743d787ae 0xbd419f83ac851f)) (q (w 0x12361058240875b 0x16a21ebc3d707bd 0xa52172c3a905ca 0xb413942958596) (w 0x1674189402d8c5a 0xb2e0e385fe84e7 0x11fa189c2490ac9 0x2fc0f1447f8742))) (q (q (w 0x71c20984a48927 0x12961b084f48947 0x1b2224c2cf0891 0x1b609880050146) (w 0x5600a82af04a9 0x189a051c0a90c0d 0x79c31140a984e2 0xf0c04e828a84ab)) (q (w 0xbdc19d832c84e3 0x65414e85228517 0xfac11c823307ee 0x2542f141818302) (w 0xa7617983fe8467 0xc5a157c1350b79 0x9d606085cf04ea 0x80c118818307e1)))) (q (q (q (w 0x80e1d083c68307 0x7ba134c31b04d1 0x82413841ef8172 0xcb616185a484e3) (w 0xbec12284250399 0xbee10084f1048e 0x87a1e1c3b70b6d 0x105a077c20b01de)) (q (w 0xcca10fc413027a 0xf8c21f4333881a 0x87c1978520878f 0x10221f1c413027a) (w 0x8ac0ef43f18456 0xffe110841e8457 0x11fc13d824f0531 0xca41f9426984d2))) (q (q (w 0x12fc2e1427b87d2 0xee415943298842 0xf442b8406f80de 0x17d427b846a8773) (w 0xaac2e543d185ea 0x107e04d86048557 0xbfc17b82f90c11 0xf422a44258606)) (q (w 0x4741b0855088ab 0x15430b44ab8432 0xbd417e44ad84d6 0xdb42ec42fd867e) (w 0x104422944b184da 0x48e1a181228823 0xa1a229c0bd0c49 0xb1c0134035806a))))) (q (q (q (q (w 0xa1e1b88638804f 0xb1e17683a507fd 0x15321b8c3750a61 0x1444104855507c2) (w 0xe9619f83850932 0x14fa1ffc09b0bd5 0xd6414744bd8136 0x65c00d8458897f)) (q (w 0x27c2a8820703f6 0x121c286850b0126 0xd6425f855d07ce 0x93200dc33f05ea) (w 0xdcc18a41978546 0xc561b783f0849b 0x7aa119c0370465 0xcbc1c841eb837a))) (q (q (w 0xec4274432f871e 0x153c198859c88b3 0x3e2243c31b017e 0x90a078c20d01e2) (w 0x105207cc225081e 0xbec25c441587ce 0x12fe04d85de85f7 0x1222129c2530531)) (q (w 0xbb415544c58a92 0x13861a7841e8557 0x107208ac11504b1 0x96619f820105f6) (w 0x22217dc2d90749 0x16441bf41a18342 0x13a619a8482874b 0x1192275c3b70b25)))) (q (q (q (w 0x19c2b980830042 0x9ec0c04021804e 0x20e07381ec804f 0x152a073c2010839) (w 0xc4a0c0c3e90672 0xea414641ed8a22 0x66c1ed433985da 0xf6e0a281d48337)) (q (w 0xed41ef82a50725 0x26604c81d0854b 0xe2c0e8c137099d 0xe421c5c335068e) (w 0xc6c31f858505c6 0x162426a42e385ba 0xa9e1538298883b 0xdae1b58349055d))) (q (q (w 0x45626e81150999 0x136a1b9c3730809 0x79418282790056 0xbf413e837a8057) (w 0x12242778511092e 0x2c19f82f509be 0x11a42f6400b8056 0x71c2fd83d50116)) (q (w 0x79c0ae819f020a 0xe6c1cb820b0996 0x42408d84cd0406 0x6c1d68257099e) (w 0xf7426e8187096a 0xc8c26d83a10b1a 0xae13c830506f2 0x22e0f3820f0999))))))) (q (q (q (q (q (q (w 0x132a0c3c4bf0999 0x38423485d7008e 0x274267812f0bda 0x177c048808b030e) (w 0x12242778511092e 0x2c268802b09be 0x9e41bc835b0646 0x1362005c2f5060a)) (q (w 0x109a015c00b0732 0x11e10482f5013a 0x18a405384f9087d 0x894121823f0316) (w 0x13bc09e81e7008e 0x14bc25d857908fa 0x13641a382f50a5a 0xac26782090016))) (q (q (w 0xd9422584dc808f 0x12ec2bc8047069e 0xd1c29682090a5e 0x136417a802b099e) (w 0x6bc266402b8016 0x2c26c84130056 0x13ec2dc838a808f 0x10cc218851109de)) (q (w 0x104c02384d108d6 0xc14193800b09b2 0x133404d80ad04f2 0x1ac0d9400b8056) (w 0x9d414c805b05d2 0xcc406f82c300ee 0x5e40bb813d063a 0xae05e81e70c52)))) (q (q (q (w 0x2442fd85db099d 0x79c0f082130bda 0x137401584d906c2 0x16b2023c0bd0c4a) (w 0xa9c2b9406b86c2 0x15ca045c17700ee 0x9b418c82bf0592 0x3b403380fd0116)) (q (w 0x2405e80d300b6 0x22c2fd80d68117 0x137403584cf041a 0x13640f082130c4a) (w 0x124c0af80470056 0x79c004862902ee 0x139c0614047817a 0x125c06b84fd0bf6))) (q (q (w 0x13040dd85d700b6 0x84c3148179008e 0x13641b081e703c2 0x189426e82790056) (w 0x166424b4047817a 0x35c02984cb0bae 0x11c03584cf0bf6 0xd840f381e10426)) (q (w 0x137413c802b09b2 0x133a023c0bd0c4a 0x11c084812f0b62 0x84c01584d906c2) (w 0x9e431281e109ba 0x20a015c0bd03ce 0x2040d5821b03f2 0xbe412580750836))))) (q (q (q (q (w 0xc0c21283e507c2 0x125c21785110aaa 0xd841be84a10932 0xec1a0809d05b2) (w 0x11c22984dc808f 0x132c084801909a2 0x136409784cf0272 0x16e0f380c1027a)) (q (w 0x774265804709b9 0x35c268801f007e 0x3cc08880a50bca 0x1e00c800703ce) (w 0x18a01fc1e70c15 0x11e0bc84cb0982 0x144412d833f0849 0xec2eb85430932))) (q (q (w 0x24402382d90236 0x136c06b8629073e 0xfc012815d003e 0x133c00c81e706c2) (w 0x7bc18e84d9000e 0x134405e802b00b6 0x894207819a8033 0x133c0f3801909ba)) (q (w 0x7bc18e84d9000e 0x149405e802b00b6 0x1e05e81e70056 0x34314817901e1) (w 0x140f385fb01ae 0x3e426e40038006 0x1302002c18b096a 0x1372006c25505f6)))) (q (q (q (w 0x5e4002800d096a 0xc26781110c52 0x79c007831d09b2 0x1372001c007017a) (w 0x4bc26784b50c4a 0x2f4001813d09b2 0x17a2001c00b09ae 0x161498297069a)) (q (w 0x1e20781b50479 0x1fa005c35b09ad 0x102a006c07505a2 0x8642c74019881a) (w 0x26c092401f8842 0xae18e85aa804b 0xfe12482d504fd 0x9e15b8201004d))) (q (q (w 0x8e2023c59d09d9 0x135a02dc07b00fa 0xa62031c4d5061a 0x94c2d3406b86d2) (w 0x80405940758532 0x5cc268407b85ea 0x2dc05d800880fb 0x206109850680ff)) (q (w 0x180a020c04109a1 0x1342041c34b05ce 0x8842b7408b82de 0x103c31683c5005a) (w 0x6f40c9409d8742 0x133c09084cc814b 0x2de13d81808167 0x134205dc2250595)))))) (q (q (q (q (q (w 0x103414340c1875e 0x1e11380068187 0x12b206fc40d0629 0x26c2b540e1863e) (w 0x3c60dc84d081db 0x1342079c1c109a1 0xeac26840f98386 0x4861d184d08223)) (q (w 0x1342092c1e509a1 0x6c42684139838a 0x14e02984d082df 0x134202bc05709a1) (w 0x124268404d809a 0x11602284d08093 0x13420b9c1e909a1 0x554268416b82d6))) (q (q (w 0x5660ac84d082ab 0x13420a4c14909a1 0x144268414b8296 0x5a60b484d080a3) (w 0x13420abc15709a1 0x5c4268416d82da 0x57e0b0815e82e3 0x90a0b0c0f902e1)) (q (w 0x4940b04179824a 0x61e1f281ca82c3 0x5f20c9c1730c15 0x9ca0b7c0f102de) (w 0xa4c18284d50a56 0xcfc122419b852e 0x17ec13585b28357 0x15c18f80bd01ba)))) (q (q (q (w 0x30414640dd82e6 0x5ac0f141af80ae 0xdb4035416b82e6 0x104c08883de80d7) (w 0x6c617383b501f2 0x76046801d0111 0x5740be80eb0011 0x7bc30a40eb82b6)) (q (w 0x79c09785a3001e 0x8940bc400f817a 0x5760f3855682b7 0x5e612783a90a71) (w 0x5c60ac812102e1 0x78a0d9c1fb0391 0x119c01841b982ae 0xb12018c0af04ca))) (q (q (w 0xa40af40af857a 0x3e40de822b0c52 0xa6112823d000e 0x55c0b0415f824a) (w 0x77a022c0450182 0x844003415582aa 0xedc07883de800f 0xe8423b41578222)) (q (w 0x6ee09b85f682c3 0xa620e0c1370919 0x4f42c185850106 0xe4415882988107) (w 0x70e18d82dd065e 0x220e2c3a90785 0xa2a020c041009a 0x55410541c986aa))))) (q (q (q (q (w 0x18320aac22502be 0x161c323415f876e 0xc84098805702e6 0xd2402382988397) (w 0x10341c4831b0696 0x3cc099404786de 0x4f4155833881e7 0x4ce06080570642)) (q (w 0x8a4020816f02e1 0x5cc0f181df016a 0xc4414c416f82b2 0xaa41e2840f06e6) (w 0x3e420783c50242 0x77e1fe845083bb 0xa420f2c225074d 0x7a619b833d0892))) (q (q (w 0x77e10b81df0429 0xfda0f7c2a302e9 0xcfc27885d50766 0x77e0a981de83f3) (w 0x2920fdc09101f5 0x1022101c3b700ce 0x7ba106c36f081a 0xcfc0d585d507d6)) (q (w 0x1f20f7c20109e2 0x83e02880c10296 0x7920adc40f02b5 0x5640c941e5838e) (w 0x29400a83928327 0x148a00ac3b70292 0x143a052c57d079a 0x5261ae82cf077a)))) (q (q (q (w 0x1062108c20104c5 0x117c22781d5030a 0x45420a85c306ce 0x8041fc84cd0136) (w 0x83208ac3450676 0x6b4100822f0426 0x132c012843908c2 0x11c26a836f055e)) (q (w 0x91c088862a830b 0x80411a861f0286 0x94219818501be 0xabc26a84cb0072) (w 0xdbc266809b008e 0xcd408a84dd05be 0x3ea012c33f09b2 0x224068807702ee))) (q (q (w 0x11e03485c5003a 0x68c0df81fb0421 0x11c06d40d1845a 0x8b403480d1003a) (w 0x132c08c83b8808f 0xf9c10c807f008e 0x1ac26e806d05ce 0x8041a7836d06de)) (q (w 0xae015831d0262 0xcd419f84d9004a 0x11e1a384ce804b 0x81c1ed4025804a) (w 0x34619f84d880ff 0x18f201ac24b0069 0x34402380db824a 0x74208ac02509a6))))))))) (q (q (q (q (q (q (q (w 0xc6c1768391068e 0x6620bbc413066a 0x3320c2c57d043a 0x148c0a881a70146) (w 0xd4142825b08ea 0x113c237807f0366 0x44c20e8433086e 0x100c14e82cd0996)) (q (w 0x133404d803d066a 0x104c02383450676 0x5dc26a8115073e 0xd6068802509a6) (w 0x1fc0d9857d0b3d 0x10cc218844f09fa 0xd1419d809b083a 0x1a40d083d28147))) (q (q (w 0x44c26584a3038e 0x137417383b50146 0xd3c1b6836f00d6 0x11c09b84db006a) (w 0x134c0bb84cd022a 0x53201ac0d1004a 0xc041408009048e 0xedc0ec831904ae)) (q (w 0x11bc2cd817d0382 0x2a42c6843701de 0x132c089841d0c7a 0x100c14e8299059a) (w 0xe8404d803d0376 0x1354266841308fe 0x7c403a80ea8147 0x10dc22281630286)))) (q (q (q (w 0x132c0a78113083a 0x166c0e3819d0446 0xc3c10581a3037a 0xed41c883c907be) (w 0xda403582e702c2 0xd423f83a10146 0xf402381370136 0x104c0bb84d5022a)) (q (w 0x9419a84d3099a 0x104c041403581a2 0x3c2674047863a 0xd4068831d068e) (w 0x21a012c02509a6 0xdc401182eb00ca 0x7842b180490896 0x56c11280070282))) (q (q (w 0x3e425a84dd081e 0x1e26784d9024a 0x204011c12503c1 0x128421d80c7014e) (w 0xd608b83610706 0x49420781dd02a9 0xe416c80348093 0x135402484dd0996)) (q (w 0x49404080f2806b 0x19602484dd06c2 0x158c25b82130045 0x49407c8035041e) (w 0x165c0f9836100ca 0x9408b804909ba 0x136426680070136 0x1c30c84d2800f))))) (q (q (q (q (w 0xe12003c4d9099a 0x1184250837f004e 0x10cc21c843b09e2 0x9e0fb844c8047) (w 0x15140a2841907dd 0xe141f283e1059e 0x13c425082ff0656 0x10ec124844f0a22)) (q (w 0x107422a849f0866 0x45c26a803d0136 0x133426c8007004a 0xf9404c8196806b) (w 0x13c417f830307de 0x12604d844f0a22 0x81c25283e70932 0x157c024406587fe))) (q (q (w 0x132a024c09b0a22 0x103c04d81270176 0x1d4024843280eb 0x81c0f9806509ba) (w 0x134c01a827907fe 0x133426c8007004a 0x133430c8271099e 0xdc4275400789b2)) (q (w 0xd61d482e507be 0x12626580390c1d 0xc6c28083310531 0x22414a84a280cb) (w 0x63c0c88075803a 0x4fc08282430446 0xfd2040c41305e6 0x13c40e9830308b2)))) (q (q (q (w 0x10cc1f2844f0a22 0x1f2041c0c70ada 0xedc0c683930026 0x20c0538629002a) (w 0x49407c81b10222 0x82404a802507ce 0x204265811f0072 0x36c26780f9024a)) (q (w 0x4e266800709a6 0x4c00ac10709b9 0x172a009c4d3000e 0x24028807d0aea) (w 0x7ac31440518182 0x1140288487017e 0x4c18d80c1024a 0x1c269841301f2))) (q (q (w 0x8741b380e48027 0x17c03081750832 0x1fc0d983f501d2 0x13c422180f501ee) (w 0x10cc218843d089e 0xf9c1048095018a 0x10cc085841c80a3 0x26c01282090846)) (q (w 0x11ea02fc013099a 0x18fc1ce8403059a 0xedc12b80af0726 0x9040ec82230632) (w 0x18631e81370826 0x136c03881530309 0xad423f84950a46 0x166c0da80ef0532)))))) (q (q (q (q (q (w 0x104c0dd80610346 0x1c40c2406185ee 0x125429181a30952 0xe84006824109b6) (w 0x1bc1c9805d0446 0x18fc17383b50566 0x50c030836d00d6 0xf9417c82f70a8a)) (q (w 0x1fc0d982ff03e6 0x1444211842d08de 0x91c1258249089e 0x127c2198437086a) (w 0x9403c81130092 0x135404d803d0826 0x133c09b8013099a 0x3600384d300be))) (q (q (w 0x151411181430405 0xbfc0f983e50596 0x26c22785110846 0x1fc1df845a8093) (w 0x136c24284290802 0x9415a847f084a 0x1a403a405d87ce 0x71c1798137076a)) (q (w 0x88c1dd810c80c3 0x1740f982cb0802 0x184035829d0c7e 0x1074055810101fe) (w 0x12421984c308d6 0x3426582f3038e 0x134c209802507ce 0x133426a809b000e)))) (q (q (q (w 0x5402f84cf0026 0x142006c4d3000e 0x19426580a7006e 0xf5c0e183b5027e) (w 0xbb4209802507f2 0x4c13482670216 0xea400384cd09a6 0x6f401a4013801a)) (q (w 0x104c00984dd01be 0x134c003800d05da 0x4dc1714013899e 0x134c209800d0026) (w 0x942414007800e 0x66a003c007099a 0xc003400d86ea 0x1a009c4d309aa))) (q (q (w 0x9c426740158326 0x126207815c806b 0x12641df81ed0a45 0x7f40fa814907c2) (w 0x12ac1a9837f074a 0x4741b085470432 0x136c26e84d5004a 0xd7c15d40518026)) (q (w 0x106403983c104b6 0xfa4288831303de 0x13cc24c849707c2 0x47416c812b0a9a) (w 0xb0414c405d8402 0x8403385c50506 0x1742658053025a 0x5cc23c817f01e2))))) (q (q (q (q (w 0x136c01a8025017a 0x1c028801309aa 0x7340a281f88043 0x14422f802680a3) (w 0x9e100811d094e 0xfc2a080b70729 0x98401984f108da 0x7a400084990936)) (q (w 0x39c049809f004e 0x841cf811d0402 0x4c26a84db004a 0x3c269400189b2) (w 0x1c18f8035001f 0xd406e80068043 0x8601080008067 0x12741f682d70149))) (q (q (w 0x117423083bd09fa 0x4740d682370902 0xc5a01fc21906c2 0x7d401f84cb01c2) (w 0x137405e854703fa 0xc7c26c8035004a 0x136c0008033000e 0xb4c20c403f8042)) (q (w 0xe040e48245028a 0x38c27881cd093a 0x23c22f8461069e 0x242fd84730c02) (w 0x15402780430996 0xd4012829b02f2 0x4741008007063e 0x3412682988013)))) (q (q (q (w 0xcc01f8009017a 0x413c831f0042 0x11c000c00709b2 0xcb2004c007006a) (w 0xdb413785fb017a 0x24269802b0c7e 0xd40008131063a 0xc740074009800e)) (q (w 0x3600380350002 0xac31f80bd0a01 0x1c0008009001a 0x2600a8001806a) (w 0x9c12c849903d1 0x941d0811d09aa 0x4c00484d90002 0xac258863e8013))) (q (q (w 0x1c004804709a6 0x2004c001006a 0x60038009079e 0x132c01c811f018d) (w 0x261b284d6800f 0x1872005c0010015 0x32c192843107ca 0x135c0568201045a)) (q (w 0x27426e400d8002 0x71c11984ca801f 0x12141d8843b0aee 0xbd42098097078e) (w 0x4e266800109ae 0xea417282a10531 0x70200ac4130382 0x107a010c41305c2))))))) (q (q (q (q (q (q (w 0x135c1ad84cd022e 0xd3c22540258002 0x13bc1ec806309ba 0x133c04a80070862) (w 0x136c09280db0102 0x133400084d7015a 0x135401284d90826 0x162003c4d301f2)) (q (w 0x2040b680110312 0x484092815902e2 0x9426c80f9000e 0xf4426a400789a6) (w 0x135c056800709b6 0x3a008c4cd0002 0x42c10480c906ca 0x426b80ad012a))) (q (q (w 0x3e00884cd09a6 0xe6c2c681d70381 0x95c31e84130742 0x9426c80ad0856) (w 0x1354003803d09a6 0x3c2678011099a 0x426b84dd06ca 0xf7c1db8222800f)) (q (w 0x8620983a10042 0x1c08984cb05e6 0x1334269802509b2 0x1e00784cf0022) (w 0x1c1e28225080d 0x136426980110826 0xd9420f4007804a 0x88426584dd0226)))) (q (q (q (w 0x135c0088007038e 0x1e26984cd0002 0x135c1f382f5036d 0x3042db83b10002) (w 0x133c07c8413000e 0x9426c84d301b6 0x164c1c38288801f 0x9dc14c8191055a)) (q (w 0x10442e3815b0052 0x1142db800f09ba 0x406080f9024a 0x1c17684d30826) (w 0x1362007c02509b2 0x1c26980250026 0x6cc1fd4011801e 0x123c21484c700fe))) (q (q (w 0xc241a2833b0922 0x2b41f38365097a 0x1382009c09b05ea 0x6f426585930226) (w 0x8942088015038e 0x44267801309ba 0x426b84db001e 0x134c01284d9099a)) (q (w 0x824064400f800e 0x4605680950216 0x44c26581c70041 0xd9400884cf083e) (w 0xbb400782c709ba 0x133400084d7000e 0x1e269802509b2 0x1334003861909b1))))) (q (q (q (q (w 0xd0c01180ce801f 0xe3a009c129012a 0x144404b4015864e 0x16fc26d40218866) (w 0x3c20684d5001a 0x133400f84dd069e 0x135c003820105be 0x36266809b0002)) (q (w 0x1334000832909ad 0x136a00fc0070402 0x10ac12b825d0c5a 0x7c26e82df015a) (w 0x426a800709ae 0x133a011c00d099a 0x3400084d70022 0x191400a400d899a))) (q (q (w 0x103400681350b8a 0xbcc09c801f09ba 0x8c0178039007a 0x133400084d5001e) (w 0x260008008801b 0x48c02d829f05b5 0x110424e845f0a6a 0xd0c00984570846)) (q (w 0x2540ff835106ae 0x135c01080ce801f 0x4626680950002 0x10341f882ed02ad) (w 0x132c0df81c48027 0xfc40088013006e 0x136420684cd001a 0x2cc00484dd001e)))) (q (q (q (w 0x1c00084d7099e 0xd3c0068279099a 0x136c0188186801f 0x95c00981470c5a) (w 0x73c05683e50616 0x10c4227851109de 0x135c06782350866 0x8041a78279099a)) (q (w 0x13740038001001a 0x4601284d90012 0x3b409a83350b79 0x4c01b80ad0996) (w 0xbd4266809b0022 0x2426e802509b2 0x135c006834f001e 0x13a41c6400f8002))) (q (q (w 0x103417680070212 0x2426e802509b2 0x3c266800d069e 0x135c16f83628013) (w 0x80400484cd0002 0x1e266809b000e 0x26003800309a9 0xf9c19f84c509c9)) (q (w 0x426b835b09ba 0x3e0f38006801b 0x155a008c003000d 0x16d41a184cf025e) (w 0x103c0f284cb0236 0x426b800f001a 0x2e269800b000e 0x134a006c15903c5)))))) (q (q (q (q (q (w 0x3fc00d40098012 0xfcc25984fd09c6 0x13741ac83e7067e 0x1894005800109ae) (w 0x134c003800b014e 0x19c111823a8017 0xbc40e3808d038e 0x6c08d84cb00aa)) (q (w 0x426b84dd03ce 0x133c097800903e6 0x1c269800b0412 0x824267812f0092) (w 0x2600384d30016 0x22005c1730019 0x6a40f7400d84a2 0x156428b8499032a))) (q (q (w 0xd6c100833f0ace 0x12e415181aa801f 0x2c404f80a109e2 0xa3c0c085150932) (w 0x4741ad853b0bc2 0x34003816f09b6 0x135c100833f05ea 0x3a006c0090002)) (q (w 0x135c004800d023a 0xae426940098002 0x136c12e82f50022 0x6e42fd400d8016) (w 0x40c267813101ae 0x2426c800b09b6 0x44269800702e6 0x3e00084d709aa)))) (q (q (q (w 0x1f432280f107e1 0x133c088814b00da 0x10340b784db0206 0x29c23484ff09ba) (w 0x5cc00484d9001e 0xbd400884d3000e 0x3e00084d709aa 0x3c02080b50019)) (q (w 0x135400084d7000e 0x5a4152815e801b 0x11e40b581e301e2 0x2d400684dd081a) (w 0x13640078041009a 0x3600381730012 0x1372007c4130265 0x133c00084d7040a))) (q (q (w 0x1c00784d30396 0x46006800909b2 0x11e40dc80f104bd 0x40058011081a) (w 0xbb40d780c102e6 0x1364003800d0642 0x6413b400b8012 0x8140ac81db09ba)) (q (w 0x11a405c80170116 0x133c00784d30016 0x3040e585cb035e 0x3419082ed00ae) (w 0x1c00084d702e6 0x134a005c00909b2 0x1354003800300f6 0xe00084d709ba))))) (q (q (q (q (w 0x19c2b9801d00ed 0x3f407d817b0316 0x79c0e38080801b 0x3c25784d2801f) (w 0x9741cf810e801f 0xa6419984db0812 0x10341c685f7059a 0x51c0ef40118186)) (q (w 0x8bc0b38165028a 0x124423184470852 0xb426d839f09be 0x464008834f05ea) (w 0x2c26b803b035a 0x134c000820109aa 0x4c400180c30732 0x1c00484d9006a))) (q (q (w 0x6fc0cf822a8023 0x354069801d010a 0xa64034800d0bf6 0x132c179836b0916) (w 0x4c41cc80c30022 0xd4001840d000e 0x1012006c00909b2 0x10341a586450796)) (q (w 0xd4006863f0006 0x134a001c00909b2 0x3626b821f08e2 0xf8c209800506ed) (w 0x3423884d3027a 0x1c00183210016 0x135c26e800909b2 0x134a002c4cb0002)))) (q (q (q (w 0x132c00284710732 0x2426c800b000e 0x1600084d709ba 0x135c2678209001d) (w 0x1c00484d9000a 0x17ea006c4dd0002 0x11a406c8091060e 0x60c0d181a50096)) (q (w 0x118c21484f10462 0x108410c84c90986 0x341cc84d30402 0xbbc02a813b07ce) (w 0x426b84dd000a 0x1c00183210016 0x105a000c00909b2 0xd4098862f0c82))) (w 0x13640018001081a 0x70012 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2298062 : (runProg 5 (evenMask 217) (s2298062,get4 s2298062 0) p2298062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  intro h15 h28 h44 h58 h59 h64 h91 h114 h120 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u26 := (R (R (R Z4047 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u42 := (R (R (R Z4121 u60 60) u106 106) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2298062 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u62 (R u26 Z1513 26) 62),(R Z3237 u59 59),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z378,(R Z1840 u44 44),Z3710,Z378⟩,⟨(R u15 Z731 15),(R (R (R u42 Z2141 42) u44 44) u58 58),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u21 Z1078 21),(R Z2459 u64 64),(R u21 Z1078 21),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1583,Z3328,(R u65 Z118 65)⟩,⟨Z486,(R u37 Z1910 37),Z3764,Z486⟩,⟨Z789,Z2267,Z789,Z789⟩,⟨(R u85 Z1171 85),(R u120 (R u114 Z2674 114) 120),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z175,Z1656,Z3456,Z175⟩,⟨(R u91 Z558 91),(R u101 Z1988 101),Z3881,(R u91 Z558 91)⟩,⟨(R Z825 u79 79),(R u42 Z2342 42),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨Z1225,Z2825,Z1225,Z1225⟩⟩,⟨⟨Z262,Z1775,Z3618,Z262⟩,⟨Z617,(R u120 Z2045 120),Z617,Z617⟩,⟨Z989,(R u15 Z2392 15),Z989,Z989⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u57 Z2924 57),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u62 (R u26 Z1519 26) 62),(R (R Z3260 u123 123) u125 125),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z403,Z1865,Z3718,Z403⟩,⟨Z777,(R (R Z2193 u44 44) u59 59),Z777,Z777⟩,⟨(R u85 Z1103 85),Z2482,(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1592 91),Z3339,(R u65 Z128 65)⟩,⟨(R u15 Z513 15),(R u101 Z1934 101),Z3825,(R u15 Z513 15)⟩,⟨Z796,(R u37 Z2278 37),Z796,Z796⟩,⟨Z1193,(R u120 (R u114 Z2685 114) 120),Z1193,Z1193⟩⟩,⟨⟨Z179,(R u42 Z1723 42),Z3517,Z179⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1999 101),Z3886,(R (R Z588 u28 28) u44 44)⟩,⟨(R u114 Z922 114),Z2359,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u120 Z2839 120),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨Z288,Z1799,Z3639,Z288⟩,⟨(R u15 Z622 15),Z2052,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1018,Z2409,Z1018,Z1018⟩,⟨(R u91 Z1428 91),(R u62 (R u57 Z3111 57) 62),(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1551 u90 90) u126 126),Z3300,(R u65 Z64 65)⟩,⟨Z459,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3724,Z459⟩,⟨(R u15 Z781 15),(R (R Z2217 u105 105) u123 123),(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R u85 Z1111 85),Z2487,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z149,(R (R Z1628 u28 28) u64 64),Z3432,Z149⟩,⟨(R u15 Z525 15),(R u101 Z1939 101),Z3866,(R u15 Z525 15)⟩,⟨Z816,(R u101 Z2311 101),Z816,Z816⟩,⟨(R u120 Z1215 120),Z2753,(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨Z183,(R u114 Z1754 114),Z3539,Z183⟩,⟨Z605,Z2018,(R (R Z4031 u60 60) u124 124),Z605⟩,⟨Z943,Z2383,Z943,Z943⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z2849,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩⟩,⟨⟨(R u15 Z305 15),Z1811,Z3660,(R u15 Z305 15)⟩,⟨(R (R Z670 u69 69) u79 79),(R u120 Z2056 120),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,⟨Z1040,Z2416,Z1040,Z1040⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨Z88,(R u15 Z1563 15),Z3318,Z88⟩,⟨(R u26 Z473 26),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3759,(R u26 Z473 26)⟩,⟨(R u15 Z785 15),(R (R Z2222 u105 105) u123 123),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨Z1154,(R (R Z2642 u113 113) u123 123),Z1154,Z1154⟩⟩,⟨⟨Z159,(R (R Z1632 u28 28) u64 64),Z3437,Z159⟩,⟨(R u91 Z546 91),(R u37 Z1961 37),Z3876,(R u91 Z546 91)⟩,⟨Z820,(R u62 Z2332 62),Z820,Z820⟩,⟨(R u120 Z1221 120),(R u120 Z2795 120),(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨Z189,Z1770,Z3570,Z189⟩,⟨Z613,Z2029,(R (R Z4138 u60 60) u124 124),Z613⟩,⟨(R u91 Z971 91),Z2388,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1373 91),(R u120 Z2907 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩⟩,⟨⟨Z353,Z1818,Z3680,Z353⟩,⟨Z718,(R u57 (R u42 Z2074 42) 57),Z718,Z718⟩,⟨(R u85 Z1062 85),Z2435,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u26 Z1506 26),Z3211,(R u26 Z1506 26),(R u26 Z1506 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 Z1515 62),Z3257,(R u65 Z19 65)⟩,⟨Z400,(R Z1842 u44 44),Z3713,Z400⟩,⟨(R u15 Z737 15),(R (R (R u42 Z2143 42) u44 44) u58 58),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u21 Z1080 21),(R (R Z2460 u44 44) u64 64),(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z125 65),(R u91 Z1584 91),Z3331,(R u65 Z125 65)⟩,⟨Z496,(R u37 Z1911 37),Z3789,Z496⟩,⟨Z790,(R (R Z2270 u106 106) u124 124),Z790,Z790⟩,⟨Z1182,(R u114 Z2677 114),Z1182,Z1182⟩⟩,⟨⟨Z176,Z1657,Z3460,Z176⟩,⟨Z565,(R u101 Z1995 101),Z3882,Z565⟩,⟨Z883,(R u62 Z2345 62),Z883,Z883⟩,⟨(R u120 Z1226 120),(R (R Z2829 u53 53) u56 56),(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨Z284,Z1782,Z3619,Z284⟩,⟨Z618,Z2048,Z618,Z618⟩,⟨(R Z1010 u28 28),(R u15 Z2400 15),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u57 Z2925 57),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1529,(R Z3261 u125 125),(R u1 Z45 1)⟩,⟨Z404,Z1868,Z3719,Z404⟩,⟨(R u15 Z778 15),(R (R Z2194 u44 44) u59 59),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u85 Z1104 85),Z2484,(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1597 91),Z3341,(R u65 Z129 65)⟩,⟨(R u15 Z517 15),(R u101 Z1936 101),Z3830,(R u15 Z517 15)⟩,⟨Z797,(R u37 Z2287 37),Z797,Z797⟩,⟨Z1194,(R u120 (R u114 Z2686 114) 120),Z1194,Z1194⟩⟩,⟨⟨Z180,(R u42 Z1727 42),Z3521,Z180⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z2000 101),(R (R Z3915 u60 60) u124 124),(R (R Z589 u28 28) u44 44)⟩,⟨(R u114 Z925 114),Z2370,(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u120 Z2840 120),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨Z289,Z1800,Z3653,Z289⟩,⟨Z650,(R u120 Z2053 120),Z650,Z650⟩,⟨Z1025,Z2411,Z1025,Z1025⟩,⟨Z1437,(R u62 (R u57 Z3112 57) 62),Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1553,(R u120 Z3310 120),(R u65 Z65 65)⟩,⟨(R u42 (R u26 Z469 26) 42),(R u101 Z1889 101),Z3735,(R u42 (R u26 Z469 26) 42)⟩,⟨(R u15 Z782 15),(R Z2218 u105 105),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨Z1128,(R u114 (R Z2590 u113 113) 114),Z1128,Z1128⟩⟩,⟨⟨Z151,(R (R Z1629 u28 28) u64 64),Z3433,Z151⟩,⟨(R u15 Z530 15),Z1957,Z3873,(R u15 Z530 15)⟩,⟨Z817,(R (R Z2325 u105 105) u125 125),Z817,Z817⟩,⟨Z1216,(R (R (R Z2776 u50 50) u53 53) u56 56),Z1216,Z1216⟩⟩,⟨⟨Z184,(R u114 Z1757 114),Z3564,Z184⟩,⟨Z606,Z2020,(R (R Z4076 u60 60) u124 124),Z606⟩,⟨Z946,Z2385,Z946,Z946⟩,⟨(R (R u26 Z1313 26) u58 58),(R Z2858 u117 117),(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩⟩,⟨⟨(R u15 Z308 15),(R Z1813 u97 97),Z3661,(R u15 Z308 15)⟩,⟨Z671,(R u120 Z2057 120),Z671,Z671⟩,⟨Z1041,Z2420,Z1041,Z1041⟩,⟨Z1500,(R (R u62 (R Z3181 u58 58) 62) u64 64),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u15 Z1569 15),Z3321,(R u1 Z103 1)⟩,⟨(R u42 (R u26 Z475 26) 42),Z1905,Z3760,(R u42 (R u26 Z475 26) 42)⟩,⟨(R u15 Z786 15),Z2254,(R u15 Z786 15),(R u15 Z786 15)⟩,⟨(R u85 Z1156 85),(R (R Z2644 u113 113) u123 123),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z160,Z1653,Z3439,Z160⟩,⟨Z547,Z1983,Z3878,Z547⟩,⟨Z821,(R u62 (R u42 Z2335 42) 62),Z821,Z821⟩,⟨Z1222,Z2806,Z1222,Z1222⟩⟩,⟨⟨Z190,Z1771,Z3589,Z190⟩,⟨Z614,(R Z2034 u56 56),(R (R Z4151 u60 60) u124 124),Z614⟩,⟨(R u91 Z980 91),(R u15 Z2389 15),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1384 91),(R u120 Z2909 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩⟩,⟨⟨Z371,Z1825,Z3689,Z371⟩,⟨Z719,(R u42 Z2135 42),Z719,Z719⟩,⟨(R u85 Z1066 85),(R (R Z2456 u44 44) u64 64),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u62 (R u26 Z1507 26) 62),(R (R Z3232 u59 59) u64 64),(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u62 Z1516 62),(R (R Z3258 u123 123) u125 125),(R u65 Z21 65)⟩,⟨Z401,(R Z1843 u44 44),Z3715,Z401⟩,⟨(R u15 Z747 15),Z2170,(R u15 Z747 15),(R u15 Z747 15)⟩,⟨(R u21 Z1083 21),(R (R Z2461 u44 44) u64 64),(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1586 91),Z3333,(R u65 Z126 65)⟩,⟨(R (R Z510 u90 90) u106 106),(R u101 Z1932 101),Z3810,(R (R Z510 u90 90) u106 106)⟩,⟨Z794,(R (R Z2272 u106 106) u124 124),Z794,Z794⟩,⟨Z1187,(R u120 Z2679 120),Z1187,Z1187⟩⟩,⟨⟨Z177,Z1658,Z3512,Z177⟩,⟨(R Z586 u28 28),(R u101 Z1996 101),Z3883,(R Z586 u28 28)⟩,⟨(R u26 Z894 26),(R u62 (R u42 Z2346 42) 62),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u120 Z1227 120),(R u120 Z2837 120),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨Z286,Z1785,Z3620,Z286⟩,⟨(R u15 Z619 15),(R u120 Z2049 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1014 u28 28),(R u15 Z2401 15),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u91 Z1425 91),(R u57 Z2928 57),(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1540,(R u120 Z3298 120),(R u65 Z62 65)⟩,⟨Z405,Z1869,Z3721,Z405⟩,⟨(R u15 Z779 15),(R (R Z2195 u44 44) u59 59),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R u85 Z1107 85),Z2485,(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1606,Z3395,(R u65 Z130 65)⟩,⟨(R u15 Z519 15),(R u101 Z1937 101),Z3854,(R u15 Z519 15)⟩,⟨Z814,Z2299,Z814,Z814⟩,⟨Z1199,(R u114 Z2689 114),Z1199,Z1199⟩⟩,⟨⟨Z181,(R (R Z1735 u33 33) u50 50),Z3524,Z181⟩,⟨(R (R Z590 u28 28) u44 44),Z2011,(R (R Z3937 u60 60) u124 124),(R (R Z590 u28 28) u44 44)⟩,⟨(R u114 Z928 114),(R (R Z2380 u106 106) u126 126),(R u114 Z928 114),(R u114 Z928 114)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u58 58),(R u120 Z2841 120),(R (R (R u26 Z1310 26) u28 28) u58 58),(R (R (R u26 Z1310 26) u28 28) u58 58)⟩⟩,⟨⟨Z291,Z1808,Z3654,Z291⟩,⟨Z651,(R u120 Z2054 120),Z651,Z651⟩,⟨Z1037,Z2413,Z1037,Z1037⟩,⟨Z1470,(R u57 Z3117 57),Z1470,Z1470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u15 Z1556 15),(R (R Z3313 u124 124) u126 126),(R u65 Z68 65)⟩,⟨(R u26 Z471 26),(R u101 Z1891 101),Z3756,(R u26 Z471 26)⟩,⟨(R u15 Z783 15),(R (R Z2219 u105 105) u123 123),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R u21 Z1131 21),(R Z2619 u59 59),(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨Z156,(R Z1630 u64 64),Z3434,Z156⟩,⟨(R u91 Z541 91),Z1958,Z3874,(R u91 Z541 91)⟩,⟨Z818,Z2329,Z818,Z818⟩,⟨(R u120 Z1217 120),(R u120 (R u114 Z2791 114) 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨Z185,(R (R Z1760 u97 97) u106 106),Z3566,Z185⟩,⟨Z607,Z2022,(R (R Z4111 u60 60) u124 124),Z607⟩,⟨(R u91 Z967 91),(R u15 Z2386 15),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u58 58),(R u120 Z2893 120),(R (R (R u26 Z1314 26) u28 28) u58 58),(R (R (R u26 Z1314 26) u28 28) u58 58)⟩⟩,⟨⟨(R u15 Z309 15),(R Z1814 u97 97),Z3665,(R u15 Z309 15)⟩,⟨Z694,(R u57 (R u42 Z2067 42) 57),Z694,Z694⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2425,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u26 Z1501 26),(R u62 (R Z3183 u58 58) 62),(R u26 Z1501 26),(R u26 Z1501 26)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u15 Z1573 15),Z3322,(R u65 Z115 65)⟩,⟨(R u42 (R u26 Z478 26) 42),(R u37 Z1908 37),Z3762,(R u42 (R u26 Z478 26) 42)⟩,⟨(R u15 Z787 15),Z2256,(R u15 Z787 15),(R u15 Z787 15)⟩,⟨(R u85 Z1157 85),Z2647,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z161,Z1654,Z3452,Z161⟩,⟨(R u91 Z548 91),(R u101 Z1985 101),Z3879,(R u91 Z548 91)⟩,⟨Z822,(R u42 Z2340 42),Z822,Z822⟩,⟨(R u120 Z1223 120),Z2823,(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨Z247,Z1773,Z3614,Z247⟩,⟨Z615,Z2042,(R (R Z4166 u60 60) u124 124),Z615⟩,⟨(R u91 Z982 91),Z2390,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R u120 Z2910 120),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩⟩,⟨⟨Z372,Z1830,Z3707,Z372⟩,⟨Z723,(R (R (R u42 Z2138 42) u44 44) u58 58),Z723,Z723⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2457 u44 44),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u26 Z1511 26),(R (R Z3234 u59 59) u64 64),(R u26 Z1511 26),(R u26 Z1511 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u62 (R u26 Z1518 26) 62),(R (R Z3259 u123 123) u125 125),(R u65 Z25 65)⟩,⟨Z402,(R Z1844 u44 44),Z3716,Z402⟩,⟨(R u15 Z749 15),(R (R Z2191 u44 44) u59 59),(R u15 Z749 15),(R u15 Z749 15)⟩,⟨(R u21 Z1085 21),Z2468,(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1588,Z3337,(R u65 Z127 65)⟩,⟨Z512,(R u101 Z1933 101),Z3816,Z512⟩,⟨Z795,(R (R Z2273 u106 106) u124 124),Z795,Z795⟩,⟨Z1188,(R u120 Z2680 120),Z1188,Z1188⟩⟩,⟨⟨Z178,Z1712,Z3515,Z178⟩,⟨(R Z587 u44 44),(R u101 Z1997 101),Z3885,(R Z587 u44 44)⟩,⟨(R u26 Z897 26),(R u62 (R u42 Z2348 42) 62),(R u26 Z897 26),(R u26 Z897 26)⟩,⟨(R u120 Z1228 120),(R u120 Z2838 120),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨Z287,Z1796,Z3632,Z287⟩,⟨(R u15 Z621 15),(R u120 Z2051 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1015 u28 28),(R u15 Z2402 15),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u91 Z1426 91),(R u62 (R u57 Z3106 57) 62),(R u91 Z1426 91),(R u91 Z1426 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1548 u90 90) u126 126),(R u120 Z3299 120),(R u65 Z63 65)⟩,⟨(R (R Z455 u89 89) u105 105),Z1870,Z3722,(R (R Z455 u89 89) u105 105)⟩,⟨(R u15 Z780 15),Z2201,(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R u85 Z1110 85),Z2486,(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨Z141,(R Z1627 u28 28),Z3399,Z141⟩,⟨Z521,(R u101 Z1938 101),Z3861,Z521⟩,⟨Z815,(R u101 Z2304 101),Z815,Z815⟩,⟨Z1213,(R u120 Z2692 120),Z1213,Z1213⟩⟩,⟨⟨Z182,(R u114 Z1750 114),Z3525,Z182⟩,⟨(R (R Z591 u28 28) u44 44),Z2016,(R (R Z3958 u60 60) u124 124),(R (R Z591 u28 28) u44 44)⟩,⟨Z936,Z2382,Z936,Z936⟩,⟨(R (R (R u26 Z1311 26) u28 28) u58 58),(R u120 Z2842 120),(R (R (R u26 Z1311 26) u28 28) u58 58),(R (R (R u26 Z1311 26) u28 28) u58 58)⟩⟩,⟨⟨Z293,Z1809,Z3656,Z293⟩,⟨Z654,Z2055,Z654,Z654⟩,⟨Z1039,Z2414,Z1039,Z1039⟩,⟨(R u85 Z1481 85),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u15 Z1561 15),Z3317,(R u65 Z71 65)⟩,⟨(R u42 Z472 42),(R u101 Z1895 101),Z3758,(R u42 Z472 42)⟩,⟨(R u15 Z784 15),(R (R Z2220 u105 105) u123 123),(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R u21 Z1144 21),(R (R Z2641 u113 113) u123 123),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨Z158,(R (R Z1631 u28 28) u64 64),Z3436,Z158⟩,⟨Z542,(R u37 Z1960 37),Z3875,Z542⟩,⟨Z819,(R u42 Z2330 42),Z819,Z819⟩,⟨Z1219,(R u120 (R u114 Z2792 114) 120),Z1219,Z1219⟩⟩,⟨⟨Z187,Z1765,Z3569,Z187⟩,⟨Z612,Z2026,(R (R Z4130 u60 60) u124 124),Z612⟩,⟨(R u91 Z970 91),Z2387,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1372 91),(R u120 Z2906 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z1817 u97 97),Z3668,(R (R Z352 u69 69) u79 79)⟩,⟨Z697,(R u57 (R u42 Z2070 42) 57),Z697,Z697⟩,⟨(R u85 Z1060 85),(R Z2434 u79 79),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u62 Z1504 62),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R u62 Z1504 62),(R u62 Z1504 62)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u91 Z1580 91),Z3325,(R u65 Z117 65)⟩,⟨(R u42 (R u26 Z479 26) 42),(R u37 Z1909 37),Z3763,(R u42 (R u26 Z479 26) 42)⟩,⟨Z788,Z2258,Z788,Z788⟩,⟨(R u85 Z1167 85),Z2657,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨Z172,Z1655,Z3454,Z172⟩,⟨(R u91 Z554 91),(R u101 Z1986 101),Z3880,(R u91 Z554 91)⟩,⟨Z823,(R u62 (R u42 Z2341 42) 62),Z823,Z823⟩,⟨(R u120 Z1224 120),Z2824,(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨Z258,Z1774,Z3615,Z258⟩,⟨Z616,(R u120 Z2043 120),Z616,Z616⟩,⟨(R Z985 u81 81),(R u15 Z2391 15),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u120 Z2911 120),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩⟩,⟨⟨Z375,(R Z1839 u44 44),Z3708,Z375⟩,⟨(R u15 Z730 15),(R (R (R u42 Z2140 42) u44 44) u58 58),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1076,(R (R Z2458 u44 44) u64 64),Z1076,Z1076⟩,⟨(R u26 Z1512 26),(R (R Z3236 u59 59) u64 64),(R u26 Z1512 26),(R u26 Z1512 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2298062 ok2298062)
