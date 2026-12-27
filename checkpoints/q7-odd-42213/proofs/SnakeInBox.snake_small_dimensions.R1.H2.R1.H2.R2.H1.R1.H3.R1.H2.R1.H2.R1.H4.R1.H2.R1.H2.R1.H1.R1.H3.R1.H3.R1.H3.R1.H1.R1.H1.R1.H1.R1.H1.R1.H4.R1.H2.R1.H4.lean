import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s1884242 : Store4 := (node (node (node (node (node (lf 57349) (lf 6375989263) (lf 16980549861) (lf 126454038577176)) (node (lf 1318945) (lf 136903762043093) (lf 9445881521099197104318) (lf 1318945)) (node (lf 1387141674136125460) (lf 15101321423) (lf 3326251) (lf 1387141674136125460)) (node (lf 1441187619047604256) (lf 13429788193594314162220) (lf 3440993) (lf 1441187619047604256))) (node (node (lf 13745036271623) (lf 14027448465) (lf 2039929) (lf 105565196386356)) (node (lf 15101075617) (lf 6241869907) (lf 141304224555201) (lf 15101075617)) (node (lf 12416622745) (lf 9445746397716005191888) (lf 3326269) (lf 12416622745)) (node (lf 1630279) (lf 69826438291535) (lf 3342701) (lf 1630279))) (node (node (lf 46730922074131) (lf 14430150867) (lf 8389615675) (lf 139650862661696)) (node (lf 4094042157) (lf 12839492374438441861196) (lf 3350935) (lf 4094042157)) (node (lf 4228341811) (lf 13134568226422340206660) (lf 3227975) (lf 4228341811)) (node (lf 114362498449544) (lf 13577312605488510992432) (lf 3506553) (lf 114362498449544))) (node (node (lf 18143619768341) (lf 8117540287063797563540) (lf 9445872513900345000124) (lf 131956697071716)) (node (lf 62126769446957) (lf 53332690034775) (lf 3522841) (lf 62126769446957)) (node (lf 138551351550132) (lf 16510673094) (lf 3359063) (lf 138551351550132)) (node (lf 6241755205) (lf 1007667) (lf 3506559) (lf 6241755205)))) (node (node (node (lf 4630585349) (lf 16040714439) (lf 16443547829) (lf 139648178307096)) (node (lf 53330676293649) (lf 14564384921) (lf 141304359002353) (lf 53330676293649)) (node (lf 134153036562613) (lf 17114587355) (lf 3162419) (lf 134153036562613)) (node (lf 9445602263833815416992) (lf 139104396091597) (lf 3539297) (lf 9445602263833815416992))) (node (node (lf 1253513) (lf 16174948557) (lf 25233924200) (lf 126455917625396)) (node (lf 1315079681447600132) (lf 104576584825608357357961242) (lf 141303419248833) (lf 1315079681447600132)) (node (lf 16711688377) (lf 9445746397715736690848) (lf 3350935) (lf 16711688377)) (node (lf 1468220762757849094) (lf 140203907735783) (lf 3375473) (lf 1468220762757849094))) (node (node (lf 46732801155093) (lf 1744981) (lf 16980599003) (lf 126458065109076)) (node (lf 7315365933) (lf 15101305051) (lf 3547567) (lf 7315365933)) (node (lf 68723839311931) (lf 16376496357) (lf 3195211) (lf 68723839311931)) (node (lf 647245) (lf 141303419363565) (lf 3375485) (lf 647245))) (node (node (lf 1261025489527668744) (lf 1761367) (lf 2089087) (lf 138553901154406)) (node (lf 12953460881) (lf 69825498701903) (lf 3227941) (lf 12953460881)) (node (lf 1432179870104240174) (lf 66527500755045) (lf 3490135) (lf 1432179870104240174)) (node (lf 14832738501) (lf 1666398938913718322) (lf 98965710602256) (lf 14832738501)))) (node (node (node (lf 4630814725) (lf 62128917192783) (lf 16712130775) (lf 1753174)) (node (lf 1843361) (lf 14564368537) (lf 141304358969569) (lf 1843361)) (node (lf 16577405079) (lf 17114587343) (lf 3326259) (lf 16577405079)) (node (lf 55531042021381) (lf 138554371768524) (lf 3424613) (lf 55531042021381))) (node (node (lf 82209907429028706310520840) (lf 16174948497) (lf 1153058410315284664) (lf 139650057355316)) (node (lf 12416589961) (lf 1810525) (lf 3162371) (lf 12416589961)) (node (lf 12953526453) (lf 1876069) (lf 3506497) (lf 12953526453)) (node (lf 15503909063) (lf 139654084813006) (lf 3359091) (lf 15503909063))) (node (node (lf 116560313385109) (lf 1531274456545771588) (lf 68727732019261) (lf 136353804124246)) (node (lf 7449485359) (lf 139103322218709) (lf 3522833) (lf 7449485359)) (node (lf 68723839311917) (lf 61029942616135) (lf 3342667) (lf 68723839311917)) (node (lf 1695949) (lf 141303419347121) (lf 3473789) (lf 1695949))) (node (node (lf 7969822190145161576584) (lf 1540282755446358086) (lf 69826438225983) (lf 139654889193596)) (node (lf 3959857203) (lf 12913288357932669026382) (lf 3211559) (lf 3959857203)) (node (lf 2089151) (lf 68727060930661) (lf 3277149) (lf 2089151)) (node (lf 15906480269) (lf 2056439) (lf 139647641436176) (lf 15906480269)))) (node (node (node (lf 2617434119) (lf 62128917192721) (lf 2089207) (lf 1966192)) (node (lf 15100813457) (lf 16711884953) (lf 141304224751841) (lf 15100813457)) (node (lf 16510288022) (lf 1585320401457348688) (lf 3473717) (lf 16510288022)) (node (lf 15369609413) (lf 62129856897071) (lf 3457383) (lf 15369609413))) (node (node (lf 3422724115) (lf 6107603027) (lf 1153058410180837560) (lf 125357211287616)) (node (lf 12349472904) (lf 53332555767885) (lf 3252619) (lf 12349472904)) (node (lf 16711688377) (lf 59930430971973) (lf 3227973) (lf 16711688377)) (node (lf 14564237449) (lf 62129856946257) (lf 3408249) (lf 14564237449))) (node (node (lf 1252013892092182534) (lf 1531274456545656852) (lf 1711436586065559612) (lf 136354475212896)) (node (lf 91277957943850287122137102) (lf 16980386013) (lf 3375385) (lf 91277957943850287122137102)) (node (lf 12953559221) (lf 13208364209916567371814) (lf 3424597) (lf 12953559221)) (node (lf 1679437) (lf 1153054011731607728) (lf 3383707) (lf 1679437))) (node (node (lf 12684894357) (lf 9076798002144061571270) (lf 1720444884026638398) (lf 12684894357)) (node (lf 33538661834789) (lf 123710025162959) (lf 3162411) (lf 33538661834789)) (node (lf 35738356162593) (lf 68726792429645) (lf 3318163) (lf 35738356162593)) (node (lf 7449747535) (lf 16980582645) (lf 116558433779736) (lf 7449747535))))) (node (node (node (node (lf 155653) (lf 14966989007) (lf 16980549845) (lf 131951596797976)) (node (lf 35736342700049) (lf 15101272279) (lf 9445881518900173848766) (lf 35736342700049)) (node (lf 1387137825643986964) (lf 17114603743) (lf 3522861) (lf 1387137825643986964)) (node (lf 1441187618913386528) (lf 13429788191944442740780) (lf 3473761) (lf 1441187618913386528))) (node (node (lf 1188959098322862084) (lf 132506252353743) (lf 25233924200) (lf 116560312827956)) (node (lf 55528894341157) (lf 8255152219) (lf 141303956250849) (lf 55528894341157)) (node (lf 16711622837) (lf 8302034753247350751392) (lf 3211583) (lf 16711622837)) (node (lf 56630687948871) (lf 69826438291503) (lf 3211631) (lf 56630687948871))) (node (node (lf 46732801122323) (lf 14698586323) (lf 8523833435) (lf 117661971955796)) (node (lf 7315267629) (lf 12839492372788973043788) (lf 3416479) (lf 7315267629)) (node (lf 8254906427) (lf 13134568226422340206628) (lf 3293511) (lf 8254906427)) (node (lf 118760544960648) (lf 13577312605488510795824) (lf 3539321) (lf 118760544960648))) (node (node (lf 1261025489527685140) (lf 9003002018649834406036) (lf 9445872513899808129212) (lf 138553766936676)) (node (lf 62126769446929) (lf 69825498701915) (lf 3293467) (lf 62126769446929)) (node (lf 1564735) (lf 135255904018630) (lf 3408215) (lf 1564735)) (node (lf 7315497029) (lf 811091) (lf 3539327) (lf 7315497029)))) (node (node (node (lf 4630618117) (lf 16040845519) (lf 16443416757) (lf 1474612)) (node (lf 1297089473536073744) (lf 15101272277) (lf 141304359002337) (lf 1297089473536073744)) (node (lf 1098981675520925844) (lf 140202699579599) (lf 3195187) (lf 1098981675520925844)) (node (lf 1613893) (lf 139104127590605) (lf 3228003) (lf 1613893))) (node (node (lf 13758505101) (lf 132506252353741) (lf 25233924200) (lf 131953475846196)) (node (lf 1315106069726666756) (lf 14967087323) (lf 9482770506747171700928) (lf 1315106069726666756)) (node (lf 1515673) (lf 9445746396616225063072) (lf 3375425) (lf 1515673)) (node (lf 1468229558850871302) (lf 132507192058063) (lf 3408241) (lf 1468229558850871302))) (node (node (lf 46732801122309) (lf 51132995625029) (lf 17114816731) (lf 131955623329876)) (node (lf 90673421238059478307602444) (lf 14832853205) (lf 3383707) (lf 90673421238059478307602444)) (node (lf 68723570860085) (lf 15839568068) (lf 3244363) (lf 68723570860085)) (node (lf 745549) (lf 141303419363505) (lf 3391869) (lf 745549))) (node (node (lf 6789122479188201341064) (lf 52232641470535) (lf 69827243663455) (lf 139653412798566)) (node (lf 16174817457) (lf 69825364451415) (lf 3309861) (lf 16174817457)) (node (lf 1581247) (lf 66528037642343) (lf 3539287) (lf 1581247)) (node (lf 15906480325) (lf 2023669) (lf 105562780467216) (lf 15906480325)))) (node (node (node (lf 1543577607) (lf 53331750412305) (lf 2040055) (lf 1835104)) (node (lf 10805780625) (lf 16711950553) (lf 141304358969537) (lf 10805780625)) (node (lf 12752191638) (lf 1843297) (lf 3375413) (lf 12752191638)) (node (lf 1459212463857246212) (lf 1957999) (lf 3457381) (lf 1459212463857246212))) (node (node (lf 7674638256168252850312) (lf 132506252353681) (lf 9445854497302812229816) (lf 116561118134336)) (node (lf 1507504) (lf 53332555817045) (lf 3187075) (lf 1507504)) (node (lf 12416622745) (lf 59930162520133) (lf 3522881) (lf 12416622745)) (node (lf 126458200178887) (lf 139654017630414) (lf 3391859) (lf 126458200178887))) (node (node (lf 1237015) (lf 1531274456545771540) (lf 68726792364093) (lf 125359358771296)) (node (lf 4228243495) (lf 15101305045) (lf 3227927) (lf 4228243495)) (node (lf 68723570810925) (lf 61029808365639) (lf 3211601) (lf 68723570810925)) (node (lf 1794253) (lf 1153054011731837136) (lf 3506557) (lf 1794253))) (node (node (lf 7969822190145161560200) (lf 1540282755446358038) (lf 1720444884832075870) (lf 7969822190145161560200)) (node (lf 3557187603) (lf 123710025195735) (lf 3227943) (lf 3557187603)) (node (lf 1581121) (lf 62129722662989) (lf 3293533) (lf 1581121)) (node (lf 1695823) (lf 2023635) (lf 1245208) (lf 1695823)))) (node (node (node (lf 4764917767) (lf 12396644407632502292496) (lf 16577781975) (lf 2031736)) (node (lf 15101075617) (lf 9150593986187843240088) (lf 141304224751809) (lf 15101075617)) (node (lf 16510337174) (lf 1585320401457348640) (lf 3506485) (lf 16510337174)) (node (lf 15369674949) (lf 69826572574799) (lf 3178861) (lf 15369674949))) (node (node (lf 3422740499) (lf 5704933395) (lf 2056315) (lf 126456722931776)) (node (lf 12349472904) (lf 68725987057749) (lf 3260675) (lf 12349472904)) (node (lf 16711622809) (lf 59930430971941) (lf 3293509) (lf 16711622809)) (node (lf 14564335753) (lf 62129856913457) (lf 3424633) (lf 14564335753))) (node (node (lf 1253527) (lf 119311307530437) (lf 14020088513050138345532) (lf 138553498501216)) (node (lf 1450033) (lf 139103053717709) (lf 3408153) (lf 1450033)) (node (lf 139101174472885) (lf 13208337187768711561254) (lf 3473749) (lf 139101174472885)) (node (lf 5436448837) (lf 1153054011597390000) (lf 3408255) (lf 5436448837))) (node (node (lf 990895282853200020) (lf 9076798002144061571222) (lf 14093884496544365527102) (lf 990895282853200020)) (node (lf 29140480991253) (lf 140202833862871) (lf 3195179) (lf 29140480991253)) (node (lf 35738221944865) (lf 68726792429613) (lf 3342687) (lf 35738221944865)) (node (lf 6375989319) (lf 16712114405) (lf 117657945423896) (lf 6375989319))))) (node (node (node (node (lf 141838207991812) (lf 16040730831) (lf 16980549813) (lf 136349643374616)) (node (lf 53328528744465) (lf 136904298930391) (lf 9408965512754617893054) (lf 53328528744465)) (node (lf 1387141674136010772) (lf 140202699612375) (lf 3522863) (lf 1387141674136010772)) (node (lf 7121298999747529801888) (lf 139104396091621) (lf 3490145) (lf 7121298999747529801888))) (node (node (lf 10268844169) (lf 123709085573265) (lf 25233924200) (lf 123157382692916)) (node (lf 55528357404677) (lf 6376087635) (lf 141303956250817) (lf 55528357404677)) (node (lf 1581241) (lf 9445746397716005191840) (lf 3277119) (lf 1581241)) (node (lf 47834057990151) (lf 69826438094895) (lf 3285391) (lf 47834057990151))) (node (node (lf 29138736029701) (lf 14698602707) (lf 8523833403) (lf 123159530176596)) (node (lf 4094009381) (lf 123709890978005) (lf 3449251) (lf 4094009381)) (node (lf 1548349) (lf 13134550210374361710628) (lf 3342663) (lf 1548349)) (node (lf 118761216065672) (lf 13577312605488242360368) (lf 3187075) (lf 118761216065672))) (node (node (lf 1261021641035644936) (lf 9002984002601856041108) (lf 9335178535360133824700) (lf 139653278580836)) (node (lf 11215908654132681342992) (lf 53332690001999) (lf 3326241) (lf 11215908654132681342992)) (node (lf 69823350956091) (lf 135255904018630) (lf 3424599) (lf 69823350956091)) (node (lf 7315628109) (lf 811059) (lf 83572547584016) (lf 7315628109)))) (node (node (node (lf 2483200005) (lf 8781650092566125265038) (lf 17114800375) (lf 1572928)) (node (lf 1319065) (lf 136904298930389) (lf 141304359002305) (lf 1319065)) (node (lf 134152768102548) (lf 14967038159) (lf 3227955) (lf 134152768102548)) (node (lf 55531042086981) (lf 131957302001868) (lf 3309923) (lf 55531042086981))) (node (node (lf 13691388045) (lf 16175079633) (lf 141303956283577) (lf 136351522422836)) (node (lf 161631296610310) (lf 14832853203) (lf 9482770504547611443392) (lf 161631296610310)) (node (lf 2039993) (lf 6913040483) (lf 3408193) (lf 2039993)) (node (lf 14430101703) (lf 140203907735759) (lf 3457393) (lf 14430101703))) (node (node (lf 12147957909) (lf 51132995624981) (lf 2072701) (lf 136353669906516)) (node (lf 3288719399) (lf 16980353243) (lf 3178761) (lf 3288719399)) (node (lf 35738221977645) (lf 16376438980) (lf 3260747) (lf 35738221977645)) (node (lf 745551) (lf 132507191877809) (lf 3416479) (lf 745551))) (node (node (lf 7969822190145161576596) (lf 47834326425623) (lf 69827243663423) (lf 139654083887216)) (node (lf 16174686353) (lf 69825364418639) (lf 3326245) (lf 16174686353)) (node (lf 17114341567) (lf 66528037642341) (lf 3391835) (lf 17114341567)) (node (lf 13758931085) (lf 2056437) (lf 126453501706256) (lf 13758931085)))) (node (node (node (lf 2617319431) (lf 62128917192781) (lf 17114783975) (lf 1867876)) (node (lf 15100813465) (lf 15101272217) (lf 141304358904033) (lf 15100813465)) (node (lf 16510337208) (lf 53332690051153) (lf 3391797) (lf 16510337208)) (node (lf 1459221259950268420) (lf 69826572574823) (lf 3359079) (lf 1459221259950268420))) (node (node (lf 1543675923) (lf 1728595) (lf 1121531563521802424) (lf 117660629778496)) (node (lf 1441928) (lf 68725987057755) (lf 3195139) (lf 1441928)) (node (lf 16711622837) (lf 59930162520101) (lf 3547567) (lf 16711622837)) (node (lf 14027382981) (lf 1974385) (lf 3252619) (lf 14027382981))) (node (node (lf 47830433718291) (lf 1531270608053633044) (lf 1711436586065690716) (lf 126458870415456)) (node (lf 7449468967) (lf 139103322218701) (lf 3277079) (lf 7449468967)) (node (lf 11658900736126696767532) (lf 61029808136231) (lf 3375445) (lf 11658900736126696767532)) (node (lf 1794255) (lf 1153054011731837104) (lf 3539325) (lf 1794255))) (node (node (lf 155035032051730) (lf 1540278906820018198) (lf 1720444884832075838) (lf 155035032051730)) (node (lf 1378133375302656018) (lf 140202833862875) (lf 3260711) (lf 1378133375302656018)) (node (lf 35738356260913) (lf 62129722662957) (lf 3342685) (lf 35738356260913)) (node (lf 5436465223) (lf 2056403) (lf 98966247473176) (lf 5436465223)))) (node (node (node (lf 4765048839) (lf 15101206735) (lf 2023655) (lf 2064508)) (node (lf 15100813465) (lf 1794139) (lf 141304224686305) (lf 15100813465)) (node (lf 12953526453) (lf 1585320401457250336) (lf 3522869) (lf 12953526453)) (node (lf 125908377247941) (lf 69826572574767) (lf 3244397) (lf 125908377247941))) (node (node (lf 1220629) (lf 6107619411) (lf 8523849851) (lf 131954281152576)) (node (lf 163831125229612) (lf 68725987057741) (lf 3293443) (lf 163831125229612)) (node (lf 4228358203) (lf 57731139018789) (lf 3342661) (lf 4228358203)) (node (lf 118761216065732) (lf 62129454063665) (lf 3449251) (lf 118761216065732))) (node (node (lf 1761431) (lf 134705007206597) (lf 1711436585126035516) (lf 139653010145376)) (node (lf 62126769446959) (lf 16980353237) (lf 3424537) (lf 62126769446959)) (node (lf 16980123837) (lf 13208364209366475784230) (lf 3490133) (lf 16980123837)) (node (lf 6241787981) (lf 1007715) (lf 3441023) (lf 6241787981))) (node (node (lf 990895282853150860) (lf 123709622509781) (lf 9445881521099734106334) (lf 990895282853150860)) (node (lf 33538661720085) (lf 15101321431) (lf 3244331) (lf 33538661720085)) (node (lf 1441187619047702576) (lf 13429788193594314358860) (lf 3375457) (lf 1441187619047702576)) (node (lf 7449731143) (lf 16712114389) (lf 123155503644696) (lf 7449731143))))) (node (node (node (node (lf 2483101701) (lf 14966972615) (lf 16443547861) (lf 138548666662936)) (node (lf 53330676293657) (lf 16711885015) (lf 141304359002361) (lf 53330676293657)) (node (lf 103366442524820) (lf 14967070935) (lf 3211569) (lf 103366442524820)) (node (lf 9445602264933595545776) (lf 132507057823949) (lf 3514795) (lf 9445602264933595545776))) (node (node (lf 1187977) (lf 15101206733) (lf 3080313) (lf 125356405981236)) (node (lf 55528894275589) (lf 8255168603) (lf 141303956119745) (lf 55528894275589)) (node (lf 12953526425) (lf 9445746397716005126304) (lf 3326271) (lf 12953526425)) (node (lf 56630687883271) (lf 13503521126143398363182) (lf 3342703) (lf 56630687883271))) (node (node (lf 46730922074117) (lf 119861130461395) (lf 17114833147) (lf 125358553464916)) (node (lf 7315234853) (lf 139103322218715) (lf 3514795) (lf 7315234853)) (node (lf 35738222026805) (lf 13134568226422339960868) (lf 3162443) (lf 35738222026805)) (node (lf 118761216049288) (lf 13577312604388730732592) (lf 3219847) (lf 118761216049288))) (node (node (lf 1261025489527685128) (lf 9003002018649834291348) (lf 9445872510601273245884) (lf 131956831289446)) (node (lf 11216124826914795126800) (lf 69825498701911) (lf 3178789) (lf 11216124826914795126800)) (node (lf 69823350956079) (lf 62129454243941) (lf 3473751) (lf 69823350956079)) (node (lf 15906513101) (lf 679987) (lf 1179664) (lf 15906513101)))) (node (node (node (lf 4630683653) (lf 1712209) (lf 16712130791) (lf 1736788)) (node (lf 1581217) (lf 16711885013) (lf 141304358969585) (lf 1581217)) (node (lf 134153036538004) (lf 17114587351) (lf 3309875) (lf 134153036538004)) (node (lf 46734412128261) (lf 138554573168844) (lf 3391845) (lf 46734412128261))) (node (node (lf 13892722831) (lf 15101206673) (lf 1153058410315284696) (lf 138550545711156)) (node (lf 161635054706694) (lf 9224371956933029675162) (lf 9482761497348356702400) (lf 161635054706694)) (node (lf 16711622809) (lf 194620404039779) (lf 3440961) (lf 16711622809)) (node (lf 15503843527) (lf 139654084813030) (lf 3482023) (lf 15503843527))) (node (node (lf 14295670933) (lf 51132995510293) (lf 68727732019293) (lf 139652204838996)) (node (lf 4228259887) (lf 123709890928845) (lf 3326217) (lf 4228259887)) (node (lf 68723839311925) (lf 1892455) (lf 3293515) (lf 68723839311925)) (node (lf 181425459019852) (lf 141303419347153) (lf 3441021) (lf 181425459019852))) (node (node (lf 7969822186296669536392) (lf 52232641372183) (lf 69827243532351) (lf 139654620758136)) (node (lf 131954281685136) (lf 12913153249393756520526) (lf 3162407) (lf 131954281685136)) (node (lf 17114341567) (lf 1941613) (lf 3178845) (lf 17114341567)) (node (lf 15906611405) (lf 2007251) (lf 131951059927056) (lf 15906611405)))) (node (node (node (lf 4764803079) (lf 53331750395921) (lf 17114783959) (lf 1884262)) (node (lf 12953329809) (lf 136904298930329) (lf 141304224751857) (lf 12953329809)) (node (lf 135252682408086) (lf 53332690051105) (lf 3424565) (lf 135252682408086)) (node (lf 14295867589) (lf 62129856897103) (lf 3408231) (lf 14295867589))) (node (node (lf 1812111379) (lf 5839167571) (lf 1153058410315055288) (lf 123158187999296)) (node (lf 1507464) (lf 68725718605909) (lf 3227907) (lf 1507464)) (node (lf 12953526425) (lf 55531981545509) (lf 3178821) (lf 12953526425)) (node (lf 14564253833) (lf 62129856946281) (lf 3375481) (lf 14564253833))) (node (node (lf 47830433718279) (lf 12544200348022960848916) (lf 1711436586065690684) (lf 131956428636256)) (node (lf 7449600047) (lf 15101305037) (lf 3326231) (lf 7449600047)) (node (lf 11658900734477227950124) (lf 13208364209916567371846) (lf 3391829) (lf 11658900734477227950124)) (node (lf 14631420108) (lf 1085498367919390896) (lf 3359103) (lf 14631420108))) (node (node (lf 1794203) (lf 1540282755446259734) (lf 1720444884831944766) (lf 1794203)) (node (lf 1482805) (lf 15101321435) (lf 3326247) (lf 1482805)) (node (lf 35738356260897) (lf 68727060930637) (lf 3211615) (lf 35738356260897)) (node (lf 6376005711) (lf 137455464251602) (lf 105563317338136) (lf 6376005711)))) (node (node (node (lf 1122313) (lf 16174948559) (lf 2023639) (lf 2080894)) (node (lf 15100813457) (lf 6376104027) (lf 141304224686273) (lf 15100813457)) (node (lf 1515701) (lf 1585320401323032608) (lf 3309885) (lf 1515701)) (node (lf 125358554316997) (lf 62129856700463) (lf 3309933) (lf 125358554316997))) (node (node (lf 29138736029715) (lf 5839151123) (lf 8389615707) (lf 138551351017536)) (node (lf 3288703013) (lf 68725718556749) (lf 3326211) (lf 3288703013)) (node (lf 4094124083) (lf 59930162274341) (lf 3211591) (lf 4094124083)) (node (lf 972891882010476680) (lf 13577312605488510992464) (lf 3473785) (lf 972891882010476680))) (node (node (lf 1253401) (lf 9003002018649834406084) (lf 9445872513900345131228) (lf 126459138850916)) (node (lf 35737416605713) (lf 1826911) (lf 3490073) (lf 35737416605713)) (node (lf 16980091061) (lf 16510730471) (lf 3539285) (lf 16980091061)) (node (lf 7315529805) (lf 1007699) (lf 3473791) (lf 7315529805))) (node (node (lf 14966546583) (lf 14564384981) (lf 9445881521099733975230) (lf 14966546583)) (node (lf 1387141674136125476) (lf 140202833862863) (lf 3309867) (lf 1387141674136125476)) (node (lf 1441187619047702560) (lf 13429734148748914294828) (lf 3408225) (lf 1441187619047702560)) (node (lf 7449862223) (lf 16712114357) (lf 125354526933016) (lf 7449862223))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ce0d182e504e1 0x9ca33ac43d08ed 0xf7c1284677846e 0xf7c23b467988aa) (w 0x19f62e6858e8cf7 0x19fe204840b033d 0x118e23383ed08c5 0x9e2233c0490201)) (q (w 0x1582340c4170616 0x17342e546838bb2 0x1154343c57f0d0b 0x1a261bc82bd0636) (w 0x12cc273c4e70155 0x11d2345c0050962 0xfd423e468d872a 0xf9c139447d87e6))) (q (q (w 0x99c1f782608d1f 0x117c1fa826284c3 0x111c22f42678806 0x1a4e11b82528d23) (w 0x42a34ac5d90bad 0x16aa088c3eb0222 0x169427a46978d0a 0xfe4243869089eb)) (q (w 0x1a6604a80708d23 0x188a34dc32d06ad 0x193234ec62d051e 0x17e234fc2990522) (w 0x1a7e34f8605051e 0x196614c82950cb1 0x196430282930bf9 0x175c2ec85b68c0b)))) (q (q (q (w 0x1182350c4270cb3 0x1552351c447091a 0x1a9e2b086a58bb2 0x16c626585b107d1) (w 0x10da354c5cd0a59 0x152221bc43907d6 0x101435144398b8e 0x17642be46ab82b6)) (q (w 0x1abe18e86ad8bae 0x10ba358c3f9085d 0x16f428b46b387fa 0x1ade1b583c48d6b) (w 0x155a35cc1710225 0x1af62bf86bb8b9a 0x1afe26285bb084d 0x106c1b046c18b02))) (q (q (w 0x161c2c241b18362 0x161635485148837 0x1562361c43d08e5 0xf7c23946c58b7a) (w 0x1b260cb825e8d8f 0x1b2e26185b9084d 0x8dc12a86cd8aae 0x1b462ec852a8d9f)) (q (w 0x604369c6bf0a5d 0x132c29581808dab 0x23403846d78bae 0x1b6e2ec85c88db3) (w 0x145236ec08d00d5 0x100c32646cb8d96 0x4dc31046df87f2 0x100c31141378266))))) (q (q (q (q (w 0x15e42a746e1880a 0x1b8e05e81cf09fe 0x1b96202815b08c1 0x140605e84c10a01) (w 0x1b9e28a85cd0b71 0x1ba60af840508c1 0x11e2269c5b509a5 0x130426b46eb872a)) (q (w 0x1bb62e6851489af 0xa2614482990ca1 0x156e2c985af0ab5 0x17fa328c34504aa) (w 0xd8a377c60306da 0x57c08546f1883a 0x1b4636885d68de7 0x157236bc6d708f1))) (q (q (w 0x121c21846f58b0e 0x4d421846f7881a 0x1bee2de85ba8df3 0x1bfe21286fd8a5e) (w 0x1aec2dc47018302 0x3ac24f81888e07 0x17662ec85948313 0x952382c2d50641)) (q (w 0x13fc05e470787ce 0x1c26206843289ff 0xeca385c3030651 0x7ac1e9470d8412) (w 0xaac0f481d68e1f 0xaae194832b040e 0x954194c7030845 0x1c4e33d82728e23)))) (q (q (q (w 0x1bca38ac41f0231 0x1ad42e746f3880a 0x1c5e2de85ce8d6b 0xd32354c6a90b95) (w 0xf9c08047198336 0x73c21c85a28e37 0x1c7e0b3871d874e 0x13f4390c5b5096d)) (q (w 0x1c842a54723800a 0x1162390c1cf000a 0x16d42a546878d0e 0x1c9e17382708e4b) (w 0xb3603b82cd055d 0x11da394c38b0691 0x130425f472b8d5a 0x9441f18340897f))) (q (q (w 0x130626185570b1e 0x15a22c7c6830b91 0x5dc33a45698b0e 0x17242ee831b08b2) (w 0x159426584c50afa 0x10f411b82710ac2 0xdc03a44cb8576 0x1d621e8454806f)) (q (w 0x5fa2b0c43d08b1 0xc6a2b2c1010b0a 0xa3c21745858d0e 0xe441e945dd87fa) (w 0x1aa635484568d0f 0x1be2270c4c909c1 0x1b142e746f987fe 0x62c22a82590e5b)))))) (q (q (q (q (q (w 0x1cbe1a4834d06de 0x157422c83df04a5 0x146c26284c70b9e 0x12dc00244c78a2e) (w 0x156412944b78972 0x173c1f384b9898a 0x131626384590202 0x145e08183e704a5)) (q (w 0x13122acc20f07a5 0x169a2aec049029e 0x78c22a45a78a02 0x1326264851c8e63) (w 0x432391c7230179 0x62c1a647338246 0xf8426381008e6b 0x15740a78049098f))) (q (q (w 0x13f627e80bc8abb 0x1cde22a872d04a5 0x1ce612983df08a9 0x73a39dc3dd0681) (w 0xf7c22c454b8a96 0x130c2ab85cb04a2 0x16b62d785ac8aaf 0x112c1848077055d)) (q (w 0xabe024810280ef 0x952184c1230211 0xf8423b473d8316 0x12cc25880048e7f) (w 0x12ce0b581848963 0x9da265c2e70995 0x16f426e474180a6 0x1c9a26ec0630a5e)))) (q (q (q (w 0x4a4218452f846e 0x5942d3474387f2 0x11cc23b80d7074e 0x1d1614784348b4f) (w 0x45a3a3c1710909 0x114034442d885a 0x4041f084588e93 0x130e26185150b96)) (q (w 0x10d228ac3e10201 0x10da2e5c13b0532 0x11523a5c2990276 0x90413d474d86e2) (w 0x1d3e097843484f7 0x10e60e784390aed 0x9d2039c02900e5 0xbf4191475180a6))) (q (q (w 0xd340f583488ea7 0x137626e81828eab 0x164408183e50685 0x173c29a85bd0a3a) (w 0xff43a2451d8baa 0xd5c1ee847a8e8b 0x1d5e1ca847288f7 0x10ce1fe828d0865)) (q (w 0x1a9e33b86a704a5 0x16523acc30308fd 0xdc41ac84570db6 0xa4c21a4595865a) (w 0x82610483b08db7 0x1d6e1d083a30dc5 0x165621e83950b29 0x89e16a82270655))))) (q (q (q (q (w 0xde412b872d08b5 0x16f42c842d5831a 0x156e2ad834088b7 0x16622c8c6a50bad) (w 0xdc422b45998b5e 0x164e2d785928b7b 0x9d22d7c4a3086d 0x1c5c2dd45d7846a)) (q (w 0x108c352c4590b77 0x1a0c2db4717887a 0x196632c84228e5b 0x1d76211872d04e5) (w 0xb64230475f846e 0x10640b681148ec3 0x196632c86748ec7 0x94a13dc27d04f5))) (q (q (w 0xf62381c4230e06 0x12fc0024765845a 0x1d9e2dd8422897f 0xd623b4c22d07b5) (w 0x16e4211476b865a 0x11e40b181128edb 0x1dc61ca83c08edf 0x14ca3b9c145020d)) (q (w 0xbc10645338a6a 0x71611681c4841b 0x1a9a3bac2d104c5 0xa4c21b46a7846e) (w 0x73c39285388eef 0x16c35c4725832a 0x12041f884828ef3 0xc261ff83088903)))) (q (q (q (w 0x1be2241c3ff0e65 0x4843bc477b8826 0x1dfe25187768efb 0x1c62394c4010e51) (w 0x104c2164719880e 0x16561b38594885b 0x1216ac2bf05a9 0x12d400244bd897a)) (q (w 0x1625d8004896b 0x2f225dc4f90179 0x140c06540bd89f6 0x36628280d88197) (w 0x3d227cc50d01e9 0x143c07a44fb8a16 0x141628480f48a07 0x73a07ac51101e9))) (q (q (w 0x15240e745098a8e 0x14362a681ce8a17 0x73a287c54f039d 0x15b415441cf8aa2) (w 0x14462c5832e8553 0xfa2197c58d065d 0x173415443e98b66 0xfa62e683e88553)) (q (w 0x134226fc58709bd 0x14d406544d18a6a 0x36629a80d88197 0x12ea277c5c509dd) (w 0x171428244bb8b8a 0x14262e285088a0b 0x2f225ac5c70969 0x171c27d40bd8b8e))))))) (q (q (q (q (q (q (w 0x142e2e3850a89f7 0x13ca274c5b509d1 0x16d429c44f38b6a 0x14e62da85408a6b) (w 0x144227cc5b509f1 0x169400245118b6a 0x14362d2850c800b 0x14ea271c57909c5)) (q (w 0x15e42a1453b8af2 0x150e2bc85728a83 0x143a25ec5790979 0x14a4293450f8af2) (w 0x13b629484ec8a4f 0x133a27bc52909ed 0x14a429044cf8a52 0x139629484e48a43))) (q (q (w 0x40a07ac52901e9 0x1bfc0c1452987ca 0x3cc07887228a8f 0x153620e83608a93) (w 0xe322a7c3950edd 0xb44133826103d6 0x1094373810084cf 0x109437e817e8aa3)) (q (w 0x15ce07187008adb 0x15e6315836d0c4d 0x161e332836d0cd9 0x162e1b4836d0ccd) (w 0xc822c6c38d08bd 0xd7a2d2c2ff0446 0x118a1d4c4190752 0x9fc13245b385ba)))) (q (q (q (w 0xd0c1ee845484cb 0x1c822dac67d0d0a 0x40211dc23b0472 0x171637686bb0e0e) (w 0x11fa262c4c70989 0x8540e744c7888e 0xdcc1df45c78422 0xc1c12282cc8b9b)) (q (w 0x167c1c142cd8892 0xacc12846e78a1e 0xacc171831a8dfb 0x1c0620b84c68dff) (w 0x94a3b7c11d0211 0x15f435d86950cf6 0x16c23c0c31b0afe 0x5bc38047838666))) (q (q (w 0x1a020b7c48d061e 0xb6c364430f835a 0xcb41ca835685b7 0x1c0624684c68d93) (w 0x1e16293844502d1 0x45a3c3c11d0309 0x5ac3c34789823a 0x1e2e10a831e8f0f)) (q (w 0xefa125c24b07d1 0xaec18f478d83fe 0x1e4622084588f1f 0x1e4e06780d108e9) (w 0x1e5606780d108f1 0x1e5e284859b0701 0x30c1c047998186 0x64c25f853c8f37))))) (q (q (q (q (w 0x5c4263479d801e 0x50427c84fc898f 0x1e7e060845c89f3 0xd6a3c8c1490f21) (w 0x3343b547a18036 0x164c2df47a381a2 0x164e19684290686 0x94c12c818d0475)) (q (w 0x7ec0ff83568f4b 0x1e8600c87a08f4f 0x64a3d4c4e10b85 0xcb41a047ab83b6) (w 0x10140ad81088f5b 0x10416147af823a 0x152c28684b70ae2 0x1e660f287988f63))) (q (q (w 0x1e6c3d9c5010b41 0x59422284768f37 0x1e76127879c8f6b 0x10aa3dbc1e50681) (w 0x101408747b98f52 0x1ef619687a08f77 0x11ca3dfc36f08bd 0x1f06174831d03f2)) (q (w 0x16c23e1c16502fd 0x115a19ac44f066a 0x30c3cf473b8e76 0x1f160b184768f3f) (w 0x13023e3c05d0235 0x11d2260c1db03be 0x16642df47c9888a 0x77c33c47cb8852)))) (q (q (q (w 0x54439147cd83b6 0x1f0e0a487c28f9f 0x61a3e8c1670301 0xdbc2ac418782d6) (w 0x1ed437145598726 0x1f5611c82508fa7 0x1a14128833908a9 0x10f42c247d78d76)) (q (w 0x1aa6354817e8fb3 0x1f6e17482e30a95 0xd8e1d581af06c5 0xc6a37ec2390df9) (w 0x85c18f47dd8576 0x1f7e0ac8106842f 0x6f23f0c1590211 0x1af412947e3833e))) (q (q (w 0x14e40d446bd8636 0x11ca3edc2e90fb6 0x1a1a356c31b0d5a 0x123c21747e5875a) (w 0x8141d847e7881a 0x1fa6360831e8763 0xc723f5c7a30301 0x740d447a78f4e)) (q (w 0x65429d859e8fdb 0x94c064800f06fe 0xde40c686788b3f 0x2d23f7c6850d76) (w 0x7d41ab47f1803e 0x60a0fcc7a703f2 0x31c05440df81be 0x64402382588f4f)))))) (q (q (q (q (q (w 0x1bee37d84228fe7 0x53c22b45818b02 0x1426a80588feb 0x1c2624887088fef) (w 0x1c0a0d9c2070365 0xb4413047f9846e 0x1ff61c2845e8ff7 0xd2a3b6c67d0ed9)) (q (w 0x1a0c33b47ff86de 0x200e10c83c69003 0x1f5a2c0c581063d 0x14dc0ca47d7887a) (w 0x111437148058962 0x11e423b81fd073a 0x201e341869504e2 0x10c2404c5b70845))) (q (q (w 0xb74351480b891e 0x1cac18d46a382ba 0x20361cd84728e57 0x1362407c2870869) (w 0x156c12a48019002 0xcb41b383428ab7 0x5443cf81829023 0x10f435084748f3f)) (q (w 0xa7c15282528d43 0x1cb63968426854b 0xc82409c5b7084d 0xc9a40ac22d0506) (w 0x1cb413a42338466 0xeb417f84808e5b 0x205e2e0842685ff 0x118240cc15d08c5)))) (q (q (q (w 0x2ca40dc15d07d6 0x1202098c0eb0262 0xd2a188c3ad0622 0x100c3ba481d8336) (w 0x24c012806a8eeb 0x24e207842e804b 0x2d212bc2b104ad 0xfec405481f81b6)) (q (w 0x208e05083269043 0x20961ff8135101d 0x104414284a3085d 0x20a61c28348904f) (w 0x10ba415c0910649 0x904132482d87e6 0x9fc20182da84cb 0xeb424042db8482))) (q (q (w 0x1ff620087fc8903 0x19c40bc4df102d 0x66e0cd8260905f 0xc8a418c6d30305) (w 0x100c35143018602 0x20ce04a83228d47 0x16c241ac0910645 0x16b41e14837887a)) (q (w 0x20e610f83d88787 0x71a41dc1630235 0x274036483d845a 0x27620f811a80db) (w 0xe4c22384190e8d 0xa40e3474785be 0x100c12f483f845a 0x1024086484185a2))))) (q (q (q (q (w 0x211601480709087 0x46a423c4f50159 0x212e20c884982e2 0x43a426c11f1085) (w 0x53c0bf484f82be 0x6f40f5819e90a3 0x74411187e490a7 0x68c2974223892a)) (q (w 0x215620e81148fcb 0x73a396c2370e59 0x1aca42bc1e5053e 0x35405646b3851a) (w 0x10da06ac35706b6 0x8841064859825a 0xaec21e86ac841b 0x10c02584be8443))) (q (q (w 0x155e15d85568d5b 0x40242dc05b0225 0x54c22c45498a92 0x3cc00887f690bb) (w 0x217e1278101020a 0x54c07f80c708b9 0x6aa430c6850dda 0x1ee4031486383ea)) (q (w 0x219e149870890cb 0x1ea621387a900d1 0x98a40bc81700c5 0x1b1c13948698516) (w 0x21ae14c84368d8f 0xac41b7814508c9 0x22418f83c70a8e 0x1c22436c0e30432)))) (q (q (q (w 0xa3421b4709850a 0x10f4173847290df 0x1a4e15d869290e3 0x1b72439c37f08ad) (w 0xeb441c48758052 0x104c09684349073 0x21e6149842e90ef 0x1ca0f8c1f10719)) (q (w 0xa40354073852a 0x1e2e15c878a80d7 0x62c0d0820f0379 0x104c096843090f7) (w 0x21f620985ca8863 0x3fa43fc2dd08c1 0x80c19546cb8d96 0x220622183e88407))) (q (q (w 0xcaa441c1dd0585 0x1c9a442c22d0516 0x221e3e081f507be 0x21da444c1a10385) (w 0xa06140888b87fa 0xf541ed82050765 0xe2411583da840b 0xf5621d847e8457)) (q (w 0x1daa1edc4950b49 0xda43de45a586d2 0x2236207835e8f7b 0x1b22447c40f101d) (w 0xda42c946c986ce 0x1fbe15f87ee8b27 0x1302410c40d1041 0xafc3e644c183ba)))))))) (q (q (q (q (q (q (q (w 0xacc15c81ce8f9b 0x13c0af87ba9123 0x118c0f8807c8f77 0x10a42e285b883e3) (w 0x225605381029127 0x118a119c4950465 0x8bc195489783d6 0x226e11683269133)) (q (w 0x18a263c419098d 0x10641fb48019002 0xa2c190489d888e 0x284195489f845a) (w 0x12a4116828b05a6 0x1540d187208657 0xbc2450c67704e2 0x9422bbc50b0aee))) (q (q (w 0x1a1435d82bf0e62 0x116400787ce8e63 0x1a1435d825304a2 0x1ae099806a8f9f) (w 0xd141a080c70701 0x80e10183248267 0x228e0b581250225 0x2102406c3df1019)) (q (w 0x4943b1484184fa 0xf1406186e6914b 0x1a9421346e7877e 0x37e04180de8d4b) (w 0xd0c0f183750dc5 0xbac23948a7868a 0x15140d548a98886 0xbac17686e29157)))) (q (q (q (w 0x119e0788466915b 0xc6a457c48b098d 0x1ac2458c31d03ba 0x10c2358c411092e) (w 0x4ac30348b3892e 0x22de2868570916b 0xecc1eb48839106 0x8c25884cc9173)) (q (w 0x1a2a45dc895099b 0x12415788bb000e 0x13f427980ac9177 0x22ce1fc88b289e7) (w 0x1e0245ec2ed08f1 0xacc35e478185ce 0x119430348bf85c2 0x225a460c2b10576))) (q (q (w 0x47c084489783d2 0xb94170854a9187 0x34606883a6918b 0x145a1d3c41d0231) (w 0x170c2dc84c90d76 0x231e20e835e8a2f 0x23262a585390355 0x962465c43d0d19)) (q (w 0x192466c34b0316 0x1c2467c5c309c2 0x4a421b48d180b6 0x22aa469c4a70526) (w 0x6843a048ab897e 0x21021b2c3650236 0x16c34c47418482 0x216a420c029052a))))) (q (q (q (q (w 0x14c41d485b8256 0x31406483429077 0x235615d855c818b 0x115246bc0870301) (w 0x1d6246cc43f056e 0xe64371475982e2 0x237621e845691b7 0x95446fc1911141)) (q (w 0x238e0b188ca91c3 0x16f41e081750d19 0x166434285a90bbe 0xe541b885970bb2) (w 0xdcc37145a9887a 0x11444a45df86ea 0x239e07880fe91cb 0xabc08180450325))) (q (q (w 0x23ae27580a891d3 0x352476c2b70fa9 0x23be19687bd04de 0x73a478c0490209) (w 0x12444948f385da 0x1d4e14187529127 0x23d621f829f08a9 0x23de02a8057097d)) (q (w 0xc7247cc43d0ead 0x62c36748fb8b8e 0x2146043885091fb 0x143628685710581) (w 0x83c2b8c28b0645 0x24060f0850c91ff 0xf1a481c22f064d 0x7741df490583ba)))) (q (q (q (w 0x16e4342837708aa 0x9ea0eec5bf0b5a 0x13fa13dc41f00ba 0x1cb222ac16702ca) (w 0x8dc39849078f7a 0x24260fe81ce8e63 0x206625082d91031 0xe543ab83dd06b1)) (q (w 0x85e15e82169217 0x243606980d706b1 0xf120dfc20f037d 0x15ca487c1ff03ee) (w 0xc0c45745738106 0x12fc0d38274915f 0x115445e491191ee 0x50409f817c9227))) (q (q (w 0x57c3b049158a06 0x11442c94761893a 0x24540ab80a90b62 0x4f406284eb0a3e) (w 0x1ef436a8547097a 0x2a619685d900c2 0x3160c687b704a1 0x9c40abc1fd0d85)) (q (w 0x69c483445185da 0x1ede04180228a3f 0x23dc15285750581 0x16dc341827504e2) (w 0x8dc129825503c2 0xa6a483c5b90d76 0x245e0e181c1045a 0x6aa48cc1cd0581)))))) (q (q (q (q (q (w 0x15142ba82c1039a 0x7c032805711ee 0x17c13481a1122e 0x247643182709237) (w 0x68c45483710a19 0x176436483950ee2 0x16fc2d685b70d2a 0x8ce1818232923f)) (q (w 0x248615b843f0d49 0xc6c0fa82b30a95 0x8dc18e82711162 0x224426085809247) (w 0x12dc49182e5118a 0x21c341805711ee 0xdee1bd84568983 0x1e22491c1410a05))) (q (q (w 0x19a431f841d02d6 0x4540ac81108f13 0x1422088c11d0226 0xb04483856f03f6) (w 0x94c12a81e1054a 0x4762dc86bb046e 0x2194483c8f71121 0x8dc129831705ca)) (q (w 0x249621485b90d76 0x128416c889b03e1 0x110443941f18142 0x110422b48738b36) (w 0x249e0f088048883 0x1c92494c0091009 0x9d403281fb0012 0x24b600480689257)))) (q (q (q (w 0x170c2708925062e 0x1aec11b825504a6 0x24aa18bc4290b72 0x9540f08677054a) (w 0x412492c23704a6 0x22bc318492f88a6 0x24ce31789318c4a 0x7c249ac4bd0a05)) (q (w 0x1cc40e741f182ba 0x24de17582ed087a 0x1f41c5822f0059 0xb6440c815d064e) (w 0x1602016c0a10942 0x28c082438b810e 0xa8c4844581829a 0x12f422a847708f2))) (q (q (w 0x1240c8858111ee 0x206602b805503c2 0x19443280170f6d 0x1ede26788f704ea) (w 0x3cc19688370239 0x19400b84bf0356 0x152c47b853904ea 0x170c27082ed039e)) (q (w 0x94c0f085b70d06 0x12412a8191054a 0x10a42dc86bb046e 0xdee0a8837a906f) (w 0x16c2484c4951135 0xa8c45481ab06a6 0x1ae20d5c695039a 0xf3c0de41218242))))) (q (q (q (q (w 0xac446086e9095a 0x181c0af84050626 0xc02c41cd8576 0x7f4448872509ae) (w 0x62c0e6843b08e6 0xacc00d81a103c2 0x7f446443cf88d2 0x10ec3e2811689af)) (q (w 0x7f41df46e987e2 0x7f428647c583ea 0x230623b84790886 0x11cc49181fd0a1d) (w 0x11da49cc3e10e7e 0xc7209ec445027a 0x106408d493b83ea 0xe0e0f28382927b))) (q (q (w 0x24fe15f82b70a95 0x2462473c14b11cd 0x249c12a49198392 0x1ff430c492784a6) (w 0x122432b47fd888e 0x131a3fec7fd0916 0x127c31b49418912 0x7944824943893a)) (q (w 0x131c32e49058a1a 0x243c14f8904928b 0x10640b68700920b 0x243e07c85b08e03) (w 0x18da4a3c4a10cb9 0x19024a4c48d0916 0x23ca4a3c949128e 0x5b423f494985d6)))) (q (q (q (w 0x16413a416d8832 0x140e784d503f6 0x10c02582370d5a 0x49e0938762800b) (w 0xbb432d89471289 0x13aa26ac2df05ca 0x1fda275c1950a76 0xea430b453b806a)) (q (w 0x1fe24a2c61f0c32 0x7ec2bb49478576 0x25363b9845c9297 0x253e03a80f50f05) (w 0x18223c1c44f0f05 0x24440e74951915e 0x94c1288041031a 0x4424a9c2370fe6))) (q (q (w 0x1a6a088c16b007a 0x15dc0fd81ff0f96 0x1f2e11b8251031a 0x1c0a4a6c6851299) (w 0x18c430489558092 0x16e24acc8a512af 0x25361b88423129a 0x23d42bb81f70f19)) (q (w 0x6843a8478d86e2 0xa5401481c500de 0x8dc088870280df 0x1d46024860a8e07) (w 0x1c0e381823712b1 0x1c0a421c8430c29 0x49e306861f024e 0x7260e481cb05e1))))))) (q (q (q (q (q (q (w 0x7c601e81f10c49 0x1bca381c16b10b5 0x147c300485b807a 0x104488451f8bfe) (w 0x23d611b85f50c52 0x71a4acc79f09fd 0x2242f280270462 0x170420d838b063e)) (q (w 0x16e435d82510316 0x106408a42318846 0x1e444ac45e582e2 0x12428f800492b3) (w 0x12bc00783a911ea 0x1c92002c1730842 0x76c0e780050662 0x176434182e105ca))) (q (q (w 0x1aec128800f0b6e 0x1fe411b84230b72 0x8c42f28313023e 0x8dc13482490536) (w 0x5cc1898421095e 0x8c63d080d4800b 0x5fa257c33f0155 0x53c4ac8547019e)) (q (w 0x1e860a7845c8a3f 0x4ac09387790009 0x9d2002c127000a 0x23dc03384bf002e) (w 0x256611b80870082 0x11624adc3e101fd 0x5c408a495d829e 0x181c4ae85f492bf)))) (q (q (q (w 0x25640ed81ce92bb 0x1a0c2e184e10716 0x1aec128800f0b6e 0x1fe411b84230b72) (w 0x16c046806a83b7 0x47c2f2860900d7 0xb840ed87f9007a 0x17c21c5c12705ca)) (q (w 0x16c28f80250112 0x179430486710c62 0x76c3428533007a 0x1fe41c582e505c2) (w 0x49c21185b90b86 0x1420c83d4804b 0xb7c304895d02e2 0x76c21185b90d0a))) (q (q (w 0xe2c09382e505c2 0x143c0f187a0800b 0x179401286710c62 0x9441c580050256) (w 0x108c2dc86bb0d0a 0x49c11b82e505c2 0x9604a8072800b 0x1ce0a3814d09fd)) (q (w 0x6543e586b90cd5 0x14c47b83a70a7a 0x142bb81fb04ea 0x94400785b70d06) (w 0x8dc21185b90d76 0x210a1c5c11f0ff2 0xf42f9838b031a 0x16e435d82510ff2))))) (q (q (q (q (w 0xe2e08f82370846 0x62c14a80290385 0x8dc2dc86bb04a2 0xe2c00281a10c26) (w 0x14c09043d58846 0x16dc34183d504ea 0x48621182370716 0x48432e806f0cd9)) (q (w 0xf40028237129a 0x108c2db86830ff2 0x1992037c38b023e 0xf4426806f0efa) (w 0x1162037c38b0ff2 0x108c2dc86850ee6 0xa9c3fc803d023e 0x124312406f80de))) (q (q (w 0x14c42441218bfa 0x6342bb81fb04ea 0x9442db8683000a 0x106421185b90d76) (w 0xe2e11b806f12ae 0x17d42ff87ff0f41 0x1aec128818b0d0a 0x8dc09384230b72)) (q (w 0x20121eac38b00de 0x15dc0fd827500ae 0x1a0c00283d50082 0x1aec128800f0b6e) (w 0x1fe411b84230b72 0x15ec0e4438b8716 0x6842a688f50393 0x9d447b81c887ab)))) (q (q (q (w 0x78c3d085f507aa 0x16dc34180050716 0x1aec128800f0d0a 0x1fe411b84230b72) (w 0x25720e4c06f024e 0x1a140e482a70ea2 0x49c3fc84230b72 0x256c22c41c980de)) (q (w 0xa9e3d0814f067e 0x4ac15380250c49 0x1bc3bc8630854f 0x2aa1c5c1c90256) (w 0xf8443080ff09d6 0x1e840a781e308b2 0x1bc0e482a70716 0x1aec3428251001e))) (q (q (w 0x170c2dc803d0992 0x49c11b84230ff2 0x17943384005800a 0x712037c11f000a) (w 0x1de2055c2950052 0x94c0248607116a 0x108c31785b90d76 0x8dc002867100de)) (q (w 0xb9417081da800b 0x1aec42d825280df 0x8dc08f84290b72 0xa5441f41c9800a) (w 0xa9e196834483b7 0xe2e30180490c55 0xf5631380490bfd 0x17cc275c12b0ef1)))))) (q (q (q (q (q (w 0x1242f9406f80de 0x16e435d82530a3f 0x8dc498862f8852 0x1dce0a686e28cbb) (w 0x49c03784eb0cb9 0x21d2002c1c9000a 0x94c01e812b00b6 0x255c21485b90d76)) (q (w 0x1611b81c9000a 0x230a037c04712b1 0x47c2f2412782be 0x179614a86988393) (w 0xa7c15d82bf0aed 0x8601080668cbb 0x212a0e4c1c90c15 0x7ec13a869980a6))) (q (q (w 0x10a42db86830cba 0x7223bcc005046e 0x3c4453477d8a3e 0xcfc19980dd0206) (w 0x180c37383bf078a 0x123424483930bee 0x111c2638171090a 0x8dc12a83170c0e)) (q (w 0x170c26482e505be 0x16b42dc867d0d76 0x1df420c84230b7e 0x1414f83150572) (w 0x5ec48243178392 0x194c03481050ffa 0x644004801109aa 0xa7c158811d0a1a)))) (q (q (q (w 0x16fc2d684c90cb6 0x1aec11b825503c2 0x10a42e184e10b72 0x1418b85fd0242) (w 0x13ac3bc81c901ee 0x15ec3568254862f 0xa7c2bb82f103c2 0x1064092811485e3)) (q (w 0xefc3ff8638890b 0x5c4242863d0f1a 0xa7c2bb81ff03ee 0x62c04889090626) (w 0x8dc2f9804904aa 0xc5c0e482b105be 0x1a142d68005057e 0x10a42dc85bf0d76))) (q (q (w 0xcfc06384e6890b 0xf8400884570962 0x1544498551020a 0x1a142f9804900ae) (w 0x170c2dc872d0992 0x7ec2428423029e 0xc4c0e4829f0aee 0x121600282bf062e)) (q (w 0x3c401880c102a9 0x41429084e50116 0x2c2ba80690206 0x80448c80090022) (w 0x1aec178825503ee 0x427084c909a2 0x10a408e85c30b72 0x72400282370092))))) (q (q (q (q (w 0x181a018c3170626 0x2bc06c408b92a2 0x5dc0a684ef0976 0x15bc078835702f6) (w 0x4140fd820103fe 0xb0403481030a52 0x2400880010a1a 0x954018811d03c2)) (q (w 0x138426486bb0bb2 0x10a42e185b90b6e 0x8dc242808b0092 0xc4c0e48005053e) (w 0x230a002c4eb062e 0xcb406a40318812 0x16002861e8117 0x952057c0290db1))) (q (q (w 0x1882060c50d03c2 0x95206cc11f024a 0x8dc03788f7125a 0x47611b862e80df) (w 0x1a418e801f037d 0x5ee025853a82ab 0x2da0dfc2710036 0xaa20e4c12b0052)) (q (w 0x47c3054201887e 0xbc600889268553 0x3fa18bc54d0ca9 0x1d7a242c14d0146) (w 0x5ea002c0050d32 0x131e00d84b18092 0xa414a812b00e1 0x1c63af808d00a6)))) (q (q (q (w 0x1346008814d0d15 0x1c82002c0050c3d 0x1bc44844d58322 0x73a037c0870636) (w 0x1bfc45888f703ea 0xb9c0308047063a 0xb9c3af85f309cb 0x1a0c39385c10836)) (q (w 0x8dc00284230b6e 0x1e2446f866289cf 0x79c42944eb846e 0x1b94232849f071a) (w 0x1ba42f984eb080a 0x1412481590062 0x1a54341875f00a6 0xa6c30684230b6e))) (q (q (w 0x92421082690626 0x1a0c393801b0342 0x251c173875f0b6e 0xacc158825503c2) (w 0x1aec11b84e704a6 0x36400284230b72 0xe344518620871b 0x14173875f00a6)) (q (w 0x11962a68616871b 0x24da273c03d0fbd 0x139c30644eb91ee 0x247c42a861689cf) (w 0x185406d80eb0c32 0x564018816b0f0e 0x10f421185b90e62 0x8dc1298005011e))))))))) (q (q (q (q (q (q (q (q (w 0xe3421185b90d76 0x364305860d09ce 0x3643d7861c81b3 0xb40f840d98c1a) (w 0x182a016c625007a 0xd4c19740d981b2 0x11040a087830b62 0x10f434a8473027a)) (q (w 0x4dc02687de8283 0x366305860d01b2 0x8dc12781910f6d 0x10402384be826f) (w 0x4de09b892a83e3 0xbac2e184e10ff2 0x8dc2db8683126e 0x10f421185b90e62))) (q (q (w 0x1e444a7432f800a 0x104023824f0e4a 0xbb41758685065e 0x1cc411b85b7126e) (w 0x10f406c84230b72 0xe4281438d800a 0x1e4403a83330b62 0x10f4007824f0e4a)) (q (w 0x244423243338a1e 0x17cc020804709cf 0x13be0d08683046e 0x13bc12a838d0be5) (w 0x1a0c13a89370d76 0x108c2dc82370b6e 0x343d3438d800a 0x180419683450682)))) (q (q (q (w 0x1bcc334400d8bfe 0x139a290c3a709df 0x198a273c041046e 0xcb4232456f8de6) (w 0x11c27381cf018a 0x1aec11b85f30ade 0x16dc34185b90cfa 0x68400282ed05d6)) (q (w 0x4da062c84d023e 0x7840e785c309c2 0x16e435d82550ff2 0x16dc34182ed05d6) (w 0x4de11b80050846 0x17cc09b80c50845 0x1a0c11b8275071a 0x31606c84230b6e))) (q (q (w 0x24dc19984ed0019 0x1a1433e85b7046e 0x16e439882ed05d6 0x1421e80d90846) (w 0x3402384ea801b 0x213400284230b72 0x47c0628053074e 0x18043de808a801b)) (q (w 0x644421408b8bfe 0x24dc27b808b09d6 0x1aec11b800d04aa 0x108c2db85d90b72) (w 0xe9c426826f000a 0x3608f80c500a6 0x16c40bf813f09f5 0xcb4278847108d6))))) (q (q (q (q (w 0x15bc27788ef0d36 0x170c299823700c2 0x9bc21185b70bb2 0x1fe2045c055023e) (w 0x342f9808b0182 0x14c08f884d074e 0x16e435d8237018a 0xbac17380d90846)) (q (w 0x952006c00505da 0x16e435d8237065e 0x64430a408b8846 0x5143ff84568183) (w 0x22c47b80c10062 0x62c342843d0be6 0xbac3fc81e1039e 0x8dc01e825505da))) (q (q (w 0x1421185b90d76 0x1fe40f082e70a1a 0xf412a82ed05d6 0x108c2dc86bb046e) (w 0x3606c800d000a 0xa42f2408b80d6 0x34026808a8183 0x134c49f87ce801b)) (q (w 0x10f432c805902ce 0x6c34a87b50b72 0x16dc341823704e2 0x166002875f0846) (w 0x23da035c04d00d5 0x16415b81cf008e 0xd4128843d0e62 0x16e435d823704aa)))) (q (q (q (w 0x166002875f0846 0x1804045c11f074d 0x1b0c0fe8058818b 0x1a0c11b82710d2a) (w 0x16600284230b6e 0xcb40d587990681 0x15140d180a90a9e 0x7c427789350ade)) (q (w 0x21342f983a7008e 0x1ed433e85c30a66 0x9c400d80530d2a 0xf412885b70d06) (w 0x1aec11b8255006a 0x47c3af84230b72 0x3402c800500d6 0x93c3e7405981b2))) (q (q (w 0xec49c40a9806a 0xadc464835307d2 0x59c0fe80a90ff2 0x10f432c86c30e62) (w 0x6c34a87b50b72 0x16dc341823704e2 0x1406c875f0846 0xcb444089528077)) (q (w 0x2134290856f0346 0x1a0c2dc86bb046e 0x6c029853b0b6e 0x3c127811f007a) (w 0x1d7c341823704e2 0x24d400284230b6e 0x1a543da8035001e 0x1a0c11b82710036)))))) (q (q (q (q (q (w 0x3643af84230b6e 0x3402c803b000a 0x4de1d386168153 0x181c2ff815f0061) (w 0xdf4065432f8322 0xfa428284f90b36 0x110c454875706a6 0x14340b3817702f2)) (q (w 0x68c19780691182 0x644008800b026e 0x1ed427082370012 0x6ac160400b83c2) (w 0x12fc49a85450aea 0x9c400d86950f6a 0x32e2db8683046e 0x1a542e1800b0b71))) (q (q (w 0x16dc341823704e2 0x784065806b00a6 0x1d7c01d80a90ff2 0x1406c8423001a) (w 0x180a005c11f00b2 0x1ba4202854f0ec2 0x17f430380c5023e 0x14c34a800b00aa)) (q (w 0x1ac3af84230b6e 0x164002800d0076 0x249c26087f68017 0x1a201dc6bb046e) (w 0x240c883cf010e 0x1ba2062c1730842 0x5cc23481cd023e 0x6843af80530d2a)))) (q (q (q (w 0x16dc341823704e2 0x9a4189829b0846 0xea065c2490842 0xa6c0658055018a) (w 0x2a43fc800b0626 0x92403580590316 0x13842dc842104d2 0x170420d86950b86)) (q (w 0x1a0c11b82710036 0x343af84230b6e 0x92005c00501b2 0x6842a6400d8256) (w 0x1534104835e804b 0x210202cc41d0077 0x2c305406b8256 0x1bc043893a8017))) (q (q (w 0x1b72037c23704e2 0xa402d8711007a 0x3fa054c12b046e 0x115435040c5818e) (w 0x11d4068817c8197 0x1aec28f825481a3 0x2c11b84230b72 0x1e4c0be40a98152)) (q (w 0xb9c035861281b3 0xbac48040ff800a 0x5ce00282e705da 0x1417388370015) (w 0x24ac2f941798be6 0x138411b805302f2 0xbac21e87310d06 0x16e42db85c3049e))))) (q (q (q (q (w 0x12ba0bcc0050846 0x115c08280c70022 0xe741e041ab829e 0xf9406a8136839b) (w 0x4008826f11d2 0x17cc41b8195124a 0x1a0c27082e702f2 0x14dc27b86bb0bb2)) (q (w 0xbac17687310a12 0x132421e8937049e 0x108c2dc85b70b86 0x1400580a901fe) (w 0x8dc00580ff0c5e 0x2c0d5860c82f3 0x13b434285c30992 0x10f421185b9126e))) (q (q (w 0x5e409280a9000a 0x93c4ae85f6832b 0x5e409281950092 0x10f421185b90d0a) (w 0x2c07b8005089a 0x2a20bcc0ff0152 0x3fc08e817902e6 0x12dc49f40ff8016)) (q (w 0x95412880430096 0x5040d58168823b 0x142c28784e90a46 0x1a1412782b7127e) (w 0x47406b843d0e62 0x6c34a86c303fa 0x8dc35d868304e2 0x10c0258722823b)))) (q (q (q (w 0x1c5c129885d027a 0x1b0c00d80d7023a 0x1a14341869504e2 0x16e42db84c90d76) (w 0x1964211875f0b86 0x2c0028237087a 0x3fc038411d81fe 0x440bb810480e3)) (q (w 0x154494892700d2 0x78412782371032 0x23042f9813d8036 0x2c002831303c2) (w 0x1aec2e184c909c2 0x1a0c13886950b72 0x1d7c11b84230b6e 0x206c08c414181fe))) (q (q (w 0x49430e84a10dd2 0x18ea0b9c0530c1a 0x1a0c13881a10a9a 0x5e611b84230b6e) (w 0x1d7c15881730009 0x5ce21185b70d2a 0x1d5c0e780d30f09 0x5e437581a31216)) (q (w 0x176405481e1000a 0x16dc34182710d2a 0x5e607f82370846 0x65605e852302d1) (w 0x47407f814102e5 0x11e2038c0710152 0x217a0a0c4550eb6 0x7842878141029a))))))) (q (q (q (q (q (q (w 0x23020a0c01b0346 0x4f60f085fd027a 0xc7423c817710bd 0x50446481f503fa) (w 0x1ed409e82b300de 0x8dc138801b03c2 0x9c2f5406f8cee 0x18f40aa8917010a)) (q (w 0x108413482490bee 0x8dc13881a10316 0x1cfc4868168827b 0x4415783e501e2) (w 0x224429385f31142 0x6c02981370346 0x8dc13886130566 0x1a5403785d90cee))) (q (q (w 0x47426485b90d76 0x16dc34185c10836 0x1421185c309c2 0x2a40f081c900e2) (w 0x4f4092800b01fe 0x1084134829b049e 0x106c03786130492 0x13242dc86bb0b82)) (q (w 0x1a0c05485c309c2 0x2c21185b70d2a 0x3fc08e80710392 0x153c09b413d800a) (w 0xacc09e8179024a 0x138408e806f0c26 0x16e435d85c30992 0x14c2e0841b0d2a)))) (q (q (q (w 0x108c2db86830cee 0x2a403881c90016 0x2b2002c00501fe 0x1a0c0df406f81a6) (w 0x3fc211875f0b6e 0x8dc194825312aa 0x1b2002c00b000a 0x120c30d400b80b6)) (q (w 0x9c2038c60b00db 0x15a420d867709ca 0xf403840a9846e 0x1430d40ff800a) (w 0x1360268070823b 0x1c604382bb0f01 0x187403886db0c25 0x57c2f9811502c6))) (q (q (w 0x3fc18483ff0826 0x136002811d009a 0x134209895f0c3d 0x1f84306404d823a) (w 0x182c026811d07fe 0x1c624d8430809b 0x134096811f0c59 0x1a5c2de404d800a)) (q (w 0x117c0f3832681ff 0x111c24583030b1a 0x50625b88c4827b 0x3520aac01f00c9) (w 0x22440e084f70342 0xc740fc818b041e 0x1aec2cc857d04aa 0x3562b185670d06))))) (q (q (q (q (w 0x2943cb8455100d 0x954328855b0aaa 0x1f94450850f0322 0x22fc17382b901aa) (w 0x2961968087046e 0x20d206ac4990eed 0xfe437b415f8562 0x1034248842e82e7)) (q (w 0xb6441541798526 0x178423d41ab8932 0x9c42b385690b32 0x6fe0d182ed0742) (w 0xd2a0f3c2970b5d 0x202a107c3870332 0x3ec1a2429b881a 0x1aec33e83e904aa))) (q (q (w 0xbb448888568613 0x29c19a867701e6 0x19442ad85630aaa 0x10f411b830904aa) (w 0x1fd2184c049065a 0x13243428105067e 0xca60a7856b0ac6 0x9d417680171191)) (q (w 0x136c2b180650cee 0x59c06c432f846e 0x1604053854901b3 0x176c2af84c9020a) (w 0xcce12a85c50a5a 0x9d433b87c50cb9 0x144c28c86830b5a 0x1f142bb43358202)))) (q (q (q (w 0x1a0c2d682750cee 0xd4e11b85c90ba2 0xd4c3fa83e10669 0xafc024814f046e) (w 0xcd6026855d056e 0x3740e7839f0781 0x29c051854911ee 0x174428e84c90b5a)) (q (w 0x2a1bec0570baa 0x3740e6400b852e 0x1b8c0d28270839b 0x3c40e68549115a) (w 0x29c30f81a58202 0xb5428e8581056e 0x16b4005803d098a 0x17242e884c90d06))) (q (q (w 0x18641b885bd0baa 0x2e026814f046e 0x2e005843d0c3d 0xb542e28309065d) (w 0x73615b8237087a 0x146c0e184df02a9 0xcfc13a81050342 0x8dc0e6818b0652)) (q (w 0x5560a7843d0aba 0x24440df88571141 0xe9c216866702c6 0x19b411b84130db6) (w 0x64419484910946 0x14c02a80570666 0xadc11b82d502aa 0x19b421e82930aba)))))) (q (q (q (q (q (w 0x128c026814f0922 0x19dc48888f282ab 0x22f20dfc237065e 0x73c33381630746) (w 0x23dc1d381170a92 0x104c0df805300ae 0x1a0c34a810101e6 0x1a1405380a30992)) (q (w 0x115c28e85d50b92 0x157416a82b702aa 0xe2c3368603087a 0x128c24880f7046e) (w 0x13208bc04d029e 0xdf41a941558a3e 0xadc0c881a50c12 0x1cdc16a82550b02))) (q (q (w 0x1a0c36285ad02aa 0x17242e785d10992 0x53c11b85bd0baa 0x8c20aac04d06e2) (w 0x24fc278866b0f8a 0x12d42ec85ad074e 0x144c28c8191096e 0x156c029805500ae)) (q (w 0x1242ae83350202 0xf841ee843d0c12 0x2c08b837102aa 0x128c2488313046e) (w 0x1874096804d029e 0xe4c378400b823a 0x19444878554822f 0x2c30a415584aa)))) (q (q (q (w 0xf4006838a8017 0x6fe3478100834b 0xfec0e1c29310ed 0x19da005c11d0016) (w 0xaec17385610b1e 0x4ec14c80ae839b 0x173c0bd84b8815f 0x8dc26585610036)) (q (w 0x5ee0e682bb029e 0x2be02d80af0239 0x5ea005c00b0c25 0x23542f9417b829e) (w 0x1874057800b009a 0x1aec34188e08017 0x7c03484db09b2 0x8dc45f82b9014a))) (q (q (w 0x124173880100ae 0x29635e8087009a 0x17ca0e6c05b0be5 0x129c30640af815e) (w 0xa5e005811d0c26 0x95214cc39b0dc5 0x1ecc1bf42d5866e 0x2e005860c8613)) (q (w 0x104c0b5842d0b95 0x21c41dc87368653 0xcbe15d8237087a 0x17cc08e83290015) (w 0xcbc18c41cd839a 0x155435d86950afe 0xb9c15d823704a6 0x21410c831e8653))))) (q (q (q (q (w 0x2ec0dc834a865f 0xdc433283fb10ee 0x6140a2845d06de 0x3a404b813902d6) (w 0x1864194832f0be2 0x1aec37a857f0ba6 0x12411b82bb04a6 0x12940e6861d012f)) (q (w 0xa5c08e800b0926 0xaac0ed400b809a 0xc620dcc22d0156 0x4b43bb41cd923a) (w 0xaae08e800b052f 0x20aa194c3fb0861 0x257c304432f8606 0x10dc435860502f6))) (q (q (w 0x4b4005804d000a 0x17da0bdc11d0826 0x474096817b10d6 0x2354309417b8016) (w 0x6dc05b4335809a 0xc621a9c54d066f 0xb9c43887370ab2 0xc6615d8237087a)) (q (w 0x18f21bec95f0c81 0xdf421e83190e9a 0xca431c8413025a 0x1aec2bf85550d2a) (w 0xaec12986f50ba6 0x12419a82370c6e 0x474005804d02f6 0x1d2c303417b8556)))) (q (q (q (w 0xc660bd811d0016 0x12411b82e70149 0x257c3388087009a 0x18fc18c82ab0cb6) (w 0x4740bd8413025a 0x2941a98668814b 0x5ec005812d10b2 0xca433140a5823a)) (q (w 0x474005817b014a 0x2c3a585f2814b 0x6dc05c417b823a 0x1ddc30940b98a9a) (w 0x47405281390016 0x6de07580b28017 0xaae08e80a50272 0xaac04b81390ec5))) (q (q (w 0x294026817b0016 0x45a005c61d023a 0x4412a40978342 0x1bb435d8103124e) (w 0x29615c87248023 0x4412a82530006 0xbc01941038d76 0xce0c684d4805f)) (q (w 0x23ea000c0010149 0x5340bb8501117e 0x55419940a5846e 0x3cc01983e507c2) (w 0x95448082528067 0x4e625e8454822f 0x12408084d1055d 0x94c0c8890682ab)))))))) (q (q (q (q (q (q (q (w 0xf1a0bdc23704aa 0x150c48940dd81ba 0x63648082c10736 0x15fc44a89070635) (w 0x5ec2af86bb0992 0x13fa155c0870092 0x12f40a3833f01ba 0x225408082af04aa)) (q (w 0x132435d85ad0b02 0xc742c4857f0b06 0x12411b82ab0422 0x37602b8055010e) (w 0x24a2155c0e90965 0x200a18cc05700aa 0x1abc239433381c6 0xf84019839b0422))) (q (q (w 0x15c11b88bf01ba 0x12404382e71002 0x171417881048067 0x14b406ec6ed0d76) (w 0x126430942f18306 0x187a19ac00b023a 0x47419a82e7090e 0x21f42f943538016)) (q (w 0x125c30c437d87f2 0x1baa1c6c00b023a 0x13dc464890b00de 0xc7445885c70422) (w 0x176434a857f0a5e 0x1be2aa86bb0d06 0x1cfc1cfc1670149 0x4434a8589028e)))) (q (q (q (w 0x136c26c84e101ba 0x954493800900d2 0x8dc45f803300de 0x200402a8057071a) (w 0xd4c0578049010e 0x121c30f804d066a 0x1832019c11d0016 0x474019800b0936)) (q (w 0x1361fc84308067 0x2e019811d0016 0x2c4414822b033d 0x1be11681c5037a) (w 0x13ca049c2930125 0x20a430c40af81c2 0x8ae15c8252823b 0x153a0d7c1af06c1))) (q (q (w 0x1a0c34a827300a6 0x183424d8742866b 0xeac1ec43538826 0xd4e1a9861a871b) (w 0x94c0e686ad0a89 0x100441441cd846e 0xee638185f28757 0xf1e32b836d0ca5)) (q (w 0x242a1e7c03d0e79 0x11ca216c5d90d2a 0x1c9c0c782b309ae 0x1a54493825307c2) (w 0x16dc35d80110d06 0x8dc21386cf0b72 0x3ac0928186831f 0x3ac09280b2830f))))) (q (q (q (q (w 0x24b2235c61908bf 0x1b3c2e1880509c2 0x16430b447b884e 0x11a423583b506d6) (w 0x61c30c446b800a 0xfdc1568246830f 0x111c20a840108c2 0xdb430f86170c2a)) (q (w 0x924235818706d6 0xb20c3c00504d2 0x5ac08a402d8092 0x1074123c12502d7) (w 0x141b48617055b 0x100447e834c882b 0xb420a861508d7 0x1dba016c2e705be))) (q (q (w 0x61c1a94415880a 0xab42c5418782ba 0x63c18b4483800a 0x441f0847306a2) (w 0x9c402b80550342 0x16e400282370cee 0x109c2db86950d06 0x120c016860b0092)) (q (w 0x128424f83530772 0xdac32f402d830e 0x1054016418f8cc2 0x61c246861e862f) (w 0xb40ad8316830f 0xe32016c60d030e 0x21c35e415b843e 0x104c21741878092)))) (q (q (q (w 0x11cc0b2875a843f 0x84c18e431788ee 0x4be09788d086a7 0x162422a84c90b01) (w 0x171c1cd831d0dae 0x61c47b84bd1122 0x15402b8237117e 0xe7a1c6c0871002)) (q (w 0x15fc46b818302ca 0x9542af86bb0a66 0x21c11b838d0322 0x15c02a82f0871b) (w 0x952178c23709ba 0x1aec08182530002 0x160c1c183c28003 0x22fc35e859b0b8e))) (q (q (w 0x5dc25d8501014a 0xb9c226823702ce 0x2960168147029a 0x1554034831904a9) (w 0x40e400823709b2 0x201c39f814d0ac9 0xa6405241478d2a 0x59c0b2814d02ea)) (q (w 0x140447d40a5805a 0xbc406e80e10afe 0x51c0b28167014a 0xae402b80550206) (w 0x21c0c388bf1002 0x296173802d046e 0x1e72081c39711b5 0x264119414783c2)))))) (q (q (q (q (q (w 0x61e1fd887882eb 0x1dc2119c0c30f35 0xd9c2d4429986d6 0x6e614a81b885e3) (w 0x21ba037c49d00dd 0x100408e43198932 0xe0e00b8928823b 0x24a1cdc1730c3d)) (q (w 0x5e2049c3f90932 0xbac08b417987f2 0xe6e096839a822f 0x22ea026c4990099) (w 0x1a54034847307c2 0x16242be84e10992 0x3841de83bb063a 0x154052838d01c6))) (q (q (w 0xb4043880100ae 0x22cc005861905ce 0x126421840a58c26 0x134052860a871b) (w 0xe7e01380b6814b 0x2961cd80a506f9 0x29605283f9024d 0x95a093c4130e9d)) (q (w 0x29430d42578316 0x70600f81c0814b 0xdf6052875106f9 0x1fdc00c81a706b9) (w 0xf41fc873286bb 0x29630d837d014a 0x1452054c2e70151 0x11cc23c84b102ee)))) (q (q (q (w 0x13240fa81fd063a 0x170420d86950b86 0xb9c13987270036 0x8dc21385b70d06) (w 0xae415988c883fb 0x8dc139801b039a 0x8dc173872703fa 0x16dc34185b90d76)) (q (w 0x73621385c10836 0x11cc1f084b10001 0x19dc00d83511152 0x8dc173872703fa) (w 0x1a5434185b9000a 0xc02000c4270b6e 0xea430f41fd843a 0x18541b48616843b))) (q (q (w 0x2941bec0050603 0x189c1b486288737 0xe6e10e839a8773 0x252204ac0950371) (w 0x246c396827111ee 0x94c0c581e10322 0x8dc12480490d9e 0x1aec2e184e10842)) (q (w 0x109c2db86830b72 0xd3c0e686128373 0x1c9c0d083608493 0x204c1ddc41d0d06) (w 0xe6c12482370c4a 0x6e2124c0a5005a 0x113403585f3069e 0xe6c30580a50626))))) (q (q (q (q (w 0x1952124c6150492 0x9241dc8369039a 0x294016839b000a 0x197c0008652839b) (w 0x1412483b9039a 0x6052802d0736 0xda40dc806b0c01 0x9241dc839b089a)) (q (w 0x418980a5000a 0x226c16f873e8373 0x55406e808102ee 0xac402b805508f6) (w 0x1b3c129892503c2 0x6e404a83d50bfe 0x170c26484e1046e 0x1a5434185b90d76))) (q (q (w 0x9241dc84270b6e 0x294016839b000a 0x61d58001093a 0x5ea04ac35104e1) (w 0x1c9c18e838303ea 0x1aec341841b00d2 0x170402a82b909c2 0x1af42e185b90b6e)) (q (w 0x21c21386cf1002 0x1cb20aac2e7046e 0x14c0528025804a 0x1418080010116) (w 0x61da811d014a 0x161c0bdc69900c5 0x1384043800502aa 0x216a0aac4270b86)))) (q (q (q (w 0x6e60248579023e 0x14377802d02aa 0x63a0aac0a50002 0x22bc2c3418f8b16) (w 0x40028155078e 0xbac39f41cd814a 0x5340bb818d03eb 0x37423d8011031b)) (q (w 0x1984492805700aa 0x8dc12a825303c2 0x1a0c2e184e10b72 0x92621385b70d2a) (w 0x15d40b181f50581 0x7d602988f70236 0x1cb400b82ed1155 0x3cc0fa806504e6))) (q (q (w 0x92419e8191055e 0x138426486830d2a 0x73421385c30b6e 0x10740aa834f089a) (w 0x95412981e1031e 0x400286ef0d9a 0x7360528237005a 0x1bc403283b10381)) (q (w 0x1cb42e181a109c2 0x22c02988af084e 0x9540c581cd0af2 0xf1c37782370d9a) (w 0x14000818f02aa 0x6e43774155814a 0x294002800102aa 0x14c06041558392))))))) (q (q (q (q (q (q (w 0x1cb40c588888183 0x1852060c0c10d9e 0x2920dcc61906da 0x5020e0c15508d6) (w 0x21c02b80470f16 0x1cb413880350be6 0x1a0c11b854d0342 0x109c2e0841b0b6e)) (q (w 0x41c580a5005a 0x18a40248600806b 0xe2c090836b006a 0x405280050382) (w 0x18ac1b58628806b 0xd60e480348243 0xd3c3968053026d 0x4ac052854d0342))) (q (q (w 0x4dc28f81c0826f 0x5062348058826f 0x422681371266 0x45a09bc0350626) (w 0x19b40bb873f05da 0x22bc008847b01ba 0x1134492805700aa 0x138418981550662)) (q (w 0x16dc34a86830b86 0x16e435d825303c2 0xb43678237084e 0x180a08bc001014a) (w 0x48401a811700d6 0x2940028001026e 0x3740c6866a822f 0x154457801108f6)))) (q (q (q (w 0xcc4226892500ae 0x170c270831302aa 0x7842db86950d06 0x109c2dc86bb04a6) (w 0xdac01686cf046e 0x302008c0a5000a 0x180409582950052 0xd408b836b0022)) (q (w 0x1400081370242 0x343004011814a 0xf402481a506d6 0x1409b81210022) (w 0x601a8001014a 0x2132006c4010699 0x55400081c1007a 0x11cc3e0871e8003))) (q (q (w 0x1f042d340118cf6 0x4140538548805b 0xa8413840358b02 0x2962a0850f10c6) (w 0x294150805704e5 0x4a418c40a58a1e 0xd8c1c481d68183 0x11842248463083a)) (q (w 0x45e3dc806881bb 0x2262090c8870639 0x29403941378516 0x22c418e8101073a) (w 0x1a3c363880d0636 0x1a0c34a83bb0b12 0x136c26c84e10dda 0xe9c173805300c6))))) (q (q (q (q (w 0x21c0b9864b0c9e 0x191431988b3025a 0x296000834f0c9a 0x10740aac12d0e89) (w 0x296052861b02e7 0x294316869d10ed 0x186a052c0010dbe 0x29400086df071a)) (q (w 0x1b7c038861a814b 0x1dca038c0a50002 0x19ec08087c102ce 0x22c41f383df047a) (w 0x132417383bb0f6a 0x106c2db86950b86 0x193a052c4270b82 0x18c02980a51096))) (q (q (w 0x21c21385c309c2 0x188c0c6c6450c66 0xb7406e41a58002 0x1fc20e0c1a501bb) (w 0x7360c1806901b6 0x7360e680870c25 0x109c2e1853309c2 0x132438d83ba83c3)) (q (w 0x190421385c30b6e 0x5140f086210c6e 0x21fa0e0c3a90382 0x6960d28059088e) (w 0x13840d281450399 0x70421385c30a66 0x29430f41a58c1a 0x2962448613010e)))) (q (q (q (w 0xeec1ef823d0021 0x22c421385b70d2a 0x18c404382e70d82 0xed424480a50c4a) (w 0x21c0bd4011869e 0x109c2e184e10c26 0x6942108011095a 0xe4c1b2401180e2)) (q (w 0xf7c33d847302c6 0x1a0c20e82e70776 0x4430640a58d2a 0x100c0c686e08023) (w 0x4603880010022 0x153410480dd0c1d 0x60206ec41d06be 0x107408d8163103e))) (q (q (w 0x18c0348053003e 0x109c2e1853309c2 0x37600080dc82f7 0x82423a88850c9d) (w 0x58c1af854d0726 0xec20c0c41d0236 0x2d419386f1079a 0x9d400f82df0342)) (q (w 0x1961f380650d1e 0xf8403280530301 0xb6406e81450202 0x127402c40658002) (w 0x1a0c0bd808100ca 0x132427085b70d2a 0x182c45784270b86 0x4600880710c1a)))))) (q (q (q (w 0x400884030c1d 0x19603980348023 0x1c60b381770069 0x4206ec0531145) (w 0xd12008c41d048e 0x442f941778012 0x109c05285b68023 0x41405f8182814b)) (q (w 0x9c017417b829a 0x6061458266805f 0x6020c6c28b0335 0xf4168818d007a) (w 0x24444240118022 0x184c008818185a2 0x6360ce81d68023 0x440cdc0010c1d))) (q (q (w 0x676052861a8023 0x21c2b640118022 0x50424e8612834b 0x183c0b9819d0022) (w 0x175a008c61f0002 0x119444e80530342 0x1a0c1a784031096 0x186c00884270b6e)) (w 0x430781730336 0x23 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(2,66527433515093),(5,6980034645),(6,16980418756),(8,1139537711398584407),(16,10330320810210796642311),(18,1040398040215232534),(22,520009945263176619357478466196269366083616),(23,936862533759008913),(24,15369470133),(25,141294224203861),(26,762601591975086493424551100422),(27,155035032051733),(29,139654487474407),(38,16980582625),(44,17047617767),(50,1000348642757232654570198564870),(53,1843353),(54,12147916920),(55,626471413245742983684260675769),(56,6247296625222468282920462473920518),(57,1819489987679658030),(58,1711437685778645084),(59,140202498285778),(69,15503630486),(73,139104932913377),(74,103367253227169749989515346),(75,15503056967),(78,14429962390),(82,1040401341031915607),(84,129661980063560699528552469),(85,132506252263577),(87,34154552742078575936856070),(92,127008157139120),(94,216057927548972),(96,1139547610023633089),(98,11363685274753373192237),(101,122106193817088750128734252),(104,520012275326686678888104799910442517905468),(106,139104932864184),(108,115464222261428487545389103),(110,1581079),(111,11806208974138261053457),(122,1842004136921817106),(127,13614260143428863828028),(129,34156250045217882449068076),(136,12953493525),(139,4464580457792821952520),(142,16980418672),(144,7748752081750438496607742378762272),(147,136905573990553),(151,1121515065209725064),(152,16174817461),(153,7383678546518012172228436161036356),(155,9445746396616023343249),(156,38385793133245025526792196),(158,631425893596726662734110490784),(163,418872699906048006),(170,16712122581),(171,14093884498192559104071),(173,1153054011261837488),(175,1013431976446263389),(181,16510361784),(182,1153061709118423233),(183,140204712845505),(186,1148550411231920273),(187,107598235323386768985759749),(188,140204713124065),(189,96725429056282854917668884),(192,1153060609002840277),(195,1153058410315161825),(196,9335137974922719461536),(198,1031444175731146949),(199,1080990369707925609),(202,288265014660677676),(205,16980279383),(210,36573843402994766265679897),(213,1139547610023706840),(215,16510673103),(216,1892567),(217,126458804224199),(219,16174817464),(220,131956697145449),(223,846844077627690166491336065044),(225,16712106209),(226,1085491219751551112),(228,153),(231,224306412503116),(237,132506252247193),(238,113945870734198511432958029),(243,1121528813467402393),(248,1842018978516606982),(252,886471457437845056170932953120),(254,1013430876934627488),(256,126035128804232467466305562),(257,9445746396616225054880),(258,9445877012551633256624),(260,139654084812999),(262,1071978770998018193),(263,16175112397),(267,12987070831176427241489),(270,16175128702),(271,140754200461528),(272,38388006954232195318456352),(273,9408974517204422500559),(275,9445872500154570481824),(277,12544222866021097775124),(280,108209708009455645025157143),(281,37480832969660160073408558),(285,3136320334185749331972),(293,126035018141782973071532082),(299,12544781373947744239636),(304,990910679573102740),(306,1098996520874180756),(317,123709958054101),(320,16711868629),(324,119307280253014),(331,17181909217),(332,111225861422538290866479152),(333,1148554810553671864),(338,1531276106215890964),(339,13134550211474074664996),(340,1515572),(341,869298094524858513),(342,1892545),(343,11363577184513824161817),(358,16980336855),(362,102762421355449467036540948),(365,139102651064525),(376,108505778346419773397311553),(383,9445881516150522241214),(384,126459139006569),(388,33853944789819433645621292),(391,1148536666665402575),(392,1153061708514320574),(395,7748194942240954539450896461865004),(404,17181909221),(405,132506252386497),(407,1153061707440685272),(409,111225344855152483302383633),(410,1022594087723408338119989846098),(411,14564253880),(425,12986944728737727643665),(430,7261375016049396604175105352941572),(445,14020088513049668362285),(446,1035953266741665877),(463,1507473),(467,15503655062),(468,17114734823),(469,16980517093),(487,1531332185201221714),(493,9408924968811891458255),(500,1878068121400131634),(525,3514721),(534,124826276857169123925016614),(537,9445854497301537136824),(539,140754200232120),(540,192970331111500),(544,1711436585125773371),(552,115465033918169381509677135),(554,1819524072808636460),(557,3449189),(559,1974465),(563,11363577188362718978073),(574,1153061708313116883),(576,9445881516150320914622),(578,11363649248705133297709),(602,216055242866692),(603,218254266122244),(605,213858904293420),(606,222652312633348),(607,224851335888900),(609,15385147558008749203476),(610,4612100396326377136148),(611,382845004546236437),(612,3547445),(613,38388006895679902000398401),(614,81073589989720068),(615,3350793),(624,3547417),(625,3318043),(633,261234070108037126),(634,3285287),(635,3350823),(638,217707194990636),(639,222105241501740),(640,224854020571180),(641,1819486138784964626),(644,213861052039244),(645,216060075294796),(647,222657145061452),(648,218259904036963),(651,13909259409475521249300),(660,1387163114612752404),(665,3547457),(666,3252549),(668,3252551),(675,4464580475937112850464),(676,762589200042650530362150666244),(677,217709342736460),(678,1892550),(680,4464580473187864035348),(683,15385147560759206117436),(686,4612100396326712680473),(688,1711437685778513980),(694,4464580475937247166496),(696,8302034753247149424800),(697,36574175475913290428915729),(704,11363649248705133256724),(706,37783433305411993916112928),(712,3137877),(713,544994935452770340),(714,38388006967746293205008422),(719,56494461720635688689786308427396980797),(722,13208413752811003355174),(723,7748194942241286616875219410231340),(726,3481969),(727,1121528813467664568),(728,1860053722890649650),(729,1153060608667197628),(730,126035128867289459990429732),(733,3121529),(734,14020088513050473963580),(739,1837530776884428881),(742,111225344864159682825683021),(748,3383655),(750,140754200477909),(751,34156176249234388490338350),(825,12618036870511105556559),(826,1720444885033271358),(828,114860497212369227316109380),(830,3416421),(831,134703866224821),(832,9408812373322977894598),(833,3383639),(834,3416445),(835,77380550699847784177729740),(836,37783433323428041827393568),(838,14093884496544566927422),(839,1540282755446104086),(840,1148557009912430812),(841,12544348973408069525524),(842,3383679),(844,2088983),(845,13208364209916567396422),(847,119305065365528),(848,572025880273862718),(849,140204712829121),(850,563017031751532604),(851,3468402264857574031380),(852,37783433354935644885319712),(853,1148557007965921461),(854,1842018980395655174),(856,1139547611097399511),(857,1153058410315129045),(858,3121461),(859,111225640025578959729721392),(860,17114267798),(861,3416405),(862,29319919527918515347783700),(863,3448953),(865,1720444885033402462),(866,3449173),(867,115465033918161135642271766),(868,13208440776058035019846),(869,544968543817842724),(870,2793593),(871,544983389372448788),(872,3137857),(873,2629753),(874,544971293200875552),(881,3320765255823988736044),(883,61147003104704681136616215439278194764),(885,14093884491596093440062),(886,3416373),(890,3514709),(892,140754200477877),(893,28253823080),(894,1531277205727518788),(896,140204712902849),(898,77380587521269540660576461),(899,1531270607113969684),(900,9408961008054606422200),(901,9445881507353825247392),(902,139654017630407),(903,9445818464105330745541),(905,115465033918152339079282710),(906,14429913238),(908,1876181),(910,33854018585810625662386222),(912,3320765255821304053764),(913,2140029502323630850052),(914,3689754181594427990020),(916,16980418765),(917,38387896215219308503482400),(918,544983389372465174),(919,73752924168295168437035028),(920,15385147574503235821645),(922,16376438853),(924,114860497212369227316109332),(925,940942028867007175288410374204),(927,1720444882952634419),(928,1139534415213011140),(930,136905708183736),(931,140204711993439),(932,10330415389651463372805),(934,14020088513050473963612),(937,1013430876867526816),(938,16376438989),(939,14093884496544566927454),(940,1153061709118619873),(941,38387490413869084560539692),(942,4464580491881843671062),(946,1153054011731746992),(947,25569468520),(948,1153054011597529264),(949,13208364209916567396390),(950,23958855784),(954,9335065929974743187604),(957,17181909173),(959,136905372737720),(965,12987016787981436035104),(967,12987070831176964505632),(968,1711436584052072507),(969,1720444884831576111),(970,1720444882952527919),(971,37480832969667857997201452),(975,114859759342597481028755488),(977,13208337187768912715823),(978,841829755485587614731245502468),(980,544953148775759880),(981,1459212464192790532),(982,13134568226422474448964),(984,2515249074903823188992562502352900),(986,1720444882952659003),(989,16980287669),(990,13208413748962577801223),(991,9445872513900345000045),(992,115465402853049207104331808),(993,11806488233050628382752),(994,13577312604388730724423),(995,16510542014),(996,1720444884026376251),(998,14021056788617746849869),(1000,11806488200064138600480),(1001,7748194933777994114737284432904236),(1002,1531274456948449348),(1003,1032480380770938865661940244562),(1004,38388006895683750760775712),(1005,38386973869004024650981382),(1006,12987070831177568526368),(1009,8412688191693260423366),(1011,1148554810553671896),(1012,544988887400448032),(1013,7261894951168312449307894763348000),(1014,1468220762757849127),(1015,1878069770868924493),(1016,1441801),(1017,12544240884268098854917),(1018,14020088513050138124341),(1021,9335065929974743072916),(1028,27649843304),(1031,1121531563521794232),(1032,13134590746619634556964),(1034,9445818456959444811991),(1035,544953148775776276),(1038,15839568085),(1040,1148554810352246968),(1041,9445746397716005126337),(1042,136905708200117),(1043,1121530463808921815),(1045,1153045214564942040),(1046,1153058410180837587),(1047,544953148775776264),(1048,544971293066657824),(1049,8302034753247350751385),(1052,1153061708514320560),(1053,16509296663),(1054,1085491219751534728),(1058,972878685320454294),(1059,220455168696326),(1061,2089110),(1062,15369412756),(1063,139104596959380),(1064,96718677692073663508422681),(1068,17181909208),(1074,4464580457792821968916),(1075,1148554810553540792),(1076,9003024538846994514068),(1078,500954135271504628008950114568475656069137),(1080,14093884498193632993367),(1081,7870515798429769397531877688434732),(1083,16712106200),(1085,118752692199493),(1089,37480131907821365780660300),(1090,9445818456959310536864),(1093,16711876821),(1094,16712057063),(1095,1121530463137751224),(1096,1837521980522930254),(1097,36573843348953219870400537),(1099,1153060606586691772),(1103,9445818456959444811989),(1106,2089153),(1108,1720444884026613847),(1110,38386900045993434027507756),(1112,1585320401457225760),(1113,16980582641),(1115,191870819483724),(1116,76775681939148450454683824),(1122,1783478785128718412),(1123,1949927),(1124,3763541157889266212870),(1125,14093884498193834369086),(1126,12544848945534810628116),(1127,1697870804890583048),(1129,16711950529),(1130,4612122914324849532953),(1132,1711436585126027349),(1134,1711437685778645052),(1137,14094172729670303096935),(1138,11363649242107861999621),(1139,1387177408666705956),(1141,1819482839713095684),(1142,1531292598890307652),(1144,11363577188362316185625),(1147,1842020078028251140),(1148,14093884498193834369118),(1150,887275652884635668),(1151,8302034753247149031505),(1153,9445746397716004733073),(1158,13208337187768711503919),(1160,1012738319093439253095324467204),(1162,122113313990047287262707730),(1168,563016479982395452),(1169,1819488887564034066),(1175,93091900287288364071419924),(1182,17114316950),(1183,1783494178157273166),(1184,140204713058526),(1185,1157564208629153856),(1186,8456634470),(1189,4649011904371877314631),(1197,1387176309222187044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1884242,get4 s1884242 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1884242 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4402d812b074d 0x5ce08e83008283 0x6fa0cec6a30c19 0x136c26c86ed0d06) (w 0x90c1fb41bf80c6 0x4a40b541c183ae 0x5ae29e81928253 0xf9c0e6c48509e5)) (q (w 0x8cc07d859283c3 0x170c2648831006a 0x50c0b440fb884e 0x1efa0a1c6eb0eae) (w 0xf7c19a41f58876 0x42430542338eae 0x1d5c0fa82988213 0x16fc2d685b70d2a))) (q (q (w 0x2b427a852483eb 0x1bac0d380d30286 0x91e1ca86c90b4a 0x1a6a124c8b70585) (w 0x4820d1c3970346 0x50a090c6950d06 0x1a5421686eb01a6 0x50e1c983d681a7)) (q (w 0x9c4139801b1191 0x16c14888448037 0xb7c4a0405b8256 0x16e046805a8257) (w 0xc7c1df81e50491 0x16fc2d685c10836 0x99e02d85f28493 0x9ae1f1826b06ad)))) (q (q (q (w 0x19c11f80450999 0x170c270875d10ca 0x1a0c13b81a70852 0x1ec2148c4290b6e) (w 0x1d74432823d008a 0x170420d88b10636 0x1a5411942a18852 0x5c15042339012)) (q (w 0xa4403382770426 0x16dc34185c309c2 0x10ac2e0841b063a 0x8f40fc88828427) (w 0x1a64109423d87c6 0xa46305844d04ce 0x5de3a480a702ed 0x14f42d087ab0265))) (q (q (w 0x4ce1968177097e 0x4cc30a83851039 0x1542dc867d00ae 0x22c42e184e10426) (w 0x10ac2e0841b063a 0x1864226800104ce 0xa8c3ab861e8267 0x8f433981331106)) (q (w 0x1a0c2ec8001089a 0x106c18d831d1162 0x10ac2db86950b82 0x4430b82910c16) (w 0x14a4118413380b6 0x1a413788f7000e 0xb94124421390ca 0x84a118c42905c2))))) (q (q (q (q (w 0x17642e184c909c2 0x84e27b84290b6e 0x84c022803f1221 0x84e21485b70d06) (w 0x84c17085c70461 0x10a42db85d904d6 0x186409581328427 0x8c6173861e8257)) (q (w 0x84a095c12b0266 0x99c099812b0e8e 0x4cc118844d0002 0x16c00886170c16) (w 0x13c087412b8f76 0x1c00483468267 0x4ac043819c800f 0xaac2f7419d84ce))) (q (q (w 0x4940ae8189024a 0x214043860d0102 0x17c20c4c2670256 0x57411982138556) (w 0x644234231824a 0x10b436387950a4a 0x16dc341869501a6 0x10ac16e839503ea)) (q (w 0xed41188641095a 0x1084201819d0312 0x21404380810626 0x183200cc2670256) (w 0x49410940d38e02 0xb9c069864102ba 0xaaa069c08105be 0x18ec2f6815d024a)))) (q (q (q (w 0x16c00880d30032 0x4ac04280870102 0xc04008c7bb04ce 0x1eec0a083b5023a) (w 0x640dc80108033 0x15cc10d40118e32 0x143c28584550aa6 0xf041e2837506e6)) (q (w 0x16e12180768033 0x184a03bc09b1109 0x250c03b40d38022 0x183406982d10022) (w 0x13c407984b480ef 0x243423780ad07d2 0xb7c123861e815b 0xb4404d83250c32))) (q (q (w 0x1764250828b0d46 0x185421185b70d2a 0x183403b818f01a6 0x100c048813c80ef) (w 0x38414c409b85a2 0x22a40d384f30bbe 0x16b436481a30ed6 0x16dc2df85d90d2a)) (q (w 0x3ce0b38165072a 0x1ae069806b0be5 0x11cc0d383e10399 0x59c0b2876b0d36) (w 0x9c43de81e08257 0x170c264835504ee 0x4f62db85d90d06 0x2b427980450b01)))))) (q (q (q (q (q (w 0x1dac34d826b034e 0x59c0b2832d08e2 0x1ef402a8722815b 0x1cfc38983a3090a) (w 0x170c26484790f6a 0x16dc34a85d90d06 0x170c264873f11ca 0x4e20c4c5b70d2a)) (q (w 0x9cc347823f090a 0x164c0f180fa8273 0x1940518061068a 0x12f42d8845500e6) (w 0x69c09c805504da 0x4ac236813d06b6 0x16e433e85c30992 0x16dc34a85d90d06))) (q (q (w 0x59c0b2832d0856 0x5dc022807080c3 0x34c24e818080cb 0x15c0d3827680e3) (w 0x34c04d861e81f7 0x3ec032409b80e2 0x132427080ad00c2 0x1a0c2dc867d0b86)) (q (w 0xcb421585b70bb2 0x13ca030c42b01e6 0xf8424280190f46 0x1a343b587c9034e) (w 0xbac30c83950d92 0x1134030818905da 0x1a542e184c90022 0x16dc2ec85bf0b5a)))) (q (q (q (w 0x3cc30c40618856 0x1eec31540658856 0x643d180ae815b 0x22a43b587c9034e) (w 0x2b41ca81a30d92 0x1a54008806100ca 0x16dc2ec85bf0b5a 0x63c04d86150856)) (q (w 0x1c6403b806b00e2 0x660a080118c2e 0xfd40cb81af0381 0x100c3ba87fb07e6) (w 0x4400c804f0516 0x1afc2e7401181a6 0x18625488228033 0x1fd2032c3ef04f1))) (q (q (w 0xb14191406b86de 0x234097407185ee 0xb1c41540778052 0x26e3b687ac811b) (w 0x232056c0991205 0x2be17984a10506 0x66a069c2f502d9 0x4ae30880f38022)) (q (w 0x4a2057c0af0c21 0x4be30d81298826 0x409780110c1d 0x30430d40af815e) (w 0x75a060c60f0022 0x57405088970406 0x183c13e874105a2 0x30405784a10c22))))) (q (q (q (q (w 0x3064678428815f 0x49409cc05d0e29 0x2bc000813d8c22 0x236179808c815f) (w 0x16a032c3eb00c9 0x25c138405b8596 0x52445640978d86 0x1e4427e414182a2)) (q (w 0x2411d415d8f3e 0x1a412c82530026 0x5c1ad416d80c6 0x563de8067002a) (w 0x1cea00bc0870da9 0x19e37d85cf0eda 0x1da0c0c2150b99 0x1de02f84210d3e))) (q (q (w 0x4041f0806b0695 0x53c365406b829e 0x63e0d886108313 0x13f20cdc2c903ad) (w 0x1f1405f81a90a72 0xfda0cec8110532 0x66a0d1c2410806 0x111c0d1419b85ae)) (q (w 0x73621c82ee835f 0x11720f0c44b0381 0x17ca0f1c2610562 0xcfc0f141f58392) (w 0xc340eb41e38316 0x6be20b81ae8407 0x84e182830b03ad 0xdac180820f0c31)))) (q (q (q (w 0x1c64180420f869e 0xc1c1014215869e 0x5140a781088407 0xd243aa838e8213) (w 0x8c6027810c8437 0x182a119c1630f8d 0x74c0f041338266 0xfec10d41d383aa)) (q (w 0x80c20f827883c3 0x90413f82db035a 0x68a101c0f30c22 0x80c0eb8449083e) (w 0x186c079861105b6 0x3cc16686108347 0x21c04280e48407 0x8440fc8507078a))) (q (q (w 0x6741ba85df017a 0x106c2dc867d03ea 0x110c2df85ad0b82 0x74375890d088a) (w 0x1a5423983dd06ae 0x16dc21683950bb2 0x8aa072c36b0846 0x14e42a2854b03e2)) (q (w 0x1ca40eb81f30352 0xd5c00e80e50c2a 0x10b41ee83df0886 0x1aec0fa80f308e6) (w 0x16dc34a85d90b72 0x80c1ca836b0846 0x2143c586e681cb 0x6b410685e70432))))))) (q (q (q (q (q (q (w 0x113430a872903ae 0x1dac00e87da833b 0xba40ce86c90302 0x80c07282df05c6) (w 0xed430f83af072a 0x7d41a780f30c22 0x170420d85b70bb2 0xdac21185bf0b5a)) (q (w 0x142c0f882a481cb 0x7ec0d4853f0a8a 0x1a6c0c0876b003a 0x213c305418183ea) (w 0x1b9a0cec03d0092 0x94c15283150572 0x9140eb81f3033a 0x1ca420083f7046a))) (q (q (w 0x184422681810c2a 0x1cd412a418183ea 0x1aec20083f7046a 0x105c1b584230b72) (w 0x39422380f30c22 0x5be0b7860c8353 0x1fb41ab41f3810e 0x6740d4420386b2)) (q (w 0x80c19686150802 0x8443c5854b0a72 0x106c0fa81f3063a 0x105c22381810b82) (w 0x16fc2d6861101ca 0x16e435d85b70bb2 0xacc079836b0846 0x16e435d81810636)))) (q (q (q (w 0x170420d85b70bb2 0xdac21185bf0b5a 0x3940f98447082e 0x606079861103ea) (w 0x1240ce84050c15 0x9540048022833b 0xfdc306823510da 0x16fc2d684050d56)) (q (w 0x4c1588447082e 0x2244267811710ca 0x1aec2e184e102da 0x7cc3c5819d0b72) (w 0x3cc30881f501ca 0xdac21185c10836 0x40a004c181072e 0x7d40bd807308ce))) (q (q (w 0x5bc1cb850f0732 0x5b415980090c16 0x1e2c0c08397033a 0x1aec20d80e503e6) (w 0x170429984e10992 0xdac21185c30b72 0x26079861103ea 0x183c004818f0c2d)) (q (w 0x2630d80f30346 0xaec15e850102d5 0x3c342845d0882 0x19c06780e10b72) (w 0x21c0d285470856 0xdb40fa81110c1a 0x2430e83710c36 0x51408f81068047))))) (q (q (q (q (w 0x8e01e860b0046 0x23dc039c8c50eb9 0x9fc29e85350c22 0x62c1f182610326) (w 0xd1c1a182b1057a 0x39633e860f0b6a 0x184429a805700e5 0xaf40a3827f0326)) (q (w 0x16f422e81e307be 0x1a1407280fd00ce 0xfc307842b0b72 0xdc40118049008a) (w 0x186c004861d06da 0x183a011c1f5007a 0x86a039c0490e32 0x1854039860b0812))) (q (q (w 0x241da81f50046 0x1aec34287388047 0x2332039c4270b72 0x1cc1b785b90d76) (w 0x185438c860f0576 0x2430e861b0046 0x187a072c61b084e 0x185c35c811311c6)) (q (w 0x2142045c08b023e 0x22c04e860b02c6 0xccc26680550c22 0x1a40298013000e) (w 0x19f434a85ad00c6 0x16dc2df853309c2 0x21c21585c30b72 0x3941b6837103ea)))) (q (q (q (w 0x186c004861d0046 0x179c07480b4800f 0x2600f80070c1a 0x374004808510c9) (w 0xdb40fa80070c1a 0x30430d802301ca 0x3941b681f501ba 0x1c306861b0046)) (q (w 0x2cc01380ee800f 0x10442174009816e 0x15609480068047 0xed4003812d0011) (w 0xfd40e0400780aa 0x1c46986128013 0x1244104836080ab 0x103c0038613076a))) (q (q (w 0x1314158832e80c7 0x8243078049029e 0x1be41b086b30c16 0x103c02a81f50c1a) (w 0xed4003861300c6 0x18c049861c80c7 0x184c14980070c26 0x18e207835f000e)) (q (w 0xe5421e80ff0781 0x184a045c37106ce 0x2ca049c3ff10ce 0x187c05bc08b01b6) (w 0xffc09a81090126 0x185c02a860d000e 0x1f22049c61d00c6 0x454279869502c6)))))) (q (q (q (q (q (w 0x742e48413025a 0x1a6c2de80cd01c2 0xe5421e85950116 0x18c30b836705e2) (w 0x7602a860d029e 0x10cc308800b0c1d 0x4b4248840d0e12 0x187c031861706ce)) (q (w 0x2e0038613003a 0x124400583ed0eb1 0x182c00e861f081a 0x187400386130126) (w 0x5140a781328017 0x2c0f08614803b 0x1c309804d076a 0x13610d81b88017))) (q (q (w 0x212a02ac1b90812 0x93c22e405d80ba 0x38c041818280c7 0x24e08f81388117) (w 0x186c1b581b10c2d 0x65c00440c18016 0xa2c130826303fa 0x22c2f3809f05a6)) (q (w 0x170c29981590c1a 0x13c08781450846 0x154002860f0816 0x24c30880f3076a) (w 0x184c0fa800b0c36 0xfcc4344009800e 0x102c02782d30012 0x3cc02a80050c1e)))) (q (q (q (w 0x184c1da80930c22 0x26005861b000e 0x16c0eb82250ae1 0xac03d811b00fe) (w 0x1064169809f00fa 0x14cc0a7808b0bce 0x1c309860d02c2 0x182c0fa84270b86)) (q (w 0x186c079861d0012 0xddc4a5402b8016 0x116422b8275053e 0x1a141f083e70d1e) (w 0x11a42db86830b72 0x10640b8811b00a6 0x18743068427029e 0x186c004860b01e6))) (q (q (w 0x183a027c0070016 0x40401e80490056 0x13240a78171009e 0x18340fa84270b86) (w 0x2430580f30c3a 0x4da015c00b0c36 0x26415883b50956 0x14cc04585e70c26)) (q (w 0x187c2dc86850ac2 0x18340a780070056 0x18740fa84270b86 0x186c004860b01e6) (w 0xedc361404f8016 0x183c056800505be 0x158422b82b1009e 0xac30f84ab087a))))) (q (q (q (q (w 0x1a1434a808b0bce 0x170c2dc85b70a66 0x18340fa814f084e 0x182c0038613076a) (w 0x186c079861d0012 0xfac01d402b8016 0xed41b5804d0c2e 0x207201dc00b0c36)) (q (w 0x16f422b861506de 0x10f421285b90d0a 0x14307861d0c3e 0x2c30d80f30076) (w 0x185c156802a809b 0x1e4c47f86b6809f 0x23e40ee82df115a 0x284169804f072a))) (q (q (w 0x54c0a586950b5a 0x109402685b70b7e 0x10f401d80050c1e 0x182c00386130c3e) (w 0x186c079861d0012 0x75a004c02b0016 0x2201dc2cf058a 0x1842004c02b114a)) (q (w 0x136004802b80ba 0x185a027c0090279 0x107c11980591196 0x30421285b70d2a) (w 0xed430f80090c22 0x136005861b009a 0x8bc04c82d90ea5 0x1c30985730bce)))) (q (q (q (w 0x2430880c10c1a 0x2c30d804f03ea 0x8ca003c04d0c3a 0x243088007083e) (w 0x10402384bc800f 0xff4169825e8013 0x13601f84b48017 0x13e196890d0fd5)) (q (w 0x222a02ac0070c31 0x103c3a24059851e 0x1761f085bc80b7 0x20c203dc28d1115) (w 0x39a03fc0c90186 0x12f428380570042 0x5fc06784ff017a 0xcf433240218306))) (q (q (w 0x1324342810500d6 0x1b3c2e185b90316 0x1243378005084e 0x1a140354093829e) (w 0x1ae2e185b90992 0x1fa204fc2870d61 0x1f62050c2bb0f9a 0xbc436440ad85ce)) (q (w 0x32617386a68183 0x1af2066c3670f59 0x21da06ec2bb046e 0x2143d440e187f6) (w 0x38e21e86a4810b 0x1a02072c4070699 0x3c39240e988fa 0x1cea007c25104a6)))))))) (q (q (q (q (q (q (q (w 0x1c8a077c67d0d0a 0x3f619687a3002a 0x482026c0450099 0x1c08e40ff85ce) (w 0x1cb2083c61d0207 0x186c084c6a11076 0xd241e481a10ef6 0x18443078361020e)) (q (w 0xe4c0038619128a 0x102420e834f118e 0x802088c1b10e32 0x5f2089c239056e) (w 0x40208ac0c30da6 0x176c1f484c9049a 0x140423b80f10bc6 0xe841d281ff0a22))) (q (q (w 0x16842ce85090d42 0x10f408a837f0b36 0x45615f82b7029e 0x53c08a801911b9) (w 0x4560a7843d0d4a 0x117406781df0dc5 0x1e7c3c8818302fe 0x1c10e86188237)) (q (w 0x125401d8320823b 0x1c30c82fb045a 0x47e13f8241061e 0x74090c40b0c15) (w 0x184c099c1a510a2 0x14cc0d7861d023e 0x185c10a84290b86 0x1c2a08fc469023a)))) (q (q (q (w 0x18340b1856d0102 0x4d60038619092a 0x7600e814f0241 0x184c116828b026a) (w 0x1844079861d0266 0x10a42e18533023e 0x1c30c8163042a 0x11a408e86170c1a)) (q (w 0x6b407440f383ea 0xa0c190819b075a 0x186424a822d05f6 0xf3c1a640e9800e) (w 0x8dc1808409021e 0xc0407e411f800a 0x11c08784090c2a 0x7dc0b6803d0082))) (q (q (w 0xaec3ee878f0142 0x3a43098017010e 0x544305811f0c22 0x13840a28149029e) (w 0x16e434286bb0b86 0x170420d85b70bb2 0x11a408e8617084e 0x5d441c819a8083)) (q (w 0x20c30985e7092a 0x5f40bf80db010e 0x109c2e185330082 0x1834003861902c6) (w 0x106079860f03ea 0xaa041c00702e5 0x183c020861d0002 0x35c361402b81e6))))) (q (q (q (q (w 0x1c4a240418cea 0x35e0db80548143 0x9ea079c40b0461 0x112c06940fd85fa) (w 0x2e146800a81a7 0x1aa00ac3690029 0x109c024811f91fa 0x47e08f84268243)) (q (w 0x19c4049845f0c81 0x108400083a90c62 0x24e02a81f50222 0x424088c0010c39) (w 0x107446381a10726 0x182049c0930a9a 0xb7c175800f0562 0x1c943674109846e))) (q (q (w 0x342001c0030072 0x20ca01cc923027e 0x167c3ea40d1852a 0x72c15b892111b2) (w 0x16e434286bb046e 0xac40684135884e 0xc01c80f481a3 0x168c31d85b10242)) (q (w 0x142c28781090a22 0x114400d81cf0a96 0x14cc35d86830d2a 0x170c2dc85b70e62) (w 0x8dc3358427087a 0xcc402a822d076a 0xe60fa829d0126 0x14243ad814110e5)))) (q (q (q (w 0x16e434280cb0746 0xd2a065c50f084e 0x22e207ac84d079e 0xdbc07a85e901da) (w 0x32c0a880df11ba 0x1cc419883b50242 0x1a142e18533087a 0x1a5422885b90d76)) (q (w 0x8dc21385b70d06 0x5141b788dc826f 0x1832018c03101ea 0x1541168109026e) (w 0x7d401c81d50126 0x16dc341869508a2 0x16e435d843d0e62 0x8dc198829d084e))) (q (q (w 0x25604a86c281eb 0x16dc341869501ea 0xe411b8005084e 0xe6000861d0c3e) (w 0x112c17a802b08fd 0xe424a841901a6 0xb7c030403980aa 0xbe076802e80c3)) (q (w 0x1202069c0930c2d 0x83c45281d70056 0xe402a861f0606 0x187a01cc00501a6) (w 0xe602a8039092a 0xbc0a880df0bd1 0x48404881370196 0x14cc2348093045a)))))) (q (q (q (q (q (w 0x10f439884510b86 0xcc402a83b5026a 0x16e435d86850062 0x16dc3418695012a) (w 0x8dc0888039084e 0xd72017c60d000a 0x69c0c4872d07ca 0x1ab40258043018e)) (q (w 0x45408f87f508e2 0xbc2fb85f50196 0x11442ec8095039e 0x1cc42db86830d2a) (w 0xcc402a83b5026a 0x8dc00286bb0062 0x109c2dc8685087a 0x18a2017c1110072))) (q (q (w 0xbc300863b0242 0x1aec04982370062 0xe421385b90d0a 0x25400d402f8222) (w 0x1a54228802f0212 0x16dc39886bb0d06 0x109c21e81350b72 0xed411b80050072)) (q (w 0x4441988055045a 0x9c40d080aa8037 0x1a0c00d8055046e 0x342017c4270b6e) (w 0xb7c00d8055045a 0x9440c581da8063 0x16e435d802f0062 0x6c02a8237084e)))) (q (q (q (w 0x1f52017c37d0037 0xadc46c81350672 0x16e434286bb000a 0x1f5c0074031884e) (w 0xe63878686801f 0x187404b819b00c1 0x8dc00080eb02b6 0x1a54341802f045a)) (q (w 0x15425484270b6e 0x3e35d800e8087 0x23743fa81490a05 0x23c448a404b887a) (w 0x114c1bf80c3018e 0x166c1f480030096 0x24fc284850f0a22 0x170c26485330c72))) (q (q (w 0x10f4398800f0d0a 0x16dc34a868308a2 0x8dc21385b90062 0x6443674003800a) (w 0x9402b88f703e2 0xc422887ef039e 0xbc02a83b5046e 0x1a5434185b903ea)) (q (w 0x430e84270b6e 0x3c0018662801f 0x1541da80010086 0x7d4017834f0036) (w 0x2092001c02f023a 0xa7c22c400f8822 0x10f43a6401b887e 0xbe0fd8156804b))))) (q (q (q (q (w 0x3fa018c14f1061 0x10e26c84e10b12 0x26a025c1230869 0xb9c020406186d2) (w 0x24e24a889e8083 0xa5a04ac0b10ed1 0x25441e40978946 0x209a04ac1e903de)) (q (w 0xdc35e409b87f6 0x1d6c27182390226 0x15fc0a4815108aa 0xc6c2c2872b0442) (w 0x14cc3e14037887a 0x2ae3e986e30bc6 0x14ac298841b01fd 0x34603f88dc8197))) (q (q (w 0xc7a04ec1630139 0xad438e40d38236 0x3b624e870481bf 0x1e9207ac0871061) (w 0x372084c2bb0fe6 0x23141a940dd85ce 0x1d9c46e4113839e 0x46e0248516822b)) (q (w 0x41206bc12501ad 0x47e0a988dd018e 0x182a054c0a90d25 0xf2c05c41218262) (w 0x17e205cc12d0652 0x2e4070407780ee 0x4c602486928173 0x1fd209ac3e10fe9)))) (q (q (q (w 0x2e402a41378d6a 0x54428040b9918e 0xf7c09b8100827b 0x40209bc14f07ce) (w 0x13242e98135826a 0x4fe0a7855f0dea 0x4b402a877f0c25 0xc6c34480de8283)) (q (w 0xb9c438804101fe 0x106c2e48695087a 0xcdc1b040df8ba6 0x3fe207812d086e) (w 0x18d4349859110e1 0x51e46a80490c82 0xb62bf85db0059 0x15407f84a50c19))) (q (q (w 0x48c20781188297 0xf406486108233 0x183c03682bb00a6 0x223c02d861d0232) (w 0x125c0a084210246 0x19d202dc05501fe 0x1b617388510da2 0x86022803f0041)) (q (w 0x1a40df80130069 0x2ac06580430042 0x1bb4036816702ca 0x16141bd82b5005a) (w 0xb9c043868901be 0x10f432180770c8e 0x131c1394013829e 0xaec11b84cb04a6))))))) (q (q (q (q (q (q (w 0x17ec14481268043 0xb9c010402d8842 0x173c34186c5005a 0xaec46a84590b92) (w 0x187421e814f0026 0xed405c834f0362 0x15407f84970282 0x55402d860b0296)) (q (w 0x51c0094021881e 0xe4c0fa81b10c3a 0xffc1fe888d0c16 0x2e41a7814b0042) (w 0x129424b8141076a 0x4e02a80ff091e 0x472010c3ff0095 0x79c02a40138026))) (q (q (w 0x431a402d8276 0x31422b40018c66 0x66c190404382a6 0xa4c0c3822d0446) (w 0xc0c226840d0922 0x12e02a81790c3a 0x9c300808b0bd9 0xffc43b40298052)) (q (w 0x402034c60b00b7 0x1bb434280ef00c6 0x118403c888480c7 0x1ba036c2d104c6) (w 0xfc41f9806d0366 0x4c1fc86b1085e 0x1b625182930efe 0x71405883b30ec9)))) (q (q (q (w 0x1dfc02580130366 0xa4c02a84a3104e 0x714058876480df 0x1bc03bc2070416) (w 0x15425182930efe 0x1f8c386868680df 0x2c441e4079845a 0xecc11683d90072)) (q (w 0x4c03b806f07f6 0x1b43bf82930946 0x16ba036c04b00aa 0xb4301806f825a) (w 0x18a016c293000e 0x1761b8868500ba 0x14b4045839f0be1 0x193c1b3814f00ba))) (q (q (w 0x199430e860b0cda 0x842d780d50e8a 0x1904209812d01c2 0x234c02580130cd6) (w 0x71a010c02d0526 0x264117832304ae 0xefa014c0290bda 0x3041b380cd10f6)) (q (w 0x173c22d8029072a 0x16f40458137027e 0x16ac21e804906e2 0xa4c30c814f0a5a) (w 0x25419040298026 0x128c2d7822d00f2 0x1c1a031c2930026 0x4140808457067e))))) (q (q (q (q (w 0xa437686bb0d0a 0x18540a7843d0092 0x21dc30e83fb00c6 0x84149806d0096) (w 0xa4c03681ab005a 0x126401180008053 0x3e4125400187f2 0x204406680250047)) (q (w 0x165c33e868500ba 0x18d403281a10d36 0xdc41b388590066 0x70c1fd8639065a) (w 0x4c31d863d072a 0xa4c000861d087a 0x1b4014806f11a6 0xa4c03480210526))) (q (q (w 0x96149805a8003 0x35430e814f016d 0x182c0098649025a 0x964698633004a) (w 0x192c01280e10c8d 0x4149806f0526 0x1832000c07b0042 0xaec12840218252)) (q (w 0xb541574025846e 0x170c26483e507c6 0xa602485b90d76 0x1a6a016c0d108a9) (w 0xce0d081b50286 0x1612025c10d0c15 0xc4202dc43f056a 0x123c2ee405d891e)))) (q (q (q (w 0x2fc4ad4063881a 0x53403f81830fea 0x1b6085860a80d3 0x182a037c1230c15) (w 0x3dc0284077821e 0x1e633f860a80a3 0x182a03dc3ff0c15 0x1be4305407f8812)) (q (w 0x256079860a8117 0x4f2007c00f0c15 0x1a1409a40998292 0x130c2dc40ab8dda) (w 0x12a407587688163 0x2e63e086e2816f 0x1d205fc1cd062d 0x2142f340198032))) (q (q (w 0x1a1401640758be6 0x170c299817f0b72 0x125417f402d884e 0x30c3e180b8810b) (w 0x36441882bd056a 0x53c2b087f5010e 0x1a542e18533087a 0x109c2e0841b0b6e)) (q (w 0xb8c15a831a8173 0x31604081168183 0x1324024892f0235 0xf403b40c98b86) (w 0x11c00488ea80ef 0x11e22982588013 0x19e2065c2bb00e5 0x34a066c6bb0d0a)))))) (q (q (q (q (q (w 0x16e434285c30a66 0x1f42068c5c10836 0x73c01680990f26 0x22410b80c10a1e) (w 0x1a542e18533087a 0x109c2e0841b0b6e 0x960128110805b 0x89a044c3b307a5)) (q (w 0xb6c307819d018a 0x15424e809f0c36 0xbcc17c81d68133 0x3b417d8088818b) (w 0x1a6a044c1d1093a 0x1f0c05f875b005e 0x1254040861f087a 0x23b417e88150646))) (q (q (w 0xd0406380890c3a 0x19f42ec8695054e 0x16e42db85330d76 0x2dc30684290b86) (w 0x8b414183130316 0x7a40ec8615065a 0x183c30b819f03d6 0x1540c7830101fa)) (q (w 0xbec1d9402f84d2 0x128c04f80390642 0x7440f4802f0c36 0x3f4134818f033e) (w 0xbe02a822d0506 0xd241e9870d00c9 0xc84158801906de 0x19603c83488073)))) (q (q (q (w 0x57c00c855d06de 0x187c01c84a90c1a 0x1874062861b01d2 0xbc08181990136) (w 0xa0c11681f50c1e 0x9a402a818f01fa 0x1c641c880b6805f 0xe60cb8055015e)) (q (w 0xa2c03881fd03ad 0x186c07182b10122 0x7402a822d0002 0x1c60cb80390c1a) (w 0x1f9c042802b0c35 0xe402a825d0076 0xbd40eb402b8516 0x154015809307b6))) (q (q (w 0x186a015c28b032e 0x12740088403043e 0xac30f80710c3a 0xbc30880550516) (w 0xc000861a8057 0xbc308802b0c1e 0x187446a808a8057 0xf4c1d9840d0d22)) (q (w 0x7d402a802b0c26 0xbe094860d0026 0xdc173800f0c21 0x187430f82bb11aa) (w 0x21c0178497091e 0x4a40fa86170c1a 0x183c01586130026 0x7640e880550452))))) (q (q (q (q (w 0x3e0cf81eb03d2 0x543cb80090211 0x484306808703f2 0x1aec2e184e1065a) (w 0x106c2db85d90b72 0x2606384230b82 0xaec04081f90f2d 0x1240a2825900fa)) (q (w 0x31c004889300a2 0x106c37e82a70f5a 0x170435d867d0bb2 0xcb421185b90b6e) (w 0x7d430b830100be 0x62c0038055031e 0x7b40f481d90c2a 0x184c007861b033e))) (q (q (w 0x92004c60f0056 0xac309818b0d9a 0x24007861b0c1e 0x151c0a285b28013) (w 0x36c075860d010e 0x814015861300aa 0x1841b7800900aa 0x3e30a818b0c2e)) (q (w 0x166c17187b50975 0x1fa2009c3810f2e 0x7e400981df03ca 0x127c3068087009e) (w 0x14cc0038055001e 0x16dc34a85d90b86 0x31c19685c10836 0x109c2dc867d054e)))) (q (q (q (w 0x18740c5861700c2 0xac309861f0c2a 0x18743088009035e 0x63c041400f831e) (w 0xc02007c61d001e 0x6c02d4013831e 0x39c283850b0037 0x21c027801d0a8e)) (q (w 0x16e434285c30a66 0x9621185b70bb2 0x187c20b821304f1 0x9406d802d0066) (w 0x21c00e81f90a8e 0x65c13f80d70c1a 0x1eb4063836f06f2 0x19f42ec841b054e))) (q (q (w 0x108c2dc85b70b82 0x4c0c78617065a 0x62c0038055001e 0x90430a802b0c26) (w 0x22007c0090c22 0x1844007861b0502 0x3043e9400f83ea 0x9621e82e70f82)) (q (w 0x20ba016c0531279 0x9430f802d0fe2 0x36c06180cf06f2 0x4cc07a806702c6) (w 0x35c3068087003a 0x170429986950836 0x187421185c30b6e 0x2430a818b0022))))))))) (q (q (q (q (q (q (w 0x3c015861303ea 0x9602c80088023 0x186a008c0110c36 0x187c08e830100c6) (w 0x294180402d80aa 0x4401680250c36 0xac3098009001e 0x2ca007c7190013)) (q (w 0x46194812d07a2 0xf4024806f0095 0x10f41fd81f50e5e 0xac309860f0576) (w 0x15400483ab0c3a 0x964024807e804b 0x16e41b786bb0692 0x186c0fa84270032))) (q (q (w 0x3c30782bb004a 0x187401586130316 0x3e02a80090756 0x9641b7804900c9) (w 0xaec2dc86bb019a 0x854107860f084e 0x187401586130316 0x2405080550756)) (q (w 0x1ba012c00f03ea 0x183c094860d11aa 0xeac30e802b0c26 0x3c30f882103ea) (w 0x24012861b00aa 0x1aa40b1805c805b 0x4a43068087003a 0x96c0c683f70876)))) (q (q (q (w 0xd241b7802d03a6 0x103424783fb085e 0x187c0fa80250c36 0x1541d5861d001e) (w 0x3e004802b0c26 0x241fd80110691 0x51403b401180aa 0xaec35d855704b2)) (q (w 0x96402481f4803b 0x16e435d801d004b 0x2200ec2bb0846 0x1aec012402d820e) (w 0x74211807f0b72 0x62c307802d0576 0x186c007802b0c26 0x2438c80090022))) (q (q (w 0x36c04e80168013 0x45c029801f016a 0x992007c087102e 0xf40ce860f0806) (w 0x6b404c81d68023 0x20f404681bd003e 0x184c24e8283045a 0x186c0098011001e)) (q (w 0x240068055013e 0x18340fa861d04d2 0x4ac459861a801b 0x3630e8055001a) (w 0x7c008802700e9 0x17c0758009016a 0x4a430d81f50256 0x34057861300aa))))) (q (q (q (q (w 0x4c4088400d8c3a 0x4606e8110801f 0x36200bc14f0155 0x2a4088401d887a) (w 0x561968014803f 0x2052012c07f0699 0xac4035860d0952 0x1cc15d8613018a)) (q (w 0xfec30d804906de 0x340e485f3069a 0x154004834b070e 0xd341fd861b084e) (w 0x9a400940278012 0xae01384290027 0x32419f80471125 0xb62dc86bb0092))) (q (q (w 0x10f400c80230229 0x32c30980e90c3e 0x19f401683430682 0x4c01585b90052) (w 0x7242f98049001a 0x8200cc0270c2a 0x7242f9800d11aa 0x128c14288588043)) (q (w 0x186c02a80210c26 0xa0430740198032 0x35c30640218032 0x109c2dd80b88047) (w 0xfc15e8720804f 0x7e40bb803501a2 0x47430b832d002a 0x1a142ec841b0036)))) (q (q (q (w 0x33c27084c90cfa 0x170c2dc85b70b82 0x4c2158547034a 0x53c01380e50c2a) (w 0x340048023010e 0x8430d80190c1e 0x184a009c1c90be6 0x64307801301fa)) (q (w 0x6619580548027 0x860a780b1084d 0xff4251882d0015 0x152005c00900aa) (w 0x3ec2d34023910a 0x11444568309006a 0x8c24a861f003a 0x7941f380f10122))) (q (q (w 0x40408280c7089e 0x132400b86830d2a 0x170c2dc85b70a66 0x2c30d8021084e) (w 0x53c1698261007a 0x15400380190c1a 0x340e485f30012 0x2e14580130c22)) (q (w 0x2f402b868f0085 0x1a0c0b48523009a 0xb9c33a8041087a 0x47c0ca40178d2a) (w 0x170c26488e7002e 0x16dc34a86750082 0x187c2dc868505ce 0x184c213860d114a)))))) (q (q (q (q (w 0x17cc00986110016 0x1a3a00bc00d0392 0x662a8854900ae 0x9841eb81bb0175) (w 0xdbc19d8019007a 0x51407188dd0562 0x28c0538125030a 0x15407580e50c2a)) (q (w 0x1a0c2e184c90012 0x58c43883930082 0x23c2db86950cea 0x187c2dc868505ce) (w 0x4c3088427114a 0x17cc0058613001a 0x4bc30680170392 0xaf408940178c1a))) (q (q (w 0x12fc283815d01ce 0x11401f804d096e 0x21c0a7801b006a 0x28200cc851019e) (w 0x39430a8019002a 0x1a142ec841b00d2 0x170429984e10992 0xc42e185b90b6e)) (q (w 0x16430d8427004e 0x340038017010e 0x17cc00586130012 0x1e00986110392) (w 0x183446a80970c25 0x183c02a800d0252 0x2e0e485f3000e 0xc30986cd001d)))) (q (q (q (w 0x4c30881c90be6 0x186a003c0070c1e 0x1b2003c0070016 0x44056803d028a) (w 0x1ec037829b0c3e 0x15400682bb000e 0x184c094860d010e 0x60e485f30002)) (q (w 0x4307806f0129 0x203a000c0070c36 0x1044003807b00de 0x630d80010c22) (w 0x2e00382a90271 0x2600380090049 0x170435d801f0239 0xda430b84270b72))) (q (w 0xc30980090c2a 0x40e485f3000a 0x252000c00b0c22 0x430780070552) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h78 h79 h81 h91 h100 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u84 := (R u81 (R Z3982 u20 20) 81)
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1884242 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u37 Z1973 37),(R u121 Z2977 121),Z3933⟩,⟨Z777,Z2252,Z3261,Z777⟩,⟨(R (R Z1311 u28 28) u58 58),(R u79 Z2417 79),Z3525,(R (R Z1311 u28 28) u58 58)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z2777 u53 53),Z3760,(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨Z146,(R u100 Z2044 100),Z3052,Z4035⟩,⟨(R u78 Z819 78),(R u37 Z2281 37),Z3306,(R u78 Z819 78)⟩,⟨(R u91 Z1423 91),Z2482,Z3604,(R u91 Z1423 91)⟩,⟨Z1765,Z2823,Z3817,Z1765⟩⟩,⟨⟨Z463,(R u121 Z2093 121),(R u57 Z3112 57),Z4078⟩,⟨(R u21 Z1078 21),(R Z2353 u14 14),Z3328,(R u21 Z1078 21)⟩,⟨(R u21 Z1458 21),(R Z2562 u58 58),Z3645,(R u21 Z1458 21)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z2881 u64 64),Z3863,(R (R u100 Z1867 100) u116 116)⟩⟩,⟨⟨Z566,Z2165,Z3207,Z4144⟩,⟨Z1197,Z2383,Z3439,Z1197⟩,⟨(R (R Z1548 u86 86) u93 93),(R (R (R Z2644 u83 83) u113 113) u116 116),Z3716,(R (R Z1548 u86 86) u93 93)⟩,⟨(R u37 Z1910 37),(R u57 Z2925 57),Z3885,(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z1996 101),(R u121 Z2981 121),Z3939⟩,⟨Z797,(R u100 Z2258 100),Z3292,Z797⟩,⟨(R (R Z1336 u82 82) u89 89),(R u79 Z2424 79),Z3553,(R (R Z1336 u82 82) u89 89)⟩,⟨Z1658,Z2793,Z3764,Z1658⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R u100 Z2049 100),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4043⟩,⟨(R (R Z904 u17 17) u20 20),Z2299,Z3310,(R (R Z904 u17 17) u20 20)⟩,⟨(R u91 Z1427 91),Z2486,Z3613,(R u91 Z1427 91)⟩,⟨(R (R Z1787 u33 33) u36 36),Z2837,Z3826,(R (R Z1787 u33 33) u36 36)⟩⟩,⟨⟨Z475,Z2117,(R u121 Z3137 121),Z4117⟩,⟨(R u21 Z1085 21),(R u78 Z2359 78),Z3339,(R u21 Z1085 21)⟩,⟨Z1504,(R (R (R Z2589 u82 82) u113 113) u116 116),Z3663,Z1504⟩,⟨(R u37 Z1873 37),Z2887,Z3873,(R u37 Z1873 37)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z2170,Z3211,Z4152⟩,⟨(R u84 Z1225 84),Z2390,Z3491,(R u84 Z1225 84)⟩,⟨(R (R Z1574 u15 15) u27 27),Z2649,Z3722,(R (R Z1574 u15 15) u27 27)⟩,⟨(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3901,(R u101 Z1936 101)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2019,(R u121 Z3028 121),(R u81 Z3998 81)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z2264 100),Z3296,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u91 Z1377 91),(R u79 Z2428 79),Z3561,(R u91 Z1377 91)⟩,⟨Z1732,(R (R Z2804 u86 86) u117 117),Z3778,Z1732⟩⟩,⟨⟨Z376,(R u100 Z2056 100),(R Z3100 u116 116),Z4049⟩,⟨(R u84 Z1032 84),Z2329,Z3317,(R u84 Z1032 84)⟩,⟨(R u84 Z1431 84),Z2541,Z3618,(R u84 Z1431 84)⟩,⟨(R u100 Z1799 100),(R (R Z2856 u87 87) u117 117),Z3833,(R u100 Z1799 100)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z2138 u44 44) u58 58),Z3167,Z4130⟩,⟨(R u21 Z1133 21),Z2367,Z3399,(R u21 Z1133 21)⟩,⟨Z1515,Z2600,Z3670,Z1515⟩,⟨(R u101 Z1889 101),Z2900,Z3877,(R u101 Z1889 101)⟩⟩,⟨⟨Z616,(R (R Z2191 u44 44) u59 59),Z3231,Z4167⟩,⟨(R u57 Z1242 57),(R Z2406 u15 15),Z3500,(R u57 Z1242 57)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z2764,Z3746,(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u101 Z1941 101),(R u121 Z2935 121),Z3917,(R u101 Z1941 101)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2031,(R u121 (R u91 Z3038 91) 121),(R u81 Z4010 81)⟩,⟨(R u79 Z812 79),(R u100 Z2269 100),Z3302,(R u79 Z812 79)⟩,⟨(R u91 (R (R Z1391 u83 83) u89 89) 91),(R (R Z2456 u44 44) u64 64),Z3568,(R u91 (R (R Z1391 u83 83) u89 89) 91)⟩,⟨(R u100 Z1750 100),Z2813,Z3789,(R u100 Z1750 100)⟩⟩,⟨⟨(R u1 Z414 1),(R u57 Z2070 57),(R Z3104 u116 116),Z4071⟩,⟨(R (R u84 (R Z1040 u83 83) 84) u116 116),Z2340,Z3322,(R (R u84 (R Z1040 u83 83) 84) u116 116)⟩,⟨(R u84 Z1438 84),Z2553,Z3635,(R u84 Z1438 84)⟩,⟨(R u100 Z1859 100),Z2862,Z3859,(R u100 Z1859 100)⟩⟩,⟨⟨(R (R Z533 u15 15) u27 27),(R (R Z2143 u44 44) u58 58),(R (R Z3181 u58 58) u64 64),Z4138⟩,⟨Z1154,(R u78 Z2371 78),Z3432,Z1154⟩,⟨(R u78 Z1538 78),(R Z2616 u59 59),Z3710,(R u78 Z1538 78)⟩,⟨Z1905,(R Z2910 u116 116),Z3881,Z1905⟩⟩,⟨⟨(R u78 Z709 78),Z2217,(R (R Z3236 u59 59) u64 64),(R u78 Z709 78)⟩,⟨Z1293,Z2413,Z3517,Z1293⟩,⟨Z1614,Z2770,Z3756,Z1614⟩,⟨(R u37 Z1961 37),(R u121 Z2973 121),Z3929,(R u37 Z1961 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u101 Z1986 101),(R u121 Z2978 121),Z3936⟩,⟨Z794,(R u100 Z2254 100),Z3262,Z794⟩,⟨(R (R Z1312 u28 28) u58 58),(R u79 Z2418 79),Z3534,(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z2778 u53 53),Z3761,(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z2045,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4039⟩,⟨Z901,(R u37 Z2284 37),Z3307,Z901⟩,⟨(R u91 Z1424 91),Z2483,Z3608,(R u91 Z1424 91)⟩,⟨Z1782,Z2824,Z3820,Z1782⟩⟩,⟨⟨Z469,(R u121 Z2096 121),(R u57 Z3117 57),Z4114⟩,⟨(R u21 Z1080 21),(R Z2354 u14 14),Z3331,(R u21 Z1080 21)⟩,⟨(R u21 Z1462 21),(R Z2563 u58 58),Z3649,(R u21 Z1462 21)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z2883 u64 64),Z3864,(R (R u100 Z1868 100) u116 116)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z2166,Z3208,Z4146⟩,⟨Z1202,Z2385,Z3447,Z1202⟩,⟨Z1553,(R (R Z2645 u83 83) u116 116),Z3718,Z1553⟩,⟨(R u37 Z1911 37),(R u57 Z2926 57),Z3886,(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u101 Z1998 101),(R u121 Z2982 121),(R u81 Z3984 81)⟩,⟨(R (R Z801 u14 14) u15 15),(R u100 Z2260 100),Z3293,(R (R Z801 u14 14) u15 15)⟩,⟨(R Z1337 u89 89),Z2425,Z3555,(R Z1337 u89 89)⟩,⟨Z1712,Z2796,Z3769,Z1712⟩⟩,⟨⟨(R u78 Z288 78),Z2051,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4046⟩,⟨(R (R Z906 u17 17) u20 20),(R u101 Z2304 101),Z3312,(R (R Z906 u17 17) u20 20)⟩,⟨(R u91 (R u84 Z1428 84) 91),Z2487,Z3614,(R u91 (R u84 Z1428 84) 91)⟩,⟨(R (R Z1788 u33 33) u36 36),Z2838,Z3827,(R (R Z1788 u33 33) u36 36)⟩⟩,⟨⟨Z479,Z2122,(R u121 Z3143 121),Z4120⟩,⟨Z1102,(R u78 Z2362 78),Z3341,Z1102⟩,⟨Z1507,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3665,Z1507⟩,⟨(R u37 Z1875 37),Z2894,Z3874,(R u37 Z1875 37)⟩⟩,⟨⟨Z612,Z2181,Z3225,Z4153⟩,⟨(R u84 Z1226 84),Z2394,Z3495,(R u84 Z1226 84)⟩,⟨(R u91 (R u79 Z1585 79) 91),Z2652,Z3724,(R u91 (R u79 Z1585 79) 91)⟩,⟨(R u101 Z1937 101),(R u121 Z2930 121),Z3903,(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2020,(R u121 (R u91 Z3029 91) 121),(R u81 Z4000 81)⟩,⟨(R u79 Z808 79),(R u100 Z2266 100),Z3297,(R u79 Z808 79)⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2435,Z3563,(R u91 (R (R Z1388 u83 83) u89 89) 91)⟩,⟨(R (R Z1734 u33 33) u36 36),Z2806,Z3780,(R (R Z1734 u33 33) u36 36)⟩⟩,⟨⟨Z404,Z2057,Z3101,Z4068⟩,⟨(R (R u84 (R (R Z1037 u82 82) u83 83) 84) u116 116),Z2330,Z3318,(R (R u84 (R (R Z1037 u82 82) u83 83) 84) u116 116)⟩,⟨(R u84 Z1434 84),Z2547,Z3619,(R u84 Z1434 84)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z2858 u87 87) u117 117),Z3835,(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨Z512,(R (R Z2140 u44 44) u58 58),Z3178,Z4133⟩,⟨(R u21 Z1140 21),(R u78 Z2368 78),Z3425,(R u21 Z1140 21)⟩,⟨Z1518,Z2606,Z3690,Z1518⟩,⟨(R u101 Z1891 101),(R Z2906 u116 116),Z3878,(R u101 Z1891 101)⟩⟩,⟨⟨Z617,(R (R Z2193 u44 44) u59 59),(R (R Z3232 u59 59) u64 64),Z617⟩,⟨(R u57 Z1245 57),Z2409,Z3501,(R u57 Z1245 57)⟩,⟨Z1606,Z2765,Z3747,Z1606⟩,⟨Z1958,(R u121 Z2937 121),(R u81 Z3921 81),Z1958⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z2033 u36 36),(R u121 Z3039 121),(R u81 Z4012 81)⟩,⟨(R u79 Z813 79),Z2272,Z3303,(R u79 Z813 79)⟩,⟨(R u91 (R (R Z1393 u83 83) u89 89) 91),(R (R Z2458 u44 44) u64 64),Z3569,(R u91 (R (R Z1393 u83 83) u89 89) 91)⟩,⟨(R u100 Z1752 100),Z2814,Z3810,(R u100 Z1752 100)⟩⟩,⟨⟨(R u1 Z420 1),(R u57 Z2074 57),Z3105,Z4072⟩,⟨(R (R u84 (R Z1041 u82 82) 84) u116 116),Z2341,Z3323,(R (R u84 (R Z1041 u82 82) 84) u116 116)⟩,⟨(R u84 Z1440 84),Z2554,Z3639,(R u84 Z1440 84)⟩,⟨(R u100 Z1862 100),Z2866,Z3860,(R u100 Z1862 100)⟩⟩,⟨⟨(R u91 (R u79 Z544 79) 91),Z2145,(R Z3183 u58 58),Z4139⟩,⟨Z1182,Z2372,Z3433,Z1182⟩,⟨Z1539,(R Z2618 u59 59),Z3712,Z1539⟩,⟨(R u37 Z1906 37),(R Z2911 u116 116),Z3882,(R u37 Z1906 37)⟩⟩,⟨⟨(R u78 Z720 78),Z2219,(R Z3237 u59 59),(R u78 Z720 78)⟩,⟨Z1296,Z2414,Z3519,Z1296⟩,⟨Z1620,Z2771,Z3757,Z1620⟩,⟨(R u37 Z1969 37),(R u121 Z2974 121),Z3930,(R u37 Z1969 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u101 Z1987 101),(R u121 Z2979 121),Z3937⟩,⟨Z795,Z2255,Z3263,Z795⟩,⟨(R (R Z1314 u28 28) u58 58),Z2420,Z3543,(R (R Z1314 u28 28) u58 58)⟩,⟨Z1653,Z2790,Z3762,Z1653⟩⟩,⟨⟨(R u84 Z184 84),Z2046,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4041⟩,⟨Z902,(R u37 Z2287 37),Z3308,Z902⟩,⟨(R u91 (R u84 Z1425 84) 91),Z2484,Z3610,(R u91 (R u84 Z1425 84) 91)⟩,⟨Z1783,Z2826,Z3823,Z1783⟩⟩,⟨⟨Z473,(R u121 Z2102 121),(R u57 Z3118 57),Z4115⟩,⟨(R u21 Z1081 21),Z2356,Z3333,(R u21 Z1081 21)⟩,⟨Z1500,(R Z2565 u58 58),Z3651,Z1500⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z2884 u64 64),Z3866,(R (R u100 Z1869 100) u116 116)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z2167,Z3209,Z4147⟩,⟨(R Z1203 u20 20),Z2387,Z3475,(R Z1203 u20 20)⟩,⟨Z1557,(R (R Z2646 u83 83) u113 113),Z3719,Z1557⟩,⟨(R u37 Z1913 37),(R u57 Z2927 57),Z3895,(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2009,(R u121 Z3026 121),(R u81 Z3988 81)⟩,⟨(R u79 (R u78 Z804 78) 79),Z2261,Z3294,(R u79 (R u78 Z804 78) 79)⟩,⟨(R (R Z1338 u82 82) u89 89),(R u79 Z2426 79),Z3557,(R (R Z1338 u82 82) u89 89)⟩,⟨Z1729,(R (R Z2802 u86 86) u117 117),Z3773,Z1729⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R u100 Z2054 100),Z3091,Z4047⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),(R u101 Z2307 101),Z3315,(R (R (R Z957 u17 17) u20 20) u27 27)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R u57 Z2490 57),Z3615,(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u100 Z1796 100),Z2840,Z3829,(R u100 Z1796 100)⟩⟩,⟨⟨(R u78 Z497 78),Z2124,Z3158,Z4121⟩,⟨(R u21 Z1130 21),(R u78 Z2365 78),Z3351,(R u21 Z1130 21)⟩,⟨Z1511,(R (R (R Z2591 u82 82) u113 113) u116 116),Z3666,Z1511⟩,⟨(R u37 Z1879 37),Z2895,Z3875,(R u37 Z1879 37)⟩⟩,⟨⟨Z614,Z2185,Z3226,Z4164⟩,⟨(R u84 Z1227 84),Z2399,Z3496,(R u84 Z1227 84)⟩,⟨(R u91 Z1586 91),Z2658,Z3735,(R u91 Z1586 91)⟩,⟨(R u101 Z1938 101),(R u121 Z2931 121),Z3911,(R u101 Z1938 101)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2025,(R u121 Z3036 121),(R u81 Z4002 81)⟩,⟨(R u79 Z810 79),(R u100 Z2267 100),Z3298,(R u79 Z810 79)⟩,⟨(R u91 (R (R Z1389 u83 83) u89 89) 91),Z2437,Z3564,(R u91 (R (R Z1389 u83 83) u89 89) 91)⟩,⟨(R (R Z1735 u33 33) u36 36),Z2811,Z3784,(R (R Z1735 u33 33) u36 36)⟩⟩,⟨⟨(R u1 Z408 1),Z2064,(R Z3102 u116 116),Z4069⟩,⟨(R (R u84 (R (R Z1038 u82 82) u83 83) 84) u116 116),Z2332,Z3319,(R (R u84 (R (R Z1038 u82 82) u83 83) 84) u116 116)⟩,⟨(R u84 Z1435 84),Z2548,Z3620,(R u84 Z1435 84)⟩,⟨(R u100 Z1845 100),Z2859,Z3854,(R u100 Z1845 100)⟩⟩,⟨⟨Z516,(R (R Z2141 u44 44) u58 58),(R (R Z3179 u58 58) u64 64),Z4134⟩,⟨(R u21 Z1142 21),Z2369,Z3427,(R u21 Z1142 21)⟩,⟨(R Z1524 u14 14),Z2613,Z3707,(R Z1524 u14 14)⟩,⟨(R u101 Z1895 101),(R Z2907 u116 116),Z3879,(R u101 Z1895 101)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R Z2194 u44 44) u59 59),(R (R Z3233 u59 59) u64 64),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R (R Z1256 u17 17) u27 27),Z2411,Z3503,(R (R Z1256 u17 17) u27 27)⟩,⟨Z1608,Z2766,Z3749,Z1608⟩,⟨(R u37 Z1959 37),(R u121 Z2940 121),Z3923,(R u37 Z1959 37)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u100 Z2042 100),(R u121 (R u91 Z3040 91) 121),(R u81 Z4014 81)⟩,⟨(R u78 Z816 78),Z2276,Z3304,(R u78 Z816 78)⟩,⟨(R u91 Z1421 91),(R (R Z2460 u44 44) u64 64),Z3570,(R u91 Z1421 91)⟩,⟨Z1755,Z2815,Z3813,Z1755⟩⟩,⟨⟨Z459,(R u57 Z2076 57),(R u57 Z3106 57),Z4075⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2343,Z3325,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u21 Z1449 21),Z2557,Z3641,(R u21 Z1449 21)⟩,⟨(R (R u100 Z1865 100) u116 116),Z2878,Z3861,(R (R u100 Z1865 100) u116 116)⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z2160,(R (R Z3184 u58 58) u64 64),Z4140⟩,⟨Z1191,(R u78 Z2374 78),Z3434,Z1191⟩,⟨(R u78 Z1542 78),(R Z2620 u59 59),Z3713,(R u78 Z1542 78)⟩,⟨(R u37 Z1907 37),(R u57 Z2923 57),Z3883,(R u37 Z1907 37)⟩⟩,⟨⟨(R u78 Z723 78),Z2250,Z3258,(R u78 Z723 78)⟩,⟨Z1305,(R u79 Z2415 79),Z3521,Z1305⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z2774 u53 53),Z3758,(R (R Z1628 u28 28) u64 64)⟩,⟨(R u37 Z1970 37),(R u121 Z2975 121),Z3931,(R u37 Z1970 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u101 Z1995 101),(R u121 Z2980 121),Z3938⟩,⟨Z796,(R u100 Z2257 100),Z3291,Z796⟩,⟨(R (R Z1335 u82 82) u89 89),(R u79 Z2421 79),Z3546,(R (R Z1335 u82 82) u89 89)⟩,⟨Z1654,Z2791,Z3763,Z1654⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u100 Z2048 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4042⟩,⟨Z903,(R u37 Z2290 37),Z3309,Z903⟩,⟨(R u91 Z1426 91),Z2485,Z3612,(R u91 Z1426 91)⟩,⟨Z1785,(R Z2829 u53 53),Z3825,Z1785⟩⟩,⟨⟨Z474,(R (R Z2112 u73 73) u97 97),(R u121 Z3132 121),Z4116⟩,⟨(R u21 Z1083 21),Z2358,Z3337,(R u21 Z1083 21)⟩,⟨Z1501,(R Z2567 u58 58),Z3661,Z1501⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z2885 u64 64),Z3868,(R (R u100 Z1870 100) u116 116)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z2169,Z3210,Z4150⟩,⟨(R Z1205 u20 20),Z2388,Z3488,(R Z1205 u20 20)⟩,⟨Z1562,Z2648,Z3721,Z1562⟩,⟨(R u101 Z1934 101),(R u57 Z2928 57),(R u81 Z3899 81),(R u101 Z1934 101)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2011,(R u121 Z3027 121),(R u81 Z3996 81)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u100 Z2263 100),Z3295,(R u79 (R u78 Z806 78) 79)⟩,⟨(R (R Z1339 u82 82) u89 89),(R u79 Z2427 79),Z3560,(R (R Z1339 u82 82) u89 89)⟩,⟨Z1730,(R (R Z2803 u86 86) u117 117),Z3776,Z1730⟩⟩,⟨⟨(R u79 Z335 79),(R u100 Z2055 100),(R Z3099 u116 116),Z4048⟩,⟨(R (R (R Z960 u17 17) u20 20) u27 27),Z2325,Z3316,(R (R (R Z960 u17 17) u20 20) u27 27)⟩,⟨(R u91 Z1430 91),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3616,(R u91 Z1430 91)⟩,⟨(R u100 Z1797 100),(R (R Z2854 u87 87) u117 117),Z3830,(R u100 Z1797 100)⟩⟩,⟨⟨(R u78 Z504 78),Z2135,Z3166,Z4123⟩,⟨(R u21 Z1131 21),Z2366,Z3359,(R u21 Z1131 21)⟩,⟨Z1513,Z2594,Z3668,Z1513⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2899,Z3876,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨Z615,Z2188,Z3227,Z4166⟩,⟨(R (R Z1232 u86 86) u87 87),(R Z2404 u15 15),Z3498,(R (R Z1232 u86 86) u87 87)⟩,⟨(R u79 Z1589 79),Z2753,Z3742,(R u79 Z1589 79)⟩,⟨(R u101 Z1939 101),(R u121 Z2933 121),Z3914,(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2026,(R u121 Z3037 121),(R u81 Z4004 81)⟩,⟨(R u79 Z811 79),Z2268,Z3301,(R u79 Z811 79)⟩,⟨(R u91 (R Z1390 u89 89) 91),Z2439,Z3566,(R u91 (R Z1390 u89 89) 91)⟩,⟨(R u100 Z1749 100),Z2812,Z3786,(R u100 Z1749 100)⟩⟩,⟨⟨(R u1 Z411 1),(R u57 Z2067 57),(R Z3103 u116 116),Z4070⟩,⟨(R (R u84 (R (R Z1039 u82 82) u83 83) 84) u116 116),Z2335,Z3321,(R (R u84 (R (R Z1039 u82 82) u83 83) 84) u116 116)⟩,⟨(R u84 Z1437 84),Z2551,Z3632,(R u84 Z1437 84)⟩,⟨(R u100 Z1853 100),Z2860,Z3858,(R u100 Z1853 100)⟩⟩,⟨⟨Z521,(R Z2142 u58 58),(R (R Z3180 u58 58) u64 64),Z4137⟩,⟨(R u21 Z1144 21),(R u78 Z2370 78),Z3430,(R u21 Z1144 21)⟩,⟨(R Z1525 u14 14),(R Z2615 u59 59),Z3708,(R Z1525 u14 14)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2908 u116 116),Z3880,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R (R Z2195 u44 44) u59 59),(R (R Z3234 u59 59) u64 64),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1288,(R u79 Z2412 79),Z3506,Z1288⟩,⟨Z1609,Z2767,Z3752,Z1609⟩,⟨(R u37 Z1960 37),(R u121 (R (R Z2945 u89 89) u113 113) 121),Z3925,(R u37 Z1960 37)⟩⟩⟩,⟨⟨⟨Z141,(R u100 Z2043 100),(R u121 (R u91 Z3041 91) 121),(R u81 Z4016 81)⟩,⟨(R u78 Z818 78),(R u37 Z2278 37),Z3305,(R u78 Z818 78)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R (R Z2461 u44 44) u64 64),Z3603,(R u91 (R u84 Z1422 84) 91)⟩,⟨(R (R Z1763 u66 66) u97 97),Z2816,Z3816,(R (R Z1763 u66 66) u97 97)⟩⟩,⟨⟨Z462,(R u57 Z2080 57),(R u57 Z3111 57),Z4077⟩,⟨(R u21 Z1077 21),Z2346,Z3327,(R u21 Z1077 21)⟩,⟨(R u21 Z1452 21),Z2560,Z3644,(R u21 Z1452 21)⟩,⟨(R u100 Z1866 100),(R Z2880 u64 64),Z3862,(R u100 Z1866 100)⟩⟩,⟨⟨Z565,Z2164,Z3205,Z4141⟩,⟨Z1196,Z2382,Z3437,Z1196⟩,⟨(R u78 Z1545 78),(R (R (R Z2642 u83 83) u113 113) u116 116),Z3715,(R u78 Z1545 78)⟩,⟨(R u37 Z1908 37),(R u57 Z2924 57),Z3884,(R u37 Z1908 37)⟩⟩,⟨⟨(R u79 Z763 79),(R u100 Z2251 100),Z3260,(R u79 Z763 79)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2416,Z3524,(R (R Z1310 u28 28) u58 58)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z2776 u53 53),Z3759,(R (R Z1629 u28 28) u64 64)⟩,⟨(R u37 Z1972 37),(R u121 Z2976 121),Z3932,(R u37 Z1972 37)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
