import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2720930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 319523) (lf 126457259802696) (lf 319523) (lf 319523)) (lf 56630687948871) (lf 1585320401323032608)) (node (node (lf 92919001325701) (lf 3441021) (lf 92919001325701) (lf 92919001325701)) (lf 12684992677) (lf 7449862223) (lf 16980484301)) (node (node (lf 46731190509573) (lf 10940039198) (lf 46731190509573) (lf 46731190509573)) (lf 103366241173652) (lf 9076798002144061571270) (lf 1711436586065690684)) (node (node (lf 32437673631771) (lf 105565196386356) (lf 32437673631771) (lf 32437673631771)) (lf 35738356211759) (lf 139103053766869) (lf 3326223))) (node (node (node (lf 1409359877) (lf 3211615) (lf 1409359877) (lf 1409359877)) (node (lf 125906229469349) (lf 125358687682646) (lf 125906229469349) (lf 125906229469349)) (lf 1477220814650114056) (lf 1603336999258325028)) (node (node (lf 95118293049477) (lf 105562780467216) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 12396644407632502292496) (lf 16040960177)) (node (node (lf 99516339626117) (lf 139648580960286) (lf 99516339626117) (lf 99516339626117)) (lf 8120623157) (lf 123709622493385) (lf 1720444884026638398)) (node (node (lf 18143888236565) (lf 1597494) (lf 18143888236565) (lf 18143888236565)) (lf 140200551768223) (lf 9298154428528259072156) (lf 3440927))) (node (node (node (lf 13221798021) (lf 3359079) (lf 13221798021) (lf 13221798021)) (node (lf 97318121808009) (lf 139653278580836) (lf 97318121808009) (lf 97318121808009)) (lf 1794255) (lf 16711999717)) (node (node (lf 927837191354310790) (lf 105563317338136) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751783057) (lf 5704933395) (lf 2023603)) (node (node (lf 30238650327047) (lf 14362001443) (lf 30238650327047) (lf 30238650327047)) (lf 16845889723) (lf 8255168603) (lf 141304358969569)) (node (node (lf 8117414155484147122316) (lf 117660629778496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 140750441906352) (lf 52232641437727) (lf 3375413))) (node (node (node (lf 13355901063) (lf 3391859) (lf 13355901063) (lf 13355901063)) (lf 1925295) (lf 14832771277) (lf 16711753897)) (node (node (lf 10134659219) (lf 11275567132) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 1531274456545656852) (lf 140754200477912)) (node (node (lf 18143619768341) (lf 1376310) (lf 18143619768341) (lf 18143619768341)) (lf 139100906021045) (lf 68725718605853) (lf 3187075)) (node (node (lf 18144022470673) (lf 15033983072) (lf 18144022470673) (lf 18144022470673)) (lf 55531042086981) (lf 140202699612319) (lf 3227975)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539285) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368227) (lf 138551887888456) (lf 1368227) (lf 1368227)) (lf 98531217821735768159698950) (lf 1153045214564942040)) (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 16040730831) (lf 1957999)) (node (node (lf 86321931657363) (lf 105563719991326) (lf 86321931657363) (lf 86321931657363)) (lf 4228309043) (lf 9076798002144061472918) (lf 141304224522429)) (node (node (lf 87421711769747) (lf 116560312827956) (lf 87421711769747) (lf 87421711769747)) (lf 69823350956063) (lf 139103322218709) (lf 3211543))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 139652339056726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14027399367) (lf 15369543845)) (node (node (lf 1171471) (lf 123154966773776) (lf 1171471) (lf 1171471)) (lf 12819226791) (lf 123709085573265) (lf 1941713)) (node (node (lf 7822122132367603810436) (lf 12080930868) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362510361) (lf 119311307448473) (lf 140203773386943)) (node (node (lf 33537319477269) (lf 15033172022) (lf 33537319477269) (lf 33537319477269)) (lf 35738356260897) (lf 69825498701915) (lf 3195173))) (node (node (node (lf 4764803079) (lf 3506535) (lf 4764803079) (lf 4764803079)) (node (lf 792726454291169416) (lf 138553901154406) (lf 792726454291169416) (lf 792726454291169416)) (lf 1053962173398220994) (lf 1892521)) (node (node (lf 97316511015049) (lf 116558433779736) (lf 97316511015049) (lf 97316511015049)) (lf 97318390276241) (lf 14698586323) (lf 1859763)) (node (node (lf 84022336846697872777953286) (lf 15302156388) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 68723570860085) (lf 14832853147) (lf 141304358772929)) (node (node (lf 34636696870935) (lf 12885778496) (lf 34636696870935) (lf 34636696870935)) (lf 680003) (lf 105785658223678075989245982) (lf 3391803))) (node (node (node (lf 13745036271623) (lf 3375481) (lf 13745036271623) (lf 13745036271623)) (lf 1417261) (lf 15906480325) (lf 876643)) (node (node (lf 12013723795) (lf 10469531676) (lf 12013723795) (lf 12013723795)) (lf 12550824083) (lf 990910679573217476) (lf 8389615675)) (node (node (lf 10330320810210796666888) (lf 13423149128) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139101174472885) (lf 68725987057741) (lf 3293443)) (node (node (lf 53328528793625) (lf 1925187) (lf 53328528793625) (lf 53328528793625)) (lf 117111747322053) (lf 140202699514015) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (node (lf 29140078338053) (lf 125358553464916) (lf 29140078338053) (lf 29140078338053)) (lf 127008023044231) (lf 6913040483)) (node (node (lf 42333143965709) (lf 3539327) (lf 42333143965709) (lf 42333143965709)) (lf 3288719399) (lf 16040845519) (lf 13503584176538449985582)) (node (node (lf 117108525670547) (lf 116558836432926) (lf 117108525670547) (lf 117108525670547)) (lf 4228309015) (lf 136903762043093) (lf 1153060609606779068)) (node (node (lf 102815008776339) (lf 126455917625396) (lf 102815008776339) (lf 102815008776339)) (lf 69823216672799) (lf 139103322218653) (lf 3375385))) (node (node (node (lf 10000343173) (lf 3228003) (lf 10000343173) (lf 10000343173)) (node (lf 56628540137479) (lf 15772418144) (lf 56628540137479) (lf 56628540137479)) (lf 745551) (lf 61029808365639)) (node (node (lf 87420906365063) (lf 139647641436176) (lf 87420906365063) (lf 87420906365063)) (lf 16040583343) (lf 14027432081) (lf 1153052362329948336)) (node (node (lf 47830433718291) (lf 12886237248) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 136904298930329) (lf 9445881521099197104318)) (node (node (lf 85837127663781805736230924) (lf 1925174) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 141300197744829) (lf 53332690001951) (lf 3309863))) (node (node (node (lf 9597689991) (lf 3211631) (lf 9597689991) (lf 9597689991)) (node (lf 483375) (lf 16912449643) (lf 483375) (lf 483375)) (lf 7315529805) (lf 1876169)) (node (node (lf 936845489248256140) (lf 126454038577176) (lf 936845489248256140) (lf 936845489248256140)) (lf 11879686289) (lf 14698569875) (lf 16712130791)) (node (node (lf 118208171548823) (lf 1335403) (lf 118208171548823) (lf 118208171548823)) (lf 68723570810925) (lf 16846119067) (lf 17249050849)) (node (node (lf 105014032031895) (lf 139650862661696) (lf 105014032031895) (lf 105014032031895)) (lf 1728707) (lf 123710025162959) (lf 3309887))) (node (node (node (lf 40133852274697) (lf 3473785) (lf 40133852274697) (lf 40133852274697)) (lf 4094009381) (lf 15906480269) (lf 1925347)) (node (node (lf 15944596496403) (lf 117658213859356) (lf 15944596496403) (lf 15944596496403)) (lf 4094074901) (lf 990910679573102740) (lf 16980599003)) (node (node (lf 84122707067016) (lf 15302197348) (lf 84122707067016) (lf 84122707067016)) (lf 103915996946589) (lf 51132995575837) (lf 3416479)) (node (node (lf 53328528777241) (lf 16912449603) (lf 53328528777241) (lf 53328528777241)) (lf 8412634141899923931268) (lf 1843297) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 136353669906516) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1646665) (lf 59930162520133)) (node (node (lf 95117487743109) (lf 10939924496) (lf 95117487743109) (lf 95117487743109)) (lf 4228243495) (lf 53331750395977) (lf 16040714415)) (node (node (lf 117108525703317) (lf 10604077086) (lf 117108525703317) (lf 117108525703317)) (lf 34638307581975) (lf 123709622509721) (lf 69826438225983)) (node (node (lf 981886983952629915) (lf 138550545711156) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115691307167) (lf 9298167940976811344076) (lf 3326235))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (node (lf 127004935774343) (lf 126459138850916) (lf 127004935774343) (lf 127004935774343)) (lf 1679555) (lf 1612349146651181094)) (node (node (lf 96217938911367) (lf 10939990040) (lf 96217938911367) (lf 96217938911367)) (lf 1369121227842879504) (lf 8265082710607389065360) (lf 811091)) (node (node (lf 47830433718279) (lf 13422362659) (lf 47830433718279) (lf 47830433718279)) (lf 94905178124558541550665754) (lf 9150593986187843141784) (lf 17249067261)) (node (node (lf 846763051944411276) (lf 12885450816) (lf 846763051944411276) (lf 846763051944411276)) (lf 1153027620231151792) (lf 69825364451415) (lf 3309867))) (node (node (node (lf 10134610055) (lf 3309935) (lf 10134610055) (lf 10134610055)) (node (lf 1532077) (lf 138555109113976) (lf 1532077) (lf 1532077)) (lf 7315628109) (lf 15369576617)) (node (node (lf 1543675923) (lf 138548666662936) (lf 1543675923) (lf 1543675923)) (lf 12953460881) (lf 1531274456545771588) (lf 16577781975)) (node (node (lf 963857191877664914) (lf 16912449571) (lf 963857191877664914) (lf 963857191877664914)) (lf 106115557187765) (lf 68725987057755) (lf 17249018049)) (node (node (lf 999903581552459926) (lf 14228676692) (lf 999903581552459926) (lf 999903581552459926)) (lf 55530505183301) (lf 123710025097375) (lf 3547567))) (node (node (node (lf 92919001325703) (lf 3219847) (lf 92919001325703) (lf 92919001325703)) (lf 7315234829) (lf 7449747535) (lf 68726792429613)) (node (node (lf 15944596496389) (lf 15771861020) (lf 15944596496389) (lf 15944596496389)) (lf 103915996995733) (lf 1540278906820018198) (lf 9372081034554964132026)) (node (node (lf 118757524684936) (lf 16644374648) (lf 118757524684936) (lf 118757524684936)) (lf 9298023808194401632412) (lf 105181121517887267174711324) (lf 3522823)) (node (node (lf 53330676293657) (lf 116561655005256) (lf 53330676293657) (lf 53330676293657)) (lf 56630151028807) (lf 12986944728738600452128) (lf 3391821))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 417827) (lf 13422649416) (lf 417827) (lf 417827)) (lf 56630687883271) (lf 123709890961617)) (node (node (lf 110511187370117) (lf 3506557) (lf 110511187370117) (lf 110511187370117)) (lf 11611185293) (lf 7449731087) (lf 16980484269)) (node (node (lf 46732801187861) (lf 11275583518) (lf 46732801187861) (lf 46732801187861)) (lf 99517749035156) (lf 8191327264458147414166) (lf 1711436586065559612)) (node (node (lf 50029859676187) (lf 12080144436) (lf 50029859676187) (lf 50029859676187)) (lf 35738356211743) (lf 121510733455517) (lf 3178773))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 15772336214) (lf 99517413499013) (lf 99517413499013)) (lf 1477224663142154248) (lf 1603340847750348836)) (node (node (lf 112711552966797) (lf 9664225296) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 123709085573321) (lf 1958065)) (node (node (lf 117108525670533) (lf 1376291) (lf 117108525670533) (lf 117108525670533)) (lf 4362526745) (lf 136904298930389) (lf 14093884496544365527102)) (node (node (lf 33537319477275) (lf 13422362678) (lf 33537319477275) (lf 33537319477275)) (lf 864796144299262110) (lf 9298167940976408625308) (lf 3522847))) (node (node (node (lf 7231862348606289805445) (lf 3408231) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879653541) (lf 15435915366) (lf 11879653541) (lf 11879653541)) (lf 1925327) (lf 15504023721)) (node (node (lf 1187857) (lf 10201096216) (lf 1187857) (lf 1187857)) (lf 12953460911) (lf 6107619411) (lf 2056419)) (node (node (lf 47830836371463) (lf 14362632278) (lf 47830836371463) (lf 47830836371463)) (lf 9224227824150620029082) (lf 104576584825608357357961242) (lf 141304358969537)) (node (node (lf 990895282651824268) (lf 123158187999296) (lf 990895282651824268) (lf 990895282651824268)) (lf 1597507) (lf 69825364418591) (lf 3424565))) (node (node (node (lf 13356032135) (lf 3424627) (lf 13356032135) (lf 13356032135)) (lf 1532067) (lf 15906513101) (lf 1925227)) (node (node (lf 10403094675) (lf 98966515908636) (lf 10403094675) (lf 10403094675)) (lf 92484965266054652776169490) (lf 121510599237781) (lf 2056315)) (node (node (lf 1677910037) (lf 12886278208) (lf 1677910037) (lf 1677910037)) (lf 139100906021021) (lf 53332555767885) (lf 3195139)) (node (node (lf 35736342749213) (lf 15301640259) (lf 35736342749213) (lf 35736342749213)) (lf 55531042021381) (lf 140202699579599) (lf 3375433)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 139651399532616) (lf 1466531) (lf 1466531)) (lf 118211393167559) (lf 1153045214564942032)) (node (node (lf 7379382255801213173892) (lf 3408255) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218125) (lf 14027448463) (lf 69826438291535)) (node (node (lf 99516071190675) (lf 10603749406) (lf 99516071190675) (lf 99516071190675)) (lf 3691405351) (lf 9076798001593970114710) (lf 139104127525053)) (node (node (lf 102815008792731) (lf 117659824472116) (lf 102815008792731) (lf 102815008792731)) (lf 69823216705591) (lf 123709890928797) (lf 3227927))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 125359358771296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14564270277) (lf 130307497435301)) (node (node (lf 25840603766799) (lf 15771762704) (lf 25840603766799) (lf 25840603766799)) (lf 11745419407) (lf 14027448465) (lf 1941681)) (node (node (lf 7822230220957683957892) (lf 442403) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8120705077) (lf 136903762026649) (lf 9445881521099734106334)) (node (node (lf 85837127663781805736280084) (lf 15301640246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4362575905) (lf 53332690034719) (lf 3309861))) (node (node (node (lf 2617434119) (lf 3178861) (lf 2617434119) (lf 2617434119)) (node (lf 385069) (lf 139653412798566) (lf 385069) (lf 385069)) (lf 1679437) (lf 16711999657)) (node (node (lf 114908697059465) (lf 117657945423896) (lf 114908697059465) (lf 114908697059465)) (lf 11879686313) (lf 14295916691) (lf 1728691)) (node (node (lf 87421443301523) (lf 15435874339) (lf 87421443301523) (lf 87421443301523)) (lf 68723570860061) (lf 14967070931) (lf 17249050873)) (node (node (lf 86441664369572614550798358) (lf 15772155968) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 811075) (lf 123710025195735) (lf 3178813))) (node (node (node (lf 40133315338247) (lf 3408249) (lf 40133315338247) (lf 40133315338247)) (lf 3288703013) (lf 13758931085) (lf 1007723)) (node (node (lf 14161207443) (lf 13087506460) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 990910679573217428) (lf 8523833435)) (node (node (lf 84122774184073) (lf 14228455508) (lf 84122774184073) (lf 84122774184073)) (lf 106115557073053) (lf 53332555702301) (lf 3326211)) (node (node (lf 53328528793617) (lf 1925315) (lf 53328528793617) (lf 53328528793617)) (lf 125908377215173) (lf 9371954918371161194702) (lf 3490121)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 126458065109076) (lf 55528894341157) (lf 55528894341157)) (lf 8486466157489772093634) (lf 106993846205060452603936802)) (node (node (lf 24740957888517) (lf 83572547584016) (lf 24740957888517) (lf 24740957888517)) (lf 4228259887) (lf 16040714383) (lf 17114718439)) (node (node (lf 117110136283283) (lf 117658348077086) (lf 117110136283283) (lf 117110136283283)) (lf 3691307031) (lf 119311441764505) (lf 1139548160517701820)) (node (node (lf 120407194820755) (lf 12080472116) (lf 120407194820755) (lf 120407194820755)) (lf 96111964126363120197550110) (lf 139103053717709) (lf 3408153))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 136354475212896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 745539) (lf 61029808365607)) (node (node (lf 113809185431687) (lf 85772107743256) (lf 113809185431687) (lf 113809185431687)) (lf 16040452239) (lf 15101206729) (lf 1007715)) (node (node (lf 30238650343447) (lf 548899) (lf 30238650343447) (lf 30238650343447)) (lf 4228358203) (lf 136903761928345) (lf 9445881518900173848766)) (node (node (lf 103914386186381) (lf 16643981366) (lf 103914386186381) (lf 103914386186381)) (lf 141300197744817) (lf 69825498701903) (lf 3326247))) (node (node (node (lf 10134560903) (lf 3244399) (lf 10134560903) (lf 10134560903)) (node (lf 10994736881380318609442) (lf 16913358972) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 6241755205) (lf 1876137)) (node (node (lf 936845489248256136) (lf 10201423896) (lf 936845489248256136) (lf 936845489248256136)) (lf 106114751733905) (lf 8043744303020015894674) (lf 16712130775)) (node (node (lf 118207768879239) (lf 1925283) (lf 118207768879239) (lf 118207768879239)) (lf 68723570810909) (lf 9224371956933029675162) (lf 17249050817)) (node (node (lf 105014032031887) (lf 13422362691) (lf 105014032031887) (lf 105014032031887)) (lf 1859779) (lf 140202833862871) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 3506553) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3020201997) (lf 1695823) (lf 2056427)) (node (node (lf 46730922074131) (lf 123155772080156) (lf 46730922074131) (lf 46730922074131)) (lf 33538661720085) (lf 1761367) (lf 16980598971)) (node (node (lf 972861642219094152) (lf 15436415078) (lf 972861642219094152) (lf 972861642219094152)) (lf 139100905971885) (lf 68725718556701) (lf 3449251)) (node (node (lf 53328528777233) (lf 16913031292) (lf 53328528777233) (lf 53328528777233)) (lf 8412670170696942895236) (lf 53332690051153) (lf 3260747)))) (node (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 138552693194836) (lf 99517413531813) (lf 99517413531813)) (lf 44535120453701) (lf 59930162520101)) (node (node (lf 95118293082253) (lf 11275468816) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 44535388905489) (lf 140203773452463)) (node (node (lf 99516071190661) (lf 15771877406) (lf 99516071190661) (lf 99516071190661)) (lf 11437260579116744491030) (lf 136903762043081) (lf 1720444884832075870)) (node (node (lf 981886983818403986) (lf 139650057355316) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200686117039) (lf 8265136760400524181660) (lf 3375389))) (node (node (node (lf 13221601413) (lf 3424613) (lf 13221601413) (lf 13221601413)) (node (lf 783718705347707014) (lf 15772450916) (lf 783718705347707014) (lf 783718705347707014)) (lf 1794253) (lf 1612345298024710182)) (node (node (lf 113810124955783) (lf 11275534360) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783081) (lf 1728595) (lf 1666398938913718322)) (node (node (lf 47832447000599) (lf 13423108168) (lf 47832447000599) (lf 47832447000599)) (lf 12819341499) (lf 9150593986187708924056) (lf 141304359002337)) (node (node (lf 990878240020267148) (lf 13087801408) (lf 990878240020267148) (lf 990878240020267148)) (lf 140750441922748) (lf 52232909938719) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (node (lf 1925293) (lf 139654620758136) (lf 1925293) (lf 1925293)) (lf 7315496973) (lf 2040009)) (node (node (lf 1812111379) (lf 139648178307096) (lf 1812111379) (lf 1812111379)) (lf 3691421747) (lf 1531274456545771540) (lf 1144050661371723990)) (node (node (lf 963857191877664902) (lf 16912769148) (lf 963857191877664902) (lf 963857191877664902)) (lf 106115557187741) (lf 53332555816989) (lf 141303956119745)) (node (node (lf 999903581552459918) (lf 14362001475) (lf 999903581552459918) (lf 999903581552459918)) (lf 55531042054213) (lf 140202833862815) (lf 3178821))) (node (node (node (lf 110511187370119) (lf 3375485) (lf 110511187370119) (lf 110511187370119)) (lf 11879686309) (lf 5436465167) (lf 13429720636300764741676)) (node (node (lf 46731190542357) (lf 136349911810076) (lf 46731190542357) (lf 46731190542357)) (lf 99517816152213) (lf 1540282755446259734) (lf 2072701)) (node (node (lf 118757524668552) (lf 16912810108) (lf 118757524668552) (lf 118757524668552)) (lf 9298010295745849426076) (lf 123709890978005) (lf 3211529)) (node (node (lf 53330676293649) (lf 117661166649416) (lf 53330676293649) (lf 53330676293649)) (lf 56630687899719) (lf 1585320401457348640) (lf 3178833))))) (node (node (node (node (node (lf 155655) (lf 3473749) (lf 155655) (lf 155655)) (node (lf 811043) (lf 15772221512) (lf 811043) (lf 811043)) (lf 98530627489893313900199942) (lf 141302345474257)) (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (lf 15906218149) (lf 14027448519) (lf 139104127590573)) (node (node (lf 46732801122309) (lf 98966650126366) (lf 46732801122309) (lf 46732801122309)) (lf 846776247694688404) (lf 9076798002144061571222) (lf 14020088513050138345532)) (node (node (lf 10404369013426366930962) (lf 13087703092) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 69823350956087) (lf 139103053766813) (lf 3227925))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 136353804124246) (lf 125906229502117) (lf 125906229502117)) (lf 1477224663142137864) (lf 125909316706469)) (node (node (lf 918828891648401540) (lf 13087408144) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702671) (lf 14027448521) (lf 16040730801)) (node (node (lf 117110136348821) (lf 1376419) (lf 117110136348821) (lf 117110136348821)) (lf 8120705079) (lf 123709622493337) (lf 141304358756543)) (node (node (lf 33537051025429) (lf 14227767350) (lf 33537051025429) (lf 33537051025429)) (lf 1144019321196232862) (lf 1826911) (lf 3211553))) (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (node (lf 11342749833) (lf 15772467302) (lf 11342749833) (lf 11342749833)) (lf 1794243) (lf 2040039)) (node (node (lf 44531361882121) (lf 13087473688) (lf 44531361882121) (lf 44531361882121)) (lf 11879702673) (lf 5839151123) (lf 2056403)) (node (node (lf 47832447049751) (lf 15033720928) (lf 47832447049751) (lf 47832447049751)) (lf 1548349) (lf 14967087323) (lf 17249067233)) (node (node (lf 1302559) (lf 125357211287616) (lf 1302559) (lf 1302559)) (lf 565315) (lf 69825364353055) (lf 3522869))) (node (node (node (lf 7305658333200028598407) (lf 3506547) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925307) (lf 14027432077) (lf 893035)) (node (node (lf 14161191059) (lf 10469425180) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 119311307415701) (lf 8523849851)) (node (node (lf 2214797333) (lf 1376323) (lf 2214797333) (lf 2214797333)) (lf 106115557138605) (lf 68725987057749) (lf 3227907)) (node (node (lf 53328528793629) (lf 15302418532) (lf 53328528793629) (lf 53328528793629)) (lf 97926681079912863791333380) (lf 122609976598687) (lf 3408201)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 1859747) (lf 117661971955796) (lf 1859747) (lf 1859747)) (lf 118210990497927) (lf 1153045214564909264)) (node (node (lf 7379454313395251101828) (lf 3441023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707709976289488437388) (lf 14966972615) (lf 69826438291503)) (node (node (lf 117108257235091) (lf 13087522846) (lf 117108257235091) (lf 117108257235091)) (lf 3691405335) (lf 123709622509781) (lf 1153060609606910172)) (node (node (lf 120407194837147) (lf 123157382692916) (lf 120407194837147) (lf 120407194837147)) (lf 69823216705567) (lf 139103322218701) (lf 3277079))) (node (node (node (lf 78582687194285503361908741) (lf 3514795) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (lf 13490495625) (lf 1062975421309026468)) (node (node (lf 43432789811215) (lf 136349106503696) (lf 43432789811215) (lf 43432789811215)) (lf 16040452263) (lf 123709085556937) (lf 2105553)) (node (node (lf 1237015) (lf 1335350) (lf 1237015) (lf 1237015)) (lf 8120606745) (lf 136904298930377) (lf 9445881521099734106302)) (node (node (lf 85837127663781805736280076) (lf 15435874358) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 11806208975238779502624) (lf 53332690001999) (lf 3326245))) (node (node (node (lf 4764917767) (lf 3309933) (lf 4764917767) (lf 4764917767)) (node (lf 483373) (lf 16643981419) (lf 483373) (lf 483373)) (lf 5436448837) (lf 15503794345)) (node (node (lf 792713258540826760) (lf 123155503644696) (lf 792713258540826760) (lf 792713258540826760)) (lf 106114751766673) (lf 14698602707) (lf 1126035161941164210)) (node (node (lf 118207768879251) (lf 15436374118) (lf 118207768879251) (lf 118207768879251)) (lf 68723839311917) (lf 14967070875) (lf 141304224751841)) (node (node (lf 86441664369572614550765582) (lf 136352327729216) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1614019) (lf 140202833862875) (lf 3211583))) (node (node (node (lf 40133852209159) (lf 3424633) (lf 40133852209159) (lf 40133852209159)) (lf 4094042157) (lf 15906611405) (lf 1941739)) (node (node (lf 7748434236364146507923) (lf 109961632350236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661834773) (lf 972894631594852500) (lf 8523833403)) (node (node (lf 119307280507017) (lf 14362673238) (lf 119307280507017) (lf 119307280507017)) (lf 139101174472877) (lf 68725987057693) (lf 3350935)) (node (node (lf 53330676293663) (lf 16643981379) (lf 53330676293663) (lf 53330676293663)) (lf 117111478853765) (lf 8265145767599913156766) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 1335431) (lf 1335431)) (node (lf 55528357404677) (lf 14227955796) (lf 55528357404677) (lf 55528357404677)) (lf 7896134315035445444742) (lf 8634112179769926238370)) (node (node (lf 9887797121270329483268) (lf 85771570872336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719375) (lf 1712209) (lf 17114718415)) (node (node (lf 86321931657349) (lf 123155906297886) (lf 86321931657349) (lf 86321931657349)) (lf 34638307680279) (lf 123709622509769) (lf 1153060608667254972)) (node (node (lf 837756402579759250) (lf 15772057652) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691405471) (lf 121510330736797) (lf 3522841))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 96218610196615) (lf 138553498501216) (lf 96218610196615) (lf 96218610196615)) (lf 12175328519692063703106) (lf 61029808136231)) (node (node (lf 96217938927759) (lf 86871619387416) (lf 96217938927759) (lf 96217938927759)) (lf 8781505959783715618958) (lf 14027399313) (lf 1007699)) (node (node (lf 47830836387863) (lf 1335363) (lf 47830836387863) (lf 47830836387863)) (lf 4094124083) (lf 9150593986187843240136) (lf 9408965512754617893054)) (node (node (lf 121508719730843) (lf 16912449590) (lf 121508719730843) (lf 121508719730843)) (lf 141300197728433) (lf 53332689936415) (lf 3162411))) (node (node (node (lf 11208302727) (lf 3260783) (lf 11208302727) (lf 11208302727)) (node (lf 1433773) (lf 17046683755) (lf 1433773) (lf 1433773)) (lf 7315497029) (lf 16711983305)) (node (node (lf 936845489248239752) (lf 15771828248) (lf 936845489248239752) (lf 936845489248239752)) (lf 12953460905) (lf 1744981) (lf 17114783975)) (node (node (lf 118208171532435) (lf 16643981347) (lf 118208171532435) (lf 118208171532435)) (lf 68723570745373) (lf 1810525) (lf 141304224555201)) (node (node (lf 855771350710796430) (lf 13423370312) (lf 855771350710796430) (lf 855771350710796430)) (lf 1613893) (lf 123710025162911) (lf 3408193))) (node (node (node (lf 84122371432583) (lf 3539321) (lf 84122371432583) (lf 84122371432583)) (lf 7315234853) (lf 5436465223) (lf 1941613)) (node (node (lf 46731190509587) (lf 125354795368476) (lf 46731190509587) (lf 46731190509587)) (lf 11363464594523139899412) (lf 1540282755446358086) (lf 17114816731)) (node (node (lf 118757524684948) (lf 1376363) (lf 118757524684948) (lf 118757524684948)) (lf 139100905971869) (lf 68725718491165) (lf 3547567)) (node (node (lf 53330676293661) (lf 17046683715) (lf 53330676293661) (lf 53330676293661)) (lf 1630279) (lf 53332689952801) (lf 3293515)))) (node (node (node (node (lf 873787397950718084) (lf 3490139) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552453) (lf 139652204838996) (lf 95119098552453) (lf 95119098552453)) (lf 1477224663142154308) (lf 1603340847750594628)) (node (node (lf 112710479126669) (lf 98965710602256) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 53331750363153) (lf 140203773255855)) (node (node (lf 117108257235077) (lf 136350046027806) (lf 117108257235077) (lf 117108257235077)) (lf 4362526773) (lf 119311441666201) (lf 1720444884832075838)) (node (node (lf 981886983952621714) (lf 12885426230) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200686117023) (lf 9298167940976811344028) (lf 3440925))) (node (node (node (lf 11074183301) (lf 3457381) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 136354743648356) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1925325) (lf 1612349146650951718)) (node (node (lf 113811198828687) (lf 98966247473176) (lf 113811198828687) (lf 113811198828687)) (lf 97318524493969) (lf 5839167571) (lf 2056439)) (node (node (lf 47830836371475) (lf 14227767331) (lf 47830836371475) (lf 47830836371475)) (lf 12685107355) (lf 1794139) (lf 141304359002305)) (node (node (lf 990895282651873428) (lf 109964048269376) (lf 990895282651873428) (lf 990895282651873428)) (lf 1153027620231151792) (lf 69825364451359) (lf 3309873))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 1433763) (lf 139654889193596) (lf 1433763) (lf 1433763)) (lf 100344827939109294114897932) (lf 2039977)) (node (node (lf 3422724115) (lf 86871887822876) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 1531270608053633044) (lf 2039929)) (node (node (lf 963857191810515078) (lf 17046986878) (lf 963857191810515078) (lf 963857191810515078)) (lf 139101174472891) (lf 68725718605909) (lf 17248821441)) (node (node (lf 999903581552427150) (lf 14362894422) (lf 999903581552427150) (lf 999903581552427150)) (lf 46734143692805) (lf 140202699612375) (lf 3227973))) (node (node (node (lf 84122371432581) (lf 3391869) (lf 84122371432581) (lf 84122371432581)) (lf 11879686285) (lf 6375989319) (lf 13429788191944845393964)) (node (node (lf 46730922074117) (lf 138548935098396) (lf 46730922074117) (lf 46730922074117)) (lf 103915996881045) (lf 12617996332616565440534) (lf 68727732019293)) (node (node (lf 1269787) (lf 17047027838) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 139103322218715) (lf 3178765)) (node (node (lf 87045020344130017658339344) (lf 123158724870216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 47833655336967) (lf 12986944728738600452128) (lf 3293521))))) (node (node (node (node (node (lf 286727) (lf 3490133) (lf 286727) (lf 286727)) (node (lf 1351843) (lf 136352864600136) (lf 1351843) (lf 1351843)) (lf 98531217785703672605851654) (lf 9445746397716005191888)) (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (lf 12684992653) (lf 14966989007) (lf 9298226494919463764140)) (node (node (lf 83417800140907063963435012) (lf 10603642910) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103366241058964) (lf 9076770979996205891734) (lf 1711436585126035516)) (node (node (lf 10404369013426501148690) (lf 109963242962996) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823350956079) (lf 123709890928845) (lf 3326229))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 138552827412566) (lf 125906229436549) (lf 125906229436549)) (lf 119310502125765) (lf 15906676933)) (node (node (lf 918828892453707908) (lf 116557896908816) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040468655) (lf 15101206735) (lf 2105581)) (node (node (lf 117110136283269) (lf 12080021539) (lf 117110136283269) (lf 117110136283269)) (lf 8120623129) (lf 136903762026697) (lf 140204310257855)) (node (node (lf 51129237069845) (lf 14362001462) (lf 51129237069845) (lf 51129237069845)) (lf 1581121) (lf 53332690034775) (lf 3178789))) (node (node (node (lf 1543577607) (lf 3457383) (lf 1543577607) (lf 1543577607)) (node (lf 11879653513) (lf 136354877866086) (lf 11879653513) (lf 11879653513)) (lf 1925339) (lf 1892553)) (node (node (lf 114908697059469) (lf 109961363914776) (lf 114908697059469) (lf 114908697059469)) (lf 106114751766697) (lf 14430150867) (lf 2056371)) (node (node (lf 47832446984199) (lf 15301640227) (lf 47832446984199) (lf 47832446984199)) (lf 68723839311931) (lf 16846135515) (lf 17249067201)) (node (node (lf 34636831121435) (lf 126456722931776) (lf 34636831121435) (lf 34636831121435)) (lf 581699) (lf 105785658228184424664121374) (lf 3522871))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (lf 1053944579064430754) (lf 14832738501) (lf 909419)) (node (node (lf 10403111059) (lf 105563585773596) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 121510330671253) (lf 8389615707)) (node (node (lf 1677893641) (lf 1597608) (lf 1677893641) (lf 1677893641)) (lf 106115557138589) (lf 53332555767837) (lf 3252619)) (node (node (lf 18144022437905) (lf 15436636262) (lf 18144022437905) (lf 18144022437905)) (lf 97926681115943859833552900) (lf 140202699579551) (lf 3424585)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (lf 118211393151111) (lf 1153045214430691536)) (node (node (lf 24740957921293) (lf 3506559) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 13893165199) (lf 13503516619794991923246)) (node (node (lf 99516339626131) (lf 109961766567966) (lf 99516339626131) (lf 99516339626131)) (lf 4228309031) (lf 119311441764553) (lf 1153060609606910140)) (node (node (lf 120407060603027) (lf 125356405981236) (lf 120407060603027) (lf 120407060603027)) (lf 69823216672815) (lf 123709890863261) (lf 3326231))) (node (node (node (lf 9463472261) (lf 3539297) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 15033262176) (lf 56628540203047) (lf 56628540203047)) (lf 745549) (lf 1892455)) (node (node (lf 9961593105863934074886) (lf 138548129792016) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819226767) (lf 15101206733) (lf 1712305)) (node (node (lf 30238247673875) (lf 12885426211) (lf 30238247673875) (lf 30238247673875)) (lf 8120705049) (lf 123709622395033) (lf 9445881521099733975230)) (node (node (lf 85837127663780156267462668) (lf 876598) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 106115691421873) (lf 69825498701911) (lf 3211559))) (node (node (node (lf 79187223900077411688054791) (lf 3342701) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 385059) (lf 16644923512) (lf 385059) (lf 385059)) (lf 6241787981) (lf 2040037)) (node (node (lf 936828446616682632) (lf 125354526933016) (lf 936828446616682632) (lf 936828446616682632)) (lf 12953460909) (lf 14430134419) (lf 17114800375)) (node (node (lf 87421443301511) (lf 876579) (lf 87421443301511) (lf 87421443301511)) (lf 68723839311901) (lf 14698569883) (lf 141304224751809)) (node (node (lf 87421577519247) (lf 138551351017536) (lf 87421577519247) (lf 87421577519247)) (lf 1630403) (lf 123710025195679) (lf 3244351))) (node (node (node (lf 40133852209157) (lf 3449251) (lf 40133852209157) (lf 40133852209157)) (lf 7315267629) (lf 14832738445) (lf 1958123)) (node (node (lf 1220629) (lf 116558702215196) (lf 1220629) (lf 1220629)) (lf 4094074917) (lf 990909030104334484) (lf 17114833147)) (node (node (lf 119307280490633) (lf 15033761888) (lf 119307280490633) (lf 119307280490633)) (lf 139101174472861) (lf 68725718556749) (lf 3391749)) (node (node (lf 18143888220177) (lf 16644595832) (lf 18143888220177) (lf 18143888220177)) (lf 125908377182341) (lf 9371950412022486253726) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 55528894275589) (lf 15772319828) (lf 55528894275589) (lf 55528894275589)) (lf 8486430125394151096454) (lf 1876069)) (node (node (lf 86321394720901) (lf 86871082516496) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 53331750412361) (lf 17114718383)) (node (node (lf 99516339658901) (lf 125354929586206) (lf 99516339658901) (lf 99516339658901)) (lf 30239992635415) (lf 136904298930391) (lf 2089087)) (node (node (lf 981871590655615122) (lf 136351522422836) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200686117051) (lf 139103053717661) (lf 3277083))) (node (node (node (lf 10000375941) (lf 3375461) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 139653010145376) (lf 127005338443943) (lf 127005338443943)) (lf 1695949) (lf 1612349146651181126)) (node (node (lf 113810124972175) (lf 10200834072) (lf 113810124972175) (lf 113810124972175)) (lf 35737416605713) (lf 15101206673) (lf 1007667)) (node (node (lf 30238247673863) (lf 1597603) (lf 30238247673863) (lf 30238247673863)) (lf 4228341811) (lf 9150562459341049888920) (lf 141304359002361)) (node (node (lf 103914386137229) (lf 17046683702) (lf 103914386137229) (lf 103914386137229)) (lf 106115624304816) (lf 69825498701855) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 1417379) (lf 17047576702) (lf 1417379) (lf 1417379)) (lf 5167947789) (lf 16711983273)) (node (node (lf 1204243) (lf 136349643374616) (lf 1204243) (lf 1204243)) (lf 11879653521) (lf 51132995510293) (lf 17114783959)) (node (node (lf 118208171532423) (lf 16644333688) (lf 118208171532423) (lf 118208171532423)) (lf 95507501207548606221221916) (lf 53332555817045) (lf 17249018081)) (node (node (lf 999886538786652302) (lf 14227767363) (lf 999886538786652302) (lf 999886538786652302)) (lf 46734412161093) (lf 140202833862863) (lf 3522881))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 92918464454791) (lf 92918464454791)) (lf 7315365933) (lf 6376005711) (lf 68726792429645)) (node (node (lf 46732801122323) (lf 126454307012636) (lf 46732801122323) (lf 46732801122323)) (lf 103915996995749) (lf 1540282755446358038) (lf 17114816699)) (node (node (lf 972861642219094152) (lf 1925288) (lf 972861642219094152) (lf 972861642219094152)) (lf 139100905906333) (lf 105181121531399715726917660) (lf 3383707)) (node (node (lf 53328528744465) (lf 17047249022) (lf 53328528744465) (lf 53328528744465)) (lf 47834058006599) (lf 1585320401457348688) (lf 3342667)))) (node (node (node (node (lf 1089541) (lf 3277149) (lf 1089541) (lf 1089541)) (node (lf 99517145063557) (lf 123159664394326) (lf 99517145063557) (lf 99517145063557)) (lf 12101424440460528091144) (lf 1603340847750594596)) (node (node (lf 112711552868493) (lf 9664118800) (lf 112711552868493) (lf 112711552868493)) (lf 7449468943) (lf 12396576851988690042896) (lf 1958125)) (node (node (lf 117110136316053) (lf 138549069316126) (lf 117110136316053) (lf 117110136316053)) (lf 3691421721) (lf 136903762043033) (lf 1720444884831944766)) (node (node (lf 1286173) (lf 548918) (lf 1286173) (lf 1286173)) (lf 140200551866527) (lf 9298167940976811278492) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3506533) (lf 13221666949) (lf 13221666949)) (node (lf 11342766217) (lf 138553766936676) (lf 11342766217) (lf 11342766217)) (lf 1695939) (lf 9076870067985174806694)) (node (node (lf 927837190414786694) (lf 10200989720) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702697) (lf 6107603027) (lf 2023635)) (node (node (lf 47832446984211) (lf 14228414548) (lf 47832446984211) (lf 47832446984211)) (lf 12819325083) (lf 6376104027) (lf 17249067257)) (node (node (lf 990895282651873420) (lf 116561118134336) (lf 990895282651873420) (lf 990895282651873420)) (lf 140750441922736) (lf 69825364418639) (lf 3309875))) (node (node (node (lf 11208417415) (lf 3359091) (lf 11208417415) (lf 11208417415)) (lf 1532079) (lf 14027432133) (lf 1646761)) (node (node (lf 1812127763) (lf 10940022812) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 12544200348022960848916) (lf 3080313)) (node (node (lf 1253401) (lf 12080971828) (lf 1253401) (lf 1253401)) (lf 103916399665309) (lf 51133398294557) (lf 3162371)) (node (node (lf 18144022470681) (lf 15033172035) (lf 18144022470681) (lf 18144022470681)) (lf 55530236715013) (lf 122610245099679) (lf 3211591))) (node (node (node (lf 92918464454789) (lf 3416479) (lf 92918464454789) (lf 92918464454789)) (lf 15906250925) (lf 7449731143) (lf 16980484325)) (node (node (lf 46732801155093) (lf 139648446742556) (lf 46732801155093) (lf 46732801155093)) (lf 103366241173668) (lf 122610110881943) (lf 1711436586065690716)) (node (node (lf 17044376608787) (lf 12080037940) (lf 17044376608787) (lf 17044376608787)) (lf 69823350956091) (lf 123709890977949) (lf 3326221)) (node (node (lf 303139) (lf 125357748158536) (lf 303139) (lf 303139)) (lf 56629748359175) (lf 1585320401457250336) (lf 3375445))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d252fc32512c1 0xdc41834a6187f6 0xc1a531c1210446 0x1c7a532c121043e) (w 0x29a61c88a678dca 0x1362535c4bd09ed 0x99a536c6ff0d6a 0x1c7a537c3970736)) (q (w 0x1d243074a718d6a 0x29d643f883894e7 0xc0253bc46b0149 0x178c2804a7986ce) (w 0x22244054a7b8dae 0x29fe2db8a6894fb 0x209c540c87f10f9 0x17ec542c6ff1507))) (q (q (w 0x2fa543c6770ad2 0x1b143954a898566 0xfc1f84a8b8d7e 0x1c3427484eb0cfe) (w 0x1122546c4c90de2 0x13aa547c5d90b9e 0x1c32548c70d0d8a 0x12f426d4a938dde)) (q (w 0x54436b8504952b 0x2a664448886952f 0x1c0c38f8a9b90f6 0x7254ec6e50b86) (w 0x13e254fc14b029e 0x2a8e25e8aa1828a 0x140e28186bf0a11 0x142609383ed09d9)))) (q (q (q (w 0x2a963a7874d1385 0x2a9451a875b139d 0x1b8435e870c954f 0xe641334aa5954a) (w 0x184431b4aa9872a 0x14ac29989f89557 0x281c2948a18955b 0x149c4644aad955a)) (q (w 0x2abe55688d7118e 0x2ac6299853113f9 0x2ac4519852f140d 0x231c29688cc9563) (w 0x2622558cab111ae 0x21a2559c9870a52 0x1c4255ac8871112 0x13aa55bc6ef0e7a))) (q (q (w 0x22243ff4ab9823e 0x217c35d4abb9016 0x196c505485f8eee 0x1fba55ec6e10d9e) (w 0x14944b74abf90f2 0x1bbc3884ac192d6 0x2b161b48ab69587 0x2b1e46088d911b6)) (q (w 0x221c564c8891049 0x1372566c5ff1597 0x12f427a8acf9576 0x2b4e3a4860895a3) (w 0x2b564fe8529141d 0x2b54297852513f1 0x1f0e43787c295ab 0x2b5e4fe851d143d))))) (q (q (q (q (w 0x2b5c28c852f13f5 0x2b6635c84f495af 0x2b6e423885d1021 0x188255ec73f1579) (w 0x21fc4004add8d72 0x26fa570c82715bf 0x202a571c9bd0a52 0x209c3004ac99592)) (q (w 0x2b9e400877115cb 0x20aa574cac909e9 0x1b9438d482b905a 0x200e437880295d7) (w 0x1c6a576c5d50a09 0x2b3438f4aef8d6a 0x26f429789c295e3 0x282c2978a3695e7))) (q (q (w 0x2bde372871c95eb 0x99a57cc6ef0e1d 0x81c10d82211476 0x2bf6206850295f7) (w 0x2bfe4d185291349 0x1b94580c3850e3d 0x2c1639d8ac29607 0x23ba3c4c7890291)) (q (w 0xc02583c8e3023e 0xb1c1334b098d82 0x285c5378a1c9617 0xb541e04b0d927e) (w 0x2c46259860e961f 0x2c4e476852f11e5 0x2c564b5811f12bd 0x2c5e4fc811f130d)))) (q (q (q (w 0x2c664bf811f1349 0x2c6e4cb811f1431 0x287258ec67f0e29 0x1fd258fc99b023e) (w 0x94c21a87b91046 0x19bc34b82669643 0x2c961ae836d1647 0x27ec593c6d30dc1)) (q (w 0xb9c1804b29940e 0xee2596c1131657 0x103400e4b2f85aa 0x2cce10d83069663) (w 0xefa59ac3690e21 0x1db43dd4b37873a 0x131c27547bb84a6 0x86c53783b89673))) (q (q (w 0xdd43884b3b86d2 0x2cfe3798266967b 0x1e2a54bc5e7152d 0x4644c4478b90ce) (w 0x13aa583cb07022e 0x1db43c74b418b2e 0x2d0e13d82668f1f 0x27be4ab89ef0039)) (q (w 0x20125a2c6810e29 0x13745a3c83d10ba 0x4442784b498c42 0x13821f4c3e90b2a) (w 0x20b44034ae795ce 0x2cc61e78b30900f 0x21aa5a5c86f10d9 0x9fc1334b4d95be)))))) (q (q (q (q (q (w 0x2d461cc8395169f 0x21025a9c5d50a05 0x1bac38f48419112 0x2d5e2c6860696ab) (w 0x1b823dcc7b904a5 0x15543074b598d9e 0x2d762c88b3c96b7 0x63e268818f0aa5)) (q (w 0xefa5afcb4d0dbd 0x29c427b4b6185aa 0x1ddc405888716c7 0x2d9608b817a910f) (w 0x2436480890d0039 0x2d9e0a88153029a 0x250c4ee8a9f1225 0x2a7c4884b6996ce))) (q (q (w 0xf0254fc9d9127e 0x21bc4404b6b86de 0x2dbe2b6870296db 0x17f25b8c5470d99) (w 0x15543814b7383e6 0x2c062d28b0096eb 0x2dde4df87431439 0x21425bcc11502f5)) (q (w 0x1a3c5bdc435157e 0x2dfe437880e96fb 0x21bc3f34b81911a 0x108c5c1c8290fcf) (w 0x2e1e377872a970b 0x1edc5c4c8670ec9 0xdcc1334b8b8012 0x2e243f84b8d86c2)))) (q (q (q (w 0x1c0a5c4c4350012 0x1c0a5c7c77110fa 0x2e463008a839506 0x13d25c9c8670fe1) (w 0x21fc3f24b958b5e 0xd141804b979002 0xd8c1bb82669733 0xdde565871e86c7)) (q (w 0x2bc61c485b715e1 0x3b23b5c76d0ed5 0x21dc3f6476d85ce 0x18725cdc4350efa) (w 0x20e426c8b9d8d72 0x17da41cc7711002 0x16dc5cfc88f1056 0x20b44094ba194fe))) (q (q (w 0xdf4371871e9027 0x1c0c1d48a669747 0x209443d888d0bf6 0x202c40787770ee6) (w 0x159437284bd09ea 0x1dce37286fe8753 0x136a5d2c6f10d99 0x1c0a5d3c5670206)) (q (w 0x2ba42fd4ba98dca 0x27141ed89bc95d3 0x2eb625e84f49757 0x17ea5d7ca830bf5) (w 0x1bdc1334bb19592 0x1fae41687ea9767 0x2aa23cac7750f29 0x2ed61e083bf06d6))))) (q (q (q (q (w 0x238a5dbc3db09b1 0x200c4404bb981f6 0x1d9c3b280089777 0x1d9e55d8b948ecb) (w 0x263a5dec4bd09b6 0x268a5dfc98707b6 0x1bfa5e0c9ab07b6 0x3fc4bf4bc388aa)) (q (w 0xfce02083f2978b 0x25fa3e3c7750f8d 0x258a194c3290646 0x62c0df4bc78eb2) (w 0x1dd63ba87c4837f 0x1f161f183dd13fd 0x18025c5cb8b04a5 0x1cfc4be4b839706))) (q (q (w 0x1ede3db82529793 0x18725e5cbbb09b5 0x1fc421a4bcd8d66 0x2f3e1ac82668fe3) (w 0xd7e1b8835f04cd 0x1c0a11dc2090475 0x200443e84d90d6a 0x6342a943718ee2)) (q (w 0x2b9a3b8c6f50bc2 0xa0418048018ace 0x21f619189608503 0xc7c4c04bd192c6) (w 0x1fa2194c329133a 0x3fc5dc47e990ba 0x2f4e35b871e9773 0x13623c9cadf0f25)))) (q (q (q (w 0x1d7c0044bd58ac6 0x159c26d475f8ec2 0x159c2fd476191fa 0x2f660f885fa97af) (w 0x2eca1d4c5af0751 0x1e4c26d4bb38ce6 0x1ddc40584f88f27 0x2e523bbc4db0ffe)) (q (w 0x1cb25edc5af1762 0x12f45ca4bdd8dde 0x2f862b388e497bf 0x6f25f1c135120d) (w 0x2840e14be58312 0x13ec56485fe8143 0x25b42d7897c9593 0x2fa60c480ec97cf))) (q (q (w 0x2fae08185671779 0x34a5f6c31d12c1 0x6340de4bef810a 0x2fce07784da97e3) (w 0x2fd61a981e5175d 0x14125fbcbab09b1 0x12642fb4bf9898e 0x4b4033817097f7)) (q (w 0x10d455f882097fb 0xaac05f45c98b92 0x2ffe044817a957f 0x2fba5e7c365179d) (w 0xc7c4d44bef85ae 0x1c1c5dd84d89803 0x131c2764c0387b6 0x301e4448836980b))))))) (q (q (q (q (q (q (w 0x30262e183890e3d 0x15cc54a8bbb0e05 0xf02605c3530206 0xc0401e822904f6) (w 0x18dc3598722981b 0xfec2e184fa981f 0x13e435c86369823 0xeec1608bce9827)) (q (w 0x15cc54a4c15877e 0xf041668a6e982f 0x145c5934c198776 0x58e0b184f89837) (w 0x1b1c60ec27b05fd 0x2aa260fc27f0e1e 0xbfc1dd8c0d044a 0x2f605e81da981b))) (q (q (w 0x136a610c0b501a5 0x60c5904c238ae6 0x21bc4464c258302 0x30a629186e0984f) (w 0x306a5cbcb970849 0x2db441d4c2b8eb6 0xf6c56e84dc985b 0xf0413d8306985f)) (q (w 0x30ce2e18a5a9863 0x30d65358abb09b5 0x30de1b48a53179d 0x30e61ad836b04cd) (w 0x67261dc79502d1 0x9f40dc81c30afe 0x1e4c0b44c3d8782 0x30fe5d584dc8f27)))) (q (q (q (w 0x2f2e2b98bcb0e05 0x310e07d8c418dca 0x964172822905fd 0x1a2c3468b20988b) (w 0x312635c863a988f 0x5e2625c0410451 0xfec3bb4c4d80aa 0xcc1814777897a)) (q (w 0x29a2627c11b02f6 0xb0c1df4c518b86 0x2aa41b28c0c98a7 0x12b6256860e981b) (w 0x60c2a14c558b1a 0x31665dd870498af 0x21bc41d4c5b89be 0x317631483029077))) (q (q (w 0x1e6a62fc6750e1d 0x315c0d588171112 0x211262bc4c30306 0x2a3c4824c27984e) (w 0x2aa2547c985132a 0x31861dd83c1059e 0x1dda423c85d108d 0x129c3064c638ae6)) (q (w 0x129c2e8860c98cb 0x31a60418b7898cf 0x247a635cabb09b1 0x31b65138a5d0b86) (w 0x31be3118c2d0e09 0x5d241ec85d1079 0xc1a42ec1790062 0xa841df4c71822e))))) (q (q (q (q (w 0xd945e78aa90543 0xf041668aa898e7 0x2d415a4c758776 0x2f3c6398aa90582) (w 0xf02639cc7506ca 0xe6c5378bcf059a 0x1b1c1804c77982a 0x1554077871118f3)) (q (w 0x188a63dc4d909ba 0xc0410786c718be 0x2db44364c5f860e 0x1b94436c6df0e06) (w 0x31f662484f896db 0x13ec63fca7d10d1 0x2db2640c3fb0dbe 0x2ad436f4c838ae6))) (q (q (w 0x1b7c63f84f6956b 0x4a2643c4bd190b 0x1d5438885890b22 0xd0a644c00b0026) (w 0x2e045354c8b8316 0x323655a8a669703 0x323e0188033060d 0x2d3636f8b4d09b5)) (q (w 0x3232648c67f0e1d 0x301c4054c938b86 0xfec1ed84f90c42 0xa8c5a14c078c22) (w 0x170c5c08c509687 0x308c47d4c95828a 0x30c264bc0ef022e 0xb945a14c3186ca)))) (q (q (q (w 0x32661e08301060e 0x13b264dcc7f0dbd 0x2eec37f4c9d823e 0x32862e18c86993f) (w 0xc0a111c2231551 0x131c64e4ca38d92 0x329e153872c994b 0x2a72654c4630c1d)) (q (w 0x1dac0044cab8722 0x6c40478c248ed7 0x140a656c1e10356 0xd546564caf8b96) (w 0x72c05680ab184a 0x7843ce87a1039a 0x26dc6498906815b 0x1e761be8a6f1552))) (q (q (w 0x2a72649c0b101a5 0x15cc3814cad8712 0x13640d381ca9963 0x21bc3ff87a109ba) (w 0x13dc405880f1112 0x18e20d3c4bd07b6 0x2d7c61147a18c22 0xc0a407c4bd1017)) (q (w 0x21ac36f42818502 0x34005815c9967 0x32de1fd89c6996b 0xeb43ebc7d90fad) (w 0x184431d4cb99122 0x1cb265ec3fb1977 0xfac1144cbf9766 0x310a1f5c30309da)))))) (q (q (q (q (q (w 0x16c0664c43897a 0x4c0ac4cc180aa 0x2aa41df415982b6 0x4c005812882b7) (w 0x211643788448253 0x330e1b6835d04cd 0xdea662c1031845 0x2f7212fc25504be)) (q (w 0x30d2663ccc3054e 0xd42764c35897a 0x474665c17b1993 0x32e46044ccd8d7e) (w 0x1e8a65cc3890dca 0x1b9460447a38fb2 0x26d41a788e4999f 0x1cbc34b8bb299a3))) (q (q (w 0x279c2244cd38e66 0x19cc36186f50c7e 0x2e4c3ee46c38e56 0xc0a5c9c3e5086a) (w 0x1b2c341867f1896 0x162455c84f11522 0x26d2625c11f0a4a 0xf0266ac91f028a)) (q (w 0x1cba66bc365059e 0x33665d98267073e 0x3264363866d0e1d 0x32661b483bb0602) (w 0x1cc639886bd0e65 0x1cce60f8b3f0e21 0x28fe50483db147d 0x8a266dc2e702b9)))) (q (q (q (w 0x2a2266ec0390506 0xec53b44938926 0x2a2602d8abe94ef 0x1be255fc20719b9) (w 0xf3c20946f98ce6 0x105e1e784168827 0x10521e9c3d30c29 0xf442694415879e)) (q (w 0xfc61e683f089a7 0x1a1a11ec2090479 0x81c11446158cda 0x8ae103822a8453) (w 0x32921f9c3cd07e5 0x81c5a146878a26 0x29e608b8a789687 0x19ea33ec6650cf9))) (q (q (w 0x804119467b8cca 0xb8e10182e28467 0xf921f3c3c507cd 0xf1c20243e5878a) (w 0x10261e38408880b 0x862203c3c7080d 0x199c348421983fe 0x1a3e333868e8d23)) (q (w 0x3042309c6690c25 0xdcc60f4c11826a 0x31161318c44983f 0x2a3263bc74918ed) (w 0x15b45fa4a8d888a 0x32961da8cc697eb 0x311a62bc5bb18ad 0x81c59d4c478cce))))) (q (q (q (q (w 0x30f612c8c3c9677 0x223cec9b10f39 0x1d8c00447698ed2 0xb63b7802c8013) (w 0x94a027c779009d 0x1efc17142538f6a 0xce63e4833885c7 0x10d23b1c7ed0869)) (q (w 0x1fcc21a476f8fde 0x1ed63fa84348ef3 0x117221ac7f70869 0x205c2a1445d8ff2) (w 0x1f2640c85428f7f 0x150a3f6c81d0a85 0x20c430945439036 0x1fce41a86128fdf))) (q (q (w 0x1aea309c8330c25 0x218c35d47f590c2 0x1aee43286ba8fef 0xb23dfc8890f7d) (w 0x21fc19c402d90fe 0x117643f845c8673 0x1fd23e4c87f0f91 0x21bc3fb47f590fe)) (q (w 0x1fb641687ec8fef 0x13a3cfc7d90f3d 0x21dc129404f8fb2 0x1d8e43b876284a7) (w 0x223d4c8790f51 0x21e43b7400990f2 0x1e1643387848edf 0x1f823ecc8670fb9)))) (q (q (q (w 0x219c3f747dd90ce 0x1fbe42b88548fc3 0x1ff23bcc8570ef1 0x208c3b447f99046) (w 0x1ed641187b48ed3 0x1eb23c0c7d30f01 0x1f4c3cc47ad8fa6 0x1ece3e987b28f33)) (q (w 0x1dfa3c3c7d30f0d 0x27ac00e477f8fa6 0x10fe21f801c8fa7 0x721e8c3d10039) (w 0xf0c00e43cd879a 0xf3e1e7801c8787 0x7221cc4390039 0x259c00e4445888a))) (q (q (w 0x205e4f2801c8ffb 0x7240cc9d50039 0x26ec00e481b93b2 0x208e4f9801c903b) (w 0x72416c9f70039 0x268400e483193ba 0x20d64f3801c9067 0x7242ac8c50039)) (q (w 0x261400e485793c2 0x218e452801c90c3 0x112200ec8eb0039 0x24dc224401b8036) (w 0x46008844890cb 0x219200bc0170891 0x254c3e9444992a6 0x83610683d28fa7)))))))) (q (q (q (q (q (q (q (w 0x1fca1e1c9350785 0x81430943d3840a 0x1f8610287e08c27 0x205a3f9c9250ff9) (w 0x24ec40c47fd9292 0x206649f881a902f 0x208a40dc9311039 0x2574416481d92b6)) (q (w 0x20b64a188309047 0x20d2418c92d1065 0x22e442a4833929a 0x21564a28856906b) (w 0x218a42bc92910c1 0x237c00e48619132 0x218e21d8a8c803b 0x3292432c1ed15e1))) (q (q (w 0xdac61e4867875e 0x1e76496879c90df 0x21de38386750c59 0xc0c14080330451) (w 0x5c00d89ee90f3 0x5a43fca4f0022 0xc0a444c5cd0bae 0x1fca44cc22105ce)) (q (w 0x25fa452c10d023a 0xe8a462c3250656 0x1bbc5c3872f0562 0x13141fe876491d7) (w 0x117249bc4f709f6 0x15d41ec80910936 0xf6c50540918cee 0xe0c4db445d9482)))) (q (q (q (w 0x87c181449b8712 0x259e253860692a7 0x132c1e649858bae 0x26ee2788ab91343) (w 0x330c433839b077d 0x27561ea84ee90cf 0x276615182af0199 0xb944eec03d05fd)) (q (w 0xa8c13389e1988a 0x32641e083bb183e 0xc1c55f81c293cb 0x130425f8b8893cf) (w 0x27ce07d84e093d7 0x27de2b380fb15cd 0x1882546cb830849 0x3bc35c8307041e))) (q (q (w 0x29d455fc4e109b2 0x9fc59f4af195be 0x1b8259fc7150e22 0x1cba5c1c6d30a22) (w 0xda44f24c3d8dde 0xf4142822893cb 0x1c4436382ff0602 0x27841804c458e2a)) (q (w 0xb0413349e185ca 0x4bc3b24ca5859a 0x331e1be83b6825f 0x1c4a5aac5a916a9) (w 0x16ac2fd4cdd8d8e 0x322e1728c8a99bf 0x3386267815501d9 0x338e087818905ce))))) (q (q (q (q (w 0x2d54672cacb0bf5 0x1362673c5570b52 0x16a42fd4ce98aae 0x30f2676c55719d7) (w 0xe744834cef8dae 0x155c66f4cf1936e 0x33d62ee887e99e7 0x33aa67bc61910bd)) (q (w 0x16dc3904ceb8ab6 0x11b43884cf98722 0x33f62058a7a99f7 0x206a67fc12709d5) (w 0x340600880170036 0x1092681c09701a9 0x5c4114d0587b6 0xef2683ca570022))) (q (q (w 0xe3438f4d09873a 0x81430f8946871b 0x4dc0974d0b83fe 0x2bf60ab8afc825f) (w 0x343644887a30395 0x1d921abc7cb06ad 0xec1f847cb81e6 0x344633586fe9a1f)) (q (w 0x344e092850f09d5 0x1c0a68ac5e50a05 0x34661a58d178dd2 0x27ba68dc6d70e69) (w 0x1c7268ec15502ae 0x136268fc293052e 0x2be2690c3c9078a 0x1a243584d238e7a)))) (q (q (q (w 0x349e3418a6e9a4b 0x19943b1884b0cf9 0x34263a38d089a53 0x127c3fdc7630ff5) (w 0x34b639c8b869a57 0x3442697c73919dd 0x9b43834d118cca 0xf8441c426d8cf2)) (q (w 0xd1c68b4d318cee 0x11345e686fe868f 0x13431d4d338cee 0xa5c14887a09a6b) (w 0x21c641e88708523 0x136c27083e113d5 0x120431b4d379a42 0xda41b388fc9a73))) (q (q (w 0x34d60258d349a77 0x267269ec6110c39 0x15e269fc9b50ea6 0x1d9440f80f301e2) (w 0x26e2078c7f10ef2 0x35064f885798ea6 0x350e33586670e35 0x35161bf86ed0e3d)) (q (w 0x29444e48ac514a9 0x1ce43a989d09a8f 0x273c3a38a5c9a93 0xa540e64d499a92) (w 0x116430e42938526 0x11663498730852b 0x344a6a5c6111a69 0x125c2114d13898e)))))) (q (q (q (q (q (w 0x353e02083cc9a9b 0x8a26a8c49d0849 0x16dc6464d538d06 0xda44ad8c369aab) (w 0x131c09284ee986f 0x35661be871e9aaf 0x34026a7c2071a9d 0x114441c4d019396)) (q (w 0xb6444f4d5b889a 0x357e429868e9abb 0x358627684670b3d 0x2be26b1c695170d) (w 0x359e1b98d658d06 0xf3a561c7391585 0x11445364d698036 0x213433d444d889a))) (q (q (w 0x113413b8a6d8f6a 0x15943008b6d0dfe 0x1a3a226c6e519da 0xd345c54d6b90b6) (w 0x35b639c8d669717 0xb9c089828107d5 0x2e143004d6f8a12 0x1d1c5378cd2970b)) (q (w 0xb0c5378cbe99a7 0x108265fc747059e 0x21643474d7187be 0x349633a8d249ae7) (w 0x2ba6bac38f0f71 0x140a057c1cd0f02 0x119c1f8478187ea 0x44c6bbc4eb09da)))) (q (q (q (w 0x1bcc3874d79801a 0x33966728a669af7 0x33bc5c382b119b1 0x16dc52e4cef9ace) (w 0x1a0c3874d7d923e 0x2eba6bfc267171a 0x360e2db8d818dca 0x119c6c2c01107e1)) (q (w 0x1ed26c3c4eb09da 0x1fc26c4c5b30b52 0x33a26c5c5b30b52 0x6c6834ce9897e) (w 0x14442754d0794ae 0x1cdc57c4d8d898e 0x30541588bce9b1f 0x17ea639cc7518e6))) (q (q (w 0x15b42fd4d918aca 0xb3c16182669b27 0x19cc3958a569b2b 0x82c10382fe9b2f) (w 0x365e3378d969b33 0xc0a6b3cd6714dd 0x36541dc4d9b8d8e 0x29bc34d87309b3b)) (q (w 0x237a6cfc365179e 0x30741334da186ce 0x1cbc1dc869b0d8e 0x26d26cfcd9f0e62) (w 0x1b8c3964da38aca 0xd141b84da5975e 0xd9c1834da795e2 0x244463988a69b53))))) (q (q (q (q (w 0xf026d5c93f142e 0xd9c6cc4dad85b2 0x10346b44daf91be 0x44c1e7440d8816) (w 0x35a62638508879f 0x136a106c6710419 0x27741804ae195c2 0x36c626783d093bb)) (q (w 0x36ce2fd8acb0e35 0x36d634085931525 0x36de16280b501a1 0x36e634b83a10e59) (w 0x36926ddc7651b15 0x2f3c66986970b4a 0x36961dc834506ca 0xbfa6dec9e11b39))) (q (q (w 0x1b0438789dd1aa6 0x1c46a84d538d7a 0x36fe3d682189aa3 0x187269cc3f91a71) (w 0x275a1ecc3d90cee 0x11a41f84dc19a42 0x11e423a86369b87 0x2c404b881a9b8b)) (q (w 0x1a426e3c0d301aa 0x10744e94dc990a2 0x3426e5c3c7078a 0x17fa6e6c0d3005e) (w 0x177428045b58b6a 0x374613a82189b9f 0x374e1f180fd09c1 0x1b7a436c6b510d9)))) (q (q (q (w 0x375e4148dd59696 0x147c3704dd98bf6 0x313c3f94ddb8da6 0x25c26eec14b029e) (w 0x13641ed8ddf8c9e 0x29ac6f0c80d15be 0x10ec2ce4de3897a 0x16c4481459d8b46)) (q (w 0x17ec41588728b47 0x379e32d89689bcb 0x37ae27d8de987f6 0x344069802f014d) (w 0x37be0fa8bd69bdb 0x18326f8c1170601 0xabc05f44a38946 0x258a05fc1d903ae))) (q (q (w 0x37d61cc8df397da 0x257a6fbc74d0dc1 0x1d045ac4df997da 0x37f625e8b4c9bf7) (w 0x257c6ffc32112c1 0x24944bb89e51c03 0x1fca701c65b12f2 0x5d40bc810b00f6)) (q (w 0x19fc1a0870e9c0b 0xf041518c1f04ce 0xd06492897706d2 0x258c3aa8e031c02) (w 0x307e32d897914be 0x380e041811b02f5 0x203c4b64e059c0a 0x42c47087f302a6))))))) (q (q (q (q (q (q (w 0x38140778b15022e 0x381e297895f1c06 0x30c63a48c3114dd 0x30c4704cc9512f9) (w 0x5346b7896d12d6 0x5ec03d87f301d6 0x258452f89631c0e 0x37fc4af8e031c0a)) (q (w 0x24944bb8c1f12f6 0x240c32d89790a5e 0x32663aa8c98983f 0xeec1df83591b29) (w 0x25ec64a897d0e92 0x257c6b7896b1932 0x534190896312da 0x1fcc4b08a5f01d6))) (q (q (w 0x5d40bd808300f6 0x25e4297892512ee 0x3ae60f89030cb6 0xeec1df82a7179d) (w 0x25f42d287490e62 0x258c4b68c95186a 0x258452f857302a6 0x42c09688e10fe6)) (q (w 0x2c547018e05022e 0x14bc492897712be 0x307c481865b12f2 0x30d2075c0eb01de) (w 0x3aa6b7c5c30ae6 0x3ae32d89791bfe 0x1d541dd83691c01 0x3ac4bd8a5f12c6)))) (q (q (q (w 0x3ae32d8979183e 0x38140a5814f0fe5 0x2584190895f1c06 0x14bc32d897901d6) (w 0x307e3a8870c81d7 0x38165608b1502e9 0x1c32703c58909e1 0xd041dd4e0b8cfe)) (q (w 0x25dc1b489e50683 0x38363aa89e5924a 0xc4c4208cbd1bbd 0x25cc54a87770ffe) (w 0x37dc60d86d112da 0xc8408189790a62 0x16444708e0d12be 0x258407589690aaa))) (q (q (w 0x1aa43074e0d8eaa 0xe9c2f88531154a 0xa8c3994e0f8eaa 0x257c1b483bb0782) (w 0x383470789790642 0x1d544b0892512ee 0x25e43548aa48e67 0x183c625895f0642)) (q (w 0x1ccc4b58ac10b12 0x17c449283a70eaa 0x1aa4386473392c2 0x32f2552c60f0d53) (w 0x2104706c4f90626 0xf6c26c87ff14fa 0x2a942aa864f12e2 0x25cc4b584bd07f6))))) (q (q (q (q (w 0x1b4462586bd12da 0x14c43a68df71836 0x297c18e897912be 0x25a4492873312c6) (w 0x32ca399c96101d6 0x25e2552c3db1b4e 0x297c4b14c4b94be 0x384602082289c1f)) (q (w 0x257c58a887902f5 0x38561fd89729c27 0x15c4b08b010a05 0x2a544b6815302f2) (w 0x21ec4408a991006 0x1fcc1a785731752 0x45c085811b11c2 0x1b944af80ef162a))) (q (q (w 0x155454e4a9592fa 0x2dfc551896b1376 0x31444b9888d07f6 0x240c43c896d0c82) (w 0x1fcc0a580e9029a 0x1b824ddc053124a 0x257c62786c10eae 0x3a45cc4a9d8a62)) (q (w 0xe1454e87f31376 0x5d40bd805312c2 0x257c6fd897d152a 0x297c4bc8bed0a62) (w 0x1ccc4bd80eb12d2 0x1acc35c8c5a81d3 0x20fc40384de952b 0x2a54382861d0d6a)))) (q (q (q (w 0x2a7636f897889bf 0x2b7c60b815312d9 0x46c43588e10fe6 0xc844af86df16ca) (w 0x384077873312f6 0x3802580c96102f2 0x2e6640788e1022e 0xd141b38c8311c1)) (q (w 0x2f3c161815a97db 0x240c64a896098b7 0x335c62d8c609c2f 0xc8464a895f1206) (w 0x1d74492897712c2 0x258c3518cbe98b7 0x32fe4bb892501d2 0x32fc3678dff12f1))) (q (q (w 0xe5c1dd8bcf12be 0x24944bb82c31b2a 0xe5e07489630eba 0xc844bc85311bf5) (w 0xe6c5e7896112be 0x25dc1cb83bf0782 0x3a44b1875d124a 0x2384631896c997f)) (q (w 0x25dc1d28c3902a2 0x318e096833b124a 0x54c70ccc9512d9 0x97c48181150fe6) (w 0x25a44b08c631bea 0x25f4399897b01d6 0x1d741e083bf197e 0x38407780e912c6)))))) (q (q (q (q (q (w 0x318e4af817b02f2 0x258c3ae85310dc1 0x38645604df581d2 0x2c5270cc5f10a32) (w 0x240c70c817b1602 0xc844af8cd702b6 0x25ec492897712c2 0x3a44b1875d0e66)) (q (w 0xe9270cccbf12fa 0x229408c814f04be 0x238212fc33b023e 0x1ddc631857306ce) (w 0x25cc4b6825f12d6 0x191436980ef025a 0x14c46fa817b02f2 0xefc1e08e1912f2))) (q (q (w 0x1ccc4bd80eb12d2 0x32fc07489630eba 0x1ddc60d896c84bf 0x1abc4b9860f0aaa) (w 0x3bc4b1875d0c8a 0x2c044bc4c63825a 0x3a4075896918c6 0x2c060bc817b04be)) (q (w 0xbd41ec8213188d 0x21143e1883b0c6e 0x19dc38247c38c22 0x315c3e18881015a) (w 0x25c430783fb0aaa 0x191432786af12e6 0xb6c1c885c312f2 0x25b41a981e10642)))) (q (q (q (w 0x54c47089611206 0x2c544528119029e 0x3bc0968b0112d6 0x2594491817b02f2) (w 0x1d74075896912ea 0x25ec65f897d0dca 0xcc416c889b0e66 0x24944bb825f1b2a)) (q (w 0x25b212fc0e912c6 0x1464560897918b6 0x32fc4be825f0a62 0x258c399897b0be2) (w 0x324046425f81d2 0x3261d981dd00a2 0x258c2988c5b12f1 0xece399897b01d2))) (q (q (w 0x3bc3998b9912f5 0x1c12357c3b302ea 0x109430d849516b6 0x217c3f4888305ea) (w 0x1ffc40288070eea 0x377c1ed84dd1012 0xeec1a2896105b6 0x2c063ad84bd0dca)) (q (w 0xd141b58c4111c1 0x2c045548c61097a 0x25a4033892512ee 0xcf40cd4b018eb6) (w 0x7740ea83bb0b9e 0x2343608051181a 0x45c639810b0dc2 0x25e43ad8b0112be))))) (q (q (q (q (w 0x5d442e80ef0d5e 0x25ec075892512ee 0x97c07489630e66 0x1b0437046af8766) (w 0x18446ef4b019bba 0xfec27c880d0fea 0x2e66322897296b7 0x2c044af82db16b6)) (q (w 0x25a4399897b0dca 0x4b41d984bd01d6 0x2dd2580c6af12c2 0x323c5408609068a) (w 0x321c4af886b0b4a 0x2c044bc83210dbe 0xecc399897b0dca 0x52c3f98961025a))) (q (q (w 0xece12f86af00a6 0xc844af8bed191d 0x1fcc1d9875b12f2 0x1abc029814b12c2) (w 0x3a44b1873312f6 0x1ccc4bd8e1704be 0x174402b84168767 0x2bb2357c5050a0e)) (q (w 0x258a576c51902a2 0xecc4b680e91856 0x23841618c389603 0xefc1a28b6d0ae6) (w 0xdf449289770776 0x1441e84b5b991a 0x7740ba885d01ca 0x1d745ad4aed95da)))) (q (q (q (w 0x240c0a88aec96b7 0x146449289610722 0x5443c04aed86fa 0xe4418789030c7a) (w 0x2bb436c896112e6 0x169428c825f0e32 0x212c2de87628c7b 0xf6c630867b1206)) (q (w 0x10941a2827707ae 0x155424a8b6d0dfe 0x25dc3ae86090c1a 0x1b94492897512ca) (w 0x21cc3f5886b1502 0x1c7424085a50dbe 0x210454c8b5b0c7a 0x2c044bc86df10d2))) (q (q (w 0x25a41d9896d0a32 0x19c074896301d6 0x1ccc4bd86e504be 0xe6c5e78e008767) (w 0x24944bb83bf0782 0x25f21cbc3970c7b 0xe5a1d9c3b3197e 0xe5e07489630e92)) (q (w 0x327202ac0550c7d 0x52c36587f3006a 0x2a6462889031bba 0x381402986df10d2) (w 0x97c4b0832112be 0x17c41d98ac112d6 0xe5c4be873312f6 0x1fca1cbc97912da))))))))) (q (q (q (q (q (q (q (q (w 0x1a1c029814d006a 0x2584190895f1c0a 0x25ac12f8979072e 0x32721cbc5f10766) (w 0x257c58a8e1318ba 0x32ac481471992d6 0x1fcc470814b06a6 0x13ac02985550b16)) (q (w 0x193c1f8478182ea 0x139c307845f15db 0x25b466686bf0f02 0x2584367897d1706) (w 0x6040e5445f9852 0x221444087a30f86 0xcc43e144e786a6 0x19dc35880ad1b2a))) (q (q (w 0x315c27387050cea 0x240c1c8814503c2 0x18342d284910bb2 0x226c32784a712e2) (w 0x5c470807506a6 0x161c2c580ef114a 0x13a427685550af6 0xfec38c82db08be)) (q (w 0x25f44b089730dca 0x1b0436786d112da 0x1d6c6148b830d7e 0xecc4b58ac1072e) (w 0x25ec074896304be 0x17c407589690e66 0x25d44b2892312ee 0x16940eb40ad924a)))) (q (q (q (w 0x12740d585fd02fa 0x1d44b4889b03e6 0x53c0bc807b00a2 0x2a644158a7f1206) (w 0x221443d88830f3e 0x3a62b686e50e06 0x3a2075c74316b1 0xc4c31d40e986a6)) (q (w 0x210427a84fb0d72 0x127444d425f94fa 0xc4e03380750846 0x60c1398499188d) (w 0x6ac0d885f90302 0x8443b5427383ca 0x156c0bf8435184a 0x9cc0e584830ad6))) (q (q (w 0x223c0e68c0f053e 0xe440f287a3108e 0x240c40a88111026 0x5e4096814f09f6) (w 0x1f8c41282f50626 0xfec12f879b0f82 0x25bc4ba89651246 0x84616d8045015a)) (q (w 0xf04139c6ab0e1d 0x196c4b48211068a 0x2f9c35e86d112e6 0x1d3c5c186e112da) (w 0x3ac4be80e912f6 0xc74190896312f2 0x229407780ad12de 0x3a64b0811911c2))))) (q (q (q (q (w 0x2094108ca7d09ed 0x1b82198c5f70627 0x2bb21cbcccd0eb2 0x13b4275842d08ce) (w 0x258c1cb87f30996 0x37fc4bc8961063a 0x3a40bd817500a6 0xe5e033842081d3)) (q (w 0x17ea1d9c6e517e9 0xfec57443138626 0x117e5d4897a885b 0x1872273c65b07e1) (w 0x15b46ec45fd8cea 0x1c1624e89688d57 0x330c1dc86a11a45 0xeca350cbdd0d2e))) (q (q (w 0x2e3c44543b38b6e 0xd4c38cca670dca 0x168c4b647818ada 0x1e6e39e8bdc8b47) (w 0xc4a3e0c07d02f5 0x1f0e4b68be7097a 0x1fca452c74f0dc1 0x29f45354ac180ea)) (q (w 0x2c063a586e095db 0x17ec2b28b5992f6 0x2dd60758be696b7 0x2a6427b83110e3d) (w 0xbc426d4b8f94fa 0x2e3c43d87ff0e06 0xbc625e85650dca 0xdbc1dd8b510e1d)))) (q (q (q (w 0x37a45f54b51976a 0x1b444b98b5111c2 0x25ec3a788a50d7a 0x2dd4075897d05e2) (w 0xc744b1892512ee 0x2b44b7832112f2 0x25844b680e912d6 0x2dac35e827296a3)) (q (w 0x9ce3a788a506de 0x25ec53f80eb12f9 0x223c5d388e104e6 0x13dc406881315be) (w 0x2d4448181450b62 0x2b44b7896d097a 0xc744b180e912d6 0x3a64b0832112f2))) (q (q (w 0x9ce44d849d0bed 0x2c9a5a8c07b07a1 0x258c4bc80e90eb2 0x3a64b0831d0642) (w 0x323c3f982e714f1 0x2d941b3817500a6 0x45c0ba4b27822e 0x2c025b2c0e912be)) (q (w 0x25ec1ba83010d82 0x2b925bac95f022e 0x25a41ed849d1b4e 0x1fca572c5650cb6) (w 0x14c43c807d05ce 0x2b925f5c11702f6 0x2dd4593896303f6 0x226c625895f12d6)))))) (q (q (q (q (q (w 0x25bc4b88b6517d6 0x257c5938963015a 0x1b3c3e14b6581d2 0x193c4bc47c38da6) (w 0x257c593896314be 0x105a5b2cb6501d2 0x10b2246c505091a 0x1f43f9442d897a)) (q (w 0x5d40bd814b029e 0x5e25f5c90316eb 0x2fd603a8bed829e 0x2d6e5ad85b71791) (w 0x2d6c4138da716b1 0x196c4b5896907b6 0x7d42b386d31bb6 0x2d94470864f12e2))) (q (q (w 0x2b44b780e912be 0xf6c6f34b5992d6 0x17ec4138adf09b2 0x2d644b684bd0b62) (w 0x193c4b881f50ace 0x2b44b78b6511c2 0x42c3f94b5992d6 0x2d6e5fa8b750236)) (q (w 0x257c44d8b591206 0x2b944bd4b5981d2 0x25ac3278b0112e2 0x2dd60fa86d315cb) (w 0x12742d78abd17cd 0x2b7c41386010bf6 0x2dd44b684bd09b6 0x7d44b5856701de)))) (q (q (q (w 0x21e40968176957b 0x2b9432786c10f86 0x7d44b5856712d6 0x2384056896f157a) (w 0x2d64074895f16ca 0x2af66eb8bd68f87 0xeea3e1c7c31895 0x226a572ccd714de)) (q (w 0x7940f9890316b6 0x2d6e2d88a6a96b3 0x5345bac90312da 0x29aa5e4c12d0296) (w 0x54c5ba4c0f828a 0x226a5bac12d029e 0x1d403d87058e0a 0x5d25bacb7502f2))) (q (q (w 0x21743f94c578216 0x1f43824c5b98ae 0x1fcc08d817b1c06 0x18045ba8c5b1792) (w 0x23845ac85671bae 0x3a44af896b16ca 0x168a382c0ad12de 0x1b7a5bac14b029a)) (q (w 0x326c3824bc990d2 0xd141b4845e8e0b 0x2cae0858b2a88bf 0x127462dcdd70c01) (w 0x25cc216896898bb 0x191432d896d17ce 0x2d642b387591bb6 0x25e44b1896b01d6))))) (q (q (q (q (w 0x2d9447087c30e0a 0x3a44af80ad12de 0x1043148228885b 0x327418182810e0b) (w 0x10b408f86bf0d82 0x383a3e1c0e912be 0x1f0c370897906d2 0x38423e1c0e912be)) (q (w 0x1c3c64e82850c56 0xc0418386c70d96 0x257c216811f0f86 0x1ec0bd428581d2) (w 0x164c314804107e2 0xb9c64e8ab91a9e 0x47c18083070d96 0x18a6074895f085a))) (q (q (w 0x13c436587050605 0x18a438483731572 0x257c216811f050a 0x1354709428581d2) (w 0x5ea1b9c64f0d96 0x196c1f88629806a 0x327455c84670c9e 0x3a44af811f06e6)) (q (w 0x10b44b18a5f12f2 0x5ec02987f286e7 0x1b2c2658175189e 0x18941144709823e) (w 0x189618182810d9a 0x5ea3e1c74712f9 0x1fcc5b2c17500a6 0x151c08f862505ce)))) (q (q (q (w 0x2c9c64e84670b3e 0x1c2455c80ad050a 0x3a44af842d06e6 0x47c3848c9d0c52) (w 0xdce074895f085a 0x14c1c88beb0119 0x25f40ba817b1376 0xc041a286cf12c2)) (q (w 0x10414083eb12d2 0x47c4928c9d0606 0xc4a1f5c6bf0d82 0x25b4312cbaf0d6a) (w 0x14c3f9814d16ea 0x5d40bd8b59025a 0x383c1a28b2711c2 0x155402083eb12f2))) (q (q (w 0x327455c83010606 0x25bc1b986bf0d82 0x257c216811f015a 0x3a6142897b01d2) (w 0x2cda142c15102e9 0x2f3c16183738e8e 0x297c4b1892512ee 0x2f9c4b685b11206)) (q (w 0x25e428e80ad12de 0xeea1f5c0e90a66 0x258c1ce83eb0e8e 0x2f9c2d8890314be) (w 0x14744b680ad12de 0x321c074853312f2 0x14a44b58171025a 0x14744b6853312f2))))))) (q (q (q (q (q (q (w 0x1c42041c08301d2 0x1b1c4b183eb8ea6 0x23841ba830114be 0x15542b2856712f6) (w 0x14cc4bc852912d6 0x10b6056896f01d2 0x240c384c5b1190d 0x1ec0b8812d029e)) (q (w 0x117c3e18c729377 0x7cc54089031136 0x13dc189880d03ca 0x1f0e25e892512ee) (w 0x1f6e3af87db07c9 0x136c383810108aa 0x209c56f8a8106e2 0x21c44d81f30bf6))) (q (q (w 0x1f0c096814702e2 0x12f420c89651246 0x1f0e1b4897b068a 0x21c24987470e61) (w 0x29bc481817103ba 0x16945f385b116ea 0x29e414088e10f86 0x24944bb86170602)) (q (w 0x26ec3f982e701ae 0x14cc4bc851d12da 0x21e4b7852912d6 0x21c18182810451) (w 0x26ec3f982e712c2 0x25e428e896d085a 0x3a4294896b0a66 0x383c04180ad12de)))) (q (q (q (w 0x20e074853312f2 0x45c47085671bf9 0x2b44b7808301de 0x14744b6852912d6) (w 0x20e074853312f2 0x3802043c09b01a9 0x3a429989790106 0x10b66eb85f68107)) (q (w 0x19044b845338b62 0x136453083db12e6 0x209c4128adf14fa 0x1f0e25e85650bee) (w 0x334c48182cf166d 0x25dc2d28be70b62 0x29824ddc96d124a 0x25c44b983db18d6))) (q (q (w 0x2c9e6248a6094bf 0x18f25acc34516d9 0x1b5c4bc8cd3059e 0x3a449289770a3e) (w 0x2f3c4af463d8e8e 0x2cdc1908c610586 0x16c4367890312f2 0x1d1c31e896d1376)) (q (w 0x2b44b7892512ee 0x25c231ec5a512c2 0x5c411280671a0a 0xf746dd49bb860e) (w 0x136c27084c107ae 0x23843f98567008a 0x3bc08b810b0236 0x2dd64ba89651246))))) (q (q (q (q (w 0xcc55480c9076d 0x2dd418381711376 0x21ac4398adf0fd6 0x31842d289690dbe) (w 0x24942db890312ee 0x11341ed8abe8193 0x2b7c53a8a811056 0x32443588730bea)) (q (w 0x1d4c4bd85650dbe 0x25d44b2897718c2 0x5442d98969124a 0x147c4bc85b71206) (w 0x2db2064c51312d6 0xd141b4897b0aca 0x25e4190895f0192 0x2f9c289851f12d6))) (q (q (w 0x2b44b7863d12fa 0x3264b0808301d2 0x121c00680a701a1 0x15342f5819b086e) (w 0x2aa405a81dd03aa 0x21ec22f41d58582 0x25b44b584bd171e 0x2584074851f0a56)) (q (w 0xd9c470856d0192 0x25ec37280ad12de 0x2db44bc444d86d2 0x25ec2b68345089a) (w 0x25bc1b388e106d2 0x12743e1444d815a 0x25b44b58c151136 0x25dc28f852b0e86)))) (q (q (q (w 0x1d1c60a463d924a 0x25e46ec81f31136 0x11344be8a6f0c7a 0xd9c4bd88e10ada) (w 0x24944bb836906ca 0x25a407480ad12de 0x378a226c0c90106 0xb6459b8903028a)) (q (w 0x15943a1849d1136 0x219c4bd463d8f86 0x25dc36787430c7a 0x12745b9463d924a) (w 0x209c48181d51136 0x30d456f812d028a 0x23842b38103174e 0xdb4661835d06de))) (q (q (w 0x18f44be82f112f6 0x14ac4b6896b097a 0x257c19089790a3e 0x25bc4928977089a) (w 0x20c4b480e9015a 0x30d20eac0c912c2 0x1f0c4b5444d8206 0x18f628f852b12da)) (q (w 0x240c3e1c39d0775 0x25b44b58de3028a 0x37644bc851f0a56 0x7ac48148678e8e) (w 0xeec60c839d1136 0x1d1c4ddc92512ee 0x25a44b080c910ce 0x2b44b780e90106)))))) (q (q (q (q (q (w 0x3184481486783aa 0x29f4535814516e7 0x25dc1ed84d90ffe 0x9ca5bac4bd124a) (w 0x2e3c481882518e6 0x24944bb86e5192a 0x20c4b480ad12de 0x219c4be80c912c2)) (q (w 0x25b4295896b097a 0x226a139c0e90a3e 0x25ea5c7c49d1b5a 0x2dd44b882730682) (w 0x147c295896d12d6 0x75407489610192 0x25e2139c08312d2 0x25bc5c78273085a))) (q (q (w 0x3240418969015a 0xdf4646427383aa 0x127444d82d9076e 0x25ec4b78979085a) (w 0x9cc3a9875912fa 0x20c4b480ad10ce 0x13ba139c1d50192 0xa0c18086cb0e0a)) (q (w 0x25ac58a81c3060e 0xbac2b6856511c2 0x18ac6e147058aaa 0x1b2c38984ef0082) (w 0x2c5418383010d8e 0x25ea433c2eb12d6 0x2382382c7050ea6 0x219c363856714f2)))) (q (q (q (w 0x2d0a433c5550e22 0xc041dd83c105ca 0x25ec2b28b15060e 0xbac139870510ce) (w 0x20c056896f12ee 0x2e3c31e427383aa 0x25a4056896f0eb2 0x25e40ea80c90106)) (q (w 0x2584139895f0642 0x2e7c38f463d81d2 0x363c387897d0dc6 0x2cfc2aa826704fe) (w 0x9fe4bb874f124a 0xe5448181450661 0xa8c59f855504fe 0x2e3c1dd83c106fa))) (q (q (w 0x12f431e897b0e9e 0x147c295896d12d6 0x9cc4af832112f2 0x25dc4b080c903aa) (w 0x3a4056896f124a 0x2e62064c08312d2 0x22345bf81d594c2 0x1b8c377897d0e3e)) (q (w 0x29f40ea4273897a 0x25c41ed84d90ffe 0x1c3c38885550cfe 0xe144b041d5897a) (w 0x754377827312fa 0x147c295896d12d6 0x258c041896901d2 0x3244b18c4b0192))))) (q (q (q (q (w 0x363c34f872a83ab 0x147c5f386ef0d9e 0x25bc0ea8c4b0b4a 0x3244b180e9015a) (w 0x324625896283ab 0x5c403e889a84e7 0x2b040b8427f83f6 0x238444d811704fe)) (q (w 0x9ca13fc1f503f6 0x17fa0eac1d50e96 0x37ca198c1ed0b62 0xe8439743958192) (w 0x1bbc36787371206 0x13cc2d28be70b62 0x18f45c68df88c7b 0x2b44b7892512ee))) (q (q (w 0x18f60ea80c912c6 0x159c322864f14bd 0xe544af837511c2 0x25bc26a85350c7a) (w 0x20c4b480e9015a 0x312a0eac4f303aa 0x7541cac96b0a56 0x756064896301d2)) (q (w 0x3a40ea84bd0729 0x312a0eac0c912c6 0x3a40ea896d0a3e 0xea20eac0c912c6) (w 0x1b3c4b9897d07f6 0x1e1c21a43958da2 0x17dc08386e7092e 0x136c38183d707ba)))) (q (q (q (w 0x2a041b8882501ae 0xeac0fa827f15be 0x2984574880d14fa 0x258c0af897512ca) (w 0x25ac2b284bd0192 0x25ec056896f0a56 0x20c4b483fb03aa 0x3a4139851f12da)) (q (w 0xe841af43ab85d6 0xb9c0c4830103b2 0x9fc470810b0c7b 0x9fe492897703ea) (w 0x1fcc39a80331b35 0xe840ee80b90566 0x226c24e8b848d3f 0xd7c64787f300ea))) (q (q (w 0x5c4033863d0d3e 0x18f64928977022e 0xdc440688431c19 0xd3c327897107b6) (w 0x240c13f863d11c2 0x12f41d585a50b62 0xea44be83950aca 0x25b4041896907f6)) (q (w 0x258c056896f0a3e 0x25ac0ea897b0192 0x9fe13980e90a56 0x9fc0968de109f1) (w 0x25a41fd8565097a 0x25bc28f896d0106 0x25ac0ea897b015a 0x258413980e90a56)))))))) (q (q (q (q (q (q (q (w 0x3244b189731bf2 0x45403e81708107 0x9cc3228082815b 0x3261a78ba88107) (w 0x1fca074c4c70a0d 0x8420eac1270226 0x17fc43288250d6a 0x20c43e88ba8423)) (q (w 0x9fe24a86b084e7 0x13ea1cac3db13e5 0x4944f343a987f6 0x20c45d831f12be) (w 0x258231ec9610757 0x20c45d8645864e 0x155430b863c8d3f 0x15944b5856d11c2))) (q (q (w 0x1c1618f89608c7b 0x18f41b3873792be 0x15b447080831176 0x22ea31ec27312c6) (w 0x2b92432c0830e6e 0x25dc3a1886506ce 0x21961398963124a 0x2194322c64512f1)) (q (w 0x2b92432c0831176 0x9cc4b1892512ee 0x36943678a9c90cf 0x219c5e7839b0586) (w 0x20a45a5892512ee 0x23840f885fb0e8e 0x18f404188bb10ca 0x22ec39b827312c6)))) (q (q (q (w 0x1c1445d463d8106 0x32945da48298106 0x226c470835b86b6 0x7dc0f889bb1206) (w 0x22ec492897703d2 0x18f46ef48658106 0x18f604188bb0c8a 0x20c45d83690e6d)) (q (w 0x363c69386a090cf 0x24944bb86cf10ce 0x258c31e897b0e7a 0x20c45d864504e6) (w 0xdde1bb85fa8c7b 0x1a8604186451175 0x185c4f08bc71b39 0x25dc533837d1bbe))) (q (q (w 0x2a641398963124a 0x2ebc1a285fb104a 0x257c31e897d0dca 0x20c45d87050d42) (w 0x25cc09d8dea8e0b 0x1b4c368896d12c2 0x219e53e80831176 0x37ac43ec13b12c1)) (q (w 0x26ee35080831176 0xdf407f8dbd12bd 0x238453884e106de 0x25a41ca8bb707b6) (w 0x25b45c1851b12d6 0x22ec49289771376 0x193c4b8874f0106 0x258c31e897d0d42))))) (q (q (q (q (w 0x219c4528b9904e6 0x29f454c870512f6 0x17ec413882515be 0x3fe350827312c6) (w 0x23841b78c450e6d 0x22ec2b2856712f6 0x1a843ac85550106 0x34a231ec27312c6)) (q (w 0xda4622470584ea 0x1d642aa882912be 0x3fc30b827312c6 0xd9c4af48298d42) (w 0x23844b0831f0756 0x25ac414897b0ada 0x258c04188bb0c7a 0x185c07f855504e6))) (q (q (w 0x4c409c876a81ff 0xeae3f88435126e 0x18f627d8adb0c6d 0x3fe35080ff1bbd) (w 0x31d2414cca50781 0x7c4470875906b6 0x7a448181f71136 0x249404188bb01fe)) (q (w 0x1a84139896312ee 0x1cc41538c3881ff 0x9ce5da839d0776 0xd6e0418bd11175) (w 0x12743ac8c731135 0x146c4b483db13ee 0x394470850503e2 0x1fcc4b880e1021e)))) (q (q (q (w 0xd9417f89dd044a 0xd6c2d2892512ee 0x16dc4818be70da6 0x7544b580ff12fa) (w 0x762072c0831176 0x252087c0e101c6 0x5a40c380c5049a 0x1de409b877d0f2e)) (q (w 0x115c26089eb0ec6 0x6ac27084db0c02 0x1e7c401882b0362 0x221444088830f2a) (w 0x7c42b386e50e06 0xd141b488e112f6 0x1fcc00f89dd0242 0x25dc0728aa9021e))) (q (q (w 0x24944ba89651246 0x25842d985a90b4a 0x3fc4be85b71206 0x7544b580ef06b6) (w 0xf92062c0831176 0x5a403880691a6e 0x16cc6c587d9025e 0x25c432a896880d3)) (q (w 0xeda072c3e107ae 0x2b7c034410f994a 0xb0c1dc412f8f2a 0x2aa41338759026f) (w 0x240c1ad892512ee 0x4ba112c0ff0b6e 0x2a34417882701ca 0x25a424e80710c02)))))) (q (q (q (q (q (w 0x248c3ac86e10a36 0xd6c07f897512ca 0x39604188bb0da6 0x118c2ce85530021) (w 0x1d3c14681d3016e 0xb3408780cd01aa 0x894072889b18e6 0xdc47081f10ace)) (q (w 0x1fcc647801f0242 0xb9417382f905f6 0x25ac06286c70d96 0x24944bb80ef03aa) (w 0x16942f880831176 0x25f42db890312c2 0x3161ad80ff17ce 0x76c3cf817d0355))) (q (q (w 0x238405a888501f6 0xd9c5e783b108be 0x3964928977068a 0x43e1838223021d) (w 0x15246c680e512d5 0x7c42b681db0336 0x2f3c1d888e1016a 0xb9c3f9810f06ce)) (q (w 0x169404188bb05ca 0x1d3c4bd80c517ce 0x240c4bb892518e6 0xd6c07f897d0b6e) (w 0xcc01c80cc81cb 0x2d40ee81550fe6 0xc0c5e783b1076a 0x25dc63980e50602)))) (q (q (q (w 0x2f9c1ad85a5124a 0x3fc4be85b71206 0x1d641ad40c5818a 0x34ec1a08c4481cb) (w 0x15542b2856712f6 0x25cc1ff8764821f 0x362c034864101e6 0xf5c3ca8adf12e2)) (q (w 0x20bc41383dd07b6 0x43c3008b85151a 0x25ac4b4849d00e2 0x3943708b830a36) (w 0x2584062889b03ee 0x248c4be8be70da6 0x20c45d897512ca 0x334a062c35b01fe))) (q (q (w 0xe7439786c70502 0x7544b685b11206 0x169449289771706 0x20a2072c6cf0e86) (w 0x226c669825906ca 0x16944928977093a 0x3fc1ad87430d9e 0x2a340b38ae68243)) (q (w 0x20c45d83db0242 0x25c41ad874310ca 0x4864b58de70c9e 0x3141ad80ff01ca) (w 0x2e0c13985a281cb 0x15942b6896b11c2 0x3942aa8ac512f6 0x24944bb80c50e86))))) (q (q (q (q (w 0x3161ad80ff0b4a 0x367c2b68e151709 0x1bdc4bd849d00e2 0x1cbc61e88e11136) (w 0x240c1ce827318e6 0x149c4b689690b62 0x22ec49289771706 0x3ac07f85a50106)) (q (w 0x1b3c1ad874310ca 0x25ea090c12101cb 0x15542b2812f958a 0xd6c072896b0242) (w 0x25ec3a7810e81cb 0x1f2c034410f8aca 0xf5c3ca8adf1b16 0x2a34417882707ba))) (q (q (w 0x7dc24e80710c02 0x31cc28d889b12d2 0x259449189770dc2 0x314022892512ea) (w 0x22ec5f389610da6 0x16dc481810f0106 0xd6c07f80e512fa 0x2fe2034c35b0eb2)) (q (w 0x55c034896b0a22 0x2f9c2db86d31206 0x169406280e512fa 0x20c45d873701fe) (w 0x1a604188bb0c8a 0x31653e88411825 0x1bc1ef80f90059 0x2c843b582150126)))) (q (q (q (w 0x60424184350462 0x18dc65e817f0306 0x211c0e581cd07b2 0x203440887a314ea) (w 0x30442e18391102a 0x56c308890303be 0xfec32782c312e2 0x25cc09d865b12d2)) (q (w 0x3ac368897d12c2 0x259449185231852 0xd9404188bb12ea 0x2f3c147836711c2) (w 0xda44bd892512ee 0x25e43ad8c1b12da 0xb6034896f0d3e 0x25b40418c431175))) (q (q (w 0x1a44b7875b1836 0x1c443e81688127 0x14b444d896903de 0x24c4be8dfb18ee) (w 0x12f426d88090f2a 0xb44b5857301f6 0x25e43ad8c1b12da 0xda4470897b0d3e)) (q (w 0x24944bb834506ce 0x1a44b780831176 0x1d241cd83ba805b 0x1b1c60e8bb28127) (w 0x1b3c351872a81cb 0x25bc04980e50e92 0x24e492802d00d2 0x79c0b48aed0f21))))))) (q (q (q (q (q (w 0x30c448180ef026a 0xb42d285db0776 0x20c45d80710e92 0x24944bb8c771136) (w 0xf02072c06912de 0x3ae034896f0e92 0x25e407580e50125 0x22ec0168961064e)) (q (w 0x37ec29689690106 0xc9c4bc8c1b12da 0x1d2404188bb12c2 0x25aa049c06912de) (w 0x25e46fd80930a46 0x20c45d8961064e 0x2792049c06912de 0x396034896f0eb6))) (q (q (w 0x25ec5b980931c11 0xb4492897701ca 0x25bc3ad8c1b12da 0x22ec322896100d2) (w 0x1912072c96b0106 0x223c53340eb8eb6 0x19544b48c111026 0x322411485c312f6)) (q (w 0x25cc0ea827b1206 0x277418082ff181a 0x30a435e86c10da2 0x20c45d892512ee) (w 0x24c4be806912de 0xeec1be83c101ca 0x25e460d896d005a 0x20c45d8961064e)))) (q (q (q (w 0x22ec075806912de 0xb6034896f0106 0x1cda034cc270e39 0xb604188bb005a) (w 0x2f42049cb9d09b9 0xb604188bb005a 0xc4a072c3db09c1 0x15642d380eb8986)) (q (w 0x43e259860c81f3 0x4ec27c41218a2a 0xeec19f8b4282ab 0xc9c4cf41678782) (w 0x13a401f84ea83a7 0x1e8c1c881ca83cf 0x85653f85b71122 0x1802111c08116f1))) (q (q (w 0x1594690422583e2 0xc041738d4e849b 0xa06277827b860e 0x13821a0c12506ce) (w 0xf0a1adc0fb0ace 0x19744b243e581c6 0xf241e3815488bf 0x146e2d78dee82ab)) (q (w 0x1cc2293c5731a41 0xacc0ee452d8d2e 0x4741f245a38e62 0x190608d83c287cb) (w 0xc844c1836907d5 0xfae4f885490aa2 0x27d2322c3211305 0xc0c5b686c119a6))))) (q (q (q (q (w 0xd141b2856d0082 0xa0429488e907e2 0xf9455c834109de 0x93232ac9e9126a) (w 0x1a7e4eb865b96be 0x15241f5843b0caa 0xc844c1854f0a9a 0x16c40f283128cab)) (q (w 0x64c48586a1828a 0xfbc4ed856d0786 0xd04277851311d2 0x196c4eb83e51572) (w 0x15241f583c90caa 0xd0619089830a9e 0x267c22f832113d9 0xf141e3841c87d7))) (q (q (w 0x27c429388e887df 0x3bc4858c99031a 0x2b7c53e84dd1546 0x274c1f787e50fc6) (w 0x149429789db13ae 0x182c30484950a32 0xf141e48935078e 0x2ae22a7c5490a9a)) (q (w 0x1d742a746558a4a 0xd044ef83eb1306 0xd064cf845f13da 0x1a8e09183ed09e1) (w 0x267c22f832713d9 0xd04368c8c30d9f 0x19fc30e89e28683 0x1bde1e583c50cea)))) (w 0x1cde1e483c71541 0xd043a7c3251371 0xd064cf845f13da 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14499438098204019703812),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(22,168),(39,130868802688602808906743815),(42,74357719596934552016199815),(52,1616862093402554430),(65,1376409),(67,7674638263315883761800),(72,126035128835749417312296977),(73,107606942218116409841975316),(80,8117414164280441471109),(86,707149264204210309),(87,556749474090244277097970156648469169831942),(94,8191286718315256602778),(95,67102983763327300746215558),(98,15237506057473788264470),(100,14020097521897586565149),(114,12544240884268099248148),(116,9076770979996407218326),(117,29319919527921814218211350),(120,1382790497486574173689316830798016512346079236),(124,4612122917624860639254),(127,11275083870),(135,1153045214564909257),(144,1153045214564901065),(148,954848893111279751),(151,9408830375624912994428),(155,1153027620231151791),(170,1540278905813262361),(172,117658348617879),(173,77379886400854259901153439),(177,12617964804669589102613),(179,9445786914167585022107),(199,9224371956933029240979),(211,16783410208714565355257269412828520470),(223,8117414171977157157004),(233,8120721433),(234,959366237707739270),(243,990910679573217413),(262,15436906723),(264,2576106208444350362350948876279830),(266,314474552489265612859512143894),(268,1315079681447600132),(273,972870438781919365),(274,12986944727638283100185),(276,1026915284316102788),(277,1026919682631049348),(281,1324087980348203014),(285,95668787273862),(286,126455515504774),(294,1531292599292960835),(297,14352044302795457003554),(303,15237474527328594346039),(310,14020088501504192159789),(313,633902377769191265085330546845),(317,887312492832915590),(319,1153052362329686097),(320,66498779337639292866560134),(322,972895727683575956),(328,1612345298225864751),(329,86441664311034065799340054),(330,13134536697925876686916),(336,1153027620231045287),(369,14905230450026009223186),(376,314474552489441283485173473333),(393,29319919527919614859411478),(404,12886376473),(408,12986944724889504325663),(412,126035017979635242799349786),(416,120406926213187),(419,1711436584052072507),(427,117268165960611931365933084),(429,12544222866020157857817),(431,8633927506343123763357),(433,9335106447525364908189),(440,15385147558010427047996),(441,140200685994143),(443,38387896215219308503482400),(454,14093884496543291498527),(458,102762421323924269040902169),(459,1477255999223545924),(468,12618036868861838041110),(469,3813571724292565617873350145786860462323998724),(473,4686035998005518393373),(481,80273342496835),(486,887298196832829572),(487,64382642513860942950875268),(488,950348591616016516),(489,1837524729771876418),(492,13134644785966536564809),(498,7859011117465151258691),(499,11953940565911115702276),(500,7969952819276588228755),(501,548917),(503,180325276262467),(504,1026932878649892996),(505,1026937276696404133),(514,12027664488512367419398),(515,12027736546106405347334),(516,12027736550504854511622),(518,579421832775745762476176982148),(521,1035945575865450695),(522,963883583378350214),(523,1035941177416278150),(534,544988887534764112),(538,15053020595190753755202),(540,923326993851793540),(543,932334193106534532),(546,986377388634980484),(548,119860593524899),(550,28413151353713248545513494),(556,1153061707843354814),(558,9371972920119111884869),(559,2039875),(582,4990042280206309504225034221305990),(585,131401304367238),(589,139642339319839),(593,9445746397715736682697),(598,9445746396616225038537),(617,981902380739747986),(623,7707625167042179892444456842395668),(627,1121521665232642180),(641,999917878962077846),(644,7969952822025367494789),(653,106390158035979087915786269),(659,1531292598487506973),(662,1153061707239112879),(665,4464548965584940433439),(673,126941712488478997090025498),(679,5192853997748315932004355110625335),(700,141304223260736),(718,1135030266232471708),(721,77380661294717441678762134),(730,12986944721041146249247),(740,2555846082063747991168796903096350),(766,1603411766250586180),(777,1819510331262394434),(778,1135037413527748780),(786,309514329740872988338164072470),(788,972885831676231813),(798,33249260510085932839911446),(800,6678410487349260632131),(802,98964167221303),(810,8302025742199402438809),(813,563016480385048643),(829,1639370194458083372),(830,1639378441399271468),(835,968391031027835033),(839,1648378493358686254),(840,1648386740299874350),(847,954831848600248387),(848,29319845718422571293335581),(849,8117540287063193264261),(852,1153060609606779089),(853,4612231007314922176541),(855,4990042282926429514369593045598345),(861,1927607717301207090),(865,42540468488704677714836320578067284070),(871,548889),(872,1245251),(891,195730050228291),(892,1144052860663316666),(898,37480722203628425615786021),(900,4464548962836026744854),(908,4686035996358868451388),(920,1153061708313116862),(921,139103321784473),(923,1540278905813262367),(935,105561236987959),(943,14351864145614343290884),(944,841875394796636959252603879444),(945,14352044320389790793794),(946,14647012050793696116740),(947,12581251468754743345222),(948,14942159955973048942596),(949,15089733908562725355524),(950,7748447747163028619411),(951,14499618272979467206722),(952,9408830389920510238877),(953,1711437685778645084),(954,3547445),(955,31133234447846165530722324),(956,14794766178158820032578),(959,3350797),(960,38388006895683748747452445),(962,3252501),(963,3350805),(964,118476722705714804257079302),(965,3252503),(967,3350807),(969,227806659927586938473215590408),(970,3547417),(972,3350811),(973,9408979023553499766974),(974,58337718227329878233636918),(975,3547421),(976,1612349146651205670),(977,3547423),(980,3219749),(982,3350821),(985,3350823),(986,14942340130748496445506),(987,14610298719827390726178),(988,14905446625006743552034),(989,15089914065743839068194),(991,124826092304153396034289690),(992,972861642084851845),(993,1153061705292939423),(994,1026930671908069381),(995,3547447),(996,126035018123768025208995866),(1001,129202415255684),(1003,3547457),(1004,3252549),(1005,2028429149014349121198275170451460),(1006,3252551),(1008,1787985133870800962),(1011,3449161),(1012,3481929),(1013,3514697),(1014,129661795582611912733114394),(1015,3285359),(1016,14610298737421724516418),(1017,92368775725188),(1018,1878068121400131634),(1019,1896082519909613618),(1020,3318097),(1021,12433582936723997425730),(1022,1026900988382969956),(1024,29319587432472643843104788),(1025,3449173),(1027,3514709),(1029,4612231000717047078932),(1031,4612231001816760033300),(1033,3514711),(1035,900800198816596040),(1036,954843394345042004),(1037,864771401797632064),(1038,1134987379439861884),(1041,1143994578694602878),(1045,3514721),(1046,963850593599782998),(1048,80273342496822),(1049,1035908187637710950),(1050,684627416702812184),(1052,15385071001765033975876),(1053,3449189),(1054,3481957),(1056,3383655),(1058,3449191),(1059,3481959),(1066,1008886589873487968),(1067,810728206269186100),(1070,118757524684933),(1071,1860053722890649650),(1072,657604719426961424),(1073,77380587498749893256323272),(1078,563016480049487932),(1079,633893309312690445698806743186),(1080,3088741),(1083,940903649198873063455611125820),(1084,8412530547011919970441),(1087,1117012568181407864),(1091,15237582613719651172374),(1092,9408893443614701092999),(1100,1031423831812767891),(1122,12080586817),(1141,633902378470275642222282490014),(1158,711649014467035166),(1179,8052963392049551181626759792738308),(1193,815249400431542405),(1203,9445746397716005191887),(1218,9445881507354093748431),(1232,7859263343234412232836),(1258,990909030103941189),(1260,860283745827127432),(1264,1026924081684324520),(1267,68916889132202542184505492),(1269,2150145892881844370974053398265860),(1271,1116972980930379896),(1275,29319587432472643843104793),(1311,9298185943824139460677),(1328,12618036868861838114889),(1329,99517413433477),(1330,846776247090651269),(1331,1720444885033271358),(1332,14093884498192558907423),(1333,1540282755446382614),(1334,269902968788186869195566759980),(1335,9408893426020367302818),(1336,1720444882952806462),(1337,9408852908468805959873),(1338,3416421),(1339,108313439240333),(1340,869294245831483545),(1341,9408812373322977894598),(1342,3383639),(1343,14093884498192760234015),(1344,3416445),(1345,1589839396126556220),(1346,1589839396126687324),(1347,37783433323428041827393568),(1348,113260906021007),(1349,1153061708313116883),(1350,29319845686892426971840520),(1351,8302039248048467902494),(1352,77380587570808037050065044),(1353,1153061709319864540),(1354,309517654471344368206515503124),(1355,9408812373322977501337),(1356,3383679),(1357,3137917),(1359,7822108621017824526366),(1362,54708505568571483967103049),(1363,1157562001754161216),(1364,8633945526239057166495),(1365,1612349146651205702),(1366,977365239832674376),(1367,977347095474798616),(1368,977347096280104984),(1369,8006697660041149349940),(1370,3137657),(1371,1148557007965921468),(1372,8117540287063797440665),(1373,2810197),(1374,4464548966684317450269),(1375,881516073602648977986883854404),(1377,140204712886460),(1378,1148557007965921461),(1379,66497598484775708381413400),(1380,29319919505397767626555414),(1381,3137889),(1382,1724931989905735712),(1383,1544781406935744532),(1384,3468379745758919294996),(1385,9408852909568586088641),(1386,977365238222061640),(1387,977365238222078024),(1388,1540285504695230534),(1389,2941271),(1390,1603336998251692068),(1391,3416405),(1392,1589821251701587988),(1393,8006751703236677795904),(1394,77380661348762287347245218),(1395,29319845709414273399390228),(1396,29319919527919614859722784),(1397,1720444885033402462),(1399,1720444884026638419),(1400,126037453485803870320500804),(1401,8006751703237483102272),(1402,9371923354684687646792),(1403,1720444885033402430),(1404,1153061709319864508),(1405,6863004042621361627236),(1406,8191327264457543114887),(1407,977365237416656950),(1408,139104933036248),(1409,14093884498192558989367),(1410,1148557008301686972),(1411,689132662241525788),(1412,135802303979668),(1413,70729281728435107755532450),(1414,7822288786995836600404),(1415,140750441906345),(1416,1153045214430691529),(1417,8006589573650897764380),(1419,7379386762146062336052),(1420,689132662241542196),(1421,9150274193224595308596),(1422,1153060608197492924),(1423,9371635122109512581172),(1424,2150158270771006118241827568320546),(1425,1148549309102653602),(1426,9408979019702189138082),(1427,886468435086361993005006110758),(1428,9445705853218019000392),(1429,103366240968851),(1430,117110606307475),(1431,1153027620231151785),(1432,7933005284632488460420),(1433,846776247359185044),(1434,9445872513898734166197),(1435,1153061705292841119),(1436,990910679707459732),(1437,5192928284428055208616731950260389),(1438,9445872513898734067869),(1440,9335025395928627650708),(1441,1053947328648847525),(1442,1153060607593390268),(1443,2924885),(1444,30528992889958886600376340),(1445,3449209),(1446,544986138151632916),(1447,8744810635517593239714),(1448,63778253305456582278062212),(1449,8302007728899599098006),(1450,1720444883154198590),(1451,77380587521269540660576461),(1452,851250156950986844),(1453,12618009843415648559126),(1454,9445872513899069612189),(1455,2793593),(1456,140750441922729),(1457,115465033918152339079282710),(1458,118757524668551),(1459,968358042658701342),(1460,689133764974657566),(1461,1153060605781213341),(1462,572025880273715260),(1463,14020088513049399885853),(1464,9076816019291618558130),(1467,9482747966750613733440),(1468,972863841443577989),(1469,13540387581146570522690),(1470,274854729019115366590001463342),(1471,3449175),(1472,1724930340168572950),(1475,9445881522749001547998),(1476,2150158270771006118228631549427716),(1477,170158797070213366351379405195609278300164),(1478,9335106447525834768546),(1480,37783433305410893599178784),(1481,2150183033198643116711202311913476),(1482,12618144956902162448454),(1483,1535771458297954312),(1485,9924825742699498405954),(1487,1724931989905834064),(1488,38388006895682650443800607),(1489,1720513059183648862),(1490,9335160511064878760114),(1491,12544222866021097578525),(1492,1711437685778513980),(1493,8412616123095850721344),(1494,1540282755446382662),(1495,37783433305411993916112928),(1496,1544788004811014176),(1497,1148555905367113890),(1498,77379886400854259230040221),(1499,12544240884268099321929),(1500,810733700538114069),(1501,3121493),(1502,38386973855493776128655380),(1503,8412616116498780954676),(1504,1026930671908069430),(1505,14020088513049064480837),(1506,810694665794953237),(1508,3375225),(1509,37783433251362199170162708),(1510,1603349094557589572),(1511,8633945525140149616802),(1513,1720444882952634419),(1514,12544222866021097775172),(1515,12986944728738130296861),(1516,12986944728738600034329),(1517,38386973855493775927328800),(1518,9445881522749001547966),(1519,12618144956902162473030),(1520,702614874425565238),(1521,711616573504430103),(1522,8117414156583860076691),(1524,63475173286816934754680979),(1526,972864940955205767),(1527,936841641494454414),(1528,8117553784115361456276),(1529,1531305793096949842),(1530,972864940955279495),(1531,841868142865338991989878308928),(1533,12986944728738600427593),(1534,84122571825161),(1535,972888031773270164),(1536,123151745196057),(1537,309517654545131344502293340220),(1538,972895731307806868),(1539,255046176679849925894545375254),(1540,14093884496542821785631),(1541,4612235505416387600413),(1543,12617996332616766644255),(1544,103367843513964111937658905),(1546,77379886400861957086527633),(1547,12544348967910376710164),(1548,77380661348762287347089553),(1551,1139548160517742812),(1552,7674638264415529607304),(1553,12544348966810663755796),(1554,17613853160286055090968586459025743899),(1556,1153058410315129045),(1557,136904298913985),(1558,3121509),(1559,107606942186582415551791124),(1560,631420150497895528918162882708),(1561,9372062948129113825311),(1562,3468402264857574031380),(1563,869298644079460476),(1564,8633945525139679756445),(1565,15975024496765919461384),(1566,9445881522749001416894),(1567,841868142865338988141386137620),(1568,38388006841633956014825492),(1571,2576140873485644109582156943425570),(1574,972869339001831559),(1576,14093884498192089145375),(1577,140750441922735),(1578,9445872500154570481865),(1579,972877035583226003),(1580,12581242475300793319484),(1581,544988887400448032),(1582,4464548965584000516113),(1583,881490688558545369538071666756),(1584,9445786914167584997535),(1586,1153045214564909263),(1587,1153045214162247887),(1588,972888030967963781),(1590,9372081014208897974367),(1591,309521886043794948980335935524),(1592,846776246755106969),(1596,138001327235220),(1597,841876607301413200737071677508),(1598,108211478892374323542409238),(1599,3088727),(1600,4464575988282216226838),(1601,4686036011201805647901),(1602,544987237797478422),(1603,544987237797502998),(1605,75564874335441879479607453),(1606,572025880273731646),(1608,1153060609606852796),(1609,7674638255618496987271),(1610,4686035992510107934751),(1611,6896633338210592205112012689809490),(1612,9335065917328211591316),(1613,2809977),(1614,7969952822025031950489),(1615,1535796200598241372),(1616,4686017978111598256150),(1617,124806717800596),(1618,8633945523490613641361),(1619,77380661420849018577494191),(1620,9445800442560801079501),(1621,38388006873161902185701407),(1622,38388006873161902521286687),(1623,8302021240249378193558),(1624,14020088513048594579485),(1625,3407993),(1626,117658348609669),(1627,8486367012868504215616),(1628,314474552120375782775898505247),(1629,1612345298226036774),(1630,13208332683068834390054),(1632,792725353370058887),(1633,9335106449725394895010),(1634,12544348966810663952413),(1635,106115489988671),(1636,7969952822021810364549),(1637,7969952822022145998981),(1639,14093884498192089227295),(1640,1134992872366907446),(1641,77078097852481246535712930),(1642,1134993975838171159),(1643,140750441849005),(1644,5192928282312435154891671529078943),(1645,7896021713497137275014),(1646,1139540462862303411),(1647,12986944727639021322271),(1648,7932901679850289528979),(1649,968373436358566035),(1650,38388006895683750760792096),(1651,4685909893919564873760),(1652,1531277205727518788),(1653,12987079838376621506589),(1654,12987079838376621940768),(1655,42540468506038256559264795094244671647),(1656,869299739899117598),(1657,12986944727088862855199),(1658,77078171589914098054824056),(1659,124826092371712337643085874),(1660,14093884489946423025695),(1661,9445872513899875115196),(1662,9408812373322977894601),(1663,8117540287063797440645),(1664,981897982156210240),(1665,7674638254518985359493),(1667,1144034165945630846),(1668,1148524020469465247),(1669,195728371449891),(1670,115758115495227372037423126),(1671,1026932878649893005),(1672,208915598762076),(1673,8117535783463566090397),(1674,7969961827575153287318),(1675,1711436584052031547),(1676,1711436584052023325),(1677,9408965508355497582782),(1678,9150553421901131186296),(1679,1720444884831576111),(1680,186923151433795),(1681,1148557009039663292),(1682,1153035865628205165),(1684,37480722203628425615786028),(1685,262470492148165809933201719312),(1686,1148557009711120606),(1687,1148557008100319422),(1688,15385147562958699274317),(1689,114861087508175737731031117),(1690,1612345298024325127),(1692,13208332681420103868489),(1693,869298644079050780),(1694,1603340847884836932),(1695,141295566192694),(1696,141295566217280),(1697,210015244607582),(1698,1720444882952659003),(1699,8117382613242311696448),(1700,141295700901952),(1701,1612345298225651719),(1702,12101501004952929615880),(1704,12101501001654058819601),(1705,77380587620352029118341288),(1706,4686036011202610970655),(1707,8117535783463230546077),(1708,1720480069539807326),(1709,15385039471619370262605),(1710,106114750791696),(1711,1783486482179801134),(1712,5111721884059016084216892993274004),(1713,9445881522749001416911),(1714,1153061709319471277),(1715,633902378470221583083768291490),(1716,7969961830873889677445),(1717,1837529677708247086),(1718,140204712566957),(1719,314474552120465838824252162068),(1720,12101519016052702380037),(1721,1819515279198765102),(1722,1000293939048353528887267131426),(1723,68916741670855888258367620),(1724,68916741670855888258637971),(1725,1153060608666992827),(1726,9372080983420290474079),(1727,633901773896631307477961785506),(1728,38388006895683750760775712),(1729,38388006895682649101434911),(1730,70730573144651400432124101),(1731,4746648413806832134428326526255252),(1732,122408425186410819356295234),(1733,119688342092277903713206338),(1736,12987070831177568526368),(1737,12987070831177568092189),(1738,1053948428160475298),(1739,1153056760309465214),(1740,12617949347),(1741,138000857333908),(1744,869298644079370268),(1745,1134960438653132854),(1747,126037194979185259254030404),(1748,869294244891959444),(1749,77379074744117759553290256),(1751,106115020120092),(1752,968389929234120836),(1753,38387896273767753061204000),(1754,1153061709319676109),(1755,936844940431990924),(1756,9445881521099733590175),(1759,1842000837849948164),(1760,186931204554819),(1761,1067478469435760772),(1762,1612345298024800335),(1763,4219216619733235869011128433573952),(1764,1765480330611507246),(1765,180333329383491),(1766,936845489248256133),(1767,77078097784923955066978502),(1768,1315111018065862660),(1769,12544240884268098854917),(1770,3448953),(1771,2891897),(1772,544988887534764064),(1773,140754200223897),(1778,1697910392141611040),(1782,62871669684270893469147278),(1784,846776247694631065),(1787,1139547611433017560),(1790,544986138285875220),(1793,972888032578576517),(1795,9335065929974743072916),(1797,1153060609606852828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720930,get4 s2720930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1caa3bec221060d 0x267a3c8c6d50d26 0x2a5a3cbc9b9064a 0x13e23e5c4c70a26) (w 0x3482414c3c9078e 0xf0a432c7371576 0x219e253801b0022 0x259243ec21f12c9)) (q (w 0x12744518171010a 0xd9c0cd489b87de 0x21f418348a5867a 0x21c4310487d914a) (w 0xf9443e83c290e3 0x1fac43986de90fb 0x277c4e9889b1207 0x39c0ba85250a52))) (q (q (w 0x1c52073c3e510fa 0x1cf413943e586de 0x27d4474890b0b4a 0x159c39b84f513e2) (w 0x277c4ed824d172a 0x24d41e3852f0a3a 0x21ac56f83c913d2 0x182a139c86914fa)) (q (w 0x19c20f84950eba 0x13d409685a502e2 0xf1c4ed853509f2 0x29f436e83c50792) (w 0x274c43987eb10d2 0x21f616a8b6a883f 0x159c4f88d4111d2 0x107c28c89df049a)))) (q (q (q (w 0x370426e80ef04e6 0xe9c1e283c913ae 0x9ce4b2886b15be 0x1d1c20fc2d5166d) (w 0x2e5439b89f51216 0x149428989df13b6 0xf241e3896504e6 0x5da139c86914fa)) (q (w 0x12bc43349718112 0x38e071864090cf 0x22920b3c167060d 0x149a320c77d1132) (w 0x149e1b388e916be 0x83c438c8710dbd 0xf2c1e28527060e 0x19044f180e713ae))) (q (q (w 0x87c1e140e781c6 0xda4180830705ce 0x260c07180e713e2 0xd044cf80830642) (w 0x17a439840838f2e 0xdb438740e38d2a 0x230a073c6850dde 0x267c0418341864e)) (q (w 0x70c01781728107 0x1bbc6dc4527822a 0xf041518b4e8c83 0x1a164f489350776) (w 0x27b23cbc08502e1 0x20e041897388be 0x119e275846709d9 0x376a4ddcd6109d5))))) (q (q (q (q (w 0x7a42fd49dd8e86 0x219e4f4886693cb 0x14120aacacf02a9 0x140a4f9c50100c2) (w 0x297e0ab840f881e 0x16442c68197002e 0x55c2854a978026 0x121c2578016953b)) (q (w 0x2a86304860f0a9a 0x3702551c14f03b9 0x16bc5814ac18aaa 0x2bb63a3874e959f) (w 0x1b9453383090fe9 0x204c44783251a82 0x27d42d78b95101a 0xf2c1e483c715da))) (q (q (w 0xc264cf845f13da 0x154637985510335 0x131c28981191681 0x2c5619289ec95db) (w 0x2cfe289811f02e9 0x1a7a5a0caa9076d 0x27c41908983167e 0x54c4f68b150af2)) (q (w 0x20c18486d113b6 0x1912184c99f08be 0x1c522bcc153167e 0x27c4474836f0dee) (w 0x348412685550ace 0x1b7c4358adf14ea 0x20c3a7857913ae 0xc244cf845f13da)))) (q (q (q (w 0x26e41b48644849b 0x1d9c4fa4579864a 0xc844c18ac518f6 0x1d3c1e283c9078e) (w 0x1f0c4dc45798af2 0x6d40cd469f864a 0x2e544fa869f067a 0x370448587ff14fa)) (q (w 0x15e42aa854910ca 0x135400983c9078e 0x6d432d89f0836b 0x25920dac9ed13b6) (w 0x47c0b8457980f2 0x25944c180790d3f 0x1bde4eb814f0642 0x228a3b3c52917fd))) (q (q (w 0x125424e82d501a6 0x274c44d83ef00b2 0x260c03c811f0ece 0x1fa44dc832101fe) (w 0x16c439b8811064a 0x6d44eb86f71216 0x27b4041824d13b6 0xd04184899f08be)) (q (w 0x1664cf845f13da 0x2c5207fcadf1581 0x19120dac99f08be 0x6d44dc8755166a) (w 0x117c4f6899f0b12 0x4c2a8805913be 0x3ec0aa424d8106 0x372a0aac3c50792)))))) (q (q (q (q (q (w 0x182c30484950a5e 0x2ec55143098eaa 0x16340cd8017067e 0x1cdc48583090a92) (w 0x20142d28a7d0fd2 0xf1c26e8ad10ffe 0x4c1e283c913d2 0x55647481551186)) (q (w 0x40c4c1836902cd 0x27a43aa815501de 0x9344eb874f11d2 0x267c22f89ed0106) (w 0xeea0aac05913be 0xdbc38a8685067e 0x16440da89b90eaa 0x55602c89df02aa))) (q (q (w 0x65a126c7550e9d 0x2a820cbc54d0baa 0x32a438a43098ea2 0x164419e824d07df) (w 0x17440cb819d002e 0x4c4f4854d0baa 0x2a5c18441978a32 0x18220cec51913d2)) (q (w 0x6742a4874f0eaa 0x276c3688519032e 0x117c4f6808302aa 0x55602c89df133e) (w 0x4b40a9882913b5 0xeec2a788a4832f 0x1b944fa839d0e92 0xc8418689830d76)))) (q (q (q (w 0x29f439b88291216 0xf2426e87ff100e 0x276c00983cb078a 0x67629289d70a32) (w 0xeec1df82bb1871 0x1d24474886f14de 0x325443289f50ae6 0x3bc0b8814f1216)) (q (w 0x14944ed89d7033a 0x4c4f489350a32 0x19120cec57912ca 0x2b7c26e89d7023e) (w 0x5ec0cb80ef101a 0xf242bc819d02f2 0x6d44dc8341078a 0x1644ef815513e2))) (q (q (w 0x267c22f89ed0106 0x21ac07f827280b3 0x3fe1b48b0e8107 0x1d5419087331306) (w 0x149404186de82ab 0x267c0e988c30e9e 0x65e00b88668107 0x242c55c8c9513ad)) (q (w 0x173c2a589db13ea 0x129c0cb85cb0b9a 0x27a43078609095e 0x6763ae874e832f) (w 0x3b20dac65312c9 0x53408582e7099e 0x9362e9860683a7 0x230c0aa819713e1))))) (q (q (q (q (w 0x67419283271372 0x35ea041c083133e 0x2db44fa41558cfe 0xd141b48a6f13e2) (w 0xb545878cd7077e 0x1d744b289e9126a 0x15544cf83251372 0xa8c35840838106)) (q (w 0x17440a9840e832f 0xc2616983c0833b 0xc362e686f50aa5 0xcf624384890e61) (w 0x14424580cb017d 0x267a028c1d702e6 0x25cc04189830642 0x32e26689f28107))) (q (q (w 0x21e21a0cacd0e41 0x27406a440f8112 0x1ce4320454b8962 0x153e39c8cee8a9b) (w 0xf0a2a8c4cb0ed9 0x260a1e1c0790102 0x27b44cf83210d3e 0x4b436788c308be)) (q (w 0x154c2a883c28aa7 0x47c4b28059025a 0x27b44cf83211306 0x154636788c308be) (w 0x7942a9c5b10bf5 0x29f448588250af3 0x29e4414814b11d2 0x132c17389db0eda)))) (q (q (q (w 0x20c4ef805903a6 0x190636788c3023e 0x117c4f68c9b1051 0x1aee20b85008d0b) (w 0x119c2cf84410a8a 0x276c289817a8da3 0x19041e1811f0d0a 0x26e419089830aa2)) (q (w 0x27b44b28555064a 0x1b3c461899f08be 0x154619e86b08787 0x275c320cb5f09b1) (w 0xf141e485550786 0x6f21e1c45f13da 0x15943204685822e 0x20c32d89de8c83))) (q (q (w 0x1d3a32dc45f13da 0xc0c3658ab904e6 0x1b3c461811f0786 0x21ac53a8621041e) (w 0x6d44f183c50796 0x117c4f6899f0dbe 0x19144f8865b13ae 0x6d64cf845f13da)) (q (w 0x2b144fa8c9b1729 0xc9419089b91306 0xf0c4cf83c9078e 0x27b404189df036a) (w 0x144c59c427388be 0xdd43424645823e 0xf0c36788c300b2 0x1661f58983036a))))))) (q (q (q (q (q (q (w 0x23a42b38b5f1b81 0x260c32289d700b2 0xf0c13989db07d6 0x20c4ef86cf1186) (w 0x141202cc45f13da 0x42c44c4083899a 0x9ce03d8178836b 0x13a21e1c29b0d21)) (q (w 0x47c18143eb8b12 0xd401f817688bf 0x196e0f286aa807f 0x14bc367c08902f1) (w 0x103e20781768def 0x358a399c5d30e55 0xd9c47447378bae 0x1db61cf8c8a8e9f))) (q (q (w 0x20a6085811b1031 0x140c28284111b61 0xb9417f48658db2 0xaec58548678442) (w 0xe2c1c78b2090df 0x226e1ba88e690f3 0x18dc31d829b0465 0xdbc3a987149147)) (q (w 0x3dc082876a914b 0x23a62b283709187 0x4400b801b1069 0xcfc0cd490b91aa) (w 0x24d619d8266867f 0x2596388870d0512 0xbe01c802f0491 0x25ce01e80310491)))) (q (q (q (w 0x267e36b84cd1b9d 0x2dba19fc33f03ad 0x1c0a4e9c6e506a6 0x7ac2ff435186a2) (w 0x12f460349d7893a 0x32f456d84fa93b7 0xd3c5d749df87f6 0x16dc2fd49e38ada)) (q (w 0x27d62958c9c93e3 0x254a54bc55516d9 0x143c6b44953824e 0x2a8e1ed86209543) (w 0x3212284c5290a11 0x13da560c7350b4a 0x1b2c1814acd95de 0xc9407f892e95a3))) (q (q (w 0x2bbe4aa892b1246 0x277a585c3271255 0x19744914b158b5e 0x1a4c36a8bdc9673) (w 0x2bbe59c8aee967f 0x2bba5a7c4550839 0x1d4c4974b6f8e96 0x24ac5b78955064a)) (q (w 0x46c183492f95de 0x80c25e87f495df 0x16bc38d4b6f840a 0x12743004b738dca) (w 0x2e0e08f876696eb 0x219a5c2c6491245 0x106c2fb486786b2 0x248e3298922971f))))) (q (q (q (q (w 0x2c2e59c8b0b12a9 0x335c5e78a6f18a5 0x1b7c4aa4ae595ca 0x12fc3fa4b999672) (w 0x10143ef876f0dce 0x13cc343893d07b6 0x253c49980070406 0x342c33b8b0b116e)) (q (w 0x21ac53a862107aa 0x11fc497895903fe 0x21a4420863b0c72 0x248c4a382051732) (w 0x1e1008b851296 0x1b943738b7b0d21 0x19dc4a78933049e 0x25644358a751a16))) (q (q (w 0x18ec31c847f125e 0x8145cc88691082 0x2e144a58923128e 0x14a464e424f8402) (w 0x1fd45b784bb127a 0x25041fd8939049e 0x188431d83d5000e 0x21ac4348a751082)) (q (w 0x251c58588b71732 0x8045c2894b1246 0x1e10281ff0406 0x7fe4aa83211255) (w 0x2ffa100c52f1621 0x22429a42038a5e 0x330a102c17502e2 0x121c307424f8d2e)))) (q (q (q (w 0x249c59c81fe880b 0x2040bd4007800e 0xfbe2c683ee83ff 0xfc23efc4b70c19) (w 0x4744dd446b88d6 0x184e1e58612916f 0xf4a3f0c3cb0fc1 0x1cf407343d38796)) (q (w 0x248e39c8b3e81cf 0x2612414c11f1051 0xb6468449278e8a 0x1a161b386849257) (w 0x34c2431c58110c5 0x1cf459d492f8ade 0x24e63a38ae49267 0xbc249ec7471acd))) (q (q (w 0x7c44fb42f18b5e 0x8462d782109283 0x356a4a3c4cb1af1 0x113c699494b889e) (w 0x153e36b854e929f 0x25562ab85630869 0x4941ba8c791679 0x311c3f049598b2e)) (q (w 0x9dc14e83330f6e 0x344437f8a670e36 0x2a043fa87c9111e 0x36c535880d1026) (w 0x12f402c82e1027e 0xccc3db47e1800e 0x299c38d8277053a 0x2a044478d110dfe)))))) (q (q (q (q (q (w 0x51c27c880d1026 0x1e0c3c2875f07fa 0x35d23c2c00700b2 0x1bfc53382770666) (w 0x204c540888f1a22 0x1eda4c2c007101a 0x21ec6a186ff04ee 0xe3c3fa885f1116)) (q (w 0x1ede00383150666 0x10d408381a50fd9 0x2a043fa8d1105da 0x1edc38f888b111e) (w 0x13d41fb83fb07a6 0x1d943b4876b130a 0x1e1402c81470276 0x212c33d41a5800e))) (q (q (w 0x9dc199838f04a6 0x223c68886ff14ce 0x29ac40688131502 0xf6c25e87e1034a) (w 0x69600383d707ba 0xc543b583d310bd 0x299c1fe83fb027e 0x29f454c84f509ee)) (q (w 0x136a3c2c00700b2 0x21ec3ff8703034a 0x12f41ed83dd0f0a 0x9dc3dd8d6a834b) (w 0xfdc1fd8333071e 0x1c6c6a186ff0e06 0x2a6444184f514ce 0x13643ff880714fa)))) (q (q (q (w 0x69600384bd034a 0x1f6a3c2cb9709b1 0x1cec5c347b7800e 0x1f8610686cc8fb7) (w 0x1fb61f884690e29 0xfec262813109f1 0x182c25985369097 0xfec31b49858c12)) (q (w 0x2752572c61113ef 0x29f427a841d0976 0x275643987eb10d2 0x208a585c6b91699) (w 0x2872588c153029a 0x2bd43b385b1181e 0x1d7451b4af59416 0x29f457a8c810b62))) (q (q (w 0x28a431f88691496 0x4b40a980610dbe 0x8d4158892102e2 0x99c5548b6500f2) (w 0x87c10d82fb1046 0x1b24360895d14ae 0xbee4db82e505ce 0x146452e880f1451)) (q (w 0x2e3c31d46c98eaa 0x14d42858b0b0b4a 0x21a442086dd0832 0x2b7c27088731056) (w 0x28a257ac6df10d6 0x2bd46fe8a0b0a3a 0x5e43648a370ace 0x8e402f80631496))))) (q (q (q (q (w 0x208c03c8249045a 0x46c08f8b1f11fe 0xbec18380ef022e 0xbac36086cb05ce) (w 0x2c09542fb876e 0x10045c446c98026 0x1c53584f50262 0x1dbc41085c695eb)) (q (w 0x20861fd84f88b8f 0x13aa1e7c127079d 0x109e1e784ef084e 0x2ce636b84cd0a15) (w 0x2b7c2b78bc309b1 0xac5c54b3b9502 0x2b7c26d84d90e06 0x41a59fc0071502))) (q (q (w 0x1d7e003875f0f06 0x315a3e0c11b0f81 0x144c3684b4d829a 0x28ca368c11f0c8a) (w 0x2104434865d0dbe 0x28b43688a1f197a 0x21bc124822d046e 0x28c451589fd179e)) (q (w 0xb943608081001e 0x87c183836706d2 0x254c3658509023e 0x2dbe292817a8da3) (w 0x360a5bdc11f03fd 0x23b4505890f0ada 0x16bc5124b859412 0x2e263728b6d175e)))) (q (q (q (w 0x23b44788b1511ed 0x2e262b68b88962b 0x29245c5c5af1901 0x2e3e52c8a09144e) (w 0x28e25c4cb891629 0x27fc5108a3d1716 0x7cc5b688ac9717 0x2e2c58a8b890ada)) (q (w 0x7cc62d4b15971e 0x282c5c4c56d093a 0x23fc4588d4914b6 0x1ab411e8db7162a) (w 0x9243a3822d0c92 0x2c1d38b61076a 0xd9c1b48345043e 0x2db258accb5025a))) (q (q (w 0x23e45278a570ada 0xd141ce8aa914a6 0x21bc15682489717 0x2c525cbc66f179e) (w 0xda41b38cb51716 0x3c10f830706ca 0x2f3c15581da962b 0x167c22385450a92)) (q (w 0x2c5401d84ef08de 0x1b2c5b083b50492 0xd9c4a98cb51716 0x87c183836506d2) (w 0x194c3688171001e 0x14245bd85130a56 0x2c04089530d96 0x167c27742ab823e)))))))) (q (q (q (q (q (q (q (w 0x142621c8445079a 0x17c2cfc2d50491 0x82c36582e70a12 0x1b461b383690606) (w 0x10ec2a383f109dd 0xda433989390df2 0x16c4640454786b2 0x293c511891b148a)) (q (w 0x1b3436d8939140a 0x28a237cc6490a8e 0x248258ac5b70b62 0x244e58a89130b5e) (w 0x1be617b82070df1 0x53c37c86490419 0x5b4368812d0a26 0x47c15585290a56))) (q (q (w 0x24e40f28b848df3 0xd1450288ed121e 0x24e25bdc36706d2 0x2c5658a85b11446) (w 0x23c4640864911ed 0x23de58a865b06ce 0x15b449c8b6d1241 0xd1447b88dd1236)) (q (w 0x1b6c3f048f786ce 0xda452989390c92 0x81c47b8b7a8db7 0x15b46c18a5a8fc3) (w 0x23de47d893903ca 0x1b6c3f0891d149e 0x1be4284814b0a8e 0xd9c1b483450a26)))) (q (q (q (w 0x1b4417b8207025a 0xaac294852b02da 0x23dc52c42f7823e 0xda41a2891d149e) (w 0x2c54640454786ce 0x1f8448f8a271492 0x53c5bd86490a8e 0x81c17b84cb07a2)) (q (w 0x14a4155811f0da2 0x4b41b4852b0a26 0x244c64042f782da 0x28145278a23148a) (w 0xed41d7886f0e5a 0x17c03082490c7e 0x1b2c5cb8509029e 0x328c36086c70416))) (q (q (w 0xbdc0da82210606 0xaac08f812d02da 0xda429585130a52 0x5c20b6c36706b2) (w 0x1b2c173850900f2 0xaac08f83030416 0x2e8217bc36706d2 0x104c03243af893a)) (q (w 0x9140b6869e876b 0xeda0b6c16d05ee 0x295c37285af1ab2 0x2c3c3a9874714a6) (w 0x288c36f88691532 0x144c295816d149e 0x1ab45f742f785aa 0xbec6468b8e8827))))) (q (q (q (q (w 0x296a2a3c3b706fa 0x26cc4568a59075e 0x37621d7c91d155a 0x323448f88af03d6) (w 0x13bc2aa83af05f6 0x1df429484d507e2 0x14ac08f83010d96 0x144c3a389130ea6)) (q (w 0xbee16a83b706fa 0xfec24e81eb1591 0x2ab45128a47115a 0x5c40968547123a) (w 0xbec21c80790c92 0x13541db82af0826 0xc041738d990a52 0x1d4c16a852b023e))) (q (q (w 0xaac28987471226 0x2d0418082e504ce 0xc1c10d82d505ee 0x2c3c0b68d99023e) (w 0xe445b1416d82da 0x28da17bc1450b86 0x2a6417b82fb8e8e 0xee436f886914fa)) (q (w 0x1d4c1e043af9466 0x28dc2e18c8d146a 0x24541d7837d14de 0x26a410d886f1682) (w 0x47c180830705ca 0x144c50f89451462 0xebe295816d1466 0x170c209c3911919)))) (q (q (q (w 0x1a7e11a82488a8f 0x28c42a38939146d 0x287c48a89a9128a 0xebc1b48a350a26) (w 0xebe295816d1466 0x2154173824508bd 0x1b46155816d00f2 0x1b6e0a7814b10a9)) (q (w 0x5b41d786d102e2 0x99a0b6c2ab023e 0x111c03c886f0d3e 0x1b2c17389bb0a12) (w 0xda41ac83670416 0x47c183830306ca 0x5ea155c16d0556 0x47c15583af848a))) (q (q (w 0x7cc46e416d82da 0x7ac44a42ab912e 0x1822155c2ab03ca 0x51c3af4405880a) (w 0x182a284c13b027e 0x1c0a368c4af0b1e 0xe8405e46f9869a 0xabc1438934817b)) (q (w 0x7640eb81bb037a 0x44c44c89468fc3 0x14c02b850291ef 0x1bac2dc871a926b) (w 0x17fc22785fa9493 0x2c560038c24955b 0x225b1c007188d 0x1c4f54009800e)))))) (q (q (q (q (q (w 0x1dae003876a93d7 0x1da23b2c0070ec9 0x1c3dc4769800e 0x1eee00387ba8f73) (w 0x24da129c00704a5 0x1c5904937800e 0x3c600380f09643 0x21e21d5c0070755)) (q (w 0x1c4614879800e 0x230e3698b00800f 0x2c0646b85131449 0x2c04288852b1195) (w 0x2c063298a3c8a23 0x27ba5bdc65d0059 0x26ca5c2c109022a 0xcac5c5c31d16f6))) (q (q (w 0x2e5e18e89b2971f 0x72a5ccc7690f71 0x214a5cec0d901b6 0xadc59048538eca) (w 0xade2ff8aad1a56 0x2f0e504849d115d 0x5e25e3c7690f55 0x2f4646b88ad010a)) (q (w 0x5e228bc5171bed 0x1dac21a4be780f2 0x364026847517d7 0x29ac2fb802b07c2) (w 0x20ac26d84d909ea 0x22344478adf16fe 0x2fe62d784bd1116 0x2ffe24b83f70839)))) (q (q (q (w 0xf02603c1f51b25 0x2cbc45d4c0d9872 0x22e446a893d1177 0x166a609c3690e7a) (w 0x306e38787150de2 0x183a127c24f0f35 0xa240e14c1d8a32 0x24d40b9428b8516)) (q (w 0x105c281493582a6 0x2640664c2590ca 0x13d2613c07d194a 0xf4a621c5bf07ee) (w 0xf4e1fd83fd000e 0x1d7a3c4c0090f11 0x125c4f54c4581b2 0xf5c1ee8c5b09b6))) (q (q (w 0x16b42d387f0988f 0xa5e14b868e9893 0x4468386d71b2d 0x313e1eb8bea9897) (w 0x305c26c810101ea 0x315e1fe83f7097a 0xfb408e852909e1 0x31ae19089b098c7)) (q (w 0x3272639c2d512ed 0x2d94180827b0d96 0x1f742034c75823e 0x203c47c44078fe2) (w 0x31e6077811718ef 0x321a54ec4111539 0x87c4bb4c85828a 0x19cc3874c89860e))))) (q (q (q (q (w 0x31dc50b4c8b8cda 0x31de077811f022e 0x69637285af0349 0x5ea635cc6b1329) (w 0x293a070c17901c2 0xc9c4d84c8f8642 0x5e40a987d2993b 0x4343e94ca981c2)) (q (w 0x294c61b8c8a997f 0x4745b74ccd84c2 0x30dc39e8c8a99df 0x316a645c26114a6) (w 0x327452741f783ee 0x341609f84f6993b 0x1f4a3cdc6d50f35 0x32c2683c10b0236))) (q (q (w 0x342e1a28c370dca 0x305c2aa871314a5 0x342c18080ef09b6 0x295c51188f9097a) (w 0x1b0436a86d914f2 0x305e33682610ce6 0x33343aa859b0e25 0x111c21e867314a6)) (q (w 0xf6c51d4d278cda 0x313602f8c4c9a57 0x34c60a6810d02ed 0x293c699c3251361) (w 0x34ce69989ca9a6f 0x47465f4c7398e6 0x35060148218997f 0x9c613882770c3d)))) (q (q (q (w 0x1cca6a7c15102e1 0x1cce33786730dae 0x29826acc29d1641 0x356e53e8a9914e2) (w 0xbfc181811706f1 0x2c9e1fd8b2686f3 0x31f6201814718f9 0x25dc639865d149d)) (q (w 0x34de69b89ca98e7 0xbfa6b0c65d12ed 0x21045934d638d82 0x1b943804b2794fa) (w 0x2bd61f18af49acf 0x35a645187690f61 0x32a26bac55916c5 0x2d343e087d300ea))) (q (q (w 0x35e61b388f89953 0x211453086b913ed 0x16bc5b9888d16fe 0x360e2d785f69af7) (w 0x105a5ddcbbb176d 0xf6c26e405d80ba 0x23546b08c9c9b1b 0x32762b28aa491ab)) (q (w 0x363e3108dd10c39 0x364e2d9868b0e35 0xfec26185b909e9 0x12863fd84a09b2f) (w 0x1d923fdc4031975 0x5846fe4d9d898a 0x4e43b54d9f990e 0x2bec31641318262))))))) (q (q (q (q (q (q (w 0x15b45ec41399476 0x2f662b28dd88c5b 0x4e26d2c5630c01 0x1d24398413987aa) (w 0xd9c68588f89b5b 0xe1c1bf87b89b63 0x294c3aa8ccc9b77 0x2cee25e8b3a999b)) (q (w 0x31cc1be875d077d 0x285c60b863e9b7b 0x5d42978525082a 0x9843378d070476) (w 0x8ee46a86710886 0x305c0b8805700a9 0x19bc2928a1718f2 0x23546b08a4f0ce2))) (q (q (w 0x358463b8a4e80ab 0x8fc31f4c7791aa 0x15460b823b082a 0x13cc33884430cde) (w 0x149450b852f02e2 0x15646a8c7702ea 0x51c09f83dd0ed5 0x29141fd88210842)) (q (w 0x12f459d843500aa 0x14940338a05142e 0x198c0ba81710a5e 0x23545408adf13d2) (w 0xf9202acc771362 0x341a11dc7550b22 0x23540ba817900f2 0xf966b08d36847f)))) (q (q (q (w 0x2dbc1838db1142d 0x53c3e98081043e 0x12042dc80550296 0x36f448d8a670e3a) (w 0x2a643f589b118a2 0x21a44398a8114fa 0x98463b86df10d6 0x1b946b08a4f11aa)) (q (w 0x7fc3e94055999a 0x8fc5a681531a0e 0xf9402a8a230a32 0x293c635802d11aa) (w 0x293a02aca311ac2 0x321a20acd61101e 0x285c6b08a4f0b4a 0x2bea240c8d50a4a))) (q (q (w 0xc0c522820f13b6 0x120439586c10daa 0x285c016841501de 0x19cc2978525140a) (w 0x322c13282610cde 0x26c459b891b028a 0x1d241e0836711f2 0x182220ac8d518e6)) (q (w 0x134c2d086cd0e4e 0x19cc085811f05f2 0x23543388447087a 0x29cc24a878485f3) (w 0x16841ed84bd0ae6 0x281447b8a3b142e 0x19c0168203036a 0x2d940ba817b02ba))))) (q (q (q (q (w 0xd9c47c841505f2 0x1bec59b83bf0782 0x10f41f28c8b0e92 0x28c446a8c73088e) (w 0x31ac279805514ae 0x323a17ccd61149e 0x12064d884159ac2 0x288c39987491a65)) (q (w 0x293c02a8a5705f2 0x81202aca311ac2 0x1d4c52942f9822e 0x321c0b68a1689a7) (w 0xc9418889771396 0x293c2f888d51362 0x15452b85af1ac2 0x45c09682048c7f))) (q (q (w 0x285c6938727990e 0x25dc4e5816d186e 0x18fc64689b1064a 0x23541308481132a) (w 0x358452784f30be2 0x120602a8a570b5e 0x18fe12486490479 0x1c22399cc7306e5)) (q (w 0x285c399891b028a 0x26541f2897702da 0x293c02a85f111aa 0x12064d884811ac2) (w 0x18e2384c23118f9 0x120214cc299053a 0x358452789b10642 0x7cc6bc83b68903)))) (q (q (q (w 0x134a399c05518e6 0x191450b86b10aca 0x17ec2ff8555092a 0x31cc336866f0e66) (w 0x23a2269c05511aa 0x30dc5028c9d0272 0x22ac65483b70a3a 0x21ac439882b09a6)) (q (w 0x4e60b68a170dbe 0x25da269c51d12e1 0x19b413282610272 0x35845278c730ce2) (w 0x120451180550be2 0x5d209cc8d507ca 0x2f5a336c8d50a3a 0x45c50b88f903e6))) (q (q (w 0x32a4455866d023e 0x19c646a80550a3a 0x9242b380e515f5 0x3bc08b816f11f2) (w 0x2354639826504c2 0x34ac212473380aa 0x22ac3e9849d036a 0x19c040808500f2)) (q (w 0x22aa3c2c05511aa 0x29c5eb8cc103e6 0x45c683873311f2 0x8fc3c281710236) (w 0x10f412d8671140a 0x285c2408a2318e6 0x235402a85f102da 0x13fc1d8872a8ce3)))))) (q (q (q (q (q (w 0x20410f817b060e 0xe9468387d30dae 0x19c40a88153029a 0x21cc56f87eb1056) (w 0x4e44bb86df10d6 0x994130866f0ce6 0x288c46a8d61149e 0x293c63583e50902)) (q (w 0x1b7c52741399ac2 0x83c12443b19ac2 0x20ac33848ab845a 0x21ac4398adf0fd6) (w 0x293c36f897707ca 0x32243e943e59ac2 0xf940a9814d1a0e 0xd142408a2311aa))) (q (q (w 0x32fc46a41398272 0x19c628e86ce87cb 0x3584527813918d5 0xf9426984168273) (w 0x272e1ed8adc87cb 0x288c33786731a35 0xe8c09c85a50902 0xe8e48d85b714ae)) (q (w 0x1fac337c78502e1 0x45c2698873140a 0x120451188d50762 0x9841d143b192ee) (w 0x98609c805504ca 0x358452783b118d5 0x33040eb82aa8747 0x28143998c4700b6)))) (q (q (q (w 0x27a43318671047e 0x16942408a2318e6 0x3bc27089770272 0x21ac56f88f90ace) (w 0x1546b08a4f0dbe 0x46c0538d07008a 0x42c0cd825b087a 0xe8c223826511aa)) (q (w 0x19b43378a048337 0x1b7c43987eb0336 0x358452784811446 0x26520cdc97711aa) (w 0x66e4d8819b082a 0x2f9c46a844307c9 0x144c28185050db2 0x25dc0cd8a17098e))) (q (q (w 0x16942408a2311aa 0x1d1c625419b8272 0x54c0a687d30b4a 0x295c223843d0886) (w 0x15409c891b0b6e 0x23540cd815104c2 0x1d9202ac4811446 0x1346224139820a)) (q (w 0x1dac20184f88337 0x1d445ae423f8262 0xf8414a84d884b7 0x99623f8aea84c3) (w 0xa563bc881f0aed 0x226a1d1c6790e01 0xcdc17143b186d2 0x83c3a7830687cb))))) (q (q (q (q (w 0x137431080ef01f6 0x2b7c1e283cb1372 0x16444c243cb94ea 0x1ba438044158eaa) (w 0x110e1c2871c887b 0x111e4da8ac5136d 0x3234199829d0725 0xb8a240cb6d15d6)) (q (w 0x2cec21a45058ed2 0x15de2dc85bf0dca 0x8021a6c34d0745 0xd9c4f343a38ea2) (w 0x1bbc7054663822e 0xf741fb8bea8cdb 0x236460988da8cdf 0x2e8c1dd4673917a))) (q (q (w 0x15c45f546e98e22 0x2bca399c1010abe 0x182c3048495084a 0x1cec5ae474f9386) (w 0x1de637789a911ca 0xe323c2c3d70869 0x1bac21a438d8dda 0x1f4e390871f08fe)) (q (w 0x1c84375847f0529 0x1bac42f481f8e3e 0xf6c1eb866f07a6 0x1921e9c0f7097a) (w 0x7943c4489b8162 0x36402c8bd70202 0xf9423f87b491ab 0x350c35b8bd30e36)))) (q (q (q (w 0x1bb4199871e87cb 0xfec3da861291f3 0xdbc4ce491b87ee 0x15743f8497791ca) (w 0x191c4c849858ade 0x1e1426c4647977e 0x26563738c568f0b 0x28dc4c68ac51469)) (q (w 0x279e6a389929363 0x19b64e7866d1389 0x136427a802b0335 0x21ac4348adf14fa) (w 0x16425e86df190e 0x13d402688d48337 0x21a44398a7d1056 0x235625e86df190e))) (q (q (w 0x66a4f4c1ed0f11 0xff433748d591aa 0x14bc0874a0587ae 0x1d443a989c2942f) (w 0x28c63aa8a369447 0x28ee39e873b1385 0x28c651d8a3113a1 0x1cca51dc13f09f1)) (q (w 0x1a6c3ed473381ea 0x24c44e38b8d0daa 0x291602a8ac5160a 0xeea527c0210849) (w 0x1f6a529c0551862 0x29ba3edc6d50d26 0x1541334a5780aa 0x29be02a8aa884cf))))))))) (q (q (q (q (q (q (q (q (w 0x2ed2499c0551265 0x1541b14a7380aa 0xd7e02a835e86c7 0x30e2554c055179d) (w 0x1546304add80aa 0x2d0e02a8b4295f7 0x330a0adc05502b5 0x1545c64b5d80aa)) (q (w 0x2e8e02a8cd8971b 0x425dac0551829 0x15460c401180aa 0x2f4e02a8ca4979f) (w 0x6a00bc055002d 0x154444401b80aa 0x153e02a854e9113 0x361a5f5c0551afd))) (q (q (w 0x1546694c1380aa 0x305e02a8d84982b 0x365260cc0551861 0x15449c4c3180aa) (w 0x24f602a893c9273 0x59a206c0550819 0x1544b2416780aa 0x21be02a886e92cb)) (q (w 0x2d023f0c0550fc1 0x1546064b4180aa 0x309e02a8c26981b 0x293a02ac055049d) (w 0x3444528424f889e 0x16406c8788949f 0xefc1538aa89873 0xa9e398874914a6)))) (q (q (q (w 0x4b44104a539832 0x5ec0b88af3188f 0x19c2118af29897 0x37f262bc17102ea) (w 0x4442b4c618aca 0x22f450b8bbe98d7 0x270c33188f298e7 0x33da331c8cd131a)) (q (w 0x94c1ab46fd8dfa 0x26043ae8c7286af 0x31de1b383ba98e7 0x206a4d8c9b11385) (w 0x1ccc26e4c798216 0x1cec259860698fb 0x4400d88309913 0x323e2978c889917))) (q (q (w 0x10d2652c3751585 0x348407983e1047e 0x12f46e984db09b2 0x32a632489ac81e7) (w 0x21a456f8a7d01e6 0x169c2d686df10d6 0x2aa2079c02d117e 0x1d1c39888bb0d2e)) (q (w 0x230446d88b5073a 0x169407983271172 0x1d241ce8c7681e7 0x31de67884589177) (w 0xf842e3847d02c5 0xf2c53e84db09b2 0x1b7c435886915be 0x9441194163897a))))) (q (q (q (q (w 0x100c3b485050f62 0x8ce3088aab0c72 0x94414d87fb0a09 0x8fc42d82330d22) (w 0x21046e984db01ba 0x21ac4348adf0fea 0x21a453e8611097a 0x31da119c2eb0dbe)) (q (w 0x26a44d6899d0e92 0x10c421985410466 0x22fc4db85a502c6 0xd64437416381e6) (w 0xe743a483bf0776 0x230446d88b5119a 0x22ec47e42339172 0x9464e7891f146a))) (q (q (w 0x3cc0b183270465 0x22e449c40f3805a 0xd9c58741639182 0x1c43ef889e8797) (w 0x1e4c32f89a30a6e 0xf2c47280fb03be 0x13cc26a89a90e8e 0x58c09a86dd097a)) (q (w 0x58c193899d005a 0x3ce07985b10b4a 0x236c218c327136d 0x22f2079c0f30867) (w 0x37f229bc3270642 0x3cc29b88bf178a 0x266c19688da81e7 0x1e4e19088be8a6f)))) (q (q (q (w 0x197c48747b1917a 0x32743a382d5166e 0x247c6a4841e8ff7 0xa9a3fdc02d0ff6) (w 0x25bc153cc190e92 0x251449c48bb924a 0x24e459b8900978b 0x22ee45d874705aa)) (q (w 0x22ec480c0ef1bf9 0x33c23fdc5a50ff6 0x2cdc48283bf0642 0x26d245dc74705aa) (w 0x31de4cc8c198642 0x1fee3fd88bb0059 0x282245dcadf176d 0x241265fca350406))) (q (q (w 0x197c4b1441f883e 0x330e190899c9983 0x33045d54ccd9302 0x273c30b84bd0c82) (w 0x334e5af8bb69983 0x80c4de4cd9897a 0x270c4b180ef19b2 0x3cc3fd8cc11bfa)) (q (w 0x3306190899a8ff7 0x12f4320865f08b9 0x56a22ec97d0c2e 0x19063ae82d519ae) (w 0x3bc1018cd31415 0x28dc6fe897d097a 0x1fec52e845d19a7 0x20844a6445d81e6)))))) (q (q (q (q (q (w 0x5143ff864914fa 0x5440b8831176e 0x80c5298019001e 0xb425e8747178a) (w 0xd9452b47fb81de 0x2f161df83c114a7 0xb1c5548a570775 0x37f25e2cbc50576)) (q (w 0xdac52b47fb8ff6 0xb5466cc3bf0782 0x251467bc74719e3 0x37f40818d0791e6) (w 0x2aec4104d11931a 0x264426c81451577 0x12f4639898712fe 0x346e19088e498e7))) (q (q (w 0x30343248c730206 0xe6c16a87490c2e 0x349e190885698e7 0x6400780150f3a) (w 0xb541df8c7304ae 0x3bc1018d110e92 0x16946fe8d1102be 0x1fec0168c770b62)) (q (w 0x3cc22e85b10b4a 0x11742d880f319a6 0x1fee32f89bc8f3b 0x19244e34c73976e) (w 0x26740a2882118ef 0x26f463987ff14fa 0x270c4b184bd0406 0x11742d8879d1202)))) (q (q (q (w 0x194c52040f381e6 0x342434b8adc88bb 0xe743a382d50e62 0x31ce00b8c6a8f3b) (w 0xb1c52b4cd38036 0xc0a684c3bb0782 0x24e4688c20b040e 0x124c5604d2b81de)) (q (w 0xd0c096814f0d82 0x2ecc0c581d903b6 0xaec16982c710de 0x263a1a1c39d076e) (w 0x194c47a44938ca6 0x2522560c39b15ba 0x124c0818ac10ca6 0x1d1c16a83c1077e))) (q (q (w 0x2b06079802d1a56 0x266c695c321136d 0x328c1a288769a67 0x117243bc2210efa) (w 0x117601680f31582 0x6400780151061 0x117622e8dfc9583 0x2304651c3271339)) (q (w 0x351e43b8ccc9a6f 0x1acc2a08d390b8d 0x13641ea8d468a83 0x21ac54084bd15be) (w 0x273c4e280ef0dbe 0x37f4079845d12c6 0x1176196879281e7 0x25fc1b48d991a11))))) (q (q (q (q (w 0xb437d8673064e 0x34e6079845d0e7a 0x351e537886f076d 0xc1c180821b05ca) (w 0x244c6fe895d01de 0x105447f4d6189e6 0x37f446d84d501f6 0x14dc1b48d61146e)) (q (w 0x169436e84f31a72 0x25fa20ac02d01e6 0xb944374d39864e 0x366418383011266) (w 0xd74437493386d2 0x24a44828b371a12 0x24f45974d618e7a 0x4400d87f2927b))) (q (q (w 0x295c43783be9af3 0x1cf4684836d06ba 0x366439e893c9aff 0x24a46bf493d86d2) (w 0xc845608d7e9b0b 0xdbc3e14d879b0a 0x3c00a801d121a 0x1f0e39e8d7f0032)) (q (w 0x3cc016893d1b0d 0x53c10f88229b0f 0xc04102830705ce 0x13541b489011b2b) (w 0x17c44be86dd09e6 0x13cc4898d331b63 0x28c407f8d329b7b 0x10546c3897d1b7a)))) (q (q (q (w 0x361e69b841581e6 0x14b26dccdb91745 0x36f65c6852d8742 0x35b46dc86c10602) (w 0x1bec6a48dc18dde 0x3bc66689d11262 0x99a6e5c9091bfa 0x16c46e54dcf8742)) (q (w 0x372e20a80f30b4a 0x374636082e511d5 0x374410d854d1745 0x153618083070d82) (w 0x4b45d1c9db1389 0x271c0ee820f0442 0x1b0436a82b30606 0xace1d08c3d0e62))) (q (q (w 0x83c1108ba3138d 0x23ac0a283030daa 0x2e3415989091ba2 0x80c4de854d06c2) (w 0x24c44b185a5133a 0xace66680ef1386 0x53c05d833f03b9 0x27441598dfc8177)) (q (w 0x372c0798a311b0e 0x2c8c39a40f3882a 0x22fa159c6c705ca 0x1056192833f865e) (w 0xc94591c65f1781 0x228a5d1c02d0ca6 0x2e8c26c48a39a6a 0x12f436f886b15be))))))) (q (q (q (q (q (q (w 0x21dc4d540f381e6 0xc944db4877936a 0x21dc30b8b229747 0x2a046fe80ef12c2) (w 0x21ac56f84d907aa 0x26d243bc4bd0dbe 0x14bc4b84b23864a 0x333639c8dc092e3)) (q (w 0x2f0269ac3fd09f1 0x18826c3c9a90406 0x83c4d68dcb8c22 0x374447583030daa) (w 0x344462f8dc106c2 0x37441d08c3c9ba7 0x1df41818b8d0d82 0x168a6eec2211a22))) (q (q (w 0x40c45e45a38742 0x34d25dccbb91166 0xc9c46c4d35828e 0x23026f0c9b51bbf) (w 0x105469b4de3864e 0x15546f08ac51bcf 0x273a6f4c0f30aca 0x29941b38deb864a)) (q (w 0x8140a5814f103a 0x247c4bd88fd136a 0x37be07786dd09e6 0x37ce5628ca511cd) (w 0x37cc652832511c9 0x13546f48def1beb 0x15942d885f10aaa 0xba6f7c0f30ace)))) (q (q (q (w 0x2f40ed82a51512 0xd7c0d980970742 0x20410f8a650086 0x52c0a7881d001e) (w 0x25ec47e8117040a 0x36f4561402f923e 0x37d401740438e72 0x37bc26e83d51bd2)) (q (w 0x1b7425e84f309aa 0x16c42f885550b4a 0x21ac56f85670aca 0x2f12017c0f30dbe) (w 0x10544ce80bd8e92 0x6ce01689a9125a 0x34220edc4151181 0xc9446083670e92))) (q (q (w 0x6cc19388cd1172 0xc9c45941b3805a 0x37820d9c1b311ca 0x6ce07981b30ae6) (w 0x6cc56284151339 0x76a544c0f30aaa 0x6cc5628a89064e 0x6ce01780f30aaa)) (q (w 0x1fac27c8bfd0845 0x11dc434887314fa 0x171c4d186df08fa 0x26d408b856f0406) (w 0x14fc25e877911ca 0x26a44b0805901e6 0x26d2544c02f0366 0x24b454485730086))))) (q (q (q (q (w 0x3cc2aa85a5120e 0x9466f982509513 0x9425feccbf12f5 0x15542e3856f064a) (w 0x2a2402c80f30a7e 0xd9c1a14251805e 0x25bc4a289151386 0xd9c3a481668687)) (q (w 0x315a65fc1170d0a 0x29f43f584f9025a 0x1b7c62bc86910e6 0x12f408b8343197e) (w 0x237c5e243438aaa 0x238447988e70e92 0x8144b743438686 0x1694192834291c3))) (q (q (w 0x3cc128847708fa 0x94654481b3005e 0x258a1a1c3251361 0x64153412f825e) (w 0x2e32153c9cf103a 0x1c4468889090b46 0xa9c3778ac50e76 0x4b40b8808100f2)) (q (w 0x4bc25e8c9b09f2 0x1d2400a8bc4854f 0x168a4d8c9cf103a 0x24c440d8b8d029e) (w 0x2b1439d87111212 0x42c08d89b10dde 0xd0c192812f054e 0x15cc2b885c708fa)))) (q (q (q (w 0x15542d28a8904a2 0x16401780f30a7e 0xc944e142518366 0xa9e4d4896f1a0e) (w 0x26a415385730685 0xa9e01780f30aaa 0x4b41a1c8211951 0x45c10189a3097a)) (q (w 0x1b7c4348a7d12c2 0x12543a2860a8a7f 0x20c40da8bc1084a 0x5c4033808100f2) (w 0x1b7c43987eb0a7e 0x239408b82031346 0xc94473453f92c2 0x26c63218baa8b47))) (q (q (w 0x35c361805f1035 0x1b442538693196a 0x19c01081710ebe 0x1b544d884dd0e9e) (w 0xfd41fe83fb138e 0x21cc62b8adf0fd6 0x16425e84f310d6 0x182c24a89bd02be)) (q (w 0x32fc08b82030e8a 0xc942aa85730dbe 0x15cc29f802f005a 0xa9c2d28555038a) (w 0x1a4e07981b304a2 0x1a4c46f80bd0b45 0x16942b9853f005a 0xa9c0d980f30aaa)))))) (q (q (q (q (q (w 0x276c64789a28a7f 0x377418189ab041e 0xa8c19e45a38e76 0x118c1248017067b) (w 0x2d22349c30d046a 0x83c0a186110e66 0xc0c2d189ab1b0e 0x170402c84bd1bba)) (q (w 0x26b46e8877912c2 0x2c141b088eb0daa 0x16940e280f30aaa 0x1e434945a38e76) (w 0xbf441881950c16 0x1afc2d1810b0236 0x1c341b08b8d11d6 0x1de439d8b05033e))) (q (q (w 0x24b44da84470dde 0x3cc2aa85a512c2 0x9440e281b3005e 0x4ba223c53f054e) (w 0x4be0798555064a 0x276c4de8af31911 0x377418189c5041e 0x9222d1c73b148a)) (q (w 0x273a19ecd01067a 0x239a349ccbf194a 0xc9434988fd158a 0x256c05e46938aaa) (w 0x8d419e46c3958a 0x1afc0ca881b061a 0x42c08d82fd02de 0xd845c685a311d6)))) (q (q (q (w 0x3744305860908c6 0x1bbc39d870d160a 0xc9436189cf1262 0x5140978693033e) (w 0x714153853f088e 0x15542d281b304a2 0x33c2017c02f01e6 0xc944c0412f8e92)) (q (w 0x24a44af812f032b 0x15944c6857311c6 0x3320d9c02f01e6 0x70c0e78363057a) (w 0x3320e7c0970376 0x36144c040cd816a 0x257c0d98999064a 0xbe017897f005e))) (q (q (w 0xbc0d9c3211351 0x99a128c0f30aca 0x22fa153c2bf0596 0xcac4ce42bd865a) (w 0xc364da89610f86 0x6f404d818b04cd 0xc3219ec3630386 0x16c42b3832104a2)) (q (w 0xc844d4802f01e6 0x4bc4ce4251805e 0xc36496896111ca 0x111e57986cf1379) (w 0xbc195830d04a1 0x26746bf89b484a3 0x15cc231c961125a 0xbc19580f304a2))))) (q (q (q (q (w 0x26dc017c02f0642 0x14fe19589d084a3 0x1a141b3875d02cd 0x15544e88cc1022e) (w 0x15cc47f8565146e 0x94419388db01e6 0xc941284167805e 0xc9c46d416782ce)) (q (w 0x1a16128802f0b47 0x266c1ba81171b29 0x244c2b388ff0642 0x1b7427984d50be2) (w 0x59c52e897d01e6 0x3ce3428251005e 0xdd46f886c704b5 0x274451880fe84b7))) (q (q (w 0x59c52e897d064a 0x33040798251005e 0x2302017c02f04a2 0x367c46a40f38ce6) (w 0x59e2318c6117b2 0xac0268d9f13d1 0x136469084f50bf6 0x36456f8a7d1056)) (q (w 0x37f4435886910e6 0x12f40b386df190e 0x26d4562899c82cf 0x59c4bf85650aaa) (w 0x59e15e802f067e 0x22f2128c1051871 0x58e193832102c6 0x136c2fd81f50335)))) (q (q (q (w 0xc940b14685897a 0x3bc102416382ce 0x13cc26a8dfd02cf 0x17b2349c5f10dba) (w 0x124661e8bdd0922 0x321c09686930059 0x1b3c2b284628d9f 0x321c09686928d9f)) (q (w 0xbe419089988d27 0x4b40a287c311fa 0x1b7427984d5190e 0x1a4c2b385650be2) (w 0xbc0b186cf005a 0x1de617c88e68e9f 0x1f0e2f085e91a01 0x2e3415386970d61))) (q (q (w 0x1c34387846106c2 0x58a153c6ef0d02 0x2356016802f0d26 0x273c6f983211301) (w 0x1b3c2aa85670aca 0x1d3c0b188d5005e 0x2b7c19586848d9f 0x1b7c439882b10d6)) (q (w 0x2394652897e8d0b 0x2e4032474f936a 0xc943a748d5846a 0x1a142b385650aaa) (w 0xbc0b1815f0d9e 0x321a0b1c6cf0656 0x2f44bf4685805e 0x1b3e4d4892d133a)))))))) (q (q (q (q (q (q (w 0x8ca3a7c02d02c6 0x1d3c19388bd190a 0x8ce0b1802f005a 0xb23a7c12d190d) (w 0x344405e46cf8d9e 0x13546fe80ef040a 0x32da4f4c6dd09e6 0x136427a8a319362)) (q (w 0x21ac4348adf14fa 0x1b7c544c419097a 0x321c09689e9088e 0x1b0c2b988de93d3) (w 0x1b0e2aa8cbf017a 0x28d42b9872711e5 0x13cc26a8ac50d86 0x206a361c5550dba))) (q (q (w 0x1f8400f80790312 0x3bc473850902e2 0x26c44e784dd0ae6 0x13d41fd89c7148a) (w 0x21ac4348adf14fa 0x24c42aa8059097a 0x51448485db025a 0x6243f045098832)) (q (w 0x111c28486de8e4f 0x1b0c4e18685025a 0x8cc367802d13d2 0x261a284c02f02c6) (w 0x80c38184f5132a 0x21a40778a8114fa 0x1b7c6fe8b5f10d6 0xd142b98059097a)))) (q (q (q (w 0x1d244cc88e31a12 0x24a44c68d85025e 0x8cc01685091302 0xeb2119c163005e) (w 0x105411945098522 0x1b3e37387c88d87 0x21da3e4c3251351 0x100432383250df6)) (q (w 0x19bc3db84350c2e 0x1c1c38184550dce 0x66c080834f0ed6 0x16426d84d901b2) (w 0x21ac5408adf02be 0x21a453e84f5009a 0x115664384bd0dbe 0x13544b782f911e5))) (q (q (w 0x32a2323c6dd09e6 0x25844b889a307f6 0x26b2337c12d01de 0x2f041fd87b78c86) (w 0x25844b888779346 0x237c08b88e491bf 0x4b425e866f09ba 0x4b432383250ae6)) (q (w 0x29f427a886b15be 0x321c25e86df10d2 0x215a22ac4550ae6 0x1f8404080790312) (w 0x25fa323c92902e2 0x2f0222ac455064a 0x21dc27a466f8ca6 0x21a456f8a7d09b2))))) (q (q (q (q (w 0x1f8625e86df10d6 0x21de2e688891915 0x26b436a87910e6e 0x268c37783fb054e) (w 0x25c43f046d5936a 0x197c36a4737825a 0x258448087368dab 0x2edc48b4737990e)) (q (w 0xc9439b47e1921e 0x58c11986c30f92 0x175c43b4737805e 0x20344d58a751ba6) (w 0x1b5427a82a71c16 0xb437784bd0cde 0xe9c4b889b50e76 0x4b44968555005a))) (q (q (w 0x115439b87c9190e 0x1b0c01781630466 0x1b7c63f84f48dab 0x924152806507ea) (w 0x2e344188079046a 0x46c4da8b0505fa 0x4b449686d50216 0x155425e802d190e)) (q (w 0x1b0c22a87370f92 0xc9401781630466 0x281463e40658466 0xa962af84bd07ee) (w 0x8cc192806512fd 0x1940b181b280cb 0x194081830c82c7 0x8ce032832102c6)))) (q (q (q (w 0x8cc0b1880f0619 0x118a0b1c0650642 0x58e03281630642 0x58a119c0171af1) (w 0x10cc032c0650656 0xc362b2869282c7 0x36c417c856711fd 0x29744db81451242)) (q (w 0x28dc342812d061a 0xbc36e84f309aa 0x266c4e8897d02c6 0x1904490416380ca) (w 0x58c64389b7028a 0x25f44ae802f1336 0x34aa017c06513a2 0x26dc192802f00ca))) (q (q (w 0x11d421a402f80ca 0x17fc6768aad0262 0xf1c2d7816101fa 0x66c0d48b6c80cb) (w 0x4c62d7856517b2 0x21bc53787530771 0xc0418382e50436 0x22d409888d906d2)) (q (w 0x22f446088bf181e 0xb407780651172 0x21cc41585af190e 0x1b7c4348a7d172a) (w 0x26aa032c4bd005e 0x193432c89ad15ea 0x187a098c4bd117e 0x29f409841618cea)))))) (q (q (q (q (q (w 0xf1c4d186df10d2 0x21a453e8b95009a 0x137422985af190e 0x12f403284db0aae) (w 0xbc36f886b15be 0xeac45f4131805a 0x16bc0988c4307ba 0x21a453e8b95078e)) (q (w 0x136c2ab84dd08a6 0x21ac56f84bd00ca 0x1ba2098c02f0dbe 0x236469d81638ea6) (w 0x4c419388bd1182 0x136c63085550ace 0x21a456f8a9900ca 0x12f42d786df10d6))) (q (q (w 0x19044834065805e 0x194016892d1352 0x4c64ce802f0b86 0x233445c86411169) (w 0x19401683270337 0x378c01781310b86 0x62c6a341318262 0x22f21d5c1bd0317)) (q (w 0x4c609884559a72 0xedc23782d30149 0x62c53783ab0372 0x118e3aa80fe8317) (w 0x26d2237c8cd11b2 0x193618382071932 0x26a432683691369 0x26a423189b48c9b)))) (q (q (q (w 0x1f3c4c284808cb3 0x3640cd80fd0eca 0x11fc643804d078e 0x13d43728a990e36) (w 0xbc36f886914fa 0x4d445f4481897a 0x66a240cc870902 0x29f42408327181e)) (q (w 0x19320cdc6df10d2 0xc9c237448181de 0x1940cd848108df 0x184a0cdc02d0262) (w 0xcdc37e885f0c62 0x2a6438d88f9087a 0x18c420343378dca 0xf94203ca0510be))) (q (q (w 0xa740268393027a 0x11fc1e287b50fa2 0x29f427a8a990e36 0xc5420343e5897a) (w 0x1ed419b83e5027e 0x1c6c1e2804d08fe 0x29f454c84dd09ea 0x15bc2ae8adf1502)) (q (w 0x37f4643886b10d2 0x12f43728c8d0dbe 0x19432c4315805e 0x4c40cd8315005a) (w 0x101e5a3861e87cb 0x66c18a846f07c9 0x34dc0988065005a 0x1b6c48a406588aa))))) (q (q (q (q (w 0x1d741e5413191c2 0x1f842b988dd0337 0x87c09882030c82 0x13cc26a83070efa) (w 0x21ac56f86dd097a 0x190447943cb8dbe 0xd141b38c8311ba 0xbc2d785c30796)) (q (w 0xc1c6858da08797 0x2a041e5820704ba 0xf2e01786df10d6 0xf96231864118d9) (w 0xc1c103821f0262 0x1c5c36e84f309aa 0xf2c01785af0b86 0x1ccc3b587848263))) (q (q (w 0x2b7c53e8d35087b 0x3d436f886b10d2 0xda469d8bfd0202 0x3bc1e5864d0262) (w 0x16fc2dc8059097a 0x217a098c02f0b5e 0xb8427c846f9236 0xf741ed876b027e)) (q (w 0x13740bc88e51626 0x29f40228079029e 0x7446e8adf0aee 0x46c43588690ade) (w 0x1b7c6fe81170216 0x12f4372880f0796 0x16e42e185af00b2 0x2bea098c131005e)))) (q (q (q (w 0x245451a83cb9446 0x4c401785af0b86 0x1c5c27983e48903 0x12021f2c131005e) (w 0x16bc1f28a3506d2 0x36621f2c131005e 0x4c41f2825d186e 0x31da098c065005a)) (q (w 0x27145d586210c22 0xf96183877d041e 0x120603c814f02e1 0x31da309c14b0e4d) (w 0x184c40d80811896 0x2db447385550902 0x80c1f283451906 0x242449885a5097a))) (w 0x29f44358a751386 0x16bc2e186df10d2 0x3e5805e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15089819494550180372486),(4,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,168),(23,567520080616415317),(31,972885831676248197),(33,77078356052853982623973535),(39,130868802688602808906743815),(40,549710667148423211854653997204),(42,77078356160925530878091426),(44,67),(46,1035941177416278159),(50,45943645734851141312184372),(52,1616862093402554430),(65,9076798003793396162710),(67,7674638263315883761800),(72,126035128835749417312296977),(73,107606942218116409841975316),(80,8117414164280441471109),(86,707149264204210309),(87,556749474090244277097970156648469169831942),(93,549711271537546043973914738823),(94,9408852893623049855138),(95,67102983763327300746215558),(98,15237506057473788264470),(100,14020097521897586565149),(101,9076798003793396162695),(102,6494042131301458346120),(112,118757524660360),(113,1153061706232479903),(114,12544240884268099248148),(115,1148557008569901229),(116,9076770979996407218326),(117,29319919527921814218211350),(120,168797668150216573936684183442075429158916),(121,5608377720134768689176),(124,4612122917624860639254),(127,1153060605781254313),(135,1153045214564909257),(144,1153045214564901065),(148,954848893111279751),(151,9408852893622244491421),(152,3914953224372910880457291001757748),(155,1153027620231151791),(156,119989023840511190087385094),(170,1153060608197230779),(172,117658348617879),(173,9445602257235940229279),(176,1603411766250586148),(177,115461750816596416728653918),(179,614085967227608355171441229845),(182,8265100717857529208985),(197,3914970570949589667401711255453828),(199,9224371956933029240979),(202,864790092622258228),(203,9445804952206936891567),(205,1013416031178530973),(206,8302007728900203028615),(210,314474552489432276285918879799),(211,16783410208714565355257269412828520470),(217,123153423269941),(218,1031423831812808851),(223,8117414171977157157004),(231,344402312522002173861895009716831742132357),(233,968373436022988947),(234,959366237707739270),(237,105563317805080),(243,990910679573217413),(251,4464548965584470220817),(255,972870438513442949),(256,1153045214430568601),(257,1013420428419604628),(258,614085967227608355171441229972),(262,15436906723),(264,314466089639706037113791438870),(266,314474552489265612859512143894),(268,1315079681447600132),(273,972870438781919365),(274,12986944727638283100185),(276,1026915284316102788),(277,1026919682631049348),(281,119860593524904),(285,1139540463197888669),(286,126455515504774),(287,8296352310013454361379438493581316),(294,77380661308244735987212496),(295,99135348649614610348023813),(296,210466129132569437224426446854),(297,1751958533056086060),(301,1139534412930850969),(303,15237474527328594346039),(304,107606942186589563183054925),(306,14093884498192559104071),(307,102266259734690),(310,14020088501504192159789),(312,1603336999258267693),(313,972888030699503751),(317,887312492832915590),(319,1153052362329686097),(320,66498779337639292866560134),(322,972895727683575956),(325,1067474069576982676),(328,1612345298225864751),(329,86441664311034065799340054),(330,2515281263158786803703400460992540),(331,1648378493358686257),(332,1612345298024652847),(336,1153027620231045287),(338,462801633169899980844313658383171229728774),(339,77380661434337276867190946),(341,711654512695975969),(345,631423777164660392066855305378),(347,32154218092820564943392169036001517737131282645024),(350,83571004325941),(369,14905230450026009223186),(376,38388006895679902000275509),(379,14094852773211485429791),(380,5030592243528567699616438647201942),(381,1157548262489571424),(388,1153027620096778385),(390,418469979303289799796759126101),(393,29319919527919614859411478),(394,2535600813985968464553363645038612),(404,12886376473),(408,12986944724889504325663),(411,4605653842942423890600673371311917479745806395),(412,126035017979635242799349786),(414,626464157218677831915835392145),(415,83571004416054),(416,38387453493361538668937248),(417,103369392968405960723185686),(419,1711436584052072507),(422,14020088513049668362285),(424,14020088513049064284205),(427,262462633392378466706752110620),(429,12544222866020157857817),(431,851279847053607069),(433,1139514621251829917),(440,15385147558010427047996),(441,140200685994143),(443,38387896215219308503482400),(444,623979815102177205570130706585),(454,1720444882952609823),(458,102762421323924269040902169),(459,1477255999223545924),(465,1139534415548457113),(468,12618036868861838041110),(469,4462608014484391613100841780879508),(471,972870439318790292),(472,1139514621720789020),(473,4686035998005518393373),(474,4665484109443757495728421985124487),(481,1648386740299874343),(485,76471679380603548245688384),(486,887298196832829572),(487,7859209291242790887558),(488,950348591616016516),(489,37726427255218218923819748748294928732881879736326),(492,13134644785966536564809),(498,2141117931575635567128717982982829545332842560),(499,11953940565911115702276),(500,7969952819276588228755),(501,9335065929974743187652),(503,9445872500154570481852),(504,1026932878649892996),(505,1026937276696404133),(514,1153045214430691535),(515,1535786853340037156),(516,12027736550504854511622),(518,65894390187793823386845316),(519,564565947324798962360032346260),(521,4686036011202409586719),(522,10201538625),(523,1035941177416278150),(527,77380661164107554523349022),(531,544758000333999643855835906182),(534,544988887534764112),(536,139646433435673),(537,139648178307193),(538,15053020595190753755202),(540,923326993851793540),(542,31058091855292985937198593877150729043506660163588),(543,932334193106534532),(545,14093884496544365289527),(546,986377388634980484),(547,58034675030132327017152576),(548,119860593524899),(550,28413151353713248545513494),(554,98966248038452),(556,1153061707843354814),(558,10201538613),(559,959366238378950809),(561,1139534413736353961),(563,972894631594926228),(565,1026930679424852100),(567,4605269958905930504663300666681561091093839922),(576,761195758468890759),(582,4990042280206309504225034221305990),(584,5192928284428498070106432943407262),(585,98967388717108),(589,139642339319839),(592,262472305868950137102397882384),(593,9445746397715736682697),(598,9445746396616225038537),(617,7933005268139210096788),(623,7707625167042179892444456842395668),(627,1121521665232642180),(641,999917878962077846),(642,163425616602537183589726994436),(644,7261894950866007045296706644467744),(648,977398225181523992),(651,1139547611433017559),(653,106390158035979087915786269),(659,66498889919007499012456581),(662,1153061707238989983),(665,4464548965584940433439),(667,1144013271600185465),(671,1144019866925080629),(672,487305287266716347775416693389886440882206),(673,126941712488478997090025498),(675,4686036011201939824671),(677,923334691171475592),(678,42540468506031001454667464047760523412),(679,77078356052851233844904095),(680,77380661366800326631866544),(681,12986944727638752886815),(699,8458775002182810373307018299220034),(700,12986944727638752878621),(718,1135030266232471708),(719,869287647956467848),(721,1143997876692525111),(730,12986944721041146249247),(739,2555846082366163931527589801771038),(740,2555846082063747991168796903096350),(766,1603411766250586180),(777,549711874340248885204398276755),(778,1135037413527748780),(786,309514329740872988338164072470),(788,972885831676231813),(790,12987070831177568067609),(798,33249260510085932839911446),(799,6494037633200664150150),(800,8301904127414525771935),(802,990910129817165977),(803,36890539458853715965961296068220190772),(810,8302025742199402438809),(813,4612231007314922168349),(817,4624944053267299324217251208593432),(822,77380661285711338512613440),(823,900812839911465014),(824,968384432145899670),(825,7121127828872801714200),(829,1639370194458083372),(830,1639378441399271468),(835,968391031027835033),(839,1648378493358686254),(840,1648386740299874350),(841,418469979155607759166624161877),(847,6494042136800291520647),(848,29319845718422571293335581),(849,8117540287063193264261),(852,1153060609606779089),(853,4612231007314922176541),(855,4990042282926429514369593045598345),(861,4990042282019735149658621567631494),(868,954862087519248519),(871,126035128804232467466305562),(872,1153045214564819101),(884,945863570601529265620656316510),(891,1013420428419604630),(892,14020088513049064382509),(898,37480722203628425615786021),(900,13209409044479287418887),(908,4686035996358868451388),(920,1153061708313116862),(921,262471398990104467994314973190),(935,680110070495371349),(943,163423802254450952530827460612),(944,841875394796636959252603879444),(945,14352044320389790793794),(946,1787965337157812228),(947,959377232891158676),(948,1823994134176776196),(949,1842008532686258180),(950,77078245219249011094184093),(951,14499618272979467206722),(952,9408830389920510238877),(953,1711437685778645084),(954,3547445),(955,31133234447846165530722324),(956,337597330710413533193341213180613894864924),(958,1031427680908943508),(959,3350797),(960,38388006895683748747452445),(963,3350805),(964,163424406791147737239764647940),(965,3252503),(967,3350807),(968,1153061709118496990),(969,83571004317720),(970,3547417),(971,761192459732680849),(972,3350811),(973,9408979019154983493822),(974,77077212224088984616427677),(975,3547421),(976,1612349146651205670),(977,3547423),(980,3219749),(982,3350821),(984,98966248038424),(985,3350823),(986,14942340130748496445506),(987,125905423614006),(988,1819512527466643500),(989,1842030525603495980),(991,124826092304153396034289690),(992,972877035583185029),(993,9408843892471847182400),(994,1026930671908069381),(995,3547447),(996,123153423269953),(997,1148536116774953113),(1001,8276168942867201469388755357417534),(1003,3547457),(1004,3252549),(1005,1148557008704381150),(1006,3252551),(1007,1153045214564909201),(1011,3449161),(1012,3481929),(1013,3514697),(1014,633901773084911525537613578372),(1015,3285359),(1016,14610298737421724516418),(1017,92368775725188),(1018,1878068121400131634),(1019,1896082519909613618),(1020,3318097),(1021,105564458254400),(1022,1026900988382969956),(1024,29319587432472643843104788),(1025,3449173),(1027,3514709),(1029,4612231000717047078932),(1031,4612231001816760033300),(1033,3514711),(1035,900800198816596040),(1036,954843394345042004),(1037,864771401797632064),(1038,1134987379439861884),(1039,4259615216966928964569845422441027113862021148),(1040,12618036865013211799574),(1041,1143994578694602878),(1044,815235655193903188),(1045,3514721),(1046,963850593599782998),(1048,80273342496822),(1049,1035908187637710950),(1050,684627416702812184),(1052,15385071001765033975876),(1053,3449189),(1054,3481957),(1056,3383655),(1058,3449191),(1059,3481959),(1061,12618036865012607426579),(1065,1652857348336697348),(1066,1008886589873487968),(1067,810728206269186100),(1070,118757524684933),(1071,1860053722890649650),(1072,657604719426961424),(1073,9445872496856035664072),(1074,69823657410009289765077124),(1075,1031430430090764457),(1078,563016480049487932),(1079,869296994543542434),(1080,544991086826258468),(1084,2576128490155799620174094440783916),(1086,1153060605781155997),(1087,1117012568181407864),(1091,15237582613719651172374),(1092,1148541615004549255),(1100,1031423831812767891),(1101,59847953106111429574983815),(1105,108209708004949294739537943),(1106,1139540462862344349),(1109,792726452276879397),(1115,5111721883152247919017174500581509),(1117,15385039471619370270793),(1121,139104932790487),(1122,12080586817),(1130,59848285192545700758487175),(1136,614085967227608346375146864736),(1140,15385147560759206117436),(1141,633902378470275642222282490014),(1147,7969952816526467080339),(1148,1720444882952626235),(1153,2695289),(1157,981897982155882520),(1158,711649014467035166),(1161,1144031963700273247),(1165,2150183035919168982243682177048642),(1169,140204712976574),(1171,1148541614803321039),(1173,1148524020469325969),(1175,1878069770868924493),(1177,9408978994412616229012),(1178,8191327264454321799303),(1179,983027757818548728225922727940),(1180,140200686035106),(1182,1148557006153883817),(1184,3579051200253008257049),(1187,8412688192242479177875),(1189,1878056575655616589),(1191,14021128846212858519629),(1193,959366238378991749),(1194,123314344747336099095494722),(1196,1153060607123431581),(1202,77380587633858430155210914),(1203,9445746397716005191887),(1208,8301940149613401129108),(1209,792726454291046533),(1211,1139514613868970012),(1218,119688268305299409180672066),(1231,1148538315999994054),(1232,7859263343234412232836),(1240,69822845645158361552429120),(1245,623989487689483388551901184148),(1253,13134536690778379984932),(1257,14020097521897922011165),(1258,7647013178574725871260090027810886),(1259,12986944728737324982289),(1260,860283745827127432),(1261,31133566489239492302766102),(1262,1148554808607121561),(1263,31133566520765789206003734),(1264,1026924081684324520),(1265,37783433305411992103944221),(1266,12986944728738600050713),(1267,8117134914162153488436),(1269,262468981064678267941168398340),(1271,1116972980930379896),(1272,12987079838376688615455),(1273,9076798002144061571207),(1274,9187437930889862357145),(1275,13208364209366475923529),(1282,2150158273491421285300415744196626),(1291,1153045214564786329),(1304,4056957340785745665848024880422976),(1309,12617964804669589348371),(1311,9298185943824139460677),(1316,1720444884026613847),(1319,208924121587804),(1321,9408708777335999340706),(1323,1148524020670759074),(1327,8191327264457945768071),(1328,12618036868861838114889),(1329,99517413433477),(1330,846776247090651269),(1331,1720444885033271358),(1332,14093884498192558907423),(1333,1540282755446382614),(1334,269902968788186869195566759980),(1335,869299742987010207),(1336,1720444882952806462),(1337,9445602257235269116061),(1338,3416421),(1339,108313439240333),(1340,869294245831483545),(1341,9408812373322977894598),(1342,3383639),(1343,14093884498192760234015),(1344,3416445),(1345,1589839396126556220),(1346,1589839396126687324),(1347,37783433323428041827393568),(1348,7646943840632349616836615204315200),(1349,1153061708313116883),(1350,29319845686892426971840520),(1351,8302039248048467902494),(1352,77380587570808037050065044),(1353,1153061709319864540),(1354,309517654471344368206515503124),(1355,995365345026842684),(1356,3383679),(1357,3137917),(1358,74357461301979076927676551),(1359,7822108621017824526366),(1360,968391031363379333),(1361,13134536697925339783204),(1362,54708505568571483967103049),(1363,1157562001754161216),(1364,869298644079460514),(1365,1612349146651205702),(1366,1585320401457225760),(1367,977347095474798616),(1368,977347096280104984),(1369,8006697660041149349940),(1370,3137657),(1371,1148557007965921468),(1372,8117540287063797440665),(1373,12581143376865792696342),(1374,4464548966684317450269),(1375,881516073602648977986883854404),(1376,1335350),(1377,140204712886460),(1378,1148557007965921461),(1379,66497598484775708381413400),(1380,29319919505397767626555414),(1381,3137889),(1382,115465033918161135642271766),(1383,115457101809195093984813111),(1384,116010624778388),(1385,9408852909568586088641),(1386,977365238222061640),(1387,977365238222078024),(1388,1540285504695230534),(1389,2941271),(1390,869298643609600157),(1391,3416405),(1392,1589821251701587988),(1393,8006751703236677795904),(1394,13208364209366677250121),(1395,29319845709414273399390228),(1396,29319919527919614859722784),(1397,1720444885033402462),(1398,1139528917520195737),(1399,846776246755074181),(1400,126037453485803870320500804),(1403,1720444885033402430),(1404,1153061709319864508),(1405,1153027620096721055),(1406,8191327264457543114887),(1407,977365237416656950),(1408,136350784225380),(1409,14093884498192558989367),(1410,1148557008301686972),(1411,689132662241525788),(1412,135802303979668),(1413,544989986912116756),(1414,7822288786995836600404),(1415,140750441906345),(1416,9371914347487110922366),(1417,8006589573650897764380),(1418,2150128559605231334346751075393563),(1419,7379386762146062336052),(1420,689132662241542196),(1421,9150274193224595308596),(1422,1153060608197492924),(1423,9371635122109512581172),(1424,262470492037476332793191841836),(1425,138546787590209),(1426,9408979019702189138082),(1427,15237474527328594370598),(1428,9445705853218019000392),(1429,103366240968851),(1430,117110606307475),(1431,1153027620231151785),(1432,7933005284632488460420),(1433,846776247359185044),(1434,9445872513898734166197),(1435,1153061705292841119),(1436,9408839397120100843670),(1437,15385147574503235821645),(1438,9445872513898734067869),(1439,38091780385586974664184160368549709326000882597894),(1440,7121289985950399873183),(1441,105015844151461),(1442,1153060607593390268),(1445,3449209),(1446,972895729159970963),(1447,12101555048698482335814),(1448,63778253305456582278062212),(1449,8302007728899599098006),(1450,1720444883154198590),(1451,77380587521269540660576461),(1452,851250156950986844),(1453,12618009843415648559126),(1454,1139516821281816738),(1455,2793593),(1456,140750441922729),(1457,314470321470415540720478142508),(1458,118757524668551),(1459,968358042658701342),(1460,689133764974657566),(1461,1153060605781213341),(1462,572025880273715260),(1463,1013427024415588488),(1464,9076816019291618558130),(1465,14093884498193632993367),(1466,12986944727637813362705),(1467,9482747966750613733440),(1468,972863841443577989),(1469,249),(1470,274854729019115366590001463342),(1471,3449175),(1472,1724930340168572950),(1473,959377233696596121),(1474,9150292209824074612856),(1475,9445881522749001547998),(1476,4612231007313512865809),(1477,8053596213),(1478,1139514621721690274),(1479,532533),(1480,37783433305410893599178784),(1481,2150183033198643116711202311913476),(1483,136347495440437),(1484,262463237744553761983627837444),(1485,9924825742699498405954),(1486,86441664369572614550757395),(1487,1724931989905834064),(1488,38388006895682650443800607),(1489,139646433435713),(1490,9335160511064878760114),(1491,12544222866021097578525),(1492,1711437685778513980),(1493,8412616123095850721344),(1494,1540282755446382662),(1495,37783433305411993916112928),(1496,1544788004811014176),(1497,1148555905367113890),(1498,9445602264933125603473),(1499,12544240884268099321929),(1500,810733705034899477),(1501,14056873898312282554441),(1502,38386973855493776128655380),(1503,8412616116498780954676),(1504,1026930671908069430),(1505,9298059812248247607377),(1506,9445881489759290073250),(1507,1319590975911280644),(1508,3375225),(1509,37783433251362199170162708),(1510,1603349094557589572),(1511,9445881489759759777937),(1512,74961370570737659809038352),(1513,869296994543485073),(1514,12544222866021097775172),(1515,12986944728738130296861),(1517,38386973855493775927328800),(1518,9445881522749001547966),(1519,12618144956902162473030),(1520,702614874425565238),(1521,711616573504430103),(1522,8117414156583860076691),(1523,972870438513459335),(1524,63475173286816934754680979),(1525,77380587633839737786450082),(1526,972864940955205767),(1527,936841641494454414),(1528,8117553784115361456276),(1529,1531305793096949842),(1530,972864940955279495),(1531,841868142865338991989878308928),(1532,63639366426696328461942222926344003650),(1533,12986944728738600427593),(1535,12101501009351378804804),(1536,123151745196057),(1537,309517654545131344502293340220),(1538,972895731307806868),(1539,12987070831177568362525),(1540,14093884496542821785631),(1541,4612235505416387600413),(1542,9445602257236074447005),(1544,103367843513964111937658905),(1545,564566552341255224669725327508),(1546,9408947485158948569250),(1547,8412697195593711812805),(1548,138546787590197),(1549,633901773380077451713015414940),(1550,9445746396616157954201),(1551,1139548160517742812),(1552,7674638264415529607304),(1553,12544348966810663755796),(1554,4503229787095005882048728666259588),(1555,477901076598071983133196140677),(1556,1153058410315129045),(1557,136904298913985),(1558,3121509),(1559,107606942186582415551791124),(1560,106115355779234),(1561,9372062948129113825311),(1562,3468402264857574031380),(1563,869298644079460476),(1564,16321605477540953281576964),(1565,15975024496765919461384),(1567,841868142865338988141386137620),(1568,38388006841633956014825492),(1569,12618144951404268740681),(1570,163423802254450953630540414980),(1571,12618253046591754223689),(1572,119687567288493311217205314),(1573,56828391421303441981989566690842263616),(1574,118758464233607),(1575,17614096571487847391846150224063021060),(1576,14093884498192089145375),(1577,140750441922735),(1578,9445872500154570481865),(1580,12581242475300793319484),(1581,544988887400448032),(1582,4464548965584000516113),(1583,881490688558545369538071666756),(1585,990909029500002437),(1586,1153045214564909263),(1587,1153045214162247887),(1588,972888030967963781),(1589,65894058146388948185825332),(1591,309521886043794948980335935524),(1592,846776246755106969),(1593,8043708269822869651508),(1594,972894630118334617),(1595,105564458500160),(1596,58035117751989548841205824),(1597,841876607301413200737071677508),(1600,4464575988282216226838),(1601,4686036011201805647901),(1603,544987237797502998),(1606,572025880273731646),(1608,1153060609606852796),(1609,7674638255618496987271),(1610,4686035992510107934751),(1611,6896633338210592205112012689809490),(1613,2809977),(1614,54708505568571484302647369),(1615,1535796200598241372),(1616,4686017978111598256150),(1617,105561236963353),(1619,77380661420849018577494191),(1621,38388006873161902185701407),(1622,38388006873161902521286687),(1623,8302021240249378193558),(1624,14020088513048594579485),(1625,3407993),(1628,314474552120375782775898505247),(1629,1612345298226036774),(1630,13208332683068834390054),(1633,105561236963381),(1634,12544348966810663952413),(1635,106115489988671),(1636,7969952822021810364549),(1637,7969952822022145998981),(1638,77078356052832540872138900),(1639,14093884498192089227295),(1640,1134992872366907446),(1641,981897982156111924),(1642,1134993975838171159),(1643,140750441849005),(1644,9445881489758954471581),(1645,7896021713497137275014),(1646,1139540462862303411),(1647,12986944727639021322271),(1648,7932901679850289528979),(1649,968373436358566035),(1650,38388006895683750760792096),(1651,4685909893919564873760),(1652,1531277205727518788),(1653,12987079838376621506589),(1654,12987079838376621940768),(1655,1013427024415490181),(1656,9445881489758484709533),(1657,12986944727088862855199),(1658,77078171589914098054824056),(1659,1148524019194282141),(1660,14093884489946423025695),(1661,9445872513899875115196),(1662,9408812373322977894601),(1663,8117540287063797440645),(1664,981897982156210240),(1665,7674638254518985359493),(1666,12617996332616565317651),(1669,940892767501369921841813692445),(1670,115758115495227372037423126),(1671,1026932878649893005),(1672,12148039828),(1673,8117535783463566090397),(1674,7969961827575153287318),(1675,1711436584052031547),(1676,1711436584052023325),(1677,85770027573276),(1678,9150553421901131186296),(1679,1720444884831576111),(1681,1148557009039663292),(1682,1153035865628205165),(1683,6641485465757173096503),(1684,37480722203628425615786028),(1685,139646433435701),(1686,1148557009711120606),(1687,1148557008100319422),(1688,7969961830870668173448),(1689,139650057355385),(1690,12617964804669790674951),(1691,105563317805120),(1692,98964167098393),(1693,869298644079050780),(1694,1603340847884836932),(1695,141295566192694),(1696,1315079681447600149),(1697,210015244607582),(1698,1720444882952659003),(1700,141295700901952),(1701,1612345298225651719),(1702,12101501004952929615880),(1703,968361341327933576),(1704,12101501001654058819601),(1705,77380587620352029118341288),(1706,4686036011202610970655),(1707,8117535783463230546077),(1708,2251609936497372893390938420232236),(1709,124826276812127629019258942),(1710,106114750791696),(1711,1783486482179801134),(1712,77078355922227602391466014),(1713,135802303979684),(1714,1153061709319471277),(1715,1711437685778645052),(1716,7261357683376656222105742725922820),(1717,1837529677708247086),(1718,140204712566957),(1719,314474552120465838824252162068),(1720,12101519016052702380037),(1721,1819515279198765102),(1722,21104030009139818081447655068085469228),(1723,68916741670855888258367620),(1725,38388006954235494054682697),(1726,9372080983420290474079),(1727,1148557006153785506),(1728,38388006895683750760775712),(1729,12987079838376689066064),(1732,122408425186410819356295234),(1733,119688342092277903713206338),(1734,12544240880419607224340),(1735,107605171299158485925003268),(1736,12987070831177568526368),(1737,14093884496543895789647),(1739,12618144960200965808201),(1740,12617949347),(1741,138000857333908),(1742,14647106653327127003140),(1745,1134960438653132854),(1746,12986944723789992796192),(1747,126037194979185259254030404),(1748,869294244891959444),(1749,77379074744117759553290256),(1750,9408911458013143376062),(1751,106115020120092),(1753,38387896273767753061204000),(1754,1153061709319676109),(1755,936844940431990924),(1756,633902378359595177778682806431),(1757,14905541226988472623148),(1759,1842000837849948164),(1760,633902378470167533289223741588),(1761,1067478469435760772),(1762,1612345298024800335),(1763,4219216619733235869011128433573952),(1764,1765480330611507246),(1765,1603338098971279396),(1766,936845489248256133),(1767,9408699767386824523935),(1768,633902378470167539337812926622),(1770,3448953),(1771,2891897),(1772,544988887534764064),(1773,140754200223897),(1775,1134990677303566391),(1777,864774699459543095),(1778,1697910392141611040),(1779,12886147193),(1781,1135012667536121911),(1782,62871669684270893469147278),(1784,846776247694631065),(1790,544986138285875220),(1793,972888032578576517),(1795,9335065929974743072916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bc08b880f11cd 0xb9c40d43e587ca 0x18c61838301043e 0x10f608080f50879) (w 0x271c40d80811895 0x137461f89b1036a 0x2b7c53e8d35087a 0x16425e886b10d2)) (q (w 0x19364e18203137a 0x1b7a32cc6750c45 0x267431883b10c9a 0x24242df85b90902) (w 0x273c01785af0b86 0x4fc41043e587ca 0xf744d8876b138e 0x2b7c53e843509ba))) (q (q (w 0x37f443588690ae2 0x16fc2dc84bd0dbe 0x111c4ce8419005e 0x239c40d8045029e) (w 0x3bc08b810b0236 0xb4098890907ca 0x170c2d7806500b2 0x2841d54131805e)) (q (w 0x2edc2aa857311c6 0x1dac17087f51236 0x52c27c8857003e 0x12044948059025a) (w 0x12f44bf8d3515be 0x155432388e28143 0xf7426e84d90202 0x20442b80d70eca)))) (q (q (q (w 0x25fc69a80a102e2 0x2b7c2408059097a 0xeae48d87f48143 0xdac15d875d02b5) (w 0xd1464188e315ba 0x2cec53e87f10142 0x1b7c43588690aee 0x16e42d280590dca)) (q (w 0x24144c089290b7e 0x263410189870b86 0xbc2d78065005a 0xb1c53740a18262) (w 0x56a1f2c3bb0782 0xf941b6835d10de 0x13e2323c7550ae3 0x1dac09f82e10756))) (q (q (w 0x14bc4c383dd07b6 0x1e40a7817912fe 0x4540848857008a 0x2cec53e88e309ba) (w 0x21a44078adf0aee 0x28436f80ef10d6 0x241432389990dca 0x4c4494898d1302)) (q (w 0x12f42d785c30b72 0x19402c802d005e 0xbe40b188fc8143 0x21a40968d3b1532) (w 0x1b7c64385550ace 0x13542f88693061a 0x4c601786dd09e6 0x58e1838241076d))))) (q (q (q (q (w 0x2c4c2ae83fb16f9 0xd141b38c8316da 0x2bac23f829d02c6 0x2a640b8817509ea) (w 0x21a40968b3b14fa 0x1b7c643837d10d6 0xbc25e86e5191a 0x194050813100b2)) (q (w 0x1d3c4704241805a 0xb8636e84f309aa 0x33540b88a6f02c5 0xc1c10d8207025a) (w 0x58e1708463190e 0x256c643864119a9 0x9040b18369146a 0xb403280a10262))) (q (q (w 0x5141e5891482c7 0x4c44a289a9190e 0x26d2098c131146a 0x14bc5048a05027e) (w 0x20742af807902f2 0x13d4096805911fa 0x21a456f8a7d09ba 0x1b7c6438dfd10d6)) (q (w 0x4c60988463097a 0x90611a80790491 0xbf44ad881d10de 0x4c41b48359186e) (w 0x45c085811b062a 0x194016816301de 0x4b43bc41318142 0x270c3498c870ace)))) (q (q (q (w 0x58e36e84f309aa 0x2672170c5670d25 0x35ca186cc87028a 0x2bac3da83fb053a) (w 0x2a642ae84f51886 0x21a45448b3b14fa 0x1b9464686df10d6 0x80c4de8059097a)) (q (w 0x19401780a102c6 0x5c21d5c131005a 0xf2e31880790e9e 0x1204621864d1339) (w 0x2a244848a7d0abe 0x12f436f830d10d2 0x273c1e583b1005e 0x17c410189bd0756))) (q (q (w 0x194050813102c6 0x1064518430d805a 0x29f422384dd09ea 0x21ac434812d15be) (w 0x3bc25e86df190e 0x4c40b185f1061a 0x4c60508065005a 0x13cc26a874f0409)) (q (w 0x91c1db41638dba 0x25fa186cc8d06fa 0x191c48283ab828a 0x24a418683b19332) (w 0xa742ae8b7c861b 0x32345758b6d1676 0x2a6443580590dca 0x13d41fd802f1886)))))) (q (q (q (q (q (w 0x12f436f886914fa 0xc341a283b10142 0x24a4643812d02e2 0x58c10189871302) (w 0xbc01680650142 0x194c11541638262 0x1d4c1f2430d8492 0xdbc4bf8145120a)) (q (w 0x26341708c8711c6 0xb403289811252 0x58c07783151332 0x3282032c1310142) (w 0x19432389050756 0x58c07783151332 0x28409889291302 0x313a032c02f005a))) (q (q (w 0x105403240a187ba 0x217c06e82e28263 0x2e4c1a387730c32 0x1ed4372802b09ae) (w 0xdd43a88c7a8057 0x1dcc1ed867a81bb 0x12f426b802b0df2 0x2cec3da884d1502)) (q (w 0x80c4d1402b8dca 0x29f41a181639352 0x408342e18b5e 0x15cc17080d90292) (w 0x21a425e802b09b2 0x16e42e1802d15be 0x15dc3c787870b7e 0x21ac098815f00b2)))) (q (q (q (w 0xae01780650dbe 0x106441087b71781 0x184a170c163097a 0x25c433742e38032) (w 0x1374170812d040a 0x12f427984d50056 0x29f44358adf0dba 0xbc2d786df10d2)) (q (w 0x26d2015c131005a 0x5ec29a88e501ba 0x135420c842500ce 0x2b7c36e84bd09e6) (w 0x1b7c43987eb10d6 0x16414a844f02c6 0x13e4023842081bb 0x1fac4348a7d07fa))) (q (q (w 0x374399816310e6 0x16bc36f84bd09ae 0xb401785bf0b72 0xae015813100b2) (w 0xb4023c4190cdd 0x21ac56f802b09b2 0x16bc0b184bd0dbe 0xae0168131005e)) (q (w 0x190c0b88c471359 0x12040da88310102 0x12f420c89071782 0x12f401584dd02c6) (w 0x21a453e886b15be 0xbc2e185af0dbe 0x1372015c02d0262 0x2b7c25e80ef008e))))) (q (q (q (q (w 0x2fb2023c6df10d6 0x268c41880890a5e 0x46c02389a9120e 0x170c2d7802b0216) (w 0xc94098802d005e 0x261459f402b80ca 0x32340a483870f16 0x35144358ccf0dca)) (q (w 0x13d402683c71532 0x1b7c4348a7d097a 0x1a3a098c02f190e 0x29243e98163853a) (w 0x136406e87ef085e 0xf74080878d0f1e 0x21ac56f87890292 0x1341e38a99005a))) (q (q (w 0x36409884f507f6 0x29f425e8c43190e 0x57c01786df10d2 0x207a06ec0650056) (w 0x10f426c8c45049e 0x30241c486eb0142 0x2a644358adf01ba 0x1341e388730fd6)) (q (w 0x321c06c813109ea 0x21a453e84bd1886 0xac0af802f0dbe 0x17c410240dd80ca) (w 0x13cc26a80dd0263 0xac643812d0dba 0x157423740dd805a 0x5261e384bd0dca)))) (q (q (q (w 0x5c424080811061 0x4b43c480d7120e 0xa9440f424f82be 0x93c6678389027a) (w 0xf74098804d078e 0x3746fe84dd08a6 0x2b7c36e84f309aa 0x12f427a8a9910d6)) (q (w 0x4b436f886914fa 0xbc032802b190e 0x146c47240dd805a 0xb402380dc849f) (w 0x26a44b889a2808f 0x321c023812d005a 0x13cc26a81310056 0xac643812d0dba))) (q (q (w 0x9c41d640dd805a 0x1c843468b63056e 0x1bdc4d141318c22 0x321c09682959352) (w 0x11c06e8117049e 0xac01688731056 0xae01780650dbe 0xc94015833f00c9)) (q (w 0x194192897f00ca 0x11e323899c8057 0x182a032c32b0055 0x273a06ec751094e) (w 0x522127c75d0ea2 0xf6c1e28a0505ba 0x1d7416a8a728293 0x24b4195899d056f))))))) (q (q (q (q (q (q (w 0x16bc4d485c3120e 0x21ac56f8cc511ca 0x12f4015802f0dbe 0x11e496804685bb) (w 0x26a416e89b500ca 0xbc2e185af120e 0x1d944c242dd805a 0x137426c80f7020a)) (q (w 0x4d414a88be85c3 0x1f3419b832b0726 0x15943b787b50292 0x2cec540812d0aba) (w 0x11fc170829d0dca 0x13d40268a9915d6 0x12f402c8adf14fa 0x3dc0828b988293))) (q (q (w 0x2db426d835111f2 0x2bac026829d0292 0x2a0453e8a9909ea 0x321c435886915be) (w 0x1b9464686df00b2 0xb74015802f097a 0x11c414580a4820b 0x26744bb823b0386)) (q (w 0x5c41958081010a 0x3bc08188e50aaa 0x21ac0968adf09ba 0xac25e86df190e) (w 0x29608289b505ba 0x4b456f816709b9 0x29436f8c8710d6 0x1b7425e84f309aa)))) (q (q (q (w 0x29601582bd05ba 0x4f40a182a512ed 0x1d5448384f50dd2 0x11c56f8a7d1532) (w 0x1944358869133a 0xbc25e86df190e 0x2941e2855505ba 0x20c2023c105136a)) (q (w 0x25dc06b852717ce 0x159c27a8a0511ca 0x26a429a8a7d0aae 0x1940238869025a) (w 0x135420c86df190e 0xb7436e84bd09e6 0x26d405283c50aaa 0x197c4d14047820a))) (q (q (w 0xac15e804700cb 0x1adc0e487be808f 0x310c1e980a10fa6 0x2a6407b84d907ae) (w 0x29f427a804d000e 0x59a003c4bd09b6 0x13546438dfd025a 0x268c4b886dd09e6)) (q (w 0x13d40268251000e 0x4b40778adf14fa 0x321c6fe886b10d2 0x16416e802f0dbe) (w 0xac023832d117e 0x1072003c02d097a 0xc84015402f889e 0x19044e44007800e))))) (q (q (q (q (w 0x24642d78385145e 0x2a6417b871b0e3a 0x254436f886914fa 0x1c4ba86670cd6) (w 0xae0038993135e 0x80a023c9af000d 0xc94023404d822e 0x159405e8a2e808f)) (q (w 0x19ac4a886650dfe 0x15545f98932814b 0x272405289e714a2 0x21ac56f8a81008e) (w 0x264c4ba84bd0dbe 0xae003802b14aa 0x21ac3fa82db135d 0x19a425e866b0dbe))) (q (q (w 0x3162003c0070056 0xae662857306a6 0x11e4108adb1979 0x29647d80fb11ad) (w 0xa7406bc27706ad 0x1c0c37f8333020b 0x1b942b28a6715d6 0x146c2b38ae0827b)) (q (w 0xd3c5e54143897a 0x2e0460441498dca 0x11c52341678b86 0xafc124822d046e) (w 0x87c532808106be 0x255c0a5814f13de 0xc8c46b41c9825a 0x2ea211dc1c9046f)))) (q (q (q (w 0x9461a785731776 0x281c128823b11f5 0x26cc64a891d097a 0x13411b423b800e) (w 0x8ec00389b3009b 0x3bc10180a48517 0x8ec14588fb0292 0x27ba11dc007097a)) (q (w 0x4f2145c14b029e 0x223c3818b030352 0xc4c40688131502 0x16bc2b28c3514d6) (w 0x62a09ec6e5097a 0x62e1b38a651666 0x28cc11d86411399 0x24744ab812d027a))) (q (q (w 0x8ee00389b3192a 0xb9c14ac2450605 0x12040b8808113de 0x247411b82a5822e) (w 0x1c4d98007192a 0x146c51942dd8476 0x281c44189711056 0x94438180ef014a)) (q (w 0x23ec1a785730292 0x1b9400384bd05ba 0x66c51941498476 0x45c46b813b027a) (w 0x325448e89570316 0x1c0a489cd1366 0xb764ab864084a3 0x299c68582d5198d)))))) (q (q (q (q (q (w 0xfd454c888311aa 0x2ef44f787ff100e 0x3bc085811b192e 0x281c46b8089040a) (w 0x16bc09e81a50276 0x23ec2b982dd1466 0x8ec0a489cd04a2 0x12f426a8c95123a)) (q (w 0x4f627980071366 0x52611b81c9140d 0x72600389b3097a 0x204412487e9072d) (w 0x11c410820f045a 0x192452383fb13b6 0xf6c00384bd057e 0x8ee003895706be))) (q (q (w 0x276c128c649148d 0x1c503812d041e 0x56408b823b060e 0x281c09684f30392) (w 0x2ecc3b64159800e 0x1340ac41c984ce 0x296c05e89cd1366 0x5660038957027a)) (q (w 0x514173823b1be1 0x20403c891d13de 0x1c08b8171054a 0x2f44e68a07046e) (w 0x134003895714b6 0x26cc05e89cd02b2 0x1c09e8a5b12ae 0x5243ce89cc809b)))) (q (q (q (w 0x29ac2d285b1123a 0x255c4d984bd025a 0x281c1ed8da7101a 0x2dd20a4c565000e) (w 0xc8c5e8815983f6 0x354416988ac8477 0xbe41ce88d7076e 0x2d6a152c3671466)) (q (w 0x2734152891d028a 0x203441381490476 0x14d41ed8da70fca 0x13cc4d984d5140e) (w 0x197c0038a330aca 0x1c09e8a5b009a 0x11f437385c6809b 0x220c27c8a6b0e06))) (q (q (w 0x369c4038677101a 0x12f41ed8bb71806 0x2ac4701828a8293 0x8ee50385f111ae) (w 0x1c09681490646 0x7141a785f10ae6 0xfec2a08bac8293 0x1d143718791148e)) (q (w 0x203442188830e06 0x300c6d388070cee 0x17c425e83db176e 0x1c52d85db038a) (w 0xa9437b8a06854b 0xd3c2b980070292 0xa9641082508293 0x12f41ed8da7101a))))) (q (q (q (q (w 0x197c50342dd800e 0x24740a282dd05c3 0x23ec2b982370292 0x2f44e64149800e) (w 0x255c4d980590292 0x1c026813d14b6 0xe042848a468293 0x34642d38b210c92)) (q (w 0x210c4418bff180e 0x19dc3ea87e5104e 0x300c6d388070cf2 0x1c25e83db176e) (w 0xb841a781f50ae6 0x16447d81491466 0x13600389b3009a 0x273400389571271))) (q (q (w 0x1c09e8a5b009a 0x281c11d86f6809b 0x276c4558046827b 0xafc25e8649148e) (w 0xb9c0858294808f 0x526040807913de 0x281c4ab8b8d008e 0x3762ec80dc808f)) (q (w 0x1c54378868110fe 0xe8c3a880470e22 0x1c51985550477 0xa560038a59046e) (w 0x46c17e869f13dd 0x52416ec1710216 0x29644ab8b8d057e 0x1bc4340887e8293)))) (q (q (q (w 0x3740a487110e2a 0x235c06eca590ea2 0x155414a812d0276 0x5260038a331366) (w 0x2edc3ff8a7d0549 0x21fc2ec8a17140e 0x1d4411d857d0b1a 0x57c09e423b897a)) (q (w 0x8ee003823a827b 0xafc14ac6990d61 0x27ba152cb8d0e16 0x317c085811b0176) (w 0x21fc2ec84a7054a 0x1d4406e857d0b1a 0x4b452c825b12ae 0x2edc402883d0476))) (q (q (w 0x296425e813d07b6 0x8dc0a480071466 0xa2a05dc0071366 0x3761ba82f914ca) (w 0x3bc523877705c1 0x1ce46e08791027b 0x296c37785a512ae 0x159c25e83130b5e)) (q (w 0x13cc2f880dd11f6 0x37447d81f509aa 0x1c26a84f30be2 0x8ee03c89ee8293) (w 0x81416e810b0236 0xb762f0887e84b7 0x255c5c682bf04b5 0x1c26a84f30be2)))))))) (q (q (q (q (q (q (q (w 0x29d413087d284b7 0x209c359876b15be 0x2fe45ed871f0202 0x50c28d8ce70b5e) (w 0x7d42b384bd070a 0x136c30884068287 0x358c0778a47041e 0x17846dc854d0f22)) (q (w 0x2b0c57c859b0cea 0x1ce46b682a704b6 0x159c1d38957097a 0x50c52d86ef025a) (w 0x23ec0a4813f028e 0x135427985f101ba 0x16405d8237000e 0x2ee0038a591366))) (q (q (w 0x59a023c65f008d 0x2c143888a5b0dc6 0xb82023c751008e 0x4f206ec007034e) (w 0x170c52d854d0fb6 0x129c15280dd0b4a 0x163447d887f03c6 0x11c2aa85910afa)) (q (w 0x1d441d3800712ae 0xe0c0a28007046e 0x12f455d8bb6808f 0x29640238a3281bb) (w 0x1c4d980bb123a 0x2e746c68130808f 0xe3414f81850d1e 0xe0c5618a5b19f2)))) (q (q (q (w 0x216447d837503da 0x11ec4aa87990f6a 0x223c0e681cb0662 0x1e8c56f8a75104a) (w 0x159c2b185570fae 0x203453e88130aaa 0x7b45358313102a 0x5141c180470b62)) (q (w 0x16425e80bb123a 0x11e0038a591366 0x27341b48753161d 0x1c026804714b2) (w 0x11c0038b00808f 0x1361ba8c70808f 0x11a05dc14b1061 0x15940d240478cba))) (q (q (w 0x4f603c88228263 0x4fe04080791039 0x50e08b835f060d 0xc1c172821b04cd) (w 0x52c42b41498602 0x61632e899682cf 0x6a023c047000e 0x1cd20d2c57f0b1e)) (q (w 0x17a416e41a78d3a 0x15fc0d28c72846f 0x15f42c68cd2834b 0x11c0038b9684b7) (w 0x16fc200863c853f 0x2ee0a780ba854b 0xa9e0a7814b1045 0x11a16ec1fb093d))))) (q (q (q (q (w 0x1a43d042f9971e 0x206c08488e680d3 0x7440de42fd9816 0x7461a98c40837b) (w 0x1c519875d1399 0x239c07781d0862b 0x206c040822302f6 0x3254484814f0296)) (q (w 0x14c43a0899d13a2 0x270a0e8c4bd0eb6 0xc540e882238eb2 0x5d20e8c04705f2) (w 0x5e4040807905fa 0x14c43a089d10dca 0xc540e882230eb6 0x26ca0e8c04705f2))) (q (q (w 0xbf646b8223863e 0xc560e88007008e 0xc543ad83291181 0x74417c804705d6) (w 0xc5460088cc862b 0x29620e8c1d1008e 0xbe400381d1154e 0xc561a28cc683a3)) (q (w 0x223c194c70314ce 0xb5440688131502 0x273437285af14d6 0x296a19bca590aca) (w 0x273409683370e8e 0xcde00381d105f2 0x201c54c88830651 0x81407784db0ffe)))) (q (q (q (w 0x1b9425e84f309aa 0x17c452d85af05aa 0x235c3a38a590aca 0xbe44e681d1066e) (w 0x5144d94329800e 0x88c1944337923a 0x2672111c007008e 0x273c4e8804705e2)) (q (w 0x88c39f81d105f2 0x27320e8c2230eb2 0x88e0038047172e 0xbc65d48a9b159d) (w 0x1dd417a861b1601 0xb6c40487ff10be 0x26cc0818cc50056 0xd144ab82b711f6))) (q (q (w 0x94215bc2d50782 0x223c18d87230c66 0x203440987c70fea 0xb6c0a28a6b102a) (w 0xadc48e85c31366 0x1c25e8a5b0dca 0x94616a83bf06fa 0x15cc3248777148d)) (q (w 0x26cc47d81450206 0x94459b812f123a 0x4be16a800712ae 0x23ea098c1311365) (w 0x26cc56e8145089a 0x16c41e083bf0736 0x4c452d8b37123a 0x255c0978a330aca)))))) (q (q (q (q (q (w 0x1c17082d5000e 0x4c615783be825f 0x29640e8812f008d 0x183a097c223000e) (w 0x197409741d1895e 0x88e3a989cc825f 0x11c4d98007063a 0x1082128c007025e)) (q (w 0x163443f40238046 0x30cc48e42b78afa 0x255c4e686471afe 0x1c0978a33053e) (w 0x255c6bf89cc85f3 0xbe42d78a5b053e 0x23ea17cc007025e 0xb8218dc10310fa))) (q (q (w 0x2b7c18d84dd07b6 0xa7c4e68a6b101a 0x9440978047097a 0x26ca17cc00705f2) (w 0x15c448e431b800e 0xa7c4e6831b028a 0x9444ab812f05f2 0x4be0038b01000e)) (q (w 0x24b405d8115039d 0x53c40d41cf810a 0x39c52b42518296 0x5d403d8c7881cf) (w 0xa7e701825102f2 0x295a050c3c50141 0x1a0c53742f98d06 0x2be218dc70f0772)))) (q (q (q (w 0x23ea17cc92305f2 0x4bc4bc43298ace 0x2472097cb7b000e 0xc844d1433f828a) (w 0xd1e19089ac8687 0x26421abc69b0f35 0xc8469f4381868e 0x4bc0038a4c871b)) (q (w 0x25e21c9cb7b025f 0x295c1ab42e185c2 0x30c21abcb5d06da 0xc9c4d5415582aa) (w 0xe6e3418266872f 0x373a1d1c2c51841 0x177459c43ab873e 0xf1636985168763))) (q (q (w 0x27aa1e3c5131a61 0x179c2a743c98792 0xf4e02c875e8797 0x5220e4c35f0391) (w 0x7b410841499b32 0xd7e0078c268423 0xfc2159c6c10565 0x2c27584690856)) (q (w 0x1b2c277862b0502 0x165c18086c70e26 0xa061ba8125060e 0x11a431381e709cd) (w 0x1c3429186bf09d2 0x1d3461486bd0b12 0xace10582b287bb 0x862171c10905c5))))) (q (q (q (q (w 0x1bcc1cd43e5978e 0xd8c1cdc7110e2a 0x101e67d8af886c7 0x69a215c18d03b1) (w 0x23920d3c5e90742 0x6c635442f8206 0x10f62eb85cd1112 0x522223c3231365)) (q (w 0x53c0b34149971a 0x11362658be882cf 0x113e2c085930465 0xd8a237c03d09e1) (w 0x356209bc36f026e 0x48c0e1436388fe 0x164c43f4123812e 0xcac4df44718b02))) (q (q (w 0x130c375854288f7 0x4445f2449f8b72 0x6c1e884ee8223 0x112400b8011182e) (w 0x24dc23f8d5e89af 0x29c226ec4fb159a 0x137456684f7053a 0x2f8a26eca7d1532)) (q (w 0x34e44cb44e78276 0x16042c98cd28a13 0xec01a80ce8a2f 0x130c27b403b87e2) (w 0x131468244f78b72 0x8ee040823a8a37 0x11241e883cd07d5 0x12bc00b80110036)))) (q (q (q (w 0x804307840510c6 0xf463a885250b12 0x35aa1f5c32b1985 0xc844d245238f76) (w 0xf041548b5c8a4f 0x8a4182452f877e 0xbe61ab82f88453 0x178455b8b250e61)) (q (w 0x38c6da8233089e 0x9fc2fc4357873a 0x17b213fc5550e16 0x1cc42c0870b0aa2) (w 0x15061ef8852889f 0x1e8c054830f0399 0x13ec1168815056a 0x2a60a283fb13be))) (q (q (w 0x348c341893d0451 0xad619380f28453 0x82c00782291251 0xc3e6bf895e8453) (w 0x354a2a6c3691252 0x295c248830f127a 0x2adc2c086ef1922 0x17c42a68d230d06)) (q (w 0x24f40ea430f89e6 0xc3c00a89290452 0x756377854d1922 0x25f42f8816d0b45) (w 0x2b8c6f142299336 0xc3c55c8de2861f 0x2f7422780a90d7e 0xafc34b839309e6))))))) (q (q (q (q (q (q (w 0x24c45c6890912c6 0x1a442a0861c8153 0x2a4c241817f0cea 0x1e8c13f81cd0396) (w 0x8c440a8825106e 0x277c27d863d04be 0x5140f285b107f6 0x2a41be87fb0c22)) (q (w 0x26e42f88963057e 0x256447381e50b62 0x2e3434b828f1212 0x258a054c9311302) (w 0x1a5c279844f057e 0x29f41d489bc8397 0xa8c13f88250ca2 0x2a44e2866d0396))) (q (q (w 0x7942d885f10df6 0x24240a2895911ce 0x24c44c08b8d0d2e 0x271c32489628153) (w 0x97a054c0a90397 0x197c41b89bd07f6 0x47c183820f0c3e 0x18444b1832701e6)) (q (w 0x271457c86750df6 0x72c4c086ef1922 0x2a648485b10152 0x334c13385e10a59) (w 0xda41b6835d1252 0xd5a079c39d01c6 0x16046698449127a 0x36d407180f3156e)))) (q (q (q (w 0x86c17f40f3873a 0xc6c53786c7039b 0x97e1b482d5165e 0x2fac680839f01c5) (w 0x22b40388a0681c7 0x95412c83a484ff 0xdb452b8054861f 0x51409d88b480ab)) (q (w 0xd5e23484f08637 0x26321aec6c509d1 0x2d741cd41b38366 0xe7e2618a608737) (w 0xbfa227c7c91385 0x11a6103820b06d2 0x6ea241c3d1117d 0x2982248c4ef1a1e))) (q (q (w 0xb0c5ae44e98976 0x3ce07981d48a83 0x3204530831914e1 0x15ac30041d5964e) (w 0x132c5a8454d8932 0x10a0b9c4eb02e6 0x2b1449880a90f86 0x38a021cdb505d6)) (q (w 0x2a42c087c30a5a 0x24c46da86ef0086 0x5ca021c2eb01e6 0xf32071c52918c6) (w 0x38c278814f0296 0x37b2071cc630a52 0x99a068c0d1050e 0x7944bb4173858a))))) (q (q (q (q (w 0xd761ae87108a9f 0x5c22a8cd991251 0x132c411455780ea 0x34c01d807509de) (w 0x36dc05a809d012e 0x165c08c833d058a 0x23fc4ae89211162 0x12c425584d68077)) (q (w 0x7ec07188b10076 0x257419885ff1242 0x1d647f81190b2e 0x1242162cd4314a9) (w 0x10ec264818d01c6 0x257419880751242 0x1d647f81190b2e 0x13ea071c1630e35))) (q (q (w 0x29841fd86b91146 0x2a6453e81d482c7 0x1d4c0798228831b 0xefc1578b5c81e7) (w 0x2140eac0d30782 0x15c4483422985a6 0xaaa198c3a70a9e 0xc262b883310612)) (q (w 0x241c0bc811d0175 0x2bfc0f280890ece 0x2742198c8e51346 0x125401d40a98152) (w 0x27440fa81fb00ea 0xb40c68c768077 0x58e0b189ac80eb 0xc220c6c1cf0f2d)))) (q (q (q (w 0x1d4c16a8b6b0ea6 0x352407980a8839f 0x1b7c4348a9905ee 0xc9419086fb038a) (w 0x24a43a985708153 0x2fba079c16d120a 0x228408f8149016a 0x3cc4c089091262)) (q (w 0x2a42ff8495093a 0x21a44398a7d1056 0x17c419083250dbe 0x8a444f4309805a) (w 0x127424a8753125a 0x21cc41585ff133a 0x8a6184802d0dbe 0x10d43d9864902c5))) (q (q (w 0x210453e8059135e 0x125c5568309005a 0x23920b1cbc90bfe 0x58c2ad897f0502) (w 0x17ec114832b0612 0x352402141639bae 0x3cc03a89810076 0x58c20c86fb0152)) (q (w 0x20ac4348a7d0642 0xb419286df10e6 0x10e4ce803b8be2 0xb4021892d039d) (w 0x2272021c03b02c6 0x165c1408905031a 0x7ec1958b0711ca 0xec02181ed03ea)))))) (q (q (q (q (q (w 0xee016839302c6 0xec021c6530059 0x47c12881768077 0x24244c0808918c6) (w 0x215a03ac9bd15c6 0x318c0bc80e1029e 0x261c4828ab30112 0x1554054807502da)) (q (w 0x21cc53e882b0bf6 0xb42f8839310d2 0x1d619283210076 0x2a64c3816d1379) (w 0x19203ac0750dbd 0x19603a802d0076 0x215c0f2814f1209 0x38408f811d160e))) (q (q (w 0x14a4044876702f2 0x17c419083250152 0x1d9c08c833080eb 0xec03280751346) (w 0x266a01dc02d0726 0x3332032c16d1ac2 0x26044e88909023e 0x17c419080651262)) (q (w 0x16c42d785a5005a 0x2b9452140658076 0xa6c6e440758cce 0x1d45728cbd0ede) (w 0x19619280648153 0x108c20e802507cd 0x1cf4560857081e7 0xb44db8907133a)))) (q (q (q (w 0xcac01d85b10b5e 0x2c640a4416380ca 0x241c296892d12fe 0x1940b183930e72) (w 0xb401d85a50b62 0x19401d85af136e 0x242628a3a8077 0x108c01280730ef6)) (q (w 0x1641fd8709083a 0x1bec19082b48013 0xec20a87170076 0x1963a9825e804b) (w 0x22d464d8ab505ed 0xc8445e88b900ca 0xec01688c111b6 0xec20a8327004a))) (q (q (w 0x9401d88be804b 0x944bf832d0077 0x52649e899c80e7 0x1bec4ce8d3f01fd) (w 0xcbc0398025005a 0x192401640258076 0x26aa039c9ad0077 0xbdc45f40ff864a)) (q (w 0x636264877082c7 0x6ca0e7cb1f11b5 0x233401289c302da 0x22d20d9c02d004a) (w 0x1ec43208ac702c6 0x1b7c4348a7d1532 0x230445c85890df6 0x58e0d9802d07a2))))) (q (q (q (q (w 0x58c0d9c3271351 0x11a44944229804a 0x5260a4897e84a3 0x268c12fc5c31901) (w 0x25fc32084e7120e 0x9441938149136e 0x8a40168163065a 0x58a0a4c02d0cbe)) (q (w 0xc940a4c1491946 0x8a601289a902c7 0x8a215ac1271069 0x4f20b1c1630906) (w 0x1bc6b8413d821a 0xfec4258d688453 0x52419781628613 0x271c23183808293))) (q (q (w 0x5240128a2d005a 0x9419289ac804b 0x9601686490292 0x88a0a4c07910a9) (w 0x210418441638e96 0x15242cc422394fa 0x70c0dc84610c06 0x197c01641b981aa)) (q (w 0xc2622d80948387 0xcc66e2847715b1 0x1a219ec1fb0bfd 0x30c2034c38f045e) (w 0x2bec0ad838186b2 0xaa415043e799ae 0x1bc42be86a88543 0x115222dc57d0c0e)))) (q (q (q (w 0xc944d3446988ba 0x124632e896c8907 0xc944d244c5944a 0x14b619688c889af) (w 0x24e5df8093131d 0x1c522a7c32f1945 0x262a2afc68306da 0x25aa2bbc9890726)) (q (w 0xf74464457f804a 0xf6c69e43dd91ae 0x14542e884a28b1f 0x6a119cc550466) (w 0x4ac0b58417195e 0xf4418686490d92 0xa8412a84630a32 0xb43aa82bb16d6))) (q (q (w 0x16342578c1c82d7 0x27ba0b5c75502d6 0x2d940a688311a4e 0x376c28c816b02ea) (w 0x5ae016875508c6 0xa840b5897303fd 0xb428c87550576 0xa862e5845a82d7)) (q (w 0x24b4494832112ad 0x376c28c83ef16ba 0x2c3a1f7c4630eaa 0x5ac1f7844916ba) (w 0x146401687550542 0x5ae3aa851918ce 0x1d5428c82a10466 0x20d20b5c16b0cbe))))))))) (q (q (q (q (q (q (q (q (w 0xb2119c831064e 0x160c0c643ef8492 0x262c0238b06831b 0x1b7c55744499326) (w 0xdb61b68a6e88b7 0x15b440c8d570039 0x2692251c5550aca 0x270228ac9a70726)) (q (w 0x2b741dd4597800e 0x52604081488b37 0x16e61c98025141d 0x15de4c580250aed) (w 0x81c105825706f1 0xc74418425784c6 0xc7412b892886f3 0x3c00c881b0df6))) (q (q (w 0x230a12bcac1002a 0x95e12b895b0a3e 0x82c18183931051 0x95c4a18207002a) (w 0x215c18e881a84af 0x5400c88b904ae 0x544188957001e 0x20c212bc019001e)) (q (w 0x146430645c7864a 0x171e2e3881a8bb3 0x176e00c8015001e 0x117a017c453005d) (w 0x3202229c2070416 0x1b9c05443198632 0x95a2f4c62f0dca 0xfe420e42578bb6)))) (q (q (q (w 0xfc22f6cdc50bb7 0x114c49443f188ce 0x1bbc39c8c9088a7 0x186623e8b208c27) (w 0x27ba07bc0f70271 0x19744ab41398642 0x376a313c321005a 0x121420b462b8eb2)) (q (w 0x12b62c384ac8c63 0x18ce49d86610fe5 0x3c00c86271061 0xd1454b4627802a) (w 0x14643ae83bb0c12 0x29fc53489450b4a 0x9741318151074a 0x20b44188b690e2e))) (q (q (w 0x81c22f893f000e 0x3c45c82570416 0x1fca131c019002a 0x20b455a82630ce2) (w 0x81c22f893f000e 0x6400a800f0416 0x15421d2c9291172 0x19062b28b6d068a)) (q (w 0x342c25d8d630d5d 0x3bc08b801d1846 0x251428c817902ea 0x21ac56f8a810c82) (w 0x2ad413183a50dbe 0x1c416862f04ba 0x82c103845f127e 0x3c45c82571252))))) (q (q (q (q (w 0x1682131c019002a 0x1184318899f14f2 0x1d242e9860d0c12 0x95c22f80150a32) (w 0xe9610582071172 0x190626d834510d9 0x21ac0778adf0aa2 0x25142b286df1a22)) (q (w 0x117c49f8419074a 0x82c10389291172 0x21b426d43a592b6 0x154407786408833) (w 0x24a4103820b0606 0x159436f886b15be 0x24a422f893f12b6 0x22e410582070c4e))) (q (q (w 0x1d242e981208c83 0xe9449d8641128a 0x18bc4ad82631046 0x117c49f8007105a) (w 0x189c49488b904ae 0x64007820b040e 0x11c3f94121802a 0x2522131cddb1286)) (q (w 0x220440180e50c9e 0x256c2b9825d1a16 0x98a12ec93f01de 0x6412e88230e86) (w 0x15444a88015001e 0xc0c22f893f1b5e 0x95c128812112ae 0x189c494820b1172)))) (q (q (q (w 0x4844ab8633040e 0x3c00c862704a2 0x2baa090c257002a 0x174c2ec420b956a) (w 0xc9c4f7425d8e92 0xe96193883084c7 0xcbc19682511261 0x176618f88308aa3)) (q (w 0x27ba278c58b09e1 0x15ec30445518aa2 0x202a319c5cb0c4f 0x36a2320c57310da) (w 0x81c45c8257022e 0x14640a88b5284af 0x106e20d861c8c87 0x191e1dd8b430781))) (q (q (w 0x13c22ecc5d91069 0x1ad427c44f18a4a 0x193608e84ec89f3 0x2a92327c11f0601) (w 0x20441646618ae6 0x272c26c466980f2 0x27d2336cadf14ea 0x88a1f8c52b07e2)) (q (w 0x296a037c06f00da 0x15a430042238cba 0x88c4be452b8932 0x11be020846e8447) (w 0x5d22efc5df0105 0x4f61538179027a 0x4f408e803302f5 0x16b424b8ac8827b)))))) (q (q (q (q (q (w 0x266c110897c854f 0x19c66958b1e8cdf 0x19be46d832d0cdd 0x19c611186710446) (w 0x5d233dcba30445 0x144c27680411622 0x19bc50e8671098e 0x160c00844ed8446)) (q (w 0x134c2d145958b2a 0x1042638d77136e 0x168e588843289a7 0x10ca269c04109a6) (w 0x14da219c4d30a26 0x104441183cf021a 0x131c4ae86d90a0e 0x10ce21984e50082))) (q (q (w 0x10cc525861110e1 0x25f41ea8a41041e 0x168c50e822309da 0x742020c2230082) (w 0x1a1c4cd41d18b0e 0x26dc193832111b6 0x1061118a1d0082 0x34ca1eac4310445)) (q (w 0x251c0ae443382da 0x2e0c110817516ca 0x26dc190899b039e 0x28742198525027a) (w 0x19ec4e880410446 0x1064be83d511b6 0x13c209ec3ed0c99 0x175461241cf8232)))) (q (q (q (w 0xf5632e897a8447 0x5ec27580351341 0x73e2c581cf16ca 0x1c0a1f6cd890f71) (w 0x130c37385430346 0x15b462487f10bf6 0x13ec0a3897e8867 0x24ac4c0414787fa)) (q (w 0x2521fec345069e 0xff40d6870704f2 0x266c3cc877f030e 0x16bc2fa8435120a) (w 0x1d940a385a70b62 0x21d43cf8b89113a 0x15b468c886914fa 0x21cc41584970866))) (q (q (w 0x1b7c5a5886b1502 0x264c27985771332 0x61c0d740959306 0x10d401480270f32) (w 0x51e1ef8bff0c42 0x17a43a387911321 0x7d42d285ad1302 0x15b44c186010bee)) (q (w 0x51c04a41878dc6 0x6b204ac9931306 0x30e206dc1b101b6 0x146c06f81af03ca) (w 0x36c2fa81f1126e 0xe00180050612 0x1dfc00185790129 0x61c24b8433086a))))) (q (q (q (q (w 0x1acc37386770cf2 0x20ac68c87030e0e 0x2a0453e88410fd6 0x21cc5a5879f14ea) (w 0x1b7c43a886b10d2 0x260c5b68b891336 0xe2b6898f1326 0x4204ac5af1b01)) (q (w 0x334a06dc40d0816 0x37e2a2848708c2 0x257a0a3c57b19a5 0x20401641878cba) (w 0x257a0d7c17b035b 0x53442b43fd80f2 0x20ac41f440d82a6 0x121e2558cd28867))) (q (q (w 0x134e25384af19a5 0x319c36881a50c11 0x183c2e584d2834b 0x7440a344e58c12) (w 0x51e28684e518ce 0x210441d841b1555 0x106e308887b1102 0x24120c2c18512bd)) (q (w 0x2c1c08e81e502ce 0x16bc61a44e59312 0x13b40b2831289db 0x17da0b2c565097a) (w 0x13c62b284ed9506 0x552258c4b119a5 0x5c20aac2c316ba 0x32c20b45078892)))) (q (q (q (w 0x23144c040cb933e 0x262c00389888a37 0x257a29bc5190a4a 0x12ac44e4543810a) (w 0x131c28985008b17 0x15dc0b5851a8b47 0x162e0fd858a8bab 0x1d4c494857112bd)) (q (w 0x125462d858b1302 0x190c22a45718aaa 0x15dc2428571131a 0x1c461d88748ae3) (w 0x22f409686df03c2 0x26244718bb9113a 0x164425485d50a06 0x37c4c386030b12))) (q (q (w 0x12962bb8485094a 0x155424a85b70859 0x316a216c4a5131a 0x2e1c39e898103da) (w 0x1254216899b0dae 0x1224252898d0aaa 0x2412216c0df0aee 0x306a216c42d0ae2)) (q (w 0x29bc5ae87530d06 0x5440eb81d9016a 0x7d4482889d1302 0x24a462d81e503e6) (w 0x15dc06f8555092a 0x334c2c288e30a92 0x96c4c6851708c2 0x257a12dc455085a))))))) (q (q (q (q (q (q (w 0x15ec269442d8ca6 0x12960f58c5a88ab 0x12d4259889d131a 0x140c0a88905092a) (w 0x155406f851d0852 0x22740fb898c8853 0x10a445e84b50966 0x75a0fbc555092a)) (q (w 0x18631880610162 0x1dbc07783d709c1 0x31c2d98add0372 0x764281899b055e) (w 0x1843d283b103ae 0x260c48281fd02a2 0x37c2aa89291326 0x150c06189870076))) (q (q (w 0x14f40fb88bd04b6 0x26240cf83a70a92 0x1d1c66c40b18b06 0x24a405885b71336) (w 0xb6423084ab19a6 0x54403085028163 0x16740f28513120a 0xec12d80df11c6)) (q (w 0x146a030c5f103ee 0x334c2a480610162 0x21ac56f84610956 0x1b7c439882b0bee) (w 0x22f42aa849518b6 0x144c28140619a72 0x1214482859902a2 0x227425c81eb0882)))) (q (q (q (w 0x316c69c88bd00c2 0x37c2aa84950be2 0x1860fb825b08c2 0x54431886c900a1) (w 0x1b2449a40518c86 0x24bc216898e8163 0xe4438e835516c6 0x267c4cd86e516da)) (q (w 0x14448280b10c62 0x2a640fb898312fe 0x134c2a4853d10d2 0x238c68c81471312) (w 0x181406f8603034a 0x21ac5408061131a 0x266401d89910dbe 0x282028c55504b6))) (q (q (w 0x13041ff80b187f2 0x1c426d84e10846 0x262402888bd1772 0x51c0d2889d0a7a) (w 0x181430184b709a6 0x2b7c3f58061131a 0x264c36f886b10e6 0x264406f8555092a)) (q (w 0x1460fb89870076 0x121a030ca8b14f5 0x241444e88e3031a 0x316c29981fb03ea) (w 0x26242308555092a 0x1c6028898b000e 0x1d1c39886a5077d 0x1c44828981073a))))) (q (q (q (q (w 0x125422a898d0a66 0x1c4c480df0aaa 0x2632038c0511316 0x21cc4158d8308aa) (w 0x2624038899b0dbe 0x1254028898b000e 0x182028c1850aaa 0x265a030c489090a)) (q (w 0x1062038c187118a 0x197c4af40c396be 0x37e3a98154818f 0x34616080b501a1) (w 0x14220a3c15102f1 0x69645e8155830e 0x34b20dcc0b719a5 0x2f3438f41d98dae))) (q (q (w 0x7de16c83bc83d7 0x76634a85e303b1 0x1eea0fec3d717a9 0x22943768981070e) (w 0x11fc47187210e36 0x17dc20e85550ace 0x19f42d98497109e 0x261c4c989831a52)) (q (w 0x96e33a86fb0386 0x1074014804907c9 0x252c26084e1084a 0x9d412d82610ac6) (w 0x29d44c18aa30c3a 0x20ac3f588691532 0x21ac56f8ce910e6 0x265c0e189870dbe)))) (q (q (q (w 0x38c38f4049830e 0x14204841d0be6 0x1e0c3ee8851020e 0x163b187f10ede) (w 0x125c38d847f0839 0x102421040e38b66 0x143ee80010042 0x36342b380e30fe2)) (q (w 0x1ae430881fd176e 0x2efc67480490d66 0x15dc27989931306 0x21a454c886b15be) (w 0x263c36f88730fd6 0x61c4cb81c3130e 0x38c6df89548003 0x187431180fd0d66))) (q (q (w 0x264c4c1825b0126 0x1fac4348a9914ea 0x2b7c67488731056 0x22f44c786df10d6) (w 0x2efc0c38997130e 0x1c6a002c5630386 0x1b434784250be6 0x38c3b780f110a2)) (q (w 0x163c30e80fd0d66 0x29d44c989830126 0x21cc3f588691532 0x1b7c4358adf19d2) (w 0x61c4cb8987131e 0x158c0e18bbf0df6 0x16cc24b85f68043 0x1bfc0828aea8093)))))) (q (q (q (q (q (w 0x21a41998a811532 0x1b7c6468b6d10d6 0x14dc626406d8dca 0x3032049c185131a) (w 0x22071c92905aa 0x29f442087eb092a 0x21a443982d301a6 0x26645c486df113a)) (q (w 0x144c559898b0aee 0x4c0cf812b09aa 0x264402d815f0016 0x24c0c2897f0472) (w 0x313402f807902e2 0x3c628e844880b7 0x18ec26084bf0161 0x2b7c58584db09c2))) (q (q (w 0x1b7c434884110d6 0x15943a989988163 0x2c1c07889870162 0x264c626817101de) (w 0x17c1168079008a 0x24c0c282391322 0x38c471405f80b6 0x16e11a805f00b6)) (q (w 0xdf44828d551331 0xaec1df8a7316d6 0x24a467880e31336 0xaec186405f830a) (w 0x16c03c800b04aa 0x2c1c24089048127 0xdf46468aa30b6e 0xedc4cc899b041e)))) (q (q (q (w 0xb543a987470492 0x184436f886b14ea 0x1e44c38653131e 0x264402f818500b6) (w 0x238c494809315ba 0x112202fc6490cbe 0x14dc0bc817b081a 0x2c0c2805f131a)) (q (w 0x2e244cc405f80f2 0x1ab406a40938aee 0x8ac1a282830782 0x15dc4cc898b0006) (w 0xb4c1248653030a 0x1e40058093113a 0xe0c2805f00b6 0x59c27285531209))) (q (q (w 0x261c559876702f2 0x1b7c439882b0006 0x11c4cc89890ada 0x2c4c9898b0aee) (w 0xe0c2805f00f2 0x5c40bc85130255 0x4e005801302a6 0x16e30680510c11)) (q (w 0x1d2402d81d11111 0x24144bf85471336 0x262429b817902ce 0xc0238999131a) (w 0x264c009898b0aee 0x67c03c800b030a 0x1b5c60a400380be 0x17e6ce87f08027))))) (q (q (q (q (w 0x24e2d7868b14c2 0x2c642b810d02e9 0x2c4071c11d1991 0x1032058c513098e) (w 0x2c61fe80b1035a 0x5ea078c0850059 0x144c058840d023a 0x41616c80d481fb)) (q (w 0x215a083c0c7130d 0x257c4c0811d0006 0x144c46283c702ee 0x2c60c280fd0162) (w 0x69207ec19119c1 0x7c4036412b8162 0x6162db89e482cf 0x20ac2fd81f902cd))) (q (q (w 0x59e2b686df10e6 0xb045e98add037d 0x67e3a384588323 0x2e1a0dfc7391b69) (w 0x1bbc39789650562 0x7f624b85b483f3 0x13aa0fcc73903f1 0x11d4198422b8a22)) (q (w 0x2a631780a884b7 0x24a130c1f513c5 0x13ec1ef84c31a96 0x21141ec862114c2) (w 0x222c4468a7516fe 0x35ec1fd86110b5e 0x24c1ef80228507 0x13ec1ec804b0986)))) (q (q (q (w 0xa0c65e8a6115ca 0x222c53a85af07f6 0x223442287e716fe 0x2f7c22d40238c22) (w 0x12e5bf8b4b0c6a 0x36419a83170a09 0x1fdc38182f30052 0x29ac2b2840309b6)) (q (w 0x16422d8637097a 0x2a0456f85af0dca 0x21145bf8b4b1116 0x1412049c88d0096) (w 0x36419a831705da 0x136c3fb870307c6 0x29ac2b284030c42 0x116c31b8093097a))) (q (q (w 0x16bc37280590096 0x222c5408a7515be 0x22344228b7f1696 0x6a41e9404b8c22) (w 0x1c0c06c82ed07c6 0x100c26d87f709b2 0x12f46c88a6b0aca 0x2a0456f845b0c76)) (q (w 0x21145bf8b4b1116 0x1844447882b111a 0x12e2d786e50096 0x18bc02580750045) (w 0x8e446884500b2 0x13ec27a86b91145 0x2dc2025c84114fa 0x13345d2407589a2)))))))) (q (q (q (q (q (q (w 0x3662d8865a8127 0x6a650c83931449 0xa0e25f855d0d9d 0xac6086811d087d) (w 0x35a15ac1130569 0x10ec2f540d78666 0x53c2ab42ed886e 0x25343248924861b)) (q (w 0x24b419383178242 0xf0c555433194ae 0x133c42b43359976 0x1dcc2288b4e870f) (w 0x1fac4358a81005e 0x2baa017c6df10e6 0x21fa1deca67053a 0xc221e1c57b0b0e))) (q (q (w 0xba407e427984f2 0xad608f82b481fb 0x73212cc25906bd 0x1ce46b241cd86ca) (w 0x1862f1806085d3 0xe6a17cc73d05f1 0x82429743098ea6 0x35e33280d686bf)) (q (w 0xa921cdc6670a45 0x1d741f342a58d16 0xf7e08f83f087a7 0x19b2153c3f7054d) (w 0x1d4c09b43e387b6 0xf963ae8a16826f 0x8061f285450401 0x187a1f3c4991b49)))) (q (q (q (w 0x165c4df43f184d6 0x268a1fec9cd07f3 0x46c0ff4403864e 0xa7423c839a8813) (w 0x323457585f716c6 0x27e44a983de853b 0x2ca450180470cae 0x1b8436086bf0dba)) (q (w 0x1d5c4b489870a62 0x1b5c2e989f28737 0x5e402b822287bf 0x544321851910ba) (w 0x99623e82648447 0x106623c847715d5 0x10aa20ec57f12f5 0x1c51344218bc2))) (q (q (w 0x149428c84299436 0x10b62e786268857 0x10ee30484610c19 0x30ba224ca3f0849) (w 0x10a222acadf14ea 0x22409f88f7169a 0x2c8c4e744298856 0xf540038a5888b3)) (q (w 0x11d619389b488b7 0x45c3b0447794b2 0x10ac0ba447981de 0x54c0a6881c8857) (w 0x13242bd865488fb 0x25ec214817a8903 0x28d41ea852514b2 0x5b46f54429823e))))) (q (q (q (q (w 0x26d421485f112f6 0x121632e8a588853 0x5ea214c97b0852 0x116c5138b4d027e) (w 0x2f12243c4291436 0x297422c83a71a92 0x6d4224448992b6 0x19c042813f1786)) (q (w 0x10a450d865f1412 0x34ec0f28bd6836b 0x54448f8d7d08b2 0x1fac41581b502e2) (w 0x122438b86df10e6 0x10a450d845b144e 0xc1c2438519146a 0x10a450d845b144e))) (q (q (w 0x5c448181b48893 0x286c22d8a2708fa 0x6d6224821f0852 0x11f40da842b1469) (w 0x116c5138449043e 0x6d624284291436 0x29644ad893908b1 0x46c23e81790a3e)) (q (w 0x289c0da810b027e 0x10ae2148a1b08b6 0x28625f84c10141 0x20ac23c84e10092) (w 0x1b7c435887315be 0x29642b3842b14ba 0x5e428c851f146a 0x11f409f881d008a)))) (q (q (q (w 0x45c08d810b11fa 0x197c50481b501de 0x286c22d8a2714a2 0x28426d413f8852) (w 0x147413940a189c2 0x4fc4bd41b582a6 0x15742b784a0827f 0x10a608c817a84e7)) (q (w 0x29d433c82711acd 0x68c03642719502 0x156424f85fb16da 0x16bc439882b1696) (w 0x68e2d783bc80db 0x1d140e8843d00b5 0x10f61fb8d4c8857 0x2d8a0b9c2d102e5))) (q (q (w 0x11042cc42d18cee 0x35c3814449886e 0x89206bc6e50ee6 0x125c2ff42258ada) (w 0x11e6072849288b3 0xb2242c2d70059 0x114437f44878f2e 0x13ea228c5690bee)) (q (w 0x185c2494489826a 0xc9c4c689990002 0x257c0c3899712fe 0x10943298bbe8927) (w 0x1e5c033889d093a 0x54423c80ef02e2 0x1fac2498a7f120a 0x21a44398adf1532)))))) (q (q (q (w 0x26344af86df10d6 0x4ac4c480c7130e 0x61c4cb897f08d2 0x11e625584b0884b) (w 0x238c4cc88a50a35 0x15544c485650ace 0x265c095898d084a 0x92c0024493830e)) (q (w 0x19fc000815f0042 0x124c2b289990cea 0x4ac4c684251312 0x1618c8b268003) (w 0x19c6c1856d0a0d 0x257c0d287eb087a 0x2df41fb84fb025a 0x1144192806d000a))) (q (q (w 0x21cc415886b1502 0xe3c54c8b730dca 0x261c4c98983191a 0x1b7c4348a7d018e) (w 0x16bc2bb899912fe 0x265c4c680011316 0x145be8497030e 0x2a64415845116e6)) (q (w 0x21cc036838f1502 0x1b7c646886b10d2 0x16bc4c389831326 0x26644bf83250dca) (w 0x262c0c389970aee 0x64c680c70002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123157382946868),(1,7121253953303814922292),(2,1022575046256220114982007201847),(3,8120885333),(4,59489890207579233004888689874076631056),(8,119860593524869),(9,9408839394919600980130),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(17,7768700182563646550120300613918744),(18,139102516093015),(21,37783433354946641343717405),(22,168),(23,4686036011201268883526),(29,231),(31,972885831676248197),(32,139649050722388),(33,229),(35,761166616981053492),(36,12987079838376689000521),(37,124832438024648248009474102),(38,1139510222534189209),(39,130868802688602808906743815),(40,121510062096436),(42,9408979023550479835298),(44,67),(45,9445746397715736461364),(46,1035941177416278159),(47,2150158273491347520844867620093956),(48,9445881502405955821775),(50,9334921795542260662431),(52,38387896273771052065546287),(54,62642445476905408011270803097838420020),(55,8376890211578125316253144548843529),(56,12080128052),(57,835638),(58,9076816019291618295955),(65,9076798003793396162710),(67,7674638263315883761800),(72,126035128835749417312296977),(73,9335160511064878801074),(74,38388006895682650913603616),(80,841831266642862133021270769670),(82,9150287705672744869909),(84,59485508650031222213458178638443257922),(86,707149264204210309),(87,556749474090244277097970156648469169831942),(88,968391029953863732),(93,716156463525953590),(94,9408852893623049855138),(95,67102983763327300746215558),(97,4612231004565539356692),(98,15237506057473788264470),(99,13490356276),(100,14020097521897586565149),(101,5172623584951930333818784113606856),(102,6494042131301458346120),(104,515044718680813029445344657553),(107,7707630123939939599821518391328796),(108,4612231007314452406301),(109,8043748802220925706402),(110,31133566511758590756855830),(111,1139536612759576738),(112,118757524660360),(113,7969952822022145908869),(114,12544240884268099248148),(115,9408979014204631015586),(116,9076770979996407218326),(117,29319919527921814218211350),(120,10268844169),(121,812186592452325406393152118854),(123,14647097636781151133702),(124,4612122917624860639254),(126,968376734893375635),(127,125352446558273),(130,936854835097075848),(131,12080185396),(135,1153045214564909257),(136,8117526762517597233299),(144,10939588632),(145,8117526762517462917253),(148,954848893111279751),(151,16643711061),(152,1153027619291521167),(155,9335043399330678718621),(156,9150242659781671575605),(158,7969952822025367265413),(159,138550613057660),(161,6678505071188846551193),(163,972895727683575944),(164,8264902537481343279200),(170,12080021529),(172,12986944727637813633041),(173,9445602257235940229279),(176,1603411766250586148),(177,141304223694912),(178,314474552489441283485173227542),(179,2576175541247500678897029045526553),(181,1139534415212847257),(182,8265100717857529208985),(185,102266460979345),(194,12987079838376688607257),(195,16711581748),(197,58337349278957948676317332),(198,1148538315798208669),(199,9224371956933029240979),(200,544751954487240799467821211788),(202,864790092622258228),(203,9445804952206936891567),(205,1013416031178530973),(206,8302007728900203028615),(207,1148544913472233662),(209,14093884498192760496175),(210,12080840756),(211,9408965512752537133215),(212,136353804877944),(214,10268778629),(215,118757524668549),(217,123153423269913),(218,118210990121095),(220,65893984251314717351600180),(222,66497967581804913314947220),(223,140204712829133),(225,201),(228,77075699505508196780597405),(229,12885737536),(230,869294245831614633),(231,68010047306118525212631188),(232,1153045214162231501),(233,968373436022988947),(234,633901772346920152202803814536),(236,140204712845519),(237,105563317805080),(243,990910679573217413),(245,945893789097935671033107873854),(251,1153027620231151761),(252,9408979023552426246306),(254,12986944720490987782175),(255,972870438513442949),(256,9445746396065462493337),(257,1013420428419604628),(258,614085967227608355171441229972),(261,572025880273862750),(262,15436906723),(264,38386973832971928358608918),(266,314474552489265612859512143894),(268,1315079681447600132),(273,68010010381126071458455705),(274,12987070831176628543513),(276,12101519016052702519301),(277,66498779337617298539855896),(281,684627416702812281),(283,9408956492908697215096),(285,9150346253019401756792),(286,126455515504774),(287,8296352310013454361379438493581316),(288,6494042136800291659911),(294,77380661308244735987212496),(295,141302344679488),(296,139101174259764),(297,1751958533056086060),(299,99516742344728),(300,7121222419309793493125),(301,13209409044479287631951),(302,9408852905719489896601),(303,38387859348748909282582550),(304,4612235510914549817373),(305,9150242659781671575577),(306,1720444885033148487),(307,102266259734690),(310,14020088501504192159789),(312,15385156583352697634861),(313,2535563672762438451610998977085456),(316,1207024624592855044),(317,887312492832915590),(319,9150485859658302169097),(320,139102516584605),(321,15385147559110341468186),(322,972895727683575956),(325,9150301217023463555192),(328,1612345298225864751),(329,86441664311034065799340054),(330,9445795929614452129967),(331,1648378493358686257),(332,1612345298024652847),(334,34897276695314462599468515240050518056613907480620),(335,65289410715098251602894912),(336,9445872500154771898583),(338,4685936919365754150934),(339,3579060206902842753046),(341,711654512695975969),(344,7859245309593845407878),(345,9408839381174900383916),(346,959366236432547864),(347,9335169517714511872120),(350,83571004325941),(354,210023767433310),(360,21104030009141631691574042389962506284),(366,831925025839625061987854589985),(368,16643981384),(369,8191345248066774179987),(372,140204712624301),(374,1144037465621446861),(376,314474552489432276284576596023),(379,14094852773211485429791),(380,1148557008704118946),(381,1157548262489571424),(382,136349643374645),(388,1139531664957227170),(390,716156463324733575),(391,139650795937950),(393,29319919527919614859411478),(394,106114683756605),(395,1335320),(397,711652309847171095),(404,9150287688079015387221),(408,1148524020670759033),(410,110629920931005530200719430),(411,1116979577060253719),(412,126035017979635242799349786),(414,12986944728737795022865),(415,9150296695277598728215),(416,38387453493361538668937248),(417,109959283540021),(419,126451958202421),(422,14020088513049668362285),(424,14020088513049064284205),(427,8744747601617900642452),(429,12544222866020157857817),(430,77380587498748243787415740),(431,1153060605781213351),(433,2251609936497299083896645445173292),(438,9334921801041160978591),(440,15385147558010427047996),(441,140200685994143),(443,38387896215219308503482400),(444,657599221734055989),(448,869298644079485090),(451,7933050310181522538548),(454,1157493282075836469),(457,712789),(458,102762421323924269040902169),(459,125352446558233),(461,9187491968584946090036),(463,12618036868862106591305),(465,936844940431990920),(466,657599221734514713),(468,12618036868861838041110),(469,1148522919883980959),(471,972870439318790292),(472,1148538315932745878),(473,4686035998005518393373),(474,4665484109443757495728421985124487),(478,1720444885033271343),(481,9150598491986426708088),(482,139104932864215),(483,968391028141875336),(484,32039670540121858879045636),(485,9408979006507244077215),(486,887298196832829572),(487,7859209291242790887558),(488,139103322153113),(489,1013416031178473631),(490,16913473660),(492,13134644785966536564809),(494,9335065894784128942104),(495,9408852906269715611783),(497,15385039471619370197028),(498,1013431975439507609),(499,12986944723789791436832),(500,7969952819276588228755),(501,12885893173),(502,2576128492272046993798201285656620),(503,96768164659336),(504,13134568224772871036973),(505,1026937276696404133),(508,963886881375723584),(510,1117010369560707136),(513,109959283539993),(514,1153045214430691535),(515,9445881522749269713084),(516,972877036656992389),(518,7932910683750807928884),(519,564565947324798962360032346260),(521,4686036011202409586719),(522,10201538625),(523,1035941177416278150),(524,1720444885033164879),(525,115154243088435036375621705),(526,756672915240050772),(527,77380661164107554523349022),(528,9408825870374541697174),(531,544758000333999643855835906182),(532,972894628037730440),(533,9408852906269581148212),(534,9445746396066469290143),(535,702608274738290709),(536,139646433435673),(537,2924897),(538,15053020595190753755202),(540,923326993851793540),(541,1153045214564909261),(543,932334193106534532),(545,14093884496544365289527),(546,986377388634980484),(547,136347495440409),(548,1135030266232471759),(550,64381867651527906635710611),(551,123158188204128),(552,114860939934234693262360653),(553,117108928356404),(554,15385039467770273890324),(556,12986944728737727979552),(557,138546787311701),(558,10201538613),(559,959366238378950809),(561,1139534413736353961),(563,972894631594926228),(564,12080840825),(565,1026930679424852100),(567,990910679572848773),(568,9335169515514951745656),(570,138546787590169),(571,138555109113881),(572,981899629812654132),(573,954868682239672373),(574,9298127371192272715900),(576,1013430326977274009),(577,117655865049153),(578,1450129),(579,84122707067025),(580,12617996332615759814681),(582,4990042280206309504225034221305990),(584,16711860310),(589,139642339319839),(593,4361203391989789400602839052197981),(594,4464548965584470269969),(598,9445746394417000456393),(610,14362280022),(617,1013429776953016372),(619,116556353404993),(622,8376949633909195151592244694401028),(623,7707625167042179892444456842395668),(627,86867257270295),(628,12618523262569866256457),(630,37783433305411993916276796),(632,37783433305411993446514748),(635,1540300897656692758),(636,1540298698364862486),(641,999917878962077846),(648,977398225181523992),(650,14363033654),(653,105565196853300),(659,116556353404981),(661,12987070831176427577376),(662,954846692007116853),(667,8302012213254752772148),(671,1144019866925080629),(672,1139516821281841314),(675,4686036011201939824671),(677,923334691171475592),(678,12986944719391476154397),(679,12885893145),(680,76473708409852867841654809),(687,1153060607593291949),(699,1139528365549494324),(700,12986944727638752878621),(711,13134568225872584286281),(714,995412629462950021),(717,9445602264932655841437),(719,869287647956467848),(721,9076798001594171441305),(732,1139533859148005463),(739,864771401797632121),(740,2555846082063747991168796903096350),(746,9335065910179506626612),(748,684627416702812213),(749,12101528027100852330564),(751,9076784491345179041942),(758,108210962383546307593183300),(766,1603411766250586180),(777,140204712960188),(778,1135037413527748780),(780,2150170653798176453410861072367660),(786,309514329740872988338164072470),(788,972885831676231813),(789,136903627645081),(790,12987070831177568067609),(792,1035942826683719814),(793,9445746396066469306581),(798,33249260510085932839911446),(799,6494037633200664150150),(800,4612231000715570683924),(802,990910129817165977),(803,1153027620096917669),(807,959370086871089305),(810,8302025742199402438809),(812,1603411766250340388),(816,54708505568571483497242653),(817,4624944053267299324217251208593432),(820,7895967656007152246870),(825,7121127828872801714200),(835,968391031027835033),(840,1648386740299874350),(848,29319845718422571293335581),(849,8117540287063193264261),(853,4612231007314922176541),(861,4990042282019735149658621567631494),(871,126035128804232467466305562),(898,37480722203628425615786021),(908,4686035996358868451388),(948,1823994134176776196),(949,1842008532686258180),(951,14499618272979467206722),(952,9408830389920510238877),(953,1711437685778645084),(954,3547445),(958,1031427680908943508),(960,38388006895683748747452445),(969,83571004317720),(970,3547417),(971,761192459732680849),(975,3547421),(976,1612349146651205670),(977,3547423),(980,3219749),(982,3350821),(986,14942340130748496445506),(992,972877035583185029),(994,1026930671908069381),(996,123153423269953),(997,1148536116774953113),(1003,3547457),(1004,3252549),(1007,1153045214564909201),(1012,3481929),(1013,3514697),(1014,633901773084911525537613578372),(1016,14610298737421724516418),(1018,1878068121400131634),(1020,3318097),(1022,1026900988382969956),(1024,29319587432472643843104788),(1025,3449173),(1027,3514709),(1033,3514711),(1035,900800198816596040),(1036,954843394345042004),(1037,864771401797632064),(1038,1134987379439861884),(1040,12618036865013211799574),(1041,1143994578694602878),(1044,815235655193903188),(1045,3514721),(1048,80273342496822),(1049,1035908187637710950),(1050,684627416702812184),(1052,15385071001765033975876),(1053,3449189),(1054,3481957),(1056,3383655),(1059,3481959),(1061,12618036865012607426579),(1066,1008886589873487968),(1070,118757524684933),(1071,1860053722890649650),(1072,657604719426961424),(1074,69823657410009289765077124),(1075,1031430430090764457),(1078,563016480049487932),(1079,869296994543542434),(1084,2576128490155799620174094440783916),(1087,1117012568181407864),(1091,15237582613719651172374),(1100,1031423831812767891),(1101,59847953106111429574983815),(1106,1139540462862344349),(1115,5111721883152247919017174500581509),(1117,15385039471619370270793),(1140,15385147560759206117436),(1141,633902378470275642222282490014),(1147,7969952816526467080339),(1148,1720444882952626235),(1157,981897982155882520),(1158,711649014467035166),(1161,1144031963700273247),(1171,1148541614803321039),(1175,1878069770868924493),(1180,140200686035106),(1182,1148557006153883817),(1184,3579051200253008257049),(1187,8412688192242479177875),(1191,14021128846212858519629),(1203,9445746397716005191887),(1231,1148538315999994054),(1245,623989487689483388551901184148),(1257,14020097521897922011165),(1258,7647013178574725871260090027810886),(1259,12986944728737324982289),(1260,860283745827127432),(1262,1148554808607121561),(1263,31133566520765789206003734),(1264,1026924081684324520),(1271,1116972980930379896),(1272,12987079838376688615455),(1273,9076798002144061571207),(1275,13208364209366475923529),(1319,208924121587804),(1321,9408708777335999340706),(1323,1148524020670759074),(1327,8191327264457945768071),(1329,99517413433477),(1331,1720444885033271358),(1334,269902968788186869195566759980),(1335,869299742987010207),(1337,9445602257235269116061),(1338,3416421),(1339,108313439240333),(1340,869294245831483545),(1342,3383639),(1343,14093884498192760234015),(1344,3416445),(1346,1589839396126687324),(1347,37783433323428041827393568),(1350,29319845686892426971840520),(1351,8302039248048467902494),(1352,77380587570808037050065044),(1354,309517654471344368206515503124),(1356,3383679),(1358,74357461301979076927676551),(1359,7822108621017824526366),(1360,968391031363379333),(1362,54708505568571483967103049),(1364,869298644079460514),(1365,1612349146651205702),(1370,3137657),(1374,4464548966684317450269),(1375,881516073602648977986883854404),(1378,1148557007965921461),(1380,29319919505397767626555414),(1381,3137889),(1382,115465033918161135642271766),(1383,115457101809195093984813111),(1384,116010624778388),(1385,9408852909568586088641),(1386,977365238222061640),(1387,977365238222078024),(1389,2941271),(1390,869298643609600157),(1391,3416405),(1394,13208364209366677250121),(1395,29319845709414273399390228),(1396,29319919527919614859722784),(1397,1720444885033402462),(1398,1139528917520195737),(1399,846776246755074181),(1400,126037453485803870320500804),(1403,1720444885033402430),(1405,1153027620096721055),(1406,8191327264457543114887),(1409,14093884498192558989367),(1411,689132662241525788),(1412,135802303979668),(1413,544989986912116756),(1414,7822288786995836600404),(1415,140750441906345),(1416,9371914347487110922366),(1418,2150128559605231334346751075393563),(1419,7379386762146062336052),(1420,689132662241542196),(1421,9150274193224595308596),(1422,1153060608197492924),(1424,262470492037476332793191841836),(1429,103366240968851),(1430,117110606307475),(1432,7933005284632488460420),(1434,9445872513898734166197),(1435,1153061705292841119),(1438,9445872513898734067869),(1440,7121289985950399873183),(1441,105015844151461),(1442,1153060607593390268),(1446,972895729159970963),(1450,1720444883154198590),(1451,77380587521269540660576461),(1452,851250156950986844),(1454,1139516821281816738),(1455,2793593),(1456,140750441922729),(1457,314470321470415540720478142508),(1458,118757524668551),(1459,968358042658701342),(1461,1153060605781213341),(1462,572025880273715260),(1463,1013427024415588488),(1465,14093884498193632993367),(1467,9482747966750613733440),(1468,972863841443577989),(1469,249),(1470,274854729019115366590001463342),(1471,3449175),(1474,9150292209824074612856),(1476,4612231007313512865809),(1477,8053596213),(1478,1139514621721690274),(1479,532533),(1480,37783433305410893599178784),(1483,136347495440437),(1485,9924825742699498405954),(1487,1724931989905834064),(1488,38388006895682650443800607),(1491,12544222866021097578525),(1492,1711437685778513980),(1493,8412616123095850721344),(1495,37783433305411993916112928),(1496,1544788004811014176),(1498,9445602264933125603473),(1499,12544240884268099321929),(1504,1026930671908069430),(1506,9445881489759290073250),(1511,9445881489759759777937),(1515,12986944728738130296861),(1520,702614874425565238),(1524,63475173286816934754680979),(1525,77380587633839737786450082),(1526,972864940955205767),(1527,936841641494454414),(1528,8117553784115361456276),(1530,972864940955279495),(1531,841868142865338991989878308928),(1533,12986944728738600427593),(1538,972895731307806868),(1542,9445602257236074447005),(1544,103367843513964111937658905),(1545,564566552341255224669725327508),(1546,9408947485158948569250),(1548,138546787590197),(1551,1139548160517742812),(1557,136904298913985),(1558,3121509),(1560,106115355779234),(1576,14093884498192089145375),(1577,140750441922735),(1581,544988887400448032),(1582,4464548965584000516113),(1586,1153045214564909263),(1587,1153045214162247887),(1588,972888030967963781),(1591,309521886043794948980335935524),(1594,972894630118334617),(1600,4464575988282216226838),(1601,4686036011201805647901),(1606,572025880273731646),(1609,7674638255618496987271),(1610,4686035992510107934751),(1614,54708505568571484302647369),(1615,1535796200598241372),(1617,105561236963353),(1619,77380661420849018577494191),(1621,38388006873161902185701407),(1622,38388006873161902521286687),(1624,14020088513048594579485),(1625,3407993),(1628,314474552120375782775898505247),(1633,105561236963381),(1634,12544348966810663952413),(1635,106115489988671),(1637,7969952822022145998981),(1638,77078356052832540872138900),(1639,14093884498192089227295),(1640,1134992872366907446),(1641,981897982156111924),(1643,140750441849005),(1644,9445881489758954471581),(1645,7896021713497137275014),(1646,1139540462862303411),(1647,12986944727639021322271),(1648,7932901679850289528979),(1649,968373436358566035),(1650,38388006895683750760792096),(1652,1531277205727518788),(1653,12987079838376621506589),(1654,12987079838376621940768),(1655,1013427024415490181),(1657,12986944727088862855199),(1658,77078171589914098054824056),(1659,1148524019194282141),(1662,9408812373322977894601),(1663,8117540287063797440645),(1664,981897982156210240),(1665,7674638254518985359493),(1670,115758115495227372037423126),(1673,8117535783463566090397),(1674,7969961827575153287318),(1675,1711436584052031547),(1676,1711436584052023325),(1677,85770027573276),(1678,9150553421901131186296),(1679,1720444884831576111),(1681,1148557009039663292),(1682,1153035865628205165),(1685,139646433435701),(1687,1148557008100319422),(1691,105563317805120),(1694,1603340847884836932),(1695,141295566192694),(1696,1315079681447600149),(1700,141295700901952),(1703,968361341327933576),(1706,4686036011202610970655),(1707,8117535783463230546077),(1709,124826276812127629019258942),(1710,106114750791696),(1713,135802303979684),(1719,314474552120465838824252162068),(1722,21104030009139818081447655068085469228),(1723,68916741670855888258367620),(1727,1148557006153785506),(1729,12987079838376689066064),(1732,122408425186410819356295234),(1733,119688342092277903713206338),(1735,107605171299158485925003268),(1737,14093884496543895789647),(1739,12618144960200965808201),(1741,138000857333908),(1745,1134960438653132854),(1748,869294244891959444),(1749,77379074744117759553290256),(1750,9408911458013143376062),(1753,38387896273767753061204000),(1757,14905541226988472623148),(1761,1067478469435760772),(1763,4219216619733235869011128433573952),(1765,1603338098971279396),(1766,936845489248256133),(1768,633902378470167539337812926622),(1770,3448953),(1772,544988887534764064),(1773,140754200223897),(1775,1134990677303566391),(1778,1697910392141611040),(1779,12886147193),(1795,9335065929974743072916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720930 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x354069809d0371 0x146a010c2d7010a 0x266c4af892919ee 0x8204ec8e30002) (w 0x19244c8402188f2 0x107c0a285b11902 0x266c4af897f0e8e 0x26340c389970002)) (q (w 0x4ae0c389970a36 0x41a0dcc747083d 0x33dc47141078256 0x26642b285fb03ca) (w 0x266c4af89291afe 0x21cc41589890002 0x262c058898d0dbe 0x26040c38997020e))) (q (q (w 0x1c44c081b900e2 0x11a4000899b12be 0x334a095c187132e 0x1b5c0418503091e) (w 0x44cd81071316 0x142a041c12b0b4a 0x1b5c24780b3070e 0x4ac2d280011336)) (q (w 0x694083898b081a 0x61c04e89968167 0x147402e83b0813b 0x44cd808319a6) (w 0x20e0d281071316 0x20c04f80130329 0x25fc49480b30c92 0x44cd8187132e)))) (q (q (q (w 0x41c4c5812b0b4a 0x21416b80d517de 0x5c2041c1a512be 0x21406a8083006e) (w 0xde4af82d7034a 0x265c01b8c5d1139 0x262404e8567030e 0x2634083898b0162)) (q (w 0xde0638987034a 0x265c01b849518b5 0x262404e8567030e 0x41c4c581a50162) (w 0x87431f4037931a 0x95401b840d0102 0x260400182d50026 0x266c4af892900e2))) (q (q (w 0x1694083898b0002 0x107a001c1a50256 0x33dc3a388e303ca 0x266c4af898d1252) (w 0x21a01bc0030002 0x10843b883ab00a2 0xb5c0108151099a 0x22744718905010a)) (q (w 0x26040fd81f503da 0x262c0d28003006e 0x257c000899b020e 0x10aa000c929131a) (w 0x16a001c0010a4a 0x1c4c585d30a32 0x61c4cb80031312 0x265a001c0010e8a))))) (q (q (q (q (w 0x8600081870baa 0x40c38537132d 0x61c28d8996806f 0x15dc2a3899880a3) (w 0x265c2e58a8f1316 0x134c000897f030e 0x1c0c2aa860f095e 0xd1438f888b1502)) (q (w 0xb545b083c106fa 0x26642d286e5005a 0xc010805b1336 0x1d740aa88bd006e) (w 0x172000c00100a2 0x11940534003891e 0x95416089d901a6 0xeec1c083be8043))) (q (q (w 0x278461840378eb2 0x14616a836901be 0xf0202dc65f13f5 0xda43a9805180a2) (w 0x251c334405d9286 0x47c0b68b6f0a4a 0x194c5108661141a 0x1974512865f13f6)) (q (w 0x4fc587836711e2 0x327402d407180ba 0x5b45068759144a 0x1d7450f805d027e) (w 0x194c510405b80e2 0x175c632405b80b6 0x1c649c800080bb 0x2041c5cd15a5)))) (q (q (q (w 0x219c00040879552 0x27e1b48000813b 0x26d4012813f1bbd 0x2ce28686328163) (w 0x1bb416f838b0671 0x37e2b38a1a818f 0x332083c75116ad 0x2fc2066cadd0322)) (q (w 0x124050412b8b06 0x61e2f18cf482ab 0x286a03dc07b17d9 0x1420c8ca2708b6) (w 0xaa411e405186d2 0xc4c35a8376832b 0x63c59841a58b5e 0x18520c7c6f50bba))) (q (q (w 0x1c50e41b988da 0x1c477421d9452 0xb64069423d91e2 0x30e1a980c28497) (w 0xa0a154c5b714cd 0x17ec228829d038e 0x1b942db8c8d11f2 0x21cc41588691532)) (q (w 0x21ac540877304ee 0x20e3c5650dbe 0x2c40c8427797d6 0x4fc46c40b1944e) (w 0x20ac228829c8507 0x21cc0368a811532 0xd541a5886b10d2 0x15b43728b6d0dbe)))))) (q (q (q (q (q (w 0x323418a8b6c80db 0x15942b688ee853b 0xb5e2dc8a1e8583 0x287a16cc5691ae9) (w 0x2ec427d42df8726 0xc5614486148627 0xc1617381130609 0xc6600081251b51)) (q (w 0x283a19cc64b0059 0x54468a42df85be 0xe0655f800086d3 0x16dc1c881e506ed) (w 0x2f3c5298bb4870f 0xc061808000871f 0x1594578834511d1 0xec60fa88008757))) (q (q (w 0x33fc093846f15a1 0x33c13e80a6881b 0xe4c4e040a781a6 0x156c07540cf937e) (w 0x5cc6e640eb8b4e 0x9f61b3800082e7 0x21b3cb630e45 0x71c5b6441f98ea)) (q (w 0x102c1b441c78aca 0xefc2a083ba86d3 0x1076003841c8817 0x41a092c1250001) (w 0x65c3964107895e 0x45c00041978d2e 0x11042ee80ca822f 0xb9e17380008197)))) (q (q (q (w 0x10863738559175d 0x1074012893f1afd 0x2212c0070df6 0xbdc48880650642) (w 0x1bec20e8425143a 0x29f40038025127e 0x19636f88691532 0x18217bc7530abd)) (q (w 0x2030c25d0e92 0x29e4000421b8436 0xbfe17f8000883b 0x2181c3030001) (w 0xd64000442594c6 0xd961b2800086b3 0x208fc11f0001 0x42c0004307860e))) (q (q (w 0x44e08980008217 0x208dc11b0001 0x87c0004127824e 0xbae175837a843f) (w 0x2172c2e50001 0x884000436186c2 0x89e11380008443 0x21bac3750001)) (q (w 0x335c000437b967a 0x10f634380008857 0x222dcb8d0001 0x2bc4000446599c6) (w 0x11be66d800088d3 0x223cc8990001 0x355c00043cb8796 0x124e4a38000891f))))) (q (q (q (q (w 0x224fcac50001 0x344c00044a19b56 0x12c63be80008953 0x213dc27b0001) (w 0x195400044b5966a 0x74e0e980008973 0x2260c8290001 0x103c000445f88be)) (q (w 0x13265508000881f 0x2268c6450001 0x109c00044d39612 0x5b60b68000884f) (w 0x226ccb4d0001 0x2a9400044e58f82 0x141647b800089eb 0x21e7c3cf0001))) (q (q (w 0x327400045079ac6 0x145e6e880008a13 0x2159c2b30001 0x724000451b999a) (w 0x2f605e80008393 0x2291cbc50001 0x66c000446388c6 0x14be49e80008337)) (q (w 0x20c5c18b0001 0x13400041438286 0xa7e14f8000809b 0x2140c2810001) (w 0x73400045338c9e 0xf4e1e98000839b 0x2251c4a30001 0x2cb4000425784ae)))) (q (q (q (w 0xad615a80008a6f 0x2240c4810001 0x4fc00044098812 0x15066cd8000827f) (w 0x22a1caef0001 0xa0c00045458cc2 0x14602880008507 0x201bc0370001)) (q (w 0x2c4000405b80b6 0xc1618280008163 0x22a9cb2b0001 0xeac000438f871e) (w 0x620680008757 0x103650c83391425 0x30a2abc5190195 0x16c46540c38ae6))) (q (q (w 0xb44d383270642 0x157e19089a68abb 0x6622b1c4471399 0x34404341998a92) (w 0x73e29281ce81a3 0x137e69e8c2d09bd 0x1526263850f19f9 0x28f2130c6b504c1)) (q (w 0xc944e2456f81fe 0x15de19388c88ae3 0x2692137c26f07e1 0xc9c4d243f18aee) (w 0x1bd42ee872a8aef 0x16c44ef457f8dae 0x9428a4585828a 0x161e4da84f30a2b))))))) (q (q (q (q (q (q (w 0x376a2c5cca31399 0x1b0418145918eae 0x16661a98cb08b2f 0x25b211ec23d11f5) (w 0x7944f8405b80b6 0x11042d084048b3b 0x11845694405886e 0x27ba12ec5d304ba)) (q (w 0x5e40bd81530236 0x183a11dc4d90476 0x102a15bcc67056e 0xdb457d44418ea6) (w 0x1b821b6c7530816 0x20f46e5440b8b2e 0xdd408b83008b2f 0x1136173844c8b43))) (q (q (w 0x13122dac11702f5 0x173e4e085b98aba 0x26d202dc05b1381 0xb22eac8e506a6) (w 0xb5401645e18442 0xb4e169802c8bd3 0x2a6453e85af1599 0x180e2d7806c8bd7)) (q (w 0x28219ec49d0679 0x3dc0504605808a 0x18361078dca81ef 0x1b8c35985fd0e25) (w 0x183e2c68b448bfb 0xee230ac3930ab9 0xaec0164617861e 0x281c1d48a248c3b)))) (q (q (q (w 0x5ac18f88d68753 0xe4c18f83dc8c3f 0xf440d4431f898a 0xc7e016831f0cba) (w 0xc7a1e8c5cb10fd 0xc7e1908b7b0c3e 0xc7e18f84630059 0xc021eec55d1449)) (q (w 0x87c1834463813e 0x172e32c87128abb 0x150c30fc21f0059 0xf6c2cb88048a87) (w 0x1dc4f7459781ca 0x3012310c02d00fe 0x368c4d246238062 0xb0406f88fc8c4f))) (q (q (w 0x18ce5f089a481bf 0x18d650e83931451 0x269a31bc1f30c01 0x7fa31dc9a5000e) (w 0xc7c4d341ff8a32 0x190e686871e8c7f 0x74a322c16d0059 0xf3413e83590332)) (q (w 0x10f4268845304f6 0x66608f8513050a 0x74e289811f16c9 0x6640718b6f0c89) (w 0x47c28984c703a6 0x2db451b40e38b72 0x74e08d817a8333 0x340e981490059))))) (q (q (q (q (w 0x1cd427f8170801b 0xaec1248541055a 0x295c016821f0102 0x46c0078365010e) (w 0x157401641498dae 0x52608d814903a7 0x74e08d809f03a5 0x13d42a285550cc5)) (q (w 0xc1c2ae82271456 0x89e08d83a702be 0xd1413e8c8311e5 0x28dc0e9813f044e) (w 0x2b5c28f8a330292 0x38c2dc8a0f001a 0x340ff802c801b 0x2c3a006c5b90236))) (q (q (w 0x1824046855516b2 0x1d7464685a50fbe 0xd14641801c811b 0xb43ae8b0f0336) (w 0x27bc40c816b027e 0x52628c84d91856 0xcc40cf81211065 0x27bc0af85d300e2)) (q (w 0x13643ae842b1856 0x70c40b419b8a32 0x66c0a48822833f 0xc1a0a4c51909b2) (w 0x154c42a419b84fa 0x16e4071800d0292 0x2db40388a3683a7 0x9f40ffc8f30ae6)))) (q (q (q (w 0x4fc4a281d3068a 0x215408582e708c6 0x16e40068149141e 0x86c01641d381c6) (w 0x28cc28f84d8844f 0x340a4885503a6 0xb2006c0e30b72 0x74e0bc814980f2)) (q (w 0x348a11cc2390059 0x9ee04f849f08da 0x4fa156c5e11455 0xd1404f827d03fe) (w 0x7fc2f483b683ff 0x283c3158a33002a 0xbfc1ed860c83ff 0x27604e82e51456))) (q (q (w 0xc3c533836d027d 0x142c2d28725146e 0x141c2cf86cb00c6 0x274133821b039a) (w 0x21ac4348a751532 0x1e416a83c10dbe 0x6d44fe8153002a 0xb43158a3306fa)) (q (w 0x18c01d8a2c80c7 0xab2031ca0f03fe 0x5240b880ef08aa 0x904016409d841e) (w 0xa8c36f886b013a 0x27f40ff815300c6 0x283c3158a33036a 0x18e2dc80e3001a)))))) (q (q (q (q (q (w 0x23cc52b85730331 0x27c13e8365027e 0x28cc0ff8063068a 0x38c2dc8a0f0c56) (w 0xf02031c00d002a 0x74a04ec75d0586 0x340a980630a32 0x29fc50e400d8b72)) (q (w 0x4844a640639222 0x66608b819a81c7 0x23d448b85670b39 0x1d4c028419b9482) (w 0x243c2ce88ec80a3 0x7fe1038070839b 0x7fc124820900e1 0x12920ffc02d05aa))) (q (q (w 0x21844868565093a 0x1c2104c8171032 0x1e404282090032 0x1d1c16a8b3703fe) (w 0x5b432f852f027e 0x7fe016800d0be2 0x7fe0ff800f00e1 0x290450e8bb71415)) (q (w 0x2db45af820990da 0x6641a286530582 0x5b408d821f0aba 0x2db4104421f8be2) (w 0x34641aa8b628413 0x28e425f83d70c72 0x138458588f51482 0x2a0456f84f509b6)))) (q (q (q (w 0x1b7c434884110d6 0x1a341f6829c8483 0x34641aa87a10cee 0x23bc5088a130ee6) (w 0x210402c8241143a 0x21ac5408a4f10d2 0x90637d82c10dbe 0x364c02287c50791)) (q (w 0x136c27086e5125e 0x282c4ff8a01102e 0x3bc0858241162e 0x293c1048345060e) (w 0x21a456f8a811532 0x194c11686df10d6 0x1bec16a82490c92 0xb040ff865f043e))) (q (q (w 0x342f8802d02da 0x7360e68a0a8483 0x26920cdc4f50335 0x2d040e6819b00c6) (w 0x2a644158209068a 0x21ac434887315be 0x884031c2c10dbe 0xb5412082070436)) (q (w 0x7fc2f8816d0cbe 0x20620cdc00d005a 0x128c40b87fd09ea 0x5c41f9814d02a6) (w 0x45c13e81990962 0x197c0ff821f0336 0xb400685f102da 0x94402841998b72))))) (q (q (q (q (w 0x6660cc813f0337 0x7360858245060d 0x18e0e6836500c5 0x17c40b6865f05aa) (w 0x73608584790032 0x208c40c81c71219 0xb9c20e81cc8413 0x1e40b680590412)) (q (w 0x7fc01681990102 0x73609f800d0be2 0x57c12b81170315 0xb5423c80628317) (w 0x4fc2f8816d0cbe 0x2e2443040638316 0x18a00ec01d102e 0x62c00e810b0032))) (q (q (w 0x3432f81ff039a 0x664042808100f2 0x760cd813f005a 0x29fc1ed83ab1115) (w 0x247451e813f1366 0x9f40c584b100a2 0x281c50c8957022e 0x17c40b6865f0cba)) (q (w 0x159c1c389b280c7 0x163c68c82d080f3 0x220c52387a116aa 0x8b44208a99107a) (w 0x1ffc40288070c92 0x3bc0b780e50492 0xdf4134821b060e 0x255c02c83b71682)))) (q (q (q (w 0x1b9403c891d0ace 0x2062f8816d1432 0x1e5c456849d0c6d 0x220440180e501de) (w 0xd141b88703104e 0x1b942b383db0102 0x8ec2f8816d1432 0x1b9403c891d02a2)) (q (w 0x1e62f8816d1432 0x255c040c051027d 0x23ec3298a3d00f2 0x197452d8a0700c6) (w 0x742dc82d50cbe 0xb945a1400d801a 0x2b9a031c3c10776 0x27ba03cc3db093a))) (q (q (w 0xb20b7c14d02a6 0x255c038400d801a 0x16e400e800d13ba 0xf9c2e485fa801b) (w 0xbb414581dc803b 0x3427980d102e6 0x21c05a835904fa 0x7cc04a40d192ae)) (q (w 0x15b452d8345001a 0x27c52c827d11f6 0x34424a84ec8317 0x1b942b6818b115a) (w 0xd9452c88fb14de 0x255c1a2809f04fa 0x296c00685af0be2 0x62e2d78c8c81a3)))))))) (q (q (q (q (q (q (q (w 0x81c10d82d51681 0xc020ccc02d060e 0x329c1dc41cd8d8e 0x1d1c1138a5704ce) (w 0xc1c10381cd09a6 0xcc20ffc30105ca 0x191429a421b844e 0x88600684f3043f)) (q (w 0x82642a820913dd 0x822116c5471221 0x88420f8b650aa6 0x14409f81ff00b2) (w 0xc1c0198199040e 0xc043ac80628067 0xcc10f817a80c7 0xc1c00684f300c6))) (q (q (w 0x23ec2b683868067 0x18e37289b3123a 0x5b4507419994b6 0x26a464a81ff805a) (w 0x81e0068a37122a 0xce016865f0065 0x1d7432382e50601 0x17ba019c3070066)) (q (w 0x80c0164209880a 0x10422f8b0c8407 0x87e097800c8083 0x88629883af0815) (w 0x1414020808d1431 0x34279815d08de 0x102404f813f06ca 0x114c54f404186fa)))) (q (q (q (w 0xefc02081c514de 0x5ec0ba8409048e 0x88410f836516ca 0xcc101802d0eba) (w 0x21bc0ad822c8083 0x24fc50c89a5143a 0x3410f80410a4a 0x27c09f835906ca)) (q (w 0xb43ae82210066 0x114c02388188083 0x64007801512a2 0x340168041017a) (w 0x21c52b8c528083 0x1c019836512ae 0x24fa046cb7b001a 0x51431240bd88a6))) (q (q (w 0xd9452b83be82b7 0x576019808d017a 0x245447981e11151 0xd6461841c58556) (w 0xcc04680bd02ba 0x23fc3508920811b 0x15944898719136e 0x32aa0aec4bd09e6)) (q (w 0x26a447989150ae6 0x5ea0aec15d146e 0x5b4042865d0a6a 0x21600684f30cbe) (w 0x28ca0f0c041005a 0x29bc01b40d181a2 0x342101c33901c6 0x340af8203000e))))) (q (q (q (q (w 0x234020803306ca 0x21c5378c528407 0xcc1b28203017a 0x25432282c08407) (w 0x27c09f827d068a 0x15b40ad4095801a 0x2544db88ff1242 0xd1400684f31226)) (q (w 0x81c04f813f04fa 0x714046809f027e 0x9f402081e10406 0x5740ff408d8066) (w 0x27c09f827d068a 0x24544d483910e2e 0x2560208033001a 0xbea0adc0410c89))) (q (q (w 0x2560468041012a 0x6620aec7470119 0x27c09f827d0eb2 0x57404a808d0066) (w 0x189404282aa8333 0x5b410282c1025a 0x244c0cc86dd005a 0x34279809502ba)) (q (w 0x27c09f827d068a 0x2db2042c0330082 0x9f41a2816d0582 0xcc04f813f0082) (w 0x1d640684095805a 0x2340208717012a 0x2872019c0850066 0x5b43a38a55008e)))) (q (q (q (w 0xb40468041001a 0x1d6404640338066 0x16fc20c89d4808f 0x283a042c8691532) (w 0x11c519815b000e 0xce00680410066 0x2b541f282010411 0x5142e18c81162e)) (q (w 0x1c5c3ae83d31222 0x57c090811709e6 0x1c4d2831f0be2 0x106019811f001a) (w 0x1d24023c5230059 0x47c2798041043a 0x340af81210066 0x2dec0978b1a8083))) (q (q (w 0x1060208033001a 0x2360af812100e1 0x28742d7806d0101 0x1641d38b1b011a) (w 0x2854583815f0242 0x104019811f141e 0x484028406d801a 0xdf4672405182be)) (q (w 0xe1c25081f3006e 0x14409f80df0dca 0x48408b85af0eb2 0x1045078b0702be) (w 0x47c03689a5001a 0x2ddc02340378066 0xe9c0368037143a 0x57c0908033023e)))))) (q (q (q (q (q (w 0x87201bc00d0726 0xf4c03889110a8e 0x19409f84f3017a 0x87c206800d134a) (w 0x10601b8033023e 0x2a6450e8c511221 0x229c434807117ea 0x14d45078b890dbe)) (q (w 0x2c5c032813f0082 0x103405e8b0709e6 0x130401b89a5001a 0x70c10f8033023e) (w 0x47c1c98a128083 0xdc01980410672 0x122c060400d801a 0x954166825901aa))) (q (q (w 0x4640e7403380fa 0x1060a98178806f 0x2332023c3c71062 0xc840068051864e) (w 0x1b6167828c80cb 0x281a030c51900c1 0x11451281b502aa 0x2b7c4158b850726)) (q (w 0x1e04445888f11f6 0x2dec526839114fe 0x159400680ef0b6e 0x190203ecb7b1366) (w 0x7c45c8408181f6 0x7b446e408d8ada 0xcbc0ed409583ea 0x3063a8860e817b)))) (q (q (q (w 0x269a068c6ef080d 0x10b418740df8a2a 0x20e2bd85250106 0x98a07dc7450499) (w 0x38a090c02d0cba 0x19742a840e38c92 0x38e016881d01c6 0x21fa097c15f062d)) (q (w 0x111421f83a516f6 0x4e20aac0e30872 0x242c418800d16f6 0x10e4222843f02aa) (w 0xde440d413981c6 0x6407141398272 0x556006867281c7 0x297a0adc51d06d1))) (q (q (w 0x12dc125415d8bca 0x66629084ac82db 0x4f2065c6d70195 0x146412e413d8a52) (w 0x73e36b8556838b 0xca0b9c00f02e5 0x3414f40338016 0x1a6346806883c3)) (q (w 0x29b20f9c66716f9 0xabc01041ff8cca 0x59e19681668043 0xb2100c56504e5) (w 0xb240164203858e 0x81e165802c840b 0xb2104c2bf0059 0x224016421d8486))))) (q (q (q (q (w 0x1fe03f802c8113 0xb203bc0770059 0x342e3402d846a 0x4e65bd89ef0272) (w 0x87e00683251035 0x20c409c81211069 0x4e62ac8cde8243 0x87e4188321043d)) (q (w 0x392110c33b05d5 0x2b7c1f188e905e6 0x32cc116c3db0aca 0x4840cf80430ffa) (w 0x67e5bd89ee8243 0xd3c178421f843e 0x8ee10f85d8846b 0x67e0cf821f0465))) (q (q (w 0xcd4261823f10b5 0x212c1fd88410152 0x1fc06a423394fa 0x99a11fc099040a) (w 0x1222103c2070412 0x9065038a2507f6 0x36b2121c5d107a1 0x296c2d2868914ae)) (q (w 0x4d46088489018a 0x31653e83fb12ae 0x33ba122c3270c75 0x5240cf4247835a) (w 0x236401288c88493 0x1060a480408497 0x1a8a126c10d033d 0x160c0c742518b2a)))) (q (q (q (w 0x63e2a48251133e 0x52e0a7814b033d 0x95e0f18b150355 0xc0a12cc48d01d1) (w 0x131c12c425d8bc2 0x15e02b80e884b3 0x15a01ac0350c45 0xb9c12e405380a6)) (q (w 0x344e140578926 0x28cc4d483250642 0x26401940e996f6 0x2bac14c86188067) (w 0x18445b1871d1556 0x17a45b540998dca 0x15636b805484bb 0x26a2131c1b31199))) (q (q (w 0x11840cb406580ca 0x1a04068870d08b6 0x184c10640d18dde 0x340434b857e832f) (w 0x76436b80d108b6 0x154661426980aa 0x38a134c61304d2 0x348a071c00f002a)) (q (w 0x1c12139c68100aa 0x18442c78dcb0bda 0xee410d8306851b 0xa66695800c8437) (w 0xb4271805307dd 0xb940cf871104ee 0xc1c17f81270d8e 0x17a404f83050a0e))))))) (q (q (q (q (q (q (w 0x5c00d819e80a7 0x16342be82778022 0xa8e2e88966853f 0xab64df831f1349) (w 0x1ac215dc4af1a01 0x249c15d4207840e 0x3ee28c81cf01f6 0x60c0138b9b04f1)) (q (w 0x1aea013c1ab0362 0x9e636b85d307be 0x8a4211825b0465 0x210403787eb07b2) (w 0x21a44398a7514fa 0x1be30883fb10d6 0xefa018c0310115 0x5c11d408b85a6))) (q (q (w 0x73c008c0110036 0x4200bc1c500c2 0xcec175808300ba 0x33641e083bf03a2) (w 0x17a4292800d025e 0x15ec2e6860a8023 0x18625382768037 0x319c05981d104ed)) (q (w 0x148408740838a1a 0x175c2e682768167 0x8ea059c1990166 0x50a087c149035a) (w 0xd840cb4143844e 0x133428b88eb0d9a 0xf2c06882770bba 0x4bc37781d90e72)))) (q (q (q (w 0x10c4d541978dae 0x65c09f81998a12 0x268c19580070906 0x34413b413f864a) (w 0x1ce436b81d90196 0x2f2071c6fb01c6 0x6b40cf413f827e 0x4fe09f84d6838b)) (q (w 0x32c29d8cc3032d 0x33a4146844b1a02 0x7641348bab138a 0x26e436e86fb0e72) (w 0x29d456f83f91262 0x1fac434884110d6 0x26fc4e386df10e6 0x330a0cbc13f137a))) (q (q (w 0x10c4e24233827e 0x26f44df82330a12 0x113c09f8197139e 0x319421d8276827f) (w 0x174c3a28519039e 0x2dc13b4197827e 0x3c00a819e839f 0x65c05e400f8032)) (q (w 0xc944d280070906 0x660a181c8802b 0x9e425d804317ed 0x146407d855518ca) (w 0x1b741fe85d30e8a 0x1b7c4358adf027e 0x5469b8015137e 0x80c19883ba802b))))) (q (q (q (q (w 0x30e08180c281f7 0x26aa09fc32702a9 0x26d421780e701ca 0x1d1c66c800d0772) (w 0x39c02a8c1881cf 0x4bc66c800d0c66 0x2d7c00a87470bd2 0x3419089a91346)) (q (w 0x30c47240e7802a 0x17a40978cd9001a 0x5400683210e8e 0x38c4da40e781ce) (w 0x4fa071c8bf065a 0x38e07187170642 0xc84097c2bd0331 0x39c36e853b01c6))) (q (q (w 0x10c467413f802a 0x4bc09f8509064e 0x39c36e853b01c6 0x100c46340e3802a) (w 0x5403280e701c6 0x9f407d83c081c7 0x5c15e40e78e92 0x3ee190801501c6)) (q (w 0x4a40ca803107dd 0x89c1c783b90436 0x1d2400680e706ca 0x4c07d80150bd2) (w 0x5407185d3001e 0xfc2018c5270027 0x4c00a8031001a 0x4c30a80148027)))) (q (q (q (w 0x166a018c5270027 0x3364101861d0662 0x4c1f840e38e92 0x70c00a8031001a) (w 0x56192863a8027 0xeda018c5dd04ed 0x18742cd40e785a6 0x3a446640fb877e)) (q (w 0x4e01d80128253 0x1ce4068857f04ed 0x81406a412f83b2 0x11d4141409b8136) (w 0x1dc0ab889a827f 0x1ed203bc4110472 0x50e67983e703fa 0x5564ce800d117d))) (q (q (w 0x34bc0ec80d10061 0x233a018c6d70e72 0xd2468b4157801a 0x55e0ab89c4832b) (w 0x7640fc858104ed 0x5ea0cbc6d7037e 0x27cc02b819f006a 0x131c36b8513023e)) (q (w 0x4c19581db006b 0x2304190803480af 0x153c02b8013133a 0x168c0208416806b) (w 0xc9c47240578a26 0x7263e5845c8333 0x63c59883e901b5 0x3c2a4850f04a2)))))) (q (q (q (q (q (w 0x1d1c2f48cd881b7 0xcc053418f801e 0xc318843701e2 0x168c0208057113e) (w 0x239422e8b890a26 0x306436b8c151346 0x3c0098197031e 0x70c00981c90642)) (q (w 0xce01d83eb00ca 0x109c17380751375 0x83459883cf01b6 0x194426489f30a02) (w 0x65c26386d70a1e 0x4c0198035001e 0x1d1c2158c14806b 0x3c01986d7006a))) (q (q (w 0x1d1404140338076 0x26d2019c0130066 0xcac190899d04e6 0xcc2f185dd04ee) (w 0x47410f4035801e 0x1961e3817b00af 0x9ec2c984d11bcd 0xcc2f185dd04ee)) (q (w 0xd601a813f0026 0x144c15580f100c9 0x19435588e480cb 0x22fc289804119b2) (w 0x26a42f385a50026 0xcb400780330ba6 0xfac3a385e9006a 0x47c23340358642)))) (q (q (q (w 0x379c03ac4c70a26 0x178c2ee8277006a 0xd403880130066 0x7944844033801e) (w 0x7fa01ac09511ce 0x34aa053c77306a2 0x45441140db8066 0x159c68d411d8212)) (q (w 0x352412e413f98b6 0x65e52e832b13a2 0x7260198c5b0aca 0x3dc022811d02e1) (w 0x47652a85ab0fe2 0x7405b853d04ed 0x25c588811d1242 0x12142a580d501a6))) (q (q (w 0x125c2f988b101e2 0x13cc0e48495093a 0x21ac56f803314aa 0x1b7c439882b07ce) (w 0x125c1008196803b 0x742ff85fb093a 0x236c36f88731056 0x1640198a55143a)) (q (w 0x2de3a9825c803b 0xc844ce811d936a 0x65e62d85650656 0x26bc22180b71391) (w 0x99c08480fc8393 0x121404d8dc70746 0x3c48488a101e2 0x29c190811c8137))))) (q (q (q (q (w 0x16407284db0d6a 0x1b7c4358a8115be 0x25c08240fd8b66 0x353c0b8889716ce) (w 0x62422480be823b 0x43c44b8b6705c6 0x3bc08e80f1035a 0xcac04d80b701fa)) (q (w 0x17c46c580f7008a 0x33b44358adf00b2 0x1b7c439882b07ce 0x17cc24a85b30b4a) (w 0x26e2db8197093a 0x19ac33381c9149d 0x2a040cb85f30136 0x1b7c4348a9910d6))) (q (q (w 0xf0204dc01d08ba 0x11f40b881b7071a 0x22bc0788105012e 0x330c05fc5e9016e) (w 0x21cc41585ff092a 0xf6c0f540f78dbe 0x7dc33a88cf06fa 0x1d4c1b788a5163a)) (q (w 0x3dc460889311b2 0x125c2aa82010656 0xb142ff85fb093a 0x29d402c80330136) (w 0x20ac4348a9910d6 0x7600e86df10e6 0x149a04dc1cf01a5 0x152c04d401d803a)))) (q (q (q (w 0x76196801c8137 0x3de07884850135 0x14fa00ec01d0685 0x3f601988db0532) (w 0xc841f5836d120d 0x8b4053411d801e 0x1b7c4358a810dca 0x3062053c5a90b66)) (q (w 0x17cc05385b7023a 0x20ac1f38059027e 0x7407e86df10e6 0x3f63a981d4814f) (w 0x239c47e80f1090a 0x125c10088b3112a 0x17ec1958495093a 0x29c16285ff17ae))) (q (q (w 0x21a44398a991056 0x7401980590dbe 0xdb2053c32d001e 0x244423d811d801e) (w 0x2a044e98a1b0b6e 0xcc50e86df10d6 0x3f44df413f91de 0x229c07884850656)) (q (w 0x4fc2ff8495093a 0x274c50d88731056 0x287436f886b1502 0x14b400788ef0066) (w 0x26f2053c01d014e 0x16dc487832b023a 0x23b40618abd1412 0x7405389f91416))))))))) (q (q (q (q (q (q (q (q (w 0x12ac13b401d8066 0x26e242854b0136 0x45405080450241 0x189a022c0ef0212) (w 0xc84195899d016e 0x3b4360850a8143 0x108c267818907ea 0x353c0a88067021e)) (q (w 0x16942fa85b7120e 0x17a414e80be814f 0x17dc24a849d133a 0x2b7c4d78045014e) (w 0x20ac02487eb10d6 0xc8406d86df10e6 0x1e4c195801d0142 0x116293832d0686))) (q (q (w 0x241a050c033136d 0x30c0f289b5023a 0x11419588e5133a 0x762938321003a) (w 0x16cc24b868b0681 0x127407b88ac808b 0x6fc0c340a7892a 0x2fe00786d703f2)) (q (w 0x2b618680ad033d 0x31a40da80e1033d 0x12bc12140c38112 0x36e3a882b70c12) (w 0x41c15082a304ed 0x29bc09b40e18ea2 0xbf2076c00f05ee 0x1fc06640f796f6)))) (q (q (q (w 0x1fe0078123012e 0x26ca066c6d91539 0x10412640fd863e 0x131c288822b03ce) (w 0x41e0af84f31432 0x41a090c1ad02dd 0x29642aa80b70652 0x28cc5c589cd01ee)) (q (w 0x5d40a6810e8247 0x46409bc0f702f6 0x15b450c88fb0a22 0x13cc51981230aca) (w 0x932091c0f702be 0x4fe28c8041048e 0x4545c2816f03a5 0x4fc50c857311f6))) (q (q (w 0x5ac52c8519026e 0x2e2c4e680f70246 0x11c405f40f796f6 0x177c13b40bf83b2) (w 0x48e0078a56822b 0x29ba09bc00f04cd 0x3c539413f801e 0x21e0078086830f)) (q (w 0x2d720cbc00f15b9 0x3c22d41b5801e 0x7260078bce836f 0x1c20e7c00f0795) (w 0x3c4324071801e 0x79e0078c0c83ab 0xbe20f5c00f0a35 0x3c18441f7801e))))) (q (q (q (q (w 0x7fe00782b083f3 0x1102100c00f0445 0x3c1e94205801e 0xde00780368437) (w 0x38a10fc00f1661 0x3c06840e3801e 0x3ee00780fa81a3 0x336200cc00f0031)) (q (w 0x3c1034223801e 0x1560078054840f 0xe3a029c00f00a5 0x3c097422b801e) (w 0x3e0078030825f 0xa14018c10d021d 0x5ba116c15102f2 0x131c12c80cb116e))) (q (q (w 0x1b5c279815f0a22 0x8ce6658d768197 0x41c021847103fe 0x286428884c70082) (w 0x41e27982fd02be 0x13cc0af85110459 0x21ec54c8a7f123a 0x28640838a5913a6)) (q (w 0x26cc51988fb05fa 0x23c35a8366820f 0x2e9c0c1818108ae 0x2a640d581b109c2) (w 0x209c412879f15be 0x40c24e85f9105e 0x82047c5b703ca 0x5c41f781b5007a)))) (q (q (q (w 0x3c41af82050782 0x10c51e40218bd2 0x40c1778597007b 0xe44ec41b191f6) (w 0xf040b783ef036a 0x3c4010835f040a 0x6c404740218bd2 0x24741c88021115a)) (q (w 0x27b407b8163023a 0xbf451988fb139a 0x200c072803c8043 0x8452c89d31102) (w 0x28cc47d810301ee 0x291c4d98a07020e 0x144402080ca8043 0xbf405f84f302be))) (q (q (w 0x48a01cc02114b6 0x1d1c02a83b905d2 0x1ac02740558bd2 0x2ac117814107fe) (w 0x10d458a80270ed6 0x6ac2f6818302fe 0x1e7c42087e90cee 0x20243ff880509be)) (q (w 0x3941ed82170426 0x10c51e85970c22 0x79402a8a5906a6 0x3dc2f48b37123a) (w 0x26cc52389ed149a 0x23ec08189cd0e8e 0x8452d80391432 0x8601d8a33140e)))))) (q (q (q (q (q (w 0x8041e0830f0441 0x319c0b585e9077e 0x8400b875d0a32 0xc7401d89cd05fa) (w 0x8624b85da802f 0x5e0e180171365 0x624285800303ad 0x43a001c151099e)) (q (w 0x1afc0a88d4f17d2 0x4fc1dd40278d82 0x3bc3028b848073 0x424087404f949a) (w 0x2de202ac17902ea 0x1540a6816f021e 0x2d8c33b803c811f 0x2d540ca86ff06a2))) (q (q (w 0x201c54c888315ee 0x2ae37289ed0ffe 0x32e6c98acb0091 0x169424e8b9f14cd) (w 0x43c0788003115a 0x2ac0278d4f004e 0x1b9406585131432 0xbf400b80b714b2)) (q (w 0x2ae07b8a47140e 0x22b42d2849d09e1 0x9c08780f10006 0x2204401804f1a9e) (w 0xdf41db83450e06 0x144c50c85e90156 0x2dc52c86e50196 0x291c50382fd002e)))) (q (q (q (w 0x25c0b7400381ee 0x22b407880d502e2 0x1f45d08495093a 0x2864001891d1366) (w 0x17a450380f70a26 0xbf400b80b714b2 0xbf404780168007 0x296c3a38222804f)) (q (w 0x5c2f480270006 0xe5198b97139a 0xc17e851d004d 0xc28c80268007) (w 0x14640ce400385fa 0xe01d8002802f 0x9e0c382030071 0x5a2001cb7b0005))) (q (q (w 0xe6456827f03de 0xe7430e81b50775 0x296c48e873d166e 0x34a027c5af0b62) (w 0x22b424a80f10262 0x15544eb85ff03f2 0x17a444381a5104a 0x2dc47d81e5009e)) (q (w 0x1f6503811d123a 0x58c03e83911365 0x70c4e6811d123a 0x1f600182fd144a) (w 0x2b2442384990151 0xa9c1fd80eb1022 0x28944f68a070752 0x7dc523808f8386))))) (q (q (q (q (w 0x23ec0f2807d14b6 0x2dc027891d147a 0x28944e6811d0086 0x1f652c804f8006) (w 0x61c013861d032d 0x1fe03f828a804f 0xef423f8bfb03e5 0x20ac1d484fb09ee)) (q (w 0x220c53e8a990bd6 0x27b42b689d310f6 0x289452d85af140e 0x1f6407940978006) (w 0x364c43c87f10cf2 0x1fa4447870114ce 0x203440888131502 0x29344f683fb0752))) (q (q (w 0xc51285af140e 0xec52340ab8dca 0x22b424e80ab016f 0x15542ac856900fe) (w 0x26cc26a8a5b140e 0x25c47d811902e2 0x1fe17e85e906e6 0x21ec53e83a909b9)) (q (w 0xa2c00f807f0e06 0x16bc50389ed02e2 0x296c3728003144a 0xdcc04b88fb0232) (w 0x29da00fc2fd0bd2 0x44427781bb06d6 0x13b203fc1890996 0x22b424e807f0aaa)))) (q (q (q (w 0x46400f810f01e2 0xc51285af140e 0x25c47d8a5b0dca 0x7e17e85e906e6) (w 0x7c055c3931431 0x48a00fc003144a 0x72408283bf050e 0x17e424a849d115a)) (q (w 0x291c1d48a7d104a 0x1d1c50385e90076 0x34e1d480b68197 0x12742fc882514fa) (w 0x25c06580f1115a 0x281c17e856d03ca 0x289400f891d0b62 0x29fc4d940978006))) (q (q (w 0x16c40698813111e 0x63c52d8a25123a 0xc00f809711f6 0x25e2948428803f) (w 0x1f44e681c3003d 0x296408e8336803f 0xc512801f139a 0x43c078807e80fb)) (q (w 0x286447d811902e2 0xbf42aa85650ada 0x2a641888a6680ff 0x16bc372870310f6) (w 0x28942f4837314b6 0x4b403e807f0006 0xcdc4d989cd003e 0x7e00f8003144a))))))) (q (q (q (q (q (q (w 0x289408e833f009d 0x1fa027c9cd0006 0x29c6c18555037a 0xd4c47d81190256) (w 0x299c447882b1432 0x17a417e83b706fa 0x16bc00f8345139a 0x281c1c9804f14b2)) (q (w 0x1f60018a2514b6 0x1f448e814501a5 0xdf4533888d16fe 0x17a40278a59076e) (w 0x16bc00f8345139a 0x26cc0018a2514b6 0x296402789b280fb 0xd4c0c788fa809f))) (q (q (w 0x7c4e6807d009e 0x22404b80aa80fb 0x7c1a988fb00fa 0x13c0018a2505fa) (w 0x15a00fc9b3063a 0x984574404f821a 0x26a02bc1f50ada 0x13c0bd407d81e2)) (q (w 0x74c027817480ff 0x91c292828b0137 0x1d2405940cb9466 0x34e01b8a328167) (w 0x1b3a06ac2030245 0xf2079c5bb0306 0x1dd442f82f50c36 0xac66288090ffe)))) (q (q (q (w 0x32c50c84bd0206 0x289452d830f0dca 0x29644d982db0006 0xcec17588fb068a) (w 0x17a41e080fd077e 0x7c51982fd0eba 0x37451e402b939a 0x24740218573028a)) (q (w 0x441b98a471432 0x289447d802b0076 0x3f452c89b30006 0x1d742f481c3140e) (w 0x273400f8a3305fa 0x4406980aa8023 0x7c17e8003144a 0x6a2001c9b3063a))) (q (q (w 0x2dec00140118b12 0xe4c15682de8007 0xae2d38420803f 0xf62d385ad0151) (w 0x32e2fd82dd0bed 0xa069c3210005 0x37606988bf065a 0x286a07bc63f1381)) (q (w 0x3dc5134103855a 0x28605089a681ef 0x41650f8033146d 0x26d2030c4af00c1) (w 0x11643da40df81be 0x41e2a68ceb1b12 0x18d207bc0f7143d 0x9408141098026))))) (q (q (q (q (w 0x3de16b80f7000e 0x2702081c0131439 0xe4c125410d87ba 0x4662af80028223) (w 0x54c0878b79033d 0x267202ac055029a 0x30a087c9b502d6 0x15406e40c38a3a)) (q (w 0x91c05d809a80ab 0x26e06e8525120e 0x5e205dc3210c75 0xc606e81750062) (w 0x48e001803b068d 0x267203ec18d00f9 0x48a095cb8f01a6 0x1ec03f41318c5e))) (q (q (w 0x154472407b8a52 0x144c11689070766 0x5440ad811480ff 0x15b42bc41158a3a) (w 0x63c1b988e5120e 0x1b7c439882b0bd2 0x155456941418006 0x320441085a510da)) (q (w 0x38c01885d5025a 0x29f40a080e90a4a 0x26dc4d186df10d2 0x940698131135a) (w 0x37c06e812b0006 0x3a2071c00301a6 0x2cc06e800301b2 0x34c4db890711ca)))) (q (q (q (w 0x38c044809700f6 0xc06f80dd0256 0x1ee06989a701a6 0x29f43d78d970edd) (w 0x21a4345802f0096 0x268c36f820b07f6 0x16bc06989ad135e 0xbe09880590006)) (q (w 0x34c4d1825f0135 0x3a42928031025a 0xc03d802f0246 0xc8406f402f81ba) (w 0x4640e18003005e 0xbc05d8002805f 0x11a025c055005f 0x2af44d284c7027a))) (q (q (w 0x239448381e50b6e 0x1474044804b028e 0xcc06989b701ba 0x3792023c003005e) (w 0x13ac36f85b70aaa 0x2bb40278065120e 0x144c2638041045a 0x26dc06e8047003a)) (q (w 0xc017803301a6 0x11c03f801c809f 0x26dc06e804f136a 0xc017803301a6) (w 0xc40a68830803b 0x26a428c8041048e 0x37401780d3003a 0x1060e189a28063)))))) (q (q (q (q (q (w 0x26942cc8dd51101 0x12c37288e50062 0x744d48519021e 0x4ac1d380d3136e) (w 0xc017803301ba 0x74400d82768007 0x149425b874500ba 0x2b946cb8b628037)) (q (w 0xc3a98052803b 0xc6001844c805f 0x21a454c82650109 0x4942aa855903e6) (w 0x2dcc22888b301ae 0x16bc0c586030346 0x21ac54088d30dca 0x21cc41588691532))) (q (q (w 0x158407940478006 0xc18c404b8986 0xc3a4822a809f 0x180c03889b680a7) (w 0x15600189af00b2 0x232a02ec3250141 0x232202dc00300b6 0x57c20a4065800e)) (q (w 0x2d94272819e80f7 0x124203fc003022e 0xc18140858726 0x26e0018424812f) (w 0xd62050c0030601 0xc1b240b38006 0x34e00183068177 0x42a06cc0030249)))) (q (q (q (w 0xc08940dd8006 0x3a6001811a81c7 0xb9a079c003024d 0xc10c410b8006) (w 0x44e00182e4821f 0xdd204fc003013d 0xc58c41198006 0x48e0018b1a8237)) (q (w 0x21a092c00306f5 0xc21e40878006 0x4ae00181b6824f 0xe02098c00308c9) (w 0xc234413d8006 0x51e00181ce8283 0x124a0a6c003091d 0xc03841538006))) (q (q (w 0x56e00184a880e3 0x117a0b1c0030969 0xc207416b8006 0x60e00184c882ff) (w 0x13620c3c00309a5 0xc28341898006 0x63e00185088317 0xaca0cac0030a2d)) (q (w 0xc0f541978006 0x136001804c833b 0xa020d1c00303c1 0xc29941ab8006) (w 0x6d600185368363 0xad20dbc0031b1d 0xc1cd41bb8006 0x35e00180d6837b))))) (q (q (q (q (w 0xa0a0e4c0030a89 0xc0cd41cf8006 0x2c600180b08337 0x12020e8c0030c05) (w 0xc25c41d38006 0x78600183aa83af 0x47a08bc003022d 0xc000411f8006)) (q (w 0x796001827c8003 0x16820f5c0030435 0xc00641ef8006 0x7de0018552801b) (w 0x187a0e6c0030399 0xc11341f98006 0x34600180d083ff 0x16d2100c0030a85))) (q (q (w 0xc00c42038006 0x84e0018d408033 0x55a007c003001d 0xc09741578006) (w 0x5560018154825f 0x72a001c00300e9 0xc7c4844075864a 0x7940504217923e)) (q (w 0x86e19381288433 0x281a03fc07f1159 0x29620dec8c7037a 0x30ac50c422187aa) (w 0x2140d44223937e 0x40e0818a18810b 0x5d2082c1051465 0x146408b82030242)))) (q (q (q (w 0x3ec06a83c08243 0x235a06ac74903ca 0x42404240fb83b6 0x26fc00688c8810b) (w 0x131c0e182328213 0x6a60218513023e 0x89e1928cd11751 0x32611380c911f5)) (q (w 0x89e38b849b0551 0x1312115c1a901f5 0x8ac4d389c1064a 0x26fc26b8a188457) (w 0xc9c4e6422b8456 0x1ee03d8446845b 0x5fa115c22b0b16 0xfc6bb81150d82))) (q (q (w 0x49c001851302a2 0xe02184c7023e 0x45c0fc824902e1 0xfe0a8804d0262) (w 0x25a001c00311ad 0x289204bc0f303f2 0x337208ac9c10906 0x7bc08c820f02c2)) (q (w 0x1acc2aa8633009a 0x89c38f85fb039e 0x1c5c0f6849b0b6e 0x2a644358a751356) (w 0x1b7c439882b10d2 0x153438241618086 0x20e41f1804903ea 0x73c01f863311ca)))))))) (q (q (q (q (q (q (q (w 0x2f044d18ce903c2 0x20ac0b089070386 0x1b7c435887315be 0x10c4d5805909aa) (w 0xfe1158415064a 0x73410785550b95 0x45c08c804d0282 0xfc3e4404994ea)) (q (w 0x1363d581b6807f 0x22ea01fc54f007d 0xddc2fd88270d6a 0x54409880ac82c3) (w 0x2b60fd891d115a 0x73466e86a70249 0x15940e7811903de 0x2b208cc1170aaa))) (q (q (w 0x235a056c11703da 0x92208cca330232 0x4c4092c171035a 0x5842db891d02a2) (w 0x45c17080ad0232 0x26cc1c28a3d0456 0x10c01f88d71466 0x5fe01f82e08233)) (q (w 0x20e43b4861b0099 0x3d40358a7507c6 0x1e454688270202 0x7d42b3849d02b2) (w 0x1254649404d87b6 0x37407483b1033e 0x1214078817101de 0x1ac02688ac80d7)))) (q (q (q (w 0x10c0a88a3d07b6 0x5fc0b085b7123a 0x46447d856703ea 0x26cc1c2805911ae) (w 0xfc519822b147a 0xfc4d983230086 0x13606188c0807f 0x63c4358049039d)) (q (w 0x1344de8bab0dbe 0x10c46089c51386 0x12601f822b139a 0x87a01ac1a30069) (w 0x5dc28180dd01d2 0x16942db890902a2 0x14740448035157a 0x31a01ac8e71386))) (q (q (w 0x1eac12981070342 0x4ac087828f0f4e 0x3940148275068a 0xf8c41c81411056) (w 0x21ac43981cf15be 0x26f45d586df031e 0x23044e489c5006a 0x10c4e188e70ace)) (q (w 0x27344ce80590092 0xfc2c5822b007e 0x4fc1db4029822a 0x16dc209403583ca) (w 0x4dc30e8035116a 0x7fc05081cf0226 0x13c0f281ab02aa 0xfe1d3800d01b2))))) (q (q (q (q (w 0x1674371855502c5 0x2a6441587530e3e 0xe4436f886910e6 0xfc45988b50b6e) (w 0x1261d38155001a 0xbc10281ff027d 0x1360fc80d2805f 0x2260da81bb033e)) (q (w 0x1260e7802f0091 0x234433b85a90131 0xb4c03b86ff053a 0x2a044208a990112) (w 0xd141aa834b1126 0x2db45c4886b10d2 0x22d40e188c70dbe 0x1b942b68155070e))) (q (q (w 0x234c01f88b30092 0xe9c02c88c902ae 0x58a01fc043001a 0xdf42aa871f0dc6) (w 0x2a644158205030a 0x1b7c43488731a7e 0x11dc19389070b6e 0x64c4dd4049874e)) (q (w 0x1de08580e319c2 0x2860ff85e90069 0x1360cf80f30099 0x30e0148327007d) (w 0x124061802f1369 0xfc2bb8029007e 0x275c44f402f8052 0x21cc1be882b01ce)))) (q (q (q (w 0x70c4d186df1aaa 0x241c47285b703ca 0x16dc0b34049864e 0x12419389af120e) (w 0x286050804e8093 0x59a061c0490332 0x31e4d78afd0b4a 0x143c0638077033d)) (q (w 0x1de26386fb0306 0x4fc066823f033d 0x6d404c83b7135a 0x125424c88411532) (w 0x16a41a283550696 0x21a46ae889f0b4a 0x2e240b38b6d18b6 0x26bc03b89a30dbe))) (q (q (w 0x7c42b683271356 0x16402480a10186 0xbc2bb8043098e 0x862017c029007e) (w 0x6d4026403f81b2 0x3401782628093 0x15542fe402f8052 0x2a6404f871f0282)) (q (w 0x21ac43481cf14ea 0x231c36f81c707b6 0x342db83910386 0x10c1d3815700b2) (w 0x159c07688b2809b 0x29d404f813d0aaa 0x63c43581cf15be 0x70c46386df07b6)))))) (q (q (q (q (q (w 0xe9c0ab804d116a 0x10c014802f001a 0xe9c0aa404d864e 0x26d40e3890680ef) (w 0x17f438f40c380b2 0x15541be8a751532 0x3764102886b10d2 0x26ac04f8bc10dbe)) (q (w 0x7a42db81c30086 0x1de03b80c3120e 0x10c4d5818f0081 0x13403b811d136a) (w 0x144017c029005e 0xbc4d48029001a 0xbc193805a805f 0xbc4d38029074e))) (q (q (w 0x7040fc846a805f 0x364027815b029a 0x5f42aa85651432 0x4cc1c8821519ca) (w 0x3446b81e90b6e 0x1b2020c04303ca 0x177c35382770146 0x67c0c58d1d02ba)) (q (w 0x4c429d81ff0136 0x70c0508035004e 0x340f28041123a 0x9e2f48a591466) (w 0xd61ec84330a55 0x10633b8a850a55 0x235c0f88cc719c9 0x324a026c56d001a)))) (q (q (q (w 0x125424e88ad0c42 0x33404c8a4680a3 0x27b402685a50b52 0x15b45038041149a) (w 0x1b9400688d703e2 0x210454c8043147a 0x23441283550696 0x6d40248051044a)) (q (w 0x131c00688d70dca 0x34740ee4041940e 0x169445680b502e6 0x2ebc1cc8495093a) (w 0xd1404380b3011a 0x1b940e18a070082 0x235c0f880630bd2 0x9c47d856d001a))) (q (q (w 0xd6a020ca591466 0x15b41f08677193e 0x291c68e81d4809b 0x2bdc09f8b63047e) (w 0x19e41a28879076e 0x346437f87030b4a 0x209c441862d19d6 0x201c24a84971532)) (q (w 0x250445687ff15be 0x14ec1ed8079072a 0x29402681c3140e 0x7c42b680411432) (w 0x17a401388fb00c6 0x3446b8a4d13da 0x28cc52c8a3d0dca 0xbc51289b30086))))) (q (q (q (q (w 0x66c01440278052 0x28f2013cb7b004e 0x2ba014c0430ae2 0xa6c11884350f46) (w 0x11424e88150c7a 0x281c1d483fb0b0a 0x156c2b582110386 0x184402c85af09e6)) (q (w 0xe1447d81f5149a 0x9c48e8145139a 0xa448e8145034a 0xe140d588fb03ea) (w 0xbe0138025139a 0xc341d1812b0111 0xcf424a88ad01e2 0x281c6ad88250bfe))) (q (q (w 0x7d41c2802f0386 0x6ac01288fb139a 0xbe01385af023e 0x13cc50c8325019d) (w 0xbc46b4041804e 0x73c1c98041004a 0xcf403f402f804e 0x10c0e18a0702a6)) (q (w 0x23ec2b682348083 0x223c011882b0082 0x9c2d78acf064a 0x9c416c80d68047) (w 0x1a4435838b1502 0x1b7c64681d10416 0x9c2d789c9139a 0x106372861100b2)))) (q (q (q (w 0xe4c46b80231431 0xa40178041064a 0xc8c1164023804e 0x1d405b40238046) (w 0x161c4d940238046 0x32a014c023004e 0x36ec16c801d0ff2 0x29f4420882b08a2)) (q (w 0x199c3458a8104e2 0x21ac434887306fe 0x184436f8c8d0416 0x1644d586e50b5e) (w 0x13cc31d401d8086 0x267400e8072805f 0x8c01380291366 0x944e7401d96f6))) (q (q (w 0x44446b4023939a 0x1060588a588053 0xd72022c0df1365 0x4d40d285550fda) (w 0x4740f8837d123a 0x23ec0058753040a 0x27c01281ab0092 0x3401484f30082)) (q (w 0x13cc0e185390086 0x2e013801d001a 0x11c646800510d1 0x235c0e188c70dbe) (w 0x16400683a70b5e 0xccc1aa8362800b 0x2a1c6728db30626 0x7c42b680eb0c4a))))))) (q (q (w 0x35da023c6e50b5e 0x7e429c804d8d96 0x13c06c81c3007e 0x293451e804711f6) (w 0x164002813b064e 0x2c013800d09e6 0x132002c043003a 0x13c06c803f03f2)) (q (w 0x154472403f8086 0x26cc00e8027074e 0x140e18539007e 0x9c00e800d09e6) (w 0x15dc50c40058016 0x7400683930052 0x5c005004e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,120960776315013),(1,9150553451588481908760),(2,1117015867185422433),(3,8120885333),(4,59489890207579233004888689874076631056),(5,1117015861414035553),(6,1581209),(7,140204712845502),(8,9335169517714511937656),(9,17114497145),(10,117661972242497),(11,1013428127551135879),(12,1148513573162688665),(13,1148541614333042833),(14,123158188253281),(15,9335016388171966111808),(16,12101528036446701166660),(17,9150544432842005995584),(18,139102516093015),(19,15033426006),(20,1116976278793805848),(21,4612122917624860868640),(22,11745419399),(23,116556353429558),(24,7859029134062751219859),(25,17114521721),(26,37782658546666146003230752),(27,123709353599129),(28,5679688767733557450794167292837908),(29,231),(30,59485508650031222471748629415198269506),(31,972894630923739293),(32,138555109851260),(33,229),(34,136353804156982),(36,14295728262),(37,15385147557460805148701),(38,68916741670850389290942596),(41,140202833617041),(43,37782510954693659789369373),(44,67),(46,69277353427009),(47,2150158273491347520844867620093956),(48,15101280465),(50,954846692007141400),(53,3225281981972705151997599570993181),(55,62642425194490364008899626688917717017),(56,2089153),(57,835638),(61,16643530777),(62,9408798831734212993169),(64,4612231000715570683929),(65,140752589611221),(66,117661972283477),(67,12953559214),(69,140750441922705),(71,337595667390338949058373286374939644108822),(72,126035128835749417312296977),(73,9335160511064878801074),(74,711654509541597217),(75,14295646341),(78,123708011675823),(82,9150287705672744869909),(83,5030577371623336987376149026447433),(84,59485508650031222213458178638443257922),(85,136353669906519),(86,614083245041319658533100724257),(88,138552827412601),(91,16643981414),(93,12953559213),(94,105563317805121),(95,9408979024651468054648),(96,139103322087612),(98,562187680785279731698582797595732456235033),(100,940910601333812422490526023745),(104,1153061709319946445),(105,12617810068),(106,140202833617053),(109,76473708689116732172460152),(111,117656066662454),(112,9335065933273747882199),(116,10268876933),(120,10268844169),(123,9335016339795132284992),(124,4612122917624860639254),(125,136352327991320),(126,1139547060267655288),(127,125352446558273),(129,136353669955668),(130,1117015861346697302),(132,116553870213144),(134,136353803845696),(137,1532083),(139,10537345173),(141,84122639433782),(143,14295441557),(144,9150598488684133294200),(145,1116976830227611732),(146,84122707067026),(147,118211795779737),(148,15033171992),(149,16980091054),(151,1148557009711120599),(155,12483674284),(156,12987070831177366765599),(161,8215247431306696700396243467370527),(163,140204712845471),(164,10268778631),(165,87421443301508),(170,4295409688),(171,125351036977176),(172,12986944727637813633041),(178,314474552489441283485173227542),(181,117109935079577),(182,1013416028762390664),(183,9150553418602596302968),(195,16577429652),(196,118761685459091),(198,1148538315798208669),(200,138552828133500),(202,77380661434346623454306462),(203,1148539963522310316),(205,2072769),(206,1148557008099860628),(207,9798992004),(211,9408965512752537133215),(212,14430150809),(213,16980287645),(214,10268778629),(215,118757524668549),(216,117110606282905),(217,123153423269913),(220,1135037413527888044),(222,1013419875374792728),(223,140204712829133),(225,201),(226,84122438541446),(228,4612231009513341788189),(229,12885737536),(230,16845865108),(231,16912449560),(233,123709756711065),(235,1013430876733325465),(236,140204712845519),(237,105563317805080),(240,15385147562959034818628),(242,12953559197),(243,1153027619291512989),(245,15101075615),(249,33551455035463848864268334),(251,12617719955),(254,12986944720490987782175),(255,1417381),(256,12617719941),(257,118757793144968),(259,1153052362329948346),(260,1450159),(262,15436906723),(265,160531650748437),(267,8301746470084439105566),(269,123153423269943),(270,1450149),(272,16912449656),(273,8302003223645469179968),(276,12101519016052702519301),(283,9408956492908697215096),(286,1117010369560412188),(288,6937198167393267421107041014636569),(290,117661972242457),(292,84122438541444),(295,141302344679488),(299,25942836127355921462632722268036149248402267545620),(310,14020088501504192159789),(311,1603336999258169389),(315,14631420108),(325,9150301217023463555192),(328,1612345298225864751),(329,86441664311034065799340054),(330,9445795929614452129967),(331,1648378493358686257),(335,139103322218702),(336,9445872500154771898583),(337,9445746396616225120463),(338,4685936919365754150934),(339,3579060206902842753046),(368,16643981384),(394,1135037413527748797),(397,711652309847171095),(399,139103321989175),(414,12986944728737325260817),(422,14020088513049668362285),(427,8744747601617900642452),(457,712789),(458,102762421323924269040902169),(459,125352446558233),(463,12618036868862106591305),(468,846825948168123464490605592598),(474,4665484109443757495728421985124487),(481,9150598491986426708088),(482,139104932864215),(492,13134644785966536564809),(510,1117010369560707136),(513,109959283539993),(525,115154243088435036375621705),(536,139646433435673),(538,15053020595190753755202),(545,14093884496544365289527),(547,136347495440409),(577,117655865049153),(578,1450129),(579,84122707067025),(610,14362280022),(627,86867257270295),(628,12618523262569866256457),(636,1540298698364862486),(675,4686036011201939824671),(679,12885893145),(689,136352327729177),(695,136354743484481),(709,136352327270425),(712,136904298913945),(743,14362001472),(756,1581233),(779,77380624270623805621510302),(788,972885831676231813),(801,314473645684251962642765398038),(840,1648386740299874350),(970,3547417),(975,3547421),(977,3547423),(980,3219749),(982,3350821),(1003,3547457),(1013,3514697),(1018,1878068121400131634),(1033,3514711),(1045,3514721),(1053,3449189),(1056,3383655),(1070,118757524684933),(1191,14021128846212858519629),(1263,31133566520765789206003734),(1275,13208364209366475923529),(1338,3416421),(1342,3383639),(1344,3416445),(1352,77380587570808037050065044),(1354,309517654471344368206515503124),(1356,3383679),(1370,3137657),(1380,29319919505397767626555414),(1389,2941271),(1409,14093884498192558989367),(1424,262470492037476332793191841836),(1458,118757524668551),(1469,249),(1471,3449175),(1476,4612231007313512865809),(1545,564566552341255224669725327508),(1551,1139548160517742812),(1581,544988887400448032),(1591,309521886043794948980335935524),(1600,4464575988282216226838),(1622,38388006873161902521286687),(1628,314474552120375782775898505247),(1639,14093884498192089227295),(1640,1134992872366907446),(1665,7674638254518985359493),(1679,1720444884831576111),(1682,1153035865628205165),(1719,314474552120465838824252162068),(1723,68916741670855888258367620),(1761,1067478469435760772),(1765,1603338098971279396),(1772,544988887534764064),(1779,12886147193),(1795,9335065929974743072916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720930 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x11e006806511ad 0x4ec19381651431 0xbc4d9404f8b5e 0x140058047009e) (w 0x165bd801d004e 0x26a4002821b1465 0x712002cb7b000a 0x45c101818916ca)) (q (w 0x765bd8a3c8017 0x5d40bd81ad0295 0x10c07f8156804f 0x10c00e8043072e) (w 0x9dc00b819e803b 0xa84060820103ee 0x92200bc5190ea2 0x624017c17910ba))) (q (q (w 0xa52023c51902a2 0x1d4414f870b094e 0x82406d804f8256 0x14641e280170256) (w 0x1a043718c1e80a3 0xa8c2d282770e3e 0x82454c804f01c2 0x2ec30b404f90d2)) (q (w 0x342c889cc80ab 0x79404e81e680b7 0x1bfa031c5e90eba 0x196372871d1a4a) (w 0x2a034c12111ad 0x76c034400b8a32 0x2f422340698016 0x1403180690016)))) (q (q (q (w 0x1403180690b16 0x13e02786de8017 0x241c150812b0712 0x76c1928519002e) (w 0x1a60028751074e 0x14034805111ad 0x49c3148d7680a3 0x2694036c4c700d3)) (q (w 0x23944d181c90236 0x76c19285190386 0x1d602181cf074e 0x1464091806d1431) (w 0x1eb4109406d8086 0xf641378257086a 0x1de1a786111b96 0x2a543d4826b0425))) (q (q (w 0x19dc1ec885118de 0x16f403b81f3052e 0x2c0c2218d1f0b8a 0x1e7c54c883b075a) (w 0x221443d88810fae 0x1b42b983db0192 0x78c1c4834f037a 0x247447d89b30386)) (q (w 0x1403a88d7149a 0x1b9402c801d0016 0x4aa028c051039e 0x146400b82a1009e) (w 0x85c18f83911182 0x5e00281cf049e 0x26fc263811f00d1 0x70c47389bd0392))))) (q (q (q (q (w 0x13e021800d0a32 0x14034c75d0105 0x70c463406d83b6 0x1b446481c900eb) (w 0x1400b804f1166 0x16c46b401782aa 0x2c0028051002e 0x66c4da4017803a)) (q (w 0x2692027c54f064e 0x142a7875d0106 0xdf40324051864e 0x12cc5408a990772) (w 0x268c4358869068a 0x15cc0e486df0102 0x1d742f4804f00a2 0x74002854f11ca))) (q (q (w 0x1a44e6404f864e 0x14600289b30646 0xf040b682af010d 0xe40b4808b00ce) (w 0x281c1ca88090f2a 0x88c05285730386 0x1d742f48a5900a2 0xc8c09989cd01fa)) (q (w 0x77c0af80051366 0x13c48e800b11f6 0x2e00e800b002e 0x140f580471bcd) (w 0x5c2b188d6802f 0x14005804703d6 0x2894241810c8017 0x37a005cb7b0016)))) (q (q (q (w 0x5e2798907199e 0x9e292811f004d 0x2a4400081c31b85 0x14943a880111c0e) (w 0x102000c043023e 0x4627985f101ee 0xe645a800d1211 0x106459800d11cd)) (q (w 0x200ac0150155 0x5a023c4f3004a 0x5e0058325156a 0x12ec59083f709f9) (w 0x2dfc0eb8293069a 0x15d40c087a31502 0x222c44685550ac2 0x32b465c86431122))) (q (q (w 0x170c0a28ccf03c6 0x6f448e8385069e 0x5c52689b311f6 0xdc02381cf0dca) (w 0x164002801d004e 0x70c1d3807b01f6 0x2c27980150016 0x151c01c401596f6)) (q (w 0x11e0028027002f 0x11c6f381eb002d 0x235a00bc155000a 0x42023c9cd001a) (w 0x4240028047002e 0x88200bc047000e 0x46008802301fa 0x268c2e18c8100e5)))))) (q (q (q (q (q (w 0x7ac0e184e7120e 0x11e00283270a9e 0x8a41ec805f0fe9 0x20dc18582310096) (w 0x277c152880d0fc6 0x18441fd8241018a 0x7437284f3000a 0x170c503813b149a)) (q (w 0x247402a80b70016 0x7ac2f481c311f6 0x26cc4e6875d00c6 0x1438b8011008e) (w 0x2c00a801700b2 0x24740528d6e8023 0x8f427382451432 0xff40c8806303d6))) (q (q (w 0x5c0af8011003e 0x1400584f30be2 0x6ba002cb7b002a 0x624017816f01d2) (w 0x10c1cb81568017 0x56021856e8023 0x296a00bc00500b9 0x17400284c5017e)) (q (w 0x16c4047401d800a 0x6ac094809511f6 0x11448e8001028a 0x742798029004a) (w 0x600281cf002a 0xe00b80030989 0x296c0ce81bf046d 0x804026401d800a)))) (q (q (q (w 0xed200fc0430362 0x4dc05c802d034e 0x53c0a4811303fe 0x1240d8818701a6) (w 0x94091801c805b 0x135400080030052 0xe4c02e4001839e 0xe00280010206)) (q (w 0x1ca413b81950125 0x3c39c81d901a2 0x8341d386d7025e 0x140218a5b0c5e) (w 0x2140018a5b028e 0x140e780010206 0x340c0b7400180f6 0x45c3008171092a))) (q (q (w 0x5440354003815a 0x19e420d826c801f 0x216414882b90d22 0xe0c0a183ad0f7a) (w 0x7d4300800f123a 0x3c400188fb069e 0x840ac88ad090a 0x1f543f288271086)) (q (w 0x40c2b283db03c2 0x1640e18a070352 0x235c52680150002 0x1400b89b3144a) (w 0x41428c800a8007 0x5c46b8a250006 0xe7a001c07b000a 0x227a005c0a9007a))))) (q (q (q (q (w 0x16401e807d067a 0x3e0028907136e 0x7b409c81fd0151 0x268c1ec800f000a) (w 0x29d4420882b0386 0x1b7c435886910e6 0x184402c80370252 0x5400381030002)) (q (w 0xc941d380bd0006 0x2a44d1400f800a 0x2a04420894f0386 0x21ac43485ad14ea) (w 0x1b7c0158c5b1bb2 0x1402c81f50ada 0x17042748c12802f 0x21041ec80a908e6))) (q (q (w 0x21a453a804b14fa 0x70c4d186df10d6 0x14940e98027120e 0x239466880170252) (w 0xc9405e811b001e 0x1bec3088059074e 0x5400381030002 0x1ec00280430006)) (q (w 0xa240dc8356800f 0x13f2007c043062a 0x181c25d88130b4a 0x27dc1e18c131092) (w 0x296c3a286890d2a 0x10c50383fb00c2 0x100402b4017800a 0x734016401d8b5a)))) (q (q (q (w 0x45c01881248043 0x2b242d281968053 0x1f405388ad03f6 0x63400c83a104aa) (w 0xa2c04b800514b6 0x235c5038029025a 0x874089816a8033 0x18400b86b1040e)) (q (w 0x235c0e98a5b0e8a 0x2b6c0544017800a 0x3e415380350752 0x18440a281ed0b62) (w 0xb60028a0709e6 0x13e4456812d090d 0x204c415870302b2 0x2a442188491502))) (q (q (w 0x740fa802b006a 0x8447d83450ada 0x164016891d0032 0x18bc27980010c22) (w 0xfec00a89b314b6 0x47c00181c3140e 0x66002800711ae 0x3c48e8145002d)) (q (w 0x4a42928027003e 0x1bec308811f0032 0x235c4d980030002 0x600a80070386) (w 0xc00083930205 0x1ca000c07b000a 0x2da001c001064a 0x65bd80030002))))))) (q (q (q (q (w 0x3446d843114b5 0xe002800113a2 0x1e00081c31379 0xfa007c00d00e9) (w 0x5600681c30a72 0x1c00781c30805 0xe2007c2e1000f 0x320409681450052)) (q (w 0x271c30883d9007a 0xcc2e788c10076 0x10c0028001138a 0x8c4ce80590a9e) (w 0x21044358a750b9e 0xcc00086df10d2 0x125c00540178006 0x14308800907b2))) (q (q (w 0x271401985cf0396 0x2e242a780430002 0x21043f5801711ce 0x21a44398a7514fa) (w 0x267401186df10d6 0xc01985cf00b2 0x2600180710002 0x24005c0711399)) (q (w 0x40c00780030002 0x17046404009800a 0x12c4e3800f8152 0x242401d8091028a) (w 0xdc01380411142 0x21046f3815f0036 0x8c36f886b10d2 0x1644e1899d138a)))) (q (q (q (w 0x400180330b9e 0x5200bc043000a 0x4a200ac00301aa 0x24400740198366) (w 0x224c468831b0096 0x55c0aa80410072 0x3e021800500b2 0x44193806f1359)) (q (w 0x21ac4348841001e 0x14c0f5803b0dbe 0xcc2e780590032 0x14001800d0002) (w 0x1c00b80b1002a 0x401985cf004a 0x1400481030006 0x1600180010016))) (w 0x135400980010015 0x5bd80050006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h20 h28 h44 h58 h59 h64 h80 h91 h116 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4107,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1782,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z181,Z3876,Z181,Z181⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R u120 Z2793 120)⟩,⟨⟨Z477,Z3962,Z477,Z477⟩,(R (R Z1337 u92 92) u122 122),Z2217,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z621,Z4035,Z621,Z621⟩,Z1558,Z2361,Z3390⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3752,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,Z4125,Z924,Z924⟩,(R (R Z1842 u44 44) u52 52),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z290,Z3903,Z290,Z290⟩,(R u85 Z1156 85),(R Z2035 u56 56),(R u120 Z2889 120)⟩,⟨⟨Z502,Z3980,Z502,Z502⟩,(R u28 Z1398 28),Z2260,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z672,(R Z4052 u91 91),Z672,Z672⟩,Z1599,Z2380,Z3463⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,Z4147,Z1027,Z1027⟩,(R u101 Z1895 101),(R u116 Z2675 116)⟩,⟨⟨(R Z352 u69 69),Z3925,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1216,(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨⟨Z529,Z3997,Z529,Z529⟩,(R u85 Z1488 85),(R u37 Z2290 37),Z3296⟩,⟨⟨Z722,Z4069,Z722,Z722⟩,(R (R Z1658 u80 80) u92 92),Z2400,Z3563⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3835,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1068 85),(R u101 Z1933 101),(R u116 Z2693 116)⟩,⟨⟨(R u65 Z434 65),(R Z3943 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1251 57),(R (R Z2143 u44 44) u58 58),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z566,(R (R Z4018 u20 20) u91 91),Z566,Z566⟩,Z1533,Z2339,Z3318⟩,⟨⟨Z779,Z4086,Z779,Z779⟩,Z1729,Z2424,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3715,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4112,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1791,(R Z2484 u80 80)⟩,⟨⟨Z187,Z3881,Z187,Z187⟩,(R u85 Z1111 85),(R u101 Z1987 101),Z2806⟩,⟨⟨Z486,Z3966,Z486,Z486⟩,(R u28 Z1342 28),Z2221,Z3200⟩,⟨⟨Z645,Z4039,Z645,Z645⟩,Z1563,Z2367,Z3424⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,Z4132,Z932,Z932⟩,(R u116 Z1850 116),(R u116 Z2583 116)⟩,⟨⟨Z300,Z3909,Z300,Z300⟩,(R u85 Z1166 85),Z2046,(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨Z507,Z3984,Z507,Z507⟩,(R u28 Z1406 28),Z2264,Z3257⟩,⟨⟨Z683,(R Z4056 u91 91),Z683,Z683⟩,Z1609,Z2385,Z3489⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3791,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1036 u92 92),Z4152,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 (R Z1904 u69 69) 101),(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨Z385,Z3929,Z385,Z385⟩,Z1220,(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨⟨Z533,Z4002,Z533,Z533⟩,Z1507,(R u101 Z2311 101),Z3300⟩,⟨⟨Z736,Z4073,Z736,Z736⟩,(R u37 (R u1 Z1677 1) 37),Z2408,Z3591⟩⟩,⟨⟨⟨Z146,Z3858,Z146,Z146⟩,Z1076,(R u101 Z1937 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z446 65),Z3947,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1280 121),(R Z2164 u122 122),(R u57 Z3112 57)⟩,⟨⟨(R Z587 u44 44),(R Z4022 u20 20),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1539,Z2343,Z3325⟩,⟨⟨Z784,Z4092,Z784,Z784⟩,Z1749,Z2428,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z900,Z4116,Z900,Z900⟩,Z1811,(R u57 Z2490 57)⟩,⟨⟨Z262,Z3886,Z262,Z262⟩,(R u21 Z1130 21),(R u101 Z1998 101),(R Z2830 u56 56)⟩,⟨⟨Z492,Z3970,Z492,Z492⟩,(R u28 Z1347 28),Z2252,(R Z3207 u122 122)⟩,⟨⟨Z656,Z4043,Z656,Z656⟩,Z1572,Z2371,Z3432⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3769,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z956,Z4136,Z956,Z956⟩,(R u37 Z1879 37),Z2606⟩,⟨⟨Z331,Z3917,Z331,Z331⟩,(R u85 Z1170 85),(R u120 Z2053 120),(R u120 Z2909 120)⟩,⟨⟨Z516,Z3988,Z516,Z516⟩,Z1447,Z2268,Z3261⟩,⟨⟨Z697,(R Z4060 u91 91),Z697,Z697⟩,Z1636,Z2389,Z3505⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3820,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1050 21),Z4158,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u37 Z1908 37),(R u120 (R u116 Z2685 116) 120)⟩,⟨⟨(R Z403 u80 80),Z3933,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u120 Z1224 120),(R u121 Z2109 121),(R u121 Z3027 121)⟩,⟨⟨Z545,Z4007,Z545,Z545⟩,Z1518,(R u101 Z2322 101),(R u120 Z3304 120)⟩,⟨⟨Z762,Z4078,Z762,Z762⟩,(R u101 (R u65 Z1703 65) 101),Z2413,Z3611⟩⟩,⟨⟨⟨Z159,Z3862,Z159,Z159⟩,(R u21 Z1081 21),(R u101 Z1941 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z460,Z3951,Z460,Z460⟩,(R u28 Z1300 28),(R Z2169 u122 122),(R u121 Z3137 121)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4026 u20 20),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1543,Z2347,Z3331⟩,⟨⟨Z790,Z4099,Z790,Z790⟩,Z1761,Z2435,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z904 u20 20),Z4121,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1818,Z2547⟩,⟨⟨Z285,Z3899,Z285,Z285⟩,(R u21 Z1140 21),Z2022,(R u120 Z2842 120)⟩,⟨⟨Z498,Z3975,Z498,Z498⟩,Z1358,Z2256,Z3231⟩,⟨⟨(R Z668 u69 69),Z4048,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1587,Z2376,Z3449⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z972,Z4141,Z972,Z972⟩,(R u101 Z1890 101),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z343,Z3921,Z343,Z343⟩,(R (R Z1205 u20 20) u56 56),Z2059,(R u57 Z2926 57)⟩,⟨⟨Z521,Z3993,Z521,Z521⟩,Z1470,Z2274,(R u120 Z3292 120)⟩,⟨⟨(R Z718 u80 80),Z4065,(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z1654 u92 92),Z2394,Z3524⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3824,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1062 85),Z4165,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1913 37),(R u116 Z2689 116)⟩,⟨⟨(R u1 Z408 1),Z3938,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1228 120),(R (R Z2138 u44 44) u58 58),(R u121 Z3039 121)⟩,⟨⟨(R Z561 u91 91),Z4013,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1527,Z2332,(R u120 Z3308 120)⟩,⟨⟨(R Z773 u80 80),Z4082,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1724,Z2417,Z3620⟩⟩,⟨⟨⟨Z175,Z3868,Z175,Z175⟩,(R u21 Z1086 21),(R u37 Z1961 37),Z2771⟩,⟨⟨Z470,Z3956,Z470,Z470⟩,Z1320,(R (R Z2194 u44 44) u59 59),Z3155⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4031 u20 20),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1550,Z2354,Z3349⟩,⟨⟨Z796,Z4103,Z796,Z796⟩,Z1771,(R Z2457 u44 44),Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4108,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1785,Z2472⟩,⟨⟨Z182,Z3878,Z182,Z182⟩,(R u85 Z1108 85),(R u37 Z1974 37),(R u120 Z2794 120)⟩,⟨⟨Z478,(R Z3963 u20 20),Z478,Z478⟩,(R (R Z1338 u92 92) u122 122),Z2218,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z622,Z4036,Z622,Z622⟩,Z1559,Z2362,Z3412⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,Z4128,Z926,Z926⟩,(R (R Z1843 u44 44) u52 52),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z293,Z3904,Z293,Z293⟩,(R u85 Z1157 85),Z2042,(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨Z503,(R Z3981 u20 20),Z503,Z503⟩,(R u28 Z1400 28),Z2261,(R Z3237 u59 59)⟩,⟨⟨Z674,(R Z4053 u91 91),Z674,Z674⟩,(R Z1600 u91 91),Z2381,Z3467⟩⟩,⟨⟨⟨Z87,Z3786,Z87,Z87⟩,⟨(R u116 Z1028 116),Z4148,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u101 Z1896 101),(R u116 Z2677 116)⟩,⟨⟨Z353,Z3926,Z353,Z353⟩,(R u120 Z1217 120),(R u57 Z2076 57),(R u121 Z2939 121)⟩,⟨⟨Z530,Z3998,Z530,Z530⟩,Z1496,Z2299,Z3297⟩,⟨⟨(R Z723 u80 80),Z4070,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1659,Z2401,Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3837,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1069 85),(R u101 Z1934 101),Z2700⟩,⟨⟨(R u65 Z437 65),Z3944,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1256,Z2156,Z3105⟩,⟨⟨(R u28 Z568 28),(R Z4019 u20 20),(R u28 Z568 28),(R u28 Z568 28)⟩,Z1536,Z2340,Z3319⟩,⟨⟨Z780,Z4087,Z780,Z780⟩,Z1732,Z2425,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4113,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1796,(R Z2485 u80 80)⟩,⟨⟨Z189,Z3882,Z189,Z189⟩,(R u85 Z1112 85),(R u101 Z1988 101),Z2823⟩,⟨⟨Z488,Z3967,Z488,Z488⟩,(R u28 Z1343 28),Z2222,Z3204⟩,⟨⟨Z647,Z4040,Z647,Z647⟩,Z1566,Z2368,Z3425⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,Z4133,Z934,Z934⟩,(R u116 Z1858 116),Z2586⟩,⟨⟨Z308,Z3913,Z308,Z308⟩,(R u85 Z1167 85),(R u120 Z2047 120),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨Z510,(R Z3985 u91 91),Z510,Z510⟩,(R u28 Z1407 28),Z2265,Z3258⟩,⟨⟨Z694,(R Z4057 u91 91),Z694,Z694⟩,(R u28 Z1618 28),Z2386,Z3495⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3810,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 Z1044 21),Z4153,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1905,(R u116 Z2682 116)⟩,⟨⟨Z386,Z3930,Z386,Z386⟩,(R u120 Z1221 120),(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨⟨Z539,Z4003,Z539,Z539⟩,Z1510,(R u101 Z2313 101),(R u120 Z3301 120)⟩,⟨⟨Z747,Z4074,Z747,Z747⟩,(R u37 (R u1 Z1678 1) 37),Z2409,Z3598⟩⟩,⟨⟨⟨Z148,Z3859,Z148,Z148⟩,(R u21 Z1077 21),(R u101 Z1938 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z447 65),Z3948,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,(R Z2166 u122 122),(R u57 Z3117 57)⟩,⟨⟨Z593,(R Z4023 u20 20),Z593,Z593⟩,Z1540,Z2344,Z3327⟩,⟨⟨Z786,Z4094,Z786,Z786⟩,Z1752,Z2429,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z901,Z4117,Z901,Z901⟩,Z1812,Z2511⟩,⟨⟨Z264,Z3895,Z264,Z264⟩,(R u21 Z1131 21),(R u101 Z2000 101),(R u120 Z2837 120)⟩,⟨⟨Z495,Z3971,Z495,Z495⟩,(R u28 Z1349 28),Z2253,(R Z3209 u122 122)⟩,⟨⟨Z657,Z4044,Z657,Z657⟩,Z1574,Z2372,Z3433⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z957 u20 20),Z4138,(R Z957 u20 20),(R Z957 u20 20)⟩,(R u37 Z1882 37),Z2607⟩,⟨⟨Z333,Z3918,Z333,Z333⟩,(R u85 Z1171 85),(R u120 Z2054 120),(R u57 Z2923 57)⟩,⟨⟨Z518,Z3989,Z518,Z518⟩,(R u21 Z1449 21),Z2269,Z3262⟩,⟨⟨Z705,(R Z4062 u91 91),Z705,Z705⟩,Z1641,Z2390,Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3821,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4159,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 Z1910 37),(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨(R Z404 u80 80),Z3934,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1225,Z2112,(R u121 Z3028 121)⟩,⟨⟨Z547,Z4008,Z547,Z547⟩,Z1519,Z2325,(R u120 Z3305 120)⟩,⟨⟨Z764,Z4079,Z764,Z764⟩,(R u101 (R u65 Z1704 65) 101),Z2414,Z3613⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3863,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1082 21),Z1958,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z463,Z3952,Z463,Z463⟩,Z1305,Z2170,(R u121 Z3138 121)⟩,⟨⟨(R Z613 u80 80),(R Z4027 u20 20),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1544,Z2348,Z3333⟩,⟨⟨Z792,Z4100,Z792,Z792⟩,Z1762,Z2437,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z920,Z4122,Z920,Z920⟩,Z1819,Z2548⟩,⟨⟨Z287,(R Z3900 u20 20),Z287,Z287⟩,(R u21 Z1142 21),Z2024,Z2850⟩,⟨⟨Z499,Z3976,Z499,Z499⟩,(R Z1367 u59 59),Z2257,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4049,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1588,Z2377,Z3451⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z983 u91 91),Z4143,(R Z983 u91 91),(R Z983 u91 91)⟩,(R u101 Z1891 101),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z344,(R Z3922 u20 20),Z344,Z344⟩,Z1213,Z2064,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z522,Z3994,Z522,Z522⟩,(R u85 Z1475 85),Z2275,Z3293⟩,⟨⟨(R Z719 u80 80),Z4066,(R Z719 u80 80),(R Z719 u80 80)⟩,(R (R Z1655 u80 80) u92 92),Z2395,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1064 85),Z4166,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u37 Z1915 37),(R u120 (R u116 Z2690 116) 120)⟩,⟨⟨(R u1 Z411 1),Z3939,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1239 57),(R (R Z2140 u44 44) u58 58),(R Z3050 u91 91)⟩,⟨⟨(R Z563 u91 91),Z4014,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1529,Z2333,Z3309⟩,⟨⟨(R Z774 u80 80),Z4083,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1726,Z2418,Z3632⟩⟩,⟨⟨⟨Z176,Z3873,Z176,Z176⟩,(R u85 Z1103 85),(R u37 Z1962 37),(R Z2776 u56 56)⟩,⟨⟨Z472,Z3958,Z472,Z472⟩,Z1322,(R (R Z2195 u44 44) u59 59),Z3158⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4032 u20 20),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1551,Z2356,Z3352⟩,⟨⟨Z797,Z4104,Z797,Z797⟩,Z1773,(R (R Z2458 u44 44) u64 64),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3712,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4109,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1787,Z2475⟩,⟨⟨Z184,Z3879,Z184,Z184⟩,(R u85 Z1109 85),(R u101 Z1985 101),Z2797⟩,⟨⟨Z479,Z3964,Z479,Z479⟩,(R Z1339 u122 122),Z2219,(R Z3183 u58 58)⟩,⟨⟨(R Z643 u5 5),Z4037,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1560,Z2365,Z3415⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,Z4130,Z927,Z927⟩,(R (R Z1844 u44 44) u52 52),Z2577⟩,⟨⟨(R Z296 u69 69),Z3905,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1158 85),(R u120 Z2043 120),(R u120 Z2895 120)⟩,⟨⟨Z504,(R Z3982 u20 20),Z504,Z504⟩,(R u28 Z1401 28),Z2262,Z3247⟩,⟨⟨Z677,(R Z4054 u91 91),Z677,Z677⟩,(R Z1605 u91 91),Z2382,Z3470⟩⟩,⟨⟨⟨Z88,Z3787,Z88,Z88⟩,⟨(R u116 Z1031 116),Z4149,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u101 Z1898 101),(R u120 (R u116 Z2678 116) 120)⟩,⟨⟨Z366,Z3927,Z366,Z366⟩,(R u120 Z1218 120),(R u57 Z2080 57),(R u121 Z2940 121)⟩,⟨⟨Z531,Z4000,Z531,Z531⟩,Z1500,(R u101 Z2304 101),(R u120 Z3298 120)⟩,⟨⟨Z724,Z4071,Z724,Z724⟩,(R u37 (R u1 Z1666 1) 37),Z2402,Z3570⟩⟩,⟨⟨⟨Z139,Z3840,Z139,Z139⟩,(R u85 Z1073 85),(R u101 Z1935 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z441 65),(R Z3945 u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1268 121),Z2158,(R u57 Z3106 57)⟩,⟨⟨(R u28 Z577 28),(R Z4020 u20 20),(R u28 Z577 28),(R u28 Z577 28)⟩,Z1537,Z2341,Z3321⟩,⟨⟨Z781,Z4088,Z781,Z781⟩,Z1735,Z2426,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4114,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1800,(R Z2486 u80 80)⟩,⟨⟨Z190,Z3883,Z190,Z190⟩,Z1128,(R u101 Z1995 101),Z2824⟩,⟨⟨Z489,Z3968,Z489,Z489⟩,(R u28 Z1344 28),Z2250,(R Z3205 u122 122)⟩,⟨⟨Z648,Z4041,Z648,Z648⟩,Z1569,Z2369,Z3427⟩⟩,⟨⟨⟨Z61,Z3763,Z61,Z61⟩,⟨Z936,Z4134,Z936,Z936⟩,(R u116 Z1860 116),(R Z2592 u122 122)⟩,⟨⟨Z309,Z3915,Z309,Z309⟩,(R u85 Z1168 85),Z2048,(R u120 (R u116 Z2902 116) 120)⟩,⟨⟨Z512,(R Z3986 u91 91),Z512,Z512⟩,(R u28 Z1410 28),Z2266,Z3259⟩,⟨⟨Z695,(R Z4058 u91 91),Z695,Z695⟩,(R Z1630 u64 64),Z2387,Z3496⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3816,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1046 21),Z4156,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u37 Z1906 37),(R u116 Z2683 116)⟩,⟨⟨(R Z400 u80 80),Z3931,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1222,(R u121 Z2102 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z542,Z4004,Z542,Z542⟩,Z1515,(R u101 Z2317 101),Z3302⟩,⟨⟨Z749,Z4076,Z749,Z749⟩,(R u101 (R u65 Z1692 65) 101),Z2411,Z3608⟩⟩,⟨⟨⟨Z150,Z3860,Z150,Z150⟩,(R u21 Z1078 21),(R u101 Z1939 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z455,Z3949,Z455,Z455⟩,Z1294,(R Z2167 u122 122),(R u57 Z3118 57)⟩,⟨⟨Z600,(R Z4024 u20 20),Z600,Z600⟩,Z1541,Z2345,Z3328⟩,⟨⟨Z787,Z4097,Z787,Z787⟩,Z1753,Z2430,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z4118,Z902,Z902⟩,Z1813,Z2537⟩,⟨⟨(R Z270 u5 5),Z3896,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1132 21),Z2011,(R u120 Z2840 120)⟩,⟨⟨Z496,Z3972,Z496,Z496⟩,Z1353,Z2254,(R Z3210 u122 122)⟩,⟨⟨(R Z665 u69 69),Z4045,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1582,Z2373,Z3439⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z968,Z4139,Z968,Z968⟩,(R u37 (R Z1888 u5 5) 37),Z2613⟩,⟨⟨Z334,Z3919,Z334,Z334⟩,Z1180,(R u120 Z2056 120),(R u57 Z2924 57)⟩,⟨⟨Z519,Z3991,Z519,Z519⟩,(R u21 Z1452 21),Z2270,Z3263⟩,⟨⟨Z707,(R Z4063 u91 91),Z707,Z707⟩,Z1647,Z2391,Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3822,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1060 85),Z4160,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1911 37),(R u116 Z2687 116)⟩,⟨⟨(R Z405 u80 80),Z3935,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u120 Z1226 120),Z2117,(R u121 Z3036 121)⟩,⟨⟨Z551,Z4011,Z551,Z551⟩,Z1520,Z2329,Z3306⟩,⟨⟨(R Z771 u80 80),Z4080,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1712,Z2415,Z3615⟩⟩,⟨⟨⟨Z172,Z3864,Z172,Z172⟩,(R u21 Z1083 21),(R u37 Z1959 37),Z2753⟩,⟨⟨Z466,Z3953,Z466,Z466⟩,(R Z1313 u58 58),(R (R Z2191 u44 44) u59 59),(R u121 Z3143 121)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4028 u20 20),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1545,Z2349,Z3339⟩,⟨⟨Z793,Z4101,Z793,Z793⟩,Z1765,Z2444,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3739,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z921,Z4123,Z921,Z921⟩,(R (R Z1839 u44 44) u52 52),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z288,Z3901,Z288,Z288⟩,(R u21 Z1144 21),Z2029,Z2852⟩,⟨⟨Z500,Z3978,Z500,Z500⟩,(R u28 Z1395 28),Z2258,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z670 u69 69),(R Z4050 u91 91),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1589,Z2378,Z3454⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z988 u91 91),Z4145,(R Z988 u91 91),(R Z988 u91 91)⟩,(R u101 Z1892 101),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z346,Z3923,Z346,Z346⟩,Z1214,(R u57 Z2067 57),(R u121 Z2935 121)⟩,⟨⟨Z525,Z3995,Z525,Z525⟩,(R u85 Z1481 85),Z2276,Z3294⟩,⟨⟨(R Z720 u80 80),Z4067,(R Z720 u80 80),(R Z720 u80 80)⟩,(R Z1656 u80 80),Z2398,Z3550⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1065 85),Z4167,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1931,(R u120 (R u116 Z2691 116) 120)⟩,⟨⟨(R u1 Z414 1),Z3940,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1245 57),(R (R Z2141 u44 44) u58 58),Z3052⟩,⟨⟨(R Z564 u91 91),Z4016,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1530,Z2335,(R u120 Z3310 120)⟩,⟨⟨(R Z775 u80 80),Z4084,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1727,Z2420,Z3635⟩⟩,⟨⟨⟨Z178,Z3874,Z178,Z178⟩,(R u85 Z1105 85),(R u37 Z1969 37),(R Z2777 u56 56)⟩,⟨⟨Z474,Z3959,Z474,Z474⟩,Z1331,(R Z2196 u59 59),Z3166⟩,⟨⟨Z618,(R Z4033 u20 20),Z618,Z618⟩,Z1553,Z2358,Z3372⟩,⟨⟨Z798,Z4105,Z798,Z798⟩,Z1774,(R Z2459 u64 64),Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3713,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4111,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1788,Z2482⟩,⟨⟨Z185,Z3880,Z185,Z185⟩,(R u85 Z1110 85),(R u101 Z1986 101),Z2804⟩,⟨⟨Z480,(R Z3965 u91 91),Z480,Z480⟩,(R (R Z1340 u92 92) u122 122),Z2220,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z644 u5 5),Z4038,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1562,Z2366,Z3420⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z929,Z4131,Z929,Z929⟩,Z1846,(R u116 Z2579 116)⟩,⟨⟨(R Z298 u69 69),Z3907,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1159 85),(R u120 Z2045 120),(R u120 (R u116 Z2896 116) 120)⟩,⟨⟨Z505,Z3983,Z505,Z505⟩,(R u28 Z1404 28),Z2263,Z3256⟩,⟨⟨Z678,(R Z4055 u91 91),Z678,Z678⟩,Z1606,Z2383,Z3488⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3789,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1034 116),Z4151,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u101 Z1901 101),(R u120 (R u116 Z2679 116) 120)⟩,⟨⟨Z383,Z3928,Z383,Z383⟩,Z1219,(R u121 Z2093 121),(R u121 Z2941 121)⟩,⟨⟨Z532,Z4001,Z532,Z532⟩,Z1504,(R u101 Z2310 101),(R u120 Z3299 120)⟩,⟨⟨Z727,Z4072,Z727,Z727⟩,(R u37 (R u1 Z1672 1) 37),Z2406,Z3579⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z443 65),Z3946,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1271 121),Z2161,(R u57 Z3111 57)⟩,⟨⟨(R u28 Z579 28),(R Z4021 u20 20),(R u28 Z579 28),(R u28 Z579 28)⟩,Z1538,Z2342,Z3322⟩,⟨⟨Z782,Z4090,Z782,Z782⟩,Z1737,Z2427,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z4115,Z883,Z883⟩,Z1809,(R Z2487 u80 80)⟩,⟨⟨Z261,Z3885,Z261,Z261⟩,Z1129,(R u101 Z1997 101),(R Z2829 u56 56)⟩,⟨⟨Z491,Z3969,Z491,Z491⟩,(R u28 Z1346 28),Z2251,(R Z3206 u122 122)⟩,⟨⟨Z651,Z4042,Z651,Z651⟩,Z1571,Z2370,Z3430⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z954,Z4135,Z954,Z954⟩,(R u37 Z1875 37),Z2594⟩,⟨⟨(R Z323 u5 5),Z3916,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1169 85),(R u120 Z2051 120),(R u120 (R u116 Z2904 116) 120)⟩,⟨⟨Z515,Z3987,Z515,Z515⟩,(R u28 Z1413 28),Z2267,Z3260⟩,⟨⟨Z696,(R Z4059 u91 91),Z696,Z696⟩,Z1634,Z2388,Z3500⟩⟩,⟨⟨⟨Z113,Z3817,Z113,Z113⟩,⟨(R u21 Z1049 21),Z4157,(R u21 Z1049 21),(R u21 Z1049 21)⟩,(R u37 Z1907 37),(R u120 (R u116 Z2684 116) 120)⟩,⟨⟨(R Z401 u80 80),Z3932,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u120 Z1223 120),(R u121 Z2106 121),(R u121 Z3026 121)⟩,⟨⟨Z543,Z4005,Z543,Z543⟩,Z1516,(R u101 Z2320 101),Z3303⟩,⟨⟨Z761,Z4077,Z761,Z761⟩,(R u101 (R u65 Z1698 65) 101),Z2412,Z3609⟩⟩,⟨⟨⟨Z156,Z3861,Z156,Z156⟩,(R u21 Z1080 21),(R u101 Z1940 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z459,Z3950,Z459,Z459⟩,(R u28 Z1299 28),(R Z2168 u122 122),(R u121 Z3132 121)⟩,⟨⟨Z606,(R Z4025 u20 20),Z606,Z606⟩,Z1542,Z2346,Z3330⟩,⟨⟨Z788,Z4098,Z788,Z788⟩,Z1758,Z2434,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,Z4119,Z903,Z903⟩,Z1814,Z2541⟩,⟨⟨Z284,Z3897,Z284,Z284⟩,(R u21 Z1133 21),Z2016,(R u120 Z2841 120)⟩,⟨⟨Z497,Z3973,Z497,Z497⟩,Z1355,Z2255,Z3211⟩,⟨⟨(R Z666 u69 69),Z4047,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1583,Z2374,Z3446⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,Z4140,Z969,Z969⟩,(R u101 Z1889 101),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z335,Z3920,Z335,Z335⟩,Z1196,(R u120 Z2057 120),(R u57 Z2925 57)⟩,⟨⟨Z520,Z3992,Z520,Z520⟩,(R u21 Z1458 21),Z2273,Z3291⟩,⟨⟨Z714,(R Z4064 u91 91),Z714,Z714⟩,(R (R Z1653 u80 80) u92 92),Z2392,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1061 85),Z4161,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u37 Z1912 37),(R u116 Z2688 116)⟩,⟨⟨Z406,Z3937,Z406,Z406⟩,(R u120 Z1227 120),Z2135,(R u121 Z3037 121)⟩,⟨⟨Z556,Z4012,Z556,Z556⟩,Z1521,Z2330,(R u120 Z3307 120)⟩,⟨⟨(R Z772 u80 80),Z4081,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1723,Z2416,Z3619⟩⟩,⟨⟨⟨Z173,Z3866,Z173,Z173⟩,(R u21 Z1085 21),(R u37 Z1960 37),Z2770⟩,⟨⟨Z469,Z3954,Z469,Z469⟩,Z1319,(R (R Z2193 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨⟨(R Z615 u92 92),(R Z4029 u20 20),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1546,Z2353,Z3341⟩,⟨⟨Z795,Z4102,Z795,Z795⟩,Z1770,(R (R Z2456 u44 44) u64 64),Z3670⟩⟩⟩,⟨⟨⟨⟨Z35,Z3746,Z35,Z35⟩,⟨Z923,Z4124,Z923,Z923⟩,(R Z1840 u44 44),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z289,(R Z3902 u91 91),Z289,Z289⟩,(R u21 Z1145 21),(R Z2034 u56 56),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨Z501,Z3979,Z501,Z501⟩,(R u28 Z1397 28),Z2259,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z671,(R Z4051 u91 91),Z671,Z671⟩,Z1595,Z2379,Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 Z1025 116),Z4146,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u101 Z1894 101),Z2646⟩,⟨⟨(R Z349 u69 69),(R Z3924 u91 91),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1215 120),(R u57 Z2070 57),(R u121 Z2937 121)⟩,⟨⟨Z528,Z3996,Z528,Z528⟩,(R u85 Z1487 85),(R u37 Z2278 37),(R u120 Z3295 120)⟩,⟨⟨(R Z721 u80 80),Z4068,(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R Z1657 u80 80) u92 92),Z2399,Z3560⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3833,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1066 85),(R u101 Z1932 101),(R u120 (R u116 Z2692 116) 120)⟩,⟨⟨(R u1 Z417 1),Z3942,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1248 57),(R Z2142 u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z565,(R Z4017 u20 20),Z565,Z565⟩,Z1532,Z2336,Z3317⟩,⟨⟨Z778,Z4085,Z778,Z778⟩,Z1728,Z2421,Z3644⟩⟩,⟨⟨⟨Z179,Z3875,Z179,Z179⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R u120 Z2790 120)⟩,⟨⟨Z475,Z3960,Z475,Z475⟩,(R (R Z1336 u92 92) u122 122),Z2203,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z619,(R Z4034 u91 91),Z619,Z619⟩,Z1557,Z2359,Z3380⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4106,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1775,(R (R Z2460 u44 44) u64 64),Z3707⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
