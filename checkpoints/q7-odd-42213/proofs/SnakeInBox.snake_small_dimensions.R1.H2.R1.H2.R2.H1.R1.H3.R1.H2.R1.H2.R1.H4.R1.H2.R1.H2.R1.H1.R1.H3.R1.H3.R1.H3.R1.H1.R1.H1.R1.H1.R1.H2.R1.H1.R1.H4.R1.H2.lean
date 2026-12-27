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
private def s2720930 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10603642910) (lf 155653) (lf 155653)) (lf 12685025453) (lf 5839151123) (lf 8523849851)) (node (node (lf 112711552868493) (lf 12080144436) (lf 112711552868493) (lf 112711552868493)) (lf 8120705077) (lf 14832853147) (lf 3293443)) (node (node (lf 47832447049751) (lf 138551887888456) (lf 47832447049751) (lf 47832447049751)) (lf 680003) (lf 140202699612375) (lf 3342667)) (node (lf 12953264273) (lf 1794255) (lf 893035) (lf 3441023))) (node (node (node (lf 2483134469) (lf 12080021539) (lf 2483134469) (lf 2483134469)) (lf 12819243183) (lf 121510330671253) (lf 141304224653533)) (node (node (lf 7674638247921714299016) (lf 13422362678) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723570745373) (lf 53332555702301) (lf 3375385)) (node (node (lf 10268893333) (lf 139652339056726) (lf 10268893333) (lf 10268893333)) (lf 125908377215173) (lf 1585320401457348688) (lf 3391835)) (node (lf 1351717) (lf 14832771277) (lf 139104127590573) (lf 123154966773776))) (node (node (node (lf 79187223900077411688054791) (lf 15033720928) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12953460909) (lf 9076798002144061571270) (lf 140203773386943)) (node (node (lf 46730922074117) (lf 123158187999296) (lf 46730922074117) (lf 46730922074117)) (lf 1564735) (lf 139103053717709) (lf 3326247)) (node (node (lf 981886983952629915) (lf 16643981419) (lf 981886983952629915) (lf 981886983952629915)) (lf 98531217785703672605851654) (lf 1603336999258325028) (lf 3359079)) (node (lf 10846928735012479320070) (lf 7449731087) (lf 16040960177) (lf 109961363914776))) (node (node (node (lf 40133852209157) (lf 12886278208) (lf 40133852209157) (lf 40133852209157)) (lf 99517749035156) (lf 123709622493337) (lf 141304358772929)) (node (node (lf 117110136283269) (lf 1925187) (lf 117110136283269) (lf 117110136283269)) (lf 140200551866527) (lf 53332689936415) (lf 3522881)) (node (lf 122608365592719) (lf 1477220814650114056) (lf 2040039) (lf 3424633)) (node (lf 1532077) (lf 12396576851988690042896) (lf 2056403) (lf 105563585773596)))) (node (node (node (node (lf 1204357) (lf 116558836432926) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 14698602707) (lf 8523833403)) (node (node (lf 17043571204103) (lf 117659824472116) (lf 17043571204103) (lf 17043571204103)) (lf 4228358203) (lf 9224371956933029675162) (lf 3416479)) (node (node (lf 118207768879251) (lf 125358553464916) (lf 118207768879251) (lf 118207768879251)) (lf 1728707) (lf 122609976598687) (lf 3375445)) (node (lf 864778000343957648) (lf 1053962173398220994) (lf 1941739) (lf 85771570872336))) (node (node (node (lf 10000343173) (lf 12885426211) (lf 10000343173) (lf 10000343173)) (lf 16040452263) (lf 990909030104334484) (lf 1153060609606910140)) (node (node (lf 3422740499) (lf 15301640246) (lf 3422740499) (lf 3422740499)) (lf 103916399665309) (lf 68725718556701) (lf 3326235)) (node (node (lf 14563877013) (lf 15772418144) (lf 14563877013) (lf 14563877013)) (lf 125908377182341) (lf 15101321433) (lf 3375457)) (node (lf 10773132750418740527108) (lf 13758931085) (lf 69826438291503) (lf 138548129792016))) (node (node (node (lf 10134610055) (lf 876579) (lf 10134610055) (lf 10134610055)) (lf 3959873587) (lf 9076798002144061472918) (lf 9445881521099197104318)) (node (node (lf 83417800140907063963435012) (lf 15772155968) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 69823350956087) (lf 9298167940976811344028) (lf 3326251)) (node (node (lf 10478164998020038606868) (lf 17046683755) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 127008023109831) (lf 15369543845) (lf 3506535)) (node (lf 127005338427527) (lf 14966972615) (lf 2105553) (lf 125354526933016))) (node (node (node (lf 92918464454791) (lf 14228455508) (lf 92918464454791) (lf 92918464454791)) (lf 3691405351) (lf 136904298930377) (lf 17249050849)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (lf 1144019321196232862) (lf 69825364418639) (lf 3211591)) (node (lf 12953313437) (lf 110514274869385) (lf 15503794345) (lf 3539321)) (node (lf 1532067) (lf 14027448465) (lf 1728691) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 126454441230366) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 51132995510293) (lf 17114816731)) (node (node (lf 96216999387271) (lf 12080472116) (lf 96216999387271) (lf 96216999387271)) (lf 16845873339) (lf 53332555816989) (lf 3522823)) (node (node (lf 118208171532435) (lf 138552693194836) (lf 118208171532435) (lf 118208171532435)) (lf 55530505183301) (lf 9371954918371161194654) (lf 3490133)) (node (lf 303139) (lf 7315529805) (lf 1941613) (lf 98965710602256))) (node (node (node (lf 13221601413) (lf 1597603) (lf 13221601413) (lf 13221601413)) (lf 8781505959783715618958) (lf 1540282755446358038) (lf 2089087)) (node (node (lf 12013756563) (lf 16643981366) (lf 12013756563) (lf 12013756563)) (lf 139101174472885) (lf 139103322218715) (lf 3490079)) (node (node (lf 17044376608787) (lf 126459138850916) (lf 17044376608787) (lf 17044376608787)) (lf 47834058006599) (lf 17248821469) (lf 3514795)) (node (lf 99517413499013) (lf 1695823) (lf 17114718415) (lf 10200834072))) (node (node (node (lf 13355901063) (lf 16643981347) (lf 13355901063) (lf 13355901063)) (lf 837768498751226002) (lf 136903762043093) (lf 17249067261)) (node (node (lf 117110136283283) (lf 13422362691) (lf 117110136283283) (lf 117110136283283)) (lf 69823216705567) (lf 1826911) (lf 3473719)) (node (node (lf 14832607389) (lf 139654889193596) (lf 14832607389) (lf 14832607389)) (lf 8486466157489772093634) (lf 1612349146651181126) (lf 3285391)) (node (lf 11879653541) (lf 16040714383) (lf 811091) (lf 136349643374616))) (node (node (node (lf 92919001391241) (lf 15436415078) (lf 92919001391241) (lf 92919001391241)) (lf 34638307581975) (lf 9150593986187843240136) (lf 17249018049)) (node (node (lf 47830836387863) (lf 116561655005256) (lf 47830836387863) (lf 47830836387863)) (lf 12953575601) (lf 105785658228184424664121374) (lf 3424585)) (node (lf 15100797081) (lf 745551) (lf 16711983273) (lf 3391869)) (node (lf 3288703013) (lf 14027432081) (lf 16712130775) (lf 10469859356)))) (node (node (node (node (lf 873787397950718084) (lf 138549069316126) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 12544200348022960848916) (lf 1711436586065690684)) (node (node (lf 113811198697607) (lf 139650057355316) (lf 113811198697607) (lf 113811198697607)) (lf 35738221912093) (lf 53332555767885) (lf 3178773)) (node (node (lf 1253401) (lf 126458199326806) (lf 1253401) (lf 1253401)) (lf 55531042086981) (lf 1843297) (lf 3424599)) (node (lf 1351843) (lf 7315628109) (lf 16980484325) (lf 13087408144))) (node (node (node (lf 7231862348606289805445) (lf 14228414548) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702697) (lf 122610110882003) (lf 1720444884831944766)) (node (node (lf 46730922074131) (lf 13087801408) (lf 46730922074131) (lf 46730922074131)) (lf 139100905971885) (lf 139103322218709) (lf 3309861)) (node (node (lf 120407060603027) (lf 15435915366) (lf 120407060603027) (lf 120407060603027)) (lf 56629748359175) (lf 1876069) (lf 3424613)) (node (lf 8412526040113556504708) (lf 5436465167) (lf 140203773452463) (lf 10200989720))) (node (node (node (lf 13745036271623) (lf 17046683683) (lf 13745036271623) (lf 13745036271623)) (lf 99517816152213) (lf 136903762043081) (lf 141304358969569)) (node (node (lf 117108257235077) (lf 14362001475) (lf 117108257235077) (lf 117108257235077)) (lf 140200686117051) (lf 53332690001999) (lf 3359035)) (node (lf 10551960982613777399822) (lf 8486466157489704943750) (lf 9076870067985174806694) (lf 3391859)) (node (lf 483375) (lf 44535523123217) (lf 2056439) (lf 10940022812))) (node (node (node (lf 24740957921293) (lf 16912810108) (lf 24740957921293) (lf 24740957921293)) (lf 8120623157) (lf 8255168603) (lf 3187075)) (node (node (lf 47830836371475) (lf 126457259802696) (lf 47830836371475) (lf 47830836371475)) (lf 1153027620231151792) (lf 140202833862871) (lf 3195211)) (node (lf 12953297049) (lf 1679555) (lf 1646761) (lf 3539325)) (node (lf 7315234853) (lf 5839167571) (lf 2039929) (lf 139648446742556))))) (node (node (node (node (node (lf 286727) (lf 105563719991326) (lf 286727) (lf 286727)) (lf 12684992677) (lf 14430150867) (lf 8389615707)) (node (node (lf 918828892453732493) (lf 13087703092) (lf 918828892453732493) (lf 918828892453732493)) (lf 8120606745) (lf 14967070875) (lf 3326211)) (node (node (lf 47832446984199) (lf 139651399532616) (lf 47832446984199) (lf 47832446984199)) (lf 811075) (lf 122610245099679) (lf 3391821)) (node (lf 15100747921) (lf 1925327) (lf 909419) (lf 3506559))) (node (node (node (lf 2483200005) (lf 12080930868) (lf 2483200005) (lf 2483200005)) (lf 11879702671) (lf 990910679573217476) (lf 141304224522429)) (node (node (lf 1543675923) (lf 14227767350) (lf 1543675923) (lf 1543675923)) (lf 95507501207548606221221916) (lf 68725987057693) (lf 3408153)) (node (node (lf 10268893321) (lf 125359358771296) (lf 10268893321) (lf 10268893321)) (lf 117111478853765) (lf 193520556818512) (lf 3277149)) (node (lf 55528894341157) (lf 15906513101) (lf 9298226494919463764140) (lf 125353990062096))) (node (node (node (lf 9597689991) (lf 15301640227) (lf 9597689991) (lf 9597689991)) (lf 12953460905) (lf 8191327264458147414166) (lf 9445881521099734106334)) (node (node (lf 46732801155093) (lf 125357211287616) (lf 46732801155093) (lf 46732801155093)) (lf 69823350956091) (lf 121510330736797) (lf 3162411)) (node (node (lf 981886983818403986) (lf 16644923512) (lf 981886983818403986) (lf 981886983818403986)) (lf 118211393167559) (lf 1603340847750348836) (lf 3408231)) (node (lf 96218610196615) (lf 14027448519) (lf 1958065) (lf 116558433779736))) (node (node (node (lf 40133852274697) (lf 1376323) (lf 40133852274697) (lf 40133852274697)) (lf 846776247694688404) (lf 136903762026697) (lf 17249050873)) (node (node (lf 6641530511650192507012) (lf 1925315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 140200551768223) (lf 69825498701855) (lf 3547567)) (node (lf 8191210140077751713934) (lf 1477224663142154248) (lf 1892553) (lf 3449251)) (node (lf 1433763) (lf 14027448521) (lf 2056371) (lf 10469531676)))) (node (node (node (node (lf 1335429) (lf 117658348077086) (lf 1335429) (lf 1335429)) (lf 15906218125) (lf 14430134419) (lf 17114833147)) (node (node (lf 25840603766799) (lf 123157382692916) (lf 25840603766799) (lf 25840603766799)) (lf 94905178124558541550665754) (lf 1810525) (lf 3547567)) (node (node (lf 87421443301511) (lf 126458065109076) (lf 87421443301511) (lf 87421443301511)) (lf 1859779) (lf 140202699579551) (lf 3391829)) (node (lf 1008893188419813520) (lf 1679437) (lf 1958123) (lf 86871082516496))) (node (node (node (lf 11074084997) (lf 12886237248) (lf 11074084997) (lf 11074084997)) (lf 12819226767) (lf 990910679573102740) (lf 1153060609606779068)) (node (node (lf 10134659219) (lf 15435874358) (lf 10134659219) (lf 10134659219)) (lf 139100906021045) (lf 68725718491165) (lf 3522845)) (node (node (lf 14563877001) (lf 136354475212896) (lf 14563877001) (lf 14563877001)) (lf 8412634141899923931268) (lf 15101321425) (lf 3408225)) (node (lf 99517413531813) (lf 15906611405) (lf 13503516619794991923246) (lf 139647641436176))) (node (node (node (lf 11208351879) (lf 1925155) (lf 11208351879) (lf 11208351879)) (lf 92484965266054652776169490) (lf 9076798001593970114710) (lf 9445881518900173848766)) (node (node (lf 99516071190675) (lf 136352327729216) (lf 99516071190675) (lf 99516071190675)) (lf 69823350956079) (lf 9298167940976811278492) (lf 3309873)) (node (node (lf 10478164998020038606860) (lf 17047576702) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 118211393151111) (lf 130307497435301) (lf 3178861)) (node (lf 1035923583082487970) (lf 16040714439) (lf 1153052362329948336) (lf 126454038577176))) (node (node (node (lf 92919001325703) (lf 14362673238) (lf 92919001325703) (lf 92919001325703)) (lf 4228309031) (lf 123709622395033) (lf 17249050817)) (node (node (lf 30238247673875) (lf 16913031292) (lf 30238247673875) (lf 30238247673875)) (lf 1581121) (lf 52232641437727) (lf 3227975)) (node (lf 15100797085) (lf 14564270277) (lf 2040037) (lf 3187075)) (node (lf 1925307) (lf 123709085556937) (lf 1126035161941164210) (lf 123155772080156)))) (node (node (node (node (lf 1597575) (lf 10604077086) (lf 1597575) (lf 1597575)) (lf 3288719375) (lf 1531274456545771588) (lf 17114816699)) (node (node (lf 113809185431687) (lf 15772057652) (lf 113809185431687) (lf 113809185431687)) (lf 9224227824150620029082) (lf 68725718605909) (lf 3211529)) (node (node (lf 118208171532423) (lf 139652204838996) (lf 118208171532423) (lf 118208171532423)) (lf 55531042054213) (lf 9371954918371161129118) (lf 3539285)) (node (lf 319523) (lf 6241755205) (lf 68726792429645) (lf 9664118800))) (node (node (node (lf 11074183301) (lf 13422362659) (lf 11074183301) (lf 11074183301)) (lf 35737416605713) (lf 1540278906820018198) (lf 69827243663423)) (node (node (lf 7748434236364146507923) (lf 16912449590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 139101174472877) (lf 139103053766869) (lf 3522847)) (node (node (lf 32437673631771) (lf 15772450916) (lf 32437673631771) (lf 32437673631771)) (lf 56630151028807) (lf 9445746397716005191888) (lf 3539297)) (node (lf 125906229502117) (lf 5436465223) (lf 17114718383) (lf 10939990040))) (node (node (node (lf 13356032135) (lf 16644333688) (lf 13356032135) (lf 13356032135)) (lf 1482805) (lf 119311441764505) (lf 141304359002337)) (node (node (lf 99516339658901) (lf 13423370312) (lf 99516339658901) (lf 99516339658901)) (lf 69823216672815) (lf 53332690034775) (lf 3506487)) (node (lf 8117414155484147122316) (lf 7896134315035445444742) (lf 1612349146651181094) (lf 3309935)) (node (lf 11342749833) (lf 8781650092566125265038) (lf 811059) (lf 138548666662936))) (node (node (node (lf 110512261243017) (lf 1376363) (lf 110512261243017) (lf 110512261243017)) (lf 11437260579116744491030) (lf 9150593986187843141784) (lf 141303956119745)) (node (node (lf 30238247673863) (lf 117661166649416) (lf 30238247673863) (lf 30238247673863)) (lf 17248559295) (lf 123710025195735) (lf 3457353)) (node (lf 12953313425) (lf 745539) (lf 15369576617) (lf 3416479)) (node (lf 4094042157) (lf 15101206729) (lf 17114783975) (lf 15771861020)))) (node (node (node (node (lf 1089541) (lf 139648580960286) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 1531274456545656852) (lf 1711436586065559612)) (node (node (lf 927837191354318991) (lf 12885426230) (lf 927837191354318991) (lf 927837191354318991)) (lf 68723839311917) (lf 68725987057749) (lf 3211543)) (node (node (lf 1677910037) (lf 15772336214) (lf 1677910037) (lf 1677910037)) (lf 55531042021381) (lf 1585320401457348688) (lf 3473751)) (node (lf 1368227) (lf 7315496973) (lf 16980484301) (lf 109960827043856))) (node (node (node (lf 1105927) (lf 14362001443) (lf 1105927) (lf 1105927)) (lf 12953460911) (lf 122610110881991) (lf 1720444884026638398)) (node (node (lf 46731190509587) (lf 109964048269376) (lf 46731190509587) (lf 46731190509587)) (lf 139100905971869) (lf 123709890928797) (lf 3326245)) (node (node (lf 120407194820755) (lf 136354877866086) (lf 120407194820755) (lf 120407194820755)) (lf 56630687948871) (lf 59930162520101) (lf 3457381)) (node (lf 1368103) (lf 6375989319) (lf 140203773255855) (lf 105563317338136))) (node (node (node (lf 40133315338247) (lf 17046986878) (lf 40133315338247) (lf 40133315338247)) (lf 103915996881045) (lf 119311441666201) (lf 141304358969537)) (node (node (lf 117110136316053) (lf 15033172035) (lf 117110136316053) (lf 117110136316053)) (lf 106115691307167) (lf 69825498701911) (lf 3178813)) (node (lf 10551960982613777367054) (lf 1646665) (lf 1892581) (lf 3252619)) (node (lf 10994736881380318609442) (lf 53331750395977) (lf 2023635) (lf 11275567132))) (node (node (node (lf 42333143965709) (lf 17047027838) (lf 42333143965709) (lf 42333143965709)) (lf 4362526745) (lf 104576584825608357357961242) (lf 3195139)) (node (node (lf 47832446984211) (lf 13422649416) (lf 47832446984211) (lf 47832446984211)) (lf 1597507) (lf 123710025162911) (lf 3244363)) (node (lf 15100780697) (lf 1794253) (lf 16711753897) (lf 3359103)) (node (lf 7315365933) (lf 6107603027) (lf 3080313) (lf 10603487262))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10603749406) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185293) (lf 14698586323) (lf 8389615675)) (node (node (lf 918828892453707908) (lf 109963242962996) (lf 918828892453707908) (lf 918828892453707908)) (lf 8120705049) (lf 14698569883) (lf 3350935)) (node (node (lf 84022336846697872777953286) (lf 117661971955796) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1614019) (lf 140202699612319) (lf 3178833)) (node (lf 15101075609) (lf 1794243) (lf 876643) (lf 3539327))) (node (node (node (lf 4630683653) (lf 442403) (lf 4630683653) (lf 4630683653)) (lf 16040468655) (lf 990910679573217428) (lf 139104127525053)) (node (node (lf 1812111379) (lf 14362001462) (lf 1812111379) (lf 1812111379)) (lf 106115557187765) (lf 68725718556749) (lf 3490073)) (node (node (lf 14563877015) (lf 126458870415456) (lf 14563877015) (lf 14563877015)) (lf 125908377247941) (lf 193520556802128) (lf 3211615)) (node (lf 55528357404677) (lf 14832738501) (lf 1957999) (lf 15771762704))) (node (node (node (lf 10134560903) (lf 15302156388) (lf 10134560903) (lf 10134560903)) (lf 1466419) (lf 9076798002144061571222) (lf 9445881521099734106302)) (node (node (lf 46731190509573) (lf 126456722931776) (lf 46731190509573) (lf 46731190509573)) (lf 35738356211759) (lf 139103053717661) (lf 3244331)) (node (node (lf 1286173) (lf 16912449643) (lf 1286173) (lf 1286173)) (lf 127008023060679) (lf 125909316706469) (lf 3424615)) (node (lf 127005338443943) (lf 14966989007) (lf 2105581) (lf 117657945423896))) (node (node (node (lf 9739988966106397196292) (lf 1597608) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 103366241058964) (lf 119311307448473) (lf 141304224751841)) (node (node (lf 7822122132367603810436) (lf 16643981379) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 864796144299262110) (lf 52232909938719) (lf 3178821)) (node (lf 10671595673) (lf 1477224663142137864) (lf 1892521) (lf 3473785)) (node (lf 1532079) (lf 114912858284177) (lf 1859795) (lf 109961632350236)))) (node (node (node (node (lf 1597573) (lf 123155906297886) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 14698569875) (lf 16980599003)) (node (node (lf 43432789811215) (lf 125356405981236) (lf 43432789811215) (lf 43432789811215)) (lf 12819341499) (lf 53332555817045) (lf 3383707)) (node (node (lf 118208171548823) (lf 15772319828) (lf 118208171548823) (lf 118208171548823)) (lf 1613893) (lf 140202699514015) (lf 3424597)) (node (lf 1008911880251736208) (lf 5436448837) (lf 1925347) (lf 10939924496))) (node (node (node (lf 13221568645) (lf 548899) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 1761367) (lf 1139548160517701820)) (node (node (lf 10403094675) (lf 876598) (lf 10403094675) (lf 10403094675)) (lf 106115557138605) (lf 105181121531399715726917660) (lf 3408159)) (node (node (lf 972861642219094152) (lf 138553498501216) (lf 972861642219094152) (lf 972861642219094152)) (lf 8412670172895966150788) (lf 15101305049) (lf 3440993)) (node (lf 99517145063557) (lf 14832738445) (lf 13503584176538449985582) (lf 85772107743256))) (node (node (node (lf 13355835527) (lf 1335403) (lf 13355835527) (lf 13355835527)) (lf 12550840499) (lf 123709622509781) (lf 9408965512754617893054)) (node (node (lf 117108257235091) (lf 138551351017536) (lf 117108257235091) (lf 117108257235091)) (lf 69823350956063) (lf 9298154428528259072156) (lf 3309875)) (node (node (lf 10478164998020038557708) (lf 138555109113976) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 127007486173319) (lf 1062975421309026468) (lf 3211631)) (node (lf 1035923583015338118) (lf 16040845519) (lf 1007715) (lf 10201423896))) (node (node (node (lf 110511187370119) (lf 15033761888) (lf 110511187370119) (lf 110511187370119)) (lf 4228309015) (lf 136904298930329) (lf 141304224555201)) (node (node (lf 47830433718291) (lf 17046683715) (lf 47830433718291) (lf 47830433718291)) (lf 1441187619047702576) (lf 69825364418591) (lf 3375433)) (node (lf 10671562897) (lf 13490495625) (lf 1876169) (lf 3219847)) (node (lf 1053944579064430754) (lf 14027432137) (lf 17114800375) (lf 125354795368476)))) (node (node (node (node (lf 1335443) (lf 15771877406) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 1531274456545771540) (lf 2072701)) (node (node (lf 113811198713999) (lf 136351522422836) (lf 113811198713999) (lf 113811198713999)) (lf 1548349) (lf 51133398294557) (lf 3178765)) (node (node (lf 711652314142883974) (lf 123159664394326) (lf 711652314142883974) (lf 711652314142883974)) (lf 46734143692805) (lf 9371954918370892693662) (lf 3359063)) (node (lf 417827) (lf 7315497029) (lf 68726792429613) (lf 105562780467216))) (node (node (node (lf 13221666949) (lf 13423108168) (lf 13221666949) (lf 13221666949)) (lf 1369121227842879504) (lf 1540282755446259734) (lf 1720444884832075870)) (node (node (lf 1220629) (lf 17046683702) (lf 1220629) (lf 1220629)) (lf 139101174472861) (lf 121510733455517) (lf 3178789)) (node (node (lf 50029859676187) (lf 136354743648356) (lf 50029859676187) (lf 50029859676187)) (lf 56630687899719) (lf 6913040483) (lf 3375461)) (node (lf 125906229436549) (lf 6376005711) (lf 16040714415) (lf 11275534360))) (node (node (node (lf 7305658333200028598407) (lf 16912449571) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094074917) (lf 136904298930391) (lf 141304359002305)) (node (node (lf 117108525703317) (lf 14227767363) (lf 117108525703317) (lf 117108525703317)) (lf 69823216672799) (lf 69825498701915) (lf 3522871)) (node (lf 1302559) (lf 8486430125394151096454) (lf 1612345298024710182) (lf 3342703)) (node (lf 792726454291169416) (lf 1712209) (lf 679987) (lf 139648178307096))) (node (node (node (lf 7379382255801213173892) (lf 1925288) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4362526773) (lf 9150593986187708924056) (lf 17248821441)) (node (node (lf 47830433718279) (lf 123158724870216) (lf 47830433718279) (lf 47830433718279)) (lf 12953559217) (lf 140202833862875) (lf 3490121)) (node (lf 15101075615) (lf 12175328519692063703106) (lf 2040009) (lf 3441021)) (node (lf 7315267629) (lf 8265082710607389065360) (lf 17114783959) (lf 136349911810076)))) (node (node (node (node (lf 1409359877) (lf 1376291) (lf 1409359877) (lf 1409359877)) (lf 7449468943) (lf 121510599237829) (lf 14020088513050138345532)) (node (node (lf 927837191354310790) (lf 548918) (lf 927837191354310790) (lf 927837191354310790)) (lf 68723839311901) (lf 53332555767837) (lf 3227927)) (node (node (lf 1677893641) (lf 136353804124246) (lf 1677893641) (lf 1677893641)) (lf 97926681079912863791333380) (lf 1585320401457348688) (lf 3490135)) (node (lf 1466531) (lf 100344827939109294114897932) (lf 16980484269) (lf 116557896908816))) (node (node (node (lf 2617434119) (lf 14362632278) (lf 2617434119) (lf 2617434119)) (lf 106114751766697) (lf 122610110881943) (lf 14093884496544365527102)) (node (node (lf 15944596496389) (lf 116561118134336) (lf 15944596496389) (lf 15944596496389)) (lf 7084401006900703232156) (lf 139103322218701) (lf 3227943)) (node (node (lf 837756402579759250) (lf 138553901154406) (lf 837756402579759250) (lf 837756402579759250)) (lf 56630687883271) (lf 1603340847750594628) (lf 3506533)) (node (lf 56628540203047) (lf 7449731143) (lf 9372022478413690945710) (lf 10201096216))) (node (node (node (lf 40133852209159) (lf 12080971828) (lf 40133852209159) (lf 40133852209159)) (lf 103366241173668) (lf 136903762043033) (lf 17249067233)) (node (node (lf 117108525670533) (lf 15033983072) (lf 117108525670533) (lf 117108525670533)) (lf 140200686117039) (lf 53332690001951) (lf 3350935)) (node (lf 12819095703) (lf 44535120453701) (lf 16711999717) (lf 3375481)) (node (lf 1433773) (lf 44535388905489) (lf 2023603) (lf 98966515908636))) (node (node (node (lf 24740957888517) (lf 12080037940) (lf 24740957888517) (lf 24740957888517)) (lf 8120705079) (lf 14967087323) (lf 3227907)) (node (node (lf 30238650327047) (lf 15772221512) (lf 30238650327047) (lf 30238650327047)) (lf 565315) (lf 140202833862863) (lf 3260747)) (node (lf 12953297041) (lf 1925325) (lf 1117019166727536808) (lf 3383707)) (node (lf 7315234829) (lf 5704933395) (lf 140754200477912) (lf 11275583518))))) (node (node (node (node (node (lf 1106053) (lf 109961766567966) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 14295916691) (lf 8523833435)) (node (node (lf 1171471) (lf 116560312827956) (lf 1171471) (lf 1171471)) (lf 1405158271735988248) (lf 16846119067) (lf 3391749)) (node (node (lf 87421443301523) (lf 123159530176596) (lf 87421443301523) (lf 87421443301523)) (lf 1630403) (lf 140202699579599) (lf 3211601)) (node (lf 15101075601) (lf 1925339) (lf 1007723) (lf 83572547584016))) (node (node (node (lf 78582687194285503361908741) (lf 1335350) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12819226791) (lf 972894631594852500) (lf 1153060609606910172)) (node (node (lf 3422724115) (lf 15033172022) (lf 3422724115) (lf 3422724115)) (lf 139101174472891) (lf 51132995575837) (lf 3522841)) (node (node (lf 10268876937) (lf 15033262176) (lf 10268876937) (lf 10268876937)) (lf 117111747289221) (lf 15101321437) (lf 3318163)) (node (lf 55528894275589) (lf 15906480325) (lf 69826438291535) (lf 136349106503696))) (node (node (node (lf 13355786375) (lf 15435874339) (lf 13355786375) (lf 13355786375)) (lf 3691421747) (lf 9076770979996205891734) (lf 9445881521099733975230)) (node (node (lf 46732801187861) (lf 12885778496) (lf 46732801187861) (lf 46732801187861)) (lf 35738356211743) (lf 8265136760400524181660) (lf 3309867)) (node (node (lf 51129237069845) (lf 16913358972) (lf 51129237069845) (lf 51129237069845)) (lf 118210990497927) (lf 15906676933) (lf 3457383)) (node (lf 127004935774343) (lf 16040730831) (lf 1941713) (lf 123155503644696))) (node (node (node (lf 84122371432583) (lf 13423149128) (lf 84122371432583) (lf 84122371432583)) (lf 4228309043) (lf 136903762026649) (lf 141304224751809)) (node (node (lf 7822230220957683957892) (lf 16644595832) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1144019871287689390) (lf 69825364451359) (lf 3227973)) (node (lf 10671595665) (lf 119310502125765) (lf 16711999657) (lf 3506553)) (node (lf 1925295) (lf 15101206735) (lf 1859763) (lf 116558702215196)))) (node (node (node (node (lf 1204359) (lf 125354929586206) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 1744981) (lf 16980598971)) (node (node (lf 9961593105863934074886) (lf 126455917625396) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685107355) (lf 68725987057755) (lf 3490055)) (node (node (lf 118207768879239) (lf 136353669906516) (lf 118207768879239) (lf 118207768879239)) (lf 46734412161093) (lf 8265145767599913156766) (lf 3473749)) (node (lf 1335331) (lf 6241787981) (lf 2056427) (lf 11275468816))) (node (node (node (lf 11074117765) (lf 1335363) (lf 11074117765) (lf 11074117765)) (lf 16040452239) (lf 1540282755446358086) (lf 1153060608667254972)) (node (node (lf 10403111059) (lf 1925174) (lf 10403111059) (lf 10403111059)) (lf 106115557138589) (lf 123709890978005) (lf 3440927)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 1630279) (lf 15101305041) (lf 3490145)) (node (lf 125906229469349) (lf 15906480269) (lf 17114718439) (lf 86871619387416))) (node (node (node (lf 11208417415) (lf 1925283) (lf 11208417415) (lf 11208417415)) (lf 12148170899) (lf 119311441764553) (lf 141304359002361)) (node (node (lf 117108525670547) (lf 139650862661696) (lf 117108525670547) (lf 117108525670547)) (lf 69823216705591) (lf 9298167940976408625308) (lf 3408183)) (node (node (lf 10537361557) (lf 139654620758136) (lf 10537361557) (lf 10537361557)) (lf 127008023044231) (lf 1892455) (lf 3244399)) (node (lf 11342766245) (lf 14966972559) (lf 1007699) (lf 15771828248))) (node (node (node (lf 92919001325701) (lf 15302197348) (lf 92919001325701) (lf 92919001325701)) (lf 3691307031) (lf 136903761928345) (lf 17249018081)) (node (node (lf 30238650343447) (lf 17047249022) (lf 30238650343447) (lf 30238650343447)) (lf 12953575613) (lf 69825364353055) (lf 3408201)) (node (lf 12953313433) (lf 7969930299079227113608) (lf 1876137) (lf 3375485)) (node (lf 1417261) (lf 15101206733) (lf 16712130791) (lf 126454307012636)))) (node (node (node (node (lf 1597587) (lf 136350046027806) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 1531270608053633044) (lf 1711436586065690716)) (node (node (lf 96217938911367) (lf 138550545711156) (lf 96217938911367) (lf 96217938911367)) (lf 68723570860061) (lf 68725718605853) (lf 3326223)) (node (node (lf 963857191810515078) (lf 125358687682646) (lf 963857191810515078) (lf 963857191810515078)) (lf 55530236715013) (lf 9371950412022486253726) (lf 3408215)) (node (lf 811043) (lf 5167947789) (lf 13429788191944845393964) (lf 9664225296))) (node (node (node (lf 13221798021) (lf 14227767331) (lf 13221798021) (lf 13221798021)) (lf 106114751783081) (lf 12617996332616565440534) (lf 1720444884832075838)) (node (node (lf 15944596496403) (lf 12885450816) (lf 15944596496403) (lf 15944596496403)) (lf 103915996946589) (lf 123709890928845) (lf 3195173)) (node (node (lf 10404369013426366930962) (lf 139653278580836) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 47833655336967) (lf 8634112179769926238370) (lf 3391845)) (node (lf 8412490009117514285188) (lf 7449747535) (lf 140203773452495) (lf 98966247473176))) (node (node (node (lf 1122313) (lf 16912769148) (lf 1122313) (lf 1122313)) (lf 103915996995749) (lf 123709622509721) (lf 17249067257)) (node (node (lf 99516071190661) (lf 14228676692) (lf 99516071190661) (lf 99516071190661)) (lf 106115691405471) (lf 53332690034719) (lf 3211577)) (node (lf 10551960982613777399830) (lf 8486466154191170060422) (lf 16040911047) (lf 3482023)) (node (lf 385059) (lf 53331750412361) (lf 1666398938913718322) (lf 86871887822876))) (node (node (node (lf 1155085) (lf 16644374648) (lf 1155085) (lf 1155085)) (lf 3691421721) (lf 1794139) (lf 3162371)) (node (node (lf 47832447000599) (lf 125357748158536) (lf 47832447000599) (lf 47832447000599)) (lf 17248559293) (lf 123710025162959) (lf 3162443)) (node (lf 10537345169) (lf 1695949) (lf 2039977) (lf 3506557)) (node (lf 4094009381) (lf 1728595) (lf 16577781975) (lf 138548935098396)))) (node (node (node (node (lf 4630585349) (lf 1376419) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 121510599237781) (lf 1711436585126035516)) (node (node (lf 44533509398543) (lf 1597494) (lf 44533509398543) (lf 44533509398543)) (lf 68723570810909) (lf 68725987057741) (lf 3326231)) (node (node (lf 1261021641035644936) (lf 138552827412566) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 117111747322053) (lf 193520556818524) (lf 3539287)) (node (lf 1859747) (lf 14027432133) (lf 15906480301) (lf 117657408552976))) (node (node (node (lf 4764917767) (lf 15033172003) (lf 4764917767) (lf 4764917767)) (lf 11879686313) (lf 135804653068487) (lf 140204578693311)) (node (node (lf 46731190542357) (lf 117660629778496) (lf 46731190542357) (lf 46731190542357)) (lf 9298023808194401632412) (lf 139103322218653) (lf 3309863)) (node (node (lf 981871590655615122) (lf 139653412798566) (lf 981871590655615122) (lf 981871590655615122)) (lf 98530627489893313900199942) (lf 1603340847750594596) (lf 3539301)) (node (lf 56628540137479) (lf 7449862223) (lf 1958125) (lf 13087473688))) (node (node (node (lf 40133315338245) (lf 1376310) (lf 40133315338245) (lf 40133315338245)) (lf 103366241173652) (lf 136904298930389) (lf 17249067201)) (node (node (lf 117110136348821) (lf 15301640259) (lf 117110136348821) (lf 117110136348821)) (lf 140200686117023) (lf 69825498701903) (lf 3408193)) (node (lf 12819095695) (lf 1477224663142154308) (lf 15504023721) (lf 3408249)) (node (lf 1417379) (lf 53331750363153) (lf 2056419) (lf 10469425180))) (node (node (node (lf 9887797121270329483268) (lf 105565196386356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8120623129) (lf 16846135515) (lf 3252619)) (node (node (lf 47830836371463) (lf 136352864600136) (lf 47830836371463) (lf 47830836371463)) (lf 581699) (lf 140202833862815) (lf 3293515)) (node (lf 15101075613) (lf 1695939) (lf 1925227) (lf 3408255)) (node (lf 11879686309) (lf 6107619411) (lf 2056315) (lf 98966650126366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ba4a9c27d10bd 0x180431c4955866a 0x10c24acc2d512af 0xb740f6495b87f2) (w 0x173c31c495d85b2 0x25863b9873692bf 0x97a4b1c4dd0869 0x141c2204965855e)) (q (w 0x1df438a49678bea 0x25ae271895892d3 0x1cac4b6c7730ee1 0x147c4b8c61712df) (w 0x25d62c9849f12e7 0xe2404280930141 0x25de17286488127 0x25e62ed85e10c85))) (q (q (w 0x10942cc80350655 0x101430686270846 0x53c056813c92f7 0x25f64b486a0829f) (w 0x10924bfc5d50861 0x189a4c0c6270bc2 0xfe420a49838c16 0x261e2fa8444930b)) (q (w 0x1df43bd4989821a 0x18e44c6c76f1317 0x263e30084ed0c36 0x11224c8c1010865) (w 0x109a221c4430bb6 0x258a224c0e10646 0x1664484496381e2 0xb6c0f649939222)))) (q (q (q (w 0x14d42a842d785ae 0x119c23788f085b7 0x23fc232890e932b 0x11944434995932a) (w 0x1df43ae4997910a 0x195431549998ef6 0x36c212499b8c16 0x1c543be8708933b)) (q (w 0x205c0ba88ca933f 0x15d448149a19256 0x1be24d1c5fd0bda 0x5bc40649a58eda) (w 0x118443649a7830a 0x182c31549a990d2 0x26b6158899a9357 0x26be3dd87d30faa))) (q (q (w 0x1dec4d8c77d0e51 0x14824dac5231367 0x116c48a49b78e56 0x11ac47949b991ea) (w 0x23024dcc9b908ae 0x5c440149bb934e 0x10ba4ddc9bb030a 0x1d5c38d49bd8ba2)) (q (w 0x195c4d149bf8e8e 0x27062e885409347 0x1cac4e1c7730e15 0x271e394851c938b) (w 0x272645d84651179 0x14924d8c9b10e29 0x1c2c34489cb8e56 0x1cbe398872e939b))))) (q (q (q (q (w 0x1c324e7c6010c69 0x26d431c470d8ec6 0x274e18f842293a3 0x275645d846b1181) (w 0x18a24ebc6010c6d 0xd1c22149d98c16 0x1804164863893b7 0x277e32989aa93bb)) (q (w 0x4124f0c1790fad 0x36c3f3469b8d36 0x177412f49e38fba 0x279e11e81ec93cb) (w 0x27a643480db10b9 0x27ae47880db1109 0x27b643e80db1145 0x27be44a80db121d))) (q (q (w 0x18ba4f8c5cd0a81 0x178c31449f38b32 0x1b1c39386fe93eb 0x7b24fbc1db06ea) (w 0xa9c159858b0b66 0x27ee2f885fc93f3 0x97a4fec8ff11e6 0x280606889ff849e)) (q (w 0x62501c24305f1 0xac43154a05868e 0x76c34286c8940f 0x282620184248d93) (w 0xac40d5895d05f1 0x283615d862a9417 0x1a724c4c50b1311 0x354443469d8eb6)))) (q (q (q (w 0x10924f1c9e301a6 0x1a1434f4a0f898a 0x214c47380188d3f 0x28462cd862e91cf) (w 0x284e22d846f1239 0x284c47f845d11e5 0x1cec3ab870e9427 0x285e2a08417142b)) (q (w 0xc7c26180cf0855 0x28662418512819f 0x1c4250dc9cd0835 0x61443f47118e62) (w 0xc1c5024a1d9116 0x24540c288be940b 0x5ec0bc88c0943f 0x5ec0b2880c9443))) (q (q (w 0x28962c8862e9447 0x1d7a513c7630ec1 0x1df43a04a299386 0x28ae2f4825c8e83) (w 0x76a516c4bd0a65 0x17b42fe46c78d8e 0x28c625c89de945f 0x1222519c4bf1419)) (q (w 0x17ea09cc40d0272 0x257c2184a359452 0x1a3438a877b146f 0x136c29187290ef7) (w 0x28ee3b187749473 0x17aa51ec4a30c35 0x26943a64a3f88fe 0x29062d589a586ea)))))) (q (q (q (q (q (w 0x1e04521c7630e31 0x1bc63b186f0948b 0x29261b18a478e5a 0x1eba525c60b0c85) (w 0x1d6c33e4a4d8202 0x1b1600286c5149f 0x294615582b903d9 0xdd40028a4f0df5)) (q (w 0x1a243b8861a949f 0x29564b7861a94a7 0x1d6c37d4a578a4a 0x296e26d842e94b3) (w 0x274252ec9b30c71 0x1a0a4e8c2cd09c6 0x93c05946838d0a 0x1a543b586f68d0b))) (q (q (w 0x174429e469586ea 0x1a2438587370826 0x1e0c397851a8e6f 0x1c7252fc96b09c6) (w 0x298e3698a618e62 0x147a532c5ff0c71 0x299e38a868d0e52 0x126c1fc8a69885e)) (q (w 0x29b6300861694d7 0x1052537c60d0bd5 0x186a538c49d018e 0xc4c45d4a738c02) (w 0x295428f4a759186 0x29de30981ec94ab 0x1a9a37ac7310de9 0xc4c20946a78d16)))) (q (q (q (w 0x29ee386877494f3 0x19f633f867d0009 0xbe233fc99f14b5 0x223210fc227043e) (w 0x228253ec8850626 0x21f253fc8a90626 0x1a2c36a4a818186 0x1b5633888608d17)) (q (w 0x2a0e18d831511ed 0x1492362c6c503b5 0x195c43d4a85948e 0x2a2653d8414950f) (w 0xdd2545c5cd0a79 0xa940f646fb8df6 0xadc15481ec951b 0x104c2e7861a8553))) (q (q (w 0xade344870b0ee2 0x217a344c20304bd 0x1dc6430870b84f6 0x1a8a379c7570de5) (w 0x19dc0024a8f9386 0x127420a46778cf2 0x2a4624e851e8cf3 0x105253bc58f14ed)) (q (w 0x1c542194a93951e 0x1a3620a87090d1a 0x1f7a54ac60b0c89 0x3c44004a97893a) (w 0x10d44d885229533 0x21ac26d887a9537 0x2a7e13a885e953b 0x21aa550c0b50829))))) (q (q (q (q (w 0x29d42094aa3888a 0x2a9e2018444954b 0x298e1398a630865 0xafa546c2ad1519) (w 0x29ec2094aa98406 0x109a555c3130c3e 0x1df439a4aad8806 0x13b41668638955f)) (q (w 0x15442e6863c9563 0xcd427684349567 0x10cc2e88550956b 0x2fc2548984956f) (w 0x17f42ed8422930b 0x27ea55cc45f0972 0x46c2194abb88aa 0x2af60ff825c8237))) (q (q (w 0x25f655a897d023d 0x27da55fc4a90829 0x47a560c133026a 0x1d8c3c04a8f951e) (w 0x2b1622f85fc9587 0x2b1e05f8a8f082d 0x1ce2564c6731575 0x13dc2204acb9476)) (q (w 0xc4c4e08416959b 0x112c2948446959f 0x256c4cf841495a3 0xac44a38a8c95a7) (w 0x2a4e549811e95ab 0x2a262548a890c35 0x97256bc0bf0c02 0x2b660f0824d036e)))) (q (q (q (w 0x2b6e2d385a913ed 0x6da56ec5d10aa9 0xcd43464adf806e 0x13b44ac468d87f2) (w 0x9cc2ea843695c3 0x1552368c6d10e36 0x1c742e987310e92 0x1b422e9c43314c6)) (q (w 0x1b4616a810109da 0x1c7620c8a7b0c39 0x1cf239cc7630e71 0x16443144a638e62) (w 0x1d16561874495c7 0x2b023a3c7570e8d 0x22c3624ac38116 0x56c09981310112))) (q (q (w 0x267c2094ae582ae 0x150c565861c933f 0x1cee3ab873a95cf 0x98412f828d1551) (w 0x2aa606982648eaf 0x18ac574c5e304bd 0x104c20b848b016a 0x178c571854295d7)) (q (w 0x2b8e132825f0342 0x17ec30d8a3b0ec1 0x10ca51dc6010ec3 0x25a43ae4aed95ba) (w 0xcd42fd843515df 0x2bce2548a3a95e3 0x10c24ccc9990bf5 0xfe457ac5fb15de))))))) (q (q (q (q (q (q (w 0x2916522895a95ef 0x2a9a57cc99912ad 0xac1324afb889a 0x28a420a4afd8052) (w 0x16643144a298bf6 0x1504557871495ff 0xcd41898433155f 0x29145704b018a6a)) (q (w 0x1fd2581c10109da 0x2c1605a80d3157e 0x109a583caef0bf5 0x13b457b4b0981b6) (w 0x15642ef86449617 0x179c13045df8be6 0x2c3e2018b08961b 0x212112c2250c89))) (q (q (w 0xb544c74085875e 0x1a0e3418004875f 0x5240a680791581 0x2c4e27c84429623) (w 0x186a4c7c2cd131d 0x6d41304b158952 0x104c0a38156962f 0x1d8c38486af082e)) (q (w 0x10c438a87190efa 0x154a0a3c3f90626 0x28d455f46af8a6a 0x1a2634482608e2b) (w 0x45a38cc75f0bf5 0x263a08bc009000e 0x1b823b1c29d0952 0x1e1417686e18dc6)))) (q (q (q (w 0x2c6629a8554957f 0x29dc3224b1b866a 0x109c19081b6963b 0x2a3c20d4b1f84c2) (w 0x2b5e1fc8ad69643 0x15024c2ca8f1309 0x47c2e886a514c6 0x1c07246a5958e)) (q (w 0x1d1431d4a63801e 0xacc15381ec951f 0x2b4e1fc8ad2958f 0x2ac2591c02d084d) (w 0x2afe1668601157e 0x2ac2359c6e30d65 0xa743ef4b258c02 0x16cc53b4b279166))) (q (q (w 0x1b9a594c64b0c8e 0x296618e837514b2 0x16742cc8adf04c1 0x267421589810bd2) (w 0x2b7e06d84610972 0x2cae40c81011165 0x29dc0f682e10c8d 0x19242ec864a85c3)) (q (w 0xbc10281b68c93 0x66c0e5402f8332 0x8160ce82508397 0xd62128c58b0b79) (w 0xc1c1a84359860e 0xd56183835486a3 0xd4a185c30b0a6d 0xc141964353860e))))) (q (q (q (q (w 0xcae182832a865b 0xd5a0e6c19b0399 0x16242d14357860e 0x6de0cc81b68a6f) (w 0x2c3a0dcc1990371 0x34c4b245a388a6 0x165e2c085968b7b 0x92a0e0c1930381)) (q (w 0xbf418e424b832a 0xcfe17f833e863b 0x6a21a0c2ff0681 0x160c2d641a98322) (w 0x16ae2c185aa8b5b 0x2ae2325c0f11569 0x7a456c49658cca 0x25ee1c2897a956b))) (q (q (w 0x282a55cc58315b5 0x4c0494a0b8332 0x1a9605f86a48127 0x12340c6810009) (w 0x1a1c01340058cf6 0x19ee3478040804f 0x76a020c6910081 0x1b3412541db8d86)) (q (w 0xa2e36c828a8497 0xdd2343c6f706e9 0x1bf41ba468f8df2 0x1b0e37f83748d23) (w 0xe721bac70106e9 0x1c8423d439d8e06 0x175e3ac85d688f7 0x9a145c77d0515)))) (q (q (q (w 0x1dcc1ce40278ee6 0x11ee3b9847a873b 0x1ac22ebc7730bad 0x1cc433d46b18e62) (w 0x1aae37186aa8cf7 0x76a020c6e30081 0x1dac34341db8ed6 0x1ade3b686b68d0f)) (q (w 0x1a3a002c76d0009 0x1d6c35e468f8eda 0x1b363ad86e68d7b 0x1a4236cc75b0dd5) (w 0x1c9c34046918ea2 0x1b0e39386c28d03 0x1aea34bc6dd0d2d 0x1b7435446bb8dba))) (q (q (w 0x1b0636e86c08d53 0x6236ec8e30031 0xc2400c437f86fe 0xc1618280188613) (w 0x6217dc2fb0031 0xde400c4307860e 0xe161c2801886f3 0x62371c8650031)) (q (w 0x235c00c46e791a6 0x1bde45c80188dd7 0x6237cc8eb0031 0x227c00c46fd91de) (w 0x1c063df80188dff 0x62381c8dd0031 0x1e6400c47219106 0x5e00b83888033)))))) (q (q (q (q (q (w 0xe22393c8310711 0x4c1c4400d801a 0xe2642787268027 0xc2a36ec84f0db9) (w 0x20bc17d430b833e 0x1b8e40f86e285f7 0x1baa373c8350dcd 0x20ac37b46eb9072)) (q (w 0x1be642b86f88def 0x1bfa37ec85b0df9 0x1ecc38046ff904e 0x1c0e42087028e03) (w 0x62390c8230e41 0xdec4bd40198f1a 0x24e00380928e4f 0x153630f85910a99))) (q (q (w 0x984344802b036d 0x4c00b88e68e63 0x4a3a8c943001a 0x18aa3acc4f509fa) (w 0xafc12f475b8412 0x1dae2f186130d12 0x1db60d7824f04c1 0x1dce13e828110f9)) (q (w 0x292c323822d05c9 0xcdc33e477d8c16 0x1e3621884350802 0xc4403d83dd0739) (w 0x240a1cec5930956 0x22d21eec9370626 0x9823ccc2cd058e 0xf9c29947bf835a)))) (q (q (q (w 0xc12427c4fd1063 0x2196215899d080e 0x2340ab8ac302b5 0xc34214488382b6) (w 0x22e6019825c913f 0x293a469cab5049a 0x106a1fec3fd07f6 0x2fc50d48d7817e)) (q (w 0x2a141b248dd893a 0x9940d0854091c7 0x106c20980b50ba2 0x23be4e1896111d7) (w 0x25ee2f884510bf9 0x6da542c60b0c8d 0x97412f8033040e 0x2ad6317862b0bc6))) (q (q (w 0x2b0e12688d304bd 0x18b2075c0eb0cf9 0x17842234ad98bc6 0x2c3e26b851e95b7) (w 0x2cb62d284d10c85 0x44620581110165 0x2cbe3c9817d0fbd 0x104a598c9b30a3d)) (q (w 0x135428f4b33891a 0x2a1259bc48d166b 0xb7c4004b398bea 0x12345874b3b916a) (w 0x262c4af8414967b 0x147c39587291386 0x2d062808750967f 0x2cd25a1c60f0c55))))) (q (q (q (q (w 0xdc1954b358922 0xb54271863a968b 0x131406f8424968f 0x2d2e1d5862a9693) (w 0x274a4b3c34312cd 0x38421249d38982 0x2d3e05b8680969b 0x3400980170ded)) (q (w 0x3400986fc96a3 0x19545424b539296 0x2d5e168863896ab 0x6440cb853f1085) (w 0x3ae07980ea96b3 0x55a079c11313b5 0xa8a5adc7850d66 0x2e433e42a38db6))) (q (q (w 0x2d762c386168db7 0x2d7e06f844f0849 0x186a284c5090885 0x1932302c2970c0a) (w 0x85431b4b618bea 0xbf42094b638422 0x19544ec4b658602 0x2da62d285ca96cf)) (q (w 0x165a5b5c59d12b9 0x2db62c086870e96 0x1a1c3824b6f83ea 0x1944525470587c2) (w 0x2dce3288b3896e3 0x66c2c5822914a1 0x2d762c08b5c96eb 0x7ce2ca81f30c3d)))) (q (q (q (w 0x2dde2c983190e6d 0x164c1c68a8b0c2d 0x2dee01f855496f3 0x83e10a820f0d5d) (w 0xff23b2c73b0ec9 0x2d9420a841b0632 0xf601e8b7a96fb 0x226a5bdc5350a79)) (q (w 0x22da5bfc8b30cd6 0x2e0e4748b818cd6 0x18e25b7c39916dd 0x25225c2c2c30c12) (w 0x2e1e4a288c7135a 0x2e26328866b119d 0x2e24466865f12a1 0x844109815a92a3))) (q (q (w 0x84e1cc853c8423 0x10a21ccc5af0c91 0x100c5af4b898806 0x2a2e545861896bf) (w 0xd925c5c0370609 0x16740db4b8d87be 0xac442b8ad4971f 0x100c06f842895ab)) (q (w 0x2e2e0cc8b8a9723 0x18da5a8c8c916a1 0xe942654b938c12 0x16c45254b95884e) (w 0x2e662ce89d8972f 0x19444d54b9b8572 0x2e7600b83069357 0x1b125cfc7550b55)))))))) (q (q (q (q (q (q (q (w 0x19445cd46c58536 0x148c52383649743 0x3443448b1e948f 0x112a5d1c449049e) (w 0x29242924ba58806 0x2e9e1fd84129493 0x2ea632f895d1651 0x90411d895d1639)) (q (w 0xc5c1b04b1d8cbe 0x2eb62c88b689757 0x23e0ad8697011d 0xf8e1f183ed0ea1) (w 0x109421383a50655 0x1a5e00480d107db 0x255a5d7c60f0c51 0x8b41704b319662))) (q (q (w 0x2ce65cd8b391496 0x7b4528859d0c51 0x110402881149763 0x180452a4bb3888a) (w 0x17aa5dbc4e3176b 0x34195463f8c7e 0x109421383a51773 0x2ef61718b289777)) (q (w 0x2efe26f84d50d85 0x2f0626f84d50df5 0x2cfe24e80bf167d 0x2d4a599c3fb1665) (w 0x10925a9c94b002e 0x27625e1c40308a2 0xc345234bc58c9e 0x2f26251851e978f)))) (q (q (q (w 0x906120823b03d9 0x2f2e2c786431295 0x2f360ce819904b9 0x1e725e5c58b1795) (w 0x2e6c4ae4bcf87be 0x2f4e2f1826097a3 0x19225eac24105f1 0xab4546895d0b72)) (q (w 0x178c55e81ec97af 0x192432382f90b72 0x17fc3224abd97ae 0x23bc4db4bd994aa) (w 0x23bc14a82b6936f 0x2f76157826497b7 0x1f663ec82af1799 0x2e761a183471739))) (q (q (w 0x11225efc0d1060d 0x16341854be18806 0x163606884268617 0xdba45cc8b904bd) (w 0x102c1844be3808a 0x147c4d9863497cb 0x2f9e2d986449367 0x2fa62cd84c11305)) (q (w 0x2fae2d982e30c89 0xaa606f82a904bd 0x2ea42d984d117b1 0xbe414a82ad151a) (w 0x2fb6077880a97b3 0x9725f7cac317a9 0x177431488b9171e 0x18c5c64bf18bb2))))) (q (q (q (q (w 0x2fce0d48540971b 0xc4618885930a79 0xcaa5facb6511a9 0xecc2a84bf7874e) (w 0x1d342d64bf9876e 0x2ff6270852297f7 0x6a25ffc5010881 0x30420d4c0183f2)) (q (w 0x173c3b04c038636 0x1cb451385fa8ec3 0xd52603c51f180b 0x11742fe4c098796) (w 0x15ac4374c0b8be2 0x270c2098313181b 0x303e1fc895b0e2e 0x1326267837b0991))) (q (q (w 0x1d9a267c4dd0ff9 0x6da608c51f0e5e 0x15d44334c138642 0x305e21a8335182b) (w 0x2dba60cc5cf12a9 0xd7c5598495076e 0x1e0c17684130a7a 0x270c4b086f30e8e)) (q (w 0x1c5c38d8a610dc2 0xc4c14a842f0e3e 0x21bc5f883350a6a 0x218c2ba856b10ce) (w 0x217c16485ef10e2 0x199451987db0c2a 0x17c443583f90bb2 0x199440f8adf10d2)))) (q (q (q (w 0x2a7c4304ab390ee 0x2dbe33285fc95bf 0x28ba54fca9f10b9 0xfe451446598cb2) (w 0x307613c885e9837 0x12a45694c1f90ba 0x15d443b4c2189da 0x19a43134c2392a6)) (q (w 0x6146118860984b 0x309e25c842a9847 0x189a614c5990c4d 0x9bc58d45c78b8e) (w 0x13b45594c2b8866 0x196455d887b10d6 0x2174236866516de 0x21844a9827510ee))) (q (q (w 0x217c0b881850ffa 0x21ec3b1886a9567 0x21e423686591576 0x1f6c0b887fd1566) (w 0x1d8e0c2886102f6 0x2ace1898bdb0e31 0x1d8c616c95310ed 0x21823b1c18510c2)) (q (w 0x30c60c28c2f92a6 0x9842b584b71689 0x21744f4899d1612 0x176c2ee885f04ea) (w 0x26a46188877158a 0x308c28c876310d2 0x6da3b1c18510c2 0x19bc61649a9806e)))))) (q (q (q (q (q (w 0x1d8e0c288610ec6 0x1c725a2c33510e1 0x106238ec5cd0ba2 0x14f42e7873d0e22) (w 0x21da30ec71d0c3a 0x307443b4c238bf6 0x30c62b08870983b 0x28ba619c31306c1)) (q (w 0x9bc2aa4a2f8cb6 0x1d0421784350ba2 0x25a42184c3592d2 0xd8261cc729186f) (w 0x10d4074812d00ae 0x21c44b486f1066a 0x147c2ae87290e5a 0x122c186835b0656))) (q (q (w 0x1bc62138425074a 0x1b524b7c96f0a41 0x2b7a61dc85f04ea 0x218261eca9d145e) (w 0x138c13a887b145e 0x111408687fd10be 0x1d8c43684030be2 0x1d8c4368c3d09a2)) (q (w 0x30e661c851e987b 0x2a6a61fc33514d1 0x15d4433833507be 0x5bc3c787fd0202) (w 0x21c413a88610302 0x17f443585ef10be 0x30ec3b1886d12f6 0x31062ba832a9877)))) (q (q (q (w 0x14f261dcc3d1875 0x128c6034c3d8b22 0xbe42e08b669887 0x170654a85b3158e) (w 0x255c3008a530efd 0x3072529c4a3053e 0x133c4354c1d9876 0x311632a8a949877)) (q (w 0x2a74623c3f91871 0x199c2fe4c4990d6 0x31364b4895a9897 0x21e4627c6630bf9) (w 0x314e28f849b18a3 0x315652a8601150d 0x217c13a816f10c1 0x31660bc87da98af))) (q (q (w 0x10c438b89c314e2 0x315c3fe810109ba 0x1d8c436886b07f2 0x9d44308c1d10d2) (w 0x19c44fd4c1d90be 0x9e44308877183a 0x2a8a4fdc85f04ea 0x313a551c4d109ba)) (q (w 0x21e415d825f0bba 0x272a60ec85d01a6 0x219c18983df17b6 0x30744e5c49b0aea) (w 0x1e3c616885d10d2 0x1d8c436886f02ee 0x30764fd817910c2 0x31262f885ed1891))))) (q (q (q (q (w 0x21844a9856b10ed 0xd5260ecc1d02f2 0x30fa62bc4450792 0x138c5434c3f87f2) (w 0x2f6c6284a8798a6 0x219c1898a870e56 0x17c4605857510d2 0x1f6c2b5886f093a)) (q (w 0x21b44fd885d183a 0x3052543c8690ec6 0x1cac4e184130626 0x21ac1fc84dd0a3e) (w 0x15ac437849d150e 0x1d8c4368c1d0fb6 0x5b43fe4a8790d2 0x21e2543c78f150e))) (q (q (w 0x15ac627886f1396 0x31462f889cb90d2 0xf7c26d89a31539 0x270c39585250a3e) (w 0x314443583f9082a 0x268e434849d016a 0x312439880e90259 0x21a44e5856b0bba)) (q (w 0x21b44d18869093a 0x217460e87db0ec6 0x2a424d1ca8713f6 0x268c61649cb980a) (w 0xac42cc8b669347 0x2a1c5e88bee950f 0x207c43a82b10caa 0x53c5158488950f)))) (q (q (q (w 0x14dc0f0820704ca 0x4a515c37b0c22 0x178c37186430b62 0x97406b80cb0bba) (w 0x2574103859f04ca 0x28ac40f887517de 0x13444e5459f82de 0x207c5f7459f8b3e)) (q (w 0x6f43574a2b90ea 0x172c2b185a510e2 0x219c27083d513ee 0xc4c5488525167a) (w 0x2f6c3a0872f0c0a 0x1d743b3896d16ee 0x217c0f785fb0ebe 0x1ff451582f112ba))) (q (q (w 0x207443a816f0b3e 0x127440f887310c6 0x301a2cfc86f10f2 0xb743248c4989a2) (w 0x21d42cf8a8d0b66 0x1d8c436849d103e 0x314626e895a8b3f 0x1ff2629c10112b5)) (q (w 0x15b42cf4c5b82de 0x1e3c1ef88670cbe 0x149454384c90302 0x30743ed8c05093a) (w 0x268c43089fb10ba 0x2a1e3b1886d10d2 0x316a62ec75d0bf5 0x32c4ff4c5f89c6))))))) (q (q (q (q (q (q (w 0x3186602852493ff 0x317c4e54c6387be 0x138c4e54c6590f6 0x21a45438c6498cf) (w 0x30743ed89a310c2 0x219a543c76310da 0x21ac54e8871187e 0x19c460585610aea)) (q (w 0x21844348a2f093a 0x1f6c4d18a8710ee 0x268e3b1886d183a 0x2a1e01b8549036d) (w 0x177458482610d12 0x21744d180db0bb6 0xac46174c1d93f6 0x217460e85fd10ee))) (q (q (w 0x152c4d44c3f93f6 0x17a43148b09040e 0x30fc12f82650bc6 0x27ec42e89a301b6) (w 0x6341f280a0840f 0x4b408580490cd6 0x6dc19581ff00da 0x4c2a48037005e)) (q (w 0x2d245c584b30982 0x17a41278b09133a 0x1d8c43a825f04ca 0x27ec42e89a301b6) (w 0x2a1c130402f840e 0xae44ce842b0bd2 0x36c103802f0c46 0xbe4fd885d1346)))) (q (q (q (w 0x81e62a86571539 0x100c14a887910da 0x1a24543842b0916 0x217406d85e904c2) (w 0x2742e480a087cb 0x132c0ee82010702 0x544126818d057e 0xc40968261021a)) (q (w 0xcac003802d006e 0x43c0964031874a 0x11245d1836d0dc6 0x2c2406d881f0062) (w 0x122c2b58207133a 0x21b414a83e5133a 0x21e44fd885d0ec6 0x21844a98877005e))) (q (q (w 0xe9462040319346 0x2c244ce856b006e 0xc412f82650bd2 0x268c06d895310ee) (w 0xc643089fb10ba 0x36c2f482f704bd 0x17ac2a281b6813b 0x2c22100c2610d12)) (q (w 0x268c4fd885d150e 0x2b8432f887a840f 0x137428f87291316 0x43c085886b0ffa) (w 0xdb6195806d025a 0x27ec42e81b3040d 0xf9617b8264840f 0x1b8c42f836d040e))))) (q (q (q (q (w 0x128c06d8201049e 0x11fc43688790fb6 0x5e458483a50996 0x2744ce8763005e) (w 0x27ec42e89a30062 0xdb601b83e48403 0xc404e8b090402 0x27ec42e89a301b6)) (q (w 0x21ac54e86f08063 0x2c7c43385f10bda 0x2c2413080370d12 0x176c2ee80db103e) (w 0x29542e78c38813b 0x21dc17b8c2e8403 0xc42ee825f013a 0x268c06d876310da))) (q (q (w 0x1542018c9fb10ba 0x27619a8955165a 0x190c220810f1811 0x26243fe84d11546) (w 0x2744358403180e 0x1d0430d85ff0b9a 0x1d7c3ae896d12d2 0xd6c43887610bf6)) (q (w 0x30ba04ec5fd10ee 0x207c43a84d117ae 0xc460e85fd10ee 0x301c1f2c9fb10ba) (w 0x21dc0178879013a 0x268c0188c1d0bfa 0x27614a876310da 0x1e3c2a2c3df0a49)))) (q (q (q (w 0x1cbc5db87fd02da 0x21ec300861b0eee 0xbc43c8295013a 0xcaa04ec76310da) (w 0x2c2401b83a5040e 0x36c12f82650bd2 0x26744fd885d1346 0x268c06d825f0bd2)) (q (w 0x30ba103c9fb10ba 0x21b425187db02f2 0x21dc01788790ec6 0x17260188c1d0bfa) (w 0x17241ad809d040d 0x1acc4ba8882813b 0x147c61c87330b9e 0x1e3c160886b09ba))) (q (q (w 0xbe4074810f0ffa 0x4b43ed816f0302 0x1b40bc81ef03fe 0x2e2c430886f036e) (w 0x2c2422489530642 0x97c13285e9049e 0x36c4398863103a 0xc460e85fd10ee)) (q (w 0x21b44fd885d1346 0x172401788790ec6 0x21ea103c09d10ce 0x11f423f82ef0c8e) (w 0x1ff42658861176e 0x4b4085815112a6 0x2e8c1d286e300da 0x207c584899d0892)))))) (q (q (q (q (q (w 0x21dc3b1886d01b6 0x268c0188c1d0bfa 0xbc43c89fb10ba 0xa5404e88670b92) (w 0xc8c6094031840e 0x42c2678c388643 0x1b6036812d01d2 0x2a741f2835906dd)) (q (w 0x132c61c83770742 0xac096815101d2 0xc84215806d0dc6 0x100c130868910d6) (w 0x17a41fb8405080e 0x27443382070062 0x268c06d802f0b92 0x1d8c43689fb10ba))) (q (q (w 0xc6335862a805f 0x97c4a985e310c2 0x127443c87db0576 0x1194434848b0936) (w 0x21b4017846f10ee 0x137457b406d8ec6 0x19dc372831c813b 0x98434481b6840f)) (q (w 0x105401280048643 0xa1c4e186d70826 0x40407c80ff0e56 0x1ff426e8c390a3e) (w 0x218c40e82eb02de 0x119443483f90232 0xbc129845b10d6 0x30bc036876310da)))) (q (q (q (w 0x1b6017846f10ee 0x34c3ed849d1835 0x1d8c436806d016a 0x116c435846510d2) (w 0x307c017846f10ee 0x1b6017846f10ee 0xa1e43584dd18b5 0x21c4189899f12a9)) (q (w 0x2b744aa435990de 0x13240d9859e87cb 0x4a40bc82650fb6 0x77442e8a8d1736) (w 0x21a443b8ba904f2 0x21d4229845d0bea 0x217c0178763103e 0x1d8c43682870cbe))) (q (q (w 0x317c43d428789a2 0xa1e3b1886d050e 0x40424e80c715a5 0x1174233886b10d2) (w 0x1d8c436827910ee 0x1f6c143885f005e 0x11fe0b787fd02f2 0x119c4358c5310d1)) (q (w 0x25a4603887708ba 0x21e4251851d0e52 0xf7c23f885d0562 0x5bc3ed878f0ffa) (w 0x1d8c43681790302 0x217c143806d10ce 0x40462d44c9805e 0x119c4358869181e))))) (q (q (q (q (w 0xa1c603887708ba 0xbc036886710be 0x3132143c76310da 0x128c62c44cf8202) (w 0xdc2a58bf68b3f 0x178c2f4862d0852 0x21a44f4826504be 0x19ac43c45c984a6)) (q (w 0x16f43ed46578b3e 0x18ac2e485e3093a 0x167c43c45c98916 0x21b414386570b92) (w 0xa1e264806d0ec6 0xa1e143847f10b9 0x290c23fc9551861 0x182c43d86390f02))) (q (q (w 0x11fa264c3f90bfe 0xc4c209870912d2 0x18ac245859910de 0x217a23fc3f90c52) (w 0x182c264887b0592 0x119c435886908fe 0x1b4433802f08ba 0x2184616828710c2)) (q (w 0x16fc321447f850e 0x2a7430585ed178a 0x11fc61684d108ba 0x2184017876310da) (w 0x30b4430447f850e 0x11fc33184c9850e 0x167e26e852288ff 0x191a2dfc28715bd)))) (q (q (q (w 0x17b432787fd05c6 0x134454e84dd0c16 0x294454f45c9885a 0x21b440f88750b92) (w 0x11fc14388610ec6 0x15842b583588b93 0x217415d87db093a 0x103c23885c90b7e)) (q (w 0x219c017876310da 0xd66216847f00da 0x11fe43484671859 0xa1c430802f06b2) (w 0x16fe2458c0686b3 0xbc1ac83f908fd 0x30b21acc28710c2 0xbc1ac886b08ba))) (q (q (w 0x21a21acc28710c2 0x1d8c436846714d6 0x219c19a835910f2 0x132422e886b00da) (w 0x1d0c615447f805e 0x21bc18982b70e2e 0x5943ed829d0ad6 0xfe423f84dd0ffa)) (q (w 0x1b443383350936 0x1d8c436845d10d6 0xd6443c828710c2 0x1324017846710d2) (w 0x13242b0887110be 0x1b614e8a72805f 0x1b8a143c403088d 0x30da1acc0e101a2))))))))) (q (q (q (q (q (q (q (q (w 0x148c4e887290b9e 0xbc38587b488ff 0x17265e885c08993 0x193e24d8313136d) (w 0x21aa32bc3d50b95 0xc4c46b46d792f6 0x55c0de8ac08dcb 0x1acc1eb86f184e6)) (q (w 0x1c7c28e83110d16 0x30d44b187290e6a 0x1a2e0778535066a 0xf5c36786ad0de1) (w 0xc4c32788ef07b6 0x1a2c435897b10d2 0x21dc4398863103a 0x3bc13b885d04fe))) (q (q (w 0x10d2345c02f0f6a 0x25a443586ad866a 0x1474434872912f6 0x5f43c783df0c9e) (w 0x1324430868b0fb6 0x9dc42e827f10ee 0x193e01787b501de 0x2a6c1ef817d0f1d)) (q (w 0x218401787b501ee 0xcd4345c85f0992 0x1c2e13f885e8de3 0x30c23b1c02f0f6a) (w 0x21dc4bd886b0de2 0x21a425187db0ec6 0x9dc42f46f18936 0x219a4a9c85d11af)))) (q (q (q (w 0x196c2fe84630de2 0x21a43b188770bda 0x1bc626488610936 0x262601789530f69) (w 0x21a24cfc5391455 0x9142ea82a914f2 0x7bc2b088710c9e 0xb7416f895d0ffa)) (q (w 0x270c42f899f0582 0x2624157851f0e56 0x21d432d857510ce 0x1bc42648861103e) (w 0xaa63858876848b 0x91601787b5048a 0x1b944bf86d710d1 0x15d443888670c9e))) (q (q (w 0x9fc07788770ac2 0x257442f87fd03de 0x21d451582c105be 0x14e42648861103e) (w 0x1ca44b4872b1386 0x1ed412287db0a3e 0x308a122c6f1005e 0xb7411d8bd90bda)) (q (w 0x207c43a8245151a 0x147c32f872d144e 0x254c26488610de2 0x1ed2122c02f0f6a) (w 0x30322eac02f11ae 0xbc3da82a9048a 0xad4262899a848b 0x1ed415889528c9f))))) (q (q (q (q (w 0x2dac2e046d7805e 0x21d42f686d7178a 0x91443c8655103e 0x1ed415484c910c2) (w 0x297428f4245805e 0xbc15487b48b83 0x2b0c36a8bd48daf 0x255c1608c0d0a72)) (q (w 0x1324430881f10ea 0xa5428f87291316 0x91443d860114aa 0x1ed446b86d710ba) (w 0x3dc60b46d5805e 0x17bc435885f10e2 0x25a401787b50be2 0x1c2e07b885e8de3))) (q (q (w 0x1b5c01787b5182e 0x30c5f7885c8e5b 0x257c20d82b50582 0x1b9453c83130fb6) (w 0x25ec22c886910ce 0x207c43a872d10d6 0x21bc333802f0f6a 0x91443d86d70ad6)) (q (w 0x312c61884c910c2 0x262c36a88790de2 0x1cac39489c312d2 0x1b5c26488610a3e) (w 0xad455a8952848b 0x126c24e88790fb6 0x19c4245802f0f6a 0x199e26488610dae)))) (q (q (q (w 0x2ad236ac1f916d9 0x122c2ea885d0562 0x14e426488610ce2 0x1f6a2eac6d7048a) (w 0x175443c84a30d16 0x21a44bd886b066a 0x19c42b088710cce 0x91436b84c910c2)) (q (w 0x3d434142458a72 0x1bec1ba878d01da 0x10d44df85508993 0x1b5c1228c0c8bab) (w 0x219c2ba86d6848b 0x1dc43da4245848a 0x2df418e4667805e 0x3ac08f806300b2))) (q (q (w 0x16626f8bc10d9a 0x199a075c23b05f1 0x21ec27187fd02e6 0x19c4333431d848a) (w 0x12740b487da8d17 0x21c419c867c8d9b 0x2f0402c855d0172 0xc3c35389c310de)) (q (w 0x1ccc39583150626 0x1b342928a4911c6 0x21a443383df00c6 0x1a2c2fe897b08b2) (w 0x1ff442f831d0f1e 0x21ec54e84e30be2 0x1ed44398863103a 0xc763338245005e)))))) (q (q (q (q (q (w 0x191c2f186891751 0x21ac26e87fd05be 0x207c43a897b06b2 0x15762f6865b09a2) (w 0x1f6c3c783df11b9 0xbc3da816902e6 0x1cec5f9468b8cce 0x1b9408f870f00c2)) (q (w 0x23bc3ed86a3017e 0xab4077853502fa 0x1ad442f887103de 0x1e3c34385611752) (w 0x218c43a83df07b6 0xbc3da881f10e6 0x135c2f6825309a2 0xc4c34587fd09c2))) (q (q (w 0x914333856b10de 0x238c08e8a1a83df 0xbc3da831303de 0x21a460a856b10de) (w 0x199c122855d023b 0x5a461d41ef863a 0x128c43487db12f6 0x122c4d688790936)) (q (w 0x91418e865b03de 0x2d1452441ef8cce 0xf7c0318abd0946 0x1f6c3c7861310f2) (w 0x5a40b98647150a 0x219c26e87fd05be 0x21d44bd846310d6 0x134401787b5103e)))) (q (q (q (w 0x199c32d8a2f048a 0x47608e831d8bda 0x126c231c9ad10f1 0xc74434811d0916) (w 0x1b6c02c411d8cce 0xc3c35389c31782 0x238c399872b062a 0x219c1ef80630a4a)) (q (w 0x17f40b984590f1e 0xec4398863103a 0x2a7442f85f103de 0x1ff4366802f0f6a) (w 0x91408e887b09c6 0x16633386710cce 0x1644348451154d 0x138c2f887fd0226))) (q (q (w 0x7bc08e887b153a 0x1ed44a9824509a2 0xbc3da82a9005e 0x25a43a08ab680b3) (w 0xc5c05e8026823b 0x1a0c0d2807d00c2 0xf041ba81bf13ee 0x2c6c09881350266)) (q (w 0x55c0ad83110aa2 0x1c6c35989610e8e 0x13b416a871f0e2e 0x5d429a87fd0c96) (w 0x219c19a856b10de 0x217c43880f70aea 0x2b1451785ef10f6 0x21cc431881d08be))))) (q (q (q (q (w 0xabc3ed802f0f6a 0x207c43a8a8d041a 0x2aec43582b110f2 0x21b43b188770ce6) (w 0x2b5c3da402780b2 0x19cc55d886b005e 0x47a03ec05910da 0x1e3c43380630e16)) (q (w 0x21ec32c818708d2 0x105438986a700fa 0x21a425480bf07f2 0x19cc55d886b004e) (w 0x1f6c43c876310ee 0x1ed414a82af0562 0x9e02c886d005e 0x1f6c07b80bf1309))) (q (q (w 0x164436817f10be 0x1e3c031802f0f6a 0x21b401787b5030e 0x172443c407d80b2) (w 0x17b440f887500fa 0x21ac32c846910ce 0x217c13f88771576 0x21b4330802f0f6a)) (q (w 0x117c434407d80b2 0x9fc43b865900fa 0x21b401787b510be 0x2fc08f407d80b2) (w 0x5fc3c787db00c6 0x21b401787b5030e 0x13b462641a580b2 0x5d40d287fd0d42)))) (q (q (q (w 0xaa20d2c05910da 0xbc3da81ef8ce6 0x3052154c05910da 0x1f443d80f7034a) (w 0x1644368abb10d6 0x217c13f887710d2 0x69601787b50552 0x234c0db81dd05d1)) (q (w 0x22e412f825d0ad6 0x9fc43b8ac50bba 0x21b401787b510be 0x12e431742a980b2) (w 0x1f401382a8863b 0x1644368175034a 0x7fc2b581b680fb 0x2b142ee88b904ba))) (q (q (w 0xbe402c886d034a 0x7bc36b802700fa 0x164436802f0f6a 0x1663a28636804f) (w 0xbc3da802712a5 0x9e01787b50ee2 0x30e203ec3130835 0x123c26981a587fe)) (q (w 0xaa607b843283df 0x116621180350849 0x1e1435982d502ad 0x2d92234c96b09c6) (w 0x93c5c544e18936 0x10a42aec26504be 0x17b606f82af0ac3 0x218a32cc0ad05f5))))))) (q (q (q (q (q (q (w 0x136c54846678aee 0x1a2e2548b648ce7 0x1962351c5b30c91 0x35c17d465981b2) (w 0x220415880308d6b 0x23a4240848704f2 0x121e13c88808063 0x28ec2ee8ba911d9)) (q (w 0xab4251803704c2 0x11943f1832b052a 0x26742f684290ac2 0x1b36470882f0cb2) (w 0x235436bca3509c1 0xc41bd86cd0db7 0x220424284830902 0x137461c46cd84f2))) (q (q (w 0x4ec40286f18202 0xca446c84a305f6 0x17b421484530fc6 0x1b5c46a8659133a) (w 0x120401883010d9a 0xc613c8881090a 0x2274333827911c9 0xbf417f835e8bdb)) (q (w 0x1c2e230899c8d9b 0x2394018818511b5 0x10aa018c89d0cce 0x239206ec0dd0646) (w 0x1cb644e866704fe 0xc601887458f7a 0x16442cc853d11bd 0x26423b1c30305fa)))) (q (q (q (w 0x22da3b8c30105fe 0x2394018878d84fa 0x992018c89d0cce 0x16bc321478f835e) (w 0x9f444e47db8be6 0xbfc21947fd916e 0x13f4324481f8602 0x21be0d6886290db)) (q (w 0x1b341ef81810f2d 0xa3c15781428d9b 0x1e5c43782648f2f 0x1d963b2854090df) (w 0x21be32c886f05f5 0x16f4147816f0281 0x196443780b104be 0x236c37888d88163))) (q (q (w 0x122c180846108a6 0x5e40b7813e8b7b 0x21be1ef88e28cb3 0x2012438c5f7088d) (w 0x12743b887e302d2 0x11ac22d88db11b2 0x11c2469c75d12d2 0x1f8a46bc5f9030a)) (q (w 0x115c46d849d02f2 0x23545fa88d311ae 0x2012469c75f1386 0x114c46c877102de) (w 0x234e3ae896911a6 0x2be09680af0cb1 0x2ba46bc0730259 0x2b435a40af80e6))))) (q (q (q (q (w 0x1e3c3b68796815b 0x1f8c51a868a8d6b 0x1d942fd468b855e 0x1a2c13281a10ecb) (w 0x2c446a830305fa 0x2c605686b511be 0x99412781ad05f5 0x23a4158868b84be)) (q (w 0x9e444080ad0162 0x1ff4018889d005e 0x16c42868648805f 0x182c15986288063) (w 0x9fc3de40ad8b42 0xbe44e802f0163 0x111a2d0c60b17d5 0x111235ac4450792))) (q (q (w 0x144a3cbc5f108a2 0x1ff622284470792 0xbe017866711c9 0x237621283a5084d) (w 0x302a4a9cb950849 0x144222497b8cb6 0xd2c221497f8882 0x44e089844a930b)) (q (w 0x189a4c4c04f088d 0xcaa4c8c32b074e 0x27724cfc5990b36 0x197c3c649a389b6) (w 0x255c13385d69353 0x1e0c13e8b830c02 0x136c52d871714c2 0xc0417f89a911da)))) (q (q (q (w 0x227433388e50606 0x100c22789d284cf 0x35606a8a0e9353 0x19624dbc27d11c9) (w 0x100c229899d0902 0x9e444086db13a3 0x26dc45b8b8111d2 0x1d1446c88e5001e)) (q (w 0x2274333802f04ce 0x3c4e8848684cf 0xad43b1862e8db7 0x122c24e88e90fc6) (w 0x270c4b08b6509c2 0x1b6c46a85fb0ebe 0x199c472802f0f1a 0x121a15ac267113a))) (q (q (w 0x138613e88b70562 0x26b4575867f11d9 0xc0417f82791102 0x1386270878d05fa) (w 0x120413e8659116d 0x23a2270c00f09c2 0x239446c84e10dae 0x1214240842489c3)) (q (w 0x9f40b788b6890b 0x119424280ae8cff 0x2bc36688d0815f 0x9e4122888101b6) (w 0x1c6c13e86f3116e 0x19fc40284dd0ee2 0xad446c84e111aa 0x227433388e5005e)))))) (q (q (q (q (q (w 0x199c47280b104ce 0x199c4db402f913a 0x17844bf40b1913a 0x6143c642458bb2) (w 0x227433388e50e8a 0xbe01788db04cf 0x3a4087881f11b1 0x1216157878e856b)) (q (w 0x2ca270c56f10c5 0x424065824f0816 0x1b3627c85328167 0x172a36dc599175d) (w 0x43c4c247458442 0x12223b8c4f70ec7 0x1922244c4f50c22 0x25fa1e3c3c5078e))) (q (q (w 0x26d431d48d18812 0x1cc60398730930b 0x2ce22d0c6510b41 0x13444bf49b58ca2) (w 0x4b458382b4936f 0x19fc03588050b7a 0x220406d82b10d16 0x9f413c8863116e)) (q (w 0x1ef444e866711ca 0x42417d42b58e5a 0x101c34245bd821e 0x1ac03782fa8cff) (w 0x201408088d885f7 0x22dc096816f08a6 0x9e444080db04fa 0x1ef433388e5113a)))) (q (q (q (w 0xbea345c0e90e5a 0xbc074868b0cfe 0x9e444080db10c6 0x1ef433388e5113a) (w 0x137428f467f8e5a 0x25a440287290d17 0x2364342881f020e 0x236c01780b3080e)) (q (w 0x1cb43de80db04ce 0x2364557881e805f 0x6b40d785bd11be 0xc0c17e82610342) (w 0x207a4e8c72d0f7a 0x207e33388e5160e 0x11f44e9c3550881 0x27a646e84cb0702))) (q (q (w 0x75454681c50bd2 0x2e2c2ae8be105ea 0x168c08785bd02f2 0x177440f88d908a6) (w 0x99c470882f13a2 0xbc17d80db056a 0x22dc13c88810cfe 0x2394431848b04fa)) (q (w 0x1cb43de889d0cce 0x236426e8a68856b 0x4b40b78453100a 0x19fc01782fb056a) (w 0x218c45b888101b6 0xc0417f827d04f2 0x199c472826711b6 0x122c39687bd113a))))) (q (q (q (q (w 0xad61e385ca805f 0x235417dca350825 0xbf4180848b005e 0xbea017c66711ca) (w 0x1b5c46d42fb8936 0x16f633388e504ce 0x17a44ce88d30f19 0x1ef406d802f04c2)) (q (w 0x25842a081a10e5a 0x237c17e83030ebe 0x239444e85fb09c2 0x23a42de88d50cce) (w 0x227433388e5090e 0x23b45838a5a890f 0x9e445b8881135a 0x227418082ff04fa))) (q (q (w 0x99c46d8487005e 0x2822243c66711ca 0x22da270c0db08a6 0x1cb43de80b102f2) (w 0x127451a8bf48163 0x138446a80b10fc6 0x121c46c85ed1102 0x236c39687bd005e)) (q (w 0xbe33388e504ce 0x1db2058c4090889 0x2c1c21942678196 0x16f633489f2890f) (w 0x182c2cc86510c4d 0x199e10c85ac8bdb 0x108a33fc4670bf9 0x36c13046d78972)))) (q (q (q (w 0xb401a812c8e5b 0x1e361bd8512805b 0x2e5a398c7310259 0xabc3f147bd89fa) (w 0x3400b86ea8fc7 0x1baa402c90d0026 0x2f9240fc0cb01ae 0x17dc2218445069e)) (q (w 0x218e11b89e6905f 0x108601a84210659 0x15442aa82190381 0xade24d82b69103) (w 0x3400980170e01 0x344342489d8f9e 0xa340f64685880e 0xa3631586270412))) (q (q (w 0x234e2fa840917fd 0x2356300829f1479 0x2c0246cc3df0a45 0x26fc21a48db87f2) (w 0x295246fc3351636 0x147a474c4a3053a 0xcd42aa48ed89c6 0x2c224e8c1970326)) (q (w 0x2c2441b49e788ce 0x6442a0830d0626 0x3843df49fb832e 0x28262278be08f7f) (w 0x2152224c4650891 0x16443008b590b32 0x21443328c0a941f 0x20940c2882904fa)))))))) (q (q (q (q (q (q (q (w 0x27442ba8832944f 0x20cc4fd88428aeb 0x258440e857b0ae2 0x17bc42385750e86) (w 0x289c41d8b6f0bb6 0x17be2f482608aeb 0x20a24e8c27d1051 0x2144412827d030a)) (q (w 0x27ea2bac57513f7 0x21422bac57508da 0x1ec4412866504fe 0x9fc41246658aea) (w 0x289e2ba87b113f7 0x150441b830d12c9 0x258453082a907f2 0x2c6c19a87430e92))) (q (q (w 0x20cc42188471076 0x15ec2b885671576 0x19945138851103a 0x6440c985750f62) (w 0x2072154c825032e 0x17cc54a45758aee 0x90c5f746658b5e 0x63c15882f915fe)) (q (w 0x212c0c78bd11096 0x214442c89d10c16 0x18a20c7c8250aea 0xb5431c85ff141e) (w 0xac40b787fb09c6 0xaa441f818f104a 0x1d744c5875f12c2 0x209413f87b10bf6)))) (q (q (q (w 0x20944e8857510a2 0xd7a0c7c57510a2 0x198c0c742a9872a 0x9f433588288ff7) (w 0x63c41287fb10a2 0x1fee06b8264831f 0x175a414ca8f0aa5 0x20fe0cb819507f2)) (q (w 0x212e30084db0c69 0x207242cc5651039 0x27ec428481d8ade 0x17ec42849658aea) (w 0xfec2eb49d18aea 0xcfc374868f0c06 0x10b42d188370626 0x21244168003032a))) (q (q (w 0x2d642c989650f62 0x1d7c4b08541061a 0xef40c788550322 0x1d743a085550aa6) (w 0x2074421819713a2 0xe0c98859108e 0x180430189a50b59 0x164c424882d03ae)) (q (w 0x21543af896116b2 0x15542a983bd031e 0x65c4e8875d0e82 0x2164423881d1086) (w 0x1194584418f8326 0x175c41f83f7106e 0x20ec19a8833031e 0x15042aa830d0006))))) (q (q (q (q (w 0x1d7c3ae89610e82 0x210c4b287b113a2 0x64c42c8847103a 0xe0cb8191032a) (w 0x63e42882791049 0x63a0c8c5b3158d 0xe00188210aea 0x254a0c7c3a90655)) (q (w 0xe94210419381b2 0x65e2018796832b 0x1992056c6550159 0x36c40f41d78ca2) (w 0xea632e884e867f 0x1daa210c4b30e4d 0x12945bb45558c16 0x199632a8a0a8aeb))) (q (q (w 0xdb2374c0db10c9 0x197c5e84035806a 0x11fe26d847e86db 0x14522e4c65f0b91) (w 0x1a5a288c5110702 0xe3c5bc4515880e 0x1c9e2fa89b48d2f 0x1dae246849906e9)) (q (w 0x2f600180bd169d 0x37c15d8ae91419 0xc1034797898a 0x1ec63298a4a840f) (w 0x207619583a70c5d 0xcd420080ed0865 0xdc2a4832a903f 0x36c58488dd0a93)))) (q (q (q (w 0x154619a85509043 0xfdc44f48258a6a 0x1d744b4842f06be 0x18ba416c7670dea) (w 0x28a215cc59d0572 0xf2450c48338ba2 0x293a41bc447088a 0x256c21780ed0676)) (q (w 0x1c94278483b8006 0xcd421944f18d1e 0x20fe0708bde8e4b 0x20fc21483670849) (w 0x17d4204844a86cf 0x58c0b281429087 0x186c01286c48287 0x25b44e184150826))) (q (q (w 0x1a6406441638006 0x1a8a064c0030cee 0x19de1568a8d12ba 0x36c270845313d1) (w 0x15dc2fd892a8d33 0x245458d87410eba 0x6ec0e289250d32 0x23d4546886303aa)) (q (w 0x1bc00589291246 0xabc158824d0bba 0x112406d81ad04ca 0x27a234cc7bf0bd2) (w 0x45c0ea8a8d038a 0x254c0b782f5070e 0x1c0058459025a 0xabc15885dd00de)))))) (q (q (q (q (q (w 0x112406d81ad04ca 0x20a362c7bf0bd2 0xeb620e8039075a 0x248420ec4a3176d) (w 0x211e3f4891f1016 0x24dc45486d1101d 0x1bd437987491636 0x201a368c33506be)) (q (w 0x24043f28903083a 0x24fc20e88109093 0x212436887ef127a 0x19142e583d5108e) (w 0x7160dd81c50452 0x1e9420ec4a318c5 0x2b5447e87f31286 0xc9c29b81c5151a))) (q (q (w 0xeb4214830d0652 0xbbc17a82f703aa 0x1bc005818102de 0xab414a85e30bba) (w 0x6b413282af0562 0x1efc2f4844901b6 0x7520e2c46708a6 0x162c54688630452)) (q (w 0x15bc0e28698864f 0x10a20e2c0070d8a 0xe1418283ad8996 0x90c0ea437986f2) (w 0x11261958428870b 0x1a6627184dd1241 0x1a6440584db1035 0x2bc42b287ee8d33)))) (q (q (q (w 0x250a362c2af0fd2 0x2a3456a87f31886 0x19140ea86990386 0x5bc17782f505ee) (w 0x17a41bc806b064e 0x9842ee85e3033a 0x71406d8267035e 0xa94158846708a6)) (q (w 0xfd42e546d1855e 0x2a341be83830b12 0xbd417b81d50386 0xde403583270302) (w 0x9840ce85e9049e 0xac423281c501b6 0x1912193c2af054a 0x252c17783f585ee))) (q (q (w 0x128c2148a3b0bb6 0x1fcc4a1832b0996 0x162c1be8387128e 0x119c23280db0b1e) (w 0x1fbe15782b1052a 0x1f5c3ef81010d89 0x1b161578c070946 0x1b145958af11279)) (q (w 0x297a362c6990562 0x253c251880b87be 0x25343fa88b10f4e 0x1564362c6c5102e) (w 0x8c44238849009a 0xabc15882950c8a 0xf2c1a848118386 0x204411780550aae))))) (q (q (q (q (w 0x17842f283090386 0xd4402a45578bb6 0x213e11785b51023 0x143c1bd847d0891) (w 0x211c362884890a3 0x8c404c88510c92 0xabc1588295109e 0x155c1bc85650386)) (q (w 0xac4233845308ca 0x1fbc4318a8d055e 0xc9c0cc82a5038a 0xbbc0b781810da2) (w 0x26606d812505ee 0x5041bd84810891 0x264240c4070d0a 0x11940e280db02de))) (q (q (w 0x1b4409282af054a 0xeb619583ac8133 0x155e3c484a30f51 0x26619381d30131) (w 0xe1c2c486290759 0x1e3c0e2817906fa 0x36c12f85e90bc6 0x19ac0bc84ca8d0b)) (q (w 0xe1c19584290d0a 0x1e3c23281c506fa 0x36c04c825f0bd2 0x2534405894e8d0b) (w 0x205c4ca88b10f4e 0x1b1425187f48d8b 0x128c3f246c5929a 0x1cbc29183df1202)))) (q (q (q (w 0x301c2fd85570ece 0x1a640bc81810d8a 0x1194207866b0cbe 0x155e0b7845308ce) (w 0xeb61bb83810759 0xd461bc805506a2 0x10d2362c699180d 0x40419a851d1362)) (q (w 0x247449d87a707be 0x1b1440b89951162 0x1a641a88a070916 0x4ac4ae822b0aca) (w 0x87c0bc8181024a 0x7b40b7855705f2 0x9340d582430d0a 0x9942f185e9049e))) (q (q (w 0x2643c7825f179a 0x11940e280db081e 0x249204cc46708a6 0x25842b2853f0a6a) (w 0x10d431487170b22 0x13b457c832f125a 0x2574115892f00aa 0x210449482c105e6)) (q (w 0x28da1a8c1c31246 0x155e08084ed05aa 0x262c2ab865f125d 0xbe42fd875d12d2) (w 0x4941a846859256 0x5bc40681010d0a 0x1c0c43181ed00d6 0x93445381a10356))))))) (q (q (q (q (q (w 0x97c13285e3049e 0x24a40e280db0f1e 0x24ac22989151082 0x2be21a8c4670132) (w 0x1b16276868585aa 0x191c20285bb0a1d 0x2ca2368c5eb0c8a 0xeb442847ef855a)) (q (w 0x17842f286d0875b 0xabc15887ef075a 0x213c32447ef951a 0x1fbc2ed85f3075a) (w 0x1c0c0e186c5125e 0x36c193848104ae 0x114c48a8465038a 0x2a3415784671256))) (q (q (w 0x24a415282b1125a 0xbbc04c880d1082 0xc9e095812506a2 0x1c0c1d6c1c303a9) (w 0x4ac1938267035e 0xa944318a8d038a 0x264420892906a2 0xd4417b8099114e)) (q (w 0x19dc497409982de 0x11f448a88a7075e 0x2bc49689530166 0x122c14a82b105ee) (w 0x99c374825f0a2a 0x36c007824f080e 0x20340bc88411252 0x2be0e2809902de)))) (q (q (q (w 0xbbc17a85b30461 0xc9e4208929151a 0x9942f485791041 0x124193835184be) (w 0x36c035812d009e 0x71405787030132 0x26406d83508093 0xac4362892c864f)) (q (w 0x2034024892f064e 0x229c087891502de 0x26406d806b025a 0x1260e280af0e06) (w 0x19fc2bd85db1041 0xd4617a82f703aa 0x9942f4857b1041 0x124495835104be))) (q (q (w 0x1c0c035812d009e 0x2640e280db015e 0x109c2bc832a8093 0x1e3c12f85e911ba) (w 0x297c4a740af81b6 0x179420183df0da2 0x208447f85db0bc2 0x1fd40f684a30af2)) (q (w 0x205c4a188b1129a 0xbbc17b83510f4e 0x73c0e9818102de 0xabc15282b1055a) (w 0x12405782570332 0x7b20e7c1c50132 0xe1c0358863075a 0x17a4127895306f2))))) (q (q (q (q (w 0x73c1308257833a 0xab415882a5055e 0x2640e280db015e 0xa941578256815f) (w 0x99413082ad0562 0x73e04c81c501b6 0x1a6212bc30906f1 0x17842ed84d10c8e)) (q (w 0x1fa4621891e86a3 0x20841fb835115ea 0xabc024810f0af2 0xbbc0b780af0562) (w 0x74c09680e905ee 0x26406d81cf064e 0x95c2bc85148093 0xc9c15882af0092))) (q (q (w 0x2640e78199035e 0x165a024c0db038a 0x17442a0853d03f2 0x2be22686d68133) (w 0x71602780530885 0x73e02280470885 0x95e07884e50861 0xc9e291838f0a3d)) (q (w 0x2b021a8c00315c9 0xc58843798006 0xebe0018ab8875b 0xff2002c0030009) (w 0xc34143fd8006 0x1206001867c8863 0x1b1a2cbc0030d01 0xc44146778006)))) (q (q (q (w 0x19fe00186c88cfb 0x27da0edc00303b5 0xc26446818006 0x13262f88c4e8007) (w 0x1a0e3e884531239 0x1a0c22884670f89 0x1b1e2b789348d07 0x22c4364c577004d)) (q (w 0x1ba614086d184ea 0x144a3f7c2751161 0x2940ab480b88fa 0x12043a740a58146) (w 0x1c1411986809043 0x1ea2382c523064e 0x1e9a3d4c90107be 0x1fd43e8884782ee))) (q (q (w 0x115622a8b6e9093 0x5c00680130e05 0x10c41ba484f9252 0xf5c198835e90a3) (w 0x216650187b490ab 0x19543d987cf06da 0x64462248658562 0x20bc1aa84428323)) (q (w 0x13a4198842e905f 0x1a6e002869a9107 0xff2064c0a30191 0xc54630841507ae) (w 0x89f861e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,465523892125557326400555437718122614956036),(2,1769950938648330244),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(19,168),(22,972885831676248197),(23,67),(24,1153061706232479903),(26,1157533419083047045),(30,1612345298024325127),(32,130868802688602808906743815),(36,8265100717857529208985),(44,1616862093402554430),(54,14020097521897586565149),(62,12544240884268099248148),(66,1067447680156934276),(71,67962582286406772106685809587392741382),(73,38884340957047103400135936313234882695),(76,110025384225213620800815172),(78,4464548962836026744854),(82,10551960982613777358867),(86,1148557008569901229),(87,9335065929424987373764),(88,9076798003793396162710),(89,968373436022988947),(94,14942159953224739758086),(100,163423802254450953630540414980),(103,7969952819276588228755),(106,9335025395928627650713),(110,8117540287063193264261),(117,1153027620231151791),(121,8191327264457543114887),(136,7932901679850289528979),(137,74357129229057803179778183),(139,117658348609669),(141,12617964804669589102613),(142,15237506057473788264470),(156,9224371956933029240979),(161,4503234731298638596562915014361230),(163,2048756128993477216217928327995414),(167,102265185853589),(177,38091780385586974664184160368549709326000882597894),(199,1026930679424852100),(200,631425893670486598187381924002),(201,5111721883152247919017174500581509),(202,125359158239381),(203,1121518367436087446),(210,3579091739248268337174),(212,1315079681447600132),(219,1026915284316102788),(220,1026919682631049348),(224,1324087980348203014),(226,999917878961823879),(229,126455515512999),(230,126455515504774),(231,999917878961578119),(235,140204712976574),(237,1751958533056086060),(247,563003285842878486),(249,14020088501504192159789),(256,37782510954696409709248534),(258,102266662445202),(259,247610980104290664207699984388),(263,1612345298225864751),(264,10551960975468025602070),(265,13134536697925876686916),(271,1153027620096827559),(274,77380661420849018577494191),(288,1053948428160475298),(290,1130525566757953671),(293,14905230450026009223186),(296,1144045712428351662),(299,12617982821817683009561),(307,1031423831812808851),(323,9076770979996407218326),(325,124826092160020613624643610),(326,633901773896631326170330546338),(337,117268165960611931365933084),(340,12101555048698482335814),(346,77380661366800326631866544),(347,15385147560759206117436),(348,1153060607593193645),(363,8633945526239057166495),(365,1612349146651205702),(368,5192928282312435154891671529078943),(381,4612231007314318606404),(386,887298196832829572),(387,896305396087570564),(388,950348591616016516),(389,15436906723),(392,13134644785966536564809),(398,9445872506202488479932),(400,8412530547011919970436),(403,193520556818509),(405,1026932878649892996),(406,1026937276964839556),(415,815235655193903188),(416,12027736546106405347334),(424,389300641935207681905832873525591345864708),(425,963883583378350214),(426,1035941177416278150),(427,1035945575462789254),(428,959366237707739270),(435,544758000333999643855835906182),(438,77078356106882335416688802),(442,15053020595190753755202),(444,2150128559605231334346751075393563),(447,932334193106534532),(450,869287647956467848),(452,119860593524899),(460,1153061707843354814),(462,126035128835749417312296977),(468,1148541614803321039),(470,3166850113202627131669033295454382120826470417),(471,314470321470415540720478142508),(483,1153061706366836926),(494,9371972920119111884869),(497,1117012568382709880),(498,886468435086361993005006110758),(502,68916741670855888258367620),(506,77078245480485827833741501),(510,262468981064678267941168398340),(526,4612231007313512865809),(528,9445872496856035664072),(536,1842008532686258180),(545,999917878962077846),(548,564567156693471053444235296900),(554,1139547611433017559),(556,990910679573217413),(561,9408830375624912994428),(564,38388006895662306190114838),(573,126035018123768025208995866),(575,38386973832971928358608918),(576,1787965337157812228),(578,8449478080004202143892),(579,544983389171138582),(580,9408852908469007302810),(612,139104932790487),(615,15237433991083522973727),(624,990910129817165977),(632,2555846082366163931527589801771038),(644,7969961827575153287318),(648,1144037465621446814),(650,8412688192242479177875),(667,1135037413527748780),(674,1585320401322975249),(676,112163609419941),(678,940903649198873063455611125820),(680,13208364209366475923529),(682,9408969986663605567636),(683,14094852773211485429791),(686,887312492832915590),(688,66498779337639292866560134),(698,1878069770868924493),(710,7969952822025031950483),(715,1823994134176776196),(719,1585320400987488287),(720,1148557009710604447),(721,968391031027835033),(725,1648378493358686254),(726,1648386740299874350),(734,1139536614907412668),(735,121504155836510),(736,4686022487209388245054),(739,1153060609606779089),(740,77078356160948071067721890),(745,255041945254946268964603609110),(746,33249260510085932839911446),(747,1878068121400131634),(751,77380661366797577248817318),(758,140204712960220),(759,116010624778388),(770,1711436584052023325),(782,7707625167042179892444456842395668),(799,77078097816453000413569202),(804,1153061708313116862),(805,103367843513964111937658905),(807,1148557007496159389),(811,1153052362329686097),(812,981890832041975954),(818,631425893227580086235621040293),(819,1648386740299874343),(825,12987079838376353505309),(827,1819512527466643500),(828,12544222866021097381908),(829,129659876868988179732037639),(830,389300641935232441916208542080267184160785),(831,1842030525603495980),(832,262470492037476332793191841836),(833,977398225181523992),(834,4686036011202409586719),(835,14352044320389790793794),(836,99517749108884),(837,1585320401323089951),(838,31133234447846165530722324),(839,14499618272979467206722),(840,14794766178158820032578),(842,9924825742699498405954),(843,14021128846212858519629),(844,1144031963700273247),(845,163424406791147737239764647940),(846,3252503),(847,3350807),(849,1153061707239112879),(850,250089580118232965955266461704),(851,3547417),(852,3350811),(853,3547421),(854,12618036868861838041110),(855,1612349146651205670),(856,3514655),(857,3547423),(858,9076770979996205965462),(859,3219749),(861,3350821),(862,3252519),(864,3350823),(865,14942340130748496445506),(866,4686036011201939824671),(867,136350784225380),(868,249),(870,77380661308244735987212496),(872,8053596213),(874,37480722203628425615786021),(875,9335065929974743187652),(876,3252551),(877,1153060608197230779),(878,129202415255684),(880,3547457),(881,92368775725188),(882,102762421323924269040902169),(883,900800198816596040),(884,532533),(885,954843394345042004),(888,3579082729299630284831),(889,3481929),(890,3514697),(891,864771401797632064),(892,1134987379439861884),(893,14610298737421724516418),(894,1143994578694602878),(895,80273342496822),(896,684627416702812184),(897,1008886589873487968),(898,3925075450783760369066426884277529020645908526),(901,8302025742199402438809),(902,3449173),(904,3514709),(906,4612231000717047078932),(908,3407993),(910,309517654471344368206515503124),(912,810728206269186100),(914,12618036865013211799574),(915,631425893227710709316847943839),(918,959366238378950809),(919,3514721),(920,564565947324798962360032346260),(923,15385071001765033975876),(924,3449189),(925,3481957),(928,3383655),(930,9445804952206936891567),(931,3481959),(936,1117012568181407864),(939,76169411045732989051043988),(940,9408893443614701092999),(941,9445872513899875238061),(944,563016480049487932),(945,8191327264457945718919),(946,544991086826258468),(949,123314344747336099095494722),(950,1031423831812767891),(952,8302007728900203028615),(953,12080586817),(957,15237582613719651172374),(958,633902378470275642222282490014),(966,9371954918370355814558),(967,1031427680908943508),(971,1153060607123431581),(972,139642339319839),(980,9298059812248247607377),(984,9408979023553500029150),(990,9445881522749001441487),(991,959366238378991749),(1004,106115020120092),(1005,1153061709118496990),(1009,869298644078583836),(1015,136347495440437),(1021,846776246755074181),(1022,5152341173534742346508954449985686),(1026,981901280825409620),(1029,9371954918371362455710),(1032,4665484109443757495728421985124487),(1038,633901773084911525537613578372),(1039,12618036865012607426579),(1040,1652857348336697348),(1042,13208364209366677250121),(1044,38387453520385336395939878),(1046,7647013178574725871260090027810886),(1047,4503229787095005882048728666259588),(1048,9445746397716005191887),(1049,544989986912116756),(1051,5152341173534668555026307715653782),(1053,31240779577655527425639675988981227375052806209540),(1055,7859209291242790887558),(1057,9408839397120100843670),(1059,1116979029519302672),(1060,1116958680164794384),(1061,14093884498193632993367),(1063,1008926177124515936),(1064,262470492037476332790507159556),(1066,12101501009351378804804),(1068,9445602264933595283480),(1073,8633945523490613698722),(1074,9408978994412616089624),(1078,9445881514501254799550),(1079,3579082721602109054984),(1080,8523368657784919343254),(1088,108209708004949294739537926),(1089,12618144951404268740681),(1102,981897982155882520),(1103,462804125736088163325895691330442594779142),(1116,103366241173637),(1128,9076798003793396162695),(1129,1148538315999994054),(1130,14020097521897922011165),(1131,7969898756286629200020),(1132,1585320401457192977),(1133,31133566489239492302766102),(1134,972894631594926228),(1135,31133566520765789206003734),(1137,3579082725450735714312),(1139,1116972980930379896),(1140,4612235510914549817373),(1141,881516073602648977986883854404),(1142,1585336894333091871),(1143,126037453485803870320500804),(1192,141295700901952),(1193,623989487689483388551901184148),(1194,12618036868861838114889),(1195,1720444885033271358),(1196,14093884498192558907423),(1197,1540282755446382614),(1198,9408893426020367302818),(1199,1720444882952806462),(1200,3416421),(1201,12618009843414641926169),(1203,9408812373322977894601),(1204,3383639),(1205,14093884498192760234015),(1206,3416445),(1207,1715924790651093072),(1208,1589839396126687324),(1209,4612235516962065334364),(1210,4612235513113774637133),(1211,5192928283521508548468786924470430),(1212,1153061708313116883),(1213,1148554808607121561),(1214,2576121061608684873056210097700872),(1215,9076798002144061571207),(1216,77380587570808037050065044),(1217,1153061709319864540),(1218,4685968444013859700798),(1219,9408839395470833500310),(1220,74356907868128918665224327),(1221,3383679),(1222,3137917),(1223,38388006873161902521286687),(1224,633901773896604304573170491524),(1225,1067469668241670228),(1227,8006697660041149349940),(1228,3137657),(1229,1148557007965921468),(1230,8117540287063797440665),(1231,1139541011276013700),(1232,1116958684728524830),(1233,115457101809195093984813111),(1235,106113140523038),(1236,1139528917520589001),(1237,140204712886460),(1238,1148557007965921461),(1239,66497598484775708381413400),(1241,4686022494356415168604),(1243,9076770979996205375583),(1244,977365238222078024),(1245,84119082500126),(1246,1540285504695230534),(1247,2941271),(1248,1603336998251692068),(1249,3416405),(1250,2892117),(1251,1855536379099578448),(1252,8006751703236677795904),(1253,544988887534706717),(1254,187473242849360),(1255,1720444885033402462),(1257,4990042282019735149658621567631494),(1258,8006751703237483102272),(1259,1720444885033402430),(1260,1153061709319864508),(1261,8191327264457543041159),(1262,14093884498192558989367),(1263,1148557008301686972),(1264,869281599769002012),(1265,689132662241525788),(1266,135802303979668),(1267,9187437930889862357145),(1269,7379386762146062336052),(1270,689132662241542196),(1271,9150274193224595308596),(1272,1603349094087557156),(1273,1153060608197492924),(1274,1153060608666992819),(1276,9408979019702189138082),(1278,9445705853218019000392),(1279,103366240968851),(1280,117110606307475),(1281,1153027620231151785),(1282,7933005284632488460420),(1283,9445872513898734166197),(1284,968391031363379333),(1286,9445872513898734067869),(1288,1153060607593390268),(1289,977365239832690760),(1290,2924885),(1291,30528992889958886600376340),(1293,3579082728199984545812),(1294,810732052009189428),(1295,963854439339966528),(1296,86321931223104),(1297,86321931223070),(1298,1153060607593250925),(1300,544986138151632916),(1302,77380587521269540660576461),(1303,140204444418241),(1304,1148557008301629628),(1305,9445872513899069612189),(1306,2793593),(1308,4685909891720206073878),(1309,572025880273715260),(1311,9076816019291618558130),(1312,274854729019115366590001463342),(1313,3449175),(1314,1724930340168572950),(1315,3579091732649990455304),(1317,9445881522749001547998),(1318,5829855722268025618455),(1320,9335106447525834768546),(1321,38388006895683748747452445),(1322,4612235510914550038588),(1323,4612235510914415722556),(1324,2150183033198643116711202311913476),(1325,12618144956902162448454),(1326,1589840495638200382),(1328,3514711),(1329,954848893111279751),(1330,1720513054888411198),(1331,188572754493532),(1332,3579091739247999860806),(1334,1711437685778645084),(1335,9335160511064878760114),(1336,12544222866021097578525),(1337,1711437685778513980),(1338,8412616123095850721344),(1339,1148555905367113890),(1340,12544240884268099321929),(1341,3121493),(1342,8412616116498780954676),(1343,1026930671908069430),(1344,810694665794953237),(1345,1026930671908069381),(1346,9445881522749001416894),(1348,37783433251362199170162708),(1349,114861087508179586625601596),(1350,8633945525140149616802),(1352,1585320401457291293),(1353,27808430166937916458303496),(1354,9445881522749001547966),(1355,702614874425565238),(1356,711616573504430103),(1357,3579091736498750930966),(1360,1531305793096949842),(1362,841868142865338991989878308928),(1364,846776246755106969),(1365,309517654545131344502293340220),(1366,972895731307806868),(1368,14093884496542821785631),(1369,54708505568571483967103049),(1375,38388006850631809420886047),(1377,1026924081684324520),(1379,9335106449725394895010),(1380,136904298913985),(1381,3121509),(1382,74357239914028594649227462),(1383,107606942186582415551791124),(1384,9076811512392852226198),(1386,869298644079460476),(1388,1139540462862303411),(1389,9261373529272213880982),(1393,881490688558545369538071666756),(1395,309521886043794948980335935524),(1396,138001327235220),(1397,841876607301413200737071677508),(1398,108211478892374323542409238),(1399,3088727),(1400,4464575988282216226838),(1401,4686036011201805647901),(1403,544987237797502998),(1404,572025880273731646),(1405,9076811516241478590614),(1406,103366240837765),(1407,1153060609606852796),(1409,4686035992510107934751),(1410,6896633338210592205112012689809490),(1411,2809977),(1413,4686017978111598256150),(1414,124806717800596),(1415,1585320401323122719),(1417,9408852906269715513494),(1418,14020088513048594579485),(1419,1031423832416747653),(1420,1612345298226036774),(1421,13208332683068834390054),(1422,77078097870502242115002530),(1424,27808430103887521675116552),(1425,7969952822021810364549),(1426,14093884498192089227295),(1427,1134992872366907446),(1431,106106496188432),(1432,4686035998008270356542),(1433,1531277205727518788),(1434,1585336894333083677),(1435,1585336894333083733),(1437,869299739899117598),(1438,1585320401255964703),(1439,38386973864499874327928857),(1440,77078171589914098054824056),(1441,1153060607593251003),(1443,14093884489946423025695),(1445,9445872513899875115196),(1446,8117540287063797440645),(1448,981897982156210240),(1449,1144034165945630846),(1450,9408979023552426025150),(1451,14093884496543291498527),(1453,14130629332913430413334),(1454,208915598762076),(1455,8117535783463566090397),(1456,9408965508355497582782),(1457,1720444884831576111),(1458,186923151433795),(1459,1148557009039663292),(1460,1153051260939010159),(1464,1148557009711120606),(1465,1148557008100319422),(1466,1139542110049312935),(1469,1603340847884836932),(1471,141295566192694),(1474,1720444882952659003),(1475,8117382613242311696448),(1476,990910129817288852),(1478,12101501001654058819601),(1479,9335119979764321132676),(1480,8117535783463230546077),(1481,1720444884026376251),(1484,1153061709319471277),(1486,579421832775745762476176982148),(1487,1837529677708247086),(1488,140204712566957),(1490,9076798001594171441302),(1491,1531274456948449348),(1492,77078097852481246535712930),(1493,12101519016052702380037),(1494,1153035865628205165),(1496,633901773896631307477961785506),(1497,609133602681357536391301628050),(1498,4686035998008270356540),(1499,4686035998008135876639),(1500,70730573144651400432124101),(1501,4746648413806832134428326526255252),(1502,633902378211913112959426248863),(1503,122408425186410819356295234),(1505,1121517267924459668),(1507,7268454065887834087432),(1508,1585335794821480477),(1509,1153056760309465214),(1510,12617949347),(1511,7822068058931142991945),(1513,138000857333908),(1517,126037194979185259254030404),(1518,869294244891959444),(1521,65289669010057028514799751),(1523,9445881521099733713071),(1524,1153061709319676109),(1525,9445881521099733590175),(1526,7895918079571503816727),(1528,77380587620352029118341288),(1531,1067478469435760772),(1532,1612345298024800335),(1533,1765480330611507246),(1534,1585320400517718047),(1536,1315111018065862660),(1537,12544240884268098854917),(1538,2891897),(1539,66526963810396),(1540,1076486768202145926),(1541,140754200223897),(1544,207264452165724),(1548,12618126945802657652809),(1549,544986138285875220),(1552,314474552120465838824252162068),(1554,1139548160517742812),(1555,9335065929974743072916),(1556,1153060609606852828),(1561,12101519022649973981192),(1562,15237474527328594346039),(1564,3579091739247999860758),(1566,1603411766250586180),(1569,563016480385122333),(1570,9408979023553499766974),(1571,3579091739247999885334),(1572,122603667464284),(1575,139104933036248),(1576,12618009843415648559126),(1577,12617996332616766644255),(1579,4990042280206309504225034221305990),(1582,3375225),(1584,66526963794000),(1585,544988887400390673),(1587,4686017983609156395037)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720930,get4 s2720930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f2a10ac2150b55 0x24060068b530bea 0x10aa49ec30f10a1 0x24fe19180d908ca) (w 0x21d24b2c279115d 0x1b641a049958486 0xd3c08943418df6 0x1b660808af68227)) (q (w 0x250a4b2c9651125 0x9fc45749a584f2 0x255c27383ae9363 0x127463049b58c6e) (w 0x27a606686dc93a3 0x250a4fbc5f30c89 0x17cc62249b19362 0x32c06b86dc93f7))) (q (q (w 0x14402681429417 0x180458a404d801e 0x4b2028c29515aa 0x224a0a1c109019a) (w 0x9f44574a0f8502 0x2322513c9431433 0x2ba4cac9951432 0x100c22c40af8806)) (q (w 0x3644f44a198972 0x28ae01181a893d3 0x7de0fb81fb0a7d 0x255251bc21b0d01) (w 0x257e4b4898b12be 0x97413080d3057d 0xf9619a83e4857f 0x40e19e810315d9)))) (q (q (q (w 0x21d44ca85771285 0x289e51388c8932b 0x97251ec57710e9 0x14c4c44a498bba) (w 0x25a43a083e49313 0x293e029835487cb 0x20ea52fc6010c31 0x165c35f431b8636)) (q (w 0x123c1d7483b9102 0x29ee53d8a7894d7 0x26c2543c313082d 0x2aca3e7c7cf147a) (w 0x300429e49b18936 0x169c31a4a8f8a82 0x124c5d34a9d89be 0xcf458c4a9f8626))) (q (q (w 0x2a9e20084809547 0x3b607680f50861 0x149207ac49b180d 0x19843244aaf8932) (w 0x289e51e8a26956b 0x24a649487cf030a 0x251a4d2ca3d1349 0x5bc3e749478cd6)) (q (w 0x2054080809c956f 0x21d4024890d156e 0x14643e78893144e 0x22bc51e89431252) (w 0x40e0df8102813b 0x85e10b821b0aa5 0x250c45782790139 0x364096409d947a))))) (q (q (q (q (w 0x172c24d8946956f 0x122c1ea84e1121a 0x16242c5851f0a46 0x1cbc49487cf132a) (w 0x235a2c4c5fb0ece 0x16244a148d788b6 0x289c04e891b147a 0x162651e894312ca)) (q (w 0x251e51e85fb1285 0x25960dd81a103a9 0xd524cac9e90f9d 0x27024cac99511ae) (w 0x163c5b049c18626 0x134404e891b0b16 0x138c4a582e50b12 0x79c0b2858b902a))) (q (q (w 0x24a42c487cf03d6 0x7ac0f3858a8b1f 0xdba2c5c5891252 0x227c47e845b068e) (w 0x106c01d806b061a 0x23842bf80b51416 0x250c04e891b0f9e 0x26244fc929147a)) (q (w 0x29e43438bdb0e96 0x205449984d70626 0xf7c3d2816d0ade 0x227c46b88fd07b6) (w 0x1cbc29283d5076a 0x1d7c3b389c312c2 0x1f3c470857f128e 0x21d42c4809d1236)))) (q (q (q (w 0x163c04cc7f3093a 0x250c4648a0f1252 0x2643e78179147a 0x269444940999252) (w 0x265204cc8af0132 0xb9a26bc7cf0706 0x205426b804d02de 0x261c2fb894b09c6)) (q (w 0x100c2298443088a 0x79c43a8099121a 0x24a43e7838703d6 0x1624268809d1236) (w 0x134432f8900809b 0xe0c08781090dba 0x138c4a5838706fa 0x162c4948589102a))) (q (q (w 0x246c3e7804d021a 0xfc064404d813a 0x10c419e84328133 0x84c209409d81da) (w 0xef44e741e78632 0x1a4439184ac83d7 0xecc24686fa8427 0x148c21783270a3e)) (q (w 0x165430c42e787f2 0x6843f1826486fb 0x105c2a080b5017e 0x270c17e8303116e) (w 0xb2431b42fd92c2 0x22cc4d688b48607 0x92e2cb824a8707 0x30a214dc29b06f9)))))) (q (q (q (q (q (w 0xcc4428437d8c16 0x40824387862a 0xbc3b58a590d3e 0x1f52000c48d0726) (w 0x12b63db87d310ca 0x31424a84a710a1 0x1f7c3298a32894f 0xdd226bc60b114e)) (q (w 0x18245ab457f861e 0x181c1de82128b13 0x1bea109c6390c76 0x223a249c4a50926) (w 0x104a252ca7d0ac6 0x26b4496457f8afe 0x22422c5c92f1116 0xdf4461458f970e))) (q (q (w 0x17b444b437d919a 0x262304c899111a 0x25a4209842f004a 0x2bdc3af875d1386) (w 0x9601783f90bf6 0xe1a04ccad504c9 0x1f5a19bc30f066e 0x19ac460461982e2)) (q (w 0x19b449746878cd2 0x195432988c08d23 0x1b7434888ce8dbb 0x3ee07d84328d23) (w 0x129a36ec5af13ed 0x16e43d844a78176 0x20ac4628a510be6 0x1c8e02689ad13be)))) (q (q (q (w 0x1ec21b2c01d06c9 0x25723a5c5f30b5e 0x1340f647a5809a 0x24e026809283db) (w 0x199216bc04d05ad 0x1345464665809a 0x1f8e0268ac68f9f 0xb823f9c04d14a1)) (q (w 0x13400642e1809a 0x4e0268012801b 0x1d6200bc04d002d 0x1343934759809a) (w 0x20560268b1c8e4f 0x2eea432c04d1761 0x1345d44875809a 0x224e0268bb8911b))) (q (q (w 0x9022e4c04d0b91 0x1341b64241809a 0x227e0268b9c86db 0x218a146c04d0519) (w 0x1340c84863809a 0x6461c78364809b 0x1eba1b2cb5d1289 0x22be4d387c702ea)) (q (w 0x23260bc81850fd5 0x1faa46bc00d0e41 0x23863e388c102f2 0x23020edc1db0545) (w 0x129c20b42a38b16 0x194c1f985328b17 0x3400b86fe91fb 0x243623588fc9203))))) (q (q (q (q (w 0xdd248dc2bb1355 0x2d9405c8319013a 0xfe460184150826 0x24a62b288aa8173) (w 0x1d744e189690172 0x134c26c85fb0ebe 0x1f3a05cc0270f72 0x192442c89338b66)) (q (w 0x1f543d782df0cbe 0x2e413f87b30f76 0x2cec1cc40b989a2 0x13c41dd811a8733) (w 0x25a420a84130632 0x1d7c3ae89c305fa 0x70208dc3f90bf6 0x165c12586bf03b2))) (q (q (w 0x14d416d8553067a 0x864551824a85fb 0x1d5417e85ad03b2 0x300c20a80a7013a) (w 0x1d744e185d70e82 0x25a429a83f90ebe 0x29e12985fb0eba 0x22ac44d86610731)) (q (w 0xdcc23c80a7114e 0x22d4268811b06e2 0x1eea053c0b90f72 0x29c13f811b915e) (w 0xcf424040a78172 0x1bec21980c50176 0x270c2ba8969082a 0x17ec1fc875f0eba)))) (q (q (q (w 0x1f2a05cc02f0202 0x5fc3d680b90aca 0x1f1c01387b90fa6 0x61c3c940b98f76) (w 0x2a4c2bc88a100c6 0x229c0bf87df017e 0x9c05c80f107f2 0x137405c827f1136)) (q (w 0x29e05384e509d6 0x1f5405cc27f1169 0x9fc13c87b683b3 0x1ee45408c1a8497) (w 0x29e053824b05fb 0x1edc125c2790f71 0x5bc2bc88068633 0x5bc40c433d9362))) (q (q (w 0xcf60538027067a 0x269a1b8c0b51835 0x278219ec0a7067a 0x5bc1b9c7ff018e) (w 0x11e613c88b28733 0x306c19e8399014d 0xe664e18a78867b 0x2182278c16f0ffd)) (q (w 0x9e444d46bf8af2 0x29d24a1c87f10b3 0x14e41fc82fb0d7e 0x209446242fb919a) (w 0x230235fc5a50b5e 0xbec4a3c80302e2 0x23d217dc0a7067a 0x270c53c833d8af2))))))) (q (q (q (q (q (q (w 0x24ce49982f89297 0x23d439285651249 0x4044a587170af2 0x9c1fc8185114e) (w 0x252e05382fb09ba 0x22ea4aec185125d 0x269653c89958af2 0x192432185dd0ead)) (q (w 0x1d042bc88bb0d7e 0x155432e89a50e12 0xdc4460886107f2 0x252c46789431442) (w 0x134405382fb09ba 0x2fc0b487ec814f 0x9c2b787c9101e 0xbee1fc8a2909ba))) (q (q (w 0xbea35fc56f126d 0x12143f542fb814e 0x2d43e380bf1246 0xab42ee888c890b) (w 0x6bc3c782611297 0x27a63d987c9134b 0x1e3c13087d91295 0x27a405f87ed035e)) (q (w 0x121405a84d102fe 0xabc3fc4485804e 0x1f5449b80bf0f1e 0x9c0538485016a) (w 0xbf217dcc1b05f6 0xbf617d87b704f2 0x121600b801311ad 0xbec17e827f1501)))) (q (q (q (w 0x15bc40742fb9836 0x269449142fd89ba 0x66413048d7830a 0x5bc17e494b833a) (w 0x2d4268894b11ae 0x5bc26e837285fb 0x287406388c886e7 0xbec01382fd06e6)) (q (w 0x9e445a42fb814e 0x15321b9c89905fb 0x6bc3c78b0d052a 0x29c17d86be8a9b) (w 0x4437f42fb804e 0x306a35fc0150016 0x9fc44d42fb85f6 0x250a4d2c7bb11af))) (q (q (w 0x270c209830d0a9a 0x17ec3af896d07f2 0x218446688c3016a 0x29e60d80a705f6) (w 0xbee3ef81691001 0x185425680bf04fe 0x27a4061824a93d3 0x27de141824a93d3)) (q (w 0x29c26e89e91835 0x2fc26b8a8093d3 0x282e30a84ad04fe 0x31c3e3817f0f59) (w 0x2b8a061ca0b0186 0x22841b7830d032a 0x2a4c197805700c6 0x1e4c40080f10866))))) (q (q (q (q (w 0x14b40c381750a5e 0x21f445383830562 0x14e430a84ad04fe 0x1cec38489690caa) (w 0x27dc1fc84150e1e 0x30e05389e90186 0x306c05f81690ff1 0x1fe20cac42d0d32)) (q (w 0x306c3ea80bf02fe 0x30c3ea8195125e 0x65612584ac8187 0x2d52125c27f10f9) (w 0x6bc5e687a51492 0x21f445482b1015a 0x13440ca828304fe 0x30c01380a70c2a))) (q (q (w 0x93443140c383b2 0x2f34132825f0cca 0x9e417d41958562 0x9c0ca84f1018e) (w 0x137405380c3016a 0x19961b68a0285f7 0x1b8a17dc2fb1835 0x19924f4c00d002e)) (q (w 0x19961588bcd0caa 0x287413c8185114d 0x27860b789e09417 0xbec01386651415) (w 0x1a6217dc0c3014e 0xbec4ae842d02de 0xbee4d280c38186 0x1a8a4aecbeb05c1)))) (q (q (q (w 0x283e3f98a0b85c6 0x2e844ae85dd04be 0x18544a8895d8c16 0x2d44a188cf1056) (w 0x134426e88031836 0x1df2513c0c3014e 0x2142514c5dd049a 0x270c4b081bf03ce)) (q (w 0x10cc16087170ba6 0xdbc2dd832f0c92 0x12f42978b51065a 0x275403988fd0962) (w 0x231429a88db1176 0x1fcc461877d0be6 0x6840d781ad0556 0x404514826104be))) (q (q (w 0x5c440184eb09ca 0x22dc26883f9081e 0x2184415889b1182 0x6ac2d082e083cf) (w 0x97c13285dd1452 0x31405d81e6865b 0x23043058a330fc2 0x233c60d8943016a)) (q (w 0x289c053869105f6 0xa143dc40a78186 0x29fa0f3c27d0187 0x15bc13e82fb8af2) (w 0xf44404433804e 0x270c2198412807b 0x29c1fc85fb0ebe 0x22cc2a688a8814f)))))) (q (q (q (q (q (w 0x153613e88b48867 0xbea2d0c2811131 0x2d442f84330a72 0x104c186896d1836) (w 0xfe42fd875f1386 0x10ce13e88b285f7 0x121a2e9c65112b9 0x14bc074836f065e)) (q (w 0x11ac03988fd025a 0xfe445388b514fe 0x14d42a04487861a 0x17cc0d088ab0d23) (w 0xaac514877d04c2 0x22064a58ae312ba 0x177451482e31509 0x252c3c782610fe6))) (q (q (w 0x18643f5494b835e 0x9fc3e946199446 0x1eea513c8b312bb 0x79c4d24a3384fe) (w 0x122c51389ad147b 0x2332528c0a70936 0x5943fb4a5984fa 0x246c3f04a7d9032)) (q (w 0x9f43ef4a81935a 0x294453e8a811236 0x127424d84dd0916 0x283c4d54a51814e) (w 0x5fc44d4a0f8ca2 0x1eea53ec8a703ce 0x1f1c0bf8a8d83ce 0x1eb253eca7d04fe)))) (q (q (q (w 0x29f653e87df04fe 0x29c53e84a9144d 0x26b40f3889a944f 0x29f6053848b144e) (w 0x26b453e827f1519 0x2944053848b144e 0x29f60b88800944f 0x29445138aa3914e)) (q (w 0x289c52886189573 0xa8e13e82a29577 0x6140b8827d1005 0x118e2318860957b) (w 0x2aec2548abd0545 0x2944053848b1572 0x9f45104ab9944e 0x2af613e88c09577))) (q (q (w 0x2aee4538abb0fd5 0x229c55d84a90545 0x289c52880a70916 0x2aee0bd87de8547) (w 0x6140bd827d0fc1 0x29c2548abb0952 0x228255dc2a3144e 0x22a40d088db121a)) (q (w 0x2436329894b04c2 0x4c1e3c221078d 0x12240e183a303aa 0x96c0a786ff0a66) (w 0x32c06b81270252 0x14d42538a169583 0x22a424381a101fe 0xfe44a58261121a))))) (q (q (q (q (w 0x135c42f84eb005e 0x1df42f988ab1452 0x29c24589df0556 0x2b0432984d102aa) (w 0xaac3f9877d0bb6 0x182c32989df0c4e 0x217c41388b30706 0x2944053848b09a2)) (q (w 0xa8c55c8155144e 0x9f423140ff9576 0x23f21c1c0a70916 0x68446d88bb13aa) (w 0x1c8c4a582611186 0xf1c0ea44638ca6 0x12240e183a316a2 0x4a40a786f70a66))) (q (q (w 0x32c06b825b024e 0x1fcc3be85db08c6 0x277c51486270556 0x2334415860b0ca6) (w 0x122c268827d030a 0xe0c0808155014e 0x2ae41518abb01fe 0x4b207fca51144e)) (q (w 0x1eda0a7c07308d6 0xe0e07f82a384fe 0x1374278827d10fd 0xf1e07f888b0706) (w 0xf1c28c827d1439 0x21fa1c1c0ff0706 0xe0c43e43c7850a 0xa0451040ff81fe)))) (q (q (q (w 0x118e13c88a68707 0x11ae11c823f03d9 0x3fa243c2830f71 0xa0444d44d793ee) (w 0x594401472393c2 0x9e439148fd93c2 0x29c26e849d09ae 0x3fc13c88a701fe)) (q (w 0x1c8e0ba880089af 0x226a486c48701fd 0x243426b894b830a 0x3fc13c80ff0502) (w 0x233a26bc8b501ff 0x9fc3ea490d8502 0x285e26b80ff13ab 0x1a6424e81650ff1))) (q (q (w 0x285c07f80a7085a 0x61413e88ce814f 0x29c4978a1709ae 0x12b43dd40a781fe) (w 0x135e0788af681ff 0x122c45989ad1135 0x30c603887d0936 0x3fa50bc487014e)) (q (w 0x9f413f827901ea 0x190a50bc0a7142e 0xf342874a278796 0x1f7a528ca85152a) (w 0x127444d8a8582f2 0x4044f04ab9980e 0x2ae4603849d15ee 0x1f8255dc0a7142e)))))))) (q (q (q (q (q (q (q (w 0x16cc2e548fd91fa 0xe8415587f308d6 0x182c2cd86270c52 0x2b060538c0688d7) (w 0x2334540827910fd 0x2ae4245849d0936 0x2aec50b8ac1014e 0x1f7c48d887c942f)) (q (w 0x126c245827d1166 0x29c50b8c07093a 0x2bda48dca170502 0x3c43914a17814e) (w 0x285c45387b91136 0x1b6408d4a819236 0x246c0538a8104fe 0x2a064a588a68237))) (q (q (w 0x2a0457b81011375 0x46e053891b0236 0x46a4ddc20f05d9 0x180c23d4a8183ce) (w 0x2ae613e88a688f7 0x129413e861505f5 0x81c1ba85390676 0x186c1ca8603070e)) (q (w 0x31414e84310c3e 0x105420980a3004a 0x25b44e18119005e 0x25a4217803f0ebe) (w 0x2bdc1fc85fb0eba 0x288c62988a6804b 0xcd449442078fd6 0x2d442f814f1142)))) (q (q (q (w 0x157c45542fb81d2 0xe1e4508a7f066a 0x1f7a1cac85f029e 0xbec20b839501a6) (w 0xbee25480e907f2 0x1bc3d182670031 0xbea133c06b00e2 0x1d7c4e1820704fa)) (q (w 0x17ec3ae8969085e 0x942548af707f2 0x9413e887c804b 0x81e2b78a7e804b) (w 0x25a42098387085d 0x17ec3af875d1386 0x1d6448042fb87f2 0x1f6c3de838789ea))) (q (q (w 0xcd423588ab0be6 0xe5645988a10c16 0xbee074814f05f5 0xbea1cac5790729) (w 0x9f457b885f06e2 0x246c08d8a811572 0x13f41c342fb814e 0x1c5c45489611102)) (q (w 0xe54217846b1852 0x9c30583f9040e 0xbac0a788b30ca6 0x3a4413848b004e) (w 0x9417d8ab915ee 0x2a04053891b0236 0x17ec577842e86e3 0x7541118055065e))))) (q (q (q (q (w 0x1fcc37f806b0386 0x35c45989df04b6 0x3a441383710196 0x122c1fc802715ee) (w 0x2a0401282fb1572 0x9f4053891b0236 0xcdc2c540258236 0x29e24a83f90662)) (q (w 0x46c13e802510f9 0x88e00989e8804b 0x46a17dc0131201 0x764012c0250502) (w 0x4040b7881a8237 0x233c08d8a17116a 0xa143ea411b804a 0x22d413e811a83b3))) (q (q (w 0xecc1ba4025804a 0x148c59b832701da 0x30617f84db0182 0xbe2076c4db01e9) (w 0x6ac43182d70cd6 0xac412f8265049a 0x314c3d780ed0fa6 0x1ecc3db87bb0f72)) (q (w 0x2bdc01380b50182 0x296c3b3872f09b6 0x942fd875d12d2 0xc6c45440c187f2) (w 0x1ee42b485731156 0x164429f40ed87f2 0x1d744b480ec81eb 0xfc17f88a10bf6)))) (q (q (q (w 0x2bdc3ae896914b6 0x123420b839309b6 0x270c1fc80c1082a 0x9c01285fb0ebe) (w 0xc5400187b881db 0xbfc26d80ed1106 0xe4c3ae896914b6 0x30420a848d082e)) (q (w 0x17ec3af89c307f2 0x5a43d74003804a 0x9fc62987bb0f5a 0x30420a849d0006) (w 0x1d7c3ae89c312d2 0x941fc84db0bf6 0x9fc39188a68007 0xc27680c1915e))) (q (q (w 0x2c2a076c9a5004a 0x9fc457811b8202 0x30600180c08637 0xcde1588ae9140d) (w 0x3b406084d70f71 0x269400180250636 0x136c27689a68007 0x10c42bf40c1804a)) (q (w 0x30400140ed894e 0x31405d80ec8183 0xc6e2c8854281db 0x136c00180c1128d) (w 0x1f7a060c02509da 0x12743ae89e1099e 0xdc60bc8c070bf6 0xdc44d3811b114d)))))) (q (q (q (q (q (w 0x3040018025030a 0x70c03581d48237 0x127408088fc86e3 0xe1e4608c0715ee) (w 0xe1c0b886d91005 0x46c06080031136 0x7542b781b88007 0x46e18a893c8183)) (q (w 0x2a8a0dcc1e70005 0xc5601284ed09b6 0xd6c10341b98372 0x270c1fc80b5082e) (w 0x6e2103c5fb0ebe 0x58a0dcc00304fa 0x414165869d0926 0x1d7c592860115f2))) (q (q (w 0xfc17f898b170a 0x1d744b483f9085e 0x58e0128af70bf6 0xbfc34d80c50c31) (w 0x2bdc051842f007e 0x17ec3ae896907f2 0x84a1c3c1b90232 0x3b420980c90322)) (q (w 0x2ac416686070236 0x262c3af89c3070e 0xfc17f87670dea 0x2bdc0518163085e) (w 0x1d744b483f91106 0x6e408c80250bf6 0x27c413340ed8006 0x291c08283df1562)))) (q (q (q (w 0x1a7c096801d0046 0x1dac23880c90822 0x3b428c8673180e 0x17e4216840f0146) (w 0x1cbc4c5875f12c2 0xfc17f80e90ece 0x4640dc8af7085e 0xfe4441835b004e)) (q (w 0xc2fd875d12d2 0x29c109401d804a 0x29f459282cd01f2 0x148c01f82ff114e) (w 0x306c20b839306ba 0x262c3af89c3003a 0xfe421787670e5e 0x2bdc2fd875d12d2))) (q (q (w 0x7601280030372 0x72053c6730fbd 0x228200ec027040e 0x9c076c8a7029e) (w 0x6e457b801d01d2 0xa543c788a881f3 0x150404f811b85da 0x4dc1f085cd02b2)) (q (w 0x1aa43838ab1059a 0x1a743b5868f020a 0x8c29182e70766 0x126424680c90822) (w 0x28c07c8673180e 0x25843b486b30dc2 0x2e143b3872f0ebe 0x10bc01f82ff1316))))) (q (q (q (q (w 0x17ec3ae896907f2 0x9400181b915ee 0x27e00e80270232 0xbb2051c0e901d9) (w 0x16a41d7870503ee 0x1aba064c5350c76 0x32416586330382 0x405485350bae)) (q (w 0x12341c98961020a 0x16a4382811a8003 0x4166863b0192 0xecc34e86bd0682) (w 0x28c246852305ce 0x27c60d84170726 0x25844e187690dc2 0x1d9c39787410ebe))) (q (q (w 0xfc17f898b170a 0x1d744b483f9085e 0xc0dc8af70bf6 0x740138119004a) (w 0x60c2bc879a8003 0xa641768233114e 0x84c1de8341075e 0x2ac416686070c76)) (q (w 0x1da43708aa3164a 0xfc17f898b170a 0x1d744b483f9085e 0xe4c0128af70bf6) (w 0x34c60d8417014e 0x270c00e8001016a 0x9c3b3872f0ebe 0xc2fd83f90372)))) (q (q (q (w 0x30c0014001804a 0x21f4001827d0002 0xa04000c00304fa 0x19d433488cc8007) (w 0x418a8486803b 0xfe1c187ea804b 0x1f9204fc1791135 0x252a051c8bb02f2)) (q (w 0x127454240a78006 0xc053889b114e 0x29e2bc88a08007 0xe0008003090d) (w 0x306c60380c7007d 0x31c3ef817b0002 0xa0c3dc80251836 0xd7a001c0010006))) (q (q (w 0x9e40004025871e 0x5d446340018006 0x204c26d82c9124e 0x262c2ab86350c6e) (w 0x161c2fd875d12d2 0x445680010b06 0x9f445680008007 0x1fc40bf8926807f)) (q (w 0x160430b84a90936 0x2a840ca40a98b0e 0x2a42c789450916 0x270c4b6803f118e) (w 0x21cc1fc85fb0ebe 0x400189491122 0x175c12388ac8007 0xfe42c385fb0ebe))))))) (q (q (q (q (q (q (w 0x600080030b0a 0xe39289bf1635 0xfe3fa80bf0fa1 0x2a22054c1fb03b5) (w 0x2ac2061c601053a 0x1f42076c4ed148a 0x29ec53940f984f6 0x3e2082c29d0952)) (q (w 0x408dc8b102f6 0x30c0b8803e82c7 0x205c1fc81630fea 0x58e00088b11606) (w 0xfe426d849b1871 0x24ac0b189a08323 0x22c458180e90322 0x74c13041638002))) (q (q (w 0x2c0c0b58816832b 0x5ae00088b10002 0x3dc0dcc1650fa1 0x205c0b5892b0322) (w 0x5ae00088b11606 0x53c39786731255 0x2d401f88ff0eee 0x12a406181050c36)) (q (w 0xfe40b587f5053a 0x30e0b186010002 0x1f42082c169102d 0x58e07b814f82de) (w 0x232c0ba892b0322 0x22c458188170186 0x159449d40c38002 0x5fc08d88ca82d7)))) (q (q (q (w 0x1514424411b8002 0x404628419184f6 0x232c0b488170383 0x2f6c38b872b0322) (w 0x51445888ff0626 0x15e4000892b0936 0x1c940b5411b8236 0xfe41898bdb0e2e)) (q (w 0x15e447f416b8002 0x205c080816b0323 0x1fd425480f902e2 0x18c0c8416b8002) (w 0xfc3e887a71526 0x26840c281870202 0xfe428c816b1196 0x46c3fa84a91162))) (q (q (w 0x26ec49d416b8002 0x134c3408565058a 0x1ddc42a8bc90c0a 0x1b7c377872b0e86) (w 0x2f6c38885950b26 0xfe41898a791556 0x64414e84a90002 0xbc3fa816b1256)) (q (w 0x76e00088b10236 0x197c12189330c91 0xfe461c84d103f7 0x24ac3fa84a910a6) (w 0x40b182df0002 0x58c378881682c7 0x5ac49581db1196 0x253c08d87f50952))))) (q (q (q (q (w 0x445883f90186 0x236c4b280028187 0x8e41fc85651276 0x93c06581948007) (w 0xc037806b11ce 0xe47f88530fe6 0x3e400081711255 0x46e00088b10002)) (q (w 0x8e40b1c5b50b95 0x6420b5c7f30c4a 0x65605a893b0d1a 0x27320edc06b11cd) (w 0x1d42103ca7907be 0x81c0c842138a0a 0x12741fc816d0f4e 0x81e00081650fea))) (q (q (w 0x122c24e8a0d0fe9 0x46c10380f88467 0xa08dc0011162 0x17fc07640038af2) (w 0xc4ef862b129e 0x51c0c840038cd2 0x6520a3c00101db 0x13b44a7832d0e96)) (q (w 0xf9c0b5814709a2 0x12c425e87f50ea2 0x214c001848b097e 0x3e433482eb0002) (w 0x24ac16381010002 0x22c408d8817129a 0x2a1c06440038002 0x87409b85ab014a)))) (q (q (q (w 0x26ac4a78b470b12 0x1d4c3fa82bb058e 0xee43b586a90d86 0x1e0c0ad81570b3e) (w 0x1acc4e189610e52 0x127424c848d0dc2 0x1c5c4b48a610916 0x13744ad8c390e3e)) (q (w 0x205c08082c70006 0x22c401783f90236 0x3b2001c001129a 0x19944a782d509da) (w 0x2684080817f0fea 0x2992052c8cb1256 0x30e453082330f06 0xbe426d82c112b6))) (q (q (w 0x1994121866b129e 0x29446582b107f2 0x53c40b40a5929a 0x232c052810101ee) (w 0x445880c30006 0xc00086c68007 0x29615d8aa88007 0x29e2001c5770005)) (q (w 0x6ac0f640c3938a 0x32612f8265049a 0x4076c5771129 0x16ec32640038006) (w 0x46e5de82e081f3 0x1ec209bc74105b5 0x84a0a3c5b70be6 0x11f4263414f8a1a)))))) (q (q (q (q (q (w 0xc00087ee82d7 0x13a419d85d4832b 0x16602c86ae840f 0x1f44109c2771161) (w 0x205c08088b0843b 0x29cc4c689a28467 0xa6633588ca84cf 0x6543e881851195)) (q (w 0x232a162c0011256 0x205c0ca87d102de 0xb1600082c509ba 0x31c165c1790fe9) (w 0x105c189819085c3 0x256c38b89c305c2 0xc1fc81951196 0xb1600082c50fa2))) (q (q (w 0x205a170c0011161 0xb8408082e782de 0x1f4416281951196 0x84c00086c70002) (w 0x1bda0cac0010006 0x146a083c1070216 0x2b43d240c38186 0x84e2e18814815b)) (q (w 0x1e92162cbf110b9 0x167416b42e18b3a 0x276217fc62905f2 0x1fd20ebc1d705c2) (w 0x65443b4315893a 0x27ea0cac6c90002 0x44a0432d8b72 0xd063648195832a)))) (q (q (q (w 0xeb20c8c19110ed 0xcb21c1c14d00f6 0xcb63f182b30f4a 0x9021c3c28310f9) (w 0x9fc45443958db6 0xee62ce81ec875b 0x11521f0c5011085 0x113450c43f98be2)) (q (w 0x105e32987bc8823 0xff20a1c4530285 0x142c39343018602 0x95e1ff825687fb) (w 0xcaa064cbcd0191 0x1c21283a706d6 0x17a4214854b0ac2 0x131412f85e30c5a))) (q (q (w 0xdae15d80df04ca 0x18ac317860f0771 0x10be27f8a0e8773 0x3e222acb4b13b1) (w 0x1f7a07cc50d05c6 0x9ec45842e3818e 0x3263f980c888d7 0x12363f98b4303d9)) (q (w 0x124e25984c10445 0x260a019c0330855 0x28da24ac60b0eb6 0x12f440243bd877a) (w 0x13043a844998962 0x159c45844a58966 0xa0445e44a7804e 0xe7e1cf832a898b))))) (q (q (q (q (w 0xe1e3dc8387094d 0x9dc1c344a784fe 0x131c2b38894898f 0x1f42253c027094e) (w 0xe1c25387b704f2 0xe1c2b387b4870f 0x5c1824387894e 0xca419283890026)) (q (w 0x5c1848428860b 0xe24009800d1126 0xca61c68360864b 0x143a1b0c0f71531) (w 0x22521bdc37706f6 0x1304242424b8496 0xf4402a438d8966 0x76a1a6c34d0ab2))) (q (q (w 0xa0442c41db80de 0x10a633f8b9e87a3 0x1b5a253c7731439 0x9e445144c78656) (w 0x135e0db8262899f 0xbe20ebc32d03ad 0x1922170cb6705c2 0x124c282899b13f2)) (q (w 0xb7c0188be90446 0x189432b851c8447 0xad4287432d8916 0xad632484b30c4a) (w 0x108c22c857917ed 0x176c15a85ed1306 0xbbc3f1804d0b66 0xd4a249c24305c2)))) (q (q (q (w 0x67c2ac85630792 0x16bc3ed80110336 0x67e2f9860b03ae 0x56a18bc3171041) (w 0x8c4359808704d6 0x237c21a81bb0e3e 0xa8a043c101066a 0x21f43048087132e)) (q (w 0x7b426e85b3056a 0x1ffc44787a50482 0xac415982a71046 0x67c28c83410c2a) (w 0x26442e419f885a 0xa4c09f8009036e 0x8ec1208a510bba 0x185417087a50486))) (q (q (w 0x16743058aff085a 0x26441141b796ce 0x18540db819903c6 0x167433284d68133) (w 0x9fc07f41b796ce 0x26628c809884d7 0x67400581b71045 0x12cc20f8098836f)) (q (w 0x266327819f1336 0x208c0cfc49310b9 0x14640cf42a38562 0x19945f8419f885a) (w 0x2bfc3d28a51033e 0x16744cd84b30c16 0x10b428c82a316ce 0x6dc3328358833f))))))))) (q (q (q (q (q (q (q (q (w 0x2bfc0cf80111046 0x182c21685190546 0x1244ea40998132 0x67e44c887b0a32) (w 0x28ca0dbc9c91465 0x21c2ed81b7133a 0xd042168a95056a 0x200c43082390b66)) (q (w 0x14f2043c82b0fe6 0x4c42c885ad062e 0x56c0ab89830782 0x1ca439a86b3065a) (w 0x175461a81bf0e3e 0x137419a88df086a 0xb044ca85350202 0x14644308239010e))) (q (q (w 0x1e5c3f084dd116e 0x1fcc2d9820d1006 0x2182043c82b10fe 0x16cc21682b50472) (w 0x25a435688ba82af 0x88419687290ada 0x21c461837d02ae 0x40426e85190c2a)) (q (w 0x21fc3f985b31006 0x159443040879056 0x21e0438157918a 0x1cd445d83351869) (w 0x9940d0853f0af2 0x218413f80ff01b6 0x27642c886150a6a 0x21fc3058aff1186)))) (q (q (q (w 0x200c26e808702ae 0x7b42828a0a810f 0xacc1538823090a 0x3fe16f80310562) (w 0x12141c486650445 0xc407f899b0966 0x972018c2df17d2 0xb5c2f180ff8356)) (q (w 0xac41218a0305fe 0x1e9c03188fe82b7 0x8860238092836f 0x88e0ee81e105d1) (w 0x13615987a50099 0xa8e08080f70f5d 0x7760ee81e105c9 0x108a159c3a70855))) (q (q (w 0x9040b142b58bc2 0x222a153c2a70fc6 0x1f8c1dc42e188c6 0xba61ff895485cb) (w 0x21b217fcab91181 0xac412e431785ba 0xc92196c199033a 0xd4e21089810b36)) (q (w 0xaf4202828f0911 0x2fa44ef8495090a 0x12e43db889902f6 0x2fa417d428f84f2) (w 0x145c1f78532857b 0x5c421082bd16a6 0x1ee42bc84b908c2 0xf1a147c42d051e))))) (q (q (q (q (w 0x34422442bd8506 0x1014244813d0012 0x36c1428700827b 0x341928013002e) (w 0x2fa4217813d16a2 0xae424681e50f2e 0x36c1a9413d8972 0x7640f2c4b908c2)) (q (w 0x4f62bc813d119e 0x11841d485a1119d 0xaf418c43258972 0x1efc19542bd864a) (w 0x1c2c06d8c270bd2 0xd5a192c4b908c2 0x8ac110c3d30442 0x13f421786490312))) (q (q (w 0x16d41f3838106ee 0x233a0c4c2b9091a 0x8e42b2818903b2 0x62615c842d091a) (w 0x25dc0af835707a5 0x16c427e86490be6 0x7a442d860b082e 0xc940c4801103c6)) (q (w 0x12e421682bd0f2e 0x57e2bc83e706ee 0x62625c8459098d 0xe041bb80950441) (w 0x7662dd8316812b 0x281c0d785e304b9 0x24402a42218562 0x38e05580e28123)))) (q (q (q (w 0x51a15ec3f712a9 0xc404c414789fa 0xf6c25085248063 0x147c1608a5c8133) (w 0xad4315431785f2 0xd4e5e68822856b 0xcd42e8803d0869 0xc40cf403d92aa)) (q (w 0x21c46740318cd6 0xf601e88aa810f 0x155c4a88031010d 0x5542fd875d1316) (w 0xc613e82790c2a 0x1e52043c04909e1 0xf7c043880302da 0x25a439780310a46))) (q (q (w 0x9f42fd875d0ece 0x556013851904f2 0xf7c0cfc1810f25 0x1d9c39785231136) (w 0xf21abc1550bf6 0x22b41ba86c10aca 0x9c3a08969005e 0x148c1eb832702aa)) (q (w 0xdac3ef403d98ba 0x55401e849110fa 0x301428f83570502 0x5562b78026807b) (w 0x24fc06d81070259 0x2724401887f00e6 0x122c01880871176 0x1d9c4b4872f0a3e)))))) (q (q (q (q (q (w 0x9c28c83410eba 0x17ec13e8279007a 0x9c01e80a68063 0x36c2e940318062) (w 0x20ac43f88cf1006 0x9c28c8279010e 0xc426e84db09a2 0x160c4128938807b)) (q (w 0x1a3c10c8bfa810f 0x21e04388251636 0x226a01ec27d0079 0xc426e880102de) (w 0x322053c03d0502 0x282c413887d13da 0x29c1a086511002 0xc426884dd007a))) (q (q (w 0xc426d88b5004e 0x100407d4031807a 0x7c0328693000a 0xcd4081835f06c6) (w 0x9e41354005805e 0x79c31880310c2a 0x19ac0ad401f8062 0x2c1c4cc8556807b)) (q (w 0x1edc3d9803d0f5e 0x9c3dd87d504f2 0x79c13f801f0062 0xc43dc401f8062) (w 0x21f41418065803e 0x199444d40a7803e 0x29c2df89ac8193 0x3ec142889a81f7)))) (q (q (q (w 0x25207dc065003e 0x8b42cd82fb0af2 0xb9415c862f0c1a 0x280c1218827140e) (w 0x28e41ea85bf0562 0x14441b0818b0582 0xac401e87971406 0x209c45a889b16fe)) (q (w 0x9c28c842d0c2a 0x29c032801f0062 0x19414280fb0a9e 0xa1406488b48063) (w 0x7c053803109b6 0x9a018c065004e 0x25645580658aca 0x22aa00fc031003e))) (q (q (w 0x9f4454403184fe 0x3ee2ab87b8814f 0x25a455884ed1831 0x12417041039316) (w 0x7c3e3801f1182 0xddc0f24107804e 0x7c3438943064a 0x1eba0f2c579030a)) (q (w 0xc640ba89af01f6 0x17ec3ae89691316 0x7943dd84b90c2a 0x229a07dc107004e) (w 0x7c07d810784fe 0x9ae196882283cb 0x2bc2064c0c910f9 0xd8440088a109da))))) (q (q (q (q (w 0x9fc06488b502ea 0x79401380fb0506 0x3ea064c0270af2 0x9f4064c0c911ae) (w 0x79600f88a701f7 0xa3e334815f051d 0xa3c334815f0279 0x57e0708700827b)) (q (w 0x221209ec8270279 0x30942cd8579064a 0x40c55882810bfe 0x20043ae898b0972) (w 0x17ec0b880c9004e 0xbac013813d0f72 0x3ee07d81e50192 0x20ea081c0611755))) (q (q (w 0x3ea09ec335103e 0x9c2b780c9050a 0x24940c288c48193 0x7e06487cb003e) (w 0x32400f827d1155 0x7c0648030803f 0x1c0a00fc0270aca 0xe2c37d403180d6)) (q (w 0x198c14c40c98902 0x25a43a0813c81f7 0x1f450a8b7a827b 0x113422041e58626) (w 0x15e4013428f8806 0xbe414982408533 0x1fe1cd807e8573 0xb865fc83b51379)))) (q (q (q (w 0x16616981bd00b1 0x14cc30684b10b8d 0x9f445242fb8962 0xc962bb886a8633) (w 0x9f44514327923a 0xd5e14187c2865b 0x22221acc28511ad 0x21a21bec8870682)) (q (w 0xd04375439b803e 0xc4c5bd43b9803e 0xf1e1e585ca8783 0xf4e1e1801306a9) (w 0x45217dc4f305f5 0x9fc380440189f6 0x754013442b8dfe 0x11262ec8ada885f))) (q (q (w 0x26a231c0070229 0x11020b0c161079e 0x1102244c5dd0bd2 0x228a184c3070612) (w 0x22fa246c8a50682 0x1bc01844938002 0xd0400f89068063 0x141c2808484892b)) (q (w 0x222400f837c890b 0x6740ef82be86fb 0x9d441181e90332 0x2c00a86f70c2a) (w 0x13220efc6bf0022 0x77e0ef885708ba 0x6741308341067d 0x77c41e81990022))))))) (q (q (q (q (q (q (w 0x1c8413a86f683bf 0x4400a87b303be 0x4437f88530016 0x1bfa0efc0150016) (w 0xc1419541e984fa 0x2c0f486f6857f 0x920f4c0150022 0x9c457840258726)) (q (w 0x77e0f481de84e3 0x2fe40f4c33306bd 0xe4e46e832a8667 0x131e305865115fd) (w 0x214a264c3bb0d01 0x135e13c80270aee 0x1b8a27ac6711815 0x1bfa27dc8350af6))) (q (q (w 0x44005801509ae 0x13f60c2884089af 0x13fe20a82950ec1 0x13fa282c7610829) (w 0x6741308353016a 0x1d7c4e188230332 0x20e442b849b0bf6 0x66426b88230e5a)) (q (w 0x77c27e87b3033a 0xc37144fd8f66 0x211227fcc0b107a 0x1dd4386807d0ad6) (w 0x215c25481e300a2 0x13fa028c839016a 0x5402886fd0cb6 0xd4c42680110016)))) (q (q (q (w 0x98439688390fb2 0x77c13584fd10a6 0x135c411819d0f66 0x13f442984fb0332) (w 0x2c00a84d704d6 0x273a028c1df0022 0x9ac41541df9332 0x2bea0f1c2850506)) (q (w 0x78c473435389f2 0x12a43b0871483c7 0x122c512853c89af 0xd7429e44fb8ba2) (w 0x1146228842686bb 0x28ba27ec44d0845 0x13dc4bf446f88de 0x1436279897e89ff))) (q (q (w 0x97a287c0d9084d 0x12a4559451181b6 0x23742a484268a2f 0x25844e08412884f) (w 0xe4c4f344139386 0x17409e439388ce 0x15dc4a7413d80c2 0xf6c24f852488cf)) (q (w 0x119e233887a8a73 0x2c2019c0370065 0xf5c54d45038a06 0x100c228453d89b2) (w 0x15062a6846688a3 0x110a2a4c86f0f55 0x321e6c3cb079a 0x2b32261c4c3096a))))) (q (q (q (q (w 0x1d922a5c5f70692 0x101c2c6454d8a6a 0x157e05c8466880f 0x244c0c2804906e5) (w 0x1f542a088cf08ce 0x143a1b9c87b0abe 0x15dc43c43238646 0x143e084844688cf)) (q (w 0x322a0c4db1769 0x21722afc89f0686 0x1bc01345618aee 0x43c08487208ad3) (w 0x15ee039885c8ae7 0x1cf22bfc16f10fd 0x38c1f645858e5e 0x1ce41ae82da81c7))) (q (q (w 0x14d43b787750e82 0x3b6076885c86bb 0x29522c3c49b188d 0x1f8c1ca45898bfe) (w 0x12144c3423b8476 0x234c4688354872b 0x162e20e8790890b 0x12022c6c77310fd)) (q (w 0x110202ec06100ba 0x1412240c40308a6 0x15e442e4505946a 0x8ee335823a8b1f) (w 0x92a124c2490515 0xa2e3db824b8ac2 0x2dc22cfc3770f19 0x16862d885070bea)))) (q (q (q (w 0x11022d5c6410b95 0x146a2d7c44b024a 0x22122dbc4df07ae 0x5e43ee45b9883a) (w 0xdf420e88968b77 0xdf42bc888486fb 0x26421bec0ed085a 0x14041c68423060a)) (q (w 0x261c30584030a0e 0xd1c2dc88970caa 0x4b40738403088e 0x3c076810f0bea) (w 0x16ec0a2806b000e 0x6043c882eb143a 0x39c1be888881cf 0x1e441758a1d0b76))) (q (q (w 0x301446c40e78302 0x138c2bc8885028b 0x287407680e71132 0x1ffc0c0879105d6) (w 0x127463140e782de 0x114c22d8887110a 0x39c076837d1112 0x16ec50e81810f22)) (q (w 0x17d444640e785d6 0xdf61a78870860b 0x2c8a2dccaa70df5 0x15a42b945bb81b2) (w 0x261c268851e8b7f 0x262c397896b1132 0x100c2fd875d0ece 0x138c60345c38916)))))) (q (q (q (q (q (w 0x13041ca88990b8f 0x114c20185c3112e 0x1dcc2bf43958916 0x15ec442457f8ffe) (w 0x16fc1ca857e8af7 0x334212839590fa 0x15fe22984030e42 0xf7c1ca8bc70845)) (q (w 0x19c0e7879109a2 0x15ec02b84530806 0x19c2dd857e80cf 0x19e25384530806) (w 0x237423e8369057d 0x1c840668bc308a2 0x16ec22386b5008e 0x19c44a85f1032e))) (q (q (w 0x19e2df84530806 0x65e3b9817910fd 0x162c50e42bf81da 0xafc3ee887f0302) (w 0x226215fc0ed0ee6 0x1cbc28f85a109c6 0x122c1c685fb0ece 0x225c20884591116)) (q (w 0x15cc2298403057e 0xafe076810d0ffe 0xafc1b4c58f1109 0x3640738720857f) (w 0x50c096885d10fe 0xafc03384530ee6 0x19445f4406781da 0xa341168a4a81cf)))) (q (q (q (w 0x2ff2076c60b0c8e 0x1944076428d87ae 0xe363418424857f 0xe564b0896d1515) (w 0x22143f280d30f81 0xb861d982e088a3 0x28fa043c54f010d 0x102453743b3881a)) (q (w 0x1f0c1a087c4881b 0x15ce1a0891c894f 0x3641bf457b921e 0x3440af457f819a) (w 0x2a614480a882bf 0x1e94413827f00a1 0x2c6433382da8b17 0xd4e2fa83528b7f))) (q (q (w 0x9453683910551 0x1d9c37a875f12da 0x86c4e740258bf6 0x12dc3a842a992ae) (w 0x8ac0b044b7895e 0x126625c849882c3 0x1fa0ecc66103b1 0x36c0af407f83fa)) (q (w 0x3fe15680fe82bf 0x14320fec6511731 0x102c287450d8812 0x75e32a81d68a1f) (w 0x2a2172c66b05c9 0x160c21440a98b02 0x81e2d382068853 0xe4a153c66b054d))))) (q (q (q (q (w 0xcc429e439381b6 0x104e18984128a7b 0x245c2c0c3411211 0x17461ed8aae8b87) (w 0x22f22f6c1f10a7d 0x17c646584938926 0x10a22f9c27f1141 0x146c1d7821b076e)) (q (w 0x1e7a10dcaf9139e 0x245447987e9083a 0x10742b787a28853 0xfdc4c446079566) (w 0x270c0d78415070a 0x17ec559875f1246 0x318c3c446098e06 0x26da303c6090c0e))) (q (q (w 0x1cbc33c8a9107ee 0x17ec3af87671386 0x181c22886e711ea 0x35c05a811904a6) (w 0x34c00084290196 0x34c00084290bea 0x4a40938181030a 0x197c2c58a028853)) (q (w 0x23c43df839288a3 0x27f447d80030ae2 0x17f42ee85db0bf2 0x19bc433888508da) (w 0x17d427c897e8007 0x11b6334831c8727 0x91422083eb06a9 0x17842ec83770a66)))) (q (q (q (w 0x7ae1dd81ea87d7 0xed61db83b5139d 0x2b3a1cdc39b10f1 0x23321dbc9c312c2) (w 0x10ce0c283bb8866 0x176e23380011299 0x25342fec27f1165 0x1014257870a8c0f)) (q (w 0x25340c28a58880b 0x12be49688b308ce 0x146443c804914b1 0x2532257c8b3095e) (w 0x21e425786098aee 0x1ea44e887f6895f 0x15e41dd818102f2 0x24b21ddc4af1222))) (q (q (w 0x21e430483bb0866 0x16540fb8a5e8777 0x147a0fbc96d12c2 0x136c3b3872f091e) (w 0xaa626d82a88867 0x1a3c02e832906c5 0x1762d6874d0e9e 0x180453680a90c35)) (q (w 0xca625185248153 0x185a257c3d70a45 0xe4624f851b0722 0xf9228dc0f10869) (w 0x65c145427184e2 0x159444741978fba 0x13c408084dd15e2 0x158444a885d10fa)))))))) (q (q (q (q (q (q (q (w 0x22542c6828b1116 0x22521b4c3690ac2 0x2120cbc561032e 0x6042c640858416) (w 0x82e1458561112a 0x22541058c630f21 0x221c0cb849d0ac2 0x222c1b4888900ce)) (q (w 0x19e2c788850516 0x65e2b0858d1129 0xbac1258a1d0f6d 0x19e0338519032e) (w 0xac411d8ac30481 0x15e447941978486 0x15dc603891c8417 0x21ac0248905093a))) (q (q (w 0x1fa41b6816f0d32 0x65c48a817905f2 0x20f4158866b030a 0x248434c8b308477) (w 0x9942bc84288497 0x20f412587a50356 0xbac50f84a30582 0x5e43f4823b0776)) (q (w 0x92e0c28049120a 0x5bc12585771239 0x614024424b9406 0x15bc48b8517120a) (w 0x15dc48e857911e6 0xeec12582af0fd2 0x26c4105424b8476 0x1244828671123a)))) (q (q (q (w 0x19d448a823b0776 0x15bc48b420b8496 0xa9c314420b8416 0x92e3e780668477) (w 0x2572145c2b100cd 0xa9e459801f0776 0xda628684ff0025 0x28b21f2c49d1221)) (q (w 0x7c2c044298cd2 0xa4614881ec89e3 0xdf227fc5071681 0x1554033437d821e) (w 0x247c2ed89108a1b 0x73611381cc8aab 0x136c61c85cf0b81 0x8b611682508ac3))) (q (q (w 0x184428081391409 0x17d428080b08273 0x9462ae8aac8163 0x7b42c58a770525) (w 0x15761d585368527 0x16063f480010fcd 0x255a282c29f0a09 0x126c2e3458d89c6)) (q (w 0x171e43280668b1f 0xa9e48f82a70aa9 0x86a2edc3bb0fa5 0x25b44c5872f0722) (w 0x1d7c3ae87670866 0x28ec2fd82a1052e 0x1fea10dc4a30c02 0x128c3f341b18362))))) (q (q (q (q (w 0x280c01344338936 0x125624a89148c13 0x29aa304c66b0c11 0xd0448a449f893e) (w 0x10d653384348c1f 0x18663f383410fd1 0xa541588bb70bb5 0x187e10485368563)) (q (w 0x18ce12780d104c5 0x2f7201ac03500cd 0x9a31ac06701be 0x183c48345678ace) (w 0x94612880668c1f 0x19a284c10d0a11 0xb542e0463b91d6 0x97c033464f89c6))) (q (q (w 0x23bc14a82b684bf 0x3dc5f642b78936 0xfb42f483208ca7 0x38401985ee8643) (w 0xd0445f4033969a 0x12440d24657917a 0x5ec26641a589a6 0xdde1c083770a66)) (q (w 0x18f2157c2af00cd 0x22e403344cd875e 0xd0e1a185088c7b 0x19a1cdc0010735) (w 0xfbc21440df81be 0x16cc3a286448853 0x46e285811a8a13 0x1212069c0d300cd)))) (q (q (q (w 0x19a1c0c3810a02 0x123c52a424f849e 0x5d440444858c06 0x12644d6450b8aae) (w 0x244c0c28147070e 0x7c21684950a16 0x1854332839a828f 0x1e7426e88d88933)) (q (w 0xe1c0b781811012 0x1d9c397801f0932 0x1d744b4898b028e 0x19a0a3c0010bf6) (w 0x155c404803d04f2 0x18541cd81471226 0x25a4000801f1072 0x51e2fd875d1316))) (q (q (w 0x56c48985571011 0xd0441c866b0cca 0x6ae0d5806682b7 0x19a102c2530409) (w 0x984033425d84ba 0xa96152806684c3 0x19a156c2ad00cd 0x98c03340db81b6)) (q (w 0x996132806684c7 0x19a065c0cb00cd 0x35c03340d181a2 0x386070806681af) (w 0x19a0d6c1ad00cd 0x934033425984b2 0xaae1558066849b 0x19a0d7c1af00cd)))))) (q (q (q (q (q (w 0x6d403341b38366 0x96e12d8066836b 0x19a15dc2bb00cd 0x2bf40334387941a) (w 0x12662d180668737 0x19a285caeb00cd 0x1d5c03345578d12 0x180e3f980668b47)) (q (w 0x19a32dcb0500cd 0x23bc0334663962e 0x19ce3b680668ccf 0x19a1fec3fd00cd) (w 0x145403346799722 0x19fe4d680668a2b 0x19a343cb7500cd 0xdb403345c98b92))) (q (q (w 0x1a265af806686db 0x19a346c78f00cd 0x1c2c033468f940e 0x2ce05980668d27) (w 0x19a19fc33f00cd 0x1cc4033469b8e5a 0x1a7e50480668d3b 0x19a270c4e100cd)) (q (w 0xd9c03346a993ca 0x126024806686cf 0x19a357cab300cd 0x292403346bd907e) (w 0x1b064d880668d7f 0x19a0fdc1fb00cd 0x174c03346c79452 0x30612980c08ba7)))) (q (q (q (w 0x19a19bc33700cd 0x29403346658cca 0xdae1b58066814b 0x19a288c51100cd) (w 0x3fc03342218442 0xf601e806681ff 0x19a203c40700cd 0x94c07146d79402)) (q (w 0x57e0af806681c7 0x19a129c40500cd 0x2f4c03343bb8776 0x17be2f78066880b) (w 0x19a36cc7fb00cd 0x176c03345178a2e 0x82e10580668bb7 0x19a153c2a700cd))) (q (q (w 0x6c403346338c66 0x65e0cb80668363 0x19a36dc9ff00cd 0xadc03342b18562) (w 0xc861908066856f 0x19a019c03300cd 0x159c485406782b6 0x115c1c0415b921e)) (q (w 0x141625485048dc7 0x9fc13c820b0f89 0xd8a378c027114a 0x1b9237dc3b503d6) (w 0x164424583c1142a 0x232a37ec6290c56 0x17a412f470188d6 0x184c12685ea8e0b))))) (q (q (q (q (w 0x1c2e2fa8ba48e0f 0x2352386c4f7096d 0x187238ac4a312de 0x259a30ecb7b1596) (w 0x23a2390c403089e 0x29c49a47238b9e 0x1c9e5f182868e4b 0x26d2396c27d1185)) (q (w 0x9fc3e147318c02 0x7d60fa85ec8e8b 0x1ca44b4898b00cd 0x23c2033c4dd11b2) (w 0x20243ce80670af2 0x614483816f0302 0x17b63a288a280cf 0x19323a5c27f1145))) (q (q (w 0x190a179c64305e6 0x18462fa86110a02 0x193608084dd11bd 0x11b4208899f015d) (w 0x7c24640af8532 0x11b6459842d0823 0x982246c8d71195 0x19bc605474f8912)) (q (w 0x1d5e2ee82608cdf 0x21aa2c0c5810fe9 0x197c075420b8416 0x1d6639d869081d7) (w 0x1d6e15d80d304bd 0xc9a3b2c319064d 0x1db645f876b8de2 0x132a105c20b117d)))) (q (q (q (w 0x194c45247738742 0x6bc013477786c2 0x194e3298a4c8f1b 0x9a3c7c65f17cd) (w 0x136c10d47918486 0x14cc1f583d28f2f 0x18b21e9c5e10882 0xfae2ff85cd187a)) (q (w 0x1bc23cdc4bd1421 0x88c17c47a38682 0x118e00484628f53 0x24723d5c237004d) (w 0x1f42356c8ff0d5a 0x1d4213bc18504ee 0x1b2413b475189e6 0x15dc2bd427784f2))) (q (q (w 0x6143e1802704fe 0x243c0c287448f63 0x24723a2c7b11592 0x25f449d46f18de2) (w 0x1f4440b88ff036e 0xdcc378801f0ca6 0x15940c38337016a 0x16f40c4845f004e)) (q (w 0x61414c80af0b36 0x17841458a31063a 0x19b413b84b90d1e 0xf4a0c4c74502ea) (w 0x17842ec84f70a96 0xc242008448863b 0x3400b8389060e 0x178418e859b06d2))))))) (q (q (q (q (q (w 0xa64347862f0bb2 0xbec13b81850516 0xc7629383098cda 0x5c1c48115105d) (w 0x98a08ac013001a 0xdfc072819d0332 0x2bfc5c78628833b 0xda6145825e84c7)) (q (w 0x7943e5437f849e 0x79613f87c10f92 0x1fd447f86fd1275 0x16440f289350fa2) (w 0x11142ec8aff0c52 0x152c1bf80b50156 0x9dc564828b0816 0x45425f848b0312))) (q (q (w 0xbec18484bd063a 0x7963368299030a 0x6741a5848904bd 0x9dc14581e501ca) (w 0x45425f8189081e 0xbec18484bd063a 0x67614c81850cda 0xe120f2c1ad04c9)) (q (w 0x280c0d6839b039a 0x65c2e585990afa 0x118c22183cd0692 0xf9c0ce800b000e) (w 0xa2c14c831d022a 0xbec13b8ac9030a 0x5d418484bd0cda 0xe3c1ec8300822b)))) (q (q (q (w 0x106c543805b00be 0x1bd43888c3306be 0x1f2418985430e7a 0x9fc3e087cd0f0e) (w 0x3bc18986a480bf 0x205c47f81b7126a 0xcbc02f87d10fea 0x3940d080ab0896)) (q (w 0x178c2c8863d04ba 0x88405a85d90bc2 0x14a419b868f0c5e 0x5fc0c381750a5a) (w 0x2b24207828b0cda 0xa640c2818904ee 0x9a02fc027022a 0x103c3d1857b0ae2))) (q (q (w 0x1a92055c05f0312 0x61c0d0879f00c6 0xc4c37e85e304ba 0x1ddc30c80ab0b86) (w 0x159c48c817502fe 0x129c3d188f30af6 0x624207834100be 0xa6413b828b030a)) (q (w 0x6b41dc405f8cda 0xcfc12f8265049e 0x13ec28540ab8682 0x25844e183130cce) (w 0x45618d862c81cb 0x1b640c4c1ad004d 0xc4c3ac870e833b 0x284c4ed422180fa))))) (q (q (q (q (w 0x9de087842d11fe 0xc2621983e50fed 0x248218dca971145 0x229218ec9130682) (w 0x22921a4c8a30002 0x2340ac435f80be 0x2d6c31c408d89de 0xe26024802682b3)) (q (w 0x11f4354828b0995 0x61402381cf050e 0x36c087812d02f2 0x138424c83a508a6) (w 0xe6e0c28388871f 0xeec01385170679 0x994605828b1256 0x23244838037006a))) (q (q (w 0x214201ac92301ae 0x4c409a84ef037e 0x24940a589591632 0xd1435587411316) (w 0x186c47a87790ede 0x24ac3a7832f0a2e 0x12a4300838b0b3e 0x1dc1dd80831816)) (q (w 0xa5414582ad05ee 0x6c01782650072 0x5e40b7880d124e 0x229c31888c90302) (w 0x241c491818901ae 0x17d45f34035806a 0x101412582ef05ee 0xd4497818904ca)))) (q (q (q (w 0x24ba01ac0d70016 0x12a44958be71476 0xbbc17b83bb1816 0x99414a828b0496) (w 0x198c0da85dd0bc6 0x35c00588c9006a 0xc40134035920e 0xfd2004c009006a)) (q (w 0x8dc0ea84050452 0x1e9401381ad00de 0x35c00582ad0496 0x79401340318bea) (w 0xc606b8031006b 0xe606b828b0069 0x6d4491851711c1 0x35c175811904ca))) (q (w 0xabc57987ea80ef 0xe41dd8077052a 0x11744958031125e 0x1dac48380091372) (w 0x4c1850736 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,9187491968584946090036),(2,59489890207579233004888689874076631056),(4,7121132336318841012276),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,141302344679488),(15,139102516093015),(18,4686036011201268883526),(19,168),(22,972885831676248197),(23,67),(25,990910679572586548),(26,103364026212404),(30,9334921788944721109044),(31,9150287705672744869909),(32,130868802688602808906743815),(36,8265100717856723771444),(38,9408979023550479835298),(40,1335320),(44,38387896273771052065546287),(46,3657493733317138947983921969512596041415991314),(47,139103321989175),(50,231),(51,5131974574637436103496560693141556),(54,14020097521897586565149),(62,12544240884268099248148),(63,1207024624592855044),(66,130302598029444),(67,59485508650031222213458178638443257922),(70,86442881931259165720920081),(71,67962582286406772106685809587392741382),(72,59848285179029953738506375),(73,4422080338314117699579800034803847),(74,835638),(76,1585320400316342301),(78,8296352310013454361379438493581316),(79,86321930960950),(81,900804042945986588),(82,1139500876215558196),(83,125352446558273),(84,7707630123939939599821518391328796),(85,626454485627612928002384126004),(86,9408979014204631015586),(87,1139534415213011132),(88,1148538315999994006),(89,968358592548855860),(92,139646433435673),(94,14942159953224739758086),(96,53199082504204645391433781),(97,250093207855174734044971270217),(100,507587455961990950705516560388),(101,84122639949876),(103,7969952819276588228755),(104,117107988783156),(105,86321931657268),(106,9335025395928627650713),(107,84122639835188),(109,117108257234996),(110,8117540287063193264261),(111,117108525670452),(112,117107988668468),(113,37887379407770423859072113561675268149),(114,1032519373351361719091071623220),(115,140204712829133),(117,1148524020603781295),(118,77380661434359819607441570),(121,8191327264457543114887),(122,1603411766250586148),(124,9408965512752537133215),(125,141304223694912),(127,869292596228595764),(129,12101519016052702519301),(130,1116998820997038110),(131,123153423269913),(136,7932901679850289528979),(137,74357461301979076927676551),(138,881489781753644313157145493540),(139,117658348609669),(141,77380661402817576429699231),(142,15237506057473788264470),(155,1860047126156582982),(156,5172559208745083154613084496306308),(158,8376890211578125316253144548843529),(161,968391028141875336),(162,544988887534608401),(163,76473081355648603488067639),(167,9408956492908697215096),(170,229),(171,12885737536),(172,38387896201690913341390870),(173,116556286443604),(175,959348643239198744),(176,122608365469839),(177,9445795929614452129967),(181,8265145769249046364316),(196,11074052148),(199,1026930679424852100),(200,16643981384),(201,5111721883152247919017174500581509),(202,16643711061),(203,1139516820476411956),(206,103364361756724),(207,106113140178960),(210,436899197472710678),(212,1315079681447600132),(213,95119098552372),(214,92919806599220),(215,125905424130100),(216,846771847970201652),(217,125905692565556),(219,9150485859658302169097),(220,1116980129299365912),(224,12618009843415648755743),(226,999917878961823879),(229,126455515512999),(230,126456656355462),(231,999917878961578119),(235,1148557008704118946),(236,1148541613930717359),(237,9150346253019401756792),(238,105565935476894),(239,572025880273862750),(241,76473708409852867841654809),(242,846769648611401780),(243,10201538625),(244,12101528027100852330564),(245,1720444885033148487),(246,102266259734690),(247,563003285842878486),(249,14020088501504192159789),(250,1603336999258169389),(251,15385156583352697634861),(253,77077212224100529958305844),(254,140204712624301),(256,37782510954696409709248534),(258,102266595065909),(259,4685936919365754150934),(261,963854438668697652),(263,1612345298225864751),(264,10551960975468025602070),(265,1148553157863153826),(266,1648378493358686257),(267,1612345298024652847),(269,314474553374898513670539067421),(270,136349643374645),(271,1153027620096827559),(272,31133566511757490439618580),(273,139650795937950),(274,77380661420849018577494191),(278,1144045712428351679),(281,1116979577060253719),(285,633901773896640326773589418146),(288,106115355779234),(290,1130525566757953671),(292,124826092160020613624684570),(293,869298643609600052),(294,12550823988),(295,12013690932),(296,65289927318511755197464628),(297,1013430326977044532),(299,1540281106178498585),(300,98417364869172),(301,103914923008052),(302,103366039732276),(303,103366039601204),(304,97867541938228),(305,77380587633840836425588868),(306,103365100077108),(307,314474552489432276284576596023),(309,139101174259764),(312,1022575046256220114982007201847),(315,74961592138833777457561672),(323,9076770979996407218326),(325,139101174472756),(326,1585320400450560031),(327,9076811516241478590662),(328,1130507421997170850),(329,5172492350612421461391375986802809),(332,201),(333,14020088513049668362285),(337,711652309847171095),(338,106115557187636),(339,1135024762164027444),(340,14093884498192760496175),(341,139100906020916),(342,106115557072948),(343,106115556941876),(344,477901981595043471806672658456),(345,8744747601617900642452),(346,77380587498748243787415740),(347,126035128835760413234200628),(348,633900865099139614818897772698),(349,139100905775156),(350,12618523262569866256457),(351,9408979023552426246306),(354,77380587620352029118234676),(357,1116998820728602652),(363,869299742987010207),(365,1612349146651205702),(368,13209409044479287631951),(369,702608274738290709),(370,1139531664957227170),(371,1116998820728602654),(372,12618036868862106591305),(377,9408965512754617893057),(381,9445872500154771898583),(382,139646433435701),(383,123158188204128),(384,32039670540121858879045636),(385,14093884496544365289527),(386,9408839394919600980130),(387,896305396087570564),(388,1135023664799686749),(389,15436906723),(392,13134644785966536564809),(394,9150287688079015387221),(395,5192774760215999133142353760206940),(396,117655865049153),(397,954848889419833398),(398,139652339761278),(400,564565947767606383024087793716),(401,7969952822025367265413),(402,16711860310),(403,14362280022),(404,1585335794821365789),(405,1026932878649892996),(406,116556353404993),(409,108210962383546307593183300),(411,9445872497404247441460),(415,689132665597231156),(416,712789),(417,7969961827575354613913),(420,117661972242486),(422,609136323133350497794323972231),(424,389300641935207681905832873525591345864708),(425,1148541614467752086),(426,1035941177416278150),(427,954846692007116853),(428,12885893145),(430,115154243088435036375621705),(431,1139534415145738326),(432,86867257270295),(434,208924121587804),(435,544758000333999643854560608308),(436,1139516820543406132),(437,139102516387892),(438,9408978994413287260212),(440,6494042136800291659911),(441,17046683732),(442,15053020595190753755202),(443,5192920848324896140774745310879897),(444,2150128559605231334346751075393563),(445,1008928926440464542),(446,8523368657784918974599),(447,1139516818530132020),(448,77078097834465200302645448),(449,386578382959305066761281567924922548912145),(450,869287647956467848),(451,9445872513898733871156),(452,1008923427472613428),(454,66498779337617298539855896),(455,7933059324528877953076),(456,114860939934234693262360653),(457,9408852906269715611783),(458,15385147566807593812028),(460,15385039471619370270793),(461,117110941622324),(462,126035128835749417312296977),(463,1026935627428962436),(468,1148541614803321039),(470,125352446558233),(471,314470321470415540720478142508),(473,9076816019291618295955),(474,1720444885033164879),(475,15385039467770273890324),(477,138548733771828),(478,2251609936497299083896645445173292),(480,13134568225872584286281),(483,9445795929614452318384),(488,12885893173),(494,9371972920119111884869),(496,1148538315932745878),(497,1117012568382709880),(501,107603732989098573951705156),(502,68916741670855888258367620),(508,139104932864215),(510,9408979006505968984116),(515,972894630654926900),(518,9335160511064878801074),(520,1139528361589792822),(521,15385039471619370197028),(523,1148557009711014095),(526,4612231007313512865809),(528,9445872496856035664072),(531,7969952822025300254868),(532,1139534415682797773),(533,684627416702812281),(535,96768164659336),(536,1842008532686258180),(537,954848891298914397),(538,3579091739247999762454),(545,999917878962077846),(548,1130522268155822230),(552,9408708775685590950009),(554,9445881522749269713084),(556,990910679573217413),(561,86871620378757),(563,16913473660),(564,38388006895662306190114838),(565,136347495440409),(566,68177841807414),(567,1148554807667597465),(572,138546787590197),(573,126035128804232467466305562),(575,38386973832971928358608918),(576,9076798001594171441305),(578,563003286044237884),(579,83571004325941),(582,136352327270425),(585,963886881375723584),(586,1139533865389334624),(588,968391031027605556),(591,2576175538225075449395465035399212),(594,9335169515514951745656),(598,7121127828872801714200),(599,1585320401457242185),(603,9150598491986426708088),(609,995412629462950021),(610,954868682239672373),(611,140204712960188),(612,2150170653798176453410861072367660),(614,519972560624336073418192845337930704044076),(615,116556353404981),(619,4612231000715570683924),(624,990910129816936500),(632,1139536058171293783),(634,136903627645081),(638,8302025743299115630788),(639,9408956492909435781240),(641,9076784491345179041942),(642,4612231000715100921876),(644,77380661420849021664755887),(646,9408969986661927780404),(647,9076770979995400216723),(648,959370086669557812),(650,8412688192242478899252),(651,37783396429933295929032733),(653,12617996332615759814681),(667,1135037413527748780),(668,1585335794821341257),(670,436896997912944662),(672,4686035998008136097852),(674,1585320401322975249),(676,628917065935495712620140855304),(678,544992186539212836),(680,13208364209366475923529),(682,138552828133500),(683,97868145918004),(686,1135037413527888044),(687,8043748802220925706402),(688,4685909894469454905366),(691,2040039),(692,10268778629),(697,136353804124245),(698,1878069770868924493),(701,136353804877944),(703,7859245309593845407878),(704,1117010369560412188),(706,2924897),(707,4612122919274128515094),(708,9260828528288239157308),(709,1148524020670759033),(710,14093884498192760291359),(711,4686036011202611159071),(715,1823994134176776196),(719,1144037465621373086),(720,140204712845519),(721,76169411045731338307141684),(725,77380661357785980618662064),(726,1648386740299874350),(727,9076798001593970114713),(731,12987079838376689000521),(732,2150158273491347520844867620093956),(733,7969952822022145908869),(735,110629920931005530200719430),(736,4686022487209388245054),(739,77380587633839737316589620),(740,9408979023550479614004),(744,1585320400853246025),(745,77078356052822095310258228),(746,33249260510085932839911446),(747,1878068121400131634),(749,138546787024920),(751,77380661366797577248817318),(758,116558434082900),(759,116009483796532),(760,1117010369560707136),(761,109959283539993),(766,138546787590169),(769,1139514621251829812),(770,1711436584052023325),(771,138555109113881),(772,139101174481084),(775,123159665344608),(776,1153061708313092311),(782,2535568626638510956890274725855252),(783,1135037413527748797),(793,959370085729984564),(794,959372834509135924),(797,881516073602288685068421988404),(799,77078097816453000413569202),(804,1153061708313116862),(805,103367843513964111937658905),(806,255046177048793809618980880415),(807,4686022487209253724191),(811,117661972824128),(812,981890832041975954),(813,6896633329747963785767876605657140),(818,1148557006153785396),(819,126037453125510951858634804),(823,136904298913945),(825,1031417233333706804),(827,1819512527466643500),(828,8117535783463230349364),(829,129659876868988179732037639),(830,389300641935232441916208542080267184160785),(831,1148557007965921332),(832,262470492037476332793191841836),(833,977398225181523992),(834,4686036011202409586719),(835,1139542110049198132),(836,8117535783463565893684),(837,1585320401323089951),(838,1031427680103465012),(839,9445872513898734166068),(840,1603338098971279396),(841,8302025742199402209332),(842,9924825742699498405954),(843,14021128846212858519629),(844,1144031963700273247),(845,959364588171894836),(846,564565947324785437817053544500),(847,968391031362986036),(849,1153061707239112879),(851,3547417),(852,135802303709236),(853,3547421),(854,846825948168123464490605592598),(855,37783396429937145025208372),(856,3514655),(857,3547423),(858,9076770979996205965462),(859,3219749),(861,3350821),(862,7859209280796557885492),(863,135802303840308),(864,37783396429939893804277812),(865,14942340130748496445506),(866,4686036011201939824671),(867,633902378470167539337678536756),(868,249),(870,77380661308244735987212496),(872,8053596213),(874,37480722203628425615786021),(875,117110606028852),(877,103364361871412),(878,1153061709118496958),(880,3547457),(881,631423777459965944126303174809),(882,102762421323924269040902169),(883,900800198816596040),(884,532533),(885,954843394345042004),(888,136353804722262),(889,3481929),(890,3514697),(891,864771401797632064),(892,1134987379439861884),(893,115464517409335317105287176),(895,80273342496822),(896,136352327729177),(897,1008886589873487968),(898,116011094409268),(899,9408947487359112798260),(901,9408839394920943370390),(902,74961702855364405498650744),(904,3514709),(906,38388006895683749955411997),(908,3407993),(910,309517654471344368206515503124),(912,1148536116775346377),(913,4612122919273859915805),(914,136354743484481),(915,4990007617582904262690735348285575),(918,1026926276277731383),(919,3514721),(920,63473212974265539158703144723340951583),(923,15385071001765033975876),(924,3449189),(925,3481957),(928,3383655),(931,3481959),(933,116556353404953),(935,67103352950434544265363508),(936,74961702855361106359713912),(939,135800693096500),(941,1139508572796952628),(944,563016480049487932),(945,8191327264457945718919),(946,14362001473),(949,14362878038),(950,14362001472),(952,8302007728900203028615),(953,9298167940976811319452),(957,15237582613719651172374),(958,633902378470275642222282490014),(966,15369281588),(967,9408965512751597732015),(968,1581233),(971,38388007003771790749614109),(972,139642339319839),(973,1153060607928934588),(977,117660697174101),(978,1148524020670759074),(980,77380624270623805621510302),(981,12953460911),(1015,136347495440437),(1022,5152341173534742346508954449985686),(1029,9371954918371362455710),(1032,4665484109443757495728421985124487),(1038,633901773084911525537613578372),(1039,12618036865012607426579),(1042,13208364209366677250121),(1044,38387453520385336395939878),(1046,7647013178574725871260090027810886),(1048,9445746397716005191887),(1049,544989986912116756),(1051,5152341173534668555026307715653782),(1059,1116979029519302672),(1061,14093884498193632993367),(1063,1008926177124515936),(1068,105561236963381),(1082,564566552341255224669725327508),(1094,9408947485158948569250),(1102,981897982155882520),(1124,106113140523036),(1129,1148538315999994054),(1130,14020097521897922011165),(1132,1585320401457192977),(1134,972894631594926228),(1135,31133566520765789206003734),(1137,3579082725450735714312),(1139,1116972980930379896),(1142,1585336894333091871),(1158,1144019866925080629),(1193,623989487689483388551901184148),(1195,1720444885033271358),(1196,14093884498192558907423),(1199,124826276812127629019258942),(1200,3416421),(1201,12618009843414641926169),(1204,3383639),(1205,14093884498192760234015),(1206,3416445),(1208,1589839396126687324),(1209,4612235516962065334364),(1210,4612235513113774637133),(1212,1153061708313116883),(1213,1148554808607121561),(1215,9076798002144061571207),(1216,77380587570808037050065044),(1217,1153061709319864540),(1218,4685968444013859700798),(1219,9408839395470833500310),(1221,3383679),(1223,38388006873161902521286687),(1225,1067469668241670228),(1228,3137657),(1232,1116958684728524830),(1233,115457101809195093984813111),(1234,105563317805120),(1235,106113140523038),(1236,1139528917520589001),(1241,4686022494356415168604),(1244,977365238222078024),(1247,2941271),(1249,3416405),(1251,1855536379099578448),(1253,544988887534706717),(1255,1720444885033402462),(1257,4990042282019735149658621567631494),(1259,1720444885033402430),(1262,14093884498192558989367),(1265,689132662241525788),(1269,7379386762146062336052),(1270,689132662241542196),(1271,9150274193224595308596),(1273,1153060608197492924),(1274,1153060608666992819),(1275,10201538613),(1281,1153027620231151785),(1282,7933005284632488460420),(1289,977365239832690760),(1293,3579082728199984545812),(1296,86321931223104),(1299,77380661420849020725223623),(1301,1315079681447600149),(1303,140204444418241),(1306,2793593),(1309,572025880273715260),(1310,12886147193),(1312,274854729019115366590001463342),(1313,3449175),(1315,3579091732649990455304),(1319,1035941177416278183),(1321,38388006895683748747452445),(1323,4612235510914415722556),(1327,1711437685778645052),(1328,3514711),(1329,954848893111279751),(1332,3579091739247999860806),(1336,12544222866021097578525),(1337,1711437685778513980),(1338,8412616123095850721344),(1339,1148555905367113890),(1340,12544240884268099321929),(1343,1026930671908069430),(1345,1026930671908069381),(1347,12544240880419607224340),(1350,105563317805080),(1351,107605171299158485925003268),(1352,1585320401457291293),(1357,3579091736498750930966),(1358,14093884496543895789647),(1359,12544348975607361216585),(1362,841868142865338991989878308928),(1366,972895731307806868),(1370,9408911458013143376062),(1371,7969952790685863182469),(1372,123153423269953),(1374,1008911877768216631),(1375,38388006850631809420886047),(1380,136904298913985),(1384,9076811512392852226198),(1388,1139540462862303411),(1395,309521886043794948980335935524),(1400,4464575988282216226838),(1404,572025880273731646),(1407,1153060609606852796),(1409,4686035992510107934751),(1415,1585320401323122719),(1417,9408852906269715513494),(1421,13208332683068834390054),(1424,27808430103887521675116552),(1426,14093884498192089227295),(1427,1134992872366907446),(1431,106106496188432),(1432,4686035998008270356542),(1433,1531277205727518788),(1434,1585336894333083677),(1438,1585320401255964703),(1439,38386973864499874327928857),(1448,981897982156210240),(1457,1720444884831576111),(1459,1148557009039663292),(1460,1153051260939010159),(1465,1148557008100319422),(1471,141295566192694),(1476,990910129817288852),(1478,12101501001654058819601),(1481,1720444884026376251),(1494,1153035865628205165),(1497,609133602681357536391301628050),(1499,4686035998008135876639),(1503,122408425186410819356295234),(1508,1585335794821480477),(1511,7822068058931142991945),(1531,1067478469435760772),(1532,1612345298024800335),(1539,66526963810396),(1540,1076486768202145926),(1544,207264452165724),(1552,314474552120465838824252162068),(1554,1139548160517742812),(1555,9335065929974743072916),(1561,12101519022649973981192),(1562,15237474527328594346039),(1569,563016480385122333),(1572,122603667464284),(1575,139104933036248),(1579,4990042280206309504225034221305990),(1584,66526963794000),(1585,544988887400390673),(1587,4686017983609156395037)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a02018c2af04c9 0x52c03d80790492 0x1dbc35986ab011a 0x180416a861b0ef2) (w 0x120c4538305125e 0x92c0a0820d08ee 0x210414a82ad054a 0x9a01cc12f124e)) (q (w 0xe412f40778356 0x60446487a10952 0xbc510816f134e 0xeec059890705d6) (w 0x1c0c065824f06d2 0x243b5839b030a 0xe603580268013 0x248a03dc1c7004d))) (q (q (w 0x158c2ad88f50d5e 0x134434288a68107 0x13d449589a70886 0x262c398408d821e) (w 0x1d7416a82970542 0x17ec4538a3b004a 0x234197834711ea 0xbc2548083124a)) (q (w 0x13d449588c9134e 0x202c1224025920e 0x1c62041c9f315fe 0xd2c041892301ca) (w 0x5ac34740838c62 0x23622184490b3e 0x18c4483866b0106 0xa6449588f50516)))) (q (q (q (w 0x13d408780250776 0x960b782eb1442 0xa2c33f83ab16cd 0xe9c1d1836e8107) (w 0x8a4117805481cb 0x92c17b82ef0c8a 0x442f7825d024e 0xe4096414b8bd2)) (q (w 0x3fc013416b84b6 0x197c15c858b01ff 0x111c2f4814b02d6 0x19642fa80110892) (w 0x43c012892f0162 0x52e27a892b001e 0x9740ff87ab0525 0x934120416b8bc6))) (q (q (w 0x5ae17c816b0572 0xa5414584d70775 0x6ac0ea41b59192 0x5ac2c582f1004e) (w 0x4b405a865f036a 0x19640a5804700a6 0x3c012892f0162 0x13d4495810f0022)) (q (w 0xe6c483876b0012 0x52e189854c804b 0x684483868d1246 0x5ae01382ef04ca) (w 0x16bc04d85e50699 0x43c02a81610456 0x5ac492807b069e 0xbbc354818102de))))) (q (q (q (q (w 0x241cd84f51256 0x4ac09489b90ed6 0x6840a54161804a 0x1e34491414b84ca) (w 0x3220a5c2650296 0x213c54f80c50176 0x141c35587110706 0x1cfc39e83330a02)) (q (w 0x1a4437787430d46 0x248c18985350826 0x9c1b881af0342 0x8342548a3b125e) (w 0x92c17b82f50776 0x24940a582950516 0x249c01d8011005e 0x6043d088c9134e))) (q (q (w 0x24ba064c4f51256 0x15451d822f0bbe 0xbdc1dd81c90952 0x4414a828b0496) (w 0x179c12f414b9192 0x1564117809a82d7 0x5ac03d8055069a 0xd3c0c0816f0296)) (q (w 0x4ac0b080c90bee 0x43c01289b90252 0xe6c48384f51256 0x260c2876b0012) (w 0x96404896b1225 0x982018c0d30061 0x6c203dc0cb049e 0x2f3c630409b855a)))) (q (q (q (w 0x127447640c98302 0x52e49b87ed101e 0xdfa0b0c8ed100d 0xe3c12841b18196) (w 0x31220dac0db08a6 0x71e0bc83050866 0x19941dd81990356 0x7120e4c5190092)) (q (w 0xbbc0e682650252 0x1cbc28f84d103f6 0x10cc0cd85fb0ece 0x72401881d50aca) (w 0x1dac33283bb0486 0x2428c80270092 0x6424d8c628337 0x1b7200cc6e70dd6))) (q (q (w 0x5041aa82d90c26 0x4ac28780b10d6a 0x42420580b302f2 0x66c03580710032) (w 0xeec32f816f0bea 0x146402485790cca 0x5063b580270012 0x504005809b038d)) (q (w 0x1243b586650776 0x26e0048519004e 0x24dc4898a791205 0x28ec51a81418ec2) (w 0xc414a856f0866 0x12406b81ad03ca 0x28ec0a040318a32 0x181415083ae8283)))))) (q (q (q (q (q (w 0x24c41fd830f0aa6 0x106c41987ed126e 0x25b44e186af082a 0x17ec3ae87410ebe) (w 0x66e219802f0192 0x2a7401d8a830601 0x105420d86010aea 0x240c47b88f90dce)) (q (w 0x2d4065819b13d6 0xd940a0829504ca 0x1d744e1896d1316 0x15bc0dd85fb0ebe) (w 0x185412181d50aca 0x10cc04d85790062 0x2428c80270092 0x5060b089028063))) (q (q (w 0x228a0a5c6af0295 0x5bc0a0814b004a 0x1d743b3898b0e5e 0xc40d784330bf6) (w 0x26c28c80490af2 0x960bc8009004e 0x1d7c1ef84130f39 0x203a018c5fb18c2)) (q (w 0x24243f6893718ce 0x28c63388068283 0x50401888f11206 0xf40bc857905d6) (w 0x60428c80490ade 0x28e0d083bb04d6 0x17642f0860d0ff9 0xcdc34781290242)))) (q (q (q (w 0x178c12685c68283 0x28c0ea825d044e 0xf417c81410916 0xeec145826b0cd6) (w 0x2428c876b004a 0x9601382430136 0x6c433583070119 0x138c18b408d84d6)) (q (w 0x10743c540a38562 0x180405188070fae 0x240c1ee85488297 0x620a5c14b1226) (w 0x20dc05941618ce6 0xbdc35480190816 0x2341dd81610296 0x5bc09381230256))) (q (q (w 0x15e4121811902f2 0x1ac02b85190092 0x243b5807100de 0x66012809b004e) (w 0x9ac335803d0281 0x940bc8308804b 0x1243b580190916 0x26c0048519004e)) (q (w 0x127432788b08033 0x124487860105ce 0xf7c06140258a32 0x28c3d384e30b9e) (w 0x3ec01e8181102e 0x214c17581190776 0x243c121856f126a 0x127401285190092))))) (q (q (q (q (w 0x253c47f81790fea 0x642bc8577121e 0x9600485190092 0x23fc5098a05088d) (w 0xf6473810f10a6 0x15e18983df1435 0x1be084810f11cd 0xc12012c025004d)) (q (w 0x1c64bd82ad10a6 0x1e3c26884a30b11 0xeec3fa87a500e2 0xa2c15782ad0496) (w 0x214c2fa8009052a 0x643b5802512f6 0x1e9407581ec80e3 0x104c49a81b30e0e))) (q (q (w 0x134421c851d0e56 0x9940d083df02d6 0x17d42e483bb0936 0x214c09481810f4e) (w 0x2364bd81b5121e 0x99404680770609 0x2364bd88530252 0x284a04dc68d004d)) (q (w 0x640128071011a 0xeea046c76b0012 0x28e245849b0cfe 0x214c2fa85c90775) (w 0x270c32d40b392f6 0x1b6c47340c38e56 0x239a01ac03512f6 0x25ec01a80d70196)))) (q (q (q (w 0x39410985aa806b 0xf8c2f084ff0572 0x23fc01e8277140a 0x3c32f88530bea) (w 0x39608780b1000e 0x13441fb80c30a39 0xae2061c443088e 0x6cc3d280eb14ee)) (q (w 0xd3c49d8221126a 0x96407283df0186 0x197c05985f50342 0x2c409f81810f4e) (w 0xd40078179021e 0x6d448780a3011a 0x2d40b7800900e2 0x944bd8853024e))) (q (q (w 0x9a091c0190ed6 0xf7c0618053070a 0x17a407240c3821e 0x49c09180c3007a) (w 0x6043d380b30bea 0x43c058813f000e 0x23401a800f02f2 0x1c40da890f0146)) (q (w 0x944bd816f0012 0x111a004c0190ed6 0x2409680470e0a 0x1c40468035021e) (w 0x1dac00c80250bea 0x3e26d8af88013 0x114200cc5e304bd 0x89417c40258356))))))) (q (q (q (q (q (q (w 0x1dc01ac7a503da 0x66400c86a90cbe 0xf612f824d04ca 0x2022038c0770b15) (w 0x11c2046c90709ba 0x1b1440440a38712 0x2ce00083731146 0x45c04d83ed121e)) (q (w 0x5bc01e842d024a 0x193a061c5e90012 0x22c440b87f50946 0x28c09640e58c02) (w 0x28e004842d0186 0x10b405180010ae5 0xc447840a38012 0x10b424a801f09e2))) (q (q (w 0x205c08085608063 0xb0401888b11256 0x18ac57f82f90916 0xeec1a0866b06e6) (w 0x6412682410146 0x5bc13281a10332 0x97c004803d0302 0x2cc02483208063)) (q (w 0x240b7803d0136 0xc409582650056 0x24ac072894e8137 0x5bc0bc803d0136) (w 0x1ac05581da807b 0xeec0d8866b04c6 0x24018802b007a 0xae364801904ca)))) (q (q (q (w 0x2c0c0138049120d 0x24497880d114e 0x9c2bc802a8063 0x654004402b830a) (w 0x25a41ef89c6807b 0x60426e81c10f4e 0x10cc004816f102e 0xabc49588ff1162)) (q (w 0x614015828b0776 0x1b240048001081e 0x172c2b685368093 0x25a4394851d07aa) (w 0x13441bd88170382 0x9042d986a302de 0x22c4219824b0f4a 0x24216892b10a6))) (q (q (w 0xeec15282ad055e 0x4237840f0516 0x61401580090092 0x26e08082008093) (w 0x228c04688090866 0xabc14a8009120e 0x5bc1c4828b0776 0x1260158049030a)) (q (w 0xa542a083890865 0x2414583bb055e 0x206c251809a811b 0x1a6404688b50ff2) (w 0xabc14a8009085a 0xeec018828b0776 0x6140b780490516 0xae01582f70056))))) (q (q (q (q (w 0x262c27483b51059 0x96c01240318eba 0x9c0dd806b070a 0x17ec3ae87411636) (w 0xa644f589ef0012 0x2d9a012c02b067e 0x36c1dd828b1326 0x128c06440498056)) (q (w 0x278c012804900d7 0x27bc06d8185120e 0x96015829913d6 0xb0446c895f0e51) (w 0x65c0c082f90f3a 0x86c1dd828b0cd6 0x27bc012891309b6 0x278c08c8051005e))) (q (q (w 0x36c483829913d6 0x9600481850056 0x4a403382c5189d 0x228c004828b0ad6) (w 0x94338802b01b6 0x193c0b788088093 0x1241dd83090c02 0x228c0c2890701a6)) (q (w 0x28ba024c02b01b6 0x9402489130252 0x241a0802b01b6 0x6140358906804b) (w 0x278c4f581470776 0x242c451800902b6 0xf401580db004a 0xd04485403d8532)))) (q (q (q (w 0xac01e856701b6 0x22ca004c009004a 0x1e4c450841d01ce 0x281445888a70fbe) (w 0x2c414386b50026 0x1bfc08786c90bea 0x2282012c11900a2 0x1e4c2718299028a)) (q (w 0x22d445888a71002 0x5e40c08185004a 0x960b781430d92 0x280a015c2790011) (w 0x78410182050c7e 0x197c12180c103aa 0x554004830b004e 0x50c0048715129e))) (q (q (w 0xf7c1be81790fea 0x1e9c0c2892b11fe 0x10fc26881810d92 0x3ec210403d80a6) (w 0xe9c4c1404985d6 0x12428980130caa 0xf44a684a50846 0x1b240c2816f0792)) (q (w 0x1260248512807b 0x25340b78055079e 0xa1c2fa894f0e2a 0x23fc1ef81790fea) (w 0x6043d381851256 0x1b24087800909a2 0x189c17b862c80ab 0x108c195859900cf)))))) (q (q (q (q (q (w 0xe0c12a853e80d7 0x1cac2d486ab12c2 0xb5429088290e66 0x72c2b789350a6a) (w 0x16443108625043e 0x205c49d8941005e 0xf7c4a78715129a 0x6ec364800911fe)) (q (w 0x3ec11d408d8916 0xf14035808d05d6 0x253402a80490762 0x17d42cf894f0e2a) (w 0x134401e82870892 0x2d400880250012 0xdf40bc87f5025a 0x24ac47f83df02de))) (q (q (w 0x60436487a7030a 0x151c5fb403d821e 0x2534252842300ce 0x253c16a84e314a6) (w 0xf44c382450ec6 0x243fa88171256 0x5e4012816f0d92 0x94015810f030a)) (q (w 0x9fc3e3402b8532 0x12613c8009007b 0x295a02ac0bf09ad 0xa1454640678946) (w 0x236334879a80d7 0x229204dc60b08a9 0x197436640a38822 0x1442bb81e28157)))) (q (q (q (w 0x142058c0270df2 0x5405840b38232 0x30600484ac8163 0xe02061c45b0685) (w 0x119419140c98bea 0x3ae16e80ea81f7 0x1b8a08bc2dd0f1d 0x17d408d41238bea)) (q (w 0x1662d480588237 0x62092c5831481 0x49e2f185570522 0x9a094c23d004d) (w 0x8e4013412b847e 0x5060e88026827f 0x9a039c073004d 0x70c013406980d2))) (q (q (w 0x9e0e980268287 0x1bda02ec58300b9 0x2c3a0a2c00904fa 0x9e40a24147891e) (w 0x1b2447341458dfe 0x99a0a2c1450297 0x514215415b853a 0x2743aa414b8296)) (q (w 0x1d0404385bf07fe 0x2764b4881f066a 0x4ae095813f03d9 0x23fc48e83350a35) (w 0x5ae27b875082c3 0x2ad20cac40309f9 0x253c26885a50f4a 0x3c4325851b023a))))) (q (q (q (q (w 0x65e4b4833510a6 0x1f0a0ccc27f0691 0xaa0cdc7d3003e 0x3340a5402b8072) (w 0x37626180dc8357 0x37446984b50271 0xde40a441398e42 0x6be2b48ab6835b)) (q (w 0xaa0d8cc57050d 0x6c2015c0070806 0x11c14341b18806 0x244604045808a) (w 0x24ac453827d04f2 0x1ec0a540478d92 0x9e01c8569004e 0xb6c4e782170991))) (q (q (w 0x180429a83af0c6e 0x6ce1e183c680f7 0x1f1a026c5f50099 0x12445341b5820e) (w 0x180c1d085088093 0x182c2cd809b0c4e 0x706263830a8137 0x180c5a885b30c21)) (q (w 0x1342d085f50136 0x70c02688588387 0x4405841c3898e 0x1345b340b18016) (w 0xccc36a41c78b36 0x72629a83c10d22 0xbcc18285e301fd 0x3fe2fa85b10a0e)))) (q (q (q (w 0x1c617c807104c9 0x10ba0e5c2fd0011 0x171c0a1841f008a 0x178c126814b0c56) (w 0x1afc132825d01c2 0x1163c8828b0c66 0x3400980170295 0x4e25e84b1001b)) (q (w 0x228a00bc4f71061 0x2d420e8c8bd00be 0x4ac2e541d387de 0x2ac1d481d283ab) (w 0x1fa055c4570246 0x53409a80210d2a 0xf9c1bb40218292 0x13e41c989d280ff))) (q (q (w 0xb8404e41d38bea 0x1bd4188810306c6 0x25844b48741027a 0xcd43af875d0ece) (w 0xa403a409d8a6a 0x76409382f28053 0x74c1c983cb0d7a 0x17d4201844d051e)) (q (w 0xf2c0e9407589f2 0x100c226828f0c92 0xf9c006412789f2 0x9146048440827b) (w 0x17d432386490bc2 0x17ac15581c083b3 0x140420486c70efa 0x19441fe809b001a)))))))) (q (q (q (q (q (q (q (w 0x17d4059860b0b42 0x1b040aa88a88383 0xc640e083bb03b7 0x9f445082810002) (w 0x32404d800c83c3 0x2c432885f50b42 0x78403540b18c2a 0x21640e041e1865a)) (q (w 0xe2c5a880c908ea 0x29d44618b330392 0x185432885a10386 0x124c41588b70bf2) (w 0x1d043af89611386 0x17ec3b386f50eba 0x78445d88bd118a 0x7260f088588387))) (q (q (w 0x72436081551185 0x70c46688bb117a 0x4a0e1c2ff03c2 0xeea076c0ed082e) (w 0x706140806b0382 0x18543ef8b2709ad 0x17a42d180b504fa 0x5ec0ec807f03a6)) (q (w 0x13e4140865d08ae 0x7060e086150386 0x5400580110295 0xc640e0806a8017) (w 0x3b2008c8a30002 0x562fa84f90cba 0x2a92008c27d0021 0x1fc0e983f702aa)))) (q (q (q (w 0x115c055848b002a 0x17c427c882b0cba 0x1d7c4e181c30bf2 0x269400888bd0bf6) (w 0x31c28240118022 0x2ae13f80c0802b 0xb8c056807d1151 0x5e400482f91166)) (q (w 0x13423c40ad8cbe 0x5e4004831b015a 0x28d400887910166 0x2413c88a71142) (w 0x543ef40ad8022 0x2413c81790012 0x22ca00ac0ad0022 0x2b63dc82830162))) (q (q (w 0x2b431882790155 0x2b624381da8157 0x17e423a80ab04f2 0x1f22058c011002a) (w 0x2c4360827f02aa 0x17e423a80ab015a 0x1f02055c011002a 0x5405580ad8be6)) (q (w 0x121a00ac0110092 0x9e40088015030a 0x734014842e8157 0x61c17c807114c6) (w 0x240bf82ad00ee 0x2ac00887910cc2 0x5427c800b060a 0xa626780158022))))) (q (q (q (q (w 0x4401480090bd9 0x1e8c0084015802a 0xa62678015802a 0xa400480150bd9) (w 0xd22008c2990022 0x1404006401584fa 0x2ae02387c68053 0x32008c0650021)) (q (w 0x1684328809b0c22 0x2ce2fe85da8163 0x2cf42e8828d0d85 0x226c00487b88183) (w 0x168404d802881db 0xa62fa865116e6 0x70646180090f91 0xafc0e1c4b30019))) (q (q (w 0x7262fa80e70b42 0xe94265815104a1 0x138406d80c912fe 0x100c2fa84530932) (w 0x7241408a8d039b 0x7320edc01100a2 0x72444d87bb04f2 0x1460ed801100a2)) (q (w 0x76e527804f0895 0x1d2028c35900a1 0x9fc3ef40758016 0x2814067855e83c3) (w 0x1c8422780dd0272 0x5e44fb40cf8016 0x27dc20e819e81bb 0x37423c88a10fbe)))) (q (q (q (w 0x9e400580110392 0x1261e880490532 0xd9c12783b312a5 0xc2c50286bd019e) (w 0x15b434f897f0882 0x72420185f5089e 0x12402880cf8016 0x76c21740518022)) (q (w 0x52c32180690b62 0x9740c580e10bc6 0x1dc36b80710c6a 0x1e4432f888d055a) (w 0x73420185f500a2 0x4402481c9019e 0xab417c40718016 0x1e4432f888d05be))) (q (q (w 0x1242fa807100a2 0x38a024c0650016 0x15740ee818508c6 0x184c09581b302aa) (w 0xea40ae86430976 0x100c0e981270b62 0x11341a982990392 0x2c32e85f5051e)) (q (w 0x1af4286405180ca 0x190c25d805101fe 0x1940e985b10752 0xa642268393051e) (w 0x100c2fa80490cba 0x22ca024c00b0022 0xa0413c889b038e 0x1242838501001a)))))) (q (q (q (q (q (w 0x3640a240518016 0x13042708a3c80e3 0x141c280800d0106 0x14405980110092) (w 0x5e462187de80a3 0x13e445384d10f72 0xf4402882830092 0x23640be87868107)) (q (w 0x9e404140b382f2 0x114c06d88dc8107 0x20c51e80cf8806 0x1242838501001a) (w 0x2cc3d640d98022 0xf7c2518b2f04fe 0x1d9c39785230a3e 0x33c02884d10bf6))) (q (q (w 0x1242838501001a 0x14604180d90022 0x3404180cf0369 0x13e400885070a02) (w 0x1c9a028c0510092 0x37c0af8a050ee6 0xc7c46e84070846 0x1f04227869f1352)) (q (w 0x100c2fa8083019e 0x140400684f90022 0x2c02880490a0e 0x52a028c0510be6) (w 0x37c3b98a050e4e 0xc7c46e8423080e 0x144227869f1352 0x4420185f50106)))) (q (q (q (w 0x141c280800d09f2 0x27a024c00b0092 0x1464fb828104f2 0x1243ea81cb1219) (w 0xf440b788008107 0x20c4fb84e304f2 0x1e240c087e08107 0x2a4414083df0f5a)) (q (w 0x1d9c39780830a46 0x20e14180510bf6 0x138c404816f0989 0x22f204fc0491226) (w 0xf7c3ce82810302 0x1d9c397809f0a46 0x20e04183570bf6 0xa0445d816f0159))) (q (q (w 0x1f944e584e3100e 0x14404188f11206 0x12445a40518092 0xf5c2d389848107) (w 0x39c27f409f89be 0x2b600585f5057e 0x10a417d80170019 0x126c46640b38cd2)) (q (w 0x87206cc8bd1182 0x17dc08940dd8d92 0x3fe02f88b081c7 0xe3422c802b0355) (w 0x10b448784030d06 0x5e418a81138232 0x1b4446580dd0916 0x232c06e81851256))))) (q (q (q (q (w 0x2b206ec6c90da2 0x32056c5a1094a 0x2c3d241278a06 0x4e600581ec8257) (w 0x92a0a2c00b05ad 0x2c301415d8016 0x6ae00583fc833f 0x174a0d9c00b06d9)) (q (w 0x2c0eb41c78016 0x72e00582e48393 0x15fa0e6c00b0609 0x2c08d41d78016) (w 0x76e0058a048237 0x26a01ac00b0069 0x2c0ea409b8016 0x136005804c83ab))) (q (q (w 0x2c2022c00b0089 0x2c01440b18016 0x3240c9806e8017 0x46434184030362) (w 0x19f2014c5f5085a 0x68c1a8419384de 0x1b4c4b086b10d22 0x6ec3d382730d9e)) (q (w 0xdc074842f0302 0x6c2dd81af061a 0xb540eb83ed155a 0x205c252893509c6) (w 0xac0b7811302aa 0x1fd447289410f22 0x1a0c20182471196 0x10b410e8119121e)))) (q (q (q (w 0x6e49d88b11256 0x1dbc4c5896b05cd 0x87400d894d11aa 0x22c449588cb0fea) (w 0x1e42e784cc8037 0x29c409a8133072e 0x262c0a4814d0836 0x1cac39486ab1386)) (q (w 0x31c1ef851d0e66 0x55449a407989c6 0x1fd406382550442 0xb540c087a700f2) (w 0x239406e816f102e 0x87449587f51196 0x24ec45888ff0036 0x232c01580288037))) (q (q (w 0x2b421681190d06 0xa600d894f043a 0x13417c81fd0255 0x102026c7910cbe) (w 0x6f407e833900b6 0xde401084310116 0xccc09a813106ea 0x1d0437985930292)) (q (w 0x1c24387861d0d56 0xc4c0d381a30e26 0x24d4110853500fa 0x1344a6829f02aa) (w 0x250406e816f102e 0x22c449d821d11ca 0x243c3fa80c71196 0x23fc00d894f0052))))))) (q (q (q (q (q (q (w 0x232c10e818500ca 0xf5c0f4401b84ea 0xa6400d88b08043 0x1fbc465821d02f2) (w 0xa622b87708037 0x47a00dc6c90035 0x13741734041836e 0x1e60c087a6809b)) (q (w 0x1343bd872911b2 0xb54458408b91fe 0x232c0b788170116 0x6c10e891d0532) (w 0x1d1c1ed80868117 0xcd40d2871b1536 0x239447f86ad0a7a 0x24ec063c299123a))) (q (q (w 0x1fd4045894f0392 0x5540bc804d126a 0x6c48e88cb043a 0x19449d404d929a) (w 0x3760b7821c8117 0x1e207ec341121d 0x25a4394851d07be 0x23fc032893b0d5a)) (q (w 0x205c26e821d0946 0xb2c00d891d01ba 0x1344658299043a 0x232c0b78232809b) (w 0x6c48e821d009a 0x1c200dc8b104ea 0x1c8c534404d819a 0x4d423d40718946)))) (q (q (q (w 0x61410e407989ca 0x9d4465801b1256 0x12e42bd401b9162 0x253407f88ca819b) (w 0x6e364801a81bb 0x183a089c3f10019 0x1212095c34103a2 0x1364043413189a6)) (q (w 0x9e400d413589a6 0x1ee4141801a8293 0x17dc455414d8292 0x68e1af88be8303) (w 0x247a0d3c1d11221 0x20c45241a38346 0x2454024892e8107 0x4f61f7813c835f))) (q (q (w 0x1b0a051c0a31165 0x26459a8bbf095e 0x70e26081c28377 0xc720d1c1a31229) (w 0x7c0d341c98022 0x68e24a81a30002 0x22fa0d3c0111225 0xd040cd41d18de2)) (q (w 0x1ba40a4889a8337 0x434061812683af 0x128c34540c388b6 0x5e40b787df1002) (w 0x17ec3b3872f029a 0x61402341278036 0x5340eb8149024e 0x229400d81490146))))) (q (q (q (q (w 0x5e40a640478292 0x100c07d8024824f 0x200427189cb1146 0x1cc093816f0fbe) (w 0x22d40a681d708b6 0x6c02380490292 0x138c2458c10804b 0x13440084250bf6)) (q (w 0x114c201802b02de 0x5340eb802500a2 0x11c0248149116a 0x6140eb401b8036) (w 0x5340a4801b114e 0x9614c88a08037 0x1bd43ae898b0df5 0x19ac022402b8ece))) (q (q (w 0x7ac01840458036 0x123c092875d1316 0x1eb405480df0916 0x1e5c154884b0722) (w 0x25b430084db001e 0x1cbc3ae898b0ebe 0x572007c01b0ece 0x71435f842f0f56)) (q (w 0xc600d897f039e 0x11e1ff849700f1 0x2002026c01b0c69 0x1074345879302e6) (w 0x17ec3b3872f0946 0x1e613e808280a3 0x20e00d820b0f89 0x79a07dc0010f85)))) (q (q (q (w 0xd0419241278232 0x53600d825c8293 0x97a0b7c01b04c1 0x6c15641798036) (w 0x71600d8264830b 0x32a06fc01b01bd 0x6c06840cb8036 0x35e00d80d681a3)) (q (w 0x93a070c01b01c1 0x6c0d441cf8036 0x75e00d824c8353 0x96a0eec01b0555) (w 0x6c14541e38036 0x7a600d82ba83cb 0x27ba0f5c01b13d9 0x6c1c341ed8036))) (q (q (w 0x57600d815c83f7 0x168a0fec01b0931 0x6c0cf41ff8036 0x80e00d863a833f) (w 0x1432102c01b0ccd 0x6c0d5420b8036 0x84e00d86788357 0x1a1a10bc01b0a29)) (q (w 0x6c0d9421b8036 0x87600d86888367 0x1a6a10fc01b0d1d 0x6c34e42218036) (w 0x89e00d869e844b 0x1aa2114c01b09c1 0x6c35f422f8036 0x8de00d86c08467)))))) (q (q (q (q (q (w 0x71a11cc01b0d8d 0x6c05241c78036 0x8ee00d836a814b 0x1b5a11ec01b0a21) (w 0x6c547423f8036 0x57e00d815e8483 0x2a2001c01b0005 0x6c28b40a98036)) (q (w 0x91600d85da8487 0x94a123c01b054d 0x6c34942498036 0x93600d82b68497) (w 0x36a069c01b01a5 0x6c01940db8036 0x93e00d82ae8067 0x1d3a128c01b0e0d))) (q (q (w 0x6c3ad42538036 0x96600d875684ab 0x1b6a004c01b0011 0x6c00c425b8036) (w 0x62600d81888033 0x9a03bc01b00ed 0x6c04d40278036 0x67600d819c8137)) (q (w 0x2a12ec01b1455 0x6c0e0400b8036 0x1d600d80748383 0x3b2058c01b0161) (w 0x6c06740ed8036 0x33e55e892a8037 0x1f2a12fc27d02ad 0x17c401426180ca)))) (q (q (q (w 0x93c0bc42639032 0x99613f80aa82f3 0xe3e0800311fd 0x243a133c4671299) (w 0x24ea135c8bd1592 0x15ea137c8c51592 0x69c48741498292 0x6be0d7892a834f)) (q (w 0x44a139ca8d0fa1 0x522050c0a107d2 0xfa40ea41138392 0x188c312818d0b6a) (w 0xfb40ce819f03ba 0x70c06d84030532 0x6720c6c1550452 0x100c14c83ed02a2))) (q (q (w 0x554114845301b6 0x9f45938a7282a3 0x72403687f48393 0x18c43cc858c80db) (w 0x200413e88168393 0x1b43b7898b0392 0x200a0eec2290916 0x5440ee80ed0c9e)) (q (w 0x8a424582450c02 0x77406a818c83bb 0x356139840308a6 0x229445f827d064d) (w 0x33c45340d581aa 0xcb448740cf81aa 0x232a067c0cf117a 0x49c23540d584fe))))) (q (q (q (q (w 0x33e067848d024f 0xfb406185dd0449 0x6c229810d005a 0x55420180db03fa) (w 0xcb413e87b9005b 0x63601687d08187 0x30e3b280c3121e 0x22f445f802d0f75)) (q (w 0xd64235402d8186 0xb424680cf005a 0x3840a5402d819e 0x6240b740c381a2) (w 0xc6448e40cf81c2 0x3d456c416f917e 0x29412a81e90342 0x9142e6848b0636))) (q (q (w 0x138c0e486390a3e 0x258445486310f32 0x1cbc3ae898b0ebe 0x3d60aa85fb0ece) (w 0x104c2db80990da9 0x59418d87df0e6e 0x29fc4508b33049a 0x1cbc07a88010532)) (q (w 0x17ec3af87671386 0x554454802f081e 0x26601681e704fa 0x640d0848b0229) (w 0x34c0f480a5040a 0x26455c40f592c2 0x45635c82408133 0xe6204cc3590131)))) (q (q (q (w 0x170428f872b0b9e 0x2b642e281fa8393 0x9140f482550032 0x1f44069848b0936) (w 0x59440b41dd9256 0x6440ee81c909c6 0x22c41648935005a 0x55404c87d11256)) (q (w 0x79e04c819083bb 0x1cdc2cb853b0229 0x2ec02d89610826 0x15c471872b018a) (w 0xc4c24e83df0a8a 0x55449a816d0f4e 0x79c0e484e3102e 0x1f440ee87f5093a))) (q (q (w 0x24d445882c9005e 0x55404c892b005a 0x16e04c88b104f6 0xa5412280d9176d) (w 0x52c0c4819d014a 0x4b4401810f0212 0x230422d807302ca 0x91204cc7bb01a6)) (q (w 0x17ec11b875f01ea 0x103c04c88bb14ea 0x5543dd88c31182 0x26602d802d1196) (w 0x110c06580d703b5 0x138c401810d025a 0x116c03989cb09a2 0x1ae2039c7e11182))))))))) (q (q (q (q (q (q (q (q (w 0x8c0fc81a90376 0x104c39b872f00fa 0x17ec3af87671386 0x230c03988bb14ea) (w 0x1f8424e87bb118e 0xbc04c81551182 0x1234016805b1196 0x1a12011c16f00b6)) (q (w 0x9140b487af09c6 0xbac004823b01da 0x4a403b842e805b 0x17fc245821e80b7) (w 0x1cbc335863911da 0x17ec3ae87671316 0x243d784e305aa 0x1822039c2eb01da))) (q (q (w 0x1dc0a2409983ca 0x712022c0450132 0x57c0a580a58312 0x11403940bb847e) (w 0x5cc3c34073848a 0x1ebc14c87c1083a 0x180425180ed0c9e 0x1f0c01687ad00e6)) (q (w 0x87a016c00905d6 0xb0424586390bfe 0x262c397809911da 0x17ec3ae876716fe) (w 0x181c13f880109c6 0x4ec4a9407385d6 0x3160e780d10222 0x2960a580e10149)))) (q (q (q (w 0x32e011827f0059 0x1cc06580451165 0xb43a58023005a 0x23643c940458046) (w 0x1d9c397817d00e7 0x138c14c88a10bf6 0x32e13f88010fbe 0x9fc40084e31885)) (q (w 0x5a40f040cb8196 0x134462140d18196 0x3140a540d381e6 0x1854113844f01a6) (w 0x5cc3c940c58806 0x9fc06288a1083a 0x1d2c065816901a2 0xb6011802d008a))) (q (q (w 0x292022c0df02f1 0xb40da40a5847e 0xfaa016c0230012 0x79431c82050916) (w 0x1d7412289611316 0x17ec2c783130ebe 0x138c16a82990f82 0x55417581c10012)) (q (w 0x12740b487ac818b 0x270c4b081e50406 0xc4c11b875f048a 0x1ebc14c87c10bf6) (w 0x2417581c1018a 0x3160aa8023005a 0x1dc2ce89f50299 0x7943358099028a))))) (q (q (q (q (w 0x31613f80c48197 0x346459858f1001 0x25844c583eb0c71 0x1d7c3ae848b0582) (w 0x29fc2fd8c070132 0xa640aa88a903ca 0x346068880109c6 0x55445482370049)) (q (w 0x31406880cb1166 0xf4012c023005a 0x9445380230012 0x9413f8082804b) (w 0x94452802305d6 0x54c0c4818e804b 0x37c026821d0426 0x4bc245849b121e))) (q (q (w 0x3bc16a84691662 0x93c00487d109c6 0x2534495810502aa 0xc442c28538805b) (w 0x164c4b88538807b 0x2f413680408107 0x1654353867702e6 0x25cc39982cf05a6)) (q (w 0x25044728bc91662 0x243e889350c02 0xee0aa803b0946 0xf7c05ec1730f4d) (w 0x38c03d893a818b 0x239401d84d109aa 0x128c47f80831282 0x262c0aa89350c02)))) (q (q (q (w 0x1ca415082970e82 0x294062832900ce 0xee47f84030c02 0xec14a80c500cd) (w 0x394300829911fe 0x2534495802d0fea 0x23fc02b80bc8077 0xec487803f0532)) (q (w 0xb43fa80e50946 0x24ac4a689350012 0x9448e88b102aa 0xf7c523402d8046) (w 0x1e9c0db84e30626 0xa640be881711fe 0x1f4449589350196 0x55411d890f0012))) (q (q (w 0xee0168023004a 0x130425983e90125 0x21405040578386 0x87c317822b0c1a) (w 0x1c03480570396 0x1e440f280a50446 0x15e06580990cd6 0x138c02b8b3f121d)) (q (w 0x32c16088170316 0x1f4449586310132 0x8c01687f50012 0x8e36480250076) (w 0x960aa872d1269 0x6fc1ba86b3011d 0xf7c38f85d50432 0x1ab419a864d013e)))))) (q (q (q (q (q (w 0x128423f829911fe 0xbc26d842d0922 0xb243fa89410a6a 0x8c40b81011196) (w 0x9440b81010ac2 0x7c46582c90476 0x5b43d3402d8046 0x257c39488d90077)) (q (w 0xb24016829911fe 0x8c26d801f1196 0x243c13e8656805b 0x1f4202bc023085a) (w 0xd0402b801f005a 0x211a016c023048a 0x15e14c88ff11b2 0x15c3fa84a302b5))) (q (q (w 0x268c13e87830e5e 0x2a202bc02309b6 0xb3c4b681f7093e 0x1e5c0ef80590ebe) (w 0x136c46585fb15f2 0x180429a802f0046 0x9f402b87d080b3 0x96012802d00b2)) (q (w 0x96012827b01a9 0x96012825f0115 0x94011846d1161 0x1cbc24f851e805b) (w 0x1d7c3b382c303ee 0x14d42fd8af903be 0x55401788a909b6 0x166216834880af)))) (q (q (q (w 0x22c444d80570129 0x1b240128023005a 0x232c00f88cc804b 0x15e0cd87d0805b) (w 0x22c2033c2471299 0x207415a407b8146 0x205c07885610916 0x19ac04c80cb0582)) (q (w 0x79400f80a5000e 0x2402b842d00ce 0x10b414c847302aa 0x20e01180250012) (w 0x3c57c82710eb9 0x1f4414c87c10bf6 0xbc00482eb09b6 0xa2415083bc801f))) (q (q (w 0x25d459889b3086a 0x136c25181a50402 0x17a41f640858c02 0x1140c48473011f) (w 0x1fd402680df0532 0x9fc4a08935010a 0x10b4017800f01ee 0x9404180230012)) (q (w 0x624047400f82aa 0x55402680df008a 0x228402887de810b 0x22c4012802300a3) (w 0x3c14c8473010a 0x8c0128009085a 0x1d2c487400f8106 0x94004834100ae))))) (q (q (q (q (w 0x1f42041c00f0046 0x243a049c00901f6 0x136c07b827f0b0e 0x27c02c88b0813f) (w 0x8c00780830126 0x24aa007c6c9004a 0x3c453800f04ca 0x1b2449a400f8d92)) (q (w 0x55405381c08047 0x5540118155075a 0x34014814a8047 0xbec046819d04b6) (w 0x58a012c4570cd2 0x19a4009862507ce 0x1bc0964013833e 0x86c217818903c6))) (q (q (w 0x14ac2cd85cb004e 0x4fc00980b302d6 0xfe43348025033e 0x484221402788ae) (w 0x17fc612402984a6 0x134400686390b36 0x262c00980b3002e 0x1ea2009c75d027e)) (q (w 0x19bc4654059830a 0x794057406f8012 0x185a041c89b1166 0x2363008637175a) (w 0x5ec546817b0fa1 0x5ec035846a8127 0x1234007817f0126 0x24e007817f0126)))) (q (q (q (w 0xb34009c0130bf5 0x9440082fb033e 0xbac546827d08ae 0x1f4204fc00f0cd2) (w 0x9e007809f004e 0x75c29883cb03a9 0x67406780290c3e 0xdc1f384f70053)) (q (w 0x7f400d887507da 0x100c04fc2490452 0x228412181eb1146 0x9f422b82990fbe) (w 0x55412282eb151a 0xdc1f38028814f 0x6c43a83ed0e1a 0x100c124822903fa))) (q (q (w 0x55422b81ed121e 0xdd435d825c8053 0x1a4418881f5035a 0x97201bc29d0a6a) (w 0x2b9c38e86b703e2 0x8542c983110e9a 0x13bc2738037024a 0xbb44ee830316c6)) (q (w 0x1b84355898b0e72 0x1b43bc876f0eea 0xc01484a90626 0x22c414c82cd053a) (w 0x1f444a088170fea 0x8c049800f014e 0x9c1228601005e 0xbec009819e804f))))))) (q (q (q (q (q (q (w 0xb543dd8457004a 0x91400e826300be 0x36c04f4013801e 0x22ec12188bd0806) (w 0x2422b82990fc2 0x172a00ec1550c2a 0x5c1cf8bf7045a 0xa642268631032a)) (q (w 0x18da00bc155001e 0x14bc2e585a51332 0x1e442a780170aba 0x554003800f0cea) (w 0x2ec17c8261004b 0x3c54687910cea 0x7dc0c988288053 0x1dfc1c585a50d66))) (q (q (w 0x256444e82310f0a 0x134427b84f30086 0x78c0a18031085e 0x1f3401783ed0296) (w 0x113410b840305aa 0x14d40ae800f0532 0x9640d8403182aa 0x1c231818901c2)) (q (w 0x11343d7854f0062 0xbbc130800f0532 0x18540c387870052 0x1643d782d50c02) (w 0x2a3400786750f22 0xa643e040298c62 0xa43e182430063 0x3c009801d0f5a)))) (q (q (q (w 0x1bc3e8401381da 0x24c00780270026 0xcbc56840138046 0x30cc07483f70466) (w 0x1bd408f8a870342 0x18c35389c3076e 0x1e4c3b4875f0ece 0x228c0c380bf0bf6)) (q (w 0x20c14c88a103ca 0xa1400780231166 0x2eca00ec35904fe 0x2be401284d10302) (w 0x16405282f90582 0x185431886750f22 0x3c22684030c02 0xb445b48b92804b))) (q (q (w 0x6540198681073e 0x122c24b85910b2a 0x57451d8a5f041a 0x262c0158025052a) (w 0x1d74031896d073a 0x61c2fd87930ebe 0x228c450844d042e 0x22b401181190532)) (q (w 0xd643c88675005e 0x9fc400801d001e 0xb04046402582aa 0xfcc4b6898b05f2) (w 0x22843af875d052a 0x12a412185fb00aa 0x19d43c8801d004a 0x8c00783590fbe))))) (q (q (q (q (w 0x1a9c020401d84fe 0x172c2d289d70f0a 0x153c00b855d0a5e 0x16440b82d501de) (w 0x61c07f894d0c62 0x232c33a879105f2 0xfb405a88b104f6 0x100c22680a5000e)) (q (w 0x1e0aa800f0532 0x9ec003806504dd 0x19f2003c00f1162 0x1dfc35983950b2a) (w 0x169426886370f0a 0xe7c5fb85cb0a66 0x12ac0ca8033061a 0xa6422686010916))) (q (q (w 0x96200bc155001e 0xe0c5d980b5084e 0x262c4ab84ef09a2 0x186c3bc876f0d56) (w 0x85c2018601002e 0x5540078299089a 0x1c14a815d041a 0x250408c81870f4e)) (q (w 0x3bc04987f511ca 0x3fc4a6881705aa 0x232c00786750f22 0x102003c8b104f6) (w 0x1b9438986a7030e 0xfc254829911fe 0x3fc4a6800704d6 0x22c413d80ef1196)))) (q (q (q (w 0x24c3fa8119001e 0x24c009801d102e 0x5c451e40078046 0x1f42009c00f02ea) (w 0x5c40ba80130e02 0x742003c00f000e 0x1b24003891d0632 0x12a41898b20800f)) (q (w 0x1fd408c890f007e 0x200459280a28027 0xa645fb4017885a 0x33461389810066) (w 0x55406d84610cd2 0x14640d18066803b 0x244014025885a 0x243f040278f5e))) (q (q (w 0x5407e40298f5a 0x10b400f801c802b 0x9f44cc80168057 0xcc421b4017800e) (w 0x84414d83f70d02 0x1acc4b68a430496 0x122c24b84ab0266 0x5643c2877f0f02)) (q (w 0x404592898f157e 0x205c164829d09da 0x250445887f50006 0xac1228601002e) (w 0x3c011817102f6 0xbac0938273005e 0x10b400a80070532 0x9a001c6c9000e)))))) (q (q (q (q (q (w 0x3c0b880158d8a 0x28f40ba8014802f 0x56076800f002e 0x5e46580090fa1) (w 0x3c00b80150049 0xb407f8266802b 0x2bc404a4025804a 0xd8440088a109da)) (q (w 0x9fc1ac81750532 0x16e42eb402b801e 0x6fc02381030622 0x1c5c376873504d2) (w 0x5840cb88df040e 0x10b40078535066a 0x3dc4a080230c02 0x22c00384ed11fe))) (q (q (w 0xa643fa881700b2 0x19d40bf81750f22 0x9401588b11196 0x54017800f0c62) (w 0x3082011c0070006 0x6644878817007e 0x5fc0ba858106c2 0x8c09585f10aaa)) (q (w 0x10b428c80150232 0x1b24001800f000e 0x5541d681c08007 0x3e0aa8724800f) (w 0x253a00ac00300f1 0x1e40018327015a 0x137406340238006 0x40411d80ab0fea)))) (q (q (q (w 0x7c03d8817003a 0x3c011842d00ae 0xc9a00ec003048a 0x53a011c015031a) (w 0xc4a781c701ce 0x8f40ce808e804b 0x3e4408402b82aa 0x1dc09c80970286)) (q (w 0x714085803903ae 0xce052823d045e 0x15c00f81ed0049 0x914207801d0046) (w 0x69c1a08078803b 0x1032011c003003a 0x26c320800d0472 0x2c400586510b42))) (q (q (w 0x153c18582eb0bea 0x6ac0018155129e 0x69c0898023129e 0x49c0018245003a) (w 0x8a406484ca8017 0x76341801b02a2 0x16b42ca835d03e5 0x1b2c3a9820f046a)) (q (w 0x205c16380c105da 0x1fd414e852502da 0x842a287a702ee 0x1b7c377872b0e86) (w 0x69c24d8313049a 0x146414c88ff003a 0x2c30a802f0a9e 0x1f444a78941001e))))) (q (q (q (q (w 0xc00a88b1123a 0x342988a26803b 0x6c11484810416 0x3627c85f501b6) (w 0x2c4c384832f026d 0x169405a81210832 0x17a41fb897903fe 0x197403f81d903a6)) (q (w 0x340d383130952 0x1fd414c88ff0246 0x6bc0bd84f908ae 0x253c3e8891d003a) (w 0x18542a782eb002a 0x49c001800f0016 0x21c09a82e8801b 0x4d40b38072802b))) (q (q (w 0x6e0018801005e 0xc0a3828d010d 0xa6445083110036 0x1d9c4b087410e5e) (w 0x2ac2fd875f0eba 0x2c29a802f02f6 0xbac035800d001e 0x21c450401b84fa)) (q (w 0x25b43a086970532 0x1d7c3ae84d912c2 0x17ec0988c61180e 0x76001802f0946) (w 0xec427582bd10e9 0x25a43a08311010e 0x1d7c3ae8961008e 0x200414c88a10bf6)))) (q (q (q (w 0x2ac230824902e2 0x6c3ef8b27003a 0xbac13e806b03d6 0x2c30a8535005e) (w 0x340078001034e 0x6093800302aa 0x187c104855d0565 0x134421b401b82aa)) (q (w 0x1d2429983f714c2 0x16c42a884b710ea 0x4f44a7865d0b4a 0xc0aa88ff066a) (w 0x136419d8070803b 0x6600c80328043 0x7540a081d70441 0x197409e801d0b96))) (q (q (w 0xc3e88249129e 0x1ab44df8086803b 0x13740f7853d007a 0x23fc21685350202) (w 0x151401d40238006 0xf404387490e5e 0xa5425180210262 0x205c0dc80190fea)) (q (w 0x2c29a802f0046 0x22c44a7854f085a 0x3414c88ff001e 0xc00087d101b6) (w 0x205c080801c8033 0x11840b8802b0036 0x14d406d80190156 0x22c4006800b0c2a)))))))) (q (q (q (q (q (w 0x3c00082990fa2 0x41a081a68003 0x60938003001a 0x2e000827d0129) (w 0x1b2400580010115 0x1f5405c894e8003 0xc00088cf0012 0x414c88ba8017)) (q (w 0x3e0048030801b 0x2414c84730109 0x3c14c85f28033 0x3e0c8800d801a) (w 0x2bc40808165004d 0x231429a8311026a 0x1243b687bb00ca 0x55400180011186))) (q (q (w 0xb444d802f06b2 0x1d043af89610eda 0x12400085fb0eba 0xf5c00a401b8016) (w 0xc29a80050622 0x230c024876d02ae 0x10741ac81550002 0x1d0437a801b0fc2)) (q (w 0x1d743b3896112d2 0x226c01685fb0ebe 0x2c024876d005e 0x5cc01340058002) (w 0x128c20e868b0f0e 0x24024876d0052 0x5413f8050802b 0x2142fd87670e5e)))) (q (q (q (w 0x14004824708e6 0x4024876d003e 0x161ad85190016 0x1342f180770069) (w 0xbe200ac045049e 0x197c16f811b030a 0x20427f401b8f22 0x12c1f0870b0142)) (q (w 0x4e402d8053009e 0x1e4405280eb00d2 0x232c032830b04a2 0x100c00585f50002) (w 0x50c048401d82aa 0x30c21d843d00d2 0x2fdc2ae8b890846 0x13fc06783f103aa))) (q (q (w 0x16cc08b81cd0bc6 0x62c00e815d030a 0xc2c12880150036 0x100c05680650bea) (w 0x2c32f80170232 0x560aa80011196 0x30d200ec1b30131 0x1bb41ce8741026a)) (q (w 0x6dc1ef83630dde 0xcd449a835b0f4e 0x21a010c1550006 0x1ca4188851d07ae) (w 0x25a44b080470e8e 0x13744b187170e36 0xcd40108173102e 0xc25189350a6a))))) (q (q (q (q (w 0x744a6808b02aa 0x5448e80190fea 0x1400b88cb1162 0x1464017800b0002) (w 0xc0d3800f06b6 0x21c2758af0800b 0x40402388c5001f 0x1e544018065073a)) (q (w 0x60c0bd81710052 0x1d743a08a3d0232 0x230c01685fb0ebe 0x1db401788c11136) (w 0xc000800b0092 0x5fc00c401582aa 0x8608380aa8033 0xa8c023839d001d))) (q (q (w 0xa401387870f96 0xc01781c101da 0x274455400f82aa 0x1d04007800704fe) (w 0x1942fd875f0eba 0xbc010818702ea 0x2400080490eda 0x91c00c80030016)) (q (w 0x1db400f800d002a 0x69c00580010092 0x21a003c003000a 0x1d0408e8c35077e) (w 0x19ea004c003066a 0x1d2421881bf0112 0x2dc1ec808706ea 0x1bb4020810306c6)))) (q (q (w 0x11c1ce80090d42 0x6dc07787a71282 0xc47f8335126a 0x6f402e400982aa) (w 0x207c58d882517f2 0x1c5c3a1836304ae 0x247419a80090dde 0xa6447f81b700ea)) (q (w 0x26843fa893b0a6a 0x61c06e817f00ca 0x5c46588b11256 0x2c0008007126a) (w 0xc002802f034e 0x382aa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,65),(1,2031700),(5,2081016),(8,17114497145),(9,41210368126443441830722980002708766728),(11,136347495432216),(13,140202162528415),(14,17114833089),(31,9150287705672744869909),(50,231),(62,12544240884268099248148),(96,1002837821204430749560088313887),(110,1117016410968490048),(164,117661972234325),(170,229),(219,9150485859658302169097),(258,15385431289735223615556),(288,13135396887104307363844),(295,12953559197),(332,201),(868,249),(925,3481957),(1232,1116958684728524830),(1249,3416405),(1478,12101501001654058819601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720930 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x8143d386ef1719 0xc4c495824f02fa 0x1ae2002c155126a 0x1cec39582410182) (w 0x1f4030870f1386 0x3bc002803f0026 0x24ec40b849b0a6a 0x74032801b129a)) (q (w 0x232c08c88e51282 0xc4c00080171256 0x2c2078011126a 0xa6447f81550006) (w 0x2c20780111162 0x103c00881490006 0x4a002c00b0006 0x3bc14c88ff036e))) (q (w 0x146445889351342 0x5fc00b818701ba 0x4400088cb000a 0x5540058003081e) (w 0xd92 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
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
  have good : Claims4 f s2720930 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3965 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1104 85),(R u57 Z2080 57),(R u57 Z3106 57)⟩,⟨⟨Z289,Z4036,Z289,Z289⟩,(R u28 Z1407 28),(R u101 Z2311 101),Z3325⟩,⟨⟨Z531,Z4112,Z531,Z531⟩,(R u37 (R u1 Z1677 1) 37),Z2420,Z3670⟩,⟨(R u80 Z820 80),(R u101 Z1895 101),(R u37 (R u21 Z2710 21) 37),Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3983,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1157 85),Z2161,Z3198⟩,⟨⟨Z402,(R Z4053 u91 91),Z402,Z402⟩,Z1520,Z2344,Z3432⟩,⟨⟨(R u80 Z592 80),Z4132,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1752,(R (R Z2459 u16 16) u64 64),Z3735⟩,⟨Z883,(R u101 Z1933 101),Z2797,Z3909⟩⟩,⟨⟨⟨Z113,Z4000,Z113,Z113⟩,(R u120 Z1223 120),Z2217,Z3257⟩,⟨⟨Z474,Z4070,Z474,Z474⟩,Z1553,Z2372,Z3506⟩,⟨⟨(R Z668 u69 69),Z4156,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1788,(R (R Z2565 u52 52) u58 58),Z3784⟩,⟨(R Z957 u20 20),(R u37 Z1974 37),(R u120 Z2889 120),Z3928⟩⟩,⟨⟨⟨Z156,(R Z4019 u20 20),Z156,Z156⟩,(R (R Z1338 u92 92) u122 122),Z2262,Z3300⟩,⟨⟨Z505,Z4092,Z505,Z505⟩,Z1595,Z2391,Z3619⟩,⟨Z770,(R (R Z1842 u44 44) u52 52),(R u120 (R u116 Z2678 116) 120),Z3860⟩,⟨(R u85 Z1062 85),(R Z2034 u56 56),(R u121 Z2940 121),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3970,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1111 85),(R u121 Z2102 121),(R u57 Z3118 57)⟩,⟨⟨Z305,Z4040,Z305,Z305⟩,(R u21 Z1449 21),Z2325,Z3331⟩,⟨⟨Z542,Z4116,Z542,Z542⟩,(R u101 (R u65 Z1703 65) 101),Z2426,Z3707⟩,⟨(R u80 Z824 80),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2736 85) 101),Z3896⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3987,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1168 85),(R Z2168 u122 122),(R Z3206 u122 122)⟩,⟨⟨(R u1 Z420 1),(R Z4057 u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1532,Z2348,Z3449⟩,⟨⟨(R u80 Z604 80),Z4136,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1758,(R u80 Z2468 80),Z3758⟩,⟨(R Z904 u20 20),(R u101 Z1938 101),Z2824,Z3916⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4005,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u57 Z1248 57),Z2221,Z3261⟩,⟨⟨Z480,Z4074,Z480,Z480⟩,Z1560,Z2378,Z3525⟩,⟨⟨(R Z694 u16 16),Z4160,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1808,(R u116 Z2583 116),Z3791⟩,⟨Z981,(R u101 Z1995 101),(R u120 (R u116 Z2902 116) 120),Z3932⟩⟩,⟨⟨⟨Z173,(R Z4023 u20 20),Z173,Z173⟩,(R u28 Z1343 28),Z2266,(R u120 Z3304 120)⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,(R Z1605 u91 91),Z2399,Z3644⟩,⟨(R u80 Z806 80),Z1848,(R u116 Z2683 116),Z3864⟩,⟨(R u85 Z1069 85),(R u120 Z2047 120),(R u121 Z2944 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3974,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1131 21),Z2135,(R u121 Z3143 121)⟩,⟨⟨Z332,Z4044,Z332,Z332⟩,(R u85 Z1482 85),Z2333,Z3349⟩,⟨⟨Z551,Z4122,Z551,Z551⟩,Z1724,Z2431,Z3713⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1908 37),Z2753,Z3901⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3992,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1180,(R (R Z2193 u44 44) u59 59),Z3211⟩,⟨⟨(R u65 Z449 65),(R Z4062 u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1539,Z2358,Z3465⟩,⟨⟨Z619,Z4141,Z619,Z619⟩,Z1770,(R u80 Z2477 80),Z3763⟩,⟨Z926,Z1958,(R u120 Z2840 120),Z3920⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4011,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1282 u91 91),Z2252,(R u120 Z3292 120)⟩,⟨⟨Z495,Z4079,Z495,Z495⟩,Z1569,Z2382,Z3577⟩,⟨⟨(R u80 Z713 80),Z4167,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1812,(R (R Z2615 u52 52) u59 59),Z3823⟩,⟨(R u116 Z1028 116),(R u101 Z2000 101),(R u57 Z2926 57),Z3937⟩⟩,⟨⟨⟨Z184,(R Z4027 u20 20),Z184,Z184⟩,Z1358,Z2270,(R u120 Z3308 120)⟩,⟨⟨Z519,Z4103,Z519,Z519⟩,(R u80 Z1640 80),Z2406,Z3654⟩,⟨(R u80 Z810 80),(R u37 Z1879 37),(R u116 Z2688 116),Z3874⟩,⟨(R u21 Z1077 21),(R u120 Z2053 120),(R u121 Z3028 121),Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3979,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1142 21),(R Z2142 u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z345,Z4049,Z345,Z345⟩,Z1514,Z2340,Z3412⟩,⟨⟨Z565,Z4126,Z565,Z565⟩,Z1729,Z2435,Z3719⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1913 37),(R u120 Z2790 120),Z3905⟩⟩,⟨⟨⟨Z87,Z3996,Z87,Z87⟩,(R u120 Z1215 120),Z2197,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z463,Z4066,Z463,Z463⟩,Z1544,Z2367,Z3495⟩,⟨⟨Z651,Z4148,Z651,Z651⟩,Z1775,Z2541,Z3778⟩,⟨Z934,(R u37 Z1962 37),Z2850,(R Z3924 u91 91)⟩⟩,⟨⟨⟨Z146,Z4015,Z146,Z146⟩,Z1322,Z2257,Z3296⟩,⟨⟨Z500,Z4083,Z500,Z500⟩,Z1583,Z2387,Z3589⟩,⟨(R Z748 u16 16),Z1817,Z2646,Z3835⟩,⟨(R u21 Z1050 21),Z2018,(R u121 Z2935 121),Z3942⟩⟩,⟨⟨⟨Z261,(R Z4032 u20 20),Z261,Z261⟩,(R u28 Z1398 28),(R u37 Z2290 37),Z3318⟩,⟨⟨Z525,Z4107,Z525,Z525⟩,(R Z1654 u92 92),Z2414,Z3663⟩,⟨(R u80 Z815 80),(R u101 Z1890 101),(R u120 (R u116 Z2692 116) 120),Z3879⟩,⟨(R u21 Z1083 21),(R u57 Z2067 57),Z3052,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3966,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1107 85),(R u121 Z2093 121),(R u57 Z3111 57)⟩,⟨⟨(R Z297 u69 69),Z4037,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u28 Z1410 28),(R u101 Z2317 101),Z3327⟩,⟨⟨Z532,Z4113,Z532,Z532⟩,(R u37 (R u1 Z1678 1) 37),Z2421,Z3672⟩,⟨(R u80 Z821 80),(R u101 Z1896 101),(R u37 (R u21 Z2716 21) 37),Z3885⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3984,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1158 85),(R Z2164 u122 122),Z3200⟩,⟨⟨(R u1 Z408 1),(R Z4054 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1521,Z2345,Z3433⟩,⟨⟨(R u80 Z596 80),Z4133,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1753,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3746⟩,⟨Z901,(R u101 Z1934 101),Z2804,Z3910⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4001,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u120 Z1226 120),Z2218,Z3258⟩,⟨⟨Z475,Z4071,Z475,Z475⟩,Z1557,Z2373,Z3517⟩,⟨⟨(R Z669 u69 69),Z4157,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1796,(R (R Z2567 u52 52) u58 58),Z3786⟩,⟨Z968,(R u101 Z1985 101),(R u120 (R u116 Z2892 116) 120),Z3929⟩⟩,⟨⟨⟨Z159,(R Z4020 u20 20),Z159,Z159⟩,(R Z1339 u122 122),Z2263,(R u120 Z3301 120)⟩,⟨⟨Z506,Z4094,Z506,Z506⟩,Z1599,Z2392,Z3620⟩,⟨Z776,(R (R Z1843 u44 44) u52 52),(R u120 (R u116 Z2679 116) 120),Z3861⟩,⟨(R u85 Z1065 85),(R u120 Z2043 120),(R u121 Z2941 121),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3971,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1112 85),(R u121 Z2106 121),(R u121 Z3132 121)⟩,⟨⟨Z308,Z4041,Z308,Z308⟩,Z1470,Z2329,Z3339⟩,⟨⟨Z543,Z4117,Z543,Z543⟩,(R u101 (R u65 Z1704 65) 101),Z2427,Z3708⟩,⟨(R u80 Z825 80),Z1905,(R u101 (R u85 Z2742 85) 101),Z3897⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1169 85),(R Z2169 u122 122),(R Z3207 u122 122)⟩,⟨⟨(R u65 Z434 65),(R Z4058 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1533,Z2349,Z3458⟩,⟨⟨(R u80 Z609 80),Z4138,(R u80 Z609 80),(R u80 Z609 80)⟩,Z1761,(R u80 Z2470 80),Z3759⟩,⟨Z920,(R u101 Z1939 101),(R Z2829 u56 56),Z3917⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1256,Z2222,Z3262⟩,⟨⟨Z488,Z4076,Z488,Z488⟩,Z1562,Z2379,Z3550⟩,⟨⟨(R Z695 u16 16),Z4161,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1809,Z2586,Z3810⟩,⟨(R Z984 u91 91),(R u101 Z1996 101),(R u120 Z2909 120),Z3933⟩⟩,⟨⟨⟨Z175,(R Z4024 u20 20),Z175,Z175⟩,(R u28 Z1346 28),Z2267,(R u120 Z3305 120)⟩,⟨⟨Z515,Z4100,Z515,Z515⟩,Z1606,Z2400,Z3645⟩,⟨(R u80 Z807 80),(R u116 Z1858 116),(R u120 (R u116 Z2684 116) 120),Z3866⟩,⟨(R u85 Z1073 85),Z2048,(R (R u121 Z2945 121) u122 122),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3975,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1132 21),(R (R Z2138 u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨Z333,Z4045,Z333,Z333⟩,Z1496,Z2335,Z3352⟩,⟨⟨Z556,Z4123,Z556,Z556⟩,Z1726,Z2432,Z3715⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1910 37),Z2770,(R Z3902 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3993,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1196,(R (R Z2194 u44 44) u59 59),Z3226⟩,⟨⟨Z455,(R Z4063 u91 91),Z455,Z455⟩,Z1541,Z2361,Z3467⟩,⟨⟨Z621,Z4143,Z621,Z621⟩,Z1771,Z2482,Z3764⟩,⟨Z927,(R u37 Z1959 37),(R u120 Z2841 120),Z3921⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1288,Z2253,Z3293⟩,⟨⟨Z497,Z4080,Z497,Z497⟩,Z1571,Z2383,Z3578⟩,⟨Z722,Z1813,(R (R Z2616 u52 52) u59 59),Z3824⟩,⟨(R u116 Z1031 116),Z2009,(R u57 Z2927 57),Z3938⟩⟩,⟨⟨⟨Z187,(R Z4028 u20 20),Z187,Z187⟩,(R Z1367 u59 59),Z2274,Z3309⟩,⟨⟨Z520,Z4104,Z520,Z520⟩,(R u80 Z1642 80),Z2409,Z3656⟩,⟨(R u80 Z811 80),(R u37 Z1882 37),(R u116 Z2689 116),Z3875⟩,⟨(R u21 Z1078 21),(R u120 Z2054 120),(R u121 Z3036 121),Z3956⟩⟩⟩,⟨⟨⟨⟨Z35,Z3980,Z35,Z35⟩,(R u21 Z1144 21),(R (R Z2143 u44 44) u58 58),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z350 u69 69),(R Z4050 u91 91),(R Z350 u69 69),(R Z350 u69 69)⟩,Z1515,Z2341,Z3424⟩,⟨⟨(R u28 Z568 28),Z4128,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1732,(R (R Z2456 u44 44) u64 64),Z3721⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1915 37),(R u120 Z2793 120),Z3906⟩⟩,⟨⟨⟨Z88,Z3997,Z88,Z88⟩,(R u120 Z1217 120),Z2201,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z466,Z4067,Z466,Z466⟩,Z1545,Z2368,Z3496⟩,⟨⟨Z657,Z4151,Z657,Z657⟩,Z1782,Z2548,Z3780⟩,⟨Z936,(R u37 Z1969 37),Z2852,Z3925⟩⟩,⟨⟨⟨Z148,Z4016,Z148,Z148⟩,Z1331,Z2258,Z3297⟩,⟨⟨Z501,Z4085,Z501,Z501⟩,Z1587,Z2388,Z3598⟩,⟨(R Z749 u16 16),Z1818,(R u120 (R u116 Z2674 116) 120),Z3854⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2022,(R u121 Z2937 121),(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z262,(R Z4033 u20 20),Z262,Z262⟩,(R u28 Z1400 28),Z2299,Z3319⟩,⟨⟨Z528,Z4108,Z528,Z528⟩,Z1659,Z2415,Z3665⟩,⟨(R u80 Z816 80),(R u101 Z1891 101),(R u116 Z2693 116),Z3880⟩,⟨(R u21 Z1085 21),(R u57 Z2070 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3967,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1108 85),(R u121 Z2096 121),(R u57 Z3112 57)⟩,⟨⟨(R Z298 u69 69),Z4038,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u28 Z1413 28),(R u101 Z2320 101),Z3328⟩,⟨⟨Z533,Z4114,Z533,Z533⟩,(R u101 (R u65 Z1692 65) 101),Z2424,Z3689⟩,⟨(R u80 Z822 80),(R u101 Z1898 101),(R u37 (R u21 Z2719 21) 37),Z3886⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3985 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1159 85),(R Z2166 u122 122),Z3204⟩,⟨⟨(R u1 Z411 1),(R Z4055 u91 91),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1527,Z2346,Z3437⟩,⟨⟨(R u80 Z598 80),Z4134,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1755,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3752⟩,⟨Z902,(R u101 Z1936 101),Z2806,Z3913⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4002,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1235,Z2219,Z3259⟩,⟨⟨Z477,Z4072,Z477,Z477⟩,Z1558,Z2374,Z3521⟩,⟨⟨Z671,Z4158,Z671,Z671⟩,Z1799,Z2577,Z3787⟩,⟨Z969,(R u101 Z1986 101),(R u120 (R u116 Z2896 116) 120),Z3930⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4021 u20 20),(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1340 u92 92) u122 122),Z2264,Z3302⟩,⟨⟨Z507,Z4097,Z507,Z507⟩,(R Z1600 u91 91),Z2395,Z3632⟩,⟨(R u80 Z804 80),(R (R Z1844 u44 44) u52 52),(R u120 (R u116 Z2680 116) 120),Z3862⟩,⟨(R u85 Z1066 85),Z2044,(R u121 Z2942 121),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3972,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,(R u121 Z2109 121),(R u121 Z3137 121)⟩,⟨⟨Z309,Z4042,Z309,Z309⟩,(R u85 Z1475 85),Z2330,Z3341⟩,⟨⟨Z545,Z4119,Z545,Z545⟩,Z1712,Z2428,Z3710⟩,⟨(R u80 Z827 80),(R u37 Z1906 37),(R u101 (R u85 Z2745 85) 101),Z3899⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3989,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1170 85),Z2170,(R Z3209 u122 122)⟩,⟨⟨(R u65 Z437 65),(R Z4059 u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1537,Z2353,Z3462⟩,⟨⟨(R Z615 u92 92),Z4139,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1763,(R u80 Z2474 80),Z3760⟩,⟨Z923,(R u101 Z1940 101),(R Z2830 u56 56),Z3918⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4007,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1268 121),Z2250,Z3263⟩,⟨⟨Z489,Z4077,Z489,Z489⟩,Z1563,Z2380,Z3560⟩,⟨⟨(R Z697 u16 16),Z4165,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1810,(R Z2592 u122 122),Z3820⟩,⟨(R Z988 u91 91),(R u101 Z1998 101),(R u57 Z2923 57),Z3934⟩⟩,⟨⟨⟨Z176,(R Z4025 u20 20),Z176,Z176⟩,(R u28 Z1347 28),Z2268,Z3306⟩,⟨⟨Z516,Z4101,Z516,Z516⟩,(R (R Z1630 u16 16) u64 64),Z2401,Z3652⟩,⟨(R u80 Z808 80),(R u116 Z1860 116),(R u120 (R u116 Z2685 116) 120),Z3868⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2049 120),(R u121 Z3026 121),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3976,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),(R (R Z2140 u44 44) u58 58),Z3158⟩,⟨⟨Z336,Z4047,Z336,Z336⟩,Z1500,Z2336,Z3372⟩,⟨⟨(R Z559 u91 91),Z4124,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1727,Z2433,Z3716⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1911 37),Z2771,Z3903⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3994,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1205 u20 20) u56 56),(R (R Z2195 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z459,(R Z4064 u91 91),Z459,Z459⟩,Z1542,Z2362,Z3488⟩,⟨⟨Z622,Z4145,Z622,Z622⟩,Z1773,(R u57 Z2490 57),Z3775⟩,⟨Z929,(R u37 Z1960 37),(R u120 Z2842 120),(R Z3922 u20 20)⟩⟩,⟨⟨⟨Z139,Z4013,Z139,Z139⟩,(R u28 Z1299 28),Z2255,Z3294⟩,⟨⟨Z498,Z4081,Z498,Z498⟩,Z1572,Z2385,Z3579⟩,⟨Z724,Z1814,(R (R Z2618 u52 52) u59 59),Z3825⟩,⟨(R Z1036 u92 92),Z2011,(R u57 Z2928 57),Z3939⟩⟩,⟨⟨⟨Z189,(R Z4029 u20 20),Z189,Z189⟩,(R u28 Z1395 28),Z2275,(R u120 Z3310 120)⟩,⟨⟨Z521,Z4105,Z521,Z521⟩,(R u80 Z1646 80),Z2411,Z3658⟩,⟨(R u80 Z813 80),(R u37 (R Z1888 u5 5) 37),(R u120 (R u116 Z2690 116) 120),Z3876⟩,⟨(R u21 Z1080 21),Z2059,(R u121 Z3037 121),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3981 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1145 21),Z2154,(R Z3183 u58 58)⟩,⟨⟨(R Z352 u69 69),(R Z4051 u91 91),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1516,Z2342,Z3425⟩,⟨⟨(R u28 Z579 28),Z4130,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1735,(R (R Z2457 u16 16) u44 44),Z3722⟩,⟨(R u85 (R u65 Z873 65) 85),Z1931,(R u120 Z2794 120),Z3907⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3998,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1219,Z2203,(R Z3237 u59 59)⟩,⟨⟨Z470,Z4068,Z470,Z470⟩,Z1547,Z2369,Z3501⟩,⟨⟨(R Z665 u69 69),Z4152,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1785,(R (R Z2562 u52 52) u58 58),Z3782⟩,⟨Z954,(R u37 Z1970 37),Z2858,Z3926⟩⟩,⟨⟨⟨Z150,(R Z4017 u20 20),Z150,Z150⟩,(R (R Z1336 u92 92) u122 122),Z2259,(R u120 Z3298 120)⟩,⟨⟨Z503,Z4086,Z503,Z503⟩,Z1588,Z2389,Z3613⟩,⟨(R u80 Z756 80),Z1819,(R u116 Z2675 116),Z3858⟩,⟨(R u85 Z1060 85),Z2024,(R u121 Z2938 121),Z3944⟩⟩,⟨⟨⟨Z264,(R Z4034 u91 91),Z264,Z264⟩,(R u28 Z1401 28),(R u101 Z2304 101),Z3321⟩,⟨⟨Z529,Z4109,Z529,Z529⟩,(R u37 (R u1 Z1666 1) 37),Z2416,Z3666⟩,⟨(R u80 Z817 80),(R u101 Z1892 101),(R u116 Z2697 116),Z3881⟩,⟨(R u21 Z1086 21),(R u57 Z2074 57),(R (R Z3101 u92 92) u122 122),(R Z3963 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3969,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),(R u121 Z2100 121),(R u57 Z3117 57)⟩,⟨⟨Z300,Z4039,Z300,Z300⟩,(R u28 (R Z1415 u20 20) 28),(R u101 Z2322 101),Z3330⟩,⟨⟨Z539,Z4115,Z539,Z539⟩,(R u101 (R u65 Z1698 65) 101),Z2425,Z3690⟩,⟨(R u80 Z823 80),(R u101 Z1901 101),(R u37 (R u21 Z2720 21) 37),Z3895⟩⟩,⟨⟨⟨Z61,(R Z3986 u91 91),Z61,Z61⟩,(R u85 Z1166 85),(R Z2167 u122 122),(R Z3205 u122 122)⟩,⟨⟨(R u1 Z414 1),(R Z4056 u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1530,Z2347,Z3439⟩,⟨⟨(R u80 Z602 80),Z4135,(R u80 Z602 80),(R u80 Z602 80)⟩,Z1756,(R u80 Z2465 80),Z3756⟩,⟨Z903,(R u101 Z1937 101),Z2823,Z3915⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4003,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1239 57),Z2220,Z3260⟩,⟨⟨Z478,Z4073,Z478,Z478⟩,Z1559,Z2377,Z3524⟩,⟨⟨Z678,Z4159,Z678,Z678⟩,Z1800,(R u116 Z2579 116),Z3789⟩,⟨Z972,(R u101 Z1987 101),(R u120 (R u116 Z2897 116) 120),Z3931⟩⟩,⟨⟨⟨Z172,(R Z4022 u20 20),Z172,Z172⟩,(R u28 Z1342 28),Z2265,Z3303⟩,⟨⟨Z510,Z4098,Z510,Z510⟩,(R Z1601 u91 91),Z2398,Z3635⟩,⟨(R u80 Z805 80),Z1846,(R u116 Z2682 116),Z3863⟩,⟨(R u85 Z1068 85),(R u120 Z2045 120),(R u121 Z2943 121),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3973,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1130 21),Z2117,(R u121 Z3138 121)⟩,⟨⟨(R Z323 u5 5),Z4043,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1481 85),Z2332,Z3347⟩,⟨⟨Z547,Z4121,Z547,Z547⟩,Z1723,Z2430,Z3712⟩,⟨Z830,(R u37 Z1907 37),(R u101 (R u85 Z2746 85) 101),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3991,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1171 85),(R (R Z2191 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨(R u65 Z443 65),(R Z4060 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1538,Z2356,Z3463⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,Z1765,(R u80 Z2476 80),Z3762⟩,⟨Z924,(R u101 Z1941 101),(R u120 Z2837 120),Z3919⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1271 121),Z2251,Z3291⟩,⟨⟨Z492,Z4078,Z492,Z492⟩,Z1566,Z2381,Z3574⟩,⟨⟨(R u80 Z698 80),Z4166,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1811,Z2594,Z3821⟩,⟨(R u116 Z1019 116),(R u101 Z1999 101),(R u57 Z2924 57),Z3935⟩⟩,⟨⟨⟨Z181,(R Z4026 u20 20),Z181,Z181⟩,(R u28 Z1349 28),Z2269,(R u120 Z3307 120)⟩,⟨⟨Z518,Z4102,Z518,Z518⟩,(R u80 Z1635 80),Z2402,Z3653⟩,⟨(R u80 Z809 80),Z1866,(R u120 (R u116 Z2686 116) 120),Z3873⟩,⟨Z1076,(R u120 Z2051 120),(R u121 Z3027 121),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3978,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),(R (R Z2141 u44 44) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z343,Z4048,Z343,Z343⟩,Z1510,Z2339,Z3390⟩,⟨⟨(R Z564 u91 91),Z4125,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1728,Z2434,Z3718⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1912 37),(R Z2777 u56 56),Z3904⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3995,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1213,(R Z2196 u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z460,Z4065,Z460,Z460⟩,Z1543,Z2366,Z3489⟩,⟨⟨(R Z643 u5 5),Z4147,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1774,Z2537,Z3776⟩,⟨Z932,(R u37 Z1961 37),Z2849,Z3923⟩⟩,⟨⟨⟨Z141,Z4014,Z141,Z141⟩,Z1319,Z2256,(R u120 Z3295 120)⟩,⟨⟨Z499,Z4082,Z499,Z499⟩,Z1582,Z2386,Z3582⟩,⟨(R Z747 u16 16),Z1815,(R u116 Z2626 116),Z3830⟩,⟨(R u21 Z1049 21),Z2016,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3940⟩⟩,⟨⟨⟨Z247,(R Z4031 u20 20),Z247,Z247⟩,(R u28 Z1397 28),Z2276,Z3317⟩,⟨⟨Z522,Z4106,Z522,Z522⟩,(R u80 Z1648 80),Z2413,Z3661⟩,⟨(R u80 Z814 80),(R u101 Z1889 101),(R u120 (R u116 Z2691 116) 120),Z3878⟩,⟨(R u21 Z1081 21),Z2064,(R u121 Z3039 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3982 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),Z2156,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z363,(R Z4052 u91 91),Z363,Z363⟩,Z1519,Z2343,Z3430⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4131,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1749,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3724⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1932 101),(R u120 Z2795 120),Z3908⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3999,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u120 Z1221 120),Z2213,Z3253⟩,⟨⟨Z472,Z4069,Z472,Z472⟩,Z1550,Z2371,Z3505⟩,⟨⟨(R Z666 u69 69),Z4153,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1787,(R (R Z2563 u52 52) u58 58),Z3783⟩,⟨Z956,(R u37 Z1972 37),(R u120 (R u116 Z2886 116) 120),Z3927⟩⟩,⟨⟨⟨Z154,(R (R Z4018 u20 20) u91 91),Z154,Z154⟩,(R (R Z1337 u92 92) u122 122),Z2261,(R u120 Z3299 120)⟩,⟨⟨Z504,Z4087,Z504,Z504⟩,Z1589,Z2390,Z3615⟩,⟨(R u80 Z758 80),(R (R Z1839 u44 44) u52 52),(R u116 Z2677 116),Z3859⟩,⟨(R u85 Z1061 85),Z2029,(R u121 Z2939 121),(R Z3945 u91 91)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4035,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u28 Z1404 28),(R u101 Z2310 101),Z3322⟩,⟨⟨Z530,Z4111,Z530,Z530⟩,(R u37 (R u1 Z1672 1) 37),Z2418,Z3668⟩,⟨(R u80 Z819 80),(R u101 Z1894 101),Z2700,Z3882⟩,⟨(R u85 Z1103 85),(R u57 Z2076 57),Z3105,Z3964⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
