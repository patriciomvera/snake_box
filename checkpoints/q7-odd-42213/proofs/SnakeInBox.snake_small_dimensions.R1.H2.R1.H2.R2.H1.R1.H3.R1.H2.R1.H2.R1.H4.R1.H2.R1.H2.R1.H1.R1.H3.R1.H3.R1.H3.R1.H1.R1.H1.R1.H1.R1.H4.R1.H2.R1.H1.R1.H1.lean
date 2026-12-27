import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 57349) (lf 57349)) (node (lf 53328528793629) (lf 117661166649416) (lf 53328528793629) (lf 53328528793629)) (lf 55530236715013) (lf 1153045214162190496)) (node (node (lf 110511187370117) (lf 3342697) (lf 110511187370117) (lf 110511187370117)) (lf 15637749927) (lf 1695939) (lf 136904835670185)) (node (node (lf 46732801122323) (lf 138548666662936) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783057) (lf 123709085524113) (lf 8892402629997261095088)) (node (node (lf 1269787) (lf 16912810108) (lf 1269787) (lf 1269787)) (lf 68723839311901) (lf 1794139) (lf 141304224751809))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 88521357631633) (lf 136353669906516) (lf 88521357631633) (lf 88521357631633)) (lf 7822338331541218279556) (lf 128108474179749)) (node (node (lf 112710479126669) (lf 3449251) (lf 112710479126669) (lf 112710479126669)) (lf 3288703013) (lf 14027432077) (lf 68726792429613)) (node (node (lf 117108525703317) (lf 136349911810076) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 51132995510293) (lf 712759)) (node (node (lf 51131384569883) (lf 12885426230) (lf 51131384569883) (lf 51131384569883)) (lf 139100905971869) (lf 68725987057741) (lf 3318163))) (node (node (node (lf 4764803079) (lf 3457353) (lf 4764803079) (lf 4764803079)) (node (lf 7084274890716363292816) (lf 126459138850916) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 127008023044231) (lf 1071983720075411622)) (node (node (lf 927837190414786694) (lf 11275468816) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906349229) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 47830836387863) (lf 136350046027806) (lf 47830836387863) (lf 47830836387863)) (lf 12148088985) (lf 990910679573102740) (lf 208915598639164)) (node (node (lf 8117414157133615939732) (lf 109964048269376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953575611) (lf 123709890863261) (lf 3457297))) (node (node (node (lf 40133852209159) (lf 3293533) (lf 40133852209159) (lf 40133852209159)) (node (lf 125906229502117) (lf 138554572243056) (lf 125906229502117) (lf 125906229502117)) (lf 114912455614601) (lf 128108608659625)) (node (node (lf 1204243) (lf 11275534360) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 62127843385361) (lf 1974385)) (node (node (lf 1253401) (lf 16912449571) (lf 1253401) (lf 1253401)) (lf 12819325107) (lf 123709622509721) (lf 140754267521214)) (node (node (lf 105014166282395) (lf 14362894422) (lf 105014166282395) (lf 105014166282395)) (lf 12953559201) (lf 12913148743045081579550) (lf 3490079)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 35736342749201) (lf 13422649416) (lf 35736342749201) (lf 35736342749201)) (lf 97926681115943859833552900) (lf 1876069)) (node (node (lf 110512261177481) (lf 3285391) (lf 110512261177481) (lf 110512261177481)) (lf 15637749897) (lf 1679437) (lf 909419)) (node (node (lf 29138736029701) (lf 10469425180) (lf 29138736029701) (lf 29138736029701)) (lf 97318390276241) (lf 8855378520966094717072) (lf 2056419)) (node (node (lf 10404369013426501148690) (lf 13087703092) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557187741) (lf 16846135515) (lf 141303956250849))) (node (node (node (lf 10000343173) (lf 3473729) (lf 10000343173) (lf 10000343173)) (node (lf 123705863954585) (lf 126458199326806) (lf 123705863954585) (lf 123705863954585)) (lf 47834058006599) (lf 1044961022799544484)) (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (lf 4094009381) (lf 15906611405) (lf 132507057823949)) (node (node (lf 117108525670533) (lf 98966650126366) (lf 117108525670533) (lf 117108525670533)) (lf 169328347742228) (lf 1531274456545656852) (lf 17249018073)) (node (node (lf 85837127663781805736230924) (lf 14227767350) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9298023808194401697948) (lf 68725718556701) (lf 3449251))) (node (node (node (lf 10134560903) (lf 3244363) (lf 10134560903) (lf 10134560903)) (node (lf 1351717) (lf 138553766936676) (lf 1351717) (lf 1351717)) (lf 1646665) (lf 57731273498697)) (node (node (lf 82209907356971112272592904) (lf 9664225296) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3288719399) (lf 16040714383) (lf 62129856700463)) (node (node (lf 84023517546408279781031942) (lf 442403) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16711688361) (lf 118211661586583) (lf 139105067180221)) (node (node (lf 1302559) (lf 125357211287616) (lf 1302559) (lf 1302559)) (lf 12819325087) (lf 139103053717661) (lf 3408153))) (node (node (node (lf 9739988966106397196292) (lf 3375457) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1026919682362613892) (lf 7969930299079227113608) (lf 136904835915977)) (node (node (lf 10403094675) (lf 10201096216) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715618958) (lf 132505178595529) (lf 111225344864161882050265136)) (node (node (lf 1261025489527685128) (lf 1376323) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16845856923) (lf 123709622493385) (lf 17249050873)) (node (node (lf 105014032031895) (lf 15302418532) (lf 105014032031895) (lf 105014032031895)) (lf 1597507) (lf 12986944728738600452128) (lf 3309861)))) (node (node (node (node (lf 106662426886276) (lf 3506487) (lf 106662426886276) (lf 106662426886276)) (node (lf 53328528777241) (lf 138551887888456) (lf 53328528777241) (lf 53328528777241)) (lf 125908377215173) (lf 59930162274341)) (node (node (lf 15944059559941) (lf 3441009) (lf 15944059559941) (lf 15944059559941)) (lf 1433773) (lf 6241755205) (lf 2056427)) (node (node (lf 46732801122309) (lf 109961632350236) (lf 46732801122309) (lf 46732801122309)) (lf 132503030833297) (lf 14430150867) (lf 1859763)) (node (node (lf 102814874558611) (lf 123157382692916) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021021) (lf 1810525) (lf 9482761497348356702400))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 88521223381137) (lf 136353804124246) (lf 88521223381137) (lf 88521223381137)) (lf 127007486189767) (lf 131407277777095)) (node (node (lf 17043571204103) (lf 3441021) (lf 17043571204103) (lf 17043571204103)) (lf 11879686309) (lf 1695823) (lf 132507057627309)) (node (node (lf 7822122132367603810436) (lf 13087522846) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148170901) (lf 121510599237829) (lf 16980598971)) (node (node (lf 103914386186389) (lf 15435874358) (lf 103914386186389) (lf 103914386186389)) (lf 35738356244535) (lf 123709890977949) (lf 3383707))) (node (node (node (lf 11208351879) (lf 3342673) (lf 11208351879) (lf 11208351879)) (node (lf 10773348923200854310916) (lf 138553901154406) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 12101532530700077023300) (lf 66528037642341)) (node (node (lf 97316510998665) (lf 123154966773776) (lf 97316510998665) (lf 97316510998665)) (lf 4228243495) (lf 62127843434569) (lf 132507192058031)) (node (node (lf 118208171548823) (lf 14227767331) (lf 118208171548823) (lf 118208171548823)) (lf 136352328220840) (lf 118761685827734) (lf 1153060609606910172)) (node (node (lf 52231030431767) (lf 131954281152576) (lf 52231030431767) (lf 52231030431767)) (lf 35738356260913) (lf 9298167940976811344028) (lf 3522841))) (node (node (node (lf 110510650499207) (lf 3490145) (lf 110510650499207) (lf 110510650499207)) (lf 127005338443943) (lf 8560262142083443753096) (lf 132506789388489)) (node (node (lf 12013723795) (lf 117657945423896) (lf 12013723795) (lf 12013723795)) (lf 35737416605713) (lf 132505178595473) (lf 132507192107241)) (node (node (lf 10268893333) (lf 14362673238) (lf 10268893333) (lf 10268893333)) (lf 35738222026781) (lf 119311307448473) (lf 17249018097)) (node (node (lf 855771900802187414) (lf 1597547) (lf 855771900802187414) (lf 855771900802187414)) (lf 1630403) (lf 1585320401323032608) (lf 3162411)))) (node (node (node (node (lf 2483101701) (lf 3211583) (lf 2483101701) (lf 2483101701)) (node (lf 53328528744465) (lf 126458065109076) (lf 53328528744465) (lf 53328528744465)) (lf 117111747289221) (lf 1603340847750348836)) (node (node (lf 9887797121271134789636) (lf 3539313) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1925295) (lf 7315496973) (lf 62129722662957)) (node (node (lf 99516339626131) (lf 125354795368476) (lf 99516339626131) (lf 99516339626131)) (lf 12550840499) (lf 14430134419) (lf 991319)) (node (node (lf 837756402579759250) (lf 15772057652) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472877) (lf 68725718605909) (lf 3227907))) (node (node (node (lf 13221798021) (lf 3227975) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454621) (lf 15772418144) (lf 123708011454621) (lf 123708011454621)) (lf 127007083520135) (lf 1071984270166999238)) (node (node (lf 96217938927759) (lf 3383707) (lf 96217938927759) (lf 96217938927759)) (lf 12684992677) (lf 6375989319) (lf 139104127393965)) (node (node (lf 30238247673875) (lf 123155906297886) (lf 30238247673875) (lf 30238247673875)) (lf 4228309015) (lf 990910679573217476) (lf 2072701)) (node (node (lf 103914654638229) (lf 16643981366) (lf 103914654638229) (lf 103914654638229)) (lf 35738356146207) (lf 123709890928845) (lf 3244301))) (node (node (node (lf 13356032135) (lf 3490133) (lf 13356032135) (lf 13356032135)) (node (lf 99517145063557) (lf 16644923512) (lf 99517145063557) (lf 99517145063557)) (lf 12101532530700077006856) (lf 13282196226605860044900)) (node (node (lf 7674638247921714299016) (lf 138548129792016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819243183) (lf 62127843418185) (lf 16040911023)) (node (node (lf 711652314142883974) (lf 15435874339) (lf 711652314142883974) (lf 711652314142883974)) (lf 4228341787) (lf 136903762043093) (lf 1153060608667254972)) (node (node (lf 86441664369572614550798350) (lf 13423370312) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1441187619047604256) (lf 53332690034719) (lf 3440925))) (node (node (node (lf 84122371432581) (lf 3424613) (lf 84122371432581) (lf 84122371432581)) (lf 126455515504774) (lf 1695949) (lf 128108474212521)) (node (node (lf 1220629) (lf 10201423896) (lf 1220629) (lf 1220629)) (lf 11216124826914795126800) (lf 132506252353741) (lf 132507057856721)) (node (node (lf 119307280490633) (lf 1376363) (lf 119307280490633) (lf 119307280490633)) (lf 35738221977629) (lf 136904298930329) (lf 17248952513)) (node (node (lf 1318945) (lf 16644595832) (lf 1318945) (lf 1318945)) (lf 46734412161093) (lf 1153045214430691536) (lf 3309867))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391797) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 18144022437905) (lf 123158724870216) (lf 18144022437905) (lf 18144022437905)) (lf 55531042086981) (lf 9445746396616225063072)) (node (node (lf 110512261111941) (lf 3309933) (lf 110512261111941) (lf 110512261111941)) (lf 11879653541) (lf 1794255) (lf 9150666052579048063144)) (node (node (lf 15944596496389) (lf 86871887822876) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607919) (lf 132505178546321) (lf 9445818464107209818288)) (node (node (lf 32437673631771) (lf 12080037940) (lf 32437673631771) (lf 32437673631771)) (lf 68723570810925) (lf 6376104027) (lf 141304224686305))) (node (node (node (lf 4630683653) (lf 3375425) (lf 4630683653) (lf 4630683653)) (node (lf 106113677910173) (lf 138552693194836) (lf 106113677910173) (lf 106113677910173)) (lf 8412634141899923931268) (lf 130307497435301)) (node (node (lf 95118293049477) (lf 3473785) (lf 95118293049477) (lf 95118293049477)) (lf 4094042157) (lf 14832738501) (lf 110016382146554406048989228)) (node (node (lf 117108257235077) (lf 138548935098396) (lf 117108257235077) (lf 117108257235077)) (lf 33538661720085) (lf 186923151433796) (lf 2039929)) (node (node (lf 51129505521685) (lf 548918) (lf 51129505521685) (lf 51129505521685)) (lf 139100905906333) (lf 53332555702301) (lf 3326211))) (node (node (node (lf 2617368583) (lf 3490121) (lf 2617368583) (lf 2617368583)) (node (lf 8265006124671624741008) (lf 15772450916) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7896134315035445444742) (lf 1908841)) (node (node (lf 927837191354310790) (lf 98965710602256) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906218125) (lf 14027448463) (lf 1957999)) (node (node (lf 30238247673863) (lf 138549069316126) (lf 30238247673863) (lf 30238247673863)) (lf 16711590057) (lf 1761367) (lf 1711436585126035516)) (node (node (lf 8117414157133615939724) (lf 116561118134336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115691307167) (lf 139103322218653) (lf 3277077))) (node (node (node (lf 13745036271621) (lf 3211615) (lf 13745036271621) (lf 13745036271621)) (node (lf 125906229436549) (lf 138555109113976) (lf 125906229436549) (lf 125906229436549)) (lf 119310502125705) (lf 136905372803303)) (node (node (lf 1812111379) (lf 98966247473176) (lf 1812111379) (lf 1812111379)) (lf 12819226767) (lf 62128917192721) (lf 62129722695761)) (node (node (lf 10330320810210796666888) (lf 12080971828) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819325083) (lf 136903762043081) (lf 17181917374)) (node (node (lf 88521357582479) (lf 15033172035) (lf 88521357582479) (lf 88521357582479)) (lf 17248559293) (lf 1843297) (lf 3522847)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 53330676293663) (lf 15772221512) (lf 53330676293663) (lf 53330676293663)) (lf 117111747322053) (lf 59930430971973)) (node (node (lf 110512261243017) (lf 3309935) (lf 110512261243017) (lf 110512261243017)) (lf 8560081976655523119240) (lf 6241787981) (lf 1941739)) (node (node (lf 46730922074117) (lf 105563585773596) (lf 46730922074117) (lf 46730922074117)) (lf 132503030833321) (lf 8855446076609906966672) (lf 2056403)) (node (node (lf 87421711769747) (lf 109963242962996) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472891) (lf 14832853147) (lf 141303956250817))) (node (node (node (lf 11074084997) (lf 3506497) (lf 11074084997) (lf 11074084997)) (node (lf 106113677910161) (lf 14362173526) (lf 106113677910161) (lf 106113677910161)) (lf 47833655336967) (lf 1062975421309026468)) (node (node (lf 918828891648401540) (lf 3219847) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315234853) (lf 14832738445) (lf 132507057823917)) (node (node (lf 117110136348821) (lf 10603642910) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136010772) (lf 1531274456545656852) (lf 140754200363224)) (node (node (lf 88521223397525) (lf 14362001462) (lf 88521223397525) (lf 88521223397525)) (lf 9298023808194401632412) (lf 105181121517887267174711324) (lf 3482023))) (node (node (node (lf 11208302727) (lf 3260747) (lf 11208302727) (lf 11208302727)) (node (lf 55528894341157) (lf 15772467302) (lf 55528894341157) (lf 55528894341157)) (lf 44535120437257) (lf 66528037642343)) (node (node (lf 82209907429036952849072136) (lf 109960827043856) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228259887) (lf 1071971074416623758) (lf 13503516619794991923246)) (node (node (lf 87421443301523) (lf 12885426211) (lf 87421443301523) (lf 87421443301523)) (lf 16711688345) (lf 118761685926086) (lf 141304224653533)) (node (node (lf 52231030448159) (lf 126456722931776) (lf 52231030448159) (lf 52231030448159)) (lf 12819226783) (lf 139103053652125) (lf 3424537))) (node (node (node (lf 9740205138888510980100) (lf 3408225) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1368103) (lf 8560226109437932765320) (lf 136904835915945)) (node (node (lf 12013707411) (lf 13087473688) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 114912858284177) (lf 13577312605488510795824)) (node (node (lf 1261025489527668744) (lf 1597608) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 9224227824150620029082) (lf 136904298930389) (lf 17249050865)) (node (node (lf 105014031999119) (lf 15435874371) (lf 105014031999119) (lf 105014031999119)) (lf 565315) (lf 1585320401457348640) (lf 3326245)))) (node (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 35736342732817) (lf 117661971955796) (lf 35736342732817) (lf 35736342732817)) (lf 117111478853765) (lf 1603340847951945796)) (node (node (lf 24740957921293) (lf 3457393) (lf 24740957921293) (lf 24740957921293)) (lf 1532077) (lf 7315497029) (lf 1941613)) (node (node (lf 83418980840616371454885892) (lf 116558702215196) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 106114751733905) (lf 14698586323) (lf 1728691)) (node (node (lf 120407060603027) (lf 125356405981236) (lf 120407060603027) (lf 120407060603027)) (lf 106115557138589) (lf 53332555817045) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 123705863938201) (lf 138552827412566) (lf 123705863938201) (lf 123705863938201)) (lf 113812943986823) (lf 128108608413863)) (node (node (lf 9961593105863934074886) (lf 3473789) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685025453) (lf 5436465223) (lf 139104127590605)) (node (node (lf 7822230218758660702340) (lf 109961766567966) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12685058213) (lf 121510599237781) (lf 2056411)) (node (node (lf 103914386186381) (lf 876598) (lf 103914386186381) (lf 103914386186381)) (lf 35738356244511) (lf 139103053766869) (lf 3178761))) (node (node (node (lf 13355835527) (lf 3391829) (lf 13355835527) (lf 13355835527)) (node (lf 99517413531813) (lf 16107044971) (lf 99517413531813) (lf 99517413531813)) (lf 12101424440460528091144) (lf 62129454227529)) (node (node (lf 114909770817677) (lf 125353990062096) (lf 114909770817677) (lf 114909770817677)) (lf 3154436111) (lf 62128917192783) (lf 16175194319)) (node (node (lf 118207768879239) (lf 14362001443) (lf 118207768879239) (lf 118207768879239)) (lf 136352328220824) (lf 118211594469526) (lf 1153060609606910140)) (node (node (lf 86440483642843358226989070) (lf 136352327729216) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 1441187619047702576) (lf 9298167940976811278492) (lf 3244315))) (node (node (node (lf 92919001325703) (lf 3514795) (lf 92919001325703) (lf 92919001325703)) (lf 127004935774343) (lf 647245) (lf 132506789388457)) (node (node (lf 12013756563) (lf 123155503644696) (lf 12013756563) (lf 12013756563)) (lf 62126769446957) (lf 123709085556937) (lf 141303419363565)) (node (node (lf 10805780631) (lf 15033761888) (lf 10805780631) (lf 10805780631)) (lf 68723839311931) (lf 136903762026649) (lf 17249018081)) (node (node (lf 855771900802187406) (lf 16107044931) (lf 855771900802187406) (lf 855771900802187406)) (lf 1728707) (lf 123709890961617) (lf 3195179)))) (node (node (node (node (lf 4630585349) (lf 3244351) (lf 4630585349) (lf 4630585349)) (node (lf 53330676293657) (lf 14227955796) (lf 53330676293657) (lf 53330676293657)) (lf 125907840311429) (lf 13134568226422339960868)) (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (lf 1925307) (lf 14027432133) (lf 68727060930637)) (node (node (lf 117108525670547) (lf 126454307012636) (lf 117108525670547) (lf 117108525670547)) (lf 12148170899) (lf 14698569875) (lf 991287)) (node (node (lf 981886983818403986) (lf 131953475846196) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472861) (lf 53332555767885) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123705863905425) (lf 131956428636256) (lf 123705863905425) (lf 123705863905425)) (lf 127008023109831) (lf 1071984270166999206)) (node (node (lf 113810124972175) (lf 83572547584016) (lf 113810124972175) (lf 113810124972175)) (lf 11611185293) (lf 7449731143) (lf 9298240007368016167116)) (node (node (lf 47830433718291) (lf 125354929586206) (lf 47830433718291) (lf 47830433718291)) (lf 1396149973036613654) (lf 990910679573217428) (lf 68726792364093)) (node (node (lf 121506572181645) (lf 16912449590) (lf 121506572181645) (lf 121506572181645)) (lf 34638307647519) (lf 139103322218709) (lf 3293453))) (node (node (node (lf 7305658333200028598407) (lf 3539285) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229469349) (lf 16912449643) (lf 125906229469349) (lf 125906229469349)) (lf 114912455614661) (lf 132506789404901)) (node (node (lf 7674638256168252850316) (lf 85772107743256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040468655) (lf 62128917192781) (lf 131407143362735)) (node (node (lf 963857191877664914) (lf 1925155) (lf 963857191877664914) (lf 963857191877664914)) (lf 12819341499) (lf 119311441764505) (lf 17249034479)) (node (node (lf 86441664369572614550765582) (lf 14227767363) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1441187618913386528) (lf 53332690001999) (lf 3490077))) (node (node (node (lf 92918464454789) (lf 3457381) (lf 92918464454789) (lf 92918464454789)) (lf 11342766245) (lf 1679555) (lf 136905372803273)) (node (node (lf 15944596496403) (lf 15771828248) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783081) (lf 123709085556881) (lf 141303419347153)) (node (node (lf 14563877013) (lf 1925288) (lf 14563877013) (lf 14563877013)) (lf 68723839311925) (lf 136903761928345) (lf 17248821441)) (node (node (lf 18144022470681) (lf 16912449603) (lf 18144022470681) (lf 18144022470681)) (lf 55530505183301) (lf 1013430876934635680) (lf 3326251))))) (node (node (node (node (node (lf 1106053) (lf 3424565) (lf 1106053) (lf 1106053)) (node (lf 35736342749209) (lf 125357748158536) (lf 35736342749209) (lf 35736342749209)) (lf 55531042021381) (lf 15504023779)) (node (node (lf 92919001391241) (lf 3342701) (lf 92919001391241) (lf 92919001391241)) (lf 97318121808009) (lf 1794243) (lf 8855486620552901755048)) (node (node (lf 29139004497941) (lf 11275567132) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849681) (lf 132506252353681) (lf 9445818464106941382832)) (node (node (lf 50029859676187) (lf 105565196386356) (lf 50029859676187) (lf 50029859676187)) (lf 68723570810909) (lf 6376087579) (lf 141304224686273))) (node (node (node (lf 4630814725) (lf 3408193) (lf 4630814725) (lf 4630814725)) (node (lf 123705863954589) (lf 123159664394326) (lf 123705863954589) (lf 123705863954589)) (lf 8412670172895966150788) (lf 1062977070778040516)) (node (node (lf 112710479093893) (lf 3506553) (lf 112710479093893) (lf 112710479093893)) (lf 3288702989) (lf 15906480325) (lf 110016824868412175078228012)) (node (node (lf 117110136316053) (lf 10603487262) (lf 117110136316053) (lf 117110136316053)) (lf 169328817643556) (lf 186923151433748) (lf 25233924200)) (node (node (lf 51131384569877) (lf 1597494) (lf 51131384569877) (lf 51131384569877)) (lf 7084401006900703232156) (lf 68725987057693) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3162443) (lf 2617434119) (lf 2617434119)) (node (lf 303139) (lf 131956697071716) (lf 303139) (lf 303139)) (lf 8486430125394151096454) (lf 62129454243941)) (node (node (lf 1187857) (lf 9664118800) (lf 1187857) (lf 1187857)) (lf 8707709976289488437388) (lf 16040714439) (lf 62129856897103)) (node (node (lf 47830433718279) (lf 1376291) (lf 47830433718279) (lf 47830433718279)) (lf 16711590041) (lf 1540282755446259734) (lf 1711436585126035516)) (node (node (lf 8117414155484147122316) (lf 117660629778496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12953575599) (lf 139103053717709) (lf 3277079))) (node (node (node (lf 40133852209157) (lf 3277151) (lf 40133852209157) (lf 40133852209157)) (lf 810742502202318980) (lf 128107668906121) (lf 132506789404873)) (node (node (lf 1812127763) (lf 10200989720) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 101553901283135817486237712) (lf 13577312605488510992464)) (node (node (lf 1261025489527685140) (lf 1376310) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16845889723) (lf 119311441666201) (lf 17181819070)) (node (node (lf 105014166282391) (lf 15033983072) (lf 105014166282391) (lf 105014166282391)) (lf 17248559281) (lf 53332690051153) (lf 3178789)))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 18143888220177) (lf 131954818023496) (lf 18143888220177) (lf 18143888220177)) (lf 125907840344261) (lf 59930430971941)) (node (node (lf 6198790635083801870468) (lf 3342703) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 483373) (lf 7315529805) (lf 1958123)) (node (node (lf 46732801155093) (lf 10469531676) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766673) (lf 8855446076609906933904) (lf 2056371)) (node (node (lf 102815008792731) (lf 116560312827956) (lf 102815008792731) (lf 102815008792731)) (lf 103916399665309) (lf 14698569883) (lf 141303956119745))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 123705863954577) (lf 15772336214) (lf 123705863954577) (lf 123705863954577)) (lf 98531217821735768159698950) (lf 1062977070777794724)) (node (node (lf 918828892453707908) (lf 3391869) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315365933) (lf 15906480269) (lf 139104396091597)) (node (node (lf 117110136283269) (lf 105563719991326) (lf 117110136283269) (lf 117110136283269)) (lf 1387141674136010772) (lf 119311307530437) (lf 2072827)) (node (node (lf 103914654638235) (lf 15033172022) (lf 103914654638235) (lf 103914654638235)) (lf 9298023808193998979228) (lf 123709890978005) (lf 3514795))) (node (node (node (lf 13355786375) (lf 3293515) (lf 13355786375) (lf 13355786375)) (node (lf 55528894275589) (lf 131956831289446) (lf 55528894275589) (lf 55528894275589)) (lf 57729259970569) (lf 62129454243913)) (node (node (lf 114908697059469) (lf 116557896908816) (lf 114908697059469) (lf 114908697059469)) (lf 3288719375) (lf 1712209) (lf 16175194343)) (node (node (lf 118207768879251) (lf 1597475) (lf 118207768879251) (lf 118207768879251)) (lf 16711491737) (lf 118761685926038) (lf 141304224653501)) (node (node (lf 34636696870935) (lf 12885778496) (lf 34636696870935) (lf 34636696870935)) (lf 864796144299262110) (lf 9298167940976811344076) (lf 3473689))) (node (node (node (lf 84122371432583) (lf 3440993) (lf 84122371432583) (lf 84122371432583)) (lf 10847144907794593103878) (lf 8560262138234951729288) (lf 128108608430249)) (node (node (lf 14161191059) (lf 109961363914776) (lf 14161191059) (lf 14161191059)) (lf 35737416622097) (lf 132506252353743) (lf 13577312605488242360368)) (node (node (lf 88520954929301) (lf 13423149128) (lf 88520954929301) (lf 88520954929301)) (lf 1548349) (lf 123709622493337) (lf 17249050849)) (node (node (lf 7010483411371519295630) (lf 15436636262) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 581699) (lf 12986944728738600452128) (lf 3211559)))) (node (node (node (node (lf 872488965) (lf 3244349) (lf 872488965) (lf 872488965)) (node (lf 53330676293661) (lf 123159530176596) (lf 53330676293661) (lf 53330676293661)) (lf 125907571875973) (lf 1603340847951945764)) (node (node (lf 42333143965709) (lf 3482023) (lf 42333143965709) (lf 42333143965709)) (lf 1925293) (lf 5167947789) (lf 68727060930661)) (node (node (lf 86321931657363) (lf 117658213859356) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 14295916691) (lf 137454121795762)) (node (node (lf 120409073885339) (lf 126455917625396) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472885) (lf 68725987057755) (lf 3187075))) (node (node (node (lf 11074183301) (lf 3293509) (lf 11074183301) (lf 11074183301)) (node (lf 106113677893777) (lf 125359358771296) (lf 106113677893777) (lf 106113677893777)) (lf 127008023060679) (lf 127008828350631)) (node (node (lf 87420906365063) (lf 3506557) (lf 87420906365063) (lf 87420906365063)) (lf 11879686285) (lf 6376005711) (lf 139104127590573)) (node (node (lf 1237015) (lf 116558836432926) (lf 1237015) (lf 1237015)) (lf 12148056213) (lf 119311307415701) (lf 2056379)) (node (node (lf 121506572230797) (lf 1925174) (lf 121506572230797) (lf 121506572230797)) (lf 35738356211759) (lf 121510733455517) (lf 3211529))) (node (node (node (lf 11208417415) (lf 3424597) (lf 11208417415) (lf 11208417415)) (node (lf 95119098552453) (lf 16108052592) (lf 95119098552453) (lf 95119098552453)) (lf 12101532526851584983048) (lf 66527500738633)) (node (node (lf 6493974569610265067656) (lf 131951059927056) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449468967) (lf 53331750412305) (lf 16175194287)) (node (node (lf 118208171532435) (lf 15033172003) (lf 118208171532435) (lf 118208171532435)) (lf 1531963) (lf 123709622509781) (lf 1153060609606779068)) (node (node (lf 86441664234464075638292494) (lf 138551351017536) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 1441187619047702560) (lf 9298167940976408625308) (lf 3277083))) (node (node (node (lf 110511187370119) (lf 3539297) (lf 110511187370119) (lf 110511187370119)) (lf 127005338427527) (lf 745551) (lf 136904835899593)) (node (node (lf 14161240211) (lf 125354526933016) (lf 14161240211) (lf 14161240211)) (lf 62126769446929) (lf 132505178579145) (lf 132507192107217)) (node (node (lf 10805780629) (lf 15302197348) (lf 10805780629) (lf 10805780629)) (lf 68723570860085) (lf 136904298930377) (lf 17249018049)) (node (node (lf 855771900802154638) (lf 16107724912) (lf 855771900802154638) (lf 855771900802154638)) (lf 1859779) (lf 141302345474257) (lf 3244331)))) (node (node (node (node (lf 2483134469) (lf 3277119) (lf 2483134469) (lf 2483134469)) (node (lf 53330676293649) (lf 15772319828) (lf 53330676293649) (lf 53330676293649)) (lf 125908377182341) (lf 130307497681093)) (node (node (lf 95117487743109) (lf 3408249) (lf 95117487743109) (lf 95117487743109)) (lf 128655344124076) (lf 14832771277) (lf 68727060930605)) (node (node (lf 117110136283283) (lf 15771861020) (lf 117110136283283) (lf 117110136283283)) (lf 12550824083) (lf 8043744303020015894674) (lf 843863)) (node (node (lf 981886983952621714) (lf 136351522422836) (lf 981886983952621714) (lf 981886983952621714)) (lf 103915996946589) (lf 68725987057749) (lf 3260675))) (node (node (node (lf 1543577607) (lf 3408201) (lf 1543577607) (lf 1543577607)) (node (lf 123708011454617) (lf 136354475212896) (lf 123708011454617) (lf 123708011454617)) (lf 118211393151111) (lf 1044962122311188646)) (node (node (lf 96217938911367) (lf 85771570872336) (lf 96217938911367) (lf 96217938911367)) (lf 15906218149) (lf 7449862223) (lf 8855504637150434525356)) (node (node (lf 17044108140551) (lf 126454441230366) (lf 17044108140551) (lf 17044108140551)) (lf 12953493673) (lf 972894631594852500) (lf 208915598770268)) (node (node (lf 6936696433977169445004) (lf 12885450816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11732412989545260630046) (lf 123709890928797) (lf 3326221))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 125905424130181) (lf 16913358972) (lf 125905424130181) (lf 125905424130181)) (lf 119310502125765) (lf 136904835916005)) (node (node (lf 7674638256168252850312) (lf 86871619387416) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226791) (lf 62128917192777) (lf 16040714415)) (node (node (lf 963853893275631750) (lf 16107044899) (lf 963853893275631750) (lf 963853893275631750)) (lf 12685107355) (lf 123709622509769) (lf 17248936127)) (node (node (lf 88521357615255) (lf 14228676692) (lf 88521357615255) (lf 88521357615255)) (lf 12953575613) (lf 53332690001951) (lf 3522845))) (node (node (node (lf 110510650499205) (lf 3506533) (lf 110510650499205) (lf 110510650499205)) (lf 11879653543) (lf 1794253) (lf 136905372803241)) (node (node (lf 29138736029715) (lf 131951596797976) (lf 29138736029715) (lf 29138736029715)) (lf 97318524493969) (lf 132505178579089) (lf 9445818464107210014928)) (node (node (lf 14563942553) (lf 16107503728) (lf 14563942553) (lf 14563942553)) (lf 35738221912093) (lf 8265118743802991411352) (lf 141304224751857)) (node (node (lf 18144022470673) (lf 16913031292) (lf 18144022470673) (lf 18144022470673)) (lf 55531042054213) (lf 1153045214430691488) (lf 3178801))))) (node (node (node (node (node (lf 1204357) (lf 3473717) (lf 1204357) (lf 1204357)) (node (lf 53328528793625) (lf 126457259802696) (lf 53328528793625) (lf 53328528793625)) (lf 97926681079912863791333380) (lf 1053968771944571074)) (node (node (lf 110511187435657) (lf 3260783) (lf 110511187435657) (lf 110511187435657)) (lf 11342749833) (lf 1053962173398220994) (lf 893035)) (node (node (lf 46731190542357) (lf 98966515908636) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766697) (lf 8855446076609906966728) (lf 9445818463007429755056)) (node (node (lf 10404369013426366930962) (lf 12080144436) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 95509714816837451367415836) (lf 14832853203) (lf 141304224555201))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (node (lf 88521357598865) (lf 125358687682646) (lf 88521357598865) (lf 88521357598865)) (lf 1630279) (lf 1062977070778040484)) (node (node (lf 112711552835717) (lf 3539321) (lf 112711552835717) (lf 112711552835717)) (lf 7315267629) (lf 13758931085) (lf 139104396091621)) (node (node (lf 99516339626117) (lf 11275583518) (lf 99516339626117) (lf 99516339626117)) (lf 169328817643540) (lf 186922681532436) (lf 17249018089)) (node (node (lf 85837127663781805736280084) (lf 13422362678) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298023808194401697964) (lf 68725718556749) (lf 3416479))) (node (node (node (lf 9597689991) (lf 3195211) (lf 9597689991) (lf 9597689991)) (node (lf 319523) (lf 136354743648356) (lf 319523) (lf 319523)) (lf 8486466157489704943750) (lf 66527500755045)) (node (node (lf 26939175837705) (lf 105562780467216) (lf 26939175837705) (lf 26939175837705)) (lf 1433647) (lf 13893165199) (lf 62129856897071)) (node (node (lf 47832447000599) (lf 12080021539) (lf 47832447000599) (lf 47832447000599)) (lf 12953395353) (lf 119311441649815) (lf 141304224768221)) (node (node (lf 8117414157133615890572) (lf 123158187999296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12953575583) (lf 121510330736797) (lf 3375385))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (lf 1026915284316102788) (lf 8560262142083443769540) (lf 132506789404841)) (node (node (lf 10134659219) (lf 105563317338136) (lf 10134659219) (lf 10134659219)) (lf 16040452239) (lf 123709085573321) (lf 13577312605488510992432)) (node (node (lf 1261021641035644936) (lf 12886278208) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12550824091) (lf 136903762043033) (lf 16779165886)) (node (node (lf 87421577519247) (lf 15301640259) (lf 87421577519247) (lf 87421577519247)) (lf 9445602264933595480224) (lf 1585320401457348688) (lf 3227941)))) (node (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 35736342732825) (lf 136352864600136) (lf 35736342732825) (lf 35736342732825)) (lf 112713432342661) (lf 57731139018789)) (node (node (lf 7379454317793297612932) (lf 3408241) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 10994736881380318609442) (lf 5436448781) (lf 1925347)) (node (node (lf 46732801187861) (lf 13087506460) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607917) (lf 8855446076609772716176) (lf 1859795)) (node (node (lf 120407194837147) (lf 117659824472116) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021045) (lf 1126020867820241050) (lf 141303419248833))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454623) (lf 131955757547606) (lf 123708011454623) (lf 123708011454623)) (lf 118211393167559) (lf 1892455)) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (lf 7315234829) (lf 8707854109071898083468) (lf 139104396091565)) (node (node (lf 6641530511650192507012) (lf 10603749406) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170917) (lf 121510330785989) (lf 16980599003)) (node (node (lf 86322065875085) (lf 15301640246) (lf 86322065875085) (lf 86322065875085)) (lf 1564735) (lf 139103322218715) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3342667) (lf 10134610055) (lf 10134610055)) (node (lf 10773132750418740527108) (lf 136354877866086) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 57729796874249) (lf 66527500755017)) (node (node (lf 114910844559503) (lf 117657408552976) (lf 114910844559503) (lf 114910844559503)) (lf 7449485359) (lf 53331750412361) (lf 132507192058063)) (node (node (lf 87421443301511) (lf 13422362659) (lf 87421443301511) (lf 87421443301511)) (lf 105565197238424) (lf 972895731106496662) (lf 139104127525053)) (node (node (lf 52231030431771) (lf 15772155968) (lf 52231030431771) (lf 52231030431771)) (lf 1581121) (lf 8265136760400524181660) (lf 3490073))) (node (node (node (lf 92918464454791) (lf 3473761) (lf 92918464454791) (lf 92918464454791)) (lf 96218610196615) (lf 8560262142083443769480) (lf 136905372803301)) (node (node (lf 10403111059) (lf 116558433779736) (lf 10403111059) (lf 10403111059)) (lf 62126769446959) (lf 123709085573265) (lf 13577312604388730732592)) (node (node (lf 84122774184073) (lf 14228455508) (lf 84122774184073) (lf 84122774184073)) (lf 35738222026805) (lf 136903762026697) (lf 17249050817)) (node (node (lf 720663361889681550) (lf 1925187) (lf 720663361889681550) (lf 720663361889681550)) (lf 1614019) (lf 1585320401457250336) (lf 3309863)))) (node (node (node (node (lf 1409359877) (lf 3277117) (lf 1409359877) (lf 1409359877)) (node (lf 35736342700049) (lf 125358553464916) (lf 35736342700049) (lf 35736342700049)) (lf 125908377247941) (lf 1603338648727093284)) (node (node (lf 9887797121270329483268) (lf 3506545) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1532079) (lf 7315628109) (lf 62129722662989)) (node (node (lf 117108257235091) (lf 123155772080156) (lf 117108257235091) (lf 117108257235091)) (lf 132503030800529) (lf 14698602707) (lf 991335)) (node (node (lf 102815008776339) (lf 12080472116) (lf 102815008776339) (lf 102815008776339)) (lf 106115557073053) (lf 53332555816989) (lf 3195139))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (node (lf 123705863938193) (lf 126458870415456) (lf 123705863938193) (lf 123705863938193)) (lf 118210990497927) (lf 131407143297191)) (node (node (lf 113809185431687) (lf 3539325) (lf 113809185431687) (lf 113809185431687)) (lf 15906250925) (lf 5436465167) (lf 130307497500845)) (node (node (lf 17044108140563) (lf 117658348077086) (lf 17044108140563) (lf 17044108140563)) (lf 846776247694688404) (lf 121510330671253) (lf 16846119099)) (node (node (lf 88521223348365) (lf 16107044918) (lf 88521223348365) (lf 88521223348365)) (lf 35738356211743) (lf 139103053766813) (lf 3293449))) (node (node (node (lf 13355901063) (lf 3473749) (lf 13355901063) (lf 13355901063)) (node (lf 125905692598437) (lf 16643981419) (lf 125905692598437) (lf 125905692598437)) (lf 12101532530700077023240) (lf 66528037642313)) (node (node (lf 7674566190327676371080) (lf 136349106503696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702695) (lf 53331750395977) (lf 16040911055)) (node (node (lf 118208171532423) (lf 15301640227) (lf 118208171532423) (lf 118208171532423)) (lf 4094124059) (lf 119311441764553) (lf 1139548160517701820)) (node (node (lf 86441664369572614550798358) (lf 13422362691) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11806208975238779502624) (lf 53332690034775) (lf 3293467))) (node (node (node (lf 110512261111943) (lf 3391845) (lf 110512261111943) (lf 110512261111943)) (lf 95668787273862) (lf 12175328519692063703106) (lf 136904835899561)) (node (node (lf 7748434236364146507923) (lf 126454038577176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11215908654132681342992) (lf 114912724066449) (lf 141303419363537)) (node (node (lf 119307817394325) (lf 15436415078) (lf 119307817394325) (lf 119307817394325)) (lf 35738221977645) (lf 123709622395033) (lf 17248952545)) (node (node (lf 855771350710796430) (lf 16643981379) (lf 855771350710796430) (lf 855771350710796430)) (lf 1613893) (lf 123709890896033) (lf 3260715)))) (node (node (node (node (lf 4630618117) (lf 3326271) (lf 4630618117) (lf 4630618117)) (node (lf 88521357631641) (lf 131955623329876) (lf 88521357631641) (lf 88521357631641)) (lf 8412670172896167502018) (lf 130307766132933)) (node (node (lf 95118293082253) (lf 3424633) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 15906513101) (lf 68726792429645)) (node (node (lf 86321931657349) (lf 131951865233436) (lf 86321931657349) (lf 86321931657349)) (lf 102266662445202) (lf 1744981) (lf 843831)) (node (node (lf 1286173) (lf 138550545711156) (lf 1286173) (lf 1286173)) (lf 139100905971885) (lf 53332555767837) (lf 3293443))) (node (node (node (lf 2617319431) (lf 3424585) (lf 2617319431) (lf 2617319431)) (node (lf 123708011454609) (lf 138553498501216) (lf 123708011454609) (lf 123708011454609)) (lf 127007486173319) (lf 1071984270166769830)) (node (node (lf 113810124955783) (lf 86871082516496) (lf 113810124955783) (lf 113810124955783)) (lf 12684992653) (lf 14027448519) (lf 9298240007368015970476)) (node (node (lf 30238650343447) (lf 131951999451166) (lf 30238650343447) (lf 30238650343447)) (lf 16711688373) (lf 990909030104334484) (lf 208915598770236)) (node (node (lf 8117288054694580748428) (lf 13087801408) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115691405471) (lf 139103322218701) (lf 3326223))) (node (node (node (lf 13745036271623) (lf 3277149) (lf 13745036271623) (lf 13745036271623)) (node (lf 99517413499013) (lf 136355548954736) (lf 99517413499013) (lf 99517413499013)) (lf 110514274869385) (lf 128108608659657)) (node (node (lf 7674638256168252833928) (lf 10200834072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745419407) (lf 53331750363153) (lf 8855513644349823500462)) (node (node (lf 963857191877664902) (lf 16643981347) (lf 963857191877664902) (lf 963857191877664902)) (lf 16845873339) (lf 136904298930391) (lf 17181917422)) (node (node (lf 88521357615247) (lf 14362001475) (lf 88521357615247) (lf 88521357615247)) (lf 17248559295) (lf 53332689936415) (lf 3359007))) (node (node (node (lf 92919001325701) (lf 3539301) (lf 92919001325701) (lf 92919001325701)) (lf 11342766217) (lf 1925325) (lf 132506789159081)) (node (node (lf 46730922074131) (lf 136349643374616) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849705) (lf 132506252353737) (lf 9445818464107210014896)) (node (node (lf 7969714099905612644488) (lf 16644374648) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311917) (lf 9150593986187708924056) (lf 141304224751841)) (node (node (lf 35736342749213) (lf 116561655005256) (lf 35736342749213) (lf 35736342749213)) (lf 46734143692805) (lf 1153045214430625952) (lf 3211569))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x29960ff83b707a9 0x299e4d8864b136d 0x17ac26d85d708ed 0x17244904a698be2) (w 0x29ae1b683790eae 0x29b63e588a110d9 0x29be15c82bb0379 0x29c63d488b10e79)) (q (w 0xff4329861b10f2 0xf1414e4a738d2a 0x1dec3014a758782 0x29e6457887694ef) (w 0x21742a24a7b911e 0x29f60b487c70f62 0xc9a53fc5dd0a89 0x22e442e4a81821a))) (q (q (w 0x2a1645c880c9507 0x22bc4564a878f8e 0x1cf4545c86b1513 0x1f941284a8d8bd6) (w 0x2a3e00187930f2a 0x592548c2e70181 0x1c2c3af4a93828e 0x1a9c01b8422952b)) (q (w 0x1cbc3a885390a76 0x3a40cc4a978a26 0xd740ce4a998356 0x4254dc1bf038e) (w 0x14e429d80370236 0x2a7e3968750953b 0xcda550c1510a99 0x53c0084aa3850e)))) (q (q (q (w 0x10bc2a84aa58296 0x2aa6209853c954f 0x2a244474aab825a 0xc9a556c6e50e7a) (w 0x2ac61bc8aaf820a 0x9e253fc14114fd 0xd344b34ab385ba 0x1da454f4ab593a6)) (q (w 0x2ae64ce899f156f 0x266c4cf86a71325 0xefc1e1829c9577 0x262c2b7898c877f) (w 0x15e45014abd933a 0x15dc5074abf8af6 0x23ca55fcabf147a 0x2afc47f88ed0aea))) (q (q (w 0x1cb43b78754957f 0x2b0e092853a9583 0x2b0e56183451441 0x28f44a0822f13a5) (w 0x201445087d8845f 0x2b1645788248fb3 0x2752563c34b1569 0x211a564c7750ed2)) (q (w 0xd1c4bf48479156 0x1d5255acab5158e 0xe545604acb8e5a 0x2b3e45c8868959b) (w 0x2b461a0834512fd 0x19a4569c7690e55 0x28dc5018a3f147a 0x2b5e450880495ab))))) (q (q (q (q (w 0x17b256cc8ab0fe5 0x14442a64adb90d6 0x2b7e4c7898d15bb 0x20ac3d688710bdd) (w 0x2b8e21b805a95c3 0x2b24531876f13a5 0x2b9e457885295cb 0x19e43124ae990d6)) (q (w 0x26841a3896495d7 0x2b3c42e4aed91ca 0x1e9c43585f0959f 0x1f641954aef90a6) (w 0x10d431e432b8352 0x2bce439887095e3 0x2b144014af59056 0x1e9c401832895ef))) (q (q (w 0x2bee21a854e95f3 0x2384473834911fd 0x228442a4afd956a 0x2c06457886a95ff) (w 0x2672581c40b0a71 0x2b465688963069a 0x1542582c72d0ea5 0x9cc02d4b07886e)) (q (w 0x2c2e3b68aca9613 0xa72586ca851045 0x102c2a04b0f860e 0x2c4e10f81ee9623) (w 0x284258ac3af07b1 0x1a9c3ac4b178ed2 0x1f6e3d687da9633 0x11dc3fc88671099)))) (q (q (q (w 0x4740084b1b851e 0x2c7e21b8010963b 0x1fee14787a50ff5 0x1d52590c5110a75) (w 0x87c0bf4b238742 0x2c9e2e4853a964b 0x2ca62da85c7090d 0x2cae4c1834112c9)) (q (w 0x2cb6236849b08dd 0x42597c8af1005 0xd344dc49f993f2 0x172c35687589663) (w 0x2cd643988089667 0x149c1948b3790b2 0x15942bd8a309673 0x21ec44a88569677))) (q (q (w 0x171c08d8540967b 0x214c2934b3f8816 0x2bdc1ed4b418f4e 0x2d16577852a9687) (w 0x2c7a5a3c87310b1 0x228444f4b1f87e2 0x22725a4c827113f 0x1cbc2c74b4b95ce)) (q (w 0x2d3e2df85f8969b 0x1e843fcc7f9051d 0x16ec58547a1853e 0x25cc1a68a3c96a3) (w 0x146c0c9858e96a7 0x54c0a680108327 0x534498801096ab 0x24da498c15102a6)))))) (q (q (q (q (q (w 0x24c649889e1154a 0x2802552c5a50351 0x1d9a5abc43b0862 0x1d9a5acc31f06c2) (w 0xd0c13b8b5b85ba 0x162438a80f116b2 0x14ec29e84a3090e 0x1d0458b4a0b9416)) (q (w 0xc9c40287a91162 0x1dd44e04b5986f2 0x14e44c5859116b2 0x4a401b812d1222) (w 0x282c07c80e70022 0x282e39585110a9a 0xc9c56bcad71161 0xe145aec74116b3))) (q (q (w 0x2a725afc1050b4a 0x22844584a9d9652 0x2b5e56b87409653 0x4b458e4b61865a) (w 0x110c50589fe963b 0x18dc319805907e2 0x162438a4a0b8c6a 0x102c094854096c7)) (q (w 0x145424380110b8e 0x2c425b2ca9d0a26 0x2bdc1934b678b8e 0x2dae3138a2696d3) (w 0x1d025b6c34d12e1 0x16242e94b6f8b22 0x14f429d8a9d0832 0x2dce3138a1696e3)))) (q (q (q (w 0xedc5328b0d0675 0x2a843858766961b 0x5c45b88b5496eb 0x1dd44e14b778a22) (w 0x1a5431388f496f3 0x2dc40084b7b8d26 0x3e42a6876702aa 0x299419383af11ba)) (q (w 0x1ea4412880507aa 0x1d1445688b10f4e 0x240447e85a516f6 0x8541bc87690ee2) (w 0x9ec46d88e511c6 0x23ec4708a9d0686 0x1c8c57e85110bc6 0x2b1656288ac96f7))) (q (q (w 0xd344b74b7d87aa 0x2e065b483da96ff 0x1c525c1c4110c51 0x1c844724b858e6e) (w 0x2e260fb88dc970f 0x153401b80e70021 0x14442c485390a76 0x23c421d8b7a9717)) (q (w 0x18dc02c83f1170e 0x2dee319872b0c6a 0x23725c6c775069d 0x144454e4b8f8416) (w 0x2e4602c83f10886 0x20fa5c9cb8711e1 0x2e5e4368b959142 0x1d7a5ccc5ef08ae))))) (q (q (q (q (w 0xaf435f4b9b8e5a 0x7125cec6250c52 0xe7c14e4b9f8322 0x22b43a04ba1871e) (w 0x2a2c3a04ba38f4e 0x2e725d3c5f1174b 0x22b439f4ba9883a 0x226c4244bab8f4e)) (q (w 0x1e9c43b8612975b 0x2ebe228883d10ef 0x2dee5bd85591725 0x21ac45d821d0be1) (w 0x1afc15b87a701b2 0xe4291862710a6 0xfdc2108033005a 0x24042ce88fb173a))) (q (q (w 0x22bc41e4bb191de 0x2ece291845110a6 0x2ec447a83fd0ca6 0x1dc447388fd09ba) (w 0xfc4480859d0eea 0x1da421388ef0892 0x110c23c84c7097e 0x18cc02c83f10a86)) (q (w 0x2ec62248b7b0c6a 0x2ed60c785b70b1d 0x189a5dbc6b30c49 0x1cc438a4bb98d66) (w 0xe8c14e4bbb863a 0x1e943d14bbd8722 0xc7c39987148f47 0x108400386bf0526)))) (q (q (q (w 0xd0c2438b9d0a2e 0x2efe13d86288f4b 0x2f061f887a5094a 0x2f0e5e0827b0c4d) (w 0x23f25e2c8fb0ee2 0x23d43298bc78ee2 0x148a5e2c449178a 0x23d25e4c7a710a6)) (q (w 0x2ecc1fb83fd177e 0x23bc480859d084e 0x13745e34bb3978a 0x10ec31a86331766) (w 0x1da44708b7b11e2 0x10d45c94bb19762 0x23d25c9cbb111da 0x1cbc38a4bb18c52))) (q (q (w 0x167c08785249767 0xfdc1fe8bb0977f 0x2c044014bb18a46 0x17c2580c3270be2) (w 0x2f1e39e8bc59516 0x22c43d488550a45 0x21545d84bcb8e82 0x23b43a088b10f52)) (q (w 0x1c844784bb1886a 0x2394471837b1762 0x1c8c1a1827b15fa 0x2dec477859d0c6a) (w 0xf525bdc8e10c66 0x2f362f58bb195ea 0x2e4c5cd8b7b1201 0x1c844c74b7b8c6e))))))) (q (q (q (q (q (q (w 0x27025e7c9831727 0x17aa5e8c9c907fa 0xd244b24bd395d2 0xd244b84bd59342) (w 0x86406e88c697af 0x2f6e39089a097b3 0x1a544db4bdd938a 0x2df43a04bdf935e)) (q (w 0x86c5f0c37b16fb 0x2f8e2ce89d11336 0xc9c5f2caf707a9 0x43410d837b17cf) (w 0x14925f4c9931392 0x22c43d48855021a 0x2fb626e85f097d7 0x261421a821b1316))) (q (q (w 0x1e9c4358beb131e 0x189c5f44beb915a 0x2fac39e86930d2a 0x1ac42434beb8b3a) (w 0xfc438286ff097e 0x2fc6390898297df 0x1ea442a8525021a 0x1a545f44bf39162)) (q (w 0x11743148bf30e7a 0x2f8c5f585430afa 0xd2413d827d17de 0x1cac13b829d0686) (w 0x1ccc39a83af05ba 0x178c3af87650d22 0x18d431b863300b2 0x2f8e2ce851f16f6)))) (q (q (q (w 0x1bf25f4cba50bd5 0xf325f5c705056e 0x1cd416e82770692 0x1645f9c75f0eca) (w 0xf341b2875e97eb 0x1caa5fbc2770692 0x1a545b94bf98ab2 0x1e9c456873f0d26)) (q (w 0xdec10d83d5104a 0x9ec5fc898d1386 0xb7413b83430692 0x2dce02c8765075e) (w 0x2dae349869516d5 0x20943d388ad0e7e 0x86c4c7837b07aa 0x9dc4e2834304f6))) (q (q (w 0x1d941d782dd078e 0x2dce02c8b7317ea 0x1a4c313872117bd 0x20943d388ad0e7e) (w 0x2fc45fac37b07aa 0x2f625fecbdb17f7 0x9fc5fe81f90436 0x9dc1a1827b04fa)) (q (w 0x1d941d782dd078e 0xfc422184c7097e 0x2dcc2a186e100b2 0x2ff639089a897b3) (w 0x2dcc3958bd90ade 0x2fcc31986370c6a 0x2fda5b9c63700b2 0x2fd25ecc05905ba))))) (q (q (q (q (w 0x2fbc4e8899b0436 0xa741a1827b04fa 0x16413b86910e66 0x2fd65f7829c97e7) (w 0xf1c1e48bf30ebd 0x2f661d782dd17b2 0x2fce16b827d04ed 0x18dc3198bd90ec9)) (q (w 0x2dec5f18b730c6a 0x1cd413e8bf497b3 0x287c3af82770e66 0x1d945fc82dd143a) (w 0x1cd414e4bf580b2 0x2fac3af82d717ef 0x15bc22184bf0e0a 0x2fd45098a2d145e))) (q (q (w 0x2f8c5b98bd90e56 0x18dc319805907e2 0x2b1439f4b7396f6 0x2f8e1bd83db17b3) (w 0x2fd646482211219 0x1f42421c8731085 0x30060b58bff8f5e 0x241a601c3fd0a45)) (q (w 0x2bfc4584c05820e 0x302639e852b180f 0x189c314869307ee 0xdec56b8a809817) (w 0x22d45a38524981b 0xdec608c741181f 0x30560868c138b3a 0x305e3cd87990005)))) (q (q (q (w 0x17c260cc7c902d5 0x127c3604c1b8432 0x2f1a60ec6ff0e0a 0x1cf25e3c4dd0d2a) (w 0x13343824c1f8d26 0x308e0c681f09843 0x264a612c5171709 0x2d72613c98b07fa)) (q (w 0x30344b14c2986f6 0x26bc1fe89a69857 0x30be17583d8985b 0x14aa618c25b12c9) (w 0x1ebc4094c3381f2 0x17c45cb84529027 0x30de138829c986b 0x70a61cc78b12cd))) (q (q (w 0x4341944c3b831a 0x1ebe3d7880a987b 0x258a61fc34912e9 0x2e5c2f84c418692) (w 0x13740338c349887 0x86c4b6897d1182 0xb7c16b80d912ce 0x1cd43ba8771053a)) (q (w 0x11fc24d84a70e2a 0x108404785190636 0xe412d82610022 0xfc4312862707ee) (w 0x25f261ac059084e 0x31162f8896d09ba 0x137460d4c478436 0x311c4e089d1118e)))))) (q (q (q (q (q (w 0x127c16f82d701b2 0x1cd435f829d095a 0x21ac34587750ee2 0x1c5439e88ad0f4e) (w 0x4404785190636 0x1641f8826104c6 0x1afa047c6930e72 0x129413b82910ee2)) (q (w 0x1a2c1a1808f0c52 0x23e39c8059186a 0x259a60dc3f70c51 0x30ae2ce87751856) (w 0x2f0628f8bc10c4d 0x146439a831d0e29 0x97412b8011053a 0x1641f88bc1186b))) (q (q (w 0x1ce46068771139e 0x214c2924bc18b3a 0x31264358c478f4e 0x31362ce8c4b8be2) (w 0xa74008836d173d 0x97425484ad0e8a 0x18a45ce8693057a 0x148a5cfc7390c4a)) (q (w 0x41c4838b9f07ee 0x214c4568c4d01f2 0x13742f8886b0f4e 0x261410d87711336) (w 0xfc45e0898b1332 0xd24615859d00b2 0x18cc0478c2b04e2 0x10d428f8b7b0c6a)))) (q (q (q (w 0x23e5b9859d0876 0x194c5cfc4dd08a1 0x215c3d588411382 0x27245e889d10a56) (w 0x30345e0c7710eea 0x10d45bd8427021a 0x30ae0478b730b3a 0x312a3fac7f5051d)) (q (w 0x86c2ce8c4b89ba 0xab41278616989b 0x1e543f2873d0e82 0x26dc09c80030f26) (w 0x5940328061089e 0x1f24458887b02d6 0x215c3d387a90f56 0x14ac5a2885310aa))) (q (q (w 0x29144f9895d07fa 0x113e10d859d189a 0x1cf2429ca7110a9 0x303e2ce8a71981e) (w 0x113c5068a050d2a 0x109c5e08771086a 0x11da227c59d086a 0x113c5bd4bc19092)) (q (w 0x113e615808f16e6 0x114439e8a891079 0x194c26e869507fa 0x167448c891f1222) (w 0xe741c6829c989b 0x31465628744989f 0x30e4626839312cd 0x311261cc107084e))))) (q (q (q (q (w 0x22b410d87a710d6 0xdb43b887411872 0x22544494c398b3a 0x1bbc622c86f1127) (w 0x1c345ad4c4d8be2 0x29cc124833704ee 0x167410d89c913a2 0x17c45cb845094e7)) (q (w 0x13741fe8b5b8ca6 0x29cc4be897518a7 0x16743ba877112da 0x16421383431872) (w 0x29ce07c84350c6e 0x266c10d84dd16b5 0x309c3ba8771130a 0x113c539898b1326))) (q (q (w 0x2dcc2ce808f1856 0x23e21a8b7b084e 0x267c1fe810d1689 0x194c228444f9492) (w 0x1da45244a7387fa 0x1da43b88a6096b7 0x30ac6298b169857 0x30e6564821b16b6)) (q (w 0x298262acb9b1421 0x86c629844f1842 0x9f45cd89d51492 0xb7413b83430692) (w 0x315402c84270eca 0xcda227c4271872 0x2d0441e4c218e1a 0x315e0c7858e9873)))) (q (q (q (w 0xf3428b8c598e66 0x307660e829317de 0x307453084dd14e5 0x9f44cf810d1872) (w 0x9dc1fe83430692 0xb7452e8a491246 0x109c62a87651736 0x10d431b863300b2)) (q (w 0x30e260ec59f0b22 0x9dc1a1899f021a 0xd0c4c04c3985ba 0x5940868c55933e) (w 0x1c2c61c876698b7 0x1ca462d81350a9a 0x1eae42087ab0f9a 0x1eaa61cc3fd0a4d))) (q (q (w 0x29cc1fe863700b2 0x2b2461584dd0436 0x2d6c58b8769084e 0x18dc319844f183a) (w 0x1adc313444f886a 0x9ec243829d0f57 0x1d7c13b87330e6a 0x1641f8876505ba)) (q (w 0x18a425287a4962f 0x260413d87a58c4e 0xfc452e8b170ee2 0x10d431a86370c66) (w 0x113c3b48b5b8876 0x13745a24c1d8a3e 0x200c45787c898b7 0x2d6c60e8b9a98bb)))))))) (q (q (q (q (q (q (q (w 0x113e28f8637089e 0x1f34420c8951081 0x30160868c0496b7 0xb12079c0f3063d) (w 0x138c4654c1d813e 0x26c0e34c5f89ba 0x318e41383d898c3 0x17c2632c0671181)) (q (w 0x31a60b58c6794da 0x149a635c6b50c4d 0x8444854c6d87ee 0x23c2274c6f8436) (w 0x2b9c3e4408f96f6 0x31c62cd8522889f 0x1e4e3ca87930005 0x26023cac18b03e1))) (q (q (w 0x1c844dd4c738692 0x23c63bca3318eb 0x31ce63989d498f3 0x268263dc2110bd5) (w 0x303463ec7210eea 0x30c43134c7f8b3a 0x11c2618c69317be 0x5140b4805d0e52)) (q (w 0x21243cd87990006 0x134c07f810b14d2 0x13741fb89a70a4a 0x21542f88523099a) (w 0x1e9c3d487c910d6 0x25244d188ad1162 0x26dc618873d1366 0x167431a86331306)))) (q (q (q (w 0x21563b887210436 0x592534c69117ed 0x4d45fbc525089e 0x320622785249863) (w 0x30f242ac85518f9 0x1ccc3b34c7d848a 0x215663f88549907 0x303463fcbd71389)) (q (w 0x2dcc42a8c858b3a 0x263a643cb7b011e 0x2dcc42a8c870686 0x25c45bd808f18f2) (w 0x23c63c8b7310aa 0x22843e5408f96f6 0x59463cc82710ab 0x2592644c3d9190f))) (q (q (w 0x1da40474c8b8e42 0x323e3968760991b 0x324654083af17c9 0x3234649c6371735) (w 0x167c484408f811e 0x32560a0892a991b 0x284c64bc56f0885 0x1940b54c9987e2)) (q (w 0x324a64ec1091937 0x164429d4c938ed2 0x21a40b285f101f2 0x13342384c9f8f8e) (w 0x328e26e8a2e9943 0x32963d38803064d 0x25c2653cc8b12e1 0x16243b34ca98e42))))) (q (q (q (q (w 0x14ec29e84a3090e 0x18dc1f8843b0a22 0x259416e8ca912f6 0x26045b9872904ee) (w 0xd0c1f88059163a 0x10743144b1d9926 0xf6c63c81689957 0x32be26e8ba6995b)) (q (w 0x23c58e834312dd 0x32c6084816a963b 0x2f0a659c08f17f9 0x1cfa5e1c771143a) (w 0x2b644314cb586f6 0x160c25e85e1051e 0x17c437283b70762 0x21ac44783d50bde))) (q (q (w 0xbbc45687a7104a 0xdec5f1873f05e6 0x286c4a88b790436 0x1a543298771143e) (w 0x287c26e8bc3142e 0x27fc4b789a90ee2 0x32cc50984350876 0x18cc511898d16e6)) (q (w 0x324c0478b7b0c6a 0x2a744854ad9963a 0xd245c64a9d939e 0x2f0e09a854c96f3) (w 0xfc464c8b650885 0x2daa64cca2d00b2 0x2dae192873f0492 0x2d92659c18b0381)))) (q (q (q (w 0x1641f884430ade 0x7d411088c496cb 0xf541ed83af05ea 0x21c409a87ad1056) (w 0x2f8a65bc5ef0a8a 0x23145d482f517be 0x7d40c582210022 0x26dc4da89bb03ee)) (q (w 0x1e6464e80029973 0x168423b88490f36 0x1eb43e588710be2 0xf54413882b0f52) (w 0x4ec0a28cb9075e 0x26cc4a489a3026a 0x13744dd837b0436 0xc2406f4799936e))) (q (q (w 0x19c4628221013e 0x1ea43e5816900ba 0xf241ea829d104e 0x32b23cdc9b5075e) (w 0x884462806705ea 0x32e40ae80ef03e6 0x32dc2eb87990f36 0x109c1f88a7f1256)) (q (w 0x26ac4dd837b0436 0x36a0aec9b709ba 0x29a41108799813e 0x17743b388c51256) (w 0x17bc1d782eb05ea 0x208c43483d507b6 0x86c0ae885d0f62 0x13744d589bb06f6)))))) (q (q (q (q (q (w 0x1694580415d936e 0x9c40ae8909020a 0x10c44d384dd12ca 0x12c426384bf0876) (w 0x18dc319805908f2 0xdec10d89b70c6a 0x2e420aec9bb1342 0x1e6e5b284350ab2)) (q (w 0x1dc40ae8b5f1212 0x2dec4dd89b50eea 0x14f20aecad91926 0x189c003811b0846) (w 0x144438a827b063e 0x1641f884430ab2 0x10d43908c988f53 0x1a2c34882770f52))) (q (q (w 0x1e6c14c829b08fe 0xa6e31a863300b2 0x22b43908b6b145d 0xf5441287a71006) (w 0x328c5ab447f86f6 0x21ac2f887210876 0x1e9e3a088ad0f4e 0x9c442687a114d1)) (q (w 0x254c515897108ee 0x16842ca872113be 0xed41d887670f4e 0x18cc3b8847f075e) (w 0x2dec10d86350c6e 0xa6c21d84b106f6 0x57456c8b1d011e 0x10ec39089148537)))) (q (q (q (w 0x14445e18c9e8f43 0xb1425485388f4f 0x121c1d480a70832 0x1ccc39a8a690022) (w 0x240c2a6876702aa 0x2f0c19d83af076e 0x9ec3d387b1101a 0x13745f9834f04e2)) (q (w 0x10d42ac85111222 0x247c3d08721122a 0x9ac1f8891d0ee2 0x2c74649863700b2) (w 0x2dec10d815d15b2 0x29e5bd8b5f0536 0x1f3c14dcb35064d 0x4d43d3c1650f43))) (q (q (w 0x248c1bc81050a9a 0x10ec2ac85110f36 0x29745bd821b15b2 0x1c8451947a99926) (w 0x57464980a70f52 0x16941c28b00814f 0x2a7426e8c6f020a 0x156428889c10f36)) (q (w 0x1c844e284350876 0x27544e7877113a2 0x2dec02c83f1014e 0x1dd40ae8ad91926) (w 0x151456785ee814f 0x15165ad816882bb 0xc923d4c41d0a81 0xf243b347ad8492))))) (q (q (q (q (w 0x2c740538bce8f63 0x31da406c43b0f97 0x324c21d880d16e6 0x1cac5fc8c96901b) (w 0x3e45b8484987e2 0x5543b381650022 0xebc4948adf026a 0x20ac3e883d514ca)) (q (w 0x21c443a8873105e 0x1dc44cd84dd0be2 0x14442a185e30702 0x169410889990ab2) (w 0x2de44c247d1933e 0x1e6c48389830fa2 0x156450580a71332 0x2dec31b83f10886))) (q (q (w 0x21240478b1d1926 0x1643198ad9101a 0x20343e58848811f 0x18cc047843500b2) (w 0x2024193408f95b2 0x3740508506814f 0x17c23e5c23101aa 0x1c8c56847d195ea)) (q (w 0x35a424c08f101b 0x1284283485d80f2 0x2e6a434c0dd01aa 0xd344c0491d8ed2) (w 0x2efa4cccc93011e 0x29762cf8a0b95de 0x2a761c2810f16b9 0x284a567c0e903dd)))) (q (q (q (w 0x3e42924ad98e42 0x2c765f2832495bf 0x9da59ac6950e79 0xd9c38a4b57869a) (w 0xe0c39f436986d2 0x211c4314b5b8d3a 0x2172423c5e108ee 0xd741d3485d8136)) (q (w 0x2d9614b827690c7 0x3023d8c7350f61 0xa6c42c40c185be 0xf6a42cc5250537) (w 0x17c443888731056 0x2dae1c2890a90e3 0x1c845b8c34d12c9 0x2dce0478b6d011e))) (q (q (w 0xedc48180a50379 0x674457880f0676 0x5cc0a68b55115a 0x15343a08487026a) (w 0x2dd43b3870b0e66 0xa4414c82dd074e 0x9ac1a68b6504ee 0x2a7407c85670e72)) (q (w 0xdec1908b7116ba 0x1dd402c83f10b3a 0x2b745bb8766915b 0xd3413b829905ba) (w 0x178c31b805907e2 0x23c2b389990e72 0x22b456342998876 0x2dcc21d829916fe))))))) (q (q (q (q (q (q (w 0x266404786370e46 0xa4c1d642999092 0x1645ab43a98752 0xb743b2408f811e) (w 0x18dc14c808f075b 0x1d9416e8b56811f 0xeb413b429980b2 0x1c8451243ad80b2)) (q (w 0x230a456c9ad1093 0x3742c888cd181a 0x2fec0fc82170bfe 0x16440fc85fe9333) (w 0x284c4c78c0d08fe 0x26aa23fc72111e2 0x2f7423f88e51332 0x12fc2638765075e))) (q (q (w 0x22b42b585750886 0x2fbc63b872b07e2 0x1a44399872d14d2 0x9fc13d875f00b2) (w 0xeb41a182710692 0x18cc31a808f17e6 0x1cfa23fc0590c6e 0x4341bd899996b2)) (q (w 0x28fc51a8ac78d2a 0x28ec4c889c7142a 0x2c5c3958bef0abe 0x1d7c348873314d2) (w 0x1caa348cb9b17f2 0x10ec34888f30abe 0xd0c138834908fe 0x18cc02c8bf3075a)))) (q (q (q (w 0xeb604786370c6a 0xeb223fc7211359 0x1cfa14cc6370532 0xeb640288a11162) (w 0xeb2348c4a50c4d 0x12fc2fd43ad86f6 0x245c3cd8a14962f 0x23c51c8105021a)) (q (w 0x2d5664383da8f37 0xf6a5abc5110a79 0x2a725b2c381041e 0x214c2914a9d8b52) (w 0x2dc634a83fd10a7 0x23c14c87731159 0x1a541fe8c08915b 0x25ca5b9c1070b52))) (q (q (w 0x23c14c87730686 0x2dde34a873e96eb 0x2ddc51a8c350f49 0x28fc51c87711476) (w 0x5923d2c7730ed2 0x144448b820f1786 0xfc43d285591722 0x1dd44e38a3900b2)) (q (w 0x22843e488b10ee6 0xc9c4018805115e 0x2dd44c8837b0f36 0x1da451f86350c66) (w 0x25cc1388775138e 0x1dcc45684350876 0x23ca319c08f0532 0x23c391863316a6))))) (q (q (q (q (w 0x184a14cc2990ee6 0x22c4319c8a110f2 0x1d123cdc73f0c6b 0xca23d2c8051652) (w 0x3042401c82f1016 0x127c37f48058b52 0xb7c061480b8e0a 0x21e6083890885bf)) (q (w 0x115a456c5a90a49 0x2e406e48af89c2 0x60c0c28b1a9653 0x11b427f86828307) (w 0x18f20c2c55d08d2 0x2d4e32e86838c0a 0xa725bac09f038d 0x145c2a54b798db2))) (q (q (w 0x2dfe28c854e96f7 0xe261c483970539 0x22425c8c2bb038d 0x301c3a148a19142) (w 0x2f7627686009787 0x14a25f2c5b10bf9 0x225443d4bf3966e 0x20fe450883e90f7)) (q (w 0x2b721b5c18d06d5 0x15413b48a18aaa 0x1a9c3a942dd85ba 0x3026026863c97f7) (w 0x1d8261ac1250a79 0x138422c4c938e12 0x326624f8602992f 0x60a3d1c7a30005)))) (q (q (q (w 0x7f40d381a90126 0x327e05a80dc993b 0x11ba1d5c2970755 0x20bc4164ca38872) (w 0x32de27086ee905b 0x1d8265cc50501bd 0x2c0ad4cbb94d2 0x14098415b82be)) (q (w 0x16ec29d41318016 0xe641c5829c82bf 0x22b608788ac997b 0x189a65fc6050c71) (w 0x31441eb4cc1856e 0x20bc3f143d78d2a 0x26ec1c089088fc7 0x1d8c36a8a689987))) (q (q (w 0x2eb44194cc58eca 0x18aa419c40708ee 0x1d8a5d6c7510e12 0x331e534829d0792) (w 0x332650883fd1491 0x332e01882bb04cd 0xb7a548c4c91521 0x14406042df80a2)) (q (w 0x3061f8844680a3 0x1112223c68d0dbd 0xfd4303444587e2 0x110e1f884428c0f) (w 0x147220fc3ef083d 0xfbc212451d87e6 0x10861f78420884b 0x2a9a211c3ef0845)))))) (q (q (q (q (q (w 0x1a2c35d46df8aba 0x1af634586bc8d77 0x1b0235fc68b0d7d 0xd9c079468b8d16) (w 0xd9e34386a481e7 0x9b2351c6870d45 0xfac204426d848e 0x101e1f584068813)) (q (w 0x93a216c3ed0859 0x1a24365424f848a 0x94612282508d4b 0x2172360c157160d) (w 0xa545f746cb8462 0x21762428a96852b 0x2a3a54bc4851715 0x1e7c0014a8f848a))) (q (q (w 0x1e5e3cb80028f3f 0xa3a001c79d0005 0x1fcc147479d8fe2 0xa3e3fb828e8fe3) (w 0x11da3f9c84508ed 0x213423b47f79096 0x11de4278476908b 0x1f023efc8b90fbd)) (q (w 0x21cc3e747c1912a 0x1f8643987e08f9f 0x1e723eec82f0fb9 0x22a43f9479d9152) (w 0x1e5e45587968fe7 0x1f9a3f8c8ab0fe1 0x226c41c47e79136 0x20e64448886905f)))) (q (q (q (w 0xa3a001c8890005 0x22243fb428f9112 0x1ede43387b68fef 0x1f5a3ddc8670f75) (w 0x219c41a47d790ce 0x212e4338860906b 0x21123cfc8670f3d 0x208440f484590ce)) (q (w 0x1efe41087be903f 0x1ef23f5c8210fd5 0x120400847bd9042 0xfce1f980108903) (w 0x421f7c3ef0021 0x27c40084821929a 0xfa61f48010909b 0x421f8c3f10021))) (q (q (w 0x11ec00843f587ea 0x1216242801088f7 0x42427c96b0021 0x2764008486193d2) (w 0x21ce4ee801090cf 0x42443c9bf0021 0x27d4008488993fa 0x226e4f08010912b)) (q (w 0x42454c9a50021 0x23ac00848ab93da 0x23ae4f280109173 0x424a6c9890021) (w 0x3c2434011921e 0x260048486801f 0x2172006c00d090d 0xdec491448788fa))))) (q (q (q (q (w 0x1044238485d86f2 0x27e2487c4ff0ce2 0x2964004800d001e 0x43c1bc8b8092d7) (w 0x269616087549313 0x2d241ea49bf8d7a 0xbd434a8cb693b3 0x13fc33f846e93bb)) (q (w 0x199c36686fe93c3 0x1d8c17283cc93cb 0x26da4f4c72d1736 0x28124f6c9af0ca2) (w 0x269a328c6510cae 0x241a4f8c9af0caa 0x1d424fac37b0702 0x13b42fc49bf937e))) (q (q (w 0x24cc1db89a693fb 0x14e425289be9267 0x2e065448b76954f 0x18ec355827114d1) (w 0x181436689e50ec2 0x2d0c1924b8b8ce6 0x2fbe10d8bec9687 0x32de16c82e301a9)) (q (w 0x14aa666ca790c29 0x137422c4ccf820e 0x167c0838b4499a3 0x113e227852a99a7) (w 0x33562cf810702d6 0x1d8a621cc4308b1 0xc0414e4cd78e5a 0x4e460b4cd9861a)))) (q (q (q (w 0x134c26d847699b7 0x337e385854e99bb 0xdaa670c5d90bd5 0x145c5da4ce38632) (w 0x55407b4bb58e5e 0x62c18d8ce58a32 0x336446b4ce78232 0x41c2924ce994b2)) (q (w 0xc3e24ceb8b3e 0x220c1b341498292 0x164c2914367908a 0x33b61e3892a8f8b) (w 0x592677c59319c1 0x1af2678c0ff026e 0x31242f54cf38952 0x33d609f8bf69893))) (q (q (w 0x205e1c3828f102d 0x335a67bc0b503e9 0x1f0a67cc76f078e 0x88448547c38006) (w 0x4b41f44cfb918e 0x10cc2344cfd823a 0x3406254875499ff 0x2c0a681c42f0a95)) (q (w 0x20fc22c4d058b8a 0x3426096853a9a0f 0x221a685c0fb0f3d 0x3436004800d001e) (w 0x37a687c09b01bd 0x335a688c09b00fa 0x1c464f4d138ede 0x345634986e4993f))))))))) (q (q (q (q (q (q (q (q (w 0x55c67b4d17960a 0x346604f80d499ef 0x136c2f84d1b816a 0x91430a89569a3b) (w 0x336e0a18cda9a3f 0x348611a8223117d 0x184a0ebc7e303ad 0xfac4f389fb0d2a)) (q (w 0x34962ce85f09a47 0x349e09585570a75 0x327e6888c9f13f1 0x34a60aa815713f1) (w 0x5aa695c3eb0a45 0x10d42a54d2d81f2 0x14442ab854c9a5f 0x34ce3b58b9a9a63))) (q (q (w 0x335a69ac6cd1735 0xb2419d4d378ed6 0x1a1c39e4d398596 0x34f615187449a77) (w 0x1d0269fc4031791 0x1a7c39e4d4186e6 0x44e3e181129a87 0x229a3e1c10b02d5)) (q (w 0x1b343824d4597fe 0x3fc07d85aa9a8f 0x2f043fb8c1710be 0xcdc38687549a93) (w 0xb2c16681da9a97 0x353e21a86389a9b 0x14fa6a8c6cd0cca 0xa8c39f4d538a22)))) (q (q (q (w 0x144469346a18d42 0x355601c83ee9a4f 0xf526abc73b0c35 0x74a6acc3730766) (w 0x1162166c2cb059a 0x344304d5b89be 0x34f2430c009001e 0x1b343c84d3d854e)) (q (w 0x354a6aec7630ece 0x155c57d4d5f87ee 0x1f3c0b24d618a22 0x359642188a49ac7) (w 0x14fa6b3c6cd0c7d 0x15426b4c5110256 0x2d243924d6b826a 0x273c6864b4987b6))) (q (q (w 0x34361dc83d8939f 0x25c27287bd10a1 0x34c44eb44e5891e 0x128c2e9485193b6) (w 0x1b4c5cd4d6d8a7a 0x7bc0da80da9adf 0x55c05a800d09e2 0x2ec27880da836b)) (q (w 0x35ce3b58aca9ae3 0xf9a6bac00f07e1 0xf1c1118cc5061e 0x3444d4d778ef2) (w 0x226e516800f0012 0x28b62f78b9708b1 0xef25cbc221193d 0x1c243b3481d903a))))) (q (q (q (q (w 0x35e6288854a993f 0x14442a94d7b886e 0x2ffc6968d529afb 0x17bc516887507ee) (w 0x215441383d49a5b 0x31e663c816a9aff 0x36062e585b712d5 0x11626c1c7310ead)) (q (w 0x32ea6c2c7cd1082 0x1de4187830314ea 0x361e1e387649977 0x34ba6c4ca950a95) (w 0x3626c5c5570a22 0x25020f1c0df03c6 0x13d44b54d8d99ea 0x128c2114d8f89d2))) (q (q (w 0x4746c8c53b0a7a 0x88406b4d93800e 0x365e39887529b2b 0x2a24291860b0e79) (w 0x15c0ac4d9995ce 0x108a6cdc54d0a96 0x1c2431d4d9d8012 0x198c3b886cd0ebe)) (q (w 0x1d7c38486389b3f 0x198c6cf86cd011e 0xf2c6624d9f8ee2 0x16941c08b7c9b43) (w 0x36965ec83d49b47 0x5a4543ca870675 0x17862c185e09b4f 0x14ea6d3c13f1b4d)))) (q (q (q (w 0x2fe26d4c5110ab2 0xedc6d34dab8ee2 0x36b63b48b049b4f 0x2f226d7c76919ad) (w 0x36c639687550b22 0x141a6d9c6950ddd 0x41c67a4db5897e 0x36e62d285ea9b6f)) (q (w 0xc3e18783030539 0x154a6dbc59f1b6d 0x17ba6ddc135084e 0x18f26dec16b14da) (w 0x26ea6dfc5530e1e 0x11042a74dc18b3a 0x37162ce8bc89b87 0x371e095812d0021))) (q (q (w 0x35d621784371ae9 0x2954007800d1129 0x372e08e83f09b93 0x11c26e6c5111555) (w 0x373e27b840f881e 0xdfc34e8c5107b5 0x371e08e8dc68d3b 0x18f431c82e104ed)) (q (w 0x318e42a8c629ba3 0x142a6e7c07d1b9d 0x181a6e9c46f165a 0xb42334dd58d1e) (w 0x47429e4dd788de 0x376e17284469bb3 0x36b26eeccd71736 0x14641f94ddf9a02)))))) (q (q (q (q (q (w 0x1ab42e28a9e9bc3 0x379605c80da9bc7 0x379e36a83cb0ec1 0x1caa6f4c0b501a9) (w 0x4fc49b4deb8ee2 0x37be41d842c9bdb 0x17ba6adc0671ab5 0x37c626784510972)) (q (w 0x184a686c2ed1a19 0x108a1fdc3fb0d3e 0x1842164df3894a 0x220a6fac45908a2) (w 0x101e3518407106a 0x1f0a41aca891a85 0x2acc145406380c6 0x2d404d88868f87))) (q (q (w 0x275a441c0dd01be 0x350e1f683eb08a2 0x9e06e802701b5 0x17ba178c2f107b5) (w 0x1f240b24df78bbe 0x227c6cc87249bf3 0xcea44fc825104e 0x14aa6ccc13f076e)) (q (w 0x18ea6fdc4050216 0x11126fec6390532 0x38063188dff898a 0x16b4073800907e1) (w 0x15c29c853d0b72 0x3816077819c9c07 0x17462ea847d0ba1 0x17ba2eacaf31149)))) (q (q (q (w 0x1802703c21909be 0x6ec0564e0989ce 0x37415a802f0956 0x1c644b841bb81ae) (w 0x382e2dd85408957 0x1b92706c6a70ea1 0xff45e54e0f9126 0x138468389dc9c23)) (q (w 0x14a65a385289a0f 0x1d7a65dc6cd1975 0x1a7c3a14e139c02 0x12ae255897e8d3f) (w 0x302222ac3fd08a9 0x43c482404b8096 0x12fc2608d889813 0x1a5431a87449b13))) (q (q (w 0x17542f7463586f6 0x385e57388ac9c2b 0x2efa70cc76f191d 0x7b270dc86b15ce) (w 0x18c422341ed8172 0x138c3774631898a 0x387e38f89769c3b 0x3132710c07507e5)) (q (w 0x1532626c2f509c6 0x2a2439e4e238a32 0x389e38d897e9c4b 0x138c5e2cbc50e89) (w 0x38ae04f80de9c53 0x38b635582610c4d 0x2972717c3fd1791 0x23c31d4a5d842a))))) (q (q (q (q (w 0x18143134e318c72 0x215c43d86169c67 0x197430286249c6b 0x153a71cc6931c6f) (w 0x158c4b64e3b8a22 0x333e1fe8cce9c7b 0x38fe1cd85c91581 0x390632e86051c61)) (q (w 0x390e2b1843508cd 0x2b72722c5110a71 0x104429c4e478ab2 0x15545904e498ad2) (w 0x392e0338c969643 0x1c1a726c5bb0eb1 0xff42954e4f89fe 0x394e32286149ca3))) (q (q (w 0x1a6c5f68a8b0e89 0x34f41ed4a8b8b42 0x180272ac37f1a7b 0x39662ae8e5789fe) (w 0x1c5272dc5830a49 0xd344b44e5d8c0a 0x358e6b188089cbf 0x398629c80370a75)) (q (w 0x25a2731c34912d1 0x399e4c38e658686 0x59266ac21119a9 0x8442cf8e69889e) (w 0x8442f84e6b820e 0x2fbc5748d2a9cdb 0x16746954ae98b3a 0x39be08281649a57)))) (q (q (q (w 0xf62738c21b02c9 0x1c844ef4e73876e 0x14a629480a69ceb 0x39de3b282e703e9) (w 0x39e627f855d0bf1 0x39ee09484130a81 0xfac1f68657173d 0x1e0c28285fe9cfb)) (q (w 0x3a0638d89f69cff 0x1b5c741c4310c71 0x3a1e366875e9d0b 0x2a82744c71b1345) (w 0x2a6a745c5110ab6 0x1b4c3b24e8d814a 0x3c00483e89d1f 0x2f265e4889c9d23))) (q (q (w 0xc9a749c41508d1 0xaf41324e95821e 0x35966b287249d2f 0x11b274cc4110a79) (w 0x17243ab4e9b886a 0x1cb41cc87529d3b 0x1f9c1284e9f8d6a 0x1cb43b487549d43)) (q (w 0x216c3d78a8106da 0x3a8e1f5810d0a4e 0x23a2752c72d1bcd 0x170c5854ea79cbe) (w 0x3aa627786009617 0x69a755c67b1bd5 0x36a23ecc3270fb2 0x19a43954ead8b8a))))))) (q (q (q (q (q (q (w 0x14ec251853c9d5f 0x35b66b6853a9d63 0xa2a759c8b70e81 0x25a275ac24905d6) (w 0x10ec2a54eb78d02 0x1dc45f689f29d73 0x3aec10d89bc9d77 0x19a45964ebb8eea)) (q (w 0x198c3954ebd886a 0x3b0632e872a9d7f 0x1502761c2390bfd 0x1dcc3954ec58b72) (w 0x39d62af8e749d8f 0x348e691867712d1 0x19ac4f5871f1345 0x15c2a64ec992d2))) (q (q (w 0x129435e4ecb8a96 0x55c21e85509d9b 0xedc10583d89d9f 0x14442ac8eca9da3) (w 0x3b561bd8a809da7 0xdec76bc7751379 0x3b6642d87af1502 0x154276dc2730c79)) (q (w 0x154a76ec0550ac6 0x1e243954edf82ae 0xd0c4c34ee18abe 0x3b9635386269dc7) (w 0x1b92773c0550a9d 0x17f253dc61314f6 0x4342934ee9844a 0xccc3134eeb87d6)))) (q (q (q (w 0x1a9c35684228667 0x3bbe03381689ddb 0x3bc63af8ddb0ec5 0x359673e86571ac9) (w 0x39f628885571a09 0x2c9a21ec43d0aa5 0x3bce288855b0242 0x11c277ac385064d)) (q (w 0x10e42364ef789d2 0x10e43028eda9df3 0x3bee3858eca9db7 0xf5264ccc990eb1) (w 0x150277ec3b7040a 0x14ea77fc1250822 0x347484f018a2a 0x365e3538d969d23))) (q (q (w 0x1c0a748c9ef1d21 0x54c5834f0385b2 0x3c1616186be960f 0x18a2783c5151d31) (w 0xa6c2934f098c0a 0x163a786c3eb1e17 0x13043b24f0f8e66 0x3c4e38587509e23)) (q (w 0x3c5624d849f0a72 0x27da78bc4350c7d 0x27dc3958e891d92 0x13843764f199d12) (w 0xb0435f4f1b85ea 0x27dc3b98f189e3b 0x145c7654f199d12 0x3c6473a89a29e3f))))) (q (q (q (q (w 0x268a73ace8913ee 0x3a8c4fd4e898e42 0x3c345a2837b0b22 0x261c4de810d0436) (w 0x13744b483430692 0x158c2b389d711d2 0x277c5fc872b13b6 0x278c1f58ec91d12)) (q (w 0xdec1924ec99cea 0x20f453c8d229e1b 0x23a2691c6431a86 0x15642b389db15d2) (w 0x398407383e89a87 0x16442a68ecb1b52 0x3ad275dc5111d76 0x152c1ed8325011e))) (q (q (w 0x27ac1a1898706f6 0x114c326805d12d2 0x20b43d78b9508a2 0x144475d887510da) (w 0xfb410d8ae913b6 0x3b2439c8d2307d6 0x3a244ef89d71a86 0x3b5c7538e7513c6)) (q (w 0x3b64695408f9d92 0x2c024f5ce7513c6 0x3a6429c80f90b22 0x27ac4ed85110822) (w 0x25a41a688e90436 0x158c73a89e306f6 0x26f47648e8913be 0x33f2574c08f1cc6)))) (q (q (q (w 0x2c062888e991d96 0x276c2ce8aef1a55 0xd14474821b1602 0x2ba44c34b018ac6) (w 0x398c4de89e31602 0x39d40478e8913be 0x3a4478f83e895d3 0x3984486840b0236)) (q (w 0x16442d28da90a72 0x276c2888d03178a 0x86c34a837b13d6 0x2ba44f38e5f11d2) (w 0x26f473a89e31d92 0x3a244ef85631cc6 0x2142047ce67011e 0xfa454b871501e2))) (q (q (w 0x104c21b8e910c0e 0x11bc681840b0822 0x276c044851108e2 0x27bc0b089eb069e) (w 0x398c27188c9099a 0x3a244ef85631d6e 0x278c04784dd13ae 0x39944c38ec91cea)) (q (w 0x2244b446079d4e 0x3adc303843508de 0x137446489d70ac6 0x278c04784cd09c6) (w 0x23e74489df1cea 0x18f2303c51915f5 0x19a421a8dd11dba 0x23c3b489fa90a3)))))) (q (q (q (q (q (w 0x1814428408f9d92 0x23c6f589f293cf 0x158c04789f30cf6 0x19ec2b18dea93d7) (w 0x27ac74489de952f 0x1df433d872a93d7 0x13f405080de95d3 0x2c067758ee295f7)) (q (w 0x19f47448dab13bd 0x33f604789f312d2 0x5ac10d83491379 0x2c0442d8bff021a) (w 0x397c4748cfd13b6 0x3b8c4b48e7513c6 0x6d413c4d2392d2 0x3a8c6ef8bb51d4a))) (q (q (w 0x30ac3968d9f17ea 0xdec497890d13f6 0x9ac4de8d9906f2 0x9241b6828b0692) (w 0xd0c4c38c3d1502 0x17403388c9062e 0x216c40987af1a46 0x19f467e89db1602)) (q (w 0x23a474489df12d2 0x27cc4f589d71cbe 0x278c4d189ef011e 0x1dac752408f9cea) (w 0x19c42088466836b 0x18b2464c42f09d2 0x10c423748e98492 0x24be10a83d4921b)))) (q (q (q (w 0x152a4b4c6d30e09 0x15c477f49d7888a 0x27ae2088e4493c7 0x23e4d1808f1d01) (w 0x18924d1c5170a99 0x3a5c31249ef8e1e 0x27ee38789f38c52 0x1d42580c1171e0d)) (q (w 0x2fd639686a70ed6 0x99267ec5bb0a71 0xdec1ea42bb8576 0x2a4e0868a929a47) (w 0x34004800f10e5 0xf246714a1d943a 0xa745348c4f19c7 0x3782188c311060a))) (q (q (w 0x34ae2a8854d0882 0x2c2622080b51611 0x30217dc2fb161d 0x119c23884c5009a) (w 0xdc29b8424961f 0x2efc1008bd28a6f 0x15ac3954d438b3e 0x398e2ce8a8c9cbf)) (q (w 0xae4732c03904c9 0x1d4438486270c4a 0x399e3be86a71632 0x360a5c7c21b171d) (w 0x1e8a6c1c29d177a 0x1d8a73ac1010222 0x3a0639683cb0ed2 0x22e2744c6570e49))))) (q (q (q (q (w 0x23ec004800d001e 0x2b3e0738ace91f7 0x3a462d785171699 0x1d8a74bc3630335) (w 0x32751c70b0eda 0x2932752c4e709e6 0xa72753c64f0cae 0x1d441608eb586b6)) (q (w 0x246e44eb78eaa 0xcc418f4a5594aa 0x7ec737433181d6 0x39be0a78b249b93) (w 0x1ec12a83090515 0x2c0e2dc8b029d77 0x1d12750cea10fe9 0x13242234ec98556))) (q (q (w 0x3b241924ed785ce 0x3b265448b2f0706 0x3b661488297074d 0x3c3276ec3431289) (w 0xd344a24ee3848a 0x35fe6bf81649dd7 0x6de06e81b701b1 0x185a6e6c5571b99)) (q (w 0x916122861787fa 0x83c1c0889f07a9 0x18146a8489f8b52 0x3c3638d89489dff) (w 0x256278cc71b12bd 0x9846354f218e3e 0x14442ab8e989e47 0x3c9e3878b829e4b)))) (q (q (q (w 0x3c62794c6cd191d 0x1d5a76ec9491dba 0x2d242c8869306da 0x138c10e85f10dde) (w 0x1bc5844f1985ea 0x3cae3028d4e9613 0x154a796c4a50841 0x1492797c7670e16)) (q (w 0x137c2f84f318b3a 0x255c34a8d1e9e67 0x3cd6106816a9a3f 0x18ec79bc4c50885) (w 0x3b7477189469e73 0x3cf6208853e9e77 0x3cfe13984390c79 0x3d062b787750e55))) (q (q (w 0x11c279dcb2f1e75 0x1b346fe4f43893e 0x3d1e2ba872a9e8b 0x1af27a4c7af0649) (w 0x34727a5c4ad0586 0x9144ab4f4d8b36 0x3bac46f4245929e 0x31f676e894718fa)) (q (w 0x32f2775c70b0a7d 0xbf45944f4f8daa 0x3d4e39089489ea3 0x3c827a2c6631e89) (w 0x3b844aa89491b3e 0x25147a989530cfa 0x3d5e33e8dea9eab 0x11b27acc3491295)))))))) (q (q (q (q (q (q (q (w 0x3c8421a8b5304fe 0x254c2ac89490822 0x3c864a789451ea6 0x255c3228d8b12b1) (w 0x3d544ae894f1e42 0x3d6e7a989530c86 0x39826bcc5591af1 0x2fb4410c8210b22)) (q (w 0x1c5410d886b01e2 0x25843ad89551e76 0x2fe43b48dfd0ee6 0x18146bc854d0882) (w 0x19344ac865312ae 0x252c7ad8f5512ba 0x156432189450692 0x255e7a989530a22))) (q (q (w 0x15345f781551041 0x249468f8f211da6 0x21ac4038efd10f6 0xdec79d8ee3104a) (w 0x1da43b9896112aa 0x2fe41a489491296 0x3d544ae8edd128e 0x3d4c4a985590a22)) (q (w 0x2522410c957128a 0x208433589590e3e 0xd3446f4821928a 0x2d72410c9451042) (w 0x304c4aa494b8b3a 0x4343b4877312c2 0x251c395834d11be 0x251441089511dba)))) (q (q (q (w 0x19dc3408244928f 0x91641089510c86 0x335c740872d1d6d 0x91c4a48d99124a) (w 0x16744b0876912b6 0x237c4a78bef0b22 0x157c2b3856312aa 0x25747a98953128e)) (q (w 0x2a1441089511eaa 0x9144048af31002 0x3d64403887b128a 0x31f44a84245928a) (w 0x30e2122c2451042 0x5343034247968e 0x208601c84208c0f 0x237e35684f90e0d))) (q (q (w 0x57a492c5bf1931 0x35b24a2c5110aaa 0x3c344af49478246 0x12b47824245848a) (w 0x14de25185369293 0x3a7a4a7c55d0d81 0x1dac79449518ede 0x25562ab89ea92a7)) (q (w 0x181a4abc5711601 0x15a448746078aca 0x25663bb89fc921f 0x3c524adc5631d79) (w 0x55c584495d893a 0x23262ab88c892bf 0x2772243c5b3090d 0x169c41a49618ca6))))) (q (q (q (q (w 0x27763968dde906b 0x1caa4f5c2091a19 0x1a1c1b34b018efe 0x2c2610a8da286cf) (w 0x334a609c5571af5 0xbcc34e4c7d8422 0x32663298d068d3b 0x36c2441c2211105)) (q (w 0x11e42864cd38ed2 0x14546c9450d8a1e 0x27763b489dc8a1f 0x399a683c56b1601) (w 0x22446b4d0d8cde 0x1dc4fc4d1f92fe 0x39c5bf4d7b92fe 0x164c2cd847696ff))) (q (q (w 0x9140818d0a9b27 0x368e7a581c69a17 0x2e6a6d8c24d0651 0x8940ce4ddf8eda) (w 0x99c0e281c7000e 0x16dc59142679996 0x12943ac4e678e5e 0x3af625188209d3f)) (q (w 0x3ac401c86210845 0x137434a8bc49dbb 0x3c1638e8a4e9dc7 0x290c4304f0d8e32) (w 0x2fb4666886a90c3 0x1a5c3094a438d2a 0x372e0968dca999b 0x148a78ac5170aa5)))) (q (q (q (w 0x1c7c51b4f218b32 0x3cee38d89b49e53 0x28327a9c71b1375 0x19463288a450caa) (w 0x1c527aac6d90c7d 0x137c46a4f598eb6 0x1c6c4d54f5b89ba 0x1b643b34f5d8e32)) (q (w 0x26e43908a309ebf 0x28927b1cf5d1ec3 0x1a345bc4f658e32 0x170c3ab4b798c82) (w 0x13e42e085fe9ecf 0x3dae2aa8cfc9ed3 0x3ad2178c21705e1 0x6fc0e082e3057e))) (q (q (w 0x154215fc1f11626 0x154275ac05500b2 0x2dea7b6c049009a 0x13bc0044f6f886a) (w 0x1ad43a84f7189f6 0x1c3c29f4f73937e 0x3dde10281689eeb 0x3de62f7848b0bd5)) (q (w 0x60a7bdc77d0e55 0x91464e4183848a 0x1e4e1228792993b 0x1e5a001c2450005) (w 0x9143d14797848a 0x305e1228c168f47 0x1fe23cfc2450f3d 0x9143fd47f9848a)))))) (q (q (q (q (q (w 0x1fd612287f48ff7 0x1fc23cec2450f39 0x91414747f1848a 0x5261228148851f) (w 0x205a58dc2451635 0x9146a44817848a 0x44e12281129a93 0x39d266dc24519b5)) (q (w 0x9147504e75848a 0x3a862678b1a848b 0x3df647f855b1461 0x3df42ac857311e1) (w 0x284c2b388ee9efb 0x45408f89f89eff 0x3e0e209846c9f03 0x1fbe3cf87ef04d9))) (q (q (w 0x3caa42fc7f710bd 0x1e7c3fc4f2b8cbe 0x3e1e3f282509f0b 0x3dfe3918f7d1efd) (w 0x23927c4c10d17cd 0x2cc44bf4f8b869a 0x1c027c6c8ff1663 0x1eca7c7c2bd0562)) (q (w 0x1fa2035c06b0f26 0x24744dd47b38f3e 0x3e4e26e86ec9f23 0x3c004800d11d5) (w 0x1e8c23b4a399472 0x172c2db88fa9f2b 0x36e610a8db89f2f 0x23fc7ccc71b11c9)))) (q (q (q (w 0x3a7e2518e9e9f37 0x1d4c3ac872f0b9d 0x3d3e7a78e189f3b 0x4347cfc1051225) (w 0xb0c16081c69f43 0x3d42c6819a9f47 0x54c7b6817e8337 0x3ad47b68ae29f4b)) (q (w 0x11142a84ae382a6 0x845474eb59a56 0xe92547c325064e 0x18f27d3c291052e) (w 0x2f027d4c2730882 0x17ea7d5c5db0bae 0x3a527d6c4a9093e 0x15c42a04e9586f2))) (q (q (w 0x11a27d7c4130246 0x3ec620985410052 0x229a7d9c12d0a7d 0x208431348039006) (w 0x3ede02684429f6b 0x189a7dcc65b0c75 0x16431c4fbb8cc2 0x110476f4fbd8c76)) (q (w 0x3f06101816a9f7f 0x26d27e1c3f70a55 0x92431349b58e3e 0x189c73286249f8b) (w 0xdc07483f09ccb 0x47c08a83f09f8f 0x3daa7e4c23102fe 0x14447304f6b8a22))))) (q (q (q (q (w 0x841274fcb8b76 0x26d64da8a4a9f9b 0x292e1b783770ff5 0xbe0e1802f0381) (w 0x2c6a4ebcecb13ad 0x86c1ec4fcf86fe 0x3f4e2cc873c9fa3 0x3b9a7eac1510aa1)) (q (w 0x1fec4464ee780b2 0x3f5e02c8444911b 0x36927ecc6c71635 0x37f44da4fdb875e) (w 0x3292346c68f0d1a 0x21ac5f7468f821a 0x31e663c83da9fbb 0x25ec346866b1369))) (q (q (w 0x25ee02984448d1b 0x3e524dac13902c9 0x15542fd4fdf81fa 0x1e5c3ff4fe18b7a) (w 0x1ffe17c806500c2 0x17ea7f1c55d0bf5 0x160c39e4fe58a02 0x17bc2ca8cdc9fcf)) (q (w 0x5143d14fe98bd6 0xdd439f4feb8276 0x3fbe17983d29fdb 0x86c6914ff186fe) (w 0x31ee2d28c7a9fe7 0x305a7fac4970dc9 0x166c2f84ff78856 0x3fee25e88469ff3)))) (q (q (q (w 0x1fc43f64ffd8dca 0x12d425c84508fdb 0x9b27ffc3f70fe3 0x4a43d4426d8fda) (w 0x1a3479d8a588fdb 0x27664ec87248d1b 0x7ba156c2ad0ddd 0x16442f84a5980a6)) (q (w 0x40063d78e949e77 0x335a801c111182d 0x1b9452950058eda 0x402656689baa00f) (w 0x3312805c2f50ddd 0x119a662cd77072e 0x1cfa6bbc66509fe 0x12ec372500d86e6))) (q (q (w 0x2d402d44bb8966 0x196c3668cbea01f 0x1a9c338862ca023 0xecc1dc87f4a027) (w 0xaee01882baa02b 0x3ee630286cd1f71 0x1892804d0091305 0x1b646ef50178e12)) (q (w 0x406e32d8624a033 0xf5280ec6b504c9 0x406a0d1c1a50346 0x1a3453a41a58c0a) (w 0xa76346829c94eb 0x2ea21dfc68d077d 0x1a345de4ba98d1a 0x313e3468c4e977b))))))) (q (q (q (q (q (q (w 0xe225cec68d1739 0x1a3465e43898d1a 0x2e863468ba0997b 0x22663c68d198d) (w 0x1a3466c40098d1a 0x36346800c99b3 0x3672007c68d001d 0x1a341874d9d8d1a)) (q (w 0x380e3468e02861f 0x35d265dc68d1975 0x1a3475b4d758d1a 0xbee34682fa9d6f) (w 0x3a92188c68d0621 0x1a346c14ea58d1a 0x3dc63468f709b07 0x30da15fc68d057d))) (q (q (w 0x1a347a74c378d1a 0x3d3e004894c8d1b 0x1af280dc3b50ff1 0x35cc3ab84ad1f46) (w 0x3c4544d73838e 0x1cb46b9501f8012 0x344554d738742 0x1d7a455c009001e)) (q (w 0x88c45e50218e12 0x3d3a67dccfb0456 0x189a7a7c00f001a 0x408e33982570d56) (w 0x4096004800f109d 0x2392813c3cb0539 0x40ae4c19029821a 0x1d12816c09b0075)))) (q (q (q (w 0x1984784502f86f6 0xdbc1bb87f89e13 0x23cc0868990a063 0x15dc04589e0a067) (w 0x27861e58e768aef 0x301446d810f11c5 0x3d7e1e58f5e9cef 0x22f24f0c9e1198d)) (q (w 0x22fa45ec21f044e 0x22f645e89030462 0x407a45fc5b71471 0x149a052c8a9014a) (w 0x96c7844405880a 0x40de17e80d4a06b 0x2b2a81cc0b901a9 0x5a2565c76d177a))) (q (q (w 0xc2c14e405f80be 0x63414e503b85fe 0x71c0e0809f207b 0xee458d503f977a) (w 0x410e262875ea083 0x16dc4e750458182 0x9bc05e805aa08f 0x3c0068010a093)) (q (w 0xa9404c504b8012 0x239204cc0c90196 0x62c15f40c990f2 0xafe5d087548197) (w 0x2c5243cc49f08d5 0x19fc3824b1585d6 0x1ae43ab504d89fe 0x40960069024a09f))))) (q (q (q (q (w 0x1bb280fc00d203d 0x2c3c82646c78d8e 0x32a587c3150cfe 0x42c3d140cb8296) (w 0x13b42ff414b81fe 0x19cc3539016a09b 0x1c5c47b50179c1a 0xaa61548250a0a3)) (q (w 0x2f0a245c48b08a1 0x2f0e45685a9070a 0x18f2829c71d1329 0x23fa79cc66b1e72) (w 0xea82ac921020e 0x416631690579292 0x416e1fe80671931 0x31aa82ec0a30379))) (q (q (w 0x1b4431d505f84ae 0x418e2d8896aa0c3 0x419627784fb12d5 0x338e14e8a6919c5) (w 0x2fda799c21d1e65 0x248482a9067841e 0x300c26e8aeea0d3 0x300e0378d1a95df)) (q (w 0x189a68dc7831c19 0xa72835c6a70ce6 0x150c7b1506d8d6a 0xf5e17a83d6a0df) (w 0x41c633586d91bf9 0x2bba839cc171f55 0x2262577c59f042a 0x1af46d65075905a)))) (q (q (q (w 0x1c844d3507793ba 0x189c01b8f2ca0f3 0x1c844d84f2d8c52 0xc24601507b8e3a) (w 0x41f62ce8bf69807 0x41fe45481191211 0x22440338b95192d 0x16c42e0800e992f)) (q (w 0x420e83a83d8a103 0x390471b86c31a29 0x296602b8a589a2b 0x149a842c34320dd) (w 0x318c0b450878036 0xf62844c06705ea 0x1b743b3508b85de 0x36166c28168a11b))) (q (q (w 0x115a847c4211739 0x85c84450919082 0x424e8388cc6a113 0x2fc26d0cda1198d) (w 0x1b5c6ef5085a10a 0x418e2e09062a12b 0x3d1284bc3190539 0x30dc83050998c0a)) (q (w 0x1c24398909b853a 0x2d1c45a902ea13b 0x59a84fc8ad0b52 0x12fc06050a180c2) (w 0x1d9a851c46d08e2 0x18b2852c1f51dae 0x429e33c825d082a 0x330612b8cc10515)))))) (q (q (q (q (q (w 0x97420a9057214d 0x42a63b9906ea0af 0x42ae3358681140d 0x3132856c83d14e5) (w 0x2cdc74a4c4d843a 0x42a6854847ea15f 0x42c683787211f15 0x42a684290a9182a)) (q (w 0x31d2859c2491879 0x166458d50a9a152 0x138c2f850b58b4e 0x8445e950b78432) (w 0x26825dfcbbf0b3e 0x42e63908bd38692 0x308a854d0a920de 0x305c80a4c238792))) (q (q (w 0x19c17a8c78a177 0x1a3c3e44c79842e 0x42fe27c8602a17b 0x11240868c2d1e15) (w 0x1c7484c89b0a183 0x421483787212182 0x395e2ba8e56a183 0x42141bd90c120f1)) (q (w 0x2f6c854906f1cae 0x300442d5079a162 0x242446288ad00ce 0x37aa456c10d0e42) (w 0x42a64d38c018aea 0x42a4549d0bd1525 0x2fda456c37b115a 0x242c4d085a9028e)))) (q (q (q (w 0x19f4112822d115a 0x1e9a456c10d03f2 0x2a4c086892b0282 0x22b45ed908506f6) (w 0x421483c81f92162 0x2402456cc7520de 0x63c0df4a93869a 0x1cfc71c89aea0f3)) (q (w 0xfdc3d788b716ee 0x41ec7858327136e 0x434837837b0e42 0x42c44568bdb210a) (w 0xdec70848ad98ea 0x42c460a847e9c23 0x31d45ed88ad210a 0x1bb223fd06f0692))) (q (q (w 0xbd41ec48ad89c6 0x19e476d4bdb843a 0x20fe41f86e498eb 0x2f6a71cc0b90539) (w 0x2b86271821d15c2 0x21ac6d88f4d20e5 0x3b6e42d8ae70f5e 0x3c2e2d785bf12d5)) (q (w 0x406a70ec2f51c39 0xf2c647501b8762 0x170c56550738db2 0x42a635a8b049597) (w 0x42c6837876908fd 0x269a85ec5790c01 0x430685589ad1e8e 0x430e4d88d35136d))))) (q (q (q (q (w 0x3adc2d785bf203d 0x1cb466b86d72032 0x1ce44d68f911362 0x11fc83790b10e3a) (w 0x1cac33589b0a18b 0x147c7c581610afa 0x1c742f184490a86 0x4316858906f218a)) (q (w 0x4302863cf8b20dd 0x109c53f50c18e3a 0x4ec0a28edaa193 0x3adc2c8852517ee) (w 0x430c396808f19ae 0x431c08690c10436 0x11fc83790b1218a 0x2ef43aa4edba10a))) (q (q (w 0x433648485912197 0x86c76d8bbf1892 0x431c08690c10e5a 0x11fc83790b1218a) (w 0x5046bf4bbfa10a 0x323c495836d075e 0xa4436c907320ee 0x26c410d8609177e)) (q (w 0x43486090c30dc2 0x41bc85890c5218e 0x2fda5dfd08508fe 0x5042ee8d43219a) (w 0x1b6482f8cc71256 0x2efc4d78e410c0a 0x86c85589b10e5a 0x42c4862810d2182)))) (q (q (q (w 0x431c842847f20de 0x1b5c48e447f8e3a 0x1d4c3578cc6977f 0x31263968de7177a) (w 0x31163728c450bdd 0x411a23fc72108fd 0x254453a4d438b96 0x2b026f3c76312a3)) (q (w 0x3cdc6e8439b8736 0x3cde3348f469db7 0x3d1a823d0b91915 0x42a46634f478cea) (w 0x42a666b83cb1742 0x18fa610cccb1841 0x1abc53a4ccb8d9e 0x26b42ba89a6a163))) (q (q (w 0x430615c8264a173 0x430e4a990b11609 0x2482862c0bd0539 0x407431450c78b3e) (w 0x42c437f501d8c4a 0x254e65d86cd12a6 0x32ee523865314bd 0x42c620a82630c51)) (q (w 0x3862866c0550c79 0x1b6431d4e198db2 0x105412e8f08a19f 0x6a404a8c9ca1a3) (w 0x32763168a46812b 0x3742823d04720dd 0x29d470c50d38016 0x9a270cccbd0732)))))))))) (q (q (q (q (q (q (w 0x3443350d5806a 0x2a0286bc00f0012 0x379a154cc3d0552 0x436e4f690d98e5a) (w 0xc3a154c7e50551 0x10c4665430f9b2e 0xa7461b90ce9997 0x2ede2068bb69b2f)) (q (w 0x2ca2867c6ad0e0d 0x2a44b54305860a 0x2ca60e081c7031e 0x189a741c6cf1d05) (w 0x409a158ce650562 0x109c5d750278792 0x208286ec4cd0d26 0x1c2431286271d3e))) (q (q (w 0x19bc353877d17f6 0x438632d8e32a1bf 0x41b2161c2c30379 0x172c3a8506d8e62) (w 0x127c4df50e38d66 0x1d548368758a1cb 0xd6c1d2506d977a 0x43968728750a1cf)) (q (w 0x2ef414e86b90eb1 0x43ae210901ca1d3 0x3f62876c2ef2061 0x28425746c58d8a) (w 0x1acc20685cb09ee 0x318608f8c609fb3 0x1472877c6d71529 0xf4a07ac0f50b1a)))) (q (q (q (w 0x15747b7451d96d2 0x3f2e2aa8fca8b1b 0x35ba665c6651995 0x1e0c46f4d6f8eda) (w 0x2b8e2b28ae291bf 0x395a7f0c2251fc1 0x19947414e578f12 0x338e6278ce29d07)) (q (w 0x254a82bc08320ad 0xfac41949538ef2 0x1b1634486c487d7 0x290a419c3c71989) (w 0x8846014a438ca6 0x32e08a80ca9807 0x3cda419c7791065 0x406475b4cc58efe))) (q (q (w 0x2bbc4824f3799ae 0x411c4d9847e95df 0x5aa23fc7211916 0x1d42823c21700ce) (w 0x182c29350f18946 0x43d63848756a1e7 0x43de27984e70011 0x592680cd011609)) (q (w 0x223435250f9841e 0x43ee0c781f0911b 0x283c2fe8e091e15 0x2412704ca3d0eda) (w 0x86c46d50fd820e 0x1f445ed50ff842a 0x42323e8c21d09c6 0x1e40bf51018796))))) (q (q (q (q (w 0x197436b8dfca207 0xaf413351058c0a 0x399c3ac8d4b0e62 0x352e87e88e084cf) (w 0x3e9c66b835b0799 0x170c1338b229f4f 0x30847b342678742 0xe842e18da3038e)) (q (w 0x3afa133c2670f06 0x1c7c5274b238efa 0xbcc17787fa9843 0x25b432a89749b47) (w 0x441e21c83f0a1fb 0xa5681d82951b2d 0x281a81dcd4502c9 0x2902323c6550c8e))) (q (q (w 0x191e3238a050c9e 0x34007800907e9 0x44263848754940b 0x442e4cd864b1329) (w 0xa36146836f151d 0x192e506864b140d 0xca2547c56f0e55 0x17ea6b1c13b1ac6)) (q (w 0x1454593510d89de 0x29b40b24b278236 0x17740a085ef221f 0x1eee3dd87f8a223) (w 0x1502560ce191581 0x10746559113806a 0x1e1c11785fca22b 0x235a88bc9d3147a)))) (q (q (q (w 0x445c30182030a02 0x28f43c385bb0ad2 0x2a7a88bc1f913a6 0xf624d2c72d134a) (w 0x71a876c3d521da 0x35a88cc09b0252 0x79e0c781e71ee2 0x2e0a88dc0bb03e9)) (q (w 0x207288ec6050cbe 0x17144b5428f851e 0xb6414e481d8b66 0x16cc2e2901ea23f) (w 0x3e4466b86d71d6e 0x41cc7c8c72d0e72 0x11fc4d481411256 0x3d54864892aa243))) (q (q (w 0x2a0c7c8827120e6 0x26a489081650f8e 0x268410d866b08fe 0x25944dc89ad0ed2) (w 0x43261b687a69f23 0x19c27090910f99 0x19ac6835091a08e 0x11fc7c889b91352)) (q (w 0xd244dc4d0792ca 0x32aa683c9651a0e 0x79a7c8c60504ba 0xc9a0f3c09b044a) (w 0xdf43fc5121a062 0x126c211512386e2 0x1cb43b68f36a24b 0x449e1768fd09e6f)))))) (q (q (q (q (q (w 0x23fa683c7191a0d 0x259468387191f16 0x46c6594d078e42 0x44a608d89f89967) (w 0xddc19682a107b5 0x44ae2e490ca8543 0xfba73fc2371cfd 0x107420b800d001e)) (q (w 0x3c1f9853ea25b 0x44be00680091b3a 0x29f2898c21b13b1 0x21ca215c0610856) (w 0x7040e3809b0316 0x3a2426e8e148383 0x10ae0a2842a94fb 0x44aa70ac2171ddd))) (q (q (w 0x3a895c72d20e6 0x1dac69a51338326 0x32560a38c949a6b 0xdae1b586b90539) (w 0x41489ac7211211 0x27a2895c7692256 0x172471f87550722 0x1cb43b4912b226a)) (q (w 0x2ff48378d07020a 0x17545f74bfd88fe 0x2ff45f84d079d12 0xcc01680d6a0df) (w 0x40fa89ac4232257 0x168c58d503f8442 0x2e1e8378b86a26f 0x35a837c2f51181)))) (q (q (q (w 0x14242fd5139816a 0x126c260800ca277 0x44fe2118cfca27b 0x104433889ef1d31) (w 0x144c29c49ef8d4e 0x9428a1c5b32283 0x3864861401d803a 0x451638d89b6a187)) (q (w 0x451e46b8067141d 0x1a361cc8a750d19 0x1a3453a86af1b59 0x452639088a88d1b) (w 0x452e4d083791211 0x453614882930799 0x24728a7d0e720ed 0x4bc29f51518da6))) (q (q (w 0x3c004800d07e6 0xc7a8a9c6b3225a 0x455638a853f01d6 0x455e39683cb1d6d) (w 0x1d447308df30a71 0x2a3e33d8a8ea2b3 0x39c22a2c54508ad 0x1e861bc81050f42)) (q (w 0x383480b872f2259 0x16ec1f085fca2b7 0x457e1e28764a2bb 0x44fe2dd8e61227d) (w 0x457a682c5711a09 0x10fc320515f8dba 0x192a8b0c6db04ea 0x39c097464b9d4e))))) (q (w 0x458e26086389d4f 0x2c6468687090665 0xcce33786a71c1a 0x1d54356870b227d) (w 0x34362dd915d1c9a 0x43948aec3e10c05 0x11658eaa 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(14,1315106069726666765),(19,7674638256168252850309),(23,8117414157133615939717),(37,1044962122310688903),(40,113260906021007),(47,10330320810210796642311),(49,10330559504839539302405),(53,21763099804354644795244548),(71,67),(74,3166850113202627106908418604445470220431294481),(76,45199187740554295383354310704821764100),(82,65894057934701073666195510),(83,235299515310100),(96,1035945575865442438),(100,702645110458204181),(101,8117288055794293743763),(121,12081062043),(122,117661972979867),(137,207993875794555023565875363844),(152,954848893111279751),(164,212945636025492529259076435972),(165,15089819494548301324294),(173,117658348617879),(174,29319919505397767626555414),(175,9335065929974743187604),(193,2150128559605231334346751075393563),(194,41210733388109899868707539066578862216),(201,1126020867819806867),(205,116010960257179),(209,11806335077677747380245),(210,1085497268072390852),(218,139104395583647),(219,62870636581021727692275848),(221,66800826099900788803485832),(224,36558070220434978329843901458767986772),(235,130869688240410236721250326),(241,62870636590030026458628232),(243,557121078272726585324201902213),(246,57430433512784046031290513),(279,9150310206077084893214),(290,32040223829836485148057604),(291,1932099771183996948),(295,1315079681447600132),(296,1315106069726666756),(307,626466576951970530033482834068),(310,32040297616812779986280454),(326,762601289780547599211818008582),(327,32038858770779428822024222),(330,42540184515161372906286351990369239209),(332,136904701436071),(333,187470759501844),(334,12483674284),(336,96725429056282854917668884),(340,117277168147375130568499204),(342,111225344837124888237309997),(344,71335183677961894102442152),(349,98967322140813),(351,9445872513898734067886),(353,71635791567149200395419796),(358,86440004095051986280595478),(366,105014636109975),(367,113260906135695),(376,11806208974138261053457),(381,106115355779241),(386,72845455265533977341075592),(391,77380587593330981445533873),(392,8892145892378008592529),(405,227799103071321209012989624332),(408,12483715221),(409,77380587629366377950445736),(435,307042076661112988414421516332),(436,124258908332187),(437,42041906555944420478323907749364359325),(452,106115557081245),(461,139102986444957),(468,1135012671898681500),(469,9298023808193663434908),(470,1391681011582509109),(479,106115691282591),(491,2535581005434108737882547497992209),(500,80273342496835),(501,262473514794756239832910438404),(503,108311694327940),(504,109411205955716),(505,116008275722372),(506,124804368744580),(509,13134644787616005333065),(514,1531279404347588613),(515,277331515718200808123054522372),(516,11953940565911115702276),(519,70125667467949770584162437),(527,1026937276964864197),(528,954875284611965060),(529,1026932878649892996),(530,1026937276964839556),(533,3468379739159299039239),(534,12027736550504854511622),(542,968389382498336903),(545,963883583378350214),(546,1035941177416278150),(547,1080995317645164718),(551,1265562078530797588),(554,99135754586077220420763656),(571,15053020595190753755202),(573,112709740839044),(575,712789),(576,113809252466820),(578,120406322233476),(579,77380587593325485431103688),(581,99135754550044025355288644),(597,16644751528),(605,13577312604388730724423),(626,277323052425788736680382013444),(646,1080987069898621072),(647,8412688192242479177875),(654,2398355985748044677140),(660,3394583752918306299924),(667,125359158239381),(674,257515709381291294091886379016),(699,8892344063958369771673),(710,1040455223679312073),(744,1135030266232471708),(746,3088737),(752,12913148744694349021214),(771,1040449724912705683),(779,13134550210373489336356),(792,1080995317846433966),(793,1896074823731028036),(794,309519165813126863475016474677),(803,1035953272043544681),(805,1080990367828877417),(808,1080989268317249641),(833,1044962122512515238),(837,1135037413527748780),(838,1139547611097211071),(839,1878047777884643353),(840,8560320698774472663204),(846,4612194975767178092576),(847,14020088501504192389180),(848,1711436584655921197),(849,13429734148748914294828),(850,1648378493358686254),(861,1135039063399366860),(862,1080994217999302828),(863,1135039063399170220),(864,972895730502197383),(866,279808000370424893023302664236),(867,111225344837137533896097839),(869,7674552683927042113669),(879,1013428127551529110),(969,1751936540138848260),(970,7010483411371720622227),(971,1769950938648330244),(972,62870636653085369849487502),(973,4612172464368527114300),(974,1751958533056086060),(975,1823994134176776196),(976,3578961113414436593686),(977,1842008532686258180),(978,1391681011582730300),(979,2213847997219260776468),(980,8449599696438547349637),(981,8560320698774472466596),(982,169335864131637),(983,3547445),(984,15973441695),(985,1319590975911280644),(987,3318025),(989,1211526577771626540),(990,3350797),(991,3350799),(992,3481873),(993,574473698510493251341944684678),(994,1531277205727518788),(997,39881383643390443131807643919503704200),(999,3514649),(1000,4169401060404111065105),(1003,3318043),(1004,27807507699133690547486740),(1005,3514653),(1006,3547421),(1007,3383583),(1008,3514655),(1009,3547423),(1011,3252517),(1013,3350821),(1014,8449599696438547423365),(1015,30830043577577798159613956),(1016,12101532538946816909380),(1017,14352044320389790793794),(1018,1783483730447679532),(1019,14794766178158820032578),(1020,1819512527466643500),(1021,1842030525603495980),(1023,18610672720312785016853349397329739785),(1025,207261498900500),(1026,562996686692261908),(1029,9445818464106941358256),(1030,16711360564),(1033,3547447),(1035,307041168527758110209454997532),(1038,9335169515514951745656),(1039,3350847),(1040,954875284611965093),(1046,3547457),(1047,3252551),(1049,132504104460445),(1050,1878069770868924493),(1052,3285359),(1055,12138466567739165966416),(1056,3481929),(1057,3514697),(1058,14942340130748496445506),(1059,262472003637517751443241058334),(1060,123159664394295),(1061,3318109),(1062,80273342496875),(1063,92368775725188),(1064,9187519004480523280552),(1065,563009333223923780),(1066,3449113),(1068,414377898989232148),(1070,1134992872366907445),(1071,12876304794493026664514),(1072,1026940575633997924),(1073,9298023808193998979227),(1075,900800198816596040),(1076,4868332964281059952614886513688712),(1080,29319845686888028388589600),(1081,954843394345042004),(1083,1878060425221546052),(1084,71637415024765417651994760),(1085,3481957),(1089,4219216619733235869011128433573952),(1091,864771401797632064),(1092,1134987379439861884),(1094,33551602663459632861003820),(1097,3481969),(1098,1080944183911415920),(1101,981902380337037398),(1103,309521583554013555853260726297),(1104,123709488275606),(1108,80273342496822),(1109,1035947774888738918),(1110,111225344864159682556985361),(1111,99136086640974748803276808),(1116,684627416702812184),(1118,725163654659670032),(1119,76472823227379098217324640),(1124,8892362086054467592393),(1135,9335137996365679403184),(1140,1062977070777794597),(1141,1008886589873487968),(1149,981897982155882520),(1158,70126220906302428560302216),(1159,8892362091552025682056),(1166,16980582638),(1170,77380587521266241387331744),(1175,11806353092076257116189),(1176,689133764974657566),(1177,900806791725064255),(1186,1139534415213011092),(1187,5111721883152247919017174500581509),(1188,138554573168781),(1189,4612122914324513988628),(1190,810728206269186100),(1191,1013428127148531847),(1192,139103590424767),(1193,1139543212447031489),(1194,1031445275377049801),(1195,1031441426146336915),(1196,1085491220020134095),(1197,9187518998432538239112),(1198,9445872495206566863053),(1199,8523364128893101547655),(1200,111225787599526599590420497),(1204,9445818460806795878576),(1205,1117012568181407864),(1213,1035941177416278159),(1220,3136239255646682480669),(1228,563009331076177940),(1233,120411020517526),(1234,140754468700333),(1242,10330424396850718212115),(1247,77380587633869427754893516),(1255,981897982156210240),(1259,8486475169637500305608),(1260,4464580475937247166496),(1262,139104932700348),(1264,1153016073345556630),(1265,8449599694788474871961),(1266,9445818463007362384041),(1267,9187519006129790722216),(1268,1153060605714186398),(1269,1441187618040832017),(1270,1080989263015518262),(1271,76473450452711899523522708),(1272,1026930674324283446),(1273,70126147164355531113824388),(1274,810733703222796349),(1276,1116972980930379896),(1277,70126147096801536703266948),(1278,9445818456959310561487),(1282,124809201172684),(1285,29319845709414272392757277),(1294,981901280825409620),(1302,257520848090832965900827885576),(1308,1008926177124515936),(1313,309519165702428384634584989728),(1317,15089914069593136472110),(1322,1080983771162443888),(1324,896304297448521863),(1326,3579051200252807127069),(1330,11806208974138932191261),(1331,1080990362527146038),(1332,16845750444),(1333,5132068674705623946038599567777845),(1334,2892057),(1335,6383316631413488566420),(1336,563009333223923732),(1337,99136086627470547662479430),(1338,12953575596),(1339,8302025743848535761056),(1340,3416421),(1341,34156213174255431426113604),(1342,4464621025928227135520),(1343,12618009843414641926169),(1344,1387155418501259289),(1345,3383639),(1346,3383607),(1347,1265545583842869270),(1348,3416445),(1349,37783101264009320020279328),(1350,4612172460519766851616),(1351,1153058409979486409),(1352,131401304367238),(1353,1135044006637436952),(1354,17181819091),(1355,136905372655817),(1356,837758051981418645),(1357,544759509646406076895413289100),(1358,68725181423645),(1359,140754468831452),(1360,972895731106177177),(1361,6936791021115222950025),(1362,703187724824897537175839735820),(1363,42540427933789595742189732397735125202),(1364,7969952822025367224453),(1365,7969952822025367494789),(1366,37783101322573159686963280),(1367,1387141674135953433),(1368,1387144422915022873),(1369,126456656355462),(1370,10268639296),(1371,139104932954332),(1372,8707854093673298853940),(1373,8744567407048492089396),(1374,8006697641899207491636),(1375,977347096280104984),(1376,139103724863681),(1377,66498890018099884953894996),(1378,3121473),(1379,37783101282028116039344153),(1380,141303955292224),(1381,139103321833629),(1382,139102986444981),(1383,720663361554112654),(1384,10268639284),(1385,139104932921560),(1386,67707815450371407647342664),(1387,169882935853116),(1388,117661971939383),(1389,15348127970173423058976),(1390,118761685950614),(1391,186926976696405),(1392,4169401061503622692881),(1393,968384431072067719),(1394,141295566651456),(1395,3416405),(1396,1139547611097399497),(1397,8707894651363880632489),(1398,4295409688),(1399,415995005476271820456661164097),(1400,8560329705974398525606),(1401,3514721),(1402,2892097),(1403,2629941),(1404,229251731456020),(1405,72845344589573134576918664),(1406,8053587992),(1407,3449173),(1408,1139547610493493464),(1409,8302007727800893153481),(1410,140754468831420),(1411,972895730502148231),(1412,563003284097843229),(1413,139103321948317),(1414,19647258425745441542086678),(1415,348489191385925354324619846342153684394153),(1416,8117540287063462060180),(1417,5866771765253798805646),(1418,1441256895997812768),(1419,8302025743848468701344),(1420,9445872508951536042172),(1421,262470492037476332793191841836),(1422,2398355985748044578848),(1423,968384434159108228),(1424,1013430876867567764),(1425,1139547611097522392),(1426,65287861030954679275782280),(1427,1139529467276009619),(1428,41210530509533317509903960959219826808),(1429,10268098612),(1430,8560262140434176327816),(1431,3416373),(1432,136349710483510),(1433,9445872508949925167261),(1434,1711436585461653596),(1435,2793781),(1436,382843355278901268),(1437,977391630326628438),(1438,2924885),(1439,7969952819276588228755),(1440,229253879201812),(1441,2398346974700163596320),(1442,29319845709414273399390228),(1443,3514709),(1444,4464580475937112850464),(1445,3088725),(1446,1139531666702352538),(1447,9445872500154570506445),(1448,139103322153148),(1449,1121523316177813670),(1450,19647258394216945212899348),(1451,972895731307806868),(1452,209460992057364),(1453,1711436585461260333),(1454,563000534983155732),(1455,563003283292266521),(1456,4612100382582011887636),(1457,1017935026519163058),(1458,11806479192864883712025),(1459,7969952819276588228756),(1460,176475643224084),(1461,7084252354570109820981),(1462,136903560208470),(1463,208922041360444),(1464,4612194980716792684617),(1465,37783101282028116576018457),(1466,66497856833787026402869393),(1467,1711436585461653564),(1468,8523413684433733386406),(1469,120411020517574),(1470,4612100385331395133472),(1471,972895730300788883),(1472,1878069771674361916),(1473,8560320698775009566884),(1474,1017933926403367090),(1475,1139537711398584407),(1476,57429658713499204602544152),(1477,77380144826437215941165225),(1478,1157562005512847512),(1479,711652310518341665),(1480,66497856833789775383339156),(1481,117659824218164),(1482,3449161),(1483,5030552625516973389041000359534712),(1484,257520848090832965900962103304),(1485,17181941998),(1486,76171182117838041390874820),(1487,99136086640987943144570948),(1488,139100905971886),(1489,229256563753020),(1490,194072191664188),(1491,4612122918174146920480),(1492,623994323909329235074650570885),(1493,229256563884092),(1494,77380587570812985120686244),(1495,32644834507269867032854596),(1496,1589806406750928928),(1497,1139534965237235890),(1498,1139531116677685405),(1499,9335097462319832735945),(1500,9335097462319832735908),(1501,1139534964633067667),(1502,139100905914525),(1503,139104932913359),(1504,14610298737421724516418),(1505,563009332753899549),(1506,37782916796576829731733536),(1507,37783101282034714921213984),(1508,207264116547652),(1509,563000536661000252),(1510,29319919527907518889558048),(1511,14362771508),(1512,8412616123095850721344),(1513,136900539580470),(1514,16710631478),(1515,136903560536150),(1516,176480005750844),(1517,11806425167262682431505),(1518,9445818456959042052256),(1519,1080989263283986486),(1520,4612100385331395076128),(1521,4612172442924828983328),(1522,9445746396066468855965),(1523,2398355985748044546068),(1524,4612122919274463854624),(1525,9445818464106941382829),(1526,12987016787981905764384),(1527,106389641527147772022104089),(1528,12080308276),(1529,1391662868097171476),(1530,139104396026076),(1531,3394583733124747935764),(1532,1153058409375523029),(1533,9445872513900143747260),(1534,9335092916379678318617),(1535,3547417),(1536,1121528813937500361),(1537,6383334645262242160775),(1538,810733700538114069),(1539,3121493),(1540,756690505009897493),(1541,574473397570256365454703108116),(1542,4612100396326712680473),(1543,563009333559468052),(1544,563000536660934676),(1545,118211795820679),(1546,4612122914324849532953),(1547,1787965337157812228),(1548,1873515038850056200),(1549,1044961022799282245),(1550,71333560125763489279221905),(1551,208923115102300),(1552,136354877866039),(1553,842261101920100502),(1554,1017933926738911410),(1555,8412616116498780954676),(1556,563000535318700052),(1557,141303955292272),(1558,1026930671908069430),(1559,1441249191900200992),(1560,5571331088157394542612),(1561,1531305793096949828),(1562,7969952822025031950489),(1563,1040433780048076967),(1564,1531279404348022804),(1565,66497856896837421320347788),(1566,1387155418031357977),(1567,136904500060260),(1568,136902151143476),(1569,257520848017045989605989679112),(1570,279807698323500492044639010848),(1571,229254349103124),(1572,1153060609002299549),(1573,34155733486841473699938324),(1574,34156139369260889183625233),(1575,103915996954781),(1576,1445724207111176252),(1577,279804977834523939713378205728),(1578,138555176222772),(1579,9224362949183414722717),(1580,990912328638914717),(1581,279803768724205352552310767636),(1582,2531609),(1583,900799097895395409),(1584,66497856775238581711151237),(1585,1265547233580154912),(1586,756683907134595081),(1587,1265564827779727392),(1588,29319845686869884097691656),(1589,9335097462319832473764),(1590,186930197864468),(1591,864776896871931929),(1592,1531277205324800068),(1593,138555176222784),(1594,1040457421494231175),(1595,16913186940),(1596,34154847921514998585786385),(1597,12987070831177568067609),(1598,3579051200253008257049),(1599,136903559659584),(1600,154487558414356),(1601,15973703870),(1602,616558821707591674436558168089),(1603,1445673074249875476),(1604,19647332181193240051105812),(1605,1376343),(1606,702614874425565238),(1607,140754468847806),(1608,57729344125858038400942105),(1609,140753462124734),(1610,86867257270295),(1611,111527576292024697709862929),(1612,309519165702320285048851537928),(1613,10330505461644010881029),(1614,74962108724252676436459620),(1615,15973769406),(1616,8560262138234817019985),(1617,70126220906302428157116551),(1618,229252201357332),(1619,1753256),(1620,14362673207),(1621,8560320698775009263749),(1622,19647258394216945212899336),(1623,37783101264017566357487648),(1624,10330415389651463372805),(1625,66498779238544706425299091),(1626,1711436585125814325),(1627,7047444454062500708488),(1628,72846082459336082153635976),(1629,9150666049822886010953),(1630,139101174472878),(1631,1071984270167023814),(1632,70126147164342885991891080),(1633,1134992872366907446),(1634,1139547610426384585),(1635,140749166706847),(1636,9298185943824139460677),(1637,1085494517682479270),(1638,13134590744420476887108),(1639,102762421323924269040902169),(1640,99136086640987943144554504),(1641,15385724105081305604164),(1642,3579051193653321211912),(1643,17181941950),(1644,106115355779217),(1645,14647012062339038109700),(1646,123314603042287727034376258),(1647,1130522268155822230),(1648,12986944727639021322271),(1649,815247201609703581),(1650,7932901679850289528979),(1651,968373436358566035),(1652,9150454357554480742416),(1653,1531277205324406809),(1654,106115690315806),(1655,12986944727088862855199),(1656,10330559504839942021139),(1657,1080994217999442092),(1658,27808430045344575414018068),(1659,7932955723595909308551),(1660,16980123807),(1661,725166955476254736),(1662,9335065929974743187652),(1663,65289669037080275546341511),(1664,1153060609606656188),(1665,972895731106570441),(1666,9335011883480142913689),(1667,36574175444402937182822425),(1668,8117540287063797440645),(1669,14942159953224739758086),(1670,5192923329040899391457292327649473),(1671,62870636594536924620849285),(1672,62871559003799854209179781),(1673,16980123838),(1674,7464543298107294409687738402742352),(1675,911201249501394458749705191504),(1676,53199119357155448965939336),(1677,9335178533710396661980),(1678,12987016787981905797152),(1679,1117003217701371920),(1680,869283249304879120),(1681,11806479192865823432736),(1682,12987070831176964505632),(1683,8117535783463566090397),(1684,9150553421901131186296),(1685,1040450275608019076),(1686,299484210213223333887750577621363996172296),(1687,1040450275608510665),(1688,118211795820694),(1689,16980517102),(1690,16980517095),(1691,16980517054),(1692,1396146124343336982),(1693,208915598762076),(1694,940931148534558564588571697184),(1695,1878056576125411405),(1696,1711436584052072507),(1697,9335047910077265846336),(1698,3088665),(1699,9445818460808339390640),(1700,168797668150216573936684183442075429158916),(1701,756690509506453525),(1702,86441664311034065799340054),(1703,8781695141208057897161),(1704,1085494518957662409),(1705,990910129817288852),(1706,108312969494662),(1707,881451090740431394915691765796),(1708,11806479192865621934111),(1709,99135754568056224505602065),(1710,76171551124778208997146814),(1711,990910129816895557),(1712,1040449725718405270),(1713,26296092093637178211598355),(1714,544997683828957251),(1715,1085495069048881318),(1716,8117535783463230546077),(1717,118761685827607),(1718,623989487689483388551901184148),(1719,139104395993295),(1720,72845418376549429549342860),(1721,76472970796814341418229908),(1722,8043748802220925706372),(1723,72846304040972138493558980),(1724,136903627808966),(1725,9150490364358582894712),(1726,118211795796118),(1727,19647332235236435579551764),(1728,9335169515514481582200),(1729,9335115471767049961629),(1730,257515709381282286892631638024),(1731,140753461846175),(1732,1153040266292764879),(1733,127008023158985),(1734,5030428807029197617490431284813844),(1735,9150670547930928717944),(1736,68916741670855888258367620),(1737,123314344747336099095494722),(1738,62870009391721022342922376),(1739,8560329705972452130985),(1740,11437274089914821238809),(1741,7969961829221736317074),(1742,8412697195593711812805),(1743,136905372786785),(1744,140753663000735),(1745,15089945617330784911409),(1746,4612172442925433061408),(1747,19647073881740212246355976),(1748,1121517267924459668),(1749,1121528813937418453),(1750,139104932954300),(1751,16980582590),(1752,1387164214124249093),(1753,111225787599528250737033264),(1754,8855446076609772716231),(1755,29319587319862861882433561),(1756,12987070831177568362525),(1757,118211593429015),(1758,29319919473846178935898120),(1759,8560329699925943435414),(1760,1134960438653132854),(1761,8523368657784918950023),(1762,1878069770600489028),(1763,959366236432547868),(1764,10330415389101976133654),(1765,959376134184804486),(1766,968391031363379333),(1767,8560262140434175893637),(1768,8560329705973257404550),(1769,4868352776762445137906007257776264),(1770,15436906723),(1771,8560262142083443769477),(1772,7969952822025031950483),(1773,1080995317645164735),(1774,1153060608935772366),(1775,16980492513),(1776,118211661054084),(1777,1153060609002741965),(1778,62870636662092569238446220),(1779,1153060609606852801),(1780,53198639737299335484866695),(1781,136905372795096),(1782,7895918079571503816727),(1783,15053002578593220976646),(1784,871608923411475773052359835680),(1785,1067478469435760772),(1786,54504960150234700186573878032471719961),(1787,12986944721041146249247),(1788,1873515038850072596),(1789,12544240884268098854917),(1790,1121527164670107874),(1791,1076486768202145926),(1792,1076488417469587590),(1793,557138307531939158265110757527),(1794,981886983952621719),(1795,12986944728737324933137),(1796,76473708648551343733866568),(1797,9335065929974743072916),(1798,9445872513900143747292),(1799,15680241429891399876688),(1800,37782658519637950900740149),(1801,9445858993752661090438),(1802,10330505479785952755729),(1803,1878069769794920477),(1804,139103724642493),(1805,1589824000480419869),(1806,111225344855152483302383633),(1807,15436415031),(1808,7785431306752970793092),(1809,118761685434515),(1810,229256563884124),(1811,16644374583),(1812,309519165960682801665646264337),(1813,62870636653085369849487496),(1814,8892375604550803300525),(1815,1878056576125411401),(1816,9187550532977523703905),(1817,1062977070912282788),(1818,1535784654316535844),(1819,1121526065091354820),(1820,837764099362398351),(1821,972895731307823254),(1822,1121515618656649288),(1823,139102516682909),(1824,1121527164602982497),(1825,75264192600710592740270276),(1826,990910679707459780),(1827,136903627808918),(1828,8449622216635707965641),(1829,99136086640974748669124625),(1830,9445872506202488479932),(1831,77380144848956865694474416),(1832,12544240884268099248148),(1833,13134590746619634556964),(1834,114859759342597481028755488),(1835,1121528813467541664),(1836,9445818456958974894240),(1837,1531276106215890964),(1838,1126026915805282482),(1839,1153058409375604949),(1840,990910679573217413),(1841,4612172460519766794272),(1842,71335183677961894102401192),(1843,1153060607526084765),(1844,27808430103891370167156756),(1845,3579051193653321211926),(1846,12986944727638283100185),(1847,65287861030954679141466247),(1848,10330613566177009647636),(1849,11806208971389683367967),(1850,15089819494550180372486),(1851,810733705034899477),(1852,9445818456959310553289),(1853,8117540287063193264261),(1854,1139528917520589001),(1855,9335137992517052768401),(1856,139104932454559),(1857,1085494518957596873),(1858,1044962122311262409),(1859,140754267545831),(1860,206716307120201),(1861,118211795476633),(1862,4462669916623847844076646281920645),(1863,140753663287486),(1864,1139534415481462938),(1865,69218973103236599478550661),(1866,1387155418836803613),(1867,981889732597473426),(1868,8449581680390569533588),(1869,70126220906306276448305288),(1870,9335178530960543547549),(1871,1153060606586691772),(1872,17614238560735380151456110419145769004),(1873,139103322136766),(1874,1013429776953188487),(1875,6641530511650326749316),(1876,9445746394416597434513),(1877,136905372664009),(1878,9335174015816044224660),(1879,1153058409308422345),(1880,972894631594926228),(1881,237502900961340),(1882,65289927286993155009855620),(1883,9445872513898734149806),(1884,1040450275608510671),(1885,8560068465856640852101),(1886,995412079304810661),(1887,1153058409979633880),(1888,1153058409308528856),(1889,9445746396615688069277),(1890,8302007727800557535380),(1891,136904768757976),(1892,1878069770264682541),(1893,118761685926023),(1894,1080994217999245484),(1895,972895730904850567),(1896,11806353092075787255839),(1897,136903627808903),(1898,11363757346092111798297),(1899,131957436235919),(1900,1135012671898681519),(1901,591805464999363113124680237190),(1902,576945348160505239364827390100),(1903,968389381894430855),(1904,1121528813937500375),(1905,309519165702428384634585186336),(1906,9335137996365948010660),(1907,972895731106242695),(1908,9445746396616224661661),(1909,1130524467044843668),(1910,9335137999112780685444),(1911,10330505461644010897425),(1912,1153058959668330702),(1913,1139528917520195737),(1914,1387177408263856148),(1915,72846340893922941463986312),(1916,70126220906298579530875015),(1917,138003206561927),(1918,11806208974138932191257),(1919,1085494519158989001),(1920,990910679572709523),(1921,77380144857966262831538351),(1922,136354877866071),(1923,8449581680389965119635),(1924,1040457421158686884),(1925,9335169517714511872120),(1926,16644882519),(1927,120960977617050),(1928,140751515803838),(1929,1153060608667254995),(1930,120410953269398),(1931,8781695141207319584934),(1932,61151627840759837748313717404443615249),(1933,111225344864159680946511889),(1934,1135039063399170237),(1935,120411020517511),(1936,1531292598890307652),(1937,9335097462319832539309),(1938,1031442526463664276),(1939,8560320691628049768612),(1940,126458870366263),(1941,1071983720276877513),(1942,70126147164364328548991125),(1943,1071974922103275670),(1944,1531292599292960788),(1945,12986944727637813633041),(1946,10330307299411780313096),(1947,139103724904668),(1948,616563963369094323334083297414),(1949,1585388571379499040),(1950,8449599694789079015572),(1951,8560329705973458739335),(1952,1121523864859910337),(1953,71637415074307212777652360),(1954,136905372786914),(1955,1153058409174278345),(1956,238048294379556),(1957,131957302001805),(1958,12987016787981436035104),(1959,981897982156111924),(1960,62870599741582824055120008),(1961,16912449657),(1962,1044962120431952038),(1963,136905372663977),(1964,1157556511042060466),(1965,1080943081916342345),(1966,1753209),(1967,137454457053343),(1968,16644751480),(1969,2031830),(1970,123159664599136),(1971,9335178530961348853917),(1972,9445818456958303469725),(1973,1139534415213011140),(1974,118761685328007),(1975,1040451924943102153),(1976,1013429776952729733),(1977,77380587633869427217891501),(1978,1022438075987951764),(1979,10330469432297236119560),(1980,1585320401457225760),(1981,1139547611097530584),(1982,977398225181523992),(1983,1121515609998917656),(1984,9150292209824074612856),(1985,70125667490465569496432773),(1986,262463237744553761983627837444),(1987,1747451633954234372),(1988,25692072022796618007052313),(1989,136900539498520),(1990,136347495350296),(1991,8892402627796626940069),(1992,8560329707623531487365),(1993,111225344864159682557190192),(1994,262470492037476332790507159556),(1995,9335047910074916995096),(1996,10201538584),(1997,16644243480),(1998,633901773380077451713015414940),(1999,7822122094977765023765),(2000,954848886466486293),(2001,8744747577974843482260),(2002,7969961801733610045575),(2003,77380587372632608599163036),(2004,8560329705974398263431),(2005,119687567288493311217205314),(2006,1067476821242126496),(2007,990909029500002437),(2008,66498890031625530464845957),(2009,8117526774614708363397),(2010,584377824689863854081204355269),(2011,963883583378350217),(2012,132506655170726),(2013,8707903660214080315556),(2014,1071984270166999175),(2015,1040449725516734599),(2016,10330316306611035054088),(2017,1531332181376016404),(2018,1062977070778040357),(2019,896324638145159302),(2020,534850246823776878918754173062),(2021,1139534415213011077),(2022,1315079681447600149),(2023,20771337592410081520240230993746149422),(2024,11806353092076257017881),(2025,1711436585126027349),(2026,972895730300870809),(2027,1035941177416278183),(2028,9335083938325132976273),(2029,7047219245488460496928),(2030,125732454640981838817402905),(2031,17614096554156082120614521895129235460),(2032,8302003224201131188381),(2033,8302025743298780012704),(2034,8302025743848065728657),(2035,1711436585126060123),(2036,8276094665860639745236720700375072),(2037,15089828501747556081668),(2038,1711436585125765173),(2039,11806425149670295044141),(2040,11806479219254303899693),(2041,96718677692073663508422681),(2042,111225344864159682288812109),(2043,119989097659022580941733892),(2044,12986944723789992796192),(2045,274854728760860953956114251806),(2046,4103490942106211058262652449132422841909133342),(2047,12101951378661038481481),(2048,1950105372258115613),(2049,119989023840511190087385094),(2050,16980385982),(2051,111230030337156604477898832),(2052,990898029215531060),(2053,111225344855152482161532945),(2054,1711436585125814331),(2055,59847953106111429574983815),(2056,132506655170758),(2057,9335137994714801275044),(2058,14610298723676822274079),(2059,77380587593330983257538729),(2060,139103724904623),(2061,14905446628856175190060),(2062,626467786025566774630070681732),(2063,119860593524790),(2064,17181819107),(2065,1085493419445690537),(2066,119860593524904),(2067,12819202207),(2068,684593876228808725),(2069,810731501515096085),(2070,59243416400319521383055493),(2071,14020088505352482988085),(2072,14905446628856040955950),(2073,8264952076524132671509),(2074,1040457421158785193),(2075,52896740328292604724740232),(2076,53199193144132843315757192),(2077,1697874653382623252),(2078,783720903834050715),(2079,76472675441731484377055377),(2080,17614096554156082120668585983861948447),(2081,140754267267271),(2082,9445858992104333172870),(2083,10330505479785952739345),(2084,59848285192545700758487175),(2085,981897982155915292),(2086,9445818456959310487712),(2087,9335178522163913654445),(2088,126454038732824),(2089,126455917502516),(2090,9150287705672744869909),(2091,76171182104311845520310405),(2092,5111761501465224958596606862622853),(2093,309519165702374330993159118865),(2094,56825896815999337094086789),(2095,9335097462319832473769),(2096,8892375605650314879142),(2097,9150598491985956544632),(2098,9150598490336890331256),(2099,27808430090378922017603604),(2100,5030423864941480082096185101459478),(2101,9335137994716478775460),(2102,9445872502353861918877),(2103,756683909819277361),(2104,1121523315976298665),(2105,1153060608331341983),(2106,3023169),(2107,9335174029560946065580),(2108,66499000473372251483439244),(2109,1884247),(2110,37782510914131023553019924),(2111,6678392464703473762332),(2112,1013431426018943123),(2113,1661864000788758560),(2114,11342110772),(2115,1531270603892400133),(2116,34154847921516098097430545),(2117,11806425149670294937632),(2118,137452846563503),(2119,5111761501465225093730987721425028),(2120,279805883643345844957060694033),(2121,77380439974340744818532511),(2122,139103724904655),(2123,99517816225964),(2124,136905372786917),(2125,72846340961487380228178089),(2126,76473819441645366543745193),(2127,4612172453920750608413),(2128,10330505457795518857223),(2129,574473699433001609407595872390),(2130,75566719199002082642485398),(2131,1062975419631083653),(2132,1153060608197173407),(2133,1121524411662123080),(2134,125732454658992389506015302),(2135,1535774206540029981),(2136,8560320698774204096645),(2137,1387199400644091929),(2138,2535563671855448907461402672087084),(2139,12987016787981905371153),(2140,1121515610669908022),(2141,2150098845719631791801134055735300),(2142,9445854485755523760281),(2143,77380144799410672119685280),(2144,851279296895164548),(2145,1153060609002889409),(2146,837764099362381959),(2147,9150287688079015387221),(2148,6973107968236325093396),(2149,9445872513898734010525),(2150,8560329705973257265287),(2151,77380587593332631719747760),(2152,1040457421494231173),(2153,8560329705973257404563),(2154,1026919682362613909),(2155,981897982156275784),(2156,140754468774081),(2157,77380587588807585776345142),(2158,71636566447463096423882820),(2159,76473745654667421163258044),(2160,1085497268072390820),(2161,9445872513899338244253),(2162,77380587633869427754893521),(2163,7084410015749225414812),(2164,77380587498742194661343389),(2165,42041541452770861791971978035911262340),(2166,1000352269977598010409617891360),(2167,140752992231631),(2168,9445872513899808006341),(2169,12544276920213017632788),(2170,1139540463332327612),(2171,1013429776953188485),(2172,10330469431197724491796),(2173,8080529676185585819798),(2174,1026930677478531177),(2175,702645111263600673),(2176,137452846440607),(2177,65287897906426778783719557),(2178,136904701681871),(2179,1040442028197036164),(2180,1153060608063275196),(2181,8855473082259047522356),(2182,8302025743848468381841),(2183,1589788262325731348),(2184,29319661219429147404869652),(2185,8117540287062857785477),(2186,70126147164368727669645445),(2187,5132063712366074191956375471661081),(2188,66498779238544706290983045),(2189,7637807818416556523665),(2190,1040457422299799716),(2191,105015844151468),(2192,122112871452844249915441172),(2193,14905446628856040898589),(2194,1026935627428962436),(2195,96717644530288697423372305),(2196,74961259836229473207877752),(2197,7674732831760427630725),(2198,1031444175731146949),(2199,564567156877952006079993413780),(2200,36573843402994766265679897),(2201,9224362942036186472595),(2202,564563529583925776382690467982),(2203,17614238568165740544017971682778382365),(2204,62870046294216368882516103),(2205,4868335444392969322969178897121424),(2206,1076480171736342663),(2207,626466576952128180762808254664),(2208,990912329042010308),(2209,1139531116745236676),(2210,16107118704),(2211,9150485859658302169097),(2212,80273342496855),(2213,864776894456184885),(2214,105565935476894),(2215,5132066196407398493607060273725596),(2216,139104932995279),(2217,42041642864817066882996140408101372056),(2218,619038332069025138612641415348),(2219,1153060607593275551),(2220,5192923331760982463072209833967816),(2221,633901773564567414846898421929),(2222,77379554481080115716956349),(2223,140751381471407),(2224,1040455772629491847),(2225,8560329705973995921606),(2226,5192923331761425220963724154306753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e44ae915d1d3d 0x34348b2870b227e 0x3c4c67e4d0d8b76 0x3a7e2dd912d22a6) (w 0x1c2c871800d07e5 0x3a7c67e8b270fda 0x25da593c5bb225a 0x25de4be896d0c9a)) (q (w 0x27444e0864d1395 0x3c4e02981f49d3f 0x44fe26b85a30be1 0x1c241cc83951cc9) (w 0xe563538e0d1632 0x454e20885710a71 0x11b28aec5711d31 0xbcc80d51658866))) (q (q (w 0x35ca8b3c3db07aa 0x16aa6b9c5c90256 0x1c3c315485f90be 0x448c1da908aa2d3) (w 0x45b6422916ba2ce 0x15c4045867908e1 0x1a24803516f8822 0x448c8b350078d0e)) (q (w 0x361e3b78d86a247 0x24322eac5d50e49 0x1c3c5db490d89d6 0x21148189166a2e3) (w 0x45d61bc89d8a2e7 0x4248bbc0fd0f45 0x19e4208846aa2f3 0x45f633c8b82a2f7)))) (q (q (q (w 0x255c208910708d9 0x441e7c885710116 0x45fe4db8657134d 0x460624f849b0c49) (w 0x45c468251838a0e 0x11b425f80c1001a 0x15c4045916f2286 0x241f94d058822)) (q (w 0x4616074812ea2e3 0x3a8a8c3c12313f5 0x3162751c76d22ae 0x13423351578a26) (w 0x13d4004404d88e2 0x83c8ba518989d2 0x3f9611b8fe4a2eb 0x3cfe387866d1e7d))) (q (q (w 0x326e6858c9b0f3d 0x1ff28c5c2db0515 0x37128c6c2f90f3a 0x162c2e6518f87fa) (w 0x71c0de849d0be6 0x15742a5519181be 0x10d4336863ca327 0x294c26e9006a32b)) (q (w 0x465e2af8ec6a00f 0x167432684dd1559 0x1da43b88a5b14a6 0x152a529c6890d0e) (w 0x2732556c5110aaa 0x32fa4e6c997196a 0x7440b24cbf8d9e 0x375c1f741cb8396))))) (q (q (q (q (w 0x4666086816483a3 0x17b28cdc6690c71 0x1dcc4b9519d8bbe 0x461c29c519f869a) (w 0xedc58451878a82 0xd3448289272343 0x467c1a689651302 0x126624c8096a33f)) (q (w 0x17ba8d1c4930d45 0x169477151a5843a 0x18e402c8276a34f 0x1db46ee51a98c76) (w 0xd740d68198a357 0x6663aa81dd01de 0x11f424184870a11 0x13fc72490e4a35b))) (q (q (w 0x46b62d7872f235a 0x66674881991345 0x28848d6c5132359 0x142437c8f7aa35f) (w 0x46ce83a86eaa363 0x46c427f8f4721c9 0x16bc3a8847d0906 0x7843b151b18e5e)) (q (w 0x46d639785af0bfa 0x1cbc8da8ea30b1d 0x1cbc0cc4ea38b5e 0x28a28dac5af0bfa) (w 0x6647ae51b78e2e 0x6662d785fd0e5e 0x3bc28d8c5052361 0xb048d886bd1d82)))) (q (q (q (w 0x46d451887550ea2 0x17e4397847d0906 0x6660cc847f0b5e 0x284a35ecb6d1461) (w 0x46c68d68b6d8e32 0x16bc2fc85fd0476 0x271211dd1b50332 0xe3c54c51b98e32)) (q (w 0x144c0af898f0b1e 0x46ee2d7872f0e32 0x195c4ec83af19ad 0xdb48dd89ff143e) (w 0x46e4282872f0eaa 0x7e475191b1047e 0x46d42d785fd0bf2 0x46142c745058332))) (q (q (w 0x2db4289815f1cc2 0x46c411b85050642 0x17f42fc872f0476 0x8ee8da81990b5e) (w 0x57c2c7835d1531 0x14162d7872f0a26 0x1be4872867712dd 0x28843a885f90e56)) (q (w 0x1cbc11d87550a0a 0x66475185af0bfa 0x90456183a48477 0x3dcc3aa850107c2) (w 0x13fc39785af08fa 0x141638d89a8874b 0x163c1ae81ad074a 0x14048d68ea30bfa)))))) (q (q (q (q (q (w 0x1d542fc823b0332 0x46ba0d6c72f0b5e 0x145c7a38a130e32 0x46b439790e5035a) (w 0x17e411d84ff0a02 0x115a0ccc1990b5e 0x2ffc42181691b76 0x1e8a0d6c8a7114a)) (q (w 0x8ee23b8137027a 0x25a1aecb371871 0xe643ac40978f76 0x263a1d2c6af0733) (w 0x184a37cc98d08fe 0x131438147bb87fa 0x2a6623f89708e07 0x25b2561c55d1a05))) (q (q (w 0x35d46bb4b6d98ca 0x2452a88ab07de 0x29562ae800d001e 0x287254cca9912dd) (w 0x19026ddc89b08fe 0x152a751c54b0e1e 0x342224f738e1e 0xd2c7135185897e)) (q (w 0x30844dc51ad92ca 0x46b61a391aca35f 0x56266fccdf0ea1 0x6c29551b1800a) (w 0x21d45ff810b02d6 0x455a8dac86b15ce 0x19e431651578b6a 0x36d48b151b98822)))) (q (q (q (w 0x18e28b1c49b0a0e 0x2aba8ddc6d70876 0x5c0b24aaf870a 0xfc7ca401782d2) (w 0x39546a087f4807f 0x46f638b8a369f2b 0x18e28dfc72d0ead 0x3ee28e0c6050cba)) (q (w 0x14e28e1d01100b2 0x471686b912d0b72 0x2c8284ec6672139 0x1c4c2a54b218256) (w 0xfc41f9854aa38f 0x472e1a4884ea393 0x16944398d690021 0x26a28e6c5910b3a))) (q (q (w 0x18a28e7c9ab08fe 0x137c5cc51d18cba 0x1b1636286e49733 0x7428e9c37b064d) (w 0x181c2b284671dce 0x1c644c741d1886a 0x47563c48ebe9dcf 0x213a4f9c66f13e5)) (q (w 0xdec1e951d78cee 0x2f6634a8bd8a3b3 0x18028edc6a721c1 0x1c6c45451dd8ac2) (w 0x122e248848aa3bf 0x2fea8f0c20b13b1 0x2f9a5fdc72d0ed6 0x132479751e3876e))))) (q (q (q (q (w 0x400a797c1f5098e 0x111455650038202 0x479e25f8444a3cb 0x47722f3c5df0bcd) (w 0x420c7c951dd8ef6 0x1e443968766a107 0x1c7c45451e98eca 0x47b61a1884ea3d7)) (q (w 0x1cf28f7c2191689 0x1a4c39f51f18b2a 0x40ee81d8724a3e7 0x17f28facb2f1b61) (w 0x16b42fe51f7893a 0x479624191e4a3f3 0x47ee17a821707b5 0x152a590c5bd1641))) (q (q (w 0x15847ea51fd8abe 0x48068ef89f8a3ff 0x480e1f883f323fa 0x24c41f983f10aa5) (w 0x28e410d820b11f6 0x11ec24084852406 0xdfc80d49318a86 0x22244549203a2ce)) (q (w 0x20b442683af200a 0x2ffc0b480610f3e 0x3fc0858e89114e 0x195c2a981352076) (w 0x47f44fc919310ce 0x158445c893107e6 0xfc455688732392 0xdcc444520587d2)))) (q (q (q (w 0xbbc1b687f51616 0x48141ec83d505e6 0x2ffc0b48061182e 0x42c453904b105a) (w 0x40ec744810701fe 0x21cc2b086571172 0x472409a886713f2 0x154c8c991fd155a)) (q (w 0xfc424283e9109a 0x24c41f9847b0902 0x158c3408ad287d3 0x40ec09a8552909b) (w 0x48163b48bf8a3fb 0x1c5418f836119ad 0x477c4b587690686 0x12041f983f5109e))) (q (q (w 0x481e396848508f6 0x463c43091d71739 0x219c4398bed10d6 0x24c41fa85630ab2) (w 0x1b84242847b0902 0x152c44483ef239a 0xfa451c83f307e2 0x12048ef896b240e)) (q (w 0x21ca433c47b090a 0x159c2ac88b9182a 0xfc4433894d0a96 0x22241f48a3907e6) (w 0x12048ef896b240e 0x1e7a1f4c47b090a 0x14f2433c0ff0216 0x155429c48b98ab2))))))) (q (q (q (q (q (q (w 0xfa48e589ce9263 0x28e623d84850902 0x480241cc83910c9 0x27c0de48659472) (w 0x472e2de85389473 0x121443291491135 0x14fa432c47b0902 0x45262c885a51b8e)) (q (w 0x2e728e6c56f0a71 0xae45c851d78cee 0x42b2315cfa30c56 0x2e1a5c8c4dd231e) (w 0xa5431c50ad869a 0x199c38487330e6a 0xa563bb8e870d9a 0x662900c10d0f4d))) (q (q (w 0xac23552078eda 0x189415e849f04ca 0x48c29e5209973a 0xc9c0888250a417) (w 0x1e5a906c36f064a 0x1dcc774520f81fa 0x44e603891389dd3 0x448a908c2cb0779)) (q (w 0x16842f851239936 0x32fa90ac4d72427 0x3b7429e4cbf8876 0xe431082689dbb) (w 0x398420882688c43 0x43542a052178a72 0x444a310c6210cea 0x10444fd50d58072)))) (q (q (q (w 0x9a490b86212227 0x130c06a4269a1aa 0x435611a862181be 0x485e33786a90c49) (w 0x2c72889d1131d31 0x133c0ae521986f6 0x3d2443f415d8bb6 0x22e243fc6951ca6)) (q (w 0xd445c4e538a22 0x154201cc5110072 0x389444e48b9898a 0x18402281689e93) (w 0x43368668dd0808b 0x486e2e385b50011 0x42fa90ec4230a71 0xe1419650bf8b72))) (q (q (w 0x14546ec521f820a 0x48862b485fa9bb3 0x71a065c21f0195 0xf6a431c1bf10c6) (w 0x3432911c3810426 0x1e242fc4d0d8f0e 0x18148e8522589da 0x489e07e879ea3a3)) (q (w 0x482a914c4351aed 0x1bec238520b8826 0x48b62da853aa457 0x19d474c870f0c51) (w 0x4882917c56f0822 0x47429d52218b7a 0x400443a52318a2a 0x2ba62b18ae8a003))))) (q (q (q (q (w 0x48ce01a80eb07e1 0x48d6107810517cd 0x174a91bc7771a8d 0x267291cc4790906) (w 0x190c370910b15a6 0x2e1c6c5898ea217 0x3b9c55e510ba216 0x147c4c5910b0aae)) (q (w 0x2e1c902898e957b 0x195c326899d132a 0x2255ec643157a 0x32aa6bacd75085e) (w 0x19344c989950c0a 0x3aea773c6430ca6 0x142c35f829104f2 0x190c37085e3157a))) (q (q (w 0x380c4c84279800a 0x19144c990a704f2 0x152c6c58d03132a 0x11c424e834d1c8e) (w 0x262c20986430106 0x156473080391dce 0x105c76242798a22 0x2af633b89628a17)) (q (w 0x3aee27d84ef1e9d 0x3a3623e85c11d19 0x30a762c11f02fd 0x31449114ee785ce) (w 0x43be3b990ee98a3 0x11c2885c6d70c7d 0x4084320523b893a 0x26548568c8aa043)))) (q (q (q (w 0x2fe238ec99f0e3a 0x42b64cf8769157a 0x453c58286f11239 0x3a2c779914d21ce) (w 0x42b44cf876917f2 0x15340aa831e8de3 0x1c548a78361229a 0x19ac8ac8dd50b92)) (q (w 0x1cb41a7884d0cfa 0x15644cf876917f2 0x1bc637890ad0a22 0x340c2a5843b0d09) (w 0x26944ee85b31e9e 0xd243468a7507ba 0x267c3b48bf90de2 0x36bc85685110ab2))) (q (q (w 0x1c744c743dd933e 0x19d456943dd87ba 0x159c1a7468d8ac6 0x1f0a38ec72b0de3) (w 0x3354210805d000a 0x238c30283f70946 0x19dc1a6905f0c5a 0x263487382b312c6)) (q (w 0x1c8c55c819f0d1a 0x267c1ee86f91b5a 0x36ba3e1c99f1b5e 0x267c3e189a592a2) (w 0x3d3c36e891c8f87 0x241c8718bbd0b6e 0x1c8c55c8dad0f86 0x1f0e4cf87690e5a)))))) (q (q (q (q (q (w 0x2654437864d1c1d 0x16dc7a791050be2 0x13743b4906d0b22 0x161c72e8dda9573) (w 0x2ae475b85cf0906 0x331c1b089290416 0x1b0c1728985053a 0x1ad46d7891d12a2)) (q (w 0x1a4c3538abb0d66 0x262c30487690e5a 0xf7437c868d0bc6 0xb9414e468d933e) (w 0xae46d7891d06b6 0x267c3468dad0f86 0x254433b834e8d1b 0x26444069005232e))) (q (q (w 0x267c1ee86f90d1a 0x1f0e0f286008d1b 0x453c26088b9229a 0x19ac33e8acb2356) (w 0x377c8cb834f05ca 0x1be43b4855f101a 0x2ae6346899f07ba 0x2ef42c88cd31fb9)) (q (w 0x2aee3b4872d1d6e 0xa5e14b8e8113d1 0xa5a4f4c71f1329 0x241a14bc99f0ed2) (w 0x266c26e8abb18fa 0x262c1a688e3130a 0x2134346898d184e 0x26441ee899f0df2)))) (q (q (q (w 0x45447a74abb9572 0x185a6d6c5cb0b6e 0xa7c12789950c92 0x1e7c66387e91b3e) (w 0x4e4032892910f6 0x335467a8857007a 0x241c73b8ccf1cd6 0x3adc2c88abb1b5a)) (q (w 0x1cb44c38983052e 0x309c4c589930ed2 0x86c426868d131a 0xf7437c834d11c6) (w 0x2ae44c88985133e 0x267c6d78c4112c6 0x86c1a688e2852f 0x185e27e90ce87bb))) (q (q (w 0x1a3626f8c67208d 0x472237cc44d1a29 0x267e695815702aa 0x364255cc005025d) (w 0x13e47a74abb9d4e 0x2af43954c2789da 0x3aa42e08f4e957b 0x319e11b85fd0b62)) (q (w 0x19ac68ac9e91305 0x301c6674dad92c6 0x241c4fa85a90e86 0x263482d88c318ce) (w 0x264c34a8dad17f2 0x261440688e3052e 0x19f47704743957a 0x266c406834f157b))))) (q (q (q (q (w 0x80c6c247438e86 0xd243a14c0789c2 0x1dcc4b19085131e 0x36b62ce8b7098cf) (w 0x376e34a86450c25 0x38c2620cc411339 0x3d41b44e0f9926 0x1cac318854a9fbb)) (q (w 0x2fb2318c7630e16 0xc3a842d18f10d6 0x3da181c303197a 0x39c2a640f7863a) (w 0x34ac0788714861f 0x1444187853b0b12 0x1aa40d2430f8c0a 0x433e38d8982a15b))) (q (q (w 0x1112871c007061d 0x3b9a8a7cb7b1e3e 0x18460b4ee78992 0x17c28c7c06522b3) (w 0x156c2a545d58baa 0x470c221523d8a22 0x2a5475c5011a022 0x2cd65448b34952b)) (q (w 0xa5a8e1c7791d0d 0xf5c4614c119822 0x3d1c280899b1326 0x27d42fb85911cae) (w 0x16243b183af052e 0x16c4483820f0bea 0x20344718c41130a 0x3042280d0cf133a)))) (q (q (q (w 0x16c44c689f51cee 0x261414b85910b5a 0x26744c8880d1882 0x51c4c14c11a19e) (w 0x230c4c583af2112 0x3aec2738f111336 0x12746088f4f184e 0x238c2fa8c41130a)) (q (w 0x433c4ce8991101a 0x319c280898a9823 0x30444c78d891e9e 0x12744c885f50be6) (w 0x3452280d0cf133a 0x17d65bd85f3886a 0x17d42838d9f23cd 0x178c24e8f1f16f6))) (q (q (w 0x433c4ce84830a02 0x3afc75785068beb 0x14042f1849d20a6 0x263c867899d0906) (w 0x367c68a45f58bea 0x2fc44c785630a0e 0x17d424e85e30906 0x17d6867899d0a02)) (q (w 0x30462b381511345 0x3d3c25f8d791725 0x14042f185f50b9a 0x267414b8739093a) (w 0x47ea2fac983219e 0x17325c9d0b715ea 0x36d42418c279af2 0x309a633c49d0a0e)))))))) (q (q (q (q (q (q (q (w 0x309e24e8483097e 0x178c2fa877118cd 0x267414b87390a02 0x17d65f8898f219e) (w 0x152a6dac43513d1 0x161c2fa85630be6 0x2fc44c78c271e9e 0xa5c39c85010bc6)) (q (w 0x140624e90cf133a 0x25322fad0cf1339 0x1e141814c2782aa 0x379e3b78de68607) (w 0x366272bc76f21b1 0x2047104ebb9026 0x3c463698d329c43 0x32fa1fcc3f918e1))) (q (q (w 0x1ec6874c718cb6 0x18143308fa8997f 0x1dc219917a9a1f 0x145408d853ea0a7) (w 0x176458d50cf8822 0x260c38d8ad0a47f 0x391c07383f0a483 0x309a921cd791da6)) (q (w 0x65c6724c2782ae 0x315e2da8c56832f 0x163a55cc00b1571 0x7ba672c5391f8e) (w 0x2d46019049207a 0x41e27e3c22102ae 0x45645e0503d8b6a 0x3bbe10c8eeea093)))) (q (q (q (w 0xc0466c83891875 0x41e63998ef09877 0x2c6a8acc41d1aa5 0xee47e744b7896e) (w 0x86c6ac8fd107b6 0x378e3b58de29f9f 0x1d8c75b82e51735 0x490c6d452458e5a)) (q (w 0x491e28885591cc2 0x37da924c5910bea 0x1dac922524b899e 0xb8e17180c2a49b) (w 0x266a3a1c7730e85 0x19dc33e8993178e 0x238c10d898b069e 0x3d625e3c985052e))) (q (q (w 0x2534720860501e2 0x193413c8993132a 0x394c1fb84510ca6 0x2ffc5ca816501f2) (w 0x137443a886d12c6 0x1cac6f5899b17da 0x492492088e30a22 0x86c5e381350ab2)) (q (w 0x261421387431322 0x15646bc8ed31c8e 0x4904471899d1882 0x447a13cc98b2492) (w 0x3df429d436386c6 0x1b945d5888e929b 0x3a325d5c6950ca6 0x2f1e1198007023e))))) (q (q (q (q (w 0x3a36302866120bd 0x490601984a70841 0x6fa927cae71871 0x14645bf854f01de) (w 0x2a4e549898081df 0xa1c31e845f23a1 0x2dfe302867504fe 0x447a907c109241d)) (q (w 0x562159c35b0566 0x447e2a585510a32 0x59a89cc4f72271 0x41448a4b6d96da) (w 0x494e4c7925191e2 0x42ee09b813d2175 0x495609b813d182d 0x2e125b1c51b16c5))) (q (q (w 0x32ac1f74b858a36 0x219444a52578c52 0x495e92b8263112b 0x22525d9c5171765) (w 0x189292cc119024e 0x2a74490525ba25a 0x2676510899d14c6 0x4976510847f1461)) (q (w 0x14f429c85b51571 0x2f24392525f8a26 0x16e48124bc987fa 0xdec3cd52618b5a) (w 0x2254332846ca4c7 0x2c6a932c3f107de 0xf543a282cb091a 0x123672a8d4107b6)))) (q (q (q (w 0x3cd2933c23f1d51 0x1ae41cc4f35820a 0x69475e91da8733 0x1cd46cb4ebd8d4e) (w 0x165475051db8e12 0x3a867bc85eb0bde 0x30e27bcd2151635 0x49a603087e910ce)) (q (w 0x170c935c76d2489 0x3e5417786c6a4db 0x16b42dc896a8d8f 0x49c60c681f2a4df) (w 0x3e42939cc3b01bd 0x1dec8af4f918cc2 0xabe1578498a2bf 0x65a24cc7711d7d))) (q (q (w 0x8c46304197863a 0x39fe2e18e7e98c3 0x2c0a883c679220d 0x8f48ee4b038ad2) (w 0x472e2b591caa3bb 0x315a914c55d2451 0x1dbc8614c578a26 0x43a62e590e8a187)) (q (w 0x9a222ac65508a9 0x2afc70442698ade 0x34168838d04957f 0x5721cac7850729) (w 0x8d461d415d8852 0x30ee10391108853 0x7026b1c0fd1ac5 0xe0462841c18442)))))) (q (q (q (q (q (w 0x1a3610c868c98a3 0xea2603c067180d 0x7f404a4e099f4e 0x7f669d8f94812b) (w 0x12327cac10d1681 0x46c588448d9a76 0x31d486892649a77 0xdec2908ba29f4f)) (q (w 0x25247d188629747 0x1a1e34389cc9f47 0x3a1a4e6c40d2159 0xbc2883c7770e66) (w 0xb5c31d42f186fe 0x3b0a16bc70914d2 0x2444a4ec38ef6 0x49d60c7818b2223))) (q (q (w 0x43f6328831521f9 0x1d021d5c2910755 0x50c0a552778b06 0x3fe293cc16b02d2) (w 0x352473844d789ae 0x49e4032806119b6 0x167410d8bc108ee 0x26d27fcc59b0b26)) (q (w 0x19403087a30296 0xae401d49b5a4f2 0x127424d8863038e 0x186634a8618a4f7) (w 0x49f632f84150c51 0x2bc6302865f15e1 0x17f289cc0a12271 0x1e0c726527f8eda)))) (q (q (q (w 0x3c0608d8f009c9b 0x1802337c66f1dc1 0x1c6c4d85281a3ee 0x4a168c787f4a507) (w 0x3bec2a584f30889 0x4a1e38584790bf2 0x97420e8f750c51 0x4a2e5de8e9ca513)) (q (w 0x11ba946c21f21f5 0x19ec770528f84fe 0x4a4e38f8a50a523 0x4341aec35d1501) (w 0x465c3359292a52b 0xf3c0b08321069e 0x36243004c7398e6 0x2a4c6398c54a52f))) (q (q (w 0x39ea62acc771376 0x16c42c74c738b7a 0x16b47245299831e 0x1aac53a4e498a26) (w 0xc543bc89e51716 0x1dc43668e0e9717 0x4a6e39987629c1f 0x189c920825710c5)) (q (w 0x4a763028fa31c6e 0x34466c81910379 0x351e3bc8d4681a3 0x181488e84112411) (w 0x40ee103903aa413 0x21e620688790c49 0x388a94fc71714a1 0x35a2950c561029a))))) (q (q (q (q (w 0x10cc23752a38b92 0x37be0a58deea54b 0x175c23b8cdd2425 0x488a2ebcfe90bb6) (w 0x17466845db85ea 0x390e3348e429fd3 0x2632909c21b1a49 0x1502924c59d2492)) (q (w 0x219c29252a78832 0x263c2af8742a553 0x1d0e3918c4117e2 0x1d0c4c58681232d) (w 0x1d0e4b18bf1131e 0x34524c7c08308e1 0x36d45bd8f4f220a 0x3d3e24f862c97e3))) (q (q (w 0x10345968467050e 0x1a045f885f32557 0x2fc61058e628be7 0x27a2731cd8b13d1) (w 0x230c04492ad92b6 0x398c4c6859d0fa2 0xedc3a18991052e 0x4abe3918c41130a)) (q (w 0x388e6138e2307d1 0x388a207c083081d 0x1c8c6208985086e 0x103c613cc270aa2) (w 0x24a634092af1252 0x2634483859d18a1 0x90c1f48e6301de 0x36d4596808b00ee)))) (q (q (q (w 0x1a043a18991184e 0xa5c2f989930d2a 0x230c17a84a10a02 0x31044c2892909ee) (w 0x20c95640ef8e46 0x2bcc90940ef81de 0x184c1a6887d11c6 0x26143a189910c8a)) (q (w 0xa5c34a87231882 0x1b5c5bd80088487 0x90c4ca8f731c62 0xfdc20984cd131a) (w 0x20c6da846d08de 0x264c34087431322 0x152a077c0ef0be6 0x3dcc7d483e90a32))) (q (q (w 0x1c8c6208985086a 0x3be07789e90d02 0x3be0778eab1335 0x120c24c844516f5) (w 0x31041ee89848487 0xf763a189910e46 0x148a250c7271c25 0x264c573825d1836)) (q (w 0x266c5f68b9110d6 0x1c3c21384a11bd6 0x26442a685510e16 0xf74002898b0e86) (w 0x480c8454501852e 0x1848c7879f03fa 0x2a24738816901fe 0x21d4435882d17fe))))))) (q (q (q (q (q (q (w 0x3d5c4cd45f397da 0x140409a85f31187 0xd344718279131a 0x261414b8987132e) (w 0x1d0c4c887231882 0xf7400980ef1316 0x2644924829687bb 0xf744c145018e86)) (q (w 0x3bc4c143dd8a02 0x14449218d9081df 0x265432686c6920f 0x17cc09a8cdb1a56) (w 0x46d44168a891126 0x2fb443a886b10de 0x14044c3899709ba 0x86c4c1898b07ba))) (q (q (w 0x1d0c4c8834d11c6 0x9e44c68c41130a 0x230c14b872301de 0x10dc0438fc881df) (w 0x3be0778962810f 0x9a68e682691e4d 0x1c3c4fd802b1705 0x3be0778bce84f3)) (q (w 0xf7610a8381234d 0x8541c085a510e1 0x21c688290108d8f 0x3d607a80f30e29) (w 0x1fd417783b51fa1 0x1a748da85f319b6 0x2a246a08875105a 0x17ce10d8bed10d6)))) (q (q (q (w 0x26347a2899b1306 0x265c5e785590a02 0x262c0778297130e 0x26143a1899111c6) (w 0x2632461c7231882 0xa5c2ac8501210a 0x1d0c4c8821b01de 0x2f3c3918c41130a)) (q (w 0x18144c988e31316 0x3a1a14bc80d1186 0xa5c4cd87090ee2 0x151214bc80d1186) (w 0x1e8c8c7842b0bca 0xa5c68a45019fd6 0x11dc3518fd2852f 0x158c5e745e5910a))) (q (q (w 0x3852077c0ef052e 0x39b214bce891a8a 0x18dc3b346a38b4a 0x490416247438aa6) (w 0x5a409e814a901b 0x11dc5e0918f02d6 0x33bc26b924b19e2 0x230e08f91028297)) (q (w 0x3cf2246c48d0be1 0xed43ce48e38a2a 0x258e32f92089253 0x52a4c1cdf11ff1) (w 0x1ae48df414b840e 0x261e0a190a0930b 0x3b124c5c2252441 0x5444cf835100fe))))) (q (q (q (q (w 0x2636241907886a3 0x25ea077c0ef0be9 0x12fc44d45f5898e 0x3bd24c8c49f12f7) (w 0x1cbc68d4993821e 0xcf407749958b5e 0x265e27f8b0e867b 0x266e2d785bf1135)) (q (w 0x38b202cc05908d9 0x47e232dc6050cb6 0x1e0c5a749e98aaa 0x3f848ab8f70961f) (w 0xe242149038969f 0x2e4681381f28853 0x8840d981ed0711 0x86c5d88bee8367))) (q (q (w 0xf0e1e1838883db 0x336418683bf24e1 0x3f2c08b8894861b 0x4a9a5d8c51102be) (w 0x54c6e14bcf8b72 0x137434a86e8984f 0x1ba64be89751302 0x3ba620c34912f9)) (q (w 0x46c44a4c51867e 0x4a45544cd98252 0x252e086894a9553 0x33d268ac349194d) (w 0x16740868d1b840e 0x34542b1872a9a83 0x19ee620878b0cf6 0x3cd2620c34912d9)))) (q (q (q (w 0x25b26a2caaf18ba 0x41f233dc3490cf6 0x5546984db5821a 0x39ec681921a9c27) (w 0x14443608e13112a 0x64c58f4e138aae 0x16f42fe4e238e66 0x1c6c52f4e2d8472)) (q (w 0x124c2034e638cf6 0x124e2dc8b10880f 0x35b2588c43308cd 0x398c4db4e6d9346) (w 0x1f404d84289cc7 0x1a2e254868a9d57 0x3e7a762c69314e1 0x46da602c0ef180a))) (q (q (w 0x10c46bb4ef58e32 0x200e08688029aef 0x23a634983f711d1 0x11da249c5690925) (w 0x16944894f278bb2 0x206c1de4f358b3a 0xf6c806918f0596 0x22dc53f816b1fe6)) (q (w 0x1ebc54187cf104a 0xcb44008809165e 0x86c1bd84271ac6 0xd2413d89a116a6) (w 0xcd401a826501de 0x474434982bd0492 0x269c4d589ad1c6e 0x15bc5fc856b0a6a)))))) (q (q (q (q (q (w 0x1ca4047865d01f2 0x3ce229ac17b11ca 0xd413d81330016 0x30544d685751e5a) (w 0x197430283491342 0x14d44d4817b11ca 0x1174221480181de 0x46a43128dd1098a)) (q (w 0x4cc14882bd0016 0x1974302803504ca 0x117486981329037 0x206c8e88f2d006e) (w 0x5ec32e86051002 0xd0c4b248018a6a 0x20062a188011037 0xcd40778c1517a9))) (q (q (w 0x158c2af8f2d135a 0x14d44d488011356 0x1974302817b11ca 0x14ec2c88bc482f7) (w 0x39744d3833109ba 0x30544d4917d0a26 0x1d6c4d6901f0436 0xdec76391051bfa)) (q (w 0x26ec4db8693094a 0x417c81191d10c4e 0x1974302829304ae 0xd0c0778f8b1d82) (w 0x1afa29ac3491342 0x18148e88627082e 0x6dc46248018cba 0x110c63c8ab900a6)))) (q (q (q (w 0x150492389a701f2 0x1afc24f84a908e2 0x26a41bd89b70c46 0x6de07789bb182a) (w 0xda465785910b1d 0x496c2088513134e 0xa0c5a981b70c4a 0x26a4400827b050e)) (q (w 0x26ec10d8c1506f6 0x44148ed8d97135a 0x19743028ec715a6 0xd0c0778f8b069a) (w 0x26dc29a83491342 0xb0a0dbcec10ee2 0xa0e53786270582 0xb0e22090cd1b85))) (q (q (w 0x14d68ec8ac51969 0x2e1a0dbc1b712c9 0x15cc2ac89ab1036 0xc7c5d94801836e) (w 0x427475e8e0c94df 0xfdc63e4a7f9d1a 0x41b413d890923a2 0x38c421d86db0c7a)) (q (w 0x23944d4865d0c0a 0x1b6e0db91cf0ace 0x2ecc28b80f31699 0x18143a886b3203e) (w 0x26dc26e86db0e5a 0x473c32e871d14fe 0x1b6e4d38801134a 0x26dc36d85911895))))) (q (q (q (q (w 0x86c32e871d14fe 0x23944d289a12056 0x26a40db91cf0ace 0x6dc39489a71002) (w 0x3af419946db9036 0x15bc2b191ce8e3b 0x15ac2af91ce9003 0x200436d89ad1037)) (q (w 0x15c0fa46db836e 0x242411b929c934b 0x2d7454e88c50b22 0x40ac4d0837b18f2) (w 0xd0c1a4817b01de 0x1b6c4dd865d136e 0x15ac4d485752172 0x6dc4d6857911ca))) (q (q (w 0x2a0e3028f4512ca 0x3bc6b1cc151341 0x3d5e1a183491f16 0x3e2e54186db1376) (w 0x26a27cfcc1511c9 0x46cc1ed4f8b9f16 0x10ac0848fde9f93 0x32542ee8c3b02ba)) (q (w 0x23147d182211256 0x16942ca82f51212 0x2a2c5e28fc90b22 0x26cc04789b709ba) (w 0x2684077837b0436 0x10ae7a286931376 0x365c8ed83690b1d 0x2d4c79c84c5001a)))) (q (q (q (w 0x105c296825704f6 0x10ac31286270a62 0x26ac1a4834302f6 0x15bc2ac88e5134e) (w 0x26ec0db8f8b0ae6 0x2a0c71886c30db6 0x5ee4b2865d0c0a 0x3a0dbc36f1501)) (q (w 0x12a471b442b970a 0x181488a8ba9083a 0x146c72e452d8cba 0x305450f45318e66) (w 0x130428346db94c2 0x1b6e36d88fc9507 0x25ca545c5631d35 0x157c0cc4b538abe))) (q (q (w 0x106c0044b858efe 0x2ea676389728837 0x32565c3877f1449 0x397274dcc55147d) (w 0x3f422c3c7370b0e 0x9c47aa4737990e 0x44646598864990f 0x15ec8158a709e73)) (q (w 0x3d5634a8b71134e 0x3e2e1bd821b1dc5 0x15bc47289a717a6 0x26bc7aa89a9069a) (w 0xef25e9c0ef02f6 0x30ec5aa8d7f05de 0x3fdc28043bd8436 0x4032280c10901fa))))))))) (q (q (q (q (q (q (q (q (w 0x5941de87c91512 0x2f0423b881f0a02 0x26841bd821b02ba 0x269c32984dd0692) (w 0x15642b788e51356 0x16542d089a9069a 0xd0c0778bd30b3a 0x26bc34a89b3011e)) (q (w 0x26dc4d689bb02f6 0x47d441e8cd082bb 0x194c03284010212 0xf6c8069210877b) (w 0x21ac4168a891fe6 0x3fac40c85d710ea 0x5140a083bd0f2e 0x26a42ac89ab0276))) (q (q (w 0x26cc0478c150436 0x2684077837b0d2a 0x26bc1a688e50686 0x26ec4d689b702f6) (w 0xd0c077415d82ba 0x26a44728c15077b 0x5744d3856f0af6 0xd244d089ad1376)) (q (w 0x10061a18b8682bb 0x20f41a18f9501dd 0x26bc1fe842714e6 0x432a280c4dd02f6) (w 0x16443b4872d190e 0x86c335902b168a 0x31f448483491342 0x5ec4d783fd11ca)))) (q (q (q (w 0x26a4280834309ba 0x239420089ab0ab2 0x57440089a7069a 0x57640d89b7135a) (w 0x2b4c4dd8f571359 0x3652200c15d0cd6 0x24ac4628fb700a6 0x30ec63c86c30c7e)) (q (w 0x2eac23c849b04e6 0x108c253886501f2 0x112429c8e610a76 0xf744848f0109ba) (w 0x2eaa253c9ab135e 0x129c3878e310d86 0xdec7c58591248e 0x3bc1a489a11376))) (q (q (w 0xd34472815d0686 0x26bc33584011352 0x26b44db84dd02f6 0x129e0ae866b15a6) (w 0x138c23780891189 0x19ac5694501899a 0x30ec49545d782ba 0x14ec89e80f922ae)) (q (w 0x3cfc31f846f08da 0x3c04432827300ee 0x16442d289091cf6 0x2f12280c501178a) (w 0x33942c885371942 0x9347f545378e66 0x2ffc3d78165065a 0x242445b8cdd020a))))) (q (q (q (q (w 0x16442da902f178a 0x23c2c085370a76 0x26bc34a821b1366 0x48ec29c424d86f6) (w 0x936126901f0816 0x14e446285911c51 0x86c126845f0112 0x9361bd89af0d2a)) (q (w 0x133446282f51f91 0x407c2078dcf0d86 0x145428983f31c62 0x10e4218824d0e1e) (w 0xdec6c589ab0a02 0x269c2eb89bb0d2a 0xd0c10d80ef094e 0x10044d4834d11ca))) (q (q (w 0x5ec4d7866b135a 0xd244d0815d136e 0x40ac616852682f7 0xcb63358ec6849b) (w 0x21920aec17b02ba 0x2a520bdce7b1e02 0x13ec30144018dae 0x5760ae8964881f)) (q (w 0x30e45a388b50e7d 0x129e1bf87fa88bf 0x245222fc69508bd 0x154a280c91308fe) (w 0x158c75745378876 0xf761ee89048baf 0x2b5239fc59d2109 0x20063918a030ac6)))) (q (q (q (w 0x20662e085b10011 0x206e7a286cd1925 0x26b40ae829512c9 0x207c6cf815c903f) (w 0x207e03d828a82bb 0x21962db85cb1439 0x28765088b871401 0x18fa54ad21b1cc1)) (q (w 0x572367c6cf0876 0x1c5374ad58e42 0x4341bd845e94df 0x2e54579898288bf) (w 0x2264448889717fe 0x4a12448c21b011e 0x39c40b583b50272 0xddc4168bff07b2))) (q (q (w 0x1bac7e4889906de 0x225e10d84dd011e 0x194c5a288910dc9 0x2d5610d84dd07fa) (w 0xfdc3d790b323a1 0x301a5d5cb4510ea 0x47419b4bd3827e 0x1e2c75f4c878636)) (q (w 0x14442ac85389927 0x71c0f081c49943 0x34f2054c5c70152 0x1f243e78a891056) (w 0xe040f641e186fe 0x44f42374d3d8b4a 0x12626cac46d0c7e 0x23c26e7cad51efe)))))) (q (q (q (q (q (w 0x38a64778b87240a 0x3e45448b6f1b51 0x82c1ea8be7104a 0x267c46e83b706f6) (w 0x3ae40ae88db152a 0x207a5b7c8ef0a22 0x176c1ed88bb05d6 0x1a5481788b7105a)) (q (w 0x3e4401c829911ea 0x468446e899f0a96 0x14445b785a5042a 0x23bc0ae88f11efe) (w 0x23f47148a9306f6 0x3bc335834d1b9e 0x2b543918afd0686 0x23cc3b98e5e8073))) (q (q (w 0x19ac1a688ef0072 0x176e56c815c8073 0x23c240fcad51449 0x2dbe0ae8721069a) (w 0x24046e7c7692489 0x38a62c880390b3a 0x19ac714919711e5 0x19ac8cb4e2996de)) (q (w 0x2245454f3f96de 0x474447a8b7111da 0x367c47e852307ee 0xc9410e82491176) (w 0x20b43d78aff07aa 0x23cc33588b71162 0x3bc714837b1e7e 0x1d0401c8b6f0686)))) (q (q (q (w 0xd0c0778e2906f6 0x3d5e1bd8eb29eab 0x1a4c34a8e3311e9 0x22ec03e899e9c67) (w 0x23b470e85631516 0x19ac1fb83fd0c1e 0x23742918b6f0072 0x224c4588aff076e)) (q (w 0x924719902f1166 0x23f47ab87af064a 0xdec7aa83af1c1e 0x3cfc479815d0072) (w 0xd0c0778e290cd6 0x1afc14f82448c1f 0x18148e88627094a 0xc94124860f11ea))) (q (q (w 0xec47078f570f5e 0x23cc7aa83af076a 0xdec5ae81111e7e 0x3bc01c866b0e72) (w 0x38a447c815d0686 0x2ecc1b08dae848b 0x1cc418e8e5c8c1f 0xa748c5863a8e63)) (q (w 0x157c58048b3986e 0x43fc80085f091bb 0x2efc7cb4b0191b6 0x23b426e8b011b9e) (w 0xd0c0778039109a 0x240446e88f31c52 0xe63358b6f048a 0x23cc01c8d9f11f9))))) (q (q (q (q (w 0x19ac122890111ba 0x1c8c57e834d16de 0x9160a988948073 0x213601c834b11c1) (w 0x57246ec03912e5 0xe44704b019952 0x15e48fb90bc96df 0x387636b8764977f)) (q (w 0x249c1148bbf2049 0x4a6c70e8967076e 0x8a61d7815d0ee6 0x7d400288c31521) (w 0x25ca5dfc151133e 0x2dbc42680390452 0x16fc87285f88453 0x153421d870b0012))) (q (q (w 0x2462714cd2b0aa2 0x36ea719ca171d2a 0x24006800f07d2 0x1dfc92285bf0b76) (w 0x25f42bc9207212a 0x40826ddc5791646 0x25f279fc6d7097e 0x2dbc46e85790932)) (q (w 0x9146954f558072 0x2064604896e848b 0x3aa42fe884f24c2 0x25c407c92a11f4a) (w 0x7e43d78721064e 0x14d46d288b720de 0x25d434a837b16ee 0x1dcc1a280ef1d82)))) (q (q (q (w 0x3a6c7aa815d0af2 0x237401c82291b76 0xe4426896716de 0x45c61383ee8453) (w 0x14446d48ca11cc2 0x9140a68d2a8a6b 0x15e601c8966848b 0x15e240cc03912f9)) (q (w 0x10ec6bc45798696 0xe42bc88e0909b 0x2376289922c8af3 0x25d2158c2b70561) (w 0x425c7ac4c098072 0x1a448e84dbb8db2 0x328e0258ca28d23 0x1eb276dcedb1bf9))) (q (q (w 0x1a4c4128627165e 0x41bc62f86eb07b6 0x3d5601c8b008f5b 0x267a7abc039124d) (w 0x24127bfcf550ace 0x8540fc80391186 0x3d542b382290af2 0xe40a88f7f1182)) (q (w 0x15e4114821d1eaa 0x3dca461c03911c2 0x158c4288f95886a 0x3d5a7cbcf550072) (w 0x2cbc71948c39186 0xf6c7e488250d2a 0x89c10f906f18be 0x69c4824c5f86f6))))))) (q (q (q (q (q (q (w 0x5fc07c80a70fb6 0x2a4479a818100f2 0x317c0fa8bbf03e2 0x1c9c6fe86c30eba) (w 0xdec0a882290072 0x1c3c74580050af2 0x2a467aa85671542 0x3bc54884a10e55)) (q (w 0x1544550870b000a 0x2a467aa81510ace 0x201c11388930f59 0xd4015832502fe) (w 0x106c36191d10492 0x10ec548865d1c82 0xe4550870f0aa2 0x54460885670452))) (q (q (w 0x3bc2bc837b1eaa 0x3e5c1a288191efe 0xe447088c31eae 0x1b2c0028ee69187) (w 0x467c8c187ad048a 0x279c8828ec10d86 0x178c302865d1c82 0x20a444981c90e72)) (q (w 0x2dbc2b3837b07aa 0x8a4105803901de 0x5742bc88c3076e 0x14d450b47ad9eaa) (w 0x1d045bb85910b3a 0x2a245b785670f5a 0x3bc1bd83d5104a 0x82c0ae83b71eaa)))) (q (q (q (w 0xd1411485791186 0x2dba3d6c03911c2 0x1eb44be48c3868a 0x1bc424c47ad8072) (w 0x3d542bc83cf0072 0x1282378c8c30f5a 0x2a4a3d6cb7b1e3e 0x159c604865d15a6)) (q (w 0x2b4c63b48c38de2 0x43c2548c65d0de2 0xd14875901d0d66 0x31dc002872d0ed2) (w 0x2a442bd85731db6 0x1bc401c86050cba 0x2a446458a269523 0x23ea461c0391186))) (q (q (w 0xa744ee83190b0e 0xd3c7918ba1057e 0x441439687690db2 0x2404302865d1c82) (w 0x8a401c88c311ea 0xafe3788579079e 0x26022c3c5731531 0x2ada378c6f10072)) (q (w 0x100434980090b96 0x1cb43b486130f5a 0xfa4309c2bf15a6 0x15e43788153029a) (w 0x2de2461c82514f2 0x2ef41d1839104ea 0x370c006870f13ba 0x91213ac9a30882))))) (q (q (q (q (w 0x29e430986f11646 0xedc10583d9104a 0x1bc40ae85790452 0x184e2e58a9a8723) (w 0xe4601c8391124d 0x1a42c8804118a5 0x534427801318c2 0x8c402e817f02a6)) (q (w 0x310c2ef8d92909f 0x1fec3db884f145a 0x25e41b6836f2062 0x5fa3dbc20b09ba) (w 0x209c4618b951fd2 0x82c07787b707aa 0x25bc4938345076e 0xbbc17a823112da))) (q (q (w 0x23c1c8906f05e6 0x57401c85790452 0xff44b74391857e 0xe415f87b792da) (w 0x194c4b643918722 0x25f415f80390722 0xe463788b230072 0x1fee3788b231031)) (q (w 0x20f47408bbd19a5 0x194c4b787b708b2 0xafc01c822909ba 0x5fc02e87fb12da) (w 0xe41c88151043e 0x2bbc4b743918de2 0xe443fd82bf0072 0xe44b685790452)))) (q (q (q (w 0x16cc75c8d9c8723 0x14445ab85351d5a 0x1bc415f86090722 0x47c13a83e8857f) (w 0x10040b88579022a 0x297448241158ed2 0xe4391811515a2 0x25bc26e85790452)) (q (w 0xafc378803912da 0x225208ac2290ff6 0x14440918117184e 0x1bc459182bf022a) (w 0x245208ac039194e 0x159c2c341718b92 0xe44708039022a 0xf2c0f940399f2e))) (q (q (w 0x313c51c41158172 0x4640c5811519c6 0x6f404f8ce28453 0xd0c5804275822a) (w 0x25c21c8c0ef057f 0x43dc6eb45358686 0xd0c7b988508acf 0x15e60778391086a)) (q (w 0x45c22c3c1471bd9 0x1bc627984e71d4a 0x12e21c804b08d9 0x1fee02480551b29) (w 0x13144b984a11c61 0x1c2c38785110886 0x48c41a191ed1a12 0x34242888ca88887)))))) (q (q (q (q (q (w 0x3742250c34302ba 0x12841fa88950cc6 0x110e91883430886 0x25b44ba83dd12f9) (w 0xf764b989671302 0x32a215fcd79057d 0xd0c15f84430882 0x197476342bf82ba)) (q (w 0x398490e4443857e 0x110c15f847921de 0x110c48385348943 0x367229ac15d0e42) (w 0x4b42898541179e 0xafc25085351a12 0xafe07785790886 0x132c05b80bf0481))) (q (q (w 0xad405644438c02 0xf32056c0dd01ae 0x130c8b0805503de 0x3a5c38485f71e7e) (w 0x38743af844306ca 0x1b5c01c8161087e 0x7e45be8966856b 0xeac13b8f3f0c02)) (q (w 0xebc386833706da 0x43bc70e875f1dba 0x1b5c39585e31d36 0x143c44a812d0686) (w 0x164415a91d51d82 0x143c2dd85bd0b5a 0x444213bc7731d82 0x143c13b82b5801a)))) (q (q (q (w 0x16b48ea87731d82 0x3ae213bc33f0b72 0x17144b882b50a22 0x143c1ee8c8b0b66) (w 0xd961a1833f04ee 0x189c297832f1cb9 0x18143a3874b1c6e 0x267c654432f8cba)) (q (w 0x241469e83b7124e 0x259c4b6898112fa 0x3b04197852d12e6 0xe419f827706ca) (w 0xafc24c815d0686 0x44b213bc0ef0af2 0x181432e8b9d220a 0xad44268b00865f))) (q (q (w 0x171c24c832f0a1e 0xafc13b85c90b6a 0x9de2bc80ef0686 0x25d44c08dad12f9) (w 0x277215fc96d12de 0x1eb448290250742 0x1da43968c7d0802 0x25f43db82bf09ba)) (q (w 0x25d44b9896d12de 0xd0c01c82770af2 0xd0c54c865d01de 0x18c2197c27701de) (w 0xad21b2c7650db2 0xeae2e090810b62 0x103a15ac00f0569 0x3aa415a43dd846e))))) (q (q (q (q (w 0xf7611b83dd17ca 0x25d42bc87b71681 0x3bc1a1896f0cba 0x8b4493440f84ee) (w 0x411c87c88c1027e 0x352c482840f0f92 0x259c197815d02c2 0x9dc01c896f12da)) (q (w 0x8b607783430af2 0x8944608bd3124d 0x190c0ae822d046e 0x25f401c896d065e) (w 0x25d42bc82770f6e 0x8b607783430cba 0x20f413380f9081d 0x190c82d8e4b1d36))) (q (q (w 0x25b44b3832f0bc6 0x1edc4be803912de 0x19744ba857904ee 0x10fe11680ef0686) (w 0x2cd42c8872707b9 0x103c07c826718aa 0x19744ba897d065e 0xd0c21f88c1045a)) (q (w 0x12ec228422d81de 0x99e447883d09a2 0x136423b859916e1 0x20f434a82671bea) (w 0x170c1ee44439076 0x26d42218e9b0efe 0x10fc460822d0f92 0x190c0ae808f0c5e)))) (q (q (q (w 0x25b44bc832f0bc6 0x1edc4be803912de 0x19744ba857904ee 0x8b62a180ef0686) (w 0x3a6c4d1877f1c51 0x26d487c8443026a 0x352c482840f0f92 0x584047862f045a)) (q (w 0xcbc2f1864302ba 0x25bc4b6896712f2 0x9dc3db897d0072 0xd0c32e89750af2) (w 0x1802116c54301de 0x267c3b98be51ee2 0x85c48289271182 0x8b40fc820f040a))) (q (q (w 0xd0c01c8967065e 0xd0c13b8a9901de 0x16742f9421781de 0xd0c13b8a98845b) (w 0xd0c4b6432f81de 0x10fe8668550881f 0x34ac131841b23a1 0x114a221d1051346)) (q (w 0x5a43e688411eb6 0x259c63289730436 0xadc1fb802d03c6 0x47448e481591292) (w 0x3d64130831b0c4e 0x110409a85491b76 0x460c21f8443084e 0x5843b991051bfa)))))))) (q (q (q (q (q (q (q (w 0x103c39583430072 0x194c4ba41e38c0a 0xafc5d4426192fa 0x9dc10b832f03c6) (w 0x2b4c07783430af2 0x1264077833f042e 0x85e09f8f7683c7 0x9de32e86050d21)) (q (w 0x3bc1a18b5303c5 0xcbe9278df8857f 0xe4219fcad5144d 0xebc40d42bf857e) (w 0x271c2af89c48723 0x10fe36b8b9a881f 0x4092116c08f0459 0x10fc1d08e6713ba))) (q (q (w 0x25bc11689810ed2 0x25c44bc897d0ab2 0xe415f81e301de 0x15f42a1896702ba) (w 0xafc2f181e302c2 0x314401c83bd0892 0x110c2ac8ca88887 0x110e0ae83bd03c6)) (q (w 0x110c250cd9f057d 0x136600691708887 0x14ac4ba83f70df1 0x2b9c449816b1ca2) (w 0x21d4435886f17fe 0x12844be84dd17da 0xafc2cf8c5118de 0xe42218905020e)))) (q (q (q (w 0x78c580855912de 0x38f44b842bf877a 0x78e15f81e30887 0xafe5068563145d) (w 0x128663b85631421 0x3bc1a18ad503c5 0x15bc2ac8a0083c7 0x27fc2b18a128a1f)) (q (w 0x2ff4221452f8a1e 0x110e01c816103c6 0xad229ac9dd0569 0xde44ee85010b6e) (w 0x49141d78f8906da 0x1da40f180391b5e 0x247401c821b0dae 0x5840f18bfd138a))) (q (q (w 0x435a280c6e10072 0xde44ee89110b6e 0x49141d78f8906da 0x10fc4e0821b1b5e) (w 0x110c1a485010ac6 0x78c5fe852f0a1e 0x110e3b4803902c2 0x2ff42218d9f057d)) (q (w 0xafe0f1803902c2 0x1ce450e85751449 0x5840f1832117fa 0x157c40044438072) (w 0x1ce431782bf0886 0x110e53790ea857f 0x5840f18bfd17ad 0xde491a450f8072))))) (q (q (q (q (w 0xb2416a90828a93 0x226c8a88a2e85ab 0x16442d985c517de 0x383c8b38a2e8af3) (w 0x25c433585791d6e 0x1f3c57988251936 0xc9c8398809165e 0xde409c81430b0e)) (q (w 0x23c92989150f42 0x1da451582bf02ba 0x15ac512821b0e5a 0xc845fe850f138a) (w 0x15e601c816103c6 0x1da42bc85c92489 0x42544cd8f368af3 0xafc22485790afa))) (q (q (w 0xe40b081e317fa 0x18147da8e368af3 0x172c15a457d8cba 0x3a346cb45998b6e) (w 0x1c722d8c65d0c0a 0xafc224877d14fe 0xad22e0c5790ab2 0x128c55b44438886)) (q (w 0x16c422186b31c6e 0xafc22481e30642 0x197430285790ab2 0x183c15a44438b82) (w 0x78c1908e650d66 0x128e149865d0c0a 0x15e422186050c1d 0xfbc28c87308b63)))) (q (q (q (w 0x1acc13b8e3704ba 0x128c68785b1056a 0x110e2e085790886 0x231c08684dd23dd) (w 0x110a251c9c313a2 0xd244b74443a20a 0x32c462e8db08b63 0xdbc1ae45c180ca)) (q (w 0x22fc48b45f3821a 0xdb41bc89dd0eaa 0x271c1ae872d0ed2 0xafc51a89730692) (w 0x1da421f84430abe 0x78c01c810d0af2 0x39442c8924486bb 0x1da45408809168e))) (q (q (w 0xe40f1810d0bef 0x166448f460f857e 0x2b9c4358bef1b3e 0xde43aa85911ca2) (w 0x10fc396860f06da 0x78c01c810d0ed2 0x17a2307c2bf06ba 0x20ec6fa8a730972)) (q (w 0x27444da84dd0ca6 0x33e46a18d9f18de 0x2ff40ae808f0c5e 0xff43b4843f02c2) (w 0x210442d8bff0c1e 0x3944573886b10ae 0xe4086835d0b22 0x37222f4c2bf03c6)))))) (q (q (q (q (q (w 0xd244938905027e 0x367c6d79077229a 0x216c5ff815d0886 0x4341ae85911ca2) (w 0x17a415f81e30072 0x17a63b4872d0eaa 0x17a46a190c30b31 0x1da421f872d0eaa)) (q (w 0x16446e745e98c1e 0x17a41b685f68c1f 0x78c01c810d057e 0x25d418b89e48bd3) (w 0x411c5f788d3148a 0x272440487cf15e6 0xdb470c874f1502 0x27222fbc591021a))) (q (q (w 0x33d449d8cf90a92 0x24646d78211075e 0x17dc4ee88610b6e 0xd742f492450b22) (w 0xe40ae81e3021a 0x1da421f8443057e 0x367c5f78a1e86bb 0xde4193880915e6)) (q (w 0x244c4b783491386 0xc842c88865180a 0x1da421f82bf0072 0x15641ae855f142a) (w 0x1da492281e30af2 0xd7608485c0857f 0x584395866b069d 0xafc0f183210072)))) (q (q (q (w 0x2f9a2a4c7690887 0x171415a457986de 0x17a656085c18b66 0xafc3c08b230802) (w 0x78c5fe834912e2 0x16c42a4803902c2 0x143c28045498a92 0x5840f18bfd145e)) (q (w 0x152428f82bf1646 0x386429a45018072 0x10fc33484430f5a 0x140456987690e5a) (w 0x14d2280c2bf1646 0x2a6470c843f0f5a 0x1da4396866b0886 0x147c15f8b2315a6))) (q (q (w 0x32045b644438a92 0x200464a450f8b22 0x18bc224832102c2 0x78c15f8eaf0e72) (w 0x110c66285010072 0x13045bd82b4857f 0x4aac5bf846f0dee 0x19a421a89e71e56)) (q (w 0x43473444439d82 0x374c11085870bb6 0x3304141829903f2 0x163c6cb85910ba2) (w 0x146c07a80eb063a 0xad41fb84110a62 0x3a1422182bf23ae 0x19a43028dfd0eb6))))) (q (q (q (q (w 0x1dd41a78b7f1f4e 0x78c190815d1d82 0x38da07ac03902c2 0x2dfc07a840d1e86) (w 0xe40b08775069e 0x3b0433481e30642 0x19a49158e3681eb 0x324c1a78b7f1d82)) (q (w 0xe40b081e30642 0x116c37b91c08507 0x10ae18e842a8533 0x11bc1f88443a136) (w 0x408c14182991946 0x3a0c1a78b7f21a2 0x3b0407a8c93139a 0x78c19081610c0a))) (q (q (w 0x2c3207ac6690072 0x271449b891513ea 0x7bc2c38ad51466 0xea416280d3019a) (w 0x3cc07580f111ba 0x3d645bd846f1ba6 0x9fc13e8c370eea 0x18f46e8826b04f6)) (q (w 0x5740f183212336 0x3abc33482bf0072 0x33624c851b0016 0x27d434a87a5155d) (w 0x28bc4e28a27122a 0x34e56a83211466 0x3ac2c788dd0b22 0x37f43ad8f5901e6)))) (q (q (q (w 0xafc01c81e30642 0x46c46e42838a36 0x10d43ba82828533 0x109424c86bb019a) (w 0x3abc33480f5057e 0x336007842b000e 0x473429e833116c5 0x305450942838a36)) (q (w 0xe463b8ad5138a 0x2a2a198c2bf03c6 0xea6334919504fe 0xea4198c3311091) (w 0xe40b0815d069e 0x1dd41d4c1e30642 0x3c21580cd0506 0x1dd475740cd9d5e))) (q (q (w 0xcc6198815c8507 0xea421280091ede 0x34a1d4c28301ea 0xafc01c81e30dee) (w 0x473455485911bfa 0x2420984710a26 0x10d421c83f10106 0xd3c0668eaf01ea)) (q (w 0x19a40f183210506 0x116e1d4803902c2 0x9cc13f8f8324c9 0xd3c1d4845b0c7a) (w 0xe40b080cd0506 0x3a1433481e30642 0x321450940cd8cd2 0xe40f18283944a))))))) (q (w 0xea656a82bf18ee 0x334387845b9a5e 0x3ae45bd8a048a03 0x34a28dc70f086a) (w 0xe40f185910b6a 0x531857e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(11,1261025489527685125),(14,1315106069726666765),(19,7674638256168252850309),(23,8117414157133615939717),(28,16711999512),(31,2150158270771006118231380328521732),(34,10330505465492771381255),(37,70126220951342822477824135),(38,8560262142083443753095),(40,113260906021007),(44,70125667436419623108542599),(47,10330320810210796642311),(49,10330559504839539302405),(53,21763099804354644795244548),(67,534855084150575985353580265617),(71,67),(74,386578382959305066761281567924922548912145),(75,262466260059102798556430442500),(76,45199187740554295383354310704821764100),(82,65894057934701073666195510),(83,235299515310100),(84,527424421231330254857652379796),(86,515044717463179285298995593348),(96,1035945575865442438),(100,702645110458204181),(101,990879339733262483),(102,75264155684709395523535049),(104,3914970572460414878002624829989001),(105,343046002946025078768844271994624469803033),(119,1474612),(121,12081062043),(122,9187519006130394824905),(123,7748474768760792842387),(137,207993875794555023565875363844),(138,788217906391629969),(152,954848893111279751),(164,212945636025492529259076435972),(165,7140101458947501073167453675315225),(173,117658348617879),(174,16711999542),(175,9335065929974743187604),(184,9335047914476721061916),(189,66498890031621679220834417),(193,2150128559605231334346751075393563),(194,41210733388109899868707539066578862216),(201,1126020867819806867),(203,968376734893375635),(204,1153060607929049304),(205,116010960257179),(209,11806335077677747380245),(210,1085497268072390852),(214,7647000798266015276209788128796680),(217,477902286114173899521553211533),(218,139104395583647),(219,11363577191111498047513),(221,66800826099900788803485832),(224,4462655056205404788154478449705044),(229,10330604557878645956628),(232,574474001627545014367587459225),(235,130869688240410236721250326),(240,10367633169960086642720),(241,16711999540),(243,557121078272726585324201902213),(246,279803768724151304958333386777),(254,980563370873363775201135149088),(267,10330469445491778330632),(276,6678442018044948668561),(278,2535581006945450569919611258986521),(279,9150310206077084893214),(285,2150158270771006118226982751887364),(289,75264524588061274209321094),(290,8855477605656192819332),(291,1932099771183996948),(294,102767107283359983127404598),(295,1315079681447600132),(296,1315106069726666756),(304,1080989266169634889),(307,125732454690528032190963780),(308,5050894464706615051717605921816744),(310,32040297616812779986280454),(314,465520164568314807582033346705),(315,1121523316177871012),(316,4706086068968265568331064403099785),(321,616561847306179091527486578713),(326,762601289780547599211818008582),(327,32038858770779428822024222),(330,132506655137961),(331,36574175336301699497377809),(332,986407079945412755),(333,187470759501844),(334,12483674284),(336,96725429056282854917668884),(340,117277168147375130568499204),(342,111225344837124888237309997),(343,1207024624592855044),(344,70126147164346734819516584),(345,12819341489),(346,131956026753228),(349,98967322140813),(351,16980582631),(353,574474002033400409435856502919),(358,86440004095051986280595478),(362,2292169806059954760060801288298528),(363,9261337509272361509036),(366,105014636109975),(367,113260906135695),(369,927846537203146886),(376,11806479192864682352657),(381,106115355779241),(385,1139543212245393585),(386,72845455265533977341075592),(390,58337201664471312951812238),(391,571997517233665424539738333316),(392,8892145892378008592529),(405,227799103071321209012989624332),(406,1121523315909525673),(407,30528513220542283947098132),(408,9187519003380944634048),(409,77380587629366377950445736),(414,12953395252),(415,1121523316110835812),(424,41210753640805919414334975967296200857),(430,3726571094801333297157),(433,105015240130715),(434,77380440014875893197103294),(435,307042076661112988414421516332),(436,124258908332187),(437,42041906555944420478323907749364359325),(452,106115557081245),(456,1153058409979633727),(458,76473450466229845700911272),(460,9445872497405053116589),(461,139102986444957),(466,9445872508950931841197),(468,1121523315842400468),(469,1080987620459790493),(470,1391681011582509109),(478,16711491636),(479,106115691282591),(481,869299744127836317),(491,2535581005434108737882547497992209),(494,77380107905922524700188817),(500,7932757550916841644097),(501,262473514794756239832910438404),(503,108311694327940),(504,109411205955716),(505,116008275722372),(506,124804368744580),(508,1531277205324800073),(509,13134644787616005333065),(512,1153048512697131215),(514,1531279404347588613),(515,33853944789817235360546820),(516,11953940565911115702276),(519,9187455935386055524416),(525,1031444175261311109),(527,1026937276964864197),(528,954875284611965060),(529,1026932878649892996),(530,1026937276964839556),(532,4462608014786180301107984052879496),(533,1017926779175133331),(534,12027736550504854511622),(542,968389382498336903),(543,140754468790479),(545,4888635188482085927538677278646419),(546,1035941177416278150),(547,1080995317645164718),(551,1265562078530797588),(554,99136381775375726545518600),(557,75264155675697797953896649),(559,309519165702374330993159348249),(571,15053020595190753755202),(573,112709740839044),(575,712789),(576,113809252466820),(578,120406322233476),(579,77380587593325485431103688),(581,12101532537847171063878),(582,4237620758465098451033610514185888561751359520),(585,1013427027905683604),(588,136905372786904),(592,1135044009858662472),(593,326706300680568425147752140303118639734809),(595,123617277219031559224901678),(597,16644751528),(603,2150158271677700482952799449350159),(605,13577312604388730724423),(619,12986944723789791436832),(620,981900731069595794),(626,277323052425788736680382013444),(640,75264155675697797953847497),(642,14228070484),(645,8449622214436684669076),(646,1080987069898621072),(647,547229949853873386807820992532),(653,8523418197930911826121),(654,2398355985748044677140),(660,3394583752918306299924),(662,623997044287580282018370068613),(663,1121515609998917704),(664,5050914272352001711553192079827136),(667,1040449725517127830),(674,257515709381291294091886379016),(691,70125999554385140944257157),(699,8892344063958369771673),(700,2398355985198288732180),(702,75264340174670879266537672),(710,1040455223679312073),(716,1139542661952815261),(728,136903426318420),(736,1139542661952872654),(744,1135030266232471708),(746,4464580493531446640672),(747,1153058409308414153),(752,12913148744694349021214),(754,555403963680349886941672969790262272868396),(755,12986944727638283509791),(756,9335133492215490920641),(761,30528513220560428170911769),(762,126457260597391),(771,1040449724912705683),(775,16980582493),(777,5131989433544352968066905574359180),(779,77380587593332631518183569),(780,13134644792563807584292),(784,7637744768020833730696),(789,567044850418962585529831628948),(793,1896074823731028036),(794,309519165813126863475016474677),(803,1035953272043544681),(805,1080990367828877417),(808,1080989268317249641),(813,1085494519158710445),(823,1121528813736173783),(829,136902150586440),(833,1044962122512515238),(835,1711473423597674603),(837,1135037413527888044),(838,29319845655362828647956497),(839,1878047777884643353),(846,4612194975767178092576),(847,14020088501504192389180),(848,1711436584655921197),(849,12987070831176628543513),(850,1648378493358686254),(861,1135039063399366860),(862,117658012811350),(863,1135039063399170220),(864,972895730502197383),(866,500914421643819640010504582637496452988972),(867,4612122911576070422557),(869,7674552683927042113669),(871,8892375605649576943782),(877,623994323171112632275012427829),(879,1013428127551529110),(884,61149599567606384201823987201292705840),(888,8302016733900569125010),(897,77380144848943670346965168),(923,240180014953544966570481205268),(927,37783101282034714451451936),(929,75566387090065758589608086),(969,1751936540138848260),(970,7010483411371720622227),(971,1769950938648330244),(972,62870636653085369849487502),(973,4612172464368527114300),(974,1751958533056086060),(975,1823994134176776196),(976,3578961113414436593686),(977,1842008532686258180),(979,2213847997219260776468),(980,8449599696438547349637),(981,8560320698774472466596),(983,3547445),(984,15973441695),(985,1319590975911280644),(989,13134568226422340100169),(990,3350797),(991,3350799),(992,3481873),(993,77379554463061318019834007),(994,1531277205727518788),(997,39881383643390443131807643919503704200),(999,3514649),(1000,4169401060404111065105),(1003,3318043),(1004,27807507699133690547486740),(1005,3514653),(1006,3547421),(1007,3383583),(1008,3514655),(1009,3547423),(1011,3252517),(1013,3350821),(1014,8449599696438547423365),(1015,30830043577577798159613956),(1016,12101532538946816909380),(1017,14352044320389790793794),(1018,1783483730447679532),(1019,14794766178158820032578),(1020,1819512527466643500),(1021,574474001738252496559116836999),(1023,18610672720312785016853349397329739785),(1025,1697903792319922201),(1026,562996686692261908),(1029,9445818464106941358256),(1030,584371778990724007074964283556),(1033,3547447),(1035,307041168527758110209454997532),(1037,1153058409979633854),(1038,9335169515514951745656),(1039,1121523315842400352),(1040,954875284611965093),(1046,3547457),(1047,3252551),(1049,132504104460445),(1050,1878069770868924493),(1052,3006815),(1055,12138466567739165966416),(1056,3481929),(1057,3514697),(1058,14942340130748496445506),(1059,262472003637517751443241058334),(1060,123159664394295),(1061,3318109),(1062,1121523315238412495),(1065,563009333223923780),(1066,3449113),(1068,414377898989232148),(1070,1134992872366907445),(1071,2515281262251981731506388558430236),(1073,5111711971772587458231506138464396),(1074,9335047913376740253780),(1075,14942245541958624911366),(1076,4868332964281059952614886513688712),(1080,9187564043226515685576),(1081,954843394345042004),(1083,1878060425221546052),(1084,70126147164360480325681288),(1085,3481957),(1087,37783101291044111051563044),(1089,4219216619733235869011128433573952),(1091,864771401797632064),(1092,1134987379439861884),(1094,33551602663459632861003820),(1096,502274387955860109465313565209502650130457),(1097,3481969),(1098,131951194325124),(1099,1260141845905153539117476244394433140417044500),(1101,981902380337037398),(1103,309521583554013555853260726297),(1104,123709488275606),(1108,80273342496822),(1109,1035947774888738918),(1110,111225344864159682556985361),(1111,99136086640974748803276808),(1113,574474002033265277804783894664),(1116,1076479072627450006),(1118,725163654659670032),(1124,8892362086054467592393),(1134,986407079945412756),(1135,9335137996365679403184),(1137,8449599694788474601619),(1140,1044961014946766885),(1141,1008886589873487968),(1149,981897982155882520),(1155,75264044959204008988835972),(1158,70126220906301878401376392),(1159,8892362091552025682056),(1170,77380587521266241387331744),(1172,117571946960034927953240108),(1175,11806353092076257116189),(1176,8302025743299115630788),(1177,900806791725064255),(1186,1139534415213011092),(1187,5111721883152247919017174500581509),(1188,138554573168781),(1189,4612122914324513988633),(1190,66498779337617298539855896),(1191,1013428127148531847),(1192,139103590424767),(1193,1139543212447031489),(1194,1031445275377049801),(1195,1031441426146336915),(1196,1085491220020134095),(1197,9187518998432538239112),(1198,9445872495206566863053),(1199,8523364128893101547655),(1200,111225787599526599590420497),(1201,5111761501162993580274487555162280),(1204,9445818460806795878576),(1205,1117012568181407864),(1211,1080990367829262441),(1213,8043744301370278731862),(1217,2157999185855599049440930674868546255255698690229544419353),(1218,1139531665762648237),(1219,10330505474288394600455),(1220,3136239255646682480669),(1221,8301994214252627615901),(1222,140753596367067),(1223,70125667467947571225632901),(1224,8744738593318865789014),(1225,1387177410411536413),(1226,1139543212245655771),(1227,42540184495352216104079567238062416041),(1228,563009331076177940),(1230,9298276022417515315320),(1231,1040450275608092804),(1233,120411020517526),(1234,7342659913237203632263),(1242,1012719580079089380500709834777),(1247,77380587633869427754893516),(1254,1085494519158907081),(1255,981897982156210240),(1259,8486475169637500305608),(1260,4464580475937247166496),(1264,1153016073345556630),(1265,8449599694788474871961),(1268,9445746396066402181280),(1269,1441187618040832017),(1270,1080989263015518262),(1271,76473450452711899523522708),(1272,1026930674324283446),(1273,616566985794377865346520776836),(1276,1116972980930379896),(1277,70126147096801536703266948),(1278,9445818456959310561487),(1282,124809201172684),(1285,29319845709414272392757277),(1302,257520848090832965900827885576),(1313,309519165702428384634584989728),(1317,15089914069593136472110),(1321,77682670870730423319306313),(1322,557138912068617926376648736870),(1324,896304297448521863),(1330,11806208974138932191261),(1331,1080990362527146038),(1332,16845750444),(1333,5132068674705623946038599567777845),(1334,2892057),(1336,563009333223923732),(1338,12953575596),(1339,8302025743848535761056),(1340,3416421),(1341,34156213174255431426113604),(1342,4464621025928227135520),(1344,1387155418501259289),(1345,8855513638850856059080),(1346,3383607),(1347,1265545583842869270),(1348,3416445),(1350,4612172460519766851616),(1351,1153058409979486409),(1354,7969952822025702842501),(1355,136905372655817),(1357,544759509646406076895413289100),(1358,68725181423645),(1359,140754468831452),(1360,972895731106177177),(1361,6936791021115222950025),(1362,703187724824897537175839735820),(1363,42540427933789595742189732397735125202),(1364,7969952822025367298181),(1365,7969952822025367494789),(1366,123709488275654),(1367,1387177408263856153),(1368,1387144422915022873),(1369,126456656355462),(1370,10268639296),(1371,139104932954332),(1372,810733705035423879),(1373,37887379407770423859180202151822680196),(1374,1121528813467656361),(1375,76473708396327772757753880),(1376,139103724863681),(1377,1013428127752904905),(1378,3121473),(1379,37783101282028116039344153),(1380,141303955292224),(1381,139103321833629),(1382,139102986444981),(1383,720663361554112654),(1384,10268639284),(1385,139104932921560),(1386,16711999575),(1387,169882935853116),(1388,117661971939383),(1389,15348127970173423058976),(1390,118761685950614),(1391,186926976696405),(1392,4169401061503622692881),(1393,968384431072067719),(1394,141295566651456),(1395,3416405),(1396,1139547611097391305),(1397,8707894651363880632489),(1398,4295409688),(1400,1040457422434017446),(1401,3514721),(1402,2892097),(1403,2629941),(1404,229251731456020),(1405,72845344589573134576918664),(1406,8053587992),(1407,3449173),(1408,136904701558952),(1409,1013427028241260745),(1410,140754468831420),(1411,972895730502148231),(1412,563003284097843229),(1413,139103321948317),(1415,9335137992516784750797),(1416,70125667467950870096281735),(1417,5866771765253798805646),(1418,1441256895997812768),(1419,8302025743848468701344),(1420,9445872508951536042172),(1421,262470492037476332793191841836),(1422,2398355985748044578848),(1423,968384434159108228),(1424,1013428127954018461),(1426,65287861030954679275782280),(1427,42540427881791579919349884147113296024),(1428,41210530509533317509903960959219826808),(1429,10268098612),(1430,8560262140434176327816),(1431,3416373),(1432,136349710483510),(1433,9445872508949925167261),(1434,1878069771674361948),(1435,2793781),(1436,382843355278901268),(1437,977391630326628438),(1438,2924885),(1439,7969952819276588228755),(1441,2398346974700163596320),(1442,29319845709414273399390228),(1443,3514709),(1444,4464580475937112850464),(1445,3088725),(1446,1139531666702352538),(1447,68010010412628728526020741),(1448,139103322153148),(1450,1260141845905153549028250851545997453872537620),(1451,972895731307806868),(1452,209460992057364),(1453,1711436585461260333),(1454,563000534983155732),(1455,563003283292266521),(1456,4612100382582011887636),(1458,11806479192864883712025),(1459,7969952819276588228756),(1460,176475643224084),(1461,7084252354570109820981),(1464,4612194980716792684617),(1465,37783101282028116576018457),(1466,66497856833787026402869393),(1467,1711436585461653564),(1469,120411020517574),(1470,4612100385331395133472),(1472,1878069771674361916),(1473,8560320698775009566884),(1474,1139547610023682263),(1475,1139537711398584407),(1476,57429658713499204602544152),(1477,1085494519158808745),(1478,1157562005512847512),(1479,711652310518341665),(1480,774707107509518478),(1481,34155733486830477711187985),(1482,3449161),(1483,5030552625516973389041000359534712),(1484,257520848090801439051752808456),(1485,17181941998),(1486,76171182117838041390874820),(1487,99136086640987943144570948),(1488,139100905971886),(1489,126035128763687424691183637),(1490,194072191664188),(1491,4612122918174146920480),(1493,3936420487164211529467521910377670074551181332),(1494,77380587570812985120686244),(1495,32644834507269867032854596),(1496,626470203729587025750044909702),(1497,1139534965237276850),(1498,1139531116677685405),(1499,9335097462319832735945),(1500,9335097462319832735908),(1501,1139534964633067667),(1502,139100905914525),(1504,14610298737421724516418),(1505,563009332753899549),(1506,37782916796576829731733536),(1507,8301958157964865118341),(1508,4464580495730469937225),(1509,563000536661000252),(1510,29319919527907518889558048),(1511,8302007727800557142149),(1512,8412616123095850721344),(1513,279805883643336832260650508305),(1514,16710631478),(1515,136903560536150),(1516,1445724207446794300),(1517,11806425167262682431505),(1518,9445818456959042052256),(1519,1080989263283986486),(1520,4612100385331395076128),(1521,4612172442924828983328),(1522,9445746396066468855965),(1523,2398355985748044546068),(1524,4612122919274463854624),(1525,9445818464106941382829),(1526,12987016787981905764384),(1527,106389641527147772022104089),(1528,37782916796577929578946591),(1529,1391662868097171476),(1530,139104396026076),(1531,3394583733124747935764),(1532,1153058409375523029),(1533,139104396026044),(1534,9335092916379678318617),(1535,3547417),(1536,1121528813937500361),(1537,6383334645262242160775),(1539,279805883643336819066108297233),(1541,574473397570256365454703108116),(1542,4612100396326712680473),(1543,563009333559468052),(1545,118211795820679),(1546,4612122914324849532953),(1547,1787965337157812228),(1548,1873515038850056200),(1549,1044961022799282245),(1550,71333560125763489279221905),(1551,208923115102300),(1552,136354877866039),(1553,842261101920100502),(1554,1017933926738911410),(1555,8523368657784918974599),(1556,563000535318700052),(1557,141303955292272),(1558,1026930671908069430),(1559,1441249191900200992),(1560,5571331088157394542612),(1561,1531305793096949828),(1562,7969952822025031950489),(1564,1531279404348022804),(1565,3579060207449779937300),(1566,1387155418031357977),(1567,136904500060260),(1568,136902621012040),(1570,279807698323500492044639010848),(1571,229254349103124),(1572,1153060609002299549),(1573,34155733486841473699938324),(1574,34156139369260889183625233),(1575,103915996954781),(1577,279804977834523939713378205728),(1578,138555177050236),(1579,1126020317661356189),(1580,990912328638914717),(1581,279803768724205352552310767636),(1584,8117414155484079988869),(1585,1265547233580154912),(1587,623997044287548752422864822472),(1588,29319845686869884097691656),(1589,9335097462319832473764),(1590,186930197864468),(1591,864776896871931929),(1592,1085494519158989007),(1593,8302007727800288780421),(1594,1040457421494231175),(1595,16913186940),(1596,34154847921514998585786385),(1597,12987070831177568067609),(1599,136903559659584),(1600,154487558414356),(1601,15973703870),(1603,959370086870974611),(1604,19647332181193240051105812),(1606,702614874425565238),(1607,140754468847806),(1608,57729344125858038400942105),(1609,1121528813870317761),(1611,111527576292024697709862929),(1612,309519165702320285048851537928),(1613,8215069157966257656968425051930630),(1614,74962108724252676436459620),(1615,15973769406),(1616,1121517267924459716),(1618,229252201357332),(1621,8560320698775009263749),(1622,19647258394216945212899336),(1623,37783101264017566357487648),(1624,10330415389651463372805),(1625,66498779238544706425299091),(1626,1711436585125814325),(1627,7047444454062500708488),(1628,72846082459336082153635976),(1629,9150666049822886010953),(1630,139101174472878),(1631,62870636635070971340005509),(1632,70126147164342885991891080),(1633,1134992872366907446),(1635,140749166706847),(1636,9298185943824139460677),(1637,1085494517682479270),(1638,13134590744420476887108),(1639,102762421323924269040902169),(1640,99136086640987943144554504),(1642,3579051193653321211912),(1643,17181941950),(1644,1080981019094589574),(1645,14647012062339038109700),(1646,123314603042287727034376258),(1647,633901773380059439514267467926),(1648,12986944727639021322271),(1649,815247201609703581),(1650,5071147160726861750030740984340614),(1651,968373436358566035),(1652,9150454357554480742416),(1653,1531277205324406809),(1654,106115690315806),(1655,12986944727088862855199),(1656,10330559504839942021139),(1657,1080994217999442092),(1658,27808430045344575414018068),(1659,7932955723595909308551),(1660,16980123807),(1661,725166955476254736),(1662,9335065929974743187652),(1663,65289669037080275546341511),(1664,1153060609606656188),(1665,972895731106570441),(1666,626467786025512740781800366233),(1667,36574175444402937182822425),(1669,14942159953224739758086),(1670,76472970819351584565690561),(1671,1040457422433755271),(1672,62871559003799854209179781),(1673,16980123838),(1674,16711860417),(1675,911201249501394458749705191504),(1676,53199119357155448965939336),(1677,29319845709400527020957716),(1678,12987016787981905797152),(1679,1117003217701371920),(1680,869283249304879120),(1681,11806479192865823432736),(1682,12987070831176964505632),(1683,8117535783463566090397),(1684,9150553421901131186296),(1686,299484210213223333887750577621363996172296),(1688,118211795820694),(1689,16980517102),(1690,16980517095),(1691,16980517054),(1692,1396146124343336982),(1693,66498890031623881197068435),(1695,1878056576125411405),(1696,37782510914143669815861273),(1697,9335047910077265846336),(1698,4611924725152235003912),(1699,8892375605649107067056),(1700,168797668150216573936684183442075429158916),(1702,86441664311034065799340054),(1703,8781695141208057897161),(1704,1085494518957662409),(1705,990910129817288852),(1706,108312969494662),(1707,881451090740431394915691765796),(1708,11806479192865621934111),(1709,99135754568056224505602065),(1710,76171551124778208997146814),(1711,990910129816895557),(1712,1040449725718405270),(1713,58033051464416524497231897),(1714,544997683828957251),(1715,1085495069048881318),(1716,8117535783463230546077),(1717,118761685827607),(1718,623989487689483388551901184148),(1719,139104395993295),(1720,72845418376549429549342860),(1721,9335079439122209964189),(1722,981902929958609095),(1723,72846304040972138896236740),(1724,136903627808966),(1725,9150490364358582894712),(1726,118211795796118),(1727,19647332235236435579551764),(1728,9335169515514481582200),(1729,9335115471767049961629),(1730,257515709381282286892631638024),(1731,139104194404511),(1732,1153040266292764879),(1733,127008023158985),(1734,5030428807029197617490431284813844),(1735,9150670547930928717944),(1736,68916741670855888258367620),(1737,123314344747336099095494722),(1739,8560329705972452130985),(1740,11437274089914821238809),(1741,7969961829221736317074),(1742,8412697195593711812805),(1743,136905372786785),(1744,140753663000735),(1745,15089945617330784911409),(1746,4612172442925433061408),(1747,19647073881740212246355976),(1748,1121517267924459668),(1749,1121528813937418453),(1750,4612194980717128228937),(1752,1387164214124249093),(1753,111225787599528250737033264),(1754,37782510914142568894898198),(1755,29319587319862861882433561),(1756,12987070831177568362525),(1758,29319919473846178935898120),(1759,8560329699925943435414),(1760,1134960438653132854),(1762,1878069770600489028),(1763,959366236432547868),(1765,959376134184804486),(1766,968391031363379333),(1767,16980582620),(1769,4868352776762445137906007257776264),(1770,15436906723),(1772,972894630655205523),(1773,13134644792563942072388),(1774,1153060608935772366),(1775,16980492513),(1776,118211661054084),(1777,139104395894989),(1778,62870636662092569238446220),(1779,139105000005825),(1780,53198639737299335484866695),(1781,136905372795096),(1783,2069018730951779147328130038013958),(1784,871608923411475773052359835680),(1785,1067478469435760772),(1787,12986944721041146249247),(1789,12544240884268098854917),(1790,1121527164670107874),(1791,1076486768202145926),(1792,1076488417469587590),(1793,557138307531939158265110757527),(1794,981886983952621719),(1795,12986944728737324933137),(1796,9445597760783675277468),(1797,9335065929974743072916),(1798,9445872513900143747292),(1799,9187564043776405520481),(1800,37782658519637950900740149),(1801,8855405546411947974813),(1802,10330505479785952755729),(1803,1878069769794920477),(1804,139103724642493),(1805,1589824000480419869),(1807,15436415031),(1808,950370032562618505),(1809,66499000721093323551645828),(1810,229256563884124),(1811,16644374583),(1813,62870636653085369849487496),(1814,9445746394417000358045),(1815,1878056576125411401),(1816,9187550532977523703905),(1818,1535784654316535844),(1819,1121526065091354820),(1820,837764099362398351),(1821,972895731307823254),(1823,139102516682909),(1824,1121527164602982497),(1825,9187518998432739565764),(1826,990910679707459780),(1827,136903627808918),(1828,1031448024424554697),(1829,99136086640974748669124625),(1830,9335137998564702724284),(1831,77380144848956865694474416),(1832,12544240884268099248148),(1833,1121514519011033236),(1834,114859759342597481028755488),(1835,16980418753),(1836,9445818456958974894240),(1837,1531276106215890964),(1838,1126026915805282482),(1839,1153058409375604949),(1840,990910679573217413),(1841,131954348261448),(1844,27808430103891370167156756),(1845,3579051193653321211926),(1846,5111721882547748115721712494100628),(1847,65287861030954679141466247),(1848,10330613566177009647636),(1849,11806208971389683367967),(1850,15089819494550180372486),(1851,810733705034899477),(1852,9445818456959310553289),(1853,8117540287063193264261),(1854,1139528917520589001),(1855,1139543211976663185),(1858,1044962122311262409),(1859,140754267545831),(1860,206716307120201),(1861,118211795476633),(1862,1139537714687090857),(1863,140753663287486),(1864,1139534415481462938),(1865,69218973103236599478550661),(1866,1387155418836803613),(1868,8449581680390569533588),(1869,138555176222816),(1870,9335178530960543547549),(1871,8855473093258928529472),(1872,479138343962291102634094280808997119688736),(1873,8781690629361354981542),(1874,1013429776953188487),(1875,6641530511650326749316),(1877,4462627823036804602467986711912581),(1879,1153058409308422345),(1880,972894631594926228),(1881,237502900961340),(1882,65289927286993155009855620),(1884,1040450275608510671),(1885,15975173132047370936345),(1886,76473450461726246140805320),(1887,1153058409979633880),(1888,1153058409308528856),(1889,1013430876397641885),(1890,1067421837338255380),(1891,136904768757976),(1892,1878069770264682541),(1893,118761685926023),(1894,1080994217999245484),(1895,972895730904850567),(1896,11806353092075787255839),(1897,136903627808903),(1898,11363757346092111798297),(1899,131957436235919),(1900,1135012671898681519),(1903,968389381894430855),(1904,1121528813937500375),(1905,309519165702428384634585186336),(1906,9335137996365948010660),(1907,131402243891334),(1908,9187491979584290939037),(1909,1130524467044843668),(1910,9335137999112780685444),(1911,10330613570575056158737),(1912,1153058959668330702),(1913,1139528917520195737),(1914,15436791929),(1915,72846340893922941463986312),(1916,70126220906298579530875015),(1917,138003206561927),(1918,11806208974138932191257),(1919,1085494519158989001),(1920,990910679572783251),(1921,77380144857966262831538351),(1922,136354877866071),(1923,8449581680389965119635),(1924,1040457421158686884),(1925,9335169517714511872120),(1926,16644882519),(1927,120960977617050),(1928,16980517071),(1929,7342659913237203697799),(1930,120410953269398),(1931,8781695141207319584934),(1932,61151627840759837748313717404443615249),(1933,111225344864159680946511889),(1934,1135039063399170237),(1935,120411020517511),(1936,1531292598890307652),(1938,1031442526463664276),(1939,1010191112170186327141122588703),(1940,126458870366263),(1942,70126147164364328548991125),(1943,7933032301282316247190),(1944,1531292599292960788),(1945,12986944727637813633041),(1948,4462657532085520261415322724122737),(1949,1585388571379499040),(1950,8449599694789079015572),(1952,1121523864859910337),(1954,136905372786914),(1955,1153058409174278345),(1956,207266331328604),(1957,131957302001805),(1958,12987016787981436035104),(1959,8560320689428623818916),(1960,62870599741582824055120008),(1961,16912449657),(1964,1157556511042060466),(1966,1753209),(1967,137454457053343),(1968,16644751480),(1969,2031830),(1970,123159664599136),(1971,9335178530961348853917),(1972,9445818456958303469725),(1973,1139534415213011140),(1974,118761685328007),(1977,124809067028678),(1978,1022438075987951764),(1980,3925101313739088702876491449669232917922283552),(1981,1139547611097530584),(1982,977398225181523992),(1984,9150292209824074612856),(1986,262463237744553761983627837444),(1987,1747451633954234372),(1988,25692072022796618007052313),(1989,2535581005434293326926522182180889),(1990,136347495350296),(1991,8892402627796626940069),(1992,1040457422299537541),(1993,111225344864159682557190192),(1994,1040456322989613257),(1996,10201538584),(1997,16644243480),(1998,633901773380077451713015414940),(1999,45943793268270233488375861),(2000,954848886466486293),(2002,7969961801733610045575),(2004,8560329705974398263431),(2005,119687567288493311217205314),(2006,1067476821242126496),(2007,990909029500002437),(2008,66498890031625530464845957),(2009,8117526774614708363397),(2012,132506655170726),(2013,8707903660214080315556),(2014,1071984270166999175),(2015,1040449725516734599),(2016,10330316306611035054088),(2017,1531332181376016404),(2018,1062977070778040357),(2019,532374064956500097926746407047),(2020,279807698323392388059114111008),(2021,1139534415213011077),(2022,1315079681447600149),(2023,3568289390562598732611920067987327424508715033),(2024,11806353092076257017881),(2025,1711436585126027349),(2026,972895730300870809),(2027,1035941177416278183),(2028,9335083938325132976273),(2029,7047219245488460496928),(2030,1017931177758515355),(2032,8302003224201131188381),(2033,8302025743298780012704),(2034,8302025743848065704081),(2035,1711436585126060123),(2038,1711436585125765173),(2039,11806425149670295044141),(2040,11806479219254303899693),(2041,96718677692073663508422681),(2042,111225344864159682288812109),(2045,274854728760860953956114251806),(2046,4103490942106211058262652449132422841909133342),(2047,12101951378661038481481),(2049,14647097636781151133702),(2050,16980385982),(2051,13577884560991651110985),(2052,990898029215531060),(2053,111225344855152482161532945),(2054,1711436585125814331),(2055,59847953106111429574983815),(2056,8892371100950370828488),(2057,9335137994714801275044),(2058,14610298723676822274079),(2059,77380587593330983257538729),(2060,139103724904623),(2061,14905446628856175190060),(2062,626467786025566774630070681732),(2063,119860593524790),(2065,1085493419445690537),(2066,119860593524904),(2067,12819202207),(2068,684593876228808725),(2070,59243416400319521383055493),(2071,14020088505352482988085),(2072,14905446628856040955950),(2073,8264952076524132671509),(2074,1040457421158785193),(2075,52896740328292604724740232),(2076,53199193144132843315757192),(2077,36573843402976072084668436),(2078,66196547657539709675143308),(2079,76472675441731484377055377),(2080,17614096554156082120668585983861948447),(2081,140754267267271),(2082,9445858992104333172870),(2083,10330505479785952739345),(2084,17614096554156082378927485722017472516),(2085,981897982155915292),(2086,9445818456959310487712),(2087,9335178522163913654445),(2088,126454038732824),(2089,69218862422775455957721223),(2090,9150287705672744869909),(2091,76171182104311845520310405),(2092,5111761501465224958596606862622853),(2093,309519165702374330993159118865),(2094,56825896815999337094086789),(2095,9335097462319832473769),(2096,8892375605650314879142),(2097,9150598491985956544632),(2098,9150598490336890331256),(2099,27808430090378922017603604),(2100,5030423864941480082096185101459478),(2101,9335137994716478775460),(2104,1121523315976298665),(2106,3023169),(2109,1884247),(2110,37782510914131023553019924),(2111,6678392464703473762332),(2113,2292184663456931848695686485114912),(2115,1531270603892400133),(2116,34154847921516098097430545),(2118,137452846563503),(2119,5111761501465225093730987721425028),(2120,279805883643345844957060694033),(2121,77380439974340744818532511),(2122,139103724904655),(2124,136905372786917),(2126,9335183037310157815977),(2127,4612172453920750608413),(2129,574473699433001609407595872390),(2130,75566719199002082642485398),(2131,1062975419631083653),(2132,1153060608197173407),(2133,1121524411662123080),(2134,1085494519158907076),(2135,1535774206540029981),(2136,8560320698774204096645),(2138,2535563671855448907461402672087084),(2139,12987016787981905371153),(2140,1121515610669908022),(2141,2150098845719631791801134525636612),(2143,77380144799408472895103136),(2144,851279296895164548),(2146,837764099362381959),(2147,9150287688079015387221),(2148,6973107968236325093396),(2151,8449599694788474675347),(2152,1040457421494231173),(2154,62569032400989367489888392),(2155,981897982156275784),(2156,140754468774081),(2157,77380587588807585776345142),(2158,71636566447463096423882820),(2159,76473745654667421163258044),(2160,1085497268072390820),(2161,69823915677937673894011027),(2163,7084410015749225414812),(2164,9445872489157440684189),(2166,1000352269977598010409617891360),(2169,12544276920213017632788),(2170,1139540463332327612),(2172,10330469431197724491796),(2173,8080529676185585819798),(2174,8412616123651780976745),(2176,137452846440607),(2178,136904701681871),(2179,132506655138011),(2180,1153060608063275196),(2181,1044962121036120230),(2182,8302025743848468381841),(2183,1589788262325731348),(2185,4706086069875033720009534223843460),(2186,70126147164368727669645445),(2187,5132063712366074191956375471661081),(2188,66498779238544706290983045),(2189,7637807818416556523665),(2190,1040457422299799716),(2191,7969961822624666550406),(2192,122112871452844249915441172),(2193,239478005799084820490659234402112782990398207102697478),(2194,1026935627428962436),(2195,96717644530288697423372305),(2196,74961259836229473207877752),(2197,7674732831760427630725),(2198,1031444175731146949),(2199,564567156877952006079993413780),(2200,36573843402994766265679897),(2201,9224362942036186472595),(2202,564563529583925776382690467982),(2203,17614238568165740544017971682778382365),(2204,61964864567030738534408327),(2205,4868335444392969322969178897121424),(2207,12986944719391476154397),(2208,990912329042010308),(2209,1139531116745236676),(2210,16107118704),(2211,9150485859658302169097),(2212,527425932573040667241065750621),(2213,864776894456184885),(2214,105565935476894),(2215,8486488680986473775304),(2217,8449599694789079015577),(2218,619038332069025138612641415348),(2219,120410818732189),(2220,8449599695888791535749),(2221,633901773564567414846898421929),(2222,8449568167941815607444),(2223,123708951240879),(2225,594281345077933879172640866501),(2226,70125667463443971597992071),(2227,1000352269977598010409483690016),(2228,1062975420302393508),(2229,1000352269977598010409147957277),(2230,435580207154399965940830382033066233430045),(2231,8449568166842304110745),(2233,3568273057008844520987282489614878585668354080),(2234,36573843258877928318148633),(2235,123615100264518088329838596),(2236,15089733919008555704326),(2237,69218862422772157221511304),(2238,8449626716386238996644),(2239,1080973869852729398),(2240,1044961022799651021),(2241,594281345004146902877802709192),(2242,8486484173537817460935),(2243,4706086071084070274140598082797721),(2244,1085487370991116421),(2246,33853833920188962826453008),(2247,14647043593583743614985),(2248,343040685466027991641699281211697637982344),(2249,1013428127752855750),(2250,8523413693780588830886),(2251,136904768757975),(2252,10330559516384881221654),(2254,106389051208812818512216095),(2255,77682782190736253192970305),(2256,4612122903329061986333),(2257,13429734148748914237484),(2258,12986944728737795022865),(2261,1139542662556950734),(2262,1581209),(2263,16644882552),(2264,711652314142883973),(2266,13023815693936053395461),(2268,8707894644217054830756),(2269,1044962122311327951),(2270,126458870571104),(2271,139104060407996),(2273,137455128600769),(2274,4645228938148338070026940875079752),(2275,118761685827763),(2276,972895726811005060),(2277,9187491975735597891741),(2278,9187469457737461080260),(2279,14363033654),(2280,1121523316177797284),(2281,1387177409069359124),(2283,623997044287571273169042440361),(2284,11806479192865823432752),(2286,1013428127618572441),(2287,80273342496889),(2288,36573843402994766265679903),(2289,19647258425753687946420244),(2290,69521536649080877033783430),(2291,1035942826683719814),(2292,9150666055327424184510),(2293,80273342496871),(2296,1711436585126076507),(2297,208923115102268),(2301,11806425149670160539665),(2302,532377692803698932158942093332),(2303,1013428126947205273),(2304,3136216737647471829014),(2307,139103322202328),(2309,7969952822025367265413),(2310,762659319474357773715938648108),(2311,14499438108649850052614),(2313,106390084249001693230407705),(2314,12987070831176427577376),(2315,9187564042126802657476),(2316,4611978786491584512032),(2317,995412629462950021),(2319,11363757328497979400217),(2321,11806479192864883712017),(2322,9187564039927376838863),(2323,122406174444903459155132420),(2324,8892371098751414640836),(2327,9187509990133503131796),(2329,896314743211597958),(2331,8892375605650248040624),(2332,1135030266232430748),(2334,118211795796121),(2335,17614238573113873849913672600012554271),(2336,116561655931021),(2337,1121514519010648196),(2338,17181941980),(2339,136903963369685),(2341,12986944720490987782175),(2342,16980517084),(2343,1878056575655550996),(2344,7895909108658213396501),(2346,14647012049144898576388),(2347,594281345004146896828609216646),(2348,1080963426908545158),(2349,71335183677961896652873934),(2350,136353804877944),(2351,66196658576715274691739783),(2352,1013431426489106600),(2353,37782916828106974120386613),(2354,69823435981488475943780484),(2355,9445746394416597704849),(2356,841887784256970507512711421961),(2357,16980386012),(2358,16980385949),(2359,9150598491986426708088),(2361,4462645154196284682130860201312392),(2362,72543150154257864512987270),(2363,1711436584253612092),(2364,1012719580079057849254460727304),(2365,343039356096065244229504787093834630758533),(2366,8523427210626784854149),(2367,1139534415548580000),(2368,1153045214162165920),(2369,15436030054),(2371,633901168695811223512392851661),(2372,70126147137343278460076165),(2373,9335178530960543432861),(2374,8080529675635695755414),(2375,70125667467947571359850663),(2376,1121528813467656393),(2377,138553901154359),(2378,3726625148993857298457),(2379,9445746394417134690464),(2380,9224385467181551575197),(2381,17181663422),(2382,1544941851038667772241983729060698915061015881085256704148),(2383,138553901154425),(2384,123709487784083),(2385,9335020892328060952733),(2386,70125667467950870095790215),(2388,122416283436329225825755142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b545138619145d 0x3e4194880710f6 0xa2c12485310a76 0x11bc02d8dd3019e) (w 0x1dd41a7827300ee 0x3abc334870f0932 0xfdc21c80f50a36 0x140401c816124be)) (q (w 0x3340f18321140a 0x16443ba80d2819f 0x18fc09786f70a76 0x12402a8c5708de) (w 0x1421c80cf02b6 0x78c19081610016 0x1c3c38482bf0072 0x140428d8eaf0cd2))) (q (q (w 0x33e0668a0501ea 0xafc01c80d303c5 0x2b542d2891481a7 0xa640adc81f01a6) (w 0x14c429c8e6107de 0x281406784990eea 0x1c3c75785010a36 0x3452067c0f5019a)) (q (w 0xf5a14cc0cd0a36 0x2714467821b06f6 0x78c01c8ad5144e 0x24343b383af1092) (w 0xd3c36b863f04fe 0x5840bd85910532 0xe40ae81e30642 0x3d428d86690e12)))) (q (q (q (w 0x33428080cf0862 0xd3c139910a82f7 0xe40b0817b1e82 0x140433481e30642) (w 0x4a3a0bdc0cf0862 0xa662188ccb09d2 0xd3c14c8ad5145d 0xc8401c81610cf6)) (q (w 0x146c334844903c6 0x56a067c0cf019a 0x5ec37080f50a36 0x19a47a080cd019e) (w 0x2b5451940cf8a02 0xafc066851b019e 0x9fc7b99194819b 0x33463b843512b6))) (q (q (w 0x9fc4ad40cf857e 0x33c1a7415ba32a 0x78c190803902c2 0x328424e8e42819f) (w 0xafc4c0417b8816 0x33c1ebc3490533 0x3ac40758f58819f 0x20c31e83f10a2a)) (q (w 0x12c7188eaf04fe 0xd240ad83310816 0x3f22025c669019a 0x86c1bd82f50d2a) (w 0x2b544e288cf145e 0x11c426684f509ee 0x56c198840b0096 0xe40f18e310d86))))) (q (q (q (q (w 0x33c1a480cd0cd2 0x171c24c80d28097 0x5ec067d1cd0b22 0xd2406680f50816) (w 0xcfa069c70f08b6 0x3d4069815b0096 0x56c0ae8849019a 0x34e7ca804b819a)) (q (w 0x34c1d4840b019d 0x3d4025870f0692 0x336580804b819a 0xd3c06687750bad) (w 0x58402581e30642 0x19a4763404b8072 0x13cc15a404b8096 0x33e2d0869e819b))) (q (q (w 0x15bc2ba82830071 0xafc02584a10ac6 0x57439081e30892 0xe45af81e28097) (w 0x14ac22585f081a7 0x1f3c5a38af302d6 0xafc0258a110072 0x3a541eb89d481eb)) (q (w 0x288c2cf80f51012 0x41415f821101a6 0x78a07ac1e30072 0xcb44b7415b953a) (w 0x56c50a8a130abe 0x3d615f80f51d36 0x16b42dc912d1b39 0x2ab445092471c06)))) (q (q (q (w 0x56e2888eb90096 0x5ee763866b12e1 0x2dda13fc0f502b6 0x2abc3d788b7070a) (w 0xe40f182bf1d36 0x24e453289c68507 0x14b4760899f0eea 0x126451d8283146a)) (q (w 0x2abc5978825070a 0x5740f182bf1d36 0x3d413f8a250072 0x15ac2ac8a2484ff) (w 0x28ca13fc0f504fe 0xa0e13f82bf01a6 0x3b4c72380f107d1 0x39047608f591592))) (q (q (w 0x156415f86050a5a 0x391a196c6e10a22 0xd244ea87a1026a 0xafc06981e31302) (w 0x3d413f82830072 0x1bcc187925a81a7 0x39046388d0f1112 0x3afc15f86051f22)) (q (w 0x78c1908c93069e 0xe40b085590cc6 0x15644268a9481eb 0x12c483427f8a22) (w 0xcc613f82838ab2 0xcc407a832d14c1 0x5845c640f5857e 0xcb60f183210072)))))) (q (q (q (q (q (w 0x181419fc31d1eb1 0x9dc84743a99c82 0xea414e902304ae 0xcb47d488890db2) (w 0x197430282bf0096 0xcb21f4cec11c82 0xfa428c83f31a1e 0x1b5c20d432d9d82)) (q (w 0x1afc660863716f6 0x9dc313802d0de6 0xa641f4c25d23a2 0x19747208ec1065a) (w 0xcba14cc2bf0c0a 0xbbc2f987f519b6 0x2d1434c88911f26 0x298426e865316aa))) (q (q (w 0x21044358982865b 0x216c42b8ae717fe 0x13743298b451872 0x1cac4ea821b1856) (w 0x33244c0866b0692 0x57404782991492 0x4340258a1114b6 0x78c15f8a230072)) (q (w 0x1c24394875e8533 0xafc4c0866b1c62 0x1b0c366832c865f 0x275410d835d065e) (w 0x284452d815d011e 0x29240f18039021a 0xf5c02582bf1992 0x3d414c82bf1446)))) (q (q (q (w 0xe2415883e68533 0x1dd436c83c7198e 0xd9c17788968563 0xddc1b7808f1636) (w 0x331c1d4829c865b 0x189c6aa82570a32 0x41c4687865d1c6e 0x1adc847432f8c0a)) (q (w 0x8846118cbf053a 0x225c17582f511b2 0x4fc4a1832f0d26 0x2604838810d026a) (w 0x5740f191052306 0x39043618a610072 0x18145088a5b1446 0xf5c4ea90990096))) (q (q (w 0xa6432e80f5057e 0x49d44a1432f8bc6 0xcb4920924b038a 0x164c79691d104ee) (w 0x3d34124836d0b22 0x21d461e8a8117de 0x5943e48bff165e 0x26046879105065e)) (q (w 0x275410d909914c2 0x197472086c307ae 0x43414c86090c0a 0x296c49180f51446) (w 0xe40ae81e31422 0x128a07ac04b057e 0x1c01682b71106 0x423c2be86bf07ee))))) (q (q (q (q (w 0xafc0f1803923ae 0x1974302804b1382 0x7e40aa8c228533 0x95c6da8895053a) (w 0x343c14c827704ba 0x390436c859d0a3e 0x12c30291052306 0x305449685e30cba)) (q (w 0x3492196c1e30072 0x81c196432fa21e 0x1b840868967065e 0xe460a89c109ba) (w 0x365a196c04b03c6 0xa6413b82571846 0x39040fc86d72306 0x178c32e804b0c0a))) (q (q (w 0xa66370851f12ce 0x24b414c8bab1a49 0x13741968135027e 0x27042ce810d02ba) (w 0x78c01c8c150096 0xa647a289d08533 0x78c01c8c150c0a 0x367c6d689d08533)) (q (w 0x270448582991392 0x12c0f18039182a 0x171c4e7429981ea 0x343c443830f1e02) (w 0x9fc1988eb9069e 0x270c48585590a22 0x78c190803902c2 0x171c007432d8532)))) (q (q (q (w 0x2252198c30f1e02 0x32821d4c3310d9a 0x44b4825925b0952 0x3ae41d48011061e) (w 0x18142ac85111f22 0x365a008cd0f0cba 0x423c35b8f59063a 0xa72187c6050de6)) (q (w 0xc3c3138257067e 0x343c02588730a32 0xafc302865d0db2 0xafc76083e9061f) (w 0x36218ec65d0c0a 0x164446681c11dce 0x3f2415b8bc505ea 0x2a0c35f8f1d09ba))) (q (q (w 0x27fc36185e3143e 0xe446d241c18d26 0xb434987290382 0x474413b86272482) (w 0x86c15f825d1e5a 0x197430281e306f6 0x70601c804b1c82 0x31c481186a90885)) (q (w 0x884773433f8c0a 0xa1c46680df01b2 0x9dc24f82eb05ea 0x423c4a484dd1f92) (w 0xafc349833f143e 0x197430280390436 0x12c4ff8e410d86 0x24d219fcd0f10e6))))))) (q (q (q (q (q (q (w 0x95c58e83b72126 0xc3c19f86270492 0x44489831d0382 0x86c14c815d1a1e) (w 0x78c196837b0072 0x390432e860501ea 0x78c1908161069e 0xc920e0c0d30072)) (q (w 0xc761bd830f875a 0xcfe0b480fd231d 0x2ddc45b8bff1ce2 0xc7412587f519b6) (w 0xed47078a1f0d2a 0xdec04783af0762 0x286c4ff821b06ba 0x57401c81e30096))) (q (q (w 0x336c022833a869f 0x37c423b8bc10f46 0x33c3a086110b2a 0xd7450d808f1b4a) (w 0x3f490c804b13fe 0x57410d837b17ce 0x20945448823150a 0x2bcc4138855172a)) (q (w 0x78c01c8ff31056 0x33c3068da4819f 0xdec01c821b2432 0x19ac1a740cf83c6) (w 0x33e50b896f019e 0x24fc1a7c27f133d 0xe462ac8499123e 0x3e2c1d6c591248d)))) (q (q (q (w 0x24621ebc03903c6 0xfa62ac893b069e 0xf5c488834f1265 0x5741db839107d2) (w 0xd3e2ac80f50096 0x35b434a8243123d 0x1413f87451232 0x2a246d48d910b22)) (q (w 0x3fcc5f3882501f2 0x33c2ac8511069e 0xcb410d837b0382 0x12c15f80390532) (w 0x78c06980f50bc6 0xa0c13f8904819f 0x1dd476041c18692 0x240a0e0c1c10ab2))) (q (q (w 0x4fc0338d2119f6 0xf3c0fc816502d6 0xbac36186e88487 0x206c1f3876504c2) (w 0xd243ba82bf078e 0x4fc1038e6884c3 0x90c1a48261124e 0x1ebc449832706da)) (q (w 0x394442d885717fe 0x78c086859d07fa 0x30fc01c80f502ba 0x12c62081c10b62) (w 0x78c19082b08487 0x986111865d0c0a 0x249c09f8207065d 0x24144be826109ba))))) (q (q (q (q (w 0x390407a815d0692 0x78c01c810d0486 0x18147a281c10b62 0x12c0678c410486) (w 0x143c2fe40cf81a6 0x409421d8d6b24ce 0x12c11c8be52502 0x157c01c81e3021a)) (q (w 0xd244b989050f1a 0x7061a4897281eb 0x90e2af878d1d81 0xb0c75c833111d5) (w 0x1564288827f0692 0x19741218a15122e 0x180a121c0f50c0a 0x16f48e5827f224a))) (q (q (w 0x16c42af804b0a22 0x244a130c78d0472 0x7042af826102b6 0x56a07ac0f50486) (w 0x126448f41c18abe 0x24640e0891308be 0x12c01c89111216 0x25820e0c55f03c6)) (q (w 0x285c50f88cd1126 0xf547c4882913fe 0x194c5e9424386f6 0x274449688c707fa) (w 0x90c4e089c91386 0x17f41ee83af03f2 0x12641d583651dd2 0x5740f187730802)))) (q (q (q (w 0x7042af804b0072 0x56c15f8e9b01ea 0x4a5401c415b8abe 0xdec51a804b1406) (w 0x70615f8e9b03c6 0x3e449c820523c5 0x144413f8d91133e 0xdec0e08a150ab2)) (q (w 0x5740ad8917138e 0xafc74d804b0072 0xea20adc0f503c6 0x144413f80110586) (w 0x4632e86050ab2 0xc8494e825d1e59 0x181402582bf03c6 0x3d6466341c18cba))) (q (q (w 0x3cb407680eb04ae 0x343c94e81c1112a 0x3bf449c822112e6 0x2d7441288d10b22) (w 0x4345408b2f18f2 0x28ec36c8011142a 0xc848828f451bfa 0x1974302803902ba)) (q (w 0x245c0258a0302b6 0x78c07a89c706f6 0x465a008c2bf1d36 0x33c0ad80110cba) (w 0x33e5eb801181a6 0x39c3b9825713c1 0x70494e8f2d0266 0x303477e8591126e)))))) (q (q (q (q (q (w 0x2cbc412832102c2 0x1f3c82388cf046e 0x28cc1bd8a811012 0x78c086815d057e) (w 0x245401c804b1402 0x18144b8865d01a6 0x4406789c51426 0x3ae008804b10e2)) (q (w 0x2d1c0758c39144d 0x284c0868a811012 0xdec0258a010072 0x28cc0f180cf138a) (w 0x5ea067c2bf0022 0x33e00880cf0ad6 0x369490c86931f89 0x92418740eb86f6))) (q (q (w 0x226c92d82770d26 0x3ac1db893722ae 0x197430280d3122a 0x3054509837b0436) (w 0x28cc0678a25220a 0xe40f182bf0022 0x34e0088c7f02ba 0x440678d9f1449)) (q (w 0x289410d8c7e81db 0x33e0088039019e 0x2ffc3fa918f02d1 0xed41d8833901fa) (w 0x36944cc824b116e 0x27141bd831d196a 0x1a5406789710692 0x34c51380ed145e)))) (q (q (q (w 0x445008a331456 0xe40ae81e3011e 0x1fba008c04b057e 0x2b540084039808a) (w 0x4141c289988023 0x33e38f8a288097 0x1c8460091971401 0x3b638f8a1881a7)) (q (w 0x178c06990b91bd5 0x3d638f88e481a7 0x269c2af87211401 0x5768218ef082b7) (w 0x28ba0adc15b1d8d 0x284c4e28a27158e 0xd34008907b11e2 0xd241a180ef1cbe))) (q (q (w 0x1dcc06991971e8e 0x56c2ba8ad318aa 0x36243e188b881a7 0x269a0add1ab1bbe) (w 0x34c34090ab0e3e 0x5ee322863481a7 0x15320e0c5bd1e01 0x302a0f1c51902aa)) (q (w 0x2b5c55742438492 0x3a949524261870a 0xec44944277856a 0x428c002911284ff) (w 0x4429e8e21068a 0x255c20886750af6 0x16cc672853a8507 0x4470f42998e5e))))) (q (q (q (q (w 0xafe1c980ee8563 0x14a2158c2b112c9 0x3432161c10f070a 0x1e2c2b585bb0666) (w 0xc3e370867b0892 0x3ec218eca590181 0x1444561432da08a 0xcce008898c8663)) (q (w 0x17c21a1cae71e61 0x13145cd4345a21e 0x155c69d434f8a96 0x5543ca43658b8e) (w 0x354a1c8c223078e 0x3ba1c9c1290832 0xac471343a9a292 0xaf488e84468563))) (q (q (w 0xf5e35f86bb0522 0x59a158c2b112c9 0x3f521eec0650212 0x199478b43e9885e) (w 0x106481e912e8803 0x486c04d8d5322b2 0x10448c344438442 0x2c84077444b8ae2)) (q (w 0x4ae09580ee88b7 0x1d82237c4f9161d 0x32c224cc6d51e06 0x5460b44a1a31e) (w 0x2a940a2813b1f56 0x1f6c0b2816b18f6 0x329405387c910d6 0x6ac0fa413b820a)))) (q (q (q (w 0x1a6c5e2414583ee 0x120c8a741ab89b6 0xc6e18d80ee8947 0x2f3a280c59517d1) (w 0xe92287c56d0246 0x1dec6c443a58f0a 0xcd4145451ba3ba 0x4e400a879e8a53)) (q (w 0x5940b581a90286 0x20b45ff87dd22ce 0x19e44bf452d841e 0xd640e6828e8a63) (w 0x2d941ea90f905de 0x2ffc416869d0a5a 0xe0410787dd034e 0x3acc3ee81a8839b))) (q (q (w 0xe74077452d8b52 0x97e12f80ee873b 0xc7a129c25301dd 0x494077431f8642) (w 0xcde19b80ee824b 0x4ca097c321025d 0x49c07741338642 0x46608c80ee824f)) (q (w 0x3ba08ec11d01dd 0xcd4077412d825a 0xd061a080ee866b 0x3ba12cc25901dd) (w 0xc6407745359546 0xe361c680ee8633 0x3ba1c7c38f01dd 0x98c077425b84b6)))))))) (q (q (q (q (q (q (q (w 0xd4e190835284c7 0xe9a132c32104c9 0xe8407743a78642 0xe7e1cf80ee8743) (w 0x3ca2a4cc4f01dd 0x30d407740f38642 0x15f65d080ee8af7 0x3ba2c3cce701dd)) (q (w 0x2aac07745b19ad2 0x176e56680ee8baf 0x3ba2f9cdc701dd 0x278c07745f79a4e) (w 0x18661908ed88c23 0x3ba318c32113f5 0xc4407746359b9a 0x18de6e580ee8623))) (q (q (w 0x40ca32ecfb301dd 0xc8473b46638642 0x19a681a80ee8ccb 0x3ba335cce301dd) (w 0x42a40774691a0fe 0x1a6e190901c8d33 0x382234fd0b101dd 0xc848aa46bb8642)) (q (w 0x1bce19090e68dd3 0x3ba37bc321164d 0xc844f946f99ae6 0x1c9e1908b868e3b) (w 0x218a394c3211d4d 0xc8486047318642 0x1d6e6ec80ee8e8f 0x2aea15dc3210575)))) (q (q (q (w 0xc844ce47758642 0x1a1e19086868eff 0x497a3c0d25701dd 0xc8493d478b8642) (w 0x1e5692c80ee8f1b 0x258a3d2c3211571 0x4a8c07747ad8642 0x9a619082688f6f)) (q (w 0xd4213cc32104f1 0xc8412643518642 0x1f0e64380ee849b 0x3ba400c3212225) (w 0x8a4077465b8cb6 0x9d613a80ee8453 0x3ba190c3210895 0x4450c40ef8a52))) (q (q (w 0xe24068444b9442 0x7ac17140d18602 0xc06302927c85c7 0x14a62da85c70569) (w 0x18b20cec98d0339 0x201e35487070936 0x43461e859d0485 0x33e00880ce8487)) (q (w 0x238240cc1390f3d 0x206e22488ff01a6 0x436458286bb0af9 0x9dc23484250c3e) (w 0x66488f80051eda 0x1314273847902b6 0x1db42ae8acb2356 0x56e8028ddf05ca))))) (q (q (q (q (w 0x1c3c13bc5311739 0x1aee0628d1e884b 0x207e39a83190e29 0x19aa066c4e70199) (w 0xcda273c54916ea 0x26321c6c319071a 0x180472c80cd0b1a 0x21264a491689077)) (q (w 0x98c096803b0a7a 0x4722131c75b13f2 0x3f2c0af80e71d96 0x57e2aa88a10a22) (w 0x1d62253c373094d 0xf3c5318ae51c32 0x3a8c16e8766909b 0x154474286d70cda))) (q (q (w 0x10d42a5870f0e16 0x9d408a854885bb 0xe0c125887e84eb 0x213e2d081aa8497) (w 0x340a428ce7b2251 0x1ea2430c5110aae 0x104c4c747a98246 0x39ec08d847a8827)) (q (w 0x3ec45bd80cc90c7 0x1b8415a48718aba 0x1c6c527487394aa 0x21cc2c689b1248e) (w 0x4a0c52748738662 0x1444439840b239a 0x11a4024889490ff 0x358421a887101ce)))) (q (q (q (w 0x102c249887f2452 0x1262ae887309e6 0x13ce2ae840b1c89 0x21c67d7811707e1) (w 0x153a439ce610e51 0x3b2c0ac89a31aea 0x13cc288854f8aba 0x1b7c4d1800e90ff)) (q (w 0x1b7e279855d01ce 0x253c024863523d5 0x18d4730812e8c6b 0x14442ae86df10fe) (w 0x4a440b781848c6b 0x22541f78e3b0aee 0x14442ae8ecb10e2 0x45c7d7862f12aa))) (q (q (w 0x13fc7f040498092 0x46c765854f112a 0x157402486351cf6 0x157429d84f30a22) (w 0x2b0c00740498a22 0x1242dc85ad0a22 0x61673189d082df 0x16b42888ac30569)) (q (w 0x4982279c0490b72 0xfc41f784670cfe 0x13fc198800d0012 0x16b42dc816f09e6) (w 0x35d2024c55d0092 0x3da20b7c5af0b7e 0x18147dd4331844a 0x13ce399875e87df)))))) (q (q (q (q (q (w 0x39347e58eed1ed5 0x1c6c4d0454f8092 0x18d600889d30aef 0xd462b0801106a1) (w 0xa4c46b8ce91a31 0x29e46ab8e2e8dbf 0x544702487187fa 0x18921b4c3690aa6)) (q (w 0x21fe20686a90ce2 0x28ca018c0310155 0x2ae1bd837902e2 0x2ac0b8cb59205d) (w 0x1d2c5198bd7138a 0x1cac34985390b22 0x14bc5c1862d0e1e 0x284c20886750892))) (q (q (w 0x1e2c24e897a8157 0xa1c851847108da 0x14be4b88011069a 0x3e40558a130822) (w 0x11b44c886249107 0x4734143870f08e2 0x2ac44182692282 0x2ae509841101f2)) (q (w 0x2ac917852f0a81 0x25c2055ca130822 0x18b2055c0ab077a 0x11c2134c67904b6) (w 0x3e1a297c6712312 0x33c518488384fe 0xbd410e9082819f 0x22261bd8ba6910f)))) (q (q (q (w 0xace64782b30dfd 0x16746148ba31b89 0x225e1fb902c9123 0x457245fcbd71461) (w 0x19d425548c18242 0x38848b7841108e2 0x230e2b8851112ae 0x174a466cef512fd)) (q (w 0x19d44bf48d3893a 0x1bc4469832111b3 0x1bc64ab85131186 0x95c6c7849f0d7d) (w 0x10448be834d15d6 0x23ae46185130e1e 0x1bc4090828312fd 0x22378c8eb0a22))) (q (q (w 0x1eb477a48eb897e 0x127426c84e9097e 0x144446189570a26 0xe1465247ad8de2) (w 0x24362cb9136920b 0x1eb4190865f1de9 0x1362190c6f10a22 0x2bac236849f097e)) (q (w 0x1c3c2b884110cf2 0x230c4ab8e210a26 0x18c45db88ea8de3 0x12aa3d6c70f08da) (w 0xc843d686750a22 0x230c71085710822 0xc8637889570a26 0x12fc236865f1199))))) (q (q (q (q (w 0x49424e828309b2 0x230c37883210c22 0x104428985111c42 0xad2092c57112ae) (w 0x39242dc8ea519fe 0x225403a91530822 0x15c4092920b12ae 0xc8632f8ef88507)) (q (w 0x3bd4255c571160d 0x2254308c0750642 0x4942b8920b12ae 0x1e444c646758822) (w 0x45bc4698347069a 0x1d419086791a0a 0x255c44a82830956 0x23048a985712416))) (q (q (w 0x2b6a378c411024a 0x250448282010bba 0x80651e892114c6 0xd2c3d6d19f12cd) (w 0x5d40f7898d0402 0xad42c586bd01f2 0x12fc02b80530b82 0xc842c88e990af6)) (q (w 0x225414184ab00ea 0x23042b8920b12ae 0x133437886750822 0xa0e0929153093a) (w 0x1d414188d908d9 0x482c4ab88950cea 0x1bc420881250ae2 0xa0c46c84708507)))) (q (q (q (w 0x225403a86750de2 0x15c4905841112ae 0x1d41f84283824a 0x1c72255c47108ce) (w 0x27e41fa846d0116 0x10442bd895707e2 0x19c42b881252416 0xc743d646758506)) (q (w 0x19ec1a6872b02ea 0x1b8474c88c10892 0x342d9858b0642 0x482c25584e9093a) (w 0x10dc092915312ae 0x19c42b8807508da 0x7da0bac4110506 0x274c5848201075e))) (q (q (w 0x2484531897f068e 0x14c35e8175147a 0x162c2d9843700ae 0x19d403a800d08da) (w 0x3a6407c88c10af6 0x454c24e84cd0b22 0x19c425584e909fe 0x255c2b881252416)) (q (w 0x1842029c2830822 0x14e02984110ae2 0x11b42e9808b0d35 0x14c1f8848507ea) (w 0x19c4255849d09fe 0x23048a9920b0506 0x255c2b881250af6 0x1a9c92d40538822))))))) (q (q (q (q (q (q (w 0x23c202bc5d3140a 0x1d648a8a3316be 0x49637a86fb0ebd 0x49609282872371) (w 0x2ae28f80ab1461 0x3a6401481250119 0x13a402b85130b12 0x119c24e84ff0a06)) (q (w 0x19c4029841108da 0x3a649198e5c824b 0x174c0bac5130b12 0x48e4060911d139a) (w 0xa0e38b891a8403 0xc760298b5f20a1 0x104473e914300ad 0x4a7c190c8c90ce2))) (q (q (w 0x178c21a8283063a 0x1a9c0d28ef48507 0x104438c828300ea 0x3d9203ac12500a6) (w 0x80409241a58b76 0x24da100c075034a 0xf541d790bb03ee 0x265a141c9df1456)) (q (w 0xa0c4e2831d8f1e 0x58c0d480930122 0x3c1c07480e7041a 0x104c04483f1119e) (w 0x1f3c3ed882512e2 0x35dc26380a7194a 0x2454519889b070a 0x19c4029841124a2)))) (q (q (q (w 0x243c02e8e4909fe 0x3a64014808c8123 0xc743008279047e 0x13fc33880530822) (w 0x242049c78f121e 0x1d40d285910e32 0x24609282010b72 0x20c01482791d31)) (q (w 0xebc5c441638822 0x84c17683d5012a 0x238404488bb2446 0x29c65287db104a) (w 0x131c1c2809311ce 0x236c07c84b11aee 0x3c047890111f2 0x24478380e901ce))) (q (q (w 0x39242dc816307e2 0x10440d28201121e 0x4942c8867100a6 0xa14132409180ea) (w 0x49421a91bc812b 0x1d603a80910092 0x23fc531804b1241 0x18b434986fb17f2)) (q (w 0x1044014803508e2 0x12e792867100a6 0x298c51e8b5f1241 0x14c025924311fe) (w 0x12419080491e4a 0x2734060404b80ea 0x1a4c817409188f2 0xa143d78701116e))))) (q (q (q (q (w 0x3e3c4e98265243e 0x58c91c84c50126 0x104485180c108c2 0x12c09285910ce2) (w 0x924490805311fe 0x15a0d2c07514c6 0x694218926f02ea 0x1d409280910ce2)) (q (w 0x25438040918096 0xd426290a31f1e 0x1a9c40e8bfd1b1e 0x1044048914313de) (w 0x14c47f81250ce2 0x24602580751462 0x1c1434982eb17c5 0x24c4e9820f0eee))) (q (q (w 0x298c2309239098a 0x404c31690a30182 0x23fc4908091223a 0x49433880530822) (w 0x2a3a03ac04b00ea 0x1df437e40918f12 0x131404892390d4e 0x4485180c108c2)) (q (w 0x1044092804b00ea 0x243c2e9404b8ce2 0x2004387807710fe 0x1e943c58e9913de) (w 0x14c208804b000a 0x4454097404b8ce2 0x14e42a0870f0a2a 0x19c402984110096)))) (q (q (q (w 0x1dc77b800c8097 0x144c31883f310fe 0x14e43f68f010e1e 0x1d602586710822) (w 0x18c41f984e920a5 0x19c4208851509b2 0x342748b108123 0x140c143808c8127)) (q (w 0xfd423684671706 0x24474c811b07e2 0x171c2da809300a6 0x1044338804b00ea) (w 0x2440b1852e8123 0x104402580750b6a 0x1a7c240404b8ce2 0x237438784d90126))) (q (q (w 0x19c40958b671d32 0x1d6208804b0eb6 0x119c29c84ff00ad 0xfc423d848107e6) (w 0x1044025875b0ce2 0x13d4026405780ea 0x1c3c2eb40758126 0x1d402b40918d3e)) (q (w 0x19c402580910822 0x1d619a862c80af 0x104402586711d32 0x1d7a049c0570a26) (w 0x1342c480930dea 0x1d6c3388091090a 0x144c208804b0a72 0x1bec03a409380ae)))))) (q (q (q (q (q (w 0x12140268e990126 0x12c3ad86710122 0x12e02b85130822 0x15e28a851309b1) (w 0x12c2b785571ec5 0x1d638c89aa8097 0x3c32048c33d12fd 0x1e1480b4093a23a)) (q (w 0x3344c54095872a 0x28f449089411c92 0x274c10d820f040a 0x49602988ff0096) (w 0x7044fc85310099 0x3342b4841118e6 0x58e0258a3d1c92 0x246029812f0121))) (q (q (w 0x44547d8865f0181 0x1c3c28a8091000a 0x104429c8541221a 0x334024856903f2) (w 0x4940258a3d1c92 0x58c490820d11ae 0x2122048c05311fe 0x35c1898e990576)) (q (w 0x1f401382630376 0x445c0fc8411000a 0x3342b48125079e 0x49bc05d804b1c92) (w 0x83446b8a3d0122 0x58c49081fb1282 0x3c1a013c05311fe 0x2b40388895159e)))) (q (q (q (w 0x16e493780bb004e 0x8344a088d70122 0x3340b1892103f6 0x12c51e85691c92) (w 0x9e0fc805311fe 0x2e5a048c11b1e0d 0x2b627580bb061a 0x3162060d17b12fd)) (q (w 0x12c89c82b500ae 0x250410c88d703f2 0x9c1088921040e 0x3ce206bc05311fe) (w 0x3020b1c8951d56 0x1c406b84eb0866 0x7e40258a5f02c6 0x250410c88d7024a))) (q (q (w 0x9c1088921040e 0x14a2038c05311fe 0x7e40258071015a 0x250410c88d7024a) (w 0x9c1088921040e 0x372038c05311fe 0x13ac09281f9061a 0x1c486785290176)) (q (w 0x235c02582111242 0x9c10389410432 0x2e42056c05311fe 0x2ec05680d10f32) (w 0x62c867852909d6 0x250449080710236 0x864103821111ae 0x12c0fc8125004e))))) (q (q (q (q (w 0x3c32013c05311fe 0x2b65ce80718c0a 0x24479284651462 0x12c2e484110236) (w 0x28c403882768183 0x12c2e484111e4a 0x3460948d7a80e3 0x1c623c80c100e2)) (q (w 0x342060c4e31875 0x2e0a06bc071219e 0x2a6c232862b0062 0x433c06b85411eea) (w 0x11e435d841100e2 0x46c06840318906 0x2c0028d7a80e3 0x496041897e81af))) (q (q (w 0x7cc5ce84c9193d 0x27e4046818b0cf2 0x11e402580530822 0x35c1e38e3f024a) (w 0xafa018c0310d76 0x27e40e380770e8e 0x2e0c312802b095a 0x3cf47ba846500ae)) (q (w 0x14a486784110a82 0x433c068804b0062 0xc602580310a52 0x298c1bd8b931a3d) (w 0x23fc4e985910b92 0x433c0688f7480af 0x10442b48a3d00ae 0x15e0258a5f00a6)))) (q (q (q (w 0x15c0488aa91af5 0x172413b40578e1e 0x15c02584110b8e 0x2343f68d7a811b) (w 0x17245ce408d8122 0xac6bd90cf0b8e 0x15c04684651706 0x14d2015c04b0822)) (q (w 0x12c20882691e3a 0x171c2e4805792fe 0xac09590cf0636 0x2e743888056811b) (w 0x12c20885c70b92 0x246232802b0256 0x2447ba869f1af5 0x4ac2088465011a))) (q (q (w 0x1c4c02b408d8056 0x150474c8b670b92 0x1044015812b011a 0x21d45ff81688057) (w 0x28c40a085dd0bde 0x9c02988ff1e4a 0x297c271894100ba 0x28f411a88d70096)) (q (w 0xac01882230472 0x30468f402b80e2 0x254476b81f68063 0x3a401889411b0e) (w 0x2ff4014812f0e52 0x5ac3e4890514c6 0x2484082805d004e 0x23fc0258a5f0056))))))))) (q (q (q (q (q (q (q (q (w 0x1644471403180a6 0x1dc04190b7112a 0x14c47f82b11a3e 0x21d4018804b14be) (w 0x174013816b17fe 0x23fc0158921020a 0x47ec68f403180a6 0x20ac01889d306f2)) (q (w 0x9c082816b0f9e 0x23fc015892100ba 0xc60258a5f00a6 0x26e41b681471959) (w 0x96c17a8d7b0f86 0x297c4bf8d1f0106 0x9c02988ff0096 0x15e01889d300ba))) (q (q (w 0x15c038c33d0561 0x39c69840318062 0x28c479280291af6 0xa46bd40318062) (w 0x382c2128e988053 0x15a420880290a16 0xa60188a3d0096 0x14c47f805d1a89)) (q (w 0x248428a8cfd14c6 0x1044014875b0056 0x347c0188a3d0ad2 0xae298846c8053) (w 0x4b4299805913f1 0xadc19b87c301de 0xc625486bf1e3a 0x4b4299916513f1)))) (q (q (q (w 0x1d3c40e83370f86 0x9a48be87110062 0x12c208867904b6 0x24a018c97f0052) (w 0xc44aa8a31066a 0x25fc12d917c80af 0xc420880571eea 0x33429884708063)) (q (w 0x104451e85691c92 0x234a02bc0290096 0x1d9a02cc46916f6 0x1e4485383d707be) (w 0x34c42c4898d0e52 0x10d4238849d11a6 0x14c2088f250aae 0x48e401880290096))) (q (q (w 0x23633c80570bc6 0x162048c1ab0275 0x2445188557011a 0x12c52f841112fe) (w 0x295c02988ff13ee 0x178c0188029004e 0x67c2c88a6300ae 0x104433c80ac80b3)) (q (w 0x2184518897f0096 0x23649085290b8e 0x23202cc04b00b2 0x298c0258059070a) (w 0xe1404840598062 0x27dc11592731242 0x331a046ca5711fe 0x2343c891e90db2))))) (q (q (q (q (w 0x22d457990b711ae 0x17744a090270e7a 0x298c52f85e3151a 0x4a244bf408d91fe) (w 0x248486788950252 0x1a4c21c808d0b4a 0xaf443c84ad093e 0x197c88e8b9d0c4a)) (q (w 0xa401384110c0a 0x28c40188a630096 0x14c02b805912aa 0x1644aa8a311e1a) (w 0xc45fe8f0c804f 0xc6013805311fe 0x155c40e842f0055 0x9c014841112aa))) (q (q (w 0xa40188a308053 0xae27582b48053 0x3a3a018c7770bf1 0x97c19b404b8eee) (w 0x137c8d24053873a 0x28403c878c80af 0xf6c1538cb480b3 0x55c21e407986f6)) (q (w 0x2467ff853e811b 0x362049c2991ae9 0x3342fc40ad85d6 0x34608690468183) (w 0x35e45387af1da9 0x39e28b81951699 0x39544da84b50bc9 0x8b410d921309ae)))) (q (q (q (w 0x157c8a740e98b3a 0x17e4943918481df 0x3ba092c70b0a96 0x3aca077c0110906) (w 0xebc69b412f839a 0x50661983368277 0x2ccc0b1c4991779 0x1a20bac4f50d5a)) (q (w 0x2f043da87f100ae 0x1a608090030f2e 0x194c3e2924f021a 0x1144020869715ce) (w 0x36c2080c65309ba 0x10403441a58222 0x1f14668859b08a2 0x12cc22a406989ba))) (q (q (w 0x1ddc2fe41ab88b2 0x14aa0ddc2330ac2 0x85462d41c18e76 0x481c06041cd8b3e) (w 0xad2060c55d0eda 0x377c0ad85bf0dae 0x47220f9c0490182 0x2c3c007800d0012)) (q (w 0x15740cc84ff1e22 0x15740cc81f30f0e 0x29da100c1610f0e 0x25bc2dd8b5107c2) (w 0x15d43709207019a 0x83622480d30cf6 0x1e9428a832d07e5 0x25ac4ae84931606)))))) (q (q (q (q (q (w 0x2b0465e920722be 0x2d442b48e3f0bb6 0x1cb43c3925d0b76 0x83423f8bd68427) (w 0x80438d81610426 0x3c4458788fa8403 0x15740cc81f309fe 0x206a0f9c787235a)) (q (w 0xd2c55f420d9eba 0x7cc7ae820d047a 0x7ce10084490bc6 0xac2100c0072361) (w 0x4254610420d8692 0x34c4b64213841a 0x84e38d8212847b 0x4477080d312ed))) (q (q (w 0x1c6c507425f8c86 0x7cc23f8a0104be 0x194487e88de84bf 0x15540cc91c521ae) (w 0x1e1c38c8a010a22 0xc3c4bb42638c86 0x98c507801101a6 0x34c12f89fe81a7)) (q (w 0x2b02069c21303e6 0x3cc5d9425f8b7e 0x97c15a42639d22 0x1944325860504c6) (w 0x254a12fc21303e6 0x22aa131c25f0c86 0x237c1318647132a 0x84c0f9825f062a)))) (q (q (q (w 0x34c158864f0c86 0x4274158425f9eba 0x19243a88a5f149e 0x291c6f983990ca6) (w 0x2fe40cc86f712d6 0x16ec7b58fcb0aaa 0x98e8d686430f0e 0x9964b580111155)) (q (w 0x3bc3978e87149d 0x97c3c3864904ca 0x237c0f9821301a6 0x291a134c643062a) (w 0x9a415842779dc2 0x9a612f864304ee 0x1cbc46f841b0841 0x3c2c3a88303012a))) (q (q (w 0x1e1c134866f0d4e 0x34c12f82630c86 0x293a04ac1f30426 0x3c2c52f864d1582) (w 0x25410980d304be 0x441a4897684c7 0x2560f9809504c6 0x2ad439342639a2a)) (q (w 0x297c518864d149e 0x25406983cf04c6 0x456c1ca426384be 0x8343c3925d1e16) (w 0x15b439342698c86 0x25ac3248487149e 0xd2492e8a31148e 0x190c3c3831511be))))) (q (q (q (q (w 0x97c04a826304d2 0xac40f9821301a6 0x34e39088be812b 0x97e3c38a7519ad) (w 0x98e1098f0b074a 0x34c1318abd0561 0x3e8433288ee81a7 0x34e38d80d284c7)) (q (w 0x1c6c45f87271e09 0x1bdc6864269841a 0x1e1c13485550332 0x97a134c21303e6) (w 0x97e3c385bf0732 0x379c60383fd148d 0x235c1178a21027e 0x3bc3978a0f14be))) (q (q (w 0x178c11f825f056a 0x25410981f3079e 0x21dc3e4422f81a6 0x2c2c490423f82ca) (w 0x1a4c1fe823f03f6 0x379c4268e19148e 0x25439c872d2356 0x283c1098f0b01a6)) (q (w 0x9a4510810d03e6 0x337a04ac941027e 0x1d1c0028201088a 0x1acc301849b175a) (w 0xad434285bf124a 0x157c5c283490e56 0x7cc3c380950022 0x9a411780d30426)))) (q (q (q (w 0x1c6c1e78afd19f2 0x33e7ae80ce812b 0x9a456c809508fe 0x25603891ad012a) (w 0x21f2069c3bd0561 0x326a0f9c107048e 0x1c8406741fb8272 0x84e06589f8819f)) (q (w 0x39441fe86491c69 0x91e7d482b0845f 0x97e3a98cf30ea9 0xac403d806f13f1) (w 0x9de17580d504d3 0x3d8213cc1290885 0x11f4284428382a2 0x95c15842858906))) (q (q (w 0x181481182b084af 0xa6633982b0850f 0x48fa153c37b1701 0xac215dcea12496) (w 0x19243dd4295852a 0x18b407c8ec4857b 0x1f620a807d205a 0x1f9215fc0111f35)) (q (w 0x50c3c9427f84fe 0x37044d443038272 0x447a98a62861b 0xc3e12e860520d6) (w 0x3e44008871b0efd 0xd0412e860520d6 0x4438d89d2863b 0x39d44404321868e))))))) (q (q (q (q (q (q (w 0x148c44b88d6865b 0x22c44358aff1e66 0x354450787411122 0x1c6c22587210d7a) (w 0xc7408f832106f6 0x18147c8862f0022 0xd04187825d00fe 0x148c44b88c4863b)) (q (w 0x22c44d38aff1e66 0x21ac07c87411aa2 0x224461489091ec6 0x26844d4837b153a) (w 0x3e443028011063a 0xc3c12e807f068e 0x1674225430f8682 0xc76317801114c6))) (q (q (w 0x3e4418e871b0619 0x417c18c88b28643 0x3c2401686610c0a 0xe3c459433584ba) (w 0x3cb482f8335066e 0x3e4430290d10cc2 0xcd612e8f09005a 0x112a1a4cc8d1351)) (q (w 0xd6c66b434ba18e 0x189c82f874d1166 0x3c2401686050cc2 0xd2a1cac25d0642) (w 0xd2e38d862f0022 0x6547ee91bb0569 0x41ac1a58399838a 0x3e448688f2d1772)))) (q (q (q (w 0x198482f88b30066 0x974784802d0c0a 0xd2e19083950b22 0x22cc1a583990691) (w 0x2ee4835905f0b22 0x181486886611e5a 0x3c24019802d1f22 0xc861ca832104ba)) (q (w 0x335a1a5c0111ec5 0x3cc1b08b4d0e96 0x46ec20d8bb30a2e 0x22cc313834b0c0a) (w 0x417c12e8f09005a 0x27421a5c6610c0a 0x2d2c29543618db6 0x18b44d383f71d12))) (q (q (w 0x4345388693214e 0xc843308aed04ba 0xd2c4dd8f911352 0x415c74489a6872b) (w 0x30a444880f9113a 0x26a419086e1072a 0xe561a589bb1f22 0xc3c5c58d63057d)) (q (w 0x26ec4d48395136e 0x26e41a583211f22 0xc2466343958022 0x1b2c65f89410172) (w 0x17c446b81f90416 0x283c8b184dd1e66 0x3e04435905720b2 0x974002877f1122))))) (q (q (q (q (w 0x297c330860500fe 0x305447f830f0f22 0x3e44317844b14c6 0x178c1e7834b0642) (w 0xd1c4e9430f8022 0xaa2187c011061e 0xcbc43a83030f5e 0xaa6086808f0be2)) (q (w 0x198430287af0485 0xafc008834b14c6 0x3e44317844b061e 0x90c42d8f308487) (w 0x434008834b14c6 0x18bc225830f057e 0x90e1ca871b1f22 0x44181c5051441))) (q (q (w 0x214c4dd430f9f22 0xfdc19a83210e36 0x19a412e83ef0d26 0x1f12197c30f0486) (w 0x3a423b88b115fe 0x26d42f584d7099e 0x2b4415f821b2426 0x389441287c910d6)) (q (w 0x298c4dc8a0f13a6 0x1824008832f14ae 0x1984302869f0642 0x1a4c1fb808f066a) (w 0x19a419e825d07de 0x464a074c30f0486 0x2141584243886a 0xc3e06789aa857f)))) (q (q (q (w 0x18b454083f717e5 0xcbe3498c448643 0x40da19ac4e12015 0x199c158433d8172) (w 0xd2e33f82b0868f 0x2a24453882d0919 0xe564528af3113a 0x26b212cc2590561)) (q (w 0x94c15843998e36 0x1ce03982b084a7 0xac21d2c6770561 0x96c158427384e6) (w 0xef67af90a484b7 0x26a21ebccb70539 0x2b9c1efc71b0a4a 0x5340a989f887c3))) (q (q (w 0x9c613882b087df 0x3fea209ce2f148d 0x1f4457085930b36 0x38ac3354425910e) (w 0xac2182c3050622 0xa452342fb85f6 0xd361a682b08623 0x26a2218caa70ea1)) (q (w 0x1a0415844338e3e 0xe142d28744887b 0x115638b89b08887 0x11662b2860724c9) (w 0x11868dd87092385 0x28f2232c127066d 0x202a241c0110732 0x1002243c761162a)))))) (q (q (q (q (q (w 0x39f4049448d8da2 0x22049c4370a22 0x435406f858b093a 0xf8c1f281c7037a) (w 0x29d41f341bd8136 0x158428d43e38ef2 0x193432b8a4e87cb 0x24e410288f28927)) (q (w 0x81447f44a9971e 0x83c47f44ab9282 0x10ac45444ad9242 0x31d45db8e851b2e) (w 0x27b44b286051d1a 0x3402259c64314ce 0x3a425944c78e5a 0x299c4f6896522fe))) (q (q (w 0x2c6c66e8df681d3 0x12ce10583771496 0x43439283e11139 0x26844d4865700e2) (w 0x52c7fe43e19a0e 0x228c5ff8af31126 0x29f434988a7114a 0x26848df821b1d12)) (q (w 0x26cc04790090742 0x26e432b871909ba 0xfdc78482b089c3 0x30f412685270492) (w 0x229c44e87af15ce 0x26c4270810d0e4a 0x26e432b84490e2e 0x166c2c9830d02c2)))) (q (q (q (w 0xf842c883490b3a 0x4482126c9a91372 0x12ec6c988451cea 0x166c66884510082) (w 0x1bbc37282cf0b26 0x1fac906404189ba 0x164c2cd8d931636 0x6340d783d687c3)) (q (w 0xac458981f51806 0x2d4036814f0462 0x3d440509184829f 0xac44af8fc7067a) (w 0x1b41188bb515c6 0x2d60a7903f016a 0x473c03a85731371 0x1b40a78e6f016a))) (q (q (w 0x26c19e903e80db 0xac44548085023e 0x1b6118806d0196 0x407a042c47d0c25) (w 0x219205ac5cb0b6e 0xa2c158414f8b92 0xa2e93b8500835f 0x3dec19ec67d0561)) (q (w 0x477c8f5826487af 0x11ee240847b090a 0x1362027c04f05c5 0x13fc06642e3801e) (w 0xfa62b283e8819b 0x4132199c7730665 0x157441d447d8eee 0x13660088ef0890b))))) (q (q (q (q (w 0x2ec2270c04923c9 0x1a2444644e98ada 0x14061028e7289eb 0x1a62281c0111ab9) (w 0x19545e4450b8eda 0xfb61f68dee8a27 0x3ce2043c565010d 0xf0c0d9451b8442)) (q (w 0xf0e00891e88367 0x4a6a293c37b1949 0x8ac214452f94ea 0xb4616882d48457) (w 0x139a13ac22104e9 0x1dac15942d58442 0x6ae32a81aa8567 0x241a214c21b0e6d))) (q (q (w 0x42c84344e78092 0xc1e18382b08a63 0xac2184c3090561 0x954158430b8616) (w 0xc4e18982b084ab 0xac218ac3150561 0x19e415845338cc2 0x15b633682b08a6b)) (q (w 0xac218bc3170561 0xbf415842ff85fe 0x9f613e82b085fb 0xac2044c0890561) (w 0x1fc158408b8116 0x1ee03d82b080ff 0xac2037c06f0561 0xa24158407780ee)))) (q (q (q (w 0xa0614082b08513 0xac2137c26f0561 0x20c158425d84ba 0x9ee13d82b08107) (w 0x3382158c3410561 0x96c31443418b2a 0x15c609b918e8adf 0x27e22b9c2990add)) (q (w 0x18e22bad1df069a 0xfd444a86cd07e2 0xaf40e0868e87e3 0x29e4573810d07fa) (w 0x22541a383f08383 0x2a2493b839487e3 0x2bcc2f884b5113a 0x8dc65c4395914a))) (q (q (w 0xfd610d8b48846f 0x6ba11bc317046d 0x37a2bdc30b04ae 0x162604e830900f6) (w 0x4154097c381025d 0x162e47f8a571242 0x14e386812700a5 0x174e1e586d90785)) (q (w 0x409c0f4839d20b9 0x49e20f4c12703ca 0x15322ebc3b518c6 0x18b422ec55308ba) (w 0x177631684151a52 0x17964128ae719d5 0x1f540c4835907aa 0x161425a848f0fee)))))))) (q (q (q (q (q (q (w 0x6262cf85eb0be2 0xb2c152803d1f09 0xf541ed816b06b2 0x21d48da882d17fe) (w 0x3942cf81070312 0x41e4fb8a5713a6 0x62600c80150655 0x27544e28ae91381)) (q (w 0xa720c2c1850cf6 0xef2195c30b05fe 0x308c35c829d204e 0x2ed40a8821f12d6) (w 0x1cb425885df1282 0x1c2c2fa8368877b 0x42940fa81f10e12 0xda610f815121f6))) (q (q (w 0x4722247c4d32339 0x2cec55086c10a32 0x161628f847f24ba 0x2c92301cb6922cd) (w 0x248408f808102a2 0x167c2c2925d1676 0x4162040c51f08fe 0x12da2c2c25d082a)) (q (w 0x33bc64485ef1a9a 0x134c82044b783b6 0x1f1c3ef85ef096e 0x5945ff887519de) (w 0xe4c51044b7840e 0x162a1c9c4791b02 0x162e49089f70b52 0x2ca303c16120d1)))) (q (q (q (w 0x157c91240438086 0x28043268a2e8167 0x14e438780ab242e 0x28c4008856b1452) (w 0x2ae20b86430b72 0x28022b5c5111261 0x1aa40268a2f0cae 0x189488a918107e6)) (q (w 0x105c29c870f0a2a 0x4044517404d8c86 0x280432786571452 0x11e4055804d0ad2) (w 0x1362dc84170ad6 0x283c46b9147115d 0x145617e8de48157 0x11e06f804701b5))) (q (q (w 0x14e630285330c4d 0xad22b4c02104a1 0xddc7f7456b8b5a 0x2ee412b8d828b73) (w 0x486c73d46118d66 0x2dec2da8e228c27 0x46fa315c8610c26 0x64407b46318b32)) (q (w 0x646094924281ef 0x191e51b871f1359 0x193e51e864b8022 0x60e0ff8183034d) (w 0x10e621c82730c7d 0x14cc302825d1955 0x197e18b8afa8cab 0x62c0c690c508f5))))) (q (q (q (q (w 0x1a0a0f8c1f103ea 0x1bc6f446618a66 0x199e07e83268ccb 0x126225fc4bf0e05) (w 0x131c3a8857d093a 0x491224cc72d0d5a 0x111478a44c78b6e 0xd2c36684388b6f)) (q (w 0x1b4c6c487048cd3 0xd1c13890608cdb 0x12941c586e88ce3 0x176c4df8a9f0eaa) (w 0x10fc2f4438b8e5a 0x45341ad825e8bb7 0x3a4c23d425f879a 0xd6e28c8ae31c42))) (q (q (w 0x24006800f08f5 0x3e2df85af0013 0x189477288df1041 0x38341af87090656) (w 0xd7e14c86a71632 0x18fc37f90dd0e09 0xd1c13886d105fe 0x16be007924485ff)) (q (w 0xd6c12f443f887e 0x3624172872d07ca 0x377c00784c9069e 0x5bc2ae855103ca) (w 0x5be24290050182 0xb6420e868b097d 0x11ec8a683cd16ae 0x144476592a102da)))) (q (q (q (w 0x228402581e512b2 0x1d7c39a8555252e 0xb5a025caad098a 0x5b6366923717d6) (w 0x1cd436c83070539 0xb5e3b1876507ce 0x1b6414e82570f55 0x4a6c3b28735056a)) (q (w 0x275a16cc6050ec6 0x15545568765098a 0x3ac42b5435b8a22 0x24f21f2c6370a76) (w 0x13b400444c9827e 0xd1c18a8d471016 0x222b5c6cd220e 0x15545ee89e9217e))) (q (q (w 0x17a62ae86008b7f 0x95c04f83090589 0x1ad412b86268c03 0x1cc03f847a8c4b) (w 0x26dc12688e480e7 0x19ce39189ad134e 0x282233ac4270915 0x368c23b4677a00e)) (q (w 0x1a233dcfcf0cf3 0xa8c15640698a42 0x3bec6ff854a855b 0x14863b187650e16) (w 0x231449580b500d9 0x874788806d9212 0x2233ec20b042a 0x296a33fcf2f21f6)))))) (q (q (q (q (q (w 0x86c47246818d0e 0x1a161fb8dc48d07 0x14aa2f3c4cf0bcd 0x1a1e4018c0f11d2) (w 0xebc8ba926d1211 0x1a264dd88e5200a 0x377c2e184c10bfd 0x14922ffc76d2356)) (q (w 0x1c4c19b45258192 0x115638d84548d2f 0x37405080b70569 0xbf414e4047808e) (w 0x1a662378008816f 0x1a6e9228d6f001d 0x1aee26386ad0011 0x1af64848cc31009))) (q (q (w 0x25a2360c0bb0011 0x96c403800909da 0x4a62365c7770532 0x1a6a36dc7330a2e) (w 0x1c6c4d3469b8eee 0xf9c39a82fa8dd3 0x1cec36242fb8ec6 0x221f3c5950b42)) (q (w 0x1dac78884c702ea 0x134c6fb41758e5a 0x12cc33c83da8de3 0x211487683b90766) (w 0x229c4168f4d0de2 0x22945798cef011e 0x1bde17a88ac8deb 0x495403589eb0fe9)))) (q (q (q (w 0x23c2988cf1027a 0x1ae08682a1036e 0x3f8a09ec76d02dd 0x17640c3416f819a) (w 0x1bd20dbc1db03a6 0x446c00446f58416 0x1802113c227251a 0x14d42c246018d6a)) (q (w 0xbe63fe82f88b0b 0x221a4c3490a49 0x100c66645258d72 0xfdc38881408807) (w 0x1af20a0c62d0c4e 0x1a5c2a940c98192 0x4c621b81570262 0x2b9c4dd830d0d0d))) (q (q (w 0x40a44728e57113a 0x3444023847a886f 0x33bc11d40478626 0x2ffc10391990de2) (w 0x8ee4528af3114e 0x33e44dd8bdf181d 0x694201823b1256 0x26b481489af11ca)) (q (w 0x229c3d7808f1366 0x8ee392889d14f2 0xae02384f70055 0x334408080410a25) (w 0x210c5798893034a 0x227445288a30f5e 0x26bc6168e89114e 0x26cc4d089b7135a))))) (q (q (w 0x141a020c08f134e 0x37c31082c5093e 0x1c6c0204047813e 0x1b2080c6430a66) (w 0x3a544dd872d1e32 0x1ebc4488af31126 0x229445186f52376 0x3a2430288a7113a)) (w 0x26b4472917f0082 0x269c4d989a1136e 0x18f42208ee68083 0x36c2df0c76))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805979735667294212),(4,14631420108),(6,119860593524871),(7,139103322218702),(8,2040039),(11,1261025489527685125),(14,1315106069726666765),(19,9298276031765579112568),(20,1117018615965098104),(21,4868318107489172927057026083856520),(23,8117414157133615939717),(24,1085491220020134096),(28,46525048839010822730981764006708133892),(31,2150158270771006118231380328521732),(32,2676405244246179578293714276414849369107767320),(33,9961593105865477586959),(34,10330505465492771381255),(35,326708294684930341953505692676495208751240),(36,123709488275657),(37,5192920853160710095194654328225945),(38,8449622212786879537238),(39,113262516691087),(40,113260906021007),(41,1130498624762978356),(43,12986944728737325260817),(44,343039356096065238184764990541848325955637),(47,10330320810210796642311),(49,10330559504839539302405),(52,17678402926233532644006181446561602998717124935318933508104196),(53,254447438494006092497924071500942832394249528083144713),(54,70126220951342273057243279),(55,9731907719),(56,1581108),(57,10268852361),(58,14362288182),(59,13490004103),(60,114859759342582636816474144),(61,9731907717),(62,38552257047263264090995293190965919829),(63,10268778629),(64,614079013874737983625827688533),(65,13490004101),(66,626459623230327427493937692812),(67,64987179291706597158600849),(68,13490069641),(69,13490135177),(70,968389382498410631),(71,67),(72,6653175107998081659955541432721481),(73,9335025397028340965575),(74,139103321989175),(75,262466260059102798556430442500),(76,45199187740554295383354310704821764100),(82,65894057934701073666195510),(83,235299515310100),(84,527424421231330254857652379796),(85,6653244428708837631189820144926745),(86,7674498634683864121393),(89,9187564039927376830671),(90,1139532215585316918),(91,102266461061265),(96,9335133488917425873097),(100,76168082704488503928430646),(101,990879339733262483),(102,123709689569481),(103,1753143),(104,84627943648315083336130577),(105,2039860),(107,13909408028264029921305),(115,9335043413626007806109),(116,9335133431735102742582),(117,574473397570080692081873297440),(118,126458064961591),(119,1121520016971981000),(121,12013756469),(122,10201391128),(123,7748474770410060284051),(128,4868355254758439013870786730172469),(131,22655416413519708907631435691055055124420672806925),(137,207993875794555023565875363844),(138,788217906391629969),(140,86321663205428),(142,117107988783156),(146,5192918373956085543014621819625672),(147,86321663090740),(149,117108525670452),(150,117107988668468),(151,2535581006945266016906080780754964),(152,35727302755264309595912663932559482932),(153,7822104116319625445429),(157,16980516927),(158,9335133488917090214041),(160,6896603643066257636832965005320244),(162,7010478906672111853710),(164,212945636025492529259076435972),(165,7140101458947501073167453675315225),(167,1139532215585316948),(173,626470203914094998883720044696),(174,1153058959668330695),(175,139103322169557),(177,633901773896662860164956135581),(182,77380513806356338425209040),(183,8302025744948517216416),(184,37782916774043986845671444),(186,139104395796637),(189,309519165776233375327597371445),(193,25942836127355921462632722268036149248402267545620),(194,9187037056639573753920),(196,227799103071303192964608630789),(200,1121514519010713749),(201,1126020867819806867),(203,968376734893375635),(204,1153060607929049304),(205,116010960257179),(206,77380107928421827247038610),(209,11806335077677747380245),(213,812125239503877955159625072648),(214,7647000798266015276209788128796680),(215,1044931881714614408),(217,58337644381824382372290701),(218,139104395583647),(219,389329885011952274136308944037612114558990),(221,8892344074404870987929),(222,636359516767147117257975464069),(224,1032479775496354295908254785561),(229,10330604557878645956628),(230,279803768465896889575868178452),(232,574474001627545014367587459225),(235,130869688240410236721250326),(240,10367633169960086642720),(241,118761685508243),(243,557121078272726585324201902213),(244,7047372394819597934644),(246,279803768724151304958333386777),(248,57430322832319603975307396),(249,13171430178925127639065),(253,67297846542059583574449078414430363654),(254,980563370873363775201135149088),(256,86871620378757),(262,2040001),(265,614084756272399185657342230648),(267,10330469445491778330632),(275,61662227279252760223203473),(276,5903674262249337397300),(277,544751954929949145337651363976),(278,2535581006945450569919611258986521),(279,31133566511757490439618580),(283,8892344039765556953224),(285,326708959785718437044001479771695375368245),(286,136904298790984),(287,267426484283500684994607759380),(289,1040455223410835657),(290,8855477605656192819332),(291,1044962122311327879),(293,4612194981816908029997),(294,74961222744554350787870745),(295,1315079681447600132),(296,1315106069726666756),(297,11611185204),(298,11611185285),(299,15369347237),(300,11074052148),(301,15369281588),(302,15369281669),(303,5192923331761425220945580265947294),(304,563000534513197081),(305,954848893110493205),(306,981897982155620454),(307,125732454690528032190963780),(308,1116972981668618360),(310,32040297616812779986280454),(311,11745419399),(312,15503581351),(313,15503515783),(314,5866771765253463220276),(315,614066621905435571060833452081),(316,532378599793567362925697572997),(317,1368229),(318,1450151),(319,10810269444492654731308),(320,1908903),(321,1116980129031184504),(322,1080984321119551632),(323,132506655170733),(324,1908873),(325,14020088499305101885472),(326,762601289780547599211818008582),(327,32038858770779428822024222),(330,16175128801),(331,36574175336301699497377809),(332,16175145189),(333,187470759501844),(334,12483674284),(336,96725429056282854917668884),(339,15385147569556372856885),(340,170157800778038081394164535987384625602564),(342,13577312602188096708653),(343,1207024624592855044),(344,1253428),(345,9335137999664952705213),(346,131956026753228),(349,3925101313739088668212658934113614508121653279),(350,13134568225872584286281),(351,10268844169),(353,4612100396326914007069),(358,86440004095051986280595478),(360,279805884528803071295477833760),(362,66497340261900917880791092),(363,9445773403368837316768),(364,77380107937453770278551742),(366,1040450275608486089),(369,119860929085644),(376,11806479192864682352657),(380,14315177831297999798288),(381,1153027620231151776),(382,11879702673),(383,633898146417930431326113570884),(384,1040457421494190213),(385,16644735060),(386,596749968981847515467665702964),(387,12953460909),(388,11879686289),(389,16174686381),(390,1135023660840230966),(391,1753174),(392,1117009819066105956),(393,12953460881),(394,16174817457),(395,16174686353),(396,12550823988),(397,12013690932),(398,9298199461219823001693),(399,102266595065909),(400,39216931961709172784092778260320165908),(405,16174760113),(406,13318932063474063417350),(407,586817734834426487486341054496),(408,9445818456958303461533),(409,136905305628891),(410,111225344855152481691770897),(411,846774597487591476),(414,16712081641),(415,8052809881137044388154088483897365),(416,12987070831177366765599),(417,1878069770600488980),(418,29319845686869884097708052),(419,16175145191),(420,102766516789375843963674678),(421,16175145161),(422,2039961),(423,9445872495206701088975),(424,4685793756448061363729504352280629),(425,136352327991349),(429,77379738971038301529112766),(430,3726571094801333297157),(431,633901773564567417596147302600),(432,623994323171292798251346698293),(433,105015240130715),(434,7933059331129169125523),(435,307042076661112988414421516332),(436,594280740024611149213982761113),(437,42041906555944420478323907749364359325),(452,106115557081245),(453,5192923328738667941059433684680897),(454,842263300809064500),(455,139100906020916),(456,968380033428332691),(457,626472621212241802047096029268),(458,7646777934906457516293054781685792),(460,15033376864),(461,139102986444957),(462,103915459944500),(463,139100905906228),(464,139100905775156),(466,16712016101),(467,9298023808194401632309),(468,527425932572828993108897931316),(469,1080987620459790493),(470,136903627808861),(478,344406966260224210857573063779643749556303),(479,106115691282591),(481,8855509139100525920446),(491,139104932995288),(494,10330505473188882989061),(495,1531340429659439124),(496,3434459056914608013030551566887000691502858284),(497,8892199941621991964832),(498,4868335443183932840905605418893364),(499,4103507276490550193379988303330092996650025004),(500,968387732828315801),(501,262473514794756239832910438404),(502,252565763055637102942576877574),(503,9150553418602596302968),(504,127003392000132),(505,116008275722372),(506,36573843402994766131363865),(508,1531277205324800073),(509,13134644787616005333065),(512,8892402627247341117606),(514,1531279404347588613),(515,33853944789817235360546820),(516,11953940565911115702276),(519,9187455935386055524416),(521,126039667306772343313571913),(525,1031444175261311109),(527,1026937276964864197),(528,954875284611965060),(529,1026932878649892996),(530,1260136400722486237292116237292924389730533393),(532,29318849481633906582274068),(533,1017926779175133331),(534,12027736550504854511622),(536,5192923331761425220960975106777298),(537,14227923028),(539,62644575387432825880401817655333797941),(540,1071984270166794375),(542,16712016073),(543,140754468790497),(545,14020088505352818434077),(546,1035941177416278150),(547,1080995317645164718),(549,116556286443604),(551,1265562078530797588),(554,1884281),(556,69823399088004176815374468),(557,1013428127953821748),(558,968389382096068758),(559,309519165702374330993159348249),(560,8892375605649576943809),(562,6936777502618954014772),(567,1139543211977146573),(571,15053020595190753755202),(573,9798992004),(574,1085491220020060320),(575,712789),(576,113809252466820),(577,15503982688),(578,1153045214095024288),(579,6491004974035404778905988606992416),(581,12101532537847171063878),(582,8892371093252916764838),(583,106389641527147772424486943),(585,1117019159009239113),(588,1153060609002676276),(592,8052809881137044388154088483864581),(593,1035948325315731656),(595,15089999660526313381934),(596,1008893188150665249),(597,9150296712871999447073),(598,9150287705672744706081),(601,32154296157679423470220414865566514355998795612191),(603,84566322259478138890712066092735627650650727017267220),(605,13577312604388730724423),(607,9445818463005751959728),(611,140754468692125),(612,8486213898726302490647),(619,12986944723789791436832),(620,1153058960272392398),(624,8486515704233505497222),(626,277323052425788736680382013444),(627,75264044999736955525308548),(628,76473413541208803838730374),(633,17181819099),(634,4095636594410358423596),(640,11806208971389683359769),(641,9298285040065083605182),(642,14228070484),(645,1139536614906912820),(646,1080987069898621072),(647,1013427027905290373),(650,7674633752569565028492),(653,544757999522153730336105742449),(654,2398355985748044677140),(656,9445768912415271485630),(658,1139541012484047021),(659,1878069768452743188),(660,1080985420899664029),(662,37782068079683264107937804),(663,140752186777772),(664,1531270604227944453),(665,15638257893),(666,15638241481),(667,1040449725517127830),(668,129757876101284),(674,257515709381291294091886379016),(676,103915527053364),(679,9335137992516717682876),(691,70125999554385140944257157),(692,1315106069726666773),(693,1153054011261984961),(694,15638257865),(695,1044961022799544372),(696,119988581118641326698717193),(697,1085493419445878836),(698,84122438516868),(699,12885893184),(700,2398355985198288732180),(701,8892375604547246407816),(702,139100905914420),(706,76171182104311844110925957),(707,968361341596360756),(708,936843840987472005),(709,614065413200886801227185823809),(710,1040455223679312073),(716,1139542661952815261),(727,140754468741326),(728,8117535783463230349364),(731,69521315270132645334532230),(732,11806425149670294986797),(735,9445818456958974992544),(736,1139542661952872654),(744,1135030266232471708),(745,8855477610052696006815),(746,4464580493531446640672),(747,67958505452747866653790152214800703496),(749,9445872508401914388673),(750,41210855092472251018873273622220497016),(752,12913148744694349021214),(754,1445708812404367385),(755,12986944727638216351775),(756,9445746393866909065376),(761,959348643239198748),(762,126457260597391),(763,8117535783463565893684),(767,9335133491666540036253),(768,9335083928977405091985),(769,8194373286363085913980289862074388),(771,614065412020146542477396090902),(775,16980582493),(776,626467786025566787825887985821),(777,7969952819826344042629),(779,77380587593332631518183569),(780,1135012671898640437),(784,7637744768020833730696),(786,1139538264443338925),(789,8080646800016091455645),(792,9335133494963800080541),(793,1896074823731028036),(794,15503720512),(795,959376132037197876),(803,15436873824),(805,16711942240),(807,15033368672),(808,1080989268317249641),(810,127008962683013),(813,1085494519158644788),(814,8117526774614707970100),(815,8892253969423082332296),(816,127008962560166),(817,8264825944947502260245),(818,6493974577307047788679),(819,1387141674135920659),(820,132506654941319),(821,783720903834050612),(822,77380144830933670420930736),(823,1121528813736173783),(824,132506655146159),(825,72543814273095854728355894),(826,12101960385860158988361),(827,13577884612119143186529),(828,2292174755704676234238833057022001),(829,29231426697018210614844962595620083348572123422745),(830,76473450110372896968196129),(831,64987289931640292439728278),(832,1711506409751666741),(833,684600474036781089),(834,1878109354898235477),(836,557118961434904002627092529205),(837,1135037413527888044),(838,29319845655362828647956497),(839,1878047777884643353),(840,5497733288886905765916),(844,9335137992516919034062),(845,16980517089),(846,4612194975767178092576),(847,8560320698774203703348),(848,1711436584655921197),(849,12987070831176628543513),(850,1648378493358686254),(861,9445872508952072798365),(863,1135039063399170220),(864,981896879624298639),(866,500914421643819640010504582637496452988972),(867,4612122911576070422557),(869,8892362091552361021492),(871,8892375605649576943782),(877,1013430327111311517),(879,5030515478852723785504544193970192),(884,13422764104),(888,12987016787981033013279),(889,7084410015748688412725),(891,111225344864159682557124625),(892,9335079439120800653364),(916,5756068781163868618805),(920,5111711971772292256281481385705525),(927,37783101282034714451451936),(929,75566387090065758589608086),(954,37887379407770423859072113561675268149),(959,9298276022415904407605),(960,594281345004146896826260308020),(970,1080950232232017972),(972,62870636653085369849487502),(973,4612172464368527114300),(974,1751958533056086060),(975,1823994134176776196),(976,3578961113414436593686),(977,1842008532686258180),(979,2213847997219260776468),(980,8449599696438547390597),(983,3547445),(984,15973441695),(985,1319590975911280644),(987,9335020892328060756020),(990,3350797),(991,3350799),(992,3481873),(993,959370085729984564),(994,1531277205727518788),(997,39881383643390443131807643919503704200),(999,3514649),(1000,4169401060404111065105),(1003,3318043),(1004,27807507699133690547486740),(1005,3514653),(1006,3547421),(1007,3383583),(1008,3514655),(1009,3547423),(1011,3252517),(1015,30830043577577798159613956),(1016,12101532538946816909380),(1017,14352044320389790793794),(1018,1783483730447679532),(1020,1819512527466643500),(1021,574474001738252496559116836999),(1023,18610672720312785016853349397329739785),(1029,9445818464106941358256),(1030,584371778990724007074964283556),(1033,3547447),(1035,307041168527758110209454997532),(1036,122406174453910658544091140),(1039,124258908332084),(1046,3547457),(1047,3252551),(1049,132504104460445),(1050,1878069770868924493),(1052,3006815),(1055,12138466567739165966416),(1056,3481929),(1057,3514697),(1058,14942340130748496445506),(1059,262472003637517751443241058334),(1061,3318109),(1063,4612194978516762591264),(1064,5030582340612753309935096401281144),(1065,563009333223923780),(1066,3449113),(1068,414377898989232148),(1070,1134992872366907445),(1071,2515281262251981731506388558430236),(1072,118211795869897),(1073,544758907139062834766384636038),(1075,14942245541958624911366),(1076,4868332964281059952614886513688712),(1080,1032479775533247784055673954340),(1081,4462664967283387007182228157538357),(1083,1878060425221546052),(1084,70126147164360480325681288),(1085,3481957),(1089,262473513872351470606270898180),(1092,37782510945682611908288544),(1096,15385147560759206092853),(1097,3481969),(1098,131951194325124),(1103,309521583554013555853260726297),(1104,123709488275606),(1116,1076479072627450006),(1118,725163654659670032),(1154,1878069767647240212),(1158,2150175606465101724096830399414301),(1175,11806353092076257116189),(1186,1139534415213011092),(1187,5111721883152247919017174500581509),(1188,138554573168781),(1189,4612122914324513988633),(1190,66498779337617298539855896),(1194,1031445275377049801),(1196,1085491220020134095),(1205,1117012568181407864),(1218,1139531665762648237),(1219,10330505474288394600455),(1220,3136239255646682480669),(1222,140753596367067),(1225,1387177410411536413),(1231,1040450275608092804),(1233,120411020517526),(1234,7342659913237203632263),(1242,1012719580079089380500709834777),(1247,77380587633869427754893516),(1254,1085494519158907081),(1259,8486475169637500305608),(1260,4464580475937247166496),(1269,1441187618040832017),(1270,1080989263015518262),(1272,1026930674324283446),(1276,1116972980930379896),(1278,9445818456959310561487),(1285,29319845709414272392757277),(1302,257520848090832965900827885576),(1313,309519165702428384634584989728),(1317,15089914069593136472110),(1321,77682670870730423319306313),(1330,11806208974138932191261),(1332,16845750444),(1333,5132068674705623946038599567777845),(1334,2892057),(1336,563009333223923732),(1338,12953575596),(1340,3416421),(1341,34156213174255431426113604),(1342,4464621025928227135520),(1344,1387155418501259289),(1346,3383607),(1347,1265545583842869270),(1348,3416445),(1355,136905372655817),(1358,68725181423645),(1366,123709488275654),(1367,1387177408263856153),(1368,1387144422915022873),(1369,126456656355462),(1370,10268639296),(1371,139104932954332),(1378,3121473),(1385,139104932921560),(1390,118761685950614),(1391,186926976696405),(1392,4169401061503622692881),(1394,141295566651456),(1395,3416405),(1400,1040457422434017446),(1401,3514721),(1402,2892097),(1403,2629941),(1404,229251731456020),(1405,72845344589573134576918664),(1407,3449173),(1412,563003284097843229),(1419,8302025743848468701344),(1421,262470492037476332793191841836),(1422,2398355985748044578848),(1423,968384434159108228),(1428,41210530509533317509903960959219826808),(1429,10268098612),(1430,8560262140434176327816),(1431,3416373),(1432,136349710483510),(1433,9445872508949925167261),(1434,1878069771674361948),(1435,2793781),(1436,382843355278901268),(1438,2924885),(1439,7969952819276588228755),(1441,2398346974700163596320),(1442,29319845709414273399390228),(1443,3514709),(1444,4464580475937112850464),(1446,1139531666702352538),(1447,68010010412628728526020741),(1451,972895731307806868),(1452,209460992057364),(1453,1711436585461260333),(1454,563000534983155732),(1455,563003283292266521),(1456,4612100382582011887636),(1458,11806479192864883712025),(1459,7969952819276588228756),(1461,7084252354570109820981),(1464,4612194980716792684617),(1465,37783101282028116576018457),(1467,1711436585461653564),(1469,120411020517574),(1470,4612100385331395133472),(1472,1878069771674361916),(1482,3449161),(1484,257520848090801439051752808456),(1485,17181941998),(1487,99136086640987943144570948),(1490,194072191664188),(1491,4612122918174146920480),(1495,32644834507269867032854596),(1497,1139534965237276850),(1498,1139531116677685405),(1499,9335097462319832735945),(1500,9335097462319832735908),(1501,1139534964633067667),(1502,139100905914525),(1504,14610298737421724516418),(1505,563009332753899549),(1507,8301958157964865118341),(1509,563000536661000252),(1510,29319919527907518889558048),(1512,8412616123095850721344),(1514,16710631478),(1516,1445724207446794300),(1517,11806425167262682431505),(1519,1080989263283986486),(1520,4612100385331395076128),(1523,2398355985748044546068),(1526,12987016787981905764384),(1527,106389641527147772022104089),(1528,37782916796577929578946591),(1530,139104396026076),(1531,3394583733124747935764),(1533,139104396026044),(1535,3547417),(1539,279805883643336819066108297233),(1541,574473397570256365454703108116),(1542,4612100396326712680473),(1543,563009333559468052),(1545,118211795820679),(1546,4612122914324849532953),(1548,1873515038850056200),(1549,1044961022799282245),(1550,71333560125763489279221905),(1551,208923115102300),(1552,136354877866039),(1553,842261101920100502),(1554,1017933926738911410),(1555,8523368657784918974599),(1556,563000535318700052),(1558,1026930671908069430),(1559,1441249191900200992),(1560,5571331088157394542612),(1564,1531279404348022804),(1566,1387155418031357977),(1570,279807698323500492044639010848),(1571,229254349103124),(1572,1153060609002299549),(1573,34155733486841473699938324),(1574,34156139369260889183625233),(1577,279804977834523939713378205728),(1584,8117414155484079988869),(1587,623997044287548752422864822472),(1588,29319845686869884097691656),(1589,9335097462319832473764),(1590,186930197864468),(1591,864776896871931929),(1592,1085494519158989007),(1596,34154847921514998585786385),(1600,154487558414356),(1601,15973703870),(1604,19647332181193240051105812),(1608,57729344125858038400942105),(1611,111527576292024697709862929),(1612,309519165702320285048851537928),(1614,74962108724252676436459620),(1615,15973769406),(1618,229252201357332),(1623,37783101264017566357487648),(1624,10330415389651463372805),(1625,66498779238544706425299091),(1629,9150666049822886010953),(1635,140749166706847),(1639,102762421323924269040902169),(1640,99136086640987943144554504),(1642,3579051193653321211912),(1643,17181941950),(1644,1080981019094589574),(1645,14647012062339038109700),(1646,123314603042287727034376258),(1654,106115690315806),(1655,12986944727088862855199),(1656,10330559504839942021139),(1658,27808430045344575414018068),(1659,7932955723595909308551),(1660,16980123807),(1665,972895731106570441),(1669,14942159953224739758086),(1673,16980123838),(1675,911201249501394458749705191504),(1677,29319845709400527020957716),(1678,12987016787981905797152),(1679,1117003217701371920),(1681,11806479192865823432736),(1684,9150553421901131186296),(1686,299484210213223333887750577621363996172296),(1688,118211795820694),(1689,16980517102),(1690,16980517095),(1691,16980517054),(1692,1396146124343336982),(1695,1878056576125411405),(1696,37782510914143669815861273),(1697,9335047910077265846336),(1700,168797668150216573936684183442075429158916),(1703,8781695141208057897161),(1704,1085494518957662409),(1705,990910129817288852),(1706,108312969494662),(1708,11806479192865621934111),(1709,99135754568056224505602065),(1711,990910129816895557),(1712,1040449725718405270),(1714,544997683828957251),(1715,1085495069048881318),(1718,623989487689483388551901184148),(1719,139104395993295),(1720,72845418376549429549342860),(1722,981902929958609095),(1724,136903627808966),(1725,9150490364358582894712),(1726,118211795796118),(1727,19647332235236435579551764),(1729,9335115471767049961629),(1730,257515709381282286892631638024),(1732,1153040266292764879),(1733,127008023158985),(1734,5030428807029197617490431284813844),(1736,68916741670855888258367620),(1737,123314344747336099095494722),(1740,11437274089914821238809),(1741,7969961829221736317074),(1744,140753663000735),(1747,19647073881740212246355976),(1749,1121528813937418453),(1750,4612194980717128228937),(1752,1387164214124249093),(1753,111225787599528250737033264),(1755,29319587319862861882433561),(1756,12987070831177568362525),(1758,29319919473846178935898120),(1759,8560329699925943435414),(1762,1878069770600489028),(1767,16980582620),(1770,15436906723),(1773,13134644792563942072388),(1774,1153060608935772366),(1775,16980492513),(1776,118211661054084),(1777,139104395894989),(1781,136905372795096),(1784,871608923411475773052359835680),(1785,1067478469435760772),(1789,12544240884268098854917),(1792,1076488417469587590),(1795,12986944728737324933137),(1800,37782658519637950900740149),(1801,8855405546411947974813),(1802,10330505479785952755729),(1803,1878069769794920477),(1804,139103724642493),(1805,1589824000480419869),(1814,9445746394417000358045),(1820,837764099362398351),(1823,139102516682909),(1829,99136086640974748669124625),(1831,77380144848956865694474416),(1832,12544240884268099248148),(1833,1121514519011033236),(1834,114859759342597481028755488),(1835,16980418753),(1837,1531276106215890964),(1838,1126026915805282482),(1840,990910679573217413),(1841,131954348261448),(1844,27808430103891370167156756),(1845,3579051193653321211926),(1846,5111721882547748115721712494100628),(1848,10330613566177009647636),(1852,9445818456959310553289),(1853,8117540287063193264261),(1855,1139543211976663185),(1858,1044962122311262409),(1859,140754267545831),(1860,206716307120201),(1861,118211795476633),(1866,1387155418836803613),(1869,138555176222816),(1870,9335178530960543547549),(1871,8855473093258928529472),(1882,65289927286993155009855620),(1884,1040450275608510671),(1885,15975173132047370936345),(1886,76473450461726246140805320),(1889,1013430876397641885),(1891,136904768757976),(1892,1878069770264682541),(1893,118761685926023),(1894,1080994217999245484),(1895,972895730904850567),(1896,11806353092075787255839),(1898,11363757346092111798297),(1899,131957436235919),(1903,968389381894430855),(1904,1121528813937500375),(1905,309519165702428384634585186336),(1906,9335137996365948010660),(1909,1130524467044843668),(1911,10330613570575056158737),(1912,1153058959668330702),(1913,1139528917520195737),(1917,138003206561927),(1918,11806208974138932191257),(1919,1085494519158989001),(1925,9335169517714511872120),(1927,120960977617050),(1928,16980517071),(1929,7342659913237203697799),(1930,120410953269398),(1932,61151627840759837748313717404443615249),(1933,111225344864159680946511889),(1934,1135039063399170237),(1935,120411020517511),(1936,1531292598890307652),(1938,1031442526463664276),(1939,1010191112170186327141122588703),(1940,126458870366263),(1943,7933032301282316247190),(1945,12986944727637813633041),(1949,1585388571379499040),(1956,207266331328604),(1957,131957302001805),(1958,12987016787981436035104),(1959,8560320689428623818916),(1961,16912449657),(1966,1753209),(1967,137454457053343),(1969,2031830),(1971,9335178530961348853917),(1978,1022438075987951764),(1980,3925101313739088702876491449669232917922283552),(1982,977398225181523992),(1984,9150292209824074612856),(1988,25692072022796618007052313),(1990,136347495350296),(1993,111225344864159682557190192),(1996,10201538584),(1997,16644243480),(1998,633901773380077451713015414940),(1999,45943793268270233488375861),(2002,7969961801733610045575),(2006,1067476821242126496),(2012,132506655170726),(2014,1071984270166999175),(2015,1040449725516734599),(2016,10330316306611035054088),(2017,1531332181376016404),(2020,279807698323392388059114111008),(2021,1139534415213011077),(2022,1315079681447600149),(2024,11806353092076257017881),(2025,1711436585126027349),(2027,1035941177416278183),(2028,9335083938325132976273),(2029,7047219245488460496928),(2034,8302025743848065704081),(2035,1711436585126060123),(2038,1711436585125765173),(2040,11806479219254303899693),(2041,96718677692073663508422681),(2042,111225344864159682288812109),(2050,16980385982),(2054,1711436585125814331),(2055,59847953106111429574983815),(2058,14610298723676822274079),(2060,139103724904623),(2061,14905446628856175190060),(2067,12819202207),(2068,684593876228808725),(2071,14020088505352482988085),(2072,14905446628856040955950),(2076,53199193144132843315757192),(2077,36573843402976072084668436),(2079,76472675441731484377055377),(2083,10330505479785952739345),(2084,17614096554156082378927485722017472516),(2087,9335178522163913654445),(2090,9150287705672744869909),(2092,5111761501465224958596606862622853),(2093,309519165702374330993159118865),(2097,9150598491985956544632),(2098,9150598490336890331256),(2099,27808430090378922017603604),(2106,3023169),(2109,1884247),(2110,37782510914131023553019924),(2113,2292184663456931848695686485114912),(2116,34154847921516098097430545),(2118,137452846563503),(2119,5111761501465225093730987721425028),(2120,279805883643345844957060694033),(2122,139103724904655),(2127,4612172453920750608413),(2134,1085494519158907076),(2135,1535774206540029981),(2138,2535563671855448907461402672087084),(2139,12987016787981905371153),(2141,2150098845719631791801134525636612),(2148,6973107968236325093396),(2154,62569032400989367489888392),(2157,77380587588807585776345142),(2159,76473745654667421163258044),(2160,1085497268072390820),(2161,69823915677937673894011027),(2164,9445872489157440684189),(2166,1000352269977598010409617891360),(2169,12544276920213017632788),(2170,1139540463332327612),(2172,10330469431197724491796),(2176,137452846440607),(2179,132506655138011),(2180,1153060608063275196),(2182,8302025743848468381841),(2188,66498779238544706290983045),(2193,239478005799084820490659234402112782990398207102697478),(2195,96717644530288697423372305),(2197,7674732831760427630725),(2198,1031444175731146949),(2200,36573843402994766265679897),(2201,9224362942036186472595),(2202,564563529583925776382690467982),(2205,4868335444392969322969178897121424),(2207,12986944719391476154397),(2210,16107118704),(2211,9150485859658302169097),(2213,864776894456184885),(2214,105565935476894),(2219,120410818732189),(2220,8449599695888791535749),(2227,1000352269977598010409483690016),(2229,1000352269977598010409147957277),(2230,435580207154399965940830382033066233430045),(2233,3568273057008844520987282489614878585668354080),(2235,123615100264518088329838596),(2236,15089733919008555704326),(2239,1080973869852729398),(2241,594281345004146902877802709192),(2244,1085487370991116421),(2246,33853833920188962826453008),(2247,14647043593583743614985),(2248,343040685466027991641699281211697637982344),(2251,136904768757975),(2252,10330559516384881221654),(2256,4612122903329061986333),(2257,13429734148748914237484),(2261,1139542662556950734),(2262,1581209),(2263,16644882552),(2266,13023815693936053395461),(2269,1044962122311327951),(2271,139104060407996),(2275,118761685827763),(2281,1387177409069359124),(2284,11806479192865823432752),(2288,36573843402994766265679903),(2289,19647258425753687946420244),(2291,1035942826683719814),(2296,1711436585126076507),(2297,208923115102268),(2302,532377692803698932158942093332),(2303,1013428126947205273),(2304,3136216737647471829014),(2311,14499438108649850052614),(2313,106390084249001693230407705),(2314,12987070831176427577376),(2323,122406174444903459155132420),(2334,118211795796121),(2336,116561655931021),(2337,1121514519010648196),(2338,17181941980),(2339,136903963369685),(2341,12986944720490987782175),(2342,16980517084),(2343,1878056575655550996),(2346,14647012049144898576388),(2349,71335183677961896652873934),(2353,37782916828106974120386613),(2356,841887784256970507512711421961),(2357,16980386012),(2358,16980385949),(2362,72543150154257864512987270),(2367,1139534415548580000),(2373,9335178530960543432861),(2377,138553901154359),(2379,9445746394417134690464),(2381,17181663422),(2384,123709487784083),(2388,122416283436329225825755142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1154080871b0081 0x58438d86728083 0x1063918f630082 0x18a2080c309008d) (w 0x18b20d2c9a30836 0x231426686932256 0xbac78d86ed0dce 0x18ec0d786c302e6)) (q (w 0x5ce12e85330c0a 0x35216fc76d087d 0x24142827d2482 0x47c5e385fb20b2) (w 0x2a7448482330756 0x228c44981731376 0x1b495080730e4a 0x91412e81a502a2))) (q (q (w 0x14cc30291bb0ac2 0x1ba438d845505be 0x45fa0b9c0411f32 0x45140b981a58e36) (w 0x26ec15389ae82e7 0xb7c38d8725113a 0xf24874800884fb 0x4514328827c850b)) (q (w 0x5ce020845502e6 0x1c6c0b080d70d11 0x1040b981a50e4a 0x1063918f630aee) (w 0x2eec1f8825d0601 0x1894004829d0a2e 0x9cc302856d176e 0xad206bcaf104e2)))) (q (q (q (w 0x2dec16e8173965a 0x10d42b6808b0aca 0x1d5c3ae836a84fb 0x18f431f87112212) (w 0xd4a153cbbd0e5a 0x1154020827d0e46 0x1fec1f940419eba 0x90c2a885670a32)) (q (w 0x90e2ae858d086a 0x306a16ecebd17e9 0x2bfc19285230492 0x1d0445b88b10f5e) (w 0x1c6c1bd89ad061a 0xb7430283471ea6 0x2216ec4550082 0x229c279882d090e))) (q (q (w 0x19f43968f110ed6 0x27c44d689bb0e4a 0x1c6c22a83470d9a 0xdac699890086d7) (w 0x2f2a1b5c4550d9a 0x1ce44d68c2d061a 0xb741b5837b0e36 0x34cc4dd42dd8082)) (q (w 0x120a1b5c71b0d9a 0x10416e836b182a 0x10216ec57708aa 0x46221b5c45506d6) (w 0x15940e8845916f6 0x100433483470116 0x354438784350d9a 0x7467cf89ac8117))))) (q (q (q (q (w 0xb74045836b0e36 0x3d742bb84550082 0x46ec27c800885bb 0x1ddc743870902da) (w 0xb747ae816da20e 0x10622a8041068e 0x93402091ad11c9 0x26b439189b7134e)) (q (w 0x395c4dd424d8e36 0xb744f6823a85bb 0x9342248e6304fa 0x8ee38d84550082) (w 0x1f4495839107e1 0x17c412488c5040e 0x1ebc4358329216e 0xf7c371885b15ce))) (q (q (w 0x2bc421b82730e4a 0x23944848c0f17be 0x2a742248e632052 0x115413e80410ada) (w 0x93411d871b0b3a 0x1d638d80750732 0x1de427984610011 0x202c7ae807d8d9a)) (q (w 0xc541a386cd0ef2 0x1d6020845500ea 0x1c9434988771139 0x436c0608759185a) (w 0x38640078e57135e 0x4ca007c77b212a 0x71c03d87330326 0x13ec04f80d5056a)))) (q (q (q (w 0x19c7e040c18756 0xe5c03680c1118a 0x29d41e38ced060e 0x46ec1d582d91d86) (w 0x493c4d786050a66 0x1c94453889d17fe 0x8e4242917f134e 0x3c4dd8a9d1212)) (q (w 0x1dec2b5902911ca 0x10403a8f5d235a 0x15b4121400f88aa 0x3e38d800e8083) (w 0x1b647de40758562 0x64e03a86728267 0x15b43028e8501ad 0x1b426680ac81af))) (q (q (w 0x3d2c16a86e50dce 0x9cc8df87950d26 0x18f436186d90b32 0x10d42b68d4f1d0a) (w 0x2b606b80890742 0x26b44d0821b23f9 0x1a4c36b86308477 0x92413d86150c7e)) (q (w 0x1c3c11d80f9066e 0x35c4d780ad0e22 0x3c641a488c50742 0x2b9c53c8af31126) (w 0x1c9444e88a51146 0x26844d688e501d2 0x15b400789b70e5a 0x11540c9827d086a)))))) (q (q (q (q (q (w 0x36b44e440ad9376 0xfdc42940e99382 0x96c31386290d26 0x3d24392423b8c0a) (w 0xc3411d89ed17be 0x64c2b68739135a 0x2b60078455015a 0x1dac24c84f30011)) (q (w 0x371444e41939e22 0x8ec4f88c2d0e4a 0x1a4211dc9ad061a 0x152413d8337024e) (w 0x140c1d7889f1212 0x9c43848711135e 0x19a42008d511dfe 0x1d44d088e50476))) (q (q (w 0x1b341a381931376 0x1d60078455015a 0x2b603b808307e1 0x88404f830901bd) (w 0xc0413983f08477 0x1c247af424395e2 0x1c6c03a424d8ce2 0x10ac1f840759eba)) (q (w 0xc043388e85053a 0x181432d825b139a 0x1d216ac669068e 0x1f203ac00f00e2) (w 0x1de436683471016 0x1db42d7407d862a 0x1bc0ab900e85bb 0x3d4a180c44104e6)))) (q (q (q (w 0xd2622a807505be 0x1b6c1e682010e85 0x145c0d78b2b0192 0xa4414982b70e66) (w 0x1afc210802d0836 0x18a48dd89a1094a 0x1814299825b0c4e 0x3c03a82df0082)) (q (w 0x1fca064c34908aa 0x93c3f292690356 0x2b9c92788430042 0x2274452837f10e2) (w 0xac447287250f36 0x22c47e9873d0b4e 0x269c5ef89af0c66 0x26cc04789a1185a))) (q (q (w 0x3c06480410ca2 0x1c6c1a4845500ea 0x5b47b140219eba 0x11543918021068e) (w 0x3e007807100ea 0x160c2ef85a10cf1 0x29f42ea8b490766 0x82c26e865723c2)) (q (w 0x1d6023829c8043 0xc941938b770ad1 0x1e44ec90150fce 0x20b432b837b040a) (w 0x227454488a70f5e 0x20e42f040c99d12 0x14120b6c4bd0d4a 0xbf4174400f801e))))) (q (q (q (q (w 0x1b6413883cb0172 0x8162528f1c8357 0xa463b692972355 0x11ea174c06d0f95) (w 0xad48998f150882 0xa72192c2b50e66 0x2c7c76f4327903e 0x15fc7654349912a)) (q (w 0x30921b5c8950692 0x485415d43ab8632 0xf362d08d1c8793 0xf7e6ef88b905b9) (w 0x1d120c7c18f04e9 0x16745448dc52346 0x1d14011840684eb 0x167454483431b8a))) (q (q (w 0x35bc0cc86988047 0xdb460e43f38eee 0x101e1ba87408807 0x2fec0c986d50af9) (w 0x219c09c8e708327 0x22210c08f0f3e 0x48f2215c733215a 0x146a21bc55b0126)) (q (w 0x14448808bbd011a 0x3fd221fc5c90e5a 0x72c3b38d490d86 0x160c3968739075e) (w 0x154c33a8bc08397 0x35f222cc13524aa 0x18743c081af00aa 0x187c31180e1084e)))) (q (q (q (w 0x354c089848b1d9a 0x59407c81a31a92 0x1b0c3b3914d08b2 0xbac8df86930dca) (w 0x72c8988fd106da 0x23c28f892b2496 0x16444d9872d0e72 0x229c5ff882d0b06)) (q (w 0x224c4528af31086 0x194030805d1146 0x3c2888a7d035a 0x26dc26e89a11d12) (w 0x19c3ff41a3935a 0x37c41fb85b088c3 0x409c18487988907 0x1d8c3af80bb0982))) (q (q (w 0x1ec44a44879de2 0x120c481448b80de 0x250c90a85a5108e 0x164457988430a86) (w 0x94c08044838b06 0x4061e590270a92 0x155c28880930a95 0xf2e44983e68127)) (q (w 0x1164876922702c9 0x6b403080650396 0x29f45f684dd0b06 0x20b400785111aca) (w 0x224c42188a717fe 0x2bcc10d86f11146 0x19ea0e5c725114a 0x16cc00443e79ab2))))))) (q (q (q (q (q (q (w 0x12666f18f11249a 0x1ec0df818b08f5 0x2bec2e380a100de 0x16941ca406f862e) (w 0x229457983811b72 0x6b43338460872b 0x127e26788a70f5e 0x1567eb80550aa5)) (q (w 0x1882260c76f1bb9 0x4a4c4dd44f38136 0x293438f89b68a0b 0x11dc8bb903a8a27) (w 0x2fb41e6834108b2 0x81c37884570036 0x26b449584dd173e 0x210c00785111366))) (q (q (w 0x23c39288a515e6 0x159e11a88688a47 0x15a64d68b5f1211 0x5a41e680fd2091) (w 0x81c81d83410de2 0x2ffc1ee88a515e6 0x8aa2c6c725114e 0x455c28d848b014a)) (q (w 0x1634495815502ae 0x26cc4d68eef118a 0x23c39288a717fe 0x2960078529026a) (w 0x11162fa89a50889 0x1c542a980f1063d 0x2e6c6ea83c1098a 0x1cb472b876f1a26)))) (q (q (q (w 0x122c27940f18a22 0x19422c43c18626 0x16341a08bed035a 0x210c0078511040e) (w 0x137439288a515e6 0x3bbc1e088c488b3 0xe447978895026a 0x24ac676808d0446)) (q (w 0x26cc4d6856908b2 0x229c5ff800f0a22 0xf06258808f0e4a 0x109c31b8d5f173d) (w 0x3ae42e08e6088b3 0x1316288855b048a 0x72e49581cb1341 0x154c0ab86e90e36))) (q (q (w 0x3c6c585110882 0x23145de851a82af 0x26840e58f191ebe 0x2294579800f0e5a) (w 0x72e39288a31126 0x13ce4848ab11341 0x1c9445387af0e36 0x269c0ab81ca8b1b)) (q (w 0x16342e4871b136e 0x1c9445188930cee 0x3c6c584c51f32 0x820abc39908aa) (w 0x26ec4d0892b06f6 0x451438d808f1366 0x362c74583990dd2 0x860ab800f08aa))))) (q (q (q (q (w 0xa320e5c2150729 0x184147866716ee 0xfd403c81ad05de 0x3247f9837b0436) (w 0x269c4dd89a109ba 0x20b40478511136e 0x362c7cc88a70f5e 0x2a243408455001e)) (q (w 0x55c0108725113a 0x496a010c3990e36 0x2d340abc2b50d66 0x1cb42e08e5d01e6) (w 0x69401040f38c0a 0x8600784551b16 0x820d6c76f0bb5 0xe2428d428da35a))) (q (q (w 0x18446285230356 0x109c220845700ce 0x15a405285290aa6 0x23944dd84dd0782) (w 0x362c28889b7134e 0x3c22a8021035a 0xa3439288a51086 0x362c0d283990e36)) (q (w 0x26ba010c00f08aa 0x26ec4d08bdf24c6 0x16b42a083f70e36 0x143c0918655056a) (w 0x3b2c8d684e9048a 0x115428885551d72 0x13ca052c00f0042 0x2314495899f169e)))) (q (q (q (w 0x4d431a82970192 0xb744dd89b31142 0x3c28885551d72 0x38b455789088193) (w 0x229c3d780c90ef6 0x269c47289bb1d12 0x3ae416e8d8b136e 0x8422a85110aaa)) (q (w 0x29638d80a5001e 0x195415a90e308f5 0x3ae40528651009a 0x150c01085551d96) (w 0x3c22a8d8b0a22 0x13603c83c88043 0x1e601082b11f31 0x845f7871b0345))) (q (q (w 0x12a439288a515e6 0xe64374807902c2 0x451400784551b16 0x1b94177816c814b) (w 0x2fbc53e84dd0dde 0x94c14e40c98436 0x48e08e81970f86 0x5b62c481df01b1)) (q (w 0x2bcc78c80c91195 0x1c944518893114a 0x280c19a88d0832f 0x1c944518893032e) (w 0x28ec6ad8a0c832f 0x163c0b6819711aa 0x3b3415a8507056e 0x1064019802d07ee)))))) (q (q (q (q (q (w 0x48c1f886550cba 0x3efc2be91bf0d26 0x150c05281c90ba6 0x11546c5862f0a22) (w 0x1c9445288430042 0x3c2e0872d00f2 0xf341f341238aee 0x120c38d86f11376)) (q (w 0x3c5f78a7d0b06 0x2bcc453882d011e 0x1ba48a28725114a 0x58425483990cee) (w 0x65e39288a31126 0x5541fb865d07e1 0x116442385530fe2 0x3242c88583092e))) (q (q (w 0x18bc2a18bef14fa 0x229457988430042 0x19dc2888fbf0392 0x362c39288a31126) (w 0x32610d800f08aa 0x16c41f884190569 0x68e2c391570a52 0x32450881cb1221)) (q (w 0x1c9400784551b16 0x840cb808f0732 0x1e400784551b16 0x28ec0e58a608193) (w 0x3efc0d180c9123e 0x11546c58511032e 0x1e4392808f0042 0x3260918577001e)))) (q (q (q (w 0x274091c30901a9 0x132c1f8850d00f6 0x7940f5902702aa 0x10ec2a986d7011a) (w 0x840528196811b 0x1b5c1e1808d00f2 0x144422a8d8b0192 0x1c203cc577001e)) (q (w 0xf9203cc0790042 0x15547658aad1d72 0x91c1f8408d8a22 0x44b43998e5d0636) (w 0x96c30291bb0c52 0x1e432186510caa 0x11546c58021011a 0x35d2010c00f0a22))) (q (q (w 0x184c3158b1f167e 0x13203cc8610aae 0xee44168a8915e6 0x229c44e88a50766) (w 0xdec105872523c2 0x26cc4d389a11256 0x12647a9871b011e 0x3c6c5802100fa)) (q (w 0x3d4a026c4550732 0x32600780a58932 0x211c3f9805705f1 0xa2c90a82cb093e) (w 0xdec10d8ff307ea 0x150c4d389a111ca 0x20b404786e10a22 0x1a044528af3114e))))) (q (q (q (q (w 0x1264392889d1512 0x32438d800f0042 0x3a2c0e48d8b00fa 0x1ec414e829f001e) (w 0x84026824d0d9a 0x82026c39908aa 0x29a202bc00f014a 0x1b342818c9f0ce2)) (q (w 0x3dc2a38d90814b 0x9ec6b3844108f6 0xc641c68e5d04b2 0x129c1638a69053a) (w 0x144405283af07aa 0x362c03e83470932 0x1c3428140a58256 0x94c8a6839d066e))) (q (q (w 0x48540958477014a 0x2bcc484924b0682 0x229c45281cb105a 0x268449586830e4a) (w 0x3d4c04789b3134e 0x134158849900fa 0x3c22a8d8b0042 0x22052c3990e36)) (q (w 0x1c4428191bb0152 0x152423d833700a6 0x24242f9858722ae 0x23c4d087250396) (w 0x1c6c00785111f7e 0x1ec414e82531ea6 0x1f4052824d0d9a 0x12640268455068e)))) (q (q (q (w 0x1361cc800f0042 0x1954052c71b13e1 0x309c2a6814d0aea 0x3c6c585110ab6) (w 0x1ccc896842a8153 0x31c407583af0a06 0x190c24c89f10c0a 0x362c010807d009a)) (q (w 0x12a438d800f08aa 0x13422a80570152 0x1154010807d0aee 0xa7414380a480af) (w 0x15c12686cd0f62 0x11546c5804d0042 0x9c41934057801e 0x2947dc86050cb6))) (q (q (w 0x13422a8d8b00ae 0x13600780210a22 0x5aa02bc12922b1 0x8043ba40a58646) (w 0xa64345914d235a 0x1cd4195866d097e 0x25640f2875f0b7a 0x14444eb835b0da6)) (q (w 0x155445080490932 0xa543bb85bf155a 0x108c01980d88153 0x904365866d0512) (w 0x18dc025832b16ae 0x2a403881e50e6a 0x1b4c4ac875f0b7a 0xd6c2fa91e708f2)))))))) (q (q (q (q (q (q (q (w 0x16fc14a89d709c2 0x22842aa8ecb155a 0x126402687770092 0x8600785110042) (w 0x38b2019c0f10981 0x37541c5404b8ef6 0x17143b781ad1cae 0x60a026c5111bc6)) (q (w 0xee443587db091e 0xdec5848ca5014e 0xdec5b540c98b4a 0x14ec431872881b3) (w 0x119c3fd8083093a 0x144421a8d6108da 0x3ae2b6840b0aae 0x76c0ec80e5030d))) (q (q (w 0x1b0406e40f1815e 0x2206ec22115f6 0xc5c57d80dd09e2 0x60e87a8ee481ef) (w 0x12da0cbc25d0c59 0x1fd42ef8dbd0ae2 0x166c2c982ef0cf2 0x52a0d1c21b09ba)) (q (w 0x209c415885515e6 0xf642dc81a2834b 0x43410d8579034a 0x16446e789b88347) (w 0x1bda0e5c59d1376 0x46620eccbdb20ea 0x2ffc3d78ae700d6 0x36f443a886b105a)))) (q (q (q (w 0x1ae10d810d0bde 0x1ebc21082a12035 0x1940edc82d17fe 0x17bc6de887500c2) (w 0x43b20efc21b021a 0x7ae4168bff0842 0x36f443a806100ca 0x86c08684dd0bde)) (q (w 0xd405c80748483 0x63423d848b04ee 0x71c0e186650316 0x25ac84180a105d6) (w 0x90442384b1097a 0x250446b8bb50442 0x2f9c0d1836d084a 0x86c08685e30a86))) (q (q (w 0x11240e58dcf14ae 0x16442c9859b011e 0x336c0098eb480eb 0x19943fa87a7026a) (w 0xed417582f307a2 0x19421041c78762 0xf6c4c3816b2062 0x3e4c44c882d17fe)) (q (w 0x235c0508221038e 0x12c425e909112d6 0x250442384b9176a 0x1d41da83b703be) (w 0x86c6e78a570afe 0x16442a18161021a 0x166c2c9851f0bc6 0x11240e584dd011e))))) (q (q (q (q (w 0x2e47c0903e80eb 0x71e17582770cca 0x19941b4830906c5 0x31840e1847b0602) (w 0x14740efc0cb06da 0x7c2120c0cb038e 0x7c604d809f204e 0x2b9c5ca8af300d1)) (q (w 0x44441288271056 0x77c12083d300d3 0x54406581f1038e 0x10944a088d7117a) (w 0x295c0cf85910a86 0x23c224860f11fe 0x1f8c07840cb80ea 0xafc43a87d70f96))) (q (q (w 0x12cc3fc84b10bbe 0xbd4177867911ae 0x295c0cf85e305d6 0xd9a078c3770416) (w 0x2bcc37786f11872 0x20a44158ae71126 0xddc0788ed1104a 0x1374224857917ce)) (q (w 0xdbc07841c78416 0x1a41ec83d501e3 0x1ce4065820b038e 0x23fc52b859b0b26) (w 0x23c22481cb0c1e 0x413c14e406980ea 0x3d7c611867f177a 0x250410f815106d2)))) (q (q (q (w 0x1cb403483af076e 0x72c03a860f11fe 0x2932034c4490b22 0x297c03ac0110e3e) (w 0x1a603480cb936e 0x71e21e856315a5 0x37a0e5c9b9134e 0x13dc050882d185e)) (q (w 0x347c46b88750442 0x2da0efcae10bde 0x8ec0e180df031a 0x235c11084f70142) (w 0x77c25e81d91a3e 0x2de25884d312d6 0x209466d8ae70a61 0x2c6c87684290bae))) (q (q (w 0x364c4228bc10cf2 0x4342bc859b0b26 0x70e10d8f8906ee 0x1aa05bcbb5016d) (w 0x2dc4a0806b8bbe 0x3e241b681c309a6 0x283c52b821b0b22 0x46642988cda816f)) (q (w 0x223c5ff8ae702d6 0xf443fa86ed1132 0xed410d810d06ee 0x6459c41d98762) (w 0x1f3c3cf816b0036 0x180c40481390286 0x4340ec8a812402 0x292c30140198436)))))) (q (q (q (q (q (w 0x134c66e801b908a 0xed43b386c30032 0x295c39680b7075e 0x1644086821b1b9e) (w 0x72c047859b0b26 0x71c1a688ec8033 0x23fc13e8c20816f 0x72c00c80b7141e)) (q (w 0x2ada00cc0cb00d2 0x1a63be8f110d76 0x2de41687af0541 0x71e02e822101ed) (w 0x2ccc5de82ff1841 0x291c507896b07fa 0x1dac7888175098e 0x6403489b917ea))) (q (q (w 0x71c46b40198b22 0x293a034d04702d6 0x19245de82b30da2 0x291c4b586ad1666) (w 0x2fd43b58f11098e 0x71e2c880190c86 0x71e0e38175141d 0xf8417982ab1f91)) (q (w 0x209458e86a5165e 0x21148b98a4b1116 0x7662cd85931b26 0x1acc1f790270cfd) (w 0x3c48df8c611282 0x20b41ea83d906da 0x17bc46b88750462 0x283c26e89f715c2)))) (q (q (q (w 0x3d7c6c140f194be 0x3c42ef83bd1282 0x18444b540f18e5a 0x25040efcbb51ebe) (w 0x76407888ff0346 0x295c2cd85930b22 0x1374329864d13ee 0x18148dd872d0c4a)) (q (w 0x297c50784931976 0x3c600c8643038e 0x18148dd872d03bd 0x3c40d18f8c83b3) (w 0x7644a089f714ae 0x283c65d8a5f0926 0x164400c8643038e 0x7644a089b9076e))) (q (q (w 0x124c65d86430b22 0x71c52f8019141e 0x46ec07382b481e3 0x18143128611053a) (w 0x23fc15f886881cf 0x10ec16d82e711ae 0x18ec0fc821d0436 0xb1c13880f10c7a)) (q (w 0x32ec249860501ce 0x190c2f18591141e 0x39e0e38a5f0032 0x3782078ca871ce1) (w 0x4d466d85530026 0xa9c135827301e2 0x25045da85d312d6 0x134c1bb87f500d6))))) (q (q (q (q (w 0x70c7c485790962 0x9f421a88ff021a 0xf3c2c8871f149e 0x295c00c86430bc6) (w 0x11240e38a5f13ee 0x364a035c9b901ce 0x6e2cd85930036 0xbd41b682491685)) (q (w 0x103446b91bf0c5a 0x297c5238fd90d66 0x2d1c202879e8347 0x180c40481390286) (w 0x7660868a812402 0x1ebc8cc8db119b5 0x1baa0efc10d17fe 0x77c42d889921e6))) (q (q (w 0x7641bb83d10fea 0x12c4269896b0346 0x1d9c08686c30036 0x25040408bb511fe) (w 0x190c2c883b70762 0x1cb452f89f714ae 0x6403589b9075e 0x1baa00dc0e7038e)) (q (w 0x70c30684d30d92 0x224c47f8a47187a 0x20a413e80d7165e 0x1c7c1ec8a4f104a) (w 0x27dc52b8019076a 0x297c00d82ef01ce 0x5ca00dc9b9038e 0x21c2b28bb507d2)))) (q (q (q (w 0x235c47f89410506 0x87410d820b1a3e 0x190c0e380e70036 0x23da00cc60f0032) (w 0x137c696401b8e3e 0x1ae50788d7228e 0x43b2040c5912499 0x21e1db86f115ea)) (q (w 0xe4c3598df31aa5 0x3efc15a928b19b2 0x21c4a091570ba6 0x295c2f183cf1842) (w 0x1cb452f821b0a22 0x288477988ff0126 0x16ac4dc884b0962 0x67c39c859110be))) (q (q (w 0x6404089f714ae 0x10b49078836810f 0x3ca073cbaf047e 0x14cc079c6052376) (w 0x293c0738a4702e7 0x4fc6c280610e3e 0x283c28889f70a86 0x325c19a40e78126)) (q (w 0x455c15a843f11ae 0x3bcc47f80e71282 0x39e0498a0f14be 0x190c65d80f30925) (w 0x283c52f851101ce 0x124424b89b90126 0x86c04384730912 0x283c26e8ef311fe))))))) (q (q (q (q (q (q (w 0x297c00c8a210126 0x1c7c4dc40878102 0xbbc27a832e81cf 0xf642dc836f14d6) (w 0x21d4416872d07aa 0x336481f40f38bde 0x68e28881ab1f7e 0x68c4a083b71371)) (q (w 0x1ac8d7862f01e6 0x137477988ff0436 0x297c5108093141e 0x18148dd815680d7) (w 0x1ac3218cbb0926 0x21c23a85810b06 0x28842c88093141e 0x183c0408a5f0032))) (q (q (w 0x4e40a1879e8033 0xde43d0860306ba 0x291c4dc8105042a 0x283c52f89f714ae) (w 0x5cc8d7406b9242 0x24c2a18f7d00d6 0x1532035c511249a 0x2062888e6107de)) (q (w 0x14ec04087290a99 0x2884288806b1cc2 0x19141888a0e80d7 0x11ea043ca4f0926) (w 0x3ce2888117184e 0x1644490859f00d5 0x253200cc60f0032 0x150c28888ff0242)))) (q (q (q (w 0x45e510892100d7 0x4952090c33f1afd 0x2f0409081370942 0x20ac42a8af32496) (w 0x86c1bd8ff3104e 0x21445b3896a8243 0x155c6098d030c56 0xf3c1a941578a22)) (q (w 0x16742c8811702c2 0x45e00c8a630b4a 0xc320b9d1e31371 0xeb42ce844b0e3e) (w 0x4a4a0e1c019022e 0x206430141c78022 0x48040a1810d2402 0x70c008850483b3))) (q (q (w 0x36aa00cc1170032 0x20343164117867a 0x70e18586ab04ae 0x3be3c48e7901dd) (w 0x3346c4812509b1 0x4963b983330bf2 0x5120efc3a30c01 0x1cc414e90270172)) (q (w 0x3ca20a2c2211846 0x64325423f8022 0x13bc27d80088483 0x2427c8030848f) (w 0x2ce2af80b301de 0x2cc2af80110249 0x3be2c882410167 0x153c3c181b90b7d))))) (q (q (q (q (w 0x336429d4125928a 0x155476580a90373 0x28f42c88a210a22 0x235a120c0ef0032) (w 0x9de47f80d11cfe 0x11f43bb83310011 0x40641424283844a 0x17fc802876d212a)) (q (w 0x12ba142c2250db6 0x24694841b23e6 0x1adc636862c8513 0x22dc144814504ae) (w 0x3b5440487af168e 0x41948dd80090142 0x31e446b85330c0a 0xdec08683cf235e))) (q (q (w 0x5bc507845f148e 0xa145318a5f044a 0x164447f86db0506 0x640778a3d0482) (w 0x649368a3c828b 0xdec0b9416f81de 0x2504255816f14c6 0x23fc120810d028a)) (q (w 0x2bdc8ec414581de 0x6c47b38a6323a6 0x3bec0f783af01f2 0x479c2fa84451f4a) (w 0x3eb452f82f506a2 0x419400488d709f2 0x17ec58b89a3019a 0x15841e791ff02a2)))) (q (q (q (w 0xafc32f40cd8466 0x28f40dd814482df 0x5ce07785910032 0x18641d380c30245) (w 0x6541228c610136 0x145c78784a31e3e 0x17ec7f2910d20ca 0x1cc2b0823324fe)) (q (w 0x46ec2844123a542 0x291c02085330c0a 0x2f1c38f8b77149e 0x3e45448fa508f6) (w 0xbd41ec91e3104a 0xdec09188d70412 0xedc950927f14c6 0x5cc52f85fb1372))) (q (q (w 0x158411980cd1282 0x28f41e78591028a 0x220a2c01901de 0x1e0c237819913fa) (w 0x656439853a82e7 0x57c8028c911441 0x654450419986f2 0x16a451085110aaa)) (q (w 0x12b40cc8a63032b 0x6451e859111fe 0x6c607781451242 0x13e400491070945) (w 0xc6018895909fe 0x348c0ddcbd9148d 0x26e43d481ff076e 0x228474583ef1282)))))) (q (q (q (q (q (w 0x49ac53185a91442 0x6c42b0803114be 0x28f40a2892106f2 0x662c8801901de) (w 0x270c4e3859d13a9 0x51617e903881df 0x3be2c8924701dd 0x5941ba83cb0f99)) (q (w 0x83407741b18f4e 0x1022077c0190c1e 0x1344df4025804a 0x1cb4926804d9cae) (w 0x644e9859115ca 0x24820f7c73901de 0x16444e9859f0736 0x6451e81ef1442))) (q (q (w 0x195423d41ef81de 0x5a20ffc5111f7e 0x8aa104d18f19b6 0x88c88c809b00f6) (w 0x32cc0d981be8457 0x46e111811b0316 0x283c46b91471731 0x6ce2ab8e7a8317)) (q (w 0x12e465d883f0155 0x8ac4238a0f097a 0x295c2a181c91c26 0x2ae02b8a5f13ee) (w 0x45e411a90c92231 0x109c2a28061228e 0x23fc4fb82011afa 0x6fe02b8cbb0892)))) (q (q (q (w 0x1b0c1fb8eeb0ecd 0x451c10c8c45145a 0xf1c11580ab11ae 0x32ec52f84dd0252) (w 0x2ae02b81b3141e 0x11dc5e09255037d 0x4c4fb8a570bbe 0x297c0d98a0f09ba)) (q (w 0x4a647f8941040e 0x12ec17b80c50315 0x1a843ce8b1b0ffa 0x224c7f68db3059e) (w 0x17bc435886f1512 0x25041038129188a 0x295c00c89d30156 0x16542d088ff13ee))) (q (q (w 0x297c26e8a470d2a 0x15c0d98a0f1976 0x167451085a51242 0x3bc51e81ef14c6) (w 0x3c4c6be40578b22 0xe441118d2908f6 0x42419440ab878e 0x262012c409004a)) (q (w 0x193421680010162 0x21040128cd108a6 0x1f243e68b2f0f82 0x81c46b91471dde) (w 0x92000c13f0892 0x1943e48d85165e 0x94457c402587ba 0x1e9c0b283830f92))))) (q (q (q (q (w 0x10246c2806122f2 0x1ccc8994025804a 0x122c4a480a124b6 0x1b48c1856701b6) (w 0x190c04386052376 0x411a8313004a 0x298c4fb8543027e 0x25041038a5f1242)) (q (w 0x182422487bd147a 0x1fa4418882f1442 0x211423b87f31782 0x25044fb8a570bbe) (w 0x651e8a5f09ba 0x163c057818103a9 0x12c44b585670e66 0x45e46a98477082e))) (q (q (w 0x17403080f90626 0x3bbc0b4816511ae 0x17bc43a8bff0fc6 0x24844fb8a570002) (w 0x4fc1038a210a22 0x297c26e84491282 0xb3c15d4001947a 0x2d6c7f68db30dca)) (q (w 0x2ffc544889310ea 0x1a5426e87c90f9a 0x7547f68186804b 0x21ac05787e31512) (w 0x177c378856710ea 0xc23b87d50962 0x18407e831322f2 0x5a40b288d700ba)))) (q (q (q (w 0x1a541ae80251dde 0x11240008a471976 0x297c49089f714ae 0x4fc51e820714c6) (w 0x13340d840019282 0x35ec07c824b08d2 0x2d9c2058a4f010e 0x291c4b580eb06ca)) (q (w 0x155c03c88610c56 0x16440008a0f004e 0x297c2ca85a113ee 0x23fc4dc813f040e) (w 0x248402b80ab1282 0x298c2ce8a210b4a 0x644e98a3d03de 0x1f48d7400181de))) (q (q (w 0x644e980010007 0x2544dc400181de 0x16440ca8920804b 0x644e9802514c6) (w 0x126c7a740278002 0x95c03680c10a12 0x29d41e38307072e 0x181429991bb05b2)) (q (w 0x1dec11c84851842 0xe5c06040579372 0x4a6c78a852f009e 0x109c189906509de) (w 0x20f4725845111ae 0x291c65d83fd249e 0x1554510810d00ae 0x12142fe84cd141e))))))))) (q (q (q (q (q (q (q (q (w 0x1dec01382391d86 0x644e988ff0b22 0x46ba013ca5f0002 0x274c000878f0ad6) (w 0x405980270032 0x600c8ab50b22 0x283c34a8955148d 0x288445b8bed0886)) (q (w 0x24144a587af10d6 0x1cb40264019955e 0x1ce41e78a2115ca 0x13667c8d8c804f) (w 0x4141088001004e 0x248451e88ff1372 0x8440008018804f 0x283a00cc385020a))) (q (q (w 0x6452f4057995e 0x248451e802714c6 0x4026401991fe 0x28844dc81050422) (w 0x28f447f8033004f 0x6b401340339242 0x23fc4908a3d0066 0x1a545ac8442804f)) (q (w 0xce02b8029148e 0xe1408282110002 0x4141088032809b 0x1345314033870a) (w 0x248400c80270ba2 0x6652f8a3d11fe 0x34a404d807b21a9 0xc4c11180bb03ea)))) (q (q (q (w 0x159c0c68e38804f 0x267c013802f00f6 0xbe1df83130446 0x13628c81550aa5) (w 0x467c8d1b1281 0x38fc510810d147a 0x15e4dc88ff0032 0x11ea036d1b50551)) (q (w 0x21e1158d290236 0xefc694807b0dbd 0x10ec05d80270aa6 0x235c18080870a52) (w 0x14a2043c5110446 0xf1c055822b004e 0x81c10c894111ae 0x2668f886c4812b))) (q (q (w 0x292036c06d17d9 0x21d47718a4317fe 0x283c03390b7148e 0xe446c5808703fe) (w 0x21e52f88ff0002 0xeec19d82d3036d 0x101c8c787d30fea 0x1f8c5448ec902d2)) (q (w 0x21ac07e881317fe 0x13745f6834510ea 0x362c50740a1827e 0x404389410142) (w 0x67c52f89f714ae 0x1cfc036408791fe 0xac028406d89ba 0x3c5479781f51b7e))))) (q (q (q (q (w 0xe441e384350ada 0xe440568c310446 0x1b45078d8d021a 0x40438a21021a) (w 0xba015c8ff14be 0x15fc2838047093a 0x1a5464e402f8626 0xbc2b68a710d26)) (q (w 0x37c0de8037006a 0x11ec1c4809b05ae 0x6ac2458027021a 0xf1c1c883130602) (w 0x2544a088d71442 0xac0fc82070432 0x6447f80011842 0x28f452f805714c6))) (q (q (w 0x19466a40199372 0xc00c402787fe 0x171c2da80088007 0x451c26f8c688033) (w 0x22015ca0f11ae 0x55c430862b0b8e 0x2ffc891402f8aae 0xed40a18139105a)) (q (w 0x2fbc0f6834510ea 0x32c201ac21b09ba 0x311c0ec87c90312 0x298a01bc10506f2) (w 0xdc51080330126 0xde40828035141e 0x86c4fb8a570002 0x43b2019ca5f11fe)))) (q (q (q (w 0x4e4032879f2036 0xd1405b816b130e 0x2ffc41684dd0436 0x385201acbef10ea) (w 0x2ffc46b87d10672 0x297c5078bef10ea 0x68c8d7403793a6 0xbbc01c40478b92)) (q (w 0x1462808d990e3e 0x1444a08047006d 0x204c5ff810901fa 0x86c5f78875105a) (w 0x283c01a810d1442 0x27dc51e89d314be 0x32ba01bc00114ae 0xdc531804786f6))) (q (q (w 0x297c10d8001141e 0x293a01bca3d13a6 0x18ac004871f01d6 0x76a028c55710c2) (w 0xd1443a91b50286 0x86c3e884e3216e 0x145414e4057821a 0x7c461184cd0476)) (q (w 0x4c8da8d290be2 0x50c0f5406d8442 0x211c72d8bf710b6 0x3d342f585f109a6) (w 0x1082043c10d0436 0x2ffc87691990286 0x86c0438875105a 0x1fd466d8bf6810f)))))) (q (q (q (q (q (w 0x7641d883b506ee 0x150c0e4806d010e 0x235c086821b13ee 0x452b8a5f00ae) (w 0x43402b8d1f1b1a 0x248401b80511442 0x86c52b80010066 0xc4e98a5f11fe)) (q (w 0x298a019c9b9147a 0xde4000849916ba 0x23fc490810513a6 0x69c08381a8806f) (w 0x3a5409f88090fb6 0x401b8a210c0e 0x4144e983790436 0x1f6201bc8ff1242))) (q (q (w 0x298a028c14901ca 0x15e3e489050932 0x27dc000854300a1 0x44fc2f38f2680a3) (w 0x42ec497406d8bd6 0x1b443a882d016e 0x19402881370f46 0x15c87c816b007a)) (q (w 0x86c4fb8a570002 0x1464e9810506f2 0xde410d813b1f11 0x1445108c1514c6) (w 0xc4e98921006e 0x283c0198a3d11fe 0x1462e4924c806f 0x1f244a0915700d1)))) (q (q (q (w 0x1a61bd8ca523c6 0x2469481f11ae1 0x88406e806f00f6 0x482036c31722ae) (w 0x1b44a083b70bb2 0x17c490a88d7099a 0x295c0008f330bd6 0x144531821b13ee)) (q (w 0xdec03480f9174a 0x86c000805114c6 0x58a028ca3d13a6 0x25ac3568b3309fa) (w 0x1dac788872d098e 0x43460a802b14c6 0x86c00080511442 0x26e45078a3d13a6))) (q (q (w 0x23fc0018033006e 0x43e409a8d308057 0xde08289d300ae 0x401b88591441) (w 0xde08289d306f2 0xbe01b802f1241 0x288460a817514c5 0xdc49089d3005e)) (q (w 0x28f447f80330056 0x45ae40038006 0x298c1c288ff020a 0xae4908003004a) (w 0xac00185550095 0x235c8a38fc0805f 0x263400283248067 0x13ec02790630186))))) (q (q (q (q (w 0x37c36f90d520ca 0x27c640816700ba 0x4fc67a820311ae 0xf141e383071282) (w 0x2d741b682fb14ea 0x2884086877b1372 0x298c47f8001005e 0x274c0158239004a)) (q (w 0x434640402b8006 0xde0418584805f 0x298c00082611241 0x23fc00189d3004a) (w 0x59c02e82368097 0x2504019813f013e 0xdb441983e3005e 0x16fc510810d16ba))) (q (q (w 0x298c000804b0472 0xc54001878f004a 0x26e447f89d30056 0x945e18a62805f) (w 0x248434980491442 0xd2c72785e90472 0xbc27f878f062a 0x9600189d30056)) (q (w 0x23fc25681990005 0x2d82015c0251242 0xd643fa87e7003a 0x6a45b283d505de) (w 0x1a743ed8825034e 0xac53180a7194a 0x297c52b80010c12 0xde447f8105095a)))) (q (q (q (w 0x153200ec0251242 0x14442aa8fcb0eea 0x333a015c0031442 0x283c000802b0536) (w 0x24841bc88ff020a 0x5c2015ca47004a 0x291c0158a630d2a 0x24840828379003a)) (q (w 0x297c47f80250002 0x749368002803b 0xbe6068a208057 0x429d80f916b9) (w 0x1554288802506f6 0x6e2019c0030b7a 0x14442aa85bd1d96 0x740158a63005e))) (q (q (w 0x23fc01280030002 0x15542dd8172803b 0x1c1c18b88d68057 0x3c2c3e484ed01a2) (w 0xac510835f0d1e 0x9400187830d4e 0x7414c8a0f11fe 0x12e05480028057)) (q (w 0x40158a63005e 0x24841bc801d11fe 0x42bc667402b804a 0x2882027c8ff141e) (w 0xac523804f0096 0x7401280011242 0x4943c1835e8057 0xcc017404b8b86))))))) (q (q (q (q (q (q (w 0xc000804b14c6 0xac00e88ff004a 0xff422782768067 0x40928a21021a) (w 0x12e012800311fe 0xc2aa85bd0061 0x291c0258a63005e 0x400e802b0066)) (q (w 0x7650788ff004a 0x74024804102b5 0x742ae83f30006 0x125404b402b8006) (w 0x69c0d48359003e 0xbbc41287db07aa 0xb0c70b80a705ea 0x295c52f869d1312))) (q (q (w 0x5ea00fca6306f2 0x30a4531402f87ee 0x43401280010056 0xc00e80491442) (w 0x7655a800391fe 0x96218834f0b81 0x2b74251894707dd 0x150c0b08f7d0a22)) (q (w 0xfbc0798e6c8057 0x3df4288802b0caa 0x2882015c54302c2 0x150c7be85f11c36) (w 0xc600181610002 0xce0018c211661 0x14440408eb90b81 0x2992025c0031442)))) (q (q (q (w 0x2504015804f8376 0x28840258e8b14c6 0xc00080311416 0x744908379042a) (w 0x28f452f8a0f09ba 0xae0018b310066 0x1a545328ac5205d 0x10dc7458a631282)) (q (w 0x297c0008029148e 0x7da014c00306f2 0x1d9c0d38ed70302 0x1cb41d787db02a2) (w 0x7c5f388091282 0x28840878e9523c6 0x85400180010052 0x740158b3106f2))) (q (q (w 0x7e0018921147a 0x7c014c27d0005 0x13c4a0401f8056 0x65a015ce8b0caa) (w 0xff43498a470a66 0x2884161909f07ee 0xb7c1228a630056 0xc2b08a5f0002)) (q (w 0x744dc8379141e 0xae490801f0066 0x124001813d0efd 0x1f400fc01f0056) (w 0x7a015d1af13a6 0x2502018c0331a6a 0x298c0018e8b2342 0xc43bf8921147a))))) (q (q (q (q (w 0xae0018b310056 0xac018c2950065 0x43a44b5401f803e 0x3c443b58bb5036a) (w 0x137c10e8ba68057 0x5fc07c8c288093 0x78c015807314c6 0x410f81511846)) (q (w 0x291a015c01f0006 0x11046df85331b5a 0x1984523404b84e6 0x16644c2800c809f) (w 0x308c05f8bbd053a 0x362208f150ba6 0x82c5a283fd009d 0x9cc02d800d1282))) (q (q (w 0x5e47c081770882 0xf3c52f84dd01f2 0x362ad8a21147a 0x1662027c17d0005) (w 0x8ec18480d50986 0x308c14e81f1207e 0x3cbc2e58b2880a3 0xafc02840578cfe)) (q (w 0x15c1d787d111ae 0x174c6118bbd053a 0xcc00f80030002 0x1461e78a5f147a) (w 0x181429991bb05d1 0x1f4417588d70826 0x20b44dc83b71da2 0x82c2f8886b10ea)))) (q (q (q (w 0x288400680511282 0xc00f80330ab6 0x297c26e801d009e 0x15e0008a0f147a) (w 0x235c4dc82f51da1 0x21d44168057057e 0x1444a0820b0be2 0xcc00f8001001a)) (q (w 0x74027800309ba 0x365078a3d14be 0x141c02c849d0425 0xc240f8823b0c42) (w 0x220c5a140519f02 0x87417a87d11dc6 0xafc028405786f6 0x30a4088805711ae))) (q (q (w 0x174c66389b9053e 0x13c00f8a570002 0x12c00e83cf0f22 0x156c510800d14c6) (w 0x283c51e8a5f0006 0x82c5d3404b8066 0x298c1bd804b1282 0x297c26e8001001a)) (q (w 0x3651e801d141e 0x267c08f807f02fd 0x3b444dc404b843e 0x42f88875105a) (w 0x14a4035404f8416 0x58451085111d72 0x146019801f0006 0xafc1188adf02fd)))))) (q (q (q (q (q (w 0xbd443588d715ce 0x82c028804f0be2 0x4006804b1282 0x1374019801f0006) (w 0x28f400e8a0f14be 0x18840428506801b 0x348c1758a6301be 0x20b4118809b1da2)) (q (w 0x17c43e8887511ae 0x26e47c0820b076e 0x54c1f7894100e6 0x740068151029a) (w 0xc0008a5f09ba 0x3651e8a0f003e 0x12e019807d13a5 0xcb2024c37b0091))) (q (q (w 0x11442298659007a 0x1824407883d0676 0x9ac1fb841f0d0a 0x13347dc862d084e) (w 0x291c78a82c10572 0xafc07b91910476 0x7c411383af1c22 0x3e402488d702de)) (q (w 0xcac14e8a631852 0x1b34611824d1a66 0x7c4fb8001043e 0x12c1a386e10c5e) (w 0x344dc8a0f147a 0xc2ad8a210066 0x22444128d22807b 0x82c1db8d3514c6)))) (q (q (q (w 0x156c510803d1282 0x344dc8a3d0096 0x2df201ec0330006 0x25041bd820b076e) (w 0xf469a802b14c6 0x26e451e804b0002 0x298a015c033001a 0x82c1db8d3517c2)) (q (w 0x12c01581511282 0xc000800d1372 0x418a006ca3d0066 0x48c89d402b8876) (w 0x33401591fe807b 0xae019801f0006 0x1c3c31c82810c81 0x12675c86d70876))) (q (q (w 0x2f1c02490630079 0x8cc2b08033048a 0xac1e78003003e 0x34018800d003a) (w 0x22c0198029001b 0xe001800d0066 0x26a2006c21b008d 0x276c10689c3006a)) (q (w 0x7e50f801d9436 0x24b4463848718dd 0x81c10c821b041a 0x1da4396801103f2) (w 0xae625801e8053 0x26da018c0030002 0xc6018803380ea 0xf600185590052))))) (q (q (q (q (w 0x272c023c71f1341 0x44625821b041a 0x40018559003e 0x7c1068360803f) (w 0x7e0018559007a 0xf54361836d1a2d 0x224c66b83af1736 0x2fbc43a886f105a)) (q (w 0x1da4014820d1386 0x13740088a190c9a 0x22244e1403d943e 0x12626e810d041a) (w 0x12410d820d1385 0x43450f803d1446 0xc2ac8001003e 0x4407a88f6803f))) (q (q (w 0x7c027c0030097 0x1461068002803f 0x72c02bc71f140d 0x16600f80030022) (w 0x284460a820d1381 0x7c47689ff00b2 0x192a00fc0030ab2 0x2cf46ed40598abe)) (q (w 0x16202dc3fd0a56 0x1caa00fc003003e 0x14440124059874a 0x43401e40258e5a) (w 0xa402c80250062 0x7c00180010ed2 0x272c0068a50804b 0xa60088047001b)))) (q (q (q (w 0x23c01a85271375 0x152a018cbef10d6 0x14f41fb8b9f084e 0x2e54340803101f2) (w 0x2fbc435886d1512 0x19342888029006b 0xa6008820d001a 0x270c00e821b0091)) (q (w 0xc4023401d9446 0xa400e810d14a6 0x41068059001a 0x940018011003e) (w 0x224c1fd8098801b 0xdd41c18a791512 0x2fb4771886b10de 0x14f200ec69509ba))) (q (q (w 0x171c63385f5226a 0x231c9238d790322 0x740fc821918de 0x272c4ea8e9f1392) (w 0x14442f18011137a 0x19343298a40803b 0x144401a801c8053 0x270a00ec0110052)) (q (w 0x288a014c9d501d2 0x86c015810d0092 0x34028801d0052 0x9400f80030002) (w 0x3602780030066 0x269a00ececf0901 0x34001801100ae 0x28543318e50801b)))))))) (q (q (w 0xb940f2825e804b 0xa448028ddf07be 0x1da402c86470e5a 0x7c0018011041a) (w 0x8fc0014029801a 0x79410084e68057 0x1dcc94b8521074a 0xac45089d71d8e)) (q (w 0xae00185110022 0x2f7c4d081f91fb5 0x4a5c29083a501b2 0x275c76387730b7a) (w 0x44015864f0166 0xa410685111d36 0xae001801f001a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,118205553811509),(1,136353871233077),(4,14631420108),(6,72543482177632942001233973),(7,1736825),(8,2040039),(11,1261025489527685125),(12,121510330744989),(13,126454038192152),(14,7969961827572535935108),(15,72543556032189621676736565),(16,1761401),(17,8458074323586180646774985300869164),(18,6896573926457844499195319305183285),(19,3579051196402100281349),(20,76473413496164557133905973),(21,72543482236206127583789109),(23,487786158579730872423454089269),(27,9298240002967754408069),(28,46525048839010822730981764006708133892),(31,2150158270771006118231380328521732),(32,127008694264009),(33,9961593105865477586959),(34,10330505465492771381255),(37,16711352344),(38,118210788843667),(41,1130498624762978356),(42,69521167673662057521406087),(44,140754200338648),(45,309519165776233375328738287636),(47,10330320810210796642311),(49,10330559504839539302405),(56,1581108),(59,13490004103),(60,968391031363526813),(65,13490004101),(68,13490069641),(70,8855477610603995635764),(71,67),(72,6653175107998081659955541432721481),(73,139102651064521),(83,235299515310100),(90,1139532215585316918),(100,11419241678047238034227142746820902136955636260884),(101,16107110512),(103,1753143),(105,2039860),(107,1139537714687434953),(115,16643981415),(118,126458064961591),(120,240180014953576495066407682068),(128,39881383628532441987002146744643420212),(137,207993875794555023565875363844),(138,788217906391629969),(139,136905372655829),(140,86321663205428),(142,117107988783156),(147,86321663090740),(149,117108525670452),(150,117107988668468),(151,2535581006945266016906080780754964),(152,35727302755264309595912663932559482932),(153,1044962122311000199),(160,6896603643066257636832965005320244),(162,6457081089159628685448),(165,7140101458947501073167453675315225),(167,1139532215585316948),(174,1153058959668330695),(175,139103322169557),(182,4219177004745284363123610434470021),(189,309519165776233375327597371445),(193,626470506366942364320038092964),(194,9187037056639573753920),(199,8080390062947131596852),(201,139104396025908),(205,116010960257179),(206,77380107928421827247038610),(210,794789545334485120562950823961),(213,127005338362001),(215,1044931881714614408),(224,1032479775496354295908254785561),(225,72846340952472485331697837),(227,138555176222775),(230,279803768465896889575868178452),(232,67705454271614328515248181),(235,130869688240410236721250326),(239,1139536611417235601),(240,10367633169960086642720),(243,557121078272726585324201902213),(244,7047372394819597934644),(248,5903674262249538723981),(249,13171430178925127639065),(253,67297846542059583574449078414430363654),(254,980563370873363775201135149088),(258,1135039063399112893),(260,8052809881137044397161287738605572),(262,2040001),(267,10330469445491778330632),(276,5903674262249337397300),(278,2535581006945450569919611258986521),(279,31133566511757490439618580),(285,7674624744820420255880),(286,136904298790984),(289,8523427204579470901394),(291,123709689569425),(294,132506654728351),(295,1315079681447600132),(297,11611185204),(298,11611185285),(299,15369347237),(300,11074052148),(301,15369281588),(302,15369281669),(305,954848893110493205),(306,981897982155620454),(307,125732454690528032190963780),(308,1116972981668618360),(310,32040297616812779986280454),(311,11745419399),(312,15503581351),(313,15503515783),(314,8458666062854410707669097753575468),(316,532378599793567362925697572997),(317,1368229),(319,10810269444492654731308),(323,132506655170733),(325,14020088499305101885472),(327,32038858770779428822024222),(330,16175128801),(332,16175145189),(334,12483674284),(342,13577312602188096708653),(343,1207024624592855044),(344,1253428),(345,9335137999664952705213),(346,131956026753228),(350,13134568225872584286281),(358,86440004095051986280595478),(360,279805884528803071295477833760),(362,1085494519158874164),(367,16980435169),(369,119860929085644),(376,11806479192864682352657),(382,11879702673),(384,1040449722094067847),(385,16644735060),(386,596749968981847515467665702964),(388,11879686289),(389,16174686381),(391,1753174),(395,16174686353),(397,12013690932),(398,9298199461219823001693),(399,102266595065909),(400,39216931961709172784092778260320165908),(405,16174760113),(411,846774597487591476),(414,16712081641),(417,1878069770600488980),(418,29319845686869884097708052),(419,16175145191),(420,72543482222695878927466628),(422,2039961),(437,41210936202299393645939746277921276036),(454,842263300809064500),(455,139100906020916),(463,139100905906228),(464,139100905775156),(466,16712016101),(468,527425932572828993108897931316),(469,1017933926738911284),(484,479138343962291096286975437379767795712031),(491,139104932995288),(501,262473514794756239832910438404),(502,252565763055637102942576877574),(508,1531277205324800073),(512,8892402627247341117606),(513,71333117390389973095686205),(519,9187455935386055524416),(528,8215069165220513699564082417418244),(537,14227923028),(540,1071984270166794375),(542,16712016073),(547,1080995317645164718),(549,116556286443604),(554,1884281),(557,1013428127953821748),(558,968389382096068758),(559,309519165702374330993159348249),(560,2271810634803806764752606127603721),(562,6936777502618954014772),(571,15053020595190753755202),(573,9798992004),(575,712789),(581,131951194415241),(582,8892371093252916764838),(597,9150296712871999447073),(598,9150287705672744706081),(612,8486213898726302490647),(619,12986944723789791436832),(626,277323052425788736680382013444),(640,11806208971389683359769),(641,9298285040065083605182),(645,1139536614906912820),(649,16108011632),(658,1139541012484047021),(662,37782068079683264107937804),(665,15638257893),(666,15638241481),(667,1040449725517127830),(668,129757876101284),(676,103915527053364),(694,15638257865),(695,1044961022799544372),(697,1085493419445878836),(701,8892375604547246407816),(702,139100905914420),(707,968361341596360756),(708,936843840987472005),(709,614065413200886801227185823809),(716,1139542661952815261),(728,8117535783463230349364),(731,69521315270132645334532230),(745,8855477610052696006815),(750,41210855092472251018873273622220497016),(754,1445708812404367385),(763,8117535783463565893684),(779,77380587593332631518183569),(784,7637744768020833730696),(786,1139538264443338925),(803,15436873824),(810,127008962683013),(813,1085494519158644788),(820,132506654941319),(821,783720903834050612),(823,1121528813736173783),(824,132506655146159),(828,2292174755704676234238833057022001),(838,29319845655362828647956497),(845,16980517089),(846,4612194975767178092576),(847,8560320698774203703348),(849,12987070831176628543513),(863,1135039063399170220),(867,4612122911576070422557),(871,8892375605649576943782),(877,1013430327111311517),(888,12987016787981033013279),(889,7084410015748688412725),(892,9335079439120800653364),(927,37783101282034714451451936),(929,75566387090065758589608086),(975,1823994134176776196),(976,3578961113414436593686),(983,3547445),(984,15973441695),(985,1319590975911280644),(987,9335020892328060756020),(991,3350799),(993,959370085729984564),(994,1531277205727518788),(999,3514649),(1000,4169401060404111065105),(1005,3514653),(1006,3547421),(1007,3383583),(1008,3514655),(1015,30830043577577798159613956),(1018,1783483730447679532),(1020,1819512527466643500),(1033,3547447),(1035,307041168527758110209454997532),(1039,124258908332084),(1046,3547457),(1050,1878069770868924493),(1056,3481929),(1059,262472003637517751443241058334),(1063,4612194978516762591264),(1066,3449113),(1070,1134992872366907445),(1072,118211795869897),(1076,4868332964281059952614886513688712),(1080,1032479775533247784055673954340),(1084,70126147164360480325681288),(1085,3481957),(1097,3481969),(1154,1878069767647240212),(1158,2150175606465101724096830399414301),(1175,11806353092076257116189),(1188,138554573168781),(1219,10330505474288394600455),(1222,140753596367067),(1225,1387177410411536413),(1231,1040450275608092804),(1233,120411020517526),(1242,1012719580079089380500709834777),(1269,1441187618040832017),(1276,1116972980930379896),(1330,11806208974138932191261),(1334,2892057),(1340,3416421),(1341,34156213174255431426113604),(1344,1387155418501259289),(1346,3383607),(1348,3416445),(1355,136905372655817),(1369,126456656355462),(1385,139104932921560),(1395,3416405),(1401,3514721),(1402,2892097),(1412,563003284097843229),(1421,262470492037476332793191841836),(1423,968384434159108228),(1434,1878069771674361948),(1435,2793781),(1442,29319845709414273399390228),(1443,3514709),(1446,1139531666702352538),(1454,563000534983155732),(1458,11806479192864883712025),(1464,4612194980716792684617),(1465,37783101282028116576018457),(1469,120411020517574),(1472,1878069771674361916),(1482,3449161),(1497,1139534965237276850),(1498,1139531116677685405),(1500,9335097462319832735908),(1502,139100905914525),(1510,29319919527907518889558048),(1512,8412616123095850721344),(1514,16710631478),(1517,11806425167262682431505),(1526,12987016787981905764384),(1527,106389641527147772022104089),(1528,37782916796577929578946591),(1535,3547417),(1539,279805883643336819066108297233),(1541,574473397570256365454703108116),(1542,4612100396326712680473),(1545,118211795820679),(1546,4612122914324849532953),(1548,1873515038850056200),(1551,208923115102300),(1552,136354877866039),(1556,563000535318700052),(1558,1026930671908069430),(1571,229254349103124),(1572,1153060609002299549),(1574,34156139369260889183625233),(1577,279804977834523939713378205728),(1588,29319845686869884097691656),(1589,9335097462319832473764),(1591,864776896871931929),(1592,1085494519158989007),(1600,154487558414356),(1601,15973703870),(1604,19647332181193240051105812),(1612,309519165702320285048851537928),(1629,9150666049822886010953),(1643,17181941950),(1645,14647012062339038109700),(1655,12986944727088862855199),(1656,10330559504839942021139),(1658,27808430045344575414018068),(1659,7932955723595909308551),(1669,14942159953224739758086),(1679,1117003217701371920),(1684,9150553421901131186296),(1689,16980517102),(1691,16980517054),(1692,1396146124343336982),(1695,1878056576125411405),(1696,37782510914143669815861273),(1697,9335047910077265846336),(1700,168797668150216573936684183442075429158916),(1703,8781695141208057897161),(1704,1085494518957662409),(1706,108312969494662),(1708,11806479192865621934111),(1709,99135754568056224505602065),(1715,1085495069048881318),(1718,623989487689483388551901184148),(1722,981902929958609095),(1724,136903627808966),(1730,257515709381282286892631638024),(1733,127008023158985),(1737,123314344747336099095494722),(1740,11437274089914821238809),(1741,7969961829221736317074),(1744,140753663000735),(1747,19647073881740212246355976),(1749,1121528813937418453),(1753,111225787599528250737033264),(1755,29319587319862861882433561),(1756,12987070831177568362525),(1759,8560329699925943435414),(1762,1878069770600489028),(1767,16980582620),(1770,15436906723),(1776,118211661054084),(1781,136905372795096),(1785,1067478469435760772),(1789,12544240884268098854917),(1792,1076488417469587590),(1795,12986944728737324933137),(1802,10330505479785952755729),(1832,12544240884268099248148),(1833,1121514519011033236),(1834,114859759342597481028755488),(1835,16980418753),(1838,1126026915805282482),(1844,27808430103891370167156756),(1845,3579051193653321211926),(1848,10330613566177009647636),(1866,1387155418836803613),(1869,138555176222816),(1870,9335178530960543547549),(1885,15975173132047370936345),(1891,136904768757976),(1893,118761685926023),(1894,1080994217999245484),(1896,11806353092075787255839),(1898,11363757346092111798297),(1904,1121528813937500375),(1911,10330613570575056158737),(1918,11806208974138932191257),(1919,1085494519158989001),(1928,16980517071),(1930,120410953269398),(1934,1135039063399170237),(1936,1531292598890307652),(1938,1031442526463664276),(1945,12986944727637813633041),(1949,1585388571379499040),(1957,131957302001805),(1958,12987016787981436035104),(1966,1753209),(1969,2031830),(1978,1022438075987951764),(1980,3925101313739088702876491449669232917922283552),(1997,16644243480),(1998,633901773380077451713015414940),(2015,1040449725516734599),(2017,1531332181376016404),(2022,1315079681447600149),(2024,11806353092076257017881),(2035,1711436585126060123),(2040,11806479219254303899693),(2054,1711436585125814331),(2061,14905446628856175190060),(2067,12819202207),(2071,14020088505352482988085),(2087,9335178522163913654445),(2090,9150287705672744869909),(2093,309519165702374330993159118865),(2099,27808430090378922017603604),(2109,1884247),(2110,37782510914131023553019924),(2116,34154847921516098097430545),(2118,137452846563503),(2119,5111761501465225093730987721425028),(2138,2535563671855448907461402672087084),(2139,12987016787981905371153),(2159,76473745654667421163258044),(2160,1085497268072390820),(2172,10330469431197724491796),(2195,96717644530288697423372305),(2198,1031444175731146949),(2201,9224362942036186472595),(2207,12986944719391476154397),(2211,9150485859658302169097),(2213,864776894456184885),(2214,105565935476894),(2219,120410818732189),(2227,1000352269977598010409483690016),(2229,1000352269977598010409147957277),(2230,435580207154399965940830382033066233430045),(2246,33853833920188962826453008),(2247,14647043593583743614985),(2251,136904768757975),(2256,4612122903329061986333),(2263,16644882552),(2266,13023815693936053395461),(2269,1044962122311327951),(2271,139104060407996),(2275,118761685827763),(2281,1387177409069359124),(2296,1711436585126076507),(2313,106390084249001693230407705),(2314,12987070831176427577376),(2337,1121514519010648196),(2338,17181941980),(2341,12986944720490987782175),(2343,1878056575655550996),(2346,14647012049144898576388),(2358,16980385949),(2362,72543150154257864512987270),(2377,138553901154359),(2381,17181663422),(2388,122416283436329225825755142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2862018c10d00b5 0x2852019c9cb181a 0x3b1c4e38035981a 0x272201ec3a5041a) (w 0x26a2018c9c30062 0xc438f89af08be 0x4401e820d0066 0x239c1fe817a8063)) (q (w 0x1dcc02c820d11ea 0xc447b88f311de 0x2cdc76a40318022 0xff44e8852b0067) (w 0xf40868a45041a 0xac01888fd143e 0xc00080291d36 0x280a00fc00d003e))) (q (q (w 0x34001801f047a 0x83c6238c18801b 0xd34001401f821a 0x8344e5400d801a) (w 0xae38f80298022 0xa018c0791af1 0x2b4c0e3402b8056 0x490a01ec563087a)) (q (w 0x40bc349862d04ba 0xf48e987af116e 0x10f4792841101f2 0x2464017891a808f) (w 0x2d7407c81051ca6 0x21740088047007a 0x158c21e8ad30062 0x394c01788f4807b)))) (q (q (q (w 0x240461480f91e4a 0x2b4c008803d11ee 0x3b2017c563087a 0x4401ed293182a) (w 0xbc2b1843d15a6 0x11c01a8a3e808f 0x158c21e8ad3232e 0xac008801b005e)) (q (w 0x6e001800d0002 0x158c21e8ad31375 0x73c26d85ec8057 0xbbc1ac828f0192) (w 0x21ac3ed83db034e 0x2c2448280a7104a 0xc40478909020a 0x86c34e837b1366))) (q (q (w 0x10cc50c402f8056 0xac0088c15005e 0x239421e9197135a 0x34000801b17aa) (w 0xc00885130006 0x350a006c003069a 0x185c3838f9d09e2 0x231c3498759062e)) (q (w 0x2a046ad82bd06da 0x215c3d7884110f6 0x4345e88e5110b6 0x27242ac86491386) (w 0xf5c3be818511ce 0x1b842a18739041a 0x242a00dc5e3067a 0x3f0a015c6930806))))) (q (q (q (q (w 0x95c404862d168e 0x24b41b68da11502 0x6c67a90df0d4e 0x4346a189a118de) (w 0x27544e18f111b9e 0x1dc4014820d11ce 0xc8200dc33d1b56 0x70c355825706da)) (q (w 0xac4634029821a 0x356c4c98a81057a 0x92441e87af10f6 0x8bc0e0885b10ae) (w 0x27245e886491ca2 0x24b46d0830b0052 0x270c08689c11a82 0x83447389cb1342))) (q (q (w 0xcf46d580110036 0x103c6f5401b8ee2 0x150c19e801b041a 0x6e00680030002) (w 0xae4d481d11375 0xa43d08da10991 0xa64d88a191236 0x15ec38780551565)) (q (w 0x3c446d08cd70c4a 0x34dc8a686f2805f 0x1f240b5805d005e 0x98c0148433188e) (w 0x1a9c15986d5177a 0x1dc41e7801121be 0xa619e81170436 0xbe50c8c1514a1)))) (q (q (q (w 0x44014803d0055 0x246a014c1170bc6 0x1ebc49e8e951892 0x3944734885b027e) (w 0x26c450c810d07fa 0xc610d8a071482 0xc7c00581550b6d 0x1c1c24e85cf1766)) (q (w 0x3124149830b0d5e 0x1e8201acf111b42 0x24d40a78913027e 0xabc0d4403d9352) (w 0xaf492a87dd0f72 0x7cc735885b00ce 0x452c728801f004e 0x24ac05a8909185a))) (q (q (w 0x43438f89af134e 0x23c0188035007a 0x1dc41e78f111b9e 0x375419e821b0bc6) (w 0x1c7c015401f8022 0xa400f802f0bc6 0x3400d81170022 0x191a00fc0010006)) (q (w 0x191a014c0110cde 0x92015c0110d36 0x285451a8a030066 0xcf40158e9b1dc2) (w 0x400f8029022e 0x12c001800d0036 0xc0068a970006 0x3d8c000c003069a)))))) (q (q (q (q (q (w 0x3bbc5368e068007 0x6e10c805e801b 0x188401d84190a0d 0xc242c4809d04aa) (w 0x483d830e803f 0x22000c0030022 0x1dc23d400389d6 0x4c23d40258106)) (q (w 0xae0108f5c8053 0x847b140018002 0xc67df847a805f 0x2892019c0211355) (w 0x8451740358042 0xe27b80028043 0xac201dc43b05c5 0xe8474e403d8002))) (q (q (w 0x41d540478002 0x15cc896829d0093 0x181432d8c710ce2 0x4038404b8002) (w 0x1f0c3a48e5c809f 0xc2028c0010636 0x34a018c511083a 0xac53180558002)) (q (w 0xac02a91ae80af 0xa7409989f880b3 0x195440f8c6b00a2 0x16430285330a72) (w 0x96c02b85110056 0x1547b1800100aa 0x14e410286288057 0x96c01587390a66)))) (q (q (q (w 0x12c61040518002 0x1c6c025ca5f0e36 0x16638d8c2080af 0x1afc018914d2535) (w 0x15bc25287c3225a 0x14cc29c91bb00a2 0x96c01587390c0a 0xf3c3c880590002)) (q (w 0x15c01586e10e72 0xc602789d28057 0x28c2015c71b0056 0x3082025c71b0096) (w 0x1c6c518802b011a 0x1c84000804b0dc2 0x21d479d85b08057 0x5a46c28bff07ee))) (q (q (w 0x12e000813f040e 0xce38c802b0065 0x154019802b1371 0xce78e86268057) (w 0x14600082b11f35 0x60a02bc02b001d 0x167453186a70742 0x96c0158a210b22)) (q (w 0x50202cc0010532 0x45738a89183e 0x283c16a8c2080b7 0xc1202fc00114be) (w 0x2c6a033c0010442 0x7846ac8a851a72 0x69467783d90f8e 0x12d409f83b70296))))) (q (q (q (q (w 0x86c90a85eb2426 0x884114826880d3 0x235c034894100ce 0x484c266805f1e66) (w 0x16452b802b1442 0x16a02fc00114be 0x1824011805b86da 0x288452f829904b6)) (q (w 0x9d2011c0010056 0x8c4da888500b6 0x20b45ff8a891caa 0x86c02f887510d6) (w 0x16414c825b0c12 0x40158a2114be 0x1660c98a628047 0x297c02789d30046))) (q (q (w 0x26e4028808f0002 0x3bfc610402380ae 0xac510847f1462 0x166000805880b7) (w 0xed4152813908c1 0x24bc5b2816502d6 0xd0c29688250f92 0x16c50780590702)) (q (w 0x84452f802b1442 0x24840b090550062 0x23c02889b90046 0x8e01580571442) (w 0x1c44387846506d5 0x16600085870056 0xbd41358d1f035d 0xedc64480f105d6)))) (q (q (q (w 0x2202dc21b027e 0x2ed4813866b211a 0x308202fc0010e5a 0x11fc5318a3101ae) (w 0x19e0158a210b3a 0x1645dc862500bd 0x11fc5318a310742 0x412d802b1442)) (q (w 0x1c3c0ae855280b3 0x39c409a8c0b0e12 0x1b842c38c810486 0x1ae000853504b6) (w 0x1ac518814720f9 0x250402c87390f22 0x28840b085e300b6 0x14d412d86e10056))) (q (q (w 0x19c02789d30436 0x9bc0d7406b8002 0x235c23d829d05fa 0x1f4434f8625004a) (w 0xcdc1db87110636 0x298c02c83a11282 0xe3429a86e10bc6 0x712036c00104b6)) (q (w 0x25244c6819d0b9a 0x18a43138243081a 0xac19b87110636 0x412d838d0a6a) (w 0x17641f58dc480df 0x2f3442788250bbe 0x28c4037836d07aa 0x18244a08721076e))))))) (q (q (q (q (q (q (w 0x11243708a570bc6 0x1be0158a210e72 0x1c3c43c8033066d 0xdac0128b1f0e26) (w 0x14d412d802b0b0e 0x1bc7b18001006e 0x42c03687390f22 0x178c033806b01f2)) (q (w 0x1b840158a2102c2 0x8c02789d30436 0x9602b80511372 0x1c44389845d0c51) (w 0xce000853504b6 0x434f8de10e29 0xb6c23181ae806f 0x409c641844705c2))) (q (q (w 0x1ad4359842f1aea 0x1c3c2ee854d0aa6 0x14d412d8033006e 0x28c453180d70e5a) (w 0x40158a2108fe 0x11c42a3846a8067 0xd140418415099a 0xde29a81351a52)) (q (w 0x66c81380bd03ed 0xd241cf857d071e 0xcc00580050262 0x11fc5318a31006e) (w 0x167c0b0905504b6 0x40158a211242 0x167c02d8941025e 0x86c012892120aa)))) (q (q (q (w 0x96c29a804f13a6 0x28840288161011e 0x15c4dc8a570056 0x2e00080230dc2) (w 0x1bc402187bf1b25 0x2ffc3ef887503a6 0x86c0b280f10f8e 0x366a012c3b7027e)) (q (w 0x3e419b87130636 0x178c0b0857f004a 0xbbc1db813f2112 0x295c04781a51da2) (w 0x283c4dc894113a6 0x28c402880230016 0x15c0158a2108fe 0x1c7c01c40338002))) (q (q (w 0x3fc4098bff1b32 0x2fbc1a28875236a 0xbbc40b83570066 0x69477e8ed105e6) (w 0x28840478941027e 0x13744dc8a570056 0x96c011800b141e 0x67c02889d30436)) (q (w 0x402b8a630742 0x1ad4359805e8067 0x11fc5188591237e 0x298c1d0802b1442) (w 0x26c00e40378002 0xa7405c814510d2 0xe1c1ec835505d6 0x20548b382ad2036))))) (q (q (q (q (w 0x336c3cf81df0442 0x235c02e844d0272 0x31a40b289870a56 0x15fc3708a570d1a) (w 0x298c26e85e302c2 0x11fc5188587033e 0xac10d8a21236a 0x2b9c43a8bff105a)) (q (w 0x2fbc437889310d6 0x1d9a00ec001141e 0xdac7658e0103d2 0x1c4c02c854d238e) (w 0x7407c83370e1a 0xe840198587006e 0x15fc37089b9011e 0x1440b080230016))) (q (q (w 0x11fc5188a630bc6 0x274c12d802b1442 0x45aa00ec00100ae 0x4e443a879f105a) (w 0x31a41a28bef00c2 0x248482a859f004e 0x23c4e9821b003a 0xac510805102c2)) (q (w 0x283c26e89b914ae 0x395c01180570016 0xc200ec05714c6 0x288452b8a0f045a) (w 0x8c005801d0056 0x34c02880571372 0x69477e400b8002 0x8e0008336803b)))) (q (q (q (w 0x472013c0010255 0x409640338002 0xe6000824e806f 0x1522021c0010741) (w 0x42be404f8002 0x16e000858680b3 0x44a02fc001102d 0x42fb40678002)) (q (w 0x1b6000866a80d7 0x1be2037c0010a15 0x422d40718002 0x1d600083a880e7) (w 0x46203bc0010f6d 0x409340798002 0x1f6000825a80f7 0x94a03fc00104b1))) (q (q (w 0x47e640818002 0x21600081e88107 0x402029c00100a5 0x404640878002) (w 0x6000818e8117 0x28dc008800f1479 0x4638f800b0056 0xa74354804904c9)) (q (w 0xa1c638867121c2 0x3c03e8a4f0c0a 0x44337802b0e3e 0x12603d847a8023) (w 0x5844a084ab1b4d 0x4600880ce80f7 0x442a180210195 0x1544dc4011819e)))))) (q (q (q (q (q (w 0xac0088021801e 0x23674d8a628023 0x308201ac0351479 0xd402b8a0f0082) (w 0x3c51840958016 0x3e390802b012a 0xf602b803d11fd 0x7c411d814500d9)) (q (w 0x256112848b048e 0x34a403681e70229 0x122c12380950476 0x25636d822500b6) (w 0x45340ac8743035d 0x1b6c28b8733056e 0x1afc0038005005a 0x46ec252908f056a))) (q (q (w 0x181429986270c52 0x4437083cf1842 0x584518844900fa 0x49b4015800f007a) (w 0xc40058057006a 0x4fc833400780ae 0x1bc92289410b22 0x16a4097400f8eda)) (q (w 0x2c047800f011a 0x41544908a570022 0xc40b0802b0606 0xd402b803d000e) (w 0x1e02a87210016 0x1e003802b0041 0x2e019803708f5 0x122007c2710919)))) (q (q (q (w 0x18bc22a401180f2 0x17bc2c988468043 0x137410d8bef09ae 0xfe43e284768057) (w 0x21ac5ff8ae7136a 0x86c1fe802b10ea 0x8601080e68057 0xf52019c01900d5)) (q (w 0x3f9a01bc3730762 0x2b9c4238f210c16 0x449a01ec8351512 0x135401e4049876a) (w 0x2ffc43a85eb2426 0x37ec9548cdb0036 0x1fd43fc859d15ce 0xbc410d80370092))) (q (q (w 0x108466d801a807b 0x1fd401e87c900c6 0xbc401b80490ff2 0x12d4272401b8436) (w 0x17ac15280c7002a 0x21ac5b2816b0d46 0x14b42f2858b0f92 0x58482a84ad0686)) (q (w 0xc0c49085a90702 0x7c36e806c802b 0x33dc3b2847b04f2 0x9c2458221010e) (w 0x8ec036401f80b6 0xe04480030356 0x3de2019c8610065 0x21d44f5803705e2))))) (q (q (q (q (w 0x177c3e78bff1056 0x86c0068e150bb2 0x38c033400d827e 0x1f840328061059a) (w 0xb24408807b01e2 0x14041bf918d1a72 0x4fc10d83d5006e 0x26e44a0800d076e)) (q (w 0xf6047802f14ae 0x3dd422080e11aa9 0x359c0d780670032 0x11402e86cf0c76) (w 0x39c410b801704d6 0x209c54288550676 0x235c18b803d1046 0x250409f83b7001a))) (q (q (w 0x1b844dc8a57011e 0x34cc531821b068e 0x9c0cf851f0d9a 0xa5401a8033141e) (w 0x840178a4f1462 0x46ec004401980a2 0x8c16287110d62 0x13c195807f0146)) (q (w 0x9343d8847b00da 0x648ab805b1f7e 0x293c3668347004e 0xbc51885110042) (w 0x2dec0058d6c8033 0x34cc2ab84351826 0x7f201ec5110d9a 0x20b45ff8a890412)))) (q (q (q (w 0x3ec43a886b05da 0x1a3479986c70206 0x1262d2821b09be 0xdc1ed83b52319) (w 0x211a02bc381125e 0x36e489f85f1099e 0x20ac5448af30516 0xa7c0248057104a)) (q (w 0x250412687b1053a 0xe0401e8a0f2342 0x23c00c89210b4a 0x86c37089b914ae) (w 0x1b346998a6300a2 0x293c5188295006a 0x8a00cc021005e 0x13c011c01104f6))) (q (q (w 0x3c33484010e22 0x4632007c6cd1aa2 0x21d428088131a72 0x694006837306fe) (w 0x3609f801d00d2 0x15442a689a30075 0x140c16280850d62 0x1b419580530146)) (q (w 0x9343d8807f009e 0x15fc0068941133e 0x23c1e7800f141e 0x1b840b089b914ae) (w 0xc74028844b14c6 0x34cc14a80350032 0x28c40108a4f0d9a 0xa9402b400d805e)))))))) (q (q (q (q (q (q (w 0x1794024852d07b6 0x248400a90550702 0x298c00c844b001a 0x1b3401a8d330436) (w 0x295c04786e1052a 0xbc0108a4f1372 0x29ea006c05102c2 0xf3c8a687670d86)) (q (w 0x3e003872d148e 0x3c0ee853724e9 0x37cc25281c5000a 0xfdc3498f4b1d9a) (w 0x172403b80470086 0x84527872d00e2 0xd426e80270a22 0x283c65d8a5f00e6))) (q (q (w 0xbc0068a310066 0x3aec43a4005800e 0x3fc417783c904da 0xedc10d80370a02) (w 0x48549258678801f 0x2bcc80691f11b66 0x20a44158a891126 0x12c030800f104a)) (q (w 0x3e34a84dd0436 0x313464c83f700e9 0x3efc00f88d7228e 0x1e4434a800f1282) (w 0x283c65d800514c6 0x14440398033006a 0x291c52b808f079e 0x28c40108a4f1372)))) (q (q (q (w 0xbc0068a5f00a2 0x1c440114005800e 0x10d46a784390c7e 0x56478a400f8ada) (w 0x6bc899800904e6 0xd5414e80810d72 0xbac1778d1f00be 0xf542808bdb0546)) (q (w 0x86c0cf816114ae 0x15b421a8a5f00a2 0x1b5c2cc87570db2 0x10c007872d001a) (w 0x845278a3114c6 0xbc4dc8941076e 0x1bc47a6803e8033 0x85c678801719de))) (q (q (w 0x2a1442a8af31b32 0x6441188271056 0x295c0478941027e 0x86c010844b1372) (w 0x14017800d14be 0x2ed4292401980a2 0x16643ab801900da 0x10c00786d70db2)) (q (w 0x845278a630e5a 0x3e006802f1462 0x667a6883510d5 0x86c01b86790a01) (w 0x7c59a8824803f 0x1a545f885d90bbe 0x6c626401f8b3a 0x200dc59d0d2a))))) (q (q (q (q (w 0x600183010022 0x235c85b8af50035 0x6400f89410002 0x295c047800f0b3a) (w 0x28c452789b9148e 0x297c10d80210896 0x144002802f001a 0x34fc4354001800e)) (q (w 0x21d2001c59b1e9a 0x3e37885df03ae 0x3c2c98d490049 0x4610d813f076e) (w 0x4462983ed1689 0xbbc02f8357001e 0x3f44151806500c2 0x740d28c071b0a))) (q (q (w 0xff439f813f076e 0xe10d800309ba 0x1b40048599209d 0xac2e98bb50962) (w 0x1cb402180031282 0x283c65d873f14c6 0xf3c2f1821b0002 0x26e45238a57011e)) (q (w 0x297c0288a31149e 0x14225819f001a 0x60038021005e 0xe17790b516e1) (w 0x361492780ff231d 0x1fd400184d104ce 0xdc2808ff105de 0xedc09f83fd0d2a)))) (q (q (q (w 0x20c02287b28007 0x36641bf810b01fe 0x2e04927887110aa 0x208c4128827150a) (w 0x2544a084ab0006 0x283c65d905b11ae 0xd4936804114c6 0x23c002844b0002)) (q (w 0x293c4dc8a4714ae 0x1440b08a310042 0x1c017800d14be 0x108413980288003) (w 0x43e409a81431b7e 0x36dc4a08c81009a 0x41542cf85e522d6 0x1042b6844b006a))) (q (q (w 0x26e452b84350126 0x297c5188021149e 0x42568921001a 0xe0288161005e) (w 0x1648681a1001d 0x40c07d8bff0411 0x145f6834510ea 0xdf41b882ef0fea)) (q (w 0x4fc26e8a650a02 0x3ec3f74005876e 0x43e400b804505a2 0x209c54288551b32) (w 0x1609f80051046 0x235c01c827f17b5 0x29e45a6816d0c36 0x4c01680090a0e)))))) (q (q (q (q (w 0x12c4133829f056e 0xfdc7668df3094a 0x14fc8b686931e96 0x16442d185970eae) (w 0x174c02c872d148e 0x14447df800b079e 0x57c01a80051282 0x298c0018a0f1976)) (q (w 0x44908161095a 0x26e4028800d14be 0x84527808f14ae 0x26003802f1462) (w 0xd140b480611a15 0x3c0a181fa801f 0x245f6887517fe 0x26e452b808f22d6))) (q (q (w 0x58400084ad1242 0x57c01a84dd00a2 0x298c0018a0f1462 0x26017800d14be) (w 0x16442cb8091108d 0x2bcc89f8bef0bde 0x24413882b172a 0x144a08fbf0016)) (q (w 0x14440af803509ba 0x293c4dc8a57011e 0x12b44908a5f0042 0x3465d81610002) (w 0x1445318003141e 0x16003802f1462 0xff40e682df0069 0x283c002844b20aa)))) (q (q (q (w 0x293c5238a630006 0x297c02881610042 0xbc0008921001a 0x362c00a4003800e) (w 0x22d45798bef141e 0x291c34a85a50e8a 0x1600389210702 0x22c5078b730895)) (q (w 0xc00280350082 0x3452f80011242 0x293c5238a3100a2 0x1c840038021005e) (w 0x602a802f1372 0x154000802f0061 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h58 h59 h64 h81 h91 h92 h111 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z781,Z4104,Z781,Z781⟩,Z1728,(R Z2486 u111 111)⟩,⟨⟨Z182,Z3800,Z182,Z182⟩,(R u92 Z1024 92),(R u101 Z1894 101),Z2693⟩,⟨⟨Z469,Z3938,Z469,Z469⟩,Z1216,Z2055,Z2908⟩,⟨⟨Z618,(R Z4032 u20 20),Z618,Z618⟩,Z1516,Z2276,Z3303⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z805,Z4121,Z805,Z805⟩,Z1760,Z2583⟩,⟨⟨Z288,Z3861,Z288,Z288⟩,(R u21 Z1077 21),(R u101 Z1935 101),Z2771⟩,⟨⟨Z498,Z3958,Z498,Z498⟩,Z1288,Z2135,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z681,(R Z4050 u91 91),Z681,Z681⟩,Z1545,Z2343,Z3326⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z824,Z4141,Z824,Z824⟩,Z1811,(R Z2646 u123 123)⟩,⟨⟨(R Z349 u69 69),(R Z3900 u20 20),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1987 101),Z2804⟩,⟨⟨Z519,Z3978,Z519,Z519⟩,(R u92 Z1434 92),(R Z2169 u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z720,Z4067,Z720,Z720⟩,(R u127 Z1583 127),Z2370,Z3395⟩⟩,⟨⟨⟨Z150,Z3747,Z150,Z150⟩,⟨Z927,Z4163,Z927,Z927⟩,Z1851,Z2677⟩,⟨⟨Z406,(R Z3922 u20 20),Z406,Z406⟩,(R u85 Z1168 85),Z2030,Z2859⟩,⟨⟨Z565,Z4013,Z565,Z565⟩,(R u85 Z1484 85),Z2256,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z753,Z4084,Z753,Z753⟩,(R u92 Z1644 92),(R Z2408 u63 63),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z785,Z4108,Z785,Z785⟩,Z1737,Z2541⟩,⟨⟨Z186,Z3823,Z186,Z186⟩,(R u92 Z1035 92),Z1905,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z473,(R Z3945 u91 91),Z473,Z473⟩,Z1220,Z2060,(R u121 Z2939 121)⟩,⟨⟨(R Z644 u5 5),Z4037,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1529,(R u101 Z2310 101),Z3307⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z810,Z4126,Z810,Z810⟩,Z1770,(R Z2591 u122 122)⟩,⟨⟨Z293,Z3866,Z293,Z293⟩,(R u21 Z1081 21),(R u101 Z1939 101),Z2791⟩,⟨⟨Z503,Z3964,Z503,Z503⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z2142 u41 41) u58 58),(R u92 Z3097 92)⟩,⟨⟨Z697,(R Z4054 u91 91),Z697,Z697⟩,Z1549,Z2348,Z3333⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z883,Z4146,Z883,Z883⟩,Z1818,Z2650⟩,⟨⟨Z375,Z3904,Z375,Z375⟩,(R u21 Z1130 21),(R u101 Z2000 101),Z2816⟩,⟨⟨Z538,(R Z3985 u91 91),Z538,Z538⟩,(R u92 Z1438 92),Z2211,Z3193⟩,⟨⟨Z724,Z4071,Z724,Z724⟩,(R u127 Z1595 127),Z2374,Z3433⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3758,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z933 u81 81),Z1866,Z2681⟩,⟨⟨(R u65 Z437 65),Z3926,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1180,Z2043,Z2882⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4020 u20 20),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u85 Z1493 85),Z2260,(R u127 Z3291 127)⟩,⟨⟨Z762,Z4088,Z762,Z762⟩,Z1659,(R Z2457 u44 44),Z3495⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3578,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z790,Z4112,Z790,Z790⟩,Z1752,Z2560⟩,⟨⟨Z258,Z3828,Z258,Z258⟩,(R u85 Z1060 85),(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z479,Z3949,Z479,Z479⟩,Z1224,(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨⟨Z650,Z4041,Z650,Z650⟩,Z1536,Z2329,Z3316⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z814,Z4130,Z814,Z814⟩,Z1797,Z2626⟩,⟨⟨Z305,Z3876,Z305,Z305⟩,(R u85 Z1103 85),Z1958,Z2795⟩,⟨⟨Z507,Z3968,Z507,Z507⟩,(R u92 Z1317 92),Z2154,(R u121 Z3138 121)⟩,⟨⟨Z703,(R Z4058 u91 91),Z703,Z703⟩,Z1554,Z2359,Z3341⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3696,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z906 u20 20),Z4152,(R Z906 u20 20),(R Z906 u20 20)⟩,(R Z1839 u44 44),Z2658⟩,⟨⟨Z391,Z3909,Z391,Z391⟩,(R u21 Z1140 21),Z2017,Z2839⟩,⟨⟨Z545,Z3995,Z545,Z545⟩,(R u92 (R Z1442 u91 91) 92),(R (R Z2221 u111 111) u123 123),(R Z3205 u122 122)⟩,⟨⟨Z743,Z4075,Z743,Z743⟩,Z1608,Z2378,Z3439⟩⟩,⟨⟨⟨Z174,Z3762,Z174,Z174⟩,Z969,Z1870,Z2685⟩,⟨⟨(R u65 Z446 65),Z3930,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1196,Z2047,Z2886⟩,⟨⟨(R u92 Z594 92),(R Z4024 u20 20),(R u92 Z594 92),(R u92 Z594 92)⟩,Z1503,Z2264,(R u127 Z3295 127)⟩,⟨⟨(R Z773 u111 111),Z4093,(R Z773 u111 111),(R Z773 u111 111)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2461 u44 44) u64 64),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3608,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z795,Z4117,Z795,Z795⟩,Z1756,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R Z272 u5 5),Z3832,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1068 85),(R u37 Z1915 37),Z2766⟩,⟨⟨Z491,Z3953,Z491,Z491⟩,(R u121 Z1268 121),(R u121 Z2106 121),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R Z665 u69 69),Z4045,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1541,Z2335,Z3321⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z819,Z4136,Z819,Z819⟩,Z1801,(R Z2641 u123 123)⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,(R u85 Z1107 85),(R u37 Z1969 37),Z2799⟩,⟨⟨Z515,Z3972,Z515,Z515⟩,(R u59 Z1360 59),(R Z2164 u122 122),Z3158⟩,⟨⟨Z709,(R Z4062 u91 91),Z709,Z709⟩,Z1561,Z2366,Z3375⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z923,Z4157,Z923,Z923⟩,(R Z1844 u44 44),(R Z2669 u20 20)⟩,⟨⟨Z402,Z3916,Z402,Z402⟩,(R u85 Z1157 85),Z2023,(R u127 Z2850 127)⟩,⟨⟨(R Z559 u91 91),Z4003,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u21 Z1461 21),Z2252,(R Z3210 u122 122)⟩,⟨⟨Z748,Z4080,Z748,Z748⟩,(R (R Z1631 u28 28) u64 64),Z2386,Z3454⟩⟩,⟨⟨⟨Z178,Z3778,Z178,Z178⟩,(R (R Z988 u81 81) u91 91),(R u101 Z1889 101),Z2689⟩,⟨⟨Z459,Z3934,Z459,Z459⟩,(R Z1205 u20 20),Z2051,Z2897⟩,⟨⟨Z606,(R Z4028 u20 20),Z606,Z606⟩,Z1512,Z2268,(R u127 Z3299 127)⟩,⟨⟨Z777,Z4098,Z777,Z777⟩,Z1723,(R Z2482 u111 111),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3564,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z782,Z4105,Z782,Z782⟩,Z1729,Z2487⟩,⟨⟨Z183,Z3816,Z183,Z183⟩,(R u92 Z1026 92),(R u101 Z1895 101),Z2695⟩,⟨⟨Z470,Z3940,Z470,Z470⟩,Z1217,Z2056,Z2909⟩,⟨⟨Z621,(R Z4034 u91 91),Z621,Z621⟩,Z1518,(R u37 Z2278 37),Z3304⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z806,Z4122,Z806,Z806⟩,Z1761,Z2586⟩,⟨⟨Z290,Z3862,Z290,Z290⟩,(R u21 Z1078 21),(R u101 Z1936 101),Z2776⟩,⟨⟨Z500,Z3959,Z500,Z500⟩,Z1305,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3052⟩,⟨⟨Z684,(R Z4051 u91 91),Z684,Z684⟩,Z1546,Z2344,Z3327⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3658,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z828,Z4143,Z828,Z828⟩,Z1813,Z2647⟩,⟨⟨(R Z352 u69 69),Z3901,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1988 101),Z2806⟩,⟨⟨Z520,Z3979,Z520,Z520⟩,(R u92 Z1435 92),Z2170,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z721,Z4068,Z721,Z721⟩,Z1587,Z2371,Z3417⟩⟩,⟨⟨⟨Z152,Z3752,Z152,Z152⟩,⟨Z929,Z4165,Z929,Z929⟩,Z1853,Z2678⟩,⟨⟨(R u1 Z411 1),Z3923,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1169 85),Z2031,Z2871⟩,⟨⟨(R Z586 u28 28),(R Z4017 u20 20),(R Z586 u28 28),(R Z586 u28 28)⟩,(R u85 Z1487 85),Z2257,(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩,⟨⟨Z755,Z4085,Z755,Z755⟩,(R u92 Z1645 92),Z2435,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z787,Z4109,Z787,Z787⟩,Z1749,Z2553⟩,⟨⟨Z187,Z3824,Z187,Z187⟩,Z1038,(R u37 Z1907 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z474,Z3946,Z474,Z474⟩,Z1221,Z2061,(R u121 Z2940 121)⟩,⟨⟨Z645,Z4038,Z645,Z645⟩,Z1530,(R u101 Z2311 101),Z3308⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z811,Z4127,Z811,Z811⟩,Z1774,(R Z2592 u122 122)⟩,⟨⟨(R Z296 u69 69),Z3868,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1083 21),(R u101 Z1940 101),Z2792⟩,⟨⟨Z504,(R Z3965 u91 91),Z504,Z504⟩,(R (R Z1313 u25 25) u58 58),(R (R Z2143 u44 44) u58 58),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z698,(R Z4055 u91 91),Z698,Z698⟩,Z1550,Z2354,Z3335⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z901,Z4149,Z901,Z901⟩,Z1831,Z2652⟩,⟨⟨Z378,Z3906,Z378,Z378⟩,(R u21 Z1131 21),(R Z2009 u111 111),(R Z2832 u63 63)⟩,⟨⟨Z539,Z3987,Z539,Z539⟩,(R u92 Z1439 92),(R (R Z2217 u111 111) u123 123),Z3198⟩,⟨⟨Z734,Z4072,Z734,Z734⟩,(R u127 Z1599 127),Z2375,Z3434⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3759,(R Z164 u20 20),(R Z164 u20 20)⟩,Z936,Z1867,Z2682⟩,⟨⟨(R u65 Z440 65),Z3927,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1182,Z2044,(R Z2883 u64 64)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4021 u20 20),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1496,Z2261,(R u127 Z3292 127)⟩,⟨⟨Z767,Z4089,Z767,Z767⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2458 u44 44) u64 64),Z3496⟩⟩⟩,⟨⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨Z791,Z4114,Z791,Z791⟩,Z1753,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z261,Z3829,Z261,Z261⟩,(R u85 Z1062 85),(R u37 Z1911 37),Z2753⟩,⟨⟨Z484,Z3950,Z484,Z484⟩,Z1225,(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨Z651,Z4042,Z651,Z651⟩,Z1538,Z2330,Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z816,Z4131,Z816,Z816⟩,Z1798,Z2630⟩,⟨⟨(R Z323 u5 5),Z3877,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1104 85),(R u37 Z1959 37),Z2796⟩,⟨⟨Z509,Z3969,Z509,Z509⟩,(R u92 Z1325 92),Z2156,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z705,(R Z4059 u91 91),Z705,Z705⟩,Z1556,Z2361,Z3351⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z920,Z4154,Z920,Z920⟩,(R Z1840 u44 44),Z2659⟩,⟨⟨Z394,Z3910,Z394,Z394⟩,(R u21 Z1141 21),Z2019,(R u127 Z2840 127)⟩,⟨⟨Z547,Z3997,Z547,Z547⟩,(R u92 (R Z1443 u91 91) 92),(R (R Z2222 u111 111) u123 123),(R Z3206 u122 122)⟩,⟨⟨Z745,Z4076,Z745,Z745⟩,(R (R Z1628 u28 28) u64 64),Z2379,Z3445⟩⟩,⟨⟨⟨Z175,Z3763,Z175,Z175⟩,Z972,(R u37 Z1873 37),Z2686⟩,⟨⟨(R u65 Z449 65),Z3931,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1197,Z2048,Z2887⟩,⟨⟨(R u92 Z597 92),(R Z4025 u20 20),(R u92 Z597 92),(R u92 Z597 92)⟩,Z1504,Z2265,(R u127 Z3296 127)⟩,⟨⟨(R Z774 u111 111),Z4095,(R Z774 u111 111),(R Z774 u111 111)⟩,(R u101 (R u65 Z1703 65) 101),Z2472,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3609,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z796,Z4118,Z796,Z796⟩,Z1757,(R Z2567 u58 58)⟩,⟨⟨Z284,Z3854,Z284,Z284⟩,(R u85 Z1073 85),(R u101 Z1932 101),Z2767⟩,⟨⟨Z492,Z3954,Z492,Z492⟩,(R u121 Z1271 121),(R u121 Z2109 121),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R Z669 u69 69),Z4046,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1542,Z2340,Z3322⟩⟩,⟨⟨⟨Z87,Z3651,Z87,Z87⟩,⟨Z821,Z4137,Z821,Z821⟩,Z1808,(R Z2642 u123 123)⟩,⟨⟨Z335,Z3895,Z335,Z335⟩,(R u85 Z1108 85),(R u37 Z1970 37),Z2800⟩,⟨⟨Z516,Z3973,Z516,Z516⟩,(R (R Z1362 u25 25) u28 28),(R Z2166 u122 122),Z3178⟩,⟨⟨Z715,(R Z4063 u91 91),Z715,Z715⟩,Z1570,Z2367,Z3378⟩⟩,⟨⟨⟨Z139,Z3715,Z139,Z139⟩,⟨Z924,Z4158,Z924,Z924⟩,Z1845,Z2674⟩,⟨⟨Z403,Z3918,Z403,Z403⟩,(R u85 Z1159 85),Z2025,Z2851⟩,⟨⟨(R Z561 u91 91),Z4006,(R Z561 u91 91),(R Z561 u91 91)⟩,(R u85 Z1475 85),Z2253,(R u127 Z3239 127)⟩,⟨⟨Z749,Z4081,Z749,Z749⟩,(R (R Z1632 u28 28) u64 64),Z2387,Z3456⟩⟩,⟨⟨⟨Z179,Z3780,Z179,Z179⟩,(R u92 Z1017 92),(R u101 Z1890 101),Z2690⟩,⟨⟨Z460,Z3935,Z460,Z460⟩,Z1213,Z2052,Z2899⟩,⟨⟨(R u92 Z607 92),(R Z4029 u20 20),(R u92 Z607 92),(R u92 Z607 92)⟩,Z1513,Z2269,(R u127 Z3300 127)⟩,⟨⟨Z778,Z4099,Z778,Z778⟩,Z1724,(R Z2483 u111 111),Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z783,Z4106,Z783,Z783⟩,Z1732,(R u121 Z2516 121)⟩,⟨⟨Z184,Z3817,Z184,Z184⟩,Z1027,(R u101 Z1898 101),Z2696⟩,⟨⟨Z471,(R Z3943 u20 20),Z471,Z471⟩,Z1218,Z2057,Z2910⟩,⟨⟨Z622,Z4035,Z622,Z622⟩,Z1519,(R u37 Z2291 37),Z3305⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z807,Z4124,Z807,Z807⟩,Z1763,(R Z2588 u122 122)⟩,⟨⟨Z291,Z3863,Z291,Z291⟩,(R u21 Z1079 21),(R u101 Z1937 101),Z2778⟩,⟨⟨Z501,Z3961,Z501,Z501⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z690,(R Z4052 u91 91),Z690,Z690⟩,Z1547,Z2345,Z3328⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3661,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4144,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1814,Z2648⟩,⟨⟨Z353,(R Z3902 u91 91),Z353,Z353⟩,Z1128,(R u101 Z1996 101),Z2812⟩,⟨⟨Z521,(R Z3981 u20 20),Z521,Z521⟩,(R u92 Z1436 92),(R (R Z2192 u41 41) u44 44),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z722,Z4069,Z722,Z722⟩,(R u127 Z1588 127),Z2372,Z3427⟩⟩,⟨⟨⟨Z156,Z3754,Z156,Z156⟩,(R Z930 u81 81),Z1864,Z2679⟩,⟨⟨(R u1 Z417 1),(R Z3924 u91 91),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1170 85),Z2034,(R Z2880 u64 64)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4018 u20 20) u91 91),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u85 Z1488 85),Z2258,(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨⟨Z756,Z4086,Z756,Z756⟩,(R u92 Z1650 92),Z2437,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,Z4110,Z788,Z788⟩,Z1750,Z2554⟩,⟨⟨Z188,Z3825,Z188,Z188⟩,(R u21 Z1046 21),(R u37 Z1908 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z475,Z3947,Z475,Z475⟩,Z1222,Z2062,(R u121 Z2941 121)⟩,⟨⟨Z647,Z4039,Z647,Z647⟩,Z1532,(R u101 Z2320 101),Z3309⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z812,Z4128,Z812,Z812⟩,Z1791,(R Z2593 u122 122)⟩,⟨⟨(R Z298 u69 69),Z3874,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1085 21),(R u101 Z1941 101),Z2793⟩,⟨⟨Z505,Z3966,Z505,Z505⟩,(R (R Z1314 u28 28) u58 58),Z2145,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z700,(R Z4056 u91 91),Z700,Z700⟩,Z1552,Z2356,Z3337⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z903,Z4150,Z903,Z903⟩,Z1834,Z2653⟩,⟨⟨Z383,Z3907,Z383,Z383⟩,(R u21 Z1132 21),Z2011,(R u127 Z2837 127)⟩,⟨⟨Z542,Z3990,Z542,Z542⟩,(R u92 Z1440 92),(R (R Z2219 u111 111) u123 123),Z3199⟩,⟨⟨Z736,Z4073,Z736,Z736⟩,(R Z1600 u91 91),Z2376,Z3436⟩⟩,⟨⟨⟨Z172,Z3760,Z172,Z172⟩,(R Z959 u20 20),Z1868,Z2683⟩,⟨⟨(R u65 Z441 65),Z3928,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1190,Z2045,(R Z2884 u64 64)⟩,⟨⟨Z592,(R Z4022 u20 20),Z592,Z592⟩,Z1500,Z2262,(R u127 Z3293 127)⟩,⟨⟨Z771,Z4090,Z771,Z771⟩,(R u37 (R u1 Z1672 1) 37),(R Z2459 u64 64),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3601,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z793,Z4115,Z793,Z793⟩,Z1754,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z262,Z3830,Z262,Z262⟩,(R u85 Z1064 85),(R u37 Z1912 37),Z2764⟩,⟨⟨Z486,Z3951,Z486,Z486⟩,Z1226,(R u121 Z2100 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z654,Z4043,Z654,Z654⟩,Z1539,Z2332,Z3318⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z817,Z4133,Z817,Z817⟩,Z1799,Z2636⟩,⟨⟨Z331,Z3878,Z331,Z331⟩,(R u85 Z1105 85),(R u37 Z1960 37),Z2797⟩,⟨⟨Z512,Z3970,Z512,Z512⟩,(R u92 Z1328 92),Z2158,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z706,(R Z4060 u91 91),Z706,Z706⟩,Z1558,Z2362,Z3352⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z921,Z4155,Z921,Z921⟩,(R Z1842 u44 44),Z2661⟩,⟨⟨Z400,Z3914,Z400,Z400⟩,(R u21 Z1142 21),Z2020,(R u127 Z2841 127)⟩,⟨⟨Z551,Z3999,Z551,Z551⟩,Z1447,Z2250,(R Z3207 u122 122)⟩,⟨⟨Z746,Z4077,Z746,Z746⟩,(R (R Z1629 u28 28) u64 64),Z2381,Z3446⟩⟩,⟨⟨⟨Z176,Z3764,Z176,Z176⟩,Z981,(R u37 Z1879 37),Z2687⟩,⟨⟨(R u65 Z450 65),Z3932,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1202,Z2049,Z2888⟩,⟨⟨(R u92 Z603 92),(R Z4026 u20 20),(R u92 Z603 92),(R u92 Z603 92)⟩,Z1507,Z2266,(R u127 Z3297 127)⟩,⟨⟨(R Z775 u111 111),Z4096,(R Z775 u111 111),(R Z775 u111 111)⟩,(R u101 (R u65 Z1704 65) 101),Z2475,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3610,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z797,Z4119,Z797,Z797⟩,Z1758,Z2573⟩,⟨⟨Z285,Z3859,Z285,Z285⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1933 101),Z2768⟩,⟨⟨Z495,Z3956,Z495,Z495⟩,(R u121 Z1280 121),Z2112,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R Z670 u69 69),Z4047,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1543,Z2341,Z3323⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3653,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z822,Z4138,Z822,Z822⟩,Z1809,(R Z2644 u123 123)⟩,⟨⟨Z343,Z3896,Z343,Z343⟩,(R u85 Z1109 85),(R u37 Z1972 37),Z2802⟩,⟨⟨Z517,Z3974,Z517,Z517⟩,(R u92 Z1431 92),(R Z2167 u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z718,Z4065,Z718,Z718⟩,(R Z1579 u63 63),Z2368,Z3380⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨Z925,Z4159,Z925,Z925⟩,Z1846,Z2675⟩,⟨⟨Z404,Z3919,Z404,Z404⟩,(R u85 Z1166 85),Z2028,(R u127 Z2852 127)⟩,⟨⟨(R Z562 u91 91),Z4009,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u85 Z1481 85),Z2254,(R u127 Z3246 127)⟩,⟨⟨Z751,Z4082,Z751,Z751⟩,(R u92 Z1633 92),Z2389,Z3458⟩⟩,⟨⟨⟨Z180,Z3782,Z180,Z180⟩,(R u92 Z1020 92),(R u101 Z1891 101),Z2691⟩,⟨⟨Z462,Z3936,Z462,Z462⟩,Z1214,Z2053,Z2906⟩,⟨⟨(R u92 Z610 92),(R Z4030 u20 20),(R u92 Z610 92),(R u92 Z610 92)⟩,Z1514,Z2271,Z3301⟩,⟨⟨Z779,Z4100,Z779,Z779⟩,Z1726,(R Z2484 u111 111),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z784,Z4107,Z784,Z784⟩,Z1735,(R Z2537 u81 81)⟩,⟨⟨Z185,Z3822,Z185,Z185⟩,(R u92 Z1029 92),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z472,Z3944,Z472,Z472⟩,Z1219,Z2058,Z2911⟩,⟨⟨(R Z643 u5 5),Z4036,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1525,(R u101 Z2307 101),Z3306⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z808,Z4125,Z808,Z808⟩,Z1765,(R Z2589 u122 122)⟩,⟨⟨Z292,Z3864,Z292,Z292⟩,(R u21 Z1080 21),(R u101 Z1938 101),Z2790⟩,⟨⟨Z502,(R Z3963 u20 20),Z502,Z502⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u92 Z3096 92)⟩,⟨⟨Z694,(R Z4053 u91 91),Z694,Z694⟩,Z1548,Z2346,Z3331⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4145,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1817,Z2649⟩,⟨⟨Z365,Z3903,Z365,Z365⟩,Z1129,(R u101 Z1997 101),Z2813⟩,⟨⟨Z522,Z3983,Z522,Z522⟩,(R u92 Z1437 92),Z2205,Z3187⟩,⟨⟨Z723,Z4070,Z723,Z723⟩,(R u127 Z1589 127),Z2373,Z3432⟩⟩,⟨⟨⟨Z159,Z3756,Z159,Z159⟩,(R Z932 u81 81),Z1865,Z2680⟩,⟨⟨(R u65 Z434 65),Z3925,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1171 85),Z2042,(R Z2881 u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4019 u20 20),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1490 85),Z2259,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨Z761,Z4087,Z761,Z761⟩,Z1656,(R (R Z2456 u44 44) u64 64),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z789,Z4111,Z789,Z789⟩,Z1751,Z2557⟩,⟨⟨Z191,Z3827,Z191,Z191⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1909 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z478,Z3948,Z478,Z478⟩,Z1223,Z2063,(R u121 Z2942 121)⟩,⟨⟨Z648,Z4040,Z648,Z648⟩,Z1533,(R Z2325 u111 111),Z3310⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z813,Z4129,Z813,Z813⟩,Z1796,Z2594⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,(R u21 Z1086 21),Z1957,Z2794⟩,⟨⟨Z506,Z3967,Z506,Z506⟩,(R u92 Z1316 92),Z2148,(R u121 Z3137 121)⟩,⟨⟨Z702,(R Z4057 u91 91),Z702,Z702⟩,Z1553,Z2358,Z3339⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3670,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z904 u20 20),Z4151,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1837,Z2655⟩,⟨⟨Z389,Z3908,Z389,Z389⟩,(R u21 Z1133 21),Z2016,Z2838⟩,⟨⟨Z543,Z3993,Z543,Z543⟩,(R u92 (R Z1441 u91 91) 92),(R Z2220 u123 123),Z3204⟩,⟨⟨Z740,Z4074,Z740,Z740⟩,Z1606,Z2377,Z3437⟩⟩,⟨⟨⟨Z173,Z3761,Z173,Z173⟩,Z968,Z1869,Z2684⟩,⟨⟨(R u65 Z443 65),Z3929,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1191,Z2046,(R Z2885 u64 64)⟩,⟨⟨Z593,(R Z4023 u20 20),Z593,Z593⟩,Z1501,Z2263,(R u127 Z3294 127)⟩,⟨⟨(R Z772 u111 111),Z4092,(R Z772 u111 111),(R Z772 u111 111)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2460 u44 44) u64 64),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3602,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z794,Z4116,Z794,Z794⟩,Z1755,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R Z270 u5 5),Z3831,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1066 85),(R u37 Z1913 37),Z2765⟩,⟨⟨Z489,Z3952,Z489,Z489⟩,Z1227,(R u121 Z2102 121),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z656,Z4044,Z656,Z656⟩,Z1540,Z2333,Z3319⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z818,Z4134,Z818,Z818⟩,Z1800,Z2639⟩,⟨⟨Z333,Z3879,Z333,Z333⟩,(R u85 Z1106 85),(R u37 Z1962 37),Z2798⟩,⟨⟨Z513,Z3971,Z513,Z513⟩,(R Z1339 u122 122),Z2161,(R u121 Z3150 121)⟩,⟨⟨Z708,(R Z4061 u91 91),Z708,Z708⟩,Z1559,Z2365,Z3357⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3712,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z922,Z4156,Z922,Z922⟩,(R Z1843 u44 44),Z2664⟩,⟨⟨Z401,Z3915,Z401,Z401⟩,(R u85 Z1156 85),Z2022,(R u127 Z2849 127)⟩,⟨⟨Z556,Z4001,Z556,Z556⟩,(R u21 Z1455 21),Z2251,(R Z3209 u122 122)⟩,⟨⟨Z747,Z4079,Z747,Z747⟩,(R Z1630 u64 64),Z2383,Z3447⟩⟩,⟨⟨⟨Z177,Z3776,Z177,Z177⟩,(R (R Z983 u81 81) u91 91),(R u37 (R Z1888 u5 5) 37),Z2688⟩,⟨⟨Z455,Z3933,Z455,Z455⟩,(R Z1203 u20 20),Z2050,Z2893⟩,⟨⟨Z604,(R Z4027 u20 20),Z604,Z604⟩,Z1511,Z2267,(R u127 Z3298 127)⟩,⟨⟨(R Z776 u111 111),Z4097,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1712,Z2476,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3612,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z804,Z4120,Z804,Z804⟩,Z1759,Z2579⟩,⟨⟨Z287,Z3860,Z287,Z287⟩,Z1076,(R u101 Z1934 101),Z2770⟩,⟨⟨Z496,Z3957,Z496,Z496⟩,(R (R Z1282 u81 81) u91 91),Z2117,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z671,Z4048,Z671,Z671⟩,Z1544,Z2342,Z3325⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z823,Z4139,Z823,Z823⟩,Z1810,(R Z2645 u123 123)⟩,⟨⟨Z344,Z3897,Z344,Z344⟩,(R u85 Z1110 85),(R u101 Z1985 101),Z2803⟩,⟨⟨Z518,Z3977,Z518,Z518⟩,(R u92 Z1433 92),(R Z2168 u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z719,Z4066,Z719,Z719⟩,Z1582,Z2369,Z3390⟩⟩,⟨⟨⟨Z146,Z3746,Z146,Z146⟩,⟨Z926,Z4162,Z926,Z926⟩,Z1848,Z2676⟩,⟨⟨Z405,Z3920,Z405,Z405⟩,(R u85 Z1167 85),Z2029,Z2855⟩,⟨⟨(R Z563 u91 91),Z4011,(R Z563 u91 91),(R Z563 u91 91)⟩,(R u85 Z1482 85),Z2255,(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨⟨Z752,Z4083,Z752,Z752⟩,(R u92 Z1639 92),Z2391,Z3460⟩⟩,⟨⟨⟨Z181,Z3783,Z181,Z181⟩,(R u92 Z1023 92),(R u101 Z1892 101),Z2692⟩,⟨⟨Z463,Z3937,Z463,Z463⟩,Z1215,Z2054,Z2907⟩,⟨⟨Z613,(R Z4031 u20 20),Z613,Z613⟩,Z1515,Z2275,Z3302⟩,⟨⟨Z780,Z4103,Z780,Z780⟩,Z1727,(R Z2485 u111 111),Z3546⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
