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
private def s2510082 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (lf 53330676293649) (lf 47834058006599) (lf 57731273498697)) (node (node (lf 110511187435657) (lf 13087473688) (lf 110511187435657) (lf 110511187435657)) (lf 7315234853) (lf 13758931085) (lf 62129856897103)) (node (node (lf 15944596496389) (lf 14362673238) (lf 15944596496389) (lf 15944596496389)) (lf 12685058213) (lf 186923151433796) (lf 17249034479)) (node (node (lf 87421711769747) (lf 131954818023496) (lf 87421711769747) (lf 87421711769747)) (lf 139100905971869) (lf 68725718556749) (lf 3359007))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (lf 123708011454617) (lf 8486466154191170060422) (lf 136904835915945)) (node (node (lf 9961593105863934074886) (lf 105563585773596) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228259887) (lf 13893165199) (lf 13577312605488510992464)) (node (node (lf 86321931657349) (lf 125356405981236) (lf 86321931657349) (lf 86321931657349)) (lf 1482905) (lf 118211661586583) (lf 17248952545)) (node (node (lf 88521223397517) (lf 15772336214) (lf 88521223397517) (lf 88521223397517)) (lf 12819325087) (lf 53332690051153) (lf 3375413))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (lf 99517413499013) (lf 128107668906121) (lf 893035)) (node (node (lf 82209907356971112272592904) (lf 10603749406) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 62126769446959) (lf 101553901283135817486237712) (lf 2056371)) (node (node (lf 47830836387863) (lf 15772155968) (lf 47830836387863) (lf 47830836387863)) (lf 1531963) (lf 123709622493385) (lf 3318163)) (node (node (lf 86441664369572614550798358) (lf 138553766936676) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9445602264933595480224) (lf 1053968771944571074) (lf 3547567))) (node (node (node (lf 40133852209159) (lf 116557896908816) (lf 40133852209159) (lf 40133852209159)) (lf 15637749925) (lf 1794255) (lf 110016824868412175078228012)) (node (node (lf 1812127763) (lf 13422362659) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 132506252353681) (lf 2056411)) (node (node (lf 14429708439) (lf 876611) (lf 14429708439) (lf 14429708439)) (lf 68723839311917) (lf 1794139) (lf 3522833)) (node (lf 53328528793629) (lf 97926090784102505085681668) (lf 1062975421309026468) (lf 3293515)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (lf 123705863954589) (lf 118211393167559) (lf 66528037642341)) (node (node (lf 7379454317793767399558) (lf 123155503644696) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 11879686309) (lf 5436465223) (lf 132507192058031)) (node (node (lf 46730922074117) (lf 1376363) (lf 46730922074117) (lf 46730922074117)) (lf 1564851) (lf 1531274456545656852) (lf 17181917422)) (node (node (lf 120409073885339) (lf 123159530176596) (lf 120409073885339) (lf 120409073885339)) (lf 9298023808194401632412) (lf 105181121517887267174711324) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (lf 8265006124671624741008) (lf 57729259986953) (lf 132506789388457)) (node (node (lf 96217938927759) (lf 117658213859356) (lf 96217938927759) (lf 96217938927759)) (lf 12819243183) (lf 53331750412361) (lf 13577312604388730732592)) (node (node (lf 117110136316053) (lf 131953475846196) (lf 117110136316053) (lf 117110136316053)) (lf 2040001) (lf 118761685827734) (lf 141304224751841)) (node (node (lf 720662262378037388) (lf 125359358771296) (lf 720662262378037388) (lf 720662262378037388)) (lf 12819226783) (lf 1585320401457250336) (lf 3506485))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (lf 1026915284316102788) (lf 8560262138234951729288) (lf 1925347)) (node (node (lf 88520417992841) (lf 117658348077086) (lf 88520417992841) (lf 88520417992841)) (lf 11216124826914795126800) (lf 132506252353743) (lf 137454121795762)) (node (node (lf 118207768879251) (lf 13422362691) (lf 118207768879251) (lf 118207768879251)) (lf 12685107355) (lf 119311307448473) (lf 3514795)) (node (node (lf 88521357615247) (lf 136354877866086) (lf 88521357615247) (lf 88521357615247)) (lf 1614019) (lf 59930162274341) (lf 3211591))) (node (node (node (lf 9739988966106397196292) (lf 126453501706256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 876591) (lf 1679437) (lf 139104396091597)) (node (node (lf 12013707411) (lf 15301640227) (lf 12013707411) (lf 12013707411)) (lf 1482931) (lf 8855446076609906966672) (lf 68726792364093)) (node (node (lf 13745439023113) (lf 16107724912) (lf 13745439023113) (lf 13745439023113)) (lf 95509714816837451367415836) (lf 16846119067) (lf 3277079)) (node (lf 35736342749201) (lf 125907840344261) (lf 131407277777063) (lf 3424597)))) (node (node (node (node (lf 106662426886276) (lf 3391845) (lf 106662426886276) (lf 106662426886276)) (lf 123708011454623) (lf 118210990497927) (lf 132506789404901)) (node (node (lf 86321394720901) (lf 15771828248) (lf 86321394720901) (lf 86321394720901)) (lf 12684992677) (lf 6375989319) (lf 16040911023)) (node (node (lf 46732801122309) (lf 16912810108) (lf 46732801122309) (lf 46732801122309)) (lf 1564823) (lf 972894631594852500) (lf 16779165886)) (node (node (lf 981871590655615122) (lf 15772319828) (lf 981871590655615122) (lf 981871590655615122)) (lf 1432179320012783646) (lf 53332690001951) (lf 3195179))) (node (node (node (lf 13221601413) (lf 3228023) (lf 13221601413) (lf 13221601413)) (lf 55528894341157) (lf 12101532526851584983048) (lf 136905372803273)) (node (node (lf 113810124955783) (lf 10469859356) (lf 113810124955783) (lf 113810124955783)) (lf 11745419407) (lf 53331750395977) (lf 9445818464107210014928)) (node (node (lf 117110136283269) (lf 13087801408) (lf 117110136283269) (lf 117110136283269)) (lf 12953493673) (lf 136903762043093) (lf 9482761497348356702400)) (node (node (lf 846764701413179532) (lf 131956428636256) (lf 846764701413179532) (lf 846764701413179532)) (lf 1441187619047702560) (lf 141302345441441) (lf 3277119))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (lf 11342766215) (lf 876621) (lf 62129722662989)) (node (node (lf 7674566190327676371080) (lf 10604077086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607919) (lf 132505178579145) (lf 205616728293462)) (node (node (lf 10268893319) (lf 14362001475) (lf 10268893319) (lf 10268893319)) (lf 9224227824150620029082) (lf 136904298930329) (lf 3211529)) (node (node (lf 855771900802187414) (lf 16643981419) (lf 855771900802187414) (lf 855771900802187414)) (lf 1613893) (lf 13134568226422339960868) (lf 3424585))) (node (node (node (lf 110510650499207) (lf 138548129792016) (lf 110510650499207) (lf 110510650499207)) (lf 1925293) (lf 5436448781) (lf 139104127590573)) (node (node (lf 12013756563) (lf 16643981347) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 14698586323) (lf 1711436585126035516)) (node (node (lf 1261025489527685128) (lf 16913031292) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 139100906021045) (lf 53332555816989) (lf 3424537)) (node (lf 35736342732825) (lf 125907571875973) (lf 1071984270166999238) (lf 3359063)))) (node (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (lf 106113677893777) (lf 127007486173319) (lf 136905372803303)) (node (node (lf 112710479126669) (lf 86871887822876) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 14027448519) (lf 1974385)) (node (node (lf 117108257235091) (lf 109963242962996) (lf 117108257235091) (lf 117108257235091)) (lf 12819161239) (lf 52232641372183) (lf 17249050817)) (node (node (lf 1286173) (lf 123159664394326) (lf 1286173) (lf 1286173)) (lf 12953575599) (lf 12913153249393756520526) (lf 3326251))) (node (node (node (lf 7231862348606289805445) (lf 3424633) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 95119098552453) (lf 119310502125765) (lf 9150666052579048063176)) (node (node (lf 927837191354310790) (lf 138548935098396) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452239) (lf 62128917192777) (lf 9445818464106941382832)) (node (node (lf 1237015) (lf 123158187999296) (lf 1237015) (lf 1237015)) (lf 16711688361) (lf 123709622509721) (lf 3227907)) (node (node (lf 34636696838159) (lf 15301697636) (lf 34636696838159) (lf 34636696838159)) (lf 12953559201) (lf 140752589553824) (lf 3440961))) (node (node (node (lf 13356032135) (lf 11275468816) (lf 13356032135) (lf 13356032135)) (lf 15503515783) (lf 1695949) (lf 68726792429645)) (node (node (lf 7674638256168252833928) (lf 138549069316126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 132505178579089) (lf 140754200363224)) (node (node (lf 118208171532435) (lf 15301640259) (lf 118208171532435) (lf 118208171532435)) (lf 68723570860085) (lf 9150593986187843240088) (lf 3162383)) (node (node (lf 1318945) (lf 136355548954736) (lf 1318945) (lf 1318945)) (lf 46734143692805) (lf 130307497435301) (lf 3162443))) (node (node (node (lf 92918464454789) (lf 11275534360) (lf 92918464454789) (lf 92918464454789)) (lf 3288703013) (lf 14027432133) (lf 8855504637150434525356)) (node (node (lf 15944596496403) (lf 1376323) (lf 15944596496403) (lf 15944596496403)) (lf 169328817643540) (lf 14698569875) (lf 1153060609606910140)) (node (node (lf 14563877001) (lf 125357748158536) (lf 14563877001) (lf 14563877001)) (lf 139101174472877) (lf 53332555767837) (lf 3326235)) (node (lf 53330676293661) (lf 125908377182341) (lf 1071983720075411622) (lf 3277149))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88521357631641) (lf 56630151028807) (lf 66528037642343)) (node (node (lf 110512261177481) (lf 109961363914776) (lf 110512261177481) (lf 110512261177481)) (lf 4094009357) (lf 15906480269) (lf 13503516619794991923246)) (node (node (lf 29139004497941) (lf 15033761888) (lf 29139004497941) (lf 29139004497941)) (lf 12685058197) (lf 186923151433748) (lf 17249034431)) (node (node (lf 102815008792731) (lf 136352864600136) (lf 102815008792731) (lf 102815008792731)) (lf 139100905906333) (lf 68725718556701) (lf 3522847))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (lf 123708011454609) (lf 8486466157489704943750) (lf 128108608430249)) (node (node (lf 87420906365063) (lf 13087506460) (lf 87420906365063) (lf 87420906365063)) (lf 3288719375) (lf 16040714383) (lf 13577312605488510992432)) (node (node (lf 117108525703317) (lf 126455917625396) (lf 117108525703317) (lf 117108525703317)) (lf 2039989) (lf 118761685926086) (lf 17248952513)) (node (node (lf 103914654638235) (lf 131955757547606) (lf 103914654638235) (lf 103914654638235)) (lf 12819226783) (lf 53332690051105) (lf 3391797))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (lf 125906229502117) (lf 8560262142083443769540) (lf 909419)) (node (node (lf 82209907429036952849072140) (lf 13087522846) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416605713) (lf 123709085573321) (lf 1859795)) (node (node (lf 47830433718279) (lf 131954281152576) (lf 47830433718279) (lf 47830433718279)) (lf 4228358203) (lf 136904298930389) (lf 3326211)) (node (node (lf 86441664369572614550798350) (lf 15435915366) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1597507) (lf 1876069) (lf 3178821))) (node (node (node (lf 13745036271621) (lf 117657408552976) (lf 13745036271621) (lf 13745036271621)) (lf 8560081976655523119240) (lf 1925327) (lf 139104396091621)) (node (node (lf 1234000593027235859) (lf 14227767331) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 132503030800529) (lf 8855446076609906966728) (lf 2056379)) (node (node (lf 14429642887) (lf 1925187) (lf 14429642887) (lf 14429642887)) (lf 68723839311901) (lf 6376104027) (lf 3391763)) (node (lf 18144022437905) (lf 97926681079912863791333380) (lf 1062977070777794724) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (lf 88521357598865) (lf 127007486189767) (lf 62129454227529)) (node (node (lf 7379454317793767399556) (lf 125354526933016) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 12685025453) (lf 6376005711) (lf 16175194319)) (node (node (lf 46732801155093) (lf 1925288) (lf 46732801155093) (lf 46732801155093)) (lf 1466535) (lf 117112149942421) (lf 140754267521214)) (node (node (lf 102815008776339) (lf 125358553464916) (lf 102815008776339) (lf 102815008776339)) (lf 1564735) (lf 53332690034775) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (lf 303139) (lf 44535120437257) (lf 136904835899593)) (node (node (lf 113810124972175) (lf 123155772080156) (lf 113810124972175) (lf 113810124972175)) (lf 11879702671) (lf 62127843434569) (lf 132507192107217)) (node (node (lf 99516339626117) (lf 136351522422836) (lf 99516339626117) (lf 99516339626117)) (lf 1384601) (lf 118211594469526) (lf 141304224686305)) (node (node (lf 846764701413228692) (lf 126458870415456) (lf 846764701413228692) (lf 846764701413228692)) (lf 1581121) (lf 1585320401323032608) (lf 3522869))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (lf 1026919682631049348) (lf 8560262142083443769480) (lf 2056427)) (node (node (lf 114909770817679) (lf 123155906297886) (lf 114909770817679) (lf 114909770817679)) (lf 97318524493969) (lf 123709085573265) (lf 991335)) (node (node (lf 87421443301511) (lf 13423370312) (lf 87421443301511) (lf 87421443301511)) (lf 16845873339) (lf 136903762026649) (lf 3547567)) (node (node (lf 105014166282395) (lf 138553901154406) (lf 105014166282395) (lf 105014166282395)) (lf 1630403) (lf 1603340847951945796) (lf 3293511))) (node (node (node (lf 9740205138888510980100) (lf 9664552976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 10994736881380318609442) (lf 5436448837) (lf 139104396091565)) (node (node (lf 14161191059) (lf 15435874339) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 8855446076609906933904) (lf 208915598770268)) (node (node (lf 10330320810210796666888) (lf 16643981379) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115557187741) (lf 137453652033690) (lf 3293463)) (node (lf 53328528793617) (lf 112713432342661) (lf 128108608413863) (lf 3473749)))) (node (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (lf 88521223381137) (lf 127007083520135) (lf 136904835916005)) (node (node (lf 95117487743109) (lf 131951596797976) (lf 95117487743109) (lf 95117487743109)) (lf 11611185293) (lf 7449731143) (lf 131407143362735)) (node (node (lf 83418980840616371454885892) (lf 105565196386356) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1368215) (lf 117112082825364) (lf 17249050873)) (node (node (lf 981886983952629915) (lf 131955623329876) (lf 981886983952629915) (lf 981886983952629915)) (lf 12953575611) (lf 53332689936415) (lf 3244331))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (lf 55528894275589) (lf 12101532530700077023240) (lf 136905372803241)) (node (node (lf 783713206245908614) (lf 15771861020) (lf 783713206245908614) (lf 783713206245908614)) (lf 16040452263) (lf 62127843418185) (lf 9445818464107210014896)) (node (node (lf 6641530511650192507012) (lf 109964048269376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711688373) (lf 119311441764505) (lf 3162371)) (node (node (lf 1302559) (lf 136354475212896) (lf 1302559) (lf 1302559)) (lf 1441187619047604256) (lf 140752589619408) (lf 3350935))) (node (node (node (lf 13355835527) (lf 83572547584016) (lf 13355835527) (lf 13355835527)) (lf 15503532199) (lf 745551) (lf 62129722662957)) (node (node (lf 7674638247921714299016) (lf 15771877406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849681) (lf 114912724066449) (lf 2039929)) (node (node (lf 118207768879239) (lf 14362894422) (lf 118207768879239) (lf 118207768879239)) (lf 1548349) (lf 136903761928345) (lf 3293449)) (node (node (lf 855771900802187406) (lf 16644923512) (lf 855771900802187406) (lf 855771900802187406)) (lf 46734412161093) (lf 130307497681093) (lf 3457353))) (node (node (node (lf 110511187370119) (lf 85772107743256) (lf 110511187370119) (lf 110511187370119)) (lf 1532079) (lf 6241755205) (lf 130307497500845)) (node (node (lf 14161240211) (lf 16912449571) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 14295916691) (lf 139105067180221)) (node (node (lf 1261025489527668744) (lf 116561655005256) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 139100906021021) (lf 68725718605909) (lf 3473689)) (node (lf 53328528777241) (lf 125908377247941) (lf 1071984270166999206) (lf 3408215)))) (node (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (lf 123705863938193) (lf 127008023044231) (lf 132506789404873)) (node (node (lf 112710479093893) (lf 10469269532) (lf 112710479093893) (lf 112710479093893)) (lf 15906218125) (lf 16040730831) (lf 62129722695729)) (node (node (lf 99516339626131) (lf 116560312827956) (lf 99516339626131) (lf 99516339626131)) (lf 104465551376534) (lf 6376054807) (lf 17249018097)) (node (node (lf 85837127663781805736280084) (lf 125358687682646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12953575583) (lf 12913153249393756454942) (lf 3178801))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (lf 125905692598437) (lf 110514274869385) (lf 9150666052579048063144)) (node (node (lf 1187857) (lf 11275583518) (lf 1187857) (lf 1187857)) (lf 8781505959783715618958) (lf 53331750363153) (lf 9445818463007429755056)) (node (node (lf 17044108140563) (lf 125357211287616) (lf 17044108140563) (lf 17044108140563)) (lf 16711688345) (lf 136903762043081) (lf 3252619)) (node (node (lf 52231030431767) (lf 15772450916) (lf 52231030431767) (lf 52231030431767)) (lf 17248559293) (lf 1153045214162190496) (lf 3473729))) (node (node (node (lf 7305658333200028598407) (lf 98965710602256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 92919941079177) (lf 1679555) (lf 68726792429613)) (node (node (lf 1204243) (lf 1376291) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 132506252353737) (lf 2072827)) (node (node (lf 14429642899) (lf 15302418532) (lf 14429642899) (lf 14429642899)) (lf 35738221977645) (lf 9150562459341049888920) (lf 3293455)) (node (node (lf 18144022470681) (lf 138554572243056) (lf 18144022470681) (lf 18144022470681)) (lf 55530236715013) (lf 1062977070778040516) (lf 3195211))) (node (node (node (lf 110510650499205) (lf 98966247473176) (lf 110510650499205) (lf 110510650499205)) (lf 4094042157) (lf 15906513101) (lf 9298240007368015970476)) (node (node (lf 29138736029715) (lf 1597608) (lf 29138736029715) (lf 29138736029715)) (lf 169328347742228) (lf 8043744303020015894674) (lf 140754468946108)) (node (node (lf 7969714099905612644488) (lf 126457259802696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139101174472861) (lf 68725987057741) (lf 3440925)) (node (lf 35736342700049) (lf 7822338331541218279556) (lf 1908841) (lf 3293533))))) (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (lf 88521357631633) (lf 47833655336967) (lf 62129454243913)) (node (node (lf 110512261243017) (lf 116558433779736) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 1062963875027648652) (lf 16175194343)) (node (node (lf 46731190542357) (lf 15302197348) (lf 46731190542357) (lf 46731190542357)) (lf 12148056213) (lf 186922681532436) (lf 17248936127)) (node (node (lf 120407194837147) (lf 138551887888456) (lf 120407194837147) (lf 120407194837147)) (lf 7084401006900703232156) (lf 105180088500219139439820828) (lf 3178789))) (node (node (node (lf 4630814725) (lf 3408241) (lf 4630814725) (lf 4630814725)) (lf 7084274890716363292816) (lf 1646665) (lf 136905372803301)) (node (node (lf 96216999387271) (lf 109961632350236) (lf 96216999387271) (lf 96216999387271)) (lf 7449600047) (lf 1071971074416623758) (lf 13577312605488510795824)) (node (node (lf 99516071190661) (lf 12080472116) (lf 99516071190661) (lf 99516071190661)) (lf 1581225) (lf 118761685926038) (lf 17248821441)) (node (node (lf 103914386186389) (lf 136353804124246) (lf 103914386186389) (lf 103914386186389)) (lf 1564847) (lf 1585320401457348688) (lf 3424565))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (lf 125906229436549) (lf 7969930299079227113608) (lf 1941739)) (node (node (lf 82209907429036952849072136) (lf 109961766567966) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446957) (lf 132505178595529) (lf 1859763)) (node (node (lf 10256777031044682629126) (lf 136352327729216) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4228341787) (lf 123709622493337) (lf 3350935)) (node (node (lf 86441664369572614550765582) (lf 15772467302) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 565315) (lf 59930430971941) (lf 3227973))) (node (node (node (lf 40133852209157) (lf 123154966773776) (lf 40133852209157) (lf 40133852209157)) (lf 483373) (lf 1794243) (lf 132507057823949)) (node (node (lf 10134659219) (lf 14362001443) (lf 10134659219) (lf 10134659219)) (lf 132504104607889) (lf 8265082710607389065360) (lf 16846119099)) (node (node (lf 7895918115861830975622) (lf 1597547) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570810925) (lf 6241869851) (lf 3277077)) (node (lf 35736342749209) (lf 97926681115943859833552900) (lf 1892455) (lf 3178833)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (lf 106113677910161) (lf 113812943986823) (lf 66527500738633)) (node (node (lf 1155085) (lf 126454038577176) (lf 1155085) (lf 1155085)) (lf 11879686285) (lf 7449747535) (lf 16175194287)) (node (node (lf 29139004465157) (lf 16107503728) (lf 29139004465157) (lf 29139004465157)) (lf 1466519) (lf 118761551708356) (lf 17181917374)) (node (node (lf 120409073901723) (lf 126458065109076) (lf 120409073901723) (lf 120409073901723)) (lf 35738356244511) (lf 53332690034719) (lf 3326245))) (node (node (node (lf 13221568645) (lf 3506545) (lf 13221568645) (lf 13221568645)) (lf 1351717) (lf 12101532530700077023300) (lf 136904835899561)) (node (node (lf 113811198713999) (lf 125354795368476) (lf 113811198713999) (lf 113811198713999)) (lf 16040468655) (lf 62128917192783) (lf 141303419363561)) (node (node (lf 117108525670533) (lf 138550545711156) (lf 117108525670533) (lf 117108525670533)) (lf 2039977) (lf 123709622509781) (lf 141304224555201)) (node (node (lf 846764701413228684) (lf 15033262176) (lf 846764701413228684) (lf 846764701413228684)) (lf 35738356260913) (lf 141302345441489) (lf 3277117))) (node (node (node (lf 13355786375) (lf 3506557) (lf 13355786375) (lf 13355786375)) (lf 11745435815) (lf 8560262142083443753096) (lf 1941613)) (node (node (lf 97317584773257) (lf 125354929586206) (lf 97317584773257) (lf 97317584773257)) (lf 132503030849705) (lf 132505178595473) (lf 991319)) (node (node (lf 10671562903) (lf 14227767363) (lf 10671562903) (lf 10671562903)) (lf 16845889723) (lf 136904298930377) (lf 3383707)) (node (node (lf 87421577519247) (lf 16107044971) (lf 87421577519247) (lf 87421577519247)) (lf 1728707) (lf 1603340847951945764) (lf 3342663))) (node (node (node (lf 84122371432583) (lf 131951059927056) (lf 84122371432583) (lf 84122371432583)) (lf 1433773) (lf 6241787981) (lf 132507057627309)) (node (node (lf 10403111059) (lf 1925155) (lf 10403111059) (lf 10403111059)) (lf 1532083) (lf 8855446076609772716176) (lf 208915598770236)) (node (node (lf 1261025489527685140) (lf 16644595832) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 139101174472891) (lf 53332555817045) (lf 3375385)) (node (lf 53330676293663) (lf 125908377215173) (lf 131407143526599) (lf 3490133)))) (node (node (node (node (lf 872488965) (lf 3457381) (lf 872488965) (lf 872488965)) (lf 106113677893785) (lf 127008023109831) (lf 128108608659657)) (node (node (lf 112709673787525) (lf 136349643374616) (lf 112709673787525) (lf 112709673787525)) (lf 15906218149) (lf 7449862223) (lf 16040714415)) (node (node (lf 86321931657363) (lf 12080144436) (lf 86321931657363) (lf 86321931657363)) (lf 12819259543) (lf 118761551593620) (lf 17249050865)) (node (node (lf 981886983818403986) (lf 136353669906516) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953575583) (lf 52232909938719) (lf 3260715))) (node (node (node (lf 13221666949) (lf 3309943) (lf 13221666949) (lf 13221666949)) (lf 10773132750418740527108) (lf 12101532530700077006856) (lf 132506789159081)) (node (node (lf 927837190414786694) (lf 131951865233436) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 62128917192781) (lf 8892402629997261095088)) (node (node (lf 7822122132367603810436) (lf 116561118134336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148088985) (lf 123709622509769) (lf 3187075)) (node (node (lf 52231030448159) (lf 138553498501216) (lf 52231030448159) (lf 52231030448159)) (lf 1441187618913386528) (lf 123709555343520) (lf 3375425))) (node (node (node (lf 11208417415) (lf 85771570872336) (lf 11208417415) (lf 11208417415)) (lf 127004935774343) (lf 876635) (lf 68727060930637)) (node (node (lf 7674638256168252850316) (lf 131951999451166) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766697) (lf 132506252353741) (lf 25233924200)) (node (node (lf 14429659287) (lf 15033172035) (lf 14429659287) (lf 14429659287)) (lf 35738222026805) (lf 9150593986187843240136) (lf 3326217)) (node (node (lf 855771900802154638) (lf 16912449643) (lf 855771900802154638) (lf 855771900802154638)) (lf 55530505183301) (lf 130307766132933) (lf 3490121))) (node (node (node (lf 110512261111943) (lf 86871619387416) (lf 110512261111943) (lf 110512261111943)) (lf 128655344124076) (lf 7315497029) (lf 139104127393965)) (node (node (lf 7748434236364146507923) (lf 12080971828) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661720085) (lf 14698602707) (lf 141304224653501)) (node (node (lf 14563877013) (lf 117661166649416) (lf 14563877013) (lf 14563877013)) (lf 139101174472885) (lf 53332555767885) (lf 3490073)) (node (lf 35736342732817) (lf 117111747289221) (lf 1044962122311188646) (lf 3178845)))) (node (node (node (node (lf 1409392645) (lf 3342701) (lf 1409392645) (lf 1409392645)) (lf 123708011454621) (lf 7896134315035445444742) (lf 132506789404841)) (node (node (lf 112711552966797) (lf 11275567132) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488437388) (lf 14027448463) (lf 62129722499121)) (node (node (lf 117108525670547) (lf 117659824472116) (lf 117108525670547) (lf 117108525670547)) (lf 1581237) (lf 1540282755446259734) (lf 17249018081)) (node (node (lf 85837127663781805736230924) (lf 126458199326806) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12819325087) (lf 12913148743045081579550) (lf 3211569))) (node (node (node (lf 1006706695) (lf 3473785) (lf 1006706695) (lf 1006706695)) (lf 125906229469349) (lf 119311039013063) (lf 8855486620552901755048)) (node (node (lf 44532435656713) (lf 98966650126366) (lf 44532435656713) (lf 44532435656713)) (lf 1450033) (lf 62127843385361) (lf 2056419)) (node (node (lf 47830433718291) (lf 126456722931776) (lf 47830433718291) (lf 47830433718291)) (lf 16711491737) (lf 119311441666201) (lf 3260675)) (node (node (lf 86440483642843358226989070) (lf 131956697071716) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 17248559281) (lf 1153045214162190496) (lf 3506497))) (node (node (node (lf 1122313) (lf 105562780467216) (lf 1122313) (lf 1122313)) (lf 11879653543) (lf 1794253) (lf 110016382146554406048989228)) (node (node (lf 1543675923) (lf 12080021539) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 123709085524113) (lf 16980599003)) (node (node (lf 10671546503) (lf 15435874371) (lf 10671546503) (lf 10671546503)) (lf 35738221977629) (lf 9150593986187843141784) (lf 3326223)) (node (node (lf 18144022470673) (lf 138555109113976) (lf 18144022470673) (lf 18144022470673)) (lf 55531042086981) (lf 1062977070778040484) (lf 3244363))) (node (node (node (lf 110511187370117) (lf 105563317338136) (lf 110511187370117) (lf 110511187370117)) (lf 7315267629) (lf 14027432077) (lf 9298226494919463764140)) (node (node (lf 46730922074131) (lf 13423149128) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674136010772) (lf 1744981) (lf 139105000063164)) (node (node (lf 1269787) (lf 13422649416) (lf 1269787) (lf 1269787)) (lf 103915996946589) (lf 53332555702301) (lf 3490077)) (node (lf 53328528744465) (lf 8412634141899923931268) (lf 62129454243941) (lf 3342685))))) (node (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (lf 106113677910173) (lf 98531217821735768159698950) (lf 66527500755017)) (node (node (lf 7379454317793297612932) (lf 117657945423896) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7315234829) (lf 1695823) (lf 132507192058063)) (node (node (lf 29138736029701) (lf 15436415078) (lf 29138736029701) (lf 29138736029701)) (lf 846776247694688404) (lf 1531274456545656852) (lf 16846282943)) (node (node (lf 120407060603027) (lf 117661971955796) (lf 120407060603027) (lf 120407060603027)) (lf 9298023808194401697964) (lf 105181121531399715726917660) (lf 3195173))) (node (node (node (lf 9463472261) (lf 3441009) (lf 9463472261) (lf 9463472261)) (lf 8265006124671624773784) (lf 44535120453641) (lf 132506789388489)) (node (node (lf 113809185431687) (lf 116558702215196) (lf 113809185431687) (lf 113809185431687)) (lf 11879702695) (lf 1712209) (lf 13577312605488242360368)) (node (node (lf 117108257235077) (lf 15772057652) (lf 117108257235077) (lf 117108257235077)) (lf 1581209) (lf 972895731106496662) (lf 141304224751857)) (node (node (lf 103914654638229) (lf 138552827412566) (lf 103914654638229) (lf 103914654638229)) (lf 1564831) (lf 1585320401457348640) (lf 3473717))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (lf 810742502202318980) (lf 8560226109437932765320) (lf 1958123)) (node (node (lf 82209907429036952849055752) (lf 116558836432926) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446929) (lf 114912858284177) (lf 1728691)) (node (node (lf 87421443301523) (lf 138551351017536) (lf 87421443301523) (lf 87421443301523)) (lf 12819341499) (lf 136903762026697) (lf 3416479)) (node (node (lf 88521357615255) (lf 131956831289446) (lf 88521357615255) (lf 88521357615255)) (lf 581699) (lf 57731139018789) (lf 3293509))) (node (node (node (lf 40133852274697) (lf 125353990062096) (lf 40133852274697) (lf 40133852274697)) (lf 876589) (lf 1053962173398220994) (lf 132507057823917)) (node (node (lf 10403094675) (lf 15033172003) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320616) (lf 8855378520966094717072) (lf 2072701)) (node (node (lf 1253401) (lf 16107044931) (lf 1253401) (lf 1253401)) (lf 68723570810909) (lf 14698569883) (lf 3211543)) (node (lf 53328528793625) (lf 117111747322053) (lf 131407277777095) (lf 3391829)))) (node (node (node (node (lf 1597587) (lf 3539297) (lf 1597587) (lf 1597587)) (lf 123705863954577) (lf 127008023060679) (lf 66528037642313)) (node (node (lf 9887797121271134789636) (lf 10201423896) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906250925) (lf 5436465167) (lf 16040911055)) (node (node (lf 46732801187861) (lf 16644374648) (lf 46732801187861) (lf 46732801187861)) (lf 1564839) (lf 118761551708308) (lf 17181819070)) (node (node (lf 837756402579759250) (lf 14227955796) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356146207) (lf 53332690001999) (lf 3162411))) (node (node (node (lf 11074117765) (lf 3539313) (lf 11074117765) (lf 11074117765)) (lf 29140078338053) (lf 12101424440460528091144) (lf 128108474212521)) (node (node (lf 96217938911367) (lf 126454307012636) (lf 96217938911367) (lf 96217938911367)) (lf 12819226791) (lf 53331750412305) (lf 132507057856721)) (node (node (lf 117110136348821) (lf 12885450816) (lf 117110136348821) (lf 117110136348821)) (lf 2039961) (lf 119311441764553) (lf 141303956250849)) (node (node (lf 846763051944411276) (lf 15772418144) (lf 846763051944411276) (lf 846763051944411276)) (lf 1441187619047702576) (lf 123709622460577) (lf 3211583))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (lf 127005338443943) (lf 647245) (lf 68727060930661)) (node (node (lf 6493974569610265067656) (lf 126454441230366) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783057) (lf 123709085556937) (lf 843863)) (node (node (lf 118208171548823) (lf 14228676692) (lf 118208171548823) (lf 118208171548823)) (lf 12550824091) (lf 123709622395033) (lf 3178761)) (node (node (lf 720663361889681550) (lf 16108052592) (lf 720663361889681550) (lf 720663361889681550)) (lf 1859779) (lf 1603338648727093284) (lf 3408201))) (node (node (node (lf 92918464454791) (lf 136349106503696) (lf 92918464454791) (lf 92918464454791)) (lf 1532077) (lf 7315529805) (lf 139104127590605)) (node (node (lf 14161207443) (lf 16107044899) (lf 14161207443) (lf 14161207443)) (lf 1466515) (lf 14430150867) (lf 208915598639164)) (node (node (lf 1261021641035644936) (lf 16912449603) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103916399665309) (lf 68725987057755) (lf 3408153)) (node (lf 18143888220177) (lf 117111478853765) (lf 131407143297191) (lf 3539285)))) (node (node (node (node (lf 1409359877) (lf 3178861) (lf 1409359877) (lf 1409359877)) (lf 123705863938201) (lf 118211393151111) (lf 128108608659625)) (node (node (lf 95118293082253) (lf 138548666662936) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 6375989263) (lf 8855513644349823500462)) (node (node (lf 99516071190675) (lf 13087703092) (lf 99516071190675) (lf 99516071190675)) (lf 12013854871) (lf 1761367) (lf 17249050849)) (node (node (lf 981886983952621714) (lf 138552693194836) (lf 981886983952621714) (lf 981886983952621714)) (lf 1581247) (lf 52232641437727) (lf 3309867))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (lf 10773348923200854310916) (lf 114912455614661) (lf 136904835670185)) (node (node (lf 927837191354318991) (lf 136349911810076) (lf 927837191354318991) (lf 927837191354318991)) (lf 16040583343) (lf 53331750395921) (lf 9445818464107209818288)) (node (node (lf 7822230218758660702340) (lf 117660629778496) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16711590041) (lf 136904298930391) (lf 3195139)) (node (node (lf 34636696870935) (lf 126459138850916) (lf 34636696870935) (lf 34636696870935)) (lf 106115691421857) (lf 140752589619360) (lf 3408193))) (node (node (node (lf 13355901063) (lf 86871082516496) (lf 13355901063) (lf 13355901063)) (lf 15503581351) (lf 12175328519692063703106) (lf 68727060930605)) (node (node (lf 7674638256168252850312) (lf 136350046027806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318390276241) (lf 123709085556881) (lf 17249018073)) (node (node (lf 10671546515) (lf 15033983072) (lf 10671546515) (lf 10671546515)) (lf 68723839311931) (lf 8265118743802991411352) (lf 3244301)) (node (node (lf 855771350710796430) (lf 16913358972) (lf 855771350710796430) (lf 855771350710796430)) (lf 55531042054213) (lf 130307766132901) (lf 3539273))) (node (node (node (lf 84122371432581) (lf 10200834072) (lf 84122371432581) (lf 84122371432581)) (lf 1417261) (lf 7315628109) (lf 9298240007368016167084)) (node (node (lf 1220629) (lf 12886278208) (lf 1220629) (lf 1220629)) (lf 169328817643556) (lf 14430134419) (lf 140754468946156)) (node (node (lf 14563942553) (lf 123158724870216) (lf 14563942553) (lf 14563942553)) (lf 106115557073053) (lf 68725987057749) (lf 3522841)) (node (lf 53328528777233) (lf 125907840311429) (lf 1071984270166769830) (lf 3244381)))) (node (node (node (node (lf 2483134469) (lf 3244399) (lf 2483134469) (lf 2483134469)) (lf 123705863905425) (lf 8486430125394151096454) (lf 136904835915977)) (node (node (lf 918828892453707908) (lf 98966515908636) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 16040714439) (lf 62129454063665)) (node (node (lf 117110136283283) (lf 123157382692916) (lf 117110136283283) (lf 117110136283283)) (lf 1482921) (lf 119311441649815) (lf 17249018049)) (node (node (lf 88521223397525) (lf 14362173526) (lf 88521223397525) (lf 88521223397525)) (lf 1564859) (lf 1843297) (lf 3326257))) (node (node (node (lf 1543577607) (lf 3506553) (lf 1543577607) (lf 1543577607)) (lf 125905424130181) (lf 119310502109321) (lf 1925227)) (node (node (lf 44533509398537) (lf 105563719991326) (lf 44533509398537) (lf 44533509398537)) (lf 35737416622097) (lf 62128917192721) (lf 2056403)) (node (node (lf 17044108140551) (lf 12885778496) (lf 17044108140551) (lf 17044108140551)) (lf 1116998272785121432) (lf 136903762043033) (lf 3293443)) (node (node (lf 86441664234464075638292494) (lf 136354743648356) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 17248559265) (lf 15504023779) (lf 3522881))) (node (node (node (lf 13745036271623) (lf 109960827043856) (lf 13745036271623) (lf 13745036271623)) (lf 11879653541) (lf 1695939) (lf 110016824881924623630434348)) (node (node (lf 1812111379) (lf 12885426211) (lf 1812111379) (lf 1812111379)) (lf 132503030833297) (lf 132505178546321) (lf 16980598971)) (node (node (lf 118208171532423) (lf 15436636262) (lf 118208171532423) (lf 118208171532423)) (lf 68723839311925) (lf 9150593986187708924056) (lf 3457297)) (node (lf 35736342749213) (lf 55531042021381) (lf 1044961022799544484) (lf 3260747))) (node (node (node (lf 110512261111941) (lf 10201096216) (lf 110512261111941) (lf 110512261111941)) (lf 4094009381) (lf 15906480325) (lf 1957999)) (node (node (lf 46732801122323) (lf 14228455508) (lf 46732801122323) (lf 46732801122323)) (lf 1387141674136010772) (lf 51132995510293) (lf 140754468831420)) (node (node (lf 10404369013426501156891) (lf 15772221512) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139100905971885) (lf 68725987057693) (lf 3522845)) (node (lf 53330676293657) (lf 1630279) (lf 66527500755045) (lf 3211615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x201a4efc3530df9 0x9d24f0c7711076 0x111a1c9c3930732 0x212440843998c46) (w 0x14724f2c82513c7 0x5c43b6874d0fe2 0x27a62c8851c93cf 0x1fc24f5c10b05f1)) (q (w 0x212442349ed90a2 0x1bac4f8c80513df 0x8da4fac5a713e7 0xc39987350f0a) (w 0x27e636285f293ef 0xff24fdc6bf0e11 0x14342878663006a 0x27f627886dd0dee))) (q (q (w 0x27fe0cf80e7031d 0x6a40d88349032d 0xd408e80109403 0x143a501c50d0a1e) (w 0x281e37b8a058d7e 0x1492504c6db0ded 0x52c0084a0b829e 0x1024294414b828e)) (q (w 0x4c41f78510941b 0x284608182f8941f 0x5044f44a1386ba 0x24cc2a3893493d3) (w 0x154c4b94a15928a 0x15244ca45538a96 0x22122a9c5531306 0x154c44a88830a8e)))) (q (q (q (w 0x1b6c38c86fa8aa7 0x2866094850e942f 0x286650c83371329 0x1dee3d2883b0ef5) (w 0x251a50dc8490f6d 0x1f6a50ec71f0e26 0x1b6c37d4a1f908a 0x200e42888029443)) (q (w 0xcd619a8337121d 0x1e92511c7130db1 0x13bc29247a59076 0x1d2440585a8944b) (w 0x2662514c7bd144f 0x25d2515c9770a7a 0x153e51585390a9e 0x2512515c41100b5))) (q (q (w 0x287650e89dd0e32 0x2014516c8490fcd 0x28c633185da945f 0x23da519c62f0bb5) (w 0x21f251ac3270656 0x28de51a8879064a 0x16aa401c8030fe1 0x28e63f38747100a)) (q (w 0x103c51dc2530be9 0x28fe20785f4947b 0x221c4418a3d10f1 0x20344054a41911a) (w 0x1e8a522c7bd1487 0x188c5204a479436 0x2906446888310f2 0x1fa2524c40f0a4d))))) (q (q (q (q (w 0x212440247e99076 0x29361f3850c9497 0xcd447a833d1255 0x293e36d86f8866b) (w 0x16a528c4110a51 0x1c5c5104a5384aa 0x295e36f835094ab 0x145252cc5ff1351)) (q (w 0x80c0e74a5b87ce 0x297e1c583b294bb 0x1daa530c6630dfd 0x1d243be47418e82) (w 0x1e5c40087e08e93 0x9d23b5c26b08ae 0x423bec6470d1a 0xdd437d4a638822))) (q (q (w 0x9ac3a2879886eb 0x29961c086fa8f33 0x23d2533c2031175 0x112a534c3210656) (w 0x1e8a535c44908f2 0x25b40084a6d9092 0x29be195890892db 0x1ea2538c6690dfd)) (q (w 0x29d63f68a73901a 0x145253bc50505f6 0x222a53cc3e7023a 0x17da53dc8930c12) (w 0xe7c13a4a7d84a6 0x1d1c3f3850494ff 0x2a0e51c85089503 0x1412542c80d0fd9)))) (q (q (q (w 0xf2c5314a8794ea 0x2a2641d883894c7 0x1b742b54a8b8f72 0x1e5e3cb826a951b) (w 0x61e27c81870ad5 0x524461c8c30021 0x2322547c14f02a6 0x52e54789530296)) (q (w 0x1492547c57f0339 0x212a548c4ef0626 0x2a4e17c87a58f4a 0x15fc1b38a958dde) (w 0x20ec4254a978206 0x2a6e3d286ee9533 0x193c3784a9d85fe 0x2a862bf86ee953f))) (q (q (w 0x441f3812d0a29 0x280c27884f308ce 0x2a9652382f89547 0x21e2553c3f90a21) (w 0x286c4234aa984a6 0x23fa555c3b11437 0x2a941da4aad84a6 0x2abe1f685de954b)) (q (w 0x21e2558c6e50d91 0x7b443a4ab3865a 0x10742778a02956b 0x10b255bc0590796) (w 0x20ec3e84ab987a2 0x10cc55ec8071577 0x2b0636d8708957f 0x176c2ef82950cf5)))))) (q (q (q (q (q (w 0xdc41bf82749587 0x1d1c42386ee958b 0x2b264f886ee958f 0x211c3764acb8b56) (w 0x20cc3ee48478e8e 0x1d1c40885ca959b 0x2b3e21687cf1023 0x15aa568ca2f0a01)) (q (w 0x19bc2ed4ad3830a 0x2b5e33785dc95ab 0x2b6617886df0d91 0x2b6e1b9838304e9) (w 0x3d23a1c7450e85 0x1b84364474585d6 0x1d1c3f3850095bb 0x2b8617686c895bf))) (q (q (w 0x1b22372c4f50dca 0x43c2814ae38dba 0x292c3d14ae58af2 0x2b9e4f885aa9497) (w 0x29162d38a450761 0x2ba649d83d71265 0xbe2517ca2f0b4d 0x2aac3774a4b9496)) (q (w 0x2bae52383b09557 0x42c2814aed85f2 0x2bc625c85aa95df 0x1acc24c866d08cd) (w 0x169a579c3cb0d72 0xc3c3874ac99592 0x1ae414786b095eb 0x2bd62f78af495ef)))) (q (q (q (w 0x19f257cc5310db1 0x9d257dc6b115ee 0x286c3764afd8dc6 0x2c061af83b515ff) (w 0x1f52581c6570dd9 0x1d2c3bb47d5901a 0x2c1609c81708eef 0x1402583c4bf0b51)) (q (w 0x41444f4b0987ae 0xd7c54d89ea9617 0x213454285029537 0xd7c587c6ef161b) (w 0xa588c10b0aee 0x74239cc73b0e72 0x193c4c0473b8306 0x13d45584b1392f2))) (q (q (w 0x24641eb89209563 0x2c5e1af8a94962b 0x1ad258cca9b11e9 0x1baa58dc4a70c9a) (w 0xaf41d94b1d88ea 0x2c861278274963f 0xbea591c1830359 0x1d2c3d54b258216)) (q (w 0x1eae19488f68e97 0x23f4593c4b91219 0x2c6658c88f69653 0x1b2238fc5770e3e) (w 0x140a595c6e305e2 0x20143f3c7470fce 0xc8c129871e965b 0x10b238fcaf51552))))) (q (q (q (q (w 0x1e4c1354b2f8972 0x2cc61c587108f27 0x115a586cb0d0dd5 0xdbc13a47dd8fba) (w 0x286c3784b3386fa 0x20a641588289437 0x2af42164b359012 0x182c2164b378b56)) (q (w 0x1b845694b3987ae 0x2cf61eb85049677 0x244259fc6730bb9 0x13dc56c4b4184a6) (w 0x2d0e3898b4095b3 0x1dba5a2c4b91505 0x2b025a3c7a31092 0x2d062f78b411686))) (q (q (w 0x1f4a5a1c02b010d 0x2d263b987d39056 0xa72585c10b1615 0x2d240b94b4b812e) (w 0x2d3603388589693 0x2d3e0b989e10b55 0x14125a8c6710bb9 0x7cc4504b5387a2)) (q (w 0x1c7c5a04b5583fe 0x2d5e516876e8e3f 0x1ccc0014b598a0a 0x6040e847338e6a) (w 0x2d6e3db83b48e6b 0x169a5aec5790a05 0x7cc2d34b5f8af2 0x2d8e1cb870a96c3)))) (q (q (q (w 0x2bf25b2c74b1649 0xc8c47a4afd8c96 0x140c5ab816c96cf 0x2dae5ab850296d3) (w 0x23da5b6c22b1649 0x6142334b6f84a6 0x1dc641d877096e3 0x2dd60b68b738f72)) (q (w 0x3dc0b64b778766 0x2dee36d870a96f3 0x2df64f5838b15d5 0x1d1e3a387a305f1) (w 0xe223d1c3f90bbd 0x2b2a1c4c2990696 0xe9c3884acb8972 0x2e06083817296ff))) (q (q (w 0x1bb238fc71f1559 0x6040d54aad86be 0x10742a38aa29707 0x352551c0590796) (w 0xe2c5764b85812e 0x2ada5c3c6e10e22 0x2a8e551840f0a62 0xbe255bc64f1209)) (q (w 0x2e263ba8a7394e6 0x200c2d44b8b82da 0x3ec0b64b8d8a3a 0x2e4612987aa971f) (w 0x2a425c9c3f90a29 0x2272548c71f0a62 0x1b5c02c83cb1406 0x280e38f82530d7e))))))) (q (q (q (q (q (q (w 0x2ca25cac22d05ed 0x27a445d4b298e36 0xec43da874d0fe2 0x2404388838b074e) (w 0x3dc289474d83fe 0x16ac2058b288f6b 0x2b1c55481ff100a 0x1b223f8cb4106be)) (q (w 0x1d32594c4f305de 0xd7c3f8857f1406 0x10542f783ff1682 0x60407a474d9552) (w 0x1d3447a47f1823a 0x1d361298b910646 0x2bd2501c32d1221 0xcb447a474d8e9a))) (q (q (w 0xf2c548841c972f 0x2d9a548c0590e9a 0x1ea417c4b67865a 0xf9c5c384669733) (w 0x16ac02e84a7089a 0x20343ba880b02e6 0xf2c081857f1732 0xd7c55481ff0bde)) (q (w 0x2a442a3874d1722 0x22745b3871f0bd6 0x1c7c3a6832d1546 0x1c7e5a0832d1216) (w 0x1c7a19ac6d30669 0x11f4271471f865e 0x2b023a6c0d7019e 0x28e4572480b8e26)))) (q (q (q (w 0x43c54a4a398af2 0x2bac17b4a9186ce 0x195c1b286ec952b 0x115c50f87fe9547) (w 0xd241c3459d8b3a 0x1b8c1cf8710870f 0xac615880b4943f 0x140c3f6ca730fd9)) (q (w 0x2aa61b388a094e7 0x1bb2575c54b0db1 0x42c1af8b419526 0x240a5c8c64f170f) (w 0x2a1c4f54b9b84a6 0x7442508b70950f 0x14525b8c3cb03aa 0x12642da4b9d87a2))) (q (q (w 0x2e861af83b4973f 0xed25d1cb750769 0x2a425d2c36303e2 0x1c745cd4a918b06) (w 0x1bb257ac71f15ea 0x204c2e54b9b8c9e 0x1bb45d3c84b1076 0x1ae423d86b29753)) (q (w 0x2eb62c185029757 0x12f42194baf820a 0x2ece05480d69763 0x184c5dac5bf0be9) (w 0x1c0028164976f 0x2ee6348827482cb 0x204e3768a991025 0x149a5ddc4f50a45))))) (q (q (q (q (w 0x25b25dec15b09ee 0xe5c3864bbf82b6 0xdac1bb82749783 0x2f0e574850486d7) (w 0x17ca5e2c2930361 0x20ec4134bc78b7e 0x20ee4f286a2904f 0x16f25e4c4c90b75)) (q (w 0x10ac2e84bcb89aa 0x205641588148857 0x20e23e8c8270fa1 0x2f363778a999532) (w 0x28925e7c18306a1 0x1c945e04bd18a5a 0x2f5602685f497a7 0x14425ebc0af03a9))) (q (q (w 0x27a5ecc4ef0252 0x1d0c001409f8906 0x2f6e36689a08e87 0x35a5eec0a903a9) (w 0xe9453f4bdf8146 0x2f86209844a94ff 0x1c42413c8271071 0xd2c36448398cfe)) (q (w 0x1efe3e087be97c7 0x12925f2c4bd0d51 0x2bf43854be78156 0xde41b6827497d3) (w 0x2fae0878bac86db 0x17725f6c5bf0be1 0x1f043c14bef851e 0x1c343468afc8f07)))) (q (q (q (w 0xe2c3864bf18e1e 0x115c56687c497e7 0xe843864acd87c6 0x9225facafd04ea) (w 0xac25fbc02f0526 0xf2c21142b180a2 0x1a5e32386968847 0x170220fc3cb083d)) (q (w 0xf2c20e45c1879e 0x13ee1e684fa883b 0xff21fdc3c907f5 0x14d450643fd8792) (w 0x10861e58420941b 0x19ea33cc6450cf1 0x191433b467b8c8a 0x19f6322867c8cef))) (q (q (w 0x2f621c4c6f30711 0x19043304bd98a66 0x197e320865e8cc3 0xf9232ec6410cb9) (w 0xf141f143e5878a 0x101e1e3840687c7 0xf8211ac22b0469 0x190c34143e1878a)) (q (w 0x8de11582368d07 0x29425fcc53514a1 0x9c45794a5182be 0x2bce1048b7084e3) (w 0x27da4fec46513f9 0x1cfc00149f78456 0x1cde39b80028e7f 0x38a001c73d0005)))))) (q (q (q (q (q (w 0x1e3c13540e38ec6 0x1d8e3c8826a8e7b 0x115a135c79504d5 0x1f6c22b478f8fb2) (w 0x1e563ef84568f23 0x115a3ecc7e108ad 0x20c436844578fc6 0x1b4641a86d08fb7)) (q (w 0x38a3c0c8510f01 0x20ac3af40e39092 0x1dd640687748ebf 0x1d823bfc7c10efd) (w 0x210c3ac47618f82 0x1cf6421873c8eb3 0x1e1a3c7c8430f1d 0x211439b4787908a))) (q (q (w 0x1d8e42287628e6f 0x1e223c8c8450f21 0x20cc3e247899066 0x1f1641987da8f83) (w 0x9aa001c8210005 0x20843ca426b9042 0x1d4e40087528f2b 0x1f1a3adc8010eb5)) (q (w 0x20043e547c79002 0x1f6e40087fa8f97 0x1f6239fc8010e7d 0x1ecc3ae47d99002) (w 0x1e363d9878c8ebb 0x1d523bcc7b30ef1 0x1ecc3cf47558f66 0x117e22f80108f3f)))) (q (q (q (w 0x421e6c3cd0021 0x259400843c98792 0xf0e1e180108f67 0x421e5c3cb0021) (w 0x116c00843cf879e 0x1196232801088b7 0x423efc8fb0021 0x252c00847e192b6)) (q (w 0x1fee4a780108fc7 0x42400c9310021 0x25a4008480d92e2 0x20ae4a980109043) (w 0x42418c95f0021 0x255c00848339102 0x210e48b8010906b 0x119a008c8a30021))) (q (q (w 0x24233400f801e 0x3600684668013 0x22e2233c45d13f9 0x25b2422c35d06be) (w 0x274c004800d001e 0x199426a86b09093 0x214614c86fa8d63 0x11fc35f88818cf2)) (q (w 0x228e503850f0a2a 0x1f7a47dca8b0761 0x2f9248bc119024e 0x1daa498c2c70c9e) (w 0x173c320827d08ea 0x1a1435944758b9a 0x1824490494b8c3a 0x183c4bc494f9252))))) (q (q (q (q (w 0x18344b949538c12 0x18244ed49579316 0x18244c9495b9382 0x18244e3495f9316) (w 0xd8c44f49658bfe 0x220437b496986be 0x25c626485b29103 0x1b6c286847f1101)) (q (w 0x183449049fd9412 0x18344c24b719232 0x18744fc4be59382 0x27bc5cd4bfb8d0a) (w 0x2ffe12985f297fb 0x18a42df8c018d0a 0x30160ff8af09807 0x1732603c7c307c1))) (q (q (w 0x4142844c0993c6 0x303625c84349817 0x14225a4cb490869 0x1b6c3864b5796ae) (w 0xb6c1678274981f 0x12b425a845685b7 0x304e32886a09823 0x1a8a60ac58d0b4d)) (q (w 0x2b4a60bc6410c86 0x306636e8ad389ea 0x306e27b815901e9 0x307608d818105d6) (w 0x1da60a280030ed1 0x307e3ec881b0cc1 0x3052610c56d0a01 0x4ec0b64c238ada)))) (q (q (q (w 0x2cb42d34c2581fa 0x19fc32986a2965b 0xda413587ac984f 0xe001876486d3) (w 0x1cfa3b2c4090a45 0x3c40047ad81f2 0x1aa2614c009001a 0x1ec06c4c2b8b92)) (q (w 0x1c646074c2d8122 0x2f7e0388bde985f 0x23a2618c4b50b55 0x1a82619c22b0b9a) (w 0x58445f4c35892a 0x229420788ae986f 0x30ee32785ca9873 0x30f61e2895912de))) (q (q (w 0x275261fc5770b55 0x3022620c6410dda 0x14bc2874c438c9e 0x25b2623c12f188b) (w 0x25b2624cc2d17be 0x2efa625c15902be 0x3dc0b94bbf82c6 0x313e1748306989b)) (q (w 0x1c54628c3a7181d 0x1e3c40b865e98a7 0x1e3c3f2465f8c82 0x103c29144c18982) (w 0x13bc29785248fcb 0x315638a8ac0902f 0x303a62bc6851581 0x19043754c598e2a)))))))) (q (q (q (q (q (q (q (w 0x317613d86f098b7 0x44a62fc3570ddd 0x1ddc42040038006 0x31861d3870c8227) (w 0x1ae21f0c46b07c1 0x3e42c44c638d0a 0x1e5439c87f901fa 0x13bc62240f98fba)) (q (w 0xc1c36086fa988b 0x1c5438c894298cb 0x276c391894698cf 0xa8c0e24c6798ce) (w 0x11dc2e542a38542 0x31ae08986d498d3 0x17c2636c6850e1d 0x1a1430d8c6f881e))) (q (q (w 0x31ce277851298e3 0x311a63ac3530761 0x12a42194c4789de 0x31e606e800298ef) (w 0xec263dc0370791 0x10d263ec357071a 0x3f42814c7f8976 0x3c00687e09903)) (q (w 0x9f462e4c838012 0x1c44342873098bb 0xf446394c858e1a 0x13bc2978a48990f) (w 0x32263ba816c9493 0x17da645c7d5107d 0x81c0cb4c8d8d0a 0x13bc0978512991f)))) (q (q (q (w 0x2a2e54586d49923 0x58418d4c93876a 0x30a64a08c28992b 0xeca64bc6c70a49) (w 0x19042e54c99871e 0x32763458ac09937 0x327e1bf866b149d 0x328605584cd01a9)) (q (w 0xf2a651c7151441 0xb741e04ca5801e 0x1c8c1cd820717e2 0x1f6440d865c994f) (w 0x1c4418c852a9037 0x32ae34285f29953 0x32b634482570be5 0x3c004800d1055))) (q (q (w 0x2e40694caf9342 0x16a455e84349963 0x31261028c48957b 0x17c23d8c7b10721) (w 0x103c342852b0d86 0x1af43884cb38c36 0x32cc2f88319196b 0x32ce2078685191a)) (q (w 0x32de20881630a4d 0x1c3265cc4ef0a45 0x1b6c38a8c9f14fe 0x32f6277852a9977) (w 0x31ca55fcabf0b55 0x203c1e88777189a 0xec255ec5a9157a 0x5ca626c7710f72))))) (q (q (q (q (w 0x1b7c37e4b7396e6 0x1c8c1c98bf0997f 0x1dcc3e984349983 0x9f413c85cc9987) (w 0xb441c98be8998b 0x1c3a168c72305ba 0xf6c2184be98736 0x32ce30d8cb2998f)) (q (w 0x1f92664c9fb0a45 0x21223f2c52f09de 0x2fd2665c4c509a2 0x327c6078ac1056e) (w 0x333600483fc993f 0x1c24667c6bd0be5 0x334630c871b0d0a 0x1c7c38486bd0be1))) (q (q (w 0x1c6c30c8cd10d0a 0x15fc1b18aaa99a3 0x2bfe57f83b09557 0x143a632c38118c9) (w 0x293a669c4ef0a62 0x1c4c6074cd58e26 0x336624f871099af 0x169a66dc49909c5)) (q (w 0x12dc2d54cdd8aee 0x337e2bf85a6896f 0x4e4670c3ff0a55 0x5cc4f085a899c7) (w 0x14ac36185f499cb 0x149e20d852699cf 0x3292674c57715bd 0x2082652c4090822)))) (q (q (q (w 0x33ae4e7800f001a 0xf2a676cc110b55 0x13bc5074cef823e 0x195c50d83b499e3) (w 0x1c42254a1b86c2 0x170632485c099e7 0x33d6225802d0885 0x1a5a67bc11f0a21)) (q (w 0x303c5608cf9856e 0xfac269844499f7 0x58c2944cfd80f6 0x13dc1e64cff8822) (w 0x2bee3458afa9a03 0x352681c6691411 0x1c2a682c2d30152 0x33a683c68d0752))) (q (q (w 0x19c63f4d098146 0x10b424885a898ff 0xafc64c4d0b8952 0xf5432c85ca9a1b) (w 0x343e23f83fc8cb3 0x9e06b802701a9 0x16a2688c2c30769 0x94c6464d138b26)) (q (w 0x8d268ac635081e 0x18746004d178502 0x17c457a85f29803 0x179c24f841e95eb) (w 0x346e07681969a33 0x16a268eca43107d 0x2d7a68fc1fd0976 0x1b344804b5f83f2)))))) (q (q (q (q (q (w 0x348e366890e9a43 0x241a692c6630ded 0x2a142834d278d9e 0xb4634282d08a0f) (w 0x243a694c6cf1201 0xf5c2184d2b9a42 0x34be29c8a0a9a5b 0x2f52698c64d0bc5)) (q (w 0x126c664404b8096 0x2e9c3784bd58932 0x5542924ba78c9e 0x34ce68e85a89993) (w 0x34d648286091219 0x2dea5f5ca2d17d5 0x12fc3544d378e32 0x1ce03983cc9a73))) (q (q (w 0x1f7a69dc4f70a49 0x1b2c483407780ee 0x304269fc2591a7b 0x8d42d58c230f1a) (w 0x181c483478d87be 0x34f44874d4191fa 0x1ccc3e183e29a87 0x2b9e57386f09a8b)) (q (w 0x351e48386031219 0x349a6a4c09701b1 0x90c2ee4d4b8c32 0x183c4864d4d8cce) (w 0x35461eb8ade9a9f 0x17ca51cc1f91471 0x16a26a9c5f10e3e 0x1c326aac1ed0b22)))) (q (q (q (w 0x16fc2ed4d578752 0x5743ef4d598c26 0x46c3ef4d5b82ae 0x357e29d88fc9abb) (w 0x302a6b0c259176d 0x193c4f94c0b87ae 0x358e1bd8a1693e7 0x354a6b2c2bd0d45)) (q (w 0x1f726b3c6130b7e 0x13bc2864d698f12 0x35b62988a249ad7 0x15046b7c3ed0a19) (w 0x35ce26d86ba9ae3 0x17326bac3d70a11 0x4ac6ae4d778bfa 0x2bc44f886f09abb))) (q (q (w 0xed24f8c57b0caa 0x140a62ec36118ba 0x16fc3644d798ac6 0x322664487a89af7) (w 0x35f628680350a1d 0x5b26bfc1f30b55 0x7fc0b64d818206 0x141e2838b989b07)) (q (w 0x2c1a6c2c68d0e1d 0x14d42d94b0783d6 0xfbc28a4d8789b6 0x183c5974d89825a) (w 0x16e21e3c3c5078e 0x36363958d8b89c2 0x1a3c6c7c40b0be1 0x364e34287089b23))))) (q (q (q (q (w 0x1c3a6cac09b1401 0x2b7c41b4d978d16 0x366e08782f89b33 0x17e26cec295048d) (w 0x322c36a4d9f8d1e 0x14461f685109b43 0x1be26d1c6cb12b9 0x369633886db06f2)) (q (w 0x1bea6d3c5bf155d 0x2a1a6d4c6db0e26 0x1dec0cd4a878216 0x187c36c477b85f2) (w 0x36b620a85229b57 0x1b626d7c1ed0b4d 0x184c36c4db18c32 0x36d638e86d89b67))) (q (q (w 0x14922ddc20f0b75 0x19e26dbc52300ae 0x105c2944db988fe 0x13bc2988db69b77) (w 0x36fe1af89ea9b7b 0x1b626e0c2550be9 0x17726e1c5370e5e 0x27943504dc58cc6)) (q (w 0x19cc12349e58b96 0x372610485b69b8f 0x372e1e2810b0a09 0x281c28a85d50db1) (w 0x198c33483fc940f 0x373e03381709b9b 0x37463848cf90e19 0x36826e9c35d05f1)))) (q (q (q (w 0x29321e3c3c70c1e 0x14aa6d0c4ef0a5e 0x48c2874dd5882e 0x11326ebc4ef0a66) (w 0x2645004dd9898a 0x98613083069bb7 0x370620985bf1b81 0x25326eec64d0df9)) (q (w 0x1afc6db4ddf9b96 0x378e0f883b09bc3 0x2d661e28b5902d9 0x4a46f2c3ed0a29) (w 0x379e279850e8253 0x19ea6ddc1531b75 0x13cc2884de98536 0x37b62df85de9bd7))) (q (q (w 0x1412396c72d06e9 0x126c3874def8fda 0x143435f86f69be3 0x17da6f9c47908f6) (w 0xd845814df5881e 0xb1c25e86a69607 0x37e614c867a9bef 0xbda6fdc4f51b6d)) (q (w 0x18c436c4dfd86be 0x26406c4dff8e4e 0x131435c4e0189b2 0x327e38a8c9e8d73) (w 0x112a701c22d0bc5 0x7e41d84e058816 0x2a9e0938aa69c0f 0x148a704c5910b4d))))))) (q (q (q (q (q (q (w 0x15240944e0b883e 0x35ae1f68d6a8253 0x23e2706c4f50a49 0x1b6c5e94e0f8656) (w 0x177c6ce85da9c23 0x4646f54e138d86 0x198c38a86f68233 0x1c5c5044e158db6)) (q (w 0x386641b86d49c2f 0xc6a149c293048d 0x38763638e1b874e 0x377a70fc32511f1) (w 0x255441b852d145a 0x254430783c70daa 0x377e707887f0d9a 0x256441b86090da9))) (q (q (w 0x17d46e585bf145a 0x14bc2078623129a 0x1b344a88ddf1292 0x25741298e0f10fe) (w 0xc7c48a4ddf8d96 0x23e26efc8f91bbe 0xc7c47c4e219a2a 0x38961af83b09c47)) (q (w 0x23043df896f03ca 0x386c420838b0e2a 0x147c36a87110e12 0x256435e85f70c1a) (w 0x2fec6018c010c3a 0x1b344a888f904a6 0x383c43f8e1f125e 0x25746ef89670d0a)))) (q (q (q (w 0x230671189150d96 0x259c4608e211291 0x1b2c4a8895d1bbe 0x132457d48c18d9a) (w 0x1fea4a4c72108b2 0x26440068009001e 0x149420d8d0092b3 0x28c5294afb8a52)) (q (w 0x150c36c4a538836 0x228453289129a03 0x91a6efc1050216 0x176c1488e1f806e) (w 0x1bdc35e8e218bba 0x388e393866314c2 0x2f9a713c5bf1475 0x7fc55a4be7898e))) (q (q (w 0x9d456d8cbe956b 0x3fc0888742997f 0x38ae30786d49c53 0x24006800f1065) (w 0x47c3a24e2d9122 0x13d4546474589e6 0x1afc38b870c9c5f 0x130c267800c9c63)) (q (w 0x181c30789c69c67 0x38de53f8b7a9c6b 0xa6471cc34704e9 0x33aa71dc6fb0dee) (w 0x3602675c9cf0012 0xd9c5504d8183b6 0x12ec0f585a89c7b 0x8e416b82629c7f))))) (q (q (q (q (w 0x14e42944e4180f2 0x19cc2f04e4382aa 0x389e30b8e269c8b 0x391e15c84a30d2d) (w 0x14726fec22b1bf9 0x31340b64e4987fe 0x2afe25c8abe989b 0x33c2725c3d10bc5)) (q (w 0x1b2c4754cf18a5e 0x393e1eb85ce9c9b 0x1b544784e518456 0x395633f8e369ca7) (w 0xec272bc6cb11e1 0x95c5e34e5983be 0x396e18f88da978f 0x2d4272ec5bf18e1))) (q (q (w 0x14bc2884e5f8486 0x1a145bd4e6189de 0x324c32689de9cc7 0xb1c25f82010d52) (w 0x294e0378a529ccb 0x399e36485ed0a55 0x14a2734c5bf18dd 0x11fc1fd4e6b87fe)) (q (w 0x1c4435f852a9cdb 0x39c635f85249cdf 0x236a739c5770a05 0x12ec2d54e758c46) (w 0x23a43278c329cef 0x17cc24f841c9cf3 0x39f633f86a09cf7 0x37f672d8dfd11b9)))) (q (q (q (w 0x39e273fc3ed0a25 0x28ea73cc8e90c12 0xc9446d4e819cf6 0x38260f38e089d07) (w 0x17d235cc68b0d71 0x236a742c2550826 0x1a1457a4e87865a 0x3a2e2a686d89d13)) (q (w 0x3a36241829b0cf1 0x1bea747c5751861 0x8ac17b8e9186a6 0x30ca749ce5b11ba) (w 0x2f3a619c8e90c12 0xa3c33c4e9585da 0x1b3474388f09d2f 0x3a2630c8e889d33))) (q (q (w 0x394265cc5311971 0x394674388f10c1a 0x395a51ec5bf1479 0x5544724e579d0e) (w 0x239420785291d32 0x395e72b88eb1d32 0x3a6e7438e2b11e1 0x2104729ce871ca5)) (q (w 0x3a7674388f10c1e 0x1d2c17b83531441 0x396c46e822b1d3a 0x395e4778e5711c2) (w 0x23c43658c5711d5 0x395e72b8e9f9d0e 0x3a864f188371d35 0x19343388e550d41)))))) (q (q (q (q (q (w 0x20a417b8353149e 0x3a6c420883d0e96 0x12e47508e5111d2 0x23b474f88ef0c1e) (w 0x237474388f10456 0x238c29c88e71cb6 0x395c29e88e10a66 0xfea527ce9911ca)) (q (w 0x1a1471b4e51806e 0x193461988ef0cd6 0x30ce74388f111da 0x2b6c72ac691178d) (w 0x23b437b86fb1866 0x1e9c40a86cb11d6 0x3a1c47886db1d26 0x238468a88da91db))) (q (q (w 0x2394304860d11de 0x30ce74388f11d32 0x19a633484d50d75 0x2f4c46f835d1bc5) (w 0x29b43db8c0f0716 0x23b444d810305f6 0x396c46e8a4f10ee 0x23a272bc6db0456)) (q (w 0x3a7c4774e939806 0xbec53688371d36 0x23b444d81030456 0x293c43b8e5b11ba) (w 0x23ac52488e29d43 0x3a8447086cb15ca 0x239c0f9816d0272 0x1ea43ba8a851cae)))) (q (q (q (w 0x23b444d810305f6 0x23941158a4f10ee 0x237474388f11d32 0x39d4470489b9cb6) (w 0xbec3a5889b1d3a 0x23b672d88dd0456 0x23a2527c32b11b5 0x278c46d85cf0c2e)) (q (w 0x31cc1e88e53106e 0x293c43b810b11c6 0x239411588ed01ee 0x17ec72d88dd1d32) (w 0x23c472688ef1136 0x14b4287489b9d0e 0x3a7c44d48ed89de 0x300c46d489b91e6))) (q (q (w 0x23ac6198e5391d2 0x3a1c47886d50d96 0x226c6fe8a6d106e 0x1c2c3428e4c9caf) (w 0x236a73ace8711e2 0x23c436588eb1802 0xe5c73a86bd1d0e 0x236a72bce5711be)) (q (w 0x17ec4708e75947a 0x20dc73c86d51d36 0x23943d38a6d102a 0x226c72b88ef1d32) (w 0x3a1c47886cb11d6 0x37f474188de8f4f 0x2ae23d3c89b0f4e 0x238463984b90c1e))))) (q (q (q (q (w 0x239471383ff081e 0x226e74388f11d32 0x18344758e9311dd 0x23c436a86cb0c1e) (w 0x394c4754ab99d0e 0x183c303860d11de 0x23ca729ce8711e2 0x1c8c38a88df1bfa)) (q (w 0x236c55c88410e96 0x226c47547a78f4e 0x278c4798e790d96 0x238c41f87d5106e) (w 0x1d2c17d80f716da 0x23c446d8ab91082 0x396c46e822b1d0e 0x1c4244dc8ef11ce))) (q (q (w 0xffc33f852b0622 0xf44326842d0d42 0x226c36d8c730dfa 0x20f4414883f0faa) (w 0x13bc07b82f706a6 0x3a644728b6d11c6 0x2ae4420874b05f6 0x396c46e822b11b6)) (q (w 0x1e9c47388ef0972 0x2db4471852d1ca6 0x236c55c88410e96 0x396c46e8e9911ca) (w 0x1e9c52788768f4f 0x30cc73a88e88f4f 0x20dc47586d50bf6 0x238c5b68a6d0d96)))) (q (q (q (w 0x238429e852f10ee 0x23c474c88e50f4e 0x143c72d88dd1d0e 0x1e9e74c88e509de) (w 0x30cc4708a3d11d1 0x20dc36a8ab90bf6 0x2db43658a6d11d6 0x3a1c4788e9911ca)) (q (w 0x238244dce5b11ba 0x3a644728ab90fca 0xbec07b87a691bf 0x8ac46f88410e96) (w 0x226c4718e5b11ba 0x8ae74388f11c9a 0x8ae115832b10ed 0x1e9e10d84dd1859))) (q (q (w 0x21fa115c22b11b5 0x120c6f448779c1e 0x226e6e5887690ff 0x398a46dc7191b49) (w 0x14bc6b548dd8e2a 0x4662a4811891bf 0x294a470c72112e1 0x185c51e48e382be)) (q (w 0x239e305893091cb 0x1b62474c1e91a19 0x118c4a448eb8e52 0x23be38b89fc88c7) (w 0x2aaa478c641183d 0x2d6443b48f383f2 0x25261628a1a9263 0x22604480050115))))))))) (q (q (q (q (q (q (q (q (w 0x22e276845909d5 0x388a275c54311d5 0x20c43744ed8c4a 0x1d44b64971921e) (w 0x15d422b49fd921e 0x4043d64a1b8ada 0x3a340d841018456 0xbea51ec6ff0f5b)) (q (w 0x8ac6a24a4f8466 0x2aae38b8ac094a7 0x299255cc7211b15 0x11fc37f4b598dba) (w 0x14147148a1a96db 0x2b9a584c22b1612 0x272260fc4b90c9e 0x34363668c338d9e))) (q (q (w 0x1b224ddc9bb1905 0x15042d94c838db6 0x1ffc2cd4d4589b6 0x4c4677459b8f22) (w 0x35ae21c850e99df 0x14aa6c5ccef0a26 0x15cc2804da589ea 0x160458e85009b97)) (q (w 0x260258ec9ef145a 0x254e4a989bd0c1a 0x1c426f4c6910bed 0x200c28e4dfd8d22) (w 0x383e36689b29007 0x2262711c6cd1331 0x21520fbc85703ee 0x7860fb81e103d6)))) (q (q (q (w 0x7de2fc86471771 0x143242ac4d50b71 0xe6c3864bb98a5a 0x1a9c13e88f09c53) (w 0x7ec68848f18d42 0xad414b8e389a23 0x74452e81a90356 0x38e62078bba94bb)) (q (w 0x220e7c20f039d 0x3142726c4d70996 0x19c437b4e538e2e 0x1b0c2894e579102) (w 0x5040f281709cb7 0x16a423685a69cc7 0x39e639386d89ceb 0x1cca23ac22b08e9))) (q (q (w 0x8ac39b47338456 0x1d0e11587428e6f 0x1cfa39cc22b0e71 0x8ac3cb473f8456) (w 0x1e6611587988f2f 0x1cf23c9c22b0f25 0x8ac3b1473d8456 0x9ae115826a8ec7)) (q (w 0x1daa3b4c22b0ed1 0x8ac1b4476b8456 0x3e611580f886d3 0x31e2001c22b0005) (w 0x12a43b5422b8456 0x3a0e08e87de98f3 0x3a1e44a85331349 0x3a1c298854b110d))))) (q (q (q (q (w 0x3a4e3ca87f89d0f 0x70a523ca4705ed 0x2672021c1c10086 0x369e4ba899b1b4e) (w 0x702734c6151cd1 0x1daa06ec0dd01be 0x23fa161c4c10586 0xcac4874e99865a)) (q (w 0x94c30b85f29d37 0x39c2b54e9d8b7e 0x260c25c89d89d3f 0xa5414486b49d43) (w 0x1ac399874e9d47 0x3a9625c86a68e9f 0x3a9e2c5856d1659 0x3c004800d1069))) (q (q (w 0x1d0c22b4835935e 0x12a4200842c9d53 0x337e0fc8cde9d57 0x1492756c2190781) (w 0x6c2757c4f702b6 0x2892758c29b0532 0x1fd42c24eb382aa 0x107c29445858f1e)) (q (w 0x844fb4eb595f6 0xe124fbc2f705f2 0x17d275bc26d04e6 0x1f7275cc2550836) (w 0x1c4275dc58f0b16 0xd746cd4ebd94fe 0xf4e1e98ea89d7f 0x1112760c5771b5d)))) (q (q (q (w 0x11161f785150052 0x2f6a761c1310a25 0x13420e4ec598de 0x19243238bfe9d8f) (w 0x3b2630885f297ff 0x3b2e2f980590be1 0x3b366de84ef1c15 0x274a767c6570ed5)) (q (w 0x13bc3644ed18d96 0x3b4e17486490c96 0x3b1276ac6fd13ad 0x176a762c6470c92) (w 0xf2a70fc5dd1c3e 0xf2a76bc03501ce 0x84c0bd8121022a 0x14dc2a6841c9db3))) (q (q (w 0x2ee62778bb89db7 0x274a76ec4ef1af9 0xd7c76a4edf8d9a 0x3b56322864b06a6) (w 0x3b86323864b0e21 0xa1613f82850b99 0x3b8e323864b0e11 0x3b961aa835b0f31)) (q (w 0x1daa705cdb71c15 0x7fc1d94ee786c2 0x3bae2b986ea9dd3 0x53c29443e187c2) (w 0x208e3cc88229ddb 0x242a777c059083d 0x8b417f4ef1865a 0x3bd608587469de7)))))) (q (q (q (q (q (w 0x3bde32986510ed5 0x107a5b9cb730769 0x42c59e4ef980a6 0x191c3258b629df7) (w 0x3bf6019824696c7 0x10ca77fc35305f1 0x345c2e54f019916 0x3bc47684d178b9e)) (q (w 0x8ae011822a9da3 0x2714485861d17fd 0x16d24e7c9cf1da2 0x55c3f84f038a5a) (w 0x16aa3f8c4f305de 0x31a625883d518d2 0x19403087370f39 0x14d42da4f058592))) (q (q (w 0x320664087689e0f 0x1bf2784c4dd0b69 0x7cc4a088b306f6 0x22ce322864b03fe) (w 0x169c2d4856f1821 0x4f40a187429e17 0x3c3e1ac86ec9e1b 0x2712788c5c905ed)) (q (w 0x2ffe2fd860317fe 0x3b8276fcef11dbd 0x2ffc4e94f138716 0x3c5648589cf1de2) (w 0x275c4d787171dc5 0x191c3258b7e9e2f 0xd7c18f89269e33 0x1b5442087bf0762)))) (q (q (q (w 0x3c644a088d303ca 0x242c448864b17a6 0x3bc44e98f17135e 0x3b1278dcf131e2a) (w 0xb141d74ec58c46 0x271278fc3611e3b 0x191c2fd860318de 0x192677889d30c92)) (q (w 0x3c86353827d0d41 0x25fc7628ed11389 0x25040ff85a90972 0x1b5441f8a431a6e) (w 0x3c6c4e7890b0c8e 0xe2c4488ef113a6 0x2d8a4e2c9d71e2a 0x277c1d84b638e32))) (q (q (w 0x3c6c322864b03fe 0x1efc4e289d71122 0x2d8c4eb46459082 0x274c36a86451282) (w 0x274a322cf151de2 0x25024e2cef117b6 0x337477081ff072e 0x38960ff8e249d8b)) (q (w 0x38944a083970e21 0x3b144c88ed3124e 0x191c3258f13138a 0x290c42087bf0c8a) (w 0x3c6c44886d5107e 0x2f6a322cef113a6 0x1926307897f0c92 0x19124bfc57f16c1))))) (q (q (q (q (w 0x11dc35046459e2a 0x2d8618f890a938b 0x1daa5edc5750b55 0xd6c1aa8ec58582) (w 0xec41d985931da3 0xe9c6bc838b11a6 0x2d84493810b0e22 0x258c31f86470c96)) (q (w 0x28b442087bf0c8a 0x290c0ff8e8f106e 0x274c44886d5107e 0x250231fc9cf1de2) (w 0x3c5c31f864596c6 0x3b4c4d0463f93ae 0x18fe31f89911dbe 0x192c76a8b310761))) (q (q (w 0x21043df86450c8e 0x22cc77889d30daa 0x3c5c31f89271122 0x3bc44e9864913ae) (w 0x1244216463f939e 0x19261e886458916 0x22ce7788a8b13a5 0xec40f28f1911a5)) (q (w 0xe2c4a0835f1166 0x249c7718ee10e4a 0x18fc44889af16c2 0x1c441cb87309123) (w 0x1a64323864b0e12 0x18fc448859f0dce 0x242c5ff8ef1139e 0x18fe77889d3139e)))) (q (q (q (w 0x2e4a323c2b103a9 0xcac485464b825a 0x9e417b463f8c7e 0x12de2bd84b69123) (w 0x3afa459c8fb0da9 0x44439c48d38e96 0x125424586a691f7 0x249e38b8c0e9217)) (q (w 0x31924a0ce1b1131 0x1fe42c349638e56 0x1d5403547958f2a 0x1fe67868a1a8eab) (w 0x1f7a4c8c6a11399 0x394c48f49a1848a 0x161a4d7c8bd125a 0xddc5f8445588aa))) (q (q (w 0x8c417f4587994e 0x394c46249cf86b6 0x186c26d844293a7 0x2d861ab86ec93af) (w 0x32325b1c2590be9 0x28c02d4b938c36 0x18443428bec97ff 0x1146228845498cb)) (q (w 0xbda22ac63f14fd 0xe3c3c94a7f86b2 0x11cc5294ca7871a 0x3bca6bcc5030a0a) (w 0xbc1494ed386a6 0x30ba76ac5e10527 0x3b7e49d8c2f872e 0x3b8638c87171271))))))) (q (q (q (q (q (q (w 0x3b262df86851d91 0x3b8e1f187c70f15 0x2aaa778cec91399 0x18442ed4ef38d22) (w 0x248c76489289e27 0x3bc44e14f159242 0x16fc7894ef19372 0xe4e31f83929e27)) (q (w 0x2b6a13ac63f04e9 0x18fc5994adb8c7e 0x2b0e31f8ac29667 0x2bca1b5c63f06d5) (w 0x18fc1b64af38c7e 0x2b1631f8ac486db 0x225fac63f17e9 0x18fc16d40098c7e))) (q (q (w 0x3631f800c85b7 0x32ea007c63f001d 0x18fc64f4cbb8c7e 0x330631f8cc0993f) (w 0xb42666c63f1999 0x18fc65242d18c7e 0x38ee31f8e3a994b 0x38ca71bc63f1c6d)) (q (w 0x18fc65f4e338c7e 0x393631f8e4c997f 0x3af252ec63f14b9 0x18fc5904ebd8c7e) (w 0x2c8600488428c7f 0x1bf42418eb10cf1 0xe0436d81b11946 0x3c00688309e2f)))) (q (q (q (w 0x188c2214f198012 0x3c8e30e8c8c9e37 0x2c86007800d1641 0x3c9611d86670bb9) (w 0x18a411d86670bc5 0x2400787de9e4f 0x36161d48d849e53 0x1bc2795c4550e19)) (q (w 0x185c6f64f2d86be 0xd541ad87969bdb 0x3cc61b1889c9e5f 0x3cce444810b123d) (w 0x3cd6449810b1251 0x2c2c439810f10f5 0x37f61d48dfc9617 0x1bfa79bc67f0e1d))) (q (q (w 0x299c44e4f3995b6 0x9d41d48bd694cf 0xd5e1ab88b297af 0x37b279dc64f0ba1) (w 0xb2c0674f3d847a 0x6a40d881cd15b6 0x2a406741cd8122 0x1c5c56d8a209e7f)) (q (w 0x3d061ec85049443 0x9d27a1c05f02e1 0x98c7a2c2cd05b2 0x60c13a4f478c6a) (w 0x2b6c0d881ab012e 0x3d261c7876a8357 0x3d2e4888e531175 0xe761d1839d04e9))))) (q (q (q (q (w 0x3ce21d1c66b1411 0xe8a79cc6ab0d1a 0x3400843a38e2a 0x1bfa7a6c009001e) (w 0x1b043864f4f8522 0x29760c08a5c9ea3 0x111a7a9cac50df5 0x4ac4194f5588f6)) (q (w 0x210a7abc8730236 0x19fc6fb4f5985de 0x3d767798a209eb7 0x187434282d90d65) (w 0x3ca60068f289ebf 0x28ea7b0c3d90861 0x9d27b1c8310c46 0x51c52e4f6586a2))) (q (q (w 0xf4e1ec83d2828f 0xf6607e81090e85 0x29761e78f630fc5 0x9d27b1c4c90b71) (w 0x22327b3c39d0e76 0x11b42164f698d96 0x5740ab896c88db 0x39ee73d85f49ed7)) (q (w 0x3db645b81051129 0xe27b7c6cf1061 0x3dce2f18f7190fe 0x74a7bacb350d4d) (w 0x1ca437d4f779c8e 0x3dee13b876a9ef3 0x24aa7bec23b16a1 0x3dfe366832d063e)))) (q (q (q (w 0x2122344c6890be5 0x333a7c0c4cb09ae 0x93c3118dfd0d22 0x39de1008e76999f) (w 0x22dc7b681f116d1 0xb1c4374f6d912a 0x3e163958d249f07 0x3db27c3c67104e9)) (q (w 0x2dea7b6c8b70af2 0x1ce475d4f898e2e 0x3e363df882e9f17 0x177c2ee80351cd9) (w 0x3b3e32a8ece9cdb 0x3e3e354848d0d45 0x21227c8c7771cc5 0x6c2824f939676))) (q (q (w 0x3e5e1be83069f2b 0x21247ccc6950e21 0x5c27cdc6c71676 0xfec5614cc39986) (w 0x3e7e15b8ada9f3b 0x21227d0c68f1555 0x19c42d4fa38d1e 0x3e960ec821b02e2)) (q (w 0x27aa744c5bf1d11 0xcac42788950e96 0xd7c39089d91736 0x3dfc36689dd137e) (w 0x3ea678684569f4f 0x34c27d3c71d1f4d 0x21ba698caad07a2 0x1a3c20e4fab83f6)))))) (q (q (q (q (q (w 0x34347138e9d00ae 0x391c3884fad8a2e 0xfc42f14faf83aa 0x98a7d8c62f047e) (w 0x9d45f7c23b17de 0x1a4418d8ec705da 0x94c74e87050d1e 0x343471385bf0c2e)) (q (w 0x3eb67d385171f5a 0x193446b8fb11ed5 0x213c0b68aad03ca 0xbe43d4874b0eea) (w 0x42c1af86cd0272 0xfa42234fb39efe 0x27f402980b1001a 0x333c7b340b192da))) (q (q (w 0x2bcc25086730846 0x1fc1f88fb1088e 0x75431780b1000a 0xe9c0e88181030a) (w 0x133c42440b18412 0x7440c280b10986 0x2e2a058c3a70412 0x235c579c14103ca)) (q (w 0x22dc7d68fb30162 0x22540858a9b0b06 0xd7c7d385170656 0x2c67bf86cd13ba) (w 0x3ec2667c4051d51 0x3aa611f83f11ee2 0x2252058c71d0161 0x27745888f718656)))) (q (q (q (w 0x1b3405889b31efe 0x3e9e36789aa8163 0x3afa6d7c5911b5d 0x3eb65728a7594ea) (w 0x1a9a058c32d0161 0x1daa7d9c4a7057a 0x25127dac5810ae6 0x1b340588fb7864a)) (q (w 0x7f425f85aa8163 0x15e40f98a2e9f73 0xcb40584a2f95ca 0x3dc63668f708163) (w 0x329a39dc3a10e75 0xb1c5b94fbb8e72 0x16da5b9c1fb00ce 0x3ef60b384250ab6))) (q (q (w 0x3efe0b68ef50edd 0x31827dec2091f79 0x133c4248fc18dc2 0x3ef42dc89830986) (w 0x22dc57988d70412 0x13f44d98a9b0b06 0x27741af80b10a2e 0x1b344a28f710216)) (q (w 0x25147b88b111efe 0x2c636689dd1efe 0x2c27dec4d10d75 0x5b2058c32d064a) (w 0xf5c6f74fc383ca 0x3f160a08b8a9bdf 0x6a27e3ca6d1d7d 0x18844e34fc9830a))))) (q (q (q (q (w 0x1c5c4d94fcb8c66 0x2c227e6c6cd0162 0x2c267558b39080a 0x1412755c4bf0d4d) (w 0x28b417d8d79004a 0xb1c1d94d7994da 0x37027e8c2011f9f 0x15d45664dc18c5e)) (q (w 0x35e428285030002 0xd6c11b4d79945a 0x9d27e9c2f905f6 0x3f427eac2d70596) (w 0x3f5e25f82011452 0x3ea27ecc6e71439 0x10b421884b300ca 0xf4c28287eb0fa6))) (q (q (w 0xd540bf43d3827a 0xf7c3a180e305f2 0x29b451687790a0a 0x2da40cc876f1436) (w 0x59c4b58f6d02da 0x3e2a071c1ff0216 0x1d2c4028a4f1d1e 0x1fe20bfc7ef145a)) (q (w 0xf7e282850307be 0x163c7bf851b01c5 0x16447ec8f710b16 0x38e36680b11f9a) (w 0x1dac28dc2c10d51 0xbe459283550b92 0x20a4282810b139e 0x15d42d08a6d145a)))) (q (q (q (w 0x5b45b4876f0ee6 0x42c4b580e30286 0x7fc2c5858f1efe 0x1c544ec8fd91ee2) (w 0x38e36680b11f9a 0x20a4478867f16fd 0x2da43b985750b42 0x42c4b586e702da)) (q (w 0x7fc2c5858f1efe 0x164446b8fd91ee2 0x3f3438a89d90db6 0x1de607186cd0162) (w 0x140c00c8b650fdd 0x23c475d85a10e72 0x201441281731d1e 0x2c43738d790ede))) (q (q (w 0x162c2c78f7f0216 0x14641e98b7f0cfe 0x38c3bc813d0286 0x235c36d871513b2) (w 0x16442c7858b03fe 0x25ac0588fd91f9a 0x3dfc7b8810b0d9a 0xf4e16283b481c7)) (q (w 0x201452787f90b4d 0xf7c3f78a2d0e96 0x276228cc1ff0216 0x1de636680b10e2a) (w 0xffc2538f1b1305 0x14742d483d107ae 0x28b44f6880f0a0a 0x34343b7876d0eee)))))))) (q (q (q (q (q (q (q (w 0x145c2cf855902da 0x1e5a2acc4fd02ce 0x1cfc1aa85c90a36 0x293c17c8b250a0a) (w 0x1d2c5168829139e 0x16a440788051012 0x7fc0858519095a 0x1de42ac8143027a)) (q (w 0x42c366896b03fe 0x3dc47e680e31efe 0x146636680b11fb2 0x1db471389ed1c91) (w 0x42c0ff816d1a1a 0x26fc3738a1d0a37 0x3c3400c8b248ef3 0x20140b985a91822))) (q (q (w 0x1fbc51687770e96 0x1fe60858ea712d6 0x1a3c363866f1f25 0x185c74e8e1b0bb6) (w 0xf4468682530b7e 0x1c544ec87f90a0a 0x28bc45b810b03fe 0x50446b8139137e)) (q (w 0x14647db87798ef2 0x3dfc7b880e31f9a 0x2122071c6cd0162 0x121c22b45198cea) (w 0x28761638d388ff3 0x2d9634883a916f5 0x6c25bdc68f1d39 0x355c56d4d3986a6)))) (q (q (q (w 0x303a6abc6db0df6 0x394c0584d7988aa 0x2952724c6cd1366 0x1dbc53682f906a6) (w 0x50478dc1e502da 0x2c47248f6d91ae 0x26cc7bf8f710216 0x31440584e498d9a)) (q (w 0x16442ac4f8b81c6 0x7fc7c588d70282 0x3dfc7b8810b1c92 0x164428d4f8b8d9a) (w 0x314446b451b8282 0x26fc724851b1f27 0x38c05886cd1f16 0x3e4a058cf7f1ee2))) (q (q (w 0x12ec21940e38b22 0x1e5625987949c93 0x1bea7b8c1411f85 0x19ac5fa4f8b95b6) (w 0x1b6c6838adb0df2 0x1a8459a85a89a0f 0x3ea646d8392966b 0x3a2a7dbc61f1d15)) (q (w 0xcb43d54e8b8c56 0x171e2e385049f87 0x91a108c2111175 0x2bc13a4fcd8522) (w 0x3f661168dec815f 0x3f6e4df860b13b1 0x3f761f882450bbd 0x26a269bc6911a6d))))) (q (q (q (q (w 0x17ca7efc9b10c12 0x8fc6f64fe18d22 0xc944874fe387e2 0x235a7f3cfc31fcb) (w 0xe4c69b4fe98282 0x1f8a1b6c36d06f2 0xde60078009001a 0xbfa1c9c6cd1fcd)) (q (w 0x180c4db4b47968e 0x19ac7af4d37937a 0x9d431f8fe09ebf 0x2b561f48ad49fc3) (w 0xe4c7f3c6cd1289 0x10f45c943939f86 0x237471b8af7061e 0xa2c3594feb8d0a))) (q (q (w 0xb4c5d94fed8cd6 0x363e3438d8e9767 0x38da74ace9504e9 0x3fbe56d83830d1a) (w 0x17727f8c1f11155 0x349a144ce1f0512 0x18c439386d91fd6 0x155a7f5c90f11fa)) (q (w 0x352c36c8ff3865e 0x109428b84fd0b3e 0x3dc47a54d4b8e4e 0x1b9c1c987ef0eee) (w 0x21e41eb810b0a0a 0x23d46a58903065e 0x352c27689049a97 0x342276c90f1fd6)))) (q (q (q (w 0x1a4456d4d4b898e 0x1a4471b4f4b9c6e 0x3d2e1c18f4a9c6f 0x20ec6bb4feb8df6) (w 0x35de36d8fea9077 0x314445d4feb9a4e 0x3fac7d6889c9feb 0x3edc6934fad8726)) (q (w 0x3eb647e8fad1206 0x36406882ab05cd 0x3eb63898fac9fd7 0x3a527c3c6df1f0d) (w 0x3a5637e8671073a 0x2b6a7d6cfad11e9 0x355445d86fb16ca 0xf5c5844b658db6))) (q (q (w 0x201451684b90c16 0x3e2a584c8071576 0x2c244828d670d22 0x1b6c47c890916ca) (w 0xe4c25c8a39113a 0x2202584c90d1a4e 0x3e1c37f4b6588f6 0xe126b3cadb0df6)) (q (w 0x9b471b4f87868e 0x3bcc71d4e379442 0x240c36d8cd71f17 0x1bda584cb091a4e) (w 0xcbc43c4b6596ca 0x9d433a86fe9fef 0x3d3c5a84ff995b6 0x39340134f4f8ce2)))))) (q (q (q (q (q (w 0x3fee14885e09c9b 0x2c227fec2c11e5d 0x7e444f4b098e26 0x3eb458488f49fff) (w 0x6241a844ed89da 0x9d422a884905da 0x2b6c37e86710cde 0x2dfa584c6db1caa)) (q (w 0x5347d74fad8d1e 0x394c4d95001874e 0x80451483b4a007 0x4016276890e9453) (w 0x295475b8e3b0e19 0x27ea803c7170db6 0x159c27d50098d1e 0x2b841a880f381e6))) (q (q (w 0x14d471c435185da 0x38e62998eb28acf 0x3272759c52d1db9 0x1c947144c9d8e2e) (w 0x19a639586689c53 0x294a6c7c61b1b1d 0x14c47664a53878a 0x3aa603f8ea89d9b)) (q (w 0x2b3276ec7151fdd 0x1c5479c4acd878a 0x3b3e3208ece9e73 0x161a77bc6411ded) (w 0x17f441d45878736 0x3e6e3608f9a9077 0x161a08ac115028d 0xea47cd41478e46)))) (q (q (q (w 0x3a5656d8e948b0f 0x13b20e6c2050399 0x3e2c60744ed8646 0x28b456685049f17) (w 0x2b363b785750026 0x9d2276c32d09d9 0x3a5435e86df1efa 0x7ec03381728dbf)) (q (w 0x3fbe16686ba9f37 0x3e4a805c3531ef1 0x1c54651835315e6 0x235a7c9c4ed0726) (w 0x1bec1a98af31aae 0x13b40718a2f116e 0xf7a579c6db0726 0x163c09e814302fe))) (q (q (w 0x1dac16086a482ff 0x1dcc2ba85a11052 0x19fc0bf816d16d2 0x7fc753858f16fe) (w 0x3f821efc35506b6 0xbb46c88b3b0a32 0x156228cc6c50d8e 0x3dac7f189bf07be)) (q (w 0x193428c8e1b0272 0x1b6c0ff85fb0dfa 0x2744129896b0162 0xe4c1ae88b706a6) (w 0x15644df43df89da 0x7fc28d81410b22 0x19bc34a88489aaf 0x75c0c286fd1d2a))))) (q (q (q (q (w 0x403636d8b7f074e 0x3dac0b68acd16d1 0x2dfc723900d0272 0x17f44df87790b1e) (w 0xd741ef88b71392 0x1b6c0ff8ea706a6 0x274421280b115e6 0xe4c4ec8d5711ae)) (q (w 0x146470d43df89da 0x156445b81390dfa 0x7fc05885fb145e 0x94c6ab88d70db6) (w 0x1466276839313a2 0x5fe0ff817f1f7d 0xe0c70d86c51fc1 0x146445b813906e6))) (q (q (w 0x17ec0bf8a2f0ab2 0x235c4b580b103fe 0xe4c4e882531aae 0xbbc4a0417f89da) (w 0xf2c7b58a391612 0x3f8c6e0869f0816 0x5fc4df8aa51c4e 0x2c40ff85fb04a6)) (q (w 0xe4c6ab88d713a2 0x2447b5417f89da 0x22dc10281d5019e 0x25c44378a391c8e) (w 0xaf4163869f16fe 0xe9c1ef817f154a 0x276436d8d5711ae 0x27440ff80b11f26)))) (q (q (q (w 0x22544d984ed0726 0x400c7b6417f89da 0x40140bf859f0726 0x5fe276892b112a) (w 0x22da1b9c6c10635 0x26fc51c8e550dbe 0x23744ec860b0972 0x27621efc3a70bf6)) (q (w 0xf7c4e4860518a6 0x27441c980b11256 0x5fc4c190051366 0x401a1efce5309da) (w 0x146c72a89b31442 0x2cf436789bf1392 0x235c7b8876f145a 0x2c42fd83ab07be))) (q (q (w 0x260c4e88393200a 0x13b4495889502fe 0x243a058d0050656 0x2f747b3417f89da) (w 0x130c0044393873a 0x1a3c5f343df899e 0x146e0f8816c8a33 0x2c60bf831f0161)) (q (w 0x7422acc8230d05 0x41444e46df830a 0x7e40ff88728ef3 0x25061d48f989047) (w 0x2bd2510c0ab1a95 0x28be2df86130d1e 0x16e23bcc77910f1 0xcac0bf4a398412))))))) (q (q (q (q (q (q (w 0x2c4495810b112a 0x2c60bf831f09da 0xb140bfc2c10f31 0x23f4306890489db) (w 0x2b366a788fc954b 0x11543358fed0df1 0x1b6c38a88dd0d0a 0x10dc23c83fa8cd7)) (q (w 0x2c636680b0886f 0x1c5446e8f5f08a9 0x3d141388fe095e7 0x24842ff89229613) (w 0x296652c89aa97bb 0x22325f3c11302d9 0x22b26a5c88b0bfe 0x17fc4bd4d4f8bfe))) (q (q (w 0x181c4db4d578c1a 0x34da6e0cd5712f2 0x1af437d4d3792ca 0x3d161768fe09d4f) (w 0x180c4914f5f8d8a 0xd544fb4f679252 0x180c4bd4f6d84ca 0x151c36c4f939302)) (q (w 0x243a7dfc90f1f33 0x23fa7f6c66b0c32 0xbea7dfcfbf0162 0x243a644c13d1912) (w 0x3fd27dfcfbf0e26 0x400e40787771ee2 0x1c4c8018d551fe9 0x23f44868ff58972)))) (q (q (q (w 0x3efe7f68fbf121e 0x243c47f84eb1205 0x23f27dfc0b11f7e 0x243c486861f1fea) (w 0xa465888589feb 0x37cc24182e7000a 0xa640998b7308b2 0x402c44084f31d6e)) (q (w 0x385c4778a551c6e 0x23f445186db1ca6 0x243430f85430e52 0x2c448788ff1206) (w 0x3fb47df8ff50756 0x295636e888091df 0x2b82477c8ef10f1 0x132c2da4e3789e2))) (q (q (w 0x9d471b8f289f7f 0x1c4c37b8f4f0cde 0x184c36d8e55145e 0x16fc058890f11fe) (w 0x3dd42d448ef91de 0x379e08e8de69c6f 0x104c0ae807117fd 0x27840b64f4f84b2)) (q (w 0x16440a085a91eeb 0x23be47787aa9fdb 0x14521b6c36d142d 0x285e1fc87a30066) (w 0x3822477c8ef121d 0x5ca4f0cf7113c2 0x21445044c6b98d6 0x95c13a48518db6))))) (q (q (q (q (w 0xec47fe83b29feb 0x23be36688ee9ffb 0x400e048812d0361 0x2aba802c0ab03a9) (w 0x1782803c5bf0c2a 0x143a805c66f07e6 0x2ca4806cd7d0266 0x2652807c6dd09e2)) (q (w 0x22da808c0b1065a 0x2cec7d150139ba6 0x161a7d1c6750e22 0x1cfc11989bf2016) (w 0x3e8c13a829f1e5e 0xbe4116835d116e 0x1b1c17686fd05f6 0x274418d83730d8a))) (q (q (w 0x235c1d3894512d6 0x4e40a0813d0286 0x37f413a458784a6 0xbb436383731f46) (w 0x188c75050158636 0x27a41ff8a3b0c3a 0x22dc80a88d71aaa 0x1b1437e82f906ba)) (q (w 0x27b4129831b06e6 0x5b43bb880f0eda 0x3042750c94503fe 0x35540e087990aca) (w 0x235c160859113c2 0xd5457983a713b2 0xe2c6268ee906b6 0x1db43c0896b13a2)))) (q (q (q (w 0x1ddc40787750f7a 0x7320e0c1ff02da 0x12e443789830106 0x8147c141cd897e) (w 0x3a5433f87ad0d4a 0x4b40e68dfd0e22 0x193457989d90db6 0x9ac3d841cd9ed6)) (q (w 0x20a40e6901284d7 0x7360ff816d0ee6 0x111c13183e71d2d 0x389c11680830c46) (w 0xffc17d886f1306 0x27a425384bf0972 0x27640e688d71aaa 0x3a8436d8af30dfa))) (q (q (w 0x1ddc4f6880f0382 0x7fc2c3816d0eda 0x4044129832d128a 0xaa413a41c191de) (w 0x70677f81c0839b 0x98c80786230ab9 0x19d414a828f1092 0x4032154c2531f46)) (q (w 0xa4413186230aba 0xaa437e83830516 0xbb417782750d1e 0x37f438886c50d8e) (w 0x4e436d83a71c36 0x5cc0b688d700ba 0xcb44a281ff1ee2 0x145c0e087a90eea)))))) (q (q (q (q (q (w 0x706477901104a6 0x23bc0e0832d1365 0x704196892a8383 0x394c46b41c191de) (w 0x161e19681410553 0xaa23d8c2531d01 0x24ac4a285871e36 0xc9447781c1065a)) (q (w 0xa3c13141c191de 0x1e8a2c3c2950553 0x28ea4f0c5bf047e 0x173a740c3cf0796) (w 0x1c5c7c54e978036 0x1b340e04ea18db6 0x1154176831a8383 0x1b3419688949dff))) (q (q (w 0x11320e0c8ef0382 0x47442148ef89ba 0x2e0e08e8b829e37 0x25627c1c11d12d9) (w 0x9e41da4f8b8996 0x3e6213cc35b05fe 0x15046f2461f8c3e 0x3e8e081889c9bcb)) (q (w 0x3632806c20f1b19 0x3c1e44d8d8436 0x403e1fc83f3001a 0x333400783cd0a25) (w 0x22ca808c00d0012 0xf54667501383fe 0x279a667c4350866 0x34ca202c061080a)))) (q (q (q (w 0x24aa4f3ce2b0972 0x50c2024d338d9a 0x40560fd8dce880b 0x383a80bc3d11935) (w 0x1b3445b50199d42 0x40761628ca6a037 0xcfa80fcadb1bb9 0x3a810ce1b04a6)) (q (w 0x1b344ca5023830e 0x409e38a8c56a04b 0x406a538cedd14e1 0x3eb4808501b8206) (w 0x14547b5864b07ea 0x407c2e54fada042 0x389c2fc89bf0d22 0x5c4214890f04a6))) (q (q (w 0x20141ff877713c6 0x16446aa8b8d101e 0x7fc7d688d70282 0x1b344ec89450972) (w 0x1b0c3638d630db6 0x14541e8850f09e2 0x167c28b84250aba 0x70480c901b01ee)) (q (w 0x1bf42c386788853 0x10e41f38de915b6 0x1b6c289850f1cfe 0x144c287843f0c46) (w 0x161e1f38512887f 0x6c40d781c702c9 0x1a4404d831b15b6 0x104c1e588490e0a))))) (q (q (q (q (w 0x13c451d8d910be6 0x10fc36386c309e6 0x243c6bb82530c46 0x10a44c180f70a2e) (w 0x5960e0901b0d9a 0x10a65e7867504e9 0x59605881652049 0x1b3445b87151aed)) (q (w 0x5960b281c10206 0x1c4c1968d771f45 0x30120b2c1650382 0x34ca0e0ce2b1a3a) (w 0x10fe0b28b9702ca 0x22520d5c2050355 0x10fc559843f0d9a 0x2f3e1638858887f))) (q (q (w 0x32699c0a301a1 0x14326aac4790936 0xbbc18d4fa387fa 0x4360868a4e9f5b) (w 0x2e2a00fc01f046d 0x19c4c150198206 0x3e1c6d4501b90de 0x1b6c1d48e3a9f0f)) (q (w 0x3e663188f98a03f 0x360a5a3cb4702e5 0x360e1ae81031712 0x144a810c6bf0a19) (w 0x373a77ec5e11dfa 0x35f47d1502583de 0x3e4e71a8f929f47 0x40a62a084c30b65)))) (q (q (q (w 0x3f82815c0e50265 0x323c0d7502d8c2e 0x37cc35f8fa2991f 0x150c5034fa396ca) (w 0x1bec2ea9020940f 0x17562a184eb0dfe 0x12c4817c57d0b55 0xb4e1698274a063)) (q (w 0x40ce1f685490a19 0x40ba810d0210df5 0x2f7c3ef502f896a 0x16225efc205185a) (w 0x95c6f44c2d9d26 0x1eb63d686fc9bd3 0x3a4e26984c71e51 0x113281ac8dd1385))) (q (q (w 0xfb42a480850c5e 0x19043218990a06f 0x1c6638c8be89323 0x10cc216801b07c9) (w 0x2fa668e86d487cb 0x3812046c08d0361 0xd744594d1d898e 0x1a8423b8c2c9c0b)) (q (w 0x41c07d8742a073 0x341e38a8d06a077 0x20fc52190390b55 0x111a81cc83d1052) (w 0x3a5a81ec62f07da 0x2aba119cb810466 0x6c2e84e978c5e 0x11e42ed503f8032)))))))))) (q (q (q (q (q (q (w 0x180c449504188f6 0x18344995043911a 0x180c45a50459276 0x181c4995047915e) (w 0x241e65049927a 0x248c3038918a097 0x22343038882a09b 0x41460738132a09f)) (q (w 0x414e4a186091275 0x23da77ecffb1df9 0x49c70942118422 0x1c5c80f8e309ff7) (w 0x407e2788b3a9c63 0x4156226804d0885 0x396282bc15d0635 0x13440044e5986ba))) (q (q (w 0x7c47025059898a 0x331e0328cc69c0b 0x5c2784c21b1e11 0x3a1282dc14103b6) (w 0xaea742c6c30c46 0x96482b505d857a 0x1bd637a8e20a0af 0x2a5219dc33b11ed)) (q (w 0x10fa710c35d03f2 0x1864575905f8646 0x2bae6938d230e4e 0x417e693905f1a45) (w 0x228c0918f87181d 0xcdc57583ab10a2 0x1c4c82f8d230a96 0xccc47b43379a46)))) (q (q (q (w 0x349c6918337087e 0xcce19b8d230676 0xacc2f7849f0d2d 0x1c3c35f83730a56) (w 0xf5c67442b38e1a 0x25f468a899e866f 0x182448489c3139a 0x148a19dc6cd0d96)) (q (w 0x9c413a48518a6a 0x1b843718cad0be2 0x1a14168870b0d7a 0x26e2575c3970e46) (w 0x183c304897d11ca 0x21427c3c9cd1212 0x242282fcbd30d7e 0xc7c4845061864a))) (q (q (w 0x2ab4832c92520c7 0x24fc320903513aa 0x419e1878ec8a06b 0x2422834c2670469) (w 0x41a455689d515e6 0x26e464d85cd004a 0x270c320903520ce 0x24fc36a883713c6)) (q (w 0x26e480b8398a06b 0x21ac20788e50106 0x129c25c84bf12fa 0x40d44e689911212) (w 0x20dc41e89e31052 0x405e4e1899f0daa 0x3e1e7c38c031211 0x3e1c4dc860d0675))))) (q (q (q (q (w 0x1b5454c90168677 0xf5c648898e9533 0x3bc27c3cc9b07a2 0x24944588f87061e) (w 0x31c4556836312fa 0x1c3c35e89d51882 0x1a143908d931556 0x31064e186410d32)) (q (w 0x275438b8f7d1af1 0x185c18f8925155a 0x16e2778c6410b7e 0x39644588f878436) (w 0x1c5c60788d10716 0x8d455689d51ca6 0x26e464d85cd004a 0x129c163886b1de2))) (q (q (w 0x27344c88c171212 0x278c4f788291882 0x210441b883d0f7e 0x24fc54c89ad0daa) (w 0x267c133864120c2 0x1e2c368833b1386 0x25f2133c9c3133e 0x263c39f8061188a)) (q (w 0x5c407b810b01f6 0x1b54420877702da 0x419400981e512c2 0x223c3d99061127e) (w 0x5540ad816311a2 0xcec133813902c2 0x17d2368c99f1386 0x3e1a4b0c40f0c46)))) (q (q (q (w 0x25f425c89ad0e2e 0x129c163886b12c2 0x264460b88b113aa 0x27bc4148a13155a) (w 0x210441b883d0e96 0x2fec44789cd0daa 0x190418d8a6f0d8a 0x24241298325127e)) (q (w 0x28b4228850290d7 0x22cc085883706be 0x2f444c786d51c0a 0x12e44c84451935a) (w 0x275457988b1939a 0x404c41e835f1052 0x223c0f284510daa 0x2424192893f14de))) (q (q (w 0x21ac1d388d10716 0x103c3118ce688a3 0x2424129845112fa 0xcec3689063124a) (w 0x99c3ed89c3133e 0xcee196890884cf 0x36d2133c26713a2 0x209c36a44518a6e)) (q (w 0xcec36589d08da3 0x1c5c71d426784ce 0x13bc29685228677 0x21ae3438bec904f) (w 0x6d60da81bb02d9 0x240a447c10b02d9 0x3fec28648d18e3a 0x8042d449918a2a)))))) (q (q (q (q (q (w 0x26e62bf8c1e935b 0x63a4e1c71719f5 0x71c07683490346 0x139a4e6c6fb038f) (w 0x119e22e846108ce 0x119c26d8d7116c9 0x273470644678dba 0x13c423349d59c5e)) (q (w 0x39e2537c99508cf 0x1a9254cc4e70d5e 0x3a2c5b24bed9f1a 0x11742308a9909b6) (w 0x1c3254cc6dd0dee 0x72e36e85b70396 0x1b740e58e310ad5 0x38bc7a5899c8397))) (q (q (w 0x89437d86cb0346 0x2c40e585b70dba 0x2fee1d585b309ba 0x27524e6c9cd0a49) (w 0x240260bc5b70dba 0x310660b80b10656 0xedc6074bfb97f6 0xedc36e86fa876f)) (q (w 0xede05885b7126e 0x13d471789cd0b6d 0xede36e8bfb076e 0x2b024e6c6cb1339) (w 0x72c2db82251e72 0x2fee2d984e11882 0x31045fd832510f1 0x1aac18985f2988b)))) (q (q (q (w 0x71c75386ff0d5e 0x13d47178e0b1c1a 0x71e2db85b308c2 0x19c30683d71691) (w 0x71c431899b12ea 0xdd410e8b0b188a 0x1b747c284e117f6 0x16cc25385b703b2)) (q (w 0x71e1db8c410162 0xdd67028279194d 0x1ce41ba831f1239 0x5cc612806500c2) (w 0x24043df87770e96 0x183c71581051082 0x267c4d189751152 0x24dc464888712a2))) (q (q (w 0x88c10d89d50162 0xedc62081c709ce 0x16cc36e845d08c2 0x71e0e585b703b2) (w 0x37421bac4e11531 0xa641ba86791b66 0x305c4d286fb0dee 0x16cc36e845d08c2)) (q (w 0x261a0e3c1c70162 0xede23383758d9a 0x71c2d985b7043e 0x1b3449b46ab982e) (w 0x15ac1b889fe93ab 0x1b34278850f123a 0xe2c6074a998dba 0x264c3078b499166))))) (q (q (q (w 0x1bec1a98a9912e6 0x88c4ea84e10dba 0x16cc0ec81cb076e 0x2a660e38c170b6e) (w 0x143c6be90510ad5 0x2a64179837509e2 0x1b7435583b70436 0x305c0e385b70b66)) (q (w 0x15ac1a489fe876f 0x1aae36e84f10a1e 0x1abc5b2862d11fd 0x265437b85b30db2) (w 0x1b741db86fb0d56 0xede0e381cb0b6e 0xee41128a190709 0x117472b86fb09ba))) (w 0x112c4db0dba 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555023565875363844),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(15,1315106069726666765),(19,7674638256168252850309),(33,86441664369572614550798343),(37,1044962122310688903),(57,7785431306752970793092),(59,6198795139783477764230),(68,900812294652559497),(69,1080987069898621072),(70,846764701413179405),(79,1067447680156934276),(87,837764099362381959),(88,16979255381),(110,86441664369572614550757395),(113,77380587624796249010200663),(121,117661972979867),(124,168797668150216573936684183442075429158916),(128,14942159953224739758086),(134,1387164214124322821),(137,3088665),(138,720663362091032723),(140,1031441426146336915),(148,1031441426146566297),(163,132504104460445),(165,689133764974657566),(178,76473081297118850762317849),(191,123616834497173789994262572),(195,137453651599507),(213,9334836215053907296401),(218,10330604557878645956628),(224,36574175444402937182822425),(227,9445872500154771898453),(229,9445872500154771898527),(230,105015844151468),(231,8301750990182512992398),(240,711654512695975969),(251,8523413684433733386406),(264,1013402285940146206),(274,191585055112008360278721029406155421837013004133007444),(277,207994783005536658841307095046),(281,881497936615941439803562860549),(282,1315079681447600132),(283,1315106069726666756),(304,8597029514596345782420),(307,876630),(309,3910993502291873857566),(312,633898146676441616215547707565),(314,12483674284),(316,96725429056282854917668884),(322,1603338648727035949),(324,71335183677961894102442152),(329,98967322140813),(337,86441664311034065799340054),(340,71637414880632635242348680),(344,113260906021007),(345,1153053460432142486),(353,1248986025796747394734326425294449235749904430),(360,132506654875825),(361,1085469776657350801),(365,106115355779217),(409,1139536064345866327),(410,16711360564),(411,15385147562959034818633),(413,1139548159779266734),(424,75566202618122521378521275),(427,37783396443433098956726304),(436,307041168527758110209454997532),(437,106115557081245),(438,16980435137),(441,138001461330070),(442,117661972242516),(444,981897982156275784),(451,9298023808193998979227),(452,1130533811484336284),(457,6346400624718176764049),(460,69823140833611887920095368),(462,12819202207),(465,16980517037),(475,9445872500154771898568),(481,80273342496835),(483,544997683828957251),(484,108311694327940),(485,109411205955716),(486,116008275722372),(487,124804368744580),(489,11806425149670160703520),(492,15089819494548301324294),(495,1013429776953188485),(496,7708117872316008457067274237943812),(497,11953940561512800755716),(498,6653432566578965862614287772098630),(509,954875284611965060),(510,1026932878649892996),(514,3468379739159299039239),(515,12027736550504854511622),(526,963883583378350214),(527,1035941177416278150),(528,1035945575462789254),(529,1035945575865442438),(532,42041906555944420478323907749364359325),(533,881445952805698026144964837385),(539,954878033323925636),(543,1139537711398584407),(546,7969952820925856006277),(552,136904768757975),(554,1564844),(555,15053020595190753755202),(557,112709740839044),(559,113809252466820),(561,9298244508218461790415),(562,120406322233476),(563,633901772974226566292895834256),(566,99135754550044025355288644),(570,59152755433118627762520994345885483044),(603,12987070831176427241489),(608,2271892346101135253292025345753104),(629,1139547610493493461),(630,15089945617330784911409),(637,981902380739747986),(643,3394583752918306299924),(648,8449581680390569533588),(652,8523328117690885988497),(653,10330469431197724491796),(659,8523368657784918950023),(679,977365238222078024),(681,977347095474798616),(684,33551602663459632861003820),(691,1040455223679312073),(706,2150173130585465956269840052797468),(707,959382183109795988),(717,262472306053458110236139733022),(718,262472003637517751443241058334),(733,9445746394416664535185),(736,15436906723),(739,12544258903614410760212),(746,77380587629359780612186300),(783,1153058409308397769),(799,1040433780048076967),(802,12101532538946816909380),(803,62266690225090521499615376),(804,12101951378661038481481),(805,1031443076219117701),(812,13134644787616005333065),(814,13429734148748914294828),(815,307042983687519092713074475052),(816,13429788191944442740780),(820,9335137996365679403184),(821,139104396050663),(827,1135039063399366828),(828,1080994217999302828),(829,1135039063399170220),(830,1135037413527748780),(833,1648378493358686254),(836,8892375605650314879142),(843,1080995317645164718),(856,77380144857964065217847501),(860,9445818460806728720560),(872,24764162152),(879,8080529676185585819798),(882,124259512541371),(890,636377653311096785366848798888),(908,139104194404511),(911,1121523314164293729),(918,1139548159779283125),(921,1751936540138848260),(922,7010483411371720622227),(923,1769950938648330244),(924,1787965337157812228),(925,842261101920100502),(926,1751958533056086060),(927,1823994134176776196),(928,3318039),(929,1842008532686258180),(930,959366236768223379),(931,229252201357332),(932,3514653),(933,3547445),(934,4868332964281059952614886513688712),(935,21763099804354644795244548),(937,3318025),(938,15089760920264280948740),(940,3186959),(941,3318031),(942,3350799),(943,3481873),(944,3547409),(945,1769972931565568044),(946,972895731106570441),(948,25994340227052891329839108),(949,262470492037476332793191841836),(952,3449113),(954,3514649),(955,3547417),(956,756690509506453525),(957,27807507699133690547486740),(958,132507191689388),(959,3547421),(960,3383583),(961,3547423),(963,3219749),(964,3252517),(966,263407994123715282749315435502526718220154641978753055),(967,14352044320389790793794),(968,14499618272979467206722),(969,1783483730447679532),(970,168798831488399070400004514319924462108700),(971,1819512527466643500),(972,1842030525603495980),(975,3350833),(977,8560320698775009263749),(978,3121461),(979,8301940153461960220805),(981,16711483456),(982,626473226597592412882832957588),(984,70126220951341722898866310),(985,80273342496875),(986,117112082825237),(991,3547457),(992,3252549),(994,218261112012886),(995,3318085),(997,3318087),(1000,3023177),(1001,3481929),(1002,3514697),(1004,14942340130748496445506),(1005,3318109),(1006,14610298737421724516418),(1007,92368775725188),(1008,1026900988382969956),(1009,900800198816596040),(1010,127008023158985),(1011,229254349103124),(1012,3449173),(1014,187470759501844),(1016,117108659953811),(1020,15053475467550016503874),(1021,954843394345042004),(1024,864771401797632064),(1025,1589822351347335190),(1029,16980582638),(1030,1134987379439861884),(1032,1878060425221546052),(1033,196271215050812),(1034,3481957),(1035,118211795820694),(1037,2271899778577775274351287710793772),(1040,1080944183911415920),(1041,702645111263600673),(1043,123709488275654),(1044,3481969),(1045,963850593599782998),(1048,1035908187637710950),(1049,684627416702812184),(1050,1008926177124515936),(1052,16778772591),(1053,34156213174254881670037540),(1057,810728206269186100),(1058,1134992872366907445),(1059,229256563884092),(1060,1117012568181407864),(1064,1013428127752855750),(1066,1153054010859167904),(1077,8892375605650516467910),(1083,548888),(1087,138554573168781),(1088,9445872513900076630220),(1095,10330559516384881221654),(1096,1387141674136117293),(1101,186922681524277),(1105,77380587588826833606058132),(1112,13577884560991651110985),(1113,4464580475937247166496),(1120,14563614787),(1121,711649014467035166),(1128,141303955652704),(1129,1950105372258115613),(1133,139103590424749),(1134,139104396042430),(1135,125908511531209),(1136,132506252411087),(1137,8523364128893101547655),(1138,1040457422434017449),(1139,111225787599526599590420497),(1140,1441187618040832017),(1141,1139547610493493464),(1142,123709488275604),(1143,70125999545369695016329352),(1144,500916249433740747871160036878566971506754),(1145,563003284097843229),(1149,119989023840511190087385094),(1157,13577312602189103489072),(1163,959359089875525766),(1171,16980385982),(1176,382842804113686548),(1184,137452846440607),(1188,4612194975767178092576),(1189,9445818463007362384041),(1191,8855464075059792781364),(1193,1080989268317249641),(1195,8412670170691841892436),(1196,981901280825409620),(1197,9298240002412830990441),(1199,8855464092651978825812),(1200,8523413693780588830886),(1201,76473450434678256271859860),(1202,1080990362527146085),(1204,810733703222796349),(1206,1116972980930379896),(1208,1117003217701371920),(1215,12987070831177568067609),(1224,574473397201542199400822276249),(1232,8449424029661579591814),(1238,12986944728737795022865),(1239,810716109090488350),(1244,309519165702428374188352077853),(1245,1026940575633997924),(1249,1139542662556950734),(1250,111225344864159682288812109),(1254,126458199482454),(1255,11363649248705133256724),(1257,1139534414205222942),(1258,117660630065216),(1259,72846304040972138493558980),(1263,139105000063037),(1264,8560329707623531487365),(1265,3416421),(1266,34156213174255431426113604),(1267,4464621025928227135520),(1268,12618009843414641926169),(1269,1387155418501259289),(1270,3383639),(1271,3416445),(1272,37783101264009320020279328),(1273,1589839395522650204),(1274,4612172460519766851616),(1275,762601289780525077914542292998),(1276,1071984270166614182),(1277,17181819091),(1278,9150490364358582894712),(1280,65892360838755939798630540),(1281,16913473660),(1282,138003206545556),(1283,77380587629359780612186260),(1284,17181941996),(1285,972895731106177177),(1286,1013428127551529110),(1287,7969952822025367494789),(1288,1387141674135953433),(1289,1387144422915022873),(1290,8006751685094735937600),(1291,8560320698775210991749),(1293,123314344747336099095494722),(1294,111225344855152483302383633),(1295,1949883),(1296,62569327476838052316414088),(1297,139104932921560),(1298,118761685950614),(1299,1932097572764778528),(1300,29319919473864323226796049),(1301,64987179143083960426365063),(1302,3416405),(1303,136904701681871),(1304,9335137996365948010692),(1305,8707894651363880632489),(1306,1253440),(1307,524312),(1308,1153045213624918173),(1309,1044962122311188649),(1310,633901773527669405504108732564),(1311,8560329705974398525606),(1312,8338612924540942614552),(1313,3514721),(1314,29319919527907518889558048),(1315,176475643224100),(1316,1040449725718405270),(1317,194067829268500),(1318,972894631594926281),(1319,1387164214124249093),(1320,972895730502197383),(1321,30225949719762040749342724),(1322,9445872508401713111244),(1323,9334908288592877338778),(1324,8486529217774857560160),(1325,972894631259349140),(1326,59848063728020279710761032),(1327,1441256888481480736),(1328,1153060609002873020),(1329,968384434159108228),(1330,1153060609606459549),(1331,756693258352181276),(1332,1253428),(1333,8560262140434176327816),(1334,3416373),(1335,42540427928833301449087820537514623060),(1336,1153060609002676381),(1337,414377898989232148),(1338,1535774206540029981),(1339,382843355278901268),(1340,7969952819276588228755),(1341,8855464059666629992472),(1342,1071984270166769833),(1343,1387177408666705956),(1344,229253879201812),(1345,29319845709414273399390228),(1346,3514709),(1347,382843355748802585),(1348,3449209),(1349,21542936680),(1350,139102919475354),(1351,703187724824897537175839735820),(1352,68725181423645),(1353,209460992057364),(1354,2398355985748044578848),(1355,563003283292266521),(1357,4612100396326712680473),(1358,4612100382582011887636),(1359,14020088508101866258492),(1360,1711436584387575837),(1361,1711436585461260333),(1362,1026930677478531177),(1363,8449581680390569140357),(1364,7084252354570109820981),(1365,16980492513),(1366,1711436585125814325),(1367,8560320698775009566884),(1368,1017933926738911410),(1369,16711352344),(1370,711652310518341665),(1371,1026913082406740077),(1372,132506251952273),(1373,3449161),(1374,35727322797486039980923081407970091016),(1375,279805884528888644087987830792),(1376,17181941998),(1377,76171182117838041390874820),(1378,139100905971886),(1379,229256563753020),(1380,4612122919274463854624),(1381,37783101264017566357487648),(1382,1080973873006977129),(1383,32644834507269867032854596),(1384,194069977014340),(1385,1126020317795573917),(1386,9335097462319832735945),(1387,9335097462319832735908),(1388,1139534964968611987),(1389,139100905914525),(1390,124259512500402),(1391,229254349103172),(1392,137454121795771),(1393,1139534965237235890),(1394,1531277205324603421),(1395,37782916796576829731733536),(1396,8412616123095850721344),(1397,132506722296001),(1398,2398355985748044546068),(1399,1531274456545533977),(1400,12987016787981905764384),(1401,139104396042409),(1402,1121527164670107874),(1403,9445818464106941382829),(1404,1153058409375523029),(1405,1040450275608019076),(1406,16845750444),(1407,4612172442925433061408),(1408,4612172442924828983328),(1409,1711436585461358637),(1410,1261090910939324424),(1411,12987016787982039638033),(1412,42540184515161372906286351990369239209),(1413,810733705034899477),(1414,563009333223923732),(1415,563000536660934676),(1416,4612122914324849532953),(1417,8855464086055177527368),(1418,8412616116498780954676),(1419,563000535318700052),(1420,58035080926042198874169369),(1421,8892402627794478932049),(1422,229256563695693),(1423,1441249191900200992),(1424,981897982156111924),(1425,6936818032816711508108),(1426,1387155418031357977),(1427,1080956276055875657),(1428,137454121820307),(1429,124258908332179),(1430,3579091739247865233428),(1431,99136086640987943144570948),(1432,16779165759),(1433,103915996954781),(1434,279807698323500492044639010848),(1435,257520848017045989606124191776),(1436,99136086627470547662479430),(1437,120410617405597),(1438,1531279404348022804),(1439,8560320698774472466596),(1440,563009331076177940),(1441,7379454324941129851014),(1442,279803768724205352552310767636),(1443,18135842811238431282331656),(1444,77380587052830298093355040),(1445,71333560125763489279221905),(1446,756683907134595081),(1447,29319845686869884097691656),(1448,9335097462319832473764),(1449,186930197864468),(1450,864776896871931929),(1451,1265562078530797588),(1452,1153060607526084765),(1453,1873533183140954144),(1454,1531277205324406804),(1455,12986944728738130567197),(1456,1711436585125814331),(1457,1044962122311188615),(1458,9445872513900076630225),(1459,2039860),(1460,3394583733124747935764),(1461,154487558414356),(1462,1153060606586691772),(1463,127006479278144),(1464,8412616116501197168692),(1465,34154847921514998585786385),(1466,1445673074249875476),(1467,19647332181193240051105812),(1468,1261089811427696662),(1469,127008962633897),(1470,57729344125858038400942105),(1471,16779165855),(1472,10330415389651463372805),(1473,7859159740101816459411),(1474,62870636653085369849487502),(1475,4612172453920750608409),(1476,154485410668564),(1477,2213847997219260776468),(1478,29319919505397767626555414),(1479,10330415389651463487507),(1480,37783101282028116039344153),(1481,1085494517279801510),(1482,169335864131637),(1483,16711581748),(1484,235299515310100),(1485,1711436585461653564),(1486,118761551200325),(1487,1013428677307326624),(1488,11806479192865219412000),(1489,19647258394216945212899348),(1490,11806479192864883712025),(1491,37783101295547712826540092),(1492,4612172464368527114300),(1493,9445818464106941358256),(1494,1531292598487195668),(1495,1531292598487195673),(1496,99136086640974748803276808),(1497,72845455265533977341075592),(1498,1044962122512515238),(1499,1121523316177813670),(1500,123709488275652),(1501,120411020517574),(1502,118761685827731),(1503,1117010915222388856),(1504,17181917377),(1505,102767107283366575700705300),(1506,6936754985170774499476),(1507,1071984270167023791),(1508,9445818456959042052256),(1509,9445818456959042035872),(1510,207266331197500),(1511,756683909819277361),(1512,123709488275606),(1513,16779059393),(1514,1153040266292764879),(1515,6862963502527462686855),(1516,968391031027835033),(1517,12986944723789992796192),(1518,8486529193585601749044),(1519,515043811359164435578936770705),(1520,70126220906302428157116551),(1521,1017928977191755954),(1522,9298185943824139755625),(1523,1697874653382623252),(1524,23690420328),(1525,1878069769794920477),(1526,11843318662559812943920),(1527,70126147164342885991891080),(1528,140753663148204),(1529,17181917247),(1530,140749166706847),(1531,125355601207437),(1532,1013428127148458119),(1534,1878069771674361916),(1535,59847953106111429574983815),(1536,132506655146153),(1537,132506655170729),(1538,106389641527147772022104089),(1539,14315051745353585434628),(1540,1878060425221546020),(1541,102762421323924269040902169),(1542,99136086640987943144554504),(1544,123314603042287727034376258),(1545,111225344864159682825683021),(1546,12986944727639021322271),(1548,1139531116677685405),(1549,7932901679850289528979),(1550,968373436358566035),(1551,309519165702428384634585186336),(1552,1531277205727518788),(1553,12986944727088862855199),(1554,10330559504839942021139),(1555,111229993457177056514539565),(1556,981897982156210240),(1557,911158024905821670478988050469),(1558,2515281262251981731506388558430236),(1559,2072769),(1560,12987016787981905797152),(1561,136354877866071),(1562,111225344855152483168288847),(1563,968379483134885918),(1564,7932996253789706584092),(1565,13134644792564009181252),(1566,13135216812939207835715),(1567,12987070831176964505632),(1569,15385147569556574478372),(1571,968391031363379357),(1572,5030552625516973389041000359534712),(1573,9150553421901131186296),(1574,19647332235236435579551764),(1575,103366241058964),(1576,17181941919),(1577,16980517023),(1578,16980517102),(1579,140754468872423),(1580,16980517054),(1581,208915598762076),(1582,114859759342597481028755488),(1583,1711436584052072507),(1584,17181917343),(1585,9445818460808339390640),(1586,132506655170758),(1587,141295566585920),(1588,881519697280694527320983674912),(1589,4464580457792821952520),(1590,140753663484094),(1591,8781695141208057897161),(1592,1085494518957662409),(1593,118211795779732),(1594,1441255788969967648),(1595,99135754568059523376398344),(1596,17614238560735380151456110419145769004),(1597,108312969494662),(1598,11806479192865621934111),(1599,99135754568056224505602065),(1600,56494056015493839417948360825565659140),(1601,139103389237426),(1602,76171551124778208997146814),(1603,118211795386437),(1604,26296092093637178211598355),(1605,3088713),(1606,1085495069048881318),(1607,4422043195277604745055464609431692),(1608,968391031027835037),(1609,4464580475937112850464),(1610,968378385436033183),(1611,118761685672086),(1612,11806208967541325561887),(1614,139104395993295),(1615,139104395632799),(1616,72845418376549429549342860),(1617,16980517052),(1618,8043748802220925706372),(1619,14610298723676822274079),(1620,9224444011777684455591),(1621,1085495069049110694),(1622,1085495069049110703),(1623,981902380337037398),(1624,4219251282054889266484086431613062),(1625,132506655056073),(1626,15973769406),(1627,972895731106521223),(1628,136903627808966),(1629,16980517045),(1630,118211795796118),(1631,1139540459775164573),(1632,16174817452),(1633,257515709381282286892631638024),(1634,1603338648726937645),(1635,99135754586070623149301765),(1636,118761685926041),(1637,9150670547930928717944),(1638,8412697195593711812805),(1639,29961965646353279914391515904291907012083186728964),(1640,136905372786785),(1641,136903627808916),(1642,139104932954300),(1643,16980582590),(1644,137452846637246),(1645,8855446076609772716231),(1646,12987070831177568526368),(1647,12987070831177568362525),(1648,118211594076231),(1649,118211593429015),(1650,29319919473846178935898120),(1651,8560329699925943435414),(1652,1878069770600489028),(1653,1080983771162443888),(1654,8276094662233603991440655548694560),(1655,959376134184804486),(1656,968391031363379333),(1657,70125667467947571359654023),(1658,8560262142083443769477),(1659,7969952822025031950483),(1660,1080995317645164735),(1661,1153060608935772366),(1662,7969916788280344584325),(1663,118761685852295),(1664,1153058409375604949),(1665,140754468872397),(1666,72845455265533977341075596),(1667,139104395452573),(1668,53198639737299335484866695),(1669,871608923411475773052359835680),(1670,16644882519),(1671,1067478469435760772),(1672,11806208974138261053457),(1673,12986944721041146249247),(1674,1085494518219350185),(1675,107605171312670934074556420),(1676,1076488417469587590),(1677,981886983952621719),(1678,70126220906301878401376392),(1679,12986944728737324933137),(1680,14362673273),(1681,16644374615),(1682,1153060609606951141),(1683,15436415063),(1684,14362673255),(1685,16644751528),(1686,99135754586077220420763656),(1687,1013428127752511641),(1688,940904556003774102237438550069),(1689,62870046294216368882516103),(1690,1080989266169765993),(1691,1080990369707925609),(1692,720662261975318589),(1693,118761685434515),(1694,15436415097),(1695,92370185019513),(1696,1035937876733272169),(1697,16644882600),(1698,1153054010859233481),(1699,1080990365681393769),(1700,62870636653085369849487496),(1701,8486529178192438960152),(1702,8892375604550803300525),(1703,8412417925680926089244),(1704,1878056576125411401),(1705,9187550532977523703905),(1706,1076480171736342663),(1707,1035937873579024485),(1708,1121526065091354820),(1709,92369648279684),(1710,815243902068105350),(1711,1121515618656649288),(1712,1121523316177813639),(1713,16980123805),(1714,13577600837514064396392),(1715,1153060608197116061),(1716,10810269458237556883522),(1717,7859258841836291661972),(1718,136903627808918),(1719,1031443076219551945),(1720,1031448024021876937),(1721,77380144848956865694474416),(1722,12544240884268099248148),(1723,140754468790429),(1724,17181941932),(1725,1126026915805282482),(1726,118761551708293),(1727,12986944727638283100185),(1728,10330415389101976133654),(1729,3578961113414436593686),(1730,140753663025311),(1731,1153054010859249865),(1732,972894630990553221),(1733,7859258841836291530886),(1734,1139543211976663185),(1735,1085494518957596873),(1736,1044962122311262409),(1737,140754267545831),(1738,539803820480350808250998997125),(1739,140753663287486),(1740,207264116547652),(1741,1387155418501259293),(1742,1067452079008948356),(1743,1040455772629680294),(1744,118211795853513),(1745,15436030019),(1746,120410953269398),(1747,574468863618817452035002777672),(1748,16980582588),(1749,1153058409308422345),(1750,1040450275608510671),(1751,12986944727638753157151),(1752,1153058409979633880),(1753,1153058409308528856),(1754,136904768757976),(1755,118761685926023),(1756,1080994217999245484),(1757,972895730904801415),(1758,136903627808903),(1759,11363757346092111798297),(1760,1035953272043544681),(1761,1121528813937500375),(1762,9335137996365948010660),(1763,71637304344289428509073540),(1764,1153045214161789085),(1765,1531292598890307652),(1766,9335137999112780685444),(1767,10330505461644010897425),(1768,1153058959668330702),(1769,1387144422915022868),(1770,968389382498336903),(1771,118211795460249),(1772,72846340893922941463986312),(1773,539803820480350808250998997137),(1774,139104999669869),(1775,633901773896442100760422064149),(1776,138003206561927),(1777,11806208975238779346969),(1778,1031448024021803156),(1779,118761551274131),(1780,127558852591791),(1781,8449581680389965119635),(1782,1040457421158686884),(1783,3726625148993857298452),(1784,140751515803838),(1785,9445872495206566863053),(1786,8781695141207319584934),(1787,111225344864159680946511889),(1788,1135039063399170237),(1789,120411020517511),(1790,137454457053343),(1791,1139547611097399497),(1792,72845344589573134576918664),(1793,1062977070777794597),(1794,36573843258877928318148633),(1795,11806353092076257116189),(1796,12986944727638752878617),(1797,8486475169637500305608),(1798,120411020517526),(1799,136354475016279),(1800,16980385985),(1801,70126147096801536703266948),(1802,16980517093),(1803,16980476129),(1804,27918278760),(1805,97867676246166),(1806,116009618104470),(1807,71335183677961894102401192),(1808,3578961118363849621533),(1809,123159664599136),(1810,96718677692073663508422681),(1811,127008962560169),(1812,137454054547615),(1813,206716307120201),(1814,981897982155882520),(1817,1013429776953188487),(1818,1080990362527146057),(1819,279807698175895012607363776544),(1820,14430150809),(1821,1153060609606541486),(1822,1711436584387518493),(1823,12986944728737324982289),(1824,8560068465856640852101),(1825,123709488152729),(1826,8449626711987856973988),(1827,131957436235919),(1828,99135754568056224639754248),(1829,1062977070777532485),(1830,68010120926460533521105029),(1831,13134550210373489336356),(1832,954875284611965093),(1833,16980385951),(1834,127558852845743),(1836,11806208975238309601309),(1837,124808865546388),(1838,1085494519158989001),(1839,9335097462319832539309),(1840,1031442526463664276),(1841,10330568530181138620424),(1842,7464553207366021465375787568341009),(1843,75566682310031282101698710),(1844,1071983720276877513),(1845,118761685434439),(1846,70126147164364328548991125),(1847,1071974922103275670),(1848,138003206561942),(1849,1531292599292960788),(1850,1585320401457225760),(1851,12986944727637813633041),(1853,70126220951341722898841734),(1854,13577880060690827116624),(1855,1031441426750709908),(1856,8560329674633686073476),(1857,7859069666459330330756),(1858,1040447525889581191),(1859,977398225181523992),(1860,136905372786917),(1861,1153058409174278345),(1862,131957302001805),(1863,12987016787981436035104),(1864,140754468945981),(1865,981899631222128785),(1866,9335178527109635367069),(1867,8449626716386238996644),(1868,16711843924),(1869,16644251768),(1870,130857387729065),(1871,1126020317459947667),(1872,16980435169),(1873,8892402627796626940069),(1874,111225344864159682557190192),(1875,140754468757692),(1876,76171182104311845520310405),(1877,111225344864159682556985361),(1878,77378373754336014173970577),(1879,14497276051),(1880,1067448230181314708),(1881,123709488275589),(1882,65289927286993155009855620),(1883,864795044384989340),(1884,8560329705974398263431),(1885,119687567288493311217205314),(1886,16779165868),(1887,1387155418836803613),(1888,106390084249006641368277023),(1889,959382182505652357),(1890,18777495598732707710884520403124232236),(1891,963883583378350217),(1892,132506655170726),(1893,1071984270166999175),(1894,9187514494833447780552),(1895,309519165997544756919495245870),(1896,18777495598732707710884520403325591601),(1897,1387212600152334356),(1898,71335072983970160288530573),(1899,896324638145159302),(1900,534850246823776878918754173062),(1901,9187491977934352736390),(1902,139104395698333),(1903,139103522553920),(1904,141304223498304),(1905,10810242428942808555524),(1906,15089914069593136472110),(1907,20771337592410081520240230993746149422),(1908,11806353092076257017881),(1909,1711436585126027349),(1910,972895730300870809),(1911,1035941177416278183),(1913,139103724904623),(1914,1878047777884643353),(1915,279807395833728110513388732462),(1916,1035941177416278159),(1917,12544240880419003080729),(1918,4787215711311954991283090314657960),(1919,102815881281686),(1920,13909313449923613081608),(1921,1013428127954239648),(1922,18610672720312785016853349397329739785),(1923,1013428127618637984),(1924,1013428676904329361),(1925,8276094665860639745236720700375072),(1926,15089828501747556081668),(1927,1711436585125765173),(1928,11363685297294435385397),(1929,1085497268072390852),(1930,6641575525653079162932),(1931,9335079421528614609044),(1932,1035947774888738918),(1933,64381941429492603098791988),(1934,11806425149670295044141),(1935,11806479219254303899693),(1936,13577312605488242360365),(1937,1085494517078237350),(1938,8892375604550803234985),(1939,1085493417432424617),(1940,119860593524904),(1941,17181917356),(1942,14020088505352482988085),(1943,14905446628856040955950),(1944,756690507694350397),(1945,8264952076524132671509),(1946,8855247886883912065045),(1947,17181425775),(1949,107599010140684363212816420),(1950,1040457421158785193),(1951,53199193144132843315757192),(1952,1531270607449260037),(1953,10330320810210796642311),(1954,8560329705971982368937),(1955,72845197060661489580671112),(1956,17614096554156082120668585983861948447),(1957,1153060608331456669),(1958,981897982155915292),(1959,1040442025512673415),(1960,17181425843),(1961,1153060609606459566),(1962,71637415024765417651994760),(1963,6678405983748827086872),(1964,810746348211044404),(1965,111229993457177054635630609),(1966,139103724904605),(1967,1044962119156859049),(1968,99135754514013029111234565),(1969,1153054010859184288),(1970,75564874335436931207626906),(1971,8855473082259047522356),(1972,126454038732824),(1973,1116980128896811128),(1974,762601289780547599211818008582),(1975,1035908187637710935),(1976,10330568530181138620436),(1977,5111761501465224958596606862622853),(1978,1589788262325731348),(1979,72544367756477362286616730),(1980,1139548161390158012),(1981,428359293447726618612752400430),(1982,9335097462319832473769),(1983,11342110772),(1984,9150598490336890331256),(1985,74961259836229473207877752),(1986,1139548160853319905),(1988,139104194666686),(1989,68010121088617062100770900),(1990,3023169),(1991,13577312604388730724400),(1992,15975272216736261414920),(1993,1080990367828877417),(1994,1531270603892400133),(1995,6678523090535292575892),(1996,1153058409979486409),(1997,10330505479785952739345),(1998,5111761501465225093730987721425028),(1999,1139542110183596189),(2000,139103724904655),(2001,633901773527669420900828717256),(2002,5679631816447748581184259464830998),(2003,126458870366295),(2004,139103590424767),(2005,9150233644881338966041),(2006,104464745939091),(2007,75566719199002082642485398),(2008,1062975419631083653),(2009,13577744987886713684072),(2010,2535563671855448907461402672087084),(2011,1153058409308496073),(2012,12987016787981905371153),(2013,2150098845719631791801134055735300),(2014,77380144848956864352297136),(2015,1013428677307007121),(2016,17181663391),(2017,2039872),(2018,26296350424615404213313556),(2019,1878047778220187677),(2020,8080394567646874599564),(2021,1121524411662205030),(2022,851279296895164548),(2023,11806425149670294814737),(2024,11806425167262682431505),(2025,93098061459261193252405252),(2026,102266461036689),(2027,4169401061503622692881),(2028,1040457421158686757),(2029,9150666049822886010953),(2030,8560320698774204096645),(2031,8855464099249048592480),(2032,8560329705972452130985),(2033,1040457421494231173),(2034,16644579448),(2035,136352327458880),(2036,9150296695277598482455),(2037,4868293345967529398097962876371080),(2038,29319661219429147404869652),(2039,77380144848956864553410729),(2040,8264843959344669401113),(2041,9187487474335262343368),(2042,127006076666023),(2043,16711483416),(2044,9445872489157440684189),(2046,1000352269977598010409617891360),(2047,6641530481407984828449),(2048,9224453027219920642201),(2049,7859159740101682143365),(2050,7637807818416556523665),(2051,1040457422299799716),(2052,140752992231631),(2053,9335083949870810767524),(2054,1139543211976679569),(2055,1031444175731146949),(2056,68916815457829984342179988),(2057,36573843402994766265679897),(2058,10330505479785952755729),(2060,2213847997219529236502),(2061,9150485859658302169097),(2062,119687825583426245512011807),(2063,120410818732189),(2064,9445872495206566756540),(2065,1126013170231779475),(2066,10330505459994743455761),(2067,16980517095),(2068,1153045213960855753),(2069,6641530511650326749316),(2070,8523427210625778286761),(2071,12987016787980898795549),(2072,12986944719391476154397),(2073,1031441426750709913),(2075,8449568166842304110745),(2076,282116219941991364953770115064859973429343248240082972),(2077,15089733919008555704326),(2078,69218862422772157221511304),(2079,13134568226422339477509),(2080,1044961022799651021),(2081,8855473066865884733464),(2082,8412616123098266935360),(2083,8855473069064907989020),(2084,8486403099393105141824),(2085,8043730788922128744582),(2086,8486403092796035375156),(2087,8486403077402872586264),(2089,8855464081656862548032),(2090,8560262142083443753095),(2091,1040435979473903751),(2092,1085487370991116421),(2093,10330568511489306730504),(2094,8781505959233355628593),(2095,1013428127148851393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2510082,get4 s2510082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2510082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8943668eaf130d 0x15ac1a481a3031e 0x137423381cb0b6e 0x1bec2d983b7038e) (w 0x1b3453741cb8dba 0x72c27a8e8b130e 0x137423386dd16ca 0x71c2d983b709b6)) (q (w 0x5c46718432838f 0x210441f87770faa 0x24d45f988b28397 0x1b7437d835306f6) (w 0x896442886103c6 0x8946c68f5d19f5 0xdd2112c461118e 0x262a112c2251832))) (q (q (w 0x180c2ff89931f0a 0x183c692899286f7 0x14d41dbc97312ae 0xdec4c6843f130e) (w 0x1b7453281c7044a 0x14b47ae89cc844b 0x8960e382250d9a 0x266a1bdc3251201)) (q (w 0x183c30689a31f0a 0xa641bd83848773 0x1bec37b856b0692 0x89436e898709e2) (w 0x361427343498d9a 0x71c2a0845d08c2 0x240412682ba86f7 0xed435082bd0cfe)))) (q (q (q (w 0x20f41c587bf1052 0x268c71588b31082 0x129c1bd900d0152 0x193437d83530b72) (w 0x25d41dc81f10dee 0xdee36e81c70a82 0xed41638d851345 0x218c36a88410f7e)) (q (w 0x2b141a9837b041e 0x25d41dc81f10df6 0xdee36e81c70a82 0x144c68785d31905) (w 0x63c003811f01e2 0x1504278856b06f6 0x1b344c388a9110e 0x275437d86f706e2))) (q (q (w 0x71c36e83490e5a 0xedc5a4418f844a 0x2f4c49a43499d22 0x38a449a43498692) (w 0xd240ed81f1118e 0x14d42968885114e 0x71c36e8225031e 0x151429c8374831f)) (q (w 0x215a0c7c1c7031e 0x2172112c1fb03ca 0x89611288bf03c6 0x172a1a4c0590635) (w 0x2c4480437b87ae 0xee629a8764876f 0x33fc7578cf50799 0x14d426184090772))))) (q (q (q (q (w 0x16fc7fa85f88773 0x174e5a688fc88cf 0x3c641e48ca513ad 0x34007800919d6) (w 0xedc47f46ab8a6a 0x32bc0588958876f 0x148c36185f88d5f 0x1264006841e8e5b)) (q (w 0x5cc00d850890af 0x28b440787770212 0xaa433d401b900a 0x3f841a7856a8553) (w 0x1342ec8263051e 0x403c27886e10d92 0xd3e2df861704aa 0x17662ee823b1e89))) (q (q (w 0x1b843648617069e 0xd3e80784f10b7e 0xd3c4b680f10ad5 0x403c27886e10d92) (w 0x3c630b89e10b7e 0x17c21a7c51f0841 0xf22210c68f082a 0x284242ec16302b6)) (q (w 0x5c0b6495986ce 0x1b2c49e49ff82e2 0x286636589229423 0xc6a537c6cb1355) (w 0x2a661ce816104ba 0x3b225a4c6db0df9 0x13025b2cc6500b2 0x3d215fc2bf0582)))) (q (q (q (w 0x3d627b82ef02b6 0x2f4e1e583cd0a45 0x15fc3fd8c910021 0xfa469a4bf38aee) (w 0x20743304bfb959a 0x12d460946618f32 0x303e30985de903b 0x77c2c8857f1489)) (q (w 0x304e1af82f8948b 0x1f7a60bc6cd1239 0xd7c1d7462d8c5a 0x11b6239846c875f) (w 0x1a76327869d07c9 0x1782620c1ed1165 0x128c7374c458cde 0x23ea64dc1d50942))) (q (q (w 0x1e9471e48fb81fe 0x361620f882699d7 0x107a717c41f0a55 0x164c2d24e318932) (w 0x1cc436d87109c7b 0x39be33f8e578e1e 0x1f7a61acc350ed5 0xc943ef4e79865a)) (q (w 0x3a4632a86ea9d17 0x1baa778c6cd12d9 0x19343764f398ade 0x2f9e5f386d49e8b) (w 0x3627c3ca6d149d 0x3fd61fd848108f2 0x386a6c2c4611b09 0xe2c18d4ffb82c2)))))) (q (q (q (q (q (w 0xb1c0fd83b4a01b 0x40d63658830a02f 0x148a828c1610725 0x58429550618a6e) (w 0x230c1e683cb20c7 0x148c29c883303ca 0x14aa832c3cd0796 0x52c833c3cd0796)) (q (w 0x20d40ff81ed1c5a 0x116c22f846520ca 0xc7c421414b8a2e 0x2f9c3ef810b1c5b) (w 0x1f8c307852b0272 0xf34830896d10a2 0x2f4c29c88330296 0x41961e588270ff6))) (q (q (w 0x1094369855f0a45 0x41ae1968848a0d3 0xf341e5816720d2 0x116c22f906509fa) (w 0x554295506d88ca 0x20ca837c3cd0796 0x41b63ef906f20da 0x41c629d86371445)) (q (w 0x21043bb888f1c59 0x4e42954e2d8daa 0x14f44198e2d20e7 0xde4838896d0a46) (w 0x1f7c1e683cb20da 0x119422d845f0296 0x3dc8398be69c5b 0xf341e583c918e6)))) (q (q (q (w 0x210a838c14b20db 0x375c5ec801106ba 0x212429885228023 0x44419907117b3) (w 0xf2c1e48e2d0ff6 0x117c0a583b1079a 0x2be2008c46508b6 0x180c52e4e2d8e26)) (q (w 0x4483583cb0c1e 0x119422d845f0fbe 0x3d347a58dd08023 0x1f8c60285790df6) (w 0x20d429f853b1066 0x119422d845f20ca 0x290c36d87130d32 0xf341e585230f7a))) (q (q (w 0x29743ef46fb8022 0x25b471586d50c06 0x1ee454483cb0df6 0x96c22446fb8022) (w 0x26ec2978aaf12c2 0x18241bc87df1062 0x1b5471585fb0c06 0xf2c1e48465079e)) (q (w 0x1fec12dc45b08be 0x2a2437d87fb17b2 0xf2c23280110f72 0x461e6845b08be) (w 0x96a37dc31f0fbd 0x38943fd87b91512 0x20d4008880d1622 0x119422d845f20ca))))) (q (q (q (q (w 0x96c37d884284b7 0x2b0a12dd06f1066 0x201419b89bb0c5a 0x14c43f187fb15e2) (w 0x117c0a583cf0a76 0x2fcc34c846508b6 0xf2c291880d0792 0x448328835079a)) (q (w 0x119422f825b1092 0x2c443fd462d88b6 0x1bee29f85311066 0xf2c31688430a46) (w 0x20348328835079a 0x117c12d88490022 0x41b2008c45b08ca 0x96e29787e30c1e))) (q (q (w 0x1f8c4068bf30381 0xf241e7852f1906 0x41bc41982e9079a 0x116c22f9065106a) (w 0x308c676462d88ca 0x27bc74883e297b3 0x20144f98ad10036 0x329c3cc87c117b2)) (q (w 0x584461838d071e 0x1ecc5f9894920ce 0x20cc00883c90786 0x117c41a906f20d2) (w 0x52c832846508b6 0x18b43fd83cb079a 0xba464143c392da 0x203419183c287c7)))) (q (q (q (w 0x148c1e783cd07c6 0x1fea1e1c3cd0796 0x41bc4198b1104b6 0x52c5e986fb12da) (w 0x116c22f9065106a 0x18b61e1884308ca 0x25b45e9814b04b5 0xe2c316880d19ae)) (q (w 0x3f644dd425b8022 0x182459287df1062 0x1dbc5f38a6d0c06 0x96c3fd888f0216) (w 0x116c22f814b0792 0x25b41e1884308ca 0xe2c316880d19ae 0x42c5f340118022))) (q (q (w 0x96e18686c88297 0xf2c29581390021 0x468378833079a 0x3a42186c6211d01) (w 0x42439f43c38b02 0x15dc2d240fd81fa 0x447458c288c43 0x18b6232845f08b6)) (q (w 0x1b2237dc62b1585 0xc347b747b385d2 0x116c22f862d195e 0x2f12186c7df08ca) (w 0x1fee75885e10522 0x18b4657830d1de1 0xc36232845f08b6 0x1b843718b090be1))))))) (q (q (q (q (q (q (w 0x364c342861d0d7a 0x15a400748338e42 0x15a62df84150d92 0x8ae0b8822b02e5) (w 0xe2618083890bc1 0x177423f843b0551 0x2e2a154c5bf1e7a 0xaa4495835f0216)) (q (w 0x265405889dd1d92 0x25140f28141200e 0x265407885de8553 0x98c15e8ba30216) (w 0x94c1af804d0832 0x24ac21f89dd0f62 0x7940a081670b7e 0x3c618f89a5128a))) (q (q (w 0x269407882530551 0x185c48740f1921e 0x1c5c0e340f181e2 0x52455383ce8553) (w 0x1b0c29985251b6e 0x1ec638e8dc88877 0x3f12461c0711a65 0xa841c849f38216)) (q (w 0x150c50388a28723 0x2a9e2bd85aa9147 0x10544354ad18962 0x36424e80ce90d7) (w 0x176a584c219093b 0x12a45c64bc58cca 0x213c7964bd98b1e 0x18dc36c4bf38c9e)))) (q (q (q (w 0xd3418d46378a8e 0xbbc594825304ea 0x14a2657c15b195a 0xd9c17f4ced893e) (w 0x13cc67b4e8b8206 0x50c7a182c899ef 0x1e5c3b1873f0f3a 0x1d8e1da83b10542)) (q (w 0x4523cec5410b69 0xe1c0d841158406 0x7d41da43878352 0x12ac3ca41f586c6) (w 0x132439785b28f2b 0x303e2df8c0e9d23 0x275a778c0fb0e7d 0x47c28749d7881e))) (q (q (w 0x234c4074f3d89e6 0x37fe29d8dfe91a7 0x3a601980e90795 0x28927a1c72118c5) (w 0x14b42878d7d2056 0x179c2944a2589ea 0x3d3638687090622 0x418468c83110e1d)) (q (w 0x3d3435f8de10a4a 0x3d3629b871d1f6e 0x22336c66d1f79 0x18fa652cca50812) (w 0x3df44b0884315b2 0x3d9c2df8fe31d72 0x18fe2fd894f11ea 0x34ba56cc3f30a29))))) (q (q (q (q (w 0x11746ca4d2f8d8e 0x3d9e090817a9b2b 0x402215cc2b90171 0x3dfc47a4f6f8e3a) (w 0x3e663938f989eff 0x2f4a7dec161102d 0x3f6657d815f02b2 0x1be27f1c0050265)) (q (w 0x135459046f998ea 0x56c4214c758992 0x86c2db500982c6 0x12f40f18cc2a0cf) (w 0x41ae67a8842a0d3 0x1afc6f08d1920c1 0x41be0b08bd0a0db 0x193c838c5fd0b95))) (q (q (w 0x41d6256859ca0e7 0x13bc28780e50a49 0x403c3328f12a0ef 0x278483b88429e27) (w 0x41342df88f51d72 0x1f9450c50778bf6 0x1f945ee5077a0ee 0x32ba83bd07716e2)) (q (w 0x3ae44f088431e4a 0x23d42fd85bf1252 0x2dc482689190c1e 0x3f82657d0770a5e) (w 0x1b845944b2b9656 0x2cac11d85df201e 0x13bc21086170b7e 0x278442186170b7e)))) (q (q (q (w 0x23d430b85bf1d72 0x2eec6fd841e9657 0x193c11a8c089e4b 0x3aa43c989210f12) (w 0x249434c86e718fa 0x4c47a82c1058a 0x128c15c4c0981ee 0x128e1c681bc8573)) (q (w 0x164c546876b02fa 0x158427a8e8f0b52 0x134c26e8b21123e 0x24b406984a7098e) (w 0x2f9c58580911812 0x24543a7813f007a 0x1e0c3df8837124a 0xb1415e883f1486))) (q (q (w 0xb1c42d80830582 0x794612891911ea 0x21ec36a88410eee 0x115a604c0131236) (w 0x158474785a90b26 0x134c26e8b21123e 0x1d0c06984a7098e 0x5c4585813f0122)) (q (w 0x4c15c8c0902e6 0x290c4928915000a 0x216c04182bd107e 0x309448c88f5058e) (w 0x1b54420877703ca 0x302648d887b117a 0x194754c0610e71 0x24a283bc1cb209b)))))) (q (q (q (q (q (w 0x305a83cc9190c1e 0x2fa42d5507b8a72 0x41f611f8e9697d3 0x74283fc49b1555) (w 0x176a840c161040e 0x159c59050838c9a 0x4e45f350858986 0x42263918d92a10f)) (q (w 0x2c3a7bbcf770e21 0x740b94b0f9616 0x1bea00ec0630182 0x151c28883ed0d86) (w 0x2e5c365892a8183 0x1f9438b84e28df7 0x246c60b8b2b1102 0x2206370845d08c2))) (q (q (w 0x422e1a9900312d1 0x21ec44f81f117cd 0x49e07b8127025a 0x2ea44b4821b2115) (w 0x1194093851507a2 0x2f446db813901da 0x193c27184e70a5a 0x2cac490856b0fca)) (q (w 0x13c422e8461195e 0x24b460b86e10d32 0x1bec49186991102 0x29a458741279236) (w 0x22061b185830332 0x20dc5168b0b0a05 0x305c72e863e961f 0x18fa72ecb971256)))) (q (q (q (w 0x2e5c4958c17204e 0x18fe5cb892b17ba 0x1b2c31f8e5d1245 0x22f231fcb971256) (w 0xc5c3644a999532 0x2c8427a83179b4a 0x18542fa868f15aa 0x305c2078e690b7e)) (q (w 0x2f7636d8b971256 0x2c3e44f8579161d 0x2e5c4958bdd1431 0x31ec0198e5a97bb) (w 0x29742fb82631812 0x56c0b182531476 0x103c2f2863f084a 0xaf45cb892b182e))) (q (q (w 0x216c47a80830c46 0x24ac60b8161058e 0x13742dd4033972e 0x305a2ddc5350e2e) (w 0x28ee5cb892b02c2 0xe3c3888c2706d1 0xecc1da838b071a 0x20f408287bf1052)) (q (w 0x246c36a8be71082 0x248431f89250fca 0x2e5c4958c1717ba 0x22f40f286db0dce) (w 0x4e443d80331476 0x216c38b90668067 0x77c0f4891f113e 0x554019410583da))))) (q (q (q (q (w 0xce5cb892b182e 0x247c45e85bb10b5 0x305c0ff81e503f6 0x28622ddcb971256) (w 0xce5cb892b0066 0x24941b48199161d 0x1a8c3268b4886d3 0x292448d8369054a)) (q (w 0xa141a9834302ce 0xecc1c58927123e 0x20f441487bf076a 0x1b54420883713c6) (w 0x18fc5ee89210066 0x1b9c5cb892b182e 0xa165cb892b1432 0x14ac1b4c40f1431))) (q (q (w 0xcc5cb892b182e 0xe641f583cc8c7f 0x1bec491840f1d0a 0x216c47a808309a6) (w 0x18fc27b8285058e 0xa165cb892b182e 0x248c311868f18dd 0x13d41428b210df6)) (q (w 0x24ac60b863f0d86 0x1ca142c8f5172e 0xda4294407380fa 0x24ac0198c170a7a) (w 0xa16142887b172e 0x5ec48f81211ffd 0x103c039830d1386 0x294429484f70812)))) (q (q (q (w 0x14f408288bd1416 0xa140ec85bb10f6 0x2e5c4958c170066 0xc9447a40338d32) (w 0xce0198913020b 0x5ee1f5809b0909 0x2e5c4958d931431 0xcc49487150db6)) (q (w 0xa161728eac8067 0x21aa1b4c68b18a9 0x1b469943998c22 0x18fe63a85b28b77) (w 0x10b421a8041080d 0x21ae10290508df7 0x282e2df86171d71 0x1dd43ea822b18fd))) (q (q (w 0x8ae033803b122a 0x28ee03a840d2079 0xfb4279811d0a25 0x24642978db694a3) (w 0x20444124a5d89de 0x204630088e70c9e 0x3c6a473c58d0ed5 0x3941e54b0f825a)) (q (w 0x2f7665c8dbd1ada 0x23d20c5c18b1835 0x2c7f14c0985c6 0x143476b856a9837) (w 0x31be09c8bd0984f 0x31d630e825304c5 0xeca65ccea90fb9 0x7f46e7427b84f6)))))))) (q (q (q (q (q (q (q (w 0xb6c1b58b229a67 0x1b846e842cf859e 0x2974587850e9647 0x35b627784250a5e) (w 0x61a6dec3f918e5 0x1c8c6364dcf8dc2 0xf9c587851498db 0x297648c8a5d0a5e)) (q (w 0x3b9a247c48f0ed5 0x31f477483b5071e 0x1c546814e5d83fe 0x38ec15b8ac09d0b) (w 0x115271dc6db0e1a 0x404c1a986fd0cea 0x24ac49686db0716 0x3e40da4ea9972e))) (q (q (w 0x98a756c5630b3a 0x346473385ef01d2 0x3a675b8c1b0d2e 0x3a410281a503a1) (w 0x3dc5f381390a56 0x164c1e888bd18e6 0xd4c8098ead0c8a 0x1a9c32682bd1692)) (q (w 0x3aa4388867f0d42 0x174032806111ea 0x39944f381cb10b6 0x145c49289150972) (w 0x11a422c891309de 0x1ddc74289290db6 0x20a441f87d51082 0x246408286d5107a)))) (q (q (q (w 0x38e443d892d0066 0x7fc5cb892b195e 0x24b471d8717123e 0x4144898e3910f6) (w 0x8140da88bc81d3 0x391c63980cf01ee 0x24848098b2b201e 0x3f54350864f0dd2)) (q (w 0x1c3438786e30cfe 0x21043bb845d08b2 0x1744f3883d1052 0x19c42d809911ea) (w 0x24a436a84b90396 0x244c0ff8caf09de 0x38e443d8a5d020a 0x696074857f113e))) (q (q (w 0x3c7c37482c11869 0xe2c80983b306ae 0x20a425c89e7034a 0x210441e8a5d0f7e) (w 0x15fc2b786d5113e 0x245448f873103fe 0x24a43738469124a 0x24ac657891301d2)) (q (w 0x69671c887b020a 0x35f428780e520c9 0x13bc29685251b6e 0x35f45ee8cd286af) (w 0x6925eec4ef0a62 0x414489892906ae 0x1c8431f41a597ba 0x14c069463f8a5a))))) (q (q (q (q (w 0xb8c29584d90132 0x23d409c805d10b6 0x2c3c5f38c6b1f36 0x227c52e81ff01ee) (w 0x1b5442087770afe 0x13bc22e863f123e 0x244c0748e3910f6 0x2f744958caf020a)) (q (w 0x14c60480d289b3 0x58c2954c09809a 0x216c2778c09186b 0x32bc71c887b18fe) (w 0x10c2604cbdd1256 0x338e826817119c6 0x1f74604884301b6 0xfd424084791a16))) (q (q (w 0x290c26c8c7307a2 0x20fc52e87770faa 0x15bc36a889f1082 0x18fc48f81ff0afe) (w 0x13bc4928915034a 0x11a471c887b195e 0x3a45ee892b08ba 0x1c22074c1051226)) (q (w 0x247c39884b91cfa 0x86c2da41a59252 0x24a432781a489b3 0x106c50c41a58dce) (w 0x13bc61a8bdd1256 0x30262548d1294bb 0x23d41718c751431 0xdc63f802d10b6)))) (q (q (q (w 0x3a463983d107fa 0x246436a883f0faa 0x32bc71c887b1ada 0x2c3c2e18bdd1256) (w 0x38ea52ec91f14ba 0x338c3ee4c758e2a 0x210c1e880db1a16 0x24545878dbd18e6)) (q (w 0x1ddc0ff84ef124a 0x20fc52187d51082 0x246408289130daa 0x32bc71c887b1ada) (w 0x10b2671cbdd1256 0x33c253819f190e 0x1df475e4c8781a6 0x25c16f8c868efb))) (q (q (w 0x1b842b581890efa 0x105c02680531642 0x216c0b1852b07fe 0x29744908ce30456) (w 0x20fc3ea857b0ade 0x13f448f81ff0daa 0x414657891309de 0x35b448c819901d2)) (q (w 0x38e443d8bdd1256 0x3612115cc75125a 0x1c846db86e11b26 0x13bc115852d0c7e) (w 0x3e942da422b9ada 0x21043bb852d18de 0x21ec09389191c56 0x2f744958d6d1c72)))))) (q (q (q (q (q (w 0x414489822b1252 0xad405c441789fa 0x19fc018871101a6 0x24840d2903918e6) (w 0x2454587862d1b7a 0x20f44148199124a 0x13f4093856108c2 0x1744f38593030e)) (q (w 0x19c42d88f51faa 0x105c48f84b90396 0x32bc11589291c56 0x22f40f28bdd1256) (w 0x24640828913203e 0x62471c887b1ada 0x35a15ac4ef0ad6 0x14ac02980d30342))) (q (q (w 0x23d47ea82b502c6 0x72c02e806710b6 0x79420b891f0972 0x15ac09388bd0312) (w 0x32bc27784fd203e 0x21ec6b689191c56 0x244c11589291c72 0x49e5ee892b020a)) (q (w 0xad627781631ba9 0x69420bcc691859 0x36c3168dbd1242 0x245409c8be70006) (w 0x278c0cc84fd124a 0x20a441f8a43106e 0x279c2b18487107a 0x12e40e5806100ca)))) (q (q (q (w 0x13bc11589291c56 0x41448981ff195e 0x2c8448f82b5161e 0x35b448c80e9024e) (w 0x38e443d8bdd1256 0x30b437387308007 0xffc24f846d0e12 0x279c2b180030a56)) (q (w 0x249448a891f03fe 0x66465784ef09fa 0x2464715883f0faa 0x24a471c887b1ada) (w 0x24ac08289130456 0x49c590848717ba 0x4e47d2400381d2 0x14b42928827173e))) (q (q (w 0x13bc0938b210006 0x38ac420877701d2 0x38e443d8d6d1232 0x2f74495822b1252) (w 0x31f47628e5c8007 0x7fc4f38b030b3a 0x247c243857b0ade 0x1b6c1ab8b21125a)) (q (w 0x1efc4f780030dc2 0x24a47158841106e 0x24546b689190456 0x24ac4898517124a) (w 0x38e443d810517ba 0x4ec5f3400381d2 0x1f742ce80f920ee 0x72c03080650a2e))))) (q (q (q (q (w 0x72406c41278daa 0x2d241c2829701a6 0xaf42b5864d031a 0x2c8427188bd0d42) (w 0x121c2c984951216 0x72c42d805d024e 0x24a425c89e71cca 0x1b6c63a88291232)) (q (w 0x1b54496883d0066 0x247c2bf85710afa 0x32bc2778925122a 0x7c40748bdd1256) (w 0x38e443d8003113e 0x2892082c1051226 0xe0828e390006 0xc5908dad1431))) (q (q (w 0x13bc0748bdd1256 0x143a001c1050a5a 0x217452440e99d0e 0x182c6fb410587de) (w 0x1c0908d94824f 0x185c7be418d842e 0x12041fd41a58b7e 0x28b459e41c98062)) (q (w 0xd1c14581cc8457 0xa5e26988c2839b 0x5ba15aced50909 0x40c45443578ba6) (w 0x409442d4385910e 0x21e22e9c1031232 0x336420e463f8a8a 0xfd404a84849187)))) (q (q (q (w 0x4ec09f8fba812b 0x4ec09f8738944b 0xe3c1c6873c9493 0x297636689a68e7b) (w 0x1414281847314a5 0x2c862098b629607 0xc6a5cfc45506a1 0x95c5e382b7856e)) (q (w 0xc6c1a38b9e990f 0x1afc13782e90b7e 0x3be07784f709e6 0xfec33d8d8f001d) (w 0xc042ef85dd08fe 0x1c2df835106e2 0x13dc27986bf04de 0xc3c077430189f2))) (q (q (w 0x2bf436440ef8602 0x9cc2df82e901de 0x1b8400740ef84de 0x3ac73686c91b22) (w 0x11fc14c8307023e 0x9d412185df0bba 0x3bc17485bf04ae 0xc6c38386c88603)) (q (w 0xba407280eb068f 0x3ae2df83010be6 0x90c2ee8299060d 0xa6472a82748533) (w 0xba42df80ef01d6 0x9d427d8be281d7 0x39b43338461060e 0x9147ee85dd083a))))))) (q (q (q (q (q (q (w 0xdc413a40ef800a 0xfdc14c83070cf6 0x3bc2ef85dd1cda 0x9641e582451fba) (w 0x16fc2f985f1178e 0x3d92077c0eb05d2 0x1a4422a80f3158a 0x16fc72f8c830db6)) (q (w 0xfea079c0ef05d2 0x17741228c7b1642 0x13ec22e867b1586 0xba42df8afd0d92) (w 0x3bc34280f301d6 0x39b459083c881e7 0x90c14c85df006a 0xc0607582e90b7e))) (q (q (w 0x3ca1a8ce810fbd 0x3f7420e40f38602 0x321c2fa80570796 0x16fc07982570d26) (w 0x3be07780eb05d2 0x13c48078bc50019 0x15c18d834d0d92 0x9d417485ef083a)) (q (w 0x3bc2df8cad1a9a 0x1e8c1e440f38d0e 0x389c3ef45ef8bbe 0x17d412c85ef048a) (w 0x3bc2df80eb01e6 0xf2c12285ee81e7 0x16fc2f985f104b2 0x20825cfc0ef01d6)))) (q (q (q (w 0x17bc1228bc5861a 0xa6428585de97c7 0x1c1c22a86c90486 0x9642fa80570636) (w 0x3ac17485bf17c6 0xd42077cb9f01de 0x3bc0798b211fba 0x3be07585bf173e)) (q (w 0x3ac2f7823d1341 0x106c5b140f38b7e 0xdc4343867a8533 0xfdc18385dd0012) (w 0x16fc1e4803518f6 0xdc44d085de86e3 0x95c18082751562 0xba42fa8e270be2))) (q (q (w 0x3bc14c80f301d6 0x1bcc33d43718b7e 0x9d436482570d12 0xc1c0048ab109ea) (w 0x177c2ee8e6d07ee 0xba418083cb048a 0x16fc14c80f301d6 0x3bc1b88415081e)) (q (w 0x3be339845481d7 0x2432079c30501e9 0xc0607586110c2e 0x31121b8c4f515c5) (w 0x142e122800907ee 0x142c31684f71905 0x106c17485bf06e2 0x1b522f7c301082a))))) (q (q (q (q (w 0x12f443c8b4d1e02 0xe2343c90f11fa 0x1a1c42c46898256 0x185c30986150bf6) (w 0x3e5a343c0eb07fe 0x46c18d84550486 0xaea379c2e902b6 0x325450080c9019a)) (q (w 0xc1c1be8b3308aa 0x9141fb812b0d12 0x1a1c04c86f30796 0x3ac2f585e705d2) (w 0x225a064c45d0836 0x1b545f38837108e 0x3d5a066c64d03b2 0x5b444b887d06c6))) (q (q (w 0x33607b81d9019a 0x3347f5835710f1 0x243c36a88410eee 0x11ec18380f70052) (w 0x17841c4887f0ce6 0xf2c364824507ee 0xc7409c815b0a42 0x17ec17485bf0636)) (q (w 0x184430b86130c2a 0x32420d80eb0bd6 0x3bc066c3010bde 0x9141fb85e081df) (w 0x1efc1d988f68713 0x76448786d51082 0xc0c14e85b9057a 0x64c57d80f50abe)))) (q (q (q (w 0xe2c17483111c36 0x17840e4843708aa 0xd3438184550486 0xe2431684f70d92) (w 0x17ec17485bf01de 0x17ac30b86130c2a 0x32422e841b01d6 0x32618e80cd0602)) (q (w 0x16fc00484f515b9 0x336064841505d2 0x13dc2b480f30bc1 0x16fc066862d07f6) (w 0x106c075861505d2 0x1baa066c0c90602 0x27bc488889d0b06 0x3be48786d5106e))) (q (q (w 0x4ac07740f38236 0x37e418380f30796 0x324066864d0bae 0x185c30985fb05d2) (w 0x17bc20d80eb0c22 0x3ac30b832111fe 0x185c309890e8193 0x3ac30b8d21019b)) (q (w 0x73a064c0c901df 0x3c446b40f3830a 0xfcc28940f1912a 0xf2c0ad87450ad2) (w 0x106c2778cef1b7a 0x32617480c901de 0x13bc064815b0a55 0x3d6316882081df)))))) (q (q (q (q (q (w 0x3d2098c1311b79 0x13bc61a813101de 0x3be06480eb0c22 0x3d6121837f060d) (w 0x9d42338257056d 0x24da098c0c905d2 0x1b8c0fb41939fce 0x3ac30b88f68393)) (q (w 0x3ac30b8d20839f 0x185c309890f01de 0xb1413540ef81d6 0x90c72242578582) (w 0xc0e1128be6856f 0x14aa1a6c1e51131 0xdf4098437f89ee 0x56c1bf436f86de))) (q (q (w 0x287a233c0c90713 0x4c422a831b0bd2 0x2eb2098c0eb05d2 0x185c1b7889d0ef2) (w 0x90c098436f81d6 0x2444174836f060e 0x90e07586170642 0x41341da901d0761)) (q (w 0x5c4612835306df 0x22ec12281e5060e 0x4e40b18161178a 0x119c19088790486) (w 0x20dc3df8777145a 0x23f44808e2b1082 0xba4366826711f2 0x185c18086110c2a)))) (q (q (q (w 0x185c07788ff01d6 0x2d4c15b424381d6 0x3694098868f1e52 0x22746ae82590bf2) (w 0x240441b8a2d175a 0x23f448886cd1c56 0x32430a85bf11fe 0x3ac30b830101de)) (q (w 0x22ea098c24301ee 0x2f9c48081e502c2 0x4c409c88790d9a 0x17ec12180f70642) (w 0x73a098c0eb0c2e 0x4ac5e241cf863a 0x4c40e7411b8236 0x3ac30b8613121e))) (q (q (w 0x19c452b82748263 0xd418881910bc2 0x1a4c56283070236 0x91428583130bf2) (w 0xdc40b18161178a 0x3ac30882e90b7e 0x185c1db81310192 0xd609880ef01d6)) (q (w 0x185c01a815b076d 0xd609880ef01d6 0x3bc01a837f076d 0x4c407586170192) (w 0x142c09a80f48323 0x3e8438b8a6508aa 0x1b6c294855f124e 0xc841db83710322))))) (q (q (q (q (w 0x3240778131006a 0x3ac30a86130c2e 0x38ea01ac5bf05d2 0x3f3437e40c98e0a) (w 0x17e420d84fb2016 0xc6c22a81a50192 0x96401a85bf1906 0x1552075c66f0db6)) (q (w 0x1bf47e6900b0676 0x69406485f30c26 0xd42df83a508aa 0x1552077c66f0db6) (w 0x402c30985e71f12 0x3d633785bf0bba 0x2d247e682912059 0x106c20980ef01ea))) (q (q (w 0x19bc12c80350b7e 0x3fd40e880b681df 0xa2c80585e1032a 0x16c5a48fcd0706) (w 0x236c19f817702f2 0x7dc30a86910192 0x17d47138bb70bf2 0x16fc07582ed01de)) (q (w 0x343378259006a 0x185470b855c8193 0x5440b185f5176e 0x16fc33780c900ae) (w 0x2292064c00d04b2 0x1ddc2e98171169a 0x89436a83031082 0x144c35f8bc1019a)))) (q (q (q (w 0x346c31f81ad2056 0x9bc26b85af0b5a 0x3f341498247090a 0x156c2ae900f0bc2) (w 0x4e40a8816302ba 0x2edc713800d006a 0x16fc2fa86150bf6 0xe9c7a840cd84b2)) (q (w 0x22402d80b71c36 0x22624284d70b5a 0x2edc0448cbd0ab9 0x17e434885f50c2a) (w 0x16fc2f0829304b2 0x251a044ce27006a 0x23d417b88451552 0x2de36a88410e96))) (q (q (w 0x251445b8e211365 0x1c341c580b71256 0x2912075c7310d82 0x26944d988d7108a) (w 0x24ac4a289dd116e 0x3ac18d838b016e 0x65c06581ad064e 0x22c0368bff00b6)) (q (w 0x2242998545090a 0x3f34149824704de 0xd480785e1045a 0x17ec5db8e27001a) (w 0x9642df85f50c2a 0x1b65e280c9019a 0x9645db8e27121d 0xc9c295855a8113))))))))) (q (q (q (q (q (q (q (q (w 0x22e1cb831b0d8e 0x22a44318bff1bb5 0x269c49b8beb1bee 0x390c83d854f1346) (w 0x20a441b86cd0b3e 0x1b5205bc6d5107a 0x22aa065c35f179a 0x15dc4328bff1bb6)) (q (w 0x20f44148df70196 0x32e36a883717d6 0x140c01180ff14a5 0x1b342a7857719d2) (w 0x32c48640eb945a 0x20dc234803b01d6 0x23dc48888f50daa 0x5dc0bc8175016e))) (q (q (w 0x17e433f85fb0b86 0x17d430a808b067e 0x9647138bb70b7e 0x22447f8035178a) (w 0x32400680cd00da 0x3caa036cbc51c4e 0x58c19f855d0e4a 0x724176831b02a2)) (q (w 0x1b4339827508aa 0x2edc2fc86150d22 0xd42df85f51c4e 0x1b65e2800d04b2) (w 0x19cc044d00f0bb5 0x179c34882750ab6 0xc6c38582ed0652 0x16fc1cb872506e6)))) (q (q (q (w 0x8ec77f82748117 0x2de30b8ded1caa 0xd42ad900f067e 0x106c20980570116) (w 0x2272045c259001a 0x32647f89111522 0xd1c36083090e19 0x1c743098af509f6)) (q (w 0x9642df808b0a86 0x2f1403680570836 0x303c6ce8d588117 0x155c196900f0197) (w 0x106c01a808b0aba 0x22e5e2806d0826 0x22da066cacd121d 0x265449589dd1522))) (q (q (w 0xcbc20d8d2a81d7 0x2f14036808b01df 0x24aa036c08b0656 0xcac07740f5982e) (w 0x2c44d240ef978a 0x32c19f4131932a 0x42c43c40cb806a 0x8b447f88f514ee)) (q (w 0x16fc19f86130bba 0x4d623f83d1006a 0x3aa0a8c43f1201 0x4d406540eb9a42) (w 0x32e0778bc5001a 0x120c240847d0569 0x1c2c1de82ba826b 0x179c38541758d22))))) (q (q (q (q (w 0x5de2df83bd0512 0x3f341e08c8f0191 0x16fc38585e70bba 0xca407a82ed026e) (w 0xd41b981770836 0x9641cb831b06da 0x3aa064cbc500ae 0x3241df83bb0362)) (q (w 0xca409b841b06da 0x19cc2df8035026a 0x14c1b9817504ea 0x9641cb831b05da) (w 0x340658bc500ae 0x1432064c0ef178a 0x19cc6ac40cb8d8e 0xc6c1cb8455067e))) (q (q (w 0xd4064900f0196 0x15c036800d04b2 0x2da036c0ef178a 0x11fc2ec40c9a01e) (w 0x185c2df80b7068e 0x1b406484fb1d3a 0x3412c841b00ae 0x10646cf406d978a)) (q (w 0x371c60740b784b2 0x184c2df900f0112 0xf5c6cc86d48193 0xc6c174833e81d7) (w 0xa84237876a81df 0x317c1da83b10de2 0x1b8c7f0413598ba 0x20cc47b41758d7a)))) (q (q (q (w 0x2ae20bbc9391286 0x15bc63c41798436 0x64673a85a70b52 0x1843c580fd1679) (w 0x72638b8e3a835b 0x3620e7c18303a5 0x185c4f041f7859e 0x90e02b834e844b)) (q (w 0x2c3a12cc71b1b61 0xbc40c54289825e 0xa2e10790048317 0x175215ac729140d) (w 0x1b845e042b78e52 0xbc639488a285d3 0x34b2181c53513ad 0x190433043098c1a))) (q (q (w 0xcee1ca90808643 0xe4a1a7c4cf2109 0x10045ec436d840a 0x86610c82ce86e3) (w 0x3222167c1e71fd9 0x9a415f437f81f6 0xafe033906884d3 0x1a72134c2690585)) (q (w 0x42c54042c38d36 0x4d662d81348727 0x36406882ab0171 0x261430389ca872b) (w 0x272c2ff89c08777 0xefe30189ca877b 0x119e467860311a9 0x11be1af84ff158d)))))) (q (q (q (q (q (w 0xa4c1c382910361 0x21fc75883868527 0xefe1df89da88ff 0x3400483cb18c9) (w 0x1b846c94481801e 0x11545f844fb8e42 0xd861b08d1089ff 0x1af457e82a70be5)) (q (w 0x120430689ba854f 0x2bdc26484d506f2 0x1c842fd868509f6 0x153e187870c8903) (w 0x2401686e104c6 0x1aec26484d507f6 0xb643338f270476 0x17ec2408d411b82))) (q (q (w 0x181c45743fb8e42 0x183c4ed4481914a 0x245e24555930a 0x174e0c281810ad3) (w 0x1aaa2eac03511e9 0xc0c1cc856707d2 0x1bba181c6990bca 0x12c45ed45d78ac6)) (q (w 0x9cc34b8ebc8bb3 0x56c71745e984de 0xe040d845eb8016 0x18541f885de8363) (w 0x16fc30a8a3e8bdf 0xa5e04c82968bff 0x16da316c5430f61 0x1cac37f463f8e2e)))) (q (q (q (w 0x18963128dc28c83 0x198626584d71e31 0x3dc08581b11245 0x1a1e708893c8363) (w 0x16e2344d04d0f25 0x86c33086938e2e 0x11846c689c28cc3 0x150c2db46618cc2)) (q (w 0x263436689c90e52 0xada34dc99d0162 0x13247d182f1034e 0x1a6c0e38f190986) (w 0x27242a187291be6 0x2674058898d0d9a 0xff431b89068993 0x69c81082b716da))) (q (q (w 0x1ca426485bd025a 0x263436689c90a86 0x340215bc99d0162 0xad434c83331f96) (w 0x272439482b705e2 0x267405886cd131a 0x378420f9060856b 0x11ec26786f70d7e)) (q (w 0xade22c85370e52 0xad439485370b65 0xadc5ea8f188993 0x14dc39481c70992) (w 0x133c20f42b7856a 0x11642d98de10a46 0x13544e144c98d7e 0x16ca31bc4590b66))))) (q (q (q (q (w 0x71c31b8f1917aa 0x2dca31bc717056a 0x1bfc0d889c706a6 0x21a423d847d09aa) (w 0x263429a897b0cc2 0x14e444685ad0a5a 0x3c620d8c2b50c6e 0x1dba34dc1b120fe)) (q (w 0x26dc7cd83d70726 0x139c4918f850216 0x1a6c23086dd16b2 0x1c5c2dc897b0362) (w 0x14b44c68539111a 0x21a431b82b50a6a 0x3fba0d8c6870cc2 0x38d46a08d670cc6))) (q (q (w 0x248a343c5fb1b82 0x31ac08586db14ca 0x19c0ec85af0d0e 0x14e4446871712f6) (w 0xad429a852d131a 0x21a415b89c90c6e 0x177a0d8c1b10cc2 0xad611f83f91cb6)) (q (w 0xb9a15bcadb0df9 0x370a173c26f04e6 0x1f47b345af8c62 0x18c62788d7080fb) (w 0x3dda31bc6cd13b9 0x1c32330c6e1030a 0x280c31b46878dc2 0x1a6e3918c628c6f)))) (q (q (q (w 0x176a34ec1e717cd 0x272a355c3e91eaa 0x52469d46f38d96 0x103422546f78a72) (w 0x115c6088aa68e07 0x1c2e785858f0b16 0x19f614d84830cf9 0x7ae25f81eb0b55)) (q (w 0x7d238dc7211a89 0x1e3c60341f5858e 0x1e2e2098cf28e8b 0xf823d8c1ff187d) (w 0x11ac3cb876b0f8e 0x11ae7da850087c3 0x1452200c40118ed 0xb7c16947c787ea))) (q (q (w 0xb7e07b8d3885a7 0x3b62410c47b0bc5 0x26e2040c4110102 0x36ba422c1f906c6) (w 0x2cda401c5911006 0xc6a451c4a90806 0x25a46f148db93f2 0x41aa491c913113e)) (q (w 0xd3e29a834f177a 0x3d24b4c4151c85 0x44c80a49a1972e 0x56c60b41139c56) (w 0x339a4dccb971256 0x26e44d089bb881e 0x305a4dcc62304a6 0x24ac12986231376))))))) (q (q (q (q (q (q (w 0x58c07a49d7972e 0x246a07acb9713ae 0xfbc152848d08d6 0x2d8435186a907a2) (w 0x27bc41480390766 0x20f407b87bf145a 0x1b545f38841106e 0xcc4968915124a)) (q (w 0x11ae0fd8b971256 0x1a8c1c5867f11b5 0x4e43df88290766 0x1b542358841107a) (w 0x3ec4490894f0c9e 0xa34147892903f6 0x98c7a3885b057a 0x210c11c807f1c82))) (q (q (w 0x9bc13b89b901ea 0xcc496862304a6 0x2e5c49583251226 0x3af207aca6910f6) (w 0x5d475e426f8d22 0xf82146c0f50c46 0x172c25682c50582 0x193c48f86a30d42)) (q (w 0x23942078921069e 0x19fc34289291342 0x9bc13a8341051a 0x20f44f189ef1052) (w 0x245449286d5106e 0x244c019892d084a 0x5d45cb892b064a 0x4c00280f50c46)))) (q (q (q (w 0x24ac68a8c168067 0x253c019426f972e 0x58c0ad88e50022 0x9bc4948f7f123a) (w 0x3d422a8f5f0636 0x94c5cb892b0c46 0x247a008c3251226 0x3e940018033980a)) (q (w 0x404067891b113e 0x98c3cb802f01fa 0x249415e82c50582 0x290c4208777122a) (w 0x2e5c4958e2b107e 0x193c493892c81eb 0x3d475286a3123e 0x1a4415c82750682))) (q (q (w 0x1441e88290cfe 0x5c4030805d17ce 0x21043bb88bd03ca 0x3af45cb892b1c56) (w 0xc6c09c811310b6 0x5d422a8f5f192a 0x21ec1298b971256 0x2464192891314d2)) (q (w 0x6e413540f58022 0xecc152834301fb 0x7ec0939017018a 0x12f40898067058e) (w 0x3d413b8e4110b6 0x1d843df8253124a 0x38ac41e88291082 0xc944898a6910f6))))) (q (q (q (q (w 0x4448c8b971256 0xd0c14180fc81eb 0x31c06283b3054a 0xb1c0fd8127202e) (w 0x1efc25e811300ce 0x20f441488410ec2 0xdcc38840c59c56 0x12ac35440fd874e)) (q (w 0x329c1c786830ca6 0x79452483b3103e 0x249433f80fd117a 0x1efc12985e5122a) (w 0x38ac41e88291082 0xc944898a6910f6 0x4448c8b971256 0x79452f41018272))) (q (q (w 0x193c49689af124e 0x40475286a3123e 0x20f441488410f7e 0x244c534887b1c56) (w 0x24645cb892b064a 0x19342e641018022 0x8d449683531692 0x329c3c28c7d1166)) (q (w 0x4ec52487330f26 0x1efc48a81e5027e 0x38ac41b89e31082 0x29a443d80111232) (w 0xb144928b971256 0x248400981010582 0x40649483251226 0x3f436385e70a55)))) (q (q (q (w 0x40445e40fd9c36 0x3d4129813901fa 0xca080c9211252 0x345a019c00317a2) (w 0x246c58a8127835a 0x22f40f281710066 0x1ddc129891501fa 0x20dc4f18a2d1082)) (q (w 0x2464715883f1486 0x21ec19289130022 0x4c5cb892b14d2 0x404490892901ea) (w 0x1aa413f842a81eb 0x3f61628653076a 0xb040de86450141 0x1ccc1d980df01ba))) (q (q (w 0x3e206ec7590e7a 0x2fa44f38d0b0b1a 0x24b4493891f0972 0x8d42e88f3b0ca2) (w 0x245449280dd0f0a 0x20fc52187d50f06 0x5c407e806117ce 0x20f441481e50eee)) (q (w 0x21043df883713c6 0x24845cb892b1c56 0x30145dc891e81bb 0xf4458a891b0006) (w 0xc440b088bd01ba 0x290c009810101ea 0x24a40628e2b107e 0x244c00889191242)))))) (q (q (q (q (q (w 0x24ac534887b064a 0x101a001c925172e 0x10c421a87cd0912 0x37609f816907b2) (w 0x1f5406e812702e1 0x2cf408485e50a2e 0x20dc51689e3162a 0x246c48a88410eee)) (q (w 0x290c00190090066 0x24644908e2b107e 0x2e5c49589290022 0x21ec192891303ca) (w 0x3d6470d403394d2 0x402401988bd11c6 0x24a4062885b0006 0x94c5cb892b124a))) (q (q (w 0xc944898a6910f6 0xe49080111232 0xce2e58b1b0859 0x2c5448d82891cb5) (w 0x248c16c803307a2 0x248448c838b08aa 0x1efc4f187d50e22 0x1b544208837107e)) (q (w 0x1af41ff841b125a 0x1a14791861d15e6 0xc9412980031802 0x24ac534887b0022) (w 0x3eb44214003972e 0x41346534033a012 0x7940b88c250766 0x1a8c09c86571532)))) (q (q (q (w 0x98c7af82bd0636 0xcc11f8e4100f2 0x282c30b8915124a 0x1ddc3df8b2b1236) (w 0x20a46fb885b1082 0x29a443d8e2b107a 0xc944898b971256 0x170c78a8e9d0cfe)) (q (w 0x24642f282530006 0xb7c63540338022 0x157c02e88b30436 0x22f475a826303ca) (w 0x8ec72082d7012e 0xe2c22a83a70622 0x185c440889f0066 0x2cac48d868f1416))) (q (q (w 0x20f44148df710b6 0x24ac534887b1c56 0x19fc1928913172e 0xc2e18f151d3a) (w 0x4448c85e504a6 0x316290831a8067 0x11547af8fe115c2 0xcc4968f7d0db6)) (q (w 0xc2df8e270c2e 0x3b245b8400384a6 0xce5cb892b20f2 0x440198003182d) (w 0xe5cb892b04a6 0x2b82008c57f1afd 0x1e3a019c27515fa 0x37677586a10956))))) (q (q (q (q (w 0xf62001c00311e9 0x41340b98171027e 0x302461284570fba 0x286207acc230bb2) (w 0xe5cb892b0006 0x16aa07ec3ff1005 0x15fc1b18101826a 0x28406f81be824f)) (q (w 0x5d62798e7e81bf 0x3d20dccd4904e9 0xa6c04f40f583ce 0xb8430e869a813f) (w 0x8d6104879c837b 0x3be2137c4611645 0x18244cd42838942 0xa6e1988002851b))) (q (q (w 0x16da16fc0230e89 0x1cac2d943318a5a 0x31c1a9808c869f 0x1efc3b080f7202e) (w 0x7ec033884118d6 0x3cfa046c2c71c56 0x25aa063c36b0432 0x24406942199182)) (q (w 0xf86082844887b3 0x269a203c5271789 0x18ac36c442b8c6e 0x4b408e8bc488d7) (w 0x12866758e8a891b 0x1486370818714c5 0x110a293c6cd1345 0x1b2c4e345d1881a)))) (q (q (q (w 0x195e18e80028ca7 0x39ca341c3251219 0x20dc516869b8216 0x1ec04880c68eb3) (w 0x58c0ad8bc4818f 0x207e36689cc9007 0x3292421c6cd110d 0x56c5de885b9c1a)) (q (w 0x150452d487b8a6a 0x227e366899c9103 0x115a45ec6cb12f5 0x329429548c18b1a) (w 0x17741f9867a91b7 0x91c30985bf181e 0x23965f683b491c7 0x21e247ac35513d5))) (q (q (w 0xfe447f454b8a96 0x3abc59489869227 0x16fc14c8900922b 0x16fc50b49198c26) (w 0x2f1448dc8ff0c26 0x1c0419689151232 0x36cc30985bf1aa6 0xd40018b111d12)) (q (w 0x2c44196891a922b 0x23fa48dc0350006 0x247601a80031622 0x247e17c80fb13ed) (w 0x22ec2bf901f1139 0x27b452189e9180a 0x23e448f87a10f52 0x24341af85c311fa)))))))) (q (q (q (q (q (q (w 0x35841ff806d0f43 0x9dc5e2803b1642 0x246c48e88e31652 0xd4001832d122a) (w 0x184c2df8d530e02 0x24447448db3145e 0xcb41978879065a 0x167c7f9854b0e03)) (q (w 0x3a2a5c32d0e02 0x2ca43708a2f0192 0x2442064c0350b7e 0x24641ff808b0f42) (w 0x2f1401d8d610832 0x155c47182770192 0xc196854b02ce 0x1c04744859f006a))) (q (q (w 0x1b8427c8d7a8117 0x19cc19682468193 0x3c1f48d59181e 0xbbc01a8a2f0192) (w 0x16fc0458b21178a 0x14aa045ce890c26 0xbbc27b83470e3e 0x22c14c8803178a)) (q (w 0x3a2430985bf1aa6 0x115436b870c8117 0x3263098e5515fa 0x91e4ed8b111325) (w 0x356433980c90e01 0x138a1a3c08b07ee 0x91c44944198936 0x24445888912848f)))) (q (q (q (w 0xd1c561832d10f2 0x22c74486130b7e 0x22e19780350006 0x2d44338829119a9) (w 0x184c2df8a230192 0xcb447b408b8116 0x240a045c3290116 0x1b1c06240c98a6e)) (q (w 0xa461fb8008818b 0x3241a3cdb51205 0xfde04586130193 0x36ca2a5c35f150d) (w 0x127c76d455791a2 0x3e7422e806c8daf 0x28bc36b800b000a 0x150c30985bf15ea))) (q (q (w 0x247ce46d78a9a 0x23dc2a588fe8e03 0x176c1e888790006 0x150c3868afd0ce6) (w 0xc3c34387010e3a 0x153438e86d70bea 0x28bc72a89030a86 0x280c2ab86130b7e)) (q (w 0xc3e01a808b0652 0x155c18785511205 0xcbc0a8408b8116 0x3a2401a83f70116) (w 0x2dd4774408b865a 0xc3e3058abe82a3 0xfde8018b830619 0x152e1af81ff183d))))) (q (q (q (q (w 0x15463b789ef16c1 0x41c7c387cf1819 0xf6e305806507b6 0xc322abc47d0831) (w 0x27d2186cd891bce 0xcb47fb46138b16 0x1c065498b9a8daf 0x2cf4542884d0dd9)) (q (w 0x1c7e1af87008ddb 0x1fb2376c64f0dd9 0x86c42c47a186be 0x50423c85bd057e) (w 0x17ec45d8ccd11fa 0x36d43168f6f1f6e 0xf4427885430e3a 0x334c28785151202))) (q (q (w 0x23fc2a1871f01ee 0xcb43d589051722 0xafe5b386d70116 0xd9c08187011209) (w 0x1b5c196808b113a 0xafe1918003057e 0xedc29b8f4d0db1 0xafc5018729065a)) (q (w 0x24047a684ea8b7b 0xafc50185bd0666 0xcb4486832d0116 0xcce4018406857f) (w 0x333a203c32d1219 0x2ff43e744018802 0x2e240b544eb86be 0x13ac200813d01f6)))) (q (q (q (w 0xd7c25c860b03fe 0x5ae2a5856f07b6 0x3c3c354817f0e15 0x1ddc4f78829101e) (w 0x5fe0ff876f0ee6 0x5a482683710fb9 0x292c385416981f6 0xd7c0ff816d1e1a)) (q (w 0x29b44e743db87b6 0x5a41ed876f02fe 0x152c4f8856f02d6 0x594488835f0c9e) (w 0x24040ff860b0972 0x241443c88f711fa 0xcb4045890911f2 0xc194832f080e))) (q (q (w 0xec18641698646 0x5ae47c84250e9e 0x1ef43a18a430e15 0x22740b5901700be) (w 0x242408380fb0206 0x23fc1af81ff11f2 0x3c3c276416b9622 0x1edc427870b076a)) (q (w 0x1ea4536874b1486 0x5c20bfc35f03fe 0xf6e78687990aa2 0x27bc7318f0f04d5) (w 0x1c2c40788050eee 0x389416082c507b6 0xf6e1af81ff076a 0x290c0b88f0d0e15)))))) (q (q (q (w 0xf6c3dc87bd0ee2 0x5fc609810702d6 0x2c4432788ff0a8e 0x24040ff81651222) (w 0x23e4482887911ee 0x101c196808b1212 0xc8c0018329065e 0x1c4c6bb416982d2)) (q (w 0x23f429d8daa82d7 0x22742bc88d3180a 0x101c196871311fe 0x5ac7e181690006) (w 0x28220b5c3230dae 0x187c6be850d1a1e 0x5ac29884ef0e26 0x22720b5c1690116))) (q (w 0x41408e88fd108a 0x334c6be850d0666 0x2c4447f84ef0a62 0x22c48288f71222) (w 0xc8c0018407065a 0xca40b586d702d2 0x20b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1474612),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,12987070831176628543513),(13,13023815693936053395461),(14,693328631907169929454030012421),(15,1315106069726666765),(19,7674638256168252850309),(25,124258908225708),(26,15504023733),(33,86441664369572614550798343),(37,1044962122310688903),(54,594281042772655960527213838468),(57,950370032562618505),(59,6198795139783477764230),(62,65289410570969868984828037),(64,534855084150575985353580265617),(68,71335183677961896652873934),(69,16711999717),(70,26587744553621736269081936162145378321),(74,8707822583874506072197),(79,130302598029444),(87,837764099362381959),(88,16979255381),(91,127008761307271),(96,623997044287571266022216900756),(98,968389931717607590),(99,497710233437109199591428989061),(100,1121523864993857632),(101,118761551593651),(102,1117024662406365289),(110,35536996200111713604464201476677827555177620119618),(111,3189374083966164815102150659086668480976650246),(113,77380587624796249010200663),(116,7859258812693931016216),(117,4464580495730469937225),(119,74960485221607612618047638),(120,41210753672992058462608421883798028408),(121,68010157743385838343037070),(122,7140101458947501073167453675315225),(124,168797668150216573936684183442075429158916),(126,60147638608557099930869782),(128,4237620758465098451033610514185888561751359520),(130,136905305677921),(134,1387164214124322821),(137,36574175336301699497377809),(138,87421711753363),(140,1031441426146336915),(141,1080963426908545158),(147,517287690242321588260864942443869596024861),(148,1031441426146566297),(152,1139547059529613432),(154,517282369375186869726752533728843304239136),(163,132504104460445),(165,36573843348944971653914646),(168,240180014953544966570481205268),(178,76473081297118850762317849),(186,1031441426146295955),(187,1040437074555830336),(188,132506251927697),(189,8707800064226833440901),(195,137453651599507),(197,968376734893375635),(198,8301958157964865118341),(199,9445872500154771120212),(200,479138343962291102634094280808997119688736),(201,136353804714048),(210,1139537714687090857),(213,9334836215053907296401),(214,841887784256970507512711421961),(216,1139537164662710374),(218,10330604557878645956628),(220,515039277887367902867051651208),(222,1085494517749522601),(224,36574175444402937182822425),(227,1153060607929049304),(228,2072801),(229,7647000798266015276209788128796680),(230,12819341489),(231,7010605009111549714574),(240,711654512695975969),(245,12987016787981905420305),(250,11806479219254303629329),(251,515041392917188862464918388872),(264,1013402285940146206),(268,16644776003),(274,1040457422299537541),(277,1878056575655550996),(281,881497936615941439803562860549),(282,8301994214252627615901),(283,1315106069726666756),(289,1035947224730230935),(291,623994323171112632275012427829),(299,34156065406625514898464798),(300,136905372786904),(301,137454121795735),(304,8597029514596345782420),(307,876630),(308,152464114477142015958780081212701322723377),(309,3910993502291873857566),(311,140753596367067),(312,633898146676441616215547707565),(314,12483674284),(316,96725429056282854917668884),(317,11806208975238846586912),(321,126457260597391),(322,77380144655278989489971345),(324,959353042293014580),(325,8301967182756440096913),(326,8412679134459850465366),(328,1031444175261311109),(329,623979814880757722742829326484),(331,61964864567030738534408327),(332,1044962122311327879),(333,12953395252),(337,86441664311034065799340054),(339,9261337509272361509036),(340,139103322202328),(344,113260906021007),(345,1153053460432142486),(346,8560320691625230762117),(347,1139548160517324957),(348,131402243891334),(351,136905305678049),(353,54504919637412299927791182603600052273),(359,3579060207449779937300),(360,132506654875825),(361,132503634845841),(365,106115355779217),(367,2150158272584468679683760567369749),(371,1080969476235993256),(372,17181663425),(376,9335174029560744943764),(384,127008962420848),(385,8892371100951109099721),(388,99136381775375726545518600),(390,7969952817074611994737),(391,279804977834523933116106801160),(395,75566202640642170125074599),(400,37480722248663321169739820),(408,1153045214095122592),(409,72544072545535535401287812),(410,16711360564),(411,15385147562959034818633),(413,968380033428332698),(419,1121523865060966496),(420,896320791397974151),(422,5829873724570430832665),(423,1139543211977146576),(424,1044962116941955204),(427,84632186827337429963423764),(432,11806479192864682352657),(436,16980517071),(437,106115557081245),(438,774706557619454097),(439,3568273057008499690310134700855043786350411785),(440,3579060206902842753046),(441,138001461330070),(442,117661972242516),(444,981897982156275784),(445,13134568226422340100169),(447,3209972179399069605907),(450,7895909108658213396501),(451,623979814880775734392358338700),(452,14430027923),(456,1432179320012808222),(457,1878047778421514265),(458,515045321926098099812703469702),(460,1085494519158989007),(462,12819202207),(465,16980517037),(471,11806479192865823432752),(475,139102583947432),(476,1044958823038181577),(477,9298194951023394496617),(478,9298194966416557285481),(479,9298240003512342618217),(481,1711436585461522509),(483,544997683828957251),(484,108311694327940),(485,109411205955716),(486,116008275722372),(487,124804368744580),(489,11806425149670160703520),(492,62870636581019528467644549),(495,1013429776953188485),(496,574474001664461023261922738312),(497,139103389237429),(498,6653432566578965862614287772098630),(507,527419282152768146927441199217),(509,72846082621487660850421865),(510,1026932878649892996),(514,3468379739159299039239),(523,2182537059191931829334084356843591552592367510482770460700),(524,8855513638850856059080),(526,963883583378350214),(527,1035941177416278150),(528,1044962122311327951),(529,1035945575865442438),(532,42041906555944420478323907749364359325),(533,16913186940),(539,954878033323925636),(541,1031449123667746969),(543,1139537711398584407),(546,7969952820925856006277),(552,136904768757975),(554,1564844),(555,15053020595190753755202),(557,112709740839044),(559,113809252466820),(561,9298244508218461790415),(562,120406322233476),(563,8855473070164419616798),(565,1153058409174204617),(566,12101532537847171063878),(567,126035128763687424691183637),(570,59152755433118627762520994345885483044),(575,623994324093630017333208785044),(576,8486403079601895841820),(582,1080981019094589574),(583,2150158271677700482952799449350159),(590,7637744768020833730696),(592,4612122896730717134873),(593,708121349692666187896366219278),(603,12987070831176427241489),(608,2271892346101135253292025345753104),(612,77380513756812893226721485),(620,1013428677374091409),(630,15089945617330784911409),(637,132506655138011),(639,17181843628),(643,3394583752918306299924),(645,76473007717344430653874309),(648,8449581680390569533588),(652,8523328117690885988497),(653,10330469431197724491796),(656,8080642288718942806148),(659,131955757621360),(679,17181917351),(681,977347095474798616),(682,9298239987019668201577),(683,8855513638850856026253),(684,33551602663459632861003820),(691,1040455223679312073),(692,8855419053362740609158),(706,2150173130585465956269840052797468),(707,959382183109795988),(717,262472306053458110236139733022),(718,262472003637517751443241058334),(727,1121528813467656393),(733,62870046294220767264604295),(736,15436906723),(739,12544258903614410760212),(744,70125667467950870096281735),(745,72543150154257864512987270),(746,127008962314292),(747,1711436584253612092),(748,12986944723789791436832),(756,1126031863674683579),(757,8486470663288825381011),(759,8523427210626784854149),(767,1040457422434017446),(777,37782916796576830470152224),(784,12987070831177568526416),(786,1121528813736173783),(792,1031448024424554697),(795,16912449623),(799,139103322177696),(800,1139543212715417788),(802,12101532538946816909380),(803,62266690225090521499615376),(804,12101951378661038481481),(805,1031443076219117701),(809,131956831363184),(811,1581108),(812,13134644787616005333065),(814,13429734148748914294828),(815,307042983687519092713074475052),(816,72544035665544439613612189),(820,9335137996365679403184),(821,139104396050663),(822,77380144830927622167199917),(827,1135039063399366828),(828,1080994217999302828),(829,1135039063399170220),(830,138554371768461),(833,16107708528),(835,17181663422),(836,2150116177182228783602249391816713),(841,139103322112160),(843,1080995317645164718),(845,12544348973407935045657),(846,36573843402976072084668436),(853,70126147164360480325681288),(855,9335034403677772824780),(856,77380144857964065217847501),(860,9445818460806728720560),(872,24764162152),(879,8080529676185585819798),(882,124259512541371),(886,37783101282028116576272404),(889,138553901154425),(890,636377653311096785366848798888),(891,123709487784083),(892,792359005730277243153231101984),(893,6653437518339196800118881595760708),(897,70125667467950870095790215),(908,139104194404511),(909,132506252386505),(911,4612194980714980483092),(918,8781690629361354981542),(921,1751936540138848260),(922,7010483411371720622227),(923,1769950938648330244),(924,1787965337157812228),(925,842261101920100502),(926,14352044306644888551455),(927,1823994134176776196),(928,3318039),(929,1842008532686258180),(930,2150158272584468679683760567369732),(931,229252201357332),(932,3514653),(933,3547445),(934,4868332964281059952614886513688712),(935,21763099804354644795244548),(937,3318025),(938,15089760920264280948740),(940,13909408034862441865241),(941,3318031),(942,3350799),(943,3481873),(944,3547409),(945,239478005787934450217542915456459301486157282133819396),(946,972895731106570441),(948,25994340227052891329839108),(949,262470492037476332793191841836),(952,3449113),(954,3514649),(955,3547417),(956,756690509506453525),(957,27807507699133690547486740),(958,137455128232108),(959,3547421),(960,3383583),(961,3547423),(963,3219749),(964,3252517),(965,70126220906302428157190279),(966,263407994123715282749315435502526718220154641978753055),(967,14352044320389790793794),(968,14499618272979467206722),(969,1783483730447679532),(970,20605326109423714648438051064108302364),(971,1819512527466643500),(972,1842030525603495980),(974,1013427028107010208),(975,3350833),(976,1535796196772585492),(977,8560320698775009263749),(978,3121461),(979,8301940153461960220805),(982,626473226597592412882832957588),(984,106390084249001693230407705),(985,137454121795765),(986,117112082825237),(991,3547457),(992,3252549),(994,218261112012886),(995,972894631258914949),(997,3318087),(1000,3023177),(1001,3481929),(1002,3514697),(1004,14942340130748496445506),(1005,3318109),(1006,14610298737421724516418),(1007,92368775725188),(1008,1026900988382969956),(1009,900800198816596040),(1010,127008023158985),(1011,229254349103124),(1012,3449173),(1014,187470759501844),(1016,117108659953811),(1020,15053475467550016503874),(1021,69219341984059482428383380),(1024,864771401797632064),(1025,131955824976004),(1029,16980582638),(1030,1134987379439861884),(1032,309519165776233364882236907537),(1033,196271215050812),(1034,3481957),(1035,118211795820694),(1037,2271899778577775274351287710793772),(1038,111225344864159682825822285),(1039,15436791929),(1040,8560320689428623818916),(1041,702645111263600673),(1043,123709488275654),(1044,3481969),(1045,963850593599782998),(1048,1035908187637710950),(1049,132506655137961),(1050,1008926177124515936),(1052,16778772591),(1053,34156213174254881670037540),(1057,117657945710616),(1059,229256563884092),(1060,1117012568181407864),(1064,1013428127752855750),(1066,1153054010859167904),(1067,8486484173537817460935),(1069,7969961825926087499926),(1070,118210721669252),(1077,968368488556241041),(1083,548888),(1085,1013428127350202515),(1087,138554573168781),(1088,1013427027905683604),(1095,10330559516384881221654),(1096,1387141674136117293),(1101,186922681524277),(1103,126458199482470),(1105,257522661590296898781246423072),(1112,13577884560991651110985),(1113,4464580475937247166496),(1118,126457259958344),(1120,1010191112170186327141122588703),(1121,9224335917139552092294),(1129,1589817402068475933),(1133,8043748805519661932694),(1134,139104396042430),(1135,125908511531209),(1136,132506252411087),(1138,279807698323392388059114111008),(1139,17614238573113873849913672600012554271),(1140,1441187618040832017),(1141,1139547610493493464),(1142,123709488275604),(1143,70125999545369695016329352),(1144,500916249433740747871160036878566971506754),(1145,563003284097843229),(1146,11363577191111498047513),(1149,14647097636781151133702),(1157,13577312602189103489072),(1163,959359089875525766),(1166,571997516975194785239882276889),(1171,16980385982),(1176,382842804113686548),(1184,137452846440607),(1188,4612194975767178092576),(1189,9445818463007362384041),(1193,1080989268317249641),(1195,8412670170691841892436),(1196,1387177408263856153),(1197,9298240002412830990441),(1199,8855464092651978825812),(1200,8523413693780588830886),(1201,76473450434678256271859860),(1202,1080990362527146085),(1204,1040455223410811033),(1206,1116972980930379896),(1208,1117003217701371920),(1215,12987070831177568067609),(1224,574473397201542199400822276249),(1238,12986944728737795022865),(1245,8560329699926144762006),(1249,1139542662556950734),(1250,111225344864159682288812109),(1255,11363649248705133256724),(1257,1139534414205222942),(1258,117660630065216),(1263,139105000063037),(1265,3416421),(1266,34156213174255431426113604),(1267,4464621025928227135520),(1269,1387155418501259289),(1271,3416445),(1272,37783101264009320020279328),(1273,26297272793355832021737497),(1274,4612172460519766851616),(1276,1071984270166614182),(1277,17181819091),(1278,9150490364358582894712),(1279,1261025489527685125),(1280,65892360838755939798630540),(1281,16913473660),(1282,138003206545556),(1285,1040457422433755271),(1286,1013428127551529110),(1287,7969952822025367494789),(1288,126456723087424),(1289,1387144422915022873),(1290,8006751685094735937600),(1291,8560320698775210991749),(1293,123314344747336099095494722),(1294,111225344855152483302383633),(1295,1949883),(1296,62569327476838052316414088),(1297,139104932921560),(1298,2150098845719631791801134525636612),(1299,1932097572764778528),(1300,29319919473864323226796049),(1301,64987179143083960426365063),(1302,3416405),(1304,9335137996365948010692),(1305,8707894651363880632489),(1306,1253440),(1307,524312),(1308,1153045213624918173),(1309,69218862422775455957721223),(1310,633901773527669405504108732564),(1312,8338612924540942614552),(1313,3514721),(1315,176475643224100),(1316,14647012049144898576388),(1317,194067829268500),(1318,972894631594926281),(1319,1387164214124249093),(1320,1031441426146369683),(1322,9445872508401713111244),(1324,8486529217774857560160),(1326,138552827412601),(1328,1153060609002873020),(1329,968384434159108228),(1331,756693258352181276),(1332,1253428),(1333,8560262140434176327816),(1334,3416373),(1335,126458870571104),(1336,1153060609002676381),(1337,414377898989232148),(1338,1535774206540029981),(1340,7969952819276588228755),(1341,8855464059666629992472),(1342,1071984270166769833),(1343,1387177408666705956),(1344,229253879201812),(1345,29319845709414273399390228),(1346,3514709),(1348,3449209),(1349,21542936680),(1350,139102919475354),(1351,703187724824897537175839735820),(1352,68725181423645),(1354,2398355985748044578848),(1355,563003283292266521),(1357,4612100396326712680473),(1358,4612100382582011887636),(1359,14020088508101866258492),(1360,1711436584387575837),(1361,1711436585461260333),(1362,1026930677478531177),(1365,16980492513),(1366,1711436585125814325),(1367,8560320698775009566884),(1369,16711352344),(1370,711652310518341665),(1371,1026913082406740077),(1373,3449161),(1374,35727322797486039980923081407970091016),(1375,279805884528888644087987830792),(1376,17181941998),(1377,76171182117838041390874820),(1378,139100905971886),(1379,229256563753020),(1380,4612122919274463854624),(1381,37783101264017566357487648),(1382,1080973873006977129),(1383,32644834507269867032854596),(1384,12987070831176427577376),(1385,1126020317795573917),(1386,9335097462319832735945),(1387,9335097462319832735908),(1388,1031443076219510932),(1389,139100905914525),(1391,229254349103172),(1394,1531277205324603421),(1395,37782916796576829731733536),(1396,8412616123095850721344),(1397,132506722296001),(1398,2398355985748044546068),(1399,1531274456545533977),(1400,12987016787981905764384),(1401,139104396042409),(1403,9445818464106941382829),(1404,1153058409375523029),(1405,1040450275608019076),(1406,16845750444),(1407,4612172442925433061408),(1408,4612172442924828983328),(1409,841829452995819715360890863620),(1410,1261090910939324424),(1411,12987016787982039638033),(1412,62569032400989367489888392),(1413,810733705034899477),(1414,563009333223923732),(1416,4612122914324849532953),(1417,8855464086055177527368),(1419,563000535318700052),(1420,58035080926042198874169369),(1422,229256563695693),(1423,1441249191900200992),(1424,1044962122311213191),(1426,1387155418031357977),(1427,1080956276055875657),(1428,137454121820307),(1430,3579091739247865233428),(1431,99136086640987943144570948),(1432,16779165759),(1433,103915996954781),(1434,279807698323500492044639010848),(1436,99136086627470547662479430),(1437,120410617405597),(1438,1531279404348022804),(1439,8560320698774472466596),(1440,563009331076177940),(1441,7379454324941129851014),(1442,279803768724205352552310767636),(1443,18135842811238431282331656),(1444,16980476092),(1445,71333560125763489279221905),(1446,756683907134595081),(1447,29319845686869884097691656),(1449,186930197864468),(1450,864776896871931929),(1451,1265562078530797588),(1453,1873533183140954144),(1454,1531277205324406804),(1455,12986944728738130567197),(1456,1711436585125814331),(1458,132506655170695),(1459,2039860),(1460,3394583733124747935764),(1461,154487558414356),(1463,127006479278144),(1465,34154847921514998585786385),(1467,19647332181193240051105812),(1468,1261089811427696662),(1469,127008962633897),(1470,57729344125858038400942105),(1471,16779165855),(1472,10330415389651463372805),(1473,7859159740101816459411),(1474,62870636653085369849487502),(1475,4612172453920750608409),(1476,154485410668564),(1477,2213847997219260776468),(1478,29319919505397767626555414),(1479,10330415389651463487507),(1480,37783101282028116039344153),(1481,1085494517279801510),(1482,169335864131637),(1484,235299515310100),(1485,1711436585461653564),(1486,118761551200325),(1488,11806479192865219412000),(1489,19647258394216945212899348),(1490,11806479192864883712025),(1491,37783101295547712826540092),(1492,4612172464368527114300),(1493,9445818464106941358256),(1495,1531292598487195673),(1496,99136086640974748803276808),(1497,72845455265533977341075592),(1498,1044962122512515238),(1500,123709488275652),(1501,120411020517574),(1502,118761685827731),(1503,1117010915222388856),(1505,102767107283366575700705300),(1506,131951194325124),(1507,1071984270167023791),(1508,9445818456959042052256),(1509,9445818456959042035872),(1511,756683909819277361),(1512,123709488275606),(1513,972895726811005060),(1514,1153040266292764879),(1515,6862963502527462686855),(1518,16711868629),(1519,515043811359164435578936770705),(1520,70126220906302428157116551),(1522,9298185943824139755625),(1523,4464580457792821968916),(1524,4464580493531446640672),(1527,70126147164342885991891080),(1529,130568600713360667660787765),(1530,140749166706847),(1531,125355601207437),(1532,1013428127148458119),(1533,8855360501617366343785),(1534,1878069771674361916),(1535,59847953106111429574983815),(1536,132506655146153),(1537,132506655170729),(1538,106389641527147772022104089),(1540,12986944720490987782175),(1541,102762421323924269040902169),(1542,99136086640987943144554504),(1544,123314603042287727034376258),(1545,1387177409069359124),(1546,12986944727639021322271),(1548,1139531116677685405),(1549,810733705035423879),(1550,968373436358566035),(1552,1531277205727518788),(1553,12986944727088862855199),(1554,10330559504839942021139),(1555,619036216301266860422110290054),(1556,981897982156210240),(1557,911158024905821670478988050469),(1558,2515281262251981731506388558430236),(1559,2072769),(1560,12987016787981905797152),(1561,136354877866071),(1563,968379483134885918),(1564,7932996253789706584092),(1565,13134644792564009181252),(1566,13135216812939207835715),(1568,36573843402994766265679903),(1569,15385147569556574478372),(1571,968391031363379357),(1572,5030552625516973389041000359534712),(1573,9150553421901131186296),(1574,19647332235236435579551764),(1575,103366241058964),(1576,17181941919),(1577,16980517023),(1578,16980517102),(1579,140754468872423),(1580,16980517054),(1582,114859759342597481028755488),(1583,1711436584052072507),(1584,17181917343),(1586,132506655170758),(1587,141295566585920),(1588,881519697280694527320983674912),(1589,4464580457792821952520),(1590,132506654875838),(1591,123709488275479),(1592,1085494518957662409),(1593,118211795779732),(1594,2072817),(1597,108312969494662),(1598,11806479192865621934111),(1599,99135754568056224505602065),(1600,56494056015493839417948360825565659140),(1601,139103389237426),(1602,76171551124778208997146814),(1605,3088713),(1606,1085495069048881318),(1608,968391031027835037),(1609,4464580475937112850464),(1610,968378385436033183),(1611,118761685672086),(1612,11806208967541325561887),(1613,7933032301282316247190),(1614,139104395993295),(1615,139104395632799),(1616,72845418376549429549342860),(1617,16980517052),(1618,981902929958609095),(1619,14610298723676822274079),(1620,9224444011777684455591),(1621,1085495069049110694),(1624,4219251282054889266484086431613062),(1625,132506655056073),(1626,15973769406),(1627,972895731106521223),(1628,17614096554156082378927485722017472516),(1629,16980517045),(1630,118211795796118),(1631,1139540459775164573),(1632,16174817452),(1633,257515709381282286892631638024),(1634,1603338648726937645),(1635,99135754586070623149301765),(1636,118761685926041),(1637,9150670547930928717944),(1640,136905372786785),(1641,136903627808916),(1643,16980582590),(1645,8855446076609772716231),(1646,12987070831177568526368),(1647,12987070831177568362525),(1648,118211594076231),(1650,29319919473846178935898120),(1651,8560329699925943435414),(1652,1878069770600489028),(1654,1076479072627450006),(1655,959376134184804486),(1656,968391031363379333),(1658,8560262142083443769477),(1659,972894630655205523),(1660,1080995317645164735),(1661,1153060608935772366),(1662,7969916788280344584325),(1663,118761685852295),(1664,1153058409375604949),(1665,140754468872397),(1666,72845455265533977341075596),(1667,139104395452573),(1668,53198639737299335484866695),(1669,871608923411475773052359835680),(1670,16644882519),(1671,1067478469435760772),(1672,11806208974138261053457),(1673,12986944721041146249247),(1675,107605171312670934074556420),(1678,70126220906301878401376392),(1679,12986944728737324933137),(1680,14362673273),(1681,16644374615),(1682,1153060609606951141),(1683,15436415063),(1684,14362673255),(1685,16644751528),(1687,1013428125672136857),(1688,940904556003774102237438550069),(1689,10330613570575056158737),(1690,1080989266169765993),(1691,1080990369707925609),(1694,15436415097),(1695,92370185019513),(1696,1035937876733272169),(1697,16644882600),(1698,1153054010859233481),(1699,1080990365681393769),(1701,8486529178192438960152),(1703,8412417925680926089244),(1704,1878056576125411401),(1706,1076480171736342663),(1707,1035937873579024485),(1709,92369648279684),(1711,1121515618656649288),(1713,16980123805),(1714,13577600837514064396392),(1716,10810269458237556883522),(1717,7859258841836291661972),(1719,1031443076219551945),(1720,1031448024021876937),(1721,77380144848956865694474416),(1722,12544240884268099248148),(1724,17181941932),(1726,118761551708293),(1728,10330415389101976133654),(1729,3578961113414436593686),(1731,1153054010859249865),(1732,972894630990553221),(1733,7859258841836291530886),(1734,1139543211976663185),(1736,1044962122311262409),(1737,140754267545831),(1739,140753663287486),(1741,1387155418501259293),(1744,118211795853513),(1745,15436030019),(1746,120410953269398),(1747,574468863618817452035002777672),(1748,16980582588),(1750,1040450275608510671),(1751,12986944727638753157151),(1755,118761685926023),(1756,1080994217999245484),(1757,972895730904801415),(1758,1031442526463230085),(1759,11363757346092111798297),(1760,1035953272043544681),(1762,9335137996365948010660),(1764,1153045214161789085),(1765,1531292598890307652),(1766,9335137999112780685444),(1767,14698127507),(1768,1153058959668330702),(1769,1387144422915022868),(1770,968389382498336903),(1771,118211795460249),(1772,72846340893922941463986312),(1774,139104999669869),(1775,633901773896442100760422064149),(1778,1031448024021803156),(1779,118761551274131),(1780,127558852591791),(1781,8449581680389965119635),(1783,3726625148993857298452),(1784,140751515803838),(1786,8781695141207319584934),(1787,111225344864159680946511889),(1789,120411020517511),(1790,137454457053343),(1791,1139547611097391305),(1792,72845344589573134576918664),(1793,1062977070777794597),(1794,36573843258877928318148633),(1795,11806353092076257116189),(1796,12986944727638752878617),(1797,8486475169637500305608),(1798,120411020517526),(1799,136354475016279),(1800,16980385985),(1801,70126147096801536703266948),(1802,16980517093),(1804,27918278760),(1805,97867676246166),(1806,116009618104470),(1807,71335183677961894102401192),(1809,123159664599136),(1810,96718677692073663508422681),(1811,127008962560169),(1812,137454054547615),(1813,206716307120201),(1814,1139547610493411541),(1816,1035942826683719814),(1817,1013429776953188487),(1819,279807698175895012607363776544),(1820,14430150809),(1821,2097405),(1822,12986944727638283509791),(1823,12986944728737324982289),(1824,8560068465856640852101),(1827,131957436235919),(1828,99135754568056224639754248),(1829,1062977070777532485),(1830,68010120926460533521105029),(1831,13134550210373489336356),(1832,954875284611965093),(1833,16980385951),(1834,127558852845743),(1835,9150666055327424184510),(1836,11806208975238309601309),(1837,124808865546388),(1838,3568289390562598732611920067987327424508715033),(1840,1031442526463664276),(1842,7464553207366021465375787568341009),(1843,75566682310031282101698710),(1844,1071983720276877513),(1845,118761685434439),(1847,9150666047628695289967),(1848,138003206561942),(1849,1531292599292960788),(1851,12986944727637813633041),(1852,136898996650116),(1853,70126220951341722898841734),(1855,1031441426750709908),(1856,8560329674633686073476),(1857,7859069666459330330756),(1858,16980517069),(1859,977398225181523992),(1862,131957302001805),(1863,12987016787981436035104),(1864,1121528813467664591),(1865,981899631222128785),(1866,9335178527109635367069),(1867,8449626716386238996644),(1868,16711843924),(1869,16644251768),(1870,130857387729065),(1871,1126020317459947667),(1872,16980435169),(1873,8892402627796626940069),(1874,111225344864159682557190192),(1875,140754468757692),(1877,111225344864159682556985361),(1879,14497276051),(1881,123709488275589),(1883,864795044384989340),(1885,119687567288493311217205314),(1886,16779165868),(1887,1387155418836803613),(1888,106390084249006641368277023),(1889,959382182505652357),(1891,963883583378350217),(1892,132506655170726),(1893,1071984270166999175),(1894,9187514494833447780552),(1895,309519165997544756919495245870),(1896,18777495598732707710884520403325591601),(1897,1387212600152334356),(1902,139104395698333),(1903,139103522553920),(1904,141304223498304),(1905,10810242428942808555524),(1906,15089914069593136472110),(1908,11806353092076257017881),(1909,1711436585126027349),(1910,972895730300870809),(1911,1035941177416278183),(1912,122406174444903459155132420),(1913,139103724904623),(1914,1878047777884643353),(1915,279807395833728110513388732462),(1917,12544240880419003080729),(1918,4787215711311954991283090314657960),(1921,1013428127954239648),(1922,18610672720312785016853349397329739785),(1923,1013428127618637984),(1924,1013428676904329361),(1926,15089828501747556081668),(1927,1711436585125765173),(1928,11363685297294435385397),(1929,72846304058987637320040653),(1931,9335079421528614609044),(1932,1035947774888738918),(1934,11806425149670295044141),(1936,13577312605488242360365),(1937,1085494517078237350),(1938,8486488680986473775304),(1940,119860593524904),(1941,17181917356),(1942,14020088505352482988085),(1943,14905446628856040955950),(1944,756690507694350397),(1945,8264952076524132671509),(1946,8855247886883912065045),(1947,17181425775),(1948,1711436585126076507),(1950,118761551470739),(1951,53199193144132843315757192),(1952,1531270607449260037),(1953,8892375605650248040624),(1954,208923115102268),(1956,17614096554156082120668585983861948447),(1957,1153060608331456669),(1959,1040442025512673415),(1961,1153060609606459566),(1965,111229993457177054635630609),(1966,139103724904605),(1967,1044962119156859049),(1968,99135754514013029111234565),(1969,1153054010859184288),(1972,126454038732824),(1973,1116980128896811128),(1974,762601289780547599211818008582),(1976,10330568530181138620436),(1977,5111761501465224958596606862622853),(1978,1589788262325731348),(1980,1139548161390158012),(1981,428359293447726618612752400430),(1984,9150598490336890331256),(1985,74961259836229473207877752),(1989,68010121088617062100770900),(1990,3023169),(1991,13577312604388730724400),(1992,15975272216736261414920),(1993,1080990367828877417),(1994,1531270603892400133),(1996,1139547611097374921),(1997,10330505479785952739345),(1999,1139542110183596189),(2000,139103724904655),(2003,126458870366295),(2004,139103590424767),(2005,9150233644881338966041),(2006,104464745939091),(2007,75566719199002082642485398),(2009,13577744987886713684072),(2012,12987016787981905371153),(2014,118211795820703),(2015,1013428677307007121),(2016,17181663391),(2018,26296350424615404213313556),(2019,1878047778220187677),(2020,8080394567646874599564),(2023,11806425149670294814737),(2024,11806425167262682431505),(2025,93098061459261193252405252),(2027,4169401061503622692881),(2028,1040450275608092804),(2029,9150666049822886010953),(2030,8560320698774204096645),(2031,8855464099249048592480),(2034,16644579448),(2036,9150296695277598482455),(2040,8264843959344669401113),(2043,16711483416),(2044,9445872489157440684189),(2045,118209446723743),(2046,1000352269977598010409617891360),(2048,9224453027219920642201),(2049,7859159740101682143365),(2050,7637807818416556523665),(2051,1040457422299799716),(2054,97867676172351),(2055,1031444175731146949),(2056,68916815457829984342179988),(2057,36573843402994766265679897),(2058,10330505479785952755729),(2059,11806425149670160539665),(2060,2213847997219529236502),(2061,9150485859658302169097),(2062,119687825583426245512011807),(2063,120410818732189),(2065,1126013170231779475),(2066,10330505459994743455761),(2068,1153045213960855753),(2069,6641530511650326749316),(2071,12987016787980898795549),(2072,12986944719391476154397),(2073,1031441426750709913),(2074,1035908187637710969),(2075,8449568166842304110745),(2077,15089733919008555704326),(2078,69218862422772157221511304),(2079,13134568226422339477509),(2080,1044961022799651021),(2081,8855473066865884733464),(2082,8412616123098266935360),(2083,8855473069064907989020),(2084,8486403099393105141824),(2085,8043730788922128744582),(2086,14647043593583743614985),(2087,8486403077402872586264),(2089,8855464081656862548032),(2090,8560262142083443753095),(2091,1040435979473903751),(2092,1085487370991116421),(2093,10330568511489306730504),(2094,8781505959233355628593),(2095,1013428127148851393),(2097,118211594469535),(2102,621521164172125038321384218824),(2103,123709488275615),(2104,13134590746619634556996),(2105,13134644792563942072388),(2106,18777495616069006712212121279420448798),(2110,8449626716386238996613),(2113,1044961022799544429),(2115,5571461702991948750868),(2116,137455128600769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2510082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240a0b4c71318a1 0x41619682bf020a 0x1f7a0b5c32d1205 0x37bc47e417f82b6) (w 0x280c1af810b120a 0x22c74c83b711ee 0x1cbc19180031a02 0xca4082861902d6)) (q (w 0x153412c408b865a 0x11440b5808b020a 0x21e4082861902d6 0x412045c32d065e) (w 0x25d2045c08b19a2 0x2c62082c985087e 0xd7c376416b8646 0x175c09342598216))) (q (q (w 0x13bc298850c824f 0xc8e59d88be857f 0x28a21edc7c70011 0x35542254401858e) (w 0x38ea203c4490bee 0x54c5e244518e26 0x262c75f88ac89d7 0x13ae2758afa8a77)) (q (w 0x13ae275814915f5 0x14622a5c4f10a1d 0x82c2dd440b8816 0x14660258be08417) (w 0x154647e83d711fd 0x16ee2d485631859 0x412a1efc3df19e9 0x16f626784c31c66)))) (q (q (q (w 0x112230ccab70de1 0x2442025c4130096 0x154203461f9e62 0x187c47b40498092) (w 0x3c006856880ab 0x15a626b84d8880f 0x174c0d4809109cd 0x3482544e7800a)) (q (w 0x1b5e6af89008c5b 0x261a36cc35515d9 0x133c20346ed9622 0x5c407d904c8e03) (w 0x42c3b78f9a8e17 0x1dce82681708e53 0x1c74386906d0e1d 0x13cc2de47ab8a6e))) (q (q (w 0xfb43188d71089a 0x101c71987028f8f 0x1f3e0458d268e07 0x16da422c5370b6d) (w 0x309c28748d18a6a 0x2d3472448e38dba 0x1f3c480491390b2 0x1ba437f8910922b)) (q (w 0x14241bd83530c9a 0x180451689e31dea 0x117452a45098216 0x246e045826e9233) (w 0x16aa48fd00f057d 0x127c56049219eea 0x13c05949238a46 0x129435b867d1612))))) (q (q (q (q (w 0x236c26286270882 0x51c35c8765194a 0x27ec66082dd04da 0x29e2027c7230d16) (w 0x56439a40b38a5e 0xb7610381598736 0x19f609683f518e5 0x186235cc57711fe)) (q (w 0x4b48018dbd06a6 0x1cd67dc88588c33 0x348a492c2b9019d 0x1ae43ef49298652) (w 0x326c0ea8f2900a6 0x5840ac901f20c6 0x13bc2bf889d072e 0x30bc488857711fe))) (q (q (w 0x1d0c5248b8e82b3 0x1ae62c984570fba 0x15fc44e820702b1 0x35020accc2f1222) (w 0x24ae2fd80cd15d6 0x19403087770d71 0x22ec36a81cb1082 0xc9c277887902b2)) (q (w 0xc7400189291202 0x24442bb857b11fe 0x16842d18563185e 0x24ac47e890911f2) (w 0x28da2d1c329121e 0x1ada496c3ab03ce 0xd4c1b5868d1e8a 0x1c8c2bf889d050a)))) (q (q (q (w 0x30bc48842e585ca 0x243425382e50d1b 0x216449689e70b52 0x27bc2d183971c7e) (w 0x1b5441f8a43106e 0xca448788fd1256 0x24a40ac890085cb 0x216a0acc2e51176)) (q (w 0x1f7c0ad8bbd0166 0x13bc2978cb71b12 0x23fc49489010167 0x24442bf8577113a) (w 0x38620acc159185e 0x2dc7398d47145a 0x1b0c27b83cd0216 0xc9c295804f10f2))) (q (q (w 0x243c3738f29194a 0x13e18e80030652 0xe5c3638d3f0635 0x10442958329121e) (w 0x2fec7018b2485cb 0x1fbc575874b1a6a 0x1b2c2fd8e73120e 0x42c194890f0daa)) (q (w 0x168c6e7804e8b47 0x42c586864d0eb2 0xb943ef832710f2 0x2cc47f831d0006) (w 0x13c0b1817e809f 0x79c0858b68809f 0x115c747890c82ff 0x164c2c68aeb100a)))))) (q (q (q (q (q (w 0x39cc5968907145a 0x1b543a186cb0bf6 0x79c3ac813f0276 0x242447c810b02fe) (w 0x28da0bfc329121e 0x290c39a42e58756 0x26c242883f09a6 0x24342e985a307d6)) (q (w 0x58419d81471936 0x2c3445d864d040e 0x195c172810b02fe 0x23fc02780050026) (w 0x13e0ac83970166 0x13fc42c83770509 0x2fa448684bb0e46 0x290c1cb81e715e2))) (q (q (w 0xca448786d5107e 0x24ac0ac83ab146e 0xca4487804f11fa 0x186434d88fe8137) (w 0x3ee442c80a30fbe 0xc9c486800310f2 0x51c18e82dd03aa 0x26c45d820702c2)) (q (w 0x20fc51689ef1486 0x13c49586d5106e 0x5641cb8329121e 0x2a5c32b404f8d1a) (w 0x30bc488832710f2 0x13e690804f113a 0x26e28785870ab9 0x13e194804f121d)))) (q (q (q (w 0xdb40548e4d1ab5 0xb6c1e0837706d6 0x1c3437182e9043a 0x13c4818725072e) (w 0xf0477e855a828f 0x193c15e9063120a 0x10cc35086a707fe 0x20fc41e87d51052)) (q (w 0x23f44958e2b169a 0x3724267847908f6 0x16e42538df11e52 0x1afc387867f028e) (w 0xba4193870d0d7a 0xeac51b83970e4a 0x3844488821d063a 0xca4487804f1206))) (q (q (w 0x23fc2798512828f 0x31ac07b810b1402 0x23f449581e3169a 0x133c23c847d10b2) (w 0x243c6f88f2909ae 0xe5c39282e90652 0xc7400183ab146e 0x22ec0278903043a)) (q (w 0x194083816e82b3 0x51c0ac85b882df 0x13c481821d0e4a 0x240c39285b8828f) (w 0x421c1594159809e 0xca448781db072e 0x51c44e86990e4a 0x72a0bfc04f1206))))) (q (q (q (q (w 0x38ac42c8b4d03de 0x1a1c35f8f2909ae 0x22ec1cd8e291be2 0x2b3443c877902fe) (w 0x16dc468853911fa 0xca448786cd1202 0x1a6402789030e4a 0x5642538147113a)) (q (w 0x76e2968d2082b3 0x13c4818329121e 0x16da0acc15911fe 0x56402789030e4a) (w 0x351c207905e82b3 0x1de4480817f019a 0x1a64194890f0d9a 0x21e41d58211028e))) (q (q (w 0x13c48181590442 0x23fc3f28d2082ff 0x34f4194890f02fe 0x24020f1c329121e) (w 0x416c21981391cd6 0x20fc3bb87d5204a 0x38ac5a684bd1082 0x243c0f188fd159a)) (q (w 0x51c44e86990652 0x88443c83ab0422 0x240c0ac822310b2 0x5fc47f81db009e) (w 0x13c4818329121e 0xe5c6368d3c809f 0x13c4868329121e 0x22743bc8b5c809f)))) (q (q (q (w 0x5662048eec828f 0x34820bfc61b1be9 0x13dc3ef41db8a5e 0x2a920f1c80311b6) (w 0x21a103cd410732 0x38c2013c0d7004e 0x25c5c280cf009a 0x15dc07c42118506)) (q (w 0x12a42588501167a 0xc24610842d00c2 0x1f7a110c3d7198e 0x37a111d0031706) (w 0x4134524816d0546 0x244206fc06500c2 0x15842b78f291d0a 0x324435c8002850b))) (q (q (w 0x10cc66383d100c2 0x1ddc2d083e5085a 0x20fc3ea846d1082 0x8c52442db89fa) (w 0x37c218817302e2 0x39743ae87c305b6 0x30b422b878f0fba 0x1e0c3bb87bf03fe)) (q (w 0x20fc3ea846d1082 0x2432011c19909fa 0x8c2b1828513ce 0x7fc48488f91812) (w 0x1f5448980bb1486 0x13c47b86d5107e 0x2244164402387fe 0xc2b784570f3e))))))) (q (q (q (q (q (q (w 0x2a456d8b331222 0x16a425384a9004e 0x109448488f913ce 0xd4c45d82050176) (w 0xbe2013c2a1057a 0xf4464880030f6a 0x404c01385a1085a 0x81411183531926)) (q (w 0x7fc0b380231176 0x244c52188410e96 0x20fc3ea83ff08da 0x243c02788f70daa) (w 0x13bc20d84150116 0x33bc6e980028047 0x31d4593402781ee 0x9c63983d1085a))) (q (q (w 0x1f541ff88410e96 0x13c47b86d5107e 0x244420d808b121e 0x8e011889d0afe) (w 0x306460e850b0fbd 0x17847698b48804f 0x42c5a9866f0b7e 0x16fc79480270006)) (q (w 0x241444e89111832 0x8842bc85771176 0x106c01188ff01ea 0x1ddc48488f9082a) (w 0x20dc51688410e96 0x20fc3ea83ff1486 0x3484045890f0daa 0x4042011c08b121e)))) (q (q (q (w 0x9e6de83f51f92 0x13bc3ef80911d86 0x240420a841b183a 0x109447f812f0d9a) (w 0x20fc3ea8913040a 0xffc045890f0daa 0x2ccc62740df8006 0x244122812b1a0a)) (q (w 0x157c48089051fb2 0x37c27e86cd0442 0x167c48488f90006 0x20dc516842502ce) (w 0x16ac25381c1121a 0x81452181ff0046 0x1b5441f87d51226 0x22c487804f11ee))) (q (q (w 0x9c63940df87fe 0x6e2013c2050122 0x21c0c58bb305a6 0x4d2043c2050fbe) (w 0x9c043412b8bae 0x21e25384150836 0x21c0c5c12d1d05 0x2bbc47f8d210836)) (q (w 0x28b4212816701be 0xffc3ea8913106e 0x8c2d581c1121a 0x1b5441f8a4303fe) (w 0x22c487804f11ee 0x49c64f8910810f 0x21043df81ff11f2 0x20fc521883713de))))) (q (q (q (q (w 0x37e045890f0daa 0x7044868c9f0c3d 0x22c4878023010e 0xc06f804f11ee) (w 0x24342d3874b1426 0x22ec043889d0382 0x290c01185ab0952 0x243c36a8841107e)) (q (w 0x13c47b81ff0116 0x2d0c5fb80d2810f 0xa2405c8c4f006a 0x187c1af829f0006) (w 0x4d43b582bd06a6 0x244462f8c5d1cba 0x105420d868518aa 0x3d42c6890111fe))) (q (q (w 0x12c404381b31c12 0x169c48684a70952 0x244c01181c10b56 0x1ddc4f787d51486) (w 0x210441b883f0f7e 0x23e4045890f0daa 0x7fc1ff81671212 0x34f4212804f11ee)) (q (w 0x304425f87548047 0x241c045890e810f 0x15241f6899081bf 0x1d945268f28824f) (w 0x14bc5dd84ef0a5e 0x4be09780028373 0x3ca2110c21b1089 0xd3a111cbc91796)))) (q (q (q (w 0xda4794824589aa 0xa266b48d16850b 0x5ae194857702d5 0x3fdc48882db91fe) (w 0xb960458ecc85bb 0x116417283e7057d 0x22c4838d2905ba 0xb968268b80857f)) (q (w 0x4f475d80150e71 0x5cc4bf8a8f0286 0x1dbc402874902da 0x5608187471732) (w 0x23fc2778db7122d 0x38346dd8f288287 0x49408b87df02a6 0x50c2bb8b170006))) (q (q (w 0x24443e789010a7e 0x3dc15f832911ee 0x21e40b58910822f 0x35f43ef4125822e) (w 0x23fc27780e502c6 0x23fc2778525024a 0x67c0ea4125824a 0xb6c43c414383ae)) (q (w 0x45c48a81250a62 0x195457341179222 0x11847924125896a 0x45c66982dc82d7) (w 0x67e1758002822f 0x33a15fc56f1591 0x34a2067c1d3039a 0x7360458907022e)))))) (q (q (q (q (q (w 0x74e0f8810304f1 0xb6e270872b1471 0x1a4a16ec4d71f15 0x57407942eb841e) (w 0x3ce05182eb05ba 0x2b6c01480a9019d 0x2f147bc809109ce 0x1b740c79023132a)) (q (w 0x132c26e82dd0ba6 0xb6c10784d70b5a 0x2632067c2eb01e6 0x33c31f40f38d96) (w 0x2d545f340cf841e 0xb6e317890e831f 0xb041a281b704d5 0x25245d283b10a36))) (q (q (w 0x1dfc0cd87770f7e 0xa0dbc36303e2 0x90400142eb86fa 0xc1e18380028483) (w 0x4da099c2f30265 0x47c001413785e6 0xc161828002823f 0xa18ec31f0005)) (q (w 0xbcc19f423d847a 0x92e179824a863f 0x2c62193c3810005 0x2ccc001433b85e6) (w 0xd3e5628002867f 0xa1bbccbb0005 0x3244001437d993e 0xf9662780028703)))) (q (q (q (w 0xa1f3ca0f0005 0x4a400143eb988e 0x11e61798e128253 0xa23eccf10005) (w 0x33bc00144b59b16 0x13861798eb6899f 0x3cca273c9630005 0xbcc585450b85e6)) (q (w 0x16861798f348b0f 0x387a2d1cf170005 0x3f74001461985e6 0x59617981648c37) (w 0x1bd2130c2610005 0x3d4c001463f85e6 0x10fe179843e8caf 0xa346c2f32055))) (q (q (w 0xbcc1c346939e7a 0x1a6e3d98002870f 0xa35bccf70005 0xc0400143e387c6) (w 0xa4e17982928603 0x306a08dc11b0005 0xd400146dd85e6 0xd6179847e8007)) (q (w 0x49a082c2f30209 0x3904740412785e6 0xbce12982ef1ebe 0x17ba23fc64d1681) (w 0x55c41545ef8b7e 0x188c68e46f582ba 0x32a42fb47358106 0x108434786bd0d86))))) (q (q (q (q (w 0x2acc44a4755882a 0x270c1888a0c8eb3 0xcb404583b7124e 0x2772178ca0305e2) (w 0x2b0a178c2f10392 0x144406086c305b6 0x150417886e707da 0x1edc0fa40c19102)) (q (w 0x251445b836317fa 0x403472c43b790de 0xfbc4b684b501da 0xbcc37084f10ad6) (w 0x1134225878b04a6 0x243c39a86231092 0x22042a08bfd0f6e 0x3b64a28363137e))) (q (q (w 0x3af2179cd0d1349 0x204c838444b8cfe 0x27245ce83630c9e 0xedc10788d701da) (w 0x26fc4ec85410f3a 0xbc44a288b70182 0xedc05d897081db 0x13741db44b5937e)) (q (w 0x3044df84b501da 0x405a076c2f113b2 0x3c244378bfd0f6e 0x27221dbc9450a82) (w 0x12d633f868f1076 0x1c0c2fc82610c75 0x12d4252804700a2 0x34183840d045a)))) (q (q (q (w 0x152c36386c30b7a 0xd7c349850f061a 0x21bc16383b706a6 0x1d644a280ed1e12) (w 0x26fc32788810a82 0x30617889d90182 0x1c9444082e91091 0x30606087252052)) (q (w 0x1c7448d9029080d 0x1c02060c8810182 0x9862d980ed8986 0xba638e854d1236) (w 0x15643b583dd20e5 0x1b0c42842f1854a 0x2c02183c961081e 0xede0fd830d858e))) (q (q (w 0x2124051818108b5 0x198480281d503a2 0x25121eec3a71ed6 0x36dc5e944b59ee2) (w 0x13bc759850f01ca 0x1c42261c52d17a2 0x14a4347872d0632 0xc6620785230d7e)) (q (w 0x3e0a2a5c57b0249 0x14bc3b2454d9b12 0x1a3c72b45f989de 0x1b7401483ca8c77) (w 0x379427985bd0886 0x18c46b883ed0f8e 0x1a4e29a8eae8b7b 0x1c0627785351af9)))))))) (q (q (q (q (q (q (q (w 0x32dc380871b1789 0x1a4e349853509de 0x2152380cd7d0d19 0x1b8438447038412) (w 0x3acc6e68bb88e13 0x269a320c6930c82 0x265c4da88d920de 0x2c605886368e5b)) (q (w 0x3be64a8d2f01dd 0x3cac6ef81a51785 0x18de2cf86db1dc2 0x1cd649d8ae91875) (w 0x140c3c286e901b9 0x2a8c33f823705f2 0xc74e8b250216 0x251c58e87350b86))) (q (q (w 0x1d2c49f892f0c6e 0x27bc4f18a2d1082 0x1b5441e8829106e 0x24cc2cf81770c1e) (w 0x24d206ec08b128a 0x200c00980dd1d66 0x1ba65b783071066 0x1cd44f188371c55)) (q (w 0x22c4a289330c1e 0x42c7a080dc8e6b 0x1b5441b8a2d146e 0x183c4a387350006) (w 0xc1c499859f02ee 0x376045894516de 0x2dbc1838637146d 0x366c450463781ba)))) (q (q (q (w 0x193437f83531e96 0x1fac3a588150b96 0x24ec57486370fde 0x3bcc7958657034a) (w 0x183c06e86db1dc2 0x5dc5b783071266 0x37604589450b3e 0x2f4471c86e910f9)) (q (w 0x37647b80dd126a 0x5de207862314f9 0x6963c887ff0b31 0xfa433286270bb5) (w 0x2ab423b865c860f 0x33a22ccc35f0dde 0x11be2bb8b1708de 0xfb4226862b1a55))) (q (q (w 0x13bc08c8073206e 0x18ac48746378a92 0x11ec33d4657824e 0xcf4519823b1996) (w 0x13c436183ed1d2e 0x2219ec6570c6e 0xd9c3a346578932 0x49c30a881e8cbb)) (q (w 0x18b2093c33d09de 0x28cc224847b0932 0x1b0c2a483ed0c5e 0x18dc08c807309e2) (w 0x11e456a8656867b 0x34aa32bc6c30892 0x49c32b862b09de 0x18dc039854907da))))) (q (q (q (q (w 0x4a419e811909e2 0x1b2c4574073a066 0x13cc50b81328233 0xfb428685150d86) (w 0x32093c62700e6 0xf3418380751bb2 0x379c36184f108f2 0x189c1f6850d0c96)) (q (w 0x131451d4127824e 0x13cc3168479079a 0x1742094c62707da 0x143219ec00d098a) (w 0xfb409386b7079a 0xcf4268905488f3 0x186c36183e6867b 0xfb419e847887cf))) (q (q (w 0x49e313812707ce 0x49e09384f11add 0xc8e61483231141 0xcf627984f10c59) (w 0x1b2202bc0570691 0x13c4094419f833e 0x14bc601881e8253 0x76c0934349824e)) (q (w 0xa6c48741db8692 0xd268038d0c8537 0x151c29781db134a 0x8f448743e7824e) (w 0x76c093854707ce 0x29fc25b826888f3 0x213c624874b10de 0x16ac46b81350fe2)))) (q (q (q (w 0x163c2c58591076a 0x2b1c56487b7100a 0xd7c4e8896b084a 0x38941c883b4826b) (w 0xbda1c8c35f03fe 0xd7c52344d194da 0x76c27e8a1508f2 0x29fa278c425024e)) (q (w 0xe4440d8b610f4a 0x312443784f11a22 0x1e4446b87af0fe2 0x25ac2e1858f0b22) (w 0x15ec2b7835f13a2 0x28542a981ff026a 0x269423c842509fa 0x76c4d986990a5e))) (q (q (w 0xe4609385410a8e 0x16a45b084af1035 0x1ea43a58a43109e 0xed2132c26514fe) (w 0x290c3db85a904d2 0xd7c17b87a914da 0x41c3b1426983fe 0x1ddc3a58d1105fe)) (q (w 0x12bc2d4880f0f7e 0xdfc1af826504d2 0xc1c19e426583fe 0x9a61f68e7f1cb6) (w 0x4745c58c491fd1 0x41f418f44af81ee 0x39fc72d83070252 0xe44132886f095e)))))) (q (q (q (q (q (w 0x170c09a856f0af6 0x25ac34c807307da 0x7fc29789a513a2 0x15042a389b30aa6) (w 0x13f450a847906be 0x4a6212812703b6 0x1ce42d484b71d75 0x1ea402f80631486)) (q (w 0x9a407b82ff168e 0x129c26f84c510de 0xdfc1af89d112d6 0x10942a98a1503fe) (w 0x26942a089b309fa 0x49c297854703b6 0x134423c406388f2 0x4a425088b6826b))) (q (q (w 0x4d43db83b5057a 0x7fc23c835f00c6 0x13f42128553142a 0x15042a381db1366) (w 0x38544ee4063824e 0x49c2a381db00c6 0x76c4878325045a 0x18e1f381270a8e)) (q (w 0x235c31880ed0469 0x7c40f289b3116e 0x2254031894503fe 0xb6c82a412780e6) (w 0xfb46c48de712da 0x26cc31880ed0a82 0x4cc14d412980c6 0x1854211413580e6)))) (q (q (q (w 0x4d40028a17088a 0x14547df86c309e6 0x15040ec83ed0a1a 0x26cc31880ed0d26) (w 0x7bc437812700c6 0x1cc44a8129116e 0x4d608e8dea8253 0x2cea0edd03d121d)) (q (w 0x18c14b8407067a 0x235c0fe886f03b2 0x4a40f988b703ce 0xfda0f7c073112a) (w 0x76a063cbc5018e 0x1c40f784c7081a 0x76403189d9018e 0x235c0fe886f024e))) (q (q (w 0x4a40f988b703ce 0x22dc5288073112a 0x1cc44a812903e6 0x31e09689fc80e3) (w 0x396a093c4bf059d 0x31e1f68a51018e 0x4a609a864b13f9 0x2abc0158a5113f9)) (q (w 0x31e06381290882 0x75a093c12712e1 0x1c647d481299c8e 0x1a34073812711ae) (w 0x27740b280290266 0x1c40b9876f0cba 0x31c45b810300ba 0x1cc44a806313b2))))) (q (q (q (q (w 0x1fc0ba8bc481cf 0x39c031804f00ea 0xd7480b897081cf 0x1dd43de80e7128a) (w 0x174038810302e6 0x1cc44a80c7116e 0x243a063c06313b2 0x205a063c0c7063a)) (q (w 0x398401489fd01ca 0x27f2063c0c7134a 0x15041f685150052 0x1432014c0c71366) (w 0x15041f6802909e6 0x2f12014c0c71366 0x18c730847d023e 0x26941828348818f))) (q (q (w 0x8f474b40e791be 0xfb40738e5b121e 0x3b416d844c81cf 0xfb44d985410c62) (w 0x5208fc02900c6 0x7dc45b8367024a 0x274444a896b041a 0x395c3488bf4802b)) (q (w 0x3ee443780150e62 0xe74375884d1486 0x167c4fa859111ae 0x5644a89dd13b2) (w 0x2f1409682b5121d 0x542bf88b714a2 0x120c23d864d0826 0x2b0c2ed82950d56)))) (q (q (q (w 0xfb42df8615200e 0x2774031802900e2 0x47c46f89a501ce 0x237c4d28d0d00e6) (w 0x39c0b28d0c802b 0x269400a8073112a 0x3c4c794401591be 0xa66a08aa5040e)) (q (w 0x2f4a038c15517a1 0x37ec6be850f01ca 0x1a4c56680291c1a 0x16ca039c52d09de) (w 0x135429680e58e42 0x13bc6d684fb1e52 0x16d2073cd3d0a5a 0x2564488411f841e))) (q (q (w 0x133c0c588e3113a 0x135c20388271b6e 0x5b41ab81d91e06 0x3dc349852d09de) (w 0x21043a5877718de 0x1c443c80730daa 0x14b4277850f01ce 0x14b46d68d3c80e3)) (q (w 0x365a038c07109de 0x1c469040738e42 0x39e020874280e3 0x2b32092c4bb1359) (w 0x38e448040298052 0x9f455641278d9a 0xc7a099c35f076a 0x4d6369804f024e))))))) (q (q (q (q (q (q (w 0x31fa0b2c15f1ba9 0xa40bac6d51916 0xfac1c088fd07a2 0x1b3448080711206) (w 0xc6a0802283b7 0x140b183fd0a56 0x115464241ef91fa 0x36f41f285c105d6)) (q (w 0x1a6c0f7846518f6 0x118422e86e12046 0x13bc03889030da6 0x24041c0812f10f2) (w 0xc4c82e41ef8d9a 0x324c22a80ad0d2a 0xd4c175833f0a56 0x2a9479483e50046))) (q (q (w 0x13bc6de83f5006e 0x240c43c88f703fe 0xe0447e812f00e2 0x2402097c6cd1202) (w 0x14aa014c6cd0052 0xe04277812f10ba 0xa401186cd1202 0x23f443c80711206)) (q (w 0x13c09a86e703de 0x7bc0ed412f824e 0x4d4373812f10b2 0xfac0938879009e) (w 0x4be09a86cd1202 0x4bc44e80551541 0x1b9c0388903009e 0x1f943708028825f)))) (q (q (q (w 0x23cc483838b190a 0x1b5402786cb11ee 0x240403889030da6 0x212c54486e70d9a) (w 0x36f43ef4135825e 0x2d9437081870316 0x2cc5528acd0052 0x227436589070daa)) (q (w 0x4bc4258a89026a 0x2412014c6cd1202 0x30b44018dbd18d2 0x3dc28983d10c8a) (w 0x1f54521813917ce 0x20fc2b1852b13c6 0x38ac0e08023106e 0x243456681ff13ce))) (q (q (w 0x24246b18c7511ee 0x23f427784fd11f2 0x21e40cc80711206 0x240401489111bae) (w 0x192428940b38d9a 0x18428d80f701f2 0x32f40e5813900ca 0x15f42b887770faa)) (q (w 0x279c0118841107e 0x2b3425c8e2b0382 0x23e44848c75121a 0x2444366890109de) (w 0x22740f988fd0052 0x23dc03889030166 0x49c43c4071809e 0x13c47b407180e2))))) (q (q (q (q (w 0x49e4718ca48167 0x244452681b90822 0x13bc038852f0052 0x247a014c6cd1202) (w 0x5ac716863d1246 0x13bc0458c750e26 0x1c6014890f0a62 0x1c4c652846b1231)) (q (w 0x14c45268f990372 0x1c42778029121e 0x2f4418887aa80e3 0x240c3498531068e) (w 0xa44878071022e 0x243c04589071a52 0xd5417c40298052 0x82c03b80d880e3))) (q (q (w 0x25c5eb87de80ef 0x1cec16980770122 0xc9a03bc14f022a 0x73208ac35313d6) (w 0x1b2c487811788a2 0x37442648f28825f 0x14dc13785b317aa 0x1b2c48741358c4a)) (q (w 0x4d62f28135029f 0x53a046c4bd0119 0x4bc48181350e3a 0x4d60858f9a825f) (w 0x243a0c5c35f1de9 0x76e36681b98f9e 0x36fa0f7c12f1a51 0x38ac0f9c8410e96)))) (q (q (q (w 0x23dc01488ff03ef 0x22c4878003009e 0x21e448681c91222 0x7bc48381fd91fa) (w 0x82e0b08528840f 0x157c07a80231176 0x1ddc52182071206 0x38ac6908841107e)) (q (w 0x23e4484890d019a 0x241c045890f11fa 0x21e401488ff03de 0x2472103ce150047) (w 0x8d6059820d8052 0x13ec39086b11e51 0x24041cc86110d0a 0x996045890f0d9a))) (q (q (w 0x81c48882351206 0x7bc48388790046 0x201423785d48047 0xa447f88fd024a) (w 0x24042538076840f 0x169436682131176 0x2a44402889d1d82 0x81c42c830108de)) (q (w 0x23dc48889030aee 0x1a640278e1504ca 0x7bc483808b121e 0x1de011802911fe) (w 0x3ca2103c4b90c41 0x2a44706889d0ad2 0xa447f800302aa 0x87e10f85391f7e)))))) (q (q (q (q (q (w 0x20fc52182071206 0x23fc47e890d1c56 0x243c03b8d210046 0xa40f789070116) (w 0x22ec32380ee846b 0xebc1da838b03d2 0xc4b4815506be 0x2f3c0fa889d042e)) (q (w 0x8c1d5823510b2 0x240c42087bf1a42 0x38ac41f8a43040e 0x22c4878077121a) (w 0x23fc47e81ef120e 0x2442077c0b30052 0x81e07781f58392 0x8d65a4838306d9))) (q (q (w 0x22ec11a867106d9 0x2d7c0f68859113a 0x81c48189e7024a 0x38ac41f8a4311ee) (w 0x244447f88fd121a 0x3484011815501de 0x241c045890f00ee 0x8e027802903de)) (q (w 0x21ea03bc08b1a55 0x146422187df07d2 0x14d418180ed07be 0x103c30a85bf0ace) (w 0xac41084e881df 0x1124749849b20b2 0x1462015c3f119ea 0xac3ef804b1aaa)))) (q (q (q (w 0x39a430a85bf177a 0x3ca2015c0ef081e 0x2444025cad50842 0xac29e8879041a) (w 0x3bc48188f70b7e 0x8c30a804f00ee 0xc5a103c1ef120e 0x81c106c4f50dc2)) (q (w 0x8c03b85ff081e 0x8e0f789070b7e 0x103c2ff85bf0419 0x18542df804a80ef) (w 0xcec001404b80ee 0x12c4888577009e 0x1dc015853d10f2 0xa447f80ef1206))) (q (q (w 0x1b543428acc8057 0x243c001846f106e 0x244401488ff0116 0x199c72585008097) (w 0xa4c42582750fd2 0x2b3410986ef143e 0x3dc73b86d510b2 0x21e44028837113a)) (q (w 0x11bc548835f162e 0x23f40018bc71622 0x24442bb808b121e 0x23dc025802911fe) (w 0xd3a025c04f0056 0x1a843268b490c7e 0x38ac25c883d1052 0x1a4471d890d019a))))) (q (q (q (q (w 0x23f42df867f0d0a 0x12c045890f0056 0x19c431f8b4880ef 0x395c15782750006) (w 0x13c70a8e3b143e 0x1dc2df85f30116 0x3ca2025c59f0096 0x19c433782750dca)) (q (w 0x12ac35040778b7e 0xf0c0d2849501df 0x2f1c03b89111dd6 0x20dc41e89ef1052) (w 0x242448680cd1c56 0x23f428b802311f2 0x23fc045890f0056 0x17c420a804b0052))) (q (q (w 0x240c132864d0b7e 0x2a0441b40778096 0x21e44868e2b0216 0x3abc30c85391d46) (w 0xdc63d84370006 0x1dc2ed85dd07a2 0x22c487802b11fa 0x12c481802911fe)) (q (w 0xde2df8ecb0be2 0x177203bc5391991 0x13ac09080350526 0x1a140fe8539042e) (w 0x12c48185bf009e 0x2a4444e86e7006e 0x7d401488ff0056 0xde001804b1206)))) (q (q (q (w 0x167c7e8838b1cad 0x37f474a404b8116 0x176476883b2819b 0x16342c981ed1882) (w 0x20fc52188410f7e 0x3afc47f41218daa 0x87c48841a58052 0x13c045831f0392)) (q (w 0x39bc47841ef8006 0x7b409085d90716 0x33445d858d0b26 0x23e448489110db6) (w 0x20fc52180230b86 0x69444e883d1052 0x21043a588f70006 0x23fc045890f0daa))) (q (q (w 0x243448184b90052 0x7b41d388ba8047 0x15dc39885ab0566 0x240c25c80230dce) (w 0x243418f815503de 0xc41f8a430c22 0x17ec36a804f11ee 0x243c01588fd006e)) (q (w 0x8e01488ff0116 0x18b435f8b7f0319 0x1dc4b484eb1c1a 0x12c48185390dee) (w 0x37dc43c867f02aa 0x22740118859026a 0x13c47b8003034a 0x1ddc3df8611121a))))))))) (q (q (q (q (q (q (q (q (w 0x20f441488410e96 0x23f401b85fb0daa 0x243c01488ff0056 0x14dc79240238116) (w 0xde13d88b28057 0x148c2d984c910ad 0x4bc48340778d7e 0x6e469080238046)) (q (w 0xaa011c0231202 0x33b2015c08b08c2 0xe2c62c41218622 0x1edc25c8e07121a) (w 0xd7446987e70b56 0xa447f81f9021e 0x4aa097c04f11ee 0x1f7a095c48b06be))) (q (q (w 0x14f40aa807d0dee 0x54c5fc418d842e 0x3cb43c6418d831a 0x15dc6748c431292) (w 0x6960f689ef0c9e 0x13ac18c8cfd1e51 0x2eec48681eb10b2 0x103c29e8eed1176)) (q (w 0x14f40aa807c8373 0x34f4659853d09d6 0x3bda03ec32f121e 0x2c1c50e838d0b26) (w 0x290c4148fd111d2 0x20fc41e856d0f7e 0x12fc36a8be91082 0x241447c890d1a6a)))) (q (q (q (w 0x7ae01488ff0046 0x7ac0f7ccb31a79 0x23dc42c832f121e 0x76410a821314ce) (w 0x634481819900fa 0x6366ff81cc80fb 0x3920f5c1ef121e 0x240c0fac53509b6)) (q (w 0xbc435141eb83d6 0xecc1b08eeb1f1e 0x278c4f7882918fa 0x210441b883d0f7e) (w 0x22ec3278d350daa 0x7641048911121e 0x1c5c38e8859179e 0x24242d98f090b6a))) (q (q (w 0x241401488ff11f2 0x243403e88790046 0x14d402788f703d6 0x1aa4368890e83fb) (w 0x24442fe871d0c9e 0x159c154890704de 0x129c26e80ed179e 0x8c482853503fa)) (q (w 0x13c47b81eb121a 0xa941a18ef683fb 0x324c35486a71216 0x20a442087bf1dd2) (w 0x20fc52185a9107a 0xf8a103c1ff0daa 0x4e4207888f0b82 0x3a4c27a8e0d1776))))) (q (q (q (q (w 0x24443bb8207179e 0x1b542bb856d1082 0x241447c8d3517d2 0x7fc0f5890d0046) (w 0x7f4481804f11ee 0x1f443c802911fe 0x126c67c420d894e 0x22c0e68cd71016)) (q (w 0x3e401e84a2842b 0x27fc5f381710ed6 0x5f445d81390b26 0x13d45468c191b4a) (w 0x2f3c16285a91d26 0x1ddc3c18a430582 0x210441f8911040e 0x10f42bb856d0aea))) (q (q (w 0x34d41068be90daa 0x23e44848215121e 0x7ac4868023120a 0x240c02788f703fe) (w 0x21e401488ff03fa 0x33ea106c4a700fa 0x1c4c66b880b0242 0x145c04581cd0dae)) (q (w 0x7f448181eb084a 0xf9412081e28243 0x3b941a0811b04ea 0x22ec61184570ed6) (w 0x2ac05680a70582 0xdc4598ee910b2 0x1a3c1c5804b094a 0x24240a789070c76)))) (q (q (q (w 0x21043df820d11f2 0x1b5441f8a431d1e 0x48448780231a6a 0x7ac486802911fe) (w 0x23dc0fe890303fe 0x116403e8879009e 0x454204848708c2 0x34d436a88410e96)) (q (w 0x23fc090890f0046 0x1f443c81eb0052 0x21043a58114806f 0x36c3a7404b8daa) (w 0x2f3c16388bb17be 0x16a410386b9057a 0x140c01f856d010e 0x42c447823318d6))) (q (q (w 0x8c48288f91212 0x28b44208777084a 0x290c747883713c6 0xa447f86d5107e) (w 0x12543c840ad83fe 0x21c3a885a90d42 0xfc81f856d00d6 0x28b45f38c6b0a06)) (q (w 0x20f4414883713c6 0x1b5441f8a431d1e 0x9cc1738cb0810f 0x1403d845d032e) (w 0x8141248679000e 0xf942d181af052a 0x1934746808701ee 0x12c73286fd10b2)))))) (q (q (q (q (q (w 0x23e448486db006e 0x20a40ff8425120a 0xa447f86d5107a 0x243c0118d35015a) (w 0x7f4481820d0242 0x7ac486804f11ee 0x41d2003c07d10f2 0x1ec466e81a51e72)) (q (w 0x3a3c41b89ef0c9e 0x7fc36a883f1486 0xdc0038910806f 0x240c090890f1a6a) (w 0x242402788f703fa 0x23fc011890511f2 0x1f443c85170052 0x37a003c1eb121a))) (q (q (w 0x8c4828d350bfa 0x12e43ca4037921a 0x1f619386fc8097 0x1d44322812500d1) (w 0x3fc47d87370fba 0x182c610822b0216 0x1bfa034c651145a 0x1c5c55589271f3e)) (q (w 0x10b40208068810f 0x293a034c60b0972 0x303403480ad8222 0x1b6c03e80871206) (w 0x2424326864f1222 0x21043a5855111f2 0x20fc52187d5106e 0x182c01488ff0daa)))) (q (q (q (w 0x8c482800711fa 0x278c2e5804f11ee 0xa42a886d5106e 0x241400388fd0c16) (w 0xc9c6d440698046 0x324034890f039a 0x8c34c808b0c7a 0x1f6034890f000e)) (q (w 0x204442c871d0441 0x23f429b88eb1222 0x241c48280290aa2 0x8c34c808b0c7a) (w 0x243c19488f7000e 0x201407a40c980d2 0x21e445d85090ede 0x1c4c511853f02d2))) (q (q (w 0x1f40648903039a 0x243c04589070c7a 0x23e4484869900d2 0x1c2a888fd11fe) (w 0x1a601189050052 0x73403ecedd1945 0x2432064c069121a 0x244207fc06900fa)) (q (w 0x1b5441b80ff19d2 0x1544064890f154a 0x23fc0038023120a 0x3a4479440c98052) (w 0x2434003802b0a6e 0x3fe064890300d2 0x85c29c81c70445 0x11dc6a8411190f2))))) (q (q (q (q (w 0xa400388fd11fe 0x1b5441b8023120a 0x172c23480ff121e 0x243c36a883713c6) (w 0xa4003855101fe 0x3fe2348023120a 0x2414552860101bd 0x3fc06fc8fd0046)) (q (w 0x1cbc11140ff800e 0x1c0158069121a 0x45606489030a6e 0x23f447f85090e51) (w 0x8c48280290aa2 0x45410b887916ce 0x2434397822110b2 0x1c064890300d2))) (q (q (w 0x12241844115829e 0x29a443c411b886a 0x278c47c8d17035a 0x241459e80210aa2) (w 0x1b5441b8a2d0046 0x23f401488ff01be 0x241c045890f000e 0x46c1444121822a)) (q (w 0x139c4888dcb0242 0x23e4484822d0042 0x240c034890d0aa2 0x1f544f180ff0192) (w 0x241459e80f7107e 0x1b5441b8a2d0046 0x454483808b121e 0x23f401488ff01be)))) (q (q (q (w 0x2fc1da40ff800e 0x3fc2e740bd817a 0x8c48280290aa2 0x243c36a883713c6) (w 0x37c08a89070116 0x1c842db40bf800e 0x3bd443c82170a72 0x243401488ff06be)) (q (w 0x20dc064890300d2 0x241c045890f0daa 0x2fc00380df022a 0x1cac1c9811081ff) (w 0x20dc05f80ff1222 0x241c045890f0daa 0xa42a888ff022a 0x1a44868023120a))) (q (q (w 0x1c06f80c91206 0x76c48040078166 0x45c4814007800e 0x43c19a406985d2) (w 0xa447f80bf8ef2 0x2d12064c007113a 0x2e9a07fc57903f2 0x23ac48880550b06)) (q (w 0x32407f89030a6e 0x1a447e85510c7a 0x8c482890d006e 0x1c44e802911fe) (w 0x23dc04581db1202 0x141c5b340698652 0xca400388ff00aa 0x8c48280290aa2))))))) (q (q (q (q (q (q (w 0x24040158537050a 0x244202ac06903b6 0x23fc02a8583050a 0x1a4003889d0052) (w 0x76c480802b0a6e 0x227401488ff017e 0x4bc1be4055800e 0xa0432f8c231176)) (q (w 0x2054402837b1c9e 0x2a0c3f58a2d0962 0x1b9c45180c91aea 0x240c0e6857903f2) (w 0x23f42a880df00aa 0x227401488ff11f2 0x241c19488f7000e 0x1a6401189050116))) (q (q (w 0x16bc481405580d2 0x76c4808055031a 0x7bc480405580d2 0x1a602a890f03b6) (w 0xddc488858315bd 0x227402788f71f8e 0x8c4828551000e 0xa447f86d5106e)) (q (w 0x1a406f8055121e 0x6e402a8d42809f 0x28b452188fd028e 0x2fa441b883f0972) (w 0x23fc2bc81f90daa 0x2404003889d0052 0x243402a890f03b6 0x2a7a034c04f006e)))) (q (q (q (w 0x8c48289110c3e 0x8e027890d000e 0x14d438b82a904c1 0x24442c18022817f) (w 0x1c44e802911fe 0x1b5441b89ef0392 0x13c01b8055121e 0x1e05980691206)) (q (w 0x22c78c40238672 0x10fc61940299092 0x13e3378406806f 0x2e82013c12d004d) (w 0x224c4d889db03fe 0x8ec00340559286 0x2ce314800680d3 0x326445860d1105))) (q (q (w 0x1a06fc35f17f9 0x20dc06f80ff863a 0x1b541cb887d1116 0x2a445c28872821f) (w 0xffc02e8433094e 0x8ec50582630572 0x94c30b8e9d1c4e 0xebc15e80071482)) (q (w 0x7a43df87d510a6 0x22cc420883f03b2 0x21d436688870daa 0xc1af85bf0bca) (w 0x22244018bd08223 0xec40038ab5044a 0xd7c34c83a70716 0x2a2c1cb887d0006))))) (q (q (q (q (w 0xe9c22a8111110a 0x43c1c5839710fa 0x2dec7638bee8007 0x185c713823b1d2e) (w 0x2214001800704a6 0xe2c08785bf0222 0x11541d3839710fa 0x43e29a8f088007)) (q (w 0x2902001c0031ed1 0x410c30785bf0d9a 0x1a64001860314f6 0x44660180068007) (w 0x3c8c441840f1085 0x222c43c860d04a6 0xc4498f690222 0x64460488e6822b))) (q (q (w 0x46e1298006822f 0x2224090c833000d 0x3da407f835f1882 0x21d40018893022a) (w 0xe5c43e838b074e 0x10b400b80e68007 0x103c4284017886a 0x213c698850481cf)) (q (w 0xbe43d4874b150a 0x1a08ac35f0216 0x193459a4125865a 0x51e2e486a0825f) (w 0x60a2800100d5 0x1a0a7ce9d000d 0x18d400341698c3a 0x21043df8100831b)))) (q (q (q (w 0x20fc521883713de 0x64612a80068203 0x25b20cbc23d000d 0x1a0a4c14902a6) (w 0x28cc0034153849e 0x22ac0ee8864834b 0x26fa0d6c1e11196 0xc9400341af802a)) (q (w 0x108435e90888373 0x187423d8835039b 0x1c24168894b037a 0x6f600386850e46) (w 0x6f44cc808b1c1d 0x76e1af831c837b 0x22cc0f2832b1111 0x32d4465838b03b6))) (q (q (w 0x5dc4bb860d16fe 0x1af460189a90d0a 0x24e457989b51802 0x388c04589b3037a) (w 0x5de003808b1366 0x10442778da1024d 0x79463088c8824f 0x181430789c8837b)) (q (w 0x7762a08d8883b7 0x77e0f881df10e9 0x77e0ef834d10e5 0x2ad446581e51111) (w 0x5560aa816103c3 0x78e4118ff11111 0x7a646b81e51129 0x22520f5c251000d)))))) (q (q (q (q (q (w 0x344a0f7c8b703e2 0xd6c772876b1822 0x18a451841f183da 0x81e131800683fb) (w 0x1a106c5d7057d 0x1b3c01442158c66 0x116c22f84650d9a 0x1c9c10a8af88053)) (q (w 0x20341bb8bc4842b 0x2f140fe8006842f 0x328a0fec3c9079e 0x1d2c17c821f86a6) (w 0x1f8430686d51082 0x2f1410a896d03fa 0x85c3da80291056 0x7f61e4880d079a))) (q (q (w 0x7f41bc852f0a19 0xf341e480291056 0xa622d846508be 0x25b41e78c712069) (w 0xa43578bc51bfe 0x203422f845b08ca 0x119422d845f06f2 0x7f61eb83928053)) (q (w 0x562076c4db01d9 0x1c7448d41598a7a 0x85e0b086f4842b 0x3d8a110cbaf0161) (w 0x4b41ed42238e42 0x8ae22c8f12844b 0x17aa11ac08b1ba1 0x1c8427f423b89ee)))) (q (q (q (w 0x9063218558847b 0x3aa124c08b1909 0xf143a240eb8c1a 0x20629e8080849f) (w 0xfda128c3c505bd 0x1c5c62b4253840a 0x9860458e5684ab 0x184a131c35f0e8d)) (q (w 0x183c04642658ade 0x9a625f8400811b 0x542139c6550585 0x4247ca415183fe) (w 0x9ee2a085bc8213 0x1a078c08b01e1 0xb5c003427d85aa 0xa1616c80068503))) (q (q (w 0x1a11cc239000d 0x185c003428985c2 0xa5e31780068527 0x1a14dc623000d) (w 0xb3400342af85c6 0xb0e1658006856b 0x1a12ec25d000d 0x21400340838106)) (q (w 0x1e603c8006810b 0x1a037c06f000d 0xcac003407580ea 0x93612680068597) (w 0x1a11fc23f000d 0x97c003407f80fe 0x97e2b78c14800f 0x20c20cbc1970bbd))))) (q (q (q (q (w 0xb361e58bc518ca 0x17d2167c13b2099 0x1b2c41882d18236 0x1f8c5e2818d079e) (w 0x7ac40042d38796 0x46c0b48caa85ab 0xf3c5e286cb1062 0xb5c73c896c85af)) (q (w 0x2f140b4835085af 0x27bc2eb810085b3 0x290c2d5848b106e 0x7fc64942db907e) (w 0xb8600c82fa85bf 0xb8e08d8169040d 0x15545f28ec90775 0x10ac2ff86f285cf))) (q (q (w 0x1a140bf42e985ce 0xba44ad83bd0856 0x1e1c7e942e785ce 0x28b40848f6085d3) (w 0xbae41f87d5106e 0x24c140807901b1 0x1b5408d82e68127 0x374c4e58a6d106e)) (q (w 0x2d2178c1030d96 0x106c1e581d50126 0x418c2d8849f0b5a 0x1c3438880330a4a) (w 0x1b1c1778dfd0492 0xe9c18d83730d8a 0xad413a40b58236 0xfc47b942b5850a)))) (q (q (q (w 0x32dc2a642ff847e 0xc06277852f0a1e 0x2ddc2d482a3091d 0x29c20e2c1c51846) (w 0x12b47a442a38e2a 0x1db43c085a9038a 0x5b43bb880f1846 0x19f44ca41c583ce)) (q (w 0xc1629b8e908607 0xc1e33283f30bc5 0xc26437901b1761 0x150c1f98bb905e5) (w 0xc26184898285e7 0x21ba077c68101dd 0x13402980d3061a 0x16fc22c82d1083a))) (q (q (w 0x2774003829313b2 0x177c326866f10fe 0xa4c0449041032e 0x2ee42df854108b2) (w 0x150c179845d0456 0x11c06a400787e6 0x6e44a2404781b2 0x1e2a1800701ab)) (q (w 0x14c4a280d11f55 0xb440dc841d009a 0x224820866f10fe 0x117411584590526) (w 0xbcc00381d90b7e 0x15141f98bb9112a 0x8da003c5430a82 0x47416b40538042)))))))) (q (q (q (q (q (w 0xd6c78e4197825a 0x2b5c0348cbe8457 0x3ec17d42f38cde 0x36242908bba861b) (w 0xc5e15e82068627 0xc7620981910bed 0xa4c2df823f0f45 0xa6c20783e0863f)) (q (w 0x25dc01189b314de 0xc9e0458fa6864b 0x6040c180af05ad 0x383a057c1d103aa) (w 0xd6417c4183864e 0x46c1498bb4864f 0x25c0378d088653 0xdb416b832b8502))) (q (q (w 0x27ca196c2050fe2 0x8c42e6432f86be 0xd9432d88130cb6 0x26c403189768463) (w 0x26ac52c86030c0e 0x26d462b8a6e866b 0x8e611c82068673 0x107c65e855f0a51)) (q (w 0x634342831c8677 0xef403183ba863b 0x3400782d6867f 0x19a472840098012) (w 0x1af415a85db1b8a 0x198c5308d250696 0x384449a400d8166 0x1403c8924801f)))) (q (q (q (w 0x61c09b8a3c856b 0x199c14286ba826f 0x2bdc15340b38166 0x9d20c3c6851e86) (w 0xf04371869104fa 0x2cfa13ec70d0e1e 0x101c348827500d2 0x1c34343870f0dc6)) (q (w 0x2cc47fe42a78b7e 0x17646118c090fb2 0x1a42ee434183da 0x3d6c1a043438ce2) (w 0x1bec2e48474868f 0x1a9c478838f071a 0x19fc7fe87c90d42 0x164c1a087d90f22))) (q (q (w 0x290c41485630aea 0x279c3df89e30faa 0x20dc41f883d17d2 0x1b5425c81ed1082) (w 0x271c4bd88cf131a 0x400436589ab127a 0x1cc436d86e71f26 0x99c0b388770da6)) (q (w 0xd1c46743418a2e 0x22bc109820310d2 0x1efc52188290af2 0x210441f883d17d2) (w 0x25ec4c686d50972 0x1b2c4d5893d138e 0x145c133834103b2 0x1b4c39886db1f26))))) (q (q (q (q (w 0x29a440f816710ee 0x84e1d38fae8407 0x26344468efb136d 0x3ff21a0c6cb12f6) (w 0x233a1a3ca250e7e 0x25ec4c6888d01ea 0x1ddc52186cb12ba 0x3e4c36a8841107e)) (q (w 0x22fc0f3814a8693 0x2f9a0a5c93510fa 0x24e4444850b03c2 0x4e40b083491312) (w 0xffc236434b9f26 0xd3e1a48a6e869b 0x1cc436d834b0426 0x15c19d434b8da6))) (q (q (w 0x2dfc29486c7093e 0xd3c1a8c3a70a4a 0xd3e369855f0db6 0x2624444850b17cd) (w 0xd3c09c81610692 0x145c133834b03b2 0x80c36987311f26 0xd2e458897c8407)) (q (w 0x80e07f8203103d 0x26621a7c6cb119d 0xe3c08b41838306 0x2b44712813318fa) (w 0xe9c0b082b286af 0x99c53783490567 0x207c16582030a2e 0xd2627684568407)))) (q (q (q (w 0xb6c56443619cba 0xd9636a835f0aee 0x1e2440c43678de6 0x1b7c0044237846e) (w 0x340c00443779936 0x207c38a836902d6 0xb2c369855f0406 0x28b444d836682d7)) (q (w 0xd421b3c6d5106e 0xd9c0f081551ce2 0x1b4c2af881f0da6 0x55607f816b0596) (w 0x3da20b5ce151b81 0x5ac1dd43679622 0xb2c0aa80ff06ce 0x38f20aac0f30406))) (q (q (w 0x554508416b8952 0x26d438a833882ab 0x5560aa8a6e8407 0x270c555849b0b71) (w 0x19c437c43398e2e 0x394c6bc838b03be 0xd9e38b86db124e 0xde644b82f11171)) (q (w 0x272c0d883670681 0x21043df81550d96 0xb2c36a8837145a 0x22321a0cf930363) (w 0x20dc1a086cb0316 0x28447c982cb0daa 0x26405384068683 0x23c04701ae))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5639163528150468646624258305368070),(1,860271100101074968),(3,8449622214986440482936),(4,14631420108),(6,77380587593330983593214152),(7,1139534415010627648),(8,12987070831176628543513),(10,1117018615965098104),(11,8296317647994327530687072294838290),(13,13023815693936053395461),(14,693328631907169929454030012421),(15,1315106069726666765),(17,2040001),(19,532378599793567362925697572997),(20,657599221734539336),(21,1121520016971981000),(25,124258908225708),(26,623994324093630006337891106869),(27,9335169477575558488117),(33,86441664369572614550798343),(35,4868318109604165922084120947654791),(36,574474001738252496559116836999),(37,2515298597341651348065471051612188),(39,9335133495515099644110),(41,1315106069726666773),(42,6490995067492148550319140787101744),(43,109414159106183),(49,132506520821961),(52,15369347237),(54,594281042772655960527213838468),(55,9731907719),(56,1387144423317872660),(57,132506252337342),(58,13490004103),(59,633901168695811222412881223880),(60,9731907717),(62,16980517021),(63,13490004101),(64,64987179291706597158600849),(65,13490069641),(66,13490135177),(67,139104060448925),(68,71335183677961896652873934),(69,2040039),(70,396188267374362574894968021009),(73,936843840987472005),(74,8707822583874506072197),(77,614085967227612881314546647188),(79,130302598029444),(86,1387164216272003077),(87,57430322832319603975307396),(88,8322211925),(89,1153054011127627949),(90,9298199462873922789526),(91,127008761307271),(94,11806281034482084618249),(95,1139542662221324489),(96,72543851171088151530864760),(98,968389931717607590),(99,8449577176790337634356),(100,8412616101108034379800),(101,118761551593651),(102,9335178528212837982365),(103,76472860080309007312625748),(106,16643981376),(110,1040455223410688064),(111,15385147569556372856885),(113,77380587624796249010200663),(114,132506252411088),(115,1040455223410835657),(116,7859258812693931016216),(117,544991086423744585),(118,123709689569481),(119,111225344855152483705151561),(120,4685803659666402590403015107346552),(121,126458065264724),(122,7140101458947501073167453675315225),(124,168797668150216573936684183442075429158916),(126,60147638608557099930869782),(127,52),(128,62642404842752793205375061250470805536),(130,69823362190011879207272501),(132,1531270604227944453),(134,1387164214124322821),(135,1013428127148515473),(136,16175128805),(137,36574175336301699497377809),(138,574473395282684437937206501401),(139,3925101313739088668212658934113614508121653279),(140,126454307168284),(141,1892519),(143,1013428677374107793),(144,16175128801),(146,249),(147,9335025397028340965575),(148,72544367756477362219466902),(149,63144820480370397701593152072028954656),(151,586817734834426487486341054496),(152,1139547059529613432),(153,114859759342582636816474144),(154,84627943648315083336130577),(155,23386847581884309200830043981176729205504453148725),(161,7010478906672111853710),(163,911158025127196121707995242533),(164,9150553418602596302968),(165,35228436502179167812578301276005507094),(167,15973802213),(168,29318849481633906582274068),(169,15503581351),(170,8486511196784580624505),(172,968387732828315801),(178,968389382498410631),(180,16175145191),(181,12986944727638216351775),(183,10330505473188882989061),(186,36573843402999164714557457),(187,132506655129696),(188,132506251927697),(189,8707800064226833440901),(191,8892402627247341117606),(193,15034138720),(195,77380513806356338425209040),(197,15385147554160794050585),(198,16175145161),(199,475416127657131489626027114516),(200,15503515783),(201,136353804714048),(203,117108525670534),(207,1126024165750628404),(210,1062975421309067460),(213,9334836215053907296401),(214,1008893188419747873),(215,1117009819066105956),(216,4665479155869916287713069454860341),(218,10330604557878645956628),(219,8782592877547060166861686990643220),(220,193),(222,77380476791190725576630297),(224,36574175444402937182822425),(226,84566322259478138890712066092735627650650727017267220),(227,1153060607929049304),(228,2072801),(229,7647000798266015276209788128796680),(230,8892375605649576943809),(231,7010605009111549714574),(233,96725429056282854917644313),(237,1117019159009239113),(238,1013427027636887685),(239,711654513232584737),(240,1008893188150665249),(241,1008892088639037473),(244,9150296712871999447073),(245,1368199),(247,9150287705672744706081),(248,32154296157679423470220414865566514355998795612191),(249,13909408028264029921305),(250,132506252402889),(251,309521583996735418020537999385),(254,15385039467770274029593),(257,1085490663821090912),(259,1044931881714614408),(261,118761685827743),(262,14020088499305101885472),(264,569512871704852527901645709457),(265,9224453027219920642198),(266,136905305628891),(267,87421308928086),(268,16644776003),(271,16980516925),(272,1531271707766267929),(273,132506252337312),(274,8043753310768690602117),(277,11806425149670294986797),(280,563007134804385837),(281,881497936615941439803562860549),(282,1153058960272392398),(283,1643868842524712964),(284,8560081978854546145413),(285,1035946125621264531),(286,16175079596),(287,15369281669),(288,4095636594410358423596),(289,1035947224730230935),(290,1139543211977146573),(291,623994323171112632275012427829),(292,9298285040065083605182),(293,1026915284114505781),(294,1433767),(295,262470492258846274375459053572),(296,262470492258846274375459053589),(297,64382236586409380491083889),(298,139104396042465),(299,34156065406625514898464798),(300,309519165702374330993159348249),(301,137454121795735),(302,1450151),(303,12987070831177366765599),(304,8855509139100525920446),(305,1878069768452743188),(306,4612172460519565484064),(307,876630),(308,4169401061503622676497),(309,3910993502291873857566),(311,140753596367067),(312,633898146676441616215547707565),(313,6653432572926306143529196893814833),(314,12483674284),(316,96725429056282854917668884),(317,574473397533583595474762530869),(318,9445773403368837316768),(320,11879686289),(321,126457260597391),(322,16174686381),(324,16174817457),(325,8301967182756440096913),(326,8412679134459850465366),(328,1031444175261311109),(329,15638257893),(331,15638241481),(332,1044962122311327879),(333,15638257865),(337,139104395829405),(339,77380107937453770278551742),(340,139103322202328),(343,16174686353),(344,113260906021007),(345,140753596244127),(346,72239811696550850480668805),(347,1139548160517324957),(348,131402243891334),(351,4612122919274396745760),(353,11879702673),(357,153),(358,1031404588010340454),(359,119988581118641326698717193),(360,127558852821190),(361,657599221734514760),(362,864782947475030080),(363,9798992004),(364,127003392000132),(365,7646777934906457516293054781685792),(366,8302016734450324480084),(367,36573843402994766131363865),(368,1387137823630499845),(369,1085494515601801352),(370,8052809881137044388154088483864581),(371,1134998373884960873),(372,118788325421882421920563204),(373,113945095804292236501524485),(376,76166901973223210572029977),(377,76473118411324069772640413),(383,623994323909329221326392590469),(384,9150553451591300784248),(385,74961333839382948139171924),(386,1121528813467656399),(387,8892375604549931081892),(388,6653244428708837631189820144926745),(390,1387137824704372755),(391,279804977834523933116106801160),(393,8080646800016091455645),(395,1044926384022028337),(396,1040450275608486089),(398,132506654941319),(399,127008962683013),(400,37480722248663321169739820),(401,63476206507166281402400796),(402,554662427527168877657978568776),(403,1387177408666705940),(404,15504023750),(405,6383294112865595826311),(406,7859029134062751195268),(407,309511307094160942554939645977),(408,1153045214095122592),(409,72544072545535535401287812),(410,8486511197329034125408),(411,15385147562959034818633),(412,1139542662556950688),(413,5030607101831464466287785409691782),(414,117112150016204),(415,76171219002310186616430697),(416,594280739913930685868686352437),(417,1139538264443338925),(419,239462751297638124488394233181945281392997454374289412),(420,2292174755704676234238833057022001),(421,13577884612119143186529),(422,12101960385860158988361),(423,126454441386014),(424,41543405475380452529644278963705675926),(427,34714589253346086693421398027091226985999792070681),(432,29231426697018210614844962595620083348572123422745),(434,2535600813381616226192846766907424),(436,16980517071),(437,106115557081245),(438,774706557619454097),(439,3568273057008499690310134700855043786350411785),(440,3579060206902842753046),(441,138001461330070),(442,117661972242516),(443,64987289931640292439728278),(444,76168082704487956588535861),(450,7895909108658213396501),(451,623979814585573784367605579829),(452,14430027923),(457,1878047778421514265),(458,515045321926098099812703469702),(462,12819202207),(465,16980517037),(475,37783101313542317509124113),(476,1044958823038181577),(477,9298194951023394496617),(479,9298240003512342618217),(483,544997683828957251),(486,116008275722372),(489,11806425149670160703520),(492,62870636581019528467644549),(494,5030631862443609549774296647237752),(495,70125999554385140944257157),(509,72846082621487660850421865),(514,3468379739159299039239),(515,131956026753228),(517,1040445326866243729),(523,2182537059191931829334084356843591552592367510482770460700),(524,8855513638850856059080),(526,963883583378350214),(527,1035941177416278150),(528,1044962122311327951),(532,42041906555944420478323907749364359325),(533,16913186940),(541,1031449123667746969),(543,1139537709519003701),(549,16778625135),(552,2072825),(554,1564844),(555,15053020595190753755202),(561,9298244508218461790415),(563,8855473070164419616798),(566,12101532537847171063878),(567,15385147560759206092853),(574,968391031362986036),(575,1067421835190509588),(576,8486403079601895841820),(582,1080981019094589574),(590,7637744768020833730696),(602,693321382484719265042930016276),(608,2271892346101135253292025345753104),(609,15101255893),(620,1013428677374091409),(624,864795044049289269),(637,132506655138011),(639,17181843628),(648,8449581680390569533588),(653,10330469431197724491796),(659,131955757621360),(669,93095700780472947628843061),(677,4612194978516762591264),(679,17181917351),(682,9298239987019668201577),(683,8855513638850856026253),(691,1040455223679312073),(706,2150173130585465956269840052797468),(707,702645110458195989),(716,940944446718664416743829970988),(717,262472306053458110236139733022),(718,262472003637517751443241058334),(720,8855121764102300934165),(733,3925099952609621026552091478920976908415139868),(736,15436906723),(739,12544258903614410760212),(745,72543150154257864512987270),(748,12986944723789791436832),(756,1126031863674683579),(759,1040457421494190213),(764,118211795869897),(767,1040457422434017446),(800,9335137992516717682876),(802,12101532538946816909380),(805,1031443076219117701),(809,131956831363184),(812,13134644787616005333065),(814,1878069767647240212),(816,72544035665544439613612189),(821,139104396050663),(822,77380144830927622167199917),(827,1135039063399366828),(828,1080994217999302828),(830,968391031631618181),(833,16107708528),(835,17181663422),(836,2150116177182228783602249391816713),(838,5756068781163868618805),(841,123709488275657),(843,1080995317645164718),(846,36573843402976072084668436),(876,2398355985198288732180),(878,702645114753835061),(882,124259512541371),(886,529902414494705247877689942041),(889,138553901154425),(893,6653437518339196800118881595760708),(896,534854480019513913832874614837),(897,9445818456958303461533),(900,17181819099),(901,8052809881137044388154088483897365),(909,132506252386505),(911,4612194980714980483092),(918,9297717512285738139678),(921,1751936540138848260),(924,1787965337157812228),(925,842261101920100502),(926,14352044306644888551455),(927,1823994134176776196),(928,3318039),(929,1842008532686258180),(931,229252201357332),(932,3514653),(933,3547445),(934,4868332964281059952614886513688712),(935,21763099804354644795244548),(937,3318025),(938,127558852731087),(941,3318031),(943,3481873),(944,3547409),(948,25994340227052891329839108),(949,262470492037476332793191841836),(952,3449113),(953,983009018693486852242999001106),(954,3514649),(955,3547417),(957,27807507699133690547486740),(958,137455128232108),(959,3547421),(961,3547423),(964,3252517),(969,1783483730447679532),(971,1819512527466643500),(972,1842030525603495980),(976,1535796196772585492),(979,8301940153461960220805),(982,626473226597592412882832957588),(986,117112082825237),(991,3547457),(992,3252549),(994,218261112012886),(997,3318087),(1000,3023177),(1001,3481929),(1002,3514697),(1004,14942340130748496445506),(1005,3318109),(1006,14610298737421724516418),(1010,127008023158985),(1014,187470759501844),(1016,117108659953811),(1020,15053475467550016503874),(1021,69219341984059482428383380),(1025,131955824976004),(1035,118211795820694),(1038,111225344864159682825822285),(1039,15436791929),(1043,123709488275654),(1044,3481969),(1052,16778772591),(1057,117657945710616),(1059,229256563884092),(1060,1117012568181407864),(1070,118210721669252),(1077,968368488556241041),(1083,548888),(1095,10330559516384881221654),(1101,186922681524277),(1103,126458199482470),(1113,4464580475937247166496),(1118,126457259958344),(1120,1010191112170186327141122588703),(1121,9224335917139552092294),(1134,139104396042430),(1135,125908511531209),(1136,132506252411087),(1138,279807698323392388059114111008),(1140,1441187618040832017),(1142,123709488275604),(1143,70125999545369695016329352),(1146,11363577191111498047513),(1168,29319845686869884097708052),(1171,16980385982),(1176,382842804113686548),(1184,137452846440607),(1188,4612194975767178092576),(1193,1080989268317249641),(1195,8412670170691841892436),(1196,1387177408263856153),(1199,8855464092651978825812),(1202,1080990362527146085),(1208,1117003217701371920),(1245,8560329699926144762006),(1249,1139542662556950734),(1250,111225344864159682288812109),(1255,11363649248705133256724),(1257,1139534414205222942),(1258,117660630065216),(1263,139105000063037),(1265,3416421),(1266,34156213174255431426113604),(1267,4464621025928227135520),(1271,3416445),(1272,37783101264009320020279328),(1276,1071984270166614182),(1278,9150490364358582894712),(1282,138003206545556),(1288,126456723087424),(1289,1387144422915022873),(1293,123314344747336099095494722),(1296,62569327476838052316414088),(1298,2150098845719631791801134525636612),(1299,1932097572764778528),(1301,64987179143083960426365063),(1302,3416405),(1306,1253440),(1313,3514721),(1316,14647012049144898576388),(1317,194067829268500),(1320,1031441426146369683),(1326,138552827412601),(1329,968384434159108228),(1333,8560262140434176327816),(1334,3416373),(1335,126458870571104),(1337,414377898989232148),(1338,1535774206540029981),(1340,7969952819276588228755),(1341,8855464059666629992472),(1343,1387177408666705956),(1346,3514709),(1350,139102919475354),(1351,703187724824897537175839735820),(1352,68725181423645),(1354,2398355985748044578848),(1355,563003283292266521),(1357,4612100396326712680473),(1358,4612100382582011887636),(1365,16980492513),(1366,1711436585125814325),(1370,711652310518341665),(1373,3449161),(1374,35727322797486039980923081407970091016),(1375,279805884528888644087987830792),(1381,37783101264017566357487648),(1383,32644834507269867032854596),(1384,12987070831176427577376),(1385,1126020317795573917),(1386,9335097462319832735945),(1388,1031443076219510932),(1389,139100905914525),(1394,1531277205324603421),(1395,37782916796576829731733536),(1397,132506722296001),(1398,2398355985748044546068),(1399,1531274456545533977),(1400,12987016787981905764384),(1406,16845750444),(1407,4612172442925433061408),(1408,4612172442924828983328),(1409,841829452995819715360890863620),(1410,1261090910939324424),(1416,4612122914324849532953),(1417,8855464086055177527368),(1419,563000535318700052),(1423,1441249191900200992),(1424,1044962122311213191),(1426,1387155418031357977),(1428,137454121820307),(1431,99136086640987943144570948),(1434,279807698323500492044639010848),(1436,99136086627470547662479430),(1437,120410617405597),(1438,1531279404348022804),(1444,16980476092),(1445,71333560125763489279221905),(1447,29319845686869884097691656),(1449,186930197864468),(1450,864776896871931929),(1451,1265562078530797588),(1453,1873533183140954144),(1461,154487558414356),(1463,127006479278144),(1465,34154847921514998585786385),(1468,1261089811427696662),(1470,57729344125858038400942105),(1471,16779165855),(1472,10330415389651463372805),(1475,4612172453920750608409),(1476,154485410668564),(1477,2213847997219260776468),(1478,29319919505397767626555414),(1480,37783101282028116039344153),(1481,1085494517279801510),(1482,169335864131637),(1484,235299515310100),(1485,1711436585461653564),(1489,19647258394216945212899348),(1490,11806479192864883712025),(1492,4612172464368527114300),(1493,9445818464106941358256),(1498,1044962122512515238),(1501,120411020517574),(1503,1117010915222388856),(1506,131951194325124),(1512,123709488275606),(1514,1153040266292764879),(1518,16711868629),(1522,9298185943824139755625),(1523,4464580457792821968916),(1524,4464580493531446640672),(1529,130568600713360667660787765),(1534,1878069771674361916),(1535,59847953106111429574983815),(1538,106389641527147772022104089),(1540,12986944720490987782175),(1541,102762421323924269040902169),(1544,123314603042287727034376258),(1545,1387177409069359124),(1548,1139531116677685405),(1553,12986944727088862855199),(1554,10330559504839942021139),(1557,911158024905821670478988050469),(1558,2515281262251981731506388558430236),(1560,12987016787981905797152),(1563,968379483134885918),(1564,7932996253789706584092),(1566,13135216812939207835715),(1568,36573843402994766265679903),(1572,5030552625516973389041000359534712),(1573,9150553421901131186296),(1574,19647332235236435579551764),(1577,16980517023),(1578,16980517102),(1579,140754468872423),(1582,114859759342597481028755488),(1587,141295566585920),(1588,881519697280694527320983674912),(1589,4464580457792821952520),(1593,118211795779732),(1594,2072817),(1598,11806479192865621934111),(1599,99135754568056224505602065),(1600,56494056015493839417948360825565659140),(1601,139103389237426),(1606,1085495069048881318),(1609,4464580475937112850464),(1610,968378385436033183),(1611,118761685672086),(1612,11806208967541325561887),(1614,139104395993295),(1616,72845418376549429549342860),(1618,981902929958609095),(1619,14610298723676822274079),(1624,4219251282054889266484086431613062),(1625,132506655056073),(1626,15973769406),(1628,17614096554156082378927485722017472516),(1630,118211795796118),(1632,16174817452),(1633,257515709381282286892631638024),(1634,1603338648726937645),(1637,9150670547930928717944),(1645,8855446076609772716231),(1647,12987070831177568362525),(1648,118211594076231),(1650,29319919473846178935898120),(1651,8560329699925943435414),(1663,118761685852295),(1667,139104395452573),(1669,871608923411475773052359835680),(1670,16644882519),(1671,1067478469435760772),(1673,12986944721041146249247),(1679,12986944728737324933137),(1689,10330613570575056158737),(1691,1080990369707925609),(1698,1153054010859233481),(1701,8486529178192438960152),(1703,8412417925680926089244),(1707,1035937873579024485),(1714,13577600837514064396392),(1717,7859258841836291661972),(1721,77380144848956865694474416),(1726,118761551708293),(1728,10330415389101976133654),(1729,3578961113414436593686),(1731,1153054010859249865),(1732,972894630990553221),(1734,1139543211976663185),(1736,1044962122311262409),(1737,140754267545831),(1744,118211795853513),(1745,15436030019),(1747,574468863618817452035002777672),(1751,12986944727638753157151),(1755,118761685926023),(1756,1080994217999245484),(1758,1031442526463230085),(1759,11363757346092111798297),(1760,1035953272043544681),(1767,14698127507),(1771,118211795460249),(1774,139104999669869),(1779,118761551274131),(1780,127558852591791),(1787,111225344864159680946511889),(1790,137454457053343),(1792,72845344589573134576918664),(1794,36573843258877928318148633),(1795,11806353092076257116189),(1797,8486475169637500305608),(1798,120411020517526),(1804,27918278760),(1805,97867676246166),(1806,116009618104470),(1809,123159664599136),(1810,96718677692073663508422681),(1813,206716307120201),(1819,279807698175895012607363776544),(1820,14430150809),(1827,131957436235919),(1833,16980385951),(1834,127558852845743),(1837,124808865546388),(1842,7464553207366021465375787568341009),(1843,75566682310031282101698710),(1851,12986944727637813633041),(1853,70126220951341722898841734),(1859,977398225181523992),(1863,12987016787981436035104),(1866,9335178527109635367069),(1869,16644251768),(1871,1126020317459947667),(1872,16980435169),(1873,8892402627796626940069),(1874,111225344864159682557190192),(1875,140754468757692),(1877,111225344864159682556985361),(1879,14497276051),(1881,123709488275589),(1886,16779165868),(1887,1387155418836803613),(1892,132506655170726),(1895,309519165997544756919495245870),(1903,139103522553920),(1905,10810242428942808555524),(1906,15089914069593136472110),(1908,11806353092076257017881),(1911,1035941177416278183),(1912,122406174444903459155132420),(1913,139103724904623),(1917,12544240880419003080729),(1922,18610672720312785016853349397329739785),(1923,1013428127618637984),(1924,1013428676904329361),(1926,15089828501747556081668),(1927,1711436585125765173),(1928,11363685297294435385397),(1936,13577312605488242360365),(1943,14905446628856040955950),(1947,17181425775),(1951,53199193144132843315757192),(1954,208923115102268),(1957,1153060608331456669),(1959,1040442025512673415),(1966,139103724904605),(1972,126454038732824),(1973,1116980128896811128),(1974,762601289780547599211818008582),(1981,428359293447726618612752400430),(1984,9150598490336890331256),(1990,3023169),(1992,15975272216736261414920),(1993,1080990367828877417),(1994,1531270603892400133),(1997,10330505479785952739345),(2000,139103724904655),(2006,104464745939091),(2007,75566719199002082642485398),(2009,13577744987886713684072),(2012,12987016787981905371153),(2014,118211795820703),(2016,17181663391),(2018,26296350424615404213313556),(2019,1878047778220187677),(2023,11806425149670294814737),(2024,11806425167262682431505),(2025,93098061459261193252405252),(2027,4169401061503622692881),(2029,9150666049822886010953),(2031,8855464099249048592480),(2034,16644579448),(2044,9445872489157440684189),(2045,118209446723743),(2046,1000352269977598010409617891360),(2055,1031444175731146949),(2057,36573843402994766265679897),(2058,10330505479785952755729),(2059,11806425149670160539665),(2060,2213847997219529236502),(2061,9150485859658302169097),(2062,119687825583426245512011807),(2063,120410818732189),(2065,1126013170231779475),(2071,12987016787980898795549),(2072,12986944719391476154397),(2077,15089733919008555704326),(2081,8855473066865884733464),(2082,8412616123098266935360),(2083,8855473069064907989020),(2084,8486403099393105141824),(2086,14647043593583743614985),(2087,8486403077402872586264),(2089,8855464081656862548032),(2091,1040435979473903751),(2097,118211594469535),(2103,123709488275615),(2105,13134644792563942072388),(2113,1044961022799544429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2510082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c26b84cb080d 0xb140328a24814f 0x3cc1a080fe86cf 0x91612280088683) (w 0x1c846e0800d0775 0x6c60d881550682 0x1b5211bc2370b31 0x6c41658f6903e6)) (q (w 0x6c41fd823c8363 0x220aac34102aa 0x1ce39080730d0e 0x3fa055c0ab0011) (w 0x1b84569415582aa 0x28440aa80f28363 0x21043bb80f482ab 0x55211ec83f1486))) (q (q (w 0x19fc79041558372 0xdee2568d128683 0xe340f883490769 0xdec3ec8ffd071e) (w 0x226c42087bf1d1e 0x290c6118837145a 0x23a43cb41f1907e 0x4fc084873f0e9e)) (q (w 0x223c6128c6b04f2 0x7c444985a111ea 0x21043a587770f7e 0x1b5441b8a2d1136) (w 0x99c0f0834f06fb 0xe061638eaa86ff 0x214c0b082050425 0x42401f806a8707)))) (q (q (q (w 0x223c7fe8c6b0ea6 0x3f441c181ff0216 0x1ddc3df851704ce 0x1b5441b8a2d1082) (w 0xe4610288688707 0x19fc0b083810426 0xe0c1c586cb0e22 0xe0e36a883d1052)) (q (w 0xe401481eb1455 0xc34116850507a2 0x75c3b481810342 0x174084803f0286) (w 0x2dfc63582131c8e 0x7fc44783a702c2 0x1b6c1c188930b42 0x1ddc28b84250dce))) (q (q (w 0x28b444d88410e96 0x7ae0d986d5106e 0x4621c1c7310565 0x3afc1bf838303d6) (w 0x1d2c28b84250da6 0x29220f5c6d51082 0x3a3c63587dd0212 0x22fc0f38c2306f6)) (q (w 0x226c41f8a430296 0x42c36a8837145a 0x28ac014414b90fa 0x50c0d0803905aa) (w 0x2b9428288a107a2 0x1da406d830d045a 0x75c02e8109007e 0x764723888f18d6))))) (q (q (q (q (w 0x1b9c36d821316fe 0xacc1d381610e62 0x21f4085814b0366 0x109436981eb1286) (w 0x1ddc28b826702aa 0x28b444d88410e96 0x29bc16586d5106e 0xe603e88968053)) (q (w 0x29243a788e90f25 0x1df206dcc25027e 0xe8c27a856b0312 0xa8c36d83690012) (w 0x9e408480db11b2 0x42c47a888f18d6 0x1efc28b82670072 0xd94420874b0eee))) (q (q (w 0x1b5441b8a2d1136 0x68608480da8313 0x2264635827911ea 0x6242c38873031e) (w 0x1efc28b826703c2 0x1d2c75f889b0eee 0x1b5441b8a2d1082 0xe623780388313)) (q (w 0x1bca0c7cee31fa5 0xa8e58881eb98ea 0xe636a88370072 0x21cc5888c5306f1) (w 0x109475f81890072 0x284436a88410e96 0xb2c0aa802914de 0x15d4012818e8053)))) (q (q (q (w 0x36a012c5030a0a 0x1ddc44781730032 0x9fc01287ef0f7e 0x180c4ae8b2505f2) (w 0x194c47a810b03fe 0x3e54581401992ca 0x223c0b98c25027e 0x643d48775150a)) (q (w 0x6608581ff12ca 0x3a545a48695009d 0x1b6c5bf8c190346 0x1dfc3f785028073) (w 0x411c1ae85790336 0x391c0eb817d0072 0xe9c0b0821316fe 0xefc36d801908ce))) (q (q (w 0x34dc0ff810b1622 0x226c0d04019a086 0x13e085827911ea 0x99c00c82a31ed1) (w 0xa45378a110a2e 0x661658155084a 0x304a014c1ed06f9 0xa5c03f82ff01ee)) (q (w 0x33fc757888b05a6 0x1094449889701be 0x37c0f986f281bf 0x2fc420874b0a6a) (w 0x3c1a06fc6d5106e 0x7d406f417d81da 0x178c1af847e81bf 0x270c1f8823f077e)))))) (q (q (q (q (q (w 0x33fc75783b905a6 0x34dc2fd8535084a 0x7d40aa90430216 0x55400c82cb01be) (w 0x15940df40199422 0x6600c80f281bf 0x9aa079c1ed03e1 0x6440f41558542)) (q (w 0x15ec080401981fe 0xb7c1068cc50ed6 0x20dc4f789e303fe 0x79c44b41018daa) (w 0x6e400c418991b2 0xa7423d84e28033 0x63e04b80d9093a 0x3cc36d8e9510e9))) (q (q (w 0x11bc75f8873112e 0x224c42088370e96 0xb2c44188931c56 0x145c13382931caa) (w 0x21d41ff820a8343 0x222c25c80f31672 0xb2c441855f1126 0x254c36a883f0faa)) (q (w 0x99c00c86d30342 0xb2c44441a18a2e 0x28d443e41a18342 0x8b418b41a18342) (w 0x514035830d1d4a 0x17413380f30702 0x42441e8829007e 0x21043a58837145a)))) (q (q (q (w 0x91c17988b480d7 0xba43a8876700d6 0x38345098109080e 0x20dc09c874b145a) (w 0x1b546358be71082 0x170c08581670a2e 0x17cc33f87551caa 0x642df811b0526)) (q (w 0x314019406b83fe 0x39542df834308aa 0x31608d8293176a 0x314588855500d5) (w 0x7dc4da406b8032 0x31403589771362 0x1b4c0b3855f0032 0x814140818e80d7))) (q (q (w 0x219c29d88cd06da 0x28b43bb8f9b167a 0x4e4635805d106e 0xbe41a981ff17ce) (w 0x254c36a88410e96 0x325c64a41458216 0x514462818f874e 0x3cc3b4830d045a)) (q (w 0x145c13380190236 0x226c36981670abe 0x1d2c41b8a2d0212 0xfc09c86d51082) (w 0x42c0ff8c6b17ce 0x26f20a2c06b12a6 0x28b40a289811df6 0x1ac4a986d5106e))))) (q (q (q (q (w 0x25dc59e89a8828b 0x1b5441b8a2d028a 0x1ae085806b12a6 0x8f445f8c37031d) (w 0x24cc4a189391c56 0x59c2af806b125e 0x1b4c28b82670342 0x221a035c0190236)) (q (w 0x63e36681458596 0x33432283d71335 0x23242ce88a90faa 0x15b42bc8575107e) (w 0x38ac11e89e70c1e 0x267c4d186db0382 0x2c4215810512a2 0x388c0b381ff1622))) (q (q (w 0x6403589d5031e 0xe847fc800880d7 0x6860fe89bc819b 0x149416685ad0125) (w 0xc6c36382ef0066 0xa6472a811b0bca 0x81a0dfc5bf0526 0x8fc03c85b51f66)) (q (w 0x86c0df88030a3e 0x20f44148df710a6 0x38ac3078873054e 0x220c4498a910006) (w 0x2ed406282cb112e 0xa4c2f9867f0eaa 0xd1a0dfc5bf0236 0x31ac5f3827900c2)))) (q (q (q (w 0x183c08581e5184a 0x21043a587770f7e 0x58405a41f19c56 0x25bc05ac1f111b2) (w 0x38ac30781f305d6 0xb5c22a8fac83e3 0x45411f80691006 0x16fc14c81f113b6)) (q (w 0x46c1498bb507fe 0x2ab41e89082822b 0x1d2c542884f0a0a 0x26141af82f90f52) (w 0x3140df810b022a 0x99c00c85bf0526 0x1a8208ac06b0d9a 0x19342b080eb0096))) (q (q (w 0x21cc7fc80870012 0x3bcc7e3839f0cfe 0x1c5c4938aab1f42 0x99c165888b112e) (w 0x226c41e88290d9a 0x12e36a8837145a 0xd7c5fe82cb1115 0x224c36a88370096)) (q (w 0x12e4a982cb1106 0xa0400482b5026d 0x3d2c7fc821b012e 0x11540fe88ad10ce) (w 0x394c7d08ef3073e 0x1c5c36d89271556 0x2b405a40eb8596 0x3ac609889b1382))))))) (q (q (q (q (q (q (w 0x20dc51686cd04ce 0x42c7cd874b1426 0x1b5442087770096 0x1ac00c811512a6) (w 0x254c36a88370342 0x6403581150096 0x31ac06d8be6816b 0x26144e981e501b7)) (q (w 0x25e40f980ad139e 0x12c08588f5016a 0x1ddc3a58a2d1136 0x1b5442088370f7e) (w 0x1b34133811512a6 0x1ac06e806b0032 0x7cc215404b8032 0xb2c2ad88870552))) (q (q (w 0x1a3c005800500da 0xa4c5da85f31cf6 0x6408d86d30b7e 0x1b344ba89a31c56) (w 0xf5c1c9814480db 0x38ac41b806d1336 0x12c0c989751346 0x12e369806b0d9a)) (q (w 0x101a035c23f0bdd 0x2eec18c806d94d6 0x103c14d80850a7a 0x1bf43828428810b) (w 0x17d42fb86c51d4e 0x21d205acadb0db6 0xa64448a7b0052 0x28b459285c70049)))) (q (q (q (w 0x5b47ef876f14da 0x42c4dd813917ce 0x1b147fd81e10052 0x46c16882670bfe) (w 0x103c28b829b084a 0x3fec0a54025810a 0xb442ff86c520a6 0x24fc4a189390236)) (q (w 0xa6c2078085004a 0x210c012c0190096 0x1ac1e640298596 0x2b54019800909f2) (w 0x2664588842b0686 0x39545908d910d9a 0x64025829b0b7e 0xca035c029004a))) (q (q (w 0x1a4410388630502 0x1b1c4fc822d1cca 0x1da418d830d0d8a 0xe9c02e803f0272) (w 0x8cc6358be70db6 0x278c414842b1192 0x3cc0ff87770e96 0x210441b883d03e6)) (q (w 0x25444cf89a31336 0x46c36686d51332 0x268a075c10b0032 0x3f7c58880b1051a) (w 0xa6c014806b01d6 0x275401280190096 0x1241e64025804a 0x39c29483df09ee))))) (q (q (q (q (w 0xa629a8567081e 0x2ab41e8864d0349 0x1d2c542884f0a0a 0x10ac1af82f90f52) (w 0xa6c01485bf0392 0x2322024c10b0032 0x254472981bd01b6 0x21043bb87bf133e)) (q (w 0x1b6c38b86cd0daa 0x10ac47a89cf015a 0x1b5442081f30e96 0x42c024899b0c12) (w 0x268c21282cb110e 0x64025829b0052 0xa40c980250d9a 0x1b4c025829b004a))) (q (q (w 0x315444b40258032 0x12600c86850596 0xc025ccb50be5 0x1a14024811b0596) (w 0x12600c802502d2 0x1b52035c1110031 0x26145f288d9047a 0x5dc7fd866b12de)) (q (w 0x1a14133811b13f2 0x5da056c51702d2 0x12403580ad1622 0x3b22024c019004a) (w 0x1ae00c802516de 0x1a644a38c6718ad 0x2b419b8e18815b 0x24e4035893b0c1a)))) (q (q (q (w 0x6401280491266 0x12600c80251966 0x643428c550855 0x60c588818e80d7) (w 0x2754024802500d6 0x135400440498092 0x364c35e81870842 0x122035c4fb0e42)) (q (w 0x9600c80250242 0x92024c8390d41 0x73400440ad8372 0x36e34287230e12) (w 0x3fa014c29b0051 0x1fc16c40ad815a 0xa0406c407580ea 0x36a073c205012e))) (q (q (w 0x1c8c34281691756 0x57c5ff40db8512 0x3ae20d819100de 0x2b44cb80c50031) (w 0x4462e4830c81e7 0x1fdc21986a1209a 0x16243228491092a 0x279c2b18c69185a)) (q (w 0x22140ff81c11426 0x262c4a6898f0596 0x20dc4f188410e96 0x20a441f8a430faa) (w 0x12e44af86d5107a 0x2b44c4899312e6 0x456056893501e6 0x1a8c25382bd07b1)))))) (q (q (q (q (q (w 0x2d24041864d0d42 0x218440181630172 0x39944dd8ffb15b6 0x284c362867f114e) (w 0x1d541688de90bee 0x1b6c4c989890236 0x20a4420874b132e 0x3cc4af86d5107a)) (q (w 0x2214207829b126a 0x2b400c8115010a 0x164c2bd834881e7 0x2fa4649838d0ac6) (w 0x12e43078c4113ce 0x290c1bd411583da 0xe341c7883f0202 0x262c4af90130daa))) (q (q (w 0x25cc04285ff110a 0xacc46381ed022a 0x25344c780190236 0xd7c39880ad1326) (w 0x262436980f30dce 0x2b41ba80ad126a 0x290c1ab40858372 0x20fc4cb87bf13de)) (q (w 0x19ac4638841106e 0x255c7fd81ff0daa 0x5fc4fc888512e6 0x263c08d82cb1d92) (w 0x5a43428989129a 0x6404280db126a 0x2160568375015a 0x1e6425984ab08ad)))) (q (q (q (w 0x101c16086a10ac2 0x21c7fc83b30c9a 0x229c1aa87bf1052 0x22cc13b8841107a) (w 0x19fc4af8e2b1c0a 0x3bcc1c5839f08aa 0x2aac062897303ca 0x261c05f88c7124e)) (q (w 0x3c3668fa11ca6 0x25344c780190e2e 0xb2c4428993010a 0x2e6c029400f815a) (w 0x329c3c482f705f2 0xd7c0f281331166 0x21043a587bf0c1e 0x14e715883713de))) (q (q (w 0xbbc16c82dd0125 0x3254075886b0362 0x86c02988c7074e 0x405c5098861114e) (w 0x38ac42087bf0e96 0xa406e897306be 0x264c042898f0372 0xb2c44280190236)) (q (w 0xdd4056800f132e 0x1ac1ba400f815a 0x64042800f02d2 0xaea007c0ff015a) (w 0x54c1d480a90586 0x112c35040198d22 0xa636d864d0ce2 0x4a2035c16106a1))))) (q (q (q (q (w 0x2b4408b40398072 0x21e2bd8c30810b 0x308c2ec8c090fb1 0x32740e382448127) (w 0x24c3cb40ad8e42 0xd643774093871a 0x3761c68116817f 0x94a075c4870ed5)) (q (w 0x13bc4a08adb02ca 0xd0438840f38db6 0x3e433f89c48203 0x1b9c1c581b50e22) (w 0x1f7207cc5630db6 0x4e4524852b069a 0x109c5828cbc822f 0x19c782412987fe))) (q (q (w 0x1bc03c8bc480cf 0x13bc0938522826f 0x368420341278a5e 0x200c670846c828b) (w 0x13f40cc812d185a 0x52e28b826709de 0x54e0078e391ed1 0x45c7fe8ef102d9)) (q (w 0x72c030806501f2 0x279c57884b90ac6 0x1efc00784ef078e 0x20a43ea88410eee) (w 0x290c0ff837b107a 0xf6207cc6d5107e 0x4dc401864d1aca 0x1a541c4852b056e)))) (q (q (q (w 0x19fc36d84ef093e 0x26415680d282bf 0x8ec2038697026e 0x22f20afce4702be) (w 0x3fc28b826701f2 0x50c36e41659f26 0x217c10288a482ff 0x5fc63983d1165e)) (q (w 0xa0c24f833b1426 0x418c5bf8faf07fe 0x5941a783a702c2 0x1d2c27786d31cca) (w 0x20a441f87d51082 0x1b6c7c986d5107a 0xb2c32980ff001e 0x329c7fe416582a6))) (q (q (w 0x1aa4826873f058a 0x30b40b6847701f6 0xdec029811705e2 0x1ddc3df851704ce) (w 0x20f441487d51082 0x2bc44f38563078e 0x194030883f1486 0x1b540ff84b90396)) (q (w 0x13bc27e834f0307 0x194c07f88bd001e 0x1b4c0b287310566 0xd820b2c1531f26) (w 0x4ec1a3418798fa 0x1efc13c8be7031f 0x64636a88410e96 0x3ff41c58101194d)))))))) (q (q (q (q (q (q (q (w 0x64407d904d0e7e 0x13bc0e5806100ca 0x20a442087bf001e 0x642080c6d5107a) (w 0x2f9c0b9813f00ca 0x64e36a88410eee 0x596508816514dd 0x5120d0c8df1a6d)) (q (w 0x17e4369873104de 0x5960078165024e 0x1e40d4818105ad 0xabc700809900de) (w 0x337c2bf82da834b 0x6a641f8a4306c6 0xde408984d910e1 0x219a0dac167128e))) (q (q (w 0x6f626c864b17fa 0x77c0b681030231 0x59c1af8113037a 0x1b544208777106e) (w 0x4e429681b51422 0x6f44524113a0de 0x23141af8d81202e 0x14b40898933130a)) (q (w 0x1ddc3df88370272 0x44e83786d51082 0x360443684d91169 0x250c4c088d5202a) (w 0x1ddc83788030226 0x54c7c986d51082 0x2aac24c8bd10272 0x13bc7058827093e)))) (q (q (q (w 0x3fc0b2800f0a5a 0x21c07d8cb88227 0x1a7412f837b02e2 0x5bc41f8a4303ce) (w 0x46636a88410eee 0x2bc40e58065022d 0x13bc0f3811904be 0x20fc52187d5001e)) (q (w 0x44a08cc4b90daa 0x41cc45641138372 0x21c1bd8511049e 0x278c52180f704be) (w 0x20dc41f81e70d3a 0x2a5c36a8c391132 0x49c27e86f31ed2 0x3ef427785230272))) (q (q (w 0xc94009851704ce 0x10943418e3900fe 0x200c6c4869302ca 0x3c089852f102e) (w 0x21e089800f0342 0x298c37085c1033d 0x21c23e8145018e 0x14bc2fc8db70a46)) (q (w 0x21e00784ef0226 0x3db2063c1f90351 0x19bc04441139736 0x4746394089880e) (w 0x106c59782d707a2 0x13bc401852b07fe 0x2fa42b18416823b 0x21d455a837b13ce))))) (q (q (q (q (w 0x13f40cc811d004e 0x12e443b851704ce 0x222c3ea883713c6 0x1b6c7328853018a) (w 0x20a444b883f1486 0x220c44986d5107a 0x3c71c80870fca 0x106c17782d6804f)) (q (w 0x46c401852b0636 0x89c15c874c828b 0x1674788864482a7 0x1403c81530366) (w 0x98433f86a1028a 0x158c649838b057a 0x279c5f4835d1c0e 0x9c0f18873205e))) (q (q (w 0x314732888b10a6 0x99c27788970db6 0x224c25c88770a2e 0x1f54420874b0f7e) (w 0x20f4414883f1486 0x21c3f288830daa 0x3c71c887d1112 0x4541598874804f)) (q (w 0x1b4c373835f0e62 0x224c43b851704ce 0x14aa0a9c88910fa 0x1a3c20a82610622) (w 0x220c0a9802702cb 0x38e404387e509de 0x3a7c2034027801e 0x2d24687867518e6)))) (q (q (q (w 0x106c80982d706a6 0x514295838b08aa 0x1b6c3f284ef1006 0x54e0078087018a) (w 0x301468584171199 0x278c00784fd01f2 0x20fc52187d5106e 0x32c20b7c1ff0daa)) (q (w 0x2d246dc826d0502 0x217c0cfc3950346 0x158480f856b02de 0xc4016840709c6) (w 0x4b463983d107ea 0x31428b82670fca 0x21043a580871426 0x1b5441e88291cca))) (q (q (w 0x35f410c80050db6 0x3c277802702a6 0x444399416f8da6 0x19fc3fa86450d42) (w 0x1845bf85890b3a 0x72c44c8c690ac6 0x12e407c8c0513ce 0x8640b788ad114a)) (q (w 0x284c0a980131afa 0x13bc27e86d303fe 0x9c28b82670fca 0x20dc4f188410e96) (w 0x20a441f8a430faa 0x31436d86d5107a 0x45a07cc00f010e 0x2bc46c0837b0ae2)))))) (q (q (q (q (q (w 0x22845aa88bf021a 0x13bc0a2811d074e 0x24cc497851704ce 0x105c578410d8fca) (w 0xc8c2b081e706f6 0x4b463983f5080e 0x24bc27784fd0332 0x2bc41bd81168223)) (q (w 0x12540a3830c822f 0x10b408b859d0ed2 0x18409c852b07fe 0x279c0e5816d0ae2) (w 0x2d54081902f15e2 0x43400981111142 0x24bc4998edf0972 0x99c3f284ef01f2))) (q (q (w 0x1d2c3bb80270a2e 0x1f5441b89e31082 0x20f4414883f1486 0x3c04380c50daa) (w 0xb5c33a902281f3 0xe9422a841b056e 0x13bc40181450a56 0x4134218410d8db6)) (q (w 0x12ac25981290fba 0x7840c9810101f6 0x101c2b0901f1196 0x4b463983d107ea) (w 0x24e450988ab021a 0x1b6c07c897712aa 0x145c13380870fca 0x21043a58777004e)))) (q (q (q (w 0x38e436a883f0faa 0x60c46c40f9801e 0x26d44a389850566 0x13f436980f90e62) (w 0x3c04387e509de 0x67c2b540f9804e 0x101c271886d203e 0xfd4018802d18fe)) (q (w 0x140968c7307a2 0x54c36d80c5116a 0x250c4c089db1426 0x1f9427780f91362) (w 0x1f54420874b010e 0x3c01386d5107e 0x2c4c08a88cc8063 0xc7c5568b9b187a))) (q (q (w 0x38941af838b028a 0x99c04387e509de 0x278c42087bf0a2e 0x9c36a883713de) (w 0x1b9c39882b3001e 0xdec08c40c58da6 0x24bc49988bf03ce 0x99c04387e5018a)) (q (w 0x1b5441f8a430a2e 0x1cc4159800f004e 0x212062c6d30dce 0x38941508c7d0266) (w 0x260402a88d503fe 0x1f9406289671286 0x1efc28b8267010e 0x290c41b89ef1082))))) (q (q (q (q (w 0x38e401386d5107e 0x1b9c39882b3001e 0x14c46540558da6 0x1544d889771272) (w 0x1b4c37387310566 0x145c13380870fca 0x2fa2013c00f004e 0x1b5441f8a430b76)) (q (w 0x9c0b2803080ab 0x6e4007808709de 0x200c6be800e804f 0x13bc013852d17a2) (w 0xbbc7334027801e 0xa642f982d70e0e 0xc7c2df8803028a 0x46c01385fb12a6))) (q (q (w 0x3c04387e509de 0x29e4652402781fe 0x14bc6c4831314c6 0x75c00581948063) (w 0x2e1418243083e 0x2a5c240836b1695 0x1a2c21d84e5209e 0x2cc35985dd060e)) (q (w 0x17ec6e0866700d2 0x3c19a8c75067e 0x330413687230512 0x353c4574085804e) (w 0x148c6a58031152e 0xcfc277852f00c6 0x9a031c00f18ea 0x3741a7408783d6)))) (q (q (q (w 0x4cc64988b30542 0x20dc4f788410f7e 0x20fc5218ad106be 0x22f428b82670daa) (w 0x3c71c81e11b46 0x6e449e40c5810e 0x314080c6cb01f3 0x5d41c840c594de)) (q (w 0x1b2c4bd888d115e 0x3c3c01082370b92 0x4cc1358a7f064e 0xa843df874b13de) (w 0x324c4598841106e 0x6cc1af86d5018e 0x9c34c810103b2 0x86428b82671c72))) (q (q (w 0xa0c0ea86d30a4a 0xe9c00784ef20c6 0x314537808702c2 0x14545bc8872810f) (w 0x2fa4420857f0eee 0x129c0078e390daa 0x137c0d686f314de 0xc41f7807f089a)) (q (w 0x148c757813905ae 0x14bc40b8fbd1b6e 0x31d42778087031a 0x5ca018c00f004e) (w 0xb8c2e6805d05ea 0x129c35a8ea30c9a 0x290c6048c6900aa 0x20dc41f877713c6))))))) (q (q (q (q (q (q (w 0x310417886d51082 0x225c0c489c1128e 0x26d44b788d9130a 0x2f9a043c28502d2) (w 0x30243ee8a490e16 0x19640f3825f0466 0x24cc49788bf1276 0x1ddc4f18a431c4a)) (q (w 0x210441b883f0f7e 0x21c00186d502ee 0x32d47fd8ebd0716 0x3b242f989f90d7a) (w 0x5a406d87e50236 0x31d427e80310d0a 0x99c0078e39004e 0x3bbc18d40038a2e))) (q (q (w 0x3af43be868b05da 0xdcc1268afc8063 0x1a2c77740318062 0x17743628cb50636) (w 0x14ac018866700d2 0x3dc6de82d6810f 0x4e40b1815b1716 0x8da043c4ef010e)) (q (w 0x9dc3db802113de 0x11547128a9515da 0xd7c0ff80870716 0x3704042904f2092) (w 0xcfc19a80631aae 0x38e40138c750d32 0x18e00185fb001e 0x2bfc01085c5046d)))) (q (q (q (w 0x1edc4f78a9515da 0x7840bb82771c4a 0x3fec1af8ebd0716 0x411406486bd196a) (w 0x3b242f989f905ce 0x1a1406d87e50236 0x1a6400185fb00c6 0x3c71c802718ea)) (q (w 0x2384705400381fe 0x1a4c27780218242 0x14b401040638a5a 0x13bc01380030d26) (w 0x403c6394003801e 0x40540838a488043 0x1cf43cd82c91f36 0x27bc1da8133194e))) (q (q (w 0x20dc1c787bf0eee 0xd7c36a88b31082 0x2ac06b402783ca 0xabc042c2051c02) (w 0x2142668008810f 0x178a055c2af1c02 0xb2c44a40c5847e 0xb3c0e240c7824a)) (q (w 0xd243c9859319ca 0x12e42ba856d0582 0x290c07a40c983fe 0x35e3dc87bd0ee2) (w 0x35c1d9822b0191 0x7fc36c812512d6 0x46c70e40c98216 0x235c03581610a4a))))) (q (q (q (q (w 0x1ae36d81250abe 0x42c06b82790125 0x1dbc536838f03fe 0x223c4988777101e) (w 0x2892049c1ff0216 0x25ac3df874b04f2 0x3394092880f00ca 0x32404981bb0b52)) (q (w 0x59c08581ff00d6 0x13f42cf84b9018e 0x32609289d88127 0x24e28b82670126) (w 0x15dc049812513b9 0x46c05a4093884a 0xddc136829b081e 0x1b6c102836d1f5e))) (q (q (w 0xe0205ac3a702c2 0x2d44378fd11f1a 0x235c36d8b7f0cfe 0x1ae2cf806b024a) (w 0x223a06bc1251305 0x1ddc3a58a2d009e 0x339440788050f7e 0x36e0ff810b0b52)) (q (w 0x28b43b8810902e5 0x5443db87b91492 0x1f643ee83491ffa 0x3d608581ff0db2) (w 0x3d42c984ad01b5 0x145c13384fd00d6 0x1ae0b3812512d6 0x1d5c34b85e50f89)))) (q (q (q (w 0x74135808f053e 0x121c47a82790186 0x1efc3bb874b0ec2 0x38dc417859d092e) (w 0x19fc16384bf0702 0x235c05a871110de 0x25ac28b82670332 0x42c06b81250db6)) (q (w 0x23e035838b03fe 0x2924536822f05f9 0x3b941da8ba30f6e 0x30443ee83490ed6) (w 0x35e0ff810b095a 0x286c1a48ee51745 0x35c06d85930376 0x23c1c6838f0203))) (q (q (w 0x15b408581ff00d6 0x25ac28b82670aea 0xb2c44a8093024a 0x2ba035c0c9024a) (w 0x23e0488097073a 0x2643df8b1f01b1 0x21bc407820509a6 0x24e7eb85a912e2)) (q (w 0x9e204bc59301b5 0x2aa057c7bf0e96 0x5cc437805d040a 0x3b9457640ab9f36) (w 0x1f403540c99436 0x25c4043886e80d7 0xbcc42440879996 0x108436d8c191bfa)))))) (q (q (q (q (q (w 0x1b9420340db8b7e 0xd0c72a82f304ea 0x3f6c2fd85bf0842 0x1ac4c1810d83b6) (w 0xc82088cc7513b2 0x1da4143830d0b8e 0x7406186a500be 0x1dc43af882902e6)) (q (w 0x1ee43dd8a6d145a 0x3f4424b81510f6e 0x21bc33f8093058e 0x306405a8b7f1092) (w 0x121c256809711ae 0x31c08580c90db2 0x1ac2ba86e70a2e 0x31d44ec896b13a2))) (q (q (w 0x7636d8111084a 0x15d42b6838d0201 0xe4109405f8216 0x27644e485fd137e) (w 0xe60b086db16fe 0x24e207811b19cd 0xe646b81610072 0x741c580c700be)) (q (w 0x25ac4e8806b0bf6 0x4442128c7513b2 0x235c09d8732803b 0x26fc7e98e950f0a) (w 0x272202fc10b12d6 0xfc02f85fd0126 0x28b43b881730212 0x1edc3dc813914da)))) (q (q (q (w 0x1b6c2fd83b302a2 0xe202fc0c70216 0xb0402f838b071e 0x1ac2fd801d053e) (w 0x760888c7513b2 0x14f460c815900d9 0x225446b814d0102 0x7fc0f6897110de)) (q (w 0x31d4088801d0402 0x76228806b0bf6 0x21bc80d84bb1579 0x3b941e940399306) (w 0x1efc7fe838f0e7a 0x37da02fc37b101e 0xcb443783090fa2 0x584831867f07fe))) (q (q (w 0x260c36d84ef16fe 0x235c80f84070606 0x1fd43fe87db00be 0x22540ff89d9024e) (w 0x121c4ca89d11bae 0x3f6c06d81da80d7 0x17c46b806b0bf6 0x16243fa87fd0fb6)) (q (w 0x27440cc86e7185a 0x260c4ec81ff12d6 0x375c44a8c75024e 0x32f202fc01d132a) (w 0xffc6398dbd10ba 0x1ae227846d0296 0x20b41d8802913bd 0x1ac3eb87d50f7e))))) (q (q (q (q (w 0x1b6c4ec896b0dce 0x1c42014c1271306 0xffc33f8cbd062a 0x170456789e51906) (w 0x1b636d84ef137e 0x1f541c5882d0091 0x25ac373806b0052 0x49c4c186db13b2)) (q (w 0x290c634402988ee 0x1263db87bd13c6 0x9043ea882d1039 0x1f2c1aa82c10df6) (w 0x3ff41d883b30456 0x8a2035c44f0972 0x174c00280b907b2 0x2a3433c802d051e))) (q (q (w 0x2b6c15b8c730f5a 0x1a44002812d080e 0x1c440a2868f0832 0x1794024806b0716) (w 0x145c01489bf00da 0x13bc4e8859f0756 0x11a423984770db6 0x27644c184b900be)) (q (w 0x22540ff8c75024e 0x43400e89951bae 0x744ca81271306 0x81a014cc7513b2) (w 0x2ca4641830b026e 0x19d431c85c10496 0xecc4ef82bd0cde 0x81a016c6db0762)))) (q (q (q (w 0x8b402d82b70556 0x172c2e783ff0c9a 0xeb46154049965e 0xf443da82f905f6) (w 0x4dc16b830b0092 0x18e42e08b291906 0x260c25c86db137e 0x1bc3a6404993b2)) (q (w 0x12340d382c3014a 0x19bc0108b49056e 0xc0c401802d0092 0x7fc277859f08b2) (w 0x49c36d8dd7112a 0x126c0af4021932a 0xb04050402d824e 0xecc02181c30eb6))) (q (q (w 0xb4388838b1ffa 0x8420380f311ae 0x1e0c3df86db13a2 0x20144f1880f0e96) (w 0x202441488071576 0x27644c184b90b52 0x7fc09380390176 0x864ca8dd7112a)) (q (w 0x277c1608241025d 0xec41d9822b06aa 0x16a440787bf0db6 0x101c3478260805b) (w 0xb41c581450606 0x167c1d580210bca 0x375c44a81ff09de 0x265409389830972))))))))) (q (q (q (q (q (q (q (w 0x1084044402193b2 0x17ec7ed81db0b7e 0x15842b185650042 0x49c4c1802908a6) (w 0x31d44ec801d132a 0x6ec513401d88a2 0x2bb417c8b8b0f52 0x8608181f906ba)) (q (w 0x82014c74b1425 0x19e45a440218972 0x2c13684e108ba 0x127c1d386970bd2) (w 0x8e2016c6db16fe 0x17b401980790502 0x46c00c81450bce 0x418c1d38b7f005a))) (q (q (w 0x2dcc43786db0756 0x260c4ec835d0206 0x336c069402d916e 0x145a4845d013e) (w 0x1384161800b026e 0x1a5c2f4823b0676 0x127c1d381610506 0x512005c6db16fe)) (q (w 0x418c1d3800b063e 0x21bc01088d7005a 0x3a1c299810316e6 0xd742cf83ab0a2e) (w 0x49c4c184ef116e 0x1492005cc7513b2 0x862778d7d0292 0x143c010868d0a49)))) (q (q (q (w 0x2654277800b1afa 0x17f40d789828017 0x2a010c9c903b6 0x114400e88b70af2) (w 0x225409180e88017 0x22dc00ec51709de 0x1c2c626402d932a 0x4ec1728a488073)) (q (w 0x290c60487dd0072 0x38943dc87bd0ee2 0x3dea01cc1ff06be 0x32f419d8031090e) (w 0x8c407588488087 0x1804021825b0dc2 0x36f433e89bf0b82 0x25ac4e88005025a))) (q (q (w 0x164c189c909de 0x203c103874b1729 0x1c3438880dd0d5a 0x1341b98277050a) (w 0x32f402180590062 0xe3c1c68005177e 0x167c46b80390716 0x15ec1af896b13a2)) (q (w 0x59c45b89950ade 0x15fc016898303fe 0x1600589dd0aee 0x167401d84870675) (w 0x2e0468f80fb0ed2 0x1ddc40480ab1a66 0xf4421787d70fa6 0x21bc80d84bb18e6))))) (q (q (q (q (w 0xa0c0ea8143040a 0xe9c0b0906307fe 0x167c28b81b3203e 0x59c277896b13a2) (w 0x15ec002898303fe 0xb44ca88b70ade 0x2c4ee85770afe 0xe2c08d804a800b)) (q (w 0x260c4b589d10072 0x386a018c68502d2 0x235c08d816113f2 0x140b486850062) (w 0x15bc2bd802d0602 0x15fc45b8577132a 0xb5a002c00b13ba 0x1f04139402d8fe2))) (q (q (w 0xd24653840301de 0x2aec41483b5058a 0x203c40388090f7e 0x3cdc4724031871a) (w 0x10e1bd8ecf0692 0x27444e480210061 0x2122018c99512d6 0xc434381450cfa)) (q (w 0x1efc1da8349090e 0xe3c1c68043101e 0x25ac4e880390716 0x276425c84ef06be) (w 0x26544c1801d03fe 0x7415988d6803b 0x22dc00287310602 0x15fc2bd856f132a)))) (q (q (q (w 0x167c1d589dd0aee 0x35a002c1250016 0x12b407a838f071a 0x1cbc6c3802a8017) (w 0x2f5403b8234803b 0x1c7410a85b301da 0xe7405481428057 0x81439d838704ea)) (q (w 0x132c26b80088063 0x2426a80e48087 0x7629b8305003a 0x7429b808b0055) (w 0x1cac0d38330803b 0x143a015c8ed0c82 0x36dc0318049891a 0x26cc4ca84ef0a5a))) (q (q (w 0x21ba026c125000a 0x16644a81351b1a 0x39c1088389026d 0xb5a02dc86b0502) (w 0x86c24e80a70122 0x264004405f826e 0x86c7c0805f01b2 0x1c0c004405f826e)) (q (w 0x1ae10482230e42 0x1c5c7d08ef30199 0x8240d88339124e 0x21bc7c0805a80db) (w 0x2254085898316e6 0x27741af89d90412 0x16e0d8806b00da 0x312c1488f450909)))))) (q (q (q (q (q (w 0x2d4c2f1406f8012 0x1bc01880690ce6 0x1ea43a58a85109e 0x108400480991b7e) (w 0x21bc14985bf1f02 0x42c1d5805b16e6 0x260c12c89bf06be 0x27744ec820902fa)) (q (w 0x22540d8806b00da 0x1409289b3009a 0x1f40c589dc8063 0x260c43781350ede) (w 0x16e44a81f502f2 0x49400281c91365 0x5b41b3817280d7 0x1edc3b783b1076a))) (q (q (w 0x27444c1806d84c6 0xd7c44a810b12d6 0xa5c1f880c480df 0x2e441db89bf0c9a) (w 0x33fc757886f05ae 0x27740378535021e 0x7a402d89d900d6 0x2254026803111ae)) (q (w 0xc609280051366 0xc60188167018d 0x2652026c7010a1d 0xd74261892716fa) (w 0x14b40268bd080b7 0x160c026c99509de 0x22540f7805b13ba 0xc445b80051366)))) (q (q (q (w 0x38e44ca406b824a 0x1ac0e489dd0b06 0x4944d98031116e 0x15dc4a34005800a) (w 0x3cfa018c9351272 0x2f74018406b8586 0x8e00284510046 0x8c002c00501a9)) (q (w 0xc618f82d68047 0x16011801d0009 0x21bc80d84bb169d 0x384344401d9306) (w 0x24840b982a1068a 0x381c0e9819b076a 0x8e0ff835d0206 0x8141bb83030659))) (q (q (w 0x235a037c4fd074e 0xfc032806f031e 0x248405781730272 0x8c45b81ff003a) (w 0x1efc3bb874b0efe 0x276425c8c05101e 0x25ac4d989451306 0x8203bc00513a2)) (q (w 0x2afc3f889bf0062 0x4fc02288d7061e 0x8601d806102e2 0x1da40378d3310dd) (w 0x25ac28b81b302c2 0x3cbc1e940319366 0xc446b838f194e 0x8439f87391ffa))))) (q (q (q (q (w 0x7fc03b810701f6 0x1d2c3bf8023116e 0x301440787bf0eee 0x25144c189d90972) (w 0x144e8896b1366 0x8457789948043 0x260c6028805145a 0x26cc4a289d9000a)) (q (w 0x27740db8bf28043 0x1400a89bf024e 0x225408189d913a2 0x26543f68aee8047) (w 0x141ae81030046 0x28b46404023912a 0xdb200dc8050036 0x21bc253803181ce))) (q (q (w 0x17400d8fb90b56 0x2dac4478173007e 0x1428b81b302c2 0x2a00dc10b12d6) (w 0x7fc74785ab1846 0x223c02781728017 0x1efc3bb874b145a 0x235c005880f100a)) (q (w 0xc044ca810b0036 0x842128023116e 0x25ac4e8800513b2 0x22547f2894503fe) (w 0x3843bd400b9366 0x31d44ee401b8ed2 0x8e3b7865d0043 0x25ac00285170035)))) (q (q (q (w 0x40c40b588c08037 0x289470340458b4e 0x11440787bf015e 0x19400d813b0e86) (w 0x8c28d8173007e 0x7fc4b589d1000a 0x22dc4a2810306ba 0x2c4d988951fca)) (q (w 0x4ac2d5401b9306 0x27bc3de880f0b4e 0x1163b787750eee 0x24625808f1941) (w 0x81404281a500f2 0x21aa004c2af203e 0x6ec25388d701ce 0x17471285a70b56))) (q (q (w 0x5b40b987b7100a 0x1141af801d0e8e 0x76002896b03fe 0x16ac43784a70011) (w 0x552004c0051cee 0x38941da80bf18ba 0x203c40287bf13de 0x274400281b30012)) (q (w 0x1f44ee835f03fe 0x1f740dd87728013 0x2b440b5825f0072 0xe60ff80450b4e) (w 0xe3c0338a2502e1 0x27bc71283b518ba 0xe440788050f7e 0x41c07d800911ae))))))) (q (q (q (q (q (q (w 0xd7c022801d01ee 0x2744002807d13ba 0x26cc4a281ff12d6 0x2772004c9830d32) (w 0x244ca8b1100fa 0x2c00d89b3128a 0x205a004c8951fca 0x2514011851b0272)) (q (w 0x29cc4ca401b8206 0x25141ae80050036 0xc0445b401b8206 0x2c44010401b8036) (w 0x244a2801b132a 0x3f944d988950016 0x22540f7805b0013 0x2a72005c0d5116e))) (q (q (w 0xd143c98789003e 0x6745d283b10582 0x25243a487b70336 0x2c4ee8b990e8e) (w 0x27644e880050b86 0xd7444a810303de 0x22005c0d5116e 0x1fb4605401b809a)) (q (w 0x40c4c180050036 0x35445b835d112a 0x22005c00b137e 0x2a6c4ca401b8392) (w 0x14b46db8048803b 0x6c4ee801d09de 0x35400480050016 0x14b4056400b912a)))) (q (q (q (w 0x2c004872b001a 0x7e0318008801b 0x3400ec9dd003a 0x3540058895000a) (w 0x260c53a8c0a801b 0x7c4ca4021912a 0x22dc00689bf0042 0x7e00580d5000a)) (q (w 0x42c1eb8b5700b1 0x2254002802b132a 0x26fc00e80d50012 0x14005801f001a) (w 0x2e4c1889501aa 0x1400d8b1713b9 0x1a4c4ca810b01aa 0x3a6c44a80090016))) (q (q (w 0x20c4774005824a 0xbc1c3400987a2 0xd41fc85e10ff6 0xdaa005c48d178a) (w 0x87413e870f0d22 0x1c56c400d8e4a 0x1436789a4800f 0x760658e1a8037)) (q (w 0x7e04e86730909 0x1232010c48d0135 0x1c343608a0520ae 0x8e2c888d7074e) (w 0xdc422b903b1715 0x44c135402b880a 0x38941da82a1058a 0x4f43df874b13de))))) (q (q (q (q (w 0xac40788050282 0x22dc01184050b52 0x27444b5856f0afe 0x2c444ca8005134a) (w 0xd7c4ec89f10972 0x260c2ae8acb03fe 0xeac39881ff13b2 0x10fc4ee835f0b3e)) (q (w 0x225406a8005134a 0x212459080208047 0x1c3434786bd0d7e 0x235c1d3901f04c2) (w 0x862cf89a50b22 0x2f1401a84d30129 0x102c7a782051092 0x61a017d01f0fe2))) (q (q (w 0x193c0ff88470f6e 0x2e342498b34806b 0x193c0ff8035095a 0x203c0208f90806b) (w 0xe60ff85a9171a 0x40ec01c869f1601 0x7fc5c5826508ae 0x1d3c7c8404186be)) (q (w 0x12b41bd8039101e 0xbc46b80350082 0x2e2c07b810701f6 0x10944e489d112d6) (w 0x544df864f04ca 0x21bc0ff8b11132a 0xeac4ee835f04d2 0xd64ec8005134a)))) (q (q (q (w 0x235c7a7848d005d 0x9a443780350282 0x15ec2bf88b70042 0xd7c2cf83ab0e62) (w 0x225458889950536 0x144d2843f13ba 0x272401189d901aa 0x235c3f88c488043)) (q (w 0xed445b8daf057a 0x21bc3df80291486 0x129c25f884f109a 0x193c0108ae70de2) (w 0x26540118015137e 0x10fc4ee835f1622 0x144d289d91392 0x6c44a80d503fe))) (q (q (w 0x8e00d89c88043 0xbe00280371349 0x1c00580b71091 0x17c43740358b7e) (w 0xe64ec82bd058e 0xd44df864f1602 0x22dc3f88209203e 0x1065c580f70206)) (q (w 0xd40ae80a302fd 0xbc1d585bf0016 0x844d981d9074e 0x21bc0f7901f0fe2) (w 0x2e06a889503f6 0x1a3c7b580951091 0x19dc57e8ebd06da 0x2c00c805f0502)))))) (q (q (q (q (q (w 0x1fc480f886f0086 0x35444a81ef03f6 0x2e01089b3005e 0xeac44a89d90082) (w 0x27741af80211366 0x4062020c0d5005e 0xd7c036404986be 0xcf40348032809b)) (q (w 0x2ed472a868f01e2 0x16fc0038293029e 0x3e4442740078236 0x16143ee86f1209a) (w 0x330c3db836e8067 0xcc25983d5108e 0x1c4df8fdb0c9e 0x165c02680f701f6))) (q (q (w 0x13f401089b30b2a 0x27441d581e90092 0x260c02088d712d6 0x35401789dd06be) (w 0x144d2889513b2 0x2c0480e8afe8067 0x1ce400389bf0c9e 0x101407b810701f6)) (q (w 0x235c0f480331716 0x26944e8896b0082 0x141d5889513b2 0x27741af80211366) (w 0x260c4e480d5005e 0xce20e8328800f 0x83c14581d50146 0x22544ec8b7310de)))) (q (q (q (w 0xbc4ee835f000a 0x26cc1d3898301aa 0x407c01a40418042 0x40c45b87f10412) (w 0xeac44a804101ee 0xbc01089b301aa 0x211c01c8b5a806b 0x1c7c08188b7203e)) (q (w 0x193c08d831b05de 0xe9c0058035137e 0x1c09c814111ae 0x1444a89d9134a) (w 0x27741af80211366 0x1e4e480d5005e 0x137425a811f11ad 0xedc131886f0ede))) (q (q (w 0x15044df80f70c9e 0x269400380150182 0x3541d5889513b2 0x277401089b3000a) (w 0xca003c01b005e 0x9644df83a720ae 0x144d280b11306 0x4e41d381d08017)) (q (w 0x2c1d38660802b 0x3e042658b3b0d8e 0x156c5b985b510de 0xd7c08589d91306) (w 0x2a6c2c188b70412 0x265405880d5112a 0x26cc00289a5000e 0xa3c57e400b8042))))) (q (q (q (q (w 0x391c054817b16fe 0x24451080d11092 0x3b41ee87a700f6 0xe9c0fd866110de) (w 0x8241af810b1716 0x2c454d8583116e 0x6e4d98005134a 0x3daa017cb870161)) (q (w 0x10e41b685e3047e 0x21bc194897101ce 0x26fc017864d0c2a 0x7ec54d8583116e) (w 0x2c41af810b1716 0x166a017c005134a 0xffc352851d0916 0xf446248447057a))) (q (q (w 0x1fcc412867f02ae 0x2bf475e836d0a0a 0x39c00c87a104c6 0xbc327829b12e2) (w 0x7ec43784dd1e12 0x27444b5801b1716 0x15cc2c0810b13b2 0x160c45b81b306be)) (q (w 0x144d280b11536 0x3c343fc401b9366 0x2f1462480130562 0x3ebc1b9805104ba) (w 0x540c089d112d6 0x4e09c83a703aa 0x2f1442483f1003d 0x39545908d9104ea)))) (w 0xfc6150b7e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5639163528150468646624258305368070),(1,1761401),(2,14429388853),(3,9150666041578696409141),(4,8560302678878136180805),(5,74962256154069736266596405),(6,1040455221934276765),(7,1736825),(8,12987070831176628543513),(9,185597556991157538646002996014665458747806387294904343),(10,87971601793047),(11,8296317647994327530687072294838290),(12,127005338362001),(13,337599988902602534769649977067671392559126),(14,7969952814326437109910),(15,337599989511248164107515216739584737165432),(16,9150666008041444089909),(17,136354877866037),(18,954868682239680565),(19,170161290305797828916345393786474832584729),(20,1950094376336334873),(21,9683530061420486110305043533878771789551070552086),(22,959354142341513348),(24,7674561693325655679112),(27,9335169477575558488117),(33,123709689569425),(34,695760084589329389408634708000),(35,4868318109604165922084120947654791),(37,1071984270166704294),(41,2535600816102031307675343092178969),(42,1382810916588868923926203911319784345466830876),(43,109414159106183),(53,6457081089159628685448),(56,1387144423317872660),(57,132506252312766),(58,127007083085961),(63,13490004101),(67,614091105309866124841919119376),(70,396188267374362574894968021009),(88,8322211925),(89,1153054011127627949),(94,11806281034482084618249),(103,76472860080309007312625748),(106,16643981376),(111,708130115659502703898238566414),(113,77380587624796249010200663),(115,7674624744820420255880),(118,123709689569481),(124,15435874368),(126,60147638608557099930869782),(127,52),(130,69823362190011879207272501),(141,1892519),(146,249),(152,1139547059529613432),(155,131951194415241),(167,15973802213),(180,16175145191),(198,16175145161),(200,11053866268715675176345957795883066567569577132036),(201,1349348909755331459756506900521918566605463572),(203,117108525670534),(213,9334836215053907296401),(220,193),(224,36574175444402937182822425),(231,7010605009111549714574),(238,1013427027636887685),(244,9150296712871999447073),(247,9150287705672744706081),(257,1085490663821090912),(259,1044931881714614408),(262,14020088499305101885472),(267,87421308928086),(271,16980516925),(272,1531271707766267929),(274,8043753310768690602117),(288,4095636594410358423596),(292,9298285040065083605182),(296,262470492258846274375459053589),(298,139104396042465),(299,34156065406625514898464798),(304,8855509139100525920446),(305,1878069768452743188),(307,876630),(309,3910993502291873857566),(312,633898146676441616215547707565),(314,12483674284),(317,574473397533583595474762530869),(322,16174686381),(333,15638257865),(351,4612122919274396745760),(353,11879702673),(357,153),(363,9798992004),(367,36573843402994766131363865),(368,1387137823630499845),(398,132506654941319),(399,127008962683013),(405,6383294112865595826311),(407,309511307094160942554939645977),(409,72544072545535535401287812),(421,13577884612119143186529),(438,774706557619454097),(441,138001461330070),(445,12987016787981033013279),(450,7895909108658213396501),(451,623979814585573784367605579829),(462,12819202207),(475,37783101313542317509124113),(483,544997683828957251),(543,1139537709519003701),(554,1564844),(561,9298244508218461790415),(582,1080981019094589574),(608,2271892346101135253292025345753104),(637,132506655138011),(639,17181843628),(659,131955757621360),(677,4612194978516762591264),(679,17181917351),(683,8855513638850856026253),(718,262472003637517751443241058334),(802,12101532538946816909380),(821,139104396050663),(822,77380144830927622167199917),(841,123709488275657),(886,529902414494705247877689942041),(893,6653437518339196800118881595760708),(897,9445818456958303461533),(909,132506252386505),(918,9297717512285738139678),(925,842261101920100502),(927,1823994134176776196),(928,3318039),(931,229252201357332),(932,3514653),(933,3547445),(937,3318025),(955,3547417),(961,3547423),(969,1783483730447679532),(971,1819512527466643500),(991,3547457),(1002,3514697),(1004,14942340130748496445506),(1010,127008023158985),(1016,117108659953811),(1038,111225344864159682825822285),(1039,15436791929),(1044,3481969),(1057,117657945710616),(1060,1117012568181407864),(1103,126458199482470),(1121,9224335917139552092294),(1134,139104396042430),(1196,1387177408263856153),(1267,4464621025928227135520),(1271,3416445),(1276,1071984270166614182),(1278,9150490364358582894712),(1289,1387144422915022873),(1302,3416405),(1313,3514721),(1316,14647012049144898576388),(1317,194067829268500),(1320,1031441426146369683),(1326,138552827412601),(1334,3416373),(1343,1387177408666705956),(1351,703187724824897537175839735820),(1355,563003283292266521),(1357,4612100396326712680473),(1384,12987070831176427577376),(1397,132506722296001),(1400,12987016787981905764384),(1416,4612122914324849532953),(1424,1044962122311213191),(1428,137454121820307),(1450,864776896871931929),(1476,154485410668564),(1477,2213847997219260776468),(1481,1085494517279801510),(1484,235299515310100),(1485,1711436585461653564),(1492,4612172464368527114300),(1545,1387177409069359124),(1577,16980517023),(1589,4464580457792821952520),(1606,1085495069048881318),(1612,11806208967541325561887),(1647,12987070831177568362525),(1667,139104395452573),(1670,16644882519),(1698,1153054010859233481),(1717,7859258841836291661972),(1721,77380144848956865694474416),(1729,3578961113414436593686),(1747,574468863618817452035002777672),(1767,14698127507),(1774,139104999669869),(1779,118761551274131),(1809,123159664599136),(1813,206716307120201),(1837,124808865546388),(1842,7464553207366021465375787568341009),(1872,16980435169),(1881,123709488275589),(1908,11806353092076257017881),(1959,1040442025512673415),(1966,139103724904605),(2014,118211795820703),(2016,17181663391),(2018,26296350424615404213313556),(2023,11806425149670294814737),(2024,11806425167262682431505),(2057,36573843402994766265679897),(2063,120410818732189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2510082 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1d41db803110dd 0x4c00f89bf0c9e 0x1cec0c0818501da 0x2c00d8139002a) (w 0x844d989d90412 0x160c45b85730b02 0x2c406a88951536 0x144d28007132a)) (q (w 0x235c0f4832e8017 0x1c4ca80b10016 0x225400289a501aa 0x27240b48aea800f) (w 0x144d280070d9e 0xe9c025400b928a 0x1c34281690236 0x15c35e88c28027))) (q (q (w 0xe9c64685f313f2 0x5a4342811b002b 0x323200dc005000e 0xac08d857b01fa) (w 0x235c0a08591057e 0x5a44ee835f0036 0x27444b58023087e 0x144c18007134a)) (q (w 0x225400589b303fe 0x15fc02281728037 0x277200fc1ff0206 0x8600289a5006e) (w 0x1c841d3870300e5 0x13ec1388c8c8047 0x27240b4811b0d0a 0x1c8427f82850d9e)))) (q (q (q (w 0x6c0038005134a 0xd7c5c481728037 0x4c43958d448057 0x1c5407189b2805f) (w 0x1c00289a5005e 0x11c426040318036 0x1edc5478011017a 0x2e643a387491486)) (q (w 0xd742c5858f003e 0x1c6c4ca40118206 0x5cc3b78a2d0442 0x6c0038005134a) (w 0x153a00fc8950206 0xa5442482070dc2 0x2cc6b9866d08c6 0x13fc26d818d050a))) (q (q (w 0x7c02e80338e42 0x26cc00fc0070036 0x7bc01889dd0022 0x26944e8896b116e) (w 0x2c0038699000a 0x4600d8425112a 0x26cc2c88d0711ad 0xc64d289dd005e)) (q (w 0x164446b80131a19 0x27f2009c005134a 0x19b403f88491b9e 0xcc059828508c6) (w 0x1c8427f84db031a 0x6c00880310dce 0x4c4d98005000e 0x235c62980068023))))) (q (q (q (q (w 0x2c45b8d830282 0x4e44a8005134a 0x4c4ee8a4b19bd 0x40c005835d0022) (w 0xba009c895116e 0x26cc00d8007000a 0x7c45b402f8026 0x4c4d9800b03de)) (q (w 0x7fc0154013805e 0x46c1b98248803f 0x1edc05e85a88057 0xbe43d48a6d1486) (w 0x6c0038087003e 0x4c5888995203e 0x7fc5c5814111ae 0x2c010835f0022))) (q (q (w 0x4644a8005134a 0x3f1200fc1dd0059 0x269401188d703d2 0x4c44a8007000a) (w 0x26cc005802106be 0x35ac72d400b8022 0x46c5c985f30d86 0x3434008c18d0d0a)) (q (w 0x2c085899501ee 0x269444a80070036 0x1609282cb000a 0x1ac02385570575) (w 0xe740e782750586 0x81419580a3040a 0x2e3768998800f 0x64003848d0355)))) (q (q (q (w 0x5c3e64007a03e 0x3ec02a84730df6 0x1c464819306f6 0x22a44318de7026e) (w 0x7fc0e08a131cca 0x227c08d81b9126e 0x13f400186db0d9a 0x21043a584b9078e)) (q (w 0xd2c41f8a430faa 0x1094715883d1052 0x1e002800f0c1e 0x269c009c6cd0009) (w 0x1b4c001855d000e 0x72003c005084a 0x191411283d1042e 0x167408d901f090e))) (q (q (w 0x14001899d1152 0x157400786cd0366 0x1f541e386d30006 0x109441e88290696) (w 0x279c5688a970c1e 0x20fc5218af10ade 0x5e00380051c56 0x6e02981b9126d)) (q (w 0x20a41a580031192 0x183c2128e2b107a 0x1c00b86cd000a 0x89416b4017800a) (w 0x3f040ae81570d1e 0x1cc4015826116aa 0x1b9c00786d30372 0xc2ae80f9074e)))))) (q (q (q (q (q (w 0x1400384250da6 0x22fa003c01703fe 0x7fc0f380070372 0x140018527002e) (w 0x388a003c0050d96 0x210c00380050006 0x2182003c0050006 0x5e45388c7019e)) (q (w 0x140018ea1134d 0x361cd800c803b 0x256460988a9126e 0x21043a580050006) (w 0x1c002801d1c56 0xe1c04882168043 0x1fc409b80e706da 0x24dc04688630086))) (q (q (w 0x3dc3738003001a 0x14007901f0412 0x740018021070a 0x6a006c007000a) (w 0x23240028003133e 0x7400680050006 0x140018007133a 0x1c3658004800f)) (q (w 0xcca003c0050d9a 0x14b42778eb31bce 0x6e0018004801b 0x1e00280070a4e) (w 0x7600280031085 0xc4434007800e 0x8e001899c8043 0x5a400d866b134d)))) (q (q (q (w 0xae00380050046 0xaa016c003134d 0x2322015c0050d9a 0xc49b402f8006) (w 0x52018c0050372 0x109408d80030d0a 0x56002802302d2 0x266a019c0031331)) (q (w 0x9c342860d029e 0x1434c899f12a2 0x8c00a802f0006 0xac0038031000a) (w 0x1cb2003c0050d9a 0x80c0024015802e 0x9e0018950802f 0x8400286cb000d))) (q (q (w 0x1e00286cd000a 0x1ddc0b6803f18d5 0x4010c6d51082 0x21043bb816d18d6) (w 0x344bb40018daa 0x7a006c8a512e6 0x22a44cc88631e9e 0x262200fc9751192)) (q (w 0x1f940064015802a 0x6aa00fc015003e 0x399443180198032 0xd675089988057) (w 0x1efc1358fd10001 0x1d043a986d51082 0x266a01bc1ff0f2e 0xb840c840398006))))) (q (q (q (q (w 0x31ac0108037007f 0x21043a5807103fe 0x201bc0050daa 0x21043df826b1f9e) (w 0x1e5c3a087530daa 0x1c46358021007e 0x1436a88410e96 0x367de800c8003)) (q (w 0x21040148699003d 0x140f281fb0daa 0x8627e8024803f 0xeac01b8001003e) (w 0xb5a000c0050046 0x169a00fc31f14a2 0x20743ec858d01be 0x5c401e801f1336))) (q (q (w 0x90439f8a490076 0x961bd87970f26 0x941aa838d2025 0x39944318019005e) (w 0x22a47ae899903fe 0x3c00186db12ea 0x407b810701f6 0x1ddc011802d0052)) (q (w 0x20fc52188410f06 0x1436a883d1052 0x46c1b98ddc8003 0xa941a981390d46) (w 0x3ba416f816d0716 0x21043bb87bf03fe 0x1436a883d1052 0x377435140198582)))) (q (q (q (w 0xd4c1c582a506e6 0x5b41da83b30272 0x20f441487770f7e 0x1b54420811b0582) (w 0x3401a4025800a 0x940fd8021002a 0x641d58699005e 0x1b544208029005a)) (q (w 0x79464c400d800a 0x22a40158998802b 0x40c00186db1d42 0x54017800d01ee) (w 0x41608023005a 0x20f43df88290062 0x1400386d51082 0x3600189a28003))) (q (q (w 0x23741c5821f2025 0x5a00ac0050046 0xb4006801504aa 0x400280310046) (w 0x9c002400184ce 0x16fc590801e801b 0x2c8459482d6802b 0x182401c85bf063e)) (q (w 0x1b6c2fd866b1346 0x25d44d38017801e 0x34000801b133a 0x52000c007000a) (w 0x65c008400d8536 0x1b340004011863a 0x8b46d34001800a 0xa47ae88a8802b))))))) (q (q (q (q (w 0x1b5416f88411332 0x268c1ad82c5000a 0x11540dc88dd126e 0x413b843f002e) (w 0x6c44f8007020a 0x1400d8a5d000a 0x5e30a827a8003 0x600286cb0001)) (q (w 0x22a200cc00312e9 0x2e6c00a401f8006 0x21043a5835914fe 0x404c12b883713de) (w 0xe430486d505be 0x2c008800d1346 0x2a5c00f859f0036 0xa6c018800106be))) (q (q (w 0x1c13380230032 0xdec1284015800a 0x27bc1318a43041a 0x1b545d48837107e) (w 0xe42a5864f0c12 0x2c008800d1346 0x7fc58880150006 0x6400f803106be)) (q (w 0x167c003802304ce 0x1b340028001152e 0xe00286cb000a 0x2e00286cd0061) (w 0xedc5d4800910c5 0xd7c002864f0c12 0xe2004c5410d26 0x414d8009002e)))) (q (q (w 0xcc34989a30016 0x1400380190006 0x1a4c38d881f0026 0x1c00c80030066) (w 0x3c0cc8013000a 0x2401c4011800a 0x1c6c4d1829b001a 0x1a4c40f8693000a)) (q (w 0x4400f800f000a 0x2c00980190066 0x400280070006 0x7f82cb003a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h20 h44 h58 h59 h64 h81 h91 h92 h110 h111 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have good : Claims4 f s2510082 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,Z797,Z1770,Z2650⟩,⟨⟨Z185,Z3927,Z185,Z185⟩,(R u21 Z1083 21),(R u101 Z1938 101),Z2812⟩,⟨⟨Z470,(R Z4024 u20 20),Z470,Z470⟩,(R u92 Z1325 92),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u127 Z3239 127)⟩,⟨⟨Z645,Z4110,Z645,Z645⟩,Z1545,Z2346,Z3460⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,Z822,Z1815,Z2682⟩,⟨⟨(R Z323 u5 5),Z3946,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R Z2880 u64 64)⟩,⟨⟨Z496,Z4042,Z496,Z496⟩,(R u92 (R u91 Z1423 91) 92),Z2211,(R u127 Z3298 127)⟩,⟨⟨Z699,Z4128,Z699,Z699⟩,(R u127 Z1595 127),Z2437,Z3563⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,Z926,Z1864,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z375,Z3967,Z375,Z375⟩,Z1191,Z2034,(R u121 Z2941 121)⟩,⟨⟨Z519,Z4074,Z519,Z519⟩,Z1447,Z2260,Z3326⟩,⟨⟨Z747,Z4146,Z747,Z747⟩,Z1656,(R Z2537 u81 81),Z3620⟩⟩,⟨⟨⟨Z150,Z3907,Z150,Z150⟩,(R u92 Z1030 92),(R u101 Z1895 101),Z2778⟩,⟨⟨(R u1 Z417 1),Z3993,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1226,Z2057,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u91 Z557 91),Z4091,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1515,Z2276,Z3399⟩,⟨Z781,Z1734,(R Z2592 u122 122),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,Z807,Z1796,Z2658⟩,⟨⟨Z192,Z3931,Z192,Z192⟩,(R u85 Z1103 85),(R u37 Z1959 37),Z2839⟩,⟨⟨Z474,(R Z4028 u20 20),Z474,Z474⟩,(R u92 (R u91 Z1368 91) 92),(R (R Z2143 u44 44) u58 58),(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨⟨Z654,Z4115,Z654,Z654⟩,Z1550,Z2354,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,Z828,Z1828,Z2686⟩,⟨⟨Z334,Z3951,Z334,Z334⟩,(R u85 Z1157 85),Z2016,(R Z2885 u64 64)⟩,⟨⟨Z501,Z4046,Z501,Z501⟩,(R u92 (R u91 Z1427 91) 92),(R (R Z2221 u111 111) u123 123),Z3302⟩,⟨⟨(R Z719 u110 110),Z4133,(R Z719 u110 110),(R Z719 u110 110)⟩,(R u127 Z1599 127),(R (R Z2460 u44 44) u64 64),Z3569⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z932 u81 81),Z1868,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z384,Z3971,Z384,Z384⟩,(R Z1205 u20 20),Z2045,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z542,Z4079,Z542,Z542⟩,(R u85 Z1481 85),Z2264,Z3337⟩,⟨⟨Z752,Z4151,Z752,Z752⟩,(R u101 (R u65 Z1692 65) 101),Z2560,Z3644⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3911,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1052 21),Z1905,Z2793⟩,⟨⟨(R u65 Z440 65),Z4001,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2061,Z3178⟩,⟨⟨Z567,Z4096,Z567,Z567⟩,Z1525,(R u101 Z2322 101),Z3427⟩,⟨Z785,Z1750,Z2627,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3776,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z813,Z1800,Z2674⟩,⟨⟨Z284,Z3935,Z284,Z284⟩,(R u85 Z1107 85),(R u37 Z1969 37),(R u127 Z2850 127)⟩,⟨⟨Z479,(R Z4032 u20 20),Z479,Z479⟩,(R u92 (R u91 Z1373 91) 92),(R Z2167 u122 122),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨(R Z666 u69 69),Z4119,(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R Z1579 u27 27) u63 63),Z2389,Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3853,(R u65 Z68 65),(R u65 Z68 65)⟩,Z901,(R Z1842 u44 44),Z2690⟩,⟨⟨Z344,Z3955,Z344,Z344⟩,(R u85 Z1167 85),Z2022,Z2906⟩,⟨⟨Z505,Z4066,Z505,Z505⟩,(R u92 Z1431 92),Z2252,Z3316⟩,⟨⟨(R Z723 u110 110),Z4137,(R Z723 u110 110),(R Z723 u110 110)⟩,(R (R Z1629 u28 28) u64 64),Z2480,Z3610⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z970 91),(R u37 Z1876 37),Z2765⟩,⟨⟨Z401,Z3975,Z401,Z401⟩,Z1217,Z2049,(R (R u59 (R Z3024 u27 27) 59) u63 63)⟩,⟨⟨(R u91 Z546 91),Z4083,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1496,Z2268,Z3352⟩,⟨⟨(R Z773 u111 111),Z4156,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1712,(R Z2567 u58 58),Z3654⟩⟩,⟨⟨⟨Z174,Z3916,Z174,Z174⟩,(R u85 Z1064 85),(R u37 Z1909 37),Z2797⟩,⟨⟨(R u65 Z449 65),Z4011,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1280 121),(R u121 Z2096 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4100,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1533,Z2333,Z3434⟩,⟨Z789,Z1754,(R Z2641 u123 123),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,Z817,Z1810,Z2678⟩,⟨⟨Z288,Z3940,Z288,Z288⟩,(R u85 Z1111 85),(R u101 Z1985 101),Z2859⟩,⟨⟨Z489,Z4038,Z489,Z489⟩,(R u91 Z1384 91),Z2188,(R u127 Z3294 127)⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,(R u127 Z1588 127),(R Z2403 u63 63),Z3525⟩⟩,⟨⟨⟨Z87,Z3860,Z87,Z87⟩,Z921,Z1846,Z2694⟩,⟨⟨(R Z352 u69 69),Z3959,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1171 85),Z2028,Z2910⟩,⟨⟨Z512,Z4070,Z512,Z512⟩,(R u92 Z1438 92),Z2256,Z3321⟩,⟨⟨Z741,Z4142,Z741,Z741⟩,(R u92 Z1644 92),(R (R Z2485 u110 110) u111 111),Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3900 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z982 91),(R u101 Z1889 101),Z2770⟩,⟨⟨Z405,Z3979,Z405,Z405⟩,Z1221,Z2053,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z551,Z4087,Z551,Z551⟩,Z1507,Z2272,Z3382⟩,⟨⟨Z777,Z4162,Z777,Z777⟩,Z1727,Z2586,Z3661⟩⟩,⟨⟨⟨Z179,(R Z3922 u20 20),Z179,Z179⟩,(R u21 Z1077 21),(R u101 Z1932 101),Z2802⟩,⟨⟨Z460,(R Z4020 u20 20),Z460,Z460⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u121 Z2109 121),(R Z3206 u122 122)⟩,⟨⟨(R u92 Z611 92),Z4106,(R u92 Z611 92),(R u92 Z611 92)⟩,Z1541,Z2342,Z3449⟩,⟨Z793,Z1758,(R Z2646 u123 123),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z804,Z1771,Z2652⟩,⟨⟨Z186,Z3928,Z186,Z186⟩,(R u21 Z1084 21),(R u101 Z1941 101),(R Z2832 u63 63)⟩,⟨⟨Z471,(R Z4025 u20 20),Z471,Z471⟩,(R u92 Z1326 92),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u127 Z3241 127)⟩,⟨⟨Z647,Z4111,Z647,Z647⟩,Z1546,Z2348,Z3467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,Z823,Z1817,Z2683⟩,⟨⟨Z331,Z3948,Z331,Z331⟩,(R u21 Z1132 21),(R u101 Z2000 101),(R Z2881 u64 64)⟩,⟨⟨Z498,Z4043,Z498,Z498⟩,(R u92 (R u91 Z1424 91) 92),(R (R Z2217 u111 111) u123 123),(R u127 Z3299 127)⟩,⟨⟨Z700,Z4129,Z700,Z700⟩,(R u91 Z1596 91),Z2439,Z3564⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,Z927,Z1865,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z377,Z3968,Z377,Z377⟩,Z1196,Z2042,(R u121 Z2942 121)⟩,⟨⟨Z521,Z4075,Z521,Z521⟩,(R u21 Z1449 21),Z2261,Z3327⟩,⟨⟨Z748,Z4148,Z748,Z748⟩,Z1659,Z2541,Z3632⟩⟩,⟨⟨⟨Z152,Z3908,Z152,Z152⟩,Z1038,(R u101 Z1896 101),Z2790⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3995,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1227,Z2058,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u91 Z558 91),Z4092,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1516,(R u37 Z2278 37),Z3403⟩,⟨Z782,Z1735,(R Z2593 u122 122),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,Z808,Z1797,Z2659⟩,⟨⟨Z193,Z3932,Z193,Z193⟩,(R u85 Z1104 85),(R u37 Z1960 37),(R u127 Z2840 127)⟩,⟨⟨Z475,(R Z4029 u20 20),Z475,Z475⟩,(R u92 (R u91 Z1369 91) 92),Z2152,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z656,Z4116,Z656,Z656⟩,Z1553,Z2383,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R u1 Z836 1) 21),Z1831,Z2687⟩,⟨⟨Z335,Z3952,Z335,Z335⟩,(R u85 Z1158 85),Z2017,Z2888⟩,⟨⟨Z502,Z4047,Z502,Z502⟩,(R u92 (R u91 Z1428 91) 92),(R (R Z2222 u111 111) u123 123),Z3304⟩,⟨⟨(R Z720 u110 110),Z4134,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1606,(R (R Z2461 u44 44) u64 64),Z3570⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z934 u81 81),Z1869,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z388,Z3972,Z388,Z388⟩,Z1214,Z2046,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z543,Z4080,Z543,Z543⟩,(R u85 Z1482 85),Z2265,Z3339⟩,⟨⟨Z753,Z4152,Z753,Z753⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u49 49) u58 58),Z3649⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3912,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),Z2794⟩,⟨⟨(R u65 Z441 65),Z4003,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1271 121),Z2062,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z586 u28 28),Z4097,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1529,(R (R Z2325 u110 110) u111 111),Z3428⟩,⟨Z786,Z1751,Z2630,Z3712⟩⟩⟩,⟨⟨⟨⟨Z35,Z3778,Z35,Z35⟩,Z814,Z1801,Z2675⟩,⟨⟨Z285,Z3936,Z285,Z285⟩,(R u85 Z1108 85),(R u37 Z1970 37),Z2851⟩,⟨⟨Z484,Z4035,Z484,Z484⟩,(R u92 (R u91 Z1375 91) 92),(R (R Z2168 u110 110) u122 122),(R u127 Z3291 127)⟩,⟨⟨(R Z668 u69 69),Z4120,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u127 Z1583 127),Z2391,Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,Z903,(R Z1843 u44 44),Z2691⟩,⟨⟨(R Z347 u69 69),Z3956,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1168 85),Z2023,Z2907⟩,⟨⟨Z506,Z4067,Z506,Z506⟩,(R u92 Z1433 92),Z2253,Z3317⟩,⟨⟨Z724,Z4138,Z724,Z724⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2482 u110 110) u111 111),Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3895,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z971 91),(R u37 Z1879 37),Z2766⟩,⟨⟨Z402,Z3976,Z402,Z402⟩,Z1218,Z2050,Z3052⟩,⟨⟨Z547,Z4084,Z547,Z547⟩,Z1500,Z2269,Z3357⟩,⟨⟨(R Z774 u111 111),Z4157,(R Z774 u111 111),(R Z774 u111 111)⟩,Z1723,Z2573,Z3656⟩⟩,⟨⟨⟨Z176,Z3918,Z176,Z176⟩,(R u85 Z1066 85),(R u37 Z1910 37),Z2798⟩,⟨⟨(R u65 Z450 65),Z4013,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,(R u121 Z2100 121),Z3193⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4103,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1536,Z2335,Z3436⟩,⟨Z790,Z1755,(R Z2642 u123 123),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,Z818,Z1811,Z2679⟩,⟨⟨Z291,Z3941,Z291,Z291⟩,(R u85 Z1112 85),(R u101 Z1987 101),Z2872⟩,⟨⟨Z491,Z4039,Z491,Z491⟩,(R (R u91 Z1393 91) u123 123),(R u59 Z2189 59),(R u127 Z3295 127)⟩,⟨⟨Z694,Z4125,Z694,Z694⟩,(R u127 Z1589 127),(R Z2406 u63 63),Z3545⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,Z922,Z1848,Z2695⟩,⟨⟨Z353,(R Z3963 u20 20),Z353,Z353⟩,Z1180,Z2029,Z2911⟩,⟨⟨Z513,Z4071,Z513,Z513⟩,(R u92 Z1439 92),Z2257,Z3322⟩,⟨⟨Z743,Z4143,Z743,Z743⟩,(R u92 Z1645 92),(R Z2486 u111 111),Z3617⟩⟩,⟨⟨⟨Z139,Z3901,Z139,Z139⟩,Z1018,(R u101 Z1890 101),Z2771⟩,⟨⟨Z406,(R Z3981 u20 20),Z406,Z406⟩,Z1222,Z2054,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u91 Z554 91),Z4088,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1511,Z2273,Z3388⟩,⟨⟨Z778,Z4163,Z778,Z778⟩,Z1728,(R Z2588 u122 122),Z3663⟩⟩,⟨⟨⟨Z180,Z3923,Z180,Z180⟩,(R u21 Z1078 21),(R u101 Z1934 101),Z2803⟩,⟨⟨Z462,(R Z4021 u20 20),Z462,Z462⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2112,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z613,Z4107,Z613,Z613⟩,Z1542,Z2343,Z3454⟩,⟨Z794,Z1760,Z2647,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,Z805,Z1774,Z2653⟩,⟨⟨Z187,Z3929,Z187,Z187⟩,(R u21 Z1085 21),(R Z1957 u110 110),(R u127 Z2837 127)⟩,⟨⟨Z472,(R Z4026 u20 20),Z472,Z472⟩,(R u92 Z1328 92),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u127 Z3246 127)⟩,⟨⟨Z648,Z4112,Z648,Z648⟩,Z1547,Z2351,Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R u1 Z45 1),(R u1 Z45 1)⟩,Z824,Z1818,Z2684⟩,⟨⟨Z332,Z3949,Z332,Z332⟩,(R u21 Z1144 21),(R Z2009 u111 111),(R Z2883 u64 64)⟩,⟨⟨Z499,Z4044,Z499,Z499⟩,(R u92 (R u91 Z1425 91) 92),(R (R Z2219 u111 111) u123 123),(R u127 Z3300 127)⟩,⟨⟨Z703,Z4130,Z703,Z703⟩,(R u127 (R u91 Z1597 91) 127),(R (R Z2456 u44 44) u64 64),Z3566⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,Z929,Z1866,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z378,Z3969,Z378,Z378⟩,Z1197,Z2043,(R u121 Z2943 121)⟩,⟨⟨(R Z538 u27 27),Z4076,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u21 Z1461 21),Z2262,Z3328⟩,⟨⟨Z749,Z4149,Z749,Z749⟩,(R u37 (R u1 Z1666 1) 37),Z2554,Z3635⟩⟩,⟨⟨⟨Z156,Z3909,Z156,Z156⟩,(R u21 Z1046 21),(R u101 Z1898 101),Z2791⟩,⟨⟨(R u65 Z434 65),Z3997,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1228,Z2059,(R u121 Z3150 121)⟩,⟨⟨Z560,Z4093,Z560,Z560⟩,Z1518,(R u37 Z2285 37),Z3417⟩,⟨Z783,Z1737,Z2594,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,Z811,Z1798,Z2661⟩,⟨⟨Z247,Z3933,Z247,Z247⟩,(R u85 Z1105 85),(R u37 Z1961 37),(R u127 Z2841 127)⟩,⟨⟨Z476,(R Z4030 u20 20),Z476,Z476⟩,(R u92 (R u91 Z1370 91) 92),(R (R Z2164 u110 110) u122 122),(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩,⟨⟨Z660,Z4117,Z660,Z660⟩,Z1556,Z2386,Z3496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R u65 Z65 65),(R u65 Z65 65)⟩,Z883,(R Z1839 u44 44),Z2688⟩,⟨⟨Z336,Z3953,Z336,Z336⟩,(R u85 Z1159 85),Z2019,Z2890⟩,⟨⟨Z503,Z4048,Z503,Z503⟩,(R u92 (R u91 Z1429 91) 92),Z2250,Z3306⟩,⟨⟨(R Z721 u110 110),Z4135,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1608,Z2478,Z3602⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z967 91),Z1870,Z2753⟩,⟨⟨Z396,Z3973,Z396,Z396⟩,Z1215,Z2047,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u91 Z544 91),Z4081,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u85 Z1488 85),Z2266,Z3341⟩,⟨⟨Z761,Z4154,Z761,Z761⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2563 u49 49) u58 58),Z3651⟩⟩,⟨⟨⟨Z172,Z3914,Z172,Z172⟩,(R u85 Z1060 85),(R u37 Z1907 37),Z2795⟩,⟨⟨(R u65 Z443 65),Z4006,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2063,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4098,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1530,Z2330,Z3432⟩,⟨Z787,Z1752,Z2632,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3780,(R u1 Z36 1),(R u1 Z36 1)⟩,Z815,Z1808,Z2676⟩,⟨⟨Z286,Z3937,Z286,Z286⟩,(R u85 Z1109 85),(R u37 Z1972 37),(R u127 Z2852 127)⟩,⟨⟨Z486,Z4036,Z486,Z486⟩,(R u91 Z1379 91),(R (R Z2169 u110 110) u122 122),(R u127 Z3292 127)⟩,⟨⟨(R Z669 u69 69),Z4121,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u91 Z1585 91),Z2395,Z3522⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3856,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z904 u20 20),(R Z1844 u44 44),Z2692⟩,⟨⟨(R Z349 u69 69),Z3957,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),Z2025,Z2908⟩,⟨⟨Z507,Z4068,Z507,Z507⟩,(R u92 Z1434 92),Z2254,Z3318⟩,⟨⟨Z734,Z4139,Z734,Z734⟩,(R (R Z1632 u28 28) u64 64),(R (R Z2483 u110 110) u111 111),Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3896,(R u65 Z128 65),(R u65 Z128 65)⟩,Z972,(R u37 Z1885 37),Z2767⟩,⟨⟨Z403,Z3977,Z403,Z403⟩,Z1219,Z2051,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u91 Z548 91),Z4085,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1501,Z2270,Z3359⟩,⟨⟨(R Z775 u111 111),Z4158,(R Z775 u111 111),(R Z775 u111 111)⟩,Z1724,Z2579,Z3658⟩⟩,⟨⟨⟨Z177,Z3919,Z177,Z177⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1911 37),Z2799⟩,⟨⟨Z455,(R Z4017 u20 20),Z455,Z455⟩,Z1305,(R u121 Z2102 121),Z3199⟩,⟨⟨(R u92 Z607 92),Z4104,(R u92 Z607 92),(R u92 Z607 92)⟩,Z1539,Z2340,Z3437⟩,⟨Z791,Z1756,(R Z2644 u123 123),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3817,(R u1 Z40 1),(R u1 Z40 1)⟩,Z819,Z1813,Z2680⟩,⟨⟨Z293,(R Z3943 u20 20),Z293,Z293⟩,Z1128,(R u101 Z1988 101),Z2875⟩,⟨⟨Z492,Z4040,Z492,Z492⟩,(R u92 (R u91 Z1421 91) 92),(R (R Z2192 u41 41) u44 44),(R u127 Z3296 127)⟩,⟨⟨Z697,Z4126,Z697,Z697⟩,(R u91 Z1591 91),(R Z2408 u63 63),Z3546⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3862,(R u1 Z89 1),(R u1 Z89 1)⟩,Z924,Z1849,Z2696⟩,⟨⟨Z371,Z3964,Z371,Z371⟩,Z1182,Z2030,(R u121 Z2939 121)⟩,⟨⟨Z516,Z4072,Z516,Z516⟩,(R u92 Z1440 92),Z2258,Z3323⟩,⟨⟨Z745,Z4144,Z745,Z745⟩,(R u92 Z1650 92),(R Z2487 u110 110),Z3618⟩⟩,⟨⟨⟨Z141,Z3903,Z141,Z141⟩,(R u92 Z1020 92),(R u101 Z1891 101),Z2776⟩,⟨⟨(R u1 Z408 1),Z3983,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1223,Z2055,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z555 91),Z4089,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1512,Z2274,Z3390⟩,⟨⟨Z779,Z4165,Z779,Z779⟩,Z1729,(R Z2589 u122 122),Z3665⟩⟩,⟨⟨⟨Z182,Z3925,Z182,Z182⟩,(R u21 Z1080 21),(R u101 Z1935 101),Z2804⟩,⟨⟨Z463,(R Z4022 u20 20),Z463,Z463⟩,(R (R Z1313 u25 25) u58 58),Z2117,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z618,Z4108,Z618,Z618⟩,Z1543,Z2344,Z3456⟩,⟨Z795,Z1761,Z2648,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,Z806,Z1791,Z2655⟩,⟨⟨Z191,Z3930,Z191,Z191⟩,(R u21 Z1086 21),Z1958,Z2838⟩,⟨⟨Z473,(R Z4027 u20 20),Z473,Z473⟩,(R Z1339 u122 122),(R (R Z2142 u41 41) u58 58),(R u127 Z3252 127)⟩,⟨⟨Z651,Z4114,Z651,Z651⟩,Z1548,Z2353,Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R u65 Z62 65),(R u65 Z62 65)⟩,Z826,Z1825,Z2685⟩,⟨⟨Z333,Z3950,Z333,Z333⟩,(R u85 Z1156 85),Z2011,(R Z2884 u64 64)⟩,⟨⟨Z500,Z4045,Z500,Z500⟩,(R u92 (R u91 Z1426 91) 92),(R Z2220 u123 123),Z3301⟩,⟨⟨Z709,Z4131,Z709,Z709⟩,(R u127 (R u91 Z1598 91) 127),(R (R Z2458 u44 44) u64 64),Z3568⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z930 u81 81),Z1867,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z379,Z3970,Z379,Z379⟩,Z1202,Z2044,(R u121 Z2944 121)⟩,⟨⟨Z539,Z4077,Z539,Z539⟩,(R u85 Z1475 85),Z2263,Z3331⟩,⟨⟨Z751,Z4150,Z751,Z751⟩,(R u37 (R u1 Z1672 1) 37),Z2557,Z3639⟩⟩,⟨⟨⟨Z159,Z3910,Z159,Z159⟩,(R u21 Z1048 21),(R u101 (R Z1904 u69 69) 101),Z2792⟩,⟨⟨(R u65 Z437 65),Z3999,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1230,Z2060,Z3158⟩,⟨⟨Z565,Z4095,Z565,Z565⟩,Z1519,(R u101 Z2320 101),Z3424⟩,⟨Z784,Z1749,Z2626,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3764,(R u65 Z32 65),(R u65 Z32 65)⟩,Z812,Z1799,Z2664⟩,⟨⟨(R Z272 u5 5),Z3934,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1106 85),(R u37 Z1962 37),(R u127 Z2849 127)⟩,⟨⟨Z478,(R Z4031 u20 20),Z478,Z478⟩,(R u92 (R u91 Z1372 91) 92),(R (R Z2166 u110 110) u122 122),(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨⟨(R Z665 u69 69),Z4118,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1561,Z2387,Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3832,(R u65 Z67 65),(R u65 Z67 65)⟩,Z900,(R Z1840 u44 44),Z2689⟩,⟨⟨Z343,Z3954,Z343,Z343⟩,(R u85 Z1166 85),Z2020,Z2897⟩,⟨⟨Z504,Z4065,Z504,Z504⟩,(R u92 (R u91 Z1430 91) 92),Z2251,Z3307⟩,⟨⟨(R Z722 u110 110),Z4136,(R Z722 u110 110),(R Z722 u110 110)⟩,(R (R Z1628 u28 28) u64 64),Z2479,Z3608⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,Z969,(R u37 Z1873 37),Z2764⟩,⟨⟨Z400,Z3974,Z400,Z400⟩,Z1216,Z2048,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z545,Z4082,Z545,Z545⟩,(R u85 Z1490 85),Z2267,Z3351⟩,⟨⟨(R Z772 u111 111),Z4155,(R Z772 u111 111),(R Z772 u111 111)⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2565 u49 49) u58 58),Z3653⟩⟩,⟨⟨⟨Z173,Z3915,Z173,Z173⟩,(R u85 Z1062 85),(R u37 Z1908 37),Z2796⟩,⟨⟨(R u65 Z447 65),Z4009,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 (R u91 Z1277 91) 121),(R u121 Z2093 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4099,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1532,Z2332,Z3433⟩,⟨Z788,Z1753,Z2639,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3810,(R u1 Z37 1),(R u1 Z37 1)⟩,Z816,Z1809,Z2677⟩,⟨⟨Z287,Z3938,Z287,Z287⟩,(R u85 Z1110 85),(R u37 Z1973 37),Z2855⟩,⟨⟨Z488,Z4037,Z488,Z488⟩,(R u91 Z1381 91),Z2170,(R u127 Z3293 127)⟩,⟨⟨(R Z670 u69 69),Z4122,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u127 (R u91 Z1586 91) 127),Z2400,Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z906 u20 20),Z1845,Z2693⟩,⟨⟨(R Z350 u69 69),Z3958,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1170 85),Z2026,Z2909⟩,⟨⟨Z509,Z4069,Z509,Z509⟩,(R u92 Z1436 92),Z2255,Z3319⟩,⟨⟨Z736,Z4141,Z736,Z736⟩,Z1635,(R (R Z2484 u110 110) u111 111),Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3897,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z980 91),(R u37 (R Z1888 u5 5) 37),Z2768⟩,⟨⟨Z404,Z3978,Z404,Z404⟩,Z1220,Z2052,(R u92 Z3097 92)⟩,⟨⟨(R u91 Z550 91),Z4086,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1504,Z2271,Z3375⟩,⟨⟨(R Z776 u111 111),Z4159,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1726,Z2580,Z3660⟩⟩,⟨⟨⟨Z178,Z3920,Z178,Z178⟩,Z1076,(R u37 Z1913 37),Z2801⟩,⟨⟨Z459,(R Z4019 u20 20),Z459,Z459⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u121 Z2106 121),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u92 Z610 92),Z4105,(R u92 Z610 92),(R u92 Z610 92)⟩,Z1540,Z2341,Z3439⟩,⟨Z792,Z1757,(R Z2645 u123 123),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3821,(R u1 Z41 1),(R u1 Z41 1)⟩,Z821,Z1814,Z2681⟩,⟨⟨(R Z298 u69 69),Z3944,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,(R u101 Z1996 101),Z2878⟩,⟨⟨Z495,Z4041,Z495,Z495⟩,(R u92 (R u91 Z1422 91) 92),Z2205,(R u127 Z3297 127)⟩,⟨⟨Z698,Z4127,Z698,Z698⟩,(R u127 (R u91 Z1592 91) 127),Z2435,Z3551⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3863,(R u1 Z90 1),(R u1 Z90 1)⟩,Z925,Z1859,Z2700⟩,⟨⟨Z372,Z3966,Z372,Z372⟩,Z1190,Z2031,(R u121 Z2940 121)⟩,⟨⟨Z517,Z4073,Z517,Z517⟩,(R u92 Z1446 92),Z2259,Z3325⟩,⟨⟨Z746,Z4145,Z746,Z746⟩,(R u92 Z1651 92),(R u121 Z2516 121),Z3619⟩⟩,⟨⟨⟨Z146,Z3906,Z146,Z146⟩,(R u92 Z1026 92),(R u101 Z1894 101),Z2777⟩,⟨⟨(R u1 Z411 1),Z3987,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1224,Z2056,(R u121 Z3138 121)⟩,⟨⟨Z556,Z4090,Z556,Z556⟩,Z1513,Z2275,Z3395⟩,⟨Z780,Z1732,(R Z2591 u122 122),Z3666⟩⟩,⟨⟨⟨Z183,Z3926,Z183,Z183⟩,(R u21 Z1081 21),(R u101 Z1937 101),Z2806⟩,⟨⟨Z469,(R Z4023 u20 20),Z469,Z469⟩,(R (R Z1314 u28 28) u58 58),Z2135,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R Z642 u5 5),Z4109,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1544,Z2345,Z3458⟩,⟨Z796,Z1765,Z2649,Z3752⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
