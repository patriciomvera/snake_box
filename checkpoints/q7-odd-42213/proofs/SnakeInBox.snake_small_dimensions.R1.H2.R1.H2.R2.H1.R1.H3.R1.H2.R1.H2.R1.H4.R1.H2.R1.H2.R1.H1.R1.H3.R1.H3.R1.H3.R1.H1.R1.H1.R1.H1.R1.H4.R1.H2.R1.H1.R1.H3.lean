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
private def s2510082 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1597547) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92919941079177) (lf 62128917192781) (lf 17249034479)) (node (lf 112710479126669) (lf 8855301943827497287824) (lf 136904298930329) (lf 3211569)) (node (lf 6641530511650192507012) (lf 103916399665309) (lf 1062977070777794724) (lf 83572547584016)) (node (lf 105014166282391) (lf 56630151028807) (lf 132507057627309) (lf 12080021539))) (node (node (node (lf 11074084997) (lf 138551887888456) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 123709085556881) (lf 17248952513)) (node (lf 82209907429036952849072136) (lf 846776247694688404) (lf 16980336853) (lf 3424585)) (node (lf 10671546515) (lf 106115691405471) (lf 66528037642343) (lf 98966247473176)) (node (lf 18143888220177) (lf 12101532530700077023300) (lf 131407143362735) (lf 1597608))) (node (node (node (lf 13355835527) (lf 136353804124246) (lf 13355835527) (lf 13355835527)) (lf 4228259887) (lf 22817710148) (lf 3326211)) (node (lf 14161191059) (lf 2039977) (lf 1135030266031079580) (lf 3408225)) (node (lf 10805780629) (lf 1441187619047702560) (lf 128108608430249) (lf 10469269532)) (node (lf 106113677893777) (lf 1695939) (lf 9445818463007429755056) (lf 116560312827956))) (node (node (node (lf 84122371432581) (lf 15772467302) (lf 84122371432581) (lf 84122371432581)) (lf 97318524493969) (lf 123709622509781) (lf 3490073)) (node (lf 46732801122309) (lf 9224227824150620029082) (lf 15101272225) (lf 3252619)) (node (lf 10478020867438799912972) (lf 46734143692805) (lf 1941739) (lf 11275583518)) (node (lf 125906229469349) (lf 1695823) (lf 16980599003) (lf 125357211287616)))) (node (node (node (node (lf 1204359) (lf 16644595832) (lf 1204359) (lf 1204359)) (lf 15637749925) (lf 62128917192721) (lf 140754267521214)) (node (lf 87420906365063) (lf 1532083) (lf 9150593986187843240088) (lf 3506485)) (node (lf 17044108140551) (lf 139101174472877) (lf 128108608413863) (lf 98965710602256)) (node (lf 855771900802154638) (lf 113812943986823) (lf 9298240007368016167116) (lf 14227767331))) (node (node (node (lf 13221601413) (lf 126458065109076) (lf 13221601413) (lf 13221601413)) (lf 4094009357) (lf 132505178546321) (lf 141304224686305)) (node (lf 7674566190327676371080) (lf 1368215) (lf 16980386005) (lf 3244363)) (node (lf 118208171532423) (lf 106115691307167) (lf 62129454227529) (lf 109961363914776)) (node (lf 53328528777233) (lf 114912455614601) (lf 62129722695761) (lf 15033761888))) (node (node (node (lf 7305658333200028598407) (lf 15033262176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702671) (lf 186922681532436) (lf 3547567)) (node (lf 7748434236364146507923) (lf 12953395353) (lf 53332690034719) (lf 3514795)) (node (lf 1269787) (lf 17248559281) (lf 136904835899593) (lf 13087506460)) (node (lf 123708011454609) (lf 1053962173398220994) (lf 1859795) (lf 126455917625396))) (node (node (node (lf 110512261111941) (lf 16107044971) (lf 110512261111941) (lf 110512261111941)) (lf 132503030849681) (lf 123709622509769) (lf 3522845)) (node (lf 99516339626131) (lf 68723839311931) (lf 1153045214162190496) (lf 3473785)) (node (lf 10537361557) (lf 125907840344261) (lf 1941613) (lf 109961766567966)) (node (lf 125906229436549) (lf 14027448519) (lf 16846119099) (lf 131954281152576)))) (node (node (node (node (lf 1089541) (lf 117661166649416) (lf 1089541) (lf 1089541)) (lf 10994736881380318609442) (lf 114912858284177) (lf 17249050873)) (node (lf 113811198713999) (lf 33538661720085) (lf 1794139) (lf 3408193)) (node (lf 87421443301523) (lf 139100905906333) (lf 1071984270166999206) (lf 123154966773776)) (node (lf 18144022470673) (lf 127008023109831) (lf 13503516619794991923246) (lf 15435874339))) (node (node (node (lf 7231862348606289805445) (lf 136353669906516) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906250925) (lf 14430150867) (lf 9482761497348356702400)) (node (lf 7674638256168252833928) (lf 1581237) (lf 16980385949) (lf 3391829)) (node (lf 13745439023113) (lf 1564859) (lf 136904835916005) (lf 125354526933016)) (node (lf 53330676293657) (lf 8560226109437932765320) (lf 13577312604388730732592) (lf 1925288))) (node (node (node (lf 40133852209157) (lf 138553498501216) (lf 40133852209157) (lf 40133852209157)) (lf 16040452239) (lf 1761367) (lf 3162383)) (node (lf 46730922074131) (lf 1531963) (lf 1843297) (lf 3457381)) (node (lf 102815008792731) (lf 581699) (lf 136905372803241) (lf 123155772080156)) (node (lf 1351717) (lf 1712333) (lf 991335) (lf 136351522422836))) (node (node (node (lf 6198790635083801870468) (lf 16912449643) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 106114751766673) (lf 119311441666201) (lf 3227941)) (node (lf 117108525703317) (lf 68723839311925) (lf 1603340847951945796) (lf 3219847)) (node (lf 6936696433977169445004) (lf 125907571875973) (lf 68727060930605) (lf 125354929586206)) (node (lf 11745435815) (lf 13893165199) (lf 25502392380) (lf 14227767363)))) (node (node (node (node (lf 2483134469) (lf 13422649416) (lf 2483134469) (lf 2483134469)) (lf 1532079) (lf 123709085556937) (lf 17249018097)) (node (lf 927837191354310790) (lf 1387141674136010772) (lf 16846119067) (lf 3547567)) (node (lf 118208171548823) (lf 1564735) (lf 1908841) (lf 85772107743256)) (node (lf 53328528793625) (lf 8486430125394151096454) (lf 16175194319) (lf 16912449571))) (node (node (node (lf 9597689991) (lf 126458199326806) (lf 9597689991) (lf 9597689991)) (lf 15906349229) (lf 14430134419) (lf 3227907)) (node (lf 1812127763) (lf 1581225) (lf 16980222109) (lf 3539285)) (node (lf 1261025489527685128) (lf 1564831) (lf 132506789404873) (lf 131951596797976)) (node (lf 123705863954577) (lf 12175328519692063703106) (lf 9445818464107210014896) (lf 105565196386356))) (node (node (node (lf 92918464454791) (lf 131956697071716) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446959) (lf 118761685926038) (lf 3375385)) (node (lf 29138736029701) (lf 16845873339) (lf 1585320401457250336) (lf 3408241)) (node (lf 981886983952629915) (lf 1859779) (lf 8855486620552901755048) (lf 15771861020)) (node (lf 10773132750418740527108) (lf 13758931085) (lf 25233924200) (lf 109964048269376))) (node (node (node (lf 42333143965709) (lf 138555109113976) (lf 42333143965709) (lf 42333143965709)) (lf 132504104607913) (lf 136903762026697) (lf 3260715)) (node (lf 99516339626117) (lf 68723570810909) (lf 1062977070778040516) (lf 3473789)) (node (lf 34636696838159) (lf 7822338331541218279556) (lf 132507057823949) (lf 131951999451166)) (node (lf 127004935774343) (lf 53331750412361) (lf 16980599021) (lf 15033983072))))) (node (node (node (node (node (lf 1106053) (lf 16107044931) (lf 1106053) (lf 1106053)) (lf 11879653543) (lf 62128917192777) (lf 17248936127)) (node (lf 918820095555379332) (lf 8855301943827363070096) (lf 136903761928345) (lf 3391797)) (node (lf 1237015) (lf 139100906021045) (lf 1892455) (lf 85771570872336)) (node (lf 720663361889681550) (lf 98531217821735768159698950) (lf 139104127590605) (lf 12885426211))) (node (node (node (lf 13221568645) (lf 117661971955796) (lf 13221568645) (lf 13221568645)) (lf 7315267629) (lf 132505178579089) (lf 17248821441)) (node (lf 82209907429036952849055752) (lf 1564851) (lf 14698586269) (lf 3457353)) (node (lf 118208171532435) (lf 12953575611) (lf 62129454243913) (lf 105563317338136)) (node (lf 35736342732825) (lf 12101532526851584983048) (lf 16040714415) (lf 13423149128))) (node (node (node (lf 11208417415) (lf 138552827412566) (lf 11208417415) (lf 11208417415)) (lf 7449600047) (lf 22817710100) (lf 3350935)) (node (lf 12013723795) (lf 2039961) (lf 1135026967093543068) (lf 3440993)) (node (lf 14563942553) (lf 1441187619047604256) (lf 136905372803301) (lf 11275567132)) (node (lf 123705863938193) (lf 1794255) (lf 2056419) (lf 117659824472116))) (node (node (node (lf 92918464454789) (lf 131956831289446) (lf 92918464454789) (lf 92918464454789)) (lf 132503030849705) (lf 119311441764553) (lf 3522841)) (node (lf 86321931657363) (lf 1548349) (lf 17248821409) (lf 3408249)) (node (lf 88521223397525) (lf 97926090784102505085681668) (lf 1958123) (lf 98966650126366)) (node (lf 125905424130181) (lf 5436465223) (lf 16980598971) (lf 126456722931776)))) (node (node (node (node (lf 1597575) (lf 16912449603) (lf 1597575) (lf 1597575)) (lf 15637815465) (lf 101553901283135817486237712) (lf 17181917374)) (node (lf 113809185431687) (lf 1466515) (lf 9150562459341049888920) (lf 3522869)) (node (lf 47830836387863) (lf 103915996946589) (lf 131407143526599) (lf 13087408144)) (node (lf 855771350710796430) (lf 127008023060679) (lf 9298240007368015970476) (lf 14362001443))) (node (node (node (lf 11074183301) (lf 14227955796) (lf 11074183301) (lf 11074183301)) (lf 11879686309) (lf 8855446076609906966728) (lf 141304224686273)) (node (lf 7674638247921714299016) (lf 12013854871) (lf 15101239453) (lf 3293515)) (node (lf 14429708439) (lf 12953575599) (lf 66527500738633) (lf 116558433779736)) (node (lf 53330676293661) (lf 128107668906121) (lf 13577312605488510992464) (lf 15302197348))) (node (node (node (lf 1122313) (lf 15772418144) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 117112149942421) (lf 3178761)) (node (lf 1220629) (lf 16711688361) (lf 53332690001999) (lf 3539297)) (node (lf 32437673631771) (lf 9445602264933595480224) (lf 136904835899561) (lf 109961632350236)) (node (lf 7084274890716363292816) (lf 7315529805) (lf 1859763) (lf 12080472116))) (node (node (node (lf 110511187435657) (lf 16108052592) (lf 110511187435657) (lf 110511187435657)) (lf 106114751766697) (lf 136904298930391) (lf 3522847)) (node (lf 117108525670547) (lf 68723570860085) (lf 15504023779) (lf 3506553)) (node (lf 10537361549) (lf 112713432342661) (lf 68727060930661) (lf 116558836432926)) (node (lf 810742502202318980) (lf 16040730831) (lf 2072701) (lf 136352327729216)))) (node (node (node (node (lf 872488965) (lf 123158724870216) (lf 872488965) (lf 872488965)) (lf 1433773) (lf 132506252353743) (lf 17249050865)) (node (lf 96217938911367) (lf 169328817643556) (lf 2056411) (lf 3440961)) (node (lf 118207768879251) (lf 9298023808194401697948) (lf 1044962122311188646) (lf 125353990062096)) (node (lf 35736342749213) (lf 118211393151111) (lf 16175194343) (lf 1925155))) (node (node (node (lf 1105927) (lf 138552693194836) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 14698586323) (lf 3162371)) (node (lf 1204243) (lf 1482921) (lf 16980287693) (lf 3424597)) (node (lf 10330320810210796666888) (lf 12819325087) (lf 128108608659657) (lf 126454038577176)) (node (lf 53330676293649) (lf 8560262138234951729288) (lf 132507192107217) (lf 16107503728))) (node (node (node (lf 40133852274697) (lf 126459138850916) (lf 40133852274697) (lf 40133852274697)) (lf 8781505959783715618958) (lf 1540282755446259734) (lf 3522833)) (node (lf 15944596496389) (lf 4228358203) (lf 193520556818512) (lf 3178861)) (node (lf 120407194837147) (lf 1614019) (lf 132506789159081) (lf 125354795368476)) (node (lf 29140078338053) (lf 15906513101) (lf 991319) (lf 138550545711156))) (node (node (node (lf 7379454317793297612932) (lf 16913358972) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 132504104607917) (lf 136903762043033) (lf 3309861)) (node (lf 99516071190661) (lf 35738221912093) (lf 1603340847951945764) (lf 3391869)) (node (lf 1302559) (lf 125908377247941) (lf 68726792429645) (lf 126454441230366)) (node (lf 127005338443943) (lf 16040714383) (lf 208915598770236) (lf 14228676692)))) (node (node (node (node (lf 2483200005) (lf 15772221512) (lf 2483200005) (lf 2483200005)) (lf 128655344124076) (lf 132505178579145) (lf 17249018081)) (node (lf 1187857) (lf 1387141674136010772) (lf 15101288661) (lf 3178821)) (node (lf 10268893319) (lf 35738356244511) (lf 62129454243941) (lf 86871619387416)) (node (lf 35736342749201) (lf 8486466157489704943750) (lf 16175194287) (lf 12080971828))) (node (node (node (lf 10134560903) (lf 14362173526) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 14698569875) (lf 3252619)) (node (lf 10134659219) (lf 1581209) (lf 1135030266031145164) (lf 3359063)) (node (lf 1261025489527668744) (lf 12819226783) (lf 132506789404841) (lf 136349643374616)) (node (lf 123708011454623) (lf 1695949) (lf 8892402629997261095088) (lf 12080144436))) (node (node (node (lf 110510650499207) (lf 136354743648356) (lf 110510650499207) (lf 110510650499207)) (lf 62126769446957) (lf 972895731106496662) (lf 3408153)) (node (lf 46730922074117) (lf 16845889723) (lf 193520556703776) (lf 3441009)) (node (lf 981886983818403986) (lf 1613893) (lf 9150666052579047833768) (lf 131951865233436)) (node (lf 10773348923200854310916) (lf 1941709) (lf 17249018073) (lf 116561118134336))) (node (node (lf 86321394720901) (lf 132503030800529) (lf 119311307448473) (lf 3309867)) (node (lf 117108525670533) (lf 95509714816837451367415836) (lf 1062977070778040484) (lf 3506557)) (node (lf 52231030431767) (lf 8412634141899923931268) (lf 132507057823917) (lf 136350046027806)) (node (lf 15503581351) (lf 62127843434569) (lf 139105067180221) (lf 15302418532))))) (node (node (node (node (node (lf 1204357) (lf 16107724912) (lf 1204357) (lf 1204357)) (lf 97318121808009) (lf 53331750363153) (lf 16846282943)) (node (lf 918828892453707908) (lf 1482931) (lf 9150593986187843240136) (lf 3424565)) (node (lf 17044108140563) (lf 139100906021021) (lf 131407277777095) (lf 86871082516496)) (node (lf 855771900802187414) (lf 118211393167559) (lf 139104127590573) (lf 1597475))) (node (node (node (lf 10000375941) (lf 123159530176596) (lf 10000375941) (lf 10000375941)) (lf 4094009381) (lf 132506252353737) (lf 141304224751857)) (node (lf 97316510998665) (lf 1564839) (lf 16980336797) (lf 3490121)) (node (lf 14429642899) (lf 12953575583) (lf 66527500755017) (lf 10201096216)) (node (lf 53328528777241) (lf 12101532530700077023240) (lf 8855513644349823500462) (lf 14228455508))) (node (node (node (lf 13355901063) (lf 125359358771296) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 186922681532436) (lf 3416479)) (node (lf 14161207443) (lf 12148088985) (lf 1135030265628426396) (lf 3473761)) (node (lf 14563877001) (lf 1441187618913386528) (lf 132506789388489) (lf 98966515908636)) (node (lf 123708011454621) (lf 1925327) (lf 2056403) (lf 123157382692916))) (node (node (node (lf 110510650499205) (lf 136354877866086) (lf 110510650499205) (lf 110510650499205)) (lf 106114751783057) (lf 136903762043093) (lf 3440925)) (node (lf 99516071190675) (lf 35738222026805) (lf 141302345441489) (lf 3424633)) (node (lf 88521223397517) (lf 97926681079912863791333380) (lf 1925347) (lf 105563719991326)) (node (lf 99517413499013) (lf 6376005711) (lf 2056411) (lf 12885778496)))) (node (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (lf 15637749897) (lf 123709085573321) (lf 17181819070)) (node (lf 96217938927759) (lf 12550824083) (lf 9150593986187843141784) (lf 3277117)) (node (lf 47830433718279) (lf 139100905971885) (lf 131407143297191) (lf 116557896908816)) (node (lf 1318945) (lf 118210990497927) (lf 9298226494919463764140) (lf 15033172003))) (node (node (node (lf 13221666949) (lf 15772319828) (lf 13221666949) (lf 13221666949)) (lf 12685025453) (lf 8265082710607389065360) (lf 141303956250849)) (node (lf 7674638256168252850316) (lf 12819161239) (lf 16980385997) (lf 3342667)) (node (lf 14429642887) (lf 12953575583) (lf 66528037642313) (lf 117657945423896)) (node (lf 35736342700049) (lf 8560262142083443769540) (lf 13577312605488510992432) (lf 15436415078))) (node (node (node (lf 13745036271623) (lf 131956428636256) (lf 13745036271623) (lf 13745036271623)) (lf 16040452263) (lf 14564368533) (lf 3211529)) (node (lf 15944596496403) (lf 16711491737) (lf 53332690001951) (lf 3391845)) (node (lf 50029859676187) (lf 1597507) (lf 128108474212521) (lf 116558702215196)) (node (lf 8265006124671624773784) (lf 5436448781) (lf 1728691) (lf 15772057652))) (node (node (node (lf 110512261177481) (lf 16643981419) (lf 110512261177481) (lf 110512261177481)) (lf 97318390276241) (lf 123709622509721) (lf 3178789)) (node (lf 117110136283283) (lf 35738221977645) (lf 1053968771944571074) (lf 3539321)) (node (lf 10805813397) (lf 125908377215173) (lf 62129722662957) (lf 117658348077086)) (node (lf 1026915284316102788) (lf 14027448463) (lf 25502392428) (lf 138551351017536)))) (node (node (node (node (lf 2483101701) (lf 125357748158536) (lf 2483101701) (lf 2483101701)) (lf 1532077) (lf 123709085573265) (lf 17249050849)) (node (lf 927837190414786694) (lf 169328817643540) (lf 1794203) (lf 3506497)) (node (lf 87421443301511) (lf 9298023808194401632412) (lf 1071984270166769830) (lf 126453501706256)) (node (lf 53328528793629) (lf 127008023044231) (lf 132507192058063) (lf 16107044899))) (node (node (node (lf 1543577607) (lf 123159664394326) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 14295916691) (lf 3187075)) (node (lf 1543675923) (lf 1482905) (lf 14295867549) (lf 3473749)) (node (lf 1261025489527685140) (lf 12819226783) (lf 128108608659625) (lf 10201423896)) (node (lf 88521357631633) (lf 8560262142083443769480) (lf 141303419347153) (lf 16644374648))) (node (node (node (lf 9740205138888510980100) (lf 15301697636) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1450033) (lf 118211661586583) (lf 3211543)) (node (lf 29139004497941) (lf 4228341787) (lf 193520556818464) (lf 3244399)) (node (lf 102814874558611) (lf 1630403) (lf 136904835670185) (lf 126454307012636)) (node (lf 55528894341157) (lf 1679557) (lf 843863) (lf 12885450816))) (node (node (node (lf 15944059559941) (lf 136355548954736) (lf 15944059559941) (lf 15944059559941)) (lf 132503030833297) (lf 123709622493385) (lf 3162411)) (node (lf 117108257235077) (lf 68723839311917) (lf 1603338648727093284) (lf 3416479)) (node (lf 34636696870935) (lf 125907840311429) (lf 110016824881924623630434348) (lf 10604077086)) (node (lf 11342766215) (lf 1071971074416623758) (lf 208915598770236) (lf 14362001475)))) (node (node (node (node (lf 9463472261) (lf 131954818023496) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 114912724066449) (lf 17249018049)) (node (lf 44532435656713) (lf 12685058213) (lf 16980386011) (lf 3227973)) (node (lf 118207768879239) (lf 35738356146207) (lf 66527500755045) (lf 10200834072)) (node (lf 53328528793617) (lf 1646665) (lf 16040911055) (lf 12886278208))) (node (node (node (lf 11208302727) (lf 15772336214) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488437388) (lf 8043744303020015894674) (lf 3260675)) (node (lf 10403094675) (lf 2040001) (lf 1008926177527169180) (lf 3318163)) (node (lf 10268893333) (lf 1581121) (lf 136904835915977) (lf 138548666662936)) (node (lf 88521223381137) (lf 1679555) (lf 9445818464107209818288) (lf 13087703092))) (node (node (node (lf 110511187370119) (lf 138553766936676) (lf 110511187370119) (lf 110511187370119)) (lf 62126769446929) (lf 118761685827734) (lf 3424537)) (node (lf 46732801155093) (lf 12550824091) (lf 15101272273) (lf 3457393)) (node (lf 1286173) (lf 55530505183301) (lf 893035) (lf 136349911810076)) (node (lf 95119098552453) (lf 1679501) (lf 140754200363224) (lf 117660629778496))) (node (node (lf 95117487743109) (lf 132504104607889) (lf 136903762026649) (lf 3326251)) (node (lf 117110136348821) (lf 106115557187741) (lf 1044961022799544484) (lf 3539325)) (node (lf 86440483642843358226989070) (lf 8412670172895966150788) (lf 139104396091597) (lf 138549069316126)) (node (lf 15503515783) (lf 62128917192783) (lf 16980484285) (lf 15435874371))))) (node (node (node (node (node (lf 1597573) (lf 16643981379) (lf 1597573) (lf 1597573)) (lf 11342749833) (lf 62127843385361) (lf 17181917422)) (node (lf 9961593105863934074886) (lf 12148170899) (lf 8265118743802991411352) (lf 3473717)) (node (lf 47830433718291) (lf 106115557073053) (lf 131407277777063) (lf 11275468816)) (node (lf 855771900802187406) (lf 127007486189767) (lf 130307497500845) (lf 13422362659))) (node (node (node (lf 11074117765) (lf 125358553464916) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 123709085524113) (lf 141304224751841)) (node (lf 6493974569610265067656) (lf 1564823) (lf 15101239501) (lf 3162443)) (node (lf 10671546503) (lf 1581247) (lf 66528037642341) (lf 13087473688)) (node (lf 35736342732817) (lf 12101532530700077006856) (lf 1974385) (lf 14362673238))) (node (node (node (lf 13356032135) (lf 126458870415456) (lf 13356032135) (lf 13356032135)) (lf 12819243183) (lf 186922681532436) (lf 3514795)) (node (lf 14161240211) (lf 16711590041) (lf 53332690034775) (lf 3490145)) (node (lf 7969714099905612644488) (lf 17248559295) (lf 132506789388457) (lf 105563585773596)) (node (lf 123708011454617) (lf 1794243) (lf 2056371) (lf 125356405981236))) (node (node (node (lf 110511187370117) (lf 138553901154406) (lf 110511187370117) (lf 110511187370117)) (lf 132504104607919) (lf 119311441764505) (lf 3490077)) (node (lf 117108257235091) (lf 35738222026781) (lf 141302345441441) (lf 3449251)) (node (lf 10805813403) (lf 117111747322053) (lf 2056427) (lf 13087522846)) (node (lf 125906229502117) (lf 6375989319) (lf 2056379) (lf 15772155968)))) (node (node (node (node (lf 106662426886276) (lf 116561655005256) (lf 106662426886276) (lf 106662426886276)) (lf 8560081976655523119240) (lf 132505178595529) (lf 16779165886)) (node (lf 113810124972175) (lf 1482805) (lf 9150593986187708924056) (lf 3277119)) (node (lf 10256777031044682629126) (lf 139100905971869) (lf 1071984270166999238) (lf 117657408552976)) (node (lf 18144022470681) (lf 127007083520135) (lf 1957999) (lf 15301640227))) (node (node (node (lf 13221798021) (lf 131955623329876) (lf 13221798021) (lf 13221798021)) (lf 11879686285) (lf 8855446076609906966672) (lf 141303419248833)) (node (lf 7674638256168252850312) (lf 104465551376534) (lf 15101173917) (lf 3178833)) (node (lf 1253401) (lf 12819325087) (lf 132506789404901) (lf 123155503644696)) (node (lf 53328528744465) (lf 7969930299079227113608) (lf 13577312605488242360368) (lf 1376363))) (node (node (node (lf 40133852209159) (lf 136354475212896) (lf 40133852209159) (lf 40133852209159)) (lf 16040583343) (lf 972894631594852500) (lf 3293449)) (node (lf 29138736029715) (lf 1116998272785121432) (lf 53332689936415) (lf 3424613)) (node (lf 87421711769747) (lf 565315) (lf 136905372803273) (lf 117658213859356)) (node (lf 303139) (lf 14027432133) (lf 137454121795762) (lf 131953475846196))) (node (node (node (lf 110512261243017) (lf 16644923512) (lf 110512261243017) (lf 110512261243017)) (lf 132503030833321) (lf 136903762043081) (lf 3195173)) (node (lf 86321931657349) (lf 35738221977629) (lf 1876069) (lf 3187075)) (node (lf 10537312397) (lf 117111478853765) (lf 68727060930637) (lf 123155906297886)) (node (lf 1026919682362613892) (lf 16040714439) (lf 208915598770236) (lf 13423370312)))) (node (node (node (node (lf 4630585349) (lf 126457259802696) (lf 4630585349) (lf 4630585349)) (lf 1925293) (lf 132505178595473) (lf 17249050817)) (node (lf 927837191354318991) (lf 169328347742228) (lf 14698569883) (lf 3522881)) (node (lf 10671562903) (lf 9298023808193998979228) (lf 1071983720075411622) (lf 136349106503696)) (node (lf 35736342749209) (lf 7896134315035445444742) (lf 132507192058031) (lf 16643981347))) (node (node (node (lf 4764917767) (lf 125358687682646) (lf 4764917767) (lf 4764917767)) (lf 15906218149) (lf 14698602707) (lf 3195139)) (node (lf 1812111379) (lf 2039989) (lf 16980287645) (lf 3490133)) (node (lf 1261021641035644936) (lf 1564847) (lf 136905372803303) (lf 15771828248)) (node (lf 106113677910173) (lf 8560262142083443753096) (lf 9445818464107210014928) (lf 16912810108))) (node (node (node (lf 84122371432583) (lf 15772450916) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622097) (lf 118761685926086) (lf 3277079)) (node (lf 46731190542357) (lf 12819341499) (lf 1585320401457250336) (lf 3285391)) (node (lf 102815008776339) (lf 1728707) (lf 9150666052579048063144) (lf 10469859356)) (node (lf 55528894275589) (lf 15906480325) (lf 2039929) (lf 13087801408))) (node (node (node (lf 24740957921293) (lf 138554572243056) (lf 24740957921293) (lf 24740957921293)) (lf 106114751733905) (lf 136904298930389) (lf 3244331)) (node (lf 117110136316053) (lf 68723839311901) (lf 13134568226422339960868) (lf 3441021)) (node (lf 52231030431771) (lf 125908377182341) (lf 139104396091621) (lf 15771877406)) (node (lf 15503532199) (lf 1712209) (lf 17249050875) (lf 14362894422)))) (node (node (node (node (lf 10000343173) (lf 136352864600136) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 132506252353741) (lf 17248952545)) (node (lf 44533509398537) (lf 12148056213) (lf 15101288605) (lf 3342663)) (node (lf 14429659287) (lf 1432179320012783646) (lf 57731273498697) (lf 11275534360)) (node (lf 53330676293663) (lf 44535120437257) (lf 16040911023) (lf 1376323))) (node (node (node (lf 13355786375) (lf 131955757547606) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 1744981) (lf 3293443)) (node (lf 12013707411) (lf 1384601) (lf 1135030266031145116) (lf 3375457)) (node (lf 10805780631) (lf 1441187619047702576) (lf 136904835915945) (lf 86871887822876)) (node (lf 123705863938201) (lf 1794253) (lf 9445818464106941382832) (lf 109963242962996))) (node (node (node (lf 110512261111943) (lf 15435915366) (lf 110512261111943) (lf 110512261111943)) (lf 11216124826914795126800) (lf 118211594469526) (lf 3473689)) (node (lf 46732801187861) (lf 16845856923) (lf 17248821465) (lf 3482023)) (node (lf 10478020867438799962132) (lf 55531042054213) (lf 909419) (lf 138548935098396)) (node (lf 125905692598437) (lf 15906480269) (lf 2072827) (lf 123158187999296))) (node (node (lf 95118293082253) (lf 8855301943827497320616) (lf 136904298930377) (lf 3178801)) (node (lf 117110136283269) (lf 139101174472891) (lf 1062975421309026468) (lf 3383707)) (node (lf 86441664369572614550798358) (lf 1630279) (lf 139104396091565) (lf 1376291)) (node (lf 1035923583082487942) (lf 53331750395977) (lf 1153060609606910140) (lf 15436636262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ee32e86e70d85 0xc8e191832b0435 0x1b3243ec5410761 0x37414a487f8dea) (w 0x220e37f86ba9103 0x1b04442c6f50de5 0x76a444c5ed110f 0x431986350cda)) (q (w 0x22362e585109117 0x1162447c5c50c0d 0x45400748918232 0xe1422e41118222) (w 0x3fc1b7844e822b 0x225606a82949127 0xca410d489785de 0x11e43ed43218642))) (q (q (w 0x203a194c7eb0fb2 0x20c244cc47d0906 0x226644c881f08f6 0x1cec39484790e55) (w 0x1b9c33248999132 0x1bd434846658d0a 0x187430887ec9137 0x1afe37f86be913b)) (q (w 0xb1616282c70f69 0x1a1237fc6110bb9 0x1b0426b46858dce 0x22862188458913f) (w 0x1faa451c38d0091 0x227644e88790c2e 0x1b04452c6f50d61 0x22a62bb84f8914f)))) (q (q (q (w 0x1e72455c54d09f1 0x1c8a456c2bb057e 0x22be456871f0572 0x136a35dc6bf0d75) (w 0x1ac432286bf8d82 0x22ce0fb85129163 0xe2c28948b58716 0x1ca445a871e916f)) (q (w 0x1b1a45cc7330e5a 0x226c34148bb8d92 0x1c7c2a088b8917b 0x116a45cc7330e52) (w 0x1b9c35948bf8716 0x230637a86c08d67 0xb143cd82cd0fa1 0x230e2ef85fe858b))) (q (q (w 0x122462c38d08b9 0x147442248c783f2 0x232e18c83429193 0x1aaa323c6470ccd) (w 0x8441dc867b0d7a 0x23362cd821a8ccf 0xe3400748cf8ac6 0x844321867c91a3)) (q (w 0x128c25a83c88cfb 0xad415f879a91a7 0xecc1e783b491ab 0x236637a868291af) (w 0x1eba404c809001d 0x1b2434448db857e 0xa5c46fc6b711bb 0x149c39848e1888a))))) (q (q (q (q (w 0x7dc28a48e38e72 0x239e198821a91cb 0x23a632286b10889 0x1ada458c8b10891) (w 0x237c22248eb8d92 0x23461aa88d091db 0x1a4c477c6e70dc9 0x19ee33d821091e3)) (q (w 0x44c3b3c767001d 0x1db2479c119023a 0x44647987f70222 0xaa621882a908b1) (w 0xa54342c6850ded 0xbe447ac5f111e7 0x1b9c37b48f781aa 0x23ee34285f091f3))) (q (q (w 0x15ac2fa48fd8536 0x240616687a691ff 0x1c7a481c377089d 0x226c379490583ee) (w 0xa4a483c3411137 0x7dc3d246858d0a 0x242e1b684fc9213 0x1c7a2f4c5e90b9d)) (q (w 0x62c38d490d8582 0x24460cf871a921f 0x1a82469c35511a5 0xe94350c6c30dce) (w 0x24562ef86069227 0x13e427e82370b15 0xc0c186821a922f 0x191437985f09233)))) (q (q (q (w 0x247644385f09237 0xddc48b491f89b6 0x191437985ee9243 0x191436684f08de7) (w 0x229e45384408d9b 0x173a491c58309f1 0x86a2f1c28d0bc6 0x1902182c3050622)) (q (w 0xa1c06446418c86 0x24962f285ce8c87 0x249e32286b10881 0x173a494c2890b9d) (w 0x37c22145e18bc2 0x230646086829257 0x1f62443c88709b5 0xa52496c7e106be))) (q (q (w 0x241c2f848c19182 0x22f645e8340920f 0x374221492f852a 0x24ce20184da9263) (w 0x16e41f485810791 0x135249ac3550b7e 0xa94306491d923a 0x16fc11885b6926f)) (q (w 0x24de28689369273 0x163249dc4650bb9 0x86a49ec5b71272 0x226c2f7493f8bce) (w 0xbc44a0c3451137 0x1a9636486a49287 0x1102331c6490cc5 0x35c3a2494586be)))))) (q (q (q (q (q (w 0x112435986f6928f 0x23ec44049498bda 0x23ac22148fb85e2 0x17c44a6c6fb1297) (w 0x18ec31c8000929f 0x18ee0a881848c73 0x254640a856b1039 0x1f1a2f4c4370bd1)) (q (w 0x23d24a9c7bf06be 0x23ec3cd495585e2 0xfdc2b485ba92af 0x7ce0f9821a92b3) (w 0x1a2a4adc0dd052d 0xaf43ce46498c92 0x1e8c20187b292bb 0x25861ad84fc92bf))) (q (q (w 0x18744abc9570f39 0x179c14685ce8c3b 0x1914358844292c7 0x18724b2c6c10d63) (w 0x24dc48282b703ee 0x19de33b82108c3b 0x17b24b3c3190c1d 0x1aa41dc494d929a)) (q (w 0xc2c180821a8d53 0x1b7636f86dc92d3 0x1a841d0496b8d8a 0xe824b6c4db0d43) (w 0x11124b7c35f0a52 0x7dc3db497186be 0x178e21c85e292e7 0x22c24bac61112e5)))) (q (q (q (w 0x1bd432d49778806 0x25d448a46f58d06 0x1ca4b9c50d12e6 0x1b7c35149758042) (w 0x251e06e89468d47 0x1c1a4bcc07f0479 0x21ec26d497b80a6 0x161427d497d8276)) (q (w 0x6c40d2874692ff 0x187630e89729303 0x24c1c8a50cb5 0x612319c6350c66) (w 0x1a441a24635829e 0x261e0d284d4930b 0x256a4c4c3270c11 0x159c49f498b8c92))) (q (q (w 0x263615b879a927f 0x263e22189830269 0x256a4c1c9830885 0x7dc3ce4991839e) (w 0x1976373865c9327 0x265e09a89958d26 0x4d24ccc28905c1 0x177c304499b8196)) (q (w 0x220418c88bc933b 0x19143418294917b 0x1a0e1bb84fc8c8b 0xc5611c82d90629) (w 0x183a48fc403123d 0x36409d499f8672 0x187630e89089343 0x2b2484c2f10bdd))))) (q (q (q (q (w 0xc6449749a380fe 0xa524d2c5e50c1e 0x269e33088dd91ba 0x23dc3a149a9826a) (w 0x26b60fb895c9357 0xaa630e84650551 0x136c1c3861912bd 0x246c48281b10d82)) (q (w 0x173a4afc97305e2 0x3224d7c4350516 0x1e6a4d8c0eb029e 0x7dc4d682b712be) (w 0x26ce16087b692bf 0x1e6a4afc95f126d 0xaa41cb49b58582 0xaa6023895f06aa))) (q (q (w 0xa524c6c2c11319 0x26941e449b78d12 0x12c1fb83b706ce 0x1984363813b09b6) (w 0xd5406a89b70d92 0xbc448281b10a1a 0xaa423c895f135a 0x1d0c4c6861d0a12)) (q (w 0x18744af82c111a6 0xaa64b982c10f62 0xaa2162c5d70589 0x184448a42a98586) (w 0xbe406f88f48c3b 0x234e05e81828d8f 0x17b247ac04b0749 0xb742e749058ad6)))) (q (q (q (w 0xcc430742dd85be 0x237435b42df8bce 0x1d1a46ec4430d6f 0x85418b495f85f2) (w 0x11f42ee43138626 0x25ce47985ee862f 0x26962b580dd05e2 0x22024d6c1f70f51)) (q (w 0xbc41a248ed91da 0x26ee4cb83449373 0xd124dec431089d 0x26b24dfc2f70346) (w 0x24de15489370c36 0x35c2b5835f1291 0x1b9c36784f09293 0xa5a4d6c5ef0dee))) (q (q (w 0x16e2345c6990d16 0x110a4e0c5bf07a6 0x23405749c381ae 0x52c0a68666938b) (w 0x53627585128297 0x167c10d49c78a62 0x17bc47c86ce9393 0x273621b84569397)) (q (w 0x4944e7c43908b5 0x274e193860a93a3 0xbf617e83070435 0x14424eac0d7129d) (w 0x1b9c36d49d789d6 0x1b3e37386ce8db7 0x13da373c41309d1 0x1b7c368439f873e))))))) (q (q (q (q (q (q (w 0x17c447c86e48da3 0x23e623088a08dbf 0x17fa4ecc62313a5 0xfc28949db8aee) (w 0x277e07b844e93bb 0x190400049e18862 0x58403b814a8c83 0x20f20a5c19102be)) (q (w 0x2340c449e38ba6 0x279e04480ae93cb 0xed219bc33711cd 0x1b6c37248e7871e) (w 0xb6616c85ce8db7 0x16c234bc6990d2d 0x24fc30446e5880e 0x27ae125893e93d3))) (q (q (w 0xbfe18482ff0435 0x13ea4f6c4eb0a1d 0x1a6433549ef8462 0x182c2cd893e8cd7) (w 0xccc30549f18c1a 0x7b2199c93f0436 0xe6a0f6c027046a 0x158c2d2439b86aa)) (q (w 0xe661aa83988b4b 0xe5a276c35909d9 0xd5c21e439786aa 0xdf61a9837c887b) (w 0xdea1bcc35306f1 0x11a408a437b86a6 0x16262b08588822b 0x16322c5c5610b15)))) (q (q (q (w 0x17ec18a45618ac2 0x163623389e0862b 0xd922bac55d0ae9 0xd441c14365869e) (w 0x7660e781d886a3 0x16421b1c34f06c5 0x73c0ed43838abe 0x164623488c483b7)) (q (w 0x24d24f0c1291189 0x73c4454217842e 0x18fe31f80009117 0x231bc6370001) (w 0x19d410840018c7a 0x84633c82108c7b 0xee233ac6a70771 0x1ab41dc46798d56))) (q (q (w 0x198636486608773 0x194a334c6990cd1 0x1bbc32846538d32 0x18f6377863c8ca3) (w 0x19ba33ac6ef0ce9 0x1bc431b466f8de2 0x19c637086708c6f 0x234cc6e10d39)) (q (w 0x1b5c10840018dae 0x193e35e864e8423 0x19e231fc6bd0c7d 0xf0400746798d7a) (w 0xd5e1ab800e8783 0x3a1a9c353001d 0x2004007469d8f0a 0xd361a6800e8d4f))))) (q (q (q (q (w 0x3a1aac355001d 0xef4007435986b2 0xf1e1e3800e877b 0x3a355c7a1001d) (w 0x1fbc00746ad8ff6 0x1b263f9800e8d7b 0x3a36bc7d7001d 0x201400746e1901a)) (q (w 0x1bc63fb800e8ddf 0x3a3c2c7ff001d 0x1fe400747278e4e 0x1ef63de800e8f43) (w 0x3a385c70b001d 0x341e4400f8e92 0x1e00383c8801b 0x1d7a005c00b0791))) (q (q (w 0xeda1e4c2ef05e2 0x1d26212854506da 0x1c005800d1011 0x23c41a047d790de) (w 0x39c07a86aa8fdf 0x9742b586e48fe7 0x14ec2c985b88dcb 0x1f3c29387c68fef)) (q (w 0x149c29688148ff3 0x209c295880e8ff7 0x217429388768fff 0x209c293882e9003) (w 0x14742938862900b 0xbc417b8744901b 0x1efc29587c6926b 0x2174295882093e7)))) (q (q (q (w 0x164c29d888c93eb 0x27e644288fe93ef 0x164c4fdc1f70a21 0x27fe2a384eb13fb) (w 0xd8a500c1b11265 0x21fc27943638d36 0x112606b84488d37 0x86a501c5df0c15)) (q (w 0xee2502c27104ca 0x1352503c3fd0802 0x48c0644a098992 0x53c1438a0b8872) (w 0x432b4a0d81d2 0x41409a4001821e 0x259426a465781a2 0x163c2b685ac92cb))) (q (q (w 0xbec108868c941f 0x1a361c483ae85f7 0x18fa508c38508ad 0x3436b4a13819a) (w 0x2c250ac0070016 0x280a50bc07b00ca 0x16c4f34a198c2e 0x286e20084da93cf)) (q (w 0x28760e784f30f1d 0x1d5250fc12b0ec9 0x13c2510c74b0716 0x279c4044a238ad6) (w 0x4a440449e7942e 0xa141504a178246 0x289e19c8a02944b 0x1b4c2ba4a298c26)))))) (q (q (q (q (q (w 0x1aba2bac55d0cea 0x115a205c40b0cea 0x118c22c46af8716 0x184c48a46d38862) (w 0x28b62c989149457 0x17b2517c6131405 0x8842fa4a318aba 0x28d617485f09467)) (q (w 0x182a51bc6630dd9 0x164c2df4a398672 0x28f651b85d89477 0x143a51fc5930c19) (w 0x164c29c8a418716 0x291617183409487 0xd02523c02f06a5 0x110a524c2e90636))) (q (q (w 0x2c3564a4b81a2 0x28ca526c007001a 0x164c3184a338446 0x22fa527c60b0c1e) (w 0x145245fc43108c6 0x23c42ec4a518b26 0x294e09582ae91e3 0x116250ac7e71429)) (q (w 0xc741a14a558b9a 0x29662cc891494af 0xc36186857f1185 0x296e04784170159) (w 0xd2a52ec00d06a9 0xcb40db89f104e6 0xab422f4a5f8c42 0x164c2884a618c1e)))) (q (q (q (w 0x165c0fd851094c7 0x1c00586f094cb 0x279a533c83d001a 0x1a3c18f49e7836a) (w 0x117c2e4850e863f 0x1a3e29c838b0b26 0xab4534c5c30c1d 0x164c528868f0a1e)) (q (w 0x4b422d468f8716 0x10c422b4a6b871a 0xc3419b860a94db 0x117a537c5df0c26) (w 0x244c26d4a718862 0x197434983409227 0x26564ca813a94e7 0x29d625c84a50fad))) (q (q (w 0x29de310832313e1 0x101432f86a3074d 0xc8c4f4465f8272 0x99e310827304ce) (w 0x115a139c5390d1d 0x10c4357468f911e 0x106c3eb46a388c6 0xf541bd46af881e)) (q (w 0x93c19949e9889e 0xc361868a03122a 0x164c30385c30a21 0x143a53cc5370c32) (w 0x164c15486070b86 0x29e630c853714f2 0xd02483c2f7120d 0x1844461489b9136))))) (q (q (q (q (w 0x29f63088a0294f7 0x144a53fc3ef0c1d 0x2972540c45f0b92 0x1bba52ec385071a) (w 0x2a0e435800d0016 0xd52542ca0709b5 0x10c44494a8781da 0xbd42b889409513)) (q (w 0x13b62b284ec9283 0x2a2e1da80230759 0x113a1bec37d0759 0x93c2d24a8d81da) (w 0x2a465018915151f 0xeba549c3db14f5 0x2a56032836b083a 0x2a5e1c6812d08b9))) (q (q (w 0x24f254cc43906ad 0x234056493d8b32 0xcec304408d84d2 0x18642ee4a9b8b36) (w 0x295e12b8a56953b 0xd761ae857309e1 0x76057801d0159 0x29422b9c4cf09b1)) (q (w 0x2a7e2a9838b03ee 0x27f2550c22703b1 0x24dc28849fd8a76 0xfbc1cc49378a1e) (w 0xefc25f4aa38a0a 0x22ec37544bf898a 0x2a9620684e8898b 0x941ee816f0109)))) (q (q (q (w 0x5be05480af045e 0x1ed2553c5d30f4d 0x17543d64aa98ba6 0x111e47584469557) (w 0x1e9a133c59304cd 0x2a9c3da4aad8baa 0x2ac62b48500955f 0x170201ec03d13b9)) (q (w 0xfac34749dd8af2 0x15ac4d64ab387d2 0x2ad608f8458935b 0x2ade3d585270f65) (w 0x11c126850d03fd 0x2ae630b899c83ff 0x116255dc05d06ad 0x17443d64abd8872))) (q (q (w 0x1eb2560c1fd157f 0x1ed2561c7a30a4a 0x221c2fa4ac5957e 0x1eb429087b2910f) (w 0x2b2603f80b0958f 0x2b2e2bd81e709f5 0x249a566c52d0f65 0xaa42884acf86be)) (q (w 0x133426c4ad18a1e 0x13ac27c4ad3833e 0x10c422d4ad58a62 0x2b6623787a295af) (w 0x2b6e07f80ed0d55 0x2222224c35f0891 0x119445048898ad6 0x2b7e21285c095bb)))))))) (q (q (q (q (q (q (q (w 0x28ce17a8a330689 0x136a570c4eb0b9d 0x35409a4ae3834a 0x111e22389b695cb) (w 0x1674573c3870a1d 0x2bae2c9860695d3 0x1b8a576c5990c19 0x37c14a4aef924e)) (q (w 0x2bce11b81ea95e3 0xdf257ac36d089d 0xc242ff437d9516 0x2be62c285df15ef) (w 0x13a2476c0dd11d9 0x153c54e4afb882a 0xa54332815e95fb 0x2bfe29e85dc8ccb))) (q (q (w 0x115a580c3d5089d 0x67c26a4b038722 0x2c1e29b85dc960b 0x1772584c5310bb9) (w 0x6e42744b0b8c36 0x115c0228458961b 0xe4e1c9845c961f 0x2c462188465161d)) (q (w 0x1772589c2f11101 0x7aa58ac46b0c5a 0x3742224b178b0e 0x14c09c4b19869e) (w 0x181c547860a9637 0x2c7e1778294963b 0x2c3a590c38f0765 0x68c1a04b238b8a)))) (q (q (q (w 0x2c9e12385bc964b 0x23121c9c11d0725 0x8ec2c548c5823a 0x2cae21a8af49653) (w 0x1452596c4eb09f9 0x101c2d74b2f8716 0x8e42c54b3184ba 0x2cd621b8b0e9667)) (q (w 0x177259bc2f10525 0x2c259cc6250a9e 0x276a211c4230102 0x16fa59dc5df061e) (w 0x184c1864b3d881e 0x15141b683ac861b 0x140259fc385081e 0xe1c1da4b4183a2))) (q (q (w 0x2d160d583409687 0x240a5a3c5990b7d 0x133426a490381ea 0x2d2e1cc84569693) (w 0x1e7a5a6c43708b1 0x172427c4b4f857e 0x2d4e2ef89d896a3 0x2d5627e8af309f1)) (q (w 0x39c5954b578b92 0x8d611a81ea81cf 0xd025acc339055d 0x1941d74b5b85e2) (w 0xeec209893c96bb 0x34364493d8c3e 0x2d7e416800b000e 0x117422c83951531))))) (q (q (q (q (w 0xe5404488c69533 0xfbc01f839a918f 0x17725b0c3ad076e 0xbc0f54b6388ee) (w 0x2d9627588b2805f 0x1762488c1b11221 0x343934b678a5a 0x2da639b80070016)) (q (w 0x190e21a80ed0c85 0x2a469c0bb11a5 0x218a5b5c40d0832 0x26725b6c5250a5a) (w 0x1c5414b6f866e 0x63c5724a8390d6 0x774136820e95cb 0x11b422e4b7180c6))) (q (q (w 0x161c27f4b73823e 0x2d9629a8b6496eb 0x2dde12883f30b49 0x114a59bc1cf166d) (w 0x29cc09a4b7986fe 0x244e201891294e7 0x2a225bdc11f08b5 0x17443c84a8988c6)) (q (w 0x2dfe1af84f496fb 0x17643cb4b81839e 0x2dbe2c78b6e9707 0x275a5c2c5d10f2d) (w 0xacc3bf49d783f6 0x2e262758a42970f 0x1c005800d0d39 0x2e2e0f3897e8d3b)))) (q (q (q (w 0x2e36218846315e9 0x136a5c7c5931339 0x231a5c8c4090366 0x142c22f48c780b2) (w 0x13ac520450b8b9e 0x2e561bf845c9727 0x117a5cbc3d706f1 0x136a5ccc60f0b8a)) (q (w 0x15ac50e4b9b880a 0x68409d4a1d8f1e 0x14441f78396973b 0x2e1c59b8780973f) (w 0x12d4251869c966f 0x149c50e469d8f26 0xd6c2274a1d8f1e 0x2e860e7878f09ea))) (q (q (w 0x2d225d1c2b90efd 0x166459e4b498332 0x7e41c78512967b 0x2e9e160877e974b) (w 0x17725d4c593126d 0x12c43a04bab88fe 0x1e040e7829701be 0x166c17f4bad970e)) (q (w 0x174c5d3879685ff 0x2ea629b8ba8975f 0x2e02536c46514d9 0x2e065d387970a56) (w 0x2e1245ac4eb1169 0x47c3c54b85974e 0xe2c22e8bb1975e 0x2e143c88baf0f16)))))) (q (q (q (q (q (w 0x2e9c5b38796970b 0x1bb45d38b829767 0x2e0e5d387970a5a 0x2eb62548bad0f11) (w 0x11740a3837f11e9 0x1a9445d84db031a 0x1e342018bb30dd6 0x2ec414b80cb175a)) (q (w 0x1e2c0e78b830c92 0x14b45c38781175e 0x2e143c38ba70f2e 0x28b43c848f58f2a) (w 0x2e0e5d387970ba2 0x1b8c5d948f591ea 0x2dbc2d54b8590fe 0xb8c46185690b0a))) (q (q (w 0x1ba432486dd0526 0x2e043c78bb30dda 0x1e542968403170a 0x1e5c0e787931706) (w 0x1e345c38781174e 0x1e1c233878908da 0x2ebc3c588f508e2 0x264425b87888f27)) (q (w 0x275a47acb870f02 0x24c43c04b6f8b3e 0x23ac25b8789170e 0x1e4c38e88f50d12) (w 0x1e1c54f877e91eb 0x1e2c293852b0f2a 0x2e065d38797175e 0x27643c182ef1649)))) (q (q (q (w 0x23643488a030632 0x23d43a080d5052e 0x2e1c3c087930e3a 0x1e3a5c2c5df039e) (w 0x2e0c3ca4bad93fe 0xa5c46c86e31766 0x23d43a080d5039e 0x1e4c38e8b870f02)) (q (w 0x1e4445f87889707 0x2e0c3c385d11256 0x1e340d281350206 0x1a2433088eb170a) (w 0x23d43a080d5052e 0x1e2c0e787930e3a 0x1e045d38797175e 0xafc3bf478d970e))) (q (q (w 0x1e363c687988f27 0x2e043c789ff0efd 0x1e5c2ec85d10f22 0x2cdc46c86e3174e) (w 0x164c5be48f58f1a 0x2e0e5d387970c12 0x17443c889fd0efd 0x2e0c2e18ba70f2e)) (q (w 0x23d647a8783064e 0x1e1c5c1c8b50efd 0x28742ec8bb30a32 0x1a1c46c86d10dc6) (w 0x23d43ca8baf0f16 0x1e5c2e887910f1a 0x2e8c3c14687974e 0x1a1e3c68687166e))))) (q (q (q (q (w 0x1a765b283910d39 0x1e523c6cbaf0f16 0x14b42958791175a 0x2e9c3cb85d90ba2) (w 0x1e0c59b879891eb 0x1bb432486210c26 0x1a1e343877f11ea 0x28742e8878d0f21)) (q (w 0x1e24371887f0f32 0xa5c06a87411322 0x1dfc47a86ed0c92 0x1e040e78ba70f2e) (w 0x1e2425b8795170e 0xa5c06a87411322 0x1dfc47a86ed0c92 0x1a1c5c38781039e))) (q (q (w 0x1a1c3c9871c8d0f 0x2e045c1878e8d0f 0x1b8c3c885d90a32 0x1e244c888d90ba2) (w 0x1e1c23884630e3a 0x1e5c5d7878b0d0e 0x1a1e5c38781174e 0x1e5c277852b1741)) (q (w 0x1e2c2188687174e 0x1a743c74687975e 0x1a1e5d7878b0d0e 0x2e043c388b50f1d) (w 0x1b8c2ec88f50a32 0x26442e888d90f22 0x2e9c3cb8baf0f16 0x1e1a34ecb870f02)))) (q (q (q (w 0x2ebc3c588f50d46 0x1a8c34387868f07 0xa5c06580d50e82 0x1bb4371864910fe) (w 0x2ebc3c581cf0f06 0x1a743c48b870f02 0x73e5d3879716fa 0x1dfc0e782bf0e39)) (q (w 0x1a1e5a78724839f 0x1a1a1efc3df1651 0x185c57c469d9632 0x1c963098b8e8e3b) (w 0x1d22073c47b01cd 0x184c59d474188ea 0x1dfe09488c68e93 0x22d23c0c463167d))) (q (q (w 0x14a437247838a6a 0x1e1e0cd8a568dcb 0x24f23c4c6270bb9 0x6ac48343c5878a) (w 0x1e3612d89408f17 0xa0614082130505 0x1c5a141c4770f11 0x20223c7c7b500da)) (q (w 0x273a3c8c7b500be 0x34c50947938176 0x75c14b40d3839e 0x1e5e30a89148f2b) (w 0x1e66201856b110d 0x174c45ac5d510c9 0x215e42b8a4c918f 0x2a1a47ac5df0b9d))))))) (q (q (q (q (q (q (w 0x10dc22f490781fe 0x2164295881c927b 0x167c30747fb8ff6 0x1aee35d84529283) (w 0x20d24c8c5d3109d 0x6a439f49cf8ba6 0x67438141a98e0a 0x27220d4c1a9032a)) (q (w 0x1172381c5170ac6 0x2732382c043008e 0xdbc5ae49c98716 0x287630a8a269427) (w 0x293608581970271 0x18ca0a5c1cf0295 0x73c31b4633839e 0x19060e786408c6f))) (q (q (w 0x18fa31cc1cf0c71 0x73c33d463f839e 0x19f60e7867c8cf7 0x18f233bc1cf0ced) (w 0x73c108463d839e 0x60e780008423 0xbea333c1cf0ccd 0x3ac35541cf839e)) (q (w 0x295e2998b9285f7 0x2d605a80b702fd 0x24ba0bfc2c10f49 0xafc3da4a8781ba) (w 0x7dc29a851095f3 0x8ac2dd4b1989d6 0x18cc3254b29846e 0x100c2d7464b80aa)))) (q (q (q (w 0x1c00587a0966f 0x2da23d0c84b001a 0x135259dc4b9094a 0x7041a54b3f8356) (w 0x10e409284588383 0xbfe17f8ab8969f 0x7c55cc3d1075d 0x1d325aec3671602)) (q (w 0x22825bec0dd01aa 0xe6422e48a1823e 0x6c4454b819532 0x144a445c293052a) (w 0x1aa25c1c1f9072a 0x183a5c2c4cb098e 0xbbc5784b87866e 0x1a2e34586ec95e3))) (q (q (w 0x27ea5c7c03f072d 0x14424fdc5650ac6 0x10c45a54b938a5e 0x17444374ba19622) (w 0x159c21885ce9747 0x1d625d3c2850aca 0x2eb64398759896e 0xbe27d802f09f1)) (q (w 0x51c07780e306a9 0x11fc1cb40e3837a 0x174c4374baf88d6 0xbbc1788bac9763) (w 0x158c2b3860e975b 0x158c2b386069767 0xb94176867c976b 0x2d2e5878b4a976f))))) (q (q (q (q (w 0xd0a17ac2f50ccd 0x46422e4bb98362 0x2ef602383989777 0x19125dfc2c10f61) (w 0x26541a24bc181ba 0x2f0e0208398932b 0x26225e2c0dd12e1 0x13c24c4c5630ace)) (q (w 0x2e8a550c4f51542 0x14ec4fd4ba3977e 0x21ac5d188610f62 0xa2c09089b090d7) (w 0xffc26d49b1886a 0x13c31b86809747 0x231bc25f00a2 0x6943ac46819496))) (q (q (w 0x41c08686408eb3 0x2f1e17585ee9497 0x146429089fb10c1 0x2ec65df8bb093f7) (w 0x21cc42586151769 0x158c2b3899e9793 0x148452088609797 0x21bc2b285630a32)) (q (w 0x185c4c44565977e 0x21860d884d48c2f 0x278a4c4c1b116b5 0x1596296881b0aca) (w 0x1f3240dc2b30f61 0x1b8c452881b1262 0x2efc43787370bb2 0x185e30b87e693c7)))) (q (q (q (w 0x20b45d88ba71079 0x259c1a0483d93c6 0x185c2b18567175a 0x21bc2ec86ed0d2e) (w 0x1f3439b8759177e 0x2f244f1882d107a 0x2efc437856510e6 0xf9c1d0456590d6)) (q (w 0x23c443743e587ca 0x2f2c3bb43e7977e 0xbc41f38341032e 0x2ecc31183190fce) (w 0x212c40d87cd176a 0x18c21f3c5650e6e 0x159c303860f064e 0x13442f585a70ac6))) (q (q (w 0x2efc435856507ce 0x21bc43587b113f6 0xafc3d843e7977e 0x1fbc2ec43e787ce) (w 0x15963248af08ac7 0x21a22b3c6151405 0x7a435546178b56 0x1f4c50e87c48e6f)) (q (w 0xc1c4f847598ec6 0x75414d477794be 0x28743b441d585da 0x14e421283ac8f63) (w 0xba617485ee8f9b 0x1222f7c1fd0a25 0x164c4f647e78112 0xf9c19b47ef8a5e)))))) (q (q (q (q (q (w 0x15dc2a28500866f 0xc6c18e86769037 0x20f62fe84fe905b 0x212e42484b10ead) (w 0x27c448a82d71199 0x177c4ed881b0466 0x9c11a486b87ce 0x21be1938a18846b)) (q (w 0x21ce27585931725 0x1f3a466c52f09f1 0x259e3e387c910e6 0x23324f1c58503d5) (w 0xf9c19148cd89d6 0x86e1f3821a8647 0x2482190c3e70641 0xf9c182492187ce))) (q (q (w 0x25a61f38968860b 0xbf248bc3e7122d 0xf9c48c42fd87ce 0xcce1f383329233) (w 0x2812003c3e7000d 0xf9c00549fb87ce 0x361f3800c8017 0xc32502c3e714dd)) (q (w 0xf9c53b430d87ce 0x99e1f382669433 0x2daa52ec3e714b9 0xf9c5c34a5f87ce) (w 0x7ce1f381f294df 0x1ef217fc3e705fd 0x3437043e7800e 0x34005878494ef)))) (q (q (q (w 0x1b41d74b5b800e 0x2e1e2a083ac96d7 0xf9a5c9c53b14a1 0x14021f3c00d0016) (w 0x2e9e2a381df0af6 0x2eb6003800d0d55 0x2cb25d8c3370c15 0x2c53b4b2d8a6a)) (q (w 0xbb433d4a77800e 0xbdc3a14bb385ca 0x1cbc06e87c4976b 0x21ae309886a977f) (w 0x2f2639c80dd0f9d 0x251c38c80df0e41 0xcee19d8940928f 0x86a27bc56b09ed))) (q (q (w 0x83c4a0c26304de 0xcbc10d4bcb8aa6 0x2c007432f866a 0x1c9a19ac007001a) (w 0x2f3638c80e901f2 0x16fa5e7c28b0f79 0x16e25e8c4250aa6 0x2f4e29d859304de)) (q (w 0xe8a5d6c00b1759 0x1504459436186c2 0x2d845e84bd58f0a 0x86a5b0c2790aa6) (w 0x36c3204bd185c2 0x2f5435e4bd781a2 0x18ec10d4bd586b2 0x1744399463b865e))))) (q (q (q (q (w 0x2e7e5cf851297b3 0xc25edc5d50f09 0x2f7e2808bdd87be 0x1f425f0c1df12fd) (w 0x2f8e2e982c10566 0x1f5a2cbc5970a21 0x10843eb4be5893e 0x6cc5cd4be7882a)) (q (w 0x2fa630a899c9737 0x13f427d802d172d 0x127c257800c972f 0x2fb600b844497d7) (w 0x82e106820b015d 0x245a5f7c30b0541 0x16743cb4bf186f2 0x2f962578be497e7))) (q (q (w 0x70c09c80530e11 0x13ac5d44bf5831a 0xedc1f4839a9753 0xd6c5584bf78766) (w 0x2ddc3074ab19212 0xdc42804bf98312 0x83a5fdc54d03c6 0x1cea4f7c1df13de)) (q (w 0x21e415f8bfd91f6 0x2fea5ffcbe30ba6 0x2f760f1837117ba 0x2c12600c2bf0e75) (w 0x237c5784b05899a 0x2ffa601c92b11bf 0xae43f54bff8582 0x136a5ffc5d317fe)))) (q (q (q (w 0x2ffa602c1af0812 0x174c6004bff8582 0x301e31c882c9803 0x6b4029825d1329) (w 0x302620d85c0932b 0x111a605c1970269 0x42c4d44c0d86be 0x304646c8af0981f)) (q (w 0x174c5ff8615109d 0x16be20485ae9827 0x30560d9825d0685 0xa5414b82ed03b5) (w 0x9b4130821a982f 0x22762f5889c84c3 0x2f8c60cc0dd131d 0x304c44e8c010362))) (q (q (w 0x1ae260dc5d317fe 0x18e422180151316 0x1b0409d8a1b170a 0x2f8c06e86b10cb6) (w 0x21d460d8107021a 0x227460981b10c26 0x30042e9880717fe 0x306e12d83449317)) (q (w 0x30760d880dd12c9 0xdfc1fb8b87103d 0x114c26c835b06be 0x229444186cb088a) (w 0x231c32d86590cc6 0x11442688489026a 0x2f8a229c43f025e 0x3004609898b183a))))))))) (q (q (q (q (q (q (q (q (w 0x12262e98bff113a 0x19645b2888316f1 0x3740d88135118e 0x127425687d68cb3) (w 0x22762ce8b189107 0x2ffa4c5c3371405 0x280e2e9884f143a 0x174c42784b117fd)) (q (w 0x42c4d38ae496f3 0x1d741778a030ef6 0x300406e85d316f2 0x289c5ff49a797c6) (w 0x13342294a038912 0x6c4501877b0216 0x2f8c60080dd134e 0x133432c44538ba6))) (q (q (w 0x289c3bd46598216 0x216c4d386591407 0x12245ff85d308a6 0x280a229cbe31802) (w 0x10141d24489899a 0x269e24084e88cb3 0x1872501c10b1815 0x15fc1994b798b3a)) (q (w 0x177c54d83050bfe 0x2e1e29e8baa9537 0x14525d5c2c112b9 0x6ec3b04bff8b2a) (w 0x300611981ea8377 0x13f2049c0930435 0x2cb24f1c4f913c6 0x7a427e4c0b83a2)))) (q (q (q (w 0x167c2884c1386e2 0xdc40f18b2c983b 0x58403c814a983f 0x52e15c87b480f3) (w 0x2c35e4c219756 0x3082611c00d000e 0x14844294c218ba6 0xe1c5ff4c2590b2)) (q (w 0x12742568a1497ff 0x2f4e2bf8bd2984f 0x307610d81f31839 0x1faa491c3691245) (w 0x2eac6108c298ba6 0x15fc11685b89843 0x271613489c49857 0x13ea573c59515cd))) (q (q (w 0x121a017c02f0456 0x2de45d6422b8586 0x2aac616c4a50972 0x30c65138760985f) (w 0x30846178c030e85 0x2a4124827e9807 0x300c3cd427f8162 0x30be2528bac9807)) (q (w 0x2eca619c2c30e3d 0x6ac3a24c3584b2 0x30e62ce899e986f 0x30ee19c811717f1) (w 0x31e06384970879 0xb86144892905c2 0x228224bc4691391 0x14e45ff48a188ce))))) (q (q (q (q (w 0x296630a8a589393 0x2e82573c53915cd 0x1a45ee4ba188ca 0x1884196877697bb) (w 0x2ffe15b8c028eef 0x2ffa601c627170d 0x14c09d4bff8582 0x21b42294c3d835a)) (q (w 0x263a229cbff1842 0x171c157498f8206 0x2ffe5ff87b49843 0x18ee19789e50c75) (w 0x279620c840d000d 0x4d261fc3db1185 0x114c5ff4c418346 0x2ffe0a9818488a7))) (q (q (w 0x51a621c0d70e85 0x167449b406180c2 0x1c7a622c4eb0a62 0x96433e4c439886) (w 0x14ac3d54c4784b6 0x2b343d14c498f46 0x15fc61585fe959b 0x184c3928593066e)) (q (w 0x174c2294c2b8bbe 0x312e1c7835488a7 0x184c3928bd3066d 0x250410b8c1c97a7) (w 0x1f1c28e87c89283 0x23264648846989b 0x1cca627ca370269 0x1d4a628c7310a3a)))) (q (q (q (w 0x147440b4c538a3a 0x14944294c558a56 0xd6262acc55102a 0x315e005800d000e) (w 0x3072406c80d1849 0x31662e58c258512 0x316e3e785210f91 0x317640e8521102d)) (q (w 0x1ed462fc4790bb9 0x30ac29b87b498c3 0x318422987a498c7 0x318430887b498c3) (w 0x198c5018c3098c3 0x2b4c6184c658d96 0x2b4e201861118ca 0x31843da87a30f66))) (q (q (w 0xa0c3d44c3198c6 0x114c61887b50f4a 0x14f456987a29863 0x1ea2569c7b50f66) (w 0x2b4c22987a50952 0x2b4e38f8c631862 0x30c625084b31759 0x257243dc87b0269)) (q (w 0x12a44274ad395a6 0x2b4e56987b498c3 0x86a51eca3d0275 0x30d41a14c6383f6) (w 0x174c5694c358682 0x3196047818895a7 0x319e27585331215 0x31a62c1837309fd)))))) (q (q (q (q (q (w 0x31ae22982c11061 0xb043f58b1f0eb9 0xb042444c6d896e 0x846108831e98df) (w 0xc7e5698c6d18d5 0x31b625084b30fad 0x1faa123c2470435 0x218663782c110c2)) (q (w 0x1dec2fb8c3918d9 0x218416087eb1406 0xc7c34486611176 0x213a18fcad318d6) (w 0xc7e569831f0582 0x2b4c18f82c10fa1 0x17de2548830863f 0x2b4c18f82c108a6))) (q (q (w 0xcd218fcad30572 0xcd625b84a10966 0x218627581e30d05 0x22ce1ac83551165) (w 0xb9e17382f30cf5 0xc7a00bc01709e9 0xa2415742f38ba6 0xb0439d431f866e)) (q (w 0xbce56982f30ba6 0x2d7a27ac0eb0f79 0x87c1a24a03882a 0x1d0a10fc2ed0536) (w 0x341a94ad381aa 0x30e61bb83730016 0x1f42635c1b10ac5 0x6b458d4c6f8ba6)))) (q (q (q (w 0x31ce2e9875c98e3 0x20c263ac25b1059 0x184c5164c778ba6 0x12dc06a8c72945b) (w 0x31ce2298c7705e6 0xbcc16084b715a5 0x5fc63942f398e6 0x2802179c2f308a6)) (q (w 0x31ce5b38ad3898a 0x31ba63bc4b307cd 0x128463b4c6f85e6 0xbcc4da8c6e98ef) (w 0xa401180a898df 0x31bc2e9873a98f3 0x1c1a637cc6f121a 0xfac0054c7b84ba))) (q (q (w 0xa2c1574c7d879e 0x15145a88af498ff 0x76a5a8c57706da 0x14c40f40198032) (w 0xc8c17f4c818e2e 0xa2447a42ff8612 0x317e2a78c5e8613 0x2c6a195c32b0c19)) (q (w 0x168c1954c838342 0x2db65b68c5c8657 0x307262ec0bb0201 0x2de42ac4c858a6a) (w 0x1eb25bcc2cd062e 0x321e3d987a30a46 0x2bd2134c2690435 0xe241d94c8988f6))))) (q (q (q (q (w 0x10742088bac9917 0x323e2e484fe991b 0x11ec037854d076d 0x157c30b4c9186da) (w 0x13142ec455f8aba 0x185e2088b42898b 0x324e2a6836d0761 0x5e4d081d7002d)) (q (w 0xeca0ebc54d1215 0x1bc073836d1896 0x1ce2625c86108f6 0x1f6264ac7330a42) (w 0x2a64bc7e10a56 0xecc1f4839b0966 0x11ec0378c910942 0x14843ad4c9986da))) (q (q (w 0x14943ec4c9b8eaa 0x1c1ab4c9d8fc6 0x1ccc2928728993f 0x1fa429387e09943) (w 0x6ee0dd879c9947 0xfe1db803f0759 0x3296207841b000d 0x329e085818f0271)) (q (w 0x2e962e485411749 0x32a60f4837709fd 0xc5c655c2b718dd 0x2aac55486250a6e) (w 0x2aac6558aa8862f 0xc5c5bc8c309957 0x2aa43088cab1552 0x14341f785a4862f)))) (q (q (q (w 0x1714610845f049a 0x20ea5bcc60b0c1a 0x217c4348819153e 0x174c2e885270f5e) (w 0x32b623484569957 0x299428782170435 0x18242e185e50bce 0xc9c310859304ce)) (q (w 0x20643c18854995f 0x21a43d7852d0a4e 0x27642e28cac9963 0x32ce15c87ae93b3) (w 0x1f2c65ac2b30f5d 0x32c44ff87ae996f 0x21542958caa9963 0x12dc41548559962))) (q (q (w 0x242406e875710e2 0x198c442813515ca 0x15742ec86ed0dc6 0x32cc3f28cb7032e) (w 0x4ac08f87750e6a 0x20ec42f88550206 0xe2c2a085128eaf 0x2064201884a8eeb)) (q (w 0x24242af88710eea 0x192444286dd112e 0x176437686e30dd2 0x172c4fb873510d2) (w 0x1f942ae82af11b6 0x15763d781f70572 0x374425c6b10dc5 0x23e441585d913ef))))))) (q (q (q (q (q (q (w 0x100c2af48499092 0x1b744388bd310d2 0x176463586e905e2 0x1f9446d87351092) (w 0x157418c87af0572 0xe2c2a08a808abb 0x1ebc0fb855d1032 0x21543ab8cb50f96)) (q (w 0x1eba2aec85f1076 0x1574436855f8582 0x1d5e2358b0a8abb 0x21b236dc6db0bb1) (w 0x15762ae855f0ba2 0x157e218846108ad 0x4d240cc59513d9 0x281c26b484981ba))) (q (q (w 0x186c3d444d78cfa 0x217e30a8a9090ab 0x2102434c5d11071 0x174c41148719202) (w 0x24062e987dc91b7 0x13c24f6c047055d 0x114c3d34ae586be 0x32ae2348a1098d7)) (q (w 0x2a5c5a78a8b06ad 0x11a420683851956 0x13ac63185169963 0x32ce4bd87a298c7) (w 0x1f3265ac4691549 0x2a0c5ad835314ba 0x11a4005800d000e 0x31ae63587a49507)))) (q (q (q (w 0x32de533845316bd 0x32e622b85c90a2d 0x36c65dcbed0275 0x1b0445286cb0cc6) (w 0xdb42a68500997b 0x13ec0ef8c24997f 0x16741c8850e984b 0x4b409283529983)) (q (w 0x225617c88949987 0x1f22662c5d10fc5 0x17444234cc78ba2 0x4ac10182ae9993) (w 0x17345804203865e 0xa2c09280c89997 0xd5c22b40c98872 0xda455b4ccd86aa))) (q (q (w 0x14c427e4ccf959a 0x334e178829499a3 0x2d5266ac5d30f85 0x223c6564b558a86) (w 0x152e2a586aa99af 0x13a219fc2f1067d 0x67c2b14cd988da 0x33762c184fe99b7)) (q (w 0x337e2ef861313b5 0x6241f883f31731 0x33861cc855e9733 0x134a671c3e90731) (w 0x188c66c44d3899e 0x18c42ef860e99b3 0xb043554ce58c1a 0x33a615c86aa99cf))))) (q (q (q (q (w 0x2022675c56f0bd9 0x313c2ec4ced8ba6 0xf641e780b0989f 0xf0c67043d986f2) (w 0x33be0958b5899c3 0x33c612e81ad0689 0x18ea679c5d10f09 0x11ac22b4cf58256)) (q (w 0x33e6095845e99ef 0x65c3b3835706aa 0xd5422b846d0e4e 0xd5422f4cfb86ae) (w 0x2da40888cfd86ae 0x33ec3d081b1033e 0x11441de83c1078e 0x33ee15987bc8223))) (q (q (w 0x40c62786ab01ba 0x32b435e852d08be 0x4441ab8cf71012 0x1b24666846d0e4e) (w 0x115a67fc3550abe 0x34061ce85d7091e 0x3404681c2c10fad 0x10fc1ab8355025e)) (q (w 0xf1c1de83c119fe 0xd5408f845e9a0b 0x34143934d0786ae 0x1bfa682c6ab1a0e) (w 0x33ea2aac46f0aaa 0x176437686631092 0x33ec081845e99f7 0x202422b84710e4e)))) (q (q (q (w 0xd546828c230aaa 0xf0408886ab06ae 0x2daa2aac3c7077a 0x136c61183f708c6) (w 0x4441aa83531402 0x1e842ec86eb1176 0xf1c1de83c119fe 0x3c17787bc96d7)) (q (w 0x115a007c4b70b1a 0x1c9c5b587d708ca 0xd4c2aa86c9001e 0x1c2c1a0835706aa) (w 0x1e8408886ab182a 0xf1c1de83c119fe 0x14b42908bd4801f 0x1aac0078d0306aa))) (q (q (w 0x3e1e383bd0782 0x11bc3938a010d79 0xf0467f87a108e6 0x1a5445d83c7077a) (w 0x3c1ab835508ae 0x14845ea86aa8aab 0x15544048b670bb2 0x3c34988ef06aa)) (q (w 0x1dd410083b2801f 0x1e1442b84631216 0x14842938c230d56 0xd642ec8b670a32) (w 0xf041aa8353078e 0xacc3554201877a 0x1a4c47782008aab 0x1b8447d89890d92)))))) (q (q (q (q (q (w 0xf0467f87a1001e 0x1ef2100c3c7077a 0x341c39382010aaa 0x215c2a589168403) (w 0x1b2449986c1159e 0xd6423784650d7a 0xf1c1de83c10222 0xd5422b83530b4e)) (q (w 0x3c67f87a106ae 0xf1c1e082010fae 0x23ec364400f877a 0x80623984650e4e) (w 0x152e2318c730d79 0x33fc3d08d070e4e 0x15561e383bd0782 0xd922c6ca091509))) (q (q (w 0x229c65e888519d6 0x1a642c686c11112 0xc6c18e882d0cfa 0x1e3467e812b0ece) (w 0x1c9c007834d0d4e 0xf043d08d071a02 0x44467f83c7077a 0x1554364835506ae)) (q (w 0xa1447a434d9012 0x1b8415b834c86cb 0x115c1ac835706ca 0x1b221a6c35706aa) (w 0x341c39388fb0a96 0x1e8466682011012 0xf1c1de83c119fe 0x1e82100c34d0f7a)))) (q (q (q (w 0xef41e08cff0a96 0x29f44048ccd078e 0x3c18c82010dc2 0x1e14605885686cb) (w 0x1484293895b0d56 0x37432d8c4f11b2 0xd4c1b286c91092 0xf1c1de83c10222)) (q (w 0x29f4404834d0f7a 0x3c18c82010dc2 0x44606e8c4e801f 0xd5422f8103001d) (w 0x3e683872706ae 0x18fa100c53f1165 0x113a068c0d101b6 0x33a450a434d88ca))) (q (q (w 0xf1c1e083bd001e 0x14fe2a4891686cb 0xd94533820117b5 0x1aac1e383bd0782) (w 0xef41b28a6719da 0x143a100c3c70782 0x170c2f285e71282 0x187c57585930a76)) (q (w 0x173c24c800c8a97 0x13fa2aac4eb0722 0xb7218ac29d062a 0xec216ec643086a) (w 0x8dc1e981eb0042 0x113a1d8c91709f2 0x240c1ac40f581ea 0x119c22c8b0f0226))))) (q (q (q (q (w 0xe4440c458d8b92 0x1a9e1b68b568d33 0xfb605883ed014d 0x2bd2364c57909f1) (w 0x1bf448446a78d4e 0x10c41a6470b8ad6 0x1d9e1f7845c869b 0x206625a84a3000d)) (q (w 0xa6e06a82f90535 0xd12444c4351519 0x3342453c2f7034e 0xe2c3e6490389d6) (w 0x3d61b780f49283 0x2ce22b2c5650d95 0x2fc1aa4a1588de 0x187c51d40bf8056))) (q (q (w 0xa9c282845c951b 0x183259cc60b0c0e 0x116467b8aa3054e 0x2e1c59c85c51646) (w 0x302259cc46b0c36 0xf0c26045818b02 0xe140034b6b8776 0x178c0f94a5d94ba)) (q (w 0x2e0c5f087750f7a 0x1e6c62d84eb183e 0x51a0f9c5190ff2 0x94404c45e381de) (w 0x2e1e5f1879a84a3 0x13a25edc24f0435 0x4ac3694be38302 0x4a40918ccc9813)))) (q (q (q (w 0xc0804c0b9532 0x316e62e89e8983f 0x1ef2522ca450bfd 0xf9a668c12d024a) (w 0x70c24f8afb095e 0x2c8c5518cf699d3 0x8e45ed4aa38b8a 0x2f6e16b85c10b7e)) (q (w 0x13c2675c12b11f1 0x33ee2b58ced8a36 0x173a4eec41b13b9 0x15e446640c38186) (w 0x307267fcc3919fb 0x17944d7496392c6 0x258c0ef84fd1872 0x10c4660853509d6))) (q (q (w 0x21843de853509d6 0x1e6c29a84eb1706 0x273459a839892c7 0x15ac0ec869a966b) (w 0x2f7433b87c70ce2 0x1f2c2d385eb1492 0x443cd825904b6 0xfcc128469b8196)) (q (w 0x107425283e684a3 0x1a6c3e980ab0822 0x424627894700f6 0x1a5c37187bb0c96) (w 0x974384806d04aa 0x65c32b87bf0f36 0x1c842ec86ed0cc6 0xee21f9c0110f82)))))))) (q (q (q (q (q (q (q (w 0x124450d84d9099e 0x107421383e70f8a 0x190405583f70822 0x4e44a3810900f6) (w 0x4412883f30276 0x22ec3e587bb0006 0x1c2403682550dd6 0x195c3df879b04ba)) (q (w 0x17643768663032e 0xfce3e087210ec6 0x1a6e028804f0c71 0x2f763df852d0f9d) (w 0x612262c4c509b5 0x13e2680c12b036e 0x11c455a4d038ad2 0x34160818c4e956b))) (q (q (w 0x253a683c62115d5 0x172429f4d09928e 0x14fe23c8af506da 0xf0c1f48a6d0975) (w 0x17443e84d0b87a2 0x23546844d0d936a 0x110a684c2f702ba 0x343e37188a5128e)) (q (w 0x1f4466a8b8903e5 0x28b40f94d11936a 0x31344da87d119aa 0x1f220f9c9b50fa2) (w 0x1f442e881f31a22 0x80c3b141f3936a 0x24f415585ce8407 0x167449183e7086e)))) (q (q (q (w 0x295c27585330a26 0x26d43e88cd50716 0x26d43e88cc70bbe 0xfcc2ce8c768557) (w 0x4b40fb8bd50a2a 0x140c0f9839d024a 0x26d43e88cd50716 0x3354095879b0a82)) (q (w 0x2c321f9c9b50fa2 0x28b62348615084e 0x26d43e8812b19a9 0x183c50781ce961b) (w 0xd1418c831b063a 0x35c34b86dd0686 0x176462786ed0dd2 0x7cc3e586a30f82))) (q (q (w 0x1f4466a82ab0f8e 0x65c2ef85eb136a 0x1c841f98b0d0ec6 0x185467440d78206) (w 0x66c3e287450e12 0x35a0e7c19f0326 0x26d43e88cd5023e 0x1d8c516870881af)) (q (w 0x6c40cb81ad0f8a 0xaae4da87d119aa 0x26d43e880d7198d 0x167425c83e681af) (w 0x24f43e0860f1a1e 0xc64097838b117e 0x176437686970686 0x33540f985df01ae))))) (q (q (q (q (w 0x1f4466389b50fa2 0xe2c66341f3936a 0x1f4466a845f07e7 0xd5a49ec0d7136a) (w 0xe2c5d2887d06d6 0x1b420e8d0d0f92 0x7cc12e87090f36 0x1f4466a893d0872)) (q (w 0x167452041f3936a 0xf9c68687c90a82 0x24f42e4843703e6 0x1e6c4da87d119aa) (w 0x10760338aba83e7 0x335423883f308b9 0x1c844da87d101ae 0x3bc61b41f383e6))) (q (q (w 0x80442f81470f8a 0x10e41c2838b083a 0x1d8c44889e108ba 0xaac3908471039e) (w 0x335406b81f3031a 0x35e2d389b50fa2 0x35c3dc82b90f35 0x1f445758cc681af)) (q (w 0x1f3c30985df136a 0x9f40e040d781ae 0x73e2cc8a2a8383 0x33d20f9c52f0d31) (w 0x14d45c1427d836a 0xe2464942ab89d6 0x1b3436c43f380be 0x1a6628f86e50ad6)))) (q (q (q (w 0x13d2366c4c90ccd 0x8ec2b044f581f6 0x2b7405d83548477 0x282a2b0ca6d1622) (w 0x2460f415782ae 0x88611083428db3 0x2c72372c1af1635 0x188451f47c98bca)) (q (w 0xd1418e82f490fb 0xbd60d88a491772 0x15ca448c12d08bd 0x233c537493d87f2) (w 0xdbc66188be919f 0x27862948b30917f 0x282e275853517c1 0x91e16b822d048d))) (q (q (w 0x1d3a09bccb3026d 0xe5a507c72d01aa 0x4246034a2d94fe 0x42431c4a3f820a) (w 0xc6c31e4a41820a 0xe3c2f7463d863a 0x29fe19b82e094db 0x275c55dc24f055d)) (q (w 0xb5c53f4b0d83f6 0x85414284eb055e 0x31421c84350b8a 0x162c573800c818b) (w 0x13f427d83d706f2 0x13ac1708303053a 0x10d42e28215000a 0x312002c43b0872)))))) (q (q (q (q (q (w 0x173a002c005054a 0x13ac1428005127e 0x32002c2150432 0x2e5c2e78ae90bca) (w 0x8e415080ed0182 0x79c27e84fb07ae 0xa1427581fb0436 0x18142e740c5800a)) (q (w 0x2ec0608219855e 0x13ac0628511050a 0x13ec11c82a08183 0x2dbc10d40c583ce) (w 0x13ac00280c1018a 0x10f416c4005850a 0x15ec1e182a10436 0x304c27d8397172e))) (q (q (w 0x86a060c00303d2 0x314150858b0606 0x13f427d8b9706ea 0xd540f48c130182) (w 0x144428789d703fa 0x306002828509d6 0xcdc063891917a1 0x2e2c47a85df0b3e)) (q (w 0x31e060828509d6 0x7a45238a6d06f1 0xefc2c5891709f6 0x13ac49f85cf087a) (w 0x164c0638005050a 0x29b41a940c78182 0x31427e802d172e 0x1414284eb03ce)))) (q (q (q (w 0xa7645986aa8473 0xe5a063c239018d 0x144c02283551826 0x31c0fd85a1161a) (w 0x304002828509d6 0x30e4364800a8183 0xabc16d85cf0866 0xa142868397008a)) (q (w 0x13ac5328acb0436 0xd4a063c5950182 0x1aaa16bc4fd0d06 0x7f416b81e916ca) (w 0x13ac00280c70a26 0x7a416b40c78182 0x144428781fd06aa 0xb66060800509d6))) (q (q (w 0x7a4100c2010ddd 0x112c27e42db85ae 0xcdc2e781e7018a 0x144c02282af0c0a) (w 0xa1427582db03fa 0x30616c80c1000a 0x31c5368c130539 0x1427582d90182)) (q (w 0xb5c0f087368183 0x17ba062c4eb000a 0x16542c540c7872a 0xa8427d80070606) (w 0xd4c0168a4706ea 0x1cdc27e402d89d6 0x8e410d85e9005a 0x144c5b2850f03f6))))) (q (q (q (q (w 0x31c0628005050a 0x162a016c4eb0182 0x173c0fd85970bf6 0x1c2f484370436) (w 0x13ec5cb83750542 0x8e41aa81e909fa 0x31c0628005050a 0xb41c8838b09d6)) (q (w 0x161c19b40058182 0x30614f80c8805b 0x1429785350f65 0x32621b85e0818b) (w 0x7a4003837519b9 0xd9421c88f48473 0xa1427580c90472 0x3260628391072a))) (q (q (w 0xabc19b81e717dd 0x8e6142812501d2 0x7a41ba83db09fd 0x1424275823906aa) (w 0x1cf211cc395000a 0x176462786e30de6 0x2f3216bc569031a 0x4d439e872305ee)) (q (w 0xb5e065818d05ae 0xb5c13f81370e3d 0x1ed42ec86ed0cc6 0xf4c15080cb003e) (w 0x13fc18a83df0b0e 0xd542e781e906ea 0xac4081812508aa 0x146414284eb055e)))) (q (q (q (w 0x14bc29a85310a66 0x8e41ca80050a12 0x8e601681378192 0x79c13fc3d509fd) (w 0x4dc2758239066e 0x1c21b8924826f 0x4dc1c8828509d6 0x155406084fe8473)) (q (w 0x8e41b283790872 0x14299828509d6 0x30609b80c5072a 0x1b8c44285ed0f6d) (w 0x3042b487b50bb2 0x1429a85310a32 0x1ed2060c2b50192 0x14d455385350a62))) (q (q (w 0x30606080c9800a 0xabc022812106a9 0xa140f481e7065e 0x124c1ed80068243) (w 0x4840ac41379952 0xdcc01684ff096a 0xb7415785550932 0x4dc1aa81250c86)) (q (w 0xe541c884310b9e 0x13ac28480c10192 0x117a016c005050a 0x306218802d024a) (w 0x2cca064c3650ddd 0x32a415085f907b6 0x322090c0ff03d2 0x173c44881210182))))))) (q (q (q (q (q (q (w 0x14bc14284eb0862 0x2aea060c02d000a 0xa1410d8c6303f6 0x30a43ee40c9805a) (w 0x4de2f387028243 0x56600285350f39 0x3040028535154d 0x1429a85310f6a)) (q (w 0x7ee0f38b748183 0x117a11cc1970e7d 0xc2c06442d78872 0x49416b42d98602) (w 0x141c16f402d805a 0xa140648337055e 0x310c22140c9800a 0x1429a82d905af))) (q (q (w 0xa840f380c885b3 0x32615a828505b2 0x1a6c1a28c750681 0xa8409c865705c6) (w 0x8043b081e9032e 0x324081812d0256 0x229401682b50e3e 0x1bb437186970cc6)) (q (w 0x1e7c3d187a716ce 0x14cc14285d30aba 0x1429a80c50a5e 0x1429a80c10f4a) (w 0x1e8c4258b66805b 0x31406085330f4a 0xb406580050a6a 0x3061588158805b)))) (q (q (q (w 0x31607480f90401 0x14c43da802d0181 0x17fa002c0050a6a 0x300441e402d89be) (w 0x177c30185ff07aa 0x12cc21e40c18b06 0x282c0608517072a 0x13ac47a82af066e)) (q (w 0x1212064c1fd000a 0x9fa016c02d0966 0x1444298802d1802 0x13ac19b8a0b0182) (w 0x3a62c185df000a 0x14c42828be90909 0x160c27584fb18d2 0x177c549802c82b3))) (q (q (w 0x30041198c8483cf 0xe3c074815903ce 0x7f400284eb072a 0x117c01640e98b06) (w 0x61404b402d8bbe 0x31a427f815b07b2 0xb46008311045a 0xb3c0a181450092)) (q (w 0x14cc2cf80c10e3a 0x2d944e385170e06 0x173414480e90a26 0x7f400284eb0192) (w 0x1232016c00b0b06 0x271c299848b0952 0x11408d812d0a26 0xb60fe84eb005a))))) (q (q (q (q (w 0x4b424584a70919 0x14cc4e3800b0236 0x1260fe84eb0a26 0x271c2538a710919) (w 0x13ac0fe85130a66 0xf244af87ec812f 0x1bb4324879b0526 0x12d415d87b50bb2)) (q (w 0x7f428985190016 0x30e427f81d1012e 0x271c5b2800b000a 0xb402481fd09d6) (w 0x2d943da40978402 0x122a060c1fd138e 0xabc2e682bb08be 0x1b7c2ec40c9864e))) (q (q (w 0x1e6c0a1c2f101d3 0x32428c879d0f6e 0x271c27585130a66 0x1410081fd16ca) (w 0xb402480970182 0x188c5d8402d8402 0x46c09682cf091a 0xcdc09b8289055e)) (q (w 0x167c01685870436 0x2d944e385170a66 0x7f400284eb0a26 0x13e2016c2010016) (w 0x122c2c380499872 0xaf4282859f0436 0x308415786090512 0x25e27583270c46)))) (q (q (q (w 0x2dbc0ef831f0435 0xb3c060c535165a 0x25c002848b1872 0x2c1ca838f008a) (w 0xa8c305409783fa 0x24dc21e82190b8e 0x25c23b861b0a62 0x1141ca81fd09d6)) (q (w 0x2b5204bc201005a 0x30e4064c90315e6 0x25c24684870582 0xb41c78395000a) (w 0x2b343da40978402 0xb0c1ca8aae8237 0x8040168097026f 0x1f42016c097057e))) (q (q (w 0xafc09b409799aa 0x114c42041378402 0x32416741459062 0x37438f40c9800a) (w 0x7443d2879b11c2 0x13ac167853109f6 0x5661eb835b000a 0x3220adcc6f0f4d)) (q (w 0x4dc100800b02b2 0x18241a482528193 0x3743d241598b3e 0x1bb432482970e3e) (w 0x1ed408d80970bb2 0x13ac1ea84ff03a2 0xaf40ac821b0b0e 0xc9c61082af0512)))))) (q (q (q (q (q (w 0x2c0fe80050192 0x104022838f072a 0x1b62064c1370402 0x2b520accccb096a) (w 0xc9c19b82cf0b0e 0x32461c8159055e 0xb400581fd000a 0xb609b8201008a)) (q (w 0x3092064cc390181 0x13ac060821907ae 0x32421e8b190a6a 0x7f41ca8045005a) (w 0x1b62016c2010016 0x306219844f0946 0x30e40248b171205 0x1762064c53109d6))) (q (q (w 0x5661af813795de 0x79e24d84a71759 0x17d412083cb0ccd 0x28cc51a83450682) (w 0x8b606a8b9c83fb 0x94e2e185e71839 0x1f7c3f4854b0f39 0x19cc068897084ff)) (q (w 0x129c3eb40d1809e 0x5440c342858936 0xad629a88608547 0x2c1a16cc6230655) (w 0x3f427a42db8c32 0x55e146815685bb 0x312a146c1b918c9 0x71c66c42df8a9a)))) (q (q (q (w 0xc062f289d285c3 0x2502181c54513b9 0x91c5ed430b88d2 0xc561928d008623) (w 0x326218fc1b50c75 0x64403c42df85be 0xc9606e88e880f3 0x2620feca3103f9)) (q (w 0x92605880a90492 0xcae410852510cd 0xd26433851d10b9 0x1de21b2c52110cd) (w 0x246a1e4c7730a42 0xd9443b43cb85e2 0xf5e1b48cfc86cb 0x2c00383550fdd))) (q (q (w 0x179457543d9801a 0xcdc4f844378c3e 0x24fc1228510887b 0x14ac42b42458b86) (w 0x104c20f8c2307b2 0x14642c984371272 0xa9430543d98c3e 0x8c2f2820f0897)) (q (w 0x104c20f8379000e 0x15ec5d381df0b82 0xf645618c5504de 0x1d521bcc61f0a32) (w 0x21da1ecc74b0a4a 0x802242c8210a5a 0x54c0a7848b800e 0x125c1b48a8282a7))))) (q (q (q (q (w 0x169c281830b03e6 0xd541ab8b7a8617 0x14cc1b884fc891b 0x13ac29988b68933) (w 0x13d62a18b1489bf 0x19da27ec3d109d1 0xe6467b44ff8d36 0x2d62284c5c51646)) (q (w 0x173422e899f03fe 0x45c55a84710b8a 0x7fe2a78b14822f 0x178a286cab309d1) (w 0xf541be406780ce 0x186c51c450f875a 0x14762e988788a2f 0x1472297c5e50c15))) (q (q (w 0x5540b8451d9366 0x28ea052c0a513f6 0xdb41d841558c42 0x313a0b8c4eb18ce) (w 0x174443343b18332 0x11b40898abc8a9f 0x13542638a848aab 0x10240ce84da8b07)) (q (w 0x165612e88a6833b 0x9a21b1c67506c5 0x1a41db426984ea 0x165e1e9850084eb) (w 0x1686218856113d1 0x11741c6806b01c5 0xeec1e184ba80d7 0x2d5c010890a81c7)))) (q (q (q (w 0x128c1f344bb8b92 0x17862a18a9c87cf 0x178e26686bb1609 0xe061fc838112d9) (w 0xaba2f4c93f0c1d 0x24d459245ed911a 0x2dca2f7c7b90e8a 0x26d404b45f98722)) (q (w 0x2d9c51b8c708bf7 0x1f440928cd48c07 0xe2c540463b936a 0x7dc31d85fb0c87) (w 0x190c66a463b8a82 0x26d43e881f70a82 0x19cc09680968ce7 0x11043e04097936a))) (q (q (w 0x2294018835b06de 0x176462786e30196 0x19ce0d689b50fa2 0x16b418c858f0bd9) (w 0x40c34b86dd0686 0x176433986ed0dd2 0x2fec3e387f90ad6 0x8bc11887cf035a)) (q (w 0x83c5e5870904aa 0x1ef40ee806916e2 0x7dc10a863b012e 0x1ee406b87d30a82) (w 0x1c844da87d10572 0x94c537409791aa 0x1f1a04bc0970a82 0x1f3c2fd8783120a)))))))))) (q (q (q (q (q (w 0x1b8c44280970b26 0x1f4406b87d30bb2 0x2a7c66a4097936a 0x25a06bc9b50fa2) (w 0x2e1c3e187830ff2 0x25e4da87d101ae 0x2fd406bca010f89 0x9c06980a70e8a)) (q (w 0x96c12c820f0cf6 0x198c3dd87cb04aa 0x2d9c37588bb0dda 0x1f4a013c9b50fa2) (w 0x16b43e2856b0ace 0x86c1688027166e 0x1b742c7859f04a2 0x12c62780030dd2))) (q (q (w 0x1d8c0cb8139009e 0x1f445b386ed0cc6 0x180c3848a6f136a 0x316452982af0206) (w 0x26d43e88253066e 0x1ee446a872103ee 0x9e04b87bf0572 0xb4c053c1790421)) (q (w 0x33c405083430486 0x14c12e81ad13c2 0x2dc438484070c06 0x7dc3e58027043a) (w 0x1b7437686530d2e 0x23543908b670dd2 0x26d43e882b90f72 0x29a013c0970f7e)))) (q (q (q (w 0xd0c12182d30452 0x278467880a30142 0x180c029825d035a 0x1bb43298697080e) (w 0x2865b386e90dba 0x28e19c8c210c1d 0xe0c2b683fb0b61 0xd0c36a882d063a)) (q (w 0x28c3b181971482 0x140c3dd87cb0b1e 0x1b74376869703ee 0x23543908b670dd2) (w 0x26d43e882b90f72 0x29e08180970f7e 0x1d642b381971195 0x16b43e2856b0fa6))) (q (q (w 0x1bb434b80a7166e 0x1c845b386e90dba 0x1f4415c87b911aa 0x29e04b87bf136a) (w 0x1b8c25b8acf0f81 0x26d43e887cf16ce 0xb9c3a280970f7e 0x20b452485630fa6)) (q (w 0x414520863f0cee 0x1a5c3dd81970212 0x25c3df8b670dda 0x26d43e888d50e42) (w 0x29c12c825b0f96 0xae43dc87c70022 0x141422f40a78f9e 0x28e5ac80a30b9a))))) (q (q (q (q (w 0x40c05180a70ec5 0x1f1c3e7802703ee 0x34e47c80d6814f 0x254c068c0d11541) (w 0x65c09c80d30f82 0x7dc3dd80a30ec6 0x21fc45286ed0cc6 0x2d9c37588bb0dc6)) (q (w 0xae43dc80970f7e 0x26d43e888d50e42 0x1f1c3e780270022 0x8941cf40a3814e) (w 0x96c2b683450b62 0x5f41f2808681af 0xd0c05b80b504b2 0x21e328863d0c66))) (q (q (w 0x1f1405ac4030989 0x76427b87d30ace 0x1eec3e580870cda 0x313c37586a50cd6) (w 0x198c09c80d7009e 0x21fc37486dd032e 0x2d9c37686970dc6 0x21e3e389b50fa2)) (q (w 0x12a441685ef0fa5 0x280406687c50d36 0xc43e0807b0e8a 0x35c043835b12a6) (w 0x65c62781390196 0x28c153812b0ec6 0x9c104820d014e 0x198c34b87bb0022)))) (q (w 0x22ec371887f0dda 0x2d9c37486dd0dd6 0x1f1c3e780a10e12 0xae43dc80970f7e) (w 0x26d43e888d50e42 0x278f96 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25994340227052891329839108),(2,15504023733),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,7932757550916841644097),(11,881497936615941439803562860549),(12,1315106069726666765),(14,7674638256168252850309),(19,4868350302091255376160752355049524),(22,594281042772655960527213838468),(23,71335183677961894102442152),(30,1044962122310688903),(31,8560262142083443753095),(36,71335183677961896652873934),(48,65287897906426778783719557),(51,65289410570969868984828037),(53,65289927264451517574463633),(60,47189743978921096183509524786616369169),(70,72845455265533977341075596),(73,837764099362381959),(75,1040442026922156084),(80,299615645572630787125099569169),(82,3914970572460414878002624829989001),(90,4464621029776719159328),(95,896314743211597958),(96,66196658576715274691739783),(97,1126024165750661267),(98,1080963426908545158),(99,1044962122311327879),(100,41376907172466382389112919395623305348),(104,3969995446639476074549415292236899913031557124),(105,58490393060017947448895483738545618969),(113,138553499222223),(115,1031441426146336915),(116,68727597760572),(122,7969952822025367265413),(136,36573843348944971653914646),(138,1013428127551529110),(139,968384432078839961),(141,1117024662406365289),(144,136353804714048),(155,66527433498692),(161,563016480854646837),(162,1139547059529613432),(165,16644579448),(166,1044962122512515238),(169,72543150154257864512987270),(170,8892375605649107067056),(171,968376734893375635),(172,544992736295166025),(173,9335092950470780846232),(183,7674566192526900969608),(184,41875550220003728541439025120984596648),(191,16711843924),(206,1585329197751197713),(212,711654512695975969),(221,1013402285940146206),(224,77380144655278989489971345),(231,16980517071),(234,11363649248705133256724),(235,8449626716386238996644),(237,1315106069726666756),(243,123709354000552),(246,125355601207437),(249,1085494519158989007),(253,8449626711987857039533),(254,63144820480368886138476753365068382240),(255,1121528813467656393),(256,131951194325124),(257,532368625122434298463471960094),(261,8597119579990615269518),(264,3910993502291873857566),(267,633898146676441616215547707565),(268,8818561596209619058838),(269,12483674284),(271,96725429056282854917668884),(272,11806208975238846586912),(277,9187487474335262343368),(278,10330415388002196004872),(282,98967322140813),(284,5829873724570430832665),(285,1135037413527748749),(290,9261337509272361509036),(291,12819341489),(292,515045321926098099812703469702),(296,131402243891334),(304,102266461036689),(307,132506654875825),(308,132503634845841),(313,132506655056073),(314,70125667467947571225632901),(318,968368488556241041),(319,1040437074555830336),(320,1080969475564830864),(321,1139547610493493461),(322,1117016416941883512),(326,8301967182756440096913),(333,11363757328497979400217),(334,1044962116941955204),(337,7010605009111549714574),(340,1121523314164293729),(341,1040457422433755271),(346,1040457422299537541),(354,16711360564),(363,1531316242752929877),(364,123708951240879),(365,136905372786904),(366,959353042293014580),(367,626467786025512740781800366233),(368,1013428127618572441),(372,1711436585125814331),(377,76473081297118850762317849),(378,3568289390562598732611920067987327424508715033),(381,7859069666459330330756),(382,106115557081245),(383,139104395731133),(384,17181663425),(385,9445818459157327061168),(386,139100905914525),(388,139103389237435),(389,8892371100951109099721),(390,139104395632799),(392,9445818460806795747517),(393,1135012671898681500),(394,968380033428332698),(395,9335079439123485098071),(399,774706557619454097),(400,106115691282591),(401,12953575596),(402,1878047778421514265),(404,8006751685094735937600),(405,9298194951023394496617),(407,12819202207),(409,140749166706847),(410,139102516789276),(411,1564844),(413,137454457053343),(415,11806479192865823432752),(420,9298194966416557285481),(422,1121514519011033236),(424,12027736550504854511622),(425,108311694327940),(426,109411205955716),(427,116008275722372),(428,124804368744580),(430,13134644787616005333065),(432,99135754514013029111234565),(433,2150158272584468679683760567369732),(434,9298240003512342618217),(444,72846082621487660850421865),(445,1026932878649892996),(446,574473094970082798742581878982),(448,31435871776152142173732896),(457,972895730904801415),(459,963883583378350214),(460,1035941177416278150),(461,1035945575865442438),(472,36573843402976072084668436),(476,15053020595190753755202),(478,112709740839044),(480,113809252466820),(482,9298244508218461790415),(483,120406322233476),(484,8855473070164419616798),(485,229256563531829),(491,1085494519158907081),(492,8486403079601895841820),(495,138554573168781),(499,7859240829085774225460),(502,7637744768020833730696),(505,69218862422775455957721223),(517,2271892346101135253292025345753104),(526,950370032562618505),(529,72845344589573134576918664),(539,132506655138011),(542,17181843628),(547,382843355748802580),(548,12544240880419002884121),(549,17181917351),(553,16979255381),(578,9298239987019668201577),(580,77380587624796249010200663),(581,8855419053362740609158),(582,7969961797884849471620),(587,1040455223679312073),(588,8523427210626784854149),(605,4706086068968265568331064403099785),(607,138553499222172),(610,544992736026689568),(617,1585320400517718047),(619,479136350120297425260912114396912823926816),(623,1040457422434017446),(630,15436906723),(634,1121528813736173783),(638,1153045214162165920),(639,2150116177182228783602249391816713),(644,621521163840047611249723818184),(645,75566682310031282101698710),(646,9445746394417134690464),(647,70126110225840185393356998),(651,137455665422495),(654,16912449623),(663,17181663422),(671,623997044287571266022216900756),(677,132506655137961),(679,138553901154425),(682,123709487784083),(686,876630),(687,123709488275654),(688,1121514519010648196),(689,4464580475937247166496),(690,1589817402068475933),(691,16980385982),(697,12986944721041146249247),(698,307042983687519092713074475052),(704,77380144830927622167199917),(705,1010265461698437987236072407072),(708,1135039063399366860),(709,1135039063399170220),(710,1031449123667746969),(712,1013428127148458119),(714,11806479219254303629329),(715,8560320689428623818916),(720,75264044959204008988835972),(722,1080995317645164718),(727,111225344864159682556985361),(752,136905372770520),(753,3579060201954503548950),(756,130854635815084),(759,792339660223515374936771690521),(763,1139547060267057236),(764,1040455223410811033),(779,70126220906301878401376392),(782,16980582638),(794,7010483411371720622227),(795,18610672720312785016853349397329739785),(796,1787965337157812228),(798,14352044306644888551455),(799,1823994134176776196),(800,1842008532686258180),(801,8560329699926144762006),(802,229252201357332),(803,3514653),(804,3547445),(805,21763099804354644795244548),(807,3318025),(811,10330559504839942021139),(812,99135754568056224639754248),(814,3449113),(815,2109610781212800197153784948989960),(816,3514649),(817,3547417),(818,2213847997219529244692),(819,262470492037476332793191841836),(820,3547421),(823,3219749),(824,3252517),(827,1783483730447679532),(828,14942340130748496445506),(829,1819512527466643500),(830,1842030525603495980),(832,6896232216620433801699681969946628),(833,8560320698775009263749),(834,209460992057380),(835,548888),(837,207261498900500),(838,65289669037080275546341511),(839,1153052360987828422),(843,3547457),(844,309519165776233364882236907537),(845,14647043593583743614985),(846,186922681524277),(848,13023869734385554604100),(849,127008023158985),(850,3514697),(851,4706086069875033720009534223843460),(852,14610298737421724516418),(853,92368775725188),(854,1026900988382969956),(855,9150670547930928717944),(856,27985092628),(857,3449173),(859,187470759501844),(862,900800198816596040),(863,228704928792608),(867,68725181423645),(870,17614238573113873849913672600012554271),(871,3449189),(872,3481957),(873,118211795820694),(875,864771401797632064),(876,810733705035423879),(877,24764162152),(878,3481969),(880,1134987379439861884),(882,10330613570575056158737),(883,9445818456959042052256),(888,963850593599782998),(889,229256563884092),(890,2531609),(895,139104932921560),(898,118761685573767),(901,15938549891767659405365),(914,139104396042430),(915,684627416702812184),(928,8892362091552025682056),(932,1139543212245295261),(939,136904768757975),(947,1076479072627450006),(954,8523413693780588830886),(955,132504104460445),(959,8523364128893101547655),(960,8892362086054467592393),(962,1035908187637710950),(963,1441187618040832017),(964,1139547610493493464),(965,563003284097843229),(966,563012080190726176),(967,1117003217701371920),(968,9150490364358582894712),(969,972895730300788883),(970,1387164214124249093),(971,16980492513),(972,37783101282034713646039072),(976,1008926177124515936),(984,1139534414205222942),(990,810728206269186100),(996,1153053461439013070),(998,72846304040972138493558980),(1003,1117012568181407864),(1011,59847953106111429574983815),(1017,959359089875525766),(1019,9445818463007362384041),(1021,1080989268317249641),(1023,8412670170691841892436),(1024,9298240002412830990441),(1026,8855464092651978825812),(1028,1116972980930379896),(1030,1080990369707925609),(1036,117111814070405),(1037,9335137994714801275044),(1046,14610298723676822274079),(1060,10330559516384881221654),(1066,141303955652704),(1071,1139542662556950734),(1076,126458199482454),(1077,1139543212245459140),(1079,2072769),(1080,117658012811350),(1081,132506655170726),(1085,1589788262325731348),(1086,132506654875838),(1087,3416421),(1088,1387155418501259289),(1089,1139547060267761784),(1090,3416445),(1091,4612172460518827065376),(1092,972894630655205523),(1093,762601289780525077914542292998),(1094,1071984270166614182),(1095,17181819091),(1097,7969952822025367494789),(1098,1387177408263856153),(1099,1387144422915022873),(1100,977347095474798616),(1101,4612172442925433061408),(1102,127008962633897),(1103,1873550777608962080),(1104,14430150809),(1105,64987179143083960426365063),(1106,3416405),(1107,11806479192864883712017),(1108,9335137996365948010692),(1109,8707894651363880632489),(1110,1253440),(1111,524312),(1112,3579051200253008281620),(1114,136354877866071),(1116,8338612924540942614552),(1117,3514721),(1118,57729344125858038400942105),(1119,1040449725718405317),(1120,194067829268500),(1121,140754468831420),(1122,972895730502148231),(1123,16644882519),(1124,8486529217774857560160),(1126,1085497268072390852),(1127,137455128232108),(1128,968384434159108228),(1129,720663361554112654),(1130,1253428),(1131,8560262140434176327816),(1132,3416373),(1133,117661972242516),(1134,46733271146516),(1135,1535774206540029981),(1137,8855464059666629992472),(1138,1071984270166769833),(1139,70126220906302428157116551),(1141,3514709),(1142,382843355748802585),(1143,3449209),(1144,21542936680),(1145,209460992057364),(1147,68723033743385),(1148,123709488275606),(1149,562996687028002841),(1150,562982942327210004),(1151,1711436585461653564),(1152,117660630065216),(1153,1121523316177797284),(1154,208915598811237),(1155,959376134184804486),(1156,1711436585125814325),(1157,8560320698775009566884),(1158,16711352344),(1159,57429658713499204602544152),(1160,711652310518341665),(1161,34155991763769906499420168),(1162,17181941998),(1163,76171182117838041390874820),(1164,139100905971886),(1165,27985420348),(1166,563003286043983904),(1167,4612194978516494155808),(1168,623994323909329235074650570885),(1169,9335097462319832735945),(1171,27985092676),(1172,137454121795771),(1173,186922681409565),(1174,8412616123095850721344),(1175,2398355985748044546068),(1176,186922681409561),(1177,1585329197751541792),(1179,1121527164670107874),(1180,9445818464106941382829),(1181,1153058409375523029),(1182,12986944720490987782175),(1183,16845750444),(1185,4612172442924828983328),(1186,186923755413577),(1187,810733705034899477),(1188,37783101282028116576018457),(1189,28790398996),(1190,68726725189652),(1191,68725181480980),(1192,8855464086055177527368),(1193,8412616116498780954676),(1194,68723839246356),(1195,7084360464604760547353),(1196,8892402627794478932049),(1197,1387155418031357977),(1198,16711483456),(1200,1044961022799282245),(1201,8523427204580276338740),(1202,436900846605959188),(1203,6641575525653079162932),(1204,103915996954781),(1205,3023201),(1207,99136086627470547662479430),(1208,1531279404348022804),(1209,563009331076177940),(1210,7379454324941129851014),(1211,34155733455309678903033876),(1212,71333560125763489279221905),(1213,756683907134595081),(1214,3579028655863706583048),(1215,9335097462319832473764),(1216,864776896871931929),(1217,18858287124),(1218,1873533183140954144),(1219,1585320401456832537),(1220,96718677692073663508422681),(1221,17181941932),(1222,2039860),(1223,680090275124813844),(1224,136354475016279),(1225,127006479278144),(1226,34154847921514998585786385),(1227,1445673074249875476),(1228,1126004373065261210),(1229,1261089811427696662),(1230,140754468847806),(1231,16779165855),(1232,10330415389651463372805),(1233,62870636653085369849487502),(1234,37783101282028116039344153),(1235,9445854485755523760281),(1236,2213847997219260776468),(1237,756690507694252057),(1238,4612194982366663966780),(1239,137454121820307),(1240,117108659953811),(1241,16913473660),(1242,16711581748),(1243,235299515310100),(1244,11806479192865219412000),(1245,19647258394216945212899348),(1246,972895731307806868),(1247,11806479192864883712025),(1248,9445818464106941358256),(1249,186922681212953),(1250,72845455265533977341075592),(1252,1085494517682479270),(1253,196271215050812),(1254,120411020517574),(1255,123159664599136),(1256,118761685827731),(1257,17181917377),(1258,562996686692261913),(1260,1013428127148851393),(1261,9445872513900143747260),(1263,7969952822025031950489),(1265,626467786025566774630070681732),(1266,1013429776953188485),(1267,5030552625516973389041000359534712),(1269,138004749754540),(1270,896320791397974151),(1271,70126147164342885991891080),(1272,140753663148204),(1273,8412616116501197168692),(1274,9298185943824139755625),(1275,207263646523417),(1276,1878069771674361916),(1277,106115355779217),(1278,132506655146153),(1279,132506655170729),(1280,12987016787980630630425),(1281,68010121088617062100770900),(1282,16980517045),(1283,123314603042287727034376258),(1284,1585320401255530527),(1286,968373436358566035),(1287,7895909108658213396501),(1288,972895731106570441),(1289,65289853509024612403519621),(1290,1139547611097391305),(1291,9150553421901131186296),(1292,16174817452),(1293,1585329197751574560),(1294,16980385951),(1295,968379483134885918),(1296,7932996253789706584092),(1297,13134644792564009181252),(1298,103366241058964),(1299,17181941919),(1300,16980517023),(1301,16980517102),(1302,9224335917139552092294),(1303,16980517054),(1305,14020966716623856967712),(1306,208915598417979),(1308,17181917343),(1310,4464580457792821952520),(1311,2150098845719631791801134525636612),(1312,14647012049144898576388),(1313,1085494518957662409),(1314,792359005730277243153231101984),(1316,11806479192865621934111),(1317,15089828501747556081668),(1318,10330568530181138620424),(1319,76171551124778208997146814),(1320,1085495069048881318),(1321,968378385436033183),(1322,118761685672086),(1323,1071983720276877513),(1324,139104395993295),(1325,72845418376549429549342860),(1326,981902929958609095),(1327,1013429776953188487),(1328,9224444011777684455591),(1329,1085495069049110694),(1331,981902380337037398),(1332,15973769406),(1333,972895731106521223),(1334,1044962122311213191),(1335,16779165868),(1336,118211795796118),(1337,19647332235236435579551764),(1338,1139547058992291960),(1339,1135026966690889852),(1340,136905372786785),(1341,139104932954300),(1342,16980582590),(1347,25692072022796618007052313),(1348,968391031363379333),(1349,8560262142083443769477),(1350,8892375605650248040624),(1351,1080995317645164735),(1352,1153060608935772366),(1354,7969916788280344584325),(1355,118761685852295),(1356,1040450275608019076),(1357,1153060609002299549),(1361,621521164172125038321384218824),(1362,9445746394416597770400),(1363,14362673273),(1364,16644374615),(1365,15436415063),(1366,14362673255),(1367,16644751528),(1368,940904556003774102237438550069),(1369,1153040266292764879),(1371,1080989266169765993),(1372,7969916788280345002120),(1374,118761685434515),(1375,15436415097),(1376,92370185019513),(1377,1035937876733272169),(1378,16644882600),(1379,1080990365681393769),(1380,62870636653085369849487496),(1382,1080973873006977129),(1384,9187550532977523703905),(1385,13909353991666108211225),(1386,1121526065091354820),(1387,972895731307823254),(1388,1121515618656649288),(1389,959366237707739270),(1390,136903627808918),(1391,77380144848956865694474416),(1392,1126026915805282482),(1393,1585320400517308441),(1394,13134568226422340100169),(1396,1044962122311262409),(1397,140754267545831),(1398,140753663287486),(1400,1387155418836803613),(1402,8449581680390569533588),(1403,9445872513899807908013),(1404,16644251768),(1405,9445746394416597434513),(1406,136905372664009),(1407,1153058409308422345),(1408,972894631594926228),(1409,1040450275608510671),(1410,1585320400987365407),(1412,1153058409308528856),(1413,136904768757976),(1415,118761685926023),(1416,136903627808903),(1417,11363757346092111798297),(1420,130857387729065),(1422,1153058959668330702),(1423,1387144422915022868),(1424,70126220906298579530875015),(1427,77380144857966262831538351),(1428,8892402627796626940069),(1429,8449581680389965119635),(1431,8781695141207319584934),(1432,111225344864159680946511889),(1433,1135039063399170237),(1434,8486488680986473775304),(1435,111225344864159682557190192),(1436,1121524415823880407),(1437,1139523965959733272),(1438,9445818460806728720560),(1439,1585320401457127453),(1440,1062977070777794597),(1441,70126220906302428560302216),(1442,11806353092076257116189),(1443,9445818460806795878576),(1444,1585320400987086873),(1445,8486475169637500305608),(1446,120411020517526),(1447,14497276051),(1448,76473450452711899523522708),(1449,16980385985),(1450,616566985794377865346520776836),(1451,70126147096801536703266948),(1452,97867676246166),(1453,1035947774888738918),(1454,65289853518034010883276933),(1455,981901280825409620),(1456,348489191385925354324619846342153684394153),(1457,1153058409375604949),(1458,127008962560169),(1459,206716307120201),(1460,981897982155882520),(1461,138553499181212),(1462,1080990367828877417),(1463,127558852845743),(1464,8560068465856640852101),(1467,131957436235919),(1468,1153053460432142486),(1470,954848886466486293),(1471,13134550210373489336356),(1472,65289927286993155009855620),(1474,119687567288493311217205314),(1476,1085494519158989001),(1478,1031442526463664276),(1479,963883583378350217),(1480,1585329197751476241),(1481,1085494517078237350),(1482,118761685434439),(1484,7933032301282316247190),(1485,1585320400047841297),(1487,70126220951341722898841734),(1488,9187514494833447780552),(1489,1585320400316342304),(1492,136905372786917),(1493,2039872),(1494,119860593524904),(1495,9187491977934352736390),(1497,14905446628856040955950),(1498,756690507694350397),(1499,15089914069593136472110),(1500,11806353092076257017881),(1501,972895730300870809),(1502,1035941177416278183),(1503,8264952076524132671509),(1504,1878047777884643353),(1505,1035941177416278159),(1506,12544240880419003080729),(1507,1711436585125765173),(1508,8855247886883912065045),(1511,810746348211044404),(1513,139104396042409),(1515,15089819494548301324294),(1516,126454038732824),(1518,8855337974270226407476),(1519,5111761501465224958596606862622853),(1520,9335097462319832473769),(1521,77379554463061318019834007),(1522,1117016416471720056),(1523,9150598490336890331256),(1525,123708883837075),(1526,1531270603892400133),(1528,5111761501465225093730987721425028),(1529,139103724904655),(1531,574473699433001609407595872390),(1532,75566719199002082642485398),(1533,1062975419631083653),(1534,74959009189321346359238709),(1535,8080529676185585819798),(1537,1139547610426384585),(1538,1585329197751148561),(1540,118211795820703),(1541,1040450275608092804),(1542,3726625148993857298452),(1543,26296350424615404213313556),(1544,1878047778220187677),(1545,8560320698774204096645),(1546,11806425167262682431505),(1547,93098061459261193252405252),(1548,382835107532316694),(1549,11806425149670160703520),(1550,8560329705972452130985),(1552,138001461330070),(1553,981897982156275784),(1555,1139534414608859200),(1557,139104396050663),(1558,1139547610425917597),(1559,1139523969113981085),(1560,139102516789416),(1561,16711483416),(1562,1000352269977598010409617891360),(1565,9224453027219920642201),(1566,10330505479785952739345),(1567,140754468577468),(1568,10330469431197724491796),(1569,756690509506453525),(1570,136904701681871),(1571,15089945617330784911409),(1572,1026930677478531177),(1575,4464580457792821968916),(1576,8486529178192438960152),(1577,8412417925680926089244),(1578,1035953272043544681),(1579,124809201172684),(1580,1044962119156859049),(1581,37887379407770423859180202151822680196),(1582,6641530511650326749316),(1583,1153058409979486409),(1584,1139547059461750880),(1587,1040457422299799716),(1589,139102583947432),(1590,1139547059462455416),(1591,1139537711398584407),(1592,10330505479785952755729),(1593,4464621025926817783833),(1596,7674732831760427630725),(1597,756683909819277361),(1598,1076480171736342663),(1599,104464745939091),(1600,9150485859658302169097),(1601,10330505459994743455761),(1603,1080990367829262441),(1604,8449568167941815607444),(1605,70125667463443971597992071),(1606,981899631222128785),(1607,1062975420302393508),(1608,8449568166842304110745),(1610,8855473066865884733464),(1611,8412616123098266935360),(1613,8855473069064907989020),(1614,8486403099393105141824),(1615,8043730788922128744582),(1616,8486403077402872586264),(1617,8855464081656862548032),(1618,1085487370991116421),(1619,10330568511489306730504),(1621,1013428127752904905),(1622,1013428127752855750),(1623,132506722296001),(1624,1044958823038181577),(1626,9445746393866841956512),(1627,9335034403677772824780),(1628,8781690629361354981542),(1629,102769025226748319389351941),(1630,1589817399853654021),(1631,8707894644217054830756),(1632,1044962122311327951),(1634,126456723087424),(1635,126455917781044),(1636,126458870571104),(1638,972895726811005060),(1639,8855360501617366343785),(1640,968372886065676340),(1641,1387177409069359124),(1642,117659824758836),(1643,9445804946160092782790),(1645,36573843402994766265679903),(1647,139104396026044),(1648,69521536649080877033783430),(1649,1035942826683719814),(1650,9150666055327424184510),(1651,136898996650116),(1653,123709488275615),(1654,13134590746619634556996),(1655,118209446723743),(1656,11806425149670160539665),(1657,1035908187637710969),(1660,118211594469535),(1661,13134644792563942072388),(1663,72846304058987637320040653),(1665,1044961022799544429),(1666,5571461702991948750868),(1667,137455128600769),(1668,6641390863222466576413),(1669,9298280532616561696975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2510082,get4 s2510082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2510082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9c34f83e306a1 0x4240988bd70746 0x21c0688138810f 0x36c28184510d4a) (w 0x229443f895312e2 0x1eec37686630dc6 0x9c66880d30f82 0x1f1c5b386eb1176)) (q (w 0x1f443e780970f7e 0xae43dc8197136a 0x2d62043c8d50e42 0x21c3b1877f179e) (w 0x284384802719a2 0x26d43e887cb0f9e 0x1ee446a872103ee 0x1f1c04b87bf0572))) (q (q (w 0x13c44ac83a0804f 0x1f0425a83e6810f 0x17bc137808712a6 0x1f1c3df8319066e) (w 0x1a5c43f86a50c1e 0x176437686e30dd6 0x170c1bf83910fa6 0x164c5c9853b17a6)) (q (w 0xae40fb802713fa 0x1f4446a8721012e 0x31fc3de4027936a 0x1a6c416408799a2) (w 0x65c09c86570686 0x16b408185710406 0x83c62c8255055e 0x21c0f18b7100c6)))) (q (q (q (w 0xaac29a87bb0f96 0x198c34b89630f82 0x1b7459887090dda 0x23543908b670dd2) (w 0xae43dc89b50fa2 0x13bc4b38b190b1e 0x1efc28181f7004e 0x2fac2474087812e)) (q (w 0xa9c5b887bd1702 0x34243a28087066e 0x1f042ce82ab0a6a 0x1b74598870912c6) (w 0x1f4446a8b670dd2 0x163c15c87b9136a 0x9c27789671632 0x25c3df850303ee))) (q (q (w 0x28622a82ae810f 0xcdc62c8c1d1252 0x21c3e98be10bbe 0x9c2758b650a6a) (w 0x21cc4f9402783ee 0x21e4da87d117ba 0x25c043802719a9 0x9e4da87d103ee)) (q (w 0x21e10d893f1251 0x2f5a013c0270f35 0x1a6c09d81390212 0x25e32b83b90d52) (w 0x25a035c47100d5 0x25e5048ba3127a 0x331a030c0ef00c1 0x9e4da87d1004e))))) (q (q (q (q (w 0x5c2051c37f0bc5 0x2b2410d40a78a66 0x25e0cc8096816f 0x33613c853b02a9) (w 0x2f0a068c3c30f91 0x149c41b40d387e2 0x3be2128b6081af 0x61a023c0470765)) (q (w 0xc841514131865e 0xeca0aac9fb04e2 0x14744214171917e 0x5f62a485dc82f3) (w 0x61e44a86f50459 0xeb20ecc5d3107d 0x174443141dd8712 0x82615880268407))) (q (q (w 0x80210ac2b90f65 0x21a2114c12d024a 0x174c396422d8ba6 0x94e1c387cc8487) (w 0x2972138c0dd0d15 0x11a409289d1169a 0xb4e2e888168547 0x117a173c4c90771)) (q (w 0xdcc2c5432194ba 0x14c4275890309f6 0xb94440434383d6 0xe0e23e871e86a3) (w 0x2b521c4c3770f49 0x13ac490837707b6 0x2ea416087a50a62 0xe7e002802711f6)))) (q (q (q (w 0x1401388fb0f49 0xa54067888a8743 0x1a2445d8a008747 0x13bc3d1879f0746) (w 0x29b41d1c7b305e2 0x26bc10e82010066 0xb041cf83a10686 0x2b443008005004e)) (q (w 0x2ea4584853109d6 0xb0c38f82c10f6e 0x8ac1c1839f8582 0x8ae160839f09a2) (w 0x179462280c90019 0x32600284eb135e 0x80401983a30f6d 0x121c1a1821d0192))) (q (q (w 0x9c160822b025e 0xe7c5d484d1000a 0x179421d8ae08193 0x161c16081ea843b) (w 0x341b48ad51206 0xa2c0028c45043a 0x13ac0648a6d0402 0x117a064cba90a62)) (q (w 0xa2c21c82190552 0x32406382290402 0x2ea429884eb15a2 0xcdc2ed860a8193) (w 0x8662988b6f127e 0x87643b88fb105d 0x2b542c38219073d 0x1ce2115c0c906ea)))))) (q (q (q (q (q (w 0x23ec1c4421d843a 0x245c160871f0f6e 0x2ea429884eb0456 0xb0c00280270192) (w 0x16141198a7a8193 0x13ac37f821912fe 0x1e72064c0c90a62 0xaf406482198582)) (q (w 0x8ae23587a88193 0x1ea2050c5cd0141 0x8ae11582339616 0x23b2154c0c90a62) (w 0x2154584434385e2 0xe0e1f78bae86eb 0xc5f883bf0059 0x24dc62283830012))) (q (q (w 0x11fc23b853109d6 0xe260038bf08707 0x9c3ce83430f49 0x161c27c835b0e3e) (w 0x186c23b860b127e 0x144c152852f0712 0x11dc23f861b0706 0x13ac6228b6f0f52)) (q (w 0xaf44d983750a62 0x1ea2152c0050192 0x3241ba82a50902 0x324161815a8193) (w 0xb045d480050552 0x56e4cb8bb88193 0x1e62152c5291225 0xba2154c2f10362)))) (q (q (q (w 0x30ca174c65b110a 0x23cc47f43438582 0x1e921c1c2f106eb 0x25743d589a50956) (w 0x26341a180c90582 0x3541ba87aa8713 0xb04064874305f2 0xadc01383890686)) (q (w 0x1d34229874e86eb 0x11ac59c85dc8713 0x26cc31382c118d6 0x2ce4141439f86ea) (w 0x300c1cf83170f4e 0xb0406483751366 0x1eca141c2c10f66 0xaa43db43178582))) (q (q (w 0x1e743d187a705e6 0xb0406487ab0e3e 0x9c15e82c3062e 0x32345a142a9856e) (w 0x12c38384a3175a 0x190445d858286eb 0xdd4678804d0d2a 0x33c06a8743096a)) (q (w 0x6c43cf87af01b2 0x13647d87a505e2 0x160c1a28bc7188d 0x192445d86910dfa) (w 0xbc40d8868911b2 0x19f4174813886eb 0x2f1c10842e99496 0x1b043318885149a))))) (q (q (q (q (w 0x96c17485830d96 0x6c41a2898904b2 0x292c2c142e985e2 0x1a5432e88bb0272) (w 0x36402682e90d26 0x1e9423c837519a6 0xbcc3db88fb0ad6 0x1c7c3ce87a70362)) (q (w 0x3243d7879f0f56 0xaf416183170582 0xaa429e82b7004e 0xaa61608c2c809b) (w 0x2bfa174c56914f5 0x159450087a308de 0xb0430887a50e86 0x2eac0268027062e))) (q (q (w 0xaa615b83430552 0x11942188b031861 0xaa602682c10552 0x22ec49986a30f45) (w 0x15ac3d289090df6 0x1e743db81b111f6 0xc5c16080c90f56 0xd0c02682b7004e)) (q (w 0x289a026c2bd0552 0x1343d442a98c22 0x1ea2026c2c10506 0x127c00342838582) (w 0x30343d14317895e 0x26cc17880dd0f56 0x3240bf8c6b0f3a 0x18b415b802716c6)))) (q (q (q (w 0xaf402685370506 0x11fc16d40c98582 0x1d5c14180c9009a 0x1c7c02685370506) (w 0x132064c2c10586 0x2d7a026c0c914f2 0x2042064c4a50972 0x255a0bfc82118de)) (q (w 0x3b41504283856e 0x15c1ab42b7850e 0xed202bc14700c2 0x1861d9851518fa) (w 0x269a0a3c11d0401 0x167430642db87a2 0x209c57887528687 0x340078cb686eb))) (q (q (w 0x12b425480070016 0x51e0a38a98801f 0x51e0a381131531 0x1e921cfc03d11cd) (w 0x1d3a1d0c7a306be 0x2fac1aa43a3896e 0x279454543a7862e 0xefe17b89d4876b)) (q (w 0x10642068a5f193d 0xe3c01e83b287c7 0xe3e5da87b6807b 0x10e01d804300c1) (w 0x1e72030c23d0665 0x8bc0424333871e 0x122a042c0af0152 0x2fac24f822f8016))))))) (q (q (q (q (q (q (w 0x3411743e5895e 0xf9e0058c9e845f 0x8ba1fdcad90f4d 0x24ba22ac4a50972) (w 0x12cc11742e585ca 0x23ec411446f8942 0x11f620c822e88ef 0x121e09c80cf0d35)) (q (w 0x122e06e865b1879 0x25ca278c69b0271 0xf9227bc0d505f2 0x141623f861b154a) (w 0x186c3058aa30c19 0x2f8c3b3453188d6 0x14de42f87971566 0x34458e83bb0985))) (q (q (w 0x15b64fc88148a7b 0x1a9a2b8c35b19d9 0x10741638bf70006 0x1524241804d089e) (w 0x2aaa163c0e706da 0x12bc5d64483809a 0x11ac57d849f0b07 0x1c1c4bd86588b0f)) (q (w 0x1c1c4bd865e8b5b 0x178e24187a68bb7 0x3422f6c4311955 0x21ec26d45ef809a) (w 0x115c1f789148bf7 0xcb409186348c03 0x32bc5614123836e 0x1eda301c5190236)))) (q (q (q (w 0x319c2d2462790de 0x162c2c48213046e 0x173456082ae8c67 0x117c15e87b5064e) (w 0x2d044ad4635871a 0x32bc3248ab7199e 0x146422187ad0d72 0xaf43da85d90ba2)) (q (w 0x66460c463b81ba 0xee450d87b28ca3 0x133c2648caf0d82 0x110c4b287ad114a) (w 0x176432085d10a32 0x6644fb8109020a 0x1ebc3cf80dd0ca2 0x22ba267c2bd0f6a))) (q (q (w 0x1943834651867a 0x22ec0e88c050062 0xf6c31d86eb04e2 0x9c0a986ab06d6) (w 0x18d40b4816b0f66 0x48c3d280e30e3e 0x4ac18a87770562 0x17ac2688c09022e)) (q (w 0x1eb465787b281c7 0x136c2e885190b52 0x27dc65e894d0bb2 0xaf43da84cf01ba) (w 0x2eb208bc2090332 0x118c25a84a31422 0x45c3d281238862 0x38e07187610ca2))))) (q (q (q (q (w 0x10f438383070381 0x13143d984050c42 0x22ec19381991266 0xaf43da85d90dd6) (w 0x1e8c301833d115e 0x45e15e87b501c6 0x2eb425a89310f49 0xaec5ff80270e3e)) (q (w 0x6dc09582b11732 0x1b8c45281170ec2 0x1ed407186030bb2 0x38e3138327057a) (w 0xaec38f88f70411 0x38c3a1886f0f6e 0x171422740e3954e 0xaf407187b4822f))) (q (q (w 0x156c01787aa81c7 0x27642b4856b0696 0xfbc3d3894d05fa 0x174c06e82d90686) (w 0x12ac2e187a507ca 0xac4013860b0c1a 0x2d4c19387b7115e 0x188c15e87b5067a)) (q (w 0x38c3d481c50b4e 0x7ec4f5834a805f 0x9c4a787ab05c6 0x1b1c62183d51292) (w 0x17943d284c30f46 0x1edc23084690b86 0x13a4306871f0c16 0x1ea431182e10ace)))) (q (q (q (w 0x2a9c017874301c6 0x54e19382bd0f6a 0xf4455983011759 0x1e9c0a9862309ba) (w 0x1ed407187a90ba6 0x34145bc4153857a 0xaf43da818f064e 0xbc3a185a70c46)) (q (w 0x2a9a0b4c0e30f52 0xe2c4ec416b88c2 0x1e9c0b4811b158e 0xaf43da85d31886) (w 0xcf40dd802f0b4e 0x1ea40a981c70e3e 0x1a8c553411b81c6 0xaf43da811b0f4a))) (q (q (w 0x5a615e87b5157e 0xe940818b950f4d 0x198c3528c83194e 0x25ec20386ed0dd6) (w 0x5a43d18acd16ce 0x1d0c2d382bd0f6a 0x1c7c19e81bb005e 0x54c0e48707038e)) (q (w 0x1e940b580e30f52 0x1ea415e87b50236 0x21f455f402f81c6 0x1ecc15e87b5064e) (w 0x14e4597402f805e 0x46e2318aa681c7 0x8a419084390d55 0x2b0c0f98c4882a7)))))) (q (q (q (q (q (w 0x283440c86aa82d3 0x174c3d38391072a 0x9c02687b50f4a 0x2344b48a2482d7) (w 0x302c03d81e901f2 0x251424787a70f56 0x9c0b5843f0ba6 0x22941ce812f09a2)) (q (w 0xfdc63987b30dc6 0x6d445d81b109b6 0x176437586a50b5a 0x1343da802f0f3a) (w 0x9a405b408d86fe 0x1aac0398157138a 0xe441ca8819036a 0x3ec17d407387ee))) (q (q (w 0x1e94553839500e6 0xe74097808d1262 0x1a942d686e3114a 0x136c63987b306fe) (w 0x176437588bb0362 0x1343da802f0f3a 0x17c418687b680e7 0x1ed42ec86e3110a)) (q (w 0xc341c7408d809a 0x1ed40398c730f66 0x234017879d009a 0x1ecc3248897004e) (w 0x1d84039874318e6 0x1343da85d90dda 0x2aa039c02f0f3a 0x2894002897503da)))) (q (q (q (w 0x8fc01382dd0132 0x954171838f05e2 0x28cc17a81fd0cce 0x164c51587b7146a) (w 0x1e9c3d28391072a 0x5cc5a480970992 0xfdc1fc83ff00e6 0x31cc26d84d50f66)) (q (w 0x221435288bb0b5a 0x1b8c37586970cc6 0x1343da85d90dda 0xdfc09787af0f3e) (w 0xe74017879d0362 0x150c11d4073957e 0x9a42df85bd0156 0x1eb402687b4811b))) (q (q (w 0x2de23f8aa88133 0x2c045ae87930d55 0xec55c40f98862 0x2eb456b836701f2) (w 0x273421884631422 0x3f4013403b88c6 0x17ac19982f101f3 0x70c2c340fd8f3a)) (q (w 0x73c2568bac82af 0x166c593860882d7 0x6ee15e8282836f 0x30cc3db81c18f4a) (w 0x2c0458887f2838f 0x7b60e384650862 0x15820f9c4b51355 0x1c7c0f9802701fe))))) (q (q (q (q (w 0x11942188b0103da 0x1eb455687b7038e 0x1a6c4d041ed809a 0x2e14009863883e7) (w 0x261c0b0810d020e 0x1b0432381350276 0x35432289b70cb6 0x2d341c98bac8027)) (q (w 0x3cc07286ab023a 0x1e9c2398955004e 0xaf43ce87b70906 0x1eda072c0cb03da) (w 0x3ce072871f0376 0x135a083c12b15b9 0x57c12d831d02ee 0x1ecc4c48a49068a))) (q (q (w 0x2bf434886c10c8e 0x12445d08645136e 0x3ec3a184c116d6 0x4b456d86ab004e) (w 0x1343d7879f0176 0x1e740d880cb09a2 0x41c3b082bd01fa 0x3cc3d281ed0e3e)) (q (w 0x10c422c87b701ca 0x622079c0f30f4a 0x1c7a07ec18b02c6 0x178c07984650382) (w 0x221a072c7b701ca 0x1162079c4010ade 0x4642398abd00ae 0x1d843a187070e3e)))) (q (q (q (w 0x67c0d581b30362 0x15e15e879d031a 0x17945a680c30d55 0xec2768bad071a) (w 0x10c45c68a1106de 0x41e1e18b348187 0x321c50084030d41 0xaf43ce804d0f66)) (q (w 0x1c7c2f0810d8f46 0x11942d086ab0226 0x2342f386068227 0x15c08685db0c32) (w 0xfbc08184d11a16 0x1eac28f802307e2 0x1141bf811306ee 0x2eb456e843108ae))) (q (q (w 0x1e8c3d6835b020e 0x71c232834d0186 0x15e02681ed01ca 0x2b7402b811f0e3d) (w 0xa1c0134057838e 0x1eb402b8aac811b 0x35410f40c3809a 0x108450140e58346)) (q (w 0x44e2e88828821b 0x313a0b1c29f041d 0x15343da41779302 0xb540ba82108377) (w 0x26fc1a08c4104b2 0x57c33186970f1a 0x5d617b81a30cd2 0x9a0e0c1e5004d)))))))) (q (q (q (q (q (q (q (w 0xa8401340f781ee 0x4061478100838f 0x9a076c0ed004d 0xa7c01340ff81fe) (w 0x7b6159802683cb 0x9a0f0c1e1004d 0xa3c16741e983d2 0x7ae14781ea83f7)) (q (w 0xc4a0f7c28f03dd 0xc3c013423b851e 0x96e1478956847f 0x9a134c969004d) (w 0x2464013427193be 0xa1e50280268507 0x9a14fc30d004d 0x224c01342a1944a))) (q (q (w 0xace3a480268563 0x9a15dc28f16ad 0x241c01342cf9512 0xb761478bbe85b3) (w 0x2f22170c28f128d 0xa3c4f142f5851e 0xc1e609802685f7 0x2d52179c28f05e5)) (q (w 0xa3c637430d851e 0xc4e1478c5c861f 0x8d218ac889004d 0xa3c62d4235851e) (w 0x30614780c08643 0x1b62062c0c5004d 0x14013434d851e 0x29e14780a6800b)))) (q (q (q (w 0x9a1b5c28f0975 0xa3c35342b7856e 0x5fe147817e86ef 0x25ca013c163004d) (w 0xbf405241638ad2 0x13ac24c40a584ca 0x128c25a822e84cb 0x17041e78500851f)) (q (w 0x150430b43938af2 0x298428a43cf80da 0x33042ce85c30b92 0x243439d44018722) (w 0x217c1538114880f 0x13463584918ace 0x26cc25484998582 0x1e5c2ce88828977))) (q (q (w 0xdc413085568993 0x19403e83af0156 0x32c419883370396 0x454258822910de) (w 0x2ddc2068cb507de 0x1e5c264885f0a6e 0x18540a2856708d2 0x45625d88790952)) (q (w 0x1724130c1bb122d 0xdb457a853f0977 0x129c23a81150bd6 0xedc10585568993) (w 0x2145098c79070e 0x21942b883ae8417 0x21d410583cf07e2 0x165438b420b90b6))))) (q (q (q (q (w 0x1a5c36787b50416 0xa142fa86fd0dee 0x216c2b584a708ea 0x1fac3ae82f710ea) (w 0x27e434885948417 0x1c5c3f5875d05ee 0x1ed41e78284899f 0x272c67643cf88ea)) (q (w 0x113a26bc2f70ad6 0xebc27183ef111e 0x219414284d706b6 0x11d410584cf079e) (w 0x1d74264885b10ea 0x1e3a105c1150fd6 0x26e42d84cf0136 0x26c1058427099d))) (q (q (w 0x45443a84c910b6 0x27e43488cf08137 0x26e255809a8417 0x188c25383010fad) (w 0x17cc17c82088603 0x219467686d10df2 0x15ac1ad83270686 0x12ac42d83010eba)) (q (w 0x45c4e943018c46 0x11d431188750602 0x26e26481150136 0x284c1d7805b0401) (w 0x182180c88f07de 0xdbc2d1808303de 0x145c19c81170c1a 0x13a416081cb0502)))) (q (q (q (w 0x17bc11784ab081a 0x11d44c682bd094e 0x135c3a140618c36 0x1ecc3d687ab0f3a) (w 0x10d4180408386b6 0x8ec0308083089e 0x103425582bd131a 0x186c16085ef045e)) (q (w 0x13242c4809b009a 0x4542f58475094e 0x17ac199864480c3 0x40c041c1330cb6) (w 0x93405582af0096 0x2ddc54785a50496 0x15ac44d409b96fa 0x1ecc19987ab0f3a))) (q (q (w 0xb0404d860d0632 0x13429e85c7131a 0x13a40c683dd0776 0x17ac2f784c30832) (w 0x11f204dc47f0c36 0x12c04141ef881a 0x40c093839b075e 0x16941268a5316b2)) (q (w 0xf540e583390c1a 0x130c04d818d0776 0x17ac29e85c709d2 0x17bc0f782c1009a) (w 0x186c23f898d16fa 0x101c08a80610107 0x1eac105870680c3 0x8644c682f10f66)))))) (q (q (q (q (q (w 0xb0403085050386 0x1863da8115080e 0x1dd41c585c91959 0x6b412e89428137) (w 0x49e1ef8c8e822b 0x7a407f8031089e 0x183a0d6c3151012 0x11742ce8cb9055a)) (q (w 0x7a61c584570b8a 0x333430785071515 0x171422e8705055a 0x82e1c584570872) (w 0x86621884631421 0x9d2125c59d19c9 0x1234393424d86de 0x10c4655800c84eb))) (q (q (w 0x8ba140c4a70936 0x129c24d84311956 0xeb42a981e6855b 0x2c003835506a6) (w 0xa0415684250bda 0xa06234849b094e 0x1472156c5e50c0d 0x2fcc613430188a6)) (q (w 0x1f844968a228687 0xdbc498800486df 0x21fc45283430fda 0x9fc29685d90dc6) (w 0x1343f587d909a2 0x1fb448287e08687 0xd0c3ed84a9056a 0x8a42ec86e3110a)))) (q (q (q (w 0x134413f852d0a96 0x1fac4c9809b0fb2 0xd0c457427f809a 0x1c8a04dc9930136) (w 0x1f6c47c88a104fe 0x239204dc79d0136 0xc0213fc38b0a82 0x151427c43438d8e)) (q (w 0x24221b7c3690af2 0x78428043cf91e6 0x32941db43d58a9a 0x91c2dc43dd8a8a) (w 0x3c46444247933a 0xedc2a48aae87bf 0x39c20e8c9106da 0x1ed2203c47b0862))) (q (q (w 0xf44260440d845a 0x113e2a487b48833 0x10cc20383e30831 0xf4c2c543e381ce) (w 0xb3445581df0d5e 0x10cc2e4836d03ae 0xb1c3da447d880e 0x11f421883e301e2)) (q (w 0xf8e1f4800681e3 0x103c1f480a70459 0x39c21983d107ce 0x29e0788431080e) (w 0xf9a078c2f90c89 0x22ac1d983d307d2 0x172423d836d0a9a 0x101c073841d0866))))) (q (q (q (q (w 0xaec49183e288fb 0x2aba1f1c5c90766 0x29c1f185490862 0x101c20e847b06da) (w 0x29e23e80e70866 0xfa41d985330819 0x3dc1e882c707ce 0x1074203847d014e)) (q (w 0x39c1b684330862 0x1a3411740a788f6 0xdb424d84a714be 0x3d4073820100ba) (w 0x2c8207bc47b014e 0x11ec46242c78a66 0x174163822d07c7 0x3d40738201080f))) (q (q (w 0x10361b680a708f6 0xb24166863101a1 0x153416f8c910832 0x3dc1f1805d058e) (w 0x11ec07a80e70402 0xb1e1b680a707be 0x3c40ca84cd113d 0x213c3ae88790ef6)) (q (w 0x5040c182c3032b 0x8bc24a88710196 0xfa4022804108de 0x3dc1f18af504e2) (w 0x11ec07a80e70402 0xfdc206836d07be 0xeca07bc0a707a2 0x103402e80f7089e)))) (q (q (q (w 0x11ec07a80e70402 0x3de163836d014e 0xb1c07b844f076d 0x39c100805d081a) (w 0x29c23d80f506da 0xeb402e835481ef 0x1bc1864141876e 0xd5440483590766)) (q (w 0x3d41b6827101ce 0x3dc2a2847b014e 0x65418c818a8307 0x1ed416487eb0f16) (w 0xb0c427875d10f2 0xe34022804110e2 0x2c1d984950942 0xf7c138818300ba))) (q (q (w 0xf441fb8af50196 0x15140a0840f084a 0x39c23d80a701ea 0x101a020c0f706da) (w 0x106020836d08f6 0xecc260806f05f5 0x1041aa83c706b2 0x15140a083d1084a)) (q (w 0x9c41ef80f501ee 0xdb4073847b014e 0x315c2bb80488083 0x23dc39640498982) (w 0x181a02ec74f1086 0x32fa053c5b30b6a 0x7c03880a7040e 0x124219849315ea))))))) (q (q (q (q (q (q (w 0xf442128429081e 0x1041b683b3075a 0x2fc57040a78a8a 0x2fe219849315ea) (w 0xe6c63383d70982 0x17443aa40e796d6 0x10447b8bd881eb 0x12cc250804881ef)) (q (w 0x153c0a0c7810a8a 0x13441c580f501ee 0x15dc466822c81ef 0xdb42e980f700ba) (w 0x273a02ec0a70082 0x39c05340f78952 0x1db2073c05d01ee 0xd0418c8a3f0316))) (q (q (w 0x3ba0c1c7f51076 0x60c3ee80ef8c5e 0x4cc0b0807700ea 0x2cac05e80bb0342) (w 0x93403683550e1e 0x198432386910f4e 0x94c1f889b70c8a 0x1d3c4218a6705f2)) (q (w 0x1514020836d141e 0x1d04025849b084a 0x2bd400f807080eb 0x3bc274836b0392) (w 0x10942a2804106da 0x1d203bc62f0e82 0x129c02e80f70ba6 0x2bd203ac0a701ce)))) (q (q (q (w 0xdb4034801f06d6 0x1e418c890e81df 0x229c0d382570682 0x1a4438f806d0e02) (w 0x1c8c4db86450c8e 0x94c1f882f900ee 0x1cd438c80cb07c2 0x2ec00686870e7a)) (q (w 0xd5403a8b2b017a 0x1d0424d84a701de 0x1041b680f701ce 0x1b602e80a70a8a) (w 0x332203ac20503d5 0x1b414080a70716 0x13dc3ae405d80ba 0x16d449d873b10f2))) (q (q (w 0xac1db85010ad2 0x1514020836d003e 0x23dc3ae406d971a 0x158403cc73b10f2) (w 0x5045c6804100da 0xe6a036c05d0502 0x242205dc3bb07ae 0x19242dd86fd0ad2)) (q (w 0x1fac0f5829b040a 0x2dac1f780771652 0x2fdc1cd83a901de 0x1b4053854506da) (w 0x7443ae80410e76 0x12205ec05d10f2 0x2f41c38285017e 0x17405380bb0a8a))))) (q (q (q (q (w 0x1d42dd40bb80da 0xac1f78bf71652 0x15dc63682f30d5e 0xdb405d84a116a2) (w 0x10439d80a70a8a 0xae036805d1082 0x16fc2b482551285 0x1dc3f581a30c3e)) (q (w 0x21e41d48b6b07de 0x206c2808bf70736 0x1cec3ae802b18ce 0x29c2a2804106da) (w 0x317a015c06d00ba 0x18942db405d8c5a 0xfbc02e8b6b0aee 0x1345fb839b0752))) (q (q (w 0xdb4053806d0056 0x1d04260402b8a8a 0xddc2e4805f06de 0xd340608af516a2) (w 0x1041b6802b0006 0x103c1f9402b8a8a 0x10d41f382bb06ae 0x77202ec54506da)) (q (w 0x1c2036c00b081e 0xeb44858429040e 0x3ac1aa83590766 0x1b4020805d15ea) (w 0x151401584b50946 0x3bc1ee405d86da 0xdb401584a300ba 0xc1c1e0402b8a8a)))) (q (q (q (w 0x128c2e483e700da 0x151407c84b515ea 0x1761b6802b062a 0xf041d684250091) (w 0xc542a28355077a 0x12602e836d0056 0x176036841b007d 0x1b618385c90561)) (q (w 0x1b41b6805d0091 0x1402024c5450056 0x151457a805d83ca 0x124219836d0056) (w 0x1c42d9860680e3 0x1b41e3803f0926 0xdb401583150a8a 0x16d402e40718092))) (q (q (w 0xf1c01f8af500e2 0xac18a854500da 0xae024843306da 0xfe21a843307cd) (w 0x12613c86210605 0x173a022c04513d9 0xdb4435405d811a 0x233c11d899880db)) (q (w 0x179425184951432 0x27fc1164071866e 0xaa03ac02b08c6 0x29a203ac0750236) (w 0x319c46340778b32 0x11e423180751082 0x7843da408d8056 0x1d40158479011a)))))) (q (q (q (q (q (w 0x13e42e189d2814f 0x1514310836d0af6 0x130402487b48177 0x2cf413c87b48093) (w 0x1c402484b50fae 0x11d42a286210176 0x11e403a806d014e 0x1a140fe40498056)) (q (w 0x1b0426584c709b6 0x6c448d891d0d22 0x744024832905e2 0x22640368879011a) (w 0x213c403843f073a 0x11e403a884108ea 0xae053802b08c6 0x213c024c4ab0eb9))) (q (q (w 0x1cec3f581b10346 0x12ac427406d8082 0x2bd411a812680e3 0x6b40b780a904ee) (w 0xdb40018065003a 0x11d40368c61031a 0x23c015849b03de 0x68438b884f050a)) (q (w 0x1c43ae818f0ef6 0x2caa00ec0410e76 0x21402d820111a6 0x129c142808f003a) (w 0x63c0d0877b0e2e 0x126c0f780710eba 0x1cec015884f08ea 0x2caa00ec18d0082)))) (q (q (q (w 0x5544f3405b81d6 0xac1478411011e 0x6bc38b806d031a 0x6943ae81990ef6) (w 0x196020873b003a 0x1b40c68155015d 0x1d74147808f0822 0x6bc38b802b034a)) (q (w 0x1cec00e81990ef6 0x268c09840758082 0x10440478075014a 0x194075814f051e) (w 0x69438b877b0eba 0x1b400e81af0332 0x10439d802b031a 0x19627588c6803b))) (q (q (w 0xeac420806d922e 0xdb4075805b171a 0x98202dc02b096e 0xdb45c6884100ca) (w 0x1e42032c02b096e 0xeec02d806501f6 0x1e3a02dc02b051e 0x21d4020873b180a)) (q (w 0x4ec33186cb0056 0x1d7406a804b003a 0x196020873b00b6 0x19603281ed0f69) (w 0x2bd203ac01f0f21 0x1d425384a90976 0x213c015847506da 0x12c0c3407580ca))))) (q (q (q (q (w 0x12a443c80410e76 0x1d418a805b0eba 0x194427847506da 0x3b4100405b8f1e) (w 0x1960158b8d059e 0x202203ac1bb0765 0x9c07f844d008e 0x2ccc11881c7056e)) (q (w 0x2022013c3db0b16 0xadc07f844d1916 0x9c2fe8c6d038e 0x7841ea81d70b96) (w 0x16c015836d0a9a 0x6ec1db40278f6a 0x213c23a849b03de 0x11e02d802b06da))) (q (q (w 0x2161d789cd0831 0x2fec31983470c1d 0x124c06883130c62 0xedc1e884190da6) (w 0xdb45c684630716 0x9c02d802b0082 0x153402384d116d6 0x4e0798012811b)) (q (w 0x2104231808d0109 0x21d41b687b50026 0x10439d88070056 0x9c02d801d10da) (w 0x57443c804709a2 0xdb42a6806c8027 0x86442087b50056 0x763ae828f096a)))) (q (q (q (w 0x72009c02b0026 0x21e4015801305f2 0xbcc4634013804e 0x4c020873b004e) (w 0x31b41c28074803b 0x4c02d836d08c6 0x4c00e88408027 0x7600287ac8027)) (q (w 0x31240b48cff1759 0x2c0c55f40279586 0x1060f3843108c2 0x2a9a023c61f15d9) (w 0x9c56640418082 0x174c45087a6804f 0xd14111890880b7 0x16c0fd406d85e2))) (q (q (w 0x1e9a03ac5d7005e 0x17a2013c5d3004e 0x9a415082a70382 0x49409680910d56) (w 0x1664039845f07ea 0x2eb401387b3082e 0x10c425a84a318e6 0x1d42e987a701f2)) (q (w 0x16c38f802f0f3a 0x1ce3d180410f52 0x1ea425180270989 0x1cc38384050082) (w 0xbc3ce81b10f46 0x1043d4805b0e3e 0x1ce2e987a70246 0xbc03983330be1))))))))) (q (q (q (q (q (q (q (q (w 0x179401340738bd6 0x1eb418c8a4f0d46 0xbc2e8879d0f16 0x1043d485d70bb2) (w 0x23bc2f585d30f4e 0x1aaa03ac0730dee 0x29ac1c5881913a2 0x9a042c43108c6)) (q (w 0x146420080850946 0x1d0c2e887ad0bb2 0x1cc37b88ef00ea 0x30c2013c5d30f4e) (w 0x31cc3d94073839e 0x1e8c01387b700e6 0xbc3ce80410f52 0x10402d871e8083))) (q (q (w 0x16e017879c8083 0xec03ac4a114b9 0x10401387b70966 0x11ba013c5d30f4e) (w 0x10c403986110c02 0xee01387b508ca 0x8cc47c82a70a61 0x15c3d4828108ca)) (q (w 0x2ab401387b50076 0x9c3da804d0f5a 0xb8c440823e804f 0x1062e887b48077) (w 0x2f0202bc0dd1879 0x120c3da407385e2 0x192458940858ba6 0x2965b3808d8dda)))) (q (q (q (w 0xa8a053c12b08b9 0xe7c1d686ab06d2 0x11a418581ef076a 0xe2c29984eb092e) (w 0x842cb842e8153 0xecc64683eb194a 0xe7a010c3711516 0x84355803d18fa)) (q (w 0x295c29984eb13a2 0x12010c0a90716 0xc64672403d84b6 0x2ee02684d1182a) (w 0x158a05ec46b1669 0x46403540bf8442 0x6ac38f87070e86 0x1e92035c1b10366))) (q (q (w 0xb12060c02705ae 0x1e9427a87a70686 0x14343d340e7804e 0xb6c0688085175a) (w 0x1d0c24080e70c36 0x14345d640eb809a 0x13430d80d109fa 0xf0c05e40ed88d6)) (q (w 0xefc18040bd809a 0x1e743a180ed0f4e 0x3b601387a5057a 0x1e9c18086c71319) (w 0x3ac38f80ed09ea 0x3ae3a180270f4a 0xeec58e804d0a11 0x13401385eb0986))))) (q (q (q (q (w 0xa9c3b340ed817a 0x3c298879701df 0x2f42ee80ed0f6e 0x138427182bd0f3a) (w 0x1343d68aad0f66 0xc04199894e81db 0x39c3d38c6b1886 0xaf407580ed09ea)) (q (w 0x39e3a180270f4a 0x1e943a182f7129d 0x310a075c05b004e 0x1d0c36380eb11aa) (w 0x1c7a075c0270f4a 0x6340d1850d08da 0x2fcc18c8ac30ac6 0x174c3d385670c2a))) (q (q (w 0x1edc256849d175a 0x1d0c07387b501d6 0x17fc2c2833681cf 0xb8c2b385df0c2a) (w 0x1edc017879d01ce 0x4fc28640e781d6 0x11b43cb86150ece 0x143430d8ac481d7)) (q (w 0x11b4257849f175a 0x39c04287a7037e 0x2eb404287a70bf2 0x3b607384af093e) (w 0x12c43db803d0e3d 0x2afc01387a5067a 0x263407380ed0f6a 0xcf4076871f04b6)))) (q (q (q (w 0x12c43db80270f4a 0x258201ec05b01ce 0x176422081d10a32 0x192447786b30526) (w 0x1eb437e86f709d6 0x1e9417885d10be2 0x17ac06187b5004e 0xbc3ce803d0f52)) (q (w 0x762e8801c81cf 0x17ac06187b501ce 0x2802073c03d0f52 0x163c38f85ab12d6) (w 0x187464382c50ad2 0x743da804d14f6 0xacc11f87b30806 0x1edc01e87a90f46))) (q (q (w 0x3b6017879d01ce 0x34425e83bb1521 0x9c02685a701e7 0x166c12340f78c22) (w 0x150c4ed85770506 0xf430880f70f66 0x3b407387b70bbe 0x3b400e87b481db)) (q (w 0x3de18c8a2e81db 0x1a442018b450f66 0xbbc2b286b109b6 0x9c3d281ab01be) (w 0x62207cc02f0f3a 0x1d8404781190672 0x1c1c0c6819f0e3e 0x1e745cd84db1402)))))) (q (q (q (q (q (w 0xba207dc403005e 0x163c12785ab060a 0x13453e861d190e 0x23bc36e8b670f6a) (w 0x100c07d86c30d8a 0x12e45d681cf0f66 0x3b407c8743094a 0x1edc3d1803d0f52)) (q (w 0x1e9407383010f4e 0x8455f403d804e 0xf4238811f169a 0x8601384bf18d6) (w 0x1e943a188df0181 0x1344010801d004e 0x67c03587608043 0x2e2422a87b680d7))) (q (q (w 0x14643d683cb0802 0x23bc2ec85d1003a 0x8401e86c10d86 0x1edc12d871e8183) (w 0x3304105845508e2 0x13ac29984df1712 0x1e942e8801d0f5a 0x136c1fb803d004e)) (q (w 0xcf401e806b0182 0x5f200ecaa70042 0x30c308845307f6 0x9c3d2801d0f6a) (w 0x7602d803d073a 0x2dc010c5490465 0x1ea42e987b5007a 0x2a455f406b803a)))) (q (q (q (w 0x743d4806b0f4e 0x843da40a9807a 0x1ac3d384690152 0x7601e801d0f52) (w 0x47c03385550d55 0x1642010c1bf08e2 0x2eb2010c021023a 0x1c1c0a381e9152a)) (q (w 0x1d844e687b3033a 0xf61c584711776 0x51c238811f00cd 0x1ed455f827308e2) (w 0x102426240678586 0x1ae00e87b3156e 0x1ac054c273157d 0x6f438382c30f6a))) (q (q (w 0x843d48067031a 0x19e50a80c28043 0x1a3a035c0a90f6a 0x127c5d68a5d0b32) (w 0x1ea4234861f095e 0x5b4030406b80d6 0x143c2ab85d70a0a 0x127c1f28a5d03d2)) (q (w 0x8400e8027095e 0x186234802f00d6 0x15ac2d886db0f69 0x3443db851b0c36) (w 0x31ec24b849d0f5a 0x1841fb842703de 0x1ac3d9801d0f56 0x1312030c02f0f3a))))) (q (q (q (q (w 0x6c4035801d156e 0x1843d4802f0f3a 0x2de1fb80210e3e 0x29f430e83eb151d) (w 0x1ed2060c04d0186 0x1ea403580c1016e 0x3bc54840b780c2 0xfec3088a7d0c3a)) (q (w 0xe74228804d0186 0x30603087a900d6 0x9c0f4855706f9 0x39e1c283bb003a) (w 0x86c15081c102a5 0x199c5db82d1018a 0x9643b08a090772 0x1c1c04780910116))) (q (q (w 0xfd405f85631772 0x92c2ce83190176 0x1e7c3d780410f5a 0x286c3768697016e) (w 0x2adc2ec86eb1176 0x1ecc06087b5003a 0x1843d481b100d6 0x8438f802f0f3a)) (q (w 0xe141f083c30776 0x176437686490076 0x3043da801d156e 0x1c7c03580270f4a) (w 0x8603584550042 0x176437188851209 0xbc01087b6805f 0x1eac06087b5156e)))) (q (q (q (w 0x8603587b3003a 0x1eac55b851b0131 0x1e92017c7b3003a 0x1eac3d18027128a) (w 0x1e5201dc8a5003a 0xec371406181c2 0x1e8c294803b8bb2 0x1ae00e87ab0042)) (q (w 0x100c0d889270d7d 0x1eac15e879d0742 0x1ed400e82c50e3e 0x1e9401087a300d6) (w 0x1342ac822b004e 0x1ed4010801d0b4e 0x186c0ab409180d6 0x1e243db86990e0e))) (q (q (w 0x9c1d087a308d6 0x1342ac87ad0f56 0x1e74010801d0b4e 0x2de03587b5057a) (w 0xc9432d86c1012d 0x11cc154871f0ec2 0x2dc3d480c30dfe 0x1ed402685590122)) (q (w 0x1e7c3d785a700d6 0x841d087a30f4a 0x1ae00e87ab004e 0x30c0e784b9185d) (w 0x4da048c06b0f66 0xe8404887b51892 0x1e94010801d0f56 0x147c04c4091804e))))))) (q (q (q (q (q (q (w 0x1e8c00e87ab1892 0x18b437385828133 0x8405e806b0f66 0x2de04887a908d6) (w 0x1e8c3d283250915 0x743d580270742 0x2dc0df871f131a 0x1ecc31681570e0e)) (q (w 0x8404887a900d6 0xe8422040418082 0x1b8c452801d0f56 0x1eb402687b50bb2) (w 0x9c3d280990082 0x27c1a240218042 0xec3da4041813a 0x86010805a8077))) (q (q (w 0x8601080850f4d 0x84013801d0105 0x1ae161871f057a 0x9c03584990f6d) (w 0x13430880f280d7 0x843d480270186 0x37c162406b80d6 0x9c3d280839886)) (q (w 0x25da048c0210e86 0xccc4d6409d8356 0x1ea423587890f6e 0xe842ac8091013a) (w 0x1ecc017806b0f46 0x9c3d2801d0f56 0x2143d380210e86 0x1ae15e879d009a)))) (q (q (q (w 0x1e9419984471319 0x9c1d082bd0042 0x2f40b5801d0f56 0x20c03580850f4e) (w 0x843a180270f4a 0x1d8407c829e8107 0x2dfc11385751412 0xffc36886c115ca)) (q (w 0x25c445886b5114a 0x6ac2f583810122 0x26404187a90186 0x1e943cf87a30742) (w 0x1e740108743004e 0x1eac02687ad057a 0x20e03585a7003a 0x20c03381ff0f51))) (q (q (w 0x19e03580850f4e 0x1ed404280a90f4d 0x19c01d406b80ce 0x2b1201dc06b0132) (w 0x1e8c16b803d00ce 0x1bac20188a51176 0x6ac2ec84c50dc6 0x843a180270f4a)) (q (w 0x19c3da80850f4e 0xf601d802f0f66 0x1eac3db838f11fd 0xec3d98021003a) (w 0x1e9c1f580e680d7 0x3c01d8067010a 0x1ecc0358797093a 0x1e9c01e87a908d2))))) (q (q (q (q (w 0x17643718885010a 0xec01780670f6a 0x1274075800e8107 0x1c7c442806b0f66) (w 0x176437188a50892 0xec01780670f6a 0x843a180830f46 0x9c3d2801d0f56)) (q (w 0x2143d3803d0f52 0x3e24e800e803b 0xb2c00ec01d00b5 0x1f5c0268b5a8043) (w 0xbe18788b4804f 0x213443b81b11371 0x7201dc7e90e72 0x7c4de403d83be))) (q (q (w 0x16e2a3801c803f 0x19e398852b0e51 0x72035c2f113f1 0x1b8c035808383da) (w 0x176419387230e62 0x1b1c4d18718810b 0xdfc02583a507ee 0x77c155820f04a2)) (q (w 0x7dc29a8b1916ca 0xcfc12a801d1172 0x66c34b86a50e02 0x158c37686eb031a) (w 0x1c6c2e9872d0bb2 0x1417884eb0a06 0x1cbc11488f88123 0xd0400e8911056a)))) (q (q (q (w 0xbc42d383390632 0x23c41938723000a 0xce419b80910e56 0x21418c83270e46) (w 0x22745c789ee800b 0x14d45b281df03ae 0x1cac002801d03ee 0xc6404284eb0122)) (q (w 0xcdc19c83270e46 0x174c45c400597b2 0x238c64a852d09d6 0x162d380050a42) (w 0x90a042c9ff0039 0x7dc5c987290716 0x214398871f0a56 0x246002873917b2))) (q (q (w 0x26626a893d0d99 0x7204ec1f70039 0x336c397809f8a96 0x2445ec808305e2) (w 0xce438d80050e72 0x1619387230632 0x1112048c38b1959 0x192447586fd1562)) (q (w 0xbc406e82950d12 0x2de160801c8153 0x7205dcb190039 0x154c00e40bd8a76) (w 0x3060fc801c817f 0x72061c1e10039 0x64438840c59156 0x37e0d4876f0ea2)))))) (q (q (q (q (q (w 0x72070c01310b5 0xb3400e40e78572 0x33042e18d0681d7 0x14ec1e987a101db) (w 0xab413387f7019a 0x33600e85930c42 0x33441a804d1321 0x3be17881ec819b)) (q (w 0x158c0cb82bf0e5d 0x29a43b7831901de 0x9fc409852b133e 0x170c4ff88450b26) (w 0x1f7c5e9885113fa 0x273c026884f019a 0x33600e804d109e 0x2bda03ac4b300e9))) (q (q (w 0x28e43b640ef8afe 0xc2410d40f3832e 0x15f42cd84ed007e 0x14b4432403f8e4a) (w 0x64c38d40f98a46 0x8e438c40fb8346 0x65c39740fb81f6 0x1cea07fc9110ede)) (q (w 0x7208cc77b032e 0x68c39d411b83ea 0x281c2b9411d8eba 0x67c1768bb70cce) (w 0x32625b80c8823f 0x72091c5471151 0x154400e4127841e 0x337c01f88c28263)))) (q (q (q (w 0x3bc19182ff133a 0x80431583c10bbe 0x4f422d403f8dc2 0xd541a98467137a) (w 0x3ac3eb40ef86ae 0xf0407786f10ba6 0x9a075c3bd078e 0xf041e385d30baa)) (q (w 0x12dc0804027877a 0x1894098893a81df 0x1b8414382008203 0x804091801c8263) (w 0xcd2091c35306b2 0xbbc19a413381aa 0x17643768649052a 0x202409186ad0a56))) (q (q (w 0x9c37882010202 0x4c4099803f0dae 0x1b841e080eb0e4e 0x118c07789bc807f) (w 0x1bc4098803f1846 0x1b841a980eb004e 0x9e1de83c70782 0x20241ac8a4319e5)) (q (w 0x9c65b8201142a 0x1b841e083bd078e 0xf1c1de83c11846 0xfe1af8324804f) (w 0x10f2075c28119c1 0x13452740ef8c3e 0x48e29581588203 0x3392098c34f06c5))))) (q (q (q (q (w 0x6c40ad404d809a 0x36e06d8bec8267 0x7209bc26b0039 0x9bc00e413d84da) (w 0x50613c801c827f 0x720a3c5350039 0x150400e41538a9a 0x55e13d801c82ab)) (q (w 0x720acc2630039 0x18c00e406f80de 0x16602c801c80c7 0x7202fc05f0039) (w 0x83400e415b857e 0x5a60f8801c82bb 0x720b5c1e30039 0x274289401d80d2))) (q (q (w 0xd642e8878500d3 0xd5435e8201017e 0x5be08d86d682db 0x1e1404e80bd14c5) (w 0x5f61ac82010ba2 0x5f60be8ce71011 0x60e10080bd0539 0x61e04e80bd024d)) (q (w 0x12144fa88730655 0x5e426f854e831f 0x164c0714191831e 0x644400834902f2) (w 0x19bc60b418f831e 0x229406d83608323 0x64e37586a50dc6 0x1f409e80630161)))) (q (q (q (w 0x176404e818e832b 0x2c7c43388d90dc6 0x2520cdc0d50ba2 0xe541aa8189032a) (w 0x33e427383ef09ca 0x182c307808708b2 0x1734145833b0202 0xce41578c210b96)) (q (w 0x56410d4095813a 0xdc45ef4101827e 0xeec53a415982d6 0x15e41b98500833b) (w 0x2c401c80ac8343 0x2b607387ea8073 0x2da200dc01b03b5 0xa5a0d1c49b094e))) (q (q (w 0x95409341a5819e 0x13ac0b58682834f 0xe2c0b841a9828e 0x213c664817182aa) (w 0x7a010c8130042 0x24c0be401f8046 0x6140c4814f02a2 0x2740a3814c8047)) (q (w 0x213401588128127 0x211c46485210a4a 0xa0c1e881b682a3 0x6162ef857d187e) (w 0xe64538848f08b9 0x166455985be8357 0xd24015832a835b 0x2c006817c835f)))))))) (q (q (q (q (q (q (w 0x12b424e8007800e 0x365a987da8017 0x16c2bd813f0b81 0x29742cc8cd68367) (w 0x6de257849f14ee 0x9120ddc0bf0789 0x6f62c98a8d1272 0x179c2cf81370435)) (q (w 0x4de305860d0696 0x157c30683ef1695 0x1a0dfc43108c2 0x1184373849b094e) (w 0x161401e84fa8383 0x100c0cf84c4838f 0x1f8c43188170ee6 0x2db461d85d1108e))) (q (q (w 0x7262eb86310bbe 0x211c43180b5102d 0x2db40e4818d0ba2 0x72619c8bf8816b) (w 0x20a43998bc510a5 0x30d20ebc5d1102e 0x1dca0edca3f0c7e 0x205c4148733012e)) (q (w 0x198c45d85d10ffa 0x2db42ec86ed0dd6 0x1d940cc811083bb 0x313a088c7db0e46) (w 0x1f7c39782dd01fe 0x40c09581dd104a 0x77466441df96da 0x177c0ef81c903c3)))) (q (q (q (w 0x6aa0efc5d70c62 0x11742e683ef008a 0x78419c8459133e 0x6ae2eb848f0bbe) (w 0x209439782dd189d 0x6ac081812b03ba 0x11442ae81df031a 0x2d42eb863116da)) (q (w 0x204404b8822816b 0x2d411641ab8fea 0x17443b940b58106 0x292418e809883bf) (w 0x7865d1898900da 0x78e19c812b16f1 0x11442ae8cc903ba 0x2d6116815b016a))) (q (q (w 0x153a0eecc470771 0x2ffc00341e58286 0x12e43aa41e79732 0x73c08380070ba2) (w 0xe2454d876c83d7 0x15740f5872d0356 0x22ec37686630ba6 0x2bc430985d90dd6)) (q (w 0x19242eb848f016a 0x6ae0ad85d90dda 0x73c0838185000d 0x2d40d5822d0c26) (w 0x7940ad85d7091e 0xc444f841858106 0x73c00383d10366 0x315428c861319be))))) (q (q (q (q (w 0x79647d8bd88357 0x2042083c1070355 0xc0408388390a4a 0x123c04181e50656) (w 0x2d40ad81850bae 0xfe426940b58226 0x332405a8cc4820f 0x3ec2c28a44816b)) (q (w 0x159c50e898b0632 0x1d7a0c2c6150bbe 0x75a0cdc73d0336 0x174443384b1030a) (w 0x22943768697016a 0x6160ad85d90dc6 0x1cc39941ab96da 0x176437181ab0ba2))) (q (q (w 0x1ce6628b6d02b6 0x2bc040808b045d 0x105411740398072 0x20a01cc0390842) (w 0x2a039c11300e6 0x1cc195808b94b2 0x17620c2c185016a 0x6140ad8bd9011a)) (q (w 0x6141bc80ee830b 0x1a039c073016a 0x11e30f80470a5e 0x2d1a047c08f000d) (w 0x30c1c980070826 0x20a05ac61f00b6 0x1ce662811300e6 0x22ec3768663012d)))) (q (q (q (w 0x39c03940978dd6 0x129425c800680e7 0xff42b940c3839e 0x47c0ee8344830b) (w 0x19e461a831d0636 0x1bb434b8a1b030a 0x282437188a50d3a 0x19ea08fc6eb1176)) (q (w 0x36c31f864b0f0e 0x195c51e821f0212 0x1ce417a83511092 0x19243318697023e) (w 0x1b8c452869d0dda 0x3fc0ef81ab8bb2 0x9742d741d78aba 0x4ac0da81c883bf))) (q (q (w 0xd402a41e58e02 0x30d451e864f01b6 0x7940d880dd1092 0x1a5c228855d182a) (w 0x1b8c45286ed0cc6 0x6d438a41e58bb2 0x163c09581df0392 0x79418c85d10c1e)) (q (w 0x7962ec86e90dba 0xc4013811b1145 0x6940e8844506b6 0x62c000814f02ca) (w 0x12c06d803501fa 0x267c51e81c916ee 0x6c442483390256 0x177c0f2873905ea)))))) (q (q (q (w 0x198c228839d0bd6 0x229434e86ed0c92 0x46e0b985d90dc6 0x3d20a7c63103c5) (w 0x2bc40eb814f0236 0x1924228839d0bae 0x290208dc5d90dda 0x286c51e86a901b6)) (q (w 0x1d940cc8a09030a 0x1a7437588bb0222 0x3742ec86e3114a 0x228c01341118e46) (w 0x3f40b2803102de 0x24ac222874706b6 0x405981a503a2 0x62c02580db006a))) (q (q (w 0x6345bb8849147a 0x17ac2ef81c9133e 0x78c19c812b0c62 0x1c8c06e811102e6) (w 0xe742eb811b0fd2 0x198c228855d00e6 0x229434e86ed0c92 0x33240ad85d90dc6)) (w 0x4f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25994340227052891329839108),(2,860271100101074968),(3,14631420108),(5,16980385998),(6,1139534415010627648),(7,1139534414608212033),(9,1117018615965098104),(11,881497936615941439803562860549),(12,1315106069726666765),(13,1315106069726666773),(14,13490004101),(15,972895731307323525),(16,554662427527168877657978568776),(17,57430322832319603975307396),(19,39881505382418441256250614057892749365),(21,132506520821961),(22,594281042772655960527213838468),(23,9335169477575558488117),(28,4868335443787030466444542472159367),(29,6490995067492148550319140787101744),(30,15369347237),(31,15385039467770274029593),(32,11806281034482084618249),(33,574474001738252496559116836999),(34,109414159106183),(35,132506252312766),(36,1117016416941178908),(38,8855509139100525920446),(43,84627943648315083336130577),(44,9731907719),(45,16175145189),(46,1126024165750628404),(47,13490004103),(48,1387164216272003077),(49,9731907717),(50,8449577176790337634356),(51,8412616101108034379800),(52,127558852821190),(53,15385147569556372856885),(54,114859759342582636816474144),(55,13490135177),(56,1117009816113315936),(57,126458065911929),(58,1139528917520556231),(59,132506386555070),(60,9298275991629310394421),(65,52),(66,16175128805),(67,124258908225708),(69,16980517089),(70,13909408028264029921305),(71,981896879624298639),(72,1040455223410835657),(73,15504023750),(74,9298199462873922789526),(75,933438829734447711351652737049),(76,479135186863207427197262271050928605102111),(77,1040455223410688064),(78,1892519),(79,16175128801),(80,968389931717607590),(81,7342241038333374619670),(82,309521583996735418020537999385),(83,118761685827743),(84,574473395282684437937206501401),(86,16643981376),(90,8892362091552361021492),(91,249),(93,15973802213),(94,16175145191),(95,16175145161),(96,15503515783),(97,16980517021),(98,1062975421309067460),(99,1044962122311327879),(100,139102046625876),(102,132506655129696),(104,140753596367067),(105,126457260597391),(107,8412679134459850465366),(109,1531270604227944453),(111,1008893188419747873),(112,1117009819066105956),(113,8892402627247341117606),(114,96725429056282854917644313),(115,193),(116,68727597760572),(117,8486515704233505497222),(118,8892375605649576943809),(119,16175079596),(120,1878069767647240212),(121,77380476791190725576630297),(122,126454307168284),(123,16980516927),(124,1117019159009239113),(125,711654513232584737),(127,1008893188150665249),(128,16174760113),(131,1585320400450560031),(134,8302016734450324480084),(136,2364140354157377476370215124998174459816312885),(137,126458065264724),(138,37783101313542317509124113),(139,1130522268021588116),(140,9150296712871999447073),(142,9150287705672744706081),(143,7646748227065671516749919731056671),(144,136353804714048),(145,66527232172105),(147,1044931881714614408),(152,262470492258846274375459053572),(153,29318849481633906582274068),(155,9445773403368837316768),(158,11879686289),(159,16174686381),(160,16174817457),(161,563016480854646837),(162,1139547059529613432),(163,15638257893),(165,16644579448),(166,1044962122512515238),(168,8486511197329034125408),(169,15638241481),(170,15638257865),(171,16174686353),(172,623994323909329221326392590469),(173,153),(174,1908873),(177,1067421835190509588),(180,1433767),(181,15369281669),(182,657599221734514760),(184,8523368657785120694408),(186,1072093857122443853179285348372),(187,475416127657131489626027114516),(188,16913186940),(190,9798992004),(191,69823362190011879207272501),(193,127003392000132),(194,12987016787981033013279),(195,1085494515601801352),(199,1134998373884960873),(200,118788325421882421920563204),(201,113945095804292236501524485),(202,936843840987472005),(205,76168082704487956588535861),(206,1139547058925183096),(208,8892375604549931081892),(209,1013427027972390936),(210,1387137824704372755),(211,1044926384022028337),(212,127008962683013),(213,2676296335609486336755759337969681469150593055),(214,77380144830933670420930736),(215,76171219002310186616430697),(217,1153054011127627949),(219,633901471333094494041510486140),(221,9298244506019237060809),(222,77380513806356338425209040),(223,77379738971038301529112766),(224,9445818456958974992544),(227,1139538264443338925),(228,9224453027219920642198),(231,16980517071),(234,11363649248705133256724),(236,131955757621360),(237,239462751297638124488394233181945281392997454374289412),(238,2292174755704676234238833057022001),(239,111225344864159682557124625),(240,34714589253346086693421398027091226985999792070681),(241,140753596244127),(243,64987289931640292439728278),(244,1040450275608486089),(249,8052809881137044388154088483864581),(256,131951194325124),(257,131956831363184),(260,1581108),(264,3910993502291873857566),(266,16107708528),(267,633898146676441616215547707565),(268,118211795869897),(270,76171182027723709994246197),(271,96725429056282854917668884),(276,131955824976004),(278,15436791929),(279,131956026753228),(289,117657945710616),(292,515045321926098099812703469702),(306,1040457421494190213),(313,132506655056073),(314,7969961794035753451544),(318,968368488556241041),(320,123709488275657),(322,1117016416941883512),(326,8301967182756440096913),(327,131955691208861),(338,34155881083305464242110472),(342,17181819099),(359,968391031362986036),(361,126457259958344),(364,959376132037197876),(368,702645110458195989),(370,2398355985198288732180),(371,1010191112170186327141122588703),(382,106115557081245),(384,8322211925),(391,1139537709519003701),(394,972894630654926900),(395,123708883837061),(399,774706557619454097),(400,37887379407770423859072113561675268149),(402,1878047778421514265),(407,12819202207),(411,1564844),(424,11363577191111498047513),(427,116008275722372),(430,13134644787616005333065),(434,9298240003512342618217),(442,93095700780472947628843061),(445,1026932878649892996),(449,4612194980714980483092),(459,963883583378350214),(465,1139528367763800092),(467,1013423179211972742),(472,36573843402976072084668436),(474,70125999554385140944257157),(482,9298244508218461790415),(484,8855473070164419616798),(485,229256563531829),(487,4612172442925298786324),(492,8486403079601895841820),(502,7637744768020833730696),(512,127558852731087),(517,2271892346101135253292025345753104),(524,1135030266031120540),(529,72845344589573134576918664),(539,132506655138011),(542,17181843628),(548,12544240880419002884121),(549,17181917351),(554,139104328728733),(567,139104328786126),(571,64685353331867150480482329),(578,9298239987019668201577),(579,8052809881137044388154088483897365),(580,77380587624796249010200663),(584,9335133491666540486857),(587,1040455223679312073),(610,544992736026689568),(623,1040457422434017446),(630,15436906723),(632,983009018693486852242999001106),(639,2150116177182228783602249391816713),(645,75566682310031282101698710),(679,138553901154425),(686,876630),(687,123709488275654),(689,4464580475937247166496),(691,16980385982),(694,126038929310911355553382460),(704,77380144830927622167199917),(710,1031449123667746969),(763,1139547060267057236),(765,3579028655863706599444),(779,70126220906301878401376392),(795,18610672720312785016853349397329739785),(796,1787965337157812228),(798,14352044306644888551455),(799,1823994134176776196),(800,1842008532686258180),(801,8560329699926144762006),(802,229252201357332),(803,3514653),(804,3547445),(805,21763099804354644795244548),(811,10330559504839942021139),(814,3449113),(817,3547417),(818,2213847997219529244692),(819,262470492037476332793191841836),(820,3547421),(824,3252517),(827,1783483730447679532),(828,14942340130748496445506),(832,6896232216620433801699681969946628),(833,8560320698775009263749),(843,3547457),(846,186922681524277),(849,127008023158985),(850,3514697),(852,14610298737421724516418),(855,9150670547930928717944),(859,187470759501844),(867,68725181423645),(873,118211795820694),(878,3481969),(882,10330613570575056158737),(889,229256563884092),(901,15938549891767659405365),(963,1441187618040832017),(966,563012080190726176),(967,1117003217701371920),(984,1139534414205222942),(1003,1117012568181407864),(1011,59847953106111429574983815),(1021,1080989268317249641),(1023,8412670170691841892436),(1026,8855464092651978825812),(1030,1080990369707925609),(1036,117111814070405),(1046,14610298723676822274079),(1060,10330559516384881221654),(1071,1139542662556950734),(1081,132506655170726),(1087,3416421),(1089,1139547060267761784),(1090,3416445),(1091,4612172460518827065376),(1094,1071984270166614182),(1098,1387177408263856153),(1099,1387144422915022873),(1104,14430150809),(1106,3416405),(1110,1253440),(1117,3514721),(1118,57729344125858038400942105),(1120,194067829268500),(1123,16644882519),(1127,137455128232108),(1128,968384434159108228),(1131,8560262140434176327816),(1132,3416373),(1133,117661972242516),(1134,46733271146516),(1135,1535774206540029981),(1137,8855464059666629992472),(1141,3514709),(1147,68723033743385),(1148,123709488275606),(1149,562996687028002841),(1150,562982942327210004),(1151,1711436585461653564),(1152,117660630065216),(1156,1711436585125814325),(1161,34155991763769906499420168),(1166,563003286043983904),(1167,4612194978516494155808),(1169,9335097462319832735945),(1173,186922681409565),(1176,186922681409561),(1177,1585329197751541792),(1182,12986944720490987782175),(1183,16845750444),(1189,28790398996),(1192,8855464086055177527368),(1194,68723839246356),(1197,1387155418031357977),(1207,99136086627470547662479430),(1208,1531279404348022804),(1212,71333560125763489279221905),(1214,3579028655863706583048),(1217,18858287124),(1218,1873533183140954144),(1220,96718677692073663508422681),(1223,680090275124813844),(1225,127006479278144),(1226,34154847921514998585786385),(1229,1261089811427696662),(1231,16779165855),(1236,2213847997219260776468),(1239,137454121820307),(1240,117108659953811),(1243,235299515310100),(1245,19647258394216945212899348),(1246,972895731307806868),(1247,11806479192864883712025),(1248,9445818464106941358256),(1249,186922681212953),(1252,1085494517682479270),(1254,120411020517574),(1255,123159664599136),(1267,5030552625516973389041000359534712),(1274,9298185943824139755625),(1276,1878069771674361916),(1280,12987016787980630630425),(1283,123314603042287727034376258),(1284,1585320401255530527),(1287,7895909108658213396501),(1291,9150553421901131186296),(1292,16174817452),(1293,1585329197751574560),(1294,16980385951),(1295,968379483134885918),(1296,7932996253789706584092),(1300,16980517023),(1301,16980517102),(1302,9224335917139552092294),(1305,14020966716623856967712),(1310,4464580457792821952520),(1311,2150098845719631791801134525636612),(1312,14647012049144898576388),(1316,11806479192865621934111),(1320,1085495069048881318),(1321,968378385436033183),(1322,118761685672086),(1325,72845418376549429549342860),(1326,981902929958609095),(1332,15973769406),(1333,972895731106521223),(1334,1044962122311213191),(1335,16779165868),(1337,19647332235236435579551764),(1347,25692072022796618007052313),(1355,118761685852295),(1385,13909353991666108211225),(1391,77380144848956865694474416),(1393,1585320400517308441),(1396,1044962122311262409),(1397,140754267545831),(1400,1387155418836803613),(1402,8449581680390569533588),(1404,16644251768),(1409,1040450275608510671),(1410,1585320400987365407),(1415,118761685926023),(1422,1153058959668330702),(1428,8892402627796626940069),(1435,111225344864159682557190192),(1437,1139523965959733272),(1439,1585320401457127453),(1442,11806353092076257116189),(1445,8486475169637500305608),(1447,14497276051),(1459,206716307120201),(1462,1080990367828877417),(1463,127558852845743),(1467,131957436235919),(1480,1585329197751476241),(1485,1585320400047841297),(1487,70126220951341722898841734),(1489,1585320400316342304),(1497,14905446628856040955950),(1499,15089914069593136472110),(1502,1035941177416278183),(1504,1878047777884643353),(1506,12544240880419003080729),(1516,126454038732824),(1522,1117016416471720056),(1523,9150598490336890331256),(1529,139103724904655),(1534,74959009189321346359238709),(1538,1585329197751148561),(1540,118211795820703),(1543,26296350424615404213313556),(1544,1878047778220187677),(1549,11806425149670160703520),(1552,138001461330070),(1557,139104396050663),(1562,1000352269977598010409617891360),(1566,10330505479785952739345),(1568,10330469431197724491796),(1575,4464580457792821968916),(1576,8486529178192438960152),(1577,8412417925680926089244),(1578,1035953272043544681),(1592,10330505479785952755729),(1593,4464621025926817783833),(1599,104464745939091),(1600,9150485859658302169097),(1610,8855473066865884733464),(1611,8412616123098266935360),(1613,8855473069064907989020),(1614,8486403099393105141824),(1616,8486403077402872586264),(1617,8855464081656862548032),(1623,132506722296001),(1624,1044958823038181577),(1629,102769025226748319389351941),(1630,1589817399853654021),(1632,1044962122311327951),(1634,126456723087424),(1636,126458870571104),(1641,1387177409069359124),(1645,36573843402994766265679903),(1649,1035942826683719814),(1653,123709488275615),(1655,118209446723743),(1656,11806425149670160539665),(1661,13134644792563942072388),(1665,1044961022799544429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2510082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xc639e81cf1675 0x290432587870ced 0xc2059c6570212 0x1b8c45281431262) (w 0x36c05940fd8bb2 0x28f410f83510237 0xb8438c81770e7e 0x11442ae80ff01fa)) (q (w 0x2bc434e86630d2e 0x1b8c45286ed0c92 0xf2c01840fd8bb2 0x23ec061854e8063) (w 0xc62ec86e30062 0x1c6447d8a290335 0xe7457880fd0062 0x33142ec86ed0c92))) (q (q (w 0x56c03980271992 0x4ec00a80b2804f 0x1ae434b86631092 0x256c14a82250886) (w 0x3740d885210ffa 0x1a2200ac20306a2 0x5606e80151296 0x57c33486b90885)) (q (w 0x5240b38c9b05de 0x7244cf8b770316 0x541e483390256 0x37447d83650bbe) (w 0x46a00acc950362 0x37410f83510d3a 0x219c06187548063 0x46e2e88af101fb)))) (q (q (q (w 0x23ac2e8892b01f9 0x2f6447d811b0d12 0x3314228855d002a 0x1cc1ce80271992) (w 0x67c0d5401582b6 0x12c41708442804f 0x5640658cd281fb 0x1cc40b68153003a)) (q (w 0x1cf40358a97169e 0x153a035c39d0e72 0x1924234806b011a 0x1b8c45280fd0dda) (w 0xc5c38c406b8bb2 0x2d3c65886c704ea 0x3f6234873d152e 0x23408dc1b70335))) (q (q (w 0x22c05f85d901fa 0x58a035c06b0c3e 0x5ac1b2850105e2 0x32c40b6885f06e2) (w 0x11a41ce8a97169e 0x325406e880d0a32 0x22c08d40fd80e6 0x6cc077411b8c3e)) (q (w 0x109408d88fb18a2 0x56c03580fd0c3e 0x44c6628073002a 0x1ae0cf811e802b) (w 0x8b2039c2410421 0x1cf200ac083002a 0x52077c77d0332 0xf4c215401581ce))))) (q (q (q (q (w 0x1fc05883ed047a 0x1c6422a873c81fb 0x1b8c32483cb15e2 0x1ca439c8b670dda) (w 0x13ac0a38cc102b6 0x1c6c1bf80a68227 0x1cc4201806b12de 0x56c394848f0e72)) (q (w 0x1fec2ec86eb0d4a 0x157400a85d70226 0x56c39740a788a2 0x22b439140a7814e) (w 0x7440d340a7814e 0x43c02a81a5166e 0x12c2ae806b03be 0x36c37486dd006a))) (q (q (w 0x1bb432486e3114a 0x87422a875a80ab 0x644326865500aa 0x1924452889701b6) (w 0x28f462786ed0dc6 0x37409784510bb2 0x14442c7840109de 0x54275809d028e)) (q (w 0x28404340558362 0x2dbc27581c7066e 0x28604e8147029a 0x28447d848500a9) (w 0x2944284055802a 0x28402a8813109a 0x4f407e4055802a 0xdd43b8831f036a)))) (q (q (q (w 0x198c61e89710e26 0x28f402586e3114a 0xb8c0d88c4f0206 0x17643768649052a) (w 0x294a052c0dd0ff6 0x1da407ec33914aa 0x40d281d1014a 0x157400a809d00d6)) (q (w 0x175c097848f08a2 0x1b8c45280db0d3a 0x40c2ec86ed0c92 0x6c451e8c4f006a) (w 0x29602a87fb01ba 0x29440e8bc510b1 0x1fec2ec86e3114a 0x25c442240a580aa))) (q (q (w 0x1b8c45280a51026 0x37402a87fb0bb2 0x1d9450f80fc80ab 0x1fa43ef8b67012e) (w 0x123c02a87d50fb2 0x11442ae80a7025e 0x15600a809d0bae 0x174c052c15b0e59)) (q (w 0x5fc639883e814f 0x273c09788fb0602 0x5402a8901014e 0xfe01f885880ab) (w 0x1cf436383a70e31 0x10040a680a102b6 0x13ac04e8147018e 0x87c02781da81b7)))))) (q (q (q (q (q (w 0x65c32b8a3d189e 0x198c34b852d01ba 0x3f65b386ed0c92 0x3f43be812b0129) (w 0x2340c9880b012b 0x31fa07ecb670a5a 0xf4114817d066e 0x3f443b80a902d6)) (q (w 0x5341bf84eb018e 0x340a054c09d028e 0x1bf4222890906b6 0xa54344864911d6) (w 0x374054882105e2 0x13ac0a380a101b6 0x1542e9855d002a 0x304425887188153))) (q (q (w 0x1764371815b0e7a 0x27e40ad873081b7 0x176437180db05e2 0x36e3fd815b0e72) (w 0x25207ecbf3001d 0x334c34e885d00c2 0x22942e9855d01fa 0x36c06e86490dc6)) (q (w 0x2a43fd85d90dda 0x1b8c01f8055002a 0x2a406d87fb0bb2 0x2cc627403f80aa) (w 0x1ec40cb8095947a 0x23403081d51042 0x3741a8803f102a 0x1924452869d01b6)))) (q (q (q (w 0x1bb437186970cc6 0x157405487fb0bb2 0x15404d80550ba6 0x2340bc403f802a) (w 0xb40ad872d093a 0x2e7c2ce80090006 0x13ac0a3814d0a22 0x20fc5b38015013a)) (q (w 0x292001c5d31022 0xc41b835f064a 0x204441f8b670dc6 0x1542e9803f0242) (w 0x5ac13240038bae 0x7a446b822e8013 0x5540378471139a 0x9c38d402d8716))) (q (q (w 0x190a013c72f11c6 0x3fc01380dd131e 0x157426f85cb19de 0x5541ce809d00d2) (w 0x9e016838b08a2 0x172c6518cef0221 0x1f7c04e806909be 0xb401387e50fd2)) (q (w 0x5400181550716 0xfe0ad8243004f 0x1c21d800906ad 0x5e40e38923010e) (w 0x2dbc5368ae911f6 0x54001815509d6 0x21a004c03f004e 0x167c093870f027a))))) (q (q (q (q (w 0x173444681d11722 0x415781a50b96 0xce402580350206 0x1db400b8a3d189e) (w 0x198c324887f1176 0x1b8c375806b0362 0x20ec41f88370dda 0x174c2ec88350fea)) (q (w 0x15606e8015013a 0x23ec18080d7107d 0x55401f800900aa 0x240401380150006) (w 0x10c1ab4009804e 0x24422e83b50872 0x9e23484970716 0x24241ad85690189))) (q (q (w 0x192447586fd088a 0x5e417882950d12 0x9c2758ae9001e 0x3e06e801502aa) (w 0x287407980950ed9 0x198c34b883b0fea 0x18542e985d90dda 0xd440ea80610bbe)) (q (w 0x1bb4046864902f2 0x3c41b85270bb2 0xe740ad872d01ba 0xc0aa8027107e) (w 0x48400485d3002a 0xc0aa8009004e 0x1cf2001c0150bae 0x542c9815b1456)))) (q (q (q (w 0x3e53485108013 0x2404e815b000a 0x5400180bd0b26 0xfe04280148013) (w 0x27d43be80970bb1 0x33bc615880b1042 0x157404e888d019a 0x23ec22880bd0b26)) (q (w 0x540018009007e 0xc4c988728013 0x48c3f0403f802a 0x9cc00487d9007e) (w 0x5e2004c0150006 0xfe00a85931456 0xc01f88fb014d 0x2600489010012))) (q (q (w 0x6f4660841f000d 0x10dc30f8aeb0b86 0xc04f8008807f 0x1a001c0e7002a) (w 0x164c31082ad01da 0x9e0aa80268013 0x2c2001c0030105 0x10e0da807f027a)) (q (w 0x164c05e89c10011 0x1f9a004c1410c42 0xe5406080590252 0x20cc050801480ab) (w 0x31cc39540618006 0x2094417880f02b6 0x1a600187db0006 0x100444b80c90e99))))))) (q (q (q (q (q (q (w 0x176437686491066 0x5543ed8061100a 0x54034802d0e56 0x14b4262402d8006) (w 0x3a2030c19f0806 0x18440784df100a 0x5404e81e30ed6 0xbc43188003105e)) (q (w 0x20942eb802d0bd6 0xc46d80030fb6 0x22ec0f0402d81ce 0x1bac4198697110a) (w 0x30ac3b586ed0dc6 0x1ffc67781b10bb2 0x38c446872b101e 0x20ac04e815b10e6))) (q (q (w 0x2f42c988250fe2 0x5401680090fb6 0xb600188db0006 0xb400a80fd0019) (w 0x6a006c003105e 0x19c4149829511fe 0x65c0368563105a 0x192434b852d05e2)) (q (w 0x2d9c37188850dda 0x60c08681948037 0x15413e849f0516 0x6c3b5833914a6) (w 0x225c386874d0386 0x1bb434b864919e2 0x26c40782f116ce 0xb441580e7004e)))) (q (q (q (w 0x1cac00a809d105e 0xc006883302b6 0x236a006c00311b6 0xb400680bd007e) (w 0xe0418003002a 0x17c2006cba30131 0x14c31b401585d6 0x1640318200805b)) (q (w 0x10c403a8456807f 0x266c08b405388c6 0x118c3698b1d0206 0x864068822f06ce) (w 0x80402f83ae80ab 0xc54147841911a2 0x8bc1b38463059e 0xc4508bd880b3))) (q (q (w 0x1a656985d880bf 0x17c1018b6d05a6 0x1be08281da80d7 0x1ae662806b1991) (w 0x1b8c39e80f10e31 0x146406f85d9189e 0x73420c83b70492 0x206400f80250196)) (q (w 0x2c740818229022e 0x29ac60486d31142 0x8bc1b3843108c6 0x175c029863101a2) (w 0x326a00fc0030432 0x961b288f7051e 0x18c4068801f00b1 0x1ac02982190bae))))) (q (q (q (q (w 0x1284003401f8006 0x3d2035c4b3039e 0x12ac07d813501aa 0x17643768663025e) (w 0x2db46758103198a 0x7c00188f900be 0x664499405f8106 0x1d62ec86eb1176)) (q (w 0x325202fc0e700bd 0x33ec3a94025804a 0x286c0c28af50262 0x21fc45d80cb1412) (w 0x1b8c37581990762 0x23dc2ec8a210e7e 0x14c21f854f17b2 0x302421884570206))) (q (q (w 0x8400884510aba 0xe7410a88a1003a 0x8a440c8281003e 0x17c23182190da6) (w 0x86445080250006 0x4602f800300a6 0x23442f284ed00b9 0x44167805900ca)) (q (w 0x8640298b0f08ae 0x10c402f828108c6 0x11bc39e40118006 0x5f200ec0031142) (w 0x117c15783950516 0x1c6a00fc09d0452 0x17ac318806103c6 0x1cbc39187390bae)))) (q (q (q (w 0x134153845e8043 0x74012c59d0722 0x1a8c21887290042 0x7600188a10022) (w 0x2082010c46f0005 0x8442887ed00d2 0x7400180110d46 0x1340108876809b)) (q (w 0x254403087708043 0x7c0d4890911fe 0x10c44c482f10632 0x1bb434b80110d46) (w 0x742ec86e3110a 0x17ac31881e30006 0x1d43b2404d8bae 0x44351804d0fb2))) (q (q (w 0x18c40f18003003a 0x32026c5d70bd6 0x26241208a4900da 0x207401d87790362) (w 0x1a8c02688030fd2 0x1a5c228855d0022 0x22ec37188850dda 0x228400e85d90dd6)) (q (w 0x17ac31881e30006 0x6c3b7400d8bae 0x3442688130fbe 0x175c2f5863103c6) (w 0x11442ae80110d46 0x82006c003003a 0x44218800d004a 0xa006c0e70006)))))) (q (q (q (q (q (w 0x20643af401d8346 0xc00588f90452 0x864fc87708017 0xbc4010801b0ad9) (w 0x8440c875a8043 0x1b8c32488970016 0x157435185d90dda 0x26c00e81a908a2)) (q (w 0x33ac47c822901ce 0x228400684611606 0x2e00184310022 0x5f4302828b0a15) (w 0x8a400f80c70a22 0x14643fd81a909d6 0x1a8c218809d0016 0x2e04180030022))) (q (q (w 0x3625184b514b9 0x23dc1ec82fd12f1 0x16642c6842d1942 0x6cc2dc84fb0342) (w 0x146462a857b007a 0x504001806b035e 0x2c50c82130c42 0x23dc62987548023)) (q (w 0xac22b8c51001a 0x1ac0d7843108c6 0x1ac2a7400d8006 0x1f8a00ec0030016) (w 0x740a185d101ce 0x12c148813a803b 0x2ca42b4818709e6 0x21fc26283f70b76)))) (q (q (q (w 0x176437686e30cc6 0x3bc42e87ed19b6 0x2f4428877d0e7a 0x121c627401f827e) (w 0x5c49e86a91482 0x1f841ae81991412 0x26243ec87d50eca 0x1a5c331887f1176)) (q (w 0x33437686e30dd6 0xc6400f80050bb2 0x170c5348cef14de 0x2744398511111a) (w 0x164c05e80090d46 0x2284005806b003a 0x16228855d0006 0x16641448bbd055d))) (q (q (w 0x24fa00bca6f119e 0x5e00b8c2102d2 0x29a415785991779 0x15ec01e84fb0b96) (w 0x206200bc45f002e 0x5f40b5868300ee 0x10c400b812d024a 0x26241e58690802f)) (q (w 0xf6400b8319003b 0x446508c9d11ee 0x6bc0a8800d18aa 0xc450800b00d6) (w 0x332006c0050a32 0x19c5348319003a 0x21cc288818f192e 0x164c00486a3013a))))) (q (q (q (q (w 0x1ac0028519001a 0x20c00188a10016 0x1f403180aa800b 0x4040d981cb0642) (w 0xcdc19c83271142 0x6fc0e088f90662 0x2c3c67180d30c3e 0x10c404f84ab0abe)) (q (w 0x2aa004c4610502 0x6b40ae837b0052 0x4044de81cb016a 0x6042f382d91142) (w 0x181c25580090412 0x34c67183bb0b32 0x27c5a580eb037e 0x1184587855f0382))) (q (q (w 0x1430f828111f2 0x1600184310016 0x30f463880d91481 0x20b431e867f04be) (w 0x198c442834500da 0x1bb4371831d0d2e 0x65c17885d90ac6 0x108c04780ae8017)) (q (w 0x460ab800d836a 0x2904452865d1975 0x30d409986910d26 0xb9433c86a903ba) (w 0xa6200bc0dd0362 0x1a4452088d903a6 0x199c5db83451376 0xff450386a903ba)))) (q (q (q (w 0x8a00ec1b101ba 0x7e03d807f065e 0x8634b8649043d 0x1abc3c780110e2d) (w 0x8e32488968023 0x3e428d80e1103d 0x121c539402590ca 0x4140f98a408053)) (q (w 0x22ec49e86a90052 0x262434986950cba 0x72014c1b105e2 0xff400b831d0636) (w 0xe403d817c802f 0x7601f81c307da 0x740588081000d 0x7601f81c317ce))) (q (q (w 0x12a42b388bd1061 0x6a40be403985de 0x12d425180068077 0x3204202897c807b) (w 0xf201fc81f0e2e 0x2e427f404d8432 0x17ec09d824105aa 0x2d14072815f068a)) (q (w 0x1660d882ef01aa 0x78c0f3819d0c61 0x1dea02ec339036a 0xd4028805d00de) (w 0x17ec010813b0206 0x1643ae81b1007e 0x1a5c33186490cd2 0x21d42018a010d96)))))))) (q (q (q (q (q (q (q (w 0x201c42787eb103e 0xec012405f90da 0xa9448989b110b6 0x4e408480370ef6) (w 0x1c5a012c033009e 0x4ac000805d0dca 0x213c403845102e6 0x20b45d98c1a8067)) (q (w 0x30d4019877b063a 0x33c012863f0c72 0x1d740d8805f01b2 0x198c324866900b2) (w 0x100c50086cb0d2e 0x213c3f5881f10ea 0x20c2012c86d100e 0x1b0445280251262))) (q (q (w 0x1fac43a881f1402 0x5d43854025909e 0x4c42d805310f2 0x1cec06a887510da) (w 0x20c435b89308067 0x1cec17780d50066 0x1e3c0b880548067 0x221c37e84090cc6)) (q (w 0x216c178856b1212 0x4c23188790c62 0x1fac43a81b1096e 0x22943404037909e) (w 0xc7a01dc6c1197a 0x136c38b83f70086 0xd4025803b180a 0x4ac4c188490276)))) (q (q (q (w 0x374403845102e6 0x136c50480168077 0x4ea00bc1b11436 0x192445288490062) (w 0x1b2c36086970cc6 0x37401d877b002e 0xcc3ae80371062 0x21b443a8025073a)) (q (w 0x52c3f581b1100e 0x199200bc84f0e76 0x21e2000c0010172 0x9632d80f100d6) (w 0x640384510001 0x13545d1810705cd 0x8451f8b448063 0x190401886cb0d2e))) (q (q (w 0xd40288001020a 0x21b40128c410276 0x35417781b1100e 0x3dc54340018fd6) (w 0x23ec43c82ef0362 0x1fac3ae80011062 0x5c427873b0296 0xf2c32d4001903e)) (q (w 0x285c00f8a5a8043 0x3425a8063000e 0x1e0ab84a3036a 0xfdc3bd804304f9) (w 0x262426a84db02f6 0x4ec34886c10096 0xbc401f8645026a 0x1a006c1b10042))))) (q (q (q (q (w 0x2e6c26d871707ee 0x545198072800f 0x1a5c4428989068a 0x5cc00386cb0d82) (w 0x21e417881b110da 0x5ec27840078186 0x41c50480290d52 0x6c401084d51746)) (q (w 0xb451f8138802b 0x26241a28a33063a 0x1b2c3608697110a 0x33c003877b002a) (w 0xbc4010800d01b2 0x201c43680c310f2 0x169c42787eb0362 0x30c43c4007903e))) (q (q (w 0x1c006c83111f6 0x52c00b80010fd6 0x40c36940018e76 0x3543f580251882) (w 0x1c46e8830800f 0x1e06a87eb05de 0x34003804d0eb9 0x4003875d0fd6)) (q (w 0x60a5873b002e 0x1d7439d811d0072 0x6447e4007815a 0x96416a86770ce2) (w 0x57c0b089bf0682 0x19143c686470d22 0x13bc0038879136e 0x35408e887510da)))) (q (q (q (w 0x2b43ae82ef0e76 0x362fb8000800f 0x207c00686b70891 0x1d74177873b01aa) (w 0xf3a006c85b015a 0x216c00688790ad6 0x1d7406a82ef000e 0x1e43a873b015a)) (q (w 0x3600384b10001 0x200ac8fb1061 0x12ac00a40178956 0x4003800d10f2) (w 0x1c5a003c73b015a 0x104c02b85c102ae 0x20c45e088830cb6 0x431485770952))) (q (q (w 0x16c40f873b015a 0x24000400d800e 0x3443c80150013 0x1d7417780070e76) (w 0x237c224400d815a 0x20c200cc73b103e 0x3442d80190012 0x1e00380ad0eba)) (q (w 0x12c443c80170029 0x1c39d80ad0002 0x1c0138490800f 0x26000808b0002) (w 0x2b4004895510f1 0x1c140883101ba 0x2dc57c873b0002 0x18342cf82fc8003)))))) (q (q (q (q (q (w 0x1e31181c5026e 0x2600085d51081 0x6c443a891f103d 0x2104187887905e2) (w 0x3639d80ad0002 0x9543bd89b113cd 0x22ec1a2875d160a 0x1bec38b86970046)) (q (w 0x17d41fb84090dfa 0x4c42d856b110e 0xbc447d8831001a 0x21d4432830f10f2) (w 0x2b40d880011082 0x2192006c0090e76 0xbc42040158012 0x7438b40178002))) (q (q (w 0x6643a825504ba 0x26a400ec0d50091 0x2b4255811c803f 0x7c012c00d109e) (w 0xbc4006884f0e76 0x7e056801710f2 0x62404483970125 0x265438b81b9051a)) (q (w 0xbc4000873b10ea 0x207c056801710f2 0x74006884f0672 0x76006884f0e76) (w 0x128c37980191309 0xa2c1c180d50eba 0x216c2b5809d055e 0x1dec19c8025003a)))) (q (q (q (w 0x210400f81030216 0x213c000873b10ea 0x5c43c82f1001a 0xa1200cc865015a) (w 0x55438b878f0c2e 0x11d442d856b022a 0x21d443280190026 0x3442780ad0e76)) (q (w 0x26004801710f2 0x20c41808bfd0159 0x2600088410012 0x175443280bd195d) (w 0x1fac00088410012 0x27419c800e801b 0x3e0048593017a 0x223402285c31459))) (q (q (w 0x4e19c8a510a22 0x2405e8593013a 0x28c52840198002 0x643bd810b013a) (w 0x244208015017a 0x1cec006884f0002 0x66010813a802b 0x21e200ec1b101aa)) (q (w 0x7e0008841005e 0x8619c84af008d 0x164c21b821714a1 0x175443280bd013a) (w 0x210430f843d027e 0x5600a80090002 0x213a012c4a90289 0x210401286130912))))) (q (q (q (q (w 0x102a013c0090002 0x5845718041079a 0x191432388bb0d22 0x131c265801d136e) (w 0xa1200ec0d505de 0x270c418802b0376 0x2409d865b114a 0xa639d80d5002a)) (q (w 0x1f5c09385e50895 0x2b7c2c083c5046e 0x109405f813f0366 0xa4025861f087a) (w 0x744278009002a 0x1d7408e802710f2 0x4420886d100e 0x1cec00680090b4e))) (q (q (w 0x51200ec015073a 0x231a013c879096e 0x2104266877b001e 0xf145f2400f8002) (w 0x10f421280bf0366 0x7401385eb0c3e 0x213c0008009002a 0x230459f400f801e)) (q (w 0x35400682ef001e 0x9200ec73b0eba 0x1e400e884f0002 0x660d88018803b) (w 0x22ec348804109b1 0x6414a868911b2 0x128c00a80090022 0x1dec00e88fb1062)))) (q (q (q (w 0x3c0d889a90216 0x2104006801f05e2 0x303a008c73b0002 0x2104010877b0232) (w 0x7439d80090002 0x213c006801f05e2 0x3c48e40018022 0x5c43c82f10362)) (q (w 0x20c4038873b001a 0x1cec00e800101ba 0x1f72000c0b702b6 0x142e980e718e6) (w 0x39c3ee40098002 0x240ec400d8036 0x273a004c001000a 0x90c0048001000a))) (q (q (w 0x210a004c001000a 0x3e00080050952 0x1d3c3ee832d000d 0x4002889519a6) (w 0x3c5b386ed0c92 0x1e00480010006 0x283c00084ab0005 0x240008005000e)) (q (w 0x1441d800c800f 0x4002876d0002 0x2441c800f000e 0x1e00080050006) (w 0x174c00385d10001 0x1400040078002 0x400381d90013 0x40028242800f))))))) (q (q (q (q (w 0x1cb2003c007001b 0x1441c400f800a 0x2461588428023 0x1c0008011017a) (w 0x5e0028842802b 0x5600085d30029 0x1f7200cc0050ed9 0x6e00080e7000a)) (q (w 0x27400285930025 0x400880bd073a 0x14ac05d88368027 0x20ec3fa800b0b26) (w 0x6400280010b4e 0x6c00080110026 0x42e98015000e 0x400780010ba2))) (q (q (w 0x20da003c0010ba6 0x141d1400b800a 0x1bb400b80230006 0x3e00d80010bb2) (w 0x6a453689af02f9 0x20fc293800b09d6 0xc2ef85191856 0x2441c88111086)) (q (w 0xe0038001001e 0xac2758ae9051d 0x272401e400982aa 0x174c001400f813a) (w 0xe00085d10002 0x1d3a009c0051021 0x149c0744015800a 0x3c004883f0016)))) (q (w 0x6c178800508ee 0x1c0088013002a 0x174c000800311ee 0x3400085d10002) (w 0x8302b6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2510082 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4093,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1018,Z2025,(R u127 Z3239 127)⟩,⟨Z288,Z1233,Z2268,Z3546⟩,⟨Z506,Z1532,(R Z2593 u122 122),Z3895⟩,⟨Z756,Z1771,Z2795,Z3983⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4112,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),Z2052,(R u127 Z3299 127)⟩,⟨Z378,(R Z1339 u122 122),(R u110 Z2361 110),Z3654⟩,⟨(R u91 Z550 91),Z1582,Z2652,Z3923⟩,⟨Z788,(R Z1839 u44 44),Z2851,(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4130,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1131 21),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3327⟩,⟨(R u65 Z441 65),(R u92 (R u91 Z1429 91) 92),(R u110 Z2379 110),Z3759⟩,⟨(R u92 Z603 92),(R (R Z1629 u28 28) u64 64),Z2683,Z3941⟩,⟨Z817,(R u101 Z1894 101),Z2911,Z4039⟩⟩,⟨⟨⟨Z178,Z4149,Z178,Z178⟩,Z1214,Z2250,Z3437⟩,⟨Z479,Z1496,(R u110 Z2474 110),Z3854⟩,⟨(R Z697 u46 46),Z1727,(R u101 (R u85 Z2736 85) 101),(R Z3963 u20 20)⟩,⟨Z924,Z1958,(R u121 Z3137 121),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1030 92),Z2031,(R u127 (R Z3259 u123 123) 127)⟩,⟨Z331,(R u121 (R u91 Z1274 91) 121),Z2272,Z3569⟩,⟨Z517,Z1541,Z2630,Z3901⟩,⟨(R Z775 u111 111),Z1798,Z2800,Z3995⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4117,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1084 21),Z2056,Z3304⟩,⟨Z401,(R u92 (R u91 Z1375 91) 92),(R u110 Z2367 110),Z3665⟩,⟨Z556,Z1587,Z2659,Z3928⟩,⟨Z792,Z1851,Z2871,(R Z4025 u20 20)⟩⟩,⟨⟨⟨Z139,Z4135,Z139,Z139⟩,(R u85 Z1158 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3339⟩,⟨Z455,(R u92 Z1437 92),Z2386,Z3763⟩,⟨Z618,(R u92 Z1650 92),Z2687,Z3948⟩,⟨Z823,(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121),Z4043⟩⟩,⟨⟨⟨Z183,Z4154,Z183,Z183⟩,Z1218,Z2254,Z3458⟩,⟨Z491,Z1504,(R Z2486 u111 111),Z3862⟩,⟨(R u110 Z704 110),Z1750,Z2753,Z3969⟩,⟨Z929,(R u101 Z1985 101),(R u121 Z3150 121),Z4075⟩⟩⟩,⟨⟨⟨⟨Z35,Z4104,Z35,Z35⟩,(R u21 (R Z1059 u5 5) 21),Z2044,(R u127 Z3291 127)⟩,⟨Z336,Z1305,Z2276,Z3615⟩,⟨Z539,Z1546,(R Z2642 u123 123),Z3909⟩,⟨Z779,Z1808,(R Z2832 u63 63),Z4003⟩⟩,⟨⟨⟨Z87,Z4121,Z87,Z87⟩,(R u85 Z1106 85),(R u121 Z2093 121),Z3316⟩,⟨Z405,(R u92 (R u91 Z1421 91) 92),(R u110 Z2371 110),Z3708⟩,⟨Z567,(R u127 (R u91 Z1592 91) 127),Z2675,Z3932⟩,⟨Z796,Z1867,(R Z2885 u64 64),(R Z4029 u20 20)⟩⟩,⟨⟨⟨Z156,Z4139,Z156,Z156⟩,(R u85 Z1171 85),Z2170,Z3382⟩,⟨Z463,Z1447,Z2435,Z3780⟩,⟨Z647,(R u37 (R u1 Z1672 1) 37),Z2691,Z3952⟩,⟨Z883,(R u110 (R u101 Z1933 101) 110),(R u59 (R u57 Z3001 57) 59),Z4047⟩⟩,⟨⟨⟨Z188,Z4158,Z188,Z188⟩,Z1222,Z2258,Z3491⟩,⟨Z498,Z1513,(R (R Z2562 u49 49) u58 58),Z3868⟩,⟨Z718,Z1754,Z2768,Z3973⟩,⟨(R u91 Z967 91),(R u101 Z1997 101),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4108,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1066 85),Z2048,(R u127 Z3295 127)⟩,⟨(R Z352 u69 69),(R (R Z1313 u25 25) u58 58),(R u101 Z2322 101),Z3620⟩,⟨Z545,Z1553,Z2647,Z3918⟩,⟨Z784,Z1814,(R u127 Z2840 127),Z4013⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4126,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1111 85),(R u121 Z2106 121),Z3321⟩,⟨(R u1 Z417 1),(R u92 (R u91 Z1425 91) 92),(R u110 Z2375 110),Z3715⟩,⟨(R (R Z590 u28 28) u44 44),(R u127 (R u91 Z1598 91) 127),Z2679,Z3936⟩,⟨Z812,(R u37 (R Z1888 u5 5) 37),Z2907,Z4035⟩⟩,⟨⟨⟨Z173,Z4144,Z173,Z173⟩,Z1191,(R (R Z2219 u111 111) u123 123),Z3432⟩,⟨Z473,(R u85 Z1482 85),(R (R Z2460 u44 44) u64 64),Z3827⟩,⟨(R Z668 u69 69),(R u101 (R u65 Z1704 65) 101),Z2696,Z3956⟩,⟨(R Z904 u20 20),(R u101 Z1938 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4067⟩⟩,⟨⟨⟨Z262,Z4165,Z262,Z262⟩,Z1226,Z2263,Z3522⟩,⟨Z502,Z1519,(R Z2588 u122 122),Z3877⟩,⟨Z741,Z1760,Z2791,Z3977⟩,⟨Z972,Z2016,(R u110 Z3192 110),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4095,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1020 92),Z2028,(R u127 Z3246 127)⟩,⟨(R Z295 u69 69),Z1234,Z2269,Z3564⟩,⟨Z512,Z1533,Z2594,Z3896⟩,⟨(R Z772 u111 111),Z1791,Z2796,Z3987⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4114,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1080 21),Z2053,(R u127 Z3300 127)⟩,⟨Z379,(R u92 (R u91 Z1368 91) 92),(R u110 Z2362 110),Z3656⟩,⟨Z551,(R u127 Z1583 127),Z2653,Z3925⟩,⟨Z789,(R Z1842 u44 44),(R u127 Z2852 127),(R Z4022 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4131,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1144 21),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3328⟩,⟨(R u65 Z446 65),(R u92 (R u91 Z1430 91) 92),(R u110 Z2380 110),Z3760⟩,⟨(R u92 Z610 92),(R (R Z1631 u28 28) u64 64),Z2684,(R Z3943 u20 20)⟩,⟨Z818,(R u101 Z1895 101),(R u121 Z2939 121),Z4040⟩⟩,⟨⟨⟨Z179,Z4150,Z179,Z179⟩,Z1215,Z2251,Z3439⟩,⟨Z486,Z1500,(R u110 Z2477 110),Z3859⟩,⟨Z698,Z1734,(R u101 (R u85 Z2742 85) 101),Z3964⟩,⟨Z925,(R u37 Z1959 37),(R u121 Z3138 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4099,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1033 92),Z2034,(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩,⟨Z333,(R u121 (R u91 Z1277 91) 121),Z2273,Z3570⟩,⟨Z519,Z1543,Z2632,Z3905⟩,⟨(R Z776 u111 111),Z1799,Z2803,Z3997⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4118,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1103 85),Z2058,Z3305⟩,⟨Z402,(R u91 Z1381 91),(R u110 Z2368 110),Z3668⟩,⟨(R u91 Z557 91),(R u127 Z1588 127),Z2661,Z3929⟩,⟨Z793,Z1864,(R Z2880 u64 64),(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z141,Z4136,Z141,Z141⟩,(R u85 Z1159 85),Z2152,Z3351⟩,⟨Z459,(R u92 Z1438 92),Z2387,Z3764⟩,⟨Z621,Z1656,Z2688,Z3949⟩,⟨Z824,(R u37 Z1908 37),(R u121 Z2943 121),Z4044⟩⟩,⟨⟨⟨Z185,Z4155,Z185,Z185⟩,Z1219,Z2255,Z3467⟩,⟨Z492,Z1507,(R u121 Z2516 121),Z3863⟩,⟨(R u110 Z706 110),Z1751,Z2764,Z3970⟩,⟨(R Z930 u81 81),(R u101 Z1987 101),Z3158,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4105,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1060 85),Z2045,(R u127 Z3292 127)⟩,⟨Z343,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u110 (R u101 Z2310 101) 110),Z3616⟩,⟨Z542,Z1549,(R Z2644 u123 123),Z3910⟩,⟨Z780,Z1809,(R u127 Z2837 127),Z4006⟩⟩,⟨⟨⟨Z88,Z4122,Z88,Z88⟩,(R u85 Z1107 85),(R u121 Z2096 121),Z3317⟩,⟨Z406,(R u92 (R u91 Z1422 91) 92),(R u110 Z2372 110),Z3710⟩,⟨(R Z586 u28 28),(R u127 Z1595 127),Z2676,Z3933⟩,⟨Z797,Z1868,Z2888,(R Z4030 u20 20)⟩⟩,⟨⟨⟨Z159,Z4141,Z159,Z159⟩,Z1180,(R (R Z2192 u41 41) u44 44),Z3399⟩,⟨Z470,(R u21 Z1449 21),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3810⟩,⟨Z648,(R u101 (R u65 Z1692 65) 101),Z2692,Z3953⟩,⟨Z900,(R u101 Z1934 101),(R u59 (R u57 Z3002 57) 59),Z4048⟩⟩,⟨⟨⟨Z191,Z4159,Z191,Z191⟩,Z1223,Z2259,Z3495⟩,⟨Z499,Z1514,(R (R Z2563 u49 49) u58 58),Z3874⟩,⟨Z724,Z1755,Z2770,Z3974⟩,⟨Z969,(R u101 Z2000 101),(R (R (R Z3183 u46 46) u58 58) u61 61),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4109,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2049,(R u127 Z3296 127)⟩,⟨Z353,(R (R Z1314 u28 28) u58 58),(R u110 Z2356 110),Z3632⟩,⟨(R u91 Z546 91),Z1556,Z2648,Z3919⟩,⟨Z785,Z1817,(R u127 Z2841 127),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4127,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1112 85),(R u121 Z2109 121),Z3322⟩,⟨(R u65 Z434 65),(R u92 (R u91 Z1426 91) 92),(R u110 Z2376 110),Z3716⟩,⟨(R (R Z591 u28 28) u44 44),(R u127 Z1599 127),Z2680,Z3937⟩,⟨Z813,(R u101 Z1889 101),Z2908,Z4036⟩⟩,⟨⟨⟨Z174,Z4145,Z174,Z174⟩,Z1197,(R Z2220 u123 123),Z3433⟩,⟨Z474,(R u85 Z1488 85),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3828⟩,⟨(R Z669 u69 69),Z1712,Z2698,Z3957⟩,⟨(R Z906 u20 20),(R u110 (R u101 Z1939 101) 110),(R u92 Z3097 92),Z4068⟩⟩,⟨⟨Z284,Z1227,Z2264,Z3524⟩,⟨Z503,Z1525,(R Z2589 u122 122),Z3878⟩,⟨Z743,Z1761,Z2792,Z3978⟩,⟨(R u91 Z980 91),Z2017,Z3193,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4096,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1027,Z2029,(R u127 Z3252 127)⟩,⟨(R Z298 u69 69),(R u121 (R u91 Z1265 91) 121),Z2270,Z3566⟩,⟨Z513,Z1536,Z2626,Z3897⟩,⟨(R Z773 u111 111),Z1796,Z2797,Z3990⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4115,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1081 21),Z2054,Z3301⟩,⟨Z391,(R u92 (R u91 Z1372 91) 92),(R u110 Z2365 110),Z3658⟩,⟨(R u91 Z554 91),(R u91 Z1585 91),Z2655,Z3926⟩,⟨Z790,(R Z1843 u44 44),Z2855,(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4133,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1156 85),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3331⟩,⟨(R u65 Z447 65),(R u92 Z1434 92),(R u110 Z2381 110),Z3761⟩,⟨(R u92 Z611 92),(R (R Z1632 u28 28) u64 64),Z2685,Z3944⟩,⟨Z819,(R u101 Z1896 101),(R u121 Z2940 121),Z4041⟩⟩,⟨⟨⟨Z180,Z4151,Z180,Z180⟩,Z1216,Z2252,Z3454⟩,⟨Z488,Z1501,Z2478,Z3860⟩,⟨Z699,Z1735,(R u101 (R u85 Z2745 85) 101),Z3966⟩,⟨Z926,(R u37 Z1960 37),(R u127 (R u121 Z3143 121) 127),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1035 92),Z2042,(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨Z334,(R u121 Z1280 121),Z2274,Z3602⟩,⟨Z521,Z1544,Z2639,Z3907⟩,⟨Z777,Z1800,Z2804,Z3999⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4119,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1104 85),Z2059,Z3307⟩,⟨Z403,(R u91 Z1384 91),(R u110 Z2369 110),Z3670⟩,⟨(R u91 Z558 91),(R u127 Z1589 127),Z2664,Z3930⟩,⟨Z794,Z1865,(R Z2881 u64 64),(R Z4027 u20 20)⟩⟩,⟨⟨⟨Z146,Z4137,Z146,Z146⟩,(R u85 Z1168 85),(R u110 Z2156 110),Z3352⟩,⟨Z460,(R u92 Z1440 92),Z2389,Z3776⟩,⟨Z622,Z1659,Z2689,Z3950⟩,⟨Z826,(R u37 Z1909 37),(R u121 Z2944 121),Z4045⟩⟩,⟨⟨⟨Z186,Z4156,Z186,Z186⟩,Z1220,Z2256,Z3488⟩,⟨Z495,Z1511,(R Z2537 u81 81),Z3864⟩,⟨(R u110 Z710 110),Z1752,Z2766,Z3971⟩,⟨(R Z932 u81 81),(R u101 Z1988 101),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4106,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1062 85),Z2046,(R u127 Z3293 127)⟩,⟨(R Z349 u69 69),(R (R (R Z1311 u25 25) u28 28) u58 58),(R u110 (R u101 Z2311 101) 110),Z3618⟩,⟨Z543,Z1550,(R Z2645 u123 123),Z3911⟩,⟨Z781,Z1811,Z2838,Z4009⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4124,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),(R u121 Z2100 121),Z3318⟩,⟨(R u1 Z408 1),(R u92 (R u91 Z1423 91) 92),(R u110 Z2373 110),Z3712⟩,⟨(R (R Z588 u28 28) u44 44),(R u91 Z1596 91),Z2677,Z3934⟩,⟨Z805,Z1869,Z2899,(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4142,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1182,Z2211,Z3424⟩,⟨Z471,(R u21 Z1461 21),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3821⟩,⟨Z650,(R u101 (R u65 Z1698 65) 101),Z2693,Z3954⟩,⟨Z901,(R u110 (R u101 Z1936 101) 110),(R u59 (R u57 Z3013 57) 59),Z4065⟩⟩,⟨⟨⟨Z258,Z4162,Z258,Z258⟩,Z1224,Z2260,Z3517⟩,⟨Z500,Z1515,(R (R Z2565 u49 49) u58 58),Z3875⟩,⟨Z736,Z1757,Z2777,Z3975⟩,⟨(R u91 Z970 91),(R Z2009 u111 111),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4110,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,Z2050,(R u127 Z3297 127)⟩,⟨Z371,(R u92 Z1325 92),(R u110 Z2358 110),Z3635⟩,⟨Z547,Z1561,Z2649,Z3920⟩,⟨Z786,Z1818,(R u127 Z2849 127),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1128,Z2112,Z3323⟩,⟨(R u65 Z437 65),(R u92 (R u91 Z1427 91) 92),(R u110 Z2377 110),Z3756⟩,⟨(R u92 Z594 92),Z1606,Z2681,Z3938⟩,⟨Z814,(R u101 Z1890 101),Z2909,Z4037⟩⟩,⟨⟨⟨Z176,Z4146,Z176,Z176⟩,Z1202,(R (R Z2221 u111 111) u123 123),Z3434⟩,⟨Z475,(R u85 Z1490 85),(R u110 Z2472 110),Z3829⟩,⟨Z671,Z1724,(R u37 (R u21 Z2710 21) 37),Z3958⟩,⟨Z921,(R u110 (R u101 Z1940 101) 110),(R (R Z3099 u122 122) u123 123),Z4069⟩⟩,⟨⟨Z285,Z1228,Z2265,Z3525⟩,⟨Z504,Z1529,(R Z2591 u122 122),Z3879⟩,⟨Z745,Z1763,Z2793,Z3979⟩,⟨(R u91 Z982 91),Z2019,(R u110 Z3204 110),Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4097,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1029 92),Z2030,(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨(R Z323 u5 5),(R u121 Z1271 121),Z2271,Z3568⟩,⟨Z516,Z1540,Z2627,(R Z3900 u20 20)⟩,⟨(R Z774 u111 111),Z1797,Z2798,Z3993⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),Z2055,Z3302⟩,⟨Z400,(R u92 (R u91 Z1373 91) 92),(R u110 Z2366 110),Z3661⟩,⟨(R u91 Z555 91),(R u127 (R u91 Z1586 91) 127),Z2658,Z3927⟩,⟨Z791,(R Z1844 u44 44),Z2859,(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4134,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1157 85),(R (R (R Z2142 u41 41) u46 46) u58 58),Z3337⟩,⟨(R u65 Z450 65),(R u92 Z1436 92),Z2383,Z3762⟩,⟨Z613,(R u92 Z1639 92),Z2686,Z3946⟩,⟨Z822,(R u101 Z1898 101),(R u121 Z2941 121),Z4042⟩⟩,⟨⟨⟨Z182,Z4152,Z182,Z182⟩,Z1217,Z2253,Z3456⟩,⟨Z489,Z1503,Z2480,Z3861⟩,⟨(R u110 Z701 110),Z1749,(R u101 (R u85 Z2746 85) 101),Z3968⟩,⟨Z927,(R u37 Z1969 37),(R u127 (R u121 Z3144 121) 127),Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4103,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1038,Z2043,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨Z335,Z1288,Z2275,Z3610⟩,⟨(R Z538 u27 27),Z1545,(R Z2641 u123 123),Z3908⟩,⟨Z778,Z1801,Z2806,Z4001⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4120,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1105 85),Z2061,Z3310⟩,⟨Z404,(R (R u91 Z1393 91) u123 123),(R u110 Z2370 110),Z3689⟩,⟨Z565,(R u91 Z1591 91),Z2674,Z3931⟩,⟨Z795,Z1866,(R Z2884 u64 64),(R Z4028 u20 20)⟩⟩,⟨⟨⟨Z150,Z4138,Z150,Z150⟩,(R u85 Z1170 85),(R Z2167 u122 122),Z3357⟩,⟨Z462,(R u92 Z1446 92),Z2391,Z3778⟩,⟨Z645,(R u37 (R u1 Z1666 1) 37),Z2690,Z3951⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4046⟩⟩,⟨⟨⟨Z187,Z4157,Z187,Z187⟩,Z1221,Z2257,Z3489⟩,⟨Z496,Z1512,Z2541,Z3866⟩,⟨(R u110 Z715 110),Z1753,Z2767,Z3972⟩,⟨(R Z933 u81 81),(R u101 Z1996 101),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4107,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1064 85),Z2047,(R u127 Z3294 127)⟩,⟨(R Z350 u69 69),(R (R (R Z1312 u25 25) u28 28) u58 58),(R u101 Z2320 101),Z3619⟩,⟨(R u91 Z544 91),Z1552,(R Z2646 u123 123),Z3915⟩,⟨Z783,Z1813,Z2839,Z4011⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4125,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1109 85),(R u121 Z2102 121),Z3319⟩,⟨(R u1 Z411 1),(R u92 (R u91 Z1424 91) 92),(R u110 Z2374 110),Z3713⟩,⟨(R (R Z589 u28 28) u44 44),(R u127 (R u91 Z1597 91) 127),Z2678,Z3935⟩,⟨Z806,Z1870,Z2906,(R Z4032 u20 20)⟩⟩,⟨⟨⟨Z172,Z4143,Z172,Z172⟩,Z1190,(R (R Z2217 u111 111) u123 123),Z3427⟩,⟨Z472,(R u85 Z1475 85),(R (R Z2459 u46 46) u64 64),Z3823⟩,⟨Z656,(R u101 (R u65 Z1703 65) 101),Z2695,Z3955⟩,⟨Z903,(R u101 Z1937 101),Z3052,Z4066⟩⟩,⟨⟨⟨Z261,Z4163,Z261,Z261⟩,Z1225,Z2261,Z3521⟩,⟨Z501,Z1516,(R Z2567 u58 58),Z3876⟩,⟨Z740,Z1758,Z2790,Z3976⟩,⟨(R u91 Z971 91),Z2011,(R u110 Z3187 110),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4111,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),Z2051,(R u127 Z3298 127)⟩,⟨Z372,(R u92 Z1328 92),(R u110 Z2359 110),Z3651⟩,⟨(R u91 Z548 91),(R (R Z1579 u27 27) u63 63),Z2650,(R Z3922 u20 20)⟩,⟨Z787,Z1831,(R u127 Z2850 127),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4129,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,Z2117,Z3325⟩,⟨(R u65 Z440 65),(R u92 (R u91 Z1428 91) 92),(R u110 Z2378 110),Z3758⟩,⟨(R u92 Z597 92),(R (R Z1628 u28 28) u64 64),Z2682,Z3940⟩,⟨Z816,(R u101 Z1891 101),Z2910,Z4038⟩⟩,⟨⟨⟨Z177,Z4148,Z177,Z177⟩,(R Z1205 u20 20),(R (R Z2222 u111 111) u123 123),Z3436⟩,⟨Z478,(R u85 Z1493 85),(R u110 Z2473 110),Z3830⟩,⟨(R Z694 u46 46),Z1726,(R u37 (R u21 Z2716 21) 37),Z3959⟩,⟨Z922,(R u101 Z1941 101),(R u127 (R u121 Z3132 121) 127),Z4070⟩⟩,⟨⟨Z287,Z1230,Z2266,Z3545⟩,⟨Z505,Z1530,(R Z2592 u122 122),Z3881⟩,⟨Z747,Z1765,Z2794,(R Z3981 u20 20)⟩,⟨(R Z985 u81 81),Z2022,(R Z3206 u122 122),Z4090⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
