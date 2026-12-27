import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2720985 : Store4 := (node (node (node (node (node (lf 155655) (lf 128655344124076) (lf 14564368537) (lf 3162443)) (node (lf 927837191354310790) (lf 93696104703966975552176150) (lf 108203214755541699262988326) (lf 138548129792016)) (node (lf 100615985504407) (lf 35738356260897) (lf 13651140118577370775602) (lf 12215189558)) (node (lf 8191210140627843072142) (lf 6241787981) (lf 8121098305) (lf 116561655005256))) (node (node (lf 10000343173) (lf 12819243183) (lf 68725718556749) (lf 3490135)) (node (lf 15944596496403) (lf 66524279136281) (lf 62129454227529) (lf 10201464856)) (node (lf 88520954929301) (lf 55531042054213) (lf 7986798647) (lf 12080144436)) (node (lf 10805829777) (lf 14966972615) (lf 3490067) (lf 138552693194836))) (node (node (lf 13355901063) (lf 3691421747) (lf 14967054545) (lf 3391845)) (node (lf 99516071190675) (lf 35738221977645) (lf 876643) (lf 10469900316)) (node (lf 32437673631771) (lf 56630151028807) (lf 136905708339416) (lf 125356540198966)) (node (lf 99517145063557) (lf 14430150867) (lf 3309861) (lf 15435956326))) (node (node (lf 110512261243017) (lf 11363446580124630417428) (lf 13134568226422340206660) (lf 3449251)) (node (lf 17044108140563) (lf 1564735) (lf 16040911055) (lf 138549069316126)) (node (lf 88521223397525) (lf 12101532530700077023240) (lf 68726792364093) (lf 16912449600)) (node (lf 127005875314855) (lf 118761551593620) (lf 3522871) (lf 127005875314855)))) (node (node (node (lf 1597573) (lf 12685025453) (lf 16711884953) (lf 3293515)) (node (lf 7674638256168252850312) (lf 105015642742935) (lf 9076870068535266394278) (lf 11275534360)) (node (lf 7895918115861830975622) (lf 4362543137) (lf 2023603) (lf 13423149128)) (node (lf 18144022470673) (lf 15906513101) (lf 3227907) (lf 13422649416))) (node (node (lf 13221666949) (lf 16040452263) (lf 1826911) (lf 3277149)) (node (lf 46731190509587) (lf 66524816023577) (lf 128108608659625) (lf 10469269532)) (node (lf 119307280507017) (lf 97926681079912863791333380) (lf 16712130775) (lf 117659824472116)) (node (lf 725166411895472272) (lf 1712209) (lf 3375385) (lf 15772336214))) (node (node (lf 40133852209157) (lf 3691405331) (lf 14899937440) (lf 3359079)) (node (lf 86321931657349) (lf 33538661785629) (lf 1925347) (lf 11275583518)) (node (lf 102815008792731) (lf 56630687948871) (lf 2072827) (lf 138550679928886)) (node (lf 125906229436549) (lf 8043744303020015894674) (lf 3162411) (lf 1925232))) (node (node (lf 86321394720901) (lf 103366241173668) (lf 130307766132963) (lf 3219847)) (node (lf 47830836387863) (lf 35738356211743) (lf 7584211053) (lf 524323)) (node (lf 103914654638229) (lf 8560262142083443769480) (lf 16980590780) (lf 14362001475)) (node (lf 1035923583082487942) (lf 12617996332616565440534) (lf 3522881) (lf 1035923583082487942)))) (node (node (node (lf 106662426886276) (lf 15906218149) (lf 6376104027) (lf 3424597)) (node (lf 82814444134824463330082835) (lf 1107986125593821334) (lf 1908841) (lf 10201096216)) (node (lf 1253401) (lf 680003) (lf 1859763) (lf 15436415078)) (node (lf 35736342749201) (lf 5436465223) (lf 3326211) (lf 138551887888456))) (node (node (lf 2617319431) (lf 1450033) (lf 1827035) (lf 3277151)) (node (lf 46731190542357) (lf 12819341499) (lf 136904835899593) (lf 10469507100)) (node (lf 720660063086346376) (lf 117111478853765) (lf 2023607) (lf 12080513076)) (node (lf 811043) (lf 14027432081) (lf 3522841) (lf 126459138850916))) (node (node (lf 110510650499207) (lf 12550856883) (lf 1859683) (lf 3539303)) (node (lf 117108257235077) (lf 139100906021045) (lf 139104127590605) (lf 13087522846)) (node (lf 981886983952629915) (lf 127007083520135) (lf 2056379) (lf 14227767360)) (node (lf 56628540203047) (lf 1531274456545771540) (lf 3375413) (lf 16913358972))) (node (node (lf 25840603766799) (lf 103366241058964) (lf 1044961022799544484) (lf 3416479)) (node (lf 47832446984211) (lf 105015911309471) (lf 7584161841) (lf 14362001443)) (node (lf 846764701413179532) (lf 745551) (lf 137455464202430) (lf 15436636262)) (node (lf 1044928033423917192) (lf 9076798002144061571270) (lf 3260741) (lf 1044928033423917192)))) (node (node (node (lf 4630585349) (lf 1433647) (lf 8255168603) (lf 3359063)) (node (lf 10403111059) (lf 31339772813337) (lf 66528037642343) (lf 125354526933016)) (node (lf 10330428900450345598996) (lf 1728707) (lf 8121147495) (lf 16644374648)) (node (lf 88521357631641) (lf 7449862223) (lf 3178761) (lf 14227955796))) (node (node (lf 4765048839) (lf 62126769446929) (lf 14966972575) (lf 3514795)) (node (lf 46732801187861) (lf 35738222026805) (lf 1117020816129425608) (lf 116558702215196)) (node (lf 972865490711134344) (lf 7822338331541218279556) (lf 1693419988264484920) (lf 12214362166)) (node (lf 10773132750418740527108) (lf 5839167571) (lf 3440927) (lf 136354743648356))) (node (node (lf 110511187370117) (lf 1482805) (lf 1053968771944571074) (lf 3391859)) (node (lf 117110136283269) (lf 139100905971869) (lf 1135037413930401964) (lf 125354929586206)) (node (lf 51131384569883) (lf 1646665) (lf 68727732019293) (lf 876608)) (node (lf 100617059377319) (lf 119311307415701) (lf 3522869) (lf 100617059377319))) (node (node (lf 96217938927759) (lf 34638307581975) (lf 57731273252903) (lf 9664200720)) (node (lf 84022336846697872777953286) (lf 12819292335) (lf 1007699) (lf 917539)) (node (lf 86441664369572614550765582) (lf 1794253) (lf 1126035162746568894) (lf 16643981379)) (node (lf 483375) (lf 16711885015) (lf 3375433) (lf 483375))))) (node (node (node (node (lf 9518817198302440767492) (lf 1417261) (lf 136903762026649) (lf 3195211)) (node (lf 6493974569610265067656) (lf 93696104730989123407757334) (lf 108203214782563847118569510) (lf 85772107743256)) (node (lf 100615582834823) (lf 4362592317) (lf 2056439) (lf 1376320)) (node (lf 8191210140077751713934) (lf 6241755205) (lf 3162371) (lf 117661166649416))) (node (node (lf 11074084997) (lf 16040468655) (lf 51132995575837) (lf 3539287)) (node (lf 29138736029715) (lf 35737953542169) (lf 66527500738633) (lf 136349643374616)) (node (lf 119307280507029) (lf 46734143692805) (lf 7986667575) (lf 13087703092)) (node (lf 10805813401) (lf 16040714439) (lf 3178773) (lf 125358687682646))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 14967054497) (lf 3457381)) (node (lf 117108257235091) (lf 35738221977629) (lf 1007723) (lf 136349911810076)) (node (lf 50029859676187) (lf 56630687899719) (lf 16712007896) (lf 126456051843126)) (node (lf 125906229469349) (lf 14698586323) (lf 3211559) (lf 136354877866086))) (node (node (lf 7379454317793297612932) (lf 11363464594523139899412) (lf 13134568226422340206628) (lf 3506553)) (node (lf 30238247673875) (lf 35738356244535) (lf 16040911023) (lf 1376291)) (node (lf 103914654638235) (lf 12101532530700077006856) (lf 14020088513050138345532) (lf 13422362691)) (node (lf 127004935774343) (lf 1761367) (lf 3350935) (lf 127004935774343)))) (node (node (node (lf 1204359) (lf 15906250925) (lf 136903761928345) (lf 3342667)) (node (lf 7674638256168252833928) (lf 855784546461073558) (lf 8781695141208057757862) (lf 98966247473176)) (node (lf 7896026205551489900690) (lf 96716463925156082222497824) (lf 2056419) (lf 14228455508)) (node (lf 35736342749213) (lf 15906480325) (lf 3252619) (lf 15772221512))) (node (node (lf 13221798021) (lf 12819226767) (lf 52232909938719) (lf 3342685)) (node (lf 46732801122323) (lf 8254890043) (lf 136904835915977) (lf 11275567132)) (node (lf 88520954912905) (lf 117111747322053) (lf 16712130743) (lf 125356405981236)) (node (lf 303139) (lf 62127843385361) (lf 3408153) (lf 14362214486))) (node (node (lf 40133852274697) (lf 12282405043) (lf 14899871904) (lf 3408231)) (node (lf 99516339658901) (lf 68723570810925) (lf 2056427) (lf 98966650126366)) (node (lf 120407194837147) (lf 56630687883271) (lf 16980599003) (lf 548928)) (node (lf 1026915284316102788) (lf 1744981) (lf 3244331) (lf 16643981419))) (node (node (lf 112710479126669) (lf 103366241173652) (lf 130307766132933) (lf 3277179)) (node (lf 47830433718279) (lf 35738356146207) (lf 62129856946257) (lf 1597475)) (node (lf 720662262378037388) (lf 8560262142083443753096) (lf 139105000063164) (lf 14362894422)) (node (lf 792726454291169416) (lf 12618104422856248672278) (lf 3547567) (lf 792726454291169416)))) (node (node (node (lf 1089541) (lf 12684992653) (lf 8255152219) (lf 3473749)) (node (lf 10134659219) (lf 1107989974220062870) (lf 62129454243941) (lf 109961363914776)) (node (lf 13745439023113) (lf 811075) (lf 1728691) (lf 1376363)) (node (lf 18143888220177) (lf 6376005711) (lf 3350935) (lf 117661971955796))) (node (node (lf 4764803079) (lf 35737416622097) (lf 14967070879) (lf 3293535)) (node (lf 46730922074117) (lf 12685107355) (lf 136904835899561) (lf 10469531676)) (node (lf 7969714099905612644488) (lf 125907571875973) (lf 16577781943) (lf 136351522422836)) (node (lf 1351717) (lf 14027399313) (lf 3326235) (lf 15301697636))) (node (node (lf 92919001325703) (lf 12282388627) (lf 6913040483) (lf 3285391)) (node (lf 117110136316053) (lf 139100906021021) (lf 139104127590573) (lf 109961766567966)) (node (lf 981886983952621714) (lf 8486466157489772093634) (lf 16846119099) (lf 14362001472)) (node (lf 56628540137479) (lf 1531270608053633044) (lf 3391797) (lf 16643981424))) (node (node (lf 43432789811215) (lf 1499191) (lf 1062975421309026468) (lf 3473789)) (node (lf 47830836371463) (lf 12819325111) (lf 974947) (lf 15301640227)) (node (lf 1302559) (lf 12175328519692063703106) (lf 137455464071358) (lf 1925187)) (node (lf 1044931881915957384) (lf 9076798002144061571222) (lf 3342661) (lf 1044931881915957384)))) (node (node (node (lf 2483200005) (lf 4228243495) (lf 1126021967331868826) (lf 3408215)) (node (lf 14161207443) (lf 66524279136309) (lf 62129454243913) (lf 126454038577176)) (node (lf 10330428896601853558792) (lf 1859779) (lf 8121147479) (lf 16912810108)) (node (lf 10805829789) (lf 14027448519) (lf 3326217) (lf 15772319828))) (node (node (lf 10134560903) (lf 97318524493969) (lf 1826975) (lf 3162467)) (node (lf 46732801122309) (lf 35738222026781) (lf 1925227) (lf 117658213859356)) (node (lf 972865490711117960) (lf 8412670172895966150788) (lf 136905708339416) (lf 109963377180726)) (node (lf 10773348923200854310916) (lf 6107603027) (lf 3490079) (lf 138553766936676))) (node (node (lf 110512261111941) (lf 29140480991253) (lf 1876069) (lf 3252619)) (node (lf 7822122132367603810436) (lf 139100905906333) (lf 1957999) (lf 126454441230366)) (node (lf 51129505521685) (lf 40136939708425) (lf 68727731888189) (lf 1925184)) (node (lf 96218610196615) (lf 118761551708356) (lf 3359031) (lf 96218610196615))) (node (node (lf 113810124972175) (lf 93694038668630720082395158) (lf 56631493189671) (lf 117657408552976)) (node (lf 87421443301523) (lf 12819292319) (lf 811091) (lf 16643981347)) (node (lf 87421577519247) (lf 1695939) (lf 8389599345) (lf 16644595832)) (node (lf 10994736881380318609442) (lf 14564384921) (lf 3408201) (lf 10994736881380318609442))))) (node (node (node (node (lf 1106053) (lf 4094009381) (lf 16711885001) (lf 3244363)) (node (lf 7674566190327676371080) (lf 93696104730988573316399126) (lf 131407277777095) (lf 86871619387416)) (node (lf 100615985488019) (lf 4362592313) (lf 2023651) (lf 1376323)) (node (lf 1318945) (lf 7315628109) (lf 3187075) (lf 125357748158536))) (node (node (lf 13221568645) (lf 12819226791) (lf 68725718556701) (lf 3178845)) (node (lf 46730922074131) (lf 66524816023605) (lf 66528037642313) (lf 138548666662936)) (node (lf 88520954929289) (lf 55531042086981) (lf 2040055) (lf 109963242962996)) (node (lf 10805813393) (lf 16040845519) (lf 3195157) (lf 126458199326806))) (node (node (lf 1122313) (lf 3557187603) (lf 14966988961) (lf 3506533)) (node (lf 99516339626131) (lf 68723839311925) (lf 1941739) (lf 138548935098396)) (node (lf 10404369013426501156891) (lf 47833655336967) (lf 2056315) (lf 12214730806)) (node (lf 125905424130181) (lf 14295916691) (lf 3260711) (lf 138553901154406))) (node (node (lf 24740957921293) (lf 11363464596172608667668) (lf 13134550210374361710628) (lf 3539321)) (node (lf 47830433718291) (lf 35738356244511) (lf 16040714415) (lf 12080021539)) (node (lf 86322065875085) (lf 7969930299079227113608) (lf 16980590828) (lf 13423370312)) (node (lf 127005875364007) (lf 52232641372183) (lf 3375425) (lf 127005875364007)))) (node (node (node (lf 1597575) (lf 12684992677) (lf 9150562459341049888920) (lf 3375445)) (node (lf 1543675923) (lf 1107989974220161190) (lf 9076843046387410583718) (lf 100065759117336)) (node (lf 7896026205551489900678) (lf 565315) (lf 2056403) (lf 14362673238)) (node (lf 18144022437905) (lf 15906480269) (lf 3260675) (lf 13422690376))) (node (node (lf 7231862348606289805445) (lf 16040583343) (lf 52232641437727) (lf 3211615)) (node (lf 15944596496389) (lf 4228341787) (lf 136904835915945) (lf 98966515908636)) (node (lf 119307817394325) (lf 125907840344261) (lf 2023655) (lf 126455917625396)) (node (lf 319523) (lf 14027448521) (lf 3473689) (lf 136353804124246))) (node (node (lf 9740205138888510980100) (lf 12550840499) (lf 122060287901856) (lf 3457383)) (node (lf 117108525703317) (lf 68723570810909) (lf 1941613) (lf 100066161770526)) (node (lf 120407060603027) (lf 98531217785703672605851654) (lf 16980598971) (lf 1597504)) (node (lf 1026919682631049348) (lf 51132995510293) (lf 3309867) (lf 16644923512))) (node (node (lf 112710479093893) (lf 99517749035156) (lf 1062977070778040516) (lf 3309947)) (node (lf 47832447000599) (lf 34638576148511) (lf 7584210993) (lf 13422362659)) (node (lf 846764701413228692) (lf 647245) (lf 16980476092) (lf 15302418532)) (node (lf 1044931881915957412) (lf 12618104419007622332438) (lf 3178821) (lf 1044931881915957412)))) (node (node (node (lf 1409359877) (lf 15906349229) (lf 6241869851) (lf 3490133)) (node (lf 10403094675) (lf 9076653868811560468630) (lf 66527500755045) (lf 116558433779736)) (node (lf 31337759301653) (lf 1614019) (lf 1126035161941164210) (lf 1925288)) (node (lf 35736342732825) (lf 7449747535) (lf 3547567) (lf 125358553464916))) (node (node (lf 2617434119) (lf 35737416605713) (lf 1827031) (lf 3318163)) (node (lf 46732801155093) (lf 9224227824150620029082) (lf 128108474212521) (lf 13087506460)) (node (lf 972865490711134356) (lf 125908377247941) (lf 2039929) (lf 138550545711156)) (node (lf 55528894341157) (lf 941365585509941392) (lf 3440925) (lf 15772450916))) (node (node (lf 110512261111943) (lf 12550824083) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 99516339626117) (lf 103915996946589) (lf 139104127393965) (lf 116558836432926)) (node (lf 1286173) (lf 7896134315035445444742) (lf 2072701) (lf 15301640256)) (node (lf 10846928735012479320070) (lf 12544200348022960848916) (lf 3473717) (lf 16912449648))) (node (node (lf 87420906365063) (lf 31339772796967) (lf 1062977070777794724) (lf 3383707)) (node (lf 47832447049751) (lf 12819325087) (lf 974931) (lf 15435874339)) (node (lf 52231030448159) (lf 1695949) (lf 137454927200446) (lf 917571)) (node (lf 1044931881915941000) (lf 14564384981) (lf 3227975) (lf 1044931881915941000)))) (node (node (node (lf 4630683653) (lf 7449468967) (lf 68725718605909) (lf 3424599)) (node (lf 7748434236364146507923) (lf 35737953558553) (lf 66527500755017) (lf 10201423896)) (node (lf 10330428900450345598984) (lf 1613893) (lf 8121147447) (lf 100067638165556)) (node (lf 88521357598865) (lf 14966989007) (lf 3358995) (lf 14227996756))) (node (node (lf 11208351879) (lf 97318457409680) (lf 14967070879) (lf 3309923)) (node (lf 83417800140907063963435012) (lf 33539064504349) (lf 893035) (lf 125354795368476)) (node (lf 1269787) (lf 1630279) (lf 16712122600) (lf 116560447045686)) (node (lf 99517413531813) (lf 5704933395) (lf 3522847) (lf 15435915366))) (node (node (lf 92919001391241) (lf 11363464596172608782372) (lf 55531981545509) (lf 3375481)) (node (lf 7822230220957683957892) (lf 851282596235411612) (lf 62129856897103) (lf 10604118046)) (node (lf 85837127663781805736280084) (lf 12101532530700077023300) (lf 8389501021) (lf 917568)) (node (lf 127005338443943) (lf 118761551708308) (lf 3408183) (lf 127005338443943))) (node (node (lf 96217938911367) (lf 93696104730989123407855654) (lf 108203214782563847118798918) (lf 9664593936)) (node (lf 100615582834835) (lf 12819226783) (lf 811059) (lf 16912449571)) (node (lf 8191075032088930599054) (lf 1794243) (lf 8389599297) (lf 16912449603)) (node (lf 1433773) (lf 14564368585) (lf 3457353) (lf 1433773))))) (node (node (node (node (lf 1204357) (lf 11879686309) (lf 14564270233) (lf 3260747)) (node (lf 7674638256168252850316) (lf 105015642841239) (lf 9076870068535266394310) (lf 10200834072)) (node (lf 100615985488007) (lf 4362575905) (lf 2023635) (lf 1597608)) (node (lf 18144022470681) (lf 14027432133) (lf 3195139) (lf 126457259802696))) (node (node (lf 11074183301) (lf 11745419407) (lf 12839492372788972978204) (lf 3244381)) (node (lf 29139004465171) (lf 66524279119897) (lf 136904835916005) (lf 86871887822876)) (node (lf 119307817394327) (lf 55531042021381) (lf 16712130791) (lf 116560312827956)) (node (lf 10805780625) (lf 16040714383) (lf 3277079) (lf 14362173526))) (node (node (lf 40133852209159) (lf 3959873587) (lf 14899937488) (lf 3539301)) (node (lf 117110136283283) (lf 35738221912093) (lf 1958123) (lf 10603487262)) (node (lf 87421711769747) (lf 56629748359175) (lf 13946297033705294348346) (lf 136351656640566)) (node (lf 125906229502117) (lf 14698569875) (lf 3309863) (lf 917611))) (node (node (lf 42333143965709) (lf 103915996881045) (lf 13134568226422339960868) (lf 3187075)) (node (lf 30238650343447) (lf 35738356211759) (lf 1076488969238724782) (lf 12214255651)) (node (lf 103914386186389) (lf 8560262138234951729288) (lf 139105000063164) (lf 14227767363)) (node (lf 127005875298439) (lf 12618104422856248672326) (lf 3506497) (lf 127005875298439)))) (node (node (node (lf 1597587) (lf 11611185293) (lf 1794139) (lf 3391829)) (node (lf 3422724115) (lf 1107989974220161174) (lf 9076870068535266164902) (lf 10201071640)) (node (lf 7896026205551422750854) (lf 581699) (lf 2056371) (lf 15302197348)) (node (lf 35736342749209) (lf 1695823) (lf 3293443) (lf 136352864600136))) (node (node (lf 1105927) (lf 16040452239) (lf 1576312102422429726) (lf 3244383)) (node (lf 29139004497941) (lf 8254906427) (lf 128108608430249) (lf 100066027552796)) (node (lf 119307280490633) (lf 125908377215173) (lf 2023639) (lf 12080472116)) (node (lf 417827) (lf 14027432137) (lf 3490073) (lf 138552827412566))) (node (node (lf 92918464454791) (lf 12148170899) (lf 14497218720) (lf 3506535)) (node (lf 99516071190661) (lf 103916399665309) (lf 68727060930661) (lf 10603724830)) (node (lf 837756402579759250) (lf 127007486189767) (lf 2056411) (lf 13422362688)) (node (lf 1368103) (lf 1531274456545771588) (lf 3326251) (lf 16912449643))) (node (node (lf 918828892453732493) (lf 846776247694688404) (lf 1062977070778040484) (lf 3342715)) (node (lf 47830836371475) (lf 34638307647519) (lf 7584194641) (lf 14227767331)) (node (lf 846764701413228684) (lf 745549) (lf 137455464202462) (lf 15435874371)) (node (lf 8560081976655523119240) (lf 12618104422856248573974) (lf 3227973) (lf 8560081976655523119240)))) (node (node (node (lf 2483101701) (lf 15906218125) (lf 6376087635) (lf 3539285)) (node (lf 12013707411) (lf 35737953558581) (lf 57731273498697) (lf 117657945423896)) (node (lf 31337759301641) (lf 1630403) (lf 2023543) (lf 1376368)) (node (lf 35736342700049) (lf 6375989319) (lf 3383707) (lf 126458065109076))) (node (node (lf 4764917767) (lf 62126769446957) (lf 1827023) (lf 3342687)) (node (lf 46731190509573) (lf 1548349) (lf 136904835670185) (lf 109961632350236)) (node (lf 972861642219094152) (lf 125908377182341) (lf 8121032761) (lf 12214337590)) (node (lf 55528894275589) (lf 1728595) (lf 3522845) (lf 15301738596))) (node (node (lf 92919001325701) (lf 837769598330101906) (lf 15504023779) (lf 3359091)) (node (lf 117110136348821) (lf 139100905971885) (lf 1067481769849749676) (lf 117658348077086)) (node (lf 51129237069845) (lf 8486466157489704943750) (lf 8389615709) (lf 15435874368)) (node (lf 10847144907794593103878) (lf 1531274456545656852) (lf 3506485) (lf 138555109113976))) (node (node (lf 96216999387271) (lf 34638441930791) (lf 1892455) (lf 11275468816)) (node (lf 47832446984199) (lf 105015642808479) (lf 974899) (lf 1925155)) (node (lf 86441664369572614550798358) (lf 1679555) (lf 135255903944894) (lf 1597552)) (node (lf 483373) (lf 136903762043093) (lf 3342663) (lf 483373)))) (node (node (node (lf 4630814725) (lf 11879702695) (lf 51133398294557) (lf 3473751)) (node (lf 1220629) (lf 66524816023607) (lf 66528037642341) (lf 15771828248)) (node (lf 10330428900450345582600) (lf 46734412161093) (lf 7986798679) (lf 12080119860)) (node (lf 10805829785) (lf 16040730831) (lf 3391763) (lf 136353669906516))) (node (node (lf 11208417415) (lf 1466419) (lf 14966972575) (lf 3375461)) (node (lf 86321931657363) (lf 68723570860085) (lf 909419) (lf 126454307012636)) (node (lf 17044376608787) (lf 47834058006599) (lf 16712122584) (lf 117659958689846)) (node (lf 125905692598437) (lf 5839151123) (lf 3178789) (lf 15772467302))) (node (node (lf 110512261177481) (lf 11363464596172608782356) (lf 57731139018789) (lf 3408249)) (node (lf 1237015) (lf 1135011022429847708) (lf 62129856897071) (lf 136350046027806)) (node (lf 85837127663781805736230924) (lf 12101532526851584983048) (lf 8389369917) (lf 16643981376)) (node (lf 100616656707719) (lf 117112082825364) (lf 3506487) (lf 100616656707719))) (node (node (lf 927837190414786694) (lf 93696104730989123407855638) (lf 108203214782563847118798886) (lf 136349106503696)) (node (lf 87421443301511) (lf 860289795624386718) (lf 679987) (lf 12080971828)) (node (lf 8191210140627843104918) (lf 1053962173398220994) (lf 8389533761) (lf 16913031292)) (node (lf 1532079) (lf 16711885013) (lf 3490121) (lf 1532079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c022a3c4c30a8d 0x12643a247d9853e 0x142414947db8e86 0x92c147428b8516) (w 0x3540e082708527 0x1f7e1dc83ea8fbb 0xfa2320c6710c81 0x18641f4c3ef09ea)) (q (w 0x97a1f7c5a90b2e 0x18623f0c241016a 0x1f962fc87e38cea 0x16a42edc6750bb5) (w 0x2d4120811904fe 0x16142df81ba8fcf 0x1fa3f4c0030b06 0x3b408c407f845e))) (q (q (w 0x141c286856e8fd7 0x58404a814e8fdb 0x5c4159815282c3 0x1f8c2d447ef82d6) (w 0xfaa3f9c3eb0fe3 0xf723fac4f709fe 0x9fa3fbc5650a1a 0x15923fcc0f50482)) (q (w 0xee41e847fb8a92 0x148c07a83ec8ffb 0x2bc12f47ff8772 0x200627f82a30586) (w 0x1cd22e2c6530b89 0x67c09c48038ff6 0x201e229847c900b 0x202620484070f1d)))) (q (q (q (w 0x202435184050d25 0x20362a485689017 0x150a407c0d307b9 0x19d43064811896e) (w 0x20561e988138c32 0x165e2cb86570a01 0x15a232bc43b0891 0x14ea40bc54905ae)) (q (w 0x195430f44ab8956 0x176c2e848198c9a 0x14c417d828e9037 0x207e338860e903b) (w 0x1c0c3af84b30ea9 0x208e14d82609043 0x1842412c81d0e6d 0x57c1ea85b50cc2))) (q (q (w 0xcae19583da8b6b 0x159a308c4070e9d 0x6640be48278a92 0x20ae20386b69053) (w 0x1502411c2411045 0x18d4304482d8a56 0x20be0fd83730b9a 0x14fa418c5290a7d)) (q (w 0x93c13548338a56 0x20de25b8540906b 0x173a41cc1bd04e1 0x197a2e7c1fb0b26) (w 0xa3a41dc5d30ce2 0x77c145483d8a62 0x210616c8568907f 0xda61b3838706d1))))) (q (q (q (q (w 0x174a1c3c2070401 0x1dec00848438ce2 0x185431c85d68ef7 0x190c32a8612908b) (w 0x212623283d3108f 0x212e350849f0d31 0x14ea426c2f30401 0x18e430a484f8a4a)) (q (w 0x2146292853c8c2b 0x1122429c81f0cbd 0x19d43244855833e 0xa4242bc63f0c93) (w 0x13fc1e948598a62 0x17362e681fa90b7 0x113242ec5250a7d 0x8f242fc19f0876))) (q (q (w 0x7cc0f882f9040e 0x53420d48618516 0x1604350414d878e 0x1b46368801090c7) (w 0x15ba432c0c90275 0x196c2c448678a92 0xb4416b820090d3 0xc434860490d7)) (q (w 0x196c302486986e6 0x21be125826c90db 0x17ea438c5270a79 0x11b2307c60f0ce2) (w 0x1344237487389a2 0x21de120827c90eb 0x21e616982db0401 0x2722c8c5930b21)))) (q (q (q (w 0x834100409d849e 0xa4c136826b05e2 0x94428a45938496 0x21f631c862090f7) (w 0x31441a487f8bbe 0x22061288200906b 0x220e3aa83210e9d 0x1d12442c52307cd)) (q (w 0x2212443c741099e 0x21fc1f448858772 0x1fe629187f89113 0xa02445c5510401) (w 0x18e42ff488d90fe 0x16c62ca85b08bff 0x1ab2447c321079d 0x162400146ad8162))) (q (q (w 0xc8439545898b16 0xc8439d458b8e4a 0x92c13448918e82 0x17862ca85e09127) (w 0x98244ac1dd0401 0x225e05a82990482 0x224a2cac5950bb1 0x172c0fd45d9838e)) (q (w 0x181630283728b97 0xb3e16a82cf0401 0xd7244cc75b0d62 0x106a44dc3210942) (w 0x153c21e889d8296 0x174c33885aa913f 0x228632085fa8ba7 0x9aa451c02704d5)))))) (q (q (q (q (q (w 0xa7438e420d841a 0xa6438f48a58546 0x982452c8a50e6e 0x19542fe48a7816a) (w 0x1ab2454c5ad0bfb 0x134c23746ad816a 0x22b640f85aa9157 0x160c00148af87a6)) (q (w 0x1f8c2e845838b0a 0x1fac3f883ec9163 0x22ce1dc852301da 0x222a446c88d07d9) (w 0x22b408c44cb8996 0x6bc453488b87a2 0xa7438148b58356 0x78438148b78e02))) (q (q (w 0x16662cc804c9173 0x22ee29182e90505 0xdcc30085850b31 0x16662a485708b0b) (w 0x9ee14184f704f5 0x11408e428385c2 0xf141298514917b 0x22e645c8736917f)) (q (w 0xfca446c5231119 0x18409d48c18782 0xa1443f83ec9187 0x10242a142858a46) (w 0x231e2bf8744918b 0x150a464c81b04bd 0x19d431f48cb880a 0x2061138080919b)))) (q (q (q (w 0x233e1f684fb08f9 0x1ff2468c0b10d5d 0xf6a469c0b1084a 0x23561ff853f0a0e) (w 0x9a2418c3f91061 0x82c2b3850f040e 0x235e21283d08417 0x50e0a08143105d)) (q (w 0x42246cc3ff0a7d 0xd8a003c007000a 0x228c44941098c1e 0x204c1e8460f8496) (w 0x10ec2b948a38fbe 0x237644183d291b7 0x1502412c8250d9d 0x20922a0c4050962))) (q (q (w 0xd7a412c0df01d2 0x1f941af48a19142 0x237e22b84888fcb 0xfb2255c4050955) (w 0x147c1a187fd1026 0x8c13647fd8772 0x118a011c0cf0276 0x193c24048e190ae)) (q (w 0xa1431084fd0c72 0x113a142c51f07da 0x211c2304621875e 0x2396266856691c7) (w 0x50a326c6550c99 0x1954321407180e2 0x149c253853a8c87 0x239e287826a8cab))))) (q (q (q (q (w 0x23a61e9809f0ad2 0x6cc28788e508cd 0x1232233c27104d6 0x1972472c1cf067a) (w 0xfd446048eb8fc6 0x214e42983d09183 0x23b63d583430f19 0xfb423288cd0c31)) (q (w 0x233622983430642 0x9a21c3c221070d 0x14b424648ef8a22 0x23ce1d5836291e3) (w 0x113a47ac51104d9 0x164400148f78712 0x57c03281428b23 0x1b72032c18902ba))) (q (q (w 0x6020a1c74501ea 0xbe4426415d80f2 0x21360e4826c8313 0xf4c1e7815702ed) (w 0x19d4330860d0b72 0xc841f586190c3a 0x8a414645b98772 0x152417c85710453)) (q (w 0x89414846198a62 0x11fa112c24b0526 0x834136447f88a6 0x17a62f585e8841b) (w 0x84430ec1890525 0x9ac13488270246 0x14c4125861910d6 0x23e622984808cc3)))) (q (q (q (w 0x14c430e48fb8686 0x23ee28f88fa8c3b 0x23f6125861910d5 0x42e086800b0215) (w 0x1122086c03f0519 0x2e446b48ff8852 0x240e11185989203 0x16f2451c3b91145)) (q (w 0x21b42f745bd8bd6 0x1f52436c32906e6 0x241e2be89058b02 0x242612581011039) (w 0x242e37080f50e91 0x132c10082f50ae5 0x15d42818576921b 0x1b6c07a87428aeb))) (q (q (w 0x1e4419087ba8aef 0x92c127810e921f 0x1fe1d3807e821f 0xd5a040c03d0101) (w 0x131c2734357862e 0xd4e18b8352898f 0xd5222cc31b08b1 0xc641e44355862e)) (q (w 0xcee18a833a8793 0x135a19cc3150671 0x131426c44d7898a 0x139e295829289b3) (w 0x752488c52b0a79 0x6b40eb41d5835a 0xca6186832883af 0x6e21a6c30f0699))))))) (q (q (q (q (q (q (w 0x130422a41b98356 0x6ee0d581ba88ab 0x12aa3f0c2990fc1 0x125c47d49138a4e) (w 0x22ee07a88ba91f7 0x2092105c2d70415 0xa643f3482581da 0x164e11285928fcf)) (q (w 0x1fa2466c51f1199 0x163c00147e98356 0x161e2c380028b1f 0x242001c58d0005) (w 0x167c048458d8b3a 0x2462d080908b3b 0xdca0fdc5c903f5 0x180c1b9459f8c02))) (q (q (w 0x172630383728b43 0xdca300c60906e5 0x18f422a43738c16 0x115631d84548c07) (w 0x151a280c6590a01 0x19bc2a346078cd6 0x151e33685468c13 0x16722c6c6750b19)) (q (w 0x19c4280459d8ce2 0x16be31c85ae8a03 0x2422ddc6390b75 0x17ac2db40918c72) (w 0x7ee33381fa8b6f 0x11522cfc6670b3d 0x19a42d244558cce 0x161e33485868b4b)))) (q (q (q (w 0x17ba2d0c6690b41 0x196c2fa45eb8cb6 0x17c632985f08bdf 0x1722001c6530005) (w 0x18d431945c98ca6 0x163e31a858e8beb 0x16ca300c6350c01 0x178c2cd45b38bc6)) (q (w 0xdee1bd80108b37 0x4218cc3190021 0x1bac0084315862a 0xc5e18b80108bc7) (w 0x4218dc31b0021 0xdf4008437786ee 0x182e383801086fb 0x42319c76d0021))) (q (q (w 0x1d3400846358eca 0x18ee3bf80108c73 0x4231ec7770021 0x1dc400846538ed6) (w 0x196e39180108cb3 0xdfa008c6b50021 0x241bf400f801e 0x36006837e8013)) (q (w 0x11521bfc1b10c05 0x125c46644558362 0x40c07e86388c07 0xb0c16286c48ccf) (w 0x34007877a8cd3 0x1dea335c7cd0012 0x9fa336c10301fa 0x1232337c2e901ea))))) (q (q (q (q (w 0x9fa338c1e10a66 0x10dc00646758bc2 0x8542b446b58862 0x1434383c4d70dd7) (w 0x1fdc1ee83e10716 0x1d36110823c8e47 0x154410682df04d5 0x20ec12f42df8a1e)) (q (w 0x1d960c4883c8aa3 0x1dae14f82a50e39 0x1db639283430e59 0x219c2b9822d05fd) (w 0x10ac30047718a92 0x9043374777885a 0x9b23bfc7310e8a 0x20ee12587f78382))) (q (q (w 0x2336398849f0e55 0x24563a0849f0e89 0x245e24f84a50f09 0x1f0248cc51b0fbd) (w 0x159248dc495093e 0xf6c1c587078e0e 0x247e3fd8549123b 0x4fe122813f0b19)) (q (w 0x1cc0bb807102f1 0x23243fc407182f2 0x163617482970482 0x248608180fd0c15) (w 0x248e1de83bb10d1 0xf5a492c0b107ad 0x97a493c11f115a 0x216e421881f10b6)))) (q (q (q (w 0x9fa494c5490ae5 0x38e071892b8492 0x38605280e10231 0x15a2496c4ff04fd) (w 0x2842c7492f8a9a 0x3400786389263 0x118c37949338012 0x5ba49ac1ab0362)) (q (w 0x133c230415382a6 0xc4418683ce82df 0x24e6125826a926f 0x120249dc2fb1251) (w 0xc94491493d806e 0x24de49b83d107ae 0x199201ac0351279 0x114c230493d8b62))) (q (q (w 0xe161c28460927f 0x159247cc51911f1 0x146423f4941899a 0x14663ad893288ff) (w 0x12f625e84c108c1 0x3c004800d0ca5 0x17f41b146538f52 0x183c0e5475b8b5a)) (q (w 0x178432841cb9126 0x250e40f83d29267 0x224a4a2c6410979 0x190423049478422) (w 0x3c006863c9293 0xcec1b3494b8f92 0x132422c433b86d2 0x116611684c686d3)))))) (q (q (q (q (q (w 0x9aa0e5c8fd0395 0x159a264c0d7059e 0x152447e81cb128e 0x159e05888d68397) (w 0x251e07382e904fd 0xe461ca839108f9 0xa321cac1b304d9 0x26c1e4494d83b2)) (q (w 0xc2d380f88137 0x10e41d6844c8007 0x10e62bf871681f3 0x16602c80cf0275) (w 0x169e38d857b0e2d 0x1c6a4a7c5310b31 0x84441349518afa 0x846449824b0eca))) (q (q (w 0x92c38a826b0242 0x8424a9c71511fa 0x255638a821191fa 0x255449086610045) (w 0x8e38a824b12a6 0x1c0a330c4091065 0x1bfc3308719054a 0x102442e40238046)) (q (w 0x1c1a4a9c7191243 0x1f644a9495588d6 0x1c0a011c0230e06 0x102429f44398872) (w 0xf5427c85628fb3 0x191432186150ce6 0x149c29f43d588c2 0x15ec38c44f98812)))) (q (q (q (w 0x1c5c011871b1242 0x158e25287168047 0x1c5a339c0090c15 0x4ea4a9c70f093e) (w 0xca24abc1350076 0x15e24acc5830bda 0x126438b407f80fe 0x2576214892892b7)) (q (w 0x1f7a03fc50f00fd 0x8b4114495f8fc6 0x316062860a8453 0x139a4b0c51f0fbd) (w 0x436125852b021a 0x258e2a488fd0ad1 0x7a2492c3211249 0x129c29e4965807e))) (q (q (w 0x206423e49678a4e 0x114c0b7496987d2 0x206640c848082df 0x132a4b5c5251251) (w 0x6242ba85730452 0x25b619088488997 0x159e35585670e35 0x25be1fe832f07b5)) (q (w 0x233e3f18649119d 0x15d24b8c3ff10b9 0x257c2d449738446 0x25d62fc836092bf) (w 0xf4a4bbc3ff1065 0x45c1f648e391c6 0x184c3f185fd06be 0x45e1dc83d30c1a))))) (q (q (q (q (w 0x10a4147850f0ae5 0x1f8c1f683e701be 0x25d61a189750a3e 0x23a405882d90d55) (w 0x1c6c2fd881f07a6 0xeac190857f06c6 0x124425387170e1e 0x20c438683b91222)) (q (w 0x1c2402588d90e16 0x22dc295853f080a 0xaa438c82a30dfe 0x25e601186890e06) (w 0xfb407482fb0d91 0x25d41b085f90fc6 0xee448884910756 0x147c02588d90e16))) (q (q (w 0x1c244bc87110686 0x22dc295853f080a 0xaa438c88310e1a 0x1c5c01186890e06) (w 0x21bc0d9860292eb 0xc8408b809f022a 0x4561a1851f0772 0x2222ecc2d50bb1)) (q (w 0x204003821f00c6 0x10ec21b844103d2 0x132c30e810d051a 0x1c540d285d90312) (w 0x11dc4ba86770496 0x101438481150e1e 0x14ac29f88d90e16 0x244424888310e1a)))) (q (q (q (w 0xa8c37f82a90e32 0x8c34488b70e06 0x1c4b18566800f 0xfb430d881f0e2a) (w 0x14fc20287090686 0x14ac46c870b0772 0x20c4386851f116e 0xaa438c82a30dfe)) (q (w 0x1e01186890e06 0x1410085d901b5 0x7a417885930016 0x139c11282910d92) (w 0x1c3c00380df01d2 0x92c38a8477022a 0x20c438689110922 0x101438488d90e16))) (q (q (w 0x1bfc45b852b0a7e 0x1c0c15487190546 0x1c6a003c0230d12 0x1c5c38a857f0396) (w 0x24440038711094e 0x1c6445b82a30dfe 0x8c34487030552 0x114c2498462800f)) (q (w 0x18e06a80c48047 0xf42040c3ad088d 0x9f2044c411082e 0xfb2062c1ad035e) (w 0x176c32e40d581da 0xf6c01483dc81b7 0x105e02b8864822b 0x112a220c0af0231)))))))) (q (q (q (q (q (q (q (w 0x124429e44638752 0xc4418780d48acf 0x211412f45938a46 0x15d411781808bb3) (w 0x203e200880e90cb 0x9ba45bc5810ee9 0xd3c24341c98392 0x9c21a7c52d09c2)) (q (w 0x1b43f744878386 0x1fbe45b874a80db 0x15d245bc0b904bd 0x152442049758876) (w 0x19d633a862292f3 0x20324bdc2fd11b5 0x15244bd497d856e 0x1fc408c497b8a4a))) (q (q (w 0x25fe05888b28fe3 0x1760ce805d0261 0x1dd20cec5270a75 0x1de24c0c77d0afe) (w 0x20524c1c7ef1242 0x1da43b38593016a 0xc3418883f907fe 0x26162ff835e902b)) (q (w 0xfce1f8804107e5 0x1ace35982d911d1 0xba40bb85bb0bbd 0x16ee14e80e7128e) (w 0x1aca4a3c19b0891 0x205439083d30162 0x207c3be830d0622 0x102434885930c36)))) (q (q (q (w 0xc4405a83d28d67 0x12c08e4721861a 0x195e0cf8656902b 0x14942b784590ae5) (w 0x20da4c3c0f908b3 0x3341ee48378816 0x262e28685689313 0x23c24c6c0530261)) (q (w 0xd461a8845703c6 0x462478c24104bd 0x22be1868311115e 0xc621f0c32f07c1) (w 0x115c238498f878a 0x264e0c286209323 0x106a2ecc5d907a5 0x97a20dc4310a9e))) (q (q (w 0xe7c2ba454f9086 0x21743bc4995873a 0x85426c49978fde 0x26064c0874a89b3) (w 0x1d9c4c085550d65 0x265c1fc83ff0ed2 0x1ace39c87ef0ef2 0x186a39cc8ad0235)) (q (w 0x7840f847699292 0x25064a084608fdf 0x20424c0c25b0a01 0x78414848118816) (w 0x26663f183e6932f 0x266e0e180c104d9 0x101c4cec0610271 0x14c417d8294933f))))) (q (q (q (q (w 0x21be0e1886e9343 0x1ec24d1c3d908e1 0x1e824d2c7a30a3e 0x1f5a4d3c7510afe) (w 0x26a63e9875f0afe 0x9a24d5c0b50fd5 0xa324d6c1c3049a 0x14cc43d49af8a66)) (q (w 0x14ee1ff853a90f7 0x2d435888410e3d 0x8740ea49b18162 0x19c210ec47d0902) (w 0x2ec2c849b388ae 0x31c04e49b58156 0x141c46d409d878a 0x12943e049b78a1a))) (q (q (w 0x6244a7449d893a 0x26e61538538929f 0x3b429187f504fd 0x8024ddc7e30bb6) (w 0x159410a89bd8562 0x244a549bf8ad2 0x61c220494b8f92 0x91400f80028883)) (q (w 0xf3412f82650482 0x26ce25489b28007 0xe9e11783a7098d 0x1f8c140803907d9) (w 0x3dc332865d0bc2 0x177c43e87de9383 0x148c3fc80f51387 0x271e3008546938b)))) (q (q (q (w 0x24f608c893d0a71 0x1b8a301c3b90c05 0x24c2f149c9896e 0x764435860f04d6) (w 0x1bdc273810d051a 0x72a273c52b0496 0x21ac1348189037a 0x183e12586f705f2)) (q (w 0x9a430781c30dc5 0x92c37b82f910d6 0x183c27386e28c1f 0x183e202885c89cf) (w 0x1be24e5c20903d5 0x139e27386fd0afe 0x1bd44e6c4ad0dc5 0x139e27386e8939f))) (q (q (w 0x6b428f83430901 0xc8423249d18362 0x1be24e9c1b10356 0x139c37d89d58b02) (w 0x275437444e78dd2 0x20ee067883a93ab 0x7c24ebc57d0dd1 0x7b2010c1c10042)) (q (w 0x10a41f549d98442 0x237e0f288de93b7 0x1ad400780090bc5 0x14bc21a89288bc7) (w 0x14e406d828093bb 0x1ba206dc1af035a 0x275437d49df8b02 0x1be24f1c85d13c3)))))) (q (q (q (q (q (w 0x14b446d49e5893e 0x15144e882e10dea 0x17842808649018a 0x199432f865d0d8e) (w 0x6bc06d853901ea 0xa7c1dc851d0362 0x36e25286f8818b 0x1b9c06d80c50dd1)) (q (w 0x1bb420486fb09ce 0x1bc420086ef080e 0x2142062c9e307f6 0x275437d80db8922) (w 0x278e42886fa87f7 0x3b414049e793aa 0x1bbc18e88d493d3 0x21f406a83b908ca))) (q (q (w 0xd0c325864f0c82 0x1bd4378852111f6 0x12b441886ed0de6 0x279c37184b70966) (w 0x1a1c4ea86fb07f6 0x6c40d581ad018a 0x2142062c4e70dce 0x14b42cc43fb896e)) (q (w 0x23561c5833889cf 0x1bd44e8860f0dd9 0x23844e849d5939a 0x1be437986f5099e) (w 0x1bb437184b3095a 0x6c40d584911392 0x279e296857291c3 0x21724f5c4cf0df1)))) (q (q (q (w 0x275c37d49ed8806 0x2636081898c93df 0x12cc37989eb1269 0x1b8c29e89eb8922) (w 0x27ae4f586e293e3 0x27bc320852513e1 0x273e4e889ce93e3 0x1bb24f1c9d713c5)) (q (w 0x27544f149c99392 0x275c37d89f10c96 0x6b414c89e893ab 0x278e06286e5035e) (w 0x17744f189110dcd 0x12444eb86fb13e2 0x100c2a149e993aa 0x275424889e90d0e))) (q (q (w 0x100e37789d70df6 0x27aa42bc85713a5 0x192c4e749d38c82 0x2724462849113a6) (w 0x14e24e4c9ef118a 0x238429e49cf8536 0x225c40d89e291c3 0x206e06286e50356)) (q (w 0x274e4e486870806 0x274c373852b11c1 0x18542ab83d091c3 0x22d42e885d70b2e) (w 0x2d447086fb054e 0x100c1dc89c90d0e 0x31437281b1035e 0x1b9415286e88807))))) (q (q (q (q (w 0x85c26b4557818a 0x101c46148b5871a 0x1bb442b89d09187 0x12cc25b86f50de6) (w 0x14ac29e8491095a 0x278242bc6e70dc6 0x215c40d86871242 0x14341ef481b93c2)) (q (w 0xadc266831d0ad6 0x97449a8465013e 0x192c2ca864104c2 0x1bcc37a88fb0ca2) (w 0x12dc25984ad0dda 0x6c40d581af035a 0x206c37780c50dca 0x214424884030dfa))) (q (q (w 0x206c4bb86ee8363 0xa644f686868a1b 0x1b9c0d880c50dca 0x1b8c40d86ef0a1a) (w 0x1bbc20086568363 0xa0407a86c71036 0x4ca0d6c1af035a 0x6b4343413380c2)) (q (w 0x10044c583dc835b 0x97404f82b70a1b 0x6b42ee88431046 0x206c37781ab035e) (w 0x6c437d84030dfa 0x6b634380c50dca 0x1ba21cec39d089d 0x143406686a90586)))) (q (q (q (w 0x143606286e5056e 0x15ae21886f70bc5 0x134437989e51269 0x253c49483a50ad6) (w 0x1fec26682150312 0x15ae37b8531101a 0x143412e85d50c86 0x100c37e81ab035e)) (q (w 0x6c437d881b0dde 0x1b9c34380c50dca 0xbdc0c041ad835a 0x178e29988de8a1b) (w 0x190c4f1856b0dcd 0x9742e885d50bb6 0x6ac0d7880d056e 0x6c437d84030dfa))) (q (q (w 0x155c0d680c50dca 0x1bea062c1b10df6 0x147c37a851b139a 0x146c37d853d018a) (w 0x1bc2062c0c50a2e 0x4ea062c0c51062 0x277c37d41ab80ae 0x1a42062c6f9018a)) (q (w 0xc4c1bf41ad9306 0x6c61898454835f 0x6b2189c5930359 0x125447c437f8e42) (w 0x115624a847e8807 0x4fa23fc51b0a71 0x148c33740a7814e 0xb7e2a482de827f))))))) (q (q (q (q (q (q (w 0x26aa06ac52301a9 0x146c45144958532 0x155e45781ac8a2f 0x16ea2b5c51f119d) (w 0x148c4e04593831e 0x132e29884ca8b77 0x122e2458505091d 0x19fa247c24f1335)) (q (w 0x19da2eac71900be 0x1dea028c06300a2 0x24c2328c71900aa 0x2102337c0c5015a) (w 0x35c343c2d911ce 0x1a464c083d281af 0x1aa62b688b502e1 0x15464dc82a70aa1))) (q (q (w 0xf3a363c1b704c1 0x4261dc83210212 0x113a371c0c512b1 0x3941f646e58766) (w 0xefe28f8343077e 0x462373c5311275 0x33c33346e992be 0x1bbe07687fc8ddb)) (q (w 0x1bc628d851f0f85 0x114c23ec34308f9 0xa84076811a8de7 0x1d2448486e08deb) (w 0x37237bc7350d4a 0x21a2002c00b000a 0x25841f380e50692 0x18b4217400b818a)))) (q (q (q (w 0xd0c1f645a18b42 0x168c05e46f98a3e 0xd822d1c0c50b06 0x1bee19f88850726) (w 0x246437ec8eb08fd 0x1edc251878c8e43 0x138c24544a3922e 0x146c28e873e8917)) (q (w 0x15e627185789037 0x206c3a385230f59 0x215e0ed81ea9037 0x168a1cec39d0891) (w 0x21a607680f101ee 0x22be1d684370895 0x5b411582131379 0x84e0bf882902d6))) (q (q (w 0x1592115c5f70699 0x20a638385f789a6 0x233e074818f0239 0x160a032c0c500c9) (w 0x3142c34583818a 0x237e06289228b0f 0x16222c8c0c50b21 0x3142c74589818a)) (q (w 0x173606285cc8b1f 0x173a038c0c500e1 0x3142e545cf818a 0x7ee06281fa8b97) (w 0x20ba470c0c5126d 0x314001482f818a 0x31606289b48007 0x239e25684b30f61))))) (q (q (q (q (w 0x23ae2c785c703ad 0xd42c785c703a9 0x16fc0dd41d5811a 0x784254848891f3) (w 0x1494433490988ae 0x271a48cc749122f 0x207c28088e10826 0x248e229896c91c3)) (q (w 0x24c629180ed0dd1 0x16441b949358162 0x147628e89ce926f 0x1ae249dc50f0ac9) (w 0x8540b84959815e 0x2284230495f842e 0x97c00d87e89143 0x3a4374496184ba))) (q (q (w 0x7fc16e496d831e 0x764440497783fa 0x14ac145828f1103 0xa2c44087649303) (w 0x220616188b68ecb 0x22de2c0857b0ec1 0xf7a4c1c533132d 0x12b438a498b81b2)) (q (w 0x9fa4cbc5270a7a 0x904291829901da 0x242629989089337 0xd3630285ef0699) (w 0xb3421284cf07a9 0x17be259885087ab 0x232a12bc2570a29 0x13f423e44b18962)))) (q (q (q (w 0xa344b2828e9197 0x131626287fa92cb 0x164411549ab8fa2 0xa0427f80d48457) (w 0x10441c98936936b 0xfb41ae808d0702 0xc841e983cf07ce 0x2363b984bb0772)) (q (w 0x1784076892d01a9 0x12ee32e87e30cca 0x4523b9c4ad10e1 0xbec46d48718782) (w 0x13ac379492d8a62 0x1f8c37c49bd9136 0x8742c785c69383 0x1ed42598714938f))) (q (q (w 0x17fc30a808c8e2b 0x191402480470fc6 0x133c23088a10c7e 0x114c28f83430f92) (w 0x1e2c19089970f7e 0x1ea420484050d3e 0x214424888310a7e 0x23643cd84c50fa2)) (q (w 0x23642887150a4a 0x131605a832110b5 0x164234fc3b70a29 0x26aa38ac0e501d6) (w 0x1f2404687cd0af6 0xcc01889b4811b 0xecc206478b81da 0x16423cdc44b0892)))))) (q (q (q (q (q (w 0xab40a247a98072 0xab617185ca828b 0xad2012c0250671 0x3c0a3855305e2) (w 0x1ec30582cf0402 0x234125807500f2 0x1ee21d86e680f3 0x146c0c780e91279)) (q (w 0x16441a583ec856b 0x89c0f442f18e2a 0x268417d8181007a 0x25e43e2403d8336) (w 0xe141e741e98d7e 0x25e44834227864a 0x10ec01e43398d82 0xe160cb804c807b))) (q (q (w 0x154e2e48629084d 0x109a3dac52d10cd 0x160419c437186e2 0x1d1403d86dc8673) (w 0xad43dfc581120e 0x25e44a847c9800e 0x1f243e6c0b10d56 0x65c3c585848f93)) (q (w 0x2241c18321064e 0xf441e987eb0dea 0xee406a83970626 0x1f3428d80ed0fbe) (w 0x207c32e87e30e26 0x19942f085b10cbe 0xc4e00387c908fe 0x161639b807b0d9d)))) (q (q (q (w 0x64c0c681450121 0x164402680e30492 0x1e2c1b985b30b36 0x2241c18321064e) (w 0xf441e987eb0dea 0x1f7c1dc80d5072e 0x1c0a026c51b01da 0x59404240e38626)) (q (w 0x18c028807502fa 0x1e428640518cee 0x71c0a4806b0402 0x1ae137816d02e2) (w 0x18c16781c90c15 0x5fc0f381e5028e 0xbec4d0843b007a 0x38c38786ab0336))) (q (q (w 0x92c06f82b50d92 0x1c39080ed0e02 0xd6c3714063811a 0x65403140758032) (w 0x3940758075023e 0x38c28d872107ce 0x1f8c33285b10e0a 0xf441e983830cba)) (q (w 0x11fc32f881f0772 0x51c3394063800e 0x5fc0f383b10296 0xbec4d0803d0cee) (w 0x10341b0844d0096 0xdcc1ac838f0726 0xf2c29a87150dc6 0x1c14071811107c6))))) (q (q (q (q (w 0xe0c33185ff0e26 0x10a41dc83d107a6 0x11fc32f881f0112 0x1c15a86c90336) (w 0xf9407580e501be 0x3b4380824b00c6 0x92c035403d811a 0xbdc0ae406b811a)) (q (w 0xecc028806b059e 0x1c2408f81970cee 0xf400983230032 0x1c3c06f80ed0e02) (w 0xf4c33285b101c6 0x11fc32f881f0772 0x1b240cd80630852 0x4e0468007056a))) (q (q (w 0xe5c00c835b10d9 0x1c6a01ec3ed0236 0x4c35588d700f6 0x22401e80ed0e02) (w 0x146c15a86c900c6 0x16c4389870501c6 0xe0c32e87e30cca 0x207c1dc83d107a6)) (q (w 0x4e003847f0cbe 0xe0c3ef80890079 0xf61dc83d107a6 0xce2009c0130e05) (w 0x26541da40518162 0x1aac4bc85a680c7 0x1cd2009c0130162 0x1ae38e86cb00f6)))) (q (q (q (w 0x1d616081b504c9 0x1c6c11f82c50aa1 0x1c0c03cc07b103a 0x37c28d86ff016a) (w 0x3a436480ed0e02 0x21600980070e42 0x46c49e80330709 0x146c2cd871507da)) (q (w 0xfb406f807881c7 0x1c040718373072e 0x146c193804d0642 0x19942d885e10cc6) (w 0x1c4c382865d0fc6 0xee41e883d30706 0x197c40f80850112 0x1c0c15a86c908fe))) (q (q (w 0x4c37f80b5000e 0x3b403c8700810b 0x1b24042803d01be 0x16c428d8703056a) (w 0x1c1432e87e30cca 0x207c37f80b50e26 0x4c003847f0cbe 0x1a0c4bc86a48027)) (q (w 0x1ec36940798d16 0x84439b40858e76 0x1b3a071c08d0ec2 0x24da0a4c6110cae) (w 0x24da0a5c323067e 0x57605b841f0846 0x11241d483630c21 0x210435741658896))))))))) (q (q (q (q (q (q (q (q (w 0x92c42c417d8a92 0x71e2be817f8e92 0x72626184c10b2d 0x1b620f2c4070f21) (w 0xca20f3c74100f6 0x18a42cf85f1067e 0x8461c184270c4a 0xcfc1a18601035d)) (q (w 0x17b41a481b08493 0x165c124832910da 0x6c61c182110ab6 0x1a841d98407089d) (w 0xa52124c67d0f1a 0x2344a7426f8a62 0xbde0468188852b 0xc4e210841d0c09))) (q (q (w 0xb9617282eb0b95 0x1b8a175c36d06e1 0xd6e1e883d30706 0xaae20982ab0c11) (w 0x5720a4c1490d1d 0xdc6190888f097a 0x9f613e82af0b2d 0xabe1dc833f06e1)) (q (w 0x134c29881891251 0x2342a485650e8a 0xc7c1a2814a8313 0xfb407980c486e3) (w 0xee418f837106e6 0xc7e216842b0156 0x2421c2c19f0d4d 0x1044213409181e2)))) (q (q (q (w 0xece081863a8763 0x2134106861d01fa 0x1a943dd87490496 0x11b2213c08d0e6a) (w 0x2a40ae444d8a16 0x14b427188668153 0x24aa236c86b02bb 0x11b43ab44c181e2)) (q (w 0x802236c08d101a 0x23443c4201811a 0xb3e04682ce8987 0x21aa1c3c08d070d) (w 0x234486450b811a 0x166e04688fc8a1b 0x222cfc08d0c39 0x2340064009811a))) (q (q (w 0x3e046800e801b 0x13222d3c08d0d69 0x2340e544c9811a 0x172e04689628397) (w 0x26fa265c08d0995 0x23410945ed811a 0x17c604689808427 0x1d92300c08d1129)) (q (w 0x91c13e408d811a 0x4d407d863a84fb 0x18a6004865a8c3b 0x135a32dc0a907a5) (w 0x205c2238565075e 0xbdc2b944d78a92 0x152440b86738a62 0x1a2c352868d0cef))))) (q (q (q (q (w 0x1b8e21185a08d6b 0x1c1a37ac4070891 0x67c22587158712 0x1dc23b2c5490aca) (w 0xb443b286db0a5a 0x4c3444765901a 0x1f262bd86a08027 0x26e23e6c8b70eb9)) (q (w 0x1c7c34780b510a6 0x90414d85ba8fa3 0x213646187908b77 0x214e1cb839306b9) (w 0x312435c57b0eb9 0x204c37c486d8b76 0x17403f81809027 0x263408082fb103a))) (q (q (w 0xdbc217407f8a62 0x3c305436d86da 0x6f426540098012 0x1cdc125859b1126) (w 0x207c32f847f0542 0x210435880b107a2 0x146c1dc868f0fa2 0x1f342a487030852)) (q (w 0x132e2cd893886df 0x182e284824d0ee1 0x180c3a7861109ad 0x1dc429687570fa3) (w 0x6cc0e182d10eaa 0x3d4305826d04d6 0x1cdc214819f0d9e 0x1d5243cc7030996)))) (q (q (q (w 0x70c06f88958c06 0x9b43ab81810366 0x15d4284852d045e 0x1d5a46bc2fd1252) (w 0x14b40d981c3112a 0x182c3b880f504da 0xb4428588d70d9e 0x21e4461874f101a)) (q (w 0x1c0c21484cb0e6e 0xe242b24879813e 0x26dc4ca889f0a32 0x1d5a44ac54905fa) (w 0x3d4296865d1382 0x1b3c39b87710a3a 0xb6c26188950ce6 0x1124308880d05a6))) (q (q (w 0x2e435881a30896 0x10a41dc88790e3e 0x10b403248798a92 0x57c33c86cf00ce) (w 0x1d2c0c281a7033e 0x37c3fe814880cb 0x14b411787570302 0x5cc17e89290aea)) (q (w 0x184422441498222 0x14b41f687570686 0x524367877101ea 0x142c39b821900ca) (w 0x203415b82d10b36 0x10a428d88410d62 0x1f8c30b85b70a92 0xdbc43c83d10c1a)))))) (q (q (q (q (q (w 0x17b2032c3b90f9a 0x15cc433822d0a92 0x57e2a485310293 0x273c39b85b78852) (w 0x21e41e8881f0cbe 0x19438f851b0772 0x1a32032c7cd06de 0x1b2a1b7c71d016a)) (q (w 0x21b238ec685016a 0xd410e486d8772 0x164401983ec806b 0xaa405280e9119e) (w 0xfb210ec51b0772 0x3d445d84c10f52 0x1ea62d0837305d2 0x230c02286fb0f21))) (q (q (w 0x1b8406f819f0262 0xee41cb842d07da 0x264243cc71b0a36 0x241c03248958952) (w 0x4ce2038132919f 0xb9c23dc47b03ad 0x235e1f2827f0502 0x8762d0821d06e5)) (q (w 0x76431d82cf0fb9 0xa34083810511fb 0x92c29882fb103a 0x24a427185ec820b) (w 0x2436296810790ce 0x218c032492b8a92 0xe414188da926f 0x8ae35f822b0a5a)))) (q (q (q (w 0x197c40f805107a1 0xee449b82a908fe 0x151c280405180ca 0x13041f688d705c6) (w 0x2f44348001011e 0xd141f64001835a 0x10b421587a8811f 0x1c2420384d6817b)) (q (w 0xa0e02888cf0852 0x230a46bc5810e89 0x201c3b24937833e 0x146c1cb8399085a) (w 0xa7c23f865d0c92 0x1d96214845b11ae 0x24de35389370d6d 0x67c4a7c8c30f19))) (q (q (w 0x1ea421585810dba 0x19742f087e30eca 0x235c14f847f0cca 0x19428d83b9013e) (w 0xa0c08881ad119e 0x116c1908325064e 0xa7c3a2405180a2 0x207c2c0865f08fe)) (q (w 0xee402883d10507 0xa0c1e7405180ca 0x14603283b900a2 0x182c141c2fd1251) (w 0x121c136850b0a12 0x76c0f844878386 0x15d41d381808ecb 0x1434100852d05ea))))) (q (q (q (q (w 0x219617e88648303 0x1eda4a8c6f90f61 0x27c2c08717090e 0x11fc32f881f07a2) (w 0xee402888d7053e 0x19dc46780650852 0x1cc2028c8cf0852 0x1a2a4b1c6a1016a)) (q (w 0x260635686830172 0x264639580b50d31 0x207c1e8858112c5 0x1443b5847f0cbe) (w 0x15e24cbc3b900ca 0x1922bcc52d05fa 0x68c37a49a191ae 0x1c224dac58b1357))) (q (q (w 0x201c0eb49ab9356 0x7e413e83970732 0x165c20c85470b42 0x9720fcc5c70c92) (w 0x146c0fc845d12fa 0x19742ca88cf0aaa 0x163c436863706da 0x1acc1e7801d0b76)) (q (w 0x197c40f83d10156 0x2684120813f0772 0x1dac23f86650bc2 0x25420fcc06500a2) (w 0x130c432857901be 0x7e436c8329101a 0x18dc09f836d0346 0x26d443682410be6)))) (q (q (q (w 0x19942f086b30852 0xf3c00e865d0fc6 0x11fc32f881f07a2 0xee403280510ed6) (w 0x26844678549132e 0x2f442a86ca83f3 0x162c3958407064a 0x1b0213ec4290772)) (q (w 0x9f405c836d8b02 0x1784359851b03f2 0x7432e87e30cca 0x197c40f83d1079e) (w 0x194028876b08fe 0x764d089970772 0x6020fcc4db0ae9 0x3dc047418190ca))) (q (q (w 0x9f62c08730811f 0xe1220cc06500a2 0x160438b43858346 0x265444f894a8a8f) (w 0x134410082fd136e 0x159436e82d305b6 0x1b042a4880d0896 0x2e409f83850b02)) (q (w 0x268400e84190482 0x19942f088cf0852 0x11fc32f881f07a2 0xee403280510ed6) (w 0x258c1e8401d932e 0xa9423f865f103e 0x10662c083b90e62 0x15e605c81a30d81))))))) (q (q (q (q (q (q (w 0x1b7418f894f0e2d 0xf441e7809f0af2 0x197c32e881f0fc6 0x1b9c39882a508fe) (w 0x4440d6851b0772 0x233c028801d0832 0x203200ec42900ca 0x26ac35540518986)) (q (w 0x1942c0801c863f 0x1964bc86b0803b 0x1066154829f0d19 0x41637081050d89) (w 0xee406a82a10df9 0x15f434787370af3 0x1acc20885a1072e 0x8722f9c01d0842))) (q (q (w 0x197405985b10fc6 0x106423f82b50cca 0x10b4359801d0822 0x1b2e3468737043b) (w 0x384059878b0b21 0x3d428d87eb023a 0x13401e40e18542 0x9ec01c85890166)) (q (w 0x1f8c07081750982 0x198c2f085b1103e 0x11fc332865f0cba 0x3d428d85790542) (w 0x181436587c901c3 0x1084359842d06e6 0x5d62f9801d0822 0x5d60ba89070ec1)))) (q (q (q (w 0x5d413dc7bf0b09 0xbc4047822a8be7 0xf4c05980a50b12 0x18bc2f0881f0fc6) (w 0x197c32e83830c6e 0x11fc2a9842f0cca 0x15e407682a1072e 0x146c1dc80790d4e)) (q (w 0x15242aa801d0822 0x2ce431868e814b 0x108c2d083970af2 0x10442f98979014a) (w 0x2960ba86b3003a 0x5f439b84230439 0x87600e81750d1a 0x207c1e983391361))) (q (q (w 0xa841c1847f0cbe 0x10441dc80790aa6 0x10b400e85490aaa 0xdcc07080b280f3) (w 0x87403c84230c0a 0x10440ba80a5085a 0x1cda03cc6b3003a 0x4440be86f70afa)) (q (w 0x9ec3a440a580f2 0x29600e80a5084a 0x1c6a0bac0650ec1 0x25e449b421d909a) (w 0x541b1821d063e 0x17fc1e9809f0002 0x198c2f0881f0fc6 0x11fc332865f0cba))))) (q (q (q (q (w 0x16942e28175053e 0xe0c31686310bea 0x168421784210702 0x1044214851b0772) (w 0x29408886b3003a 0x21aa000c079070a 0x25e443c422b8afa 0xc8c1ae427b8196)) (q (w 0x160c13d84491056 0x17fc1f680f701e2 0x11fc32e86630fc6 0x5d4175829f0c4a) (w 0x41cb83930456 0x10a428d83b9070a 0x29403c86b3003a 0x1b3c2c086dc8003))) (q (q (w 0x201c3aa427b833e 0x19343b0846d090e 0xc7e381851b0c3e 0x15a436788650a15) (w 0xfb406f87610a92 0xc7e28d83b9063e 0x18e428580ff10c9 0x1d842a485690d9e)) (q (w 0xc7e18f80c1019e 0x1b242d2c8170301 0x219436945c58e36 0x11440686fb0a16) (w 0x171446188790262 0x146c1cb83ed01be 0x106a2f9c4290772 0x53c3b8800d0a0e)))) (q (q (q (w 0xb4428588650da2 0x15942b4844b0712 0x30406789050a92 0x17fc1f680df0be6) (w 0x11fc32e86630fc6 0xe6413d831f053e 0x108c2d0838f072e 0x2940008155084a)) (q (w 0x1044214851b0772 0x603c86b3003a 0x2652052c1c31129 0x235c39b427b8442) (w 0xe662a38702863f 0x1f422f9c36d0d61 0x121c13687550366 0x9ec0f545f588da))) (q (q (w 0x76c1c4827b8a32 0x58431c84470836 0x33c133812b025a 0x1dc428385f50182) (w 0x182c2b282d10a16 0x5863b08549101a 0xc2c2c082350cf9 0xd340e8882f058e)) (q (w 0x91c05b83d306e2 0x130405e83ed0072 0x207c3f188bb027e 0x197c32e85e90bc2) (w 0xa7c174847f0cca 0x69c2f9842302c2 0x146c1dc81850346 0x5cc00e84110852)))))) (q (q (q (q (q (w 0x1acc1cc80f5085a 0x1e4424387848be7 0x5411388c306c6 0xe427e85a3013e) (w 0x4fc26083d307da 0x19043f185ff1176 0x197433185e1103e 0xba423f86650cbe)) (q (w 0xe041c18175053e 0x1acc28d83b90aa6 0x9ea00ac0f50222 0x53c31c841b03b6) (w 0x33c133812f0a0e 0x142c2fa87710182 0x112c224838905a2 0x15242b2880d0c16))) (q (q (w 0x8d4124412f8ec2 0x20bc163830b0b02 0xf4c1b8834d03a2 0xfb401c8247016e) (w 0x22ec09f80bd0982 0x17a42f0881f0fc6 0x11fc332865f0cba 0x4bc14f82e90316)) (q (w 0x17cc00a81550846 0x8ac18f80f50732 0x4440008173085a 0x146c1dc86b300f2) (w 0x600e84110852 0x226400ac2f71299 0xe6298824b05aa 0x5616a8015059d)))) (q (q (q (w 0x1e6298824b1272 0x18e205ec2a90569 0xbdc04c828d03be 0x5b4138820f0b3e) (w 0x1f74298824b02e2 0xbdc16788388133 0xe404c412f85f2 0x53e4e582708133)) (q (w 0xa3409282f7037a 0x5b6298824b10b2 0x53a107c1df10b1 0x83a0a7c1bd00ae) (w 0x19dc38d42358206 0x1e604f8078848f 0x25e40828761017a 0x172c362410582aa))) (q (q (w 0x24f406f881c8493 0x1d8405e82a90dc2 0x19dc3b081950a36 0x1ad408282490162) (w 0x416123824b04e6 0x9ee29882890ae5 0x4de0308407026d 0xf4c23280b70371)) (q (w 0x23ec325881f0c82 0x80c09b8791121e 0x1f14229827b0b3e 0xee40b681cf03c2) (w 0x109c0d182df10de 0x18ea05bc11104e6 0x3040678121041e 0x108c3bb85c1016e))))) (q (q (q (q (w 0x91c12581a30492 0x44433b86f7035a 0x10a400e822b020a 0x23f205bc00104e6) (w 0x2634149828d01fa 0x14c412580cb025e 0xbdc0a7863a82db 0x92c42c828d01fa)) (q (w 0x1144c2414f8a62 0x23ec1a181310c9e 0x73c0f087c504f6 0xb7c10e8321029e) (w 0x4441398427131a 0x8d431d414f82da 0x2dc0a780c1019e 0x8ac12381050cee))) (q (q (w 0x621480010496 0xc4c1b980e10b41 0xe5c00e84110842 0x9f438f40b78af2) (w 0x20a000c00101c3 0x5c40bd84c30476 0x17b2034c06902d6 0x4162b9808385f2)) (q (w 0x2420a7c103107d 0x7c2c484c1028a 0x904436826107a6 0x146c1dc829b0b76) (w 0x19942ca85e10cc6 0x5162d9865f103e 0x146c02680ed0079 0x5b60748440809b)))) (q (q (q (w 0x1fe38d807f0dc1 0x53c12980c90c75 0x66417d881d00fe 0x1fe38d86e10202) (w 0xe0c31b80c507a5 0x40620885a1085e 0xbac31581450c4d 0xee42dd84110202)) (q (w 0x1b3a0a2c65f103e 0x26e4347414f8336 0x5ee2c2876082e3 0x6e607481871279) (w 0x1d3a101c1a30d61 0x1d82115c611133a 0x10a439b886b02be 0x91e0d1836c846b))) (q (q (w 0xd8c1ae80330201 0x17fc32f881f10a6 0x235c11a40338cc6 0x9ee2bf878c8493) (w 0x10a4124815f120d 0x8cc33e4235846a 0x1c0403d86c88467 0x10a437a42498e36)) (q (w 0x160c16588f8856b 0xc8419180031046 0x165414d8033079a 0x16841c9851d0cca) (w 0x108420882730d66 0xfb407882b50e9e 0x104428d85a1072e 0x19743f183b90b76)))))))) (q (q (q (q (q (q (q (w 0x1f2410184210a3a 0x8d413986b3016e 0x97a019c01d0002 0x10b41b9855f10da) (w 0x1acc120829b0822 0x1474332859504e6 0x15f401940b78842 0x411a801d016e)) (q (w 0x170c23d85968067 0x2ac43685870c12 0xbb41c183d30176 0x154c14083ed05de) (w 0x51421680f50ff2 0x74208851b0066 0x9041dc85bb0536 0x19942f082730d66))) (q (q (w 0x19743f1865f103e 0xce00082350a3a 0x16fc2cb845d0375 0x2442c885830c12) (w 0x7c15e81590592 0x1094411825f07a6 0x165440f80330172 0x199432f865d0cc6)) (q (w 0xa6c2dd82410d66 0x411a82730a3a 0x74208851b0772 0x760e188928003) (w 0xce07682a10e41 0x1d8439b84cb0e3d 0xe841d1856e8123 0xbdc04640b786ae)))) (q (q (q (w 0x11741558596811b 0x98412f86c70b22 0x4bc149414587a6 0x1b1439a85310196) (w 0x224a097c71b0e92 0x1f40214235837a 0x2344346407d83b6 0x1b0405886a08557)) (q (w 0x1d742bd8090856b 0x415ec517013e 0x1c7c12588248593 0xb2439b82d58d1e) (w 0x55403287cc8593 0x172c3b040658e3e 0x1c7c176c6b1084a 0x19616480650e6e))) (q (q (w 0x194164c0330d1d 0x83417b40658002 0x83612585310526 0x83406080cf0c71) (w 0xaf406f885903be 0x83638187370496 0x5540d180cb0131 0x24437680e28133)) (q (w 0x1cdc04c86b1084a 0x246381871f041a 0xdac02084af06ad 0x26621b844506ca) (w 0x18409b840702c2 0x67c18e83e31106 0x11cc268851881c7 0x121c47a84370862))))) (q (q (q (q (w 0x38c461420d8386 0x21ac3b0820d1106 0x27c40f83cf063a 0xee43ef85170c36) (w 0xeac3ae42bd8a36 0x18e424787550212 0x11402b80530cf2 0x4260cf813100ba)) (q (w 0x6f40f5820b0f99 0x1d5c29681e30a1a 0x14c3f183e70686 0x33c1e886390c1a) (w 0x2194084809f0182 0x1b3c21d819f0456 0xee415e80df01ea 0x1662084c2730a36))) (q (q (w 0x1d5c170852d09c6 0x11840ab845302ee 0x55e212876107a6 0x9dc47081f700e1) (w 0x114c20184dd04ea 0xcf40178757100e 0xdac1b28639095e 0x38c03080c1019e)) (q (w 0x55c1e683271106 0xe2c268875d0eaa 0x159428c850b099a 0x10c422284430ad2) (w 0x1d840b08549086e 0x19e436784250846 0x6140d3819f0406 0x9cc08881ad0772)))) (q (q (q (w 0x188c2de87210212 0x193430d8641103e 0x428d87df0c3e 0xc741068882805f) (w 0x1b3c21d846c80e3 0x1334230815708a6 0x15242b4850b0aca 0x1462071c3d302b6)) (q (w 0x134421b81578862 0x38c3aa848702b7 0x5d42a4856500e2 0xee4461886b0ec2) (w 0x190440f86230b7a 0x1c628d87df0c36 0x134422784071105 0x88c2ba85a70712))) (q (q (w 0x76c0f5823b0e9a 0x15942b4850b04ce 0x14c3b08549102e 0xf4c3588639084a) (w 0x27c06580c1019e 0x186c40f802f00e2 0x9cc28d83b90fbe 0x84a017c0010212)) (q (w 0xabc3588071828e 0x19043f188dd07ce 0x5942fd85f9103e 0x18e424787551106) (w 0x4c4022805700a6 0x4440d6851b0772 0x38e0cf822b06b2 0x1d842a4850b0ad1)))))) (q (q (q (q (q (w 0x38c06586b1084a 0x1b3c21d819f10ca 0x37c07a80f101ee 0x2443818109005e) (w 0xbe38f800100ca 0x106404f84cb0d49 0x19639085170552 0x24637080e90d49)) (q (w 0x1d14125881d0996 0xaa435040e381be 0xf4440f865f08fe 0x160403280e3013e) (w 0x401783b90afa 0x574005874280cb 0xf4c08f850b0032 0x2c40ca85690876))) (q (q (w 0x5f43668423083e 0x10643a480e90a92 0xf9c01b830f0d1a 0x242005c3b90a36) (w 0x92c046881d102e 0x172c352400b8016 0x24615484190033 0x16c440f87e30015)) (q (w 0x199432f865d01be 0x15f4048847f0e42 0x4c017800100ca 0x3a42be806a8017) (w 0x2c34582a90e42 0xba005c02f0002 0x4005803310c6 0x18f421d80708017)))) (q (q (q (w 0x14c02b80df0286 0x118a009c0df0262 0x24dc35383630876 0x37c09880450026) (w 0x19620388048027 0x1ae3a284cb120d 0x145c14f8581013e 0x205c2cf40718e42)) (q (w 0x11c2048c7010e36 0x42647a80e38952 0x18f2035c58100d5 0x14c4125829103be) (w 0x30406785810e8a 0x1c406f809100d6 0x10ec0cf85c480d7 0x223c36c40918d92))) (q (q (w 0x38c3e241478da6 0x1e440e1834311ea 0x1692071c31d121e 0x15da0b0c43b033e) (w 0x51c1a181c30212 0x38c0b083b90da6 0x27c18e8091026e 0x1f8c1e883cf07ce)) (q (w 0x11fc32f865d103e 0x1ac139829f01ea 0x146c1dc807101be 0x4017800b0afa) (w 0xa4a035c02f04fa 0x152406f82250bda 0x1c0438d87210a62 0x1fdc31d4071800e))))) (q (q (q (q (w 0x1d2412580fd0206 0x51e21d86cc8213 0x4240b2c4cb0e89 0xecc3a4410980e2) (w 0x15941c4894a82eb 0x113c21881750a92 0x33c091839d0892 0x42608481210182)) (q (w 0x4bc21385b90f21 0x4dc0b281110dee 0x48e084851b00e2 0x71c097c1df0c75) (w 0x2343a241758e92 0x3040678175102e 0xc242c081090246 0x4260388721060a))) (q (q (w 0xd0c327887d07cd 0x73c0f087c511f6 0x1d24213817f0f22 0x592091c1110a36) (w 0xee409b81230b02 0x15f408480df00e2 0x48e0058001005e 0x4be3a4812f02fd)) (q (w 0x4bc406859b11ad 0x37c09180c1019e 0x2c2be80710212 0x4a038c001005e) (w 0x11419f88f30152 0x4c410e868107a6 0xee409b805d01c6 0x37c0488111035a)))) (q (q (q (w 0x2012009c90b033e 0x107c029814b03ca 0xf4c362863b0706 0x27c06580c1019e) (w 0x6b41dc890b0026 0x4e06f80910222 0x107c19f814b0cb5 0x58435386d30846)) (q (w 0x4440d683b9026e 0x1f202ec5491082 0x18f40a1850b00a6 0x304067858101be) (w 0x244009880d00ba 0x1f8c2ff83e7067a 0x3d407880f7103e 0x197c32e866301be))) (q (q (w 0x9cc14f847f0e42 0x15f428d83b900e2 0x1ac000802f0016 0xd6a005c02f04fa) (w 0xf441308145003e 0x6d412e401387a6 0xa9c347402f8582 0x1a3a035c72100bb)) (q (w 0x11742cb4071816a 0x1f62a882610ab6 0x98403e801f0361 0x1f6187851b0aa2) (w 0x1a3c03e823f1049 0x19942ca8901083a 0x207c1e983d10cba 0x1ac02e847f0cbe))))))) (q (q (q (q (q (w 0x2c03883b90002 0x1a3c074817a80bb 0x2c000806b00ba 0x1f8c32e817080bb) (w 0x146c1dc805d07ce 0x4164800b0002 0x17405a886280bb 0x25f412f406b8016)) (q (w 0x17203ec6a500e3 0x3a43df409190c6 0x1f12054c2a50e42 0x242065c90f1366) (w 0x4005805d0152 0x2a643280508123 0x1ac12f82c500f9 0x165404880330482))) (q (q (w 0x174152847f0cca 0x199a019c00b0002 0x23202ec0fd00da 0x174035c7fb12be) (w 0x57c21b84310a32 0x1cdc3b0807b0d62 0x14202ec2030e06 0x1d5c21d807d82ba)) (q (w 0xd0c35886cf0ec2 0x1c0c1f381330e9e 0x197406f80f50fc6 0x17414d851d0e42) (w 0x27c05c820310d6 0x2c000851b0772 0x135404640918066 0x10c433385190ff6)))) (q (q (q (w 0x1ac40af80c9086e 0x1cdc02e87030ec2 0x1d3c04c810480bb 0x49409385490a62) (w 0x1344269806e81c7 0x23740e28565005a 0xf4c18e80e306b2 0x4843ef861b103e)) (q (w 0xf8c06f81250cce 0x15240d3851b0772 0x11142638866805b 0xd9c1b284af075a) (w 0x1154274846080df 0x17dc3aa40e388a6 0xa443ab81cf01c6 0x25c32486431306))) (q (q (w 0xf4c06e860d0c26 0x1d74037831d0052 0x7f42a485310796 0x101c09b8061011a) (w 0x22e4257886080df 0x4dc002806f016e 0xee41f183cb00c2 0x152439b8531034e)) (q (w 0x25e2fb88dc80df 0x1d5c45c85ed0515 0x18343f183e70686 0x1bc3a780b7812e) (w 0x1524016808d03fa 0x146c1dc87370ec2 0x55c224402d8e06 0x1be20388af0c42))))) (q (q (q (q (w 0xbdc494815b0ac9 0x1524037809711ba 0x1f7c30d881f0ec2 0x1cdc298851b0772) (w 0x15241ac80b680df 0x2340fe87610456 0xb439b806f01be 0xee402e81550e06)) (q (w 0x5143f4402d8a36 0xf441e9801f040a 0x165440f882304be 0x199432f865d01e2) (w 0x90428e85bb0e42 0x244435802d0536 0x964000851b0772 0xcc08881ad0016))) (q (q (w 0x12340ee84c2805b 0x14b42548457101a 0x1be4af87fa80bb 0xd0c12989830d7d) (w 0x241c03786b70022 0x2634046813100ae 0x151c123813311ae 0x4605c809f01be)) (q (w 0x1aac048c43b0151 0x1b4a04bc71b0d92 0x130c35440b78122 0x1734171887681bb) (w 0x86406e40e383ae 0x17436c802f01c6 0xd0c12080910db6 0x16542f08907016e)))) (q (q (q (w 0x170c2c7833d0cca 0x6b401b80bb0b0e 0x25c09980ab0222 0xe1404f80df0afa) (w 0x1f8c1f3801101ea 0xee428d847f0cba 0x401682a50e42 0xdb4019800b0172)) (q (w 0x46005802d0172 0xb9418585810465 0x16241ad80750b9a 0xc1b8801f0b1e) (w 0x107c122824304ca 0x69c12388810586 0x17a408881ad030a 0xf4401b86650b2a))) (q (q (w 0x197c40f83b907a6 0x22017c2a508fe 0x151c0164009801a 0x1fc21d86e0801b) (w 0x267c04240758e92 0x1e4203ac0df00ea 0x2fc0a9407f933e 0x1bc16d82170862)) (q (w 0xa3c17987fb02be 0x5cc0778013047e 0x14c408881ad00ea 0x1fc4cf873b011a) (w 0x267c35b80df0772 0x1381be 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4464589504579193462869),(1,3434441359738657657808513243442473919823667206),(2,954862087519248519),(3,1376313),(4,119860593524904),(5,4464589504578656575540),(6,6198651002602417479765),(7,119860593524883),(8,4464589504578656575509),(9,1391947130046838844631865691568915051258623991509687008294823824359430),(10,74355911599817806012817565),(12,824258247812677656),(14,1031427681043259561),(16,8560104494653659848837),(17,13134590746619634556964),(18,954875284611965065),(22,4464589504578656575552),(23,1795418261396994406415930005144960744173002772),(25,5608355192243711828053),(26,7261830582517546880698291272990743),(28,57128497300366658023981084),(30,31243389005767659297109763251728752616788151418900),(38,321047155025504792638101754159215139189910351785435156),(40,16979968157),(44,7969898762884168753285),(46,9335092958718326022301),(49,941364485729796240),(50,905310946544763016),(52,42040263490109854778493678906372063365),(53,76471310360152581489213588),(54,539803820480350808250998997125),(56,11364333790900691288084),(60,824258248953798677),(61,16980041887),(62,139103724880029),(64,122060287893705),(65,139104999694519),(66,1139520661719793694),(68,1531276106215890964),(70,100616858050710),(71,103367511400510442348929031),(72,1139498677326553238),(76,4523512196396241612117732047904904),(77,981902380739747991),(78,959366236768223379),(82,1040457421158785193),(83,124824616379946375282081811),(84,9335052388385911185558),(89,10201538584),(94,36573843357958767911313428),(98,15089819494550180372486),(101,5111662455984515439376302409949253),(106,12617964804669589348377),(107,139102516584605),(109,2039913),(112,12080586804),(124,972891332455694495),(128,462801633210479655332420496712890296025094),(130,1139548161188806839),(131,1139548161188880606),(133,963870386419859607),(134,1121500773102297223),(135,7896021713497137275014),(138,118761551708293),(139,19608222523853548101918147478410174484),(155,905316444102901908),(159,93694961046367352297766943),(161,819742001116930071),(162,20741628558137461006665652936441899544692203155288956524969990),(163,122607760752670),(164,139105000145118),(166,1126021967331434643),(167,88521222651934),(174,139103724880047),(175,16980361399),(176,1139510222198612118),(182,84628017358723585962909721),(183,107599010140684363347304516),(192,999893686014959766),(196,1139536614705201206),(206,136904768807128),(213,7969754636150751002757),(214,548888),(215,222108194734179),(220,2454463747326404766710301112606740),(221,1315106069726666756),(228,1860051524471373874),(229,1139536062332706984),(234,3991994021096221501338927721835645101815275524),(243,1139536056761630750),(244,1035927428419862556),(252,14899724399),(253,1751958533056086060),(256,12483674284),(257,88520954216476),(263,824256599686299783),(264,168797668292200872429664898447055129903108),(275,881516070503235683983752314957),(276,1108016912255041711),(282,846777347407716521),(292,92367298674718),(299,619044376919470616649068347538),(311,855784546461073558),(317,109959551975489),(318,98964167204916),(321,1139545960554553503),(322,2109625640725028670359478737354774),(325,104465886920854),(330,139104194322604),(341,6715317487940734992405),(342,119687567144360528807575596),(346,702645112270397461),(359,103915996954781),(362,6752192925954107408407),(367,138000857268372),(373,1567320846287626268),(374,6752323568278398738496),(376,67963718160773255194799747774682382340),(379,12819292332),(394,108311694327940),(395,109411205955716),(396,116008275722372),(397,124804368744580),(399,12214804534),(404,11953940561512800755716),(405,972894631594926281),(412,99513923018780),(413,574473094970082794893887996036),(423,1044962122311262409),(424,8560329707622726180999),(425,1035945575865450695),(426,963883583378350214),(427,1035945575865442438),(436,15436906723),(439,6715425574331791884309),(440,2150158273491421285300415744196626),(441,15053020595190753755202),(443,112709740839044),(445,113809252466820),(446,120406322233476),(447,186922681524277),(451,105015844151461),(456,108203214755541699263078479),(458,99517748903973),(460,1376377),(462,14497210528),(467,16040902799),(472,12839492373888685932572),(479,12618036865012607426579),(484,981902380739747986),(490,20771479603946580317128939724305834004),(496,1031443076219478164),(500,1540282755446259734),(503,1265563178176659478),(505,9076798002144061571207),(509,16711753897),(523,7969754636151019479173),(525,14698561690),(540,1376381),(544,84626873647068122326442006),(550,1130533264413204676),(556,1126036811477139662),(563,881489779466072385641662685252),(566,1139532763662958656),(574,886400735498763035597200875593),(575,1693419987324821560),(579,76473007699310239257272468),(581,1044962120431952038),(583,1031423831812808851),(586,84628017489329076144701465),(590,126451958227017),(593,125357748330601),(597,136905708331209),(600,16711983305),(605,933442456142904113722590421017),(606,1603340298196131908),(609,139100905914525),(610,1032472521277227706945060118553),(611,131407076245678),(612,959366238379032733),(613,139100503318676),(619,9335079444072361435317),(620,138554371571901),(627,139104194715838),(636,16711999641),(640,15385134061506068627506),(645,139100905971886),(646,1108007565802176671),(652,119860593524800),(669,136905708339413),(672,136905708314825),(675,11275280449),(679,15384854804241291034644),(680,299617156655933670535884644372),(681,307041169708493860410606764060),(683,3136248264494130839572),(689,92367097765961),(691,16712122473),(693,124825649627337670324174870),(698,15973728446),(706,139092516323358),(708,1787965337157812228),(709,8412616116498780954676),(710,26296534923593984560586772),(711,1823994134176776196),(712,1842008532686258180),(713,292182261426435143713417281561),(714,3547445),(715,15237560108916392214578),(716,139104731644094),(717,139100905988277),(718,126033542186047456325828627),(720,32040039506528530462162974),(723,14966947975),(727,3514649),(728,3547417),(730,1866192158128120523177374324523020),(731,16980041823),(732,160630060596891669320068071977207424327702),(734,3547423),(740,14794766178158820032578),(741,16980041909),(742,1819512527466643500),(743,1842030525603495980),(745,2531609),(746,1117003217701371920),(748,210474592166844187422956601364),(749,3383607),(752,3547447),(753,8781695141208258961583),(756,3547457),(757,3252549),(758,139104999694510),(759,16711983273),(760,9187334333253415149718),(763,139105000005805),(766,3481929),(767,3514697),(768,1040433780048076967),(769,31133566489239492302766102),(770,14610298737421724516418),(771,1801508028924248122),(773,9335052400482015666334),(775,2040009),(778,3514709),(780,139100503294127),(782,5111702058580091769446186213212284),(784,118761014763680),(788,65894058146388948185825332),(793,1026900988382969956),(794,900800198816596040),(796,80273342496832),(797,1134987379439861884),(798,80273342496880),(800,3416421),(801,3481957),(804,3383655),(806,3481959),(808,9150490364358582894712),(809,981902380337037398),(810,136904701681880),(811,14496817305),(812,1035908187637710950),(816,16711606425),(820,1134992872366907445),(821,1117012568181407864),(822,9150409303414520447096),(823,14942159953224739758086),(824,8560329705973257527465),(825,137453853139116),(826,103669742742809814099181590),(835,139100368904340),(840,69292905601647017956311193218529533989),(847,1126035161940901971),(854,810733700538114069),(857,1491011),(881,2150170654705387390012889210535965),(882,118760745992337),(884,2393557092255555536847344857432084),(885,139105000071341),(887,255043456596755788029891911700),(888,136354877857879),(889,886400735498763035597402202185),(892,12618036865013211799574),(899,139104999997644),(906,1139548160584876241),(910,6641539518845151330325),(912,36573843389496063554945046),(913,1139536064547561620),(924,12580931673594418855944),(934,105015240130704),(941,10367538587771379154952),(946,8560077473055761301639),(948,12654952880505891864644),(949,819754096348635193),(950,8486403092793753395252),(952,9335160508863640682654),(953,16711999657),(957,1116972980930379896),(959,6287997641712333528554410879680543),(965,6937351642939749885092600892956679),(973,74961592134362615101194385),(980,2096685880224169763278582176458826406630685301663152398340),(986,139104194715870),(991,66524815999006),(1004,16712122521),(1005,1035927977974374454),(1007,12618104422856248696854),(1008,11363577188362450542617),(1009,3383639),(1010,12654934849062871531528),(1011,292179541232660548004851425302),(1012,30225580658762184805892100),(1013,84628017358724685541613588),(1014,15973728467),(1015,8560329682331811217544),(1016,12654718653737749102612),(1017,10367601645863683375126),(1018,1540282755446104086),(1021,2072812),(1022,31133234447846165530722324),(1023,12617964806318856790047),(1024,11363568183911840456729),(1025,129754452688948),(1027,108203214782563847118823494),(1028,119307280253000),(1029,119305065267224),(1030,2072764),(1031,117112082702489),(1032,136902687924377),(1033,12581143376865792696342),(1034,84627500849877976820662289),(1036,103669742931986839857840166),(1037,136353804632183),(1038,100617260621974),(1039,3416405),(1040,128101158518848),(1041,11363739315200122454036),(1042,801688566722928663),(1043,16980476092),(1044,139104999801005),(1046,136904768684215),(1048,2040023),(1049,16711876791),(1050,103366241001619),(1051,1121531560635736217),(1053,824258248953766021),(1054,104465887019158),(1056,139104999612573),(1057,3416373),(1058,2793781),(1059,2924885),(1060,257522057164249056065618214932),(1061,1026904286045216792),(1063,16712007896),(1064,2040040),(1067,6494042136800291520647),(1069,126033652947595385855451156),(1070,2040024),(1071,118761215746201),(1074,999895335282401430),(1075,139104731644126),(1076,215421516141055859897210675204),(1079,1031424932129874068),(1080,118761685950597),(1081,9335097462319832735940),(1082,9335097462319832735908),(1085,9224412492627606724791),(1086,3514711),(1087,2810167),(1088,93090424349583742737989661),(1089,1026930671908069440),(1090,12617996332616766767159),(1091,1026920778988101686),(1092,1400671166997774358),(1093,227806659927695028712764522516),(1094,215426352397754669868924583958),(1095,12544240884268099321929),(1096,8412616117598292582454),(1097,103366375415972),(1098,1040457421158686884),(1099,11363577185613537116185),(1101,99136086627470547662479430),(1102,9224371956382669463709),(1103,120410617405597),(1104,267426484283635815526437519368),(1105,35666780080896418227863572),(1106,100067638190105),(1107,93090424309049696622772249),(1108,2695449),(1109,9335097462319832473764),(1110,2793753),(1112,2810165),(1113,215427259092119380839597547540),(1114,15906668685),(1115,16912425073),(1117,93694961046367352297668639),(1118,10330793705214771929110),(1119,9224480046622218576019),(1120,1108007568553975958),(1121,905316444572688532),(1122,16712007833),(1123,100063947268150),(1124,11474145060614866092052),(1125,886400735498763035596462563379),(1126,1026919679208005684),(1129,12544348967910376710169),(1130,1067469673342738564),(1132,16712122581),(1133,137455463809183),(1134,102767107283307751627292692),(1135,262468981064678267941168398340),(1136,20941171595346003004682124532313446451956389463898698310270980),(1137,267426484283635822124312592404),(1138,9076843046387409543207),(1139,1121524411662123108),(1140,102768029566521018336034884),(1141,30830043577577798159613956),(1142,963880278937100359),(1143,124807187701924),(1144,11363464596172743024660),(1146,124806717800596),(1147,130306625085600),(1149,13208332683068834390054),(1151,14496825439),(1153,1139545958407086255),(1155,16912425025),(1156,1071983720276615337),(1158,139105000022238),(1159,9298185943824139460677),(1160,16712007863),(1161,16711999689),(1162,1026920778719633462),(1163,139104932970718),(1164,9187550527476676395062),(1165,126451958227045),(1166,76473782530140620585607378),(1167,1139536064547561682),(1168,2039961),(1169,257522661737839327822798422036),(1170,102762421323924269040902169),(1171,227806659411186194648897060872),(1172,139104731513022),(1173,16980435166),(1174,16778715295),(1175,16980082875),(1176,232759024658426834214059188244),(1177,2941239),(1178,232759024658426834214059221017),(1181,16980476083),(1182,299617156655915644590825324564),(1183,13134568226422474448964),(1184,107603733124160381808033860),(1185,1878047779361161236),(1186,1878059875465732164),(1187,122060287500445),(1188,15385071003414905503812),(1189,119860593524848),(1193,125355600846953),(1194,9335178531511641669829),(1195,972865490711117959),(1196,7822122094977765023765),(1197,92367097765991),(1198,139104731250783),(1200,51177306242105847413077436796690907142),(1201,810731503327289365),(1202,74357424264358147099312296),(1203,16711999717),(1204,2393596711475411674350242536931350),(1205,139104932839614),(1206,2393557092255555577392936045977620),(1207,125908377288905),(1208,2040021),(1209,122058542817455),(1210,15973466271),(1211,103915929854108),(1213,139104932454559),(1214,2072637),(1215,215427259092119380839597580313),(1216,810733705034899477),(1217,1040432131183288470),(1219,619045283761463339900103557279),(1220,972894631594533017),(1221,959382182505652357),(1223,117112149426308),(1224,8412526029114077519893),(1225,118761014763553),(1226,14027448510),(1228,15237542081323005001798),(1229,11437373172956055117849),(1231,905316444572688534),(1233,70126147164367078200475797),(1234,1035953272983052388),(1235,138552693104724),(1236,16913465464),(1238,1031427681311695017),(1239,1040435979809603750),(1241,1040457421293019305),(1243,14161526943),(1244,13872496543862660440089),(1245,124825059254943575884357657),(1246,3992279860610786933614043718385138235538481222),(1249,11474406290286256496662),(1250,232759024658453856363122958367),(1251,487303957653347351237809703419572113162244),(1260,8560149533948669903012),(1261,12618577314011262107670),(1262,16980304062),(1267,137454457438398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720985,get4 s2720985 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720985 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa037c0cb0e91 0x1d0a001c1ad12fa 0x17b203ac89100ba 0x14c4147807f8c32) (w 0x1d435740978a92 0x6bc2cb823f012e 0x1bc00180ef0b1e 0xc8419185530826)) (q (w 0x4c1ac8343067e 0xcf406f8111035a 0xf4c1e88383006e 0x260c3c340038772) (w 0x267c302873b0692 0x9941b8801f0b12 0xb0c20f823f048a 0xbc00680031102))) (q (q (w 0x165406f8111035a 0xf9c2be80370cca 0x1c8428d865d0fc6 0xf441c180330002) (w 0x207c1dc801107a6 0xb4152847f0cbe 0xb043f440038016 0x97c0a2800d803e)) (q (w 0xc12080f11046 0x15f400883d107a6 0x207c3f183e7006e 0x199432f865d0b2a) (w 0xb4152847f0e42 0x2c0198111035a 0x6000851b0772 0x19c2001c24b1305)))) (q (q (q (w 0x132005c659095e 0x3fc09840118542 0x2c31a401380a6 0x8840f5400b8636) (w 0x184032402d8a16 0x207c2298226805f 0x16043e340338c82 0xd7a000c0010eb2)) (q (w 0x2c435140378bf6 0x102409a404d8d86 0x82417b40658346 0x1be298828d03d6) (w 0x154a01cc1550071 0x99c01640758706 0xc9403385b4805b 0x83c3bd40678846))) (q (q (w 0x92c06780c10cda 0x1944049828a812f 0x840f681f10442 0x7640e1886f096a) (w 0x2de2e587ba8043 0x2dc060c4b31221 0x74010850a816f 0x863eb87b90f1e)) (q (w 0x1dea065c1bf1155 0x212206ec0fb01fe 0x9a413581b3013e 0x8e42ea81f281c7) (w 0x22b43f540f18462 0x35207bc3b907a6 0x16406e41099032 0x1e3c351880b033e))))) (q (q (q (q (w 0x112a02cc78f005e 0x10ec38385650712 0x215c3bd41238a92 0x1660888058824b) (w 0x1b0c02681951115 0x10f433541278d46 0x4b41ca8602825f 0x182c22588090f86)) (q (w 0x1b7c07a844702ba 0x18404c412d8e8e 0x1e3c40481371186 0x10a445185b9013e) (w 0x1c1c1c58389025a 0x116c1f1881b0aca 0x15243a386df01ea 0xee4409888e8263))) (q (q (w 0x16bc43e803c8267 0x5162ee85df103e 0x10c433584d11275 0x70c1368487086e) (w 0x7ac01689728297 0x142c26881db0b4e 0x15240e1880d0aca 0x54e2698200805b)) (q (w 0x1f4a0abc8ab0401 0x884481415b8afe 0x1424087803f03d6 0x9c409b826d0a16) (w 0x55a01fc06107c6 0x87c28589ad11de 0x12d40abc1f103ea 0xa0a0b2c1c300c2)))) (q (q (q (w 0x9c4136850b0a12 0x5d6117818282e3 0xc5410086510ec9 0x11c4455824f0052) (w 0x26b413888ef04d2 0x18720bdc4b50386 0x18ea009c19f0026 0x21a20bec05700a6)) (q (w 0xf4c23286f90036 0x17e440f86410fc6 0x114c1a1835d0bf6 0x266431f401b8772) (w 0x133422c84610852 0x5fe383856506ea 0x9c416881710ee1 0xd720b8c26d0a12))) (q (q (w 0x211c474418389d6 0x70c0ab41af88ce 0x1be408983d282af 0x18fc32287e30c2a) (w 0x114c1a184611142 0x214425688870e86 0x1d2439d88910d1a 0x177413f41138772)) (q (w 0xaac16c81ae8363 0x17f44de41af813e 0xf4c30686130c92 0xd0c3a281af11c6) (w 0x1dcc3a1851f08a6 0x3da0d7c3210772 0x71e058829d032a 0x27c05886870d6d)))))) (q (q (q (q (q (w 0x176c3f187a883af 0x222c2d48349083e 0x6543f589311166 0x3b429183b9053a) (w 0x2c434386bc83cb 0xa446a41f5813e 0x9b4014c47108de 0xa120fbc5050a12)) (q (w 0x802102c34b03a6 0x9ac138824d037a 0xf4c00b87388417 0x83e44f866a841b) (w 0x148c04783450fc9 0x85e3ad811c8427 0x17b210ec3af0e0d 0x152446d421f845a))) (q (q (w 0x89e2fe8360844b 0x25e3eb80970995 0x1554115c0011351 0x1d1c3518097045b) (w 0x15fc35040978002 0x8ce490868f045f 0x8cc49080190d19 0x172c3eb4019812e)) (q (w 0x43a3822d0002 0x1b0403c88e2812f 0x1e61dc84250aba 0x37c074881d0db9) (w 0x114c19080790266 0x15fc3e087b70f1a 0x12dc259824b0ee6 0x114c07140799222)))) (q (q (q (w 0x92c01c88830eae 0x1dcc1dc875505da 0xe648884b70966 0x8ce229832101c5) (w 0x20843ab88250265 0x403c80390e9e 0x244425b824b0ee6 0x44c3a04039812e)) (q (w 0xe41fd88510966 0xe604b81110aaa 0x1f043c6859b0465 0x5203cc24b0faa) (w 0x203448740158496 0x7a4229801501c6 0x14ac125877302aa 0x5648884b70966))) (q (q (w 0x13a43068649100d 0x114c05888e307a6 0x243c36283430a3e 0x172c1dc87910f8a) (w 0x12cc1dc8079002a 0x2dc48884b70ee6 0x70c0fb853c802b 0x6bc3a080798966)) (q (w 0x543a483fb0e76 0x6408880970072 0x15744a440158796 0x108c19387a88033) (w 0xee409381c7083e 0x3b413986b30a46 0x176c49a897f072e 0x1343f585a90fc6))))) (q (q (q (q (w 0x1a8c3618195053a 0x25e27087b48073 0x4b205bc19f0245 0x1594383850b0712) (w 0x38e3dc8549101a 0xba40c585b90852 0x148c13980b70dbe 0x1ee42a488410d86)) (q (w 0x3d40b086de816f 0xb205bc0b701be 0x52c067877b00a6 0x413980b7091e) (w 0x50403988e0816f 0x5e41e98275003e 0x814142802302ee 0x207c320830b08a6))) (q (q (w 0x8e43e185e90b7a 0xcf4311861b013e 0x1f7c09b867f095e 0x2640d3836b06ca) (w 0xebc310838b0852 0x1c1c07182b7099a 0xf8c211880d0aca 0x9cc35985230772)) (q (w 0x3d403088090fa6 0x16436f818b05d2 0x1ee42a488410d86 0x1f5c05b878f02ca) (w 0x4c428540238002 0xba40c58023101a 0x1640b286df0f72 0x1b0c13980b70f1e)))) (q (q (q (w 0x43eb85491082 0x115c25480288047 0xa63c783430f86 0xba42ba81750dbd) (w 0x24c04a830b05c2 0x175402d86510472 0x5ec0ab82b70a16 0x70c0b88029096a)) (q (w 0x16bc2f380390f72 0x24d445987eb0852 0x1a8c026829d032a 0x1b0c13983cb0046) (w 0x1f5c3e985491082 0x54116875f0002 0x10dc33540238002 0x10fc09740298862))) (q (q (w 0x6600c861a8073 0x3b4190813308a6 0x23b435087b701aa 0xf8c2bf87c10f1a) (w 0x13bc3b440738772 0x114c0e3801b0df2 0x1eec487879101da 0x1cc35287c50faa)) (q (w 0x248442884b3096e 0x1dcc13986b30772 0x1a6c0e381e88037 0xee42a4817e80e7) (w 0x114c1a1832108b6 0x1554291832100e6 0x2562f787b080e7 0x15240ca88410d79))))))) (q (q (q (q (q (q (w 0x1a640fa829d1166 0x1dcc03980950686 0xfec03c801b1242 0xc940f240738796) (w 0x210435b81c7064e 0x1e1c3c281d70a92 0x9cc35980730d26 0x5400d89210ee6)) (q (w 0xf2c01183fb00f2 0x1ce49080228037 0x1904230855d0ec1 0x3b406a81330c36) (w 0xee41a183210d1e 0x1d5c3a78453002a 0x12dc3aa80230ee6 0x8c03988510966))) (q (q (w 0x114c0bf40738036 0x1d542a48343016f 0x1dcc1dc88830eae 0xfec3a783cb00f2) (w 0x54291801b00e6 0x1dcc39640158046 0x1cc42bf871e8037 0x1be2011c0150e6a)) (q (w 0x6622981330032 0x178432688cb04fd 0x148c37c86230c3e 0x1db428f80b680e7) (w 0x1ccc1dc87730e5a 0x162c2a4872b0002 0x2de000873307f6 0x219c17084db00e5)))) (q (q (q (w 0x2da039c52512d6 0x5439980230bde 0x207c34840158002 0xee437c86030c36) (w 0x1192011c4530642 0x190428083d304b6 0x6ac00940b7903e 0x2fc0be4013833e)) (q (w 0x68c204813900ca 0xdac1cd8356819f 0x3f4319411386ce 0x68c20b806512ae) (w 0x2e44c886bd0812 0x19aa032c259013e 0xf2096c3ad075e 0x175c3f185af0c2a))) (q (q (w 0x4c63f0803d8ba2 0x5c42d85ab0235 0x3b40984017803e 0x3ec20b863a8263) (w 0x5060cd840901fe 0x71419987ef0225 0x18425a866d0206 0x52e28284708227)) (q (w 0x73c0f088fb0f85 0x12b425b878682c3 0x84c018888c82e3 0xba44e24175868a) (w 0x5ee2f0899a82f3 0x8320bec4cf11c5 0x7ec2df81bb003e 0x4cc2ac846082ff))))) (q (q (q (q (w 0x190422983210046 0x4ce1dc86f90c36 0x11f20c5c4310cd5 0xc8401e41ab8c96) (w 0x2d41dc87e10bb2 0x6be07682410a46 0x1b6c0ddc18f0231 0x2d426281330b56)) (q (w 0x1be20ebc2a3058a 0x1b6404a818f0fe2 0xa8c05a83b903ae 0x131432588fa812b) (w 0xa4436c86db039e 0x17620ebc0df01d2 0x13dc4d281e58642 0xee41f181d7012a))) (q (q (w 0x25615182c5016a 0x97c193824505e1 0x210c42d87e306e6 0x16a4210841d085a) (w 0x46444586e90b56 0x1e1c074818f0a3e 0x2543b186d30f0a 0x2d41dc82c50546)) (q (w 0x24841174095802a 0xc840be41d78456 0x12b40b888e70f82 0x7a6490868e82fb) (w 0x4fa0ebc22b03ae 0x33a0fbc7ff10fe 0x27c2ec86690282 0x9040fb86e10026)))) (q (q (q (w 0xd0c3308749052e 0x12b425987c5121e 0x10241fd85430f22 0xee40eb87610d4a) (w 0x4ca009c22b002a 0x2543e0881d01be 0xc842ec823f0a56 0xb1405a82a30f6e)) (q (w 0x3043b983b9002a 0x4c2bf822b07f6 0x25611583fb04f6 0x13cc28f817d1221) (w 0x4c05a83b9012a 0x1d5a04ac22b002a 0x238c22980cf8ee6 0x1d743aa8883099e))) (q (q (w 0xee406083fb012a 0x5400980b50456 0x5061fd878c812b 0x5020bec43b128d) (w 0x6bc46341418afe 0x75e00a82c50d66 0x502098c0b50261 0x3520a0c22b03ae)) (q (w 0x17843f1828111ca 0x185c3068451095a 0x4cc46e88e30eae 0x2d41dc83590642) (w 0x116c07682410a46 0x75e21d89868267 0x149409983fb0e9d 0x1cdc3ae822b099e)))))) (q (q (q (q (q (w 0x4c12c88a50282 0x5fa099c015012a 0x225c4cd82810436 0xf40a282bf0596) (w 0x90407681330262 0x22940a087370a46 0x9641dc80950d66 0x25600a8013016a)) (q (w 0xd0c379818311c5 0x1dcc3e2851f08a6 0x183430986490bfa 0x1eec487879107a6) (w 0x4ce1dc80c107f6 0x3dc30b830102f5 0xee419081af07a6 0x1f9a0a0c2a3016a))) (q (q (w 0xec20bdc18f05d2 0x3dc498862b0706 0xb9c18085cf1116 0xb0415c81451336) (w 0x1e440d781410586 0x1d2429180ed07f6 0x1d843ea82a30266 0x4c05a80950efa)) (q (w 0x4e11580150772 0x14fa04ac4b30a79 0x20443c241339016 0x12cc2a141418d32) (w 0x60e490869882ff 0x1f120d7c3fb0e75 0xe7c22c41fb8ee6 0xc60188360841b)))) (q (q (q (w 0xae410280c504bd 0xdcc2e4860705c6 0xee442180330a02 0xa5c12080130aaa) (w 0x4fa102c453002a 0x8140d842139386 0x6c600a82970482 0x19aa102c4b506a1)) (q (w 0x17f4018421b89a2 0x23c1a2861f111a 0xfb400f82108063 0x220413083d307a2) (w 0x177c421881f10fa 0x9041dc827f0bba 0x23e33a87de803f 0x1be419e89b30f85))) (q (q (w 0x1d41e8422b87da 0x34453422d87a6 0x3615180b504be 0xbac08082e90361) (w 0x541dc888f0822 0x1f0c40980130aaa 0x1de400983b900fa 0x40600086c30852)) (q (w 0x6c642484fd04c5 0x202c190897d0bb1 0x9041dc81a30892 0x8ce4058448845f) (w 0x1b7c190823f833e 0x18ac08042438bb2 0x90414b8031018a 0x1d1c40d83a91016))))) (q (q (q (q (w 0x68c2db844b0892 0xee41f180b90d86 0x1a8c3bc8013002a 0x4a018c0010852) (w 0x40621480c582be 0x1b0c161858d0485 0x1d1c1208297045e 0x541dc80310202)) (q (w 0x421486a30026 0x3d404886de8063 0x1b0c0d185b70e8e 0x40606f80010172) (w 0x6dc1e988450361 0x3bc1b98591064e 0x19c215842d01e6 0x1b0c33f86df0586))) (q (q (w 0x6140d181a7033e 0x19e00087790772 0x112c40583a906b9 0xb0c2fe86c3128e) (w 0x3be1e985d90c26 0x3bc079c3210465 0x90414b80f50dbe 0x40403385b70e8e)) (q (w 0xee43af803107ca 0x43518013002a 0xc0c13f40318852 0x16240da82ac80cf) (w 0xa5c0ba8603011e 0x206c10c87c30482 0x57c028807d0e8e 0xf8c224880b0642)))) (q (q (q (w 0x2ac01887790772 0x1b0c0d180130176 0x435180150172 0x3f4036866c8157) (w 0x84a036c1a300d6 0x1d1c40d8241052e 0x10c436f866b00da 0x1b0c055843b086e)) (q (w 0x541f1809f0172 0x401886a30026 0x1e3c405862080db 0x1bc02b866c8157) (w 0x13342b6893b1306 0x1bc442488e30366 0x19243ef816109e6 0xc841e9860d0fc6))) (q (q (w 0x1fba077c0010772 0x1f7c0d986f1095e 0x18342ca87e30362 0x4061dc83d30c2e) (w 0x4dc257800506ad 0xc7404c836b06ca 0x68c36182c30202 0x202c0558061075e)) (q (w 0x10c433580ef0f1e 0xf8c1e580c5086e 0x1b4009801504b2 0x1600086a30062) (w 0x10ec04cc22f0d85 0xba42ca86df1102 0xa5c3ef808f0c46 0x143a3881b0482)))))))) (q (q (q (q (q (q (q (w 0x4c00a83e300da 0x1d7c00080310d46 0x1ac3a340058002 0x37c04886df01ea) (w 0x27c05c86c30346 0x43518013002a 0x3e40974031800a 0x10c426a866a80d7)) (q (w 0x2340af87fb086e 0x1406f800100db 0x37c04840c58026 0x3cc2ec40ef833e) (w 0x10ec07786c30586 0x3d414b86df033e 0xee406287470482 0x43518013002a))) (q (q (w 0x43af8031000a 0xbf40348062800b 0xd0c0fb86df01ba 0x1f42b287c309a2) (w 0x112c094854900a2 0x68c2148449080e 0x16dc3a382970482 0x1b7c1a181f68063)) (q (w 0xc403e80910f86 0x1d1c4058241052e 0x1b0c0d185b70892 0x4c00a809f0172) (w 0x400287b90d46 0x1bc41340318852 0xbdc143828909a6 0x15c0e285311252)))) (q (q (q (w 0x1be21487470cda 0x101c26882fd00c5 0x112c2b2805100d2 0x15c2a480c9128e) (w 0xf441cb86e280c7 0x1f8c30a83ed0112 0x1b0c44085d10bae 0x5cc06e806300d3)) (q (w 0x148c21487790772 0x24603782970482 0x148c21582e9003d 0x67c048401f852e) (w 0x1554037801f0dbe 0x17b2037c7b90ef2 0x14c4046892903fa 0x1d1c048c4290a92))) (q (q (w 0x1a2062c0130002 0x1b7c0cf886500a2 0x148c1208297003e 0xee4018806f018a) (w 0x1a8c3bc8555002a 0x10a40008013000a 0x1d1c06f80908063 0x8fc35140698002)) (q (w 0x6042a485f680df 0x1a407a86df033e 0x1a8c214803101be 0x400980050f72) (w 0x10dc218821a8063 0x1d1c2a4815f0aca 0x18c36140698002 0x22040cf843b01ba))))) (q (q (q (q (w 0x188c17485950dbe 0x148c06f87df011e 0x1b0a031c2970482 0x22040cf843b0152) (w 0x188c17485950dbe 0x90429187df011e 0x2ac0354091852e 0x67c3c7880b00de)) (q (w 0xc742ec406b8d46 0x159410a818080df 0x67c2a4843b101a 0x18c04880f50dbe) (w 0x1a8c00a803100d2 0x400980050f72 0x83a002c0010ebe 0x15cc2ba850709ca))) (q (q (w 0x15a426884c305fa 0x209a018c5490aca 0x134401c406389a6 0xc62a480310aca) (w 0x1d201cc07b0025 0x1c2034c42b085a 0x1f8c1e980690fea 0x16ac2d48843103e)) (q (w 0x3a40c781191116 0xee40aa80390dbe 0x2d43bc80130aaa 0x400a80050546) (w 0x1c6214810480d3 0x210c3f188810fea 0x16ac2d485490a62 0xe436f80e90882)))) (q (q (q (w 0x400980690d86 0x1d1c00a80050546 0x8ac19440398002 0x216c3f180170bd6) (w 0x16ac2d482650c0a 0x49c08c803d0846 0x2d408887790772 0x65416187b90546)) (q (w 0x11342b240178d86 0x1d201ec4d1065a 0x222c2078069872e 0x65c33580f71166) (w 0x103433f83af075a 0x10a44a3879b0896 0x15541dc83e30796 0x55407681110ef2))) (q (q (w 0x16543f040918336 0x1f7c04783010c46 0x148c15180b51262 0x1252054c0ed0482) (w 0xa8c0ca88810ba6 0x2d404840ab8482 0x148c0bd86df0546 0x2ac36180a901da)) (q (w 0x400980390123 0x1d7c002c015000a 0x1d44a140398002 0x31608c888b0b56) (w 0x37607d80ff0c71 0x1d0a077c6610d41 0x1a6a079c7730cc2 0x65403a40ff8ee6)))))) (q (q (q (q (q (w 0x207c08c837f07a6 0x1ff4311861b0b62 0x1d615183b90df2 0x4063a280c10f6d) (w 0x41639d88110d19 0x14ac35088370f19 0x20443c34129820a 0x3cc07f412f8d36)) (q (w 0x202c419810481e7 0x1d0c202819c81ff 0x4160b889110e76 0x2502077c0ef0e89) (w 0x8c30d85450c82 0xc8428f83b90df2 0x15144a0402388a6 0x75205bc641016e))) (q (q (w 0x192c47d880709be 0xc842298023016e 0x2ec1a1851f0772 0x19606080648177) (w 0x2ec032892106dd 0x3bc12c80f3035a 0x226c275880680cb 0x238c05b85fb0c96)) (q (w 0x60a05dc32108a6 0x2484346415f8182 0x3bc03280bb02be 0xee4079851f0686) (w 0x10ac22080c480cb 0x1ec36d80e9031e 0x15541dc87730ede 0x17b2077c2a3016a)))) (q (q (q (w 0x152408340f382ba 0x3ba0afc5250e86 0xf4c1c786170b62 0x1ec4190854908b2) (w 0xee40af80c10ee6 0xd2077c429016a 0x3ac2c7864b0b8e 0x8c0db80b701ca)) (q (w 0xee4491832108a6 0x8e1a1851f016a 0xd603287750202 0x3a4215842d00e9) (w 0x216c0d54075816a 0x11bc161831d08a2 0x134c0df86af08ea 0x136c4bd850d00a2))) (q (q (w 0x30448c86cd0a4a 0x2ec03a81e70966 0x3bc28f8343006a 0x2d42aa83b90852) (w 0x4c01c80650546 0x3a40dd4035802a 0x1dcc03d86da81cb 0x3ac0a3815e81d7)) (q (w 0x3420a859c81d7 0xc8c19083450422 0x1f8c44083d307d2 0x16ac2d48843103e) (w 0x3942ab888b09ee 0xee4074818f12da 0x236a006c2a3016a 0x1524077c97b0bda))))) (q (q (q (q (w 0x79c06086cd0a4a 0x186c40f837f0046 0x3ac28f834307ce 0xee40328035001a) (w 0x4c01c8555002a 0xe400080fe806b 0x1c44b640eb806a 0x244425b80850a92)) (q (w 0x41428f81af0a56 0xe401a80b50546 0xd607580150026 0x5e2038c0511301) (w 0x25ec0ae86850852 0x21614b825900e2 0x15a434282b70b19 0x1a6c042892b0876))) (q (q (w 0x219a042c5491242 0x2214379842909b6 0xc8405b861b0c96 0x149429183b908a6) (w 0x25ec38e40eb8686 0xd0c0fb892100e2 0x1c614b824104b2 0x1a0c23a82c300dd)) (q (w 0x14425984d3037e 0x1a644bd843b0a1a 0x1c40fb89210d0a 0x1494099834301d6) (w 0x90400083b9010a 0xd401c8013052e 0x1a406a406f802a 0x21f41e983d10112)))) (q (q (q (w 0x266c2ee85df103e 0x10a4292892905c2 0x1bc05a80a90156 0xee401a82730d66) (w 0xe40098555002a 0x403280fe8027 0x202c42e4035802a 0x3ac34c40698a6a)) (q (w 0x1a43b9869b0bde 0xd64908015006a 0x7c425984b711b9 0x225c0e780450366) (w 0x165440f82810236 0x188c30d85e10b62 0x90405a83b907d6 0x522034c29901da))) (q (q (w 0x1a421485490a4a 0x1a600a80350a46 0x1d2c3a780231041 0x1a41fd80cf10a2) (w 0x8e00a80350a6a 0xd638884f90d11 0x14fc034c40b0e11 0xe94494406f8a4a)) (q (w 0x1432038c5490ae2 0x24a417e850b00c6 0x1d640118702810b 0x1a434440238ace) (w 0x8e292802280d3 0x1222054c4a10fa5 0x71444a40cf89c6 0x1ac36f40ff8666))))))) (q (q (q (q (q (q (w 0x16bc30a80108203 0x175c2ed87e30392 0xee412087e10ba2 0x12643d840118a36) (w 0x1acc00841058f6e 0x1d72008c0b504e6 0x117c132411b894a 0x51e14d88f08267)) (q (w 0x14b41008601019d 0x57e1968872819f 0x95428a83c70a32 0x18e4065834f019e) (w 0x814296845701fe 0x127c24c87550eae 0x46c3a785490eba 0x1d7c00084910e06))) (q (q (w 0x152c00440238046 0x3fe27182948013 0x1c1a08dc4c70b31 0x1a220b0c56511ee) (w 0x68c28f842912da 0xe243108711088e 0x159438384ab0d92 0x8c2a4852502fa)) (q (w 0xbc20b8c007080a 0x2dc3f18373064e 0x10ac21680a70066 0x25b407485ab0b52) (w 0xee4055824901ca 0x1c4c01180070aaa 0xce28f84530e0a 0x1634364819f03ad)))) (q (q (q (w 0xcc34486610e02 0x1c4424984050a92 0x8c16187171226 0x1c3c38481710d56) (w 0xe7400487068067 0x1a435581a30c42 0xcc05a80b90d12 0x15340a940098e12)) (q (w 0x1a626885648067 0x2600484b10e11 0x1bfa053c81f0459 0x13dc2a740098012) (w 0xcc2b640b78b56 0x392019c4c30ad2 0x95a05bc96d016e 0x11a4218800f0792))) (q (q (w 0x213c0be839d0ee2 0x149420486610346 0x1a42b482d30aca 0x1c408d41538a92) (w 0x5c615882dc8237 0x5d62a4880d1052 0x10ec42f820d10cd 0xa542c6870082f3)) (q (w 0x25ec27182b70d92 0x1524028856903fa 0x10a4079896a82fb 0x15540558249001a) (w 0x5f435585490e26 0x9040f240f38046 0x198432a87010e1e 0xb0c07986890812))))) (q (q (q (q (w 0x1c1dc817d0d56 0x1d400640f38046 0x25ec34486c9001b 0xf8c1e5805102a6) (w 0x1d638980230aaa 0x1554055800d0491 0x1b22006c7130046 0x1984380858d02f2)) (q (w 0xb0c00686890812 0x2ec38780750d56 0x1c4428f83430936 0x1c5c01183b901e6) (w 0x1592006c5250a92 0x54c0b040758e2a 0x1a2435584090346 0x152400680b50172))) (q (q (w 0xd52006c3e30796 0x3437f40ab8b4e 0x138c2f140098012 0x1ec0488746801b) (w 0x2ee3e5802300d6 0xebc1b5848506c9 0x1c42cc84310cd6 0x19fa079c52d1252)) (q (w 0x63c0c8880b0dca 0x1c620a9c78f030a 0x1c40c541618012 0x25dc26885ed0ae6) (w 0x5e62a4880d0aca 0x237a0bec3f510e1 0x147c37941818622 0x64629184ba8317)))) (q (q (q (w 0x5ea0cec24b0c15 0x147c4b440e781ce 0x6ae05c83d482f7 0x23a0d7c5230f15) (w 0x25542a1408f8a46 0xffc28383db0716 0x6c646c85030aca 0x72a0c5c4970315)) (q (w 0x6d60048851094e 0x65449a8429020d 0x1c220dbc5490046 0xc841e941bb9226) (w 0x71642086aa837f 0xc8401a8023038e 0x1c3a01ac54908ee 0x6ec380803512ce))) (q (q (w 0xbda01ac009036a 0x25940e5859b00c6 0x24125852b0c32 0x264c4984063806a) (w 0x101426b84290e0e 0x1c34485410a92 0x18c29287090e02 0x212037c06f0012)) (q (w 0x6540e240858876 0x1c2a480231166 0x1c4908688800f 0x1bc38887010686) (w 0x1e004803500c6 0x4a01ac19f01f1 0x4bc24980638f12 0x8c09481411022)))))) (q (q (q (q (q (w 0x18a037c5ef0222 0x2144031c491096e 0x4a6011800701f3 0x26a07cc0f90045) (w 0x12f4009409b86f2 0x1ecc009412f8922 0x190c09788508283 0xee419081bf0c26)) (q (w 0x4a609480070046 0x214424884b30281 0x1e00380230252 0x4a60cb804b023d) (w 0x85405b82f712b9 0x1d1c4068565056e 0x14b405d80910dbe 0x8c15187cb0a92))) (q (q (w 0x1c39986a306b2 0x5c17c8032816f 0x10a4215842d1252 0x1d1c074896d0a62) (w 0x1ee405d80910dbe 0x2dc3e186f10926 0x1f2c01180050546 0x1ccc351816106b2)) (q (w 0x24200bc0070fa6 0x24601180070f96 0x1f0c006805102f1 0x1f8c0df86f90f72) (w 0x16ac2d48531103e 0x1ec36f80e901ca 0x1424882a30772 0x1e3c3e5802302c2)))) (q (q (q (w 0x1a8c0488747002e 0x2ea006c0070e66 0x58400287330152 0x5e00387cb0046) (w 0xc43e1852d02f1 0x1ee43e980bb0936 0x5840028733002e 0x5e00387cb0046)) (q (w 0xba407a8297011d 0x104046408f8482 0x73401580f2811b 0x1fbc0f9820705ee) (w 0x116c24987c303c2 0x44c03640918922 0x18420380910f72 0xd52036c7d30e8e))) (q (q (w 0x26cc06584e1011a 0x1f0c3dc84571212 0x1b43c7849b0942 0x1b624887470fa6) (w 0xb0c2148099003d 0x163407a8297011e 0x1408886df00da 0x1ccc0b0800d002e)) (q (w 0x1de43e5855507c6 0x1c62006c023000e 0x1c3e94017800e 0x55c43a802480db) (w 0x9622b81c3014a 0x402046c9330901 0x462048c0f501da 0xe0c2d04099832a))))) (q (q (q (q (w 0xee407b81270112 0xe5c08887790f96 0x16ac40f819512fe 0x8d2044c6c30132) (w 0xa3417c82f70a16 0x8424987c303c2 0x862aa824b0a62 0x1401080910e8d)) (q (w 0x1c00687cb0046 0x564078830a8123 0x22ec0bb81cf1146 0x1ac36f82e902a6) (w 0x17842d885bd0132 0xee41f586230bd2 0x206c3a384910f1e 0x1f2c01180050042))) (q (q (w 0x1b400b809107c6 0x342a488410d86 0x22403540a5800e 0x14010874702e6) (w 0x5c04887cb0046 0x342a4884100da 0xc2a035c0a5000e 0x20342f382b709e2)) (q (w 0xba435180e50b5e 0x1f2c00280210e8e 0x54c006806d002e 0x8c003806b0dbe) (w 0x2460b280e28113 0x294214806b0112 0x1e3c00b80050042 0x3401180070f96)))) (q (q (q (w 0x943e1406b80da 0x1244250849b0f72 0xd6400b8005004b 0x1f2c1e5806d00d6) (w 0x1ae0068023000e 0xebc2b2838b06d5 0x24421b84310cd6 0x1a8c030880b00b2)) (q (w 0x1f4c0108747053a 0x1ac2a4800d0f1e 0x8c00b80050922 0x92010c0070f96) (w 0x843e9802586b2 0x8c0068017000a 0x1600387cb0796 0x2232003c0b10d55))) (q (q (w 0x3b4291810909fa 0x5e0fa8698801b 0x152442080070d11 0x1e00280091242) (w 0x25dc08d82b105fd 0x860ae850a8013 0x3e4003c0070e31 0x1b606d801480d7)) (q (w 0x1cc2044c3fb000d 0x1cbc00a89910942 0x2d40448725000e 0x3c3144089800a) (w 0x134421b84310b4e 0x200c292897b0ee2 0x22401981ff0aaa 0x1cbc00a84911222))))))))) (q (q (q (q (q (q (q (q (w 0x144c08007016a 0x1a7406d8012801f 0x3e00780070046 0x2144037849100c9) (w 0x1eca032c1110ee6 0x124400987bd01d6 0x1dcc2928851012a 0x3c07c80650046)) (q (w 0x1cbc036400f800e 0x1afa007c007001e 0x1a72032c69b0162 0x125c301801301da) (w 0xaac0d98065002e 0x140c284884104da 0x27c462853d1222 0xf2c03c8023000a))) (q (q (w 0x1c007877307f6 0x2514325401780d6 0x1ef43d9818b0642 0x5c2488013097e) (w 0xfec03c877300d6 0x1c00783cb0046 0x5e285820a801f 0x17403484370155)) (q (w 0x1ee43e1854900fa 0x1e3c3e984a10936 0x1b0c35181a31186 0xf8c39980b9016a) (w 0x1c01c8005013e 0x1a1a02ec00f0f96 0x19602e8005013e 0x7cc1c3822309cd)))) (q (q (q (w 0xb44285860100d7 0x1f0c020810f04d6 0x7040de84930676 0x1840b2803f0f72) (w 0x1e3c02c880b026e 0x13405887d3004a 0x124402e80650d86 0x27c1e583e30072)) (q (w 0x3c3e58007000a 0x1e2b18708800b 0x3e4a584310311 0x41a012c4330891) (w 0xd3c2c0894b0862 0x57c01185490a5a 0x1c4ad871108ae 0x1400089530922))) (q (q (w 0xc0c18387e6800f 0x4cc1e940118022 0x314421881f0586 0x3a4072818f0b56) (w 0x51403340398772 0x142c4978200807f 0x16c407287be8083 0x412026c2a90c2e)) (q (w 0x10ac01c40599236 0x1f1c36e896d085a 0xaa4000851b093e 0xe42c087b68073) (w 0xf4c186855500f6 0x44258273009a 0xe600283b90046 0x92c4d7854900fd))))) (q (q (q (q (w 0x1c0f08039119a 0xe6002800100b2 0x428d80111199 0x6dc19c401181da) (w 0x1401182a90a5a 0x212c01c89150022 0x1400080590046 0x2c419c88cc8023)) (q (w 0x8c4258011016a 0x24a2008c0050002 0xdac0d384450e9a 0x9c01584071186) (w 0x7cc1038533039a 0x128c03084910fde 0x4008805903c2 0x2a013c007000a))) (q (q (w 0x20ec07e8103062e 0xd6400380270006 0x402c84770946 0x195a001c011000a) (w 0xb0c053400b880e 0x1634216842b0bba 0x2c36e877f011e 0x155446685810f8e)) (q (w 0x6b4251851b0772 0x245414f80110222 0x1401180010006 0x1b6424f86dc804f) (w 0x128c06f80f5005e 0xc7410e836a8057 0x10a426b402f87a6 0xbc30687e307d6)))) (q (q (q (w 0x9c203802b0a92 0x146c1dc8003122a 0x128c00880610922 0xe00380050002) (w 0x26bc2888251019d 0x7cc10381e105ee 0x16424881e103e2 0x9e00084a300c2)) (q (w 0x1b740d188ff011d 0x101c2c0800b0d82 0x233405c8027122a 0x425180070046) (w 0x2e0018011000a 0x7fc0ee806b03e1 0xc04f800b002e 0x128c02c801100c2))) (q (q (w 0x1c00280010922 0x3c04d826e8007 0xe8c17b825110f6 0x24240f080cb019e) (w 0x152413984571366 0x3c04180708017 0x14c42a48273007a 0xc005849d0f1a)) (q (w 0xf8c1e58491000e 0x8c2c080050002 0xbd446d400b800a 0x2e4161858d0dba) (w 0x33c0ff80330d82 0x124422b852d0196 0x152400180070002 0x8c2c087450e62)))))) (q (q (q (q (q (w 0xfa007c00b000a 0x46120813101da 0x67c01a80251295 0x7c0474017880e) (w 0x1a8400b81430dba 0x146c2aa803d0022 0x1acc001845b0922 0x1d1439887c70ed6)) (q (w 0x3c24e878d0016 0x1401185810002 0xe74218894a8017 0x101c0d180690892) (w 0x2c05c89630d82 0x1cc4007849d0f1a 0x8c00085810a92 0xa32005c003000a))) (q (q (w 0x52c02081d913b2 0x7416b824b0386 0x1a84030878c801f 0x1e1c030869a8023) (w 0xf4c02680110932 0x9cc0ab800f063a 0x1c24880230772 0x424e800b0006)) (q (w 0x12643c3400f800a 0xb444d640118f1a 0x124422b80cb019e 0x2c00180070002) (w 0x22ec2d04017800a 0x11e41a483830822 0x24c445981451116 0x3c3ed80ed038e)))) (q (q (q (w 0x59435080b1032a 0x5c24e87c10f1a 0xce429b87750f8e 0xc22d800b0b02) (w 0x146c0008023000e 0x1fca000c3b9000a 0x1c2a001c0e501d2 0xfbc08c40058002)) (q (w 0x2e1e1866a800f 0x3e2a486eb0ff5 0x244200bc3fd0dc9 0x884100401d895a) (w 0xeac11385ac803f 0x4b2011c1290096 0x16c08a836b0786 0x12b429d40258662))) (q (q (w 0x3c07f40278a4e 0x247449d402b80a2 0x1732017c50f0a26 0x41a019c2bb058e) (w 0xd62a4852d0876 0x1d4201cc5270a75 0x1b7a01ec75f004e 0xfe25684a90246)) (q (w 0x1b52020c0350dbd 0xfc0208039006a 0x4640c2800101ca 0x9e01380408073) (w 0x1e7c36a85270449 0x266c09f82e1004e 0xf401c85a90bb6 0xa64120800101da))))) (q (q (q (q (w 0xe61fe83e0804f 0xf615382a30ebd 0x227201fc3b707d5 0x1c8a020c54b0786) (w 0xb7201cc3fd0072 0x7e42b5404d8566 0x16ac421880080b3 0xe057816d0006)) (q (w 0x210c3f187f504bd 0x17608c85ab0b52 0xa5c07a8889027d 0x99c0f640618482) (w 0x19e17e85ec80cb 0x13ec04640698a92 0x3427f888d0502 0x1ae0c98814801b))) (q (q (w 0x1b615382a90e3d 0x13f422988eb0501 0x6bc1ef831d08c2 0x47404f80ad0142) (w 0x16c42f080ed127a 0x1f8c32f86410cca 0xa8428d85390cba 0x1c61a1817a80df)) (q (w 0x1c8a006c0ed0019 0x13203cc40101a6 0xf0c20d880f1312 0x1462026c401101a) (w 0x5c203ec94b0b02 0xe7c4ca87ed101e 0x10041ce84470346 0x1274008407f886e)))) (q (q (q (w 0x78c11e81ea8023 0x69c4bb81cd0012 0x30c09585070632 0x247c22780cd01a2) (w 0x2034200885f0e46 0x262a48075001e 0x22044c07904e6 0x3340908171107a)) (q (w 0x1e40178723089e 0x1d4007880d0802 0x276c49440098a92 0x27c1ef8507076e) (w 0x146c4cd814705c2 0x19942ca85e101da 0x384046c65d0fc6 0x203415b851b0a72))) (q (q (w 0x1fec2a487070716 0xe6400480b30542 0x10a40ae87c0811f 0x3541f583fd11da) (w 0x27c1db87e30e46 0x14e449e806f0cba 0x1d743db86c1032a 0x1fec266851b07c6)) (q (w 0x9cc35982a101da 0x10a4236406f8432 0xedc3a783eb0df2 0xe2c39183df07fa) (w 0x2463fd85490e0e 0x6e40c281230d9d 0x1f8c048809f127a 0x146c35885390cba))))))) (q (q (q (q (q (q (w 0x1bc285409181ae 0x23c06b80910b02 0x2cc40680ed0542 0xf7a037c3990012) (w 0x24a404f8429007e 0x14c417b80e9017a 0x3c3ae87450f7e 0x1fec2a487070716)) (q (w 0x14e432e87e300de 0x24059851b00da 0x154438f403f8732 0x1fd41db83df013e) (w 0x19cc074842907d6 0x152428d87370b0a 0x160401f408f801e 0x14e432e87e3011e))) (q (q (w 0x203415b851b00da 0x1fec2a487070716 0x1bc1cc80090166 0x242cd831e8013) (w 0x10a004c80d00de 0xdf40ed804f00ee 0xcdc1da83530402 0x1dc41ef844b0a5a)) (q (w 0x5340b381630216 0x1fec26885490082 0x25bc007804d0862 0x20341e1841b0566) (w 0x15ac17081f8807f 0x106076865d0322 0x1f0447680438a72 0x1b6150851b07c6)))) (q (q (q (w 0x11b43a783430085 0x1b2021c2a10a36 0xb7402185810042 0xe641f18273007e) (w 0x203420d82b30862 0x1341e1896f0166 0x1fec00484d100fa 0x19cc18f4021801e)) (q (w 0x1f42188021007f 0x24268800f0a92 0xcbc04640218ff6 0x146c398806d1372) (w 0xcbc1a1874e80df 0x1d5c4dc808d0082 0x146c03785810e3e 0x10dc04b8009056e))) (q (q (w 0x8403f80b30542 0x202004c00f101a 0x1604021404187fa 0x2cc04b800900da) (w 0x104007880d00fe 0x10dc01f8021086e 0x2600785490042 0x247c02a805b131d)) (q (w 0x1d41c583fd06d6 0x1fec2a487070946 0x10c403e40218922 0x104008403f886e) (w 0xacc0674043812e 0x106c4b7801108ae 0xfc021807d0786 0x24248802109a2))))) (q (q (q (q (w 0xe643fd880d001e 0x1b0c221816a8013 0x27c057813d0e46 0x10ec36f858d0b26) (w 0xe3440682b70852 0x148c3fd85490e0e 0x131c2ba40118482 0xf7a010c97702e2)) (q (w 0xb4c0b487710a0e 0x8201fc80d0336 0x112c01f817113ce 0x1c6404486a30022) (w 0x1d7c406800f0e66 0xe2c1ba800900ea 0x9cc3fd85490e0e 0x17c11d81248023))) (q (q (w 0x1c8c0d480d904ce 0x152438383fd0c42 0x2034285807901ae 0x1c8c221808a8043) (w 0x8c404f867f008a 0xc2c04c806b023a 0x1e3c4dd85e50b52 0xba404e87190042)) (q (w 0x10ec36f810b02a2 0x1d415b83e30852 0x1524383838d06f2 0x203416882730ff6) (w 0xa7406b86c3032a 0x1e435180ed0ebe 0x8ec03283de8043 0x35c3b881a90a0e)))) (q (q (q (w 0x27c011403f85a2 0x6844db867f07be 0x1c640e7803f00d2 0x12e43c78343001a) (w 0x111c0ae83fd0f86 0x1a8c14e80210896 0x148c00880790a16 0x1d7c40687d304e6)) (q (w 0x1c1c1c580750012 0x20f2008c7fb0a92 0xbc391844f0242 0x862a480750802) (w 0xadc36180af00b9 0x3c17b85730852 0x63c07485310a92 0x1a8c01e875f0dbe))) (q (q (w 0x1c43c7402f8e66 0x18840b48038807b 0x1f0c229803d07fa 0xa5426d880d0056) (w 0x3c17b85730852 0x1b7c07485310a92 0xbc406402b80f6 0x3c17b802100f6)) (q (w 0x84351802b0b36 0x1ee4008874705ee 0x20342a480090e0e 0x1fc3354011801e) (w 0x86007880d009a 0x16a2015c4db0ad5 0xd0c04c843700b2 0x1f0c20d878f0cd6)))))) (q (q (q (q (q (w 0x141c29682b312de 0x5d40bc82dd015e 0xa74007880d0d86 0x8435180ed0ebe) (w 0xbe39987fb09a2 0x474051804712c1 0x69400b878f01ca 0xc2c11c82370cfe)) (q (w 0x176c42185af0bca 0x63c09f85dd0bbe 0xbc01886df05d2 0x1f4c3bc87330482) (w 0xa7422d880d056e 0x8435180ed0ebe 0x243fd801109a2 0x25bc020800a802f))) (q (q (w 0x7bc2d488bc8017 0xbe26d82230ad6 0x11408e88a906bd 0xbc2ba822103de) (w 0xbe1a1831d08d6 0x1dec33f804f0059 0x262c04f80c70046 0x2143b8402387be)) (q (w 0x73c01780230a0e 0xd0c38c800d0386 0x1b0c0ca815d0f86 0x5c06b82d10a16) (w 0x9cc291829d01da 0x1e3c3af880d0fa6 0x8435180290016 0x243fd801109a2)))) (q (q (q (w 0x14c417b8928802f 0x134401480170e8e 0x3c3fd80090022 0x941e28650801f) (w 0x1e3c1fe832b06d6 0x1ee41c584a10e32 0x12443e9870700ea 0x126c48687c28023)) (q (w 0x1344014800b0f1e 0x15243fd800f0022 0x266a004c0090fa6 0x6c4004400b9192) (w 0x1d42002c0050013 0x1e7c007c79d0b02 0x5e00080090023 0x245c49484e50bd9))) (q (q (w 0x1524030842908b2 0x24cc0c540218a4a 0x245c17084db1336 0x8436a843b11b6) (w 0x1e5c1a185250a92 0x245a010c0090002 0x5b421485a90056 0xe074851f0006)) (q (w 0x8e26d842902f5 0xb6c1ba829508b2 0xc35c880d0e0e 0x1cf403d86d501d2) (w 0x1e5c1a184530042 0x1e742a487950942 0x182010c0090002 0x5742458429067a))))) (q (q (q (q (w 0x1b5435c805103ba 0x1cf40138035015e 0x1a5401084ad003a 0x400487511242) (w 0xcc185401d8a6a 0x1c27685e50cde 0x3b40ca817b1376 0x147c00681d303a2)) (q (w 0x67434f8072800f 0x1b5417480070852 0x15241a187990ece 0x2400087510a4a) (w 0x1dcc3cb80ef01da 0x1ae449086950a4a 0x43ce85491082 0x172c39e40078012))) (q (q (w 0xda424b8453000e 0x7439387730f2e 0x1e00080090f2a 0xa8c39e85cb0e4d) (w 0x1d444908695053a 0x1e0400b8005000e 0x3a003c0010012 0x12006c0090002)) (q (w 0x343cf80070bde 0x1e7a003c0090002 0x24000800d07f6 0x271a002c005000e) (w 0x120a003c343077e 0x26324856b04f2 0x1e3f18649000d 0x6aa006c229098d)))) (q (q (q (w 0x16043d5400f8642 0x43a940178ea6 0x86190893e803b 0xfc2012c52f10cd) (w 0x1c2a013c3170632 0x8c4b540298ee6 0x1440fe82f9052a 0x15fc3d080030d72)) (q (w 0xa8c1a1849708a6 0x269a001c6610d2a 0xe00186d500f6 0xc39385cb134d) (w 0xe3ce87510f2a 0xbec46d850f051d 0xc06f80e90daa 0xe33086950a56))) (q (q (w 0xc011c0290f2d 0x2e120800a8007 0x210c3f188010df1 0x2bc04c85ab0b52) (w 0x149408d40298546 0x9621a80248057 0xb61c8834106b9 0x2302017c8b101a9)) (q (w 0x16043bd4031886a 0x14a41fc83f08067 0xc6418b84350066 0xddc1bd837d0a32) (w 0x18ec2bf85188067 0xdec0198653000a 0x26a2019c37d06ee 0xbc3f04035800a)))))))) (q (q (q (q (q (w 0x147c003402f8772 0x25d2003c049008e 0x63410b403989b6 0xd1c1af403d8756) (w 0x1cc424d801a807f 0x10641887328037 0x1bfc397801b0029 0x1ca439387330e4a)) (q (w 0xffc39984050082 0x2174399401b8e66 0x11c2c4401b8036 0x14d400d40418092) (w 0x10e2a481488037 0x7e1588209003d 0x18f2022c3fb0e35 0xd43d640338066))) (q (q (w 0x22dc483875c808f 0x13e00b87ac809b 0x26a2028c4350085 0x43d64055809a) (w 0x14bc01840598f3e 0x2e14c800a8063 0xf2004c5210011 0x402a403d8096)) (q (w 0xa6412f404b8a6a 0x12c3a9405b8482 0xfa02ec75f0ea2 0xb430281810082) (w 0xb627a83bb077a 0x1d2201fc3b9037d 0x231435280ed1222 0x4c3b040418f5e)))) (q (q (q (w 0x1d22009c71b0f9e 0x248435280ed1066 0x124400987a107fe 0x225a009c7af0082) (w 0x2540a587490366 0xc7448784b30182 0x165440f80b507a6 0x126c311861b002a)) (q (w 0x1e441dc87cf0df2 0x114352871b03f6 0x1ebc00987a11242 0x4e41889710faa) (w 0x56496850f1039 0x106009804b0fad 0x1cca022c01300a9 0x6e38f801b04fa))) (q (q (w 0x17e21884370ca5 0x18647789a304e1 0x1c5a032c2df0035 0x2562034c78d07f6) (w 0x1e02035c01b0d5a 0x15fc38140038006 0x20c4386406d8ee6 0x1dcc0368013000a)) (q (w 0x2c40ca892680db 0x1b438b406f884a 0xc3c9406d8ee6 0x1c62bf80128007) (w 0x1e7200ec01d0ea1 0x134402f4073934e 0x16a02fc7fb0086 0x61c14c81190ba6))))) (q (q (q (q (w 0x1ac35c86d5059a 0x18c3c0406b84b2 0x149441888d90f06 0x12dc3a78851096e) (w 0x124c0b7406390a2 0x1421c871a80ef 0x1c6203cc8310e1a 0x1e638180790a8e)) (q (w 0x6a03dc1bd0035 0x31c00d407d84da 0x20606c801a80ff 0x6a042c1c10035) (w 0x70c00d40898496 0x23616c801a8117 0x6a047c8930035 0x23d400d4091859e))) (q (q (w 0x266264801a812f 0x6a04dc10d0035 0x172c00d409d906a 0x6e030801a813f) (w 0x1c32011c0230f3d 0x18629287a3012a 0x8e01180010f49 0x9a050c09708e1)) (q (w 0x5f41ee809307e6 0xc421a852f0782 0x4020402787ea 0x126c229800e8003) (w 0xc649087ac801f 0x143d64041802e 0x28e2b083d68127 0x1c22052c17f00f1)))) (q (q (w 0x6c43d6406380c6 0x13343fd40a7800a 0x1b43d284970042 0x124211802c8153) (w 0x185408f8925037e 0x19142d886490bfe 0x114c24b86470c7e 0x1e4c05480b10642)) (q (w 0x1acc03681b10f4a 0x65414e87a704e6 0x1aec34b804f0ea6 0x203404680050f46) (w 0x16c0050082 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8322211925),(1,75264044950195159594098772),(2,2072663),(3,68623504908040331697814292930874253321),(4,1022571721747150195295640870967),(5,26296424243129542303227924),(6,9076874571033704063154),(7,309519165776233371479642120221),(8,16644735060),(9,16913473660),(10,12282224790),(11,14362288214),(12,20771297059784266967696001725559767062),(13,70126147123832480853164084),(14,139102583947328),(15,12819341489),(16,107598382910852910686052425),(17,9335088446873300566118),(18,16980492503),(19,1761493),(20,255041944922882352690147565590),(21,1139547610358988974),(22,9335079439664717160500),(23,26297272838395678129823769),(24,117658012811350),(25,9798992004),(26,16643981399),(27,15348159483824466067464),(28,12751986799),(30,2292169798806215334382848591446033),(31,12544240881519320178708),(33,16980558046),(34,2064508),(35,16644751480),(37,8120885333),(38,2064505),(40,16980558039),(42,2064632),(44,1139547059529613432),(45,11363464595622852763668),(46,136353804877888),(47,1139545961024634966),(48,136903559774294),(49,16711745608),(50,137999179481140),(51,139104999694495),(52,16711024712),(53,4300262072179287339365259423195158),(54,2040039),(55,309510702004061838383293603848),(56,138555176132673),(57,16913170516),(58,139104999997649),(59,13134644792563942072388),(60,168),(61,95119098552372),(62,97867541938228),(63,117107988783156),(64,117107988668468),(65,139104999694519),(66,92919806599220),(68,12282388532),(69,125905424130100),(71,103366375276596),(72,103915527053364),(73,139104865665144),(74,136905708314793),(75,124805576818740),(76,959364588843016244),(77,1121500773101920308),(78,103364630306868),(79,16980041780),(80,8560320682279046381620),(81,102763306844201000429395988),(82,16711983320),(83,139102583955576),(110,716156463525953600),(115,35666447917888307183476761),(139,19608222523853548101918147478410174484),(165,1112516666678870180),(167,88521222651934),(173,136347831435329),(193,136904499298328),(216,16980582613),(244,16710631448),(257,88520954216476),(271,139105000087743),(274,139104731250847),(346,702645112270397461),(362,6752192925954107408407),(379,12819292332),(436,15436906723),(467,16040902799),(610,1032472521277227706945060118553),(620,138554371571901),(698,15973728446),(760,9187334333253415149718),(775,2040009),(778,3514709),(800,3416421),(887,255043456596755788029891911700),(1004,16712122521),(1021,2072812),(1039,3416405),(1046,136904768684215),(1048,2040023),(1059,2924885),(1064,2040040),(1070,2040024),(1114,15906668685),(1119,9224480046622218576019),(1129,12544348967910376710169),(1142,963880278937100359),(1168,2039961),(1170,102762421323924269040902169),(1174,16778715295),(1205,139104932839614),(1208,2040021),(1226,14027448510),(1262,16980304062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720985 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x7600e81b10ebd 0x149436b843b0085 0xc43c9869701ce 0x16403680230a42) (w 0xb400e80a7000a 0x8200ec005002e 0x14941124021892e 0xc8406f803c8047)) (q (w 0x21c3c985f10cf6 0x7422181b10e7e 0x2543d18075116a 0x14d401886970a7e) (w 0x183c3c1849b00f2 0x25ac36b87ab0f4a 0x15c411183a703fa 0x1b401585250a92))) (q (q (w 0x17c00e402b8ff6 0x1a5c151802a805b 0xb2015c5350062 0x1cfc30787830a4a) (w 0xae2a4802b0106 0x152401580670045 0x7439f40238ea6 0x1e0c011809f012a)) (q (w 0x8e03c85250c1e 0x1e2015c08500f1 0x14c03c402d80f6 0xf625980788063) (w 0x1e2020c08b00f1 0x12dc03c404383d6 0x13e0ef80788093 0x2029c0050045)))) (q (q (q (w 0x14bc028405991a6 0x125c1dc801880a3 0x1e200cc3210002 0x76403c405780ae) (w 0x8405184c480bf 0x190440f80b50642 0x183400380368043 0x19e0768018806f)) (q (w 0x14f203ac03d1059 0xbdc04d4079807a 0x1ee015802d0066 0x1340028051002d) (w 0xc402b8032802f 0xb8401c80088063 0xa2400f80428013 0x4ec07d8030803f))) (q (q (w 0x10e02880548073 0x4e409a80bf0061 0xf5c42380768063 0x20c4021404d8642) (w 0x1d5405a804c80a3 0x144023404d8ea2 0x1560288052808f 0x11a02bc0ed0051)) (q (w 0x149403c407792e2 0x1e4c00780608107 0x1ebc03687a500ee 0x1e0c02380510046) (w 0x4a030c0510f56 0x1aa02ac04700aa 0x1e5c1a1849b0012 0x185402c89710f02))))) (q (q (q (q (w 0x16c00585d10bae 0xb34057806d01da 0x3c04187408013 0x1cec3a189710e7a) (w 0x1543ae806d0012 0x1d42004c061008e 0x2e00080130362 0x1d4421280790099)) (q (w 0x1b43a7875700ee 0x11c030800b0a56 0x11a004c0090eba 0x1a82004c00903d2) (w 0x8c038400b9242 0x152007c04700a2 0x166004804d8afe 0x1eac3c680570e89))) (q (q (w 0x1b402880590f82 0xa02bc009008e 0x429580790362 0x3c02380510026) (w 0x37c00a400f8afe 0x1f0401480e90dba 0x3c3d5878d00da 0x24023805100ae)) (q (w 0x1a8449080468013 0x11c307800900b2 0x1bbc2af802e8013 0x134358400f8686) (w 0x1eba004c0090d82 0xe401840158046 0x248434240238332 0xe603b87508053)))) (q (q (q (w 0x1d5a02bc0510ea5 0x2d4007405980da 0x15c02380590e6e 0x32007c0550072) (w 0x112c2ba850f132a 0x1b421d892d05f6 0x1e43aa400d8a56 0x37202dc0e90032)) (q (w 0x102401880230192 0x8e0a780290d1e 0x3d400c80830305 0x60a014c9210d1a) (w 0xc403a80df0032 0xa434784090406 0x15c02c81550046 0x8e02380090072))) (q (q (w 0x16c0a7800d0d9d 0x164011800f0a56 0x11c004803900ae 0x11c307804700c6) (w 0xdc01f4009809a 0x114c1908021092e 0x1e3401780790f6e 0x1dd403687c111da)) (q (w 0x1d7415182c5016a 0x1443d580770f3a 0x11c004852500aa 0x2400580470c1e) (w 0xa32004c017008e 0x9c049400b80be 0x3604180170fae 0x32007c0170fa5)))))) (q (q (q (q (q (w 0x5c3af800f0afe 0x11ba010c0a5001f 0x28404b833509b2 0x36004800d0aaa) (w 0x341ec814b00f1 0xf401080410036 0x52006c009001e 0x2403e400f8002)) (q (w 0x6e004807e802b 0x222010c0090101 0x2404740238012 0xa60048090804f) (w 0x262017c00900c9 0x2416a40318012 0xe6004809c806f 0xaa01ec009013d))) (q (q (w 0x24016402b8012 0x26004807a805b 0xfe00b88310fa5 0x1eac02580830fa5) (w 0xfe006879d007e 0xd2020c0130fad 0x10c3d64035802e 0x15fc01f4043802e)) (q (w 0xd601a8042807f 0x34008803f0001 0x10c1f1805d0086 0xca000c083001a) (w 0x52006c01b0042 0x1eda008c0210056 0x87c01240158002 0x1f5c2a487ad13ba)))) (q (q (q (w 0x5c3eb8005002e 0x1400b815a800b 0xcc01788be800b 0x8c17c800a802f) (w 0x3400b400b8a62 0x7c013400d8a62 0xa3401d82f7005a 0xc4006804f0522)) (q (w 0x2c29880230022 0x462bf8044801b 0x1200bc9210009 0x1a8434a80110362) (w 0x20c40074011802e 0x442bf800f800a 0x14a008c0170d42 0x1442e801307ee))) (q (q (w 0x1e04418801c8027 0x1cf43d088510092 0x4e00080050026 0x155403989710009) (w 0x3e00780138026 0x1400bc57f00d1 0x19c3d5401b801e 0x5403687c11062)) (q (w 0x3c00d857f0e8a 0x3e00280110026 0xa401380390011 0x26007800b000a) (w 0x34418860f0005 0x3c002806d06d2 0x5c02040038002 0x1429a800f007a))))) (q (q (q (w 0x45c003806e8017 0x1eac476860d0a3e 0x1a8415a8425124a 0xc844188453092e) (w 0x1f043ba89210d82 0x24139806d002a 0x14d4007803d0082 0x2c1ac8003000a)) (q (w 0x3c01e80410afe 0x1cda001c0050a6a 0x1d3c00c80ed006e 0x183c34787530ea2) (w 0x14943ec883112e2 0x1b400187550eae 0x1006a 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h20 h44 h58 h64 h81 h92 h96 h110 h112 h120 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720985 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u112 Z2262 112),Z3661⟩,⟨(R Z352 u69 69),Z1365,Z2618,Z3916⟩,⟨Z544,Z1609,(R (R u57 Z2929 57) u58 58),(R Z4018 u20 20)⟩,⟨Z775,(R u37 Z1907 37),(R u64 Z3282 64),Z4103⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1157 85),Z2346,Z3722⟩,⟨Z460,Z1404,Z2659,(R Z3936 u120 120)⟩,⟨Z592,Z1726,(R u57 Z3014 57),Z4036⟩,⟨(R u112 Z812 112),(R u101 Z1995 101),Z3408,Z4122⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1239 57),(R u112 Z2466 112),Z3776⟩,⟨Z488,Z1511,(R u37 (R u21 Z2719 21) 37),(R Z3957 u120 120)⟩,⟨Z621,Z1771,(R (R Z3102 u92 92) u122 122),Z4057⟩,⟨Z923,(R u121 Z2093 121),Z3495,(R Z4150 u120 120)⟩⟩,⟨⟨Z187,(R Z1312 u58 58),(R Z2562 u58 58),Z3861⟩,⟨Z513,Z1553,(R u127 Z2849 127),Z3979⟩,⟨Z698,(R Z1843 u44 44),Z3178,(R Z4077 u96 96)⟩,⟨Z971,(R (R Z2169 u110 110) u122 122),Z3579,Z971⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1104 85),(R u112 Z2268 112),Z3668⟩,⟨Z404,Z1384,Z2642,(R Z3922 u20 20)⟩,⟨Z560,(R u64 Z1625 64),(R u121 Z2938 121),(R Z4022 u20 20)⟩,⟨Z779,(R u101 Z1934 101),Z3321,Z4108⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1168 85),Z2382,Z3746⟩,⟨Z466,Z1413,Z2677,Z3941⟩,⟨Z600,Z1735,(R u121 Z3028 121),Z4040⟩,⟨(R Z824 u96 96),Z2011,Z3432,Z4128⟩⟩,⟨⟨Z156,(R u57 Z1251 57),(R (R u112 (R Z2484 u110 110) 112) u128 128),Z3784⟩,⟨Z496,Z1517,(R u101 (R u85 Z2745 85) 101),(R Z3963 u20 20)⟩,⟨Z647,Z1782,(R u127 (R u121 Z3132 121) 127),Z4063⟩,⟨Z929,Z2112,Z3517,(R Z4155 u120 120)⟩⟩,⟨⟨Z284,(R (R Z1336 u92 92) u122 122),Z2568,Z3868⟩,⟨Z519,Z1559,(R u64 Z2861 64),(R Z3987 u96 96)⟩,⟨Z709,Z1869,(R (R (R Z3207 u110 110) u122 122) u128 128),Z4083⟩,⟨(R Z985 u81 81),(R Z2192 u44 44),Z3619,(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1109 85),(R u37 Z2278 37),Z3710⟩,⟨Z429,(R Z1391 u92 92),Z2647,Z3926⟩,⟨Z565,(R u37 (R u1 Z1677 1) 37),(R u121 Z2943 121),(R Z4027 u20 20)⟩,⟨Z785,(R u37 Z1959 37),Z3327,Z4112⟩⟩,⟨⟨(R u1 Z91 1),Z1182,(R u127 (R u112 Z2411 112) 127),Z3754⟩,⟨Z472,(R u85 Z1475 85),Z2687,(R Z3946 u96 96)⟩,⟨(R Z612 u92 92),Z1753,(R u127 (R u121 Z3038 121) 127),(R Z4046 u120 120)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u112 Z2052 112),Z3439,Z4141⟩⟩,⟨⟨Z174,(R u121 Z1274 121),Z2488,Z3792⟩,⟨Z500,Z1533,Z2796,Z3968⟩,⟨(R Z668 u69 69),Z1801,(R u127 (R u121 Z3144 121) 127),(R Z4068 u96 96)⟩,⟨Z954,(R (R Z2140 u44 44) u58 58),Z3563,Z4159⟩⟩,⟨⟨Z308,(R (R Z1340 u92 92) u122 122),(R Z2591 u122 122),Z3875⟩,⟨Z528,Z1591,(R u64 Z2877 64),Z3997⟩,⟨(R Z723 u110 110),(R u37 Z1879 37),(R (R u127 Z3259 127) u128 128),Z4090⟩,⟨(R Z1039 u92 92),Z2217,Z3637,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1129,(R u37 Z2290 37),Z3716⟩,⟨(R u65 Z443 65),Z1397,Z2652,Z3932⟩,⟨(R Z588 u44 44),(R u101 (R u65 Z1703 65) 101),(R u57 Z3001 57),(R Z4031 u20 20)⟩,⟨Z804,(R u37 Z1972 37),Z3351,Z4118⟩⟩,⟨⟨(R u1 Z104 1),Z1202,(R u112 Z2417 112),Z3763⟩,⟨Z478,Z1501,(R Z2694 u120 120),Z3950⟩,⟨(R Z616 u92 92),Z1760,(R (R Z3076 u44 44) u58 58),Z4051⟩,⟨(R Z904 u20 20),(R u57 Z2067 57),Z3463,Z4145⟩⟩,⟨⟨Z182,Z1288,(R Z2537 u81 81),Z3835⟩,⟨Z505,Z1545,(R Z2803 u120 120),Z3973⟩,⟨Z681,Z1818,Z3166,(R Z4073 u96 96)⟩,⟨Z967,Z2158,Z3570,Z967⟩⟩,⟨⟨Z334,Z1358,Z2604,(R Z3903 u96 96)⟩,⟨Z533,(R u127 Z1597 127),(R u57 Z2924 57),(R Z4009 u120 120)⟩,⟨Z749,(R u101 Z1891 101),(R u127 Z3263 127),Z4097⟩,⟨(R u21 Z1050 21),(R u112 Z2255 112),Z3652,(R u21 Z1050 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1076,Z2265,Z3663⟩,⟨Z400,Z1366,Z2619,Z3918⟩,⟨Z546,(R u64 Z1610 64),(R u121 Z2935 121),(R (R Z4019 u20 20) u96 96)⟩,⟨Z776,(R u37 Z1910 37),Z3317,Z4104⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1159 85),Z2347,Z3724⟩,⟨Z462,Z1406,Z2661,Z3937⟩,⟨Z595,Z1727,(R u57 Z3015 57),Z4037⟩,⟨(R u112 Z816 112),(R u101 Z1996 101),Z3412,Z4125⟩⟩,⟨⟨Z139,(R u57 Z1242 57),(R u112 Z2468 112),Z3780⟩,⟨Z489,Z1512,(R u37 (R u21 Z2720 21) 37),Z3958⟩,⟨Z622,Z1773,(R (R (R Z3104 u92 92) u122 122) u128 128),Z4058⟩,⟨Z924,(R u121 Z2096 121),Z3500,Z4151⟩⟩,⟨⟨Z191,(R Z1313 u58 58),(R Z2563 u58 58),Z3863⟩,⟨Z515,Z1554,(R u127 Z2850 127),(R Z3981 u20 20)⟩,⟨Z700,(R Z1844 u44 44),(R Z3183 u58 58),Z4079⟩,⟨Z972,Z2170,Z3613,Z972⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1106 85),Z2269,Z3670⟩,⟨Z405,(R Z1388 u92 92),Z2643,Z3923⟩,⟨Z561,Z1627,(R u121 Z2939 121),(R Z4023 u20 20)⟩,⟨Z780,(R u101 Z1937 101),Z3322,Z4109⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1169 85),Z2395,Z3749⟩,⟨Z469,(R u21 Z1456 21),Z2681,(R Z3943 u20 20)⟩,⟨Z602,Z1749,(R u121 Z3029 121),Z4042⟩,⟨(R u21 (R u1 Z836 1) 21),Z2030,Z3433,(R Z4129 u120 120)⟩⟩,⟨⟨Z159,(R u121 Z1265 121),(R (R u112 (R Z2485 u110 110) 112) u128 128),Z3786⟩,⟨Z497,Z1518,(R u101 (R u85 Z2746 85) 101),Z3964⟩,⟨Z648,Z1785,(R u121 Z3137 121),(R Z4065 u96 96)⟩,⟨(R Z932 u81 81),Z2117,Z3521,Z4156⟩⟩,⟨⟨Z288,(R (R Z1337 u92 92) u122 122),Z2579,Z3870⟩,⟨Z521,Z1561,Z2862,Z3990⟩,⟨(R Z719 u110 110),Z1870,(R (R Z3209 u110 110) u122 122),Z4084⟩,⟨(R Z1036 u92 92),(R Z2193 u44 44),Z3620,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1110 85),(R u37 Z2284 37),Z3712⟩,⟨(R u65 Z434 65),(R Z1392 u92 92),Z2648,Z3928⟩,⟨Z567,(R u37 (R u1 Z1678 1) 37),(R u121 Z2944 121),(R Z4028 u20 20)⟩,⟨Z788,(R u37 Z1960 37),Z3328,Z4114⟩⟩,⟨⟨(R u1 Z92 1),Z1190,(R u112 Z2412 112),Z3755⟩,⟨Z474,(R u85 Z1481 85),Z2688,Z3947⟩,⟨Z613,Z1754,(R u121 Z3040 121),Z4047⟩,⟨Z883,(R u112 Z2055 112),Z3449,Z4142⟩⟩,⟨⟨Z175,(R u121 Z1277 121),(R u57 Z2490 57),Z3823⟩,⟨Z501,Z1536,Z2797,Z3969⟩,⟨(R Z670 u69 69),Z1812,(R u121 Z3150 121),(R Z4069 u96 96)⟩,⟨Z956,(R (R Z2141 u44 44) u58 58),Z3564,(R Z4162 u120 120)⟩⟩,⟨⟨Z309,Z1341,(R Z2592 u122 122),Z3877⟩,⟨Z530,(R u127 Z1592 127),(R u57 Z2920 57),Z4001⟩,⟨Z724,(R u37 (R Z1888 u5 5) 37),(R (R u127 Z3260 127) u128 128),Z4092⟩,⟨(R Z1040 u92 92),Z2219,Z3641,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1140 21),(R Z2325 u110 110),Z3718⟩,⟨(R u65 Z447 65),Z1398,Z2653,Z3933⟩,⟨(R Z589 u44 44),(R u101 (R u65 Z1704 65) 101),(R u57 Z3002 57),(R Z4032 u20 20)⟩,⟨(R u112 Z807 112),(R u101 Z1985 101),Z3359,Z4119⟩⟩,⟨⟨(R u65 Z116 65),Z1214,(R u127 (R u112 Z2418 112) 127),Z3765⟩,⟨Z479,Z1503,Z2700,Z3951⟩,⟨(R Z617 u92 92),Z1763,(R (R Z3099 u122 122) u128 128),Z4053⟩,⟨(R Z906 u20 20),(R u57 Z2070 57),Z3465,Z4146⟩⟩,⟨⟨Z183,Z1296,Z2541,Z3854⟩,⟨Z507,Z1546,Z2806,Z3974⟩,⟨Z684,Z1822,Z3168,(R Z4074 u96 96)⟩,⟨Z968,(R (R Z2164 u110 110) u122 122),Z3572,Z968⟩⟩,⟨⟨Z335,Z1362,Z2610,Z3908⟩,⟨Z539,(R u127 Z1598 127),(R u57 Z2926 57),Z4011⟩,⟨Z761,(R u101 Z1894 101),(R u64 Z3275 64),Z4098⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u112 Z2256 112),Z3653,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1081 21),(R u112 Z2266 112),Z3665⟩,⟨Z401,Z1367,Z2626,Z3919⟩,⟨Z550,(R u64 Z1613 64),(R u121 Z2936 121),(R Z4020 u20 20)⟩,⟨Z777,(R u37 Z1913 37),Z3318,Z4106⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1166 85),Z2348,Z3742⟩,⟨Z463,Z1407,Z2664,Z3938⟩,⟨Z596,Z1729,(R u127 (R u121 Z3026 121) 127),Z4038⟩,⟨(R u112 Z818 112),(R u101 Z1998 101),Z3413,Z4126⟩⟩,⟨⟨Z141,(R u57 Z1245 57),(R u112 Z2470 112),Z3782⟩,⟨Z491,Z1513,(R u101 (R u85 Z2736 85) 101),Z3959⟩,⟨(R Z642 u5 5),Z1774,Z3105,(R Z4061 u120 120)⟩,⟨Z925,(R u121 Z2100 121),Z3503,Z4152⟩⟩,⟨⟨Z261,(R Z1314 u58 58),(R Z2565 u58 58),Z3864⟩,⟨Z516,Z1556,(R u127 Z2852 127),Z3983⟩,⟨Z702,Z1866,(R (R (R Z3205 u110 110) u122 122) u128 128),Z4080⟩,⟨Z980,Z2188,Z3614,Z980⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1107 85),Z2273,Z3707⟩,⟨(R u1 Z408 1),(R Z1389 u92 92),Z2644,Z3924⟩,⟨Z563,(R u37 (R u1 Z1666 1) 37),(R u121 Z2940 121),(R Z4024 u20 20)⟩,⟨Z782,(R u101 Z1941 101),Z3323,(R Z4110 u120 120)⟩⟩,⟨⟨Z87,(R u85 Z1170 85),Z2400,Z3752⟩,⟨Z470,(R u21 Z1461 21),Z2682,Z3944⟩,⟨Z604,Z1750,(R u127 (R u121 Z3036 121) 127),Z4043⟩,⟨(R u21 (R u1 Z842 1) 21),(R u112 Z2042 112),Z3436,Z4130⟩⟩,⟨⟨(R Z164 u20 20),(R u121 Z1268 121),(R (R u112 Z2486 112) u128 128),Z3789⟩,⟨Z498,Z1519,Z2753,Z3965⟩,⟨Z651,Z1788,(R u121 Z3138 121),(R Z4066 u96 96)⟩,⟨(R Z934 u81 81),Z2135,Z3524,Z4157⟩⟩,⟨⟨Z291,(R (R Z1338 u92 92) u122 122),(R Z2588 u122 122),Z3871⟩,⟨Z522,Z1565,(R u64 Z2868 64),Z3993⟩,⟨(R Z720 u110 110),(R u37 Z1873 37),(R (R (R Z3210 u110 110) u122 122) u128 128),Z4088⟩,⟨(R Z1037 u92 92),(R Z2194 u44 44),Z3632,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1111 85),(R u37 Z2285 37),Z3713⟩,⟨(R u65 Z437 65),Z1393,Z2649,Z3929⟩,⟨Z568,(R u101 (R u65 Z1692 65) 101),(R (R u121 Z2945 121) u122 122),(R Z4029 u20 20)⟩,⟨Z789,(R u37 Z1961 37),Z3339,Z4116⟩⟩,⟨⟨(R u1 Z102 1),Z1196,(R u127 (R u112 Z2414 112) 127),Z3756⟩,⟨Z475,Z1496,Z2689,Z3948⟩,⟨(R Z614 u92 92),Z1755,Z3052,Z4048⟩,⟨Z901,(R Z2060 u120 120),Z3454,Z4143⟩⟩,⟨⟨Z177,(R u121 Z1280 121),Z2511,Z3830⟩,⟨Z502,Z1543,Z2799,Z3970⟩,⟨Z671,Z1813,Z3158,(R Z4071 u96 96)⟩,⟨(R Z957 u20 20),(R Z2142 u58 58),Z3568,(R Z4163 u120 120)⟩⟩,⟨⟨Z331,Z1343,(R Z2593 u122 122),Z3881⟩,⟨Z531,(R u127 Z1595 127),(R u57 Z2921 57),Z4003⟩,⟨Z734,(R u101 Z1889 101),(R (R u127 Z3261 127) u128 128),(R Z4095 u120 120)⟩,⟨(R Z1041 u92 92),(R u112 Z2250 112),Z3645,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1142 21),Z2335,Z3719⟩,⟨Z455,Z1400,Z2655,Z3934⟩,⟨(R Z590 u44 44),Z1712,(R u57 Z3003 57),Z4034⟩,⟨Z808,(R u101 Z1986 101),Z3401,(R Z4120 u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1232 u96 96) u120 120),(R u127 Z2424 127),Z3773⟩,⟨Z480,Z1506,(R u37 (R u21 Z2710 21) 37),Z3953⟩,⟨Z618,Z1765,(R (R (R Z3100 u92 92) u122 122) u128 128),Z4054⟩,⟨Z920,(R u57 Z2074 57),Z3467,Z4148⟩⟩,⟨⟨Z184,(R Z1310 u58 58),Z2551,Z3858⟩,⟨Z510,(R Z1547 u96 96),Z2812,(R Z3977 u120 120)⟩,⟨Z694,(R Z1839 u44 44),(R u64 Z3172 64),(R (R Z4075 u96 96) u120 120)⟩,⟨Z969,(R (R Z2166 u110 110) u122 122),Z3574,Z969⟩⟩,⟨⟨Z343,Z1363,Z2615,(R Z3914 u120 120)⟩,⟨Z541,(R u127 Z1599 127),(R u57 Z2927 57),Z4013⟩,⟨Z772,(R u101 Z1898 101),(R u64 Z3277 64),Z4099⟩,⟨(R u85 Z1060 85),(R u112 Z2260 112),Z3656,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1103 85),(R u112 Z2267 112),Z3666⟩,⟨Z403,Z1379,Z2641,Z3920⟩,⟨Z555,(R u64 Z1622 64),(R u121 Z2937 121),(R Z4021 u20 20)⟩,⟨Z778,(R u101 Z1932 101),Z3319,Z4107⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1167 85),(R Z2353 u48 48),Z3745⟩,⟨Z465,Z1410,Z2675,Z3940⟩,⟨Z598,Z1732,(R u121 Z3027 121),Z4039⟩,⟨(R u112 Z821 112),(R u101 Z2000 101),Z3427,Z4127⟩⟩,⟨⟨Z150,(R u57 Z1248 57),(R (R u112 (R Z2482 u110 110) 112) u128 128),Z3783⟩,⟨Z495,Z1514,(R u101 (R u85 Z2742 85) 101),Z3961⟩,⟨Z645,Z1775,(R Z3129 u63 63),Z4062⟩,⟨Z927,(R u121 Z2109 121),Z3505,(R Z4154 u120 120)⟩⟩,⟨⟨Z262,Z1331,(R Z2567 u58 58),Z3866⟩,⟨Z518,Z1558,(R Z2855 u120 120),Z3985⟩,⟨Z703,Z1868,(R (R Z3206 u122 122) u128 128),Z4081⟩,⟨Z982,(R Z2191 u44 44),Z3618,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1108 85),Z2276,Z3708⟩,⟨(R u1 Z414 1),(R Z1390 u92 92),Z2645,(R Z3925 u96 96)⟩,⟨Z564,(R u37 (R u1 Z1672 1) 37),(R u121 Z2941 121),(R Z4026 u20 20)⟩,⟨Z783,Z1958,Z3325,Z4111⟩⟩,⟨⟨Z88,(R u85 Z1171 85),(R (R Z2406 u48 48) u63 63),Z3753⟩,⟨Z471,(R u21 Z1462 21),Z2683,Z3945⟩,⟨Z606,Z1752,(R u127 (R u121 Z3037 121) 127),Z4044⟩,⟨(R u21 (R u1 Z847 1) 21),(R u112 Z2048 112),Z3437,Z4131⟩⟩,⟨⟨Z173,(R u121 Z1271 121),(R (R u112 (R Z2487 u110 110) 112) u128 128),Z3791⟩,⟨Z499,Z1532,Z2764,(R Z3966 u96 96)⟩,⟨(R Z665 u69 69),Z1797,(R u127 (R u121 Z3143 121) 127),(R Z4067 u96 96)⟩,⟨Z936,(R (R Z2138 u44 44) u58 58),Z3525,Z4158⟩⟩,⟨⟨(R Z297 u69 69),(R Z1339 u122 122),(R Z2589 u122 122),Z3872⟩,⟨Z525,Z1570,(R u64 Z2873 64),Z3995⟩,⟨(R Z721 u110 110),(R u37 Z1875 37),(R (R u127 Z3258 127) u128 128),Z4089⟩,⟨Z1038,(R Z2195 u44 44),Z3635,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1112 85),(R u37 Z2287 37),Z3715⟩,⟨(R u65 Z440 65),Z1395,Z2650,Z3930⟩,⟨Z573,(R u101 (R u65 Z1698 65) 101),Z2999,(R (R Z4030 u20 20) u120 120)⟩,⟨Z794,(R u37 Z1969 37),Z3341,Z4117⟩⟩,⟨⟨(R u1 Z103 1),Z1197,(R u127 (R u112 Z2416 112) 127),Z3757⟩,⟨Z477,Z1500,Z2693,Z3949⟩,⟨(R Z615 u92 92),Z1758,(R u64 Z3070 64),(R Z4050 u96 96)⟩,⟨Z903,Z2064,Z3458,(R Z4144 u120 120)⟩⟩,⟨⟨Z181,(R Z1282 u81 81),(R u121 Z2516 121),Z3833⟩,⟨Z504,Z1544,(R Z2802 u120 120),Z3971⟩,⟨Z678,Z1817,(R u64 Z3161 64),(R Z4072 u96 96)⟩,⟨(R Z959 u20 20),(R (R Z2143 u44 44) u58 58),Z3569,Z4165⟩⟩,⟨⟨Z332,Z1346,Z2594,(R Z3900 u20 20)⟩,⟨Z532,Z1596,(R u57 Z2922 57),Z4006⟩,⟨Z747,(R u101 Z1890 101),(R (R u127 Z3262 127) u128 128),(R Z4096 u120 120)⟩,⟨(R u21 Z1046 21),Z2252,Z3651,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1156 85),Z2336,Z3721⟩,⟨Z459,Z1401,Z2658,Z3935⟩,⟨(R Z591 u44 44),Z1723,(R u57 Z3013 57),(R Z4035 u96 96)⟩,⟨(R u112 Z810 112),(R u101 Z1987 101),Z3403,Z4121⟩⟩,⟨⟨(R u65 Z128 65),Z1235,(R u127 Z2428 127),Z3775⟩,⟨Z486,Z1507,(R u37 (R u21 Z2716 21) 37),Z3954⟩,⟨Z619,Z1770,(R (R (R Z3101 u92 92) u122 122) u128 128),Z4055⟩,⟨Z922,(R u57 Z2080 57),Z3488,Z4149⟩⟩,⟨⟨Z186,(R Z1311 u58 58),Z2557,Z3859⟩,⟨Z512,(R Z1550 u96 96),Z2813,Z3978⟩,⟨Z697,(R Z1842 u44 44),(R u64 Z3174 64),(R Z4076 u96 96)⟩,⟨Z970,(R (R Z2168 u110 110) u122 122),Z3578,Z970⟩⟩,⟨⟨(R Z349 u69 69),Z1364,Z2616,Z3915⟩,⟨Z543,(R Z1600 u96 96),(R u57 Z2928 57),(R Z4017 u20 20)⟩,⟨Z773,(R u101 (R Z1904 u69 69) 101),(R u64 Z3279 64),Z4100⟩,⟨(R u85 Z1066 85),(R u112 Z2261 112),Z3658,(R u85 Z1066 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
