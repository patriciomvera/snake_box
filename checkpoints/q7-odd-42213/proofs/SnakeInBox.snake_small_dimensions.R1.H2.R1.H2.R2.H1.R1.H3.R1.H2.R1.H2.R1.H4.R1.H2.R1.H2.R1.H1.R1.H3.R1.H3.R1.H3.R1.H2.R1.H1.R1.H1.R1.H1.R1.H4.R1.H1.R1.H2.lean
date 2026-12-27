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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 57349) (lf 57349)) (lf 18143888220177) (lf 117111747322053) (lf 66528037642341)) (node (node (lf 110511187370117) (lf 126454038577176) (lf 110511187370117) (lf 110511187370117)) (lf 483363) (lf 1679437) (lf 2056439)) (node (node (lf 46731190509573) (lf 100067638165556) (lf 46731190509573) (lf 46731190509573)) (lf 29140480991253) (lf 117112149942421) (lf 1126035162746568894)) (node (node (lf 13745439023113) (lf 138552827412566) (lf 13745439023113) (lf 13745439023113)) (lf 103916399665309) (lf 1827035) (lf 3506487))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (lf 303139) (lf 56630687899719) (lf 1117020816129196200)) (node (node (lf 774704907479523460) (lf 125354795368476) (lf 774704907479523460) (lf 774704907479523460)) (lf 15906250925) (lf 6376005711) (lf 7986798647)) (node (node (lf 99516339626117) (lf 117659958689846) (lf 99516339626117) (lf 99516339626117)) (lf 34638307581975) (lf 9076798002144061571270) (lf 3547567)) (node (node (lf 972865490711117960) (lf 16912449643) (lf 972865490711117960) (lf 972865490711117960)) (lf 34638307647519) (lf 14564335777) (lf 3293511))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1543577607) (lf 1543577607)) (lf 125906229502117) (lf 8486466154191170060422) (lf 139104127590605)) (node (node (lf 82209907429036952849055752) (lf 126454441230366) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819226791) (lf 1712209) (lf 16712122600)) (node (node (lf 47830836387863) (lf 15436636262) (lf 47830836387863) (lf 47830836387863)) (lf 31339772813337) (lf 16711885013) (lf 3522841)) (node (lf 51131384569883) (lf 12819226783) (lf 13134568226422340206628) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 9664552976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100617059360903) (lf 8560262142083443769540) (lf 7584211053)) (node (node (lf 14161240211) (lf 16643981347) (lf 14161240211) (lf 14161240211)) (lf 797232803100295312) (lf 6107619411) (lf 68727732019293)) (node (node (lf 118207768879239) (lf 136352864600136) (lf 118207768879239) (lf 118207768879239)) (lf 12550824091) (lf 14698569883) (lf 3162411)) (node (lf 34636831121435) (lf 1614019) (lf 108203214782563847118569510) (lf 3342685)))) (node (node (node (node (lf 1106053) (lf 3506535) (lf 1106053) (lf 1106053)) (lf 10805829785) (lf 117111478853765) (lf 136904835916005)) (node (node (lf 110512261243017) (lf 136349643374616) (lf 110512261243017) (lf 110512261243017)) (lf 1532077) (lf 5167947789) (lf 2056419)) (node (node (lf 86321931657363) (lf 116560312827956) (lf 86321931657363) (lf 86321931657363)) (lf 11363464596172608782372) (lf 972894631594852500) (lf 3162371)) (node (node (lf 31337759285257) (lf 15301738596) (lf 31337759285257) (lf 31337759285257)) (lf 12685058205) (lf 14967038111) (lf 3277117))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (lf 1351717) (lf 56630687883271) (lf 876643)) (node (node (lf 43432789811215) (lf 136349911810076) (lf 43432789811215) (lf 43432789811215)) (lf 12684992653) (lf 6375989263) (lf 16712130775)) (node (node (lf 6641530511650192507012) (lf 12214730806) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 93696104703966975552176150) (lf 9076798002144061472918) (lf 3326217)) (node (node (lf 50029859676187) (lf 138555109113976) (lf 50029859676187) (lf 50029859676187)) (lf 1564859) (lf 14899871904) (lf 3457353))) (node (node (node (lf 4764917767) (lf 85771570872336) (lf 4764917767) (lf 4764917767)) (lf 1026919682631049348) (lf 40136939708425) (lf 1135037413930598604)) (node (node (lf 7674638256168252833928) (lf 138549069316126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 62127843418129) (lf 8389615707)) (node (node (lf 47830836371475) (lf 1597552) (lf 47830836371475) (lf 47830836371475)) (lf 1531963) (lf 16711885001) (lf 3522845)) (node (lf 85837127663781805736230924) (lf 12685025441) (lf 130307497435301) (lf 3490133))) (node (node (node (lf 13745036271621) (lf 85772107743256) (lf 13745036271621) (lf 13745036271621)) (lf 1035923583082487942) (lf 8560262142083443753096) (lf 7584194641)) (node (node (lf 29138736029715) (lf 1376323) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 14295916691) (lf 14020088513050138345532)) (node (node (lf 118209782145171) (lf 126458065109076) (lf 118209782145171) (lf 118209782145171)) (lf 33539064504349) (lf 51133398294557) (lf 3309867)) (node (lf 86441664369572614550765582) (lf 1613893) (lf 9076870068535266394278) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (lf 10805813401) (lf 125908377182341) (lf 136904835915945)) (node (node (lf 24740957921293) (lf 11275567132) (lf 24740957921293) (lf 24740957921293)) (lf 4094042157) (lf 15906513101) (lf 1859763)) (node (node (lf 117108525670547) (lf 12080472116) (lf 117108525670547) (lf 117108525670547)) (lf 11363464596172608667668) (lf 52232641372183) (lf 3252619)) (node (node (lf 10330428896601853558792) (lf 15772467302) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 16980091037) (lf 14967070935) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (lf 10773132750418740527108) (lf 127008023060679) (lf 1925347)) (node (node (lf 96217938927759) (lf 98966650126366) (lf 96217938927759) (lf 96217938927759)) (lf 1433647) (lf 16040730831) (lf 2023607)) (node (node (lf 7822230220957683957892) (lf 13423370312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 100617327796375) (lf 136903762043093) (lf 3490067)) (node (lf 120407060603027) (lf 12819226783) (lf 6913040483) (lf 3195211))) (node (node (node (lf 11208302727) (lf 98965710602256) (lf 11208302727) (lf 11208302727)) (lf 10846928735012479320070) (lf 12101424440460528091144) (lf 1957999)) (node (node (lf 10134659219) (lf 1597475) (lf 10134659219) (lf 10134659219)) (lf 62125695688721) (lf 14027432137) (lf 16980599003)) (node (node (lf 47832446984199) (lf 16913031292) (lf 47832446984199) (lf 47832446984199)) (lf 4228341787) (lf 9150562459341049888920) (lf 3326241)) (node (lf 103914386186381) (lf 104466222547104) (lf 1062975421309026468) (lf 3473751))) (node (node (node (lf 9740205138888510980100) (lf 98966247473176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 128104447402121) (lf 12175328519692063703106) (lf 974899)) (node (node (lf 46732801122323) (lf 14362673238) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 8043744303020015894674) (lf 139105000063164)) (node (node (lf 118209782145159) (lf 136353669906516) (lf 118209782145159) (lf 118209782145159)) (lf 68723570810925) (lf 68725718556701) (lf 3375413)) (node (lf 7010483411371519295630) (lf 46734143692805) (lf 9076870067985174806694) (lf 3309923)))) (node (node (node (node (lf 1409359877) (lf 3506545) (lf 1409359877) (lf 1409359877)) (lf 1319069) (lf 8412670172895966150788) (lf 128108474212521)) (node (node (lf 95118293082253) (lf 13087506460) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 15906480269) (lf 8121147495)) (node (node (lf 117108525703317) (lf 12214362166) (lf 117108525703317) (lf 117108525703317)) (lf 846776247694688404) (lf 12618104419007622332438) (lf 3350935)) (node (node (lf 7969714099905612644488) (lf 917611) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100905906333) (lf 14966972575) (lf 3260741))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (lf 125905692598437) (lf 118211393151111) (lf 62129722662989)) (node (node (lf 927837191354318991) (lf 109961766567966) (lf 927837191354318991) (lf 927837191354318991)) (lf 91277957943850287122137102) (lf 13893165199) (lf 2039929)) (node (node (lf 30238247673875) (lf 14362894422) (lf 30238247673875) (lf 30238247673875)) (lf 1107989974220161174) (lf 14564384921) (lf 3375385)) (node (lf 981886983952629915) (lf 12819325087) (lf 1876069) (lf 3342667))) (node (node (node (lf 13355835527) (lf 116557896908816) (lf 13355835527) (lf 13355835527)) (lf 127005338443943) (lf 119310502125765) (lf 16040911055)) (node (node (lf 10403111059) (lf 15301640227) (lf 10403111059) (lf 10403111059)) (lf 11879686313) (lf 1728595) (lf 2072701)) (node (node (lf 87421443301511) (lf 126457259802696) (lf 87421443301511) (lf 87421443301511)) (lf 12685107355) (lf 6376087635) (lf 3309861)) (node (lf 846764701413228692) (lf 565315) (lf 56631493189671) (lf 3391835))) (node (node (node (lf 110511187370119) (lf 109961363914776) (lf 110511187370119) (lf 110511187370119)) (lf 8560081976655523119240) (lf 1695939) (lf 811091)) (node (node (lf 29138736029701) (lf 1925288) (lf 29138736029701) (lf 29138736029701)) (lf 12282388627) (lf 1531274456545771540) (lf 137455464202430)) (node (node (lf 7896026202252887867526) (lf 14362173526) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11658900734477227884572) (lf 52232909938719) (lf 3506485)) (node (lf 1318945) (lf 55531042021381) (lf 57731273498697) (lf 3424613))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 286725) (lf 286725)) (lf 1297054836638056464) (lf 125907840344261) (lf 62129454227529)) (node (node (lf 110512261111941) (lf 10201423896) (lf 110512261111941) (lf 110512261111941)) (lf 876603) (lf 5436448837) (lf 2023651)) (node (node (lf 46732801187861) (lf 12080144436) (lf 46732801187861) (lf 46732801187861)) (lf 33538930286629) (lf 119311307415701) (lf 8389599345)) (node (node (lf 31337759301653) (lf 126459138850916) (lf 31337759301653) (lf 31337759301653)) (lf 139100906021045) (lf 14967070879) (lf 3522871))) (node (node (node (lf 4630683653) (lf 3375481) (lf 4630683653) (lf 4630683653)) (lf 319523) (lf 47833655336967) (lf 1925227)) (node (node (lf 918828891648401540) (lf 126454307012636) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992677) (lf 7449747535) (lf 7986667575)) (node (node (lf 117108525670533) (lf 125356540198966) (lf 117108525670533) (lf 117108525670533)) (lf 93694038668630720082395158) (lf 8191327264458147414166) (lf 3383707)) (node (node (lf 1269787) (lf 16913358972) (lf 1269787) (lf 1269787)) (lf 1432179320012783646) (lf 14899937488) (lf 3342663))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (lf 125906229436549) (lf 8486466157489704943750) (lf 139104127590573)) (node (node (lf 6493974569610265067656) (lf 10604077086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745419407) (lf 62127843434513) (lf 16712122584)) (node (node (lf 30238247673863) (lf 1925187) (lf 30238247673863) (lf 30238247673863)) (lf 66524279136309) (lf 14564368537) (lf 3326235)) (node (lf 51131384602653) (lf 12819341489) (lf 13134550210374361710628) (lf 3391829))) (node (node (node (lf 1122313) (lf 9664593936) (lf 1122313) (lf 1122313)) (lf 127005875364007) (lf 7969930299079227113608) (lf 62129856946257)) (node (node (lf 7748434236364146507923) (lf 16912449571) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 5839151123) (lf 68727731888189)) (node (node (lf 118209782161559) (lf 138551887888456) (lf 118209782161559) (lf 118209782161559)) (lf 16845856923) (lf 16846119067) (lf 3195179)) (node (lf 52231030448159) (lf 1630403) (lf 128108608413863) (lf 3211615)))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (lf 10805829785) (lf 125907571875973) (lf 128108608659657)) (node (node (lf 7379382255801213173892) (lf 138548666662936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1532079) (lf 7315628109) (lf 2056403)) (node (node (lf 99516071190675) (lf 117659824472116) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608782356) (lf 117112082825364) (lf 3187075)) (node (node (lf 84626873552489231146975240) (lf 136354743648356) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 16980091061) (lf 1827023) (lf 3326269))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (lf 55528894341157) (lf 98531217785703672605851654) (lf 1007723)) (node (node (lf 87420906365063) (lf 138548935098396) (lf 87420906365063) (lf 87420906365063)) (lf 15906349229) (lf 100949364644900102929432590) (lf 16712130743)) (node (node (lf 7822122132367603810436) (lf 136351656640566) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 93696104730989123407757334) (lf 9076798001593970114710) (lf 3457297)) (node (lf 10404369013426501156891) (lf 12819292335) (lf 122060287901856) (lf 3490121))) (node (node (node (lf 4765048839) (lf 86871082516496) (lf 4765048839) (lf 4765048839)) (lf 1368103) (lf 57729259986953) (lf 1135037413930598572)) (node (node (lf 1543675923) (lf 1376291) (lf 1543675923) (lf 1543675923)) (lf 16040452239) (lf 62127843385361) (lf 8389615675)) (node (node (lf 47832446984211) (lf 16643981379) (lf 47832446984211) (lf 47832446984211)) (lf 4228358203) (lf 14564270233) (lf 3490079)) (node (lf 88521223397525) (lf 104466222547104) (lf 1062977070778040516) (lf 3539285))) (node (node (node (lf 40133315338245) (lf 86871619387416) (lf 40133315338245) (lf 40133315338245)) (lf 1035927981531652230) (lf 647245) (lf 111225344864161882050265136)) (node (node (lf 46730922074131) (lf 1597608) (lf 46730922074131) (lf 46730922074131)) (lf 3959873587) (lf 14698602707) (lf 16980590828)) (node (node (lf 100615985488007) (lf 14227955796) (lf 100615985488007) (lf 100615985488007)) (lf 68723570860085) (lf 68725718605853) (lf 3326251)) (node (lf 88521357615255) (lf 46734412161093) (lf 8781695141208057757862) (lf 3342687)))) (node (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (lf 10805813401) (lf 7822338331541218279556) (lf 128108608430249)) (node (node (lf 42333143965709) (lf 98966515908636) (lf 42333143965709) (lf 42333143965709)) (lf 4094009381) (lf 14027432077) (lf 1728691)) (node (node (lf 117110136283283) (lf 12080513076) (lf 117110136283283) (lf 117110136283283)) (lf 103366241173668) (lf 12618104422856248672326) (lf 3260675)) (node (node (lf 10330428900450345598984) (lf 15435956326) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103915996946589) (lf 14967070879) (lf 3178821))) (node (node (node (lf 11074117765) (lf 3277179) (lf 11074117765) (lf 11074117765)) (lf 10773348923200854310916) (lf 118210990497927) (lf 2056427)) (node (node (lf 96217938911367) (lf 100066161770526) (lf 96217938911367) (lf 96217938911367)) (lf 4228243495) (lf 14027448463) (lf 16577781975)) (node (node (lf 7822230220957885309060) (lf 14227767363) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 105015642742935) (lf 119311441764505) (lf 3522835)) (node (lf 120409073901723) (lf 1564847) (lf 106993846205060452603936802) (lf 3244363))) (node (node (node (lf 13355786375) (lf 9664225296) (lf 13355786375) (lf 13355786375)) (lf 10847144907794593103878) (lf 12101532526851584983048) (lf 62129856897103)) (node (node (lf 10403094675) (lf 13422362659) (lf 10403094675) (lf 10403094675)) (lf 11879702697) (lf 14027432081) (lf 16980598971)) (node (node (lf 84022336846697872777953286) (lf 116561655005256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8254906427) (lf 1794139) (lf 3178789)) (node (lf 88521223348365) (lf 12752126112) (lf 1062977070777794724) (lf 3490135))) (node (node (node (lf 84122371432583) (lf 100065759117336) (lf 84122371432583) (lf 84122371432583)) (lf 128104984289445) (lf 1695949) (lf 1007715)) (node (node (lf 15944596496389) (lf 15302197348) (lf 15944596496389) (lf 15944596496389)) (lf 12550840499) (lf 1744981) (lf 16980476092)) (node (node (lf 6715326495144419672198) (lf 138552693194836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723570810909) (lf 68725718491165) (lf 3391797)) (node (lf 8191210140627843104918) (lf 55530236715013) (lf 1908841) (lf 3342691)))) (node (node (node (node (lf 2483101701) (lf 3539313) (lf 2483101701) (lf 2483101701)) (lf 10805780625) (lf 1630279) (lf 136904835670185)) (node (node (lf 112710479126669) (lf 109961632350236) (lf 112710479126669) (lf 112710479126669)) (lf 11879686309) (lf 1062963875027648652) (lf 8121147479)) (node (node (lf 99516071190661) (lf 13087719478) (lf 99516071190661) (lf 99516071190661)) (lf 103366241058964) (lf 12618104422856248573974) (lf 3391749)) (node (node (lf 972865490711134356) (lf 1925232) (lf 972865490711134356) (lf 972865490711134356)) (lf 9298010295745849426076) (lf 14967054545) (lf 3342661))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (lf 99517145063557) (lf 127008023044231) (lf 68727060930637)) (node (node (lf 927837191354310790) (lf 116558836432926) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702695) (lf 16040845519) (lf 8121032761)) (node (node (lf 47830433718291) (lf 15301640259) (lf 47830433718291) (lf 47830433718291)) (lf 1107986125593821334) (lf 119311441666201) (lf 3408153)) (node (lf 981886983818403986) (lf 105015642808479) (lf 55531981545509) (lf 3391821))) (node (node (node (lf 11208417415) (lf 117657408552976) (lf 11208417415) (lf 11208417415)) (lf 100616656707719) (lf 114912455614601) (lf 16040911023)) (node (node (lf 12013723795) (lf 15435874339) (lf 12013723795) (lf 12013723795)) (lf 97318390276241) (lf 5839167571) (lf 8389615725)) (node (node (lf 100615985504407) (lf 13422649416) (lf 100615985504407) (lf 100615985504407)) (lf 16845873339) (lf 8255168603) (lf 3211559)) (node (lf 846764701413228684) (lf 581699) (lf 108203214782563847118798918) (lf 3178845))) (node (node (node (lf 110512261111943) (lf 116558433779736) (lf 110512261111943) (lf 110512261111943)) (lf 1044928033423917192) (lf 1794255) (lf 811059)) (node (node (lf 46730922074117) (lf 1376368) (lf 46730922074117) (lf 46730922074117)) (lf 12550824083) (lf 1531270608053633044) (lf 137455464071358)) (node (node (lf 7896026205551489900678) (lf 15772336214) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12685107381) (lf 52232641437727) (lf 3522869)) (node (lf 18144022470681) (lf 97926090784102505085681668) (lf 66528037642343) (lf 3457381))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 548869) (lf 548869)) (lf 10805829789) (lf 112713432342661) (lf 66527500738633)) (node (node (lf 92919001391241) (lf 15771828248) (lf 92919001391241) (lf 92919001391241)) (lf 10994736881380318609442) (lf 6241787981) (lf 2023635)) (node (node (lf 46732801122309) (lf 13087703092) (lf 46732801122309) (lf 46732801122309)) (lf 31339638464533) (lf 118761551708356) (lf 25770819704)) (node (node (lf 31337759301641) (lf 15301697636) (lf 31337759301641) (lf 31337759301641)) (lf 139100906021021) (lf 14967038159) (lf 3359035))) (node (node (node (lf 4630814725) (lf 3408249) (lf 4630814725) (lf 4630814725)) (lf 417827) (lf 56629748359175) (lf 893035)) (node (node (lf 918828892453707908) (lf 10469859356) (lf 918828892453707908) (lf 918828892453707908)) (lf 11611185293) (lf 6375989319) (lf 2040055)) (node (node (lf 117110136348821) (lf 126456051843126) (lf 117110136348821) (lf 117110136348821)) (lf 93696104730989123407855654) (lf 9076798002144061571222) (lf 3178761)) (node (node (lf 17044376608787) (lf 16643981424) (lf 17044376608787) (lf 17044376608787)) (lf 12819325111) (lf 122060287901856) (lf 3375433))) (node (node (node (lf 4764803079) (lf 3211649) (lf 4764803079) (lf 4764803079)) (lf 810742502202318980) (lf 1646665) (lf 130307497500845)) (node (node (lf 7674638256168252850316) (lf 10604118046) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452263) (lf 62127843418185) (lf 16712007896)) (node (node (lf 47830433718279) (lf 1597547) (lf 47830433718279) (lf 47830433718279)) (lf 66524279136281) (lf 119311307448473) (lf 3391773)) (node (lf 85835946946058649289785356) (lf 12819341473) (lf 13134568226422339960868) (lf 3424597))) (node (node (node (lf 13745036271623) (lf 136349106503696) (lf 13745036271623) (lf 13745036271623)) (lf 127005875298439) (lf 8560262138234951729288) (lf 7584211025)) (node (node (lf 1220629) (lf 12080971828) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 14430150867) (lf 8389501021)) (node (node (lf 100615985488019) (lf 117661971955796) (lf 100615985488019) (lf 100615985488019)) (lf 9224227824150620029082) (lf 1126021967331868826) (lf 3244331)) (node (lf 52231030431767) (lf 1728707) (lf 131407143297191) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 1597573) (lf 1597573)) (lf 10805829777) (lf 125908377247941) (lf 128108608659625)) (node (node (lf 7379454313395251101828) (lf 86871887822876) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128655344124076) (lf 100344827939109294114897932) (lf 2056371)) (node (node (lf 117108257235091) (lf 125356405981236) (lf 117108257235091) (lf 117108257235091)) (lf 11363446580124630417428) (lf 118761551593620) (lf 3195139)) (node (node (lf 10330320810210796666888) (lf 138553766936676) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12684992669) (lf 14966972575) (lf 3277119))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (lf 55528357404677) (lf 118211393167559) (lf 1941739)) (node (node (lf 96216999387271) (lf 10603487262) (lf 96216999387271) (lf 96216999387271)) (lf 15906218125) (lf 14027448519) (lf 2023655)) (node (node (lf 7822230220957885309074) (lf 138550679928886) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 93696104730988573316399126) (lf 14564384981) (lf 3522833)) (node (lf 102815008792731) (lf 12819292319) (lf 14497218720) (lf 3539273))) (node (node (node (lf 9597689991) (lf 9663963152) (lf 9597689991) (lf 9597689991)) (lf 56628540203047) (lf 57729259970569) (lf 1067481769849749676)) (node (node (lf 5570207763) (lf 12080021539) (lf 5570207763) (lf 5570207763)) (lf 8781505959783715618958) (lf 14027448521) (lf 13946297033705294348346)) (node (node (lf 47830836371463) (lf 16644595832) (lf 47830836371463) (lf 47830836371463)) (lf 4094124083) (lf 16711884953) (lf 3522847)) (node (lf 103914654638235) (lf 12752224432) (lf 1062977070778040484) (lf 3359063))) (node (node (node (lf 40133852209157) (lf 10200834072) (lf 40133852209157) (lf 40133852209157)) (lf 128104447402149) (lf 745551) (lf 1007735)) (node (node (lf 29139004465171) (lf 13423149128) (lf 29139004465171) (lf 29139004465171)) (lf 3691405331) (lf 14430134419) (lf 139105000063164)) (node (node (lf 118208171532423) (lf 15772319828) (lf 118208171532423) (lf 118208171532423)) (lf 68723570860061) (lf 68725718556749) (lf 3440943)) (node (lf 122606218076311) (lf 55530505183301) (lf 9076843046387410583718) (lf 3514795)))) (node (node (node (node (lf 106662426886276) (lf 3457393) (lf 106662426886276) (lf 106662426886276)) (lf 10805813393) (lf 8412634141899923931268) (lf 136904835899593)) (node (node (lf 24740957888517) (lf 100066027552796) (lf 24740957888517) (lf 24740957888517)) (lf 3020201997) (lf 15906480325) (lf 1126035161941164210)) (node (node (lf 86321931657349) (lf 136351522422836) (lf 86321931657349) (lf 86321931657349)) (lf 103366241173652) (lf 12617996332616565440534) (lf 3293443)) (node (node (lf 10330428900450345582600) (lf 136354877866086) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 139100905971885) (lf 14967038159) (lf 3195205))) (node (node (node (lf 13221601413) (lf 3342715) (lf 13221601413) (lf 13221601413)) (lf 99517413531813) (lf 127007083520135) (lf 1941613)) (node (node (lf 113811198828687) (lf 10603749406) (lf 113811198828687) (lf 113811198828687)) (lf 7449468967) (lf 14966972615) (lf 16577781943)) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 14564384969) (lf 3178773)) (node (lf 837756402579759250) (lf 1564831) (lf 15504023779) (lf 3260747))) (node (node (node (lf 10134610055) (lf 13087408144) (lf 10134610055) (lf 10134610055)) (lf 100617059377319) (lf 12101532530700077023240) (lf 62129856897071)) (node (node (lf 12013707411) (lf 14227767331) (lf 12013707411) (lf 12013707411)) (lf 97318524493969) (lf 14027399313) (lf 2056411)) (node (node (lf 100615582834835) (lf 117661166649416) (lf 100615582834835) (lf 100615582834835)) (lf 94905178124558541550665754) (lf 6376104027) (lf 3227941)) (node (lf 6936696433977169445004) (lf 12617908384) (lf 1892455) (lf 3539287))) (node (node (node (lf 92918464454791) (lf 10201096216) (lf 92918464454791) (lf 92918464454791)) (lf 792726454291169416) (lf 1679555) (lf 1007699)) (node (node (lf 29139004497941) (lf 15436415078) (lf 29139004497941) (lf 29139004497941)) (lf 12148170899) (lf 51132995510293) (lf 16846282943)) (node (node (lf 7895918115861830975622) (lf 125358687682646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570745373) (lf 12839492372788972978204) (lf 3424565)) (node (lf 8191210140627843104910) (lf 55531042086981) (lf 62129454243941) (lf 3375461)))) (node (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (lf 1319065) (lf 47834058006599) (lf 1117020816129425608)) (node (node (lf 112711552868493) (lf 116558702215196) (lf 112711552868493) (lf 112711552868493)) (lf 12685025453) (lf 1695823) (lf 8121147447)) (node (node (lf 117108257235077) (lf 109963377180726) (lf 117108257235077) (lf 117108257235077)) (lf 1499191) (lf 103367511432038389123694614) (lf 3416479)) (node (node (lf 972861642219094152) (lf 16643981419) (lf 972861642219094152) (lf 972861642219094152)) (lf 1564735) (lf 14967054497) (lf 3211591))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229469349) (lf 7896134315035445444742) (lf 68726792429645)) (node (node (lf 1187857) (lf 117658348077086) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 14966972559) (lf 1693419988264484920)) (node (node (lf 17044108140551) (lf 15302418532) (lf 17044108140551) (lf 17044108140551)) (lf 1107989974220062870) (lf 136903762043033) (lf 3473689)) (node (lf 981886983952621714) (lf 12819292335) (lf 57731139018789) (lf 3440973))) (node (node (node (lf 13355901063) (lf 125353990062096) (lf 13355901063) (lf 13355901063)) (lf 127005875314855) (lf 128106595147913) (lf 16040714415)) (node (node (lf 14161207443) (lf 1925155) (lf 14161207443) (lf 14161207443)) (lf 11879686289) (lf 6107603027) (lf 8389615709)) (node (node (lf 118208171548823) (lf 15772221512) (lf 118208171548823) (lf 118208171548823)) (lf 12819325083) (lf 104576584825608357357961242) (lf 3260711)) (node (lf 846764701413179532) (lf 680003) (lf 108203214782563847118798886) (lf 3244381))) (node (node (node (lf 92918464454789) (lf 117657945423896) (lf 92918464454789) (lf 92918464454789)) (lf 1044931881915957384) (lf 1794243) (lf 679987)) (node (node (lf 46732801155093) (lf 16644374648) (lf 46732801155093) (lf 46732801155093)) (lf 837769598330101906) (lf 12544200348022960848916) (lf 137454927200446)) (node (node (lf 7896026205551422750854) (lf 14362214486) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685107357) (lf 1576312102422429726) (lf 3359031)) (node (lf 18144022470673) (lf 97926681079912863791333380) (lf 62129454243913) (lf 3506533))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10805829789) (lf 125908377215173) (lf 66528037642313)) (node (node (lf 110512261177481) (lf 10201464856) (lf 110512261177481) (lf 110512261177481)) (lf 1433773) (lf 6241755205) (lf 2023603)) (node (node (lf 83417800140907063963435012) (lf 109963242962996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661720085) (lf 118761551708308) (lf 25770819696)) (node (node (lf 18143619751945) (lf 15772450916) (lf 18143619751945) (lf 18143619751945)) (lf 12685058221) (lf 1827031) (lf 3178813))) (node (node (node (lf 78582687194285503361908741) (lf 3449251) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 811043) (lf 56630687948871) (lf 909419)) (node (node (lf 25840603766799) (lf 10469900316) (lf 25840603766799) (lf 25840603766799)) (lf 15906218149) (lf 7449862223) (lf 16712130791)) (node (node (lf 117110136283269) (lf 12214689846) (lf 117110136283269) (lf 117110136283269)) (lf 93696104730989123407855638) (lf 9076770979996205891734) (lf 3227913)) (node (node (lf 32437673631771) (lf 16912449648) (lf 32437673631771) (lf 32437673631771)) (lf 12819325087) (lf 14899937440) (lf 3408201))) (node (node (node (lf 2617434119) (lf 3309953) (lf 2617434119) (lf 2617434119)) (lf 1026915284316102788) (lf 57729259987013) (lf 139104127393965)) (node (node (lf 7674638256168252850312) (lf 136350046027806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226767) (lf 44535388905489) (lf 2056315)) (node (node (lf 47832447000599) (lf 917571) (lf 47832447000599) (lf 47832447000599)) (lf 66524279119897) (lf 136903762026649) (lf 3440925)) (node (lf 85837127663781805736280084) (lf 12819243169) (lf 130307766132933) (lf 3473749))) (node (node (node (lf 40133852209159) (lf 138548129792016) (lf 40133852209159) (lf 40133852209159)) (lf 819750800968704134) (lf 8560262142083443769480) (lf 7584194665)) (node (node (lf 15944596496403) (lf 12215189558) (lf 15944596496403) (lf 15944596496403)) (lf 3959857203) (lf 14698586323) (lf 8389369917)) (node (node (lf 118208171532435) (lf 125358553464916) (lf 118208171532435) (lf 118208171532435)) (lf 1548349) (lf 68725718605909) (lf 3260715)) (node (lf 86441664369572614550798358) (lf 1859779) (lf 9076870068535266394310) (lf 3293535)))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (lf 1319071) (lf 125907840311429) (lf 136904835915977)) (node (node (lf 15944059559941) (lf 10469269532) (lf 15944059559941) (lf 15944059559941)) (lf 1417261) (lf 14027432133) (lf 1859795)) (node (node (lf 99516339626131) (lf 126455917625396) (lf 99516339626131) (lf 99516339626131)) (lf 11363464594523139899412) (lf 1761367) (lf 3227907)) (node (node (lf 10330428900450345598996) (lf 15435915366) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16980091053) (lf 1826975) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 55528894275589) (lf 127007486189767) (lf 1958123)) (node (node (lf 113809185431687) (lf 11275583518) (lf 113809185431687) (lf 113809185431687)) (lf 8707709976289488437388) (lf 14966989007) (lf 2023639)) (node (node (lf 7822230218758660702340) (lf 13422362691) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 105015642841239) (lf 119311441764553) (lf 3358995)) (node (lf 120407194837147) (lf 1564855) (lf 1859683) (lf 3162443))) (node (node (node (lf 10134560903) (lf 11275468816) (lf 10134560903) (lf 10134560903)) (lf 56628540137479) (lf 12101532530700077023300) (lf 1135037413930401964)) (node (node (lf 82814444134824463330082835) (lf 12214255651) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 14027448465) (lf 2072827)) (node (node (lf 47832447049751) (lf 16912449603) (lf 47832447049751) (lf 47832447049751)) (lf 8254890043) (lf 136903761928345) (lf 3211553)) (node (lf 103914386186389) (lf 12752224416) (lf 1044961022799544484) (lf 3408215))) (node (node (node (lf 40133852274697) (lf 11275534360) (lf 40133852274697) (lf 40133852274697)) (lf 128104984289447) (lf 745539) (lf 974931)) (node (node (lf 46731190509587) (lf 14228455508) (lf 46731190509587) (lf 46731190509587)) (lf 92484965266054652776169490) (lf 14698569875) (lf 16980590780)) (node (node (lf 118209782210711) (lf 14227996756) (lf 118209782210711) (lf 118209782210711)) (lf 33538661785629) (lf 51132995575837) (lf 3277107)) (node (lf 105014031999119) (lf 55531042054213) (lf 9076870068535266164902) (lf 3162467)))) (node (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (lf 10805813393) (lf 8412670170696942895236) (lf 136904835899561)) (node (node (lf 86321394720901) (lf 10469531676) (lf 86321394720901) (lf 86321394720901)) (lf 7315234853) (lf 13758931085) (lf 2023543)) (node (node (lf 99516339658901) (lf 138550545711156) (lf 99516339658901) (lf 99516339658901)) (lf 99517749035156) (lf 12618104422856248672278) (lf 3326211)) (node (node (lf 720660063086346376) (lf 138553901154406) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100905971869) (lf 14967038111) (lf 3227973))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (lf 95119098552453) (lf 127008023109831) (lf 68727060930661)) (node (node (lf 927837190414786694) (lf 13087522846) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449600047) (lf 16040714439) (lf 16577650871)) (node (node (lf 17044108140563) (lf 14362001475) (lf 17044108140563) (lf 17044108140563)) (lf 1107989974220161190) (lf 16711885015) (lf 3277079)) (node (lf 981871590655615122) (lf 12819325111) (lf 1053968771944571074) (lf 3293515))) (node (node (node (lf 11208351879) (lf 109960827043856) (lf 11208351879) (lf 11208351879)) (lf 96218610196615) (lf 12101532530700077006856) (lf 13503521126143666798638)) (node (node (lf 14161191059) (lf 14362001443) (lf 14161191059) (lf 14161191059)) (lf 11879702673) (lf 941365585509941392) (lf 2056379)) (node (node (lf 118207768879251) (lf 125357748158536) (lf 118207768879251) (lf 118207768879251)) (lf 12819341499) (lf 8255152219) (lf 3260709)) (node (lf 720662262378037388) (lf 1597507) (lf 57731273252903) (lf 3359067))) (node (node (node (lf 92919001325703) (lf 13087473688) (lf 92919001325703) (lf 92919001325703)) (lf 1044931881915957412) (lf 1794253) (lf 1007667)) (node (node (lf 46731190542357) (lf 1376363) (lf 46731190542357) (lf 46731190542357)) (lf 12550856883) (lf 1531274456545771588) (lf 137455464202462)) (node (node (lf 7896026205551489900690) (lf 126458199326806) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 11658617006051033448476) (lf 1826911) (lf 3473717)) (node (lf 8191210140627843072142) (lf 46734412128261) (lf 66527500755045) (lf 3391845)))) (node (node (node (node (lf 4630618117) (lf 3391859) (lf 4630618117) (lf 4630618117)) (lf 1319057) (lf 56630151028807) (lf 1049465172316979368)) (node (node (lf 112711552966797) (lf 117658213859356) (lf 112711552966797) (lf 112711552966797)) (lf 11879686285) (lf 5436465223) (lf 7986798679)) (node (node (lf 117110136316053) (lf 116560447045686) (lf 117110136316053) (lf 117110136316053)) (lf 34638307680295) (lf 122609976533143) (lf 3522821)) (node (node (lf 972865490711134344) (lf 16644923512) (lf 972865490711134344) (lf 972865490711134344)) (lf 34638576148511) (lf 14966988961) (lf 3227975))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (lf 125905424130181) (lf 8486430125394151096454) (lf 68726792429613)) (node (node (lf 82209907429028706310520840) (lf 125354929586206) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 16040468655) (lf 16040714383) (lf 136905708339416)) (node (node (lf 30238650343447) (lf 15435874371) (lf 30238650343447) (lf 30238650343447)) (lf 9076653868811560468630) (lf 14564368585) (lf 3490073)) (node (lf 1286173) (lf 12819292319) (lf 13134568226422340206660) (lf 3440975))) (node (node (node (lf 13356032135) (lf 126453501706256) (lf 13356032135) (lf 13356032135)) (lf 127004935774343) (lf 128107668971721) (lf 1076488969238724782)) (node (node (lf 12013756563) (lf 917539) (lf 12013756563) (lf 12013756563)) (lf 11879653521) (lf 5704933395) (lf 8389615677)) (node (node (lf 100615582834823) (lf 13422690376) (lf 100615582834823) (lf 100615582834823)) (lf 16845889723) (lf 14967070875) (lf 3309863)) (node (lf 1302559) (lf 811075) (lf 108203214755541699262988326) (lf 3277149))) (node (node (node (lf 92919001325701) (lf 125354526933016) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915941000) (lf 1053962173398220994) (lf 13651140118577370775602)) (node (node (lf 29139004465157) (lf 16912810108) (lf 29139004465157) (lf 29139004465157)) (lf 1482805) (lf 1531274456545656852) (lf 135255903944894)) (node (node (lf 1253401) (lf 136353804124246) (lf 1253401) (lf 1253401)) (lf 16980091067) (lf 14967070935) (lf 3408183)) (node (lf 18144022437905) (lf 97926681115943859833552900) (lf 66527500755017) (lf 3539301))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24a2366c62b0d99 0xcf24d5c9250bf6 0xce219ac3350d0e 0x8ec18d433d85e2) (w 0x136c28b49ad8242 0xea41d9828c935f 0x26ce41c87f69363 0x145628d866f0a29)) (q (w 0x64c39c87230f9a 0xb9407e830a8a37 0x1abc2ca8520936b 0x26e642187cc936f) (w 0x210c3be49bb8f4a 0x63c1938739137b 0x270607e89bf85ca 0x8ca41bc839106d))) (q (q (w 0x1c384870b0ea6 0x2de16580b69387 0x271634386910bd1 0x1bda4e3c147031d) (w 0x6d24e4c6850d16 0x6f20e5c1cb01a6 0x272e0eb81dd06b2 0x145c4e6c9b90e71)) (q (w 0x27460378193139f 0x274e338867d0a2d 0x2756375868b0a0d 0x53c4ebc2e5064d) (w 0x276e36786ea93b3 0x14924eec4db09f1 0x27860ae89df8d5e 0x1a8c4f1c14f0a31)))) (q (q (q (w 0x1a1429449e589b6 0x161421685238a46 0x49c20485088a53 0x27a607a830a93cf) (w 0x23223aec8110eb9 0xec414649eb841e 0x16c42ed43a7874e 0x15342a5896093db)) (q (w 0x22242a4887893df 0x20e43a249ef93de 0x27c636786ee8e8b 0x1f024f9c61b0d89) (w 0x231a4fac7cd1086 0x209c3a349f7841e 0xe2c4f849f98eea 0x27f64fa84fa93f7))) (q (q (w 0x19fa4ffc4db0a26 0x169a40ec723103a 0x280e1078a018b1e 0x281636783950ddd) (w 0x1dd2503c60f0d7d 0xed437d4775904e 0x201c40b87d09413 0x28364de87709417)) (q (w 0x170a507c3bf0669 0xefc19c4a118cf2 0x20e43e14a138d62 0x285e30c85ca942b) (w 0xc3a50cc3430619 0x17b24fcc1c913f2 0x1adc19c4a1b8862 0x287e2188526943b))))) (q (q (q (q (w 0x1d1c3e2c8270f89 0x14923a3c1c909fa 0x10042824a218b12 0x289636786ec9447) (w 0x27fa513c4330a45 0x161c51349ff8d36 0x28ae108888c9453 0x1432516c2d90519)) (q (w 0xb9450c4a2f8802 0x244c08f896e9433 0x1da43f487b69463 0x1b0a519c28508e2) (w 0x1aac3614a358d52 0x44c17a8314946f 0x28ee11a831a9473 0xf4a51ec38b0ddd))) (q (q (w 0x1bba51fc209076a 0x1c643b54a4186ce 0x20e4412476b850a 0x13942834a438ee6) (w 0x291e3588338948b 0x29261d6825b0669 0xf32525c3b503ed 0x29361c582351362)) (q (w 0x170a527c2f90671 0xe5c3774a518cf6 0x2956369828c94a7 0x119a4f0c59713c1) (w 0xa3252bc465091e 0x20e43b94a598536 0x25364a6801494b7 0x29763e487ed0ef1)))) (q (q (q (w 0x297e3fd88170f8d 0x21fa530c5c309f6 0x52531c8870c02 0x95419a4a6585f2) (w 0xede1db828c94cf 0x1b02534c7ed0f91 0x18d43794a6b8d4a 0x29be2bf8a2694db)) (q (w 0x1fd4400c8431001 0x29ce368856494e3 0xa1253ac67d09f5 0x1a9436147698ed2) (w 0x184c12f827c94ef 0x10d4532833a94f3 0x1592532c25d0d6a 0x292a277c4ef0362))) (q (q (w 0x52525c20f0b1e 0xe441ea48b7916e 0x1dd441d4a7b8422 0x29f6413883a8eeb) (w 0x173a53fc1150341 0x19f41854a81880e 0x2a1636786f69507 0x1d94543c8210e1d)) (q (w 0xa9c3274a89800e 0x9fa545c5cb0b9e 0x2a3632782a1054e 0xe0e1c183950519) (w 0x11c40038a870f65 0x2a1e1728308872b 0xc5a547c8210f65 0x1a9c3604a9185e2)))))) (q (q (q (q (q (w 0x1f0c41c87a69527 0x2a5e32085cc952b 0xbee17d86d30d29 0xa3254cc2e50649) (w 0x1c5a1c2c3850732 0xbd407147178e32 0x1c6633c85be81c7 0x1c743e187f709ee)) (q (w 0x1f0e3f687d28e3b 0xbdc14647d38f02 0x2a6e36886948fef 0x144a54ec3a5079d) (w 0x18dc4944a9f8d46 0x136c54f4aa19246 0x276635189d8953f 0x1b5c1464aa38682))) (q (q (w 0x2a9e3e98328954b 0x1d02554c7ed0f55 0xe341d347418e42 0x2aae10283d507a6) (w 0x224a556c3ef09ed 0x1f1441d4aaf81ee 0x1c4438780069077 0xb0415d83cc8e1f)) (q (w 0xb0415d83d08e23 0x255c31b895e9563 0x241c1f7890c9567 0x2ade09a818e956b) (w 0x2ae649183ef1239 0x2aee13187f70671 0xc4a20bc03b082d 0xd7c34a4abd85e2)))) (q (q (q (w 0x1e0e3908782957f 0x76a560c2590519 0xb941864ac3835a 0x1dea562c0fd0682) (w 0x2a2414247218e42 0x2a261208abc8ef7 0x6523b2c7650509 0x1ecc2384ac783f2)) (q (w 0x2b261bd828c8f67 0xe061c983810519 0x113a40ac8171029 0x1592565c3ef0c06) (w 0x164e36a8593035e 0xbea566c6450b99 0x20e439d42fb89da 0x26cc3d347738ee6))) (q (q (w 0x2b4607b889a959f 0xc52569c0370629 0x3f41864ad58546 0x1ea640b87a895af) (w 0x3f45574ad98e7a 0xbf606f82fc955f 0x213a56dca9509f5 0x190c2e64add80de)) (q (w 0x2b8650a873a95bf 0x1c263858709000d 0x1462385c9b90ee1 0x1a8c0a389c7139a) (w 0x2a9c28c4ae389b6 0x2a963198aa4954f 0x2b9627c8ae1031d 0x2b5a573cae109f1))))) (q (q (q (q (w 0xf2a574c221044a 0x1b3c37c4aeb841a 0xcac338832295db 0x22ca195c39d0647) (w 0x10442e74aef8282 0x2bce33e851895e3 0x1c8e391877d0651 0x64a3bec063018d)) (q (w 0x50445c4af595b2 0x2be6208850c95ef 0x2bee18580e50a15 0x2bf627482f90d29) (w 0x2bfe3f687fd0b89 0x13e2553c6a3154d 0x13942924b0181ca 0xd8c1b086949607))) (q (q (w 0x2c1e04481a0960b 0x1b12564c3871591 0x28341854b098a9a 0x2c362a486c49617) (w 0x1fd2587c4e50a11 0xb0c05d4b119086 0x146433c85da9627 0xf3c16b8ac8962b)) (q (w 0x3dc44a4b1787a6 0x2c6e2b889dc9633 0x1a142824b1d81ee 0x26c258fc5410d86) (w 0x2c861e783d505ba 0xc4a51ac5371469 0x1bb43468b238536 0x27340c64b258542)))) (q (q (q (w 0x2c9e2658454939b 0x28ca594c57109f1 0x632595c1a70352 0x15043614b2d95c2) (w 0x18242da85ec965f 0x240ba4b318d4e 0x196c1464b338016 0xf4c14e83ce966b)) (q (w 0xafc14e82e0966f 0x115a59cc3d3079e 0x2cee27d8a95952a 0x7ec07b8b2d09f5) (w 0x29f653e87f8967b 0xf3c14e837d0519 0x2af259fc21907a6 0x1482569c2f115a6))) (q (q (w 0x149a5a0c4eb0afe 0x2d0e35b816909da 0xc6a5a2c1691299 0x1bea14dc3d50536) (w 0x2d1e35b83af0b0e 0x2d264d789f509f1 0x2d2e1c589a31591 0x2d361be838d0519)) (q (w 0x6325a7c58f0df5 0x20c43ca4ae795ce 0x2d4650585188f2b 0xa2417982470625) (w 0x2d5610c83d496a7 0x2d5e22a8ad90319 0x2d6602e805f0675 0x2af406880371299))))))) (q (q (q (q (q (q (w 0x114a5adc2f1062a 0x19e42ef4b5d959e 0x2d864dd845296bf 0x281a5b1c5b50bd1) (w 0xb041344a078a92 0x2d9e028819e96cb 0xcec19c8b5916c9 0x14625b2c1630a4e)) (q (w 0x10844ee8b6993ea 0x17025b5c4db0d3e 0xeac5a64b6d94e2 0x16b25b7c3d307aa) (w 0x20ec3744b7189a2 0x1fe25b9c4fd1077 0x297c2df47f9904e 0x2dde31a86ec96eb))) (q (q (w 0x16aa403c817100d 0x29c5954b798b12 0x18dc57f87c896f7 0x1fee40b87fa8f93) (w 0x2bfe0cf802b0335 0x2df635386090d7d 0xe9c5bfc2bb07a5 0xe9a5c0c3871592)) (q (w 0x2e0e1e783d505ba 0xe9c16b80b10599 0x2e0c1c38ac91702 0x2b2416e83d48163) (w 0x87c58b83b31362 0x1bbc34683149703 0x2e1e27d80e5170b 0x8a43468b770b89)))) (q (q (q (w 0xf525bbc31b062a 0x106c2f64b898542 0x16741e94b8b8496 0xb1415d86ff171b) (w 0x2e3e1d586b1066e 0x208a5afcb5f0a31 0x2e4e28a8b919372 0x2e5635883af066d)) (q (w 0x25da581c52d1605 0x257a5cbc96909b6 0x1f325ccc97d0842 0x14642e187cd9622) (w 0x2c462d8842107de 0x17b252cc2bd14b1 0xe1c14d4b9b80a6 0x2e761798a588537))) (q (q (w 0x2e7e1ea83150636 0x11525d0c0b303ed 0x22a23d5c7ed0f56 0x1a2437c4ba38ae2) (w 0xc4a5d2c6ad0be2 0x1ab42f64ba78d22 0x2eae26584569753 0x1be25d6c691062d)) (q (w 0x2ebe4d883d3057e 0x1a5d8c4910b59 0x24459547178e2e 0x2ece0fe81c70392) (w 0x148a5dac57f0a45 0xe741e74bb78b0e 0xeac5bf83369773 0x24a40a788c496ff))))) (q (q (q (q (w 0x2ef61de83b69777 0xcda5dfc243062d 0xef437c8bc1858a 0xcea5e1c6b10d9e) (w 0x2f16178833d0582 0xcf25e3c5b10bb9 0x2b5418b4bc98d6a 0x2f2e2c389de95ab)) (q (w 0x2f36005800902f9 0x7da56dcadb08a5 0xb0e1dd83350586 0x177a1ddc2bb0669) (w 0x2f3e34f84210b62 0x2f461d786b10679 0xe0e1788bc30705 0xc5c2848407048d))) (q (q (w 0x2f5606b869497a7 0x5da596cb2d1639 0xf4a0bbc17b001e 0x4aa0bdc20f074e) (w 0xcda5ebc00f0012 0x3440ba8bd980b6 0x1f263e484fa97b7 0x2a92402c8271009)) (q (w 0x15dc2d34827857e 0xe3c1bf828c97bb 0x2f860818b2897bf 0x2f8e143828b0735) (w 0x2f965ef82bf15d9 0xf4a5f3c68d0df1 0x2d221ddc3ab0776 0x10842894b4989b6)))) (q (q (q (w 0x1d363c8874c97d3 0x11fa5f5c41b08c5 0x1a2436a85f11282 0x1bea319c6f70c66) (w 0x19dc3638327073a 0x11c4547879697db 0x53c496479787fa 0x1a242e84a8f9192)) (q (w 0xa341dc86fa97df 0x18b43764bf1954a 0xf3c18a8b9f0d1a 0x1a0437f4b9f8716) (w 0x295437746fd8dfa 0x2ca44d346ff964a 0xfbc4c64b25914e 0xa941234bf392c6))) (q (q (w 0x12fc05b4bf58066 0x2c4e02b8b12816f 0x197a221c3e30885 0xf8c21f465f8c5e) (w 0x16de1f385b6887f 0x13c221ec3e30879 0xf8420c44f187ca 0x104e1f084128833)) (q (w 0x14a220ac3e10829 0xf8c22045298a6a 0x192631686488883 0x193a326c62d0c99) (w 0x18b4325464f8c5a 0x2fde355833c8c97 0xbf220bc3e1082d 0x1aac36042fd86c2)))))) (q (q (q (q (q (w 0x946111825097f3 0xbba129c22304a5 0xf641ff42ef844a 0xff61ec83fc87ff) (w 0x8c2215c3db0855 0x189c32b42318442 0xfee1ec83fa8caf 0x8ca2d9c6290b65)) (q (w 0xd044da42338442 0x28a629a8a28936b 0x29e2524c16b1491 0x1a9c5034a7980f6) (w 0x2f3e2fc8bce940f 0x2a3255dc6b51575 0x8345c14a8d8c5a 0x27061a089c09707))) (q (q (w 0x2c2532c3e314c9 0x19b45f640b1841a 0x2c4634f8b108cdb 0x1a4e1c2211385) (w 0x1c3400347158e2a 0x1e38980068e1b 0x9a389c71b004d 0x1cbc06740278e3e)) (q (w 0x1c7e39880ce8e37 0xa12067c733019d 0x1d8c142472f8ec2 0xa163b382848e63) (w 0xbba15cc76d0571 0x1e141aa42ef8ede 0x1cce3d7847086ab 0x11c23b0c7b108e1)))) (q (q (q (w 0x1edc23847638f6a 0x11c63dc84708ecf 0x12323b6c7bb0919 0x1efc255448d8f7a) (w 0x1dbe3eb855c8957 0x16ca2aec7d90ab9 0x1fc42d947858fe6 0x16ce3f785b28f5f)) (q (w 0x1b3233fc81f0cfd 0x20d436647b19066 0x1c6e421871a8d9b 0x1dba1aac84306a9) (w 0x20e4389476f9086 0x1db641c876c8e27 0x19fa2aec8390ab9 0x205c395467f9072))) (q (q (w 0x1cfe3f6873e8e57 0x1c7a3a5c7ed0e95 0x1e443a4471f8fda 0x1cb63c8872c8e93) (w 0x33a013c791004d 0x20bc39740cf8f22 0x1cce41787328e5f 0x1c322d9c82f0b65)) (q (w 0x20c4398470d9062 0x1d8641887608e63 0x1d52393c8210e4d 0x20843cf47559042) (w 0x1d5e40887568f23 0x1a3ccc8110f31 0x204414240079022 0x1d8e4088762850b))))) (q (q (q (q (w 0x1f9a3cfc7e90f41 0x1fa438a47a18fd2 0x1d9e3f487668e2b 0x1ca23a1c78f0e85) (w 0x1e3c3c547298f1e 0x1d463c787508f17 0x5223cc4790029 0xf8400a43e587ca)) (q (w 0x1e3e468801487c3 0x523dac9450029 0xf8c00a43d787ae 0xf9e1f3801487c7) (w 0x5223ac4750029 0x23ac00a447d88fa 0x1ee649e80148f6f 0x523ddc9310029))) (q (q (w 0x254400a47bd926a 0x1f5e4a480148f7f 0x523ecc9390029 0x250400a47e79236) (w 0x1fb643b80148fd3 0x523f7c9050029 0x226400a47f190aa 0x4e009847e802b)) (q (w 0x11fa006c00d08fd 0x89c3c240118022 0x1e1611387ae88ff 0xcd22d9c2270b65) (w 0xf0c5f247af9576 0x204635b8b648fe7 0x1dea40bc5f91621 0x253240fc2e905ce)))) (q (q (q (w 0x267c00680110026 0x20be35a85ec9043 0x1e0c193483184ba 0x16042c580109067) (w 0x193415586ee906b 0x143424a868b1073 0xc2a421c9d50a0e 0xbd418b48559486)) (q (w 0x2ef45234877847a 0x241c210890e9133 0x138c211870e91a3 0x1db2475c5170a2a) (w 0x15cc1f68093098e 0x15e43b344c78c7a 0x8ec18b476d8af6 0x244c300890c920b))) (q (q (w 0x248c30089289237 0x22fc30288b89263 0x18043038956926b 0x263430089a69273) (w 0x250634d89ae927b 0x25164b3860112dd 0x25262fb86011325 0x125441cc8390dd5)) (q (w 0x25464ed86cf0a0a 0xba438dc1a50e35 0x79c5bd81e893ab 0x209a0f4c1e90152) (w 0x2aee37e8827853a 0xed41e983cf0df6 0x2d9635785971623 0x2f7c3f983b307a5)))))))) (q (q (q (q (q (q (q (w 0xb5c16e83b68fe7 0xf4a1dbc3d5079e 0x2f7c16b8b7b8756 0x1fcc1e74be5876e) (w 0x2fb601b83128fe7 0xfea5a9cb5305e6 0x2fd40ee4bfb8f26 0x13741ca4bfd8636)) (q (w 0x3dc27f4bff89be 0xc6c11485c29803 0x13fc27b80e50cf2 0x1bba601ca151366) (w 0x29d41854c058d02 0x2952603ca5b142a 0x295637986ef0542 0x302635485310d85))) (q (q (w 0x91a605c6cf0df5 0xc4c18a8037054e 0x91e37986ef0d1a 0x2d4e1798b530629) (w 0xb7616e82d70519 0x1bda606c1390e1d 0x1dea607c6510aee 0xb74432477b85d6)) (q (w 0xbb41934c11933e 0x2ada60ac1391827 0x165c6054ab783f2 0x1abc6054c178d5e) (w 0x29b653685be9833 0x306e1ec83df1276 0x30761d783b51165 0x4de0758137031d)))) (q (q (q (w 0xc9a60fc3b5118d 0x26f427c867d0cde 0x63c39d8739142a 0x19f41934c21827e) (w 0x165c1da8c189847 0x44c09383d6984b 0x30a621689b6984f 0x115a615c0e70e29)) (q (w 0x2640614c2d87de 0x30c61d683ca985f 0x88411385c111b1 0x30360a18c0c9867) (w 0x30d610a82051095 0x289a61bc13f064d 0x18dc2df4a2782da 0xf7c49d894f1873))) (q (q (w 0xa143c64c3b87b2 0x141a1d1c34b0746 0x14bc283478d81ca 0x30fe3578700987b) (w 0x31060b3816d1299 0x13da5a2c1711689 0x42621c3dd07b2 0x10c429044398872)) (q (w 0x1c5c3cd4c458d66 0x8e1ec802307f6 0x302a623c2f10629 0xfd438e4c49877e) (w 0x1242ef471d8c7a 0x17043fd88289897 0x20a634c85b10d7a 0x13e427f83f517fd))))) (q (q (q (q (w 0x129c2ed4c4d9886 0xe2c1c488aa989f 0x314e1c58c4698a3 0x20b2625c0471895) (w 0x1af40c98c558e82 0x31662cb88c898af 0x2af262dc5b10b7d 0x139461e4c5d8716)) (q (w 0x317e4fd89a0987b 0x253a630c48b0b7d 0x16c46254c6393f6 0x13942854c658d32) (w 0x31a631a86ea98cf 0x287a01dc03b07c1 0x2f1a635c4e50a5e 0x49c3df4c6d8d32))) (q (q (w 0x31c6349852498df 0x28264648c591411 0x316631286290b7d 0xf8a639c13f0651) (w 0x443ec4c758026 0x1f664bd8013001a 0x149263bc3ab0799 0x2f4a5a2c6b7168a)) (q (w 0x279c17a811315aa 0x10cc0b8852697a7 0x137427b4c798d6e 0x1cf43d4845698f7) (w 0x170433986e898fb 0x32061f9845298ff 0x311629784e51889 0x2af2641c1130a0d)))) (q (q (q (w 0x5ca642c22906ce 0x321e292852100ba 0x322637b86890bcd 0x62a645c7831015) (w 0xb24564418b8e7e 0x8345c180b1162e 0x323634683168163 0x2b244d8865b0df9)) (q (w 0x26cc2df4c8f870e 0x10b42198c749923 0x4c00887d698eb 0x44c1f14c939336) (w 0x295c20c8464992b 0x179c16282668833 0x18c42db4a578bda 0x119c01784608c63))) (q (q (w 0x325e0898508805f 0x197a5f6cbed0629 0x30645428c998592 0x327627683e49937) (w 0x30a64fc09b03b9 0x4fc45e4ca18156 0x329607b8b289947 0x1052653c41f189d)) (q (w 0x18c13c4ca9892a 0x32ae127832884f3 0x1da43b28715181a 0x128c24f85da995b) (w 0x31c01480c4893f 0x128e12a83368053 0x13fa657c2970461 0x32b2658c3f901f6)))))) (q (q (q (q (q (w 0x147c21e4cad8d42 0x6f228fc05d096a 0x14f43614cb381b2 0x1cdc0a94cb58d52) (w 0x13342d54153800e 0x32de51b88e68e6f 0x239a65cc4b50885 0x46c0d04cbb875e)) (q (w 0x1c0c47d4cbd8102 0x330614d89b0997f 0x2bb265fccbf11fd 0x153451b4cc38d62) (w 0xebc35887f2998b 0x331e10e88f90fe7 0x1bfa664c54d14ed 0xe2c1e783d5057a))) (q (q (w 0x332447e834311ca 0x331e66388e711f2 0x331a665c5c71071 0x15343614cc7843a) (w 0x19cc33c8b72999b 0x333e33a86e896e7 0x1fec534883d09fa 0x1b0a27ec5bf0ffa)) (q (w 0x1c0c47e483d8d4e 0x23ec66388ff1992 0x33461c48890998f 0x2e6a669c3ef08a5) (w 0x181c47d4b9b80a2 0x4c00687b699ab 0x336624784d699af 0x336e479860111f5)))) (q (q (q (w 0x2d32244c4890391 0x176a5d7c38d175e 0x13e266ec653083e 0x53c4a04cdf8cde) (w 0x66c02781a099c3 0x33965d685ce99c7 0x339e384879307f9 0x23d4674c5fb11f5)) (q (w 0x33b6273850a99d7 0xf3a677c3af079d 0x15dc37d4cf18422 0x33d64dc89ae99e7) (w 0xc541e78b9d07a9 0xc142e14b9d8636 0xc1650a89b309f6 0x1eda5e0c2c91781))) (q (q (w 0x1eda67bc16502d6 0x1a7c4d74cf9821e 0x1aac5ec8bf699f7 0xe0c3774bd985e2) (w 0x12ec32f4cfd8d9e 0x30061f78c0099ff 0x2e52680c4210a29 0x98c32d8be797ce)) (q (w 0x341602d82689a07 0x1eda683c39113e1 0xce419b80d100b6 0x1a9c30486c09a13) (w 0x145450585da9a17 0x85416e83d49a1b 0x30e62d88c389a1f 0x1412688ca0b0bbd))))) (q (q (q (q (w 0xafc5a64d1389ca 0x8141da83cf0dfa 0x2f045524aab9556 0x34565de86fd0df6) (w 0x17e468bc3ef14c1 0x27ec47f4d198b62 0x2fb46848c469a37 0x1c0c47f4d0985e2)) (q (w 0x15c407b8b489a3b 0x1a2c068850711de 0x1be434c88f102ea 0x23d410785770b0e) (w 0x345409a8bc104c2 0x1ac45ca8d0316fe 0x22441c38b8f17a2 0xbc41c588ff0712))) (q (q (w 0x21bc1a288e70756 0x98647c8ac9198e 0x2e3e29f84070a09 0x2c5268fc06f1755) (w 0x29da58ac9b91002 0x98447e8d218a82 0x51c5e888e69a47 0x804037818d026a)) (q (w 0x2e042a4884f11da 0x13e43e5874114ee 0x23bc2b880f709b6 0x23f451a88f11a46) (w 0xe2c44888ff04c2 0x331c43788f90712 0x167415f86fc84c3 0x348e1d983cf079a)))) (q (q (q (w 0x2c8e3468b231549 0x20544ee86e50cd5 0x63439d873d142a 0x51c0ff80e50996) (w 0x239c457829b11f6 0xed44d883c70ca2 0x1bc37d86f7075e 0x2e044278cc710de)) (q (w 0x1a9436085f311f2 0x29dc6918b23059e 0x33d439c429b84c2 0x239c0c686a3078f) (w 0xebc072814103fe 0x163c1e78cc1115e 0x1bc13085770b3a 0x2e044278cc710de))) (q (q (w 0x3dc596481591f2 0x8644738891028e 0xf341ea83af03f2 0x34224eeccc710de) (w 0xa6a591c3af0d62 0x213c03789dd102a 0x23f453b88f91702 0x98459188e7068a)) (q (w 0x23fa14dccc710de 0x1524476829b13e2 0x23f451a88f114ee 0x98459188e7068a) (w 0x23ba14dccc710de 0x29dc14d88158a82 0x2c8c473834511fa 0x9861308cc710de))))))) (q (q (q (q (q (q (w 0x182447983ef1675 0x1e9422a429b91ea 0x2c8e2a08a3693bb 0x2cb619a805703ed) (w 0x98447283411975 0x13ea59dccc710de 0x2cfc4484cbb96ea 0xd0465b4b3f8ae2)) (q (w 0x984472834711fa 0x146265bccc710de 0x1ba20c2c453030a 0x340c3398303167e) (w 0x1fec41f85bf0b8a 0x187c27d87c714d2 0x23e42dc83ef0c6e 0x15244768b3b01fa))) (q (q (w 0x23bc29b88f109b6 0x17cc65b88fb165e 0xd0447386ab0d82 0x984472834711fa) (w 0x612181ccc710de 0x1f043e389b90f52 0x1bea0c2c4db09f6 0x15dc59fc3390d1a)) (q (w 0x26e428c8513026a 0x1bc5934cf58d3e 0xdf416e884f1a13 0x224410c83cf07a6) (w 0x33d43d287c117c2 0x23cc30488f50842 0x23ec36085f30606 0x14dc47688f109b6)))) (q (q (q (w 0x23bc47c8cb70a92 0xd0447386ab165e 0x984472834711fa 0xc0e59d8cc710de) (w 0x27725f2c21f17c9 0x132c14d842119ea 0x136c5f2884f00de 0x23b447888fb0be6)) (q (w 0x1b0c2a485370d82 0x3f459d830311fe 0x239c3558b2f11de 0x23941a3834111fa) (w 0x331c43788f904c2 0xa6e1c98a8884c3 0xc0e2d885f50b81 0x1dea4eec12119f1))) (q (q (w 0xc8c1938c15049a 0x2cee26685a28ef7 0x156427c4cb78b0a 0x89419245598aaa) (w 0x51c28c43258446 0x64c0378852998f 0x2962429c1f9042e 0x33d61ea83cf06ba)) (q (w 0x1a5267cc9bd1045 0x1bbc4a74d238b6a 0x141401c85069a4b 0x34a610e85a69a4f) (w 0xea53fc07f14fd 0xee18d831505ea 0x141a695c0f5031d 0x16a2696c541184e))))) (q (q (q (q (w 0xf6c697c4510982 0x61c27d4d3187b2 0x28541ec81f91a62 0x331c3e887a90f9e) (w 0x34c635183db07ba 0x6c41eb83891359 0x26b60c780f7112e 0x23a44d6818909f5)) (q (w 0x34b449983d907ba 0x17cc36049ad8ac2 0xf641ed84531a67 0x34de51e894e9a6b) (w 0x34d269cc0e509f5 0x34b44998d31135a 0x1d040a3855f0ac2 0x1ea43e78a150faa))) (q (q (w 0xf6c1ee8cc70fa2 0x150428349ad8d46 0x39407e89331a5b 0x150427d89329a63) (w 0x34c40c781f90b4e 0x28544d689030682 0x331c3ea87cf0e82 0xf641ee83db125e)) (q (w 0x51c351855f0ac2 0x27cc47449ad926e 0x34c1eb4d318a92 0x26b669889ac9a6b) (w 0x28d44d6854d10e9 0x331a4d6c6c31232 0x34c635183dd07b6 0x26b269dc5711885)))) (q (q (q (w 0x297418549ad8d4a 0x1bf416581f694bb 0x34d608e8d349a7b 0x197a69fc11b07ad) (w 0x2d3c37e86ad0596 0x4d445a8a4b076a 0xf6c4dc851913ca 0x5f40cb4d4187ba)) (q (w 0x40c44b81af0362 0x114427d806301ca 0x13046a087a50f82 0x24dc499892f0b52) (w 0x169c29c85430a96 0x11ec1ec83dd07b6 0x252c10e869d0ac6 0x6c648c855f135a))) (q (q (w 0x113c228c607128d 0x225a6a0c3d907b6 0x2e7c0d7894f1a76 0x13ec4f280e5116a) (w 0x1e9c3d28a151372 0x24dc499892f1a82 0x130429c85430a96 0xf741ed85a90b4e)) (q (w 0x240c10e855f07b2 0x24644d6894b0362 0x350638189468363 0x35165298d43929e) (w 0x1f0427d80f7112e 0x351e2b183d907ba 0x30826a2c5631a89 0xe741da88b503f6)))))) (q (q (q (q (q (w 0xd142b886af0df6 0x351444b8d3701ee 0x34c449b855f0ac6 0xc6a69bcd471372) (w 0x24ec49f823d191e 0x1af430285ff11d2 0x24dc66389b91046 0x141c29f852d125e)) (q (w 0xf6c69b8933184e 0x157c2b083dd1286 0x24ba613c3450d3a 0x24fc28385ff0a7e) (w 0x19b418586ad01ca 0x1e0c390867f0dbe 0x51c66387d50f9e 0x1a741ef83dd07b6))) (q (q (w 0x5ca336c2e5068a 0x169c5e5820f01b2 0x323e2af85610a5a 0x26e469bc8230d79) (w 0xf6c663866d1a8b 0x24dc1a2869d07ba 0x240c2af8561191e 0x24640d88875184e)) (q (w 0x26d2336c9ad1296 0x1f04390881d0dbe 0x24cc07e84fb0f96 0xf7c1ec83dd0cda) (w 0x309c48182e50d3a 0x252c48c81b110ea 0x18044a3466d935a 0x1c8452089b4991f)))) (q (q (q (w 0x3f427d87cb1a8f 0x4a26a4c3d907ba 0x141c28280d30072 0x331c49b45618ac2) (w 0x26e42b0852d1a97 0x225c07a830b0ee2 0x24cc37783670722 0xf6c336894f1a92)) (q (w 0xd1434e856307ba 0x21d4613890305ca 0x26b44a589190362 0x48c204850c8363) (w 0xf741ed89e28ac3 0x2d605a81f68cdb 0x6da4d6c23d0635 0x23a24f1c2130416))) (q (q (w 0x162c37e4c2780fe 0x19b44fa8c429a93 0x341eb4d4d8d3a 0x8ec4744d4f8026) (w 0x33d667a831a9aa3 0x66a6a9c5850e6d 0x11444974d55843a 0x40c1854d578a96)) (q (w 0xd641c481ba9ab3 0x35761c886f29ab7 0x15dc0cb80631a5d 0x1464289821d026a) (w 0xf641ee83db126e 0x20ac55488231372 0x3942a58539125e 0xf641ee893309f6))))) (q (q (q (q (w 0x150c4128a150d3a 0x4d4104819a9a5f 0xf6c3368519116a 0x208c4dc869d07ba) (w 0x291449b4d5f9a6a 0x357e6978d351abe 0x68406c8c2707ad 0x1acc50f4c278336)) (q (w 0x35861c886ee943f 0x246410e8d2f184d 0x28546af89331a72 0x24641ec83dd104a) (w 0x2bfc0ae81b69a73 0x309c06983d7022a 0x57610e81b10a72 0x143424784af1a9d))) (q (q (w 0x8742a185ad0b4e 0x309a69acd351286 0x3944ff4c27843a 0x355c2d38c270aee) (w 0x24cc1ec83db043a 0x57449b86bd1a6a 0x246434e81b11a72 0x27fe0698d3e82bb)) (q (w 0x27fc10e8b9f1a85 0x24640ae83431206 0x27fe6a28cc682bb 0xf5a613c38b0635) (w 0x37c18a4d359aa2 0x142206fc38b1a6a 0x163405a4509880e 0x350c06f8c26816b)))) (q (q (q (w 0x309e2c786fc81bf 0x4840dd836117d9 0x37c06983d71ab6 0x1b7c69240df8362) (w 0x1c8440e830b0d8e 0x24cc27d87cb0f82 0xf641ee81cf0246 0xf3a1b0c0e507be)) (q (w 0x6dc1ac835d041e 0xd1434e83610376 0x34c48182e510ea 0x6c406983d71232) (w 0x5ca1b0c0df02ba 0x311450f80d903da 0x17dc497893f0a5e 0x7b6272815d0c0a))) (q (q (w 0x24bc49b860513fd 0x253a1ebc53f0a5a 0xf5a4ffcd411a0e 0xd1434e83dd07b6) (w 0x352a1ebc93b1086 0x1fec36d85bf03da 0x1dc43bb89b9103a 0xf5c4a783730616)) (q (w 0xf6c4ff889701ea 0x1a741ef83d907ba 0xb940ae8875068a 0x24ec06f89031232) (w 0x323c35e41ed86c2 0x3f427d8a15104a 0xf7449d81ed1266 0x21d41a2869d07b2))))))))) (q (q (q (q (q (q (q (q (w 0x37c481891902ba 0x1b3c1c786ec83db 0x4fc1ce832686c3 0x1b6e321836087af) (w 0x1abc2c386fb1362 0x251c381894f0d9e 0x225a0f6c1ed1286 0xb9418580f51a0e)) (q (w 0x35044a78a4113ff 0x1f3c390867f0d8e 0x7b449b8cc70faa 0x1a741ef83dd07b6) (w 0xb940ae8875068a 0x37e06f89031232 0x1f520aec6cf14a5 0x1c8418541ed9066))) (q (q (w 0x31161ac86ee9067 0x2d3a647c6cf0376 0xd641c281bd0782 0x1a943678c8f0dde) (w 0x37c4a581b11286 0x34d639087fe9a4b 0x146269cc54d1aa9 0x34fe1ee83db0d46)) (q (w 0x28826a0c4b71509 0xd041934a218a6e 0x2326a2c2e5027e 0x65c2a782dd05a6) (w 0xe9c104819b07a6 0xe441c78bdf0372 0x1afa046c3591286 0x2c0464d518d4e)))) (q (q (q (w 0x2364f880d901a6 0x24cc6988c070f9d 0x3d41a083d91a5a 0x24dc3548a209a5b) (w 0x225c0dc89031a5a 0x23443a83910716 0x3644f8836706b2 0x246469280d301c2)) (q (w 0x23606f894b0362 0x3861b1835d0df5 0x252a0d8c61111d1 0x352a1b1c0df1992) (w 0x28861ee83db0a6e 0x27f2692c2190b51 0x24dc4998d3101fa 0xf641ee85370a82))) (q (q (w 0x352e30b88e89a5b 0x29dc61d87cd1441 0x28d449b86a3128e 0x1a9436085b90be6) (w 0x352e6a58a6a9443 0xd8c43a8a211276 0x246406f894b011a 0x148402e8524811b)) (q (w 0x157c2cb81bc81bf 0x139429880df160a 0x16aa1b1c6a9001e 0x62442985370b0e) (w 0x114c26088970302 0x24cc5658d3b09f6 0x1d045548a6906c6 0x251c61d87ff0ffa))))) (q (q (q (q (w 0x184449d892f0b6e 0xf6c47486170c36 0x2341ec83dd1286 0x67a0c4c94f0be6) (w 0x148c275805313c6 0x584354800f01be 0x62443a85870a7a 0x12543264189811a)) (q (w 0x225c1cb8b8686c7 0x200c4d98c1a8a63 0xa340dd85db0732 0x1bdc164847b0ca2) (w 0x1b3c60c80e11936 0x1aa41ef894307b6 0x23a430b8587127e 0x3c2f981890362))) (q (q (w 0x1aa436040e1811a 0xe663a587808313 0x622070c0e10311 0x384350893f0362) (w 0x3dc29840e19232 0xf74696890309f6 0x1f3c50a894f07b2 0x14c62a688751a62)) (q (w 0xf641ee80fd09f5 0x1a9c0d886c08a7b 0x17f46a58c3a8363 0x1f3c4d98549125e) (w 0x1b642a688751a62 0x15044998531128e 0x2802298c93f14ee 0x14c449b45b78416)))) (q (q (q (w 0x1bdc64c86fa8a63 0x169a429c6a50e97 0x6c4298493b8abe 0x288a070c91901c2) (w 0xa320d8c4e50a5e 0x14c64a183a71742 0x24fe36985630375 0x20ca4f1c68b0ddd)) (q (w 0x34fc43a87d501ea 0x83c0fb813502b2 0x6d41d880b30abe 0x2f7c17283430376) (w 0x1bbc481836706b2 0x252c48c8943147a 0x3c49f889701c2 0x27f469840b3811a))) (q (q (w 0x5661ec83dd01ee 0x10e2059cd070165 0x5b42d4852b0922 0x1b4c2b181bd0b12) (w 0x1bbc00786810d16 0x250c10c83910de6 0x157c2c481b68873 0x20ce1c786ee836f)) (q (w 0x5b410781b30a62 0x6cc62281b48367 0x3c0db893f191e 0x23405989370872) (w 0x1a0434580de811b 0x79c1cc83268167 0x6de5d886f28367 0x289a0f3c2e50cfd)))))) (q (q (q (q (q (w 0xb9418543998b12 0x252c0468d428873 0x100c231408d81c2 0xe240ec40e189a2) (w 0x39448185318432 0x225c50a84fb0a7a 0x24cc66381590f9e 0xf6c29a853f126e)) (q (w 0x1a7404683d907ba 0x163c2d441599232 0x240c2988896927f 0x13ec29e80e501ee) (w 0x280649983d907ba 0x2094228c4510d79 0x1142510c92f142a 0x24dc66389b91046))) (q (q (w 0xf6c5108a010a5a 0xd1434e808d07ba 0x5660ac892f1232 0x1af41a189fb1205) (w 0x24bc34e89470c0e 0x21d46a18d2f0a96 0x14320acc91902b2 0x29bc0084451880e)) (q (w 0x82c45a4a218a52 0xf6c663866d10ea 0x13a4283420b87ba 0x22d60088d4e8cdb) (w 0xb0613b82c107a5 0x288245ac9431169 0x1e40b0843301c2 0x2886156864e81c3)))) (q (q (q (w 0x289e4a3870318c5 0x2f2a537c5b50b9d 0x253a582c0d101ae 0x15fc5394ba18e06) (w 0x8cc3ab87b094e7 0x1623780050c02 0xd3c14986df128e 0x209450c830b0d7a)) (q (w 0x1f0450a8721103a 0xf7407284fb0f96 0xb9434e83df07b2 0x11be49989030686) (w 0xf641ee8a5d09f5 0x7641c88ba08dbf 0x2464513846f011a 0x1435e446f928e))) (q (q (w 0x1c8440e88251432 0x28541b9836906de 0x13ec36f87cb0f82 0xf7c1ec83dd0206) (w 0x161a182e50d3a 0x1444b821908dd 0x240c48c8933128e 0x1b542b24005944e)) (q (w 0x1c2c105446f8b02 0x161c43a893713fe 0xd9c2d685a3043a 0x12c437e420b93e2) (w 0x139c23746df895e 0x124436f88b50eaf 0x27c415589b10416 0x251c381894f13b6))))) (q (q (q (q (w 0x56434e808d1286 0x289c48189190686 0x37c1f14005800a 0x141434586ea82b3) (w 0x22d624784910417 0x27fe0028a771295 0x2802513c2ab0c9d 0x331c3e78a15011a)) (q (w 0x24dc35183db07ba 0x153443a89190a6e 0x144a589ff0a82 0x2362768a1e800b) (w 0x148248ccc910f9d 0x17dc2df4937887e 0x29124ffc3df07b2 0x344a500c11f0a66))) (q (q (w 0x13ac2924a1f880e 0x2e863678b46948b 0x1fca5d8c25d04f5 0x1c0c4a78c1b843a) (w 0x67a61dc0051286 0x318e0af8c4580f2 0x30ee4a38c3b1295 0xf6c35e8b910a31)) (q (w 0x16fa647c69b07ba 0xc0433f4c6998d2 0x153e2a789f29933 0x12689c3af0669) (w 0xcea61dcc3b198a 0x26e42894d2d84ba 0x34c6044819e9a5f 0x19445764d3b8a96)))) (q (q (q (w 0xa9615282449a7f 0x173a548c23d1521 0x1a7c4c14d438a06 0x3f44e34d4b92ea) (w 0x35564e983289a9f 0x4400680130f79 0x10ec64e4d5792da 0x356e35985230a4a)) (q (w 0x357e11e82f30625 0xcda516c2d31459 0x14c2214d638d6a 0x35962308469096e) (w 0x31aa6b3c6ad0bcd 0x150435f4c6b8d66 0x177c15a82509ad3 0x16d441842b58bb6))) (q (q (w 0x33762fe8cdc9ad7 0x1c5a5b2c20f16c9 0x1fb26b6c0f1020a 0x221400680110026) (w 0x13a408980e29adf 0x29ce2758a729ae3 0x35ce26684d10021 0x35d62ff86071325)) (q (w 0x1af2661cbbd1985 0x274c1934d77868e 0xaac1ab828c9af3 0x324a6bdc6ef0dd6) (w 0x34aa649c99b001a 0x207c1854d7d83f6 0x2242a281a0903f 0xba401281529aff))))))) (q (q (q (q (q (q (w 0x13d4185831105ca 0x35ae3068d6a82a7 0x360616584bf0cbd 0x2ebc6c1c68d16fd) (w 0x1ac41d783cf169a 0xca40258518975f 0x20b441187831372 0x185c4654d8582a2)) (q (w 0x362662a86bc9b0f 0x136c40b4d8b831e 0x2f3c5058514902f 0x186c4654d8d8842) (w 0x18c41af8bd49b1f 0x96c12e828d0f1e 0x1aac17888dd046a 0x364611e88ca97ab))) (q (q (w 0x2ef26c9c54914ed 0x2f6446e8d95846a 0x365e30888ca97b3 0x236a5a8cb510bbd) (w 0x2f643c74d999b2e 0x2b4c18a831301a2 0xeac2514bd985e2 0x232c5ec8ac91b37)) (q (w 0x2f6635582f111ba 0x2f645e288dd1591 0x8f45ea4d9d8d56 0x2b4c18a83131196) (w 0x2fdc5e2833b1b3a 0x2b4e35582f117b2 0x88c34f84210bbd 0x49c4824bd5844e)))) (q (q (q (w 0x8841f785c2920b 0x2b241e64bd9844e 0x2e54465825504de 0x2fde17888dd075e) (w 0x8f41468631157d 0xc4a55fc8dd046a 0x6526cec2f106ae 0x2b241894c5598aa)) (q (w 0x2f1446e80d7157e 0xbc419d825d067a 0xa3414e8bec957f 0x8ec015827f1b3a) (w 0xcf412d8abf0f1e 0xbc446e833b178a 0xac13d4abf97ee 0x365413d4d9d8476))) (q (q (w 0xccc6ce878f009e 0xcce0688bf711ba 0x238c5fbc70311bd 0x16c3c7823b18ba) (w 0x2afc0688333066e 0x1ac456988e105e2 0x2afe1d58a668667 0x2b4e12d80d902e9)) (q (w 0xbc446e8ac90629 0x9545ca43338666 0x2d8a199c2f10666 0xccc4654b6384c6) (w 0x4c006878e8667 0x161c6054d95906a 0x1a4c18b4d9d8d5e 0x1af467c83289b3f))))) (q (q (q (q (w 0x1bfa6d0c2250446 0xe2c10e83d505a6 0x237a37fc8dd1196 0x369646c8da38c02) (w 0x22b4192820f1771 0x3684416813f0f06 0x233c1a2869d0d7a 0xe2c37f886d0666)) (q (w 0x28b412c82769773 0x236c11e8d5f051a 0x190c46f85fb1196 0x36862f9838b11ba) (w 0x1bb43448d910b99 0x2ee42f9838b1b42 0x29aa376cbb91b4a 0x2ee637688e10be6))) (q (q (w 0x1bb46c8ca6b11c1 0x36960a383289b43 0x170c46a83e9163d 0x26cc3e18cc709b6) (w 0x2f3c21088031012 0x236446d88d70d42 0x185c3088a3511a6 0x2ee46d088cb0c36)) (q (w 0x1bfc43686ed11c2 0x233c11382210446 0x186c53543338666 0x1bfe10483ce8ddb) (w 0xc94456839d182d 0x2c7e112822318e6 0x9da5dcc6ad15d9 0xafc4e24c17846a)))) (q (q (q (w 0x19442bb86fc938b 0x369e24a84129b43 0x29aa6d4c8010bb9 0x1bc6164d879b0e) (w 0x235443688d30996 0x2cbc2a68549109a 0x2aa43528a771702 0x236431b85c10ffa)) (q (w 0x237453585f31b0e 0xccc47182270442 0x2e0610e83d2909b 0x234a426c84d11bd) (w 0x365c46d8bd51b26 0x18dc5b68bd4985b 0x184446f88d911b6 0x363c46988cb0c2e))) (q (q (w 0x2db611382210be6 0x2384199870311c5 0x35fa199c8df109a 0x2f4a426c21d023e) (w 0xdec6af4bd389d2 0x361e10081949aff 0x29da6d5c63711bd 0x2fdc4704dad8a8e)) (q (w 0x17a425b843c9b5f 0x23646d58c329b63 0x1b046d5c5f30c2e 0x101c2854db39196) (w 0x36c66d888309b6b 0x36de12f84350bd9 0x36ca6d5cdab1195 0x36ce6d789b30d4a)))))) (q (q (q (q (q (w 0x36626dcc4910b95 0x2fdc6c84d9997aa 0x363e6c788d29b23 0x36cc4018c2d1b21) (w 0x3692616cbf711c2 0x233411282230682 0x2fe44674d918666 0x23846d9877f1b22)) (q (w 0x369661685f317ee 0x369443685470d89 0x2fdc4708c2d0be6 0x29c45ec454791aa) (w 0x2f664d98daa94e3 0x17cc5ec88031b31 0x36bc5848d8f1612 0x30b61a186bc97b3))) (q (q (w 0x1b026c7c2f7066d 0x28346c84b6d96da 0xccc4668221158a 0x2f6443685471b33) (w 0x233c3558b6c9b4b 0x1b7427c4b6d9b4a 0x1dc43bc881d14d2 0x2db4470834715d2)) (q (w 0x136c5ec886d01fa 0x233411382250a8e 0x368c35e45478666 0xd1c5748a5b104a) (w 0x1ec25b6c333119a 0x237c30383fd0f32 0x2db4001c2810006 0x155c52d88250d7a)))) (q (q (q (w 0x13e427d8ae9090e 0x20742a380fd068e 0xccc4668227044a 0xe74192428189b6) (w 0xe7467847b1919e 0x2a7451648df86ce 0x2a7646e8a7b0422 0xc9646f8325119e)) (q (w 0xc341b38103111e 0x1af441687210612 0x151c4718221044a 0x1fca46fc333119a) (w 0x23341a188cf11ba 0xf3a5b6c21d0666 0x1ec61c88a9d0f62 0x121c2ab8da30005))) (q (q (w 0x223c08184f909f6 0xccc466821d0f62 0x2db446f88e316da 0x26f42a388e31196) (w 0x136c1138225103a 0x1932001c28110da 0x2c1a140c499055a 0x1e7421547b18a96)) (q (w 0xe00188e091bf 0x2a761a38b6d10d9 0x28b2583c333119a 0x232c53d83cf06ba) (w 0x39446e821103b2 0x21b40818367111e 0x2c1c574830d0612 0x88411280030ee2))))) (q (q (q (q (w 0xccc466854711c6 0xc94465400391c2 0x21b40818367111e 0x894574830d0612) (w 0x2a7419988cd0442 0x1e0c3908333119a 0x238c47080030f96 0x29c45ea40038a8e)) (q (w 0x186c46d88d911a6 0x1b042f986110c2e 0xc9646788cb0d56 0x36644368cc90005) (w 0x142a001c003064a 0x18d41f486f10d16 0x30cc2e180e506ce 0x1c844d9830d0612))) (q (q (w 0x236c5e7880b1006 0x185c30888d311b2 0x88411282230c36 0x235419988cd044e) (w 0x17cc2a388e30006 0x2c8c46a422794d6 0x36b443643258006 0x89c19988cd0682)) (q (w 0xc46a8325119e 0x150c2db42279196 0x53c456800311aa 0x88e11282230652) (w 0x21b20ccc0890331 0x278c28342238446 0x3941b383258a86 0x1dfc52d8a190612)))) (q (q (q (w 0x235411082250446 0x23842a388e30006 0x21b419988cd044e 0xd7625785ac8447) (w 0x44257c21d1a52 0x1b443c78505092a 0x1bbc08e810d0d16 0x23741b383250de6)) (q (w 0x23746ca43258a86 0x368c61945b78b02 0x12ec2db864111b2 0xaac5de8cc31816) (w 0x1ac44f889db0c6a 0x1ddc3fd85b791ba 0x88411283250612 0xc46a854711c6))) (q (q (w 0xccc466822711c2 0xe11188cf10da 0x233a111c6b516c5 0x26f43fd8d910b6e) (w 0xd9c18487710eee 0x238c110822513e2 0x233411388e10a8e 0x238454e80030666)) (q (w 0x23342a388e3044e 0x365c47040038666 0xc34f88db0d36 0x1a5c34d88e10d82) (w 0x28d446b40038006 0x161c2d342278006 0x2360ab808c864b 0xc46b85871a51)))))))) (q (q (q (q (q (q (q (w 0x151e00188d70a72 0x8841128a410611 0x233411388e1068e 0x2d1c46b42218666) (w 0x882112c6cf0006 0x1a743678b1f141a 0xc46b8225119e 0x23842a3886d068e)) (q (w 0xe19988cd044e 0x238a110c063158d 0x89c4708bf70006 0x89661d88748007) (w 0x11fa113c3df0f09 0xf7c2d9430987be 0xf7e24c8a208667 0x8921ccc5350731))) (q (q (w 0x14bc50f447f8a7a 0x23629d808c8a5f 0x319229ec5f718d9 0x1a6c35e45478bee) (w 0x16de35286fa8b67 0x20a2378c0ed13a9 0x1a8c66347858bee 0x38629d80e08f1f)) (q (w 0x353a414c535196d 0x1abc64d486d8682 0x223e34d8b4890eb 0x340a160c2d30581) (w 0x1a7c58a48ad8d6a 0x23361088bae9197 0x3452467c6a31b09 0x1a8c6aa48d38d62)))) (q (q (q (w 0x4b4005813291ab 0x17ac34185ee825b 0x17ae2748c828267 0x22b22f7c56d0e39) (w 0xe420c471d877a 0x21c432441988ca 0x1ec4a648ad91fa 0x8d462e48d791fa)) (q (w 0xc0798c2a91b3 0x237664c84fa91b7 0x1bcc140c28103b9 0xd1c603882491c3) (w 0xd1c42a48e39aee 0x33cc4d748559aee 0xcbe3468135065e 0x339a4eac22f0619))) (q (q (w 0x125437949e38006 0x26f44dc88d4941b 0x138c09d851891ab 0x170a50fc69f0842) (w 0x3122510c30d1a6a 0xf1c0c74a418d62 0x29c60a38b6a878f 0x29ee34d869f1329)) (q (w 0x16c42edc4210bb5 0xd140a38190953b 0x2ba60218250958f 0x4c2583c13b0a2d) (w 0xe5258ac00f0012 0x33ec289813b084e 0x1f8c2be43958006 0x108428c47e38ec2))))) (q (q (q (q (w 0x18e42df4b1f8d3e 0x2db633c83ed16c7 0x14aa5d7c1271929 0x41a5eac6af09d6) (w 0x41e00187090e6a 0x1cd60ab810b0335 0x25045c8cb910b65 0x2fde10e81a097b3)) (q (w 0xf7c01e4c2b8a86 0x2624302895e807b 0x196c09949399272 0x1a6c34e89209867) (w 0x24ac351897e9877 0x18bc59a4c3b9876 0x169a317c6ad0be2 0x161c295435d86ba))) (q (q (w 0x14b42824b358d5e 0x13342c585a89893 0x31b61da8b4e98cb 0x148a641c25d1729) (w 0x2d0264ac05b00be 0x145a64cc6b30862 0x10aa64dc1410af2 0x3ec38b8cc38f46)) (q (w 0x4dc0c9818f008a 0xfdc27d4cc78006 0x1e743b0870d01f6 0xc8c60a804b0856) (w 0x26e43c78cc703c6 0x15e43c18741142a 0x2f6441688251046 0xd140a084db0b66)))) (q (q (q (w 0x133c00643f78006 0x1a3c285479d89a6 0x2cae0018b2a998f 0x1c225d9c0031765) (w 0xc00347098006 0x1c36001870c800f 0x1c5a5ffc00317fd 0xc38747178006)) (q (w 0x1c5600187148e1f 0x7a23b4c0030ed1 0xc3b541e98006 0x1d9600187648ed7) (w 0x1cc2397c0030e5d 0xc14247318006 0x23ae00188ea850b 0x28ca626c0031899))) (q (q (w 0xc0114a338006 0xe8e00183a28047 0x32b2606c0031819 0xc3bd4cad8006) (w 0x54e00181528ef7 0x35b240fc003103d 0x185c4c140038006 0x1d7c1294ce78c22)) (q (w 0x942679c71519e3 0x32c62587150ebe 0x34563a982329a07 0x16d412e860d0bd1) (w 0x353e00184709a6b 0x1c9603887090e49 0x2a741f783051005 0x345a182c69f0b62)))))) (q (q (q (q (q (w 0x51c1e34d178b62 0x1c5c2384d558d46 0x2d565a68b549adb 0xed443989d910d5) (w 0x14926c2c39d075e 0x364627686b702d2 0x9da6cac69d1859 0x1baa016c27d005a)) (q (w 0x8044464d978d1a 0x3d444e4d9983fe 0x16b26d2c0fd1b47 0x16fa6d5c21d0a72) (w 0xc1844b5d96ba 0x17b2184c4210846 0x36b6359825f0876 0xcd444c82550fed))) (q (q (w 0x226608d8bbe8fef 0x35b26d7cbbd0e01 0x1ad46964db387d6 0x4742a2850c9a5b) (w 0xac2314dbb8812 0x23e2204c4090a1a 0x36f635386c10c22 0x1a8c1a08147064d)) (q (w 0x1ad469a4dbf85ca 0x3706029843c9a6b 0x1e463d987910855 0x370e0cf80d10341) (w 0xdcc2b8863709f9 0x37160ff819489fb 0x64a6e3c61714d5 0x3f40c84dc983fe)))) (q (q (q (w 0x185630a8b0c9b97 0xce2586c6a50df1 0x30aa682c3371a0a 0x1cfc6be4dcd823a) (w 0x276a6e8c7791b9f 0x374e4d1862d8c5a 0x23526eac421089d 0x1c5c6614dd7828e)) (q (w 0xca433e878e9987 0x376e0a585169bb3 0x2d9a6eec6a7165d 0x34c1f14b6780b6) (w 0x12846b640d38072 0x113c06584850aaa 0x13ec27b85130a32 0x250c31184db07de))) (q (q (w 0x15a42b787b28197 0x41e3878107090b 0x1e0c0a38c230f1d 0x188e41189b9105a) (w 0x31224a1c6111525 0x13946934a9389ca 0xc1e18384fe9847 0x1702624c2f1066d)) (q (w 0x2d7a14cc2930532 0x1d925afc42902a2 0x198c54e47558eaa 0x1a1c1894ddf9596) (w 0xad438a875e9bc3 0x261c30b88f89bc7 0x2aa453480ca91f3 0x1ff403680671372))))) (q (q (q (q (w 0x18dc2df8b5d0fea 0x16c434f84211336 0x25741f78dbd1322 0x25ec2a68549110a) (w 0x29ac2f98a350d86 0x2cbc4b6862d1346 0x32e53588f90d4a 0x18b62df8acf089d)) (q (w 0x16fa442c059087d 0x28ca47cc5c3195e 0xfbc603495d8532 0x159c63d496d81fa) (w 0x51c15a497b87de 0x16c434c85470a22 0x4ec07581908a23 0x238e07e88e2930f))) (q (q (w 0x264609d81450e2d 0x32c4cf87031ba5 0x10c6ec40cb9336 0x15424cdc147008a) (w 0x267e2d485a709aa 0x1d6a0d5c3510355 0xf4a1a8c2530e62 0x48c57c4731875a)) (q (w 0x268e1278b5e8247 0x28425afc53b1a61 0x163c5204a1187de 0x1c5c21485189483) (w 0x5744cb4c7b9322 0x318427b4caf9146 0xbbc40e4d3187ea 0x313a141c62b0506)))) (q (q (q (w 0xa0c3d98395084e 0x26e426d80070e1e 0x1f7c2ba40079002 0x1f842ba42838ec6) (w 0x146428989910ab2 0x121c1ec88231372 0x285426d84f909f6 0x1ab454242ef904a)) (q (w 0x11b62368574872b 0x1e8c238897b0855 0x2f4444a47638e2e 0x1ad41d6833c8f47) (w 0x13546b980b692f7 0x7cc2d486fd035e 0x32c107858f1496 0x24b44bd88c8989f))) (q (q (w 0xdc095497b932e 0x1cca6decc5318ba 0x15d417787db094a 0x13e427d84870ab2) (w 0xbbe4128a1509b6 0x247458d8c4f0f45 0x4d45e8897b1166 0x12942bd8519183a)) (q (w 0x136c41189b90d36 0x23fa4bdc825142a 0x1c2b38dd3947a 0x136c27c84fb07f2) (w 0x51409d88e905fe 0x1ad447a85b10d02 0x50445783ad067a 0x311a6ecc8e7026a))))))) (q (q (q (q (q (q (w 0x376407280f719a2 0x1ad447a85b11a62 0x50445783ad067a 0x136c34d8bd9026a) (w 0x208c41289b3142a 0x334647382610b66 0x22bc1d68cf71659 0x11c4394807103fe)) (q (w 0x261c28c8d8b094a 0x277401f80070276 0xe2410c8bfd0242 0x1d042dc82ff0d36) (w 0x239c41189b9105a 0x13e424385590aee 0x136c27d83f907de 0x23dc2d98825142a))) (q (q (w 0x16c413088e919a2 0x91e1c58246800f 0x1d8401f88df0a31 0x2ff44bd89dd1bb2) (w 0x22441c48219000e 0xfbc12388ff1636 0x13e427d8559090e 0x23a42dc84db0d36)) (q (w 0x26e44128a1511ee 0x334413085b31046 0x86467a81d4800f 0x16e41c4831b17ea) (w 0x39407b88910196 0x6ac38f4007800e 0x3054176820103fe 0x1d0c394871700e2)))) (q (q (q (w 0xfbc1fc899b08e2 0x271c5638559090e 0x1e3c25284f909f6 0x1a6c0a389af09b6) (w 0x1ca610c88e083ab 0x39407b8891197e 0x1d044128a1503aa 0x23dc415882d0f06)) (q (w 0x16cc41189b911d2 0x22441c485b904c2 0x26e400381d501ee 0x20ac3c18741142a) (w 0x16cc41688251046 0x1e47488f704c2 0x263246fc38b07a9 0x24b2470c8a10e52))) (q (q (w 0x11244f1497b93f6 0x11243cb4987803a 0x14640c884a5003a 0xa340d681f08893) (w 0xa6c4ee82bb00ae 0x311c1d68c31066a 0x51c0a088e7115e 0x15e0658389026a)) (q (w 0x121c4d785590891 0x7c626d84f909f6 0x504457820500ad 0x2ca43408dd280af) (w 0x15c1d68891067a 0x51c0a088e7115e 0x136c34d81f1026a 0x1c47988f711d2))))) (q (q (q (q (w 0x209450a882d0e82 0x9842d988231372 0x15e3568a56800f 0x3dc448815d197d) (w 0x284c4584007800e 0x22c4520891682bb 0xa143c444499202 0xe44394428586f2)) (q (w 0x135400680a28ab3 0x19043688551099a 0x16a40ee85a7055a 0x8646ae83910dde) (w 0x107423840a38196 0x51409d899113c6 0x2c6c44842ad87b6 0x23b45208c4f11fe))) (q (q (w 0x239407e84fb07de 0x16cc4128a1509b6 0x51c47383ad026a 0x9845ec8141115e) (w 0x6dc26b4729800e 0xe4405e85ad06ba 0x224410188ff0aa2 0x15a42b3874f088a)) (q (w 0x13cc156870d13c6 0x23dc474817f0a1e 0x83c0a2813b090e 0xcfa05ec141115e) (w 0xf443408a551562 0x23fa0dbc0cb0dde 0xb8c1b381b70dce 0x2f40128ad70622)))) (q (q (q (w 0xeb43948987032a 0x50447388af041e 0x4d40a3813b028a 0x1d0434d8bd90a26) (w 0x208c4dc882d0e42 0x13e427d848711d2 0x285426d88e501fa 0x1c13085b3104a)) (q (w 0x35cc66b40bd8d72 0x86463285a909a2 0x1b5447f8b1b1122 0x1ac41d786fb1816) (w 0x7541f788e711da 0x20b43a087831056 0x23dc47488231372 0x136c47280fd09f6))) (q (q (w 0x9842d98825142a 0x32c05e8577000e 0x134422f8a8a836f 0x169c2d486890aa2) (w 0xeb43588a410df6 0x50447388af041e 0x6dc0f888f3028e 0x143c27980bd0aee)) (q (w 0x26e441687410d36 0xfa447b88e91046 0x136c47280fd09f6 0x9842d98825142a) (w 0x32c35c817f000e 0x21cc520886a800f 0x6de15b8bc6817b 0x324a156c39317f9)))))) (q (q (q (q (q (w 0x15442d342b789a2 0x10746b6445f989e 0x28fc464472987e2 0x222a3a7c21d11be) (w 0xce23c4c87113f6 0x9942f648df875e 0x32c5de8338930f 0x15a42b78d6c9323)) (q (w 0x294c44a41018202 0x18a440e49dd8d9e 0x290445f4ab18c56 0x1ac446f4b2d9246) (w 0x1e6420e83fc91bf 0x15d43ed87df0e66 0x1d9c1134575890e 0xcca113c41d0842))) (q (q (w 0xff43cb8793084e 0x15d4371881d044e 0x152c2d64227890e 0xff60658bbc8667) (w 0x15d62b685670f65 0x1d9e365836d0dd1 0x278a235c46b08d9 0x11b627c84fb090e)) (q (w 0xd3e2ab834f0d99 0x32c4458bdf13e1 0x1e4e62f89108aaf 0x1ca23cbc7a31125) (w 0xa394c3eb0846 0x1ca42388519029a 0xfae07884db07d6 0x229a3ccc57b0af2)))) (q (q (q (w 0x32c4438929119a 0x21a4051887e8f47 0xce01982a48fb7 0x1ac4152c3af1815) (w 0x249a4f1c9230fbf 0x32c44189a11836 0x24b446688aa977b 0x1c7a5fac0cb1116)) (q (w 0xebc37d4c1b8296 0x52438f4c318d62 0x1f7c4804149834a 0x313e34485ca8e3f) (w 0x2a12077c0ef0201 0x304a080c6ad0cb6 0x8745ce4c138296 0x19646494b9d8196))) (q (q (w 0x26c606589b098bf 0xe9a146c0cb0519 0x32c52643a78196 0x1ebe06587ae949b) (w 0xe021c2c0cb0709 0x32c54543818196 0x2b260658ac89517 0x2dba5a6c0cb1699)) (q (w 0x32c52c4b6f8196 0x2e0e0658b8294b3 0x2f7a0bdc0cb02f5 0x32c5f84bdf8196) (w 0xe0e065838297e3 0x3258bc0cb162d 0x32c1db400d8196 0x2c860658b20876f))))) (q (q (q (q (w 0xb7252ac0cb14a9 0x32c00842dd8196 0x4e06580128023 0x330241ac0cb1069) (w 0x32c0584cc18196 0x33460658cfc8163 0x31d23f9c0cb0fe5 0x32c4694c758196)) (q (w 0x38606580e091a7 0x2aaa66bc0cb19e9 0x32c5f24aab8196 0x33d60658d0e97cb) (w 0x35ea466c0cb1199 0x32c5164cf78196 0x33f60658d72945b 0x2d523cec0cb0f39))) (q (q (w 0x32c6d74b558196 0x2b060658ac09a1f 0x2072065c0cb0fed 0x196c5a547f785d6) (w 0x34c61da86fd079e 0x2e741e982bf1591 0x1b2c3fb42bf843a 0x874107886a8d97)) (q (w 0xebc5bf8d048fef 0x311a5cec2f10d62 0xafc37e4d058712 0x343f74d739982) (w 0xa6614c83769af7 0x265a1bbc389079d 0x245a6d7c8c91a62 0x3bc27d4dd38e3e)))) (q (q (q (w 0x1ac41fe86fa81df 0x1efa502c6cf140a 0x33f40068dd98026 0x169a6f2c4d1099a) (w 0x124441c4de78a96 0x1e003886e9bd3 0x3ac1fa8c7b08e1 0x32c427c84f71886)) (q (w 0x320a6f5c69b09b6 0x8144244ded85e2 0x2b241e7420d841a 0xbc43588b7f1bdf) (w 0x21ac43987f7076a 0x14640c185b296ff 0x202440087c31046 0x1f8c25284a713da))) (q (q (w 0x13e427b8c4307ea 0x1c1a0c1c69b09b6 0xfd42df86390c7a 0x144428c83db0fc6) (w 0x1f943d0875d108e 0x16c434d84db0afa 0x129425389ec8a23 0x26e440087fb0a22)) (q (w 0x1a6c0c187c10f8e 0x81c1da83768307 0x264c6f689288a23 0x1c0c4f58dae8c7b) (w 0x15dc0c1863d8c7a 0x231428888a68307 0x2e54494470781ee 0x1bf432885dd0496)))))))))) (q (q (q (q (w 0x200440e82e3183a 0x136c38384f90f82 0x2d2a383c5b10d36 0x1cc41e7875d85a6) (w 0x27ac464892d183a 0x156c31e87070e06 0x1c5bf85770306 0x18f61bd8a2c8307)) (q (w 0xed4383c3d3079e 0x22aa3d0c86b0fee 0x6da3f2c8c90a22 0x18fc3bd8769063e) (w 0xbac3c382990dd2 0x10a433f87090e2a 0x51c18e80050b62 0x1c1a0dbc8371366))) (q (q (w 0x64c19181f9073a 0x6dc3b1899b0096 0x1417f869b0fca 0x1d043c18147063a) (w 0x1e3c6588801105a 0x3ac07b88231372 0x285427b83f509f2 0x136c1a285b3104a)) (q (w 0xfd425287e30ab6 0x28544dc84f70f1e 0xd142d988251046 0x60c18e80050f42) (w 0x2af20c1c00709b6 0xbc44698235070e 0xa660d280ce836f 0x222c18fc703110d)))) (q (q (q (w 0x1c1e0db89288ab7 0x1c1c0db87031259 0x37ac1fb4763800e 0x208c50a89b9155a) (w 0x35341a285b3104a 0x1d8c1fbc69b09b6 0x15e42bd85770ab6 0x1b5c51641838306)) (q (w 0x1fdc3b1cc3107a6 0x2aac458477b90e6 0x1f9607e8787955e 0x245c423c7031225) (w 0x2094621cd7716ff 0x1f94658c4f9142a 0x1a6c26d8c1d0ef6 0x3f45bf477b800e))) (w 0x209450a84f90fcb 0x1dec2ad83450b66 0x1dee0c1857709b6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1491011),(3,6198790622437203173461),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(17,25390246441303524251942918),(19,130868728892618215167950853),(20,7674638256168252850309),(22,1044931881915957381),(23,8560262142083443769477),(25,98967322140813),(29,887312492832915590),(30,76171071275208273185276037),(43,70126220951332925597876358),(70,1040449724912705683),(81,5132063717202552657068130860990612),(88,12148007057),(89,1130525566757953671),(90,7637807826662960914582),(91,131401304367238),(94,1139494272232570904),(101,855784546058444950),(103,130869245464505973024653331),(105,896324638145159302),(111,9076798002144061571207),(112,1031442525657964679),(113,7748447747163028619411),(119,56494339986559451681841626718876704774),(128,139103724880047),(131,144295177574126863061208438789530416365572),(145,1031443076219117701),(150,954862087519273109),(153,1071984270166769830),(155,84627943571735746252578835),(164,1062178850868924119162109984787),(169,3434441359738657657808513243442473919823667206),(172,609133602681357536394053042308),(174,6752319076777224208414),(187,963870386419859607),(189,11812569247),(193,343034702722936478177638616863269041397845),(194,19608222523853548101918147478410174484),(196,16712007895),(197,129659360333134167904780296),(204,65289410611503914898604180),(213,10404369016175280226331),(216,118211795853513),(217,19608019637851744244579809760379093014),(219,122058073088169),(229,837758051981418645),(234,2630018293968935261291329570106953346507667368187053416468),(243,126035018231857714196570165),(244,3189150858733424164177580376726053472253952017),(246,103669742742809814099181590),(248,31243389005767659297109763251728752616788151418900),(261,1139540462594072772),(262,88521356574736),(272,10330901836137660358676),(273,8781695141208258961583),(274,548888),(275,2531770941276932889015849921246020818014977141457562075140),(280,1315079681447600132),(281,1315106069726666756),(291,139103523217576),(296,1324087980348203014),(297,1324114368627269638),(304,1376313),(316,8560081976655523119113),(320,8744783615018199654548),(321,307041169708493860410606764060),(322,37480611392548597035008028),(326,12483674284),(332,1072080858845255452864521863187),(333,1031424932129906845),(338,139104731513015),(342,68915450218603651066470548),(346,7261830582517546880698291272990726),(347,981899631557943408),(348,126941269622481847775969294),(351,1076464776694145172),(352,1044931332160127136),(353,8191178623676855869590),(366,12483698833),(375,4203859269585278356137761667638210764935954436),(381,9335160511064610136211),(382,100067639189659),(385,13134590746619634556964),(386,18278994567687549706001363487534030901),(387,102762089250996398223433765),(388,2028486098790218399601680219283477),(399,83571273310232),(401,11437260579666835849238),(402,14497276064),(405,11437841544018766643222),(407,846825342561420966057288065109),(409,114362699481241),(410,104465886920854),(414,1107989974220185750),(423,1837536825943236669),(424,32040297616812779986280454),(426,124826092160020613624643610),(430,14497210528),(432,16980476077),(433,130307430326444),(443,104465752653981),(448,103915996954781),(449,139100905988277),(450,139100905914525),(458,139104194715870),(460,118210990170247),(465,3910993503941141299230),(467,12819202207),(475,103366375243921),(477,100617059303574),(483,2393557092255555536847344857432084),(491,767580554918506202195061628953),(495,16913375373),(496,108311694327940),(497,109411205955716),(498,116008275722372),(499,124804368744580),(501,31240913386209442337579711619850496613808230096917),(507,1349339381516689874353465862358704813160783897),(509,11953868503918762827780),(510,12819292332),(511,11953940565911115702276),(516,7969952820925856006277),(521,954875284611965060),(522,1026932878649892996),(523,1026937276696404133),(524,574473094970082794893888102536),(533,12027736546106405347334),(540,11363464596172743024660),(542,963883583378350214),(543,1035941177416278150),(544,1035945575462789254),(545,1035945575865442438),(548,810716106271916062),(552,1031443076219478164),(559,41210571094166819623917879533281411222),(565,1567320846287626268),(566,56494218272293882079899336603882012676),(567,14698561690),(568,15053020595190753755202),(570,112709740839044),(572,113809252466820),(574,120406322233476),(575,186922681524277),(578,119687567270473414545522717),(580,703177750449056501326776868884),(582,126941195970631135958433804),(591,108203214755541699263078479),(593,9076653868811560542377),(597,126941269766614630185615374),(599,14497210521),(611,126035128835749417312296977),(631,1126021967331434643),(632,981902380739747986),(638,20771479603946580317128939724305834004),(644,8449581680390569533588),(648,12148007069),(650,1540282755446259734),(653,232759024105024499357919133704),(655,122608969900183),(657,999917878962077846),(660,118211393167510),(663,125908511531209),(664,99516339667092),(670,13208413752811003355174),(675,13208413748962577801223),(679,136902687924377),(683,95667713179672),(684,139103523020948),(685,138548666638360),(686,126035018123768025208995866),(688,972894630990553221),(698,119688268305299409180672066),(713,120410617405597),(729,1693419987324821560),(731,137455665397950),(749,886400735498763035597200875593),(757,118761551470739),(759,15385147564608570695757),(778,16711983305),(785,933442456142904113722590421017),(790,267426484283635819374929559620),(791,8523413684433733386406),(792,15436906723),(793,609138438605956388100018323558),(798,103915996979369),(804,138554371768524),(805,138554371768492),(806,130307430383788),(807,138554371571884),(811,1648379043718479918),(815,131407076245678),(822,118761551200403),(831,15385134061506068627506),(869,124826203092707527279206455),(870,1837536825943212090),(877,16980418733),(879,14027448510),(886,16711753897),(888,124824616379946375282081811),(894,15973728446),(895,104466222407833),(899,999898634420879414),(900,1751936540138848260),(901,2810165),(902,1769950938648330244),(903,1787965337157812228),(904,12617900199),(905,126033025614159698469126149),(906,1823994134176776196),(907,1842008532686258180),(908,13134568226422340083780),(909,1022563257273840241868556894227),(910,15503646895),(911,1139532763595456564),(912,3547445),(913,124825944559043676800860182),(914,21763099804354644795244548),(915,3252489),(916,2150158273491421285300415744196626),(917,3481873),(918,3547409),(919,1751958533056086060),(920,100617126412447),(921,14352044320389790793794),(922,7969961813278951940243),(923,999917878425231520),(927,3514649),(928,3547417),(929,3350811),(930,3416349),(931,1866192158128120523177374324523020),(932,3547421),(933,1126035162209697998),(934,3547423),(935,815248299845976094),(936,3350817),(938,1319612968828518444),(939,14698586266),(942,851279847254990972),(944,14499618272979467206722),(945,999903583163195552),(946,1783483730447679532),(947,14020088505352482938909),(948,1819512527466643500),(949,1842030525603495980),(950,122407650373614628820762655),(951,124826092304153396034289690),(953,2531609),(954,3121461),(957,343029883642659921338645378717059549667358),(958,7674638256168252850185),(961,3547447),(962,4464598511229094789156),(963,67102024199313012277059605),(964,83571205636120),(965,3350845),(966,118761551708181),(967,12617964804669589348377),(968,2150187984958800258232302042628102),(969,8322375732),(970,3219781),(971,702644008866185244),(972,3813588059840121228647103964961694275439157269),(974,119860794368133),(975,3318087),(976,815244451487399960),(977,61576275263512),(980,3481929),(981,15827774833589406449672),(983,1040435979809554582),(984,905316444572688532),(985,14610298737421724516418),(986,80273342496875),(987,92368775725188),(988,1026900988382969956),(989,900800198816596040),(990,954843394345042004),(991,1134987379439861884),(993,3514711),(994,3449173),(996,2535581006341135234069834351542292),(998,2924887),(1001,2810167),(1003,80273342496880),(1004,981902380337037398),(1005,42041865953989732891010377682524536856),(1007,16980361399),(1009,32040039506528530462162974),(1010,9297969727608698642453),(1011,819735405523927094),(1012,1035908187637710950),(1014,684627416702812184),(1015,810728206269186100),(1016,657604719426961424),(1017,16980041888),(1019,10804772888),(1020,3449189),(1021,3481957),(1024,3383655),(1026,3449191),(1027,3481959),(1032,569517707998579924663146971289),(1034,136903761657940),(1035,31133566489239492302766102),(1038,15237560108916392214578),(1039,419245489656327940694835022079388746301444),(1040,1117012568181407864),(1043,138004749852849),(1044,14430101705),(1047,8560329705973257527462),(1048,8560329705973257527465),(1049,16980590765),(1050,14966947975),(1051,3416445),(1052,139104999997644),(1053,12581242475300793319484),(1054,16711999704),(1057,1139536064547561620),(1059,98964436099124),(1062,959377233696596121),(1065,1126036811477139662),(1066,299617156655933670535884644372),(1078,84628017489329076144701465),(1082,1139537164461859022),(1083,1031423831812767891),(1090,1035941177416278159),(1095,36573474445607390108893204),(1100,1031423832416788613),(1110,1117003217701371920),(1114,1139529467276435661),(1115,711649014467035166),(1125,124825649627337670324174870),(1126,12282208409),(1127,113944468601473584639393799),(1128,8486403092793753395252),(1129,122058073063596),(1130,124825059254940277282226198),(1131,9150490364358582894712),(1132,1139511323186798761),(1133,14942159953224739758086),(1134,69292905601647017956311193218529533989),(1135,12282380438),(1136,8412562055713683963932),(1137,299617156656046268773577433113),(1141,8052963399303364416785811996065796),(1148,881501563393400308432514744324),(1154,959366238378991749),(1164,12654952880505891864644),(1165,1026919679208005684),(1176,1026920778719633462),(1178,8412616104406569263134),(1179,4990042282019735149658621567631494),(1180,125357748330601),(1181,120411020066971),(1182,1135032458745421929),(1183,13959954591),(1184,12618117933655130808342),(1185,16711999657),(1186,1026937271394050132),(1188,126451958227045),(1190,1116972980930379896),(1192,1139536064547561682),(1198,3969676942344038108339192898737518268817817646),(1206,1032472521277227706945060118553),(1213,100067705847862),(1219,74357498236005667501957255),(1224,1107986125593870486),(1229,6937351642939749885092600892956679),(1231,74961592134362615101194385),(1233,886468435639809360009598787591),(1237,1035927977974374454),(1238,1031427680908943508),(1239,12618104422856248696854),(1240,1564844),(1241,3416421),(1242,11363577188362450542617),(1243,972895731106570438),(1244,3383639),(1245,2810185),(1246,3383607),(1247,2393477854722759352341153754300436),(1248,292179541232660548004851425302),(1249,30225580658762184805892100),(1250,8560329680133324923046),(1251,84628017358724685541613588),(1252,15973728467),(1253,65892360838755939798630540),(1254,12654610563498200170504),(1255,10367601645863683375126),(1256,19608019699756604890786126845876289553),(1257,1540282755446104086),(1258,93091014604860055328292869),(1259,93696104730989123407880214),(1260,93694961032856553415680031),(1261,2072812),(1262,1139510773430009884),(1263,999917878962176150),(1264,972895731106177177),(1265,1139536064949289014),(1266,12617964806318856790047),(1267,7969952822025367494789),(1268,93089501971846011145134105),(1269,138549270642718),(1270,108203214782563847118823494),(1271,119305065267224),(1272,2072764),(1273,136903694819497),(1274,2810197),(1275,136350247354398),(1276,1866130252360779871084523250941964),(1277,2072757),(1278,1544781406935744532),(1279,13134626775416653520963),(1280,118211795656857),(1281,1769631),(1282,139103120580789),(1283,16711999689),(1284,9298285048310816276510),(1285,2941271),(1286,139101979844796),(1287,100616455315606),(1288,107598235323379625314820132),(1289,100617260621974),(1290,3416405),(1291,8707894651363880632489),(1292,11363739315200122454036),(1293,74357498236005668642955430),(1294,968378385771675798),(1295,12618036865012607426579),(1296,2109620692288900960889202582781972),(1297,972894631594926281),(1298,16980476092),(1299,138554371571901),(1300,118210990096519),(1301,725166411693146140),(1302,12483698857),(1303,972894631259349140),(1304,689132664120836148),(1305,262470492037476332793191841836),(1306,2040023),(1307,16711876791),(1308,117110606307475),(1309,846776247359185044),(1310,16980590773),(1311,11812462745),(1312,16980041887),(1313,3088693),(1314,9076798003793396162710),(1315,104465887019158),(1316,100616656642183),(1317,10671538318),(1318,1139510223339593893),(1319,1107989974219931795),(1320,13134550210372348305444),(1321,139104999612573),(1322,139100838830254),(1323,609136625549358428175966994566),(1324,105015844151461),(1325,3416373),(1326,12580949705037439189012),(1327,2924885),(1328,257522057164249056065618214932),(1329,1026904286045216792),(1330,69822882570179408582328452),(1331,855784546259771542),(1332,3514709),(1333,2040040),(1334,107603732844937204911063108),(1335,1044962122512498852),(1336,255043456596755788029891911700),(1337,139102919516314),(1338,1531270607113969684),(1339,2040024),(1340,1040442026653720711),(1341,136354877857879),(1342,3121509),(1343,7969754636151019479173),(1344,8560320698775009566884),(1345,11363568181163262910484),(1346,139104731644126),(1347,11363464596172743024676),(1348,1031427681043259565),(1349,9298203974172413624516),(1350,9298226493818341236872),(1351,9297978755151536250903),(1352,1031424932129874068),(1353,14430150852),(1354,12581147876616525348872),(1355,9335097462319832735908),(1356,93696104730989123407880230),(1357,9335160511064878760114),(1358,886400735498763035597402202185),(1359,12617996332616766767159),(1360,1026920778988101686),(1361,93694961032856003525468185),(1362,16845750444),(1363,215426352397754669868924583958),(1364,3514697),(1365,14899470493),(1366,12544240884268099321929),(1367,810733700538114069),(1368,1860051524471373874),(1369,1026930674592751688),(1370,8412616116498780954676),(1371,10330901843834241753108),(1372,8412616117598292582454),(1373,1130525565012910257),(1374,103366375415972),(1375,100617059377302),(1376,1040433780048076967),(1377,6936818032816711508108),(1378,11363577185613537116185),(1379,84629271876933285769805832),(1380,12685058222),(1381,99136086627470547662479430),(1382,8560320698774472466596),(1383,2924873),(1384,7379400237759766667285),(1385,529893651406141811864989008023),(1386,99517749108884),(1387,93090424309049696622772249),(1388,2695449),(1389,257517220870620737397615394824),(1390,756683907134595081),(1391,9335097462319832473764),(1392,2793753),(1393,215427259092119380839597547540),(1394,227806659927695028712764522516),(1395,227806659927586938473215590408),(1396,1324087980348203017),(1397,855787295105867921),(1398,139104731644094),(1399,6715326459403781218327),(1400,8560320698775009263749),(1401,12618104419006816870422),(1402,12138209819673881657352),(1403,7379409246058533036055),(1404,1031443076219043973),(1405,762635447248203977815497285682),(1406,9224480046622218576019),(1407,972865490711134341),(1408,1531305793096949842),(1409,1108007568553975958),(1410,118761685426323),(1411,103367511432038389123325971),(1412,16712007833),(1413,11474145060614866092052),(1414,137455665529022),(1415,972895731307806868),(1416,135254829695135),(1417,113260906135695),(1418,954862087519248519),(1419,104465752653969),(1420,6715317451105014849557),(1421,12544348967910376710164),(1422,12544348967910376710169),(1423,12618036865013211799574),(1424,12617777297),(1425,16711852215),(1426,102767992528879749689917460),(1427,99136086640974748803276808),(1428,12544348966810663755796),(1429,2150128559605231334346751075393563),(1430,1139536056761630750),(1431,16712122581),(1432,1121523316177813670),(1433,963857191877664901),(1434,118211594469526),(1435,12752101536),(1436,1076464775821787280),(1437,122060287893705),(1438,210474592166713568188476604424),(1439,1108007566876008598),(1440,1108005919353659590),(1441,972895730301067411),(1442,614085362838499057492575682680),(1443,16778977463),(1444,35666780080896418227863572),(1445,103915996954748),(1446,12685000861),(1447,137455463809183),(1448,2393581855892524277896355246293014),(1449,1026924081684324520),(1450,11812585629),(1451,2109568691251538281200733216997384),(1452,1107994922022486151),(1453,74960337616136971368841336),(1454,267426484283635815526437519368),(1455,7933005268139679883414),(1456,12654934849062871531528),(1457,107598567378292548068548676),(1458,1761439),(1459,972869339471618183),(1460,12581210930860203229206),(1461,31133234447846165530722324),(1462,107598567378292547061915721),(1463,100617126412445),(1464,118761014763680),(1465,309517654471344368206515503124),(1466,12581165904211053658180),(1467,881489779466072385641662685252),(1468,972895730971967647),(1469,100617126535328),(1470,136904701681880),(1471,138550545686580),(1472,12752126105),(1473,12617769105),(1474,139100838862996),(1475,102768029566521018336034884),(1476,130304745775264),(1477,9076843046387409543207),(1478,122610110677168),(1479,125908377288905),(1480,1544801199621595192),(1481,1697908742404227094),(1482,12282380454),(1483,1035945576267300947),(1484,963880278937100359),(1485,9076843046387410083975),(1486,1035928531757236384),(1487,139100368928916),(1488,16980304055),(1489,9150287690829337960533),(1490,1071983718196297894),(1491,124807187701924),(1492,1044962122311188646),(1493,99136086640974748669059080),(1494,124806717800596),(1495,959376134184804486),(1496,8560329682331811217544),(1497,3166850113202627131669033295454382120826470417),(1498,986407080079966358),(1499,118761685827734),(1500,139104194715838),(1501,819742001116930071),(1502,68176902012952),(1503,1031423832416747653),(1504,1108016912255041711),(1505,139100503294127),(1506,1107986125795221654),(1507,108203214782563847118823462),(1508,1040435979809628310),(1509,118761685926038),(1510,963870386419851397),(1511,13208332683068834390054),(1512,12282405014),(1513,7969952817076222886035),(1514,999919528229519510),(1515,954848893111279751),(1516,36573843389496063554945046),(1517,4990002658265853808802149428289685),(1518,14496825439),(1519,16980091054),(1520,12544348966810663952413),(1521,1135011022027219100),(1522,16980041873),(1523,1108016362969030822),(1524,103367511472574634396368969),(1525,7969930299079092404295),(1526,103366241173637),(1527,1130533264211607716),(1528,1108007565802176671),(1529,9298185943824139460677),(1530,1134975279442395160),(1531,118757524668552),(1532,16712007863),(1533,14315051745353585434628),(1534,68915708509049480019157140),(1535,262468981064678267941168398340),(1536,102762421323924269040902169),(1537,1032498818955718821412696924228),(1538,16980566204),(1539,126033652947595385855451156),(1540,16711868629),(1541,139104731513022),(1542,14647012062339038109700),(1543,137455463161951),(1544,1116994974048518160),(1545,93696104843582412694151187),(1546,93696104730989123407650835),(1547,8560104498502420471974),(1548,139103120842942),(1549,1062178850868946647605405974547),(1550,12818235422),(1551,136352260620318),(1552,1866192152083048680728461419159572),(1553,118761685950597),(1554,16980304031),(1555,15973466271),(1556,972895731106570441),(1557,117108257226888),(1558,13872496543862660456501),(1559,53199119357155448965939336),(1560,16779034807),(1561,1044962120431952038),(1562,88521222373392),(1563,767558489956262898957153460249),(1564,107599010140684363347304516),(1565,136353804632183),(1566,118211795820692),(1567,1126030763626258622),(1568,9150553421901131186296),(1569,113648325013502753336262681),(1570,7969898751338826875015),(1571,103366375415956),(1572,1107989974220185766),(1573,108203214755541699262603271),(1574,6896281739058667973788143892611076),(1575,1130533264413204676),(1576,103915996545052),(1577,139100503318676),(1578,13909097250749998596104),(1579,299617156655915644590825324552),(1580,1603340298196131908),(1581,13134568226422474448964),(1582,139100503318692),(1583,1076487319165960304),(1584,107598235323386772811522116),(1585,7969898763983680381063),(1586,13893181600),(1587,118211795779732),(1588,107603733124160381808033860),(1589,1040449725718405270),(1590,16779231391),(1591,76170185763930494244798588),(1592,9076798002144061317270),(1593,767558489734897463723427094553),(1594,8043748802220925706372),(1595,103366375375023),(1596,7969961829224622252167),(1597,67963718160773255194799747774682382340),(1598,10367538587771379154952),(1599,7708197100478522779962659396091940),(1600,99135754586070623149162501),(1601,127005875388585),(1602,100617461145637),(1603,4990022473165680938130737479221394),(1604,9076870068535266361542),(1605,2941239),(1606,138000857333908),(1607,4464580488032210583574),(1608,15385071003414905503812),(1609,119860593524848),(1610,999917878961823879),(1611,7969952822025031950483),(1612,1040451924943102153),(1613,103367511418527590241263641),(1614,118211661054084),(1615,7564011834922329342097),(1616,53198639737299335484866695),(1617,7895918079571503816727),(1618,12544348966810663755801),(1619,886400735277397600364078424137),(1620,1067478469435760772),(1621,767558491468895913001336619015),(1622,28317776302989068642133190450579977017154502541316),(1623,1035927428419862556),(1624,41874333000570663953224036222356365332),(1625,981886983952621719),(1626,16711868569),(1627,118761685901513),(1628,1035950524204638342),(1629,267426484283635822124312592404),(1630,7969898762884168753285),(1631,16912810105),(1632,105015508467860),(1633,252563344724350999821138575364),(1634,16711606425),(1635,124808865546388),(1636,2039961),(1637,9335178531511641669829),(1638,16712122521),(1639,14020088505352483135548),(1640,16980041909),(1641,99135754586077220420763656),(1642,92367097765961),(1643,846776246486655124),(1644,941365585241481360),(1645,125355600846953),(1646,108203214796074095909396553),(1647,1531289300422533140),(1648,103367622112502831582208031),(1649,972865490711117959),(1650,8560320682280187363476),(1651,1121524411662123108),(1652,92367097765991),(1653,126455112474729),(1654,120410819035284),(1655,12617965728),(1656,1819510327638024198),(1657,30830043577577798159613956),(1658,103366576545937),(1659,139104999694510),(1660,3088695),(1661,12618036868861838139414),(1662,119860794826887),(1663,131407076384942),(1664,12618036868861838041110),(1665,3991994021096221501338927721835645101815275524),(1666,100617461932180),(1667,2072733),(1668,99136086640974748803342353),(1669,16711999717),(1670,2393596711475411674350242536931350),(1671,9224480053219892322476),(1672,103669742931986839857840166),(1673,12282282134),(1674,1747451633954234372),(1675,257522661737839327822798422036),(1676,31133566480230643780583444),(1677,12148080764),(1678,138549740380273),(1679,99136086640974748669124625),(1680,2040021),(1681,9224480049372071608498),(1682,14899871901),(1683,118761551708293),(1684,14899937433),(1685,84626873647068672082255894),(1686,1040432131183288470),(1687,15237542081323005001798),(1688,8523395660687630131324),(1689,16712122473),(1690,1071983720276615337),(1691,1855549574849822776),(1692,136899466543252),(1693,905316444572688534),(1694,8191210148874247463062),(1695,139104731250799),(1696,1139545960554815687),(1697,70126147164367078200475797),(1698,93696104730988573517668377),(1699,130875555151731544973287449),(1700,15973605566),(1701,1035953272983052388),(1703,2150158272886700134584118252052486),(1704,136904768807128),(1705,972895730905194656),(1706,232759024658426834214059188244),(1707,981901280825409620),(1708,93090424327065744601137181),(1709,8523395679932774531204),(1710,16980476061),(1711,1031427681311695017),(1712,16980590749),(1713,1040435979809603750),(1714,591805464962424588981524570308),(1715,1071984270166999238),(1716,136905708339413),(1717,1040457421293019305),(1718,262470492037476332790507159556),(1719,981897982155882520),(1720,959366236768223379),(1721,999898633817235604),(1722,126451958227017),(1723,13872496543862660440089),(1724,6937351642940008279125071646613526),(1725,65894058146388948185825332),(1726,84626873647068122326442006),(1727,125906632220841),(1728,16040902799),(1729,1130538758682566816),(1730,93698798360964893963100184),(1731,84626873538978432130621448),(1732,1265578023664287800),(1733,299617156655915644590825324564),(1734,31133566520765789206003734),(1735,1107989974488637606),(1736,999917878961954963),(1737,2040009),(1738,1693419987324559413),(1739,16980476083),(1740,711654505246302225),(1741,1107986125593895081),(1742,16980304062),(1743,116010624778388),(1744,12751593567),(1745,7822122094977765023765),(1746,954848886466486293),(1747,1067469673342738564),(1748,124825944802264998271008806),(1749,14430109849),(1750,8560329705974398263431),(1752,40878466961410820634091620507504132230),(1753,17614096571487847391846150224063021060),(1754,1031441426750709908),(1755,74357498236005667703169159),(1756,8560320698774741164228),(1757,117111478493317),(1758,76472380334370796231393426),(1759,11437373172956055117849),(1760,963883583378350217),(1761,972865490711109768),(1762,84626873547985631385362440),(1763,16711983273),(1764,84626873547985631519580168),(1765,84627943571747290721992712),(1766,117108257128581),(1767,129659360427713059084247062),(1768,93391585839274183843061782),(1769,999898081644691508),(1770,99135754595085519656919108),(1771,124825059254940277282226201),(1772,76170370343991457789018236),(1773,103367511432038389123571731),(1774,16711999701),(1775,3992279860610786933614043718385138235538481222),(1776,135802303979684),(1777,487303957653347351237809703419572113162244),(1778,1135026966892191868),(1779,122059280875673),(1780,1139548160584876241),(1782,127005875413161),(1783,104465752768672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a44018a1517c1 0x22041258b55178e 0x320c5ca8bc1145a 0x1bf434686d70ca2) (w 0x21cc35883af1862 0x17bc6a784f8978f 0x36544678825142a 0x21c45e382e50686)) (q (w 0x1a6c00382251116 0xb4c5a64bc789b6 0x35361d783d3079e 0x2abc4808d4f8432) (w 0xfdc6588daf81fa 0x1dec2bd8579178e 0x1a6c26d80070306 0x1fdc6b941838aee))) (q (q (w 0x18f437f477b82fe 0x18f646283b5147e 0x1d3c1da875d0dfd 0x98431e87031192) (w 0x13e450a88250b66 0x15dc26d877b01ca 0xd0c467463d8306 0x2aac45346ff85ca)) (q (w 0x1d3e48988c50206 0x23940818aab1121 0x1ec44b1475d915e 0x209450a8aad0e06) (w 0x40c6168bf48ef7 0x1d3c3bd8703122e 0x15dc34d84db0eba 0x60c0bf87f70c7a)))) (q (q (q (w 0x1ac45f8475d81ca 0xb4c16c88c51252 0x244c6168c1d07a6 0x1dee2d982610d36) (w 0x56c52480b71495 0x28fc49686fd05be 0x245c4648c2d076a 0x16cc130877b0e06)) (q (w 0x1d7427c8a15104a 0x1a6c26d863d0fee 0x2de0c1817f0aee 0x56e25284a1089d) (w 0x30b431ec7030f45 0xa3aeca15104a 0x2854580477b8dfe 0x16cc10e88251ae6))) (q (q (w 0x35ca467c4db04c2 0xe1c4d84a49843a 0x2f1e1e983d51603 0xb6456489b1079d) (w 0x8745e3cbc705a6 0x239a467c8cf1963 0x224400188cd0dfe 0x17bc27c8be108e2)) (q (w 0x23942d98825142a 0x89426d826111fe 0xebc1e945ef82fe 0x28544128d949bd7) (w 0x40c55687a31be3 0x2c7a3d1c91312be 0x37c455649f593ea 0x1c0c26d87a29be3))))) (q (q (q (q (w 0x1e8e0bf80e50f62 0x24a43b1c3af0ec5 0x37ce34d8913185a 0x13e450a8703104a) (w 0x15dc26d821d0f46 0x2fd46f889628f47 0x5fc07281030f62 0x1b5c16c839a9be3)) (q (w 0x6fc1e983cf1beb 0x24b45fa83af1862 0x13e450a8825185a 0x1e8c48b821d1be2) (w 0x17bc0bf869b09b6 0x15ec2bc8577119e 0x229a05bc183016e 0x221c4d680f70712))) (q (q (w 0x31420c1c0e51312 0x263444589ad01ee 0x864107888c8bdf 0x1c38181828f47) (w 0x1c05b80e50bde 0x221c1a28706816f 0xd140db892c8307 0x16cc0c187031116)) (q (w 0x2dc27c8a15104a 0x2de003857709b6 0x60e00980111af5 0xf3c1ea82d91361) (w 0x1c1e3f2855a8bdf 0x310c2ad47e5816e 0x1f9427c8a15104a 0x2de34d84db016e)))) (q (q (q (w 0x29223f2c9b10df5 0x13da467c57701ca 0x257c50a89b90f32 0x37cc3d888251046) (w 0x40c45382110e9e 0x15dc34d84db1226 0x233c072817f044a 0x245a3a7c0b7197e)) (q (w 0x2aac45547998e06 0x29262bb87031192 0x28544dc83eb09ed 0x36544b188251046) (w 0x15e43818bf50f62 0x1a6c26d8a490af6 0x1e64081817f044a 0x394467874f043a))) (q (q (w 0x2b221f5c0b7197e 0x2762160c23d0582 0x37ca3a7c82d0f06 0x32c448b821d0e06) (w 0x32c410e8df2919f 0x13e450a88250aee 0x8743b14a4989b6 0x30b45248703125a)) (q (w 0x20942bb869b119e 0xfac26d84f9142a 0x1f8a05bc0b7197e 0x30b443943eb994e) (w 0x36ba467cd770ec7 0x3dc3678c3113ba 0x1e8c5cf878693bb 0xfda3c3c0f701ca)))))) (q (q (q (q (q (w 0x27743c3857b0af2 0x1c36c85770f12 0x40c2ac886887ef 0x16e407283f701fa) (w 0xd144bd8dd287ef 0x1b3c61886d90f12 0x13e450a88250b66 0x285441288cf09b6)) (q (w 0x1b3c61883f709f2 0x2dc2bb869b09b6 0x156651683ca87ef 0x40c3c44787874e) (w 0x39436c84f30fb6 0x24340518aae8fb7 0x28e07e80e509e6 0x28c1c589ad11c1))) (q (q (w 0x1b6407287db01ee 0x1a6c3b187888147 0x26c46f08c0a8ec7 0x248c1c586db047a) (w 0x1d8c6bb83451ba6 0x13e450a88250b66 0x143c3678c310146 0x15dc34d86b909b6)) (q (w 0xfdc00380b70db2 0x29341798a2c8147 0xfde1c5831b062a 0x1eda3b1c37f1459) (w 0x34a23edc00d0026 0x285455688ed0a96 0x136c13085b3104a 0x26c451683d2919f)))) (q (q (q (w 0x17bc1c7837f11c3 0x17ba524c21d13bb 0x233a526c38b043a 0x15dc05b80a31492) (w 0x27741048a2a919f 0x40c68388909457 0x13e407282bf11ca 0x20944d88a150dfa)) (q (w 0x98447985b30db6 0x15dc4678a4909b6 0x28b2051c0a3016e 0x2de1ea83cf074a) (w 0xdfc5ef8a2d16f5 0x1b3c67b42bf816e 0x233e37d8a850592 0x2dee48080fd10e5))) (q (q (w 0xd9419b81eb15a5 0x1ac4065828d05ee 0x1dee26d877a86cb 0x339215acc4b0569) (w 0x18345374ad38c32 0x340088dd894df 0x6662a58198973f 0x33da2ecc5d904a5)) (q (w 0x2a146058c2d8cb6 0x1462621c6cf0d5a 0x16c42e14ca78846 0x95e12b827a99cb) (w 0xee437e8d8103ed 0xee65f8828d0d5a 0x244a1e0c3c11a79 0x21c267bc88701fa))))) (q (q (q (q (w 0x34f655788690206 0x35ee48680fd10fd 0xee26d7c6510df9 0x54465343b98782) (w 0x37c61c289f09bb3 0x2e42288c5111165 0x2e4626d878f068a 0x1e845c885111129)) (q (w 0x15543f184a5000e 0x1446051856d000a 0x1c6f9c219178d 0x3ec4cd87169bef) (w 0x1a6c4e38193026e 0x7c209bc345029e 0x1c3c07d899b83aa 0x78c60983230096))) (q (q (w 0x1d0450a89b9026e 0x2094411882b0f06 0x2e441a285b3105a 0x21a409bc14f0d36) (w 0x1ecc2388df7112a 0x15542b685110af6 0x14c2288c0050146 0x39410c8c5119ae)) (q (w 0x20942438a1509f6 0xd1425285b30506 0x24b444588ab1722 0x28c2aa84db0a22) (w 0x7ec3f14511800a 0x51c1a28d8b094a 0x24b444580f71722 0x1a6c28885710ade)))) (q (q (q (w 0x144600280a30aaa 0x1442298c3f909f5 0x15c44bd451193f6 0x8745e38d1a92f7) (w 0x45c1098d7299af 0x32c42b885771122 0x144466b85110146 0x234c14d82ac8a23)) (q (w 0x1c44881170426 0xff4251411785e2 0x45a14dc3930702 0x28c2b88511036e) (w 0x281447f41178aee 0x14442bb8117036e 0x11c409b87e2822f 0x28c2aa856d0aea))) (q (q (w 0x266a09bcb91094a 0x4dc48b8d07155e 0x1e0c3a08a151372 0x20b441288231056) (w 0x21c40a383450b66 0xab608b89030d36 0x17bc1be838d11c1 0x224c10988e50703)) (q (w 0x45c05182ad0ae2 0x245c52488e48727 0xab608b82ad0726 0x211a1c9c25d1b01) (w 0x45c1568dd3022e 0x11403841178aee 0x6440ff83ef07f2 0x5040c781f10a32))))))) (q (q (q (q (q (q (w 0x15542ba87e30e4e 0x1c626d84fb0ada 0x1c3c60981ab1835 0x1dec18684fb004a) (w 0x136c1a186ff05ca 0x1c843c1882b0d36 0x1d0c4128a15105a 0x7540a381f08357)) (q (w 0x5046be41d58d36 0x144651588aa855b 0x121c3f5800309f5 0xe2aa87e30afa) (w 0x11ac3f081ab0fb9 0x136c37f85550006 0x117a0d5c825142a 0x22cc44a8207076a))) (q (q (w 0x21ac103838088bf 0x15f610c8380840f 0x1a346184727800e 0x1c9c4468a130e87) (w 0x26e428c813508be 0x136c28784f31046 0x12942bb869b0d72 0x28c2aa856d0fc6)) (q (w 0x35dc103886888bf 0x1c08b869b08be 0xf6437388e2840f 0x28c34d8207044a) (w 0xa441bc4207822e 0x1d4410182e7017e 0x65418683110f16 0x74012801f0fc2)))) (q (q (q (w 0x13ec25084a908d6 0x1c843968a150006 0x20b441280010e82 0x3f46bb834705de) (w 0x45c051869b09b6 0x7e05e888a8003 0x209450a847f0001 0x1a6c103801f1aee)) (q (w 0x15f44344001822e 0x1c429882ee817b 0x1d0450a89b903e2 0x20b44128823191e) (w 0x3f46bb83470282 0x45c051869b09b6 0x1c00080bd0af6 0x1c610788b28003))) (q (q (w 0x302c37e86ad1b01 0x22cc49683b51496 0x292c1c986fc817f 0x1f7c46483bf141e) (w 0x146409a80bf817e 0x26e423f87e3094a 0x35dc4128823142a 0x15dc34d84db003e)) (q (w 0x15c408b80070aaa 0x7e05180010ade 0x80e43987df1115 0x81e0a081fb1b15) (w 0x80c148c69b068e 0x40818571003e 0x608b80a30aee 0x7e47383811129))))) (q (q (q (q (w 0x7a173c8cd1121 0xb9a177c8950426 0xde610e82ef0702 0xf4a1c9c2d91549) (w 0xebc05b8c311bea 0xbfc36c837908bf 0xbbc1738577022e 0x2fd2173c001043a)) (q (w 0x15dc17782e70fbe 0xa173c00102fe 0x56c22b844f008a 0x20ac5548825142a) (w 0x5360a68ca68007 0x22ba000c21d0001 0xde647f88e71482 0x239a235c9dd1259))) (q (q (w 0x117a23fc8ff0fbe 0x11fc23586b1054a 0x45c0df82ff0aee 0x405182e70ae2) (w 0x13d4373830a8003 0xa9641687210006 0xca458f83a119e1 0xa940a789d90eda)) (q (w 0x16a42a584c111da 0x1bfc1a1869b0b4e 0x20b43c182e509b6 0x15b46ca88231372) (w 0x1409b831f043a 0x28c08b8001063a 0x15dc6f342a58aee 0x1c241b88d1485cf)))) (q (q (q (w 0xfbc1f881531432 0x1c841a1800309ea 0x1f8c2508d95105a 0x15b42aa831d000a) (w 0x54e1c0889a8007 0x14640a582e70006 0x155434d87e3094a 0x208c4dc84db0dfe)) (q (w 0xc7c10e856d1b2a 0x418e8005026e 0xe15280a3022e 0x11c4373877b0615) (w 0xb941a185550af6 0x20b4390831d000a 0x28c001856d1b2a 0x2072001c1170002))) (q (q (w 0x1c34366875b0bb2 0x13ec08280f10ef6 0x14641d0839f090e 0x53c4ec82830652) (w 0x1a6c00181ab0af6 0x1bfc1a180a30aaa 0xc7400282e509b6 0x209450a882d0f06)) (q (w 0x46ca88231372 0x16ec1194003822e 0x1c243668753103a 0x7041b78c1b0e2e) (w 0xc2c27d802506d2 0xc08185711432 0x208c4158721142a 0xb94002882d104a)))))) (q (q (q (q (q (w 0xc746ca83430dfe 0x1a6c26d81170002 0x2af2000c0a30aaa 0xe4405b4003847a) (w 0x1d8c39840a38432 0x4de0d68558822f 0xd920d5cc830cbd 0xebc1e682d305b2)) (q (w 0x51c1a28bd88383 0xb9e09a8bd0854b 0x98447288e717b2 0x12d425b86f686cb) (w 0xff406543698886 0x16ec1a7881c88ff 0xc3418589d50e2e 0x86400f434f89f6))) (q (q (w 0x37cc67b401f837e 0x12a658c88728943 0x12d645380f7110d 0x444780070942) (w 0x34f41fb88aa8943 0x1c0c3c480f70afa 0x444780e50942 0x50403844a1800e)) (q (w 0x21cc4808bc700e3 0x22c43468b4e89eb 0x21c40a083af02ba 0x4d427a86b105ce) (w 0x24020aec0070942 0xf32250c89512f6 0x2f1c56481c10726 0xbc41d78b9504aa)))) (q (q (q (w 0x118c02e83688727 0xe3c483871d08fe 0x1674031806f17be 0x6340e088510b3e) (w 0x7ec3678be513ba 0x11246e9891707d2 0x34f44498b1b09f6 0x1284358839310e2)) (q (w 0x1f3c3a08a150e4e 0x136c28789af0faa 0x1122250c0070d36 0xb9c2b888710282) (w 0x4d42be84f50f2e 0x1c000815d0942 0xa9418f878882bb 0xd920aec00102ba))) (q (q (w 0x29245bf431f9962 0xc7e18f83650893 0x163c1da83c11bdd 0x87409a814f115e) (w 0xd9613088e517b2 0x11a402e86130885 0x110e2c5859f08c6 0x1286356865b15d9)) (q (w 0x57418f8cb106c9 0xc7c1b284490002 0x2b4a0aec00102ba 0x3344445431f847a) (w 0x1126364855c86cb 0x136c20e872901dd 0x9423640ef8ad2 0xa66174829888db))))) (q (q (q (q (w 0x89a27ac38f0799 0x1b8c2b3881d0b76 0x13e427d8513004a 0x14c650c830b17c2) (w 0x13e4186834f08d9 0x13c13a446d89f6 0x5d432082490aab 0x11fc17c8d971666)) (q (w 0xe3c1e482551786 0x27746b781c117be 0x163c2c585810d9e 0x28545f082031116) (w 0xd1c3e780bd10e6 0x136c2878bd9135e 0x156600382ff0d36 0x157607e81030179))) (q (q (w 0x35bc43c84050935 0x167c2c585810842 0x1fb444082ab0552 0x9741e683d31862) (w 0xb6434682f904b6 0xebc23f8a47066a 0x2252202c34710e6 0x16ec40e401f803e)) (q (w 0x15a642a830d0dc6 0x50409a8c1d148d 0x15a401282268b3f 0xf6c34d8855061a) (w 0x15a62cf801e844f 0x15a22eccd810df9 0x159c05e822705c6 0x208c416872117c2)))) (q (q (q (w 0x209450a84fb09f2 0x156409a84050b66 0x1c2ae84db0002 0x1e8c1c0422782ba) (w 0x50405f858f111a 0x11aa05fc135017a 0x11b2038c87300e2 0x4ec2cf80ef05c6)) (q (w 0x13e402483db0d36 0xe3c0e0404989b6 0x12444586cf13ba 0x1574287807108fe) (w 0x89c05f8135080a 0x20944118721142a 0x4d420285b3105a 0x57400380010ab2))) (q (q (w 0x222c16c84f48093 0x21cc1d78be108fe 0x28544118d77017a 0x12428987cf1372) (w 0x1a6c26d8559026a 0x126003815d0002 0x13e2038cb4d026d 0x34f45f0846d01de)) (q (w 0x7cc1e0807110d2 0x1fdc6c285130b1e 0x1c8450a89b910d6 0x4d40a7814b0f06) (w 0x2f6441688251046 0xb946ca86ff000a 0x12418e82a50686 0xbfc000869b09b6)))))))) (q (q (q (q (q (q (q (w 0x18f2003c00702ba 0x574081804982fe 0xa7c0ee4071800e 0x2d340d683d1051a) (w 0x163c1da83c103e6 0x54a05fc8af1122 0x1b2433f40ef843a 0x13dc55687290612)) (q (w 0x664077841d0aea 0x53c4dc8513017e 0x2094411870f026a 0xb946ca86ff17b2) (w 0x1a6c26d80710686 0x3940bf82250002 0x40c10e810501e2 0x1a6c3ae800702ba))) (q (q (w 0x1c0ae810302fe 0xbbc3f98bf480e3 0x37c2077c21d02fe 0x8741c040f18202) (w 0x53c05f8511026f 0x3bc1a18bd9026a 0x394081821d00e2 0x1c6003815d0002)) (q (w 0x2fe1d782d907a5 0x98410e892908fe 0x223c41281350b66 0x2f842b88703142a) (w 0x57400084db0092 0x14c2024c071000e 0x208c3908a151372 0xb946ca882d104a)))) (q (q (q (w 0x1a6c26d80490686 0x5fc112815d0002 0x1fca024c071000e 0x239c47f8153843a) (w 0x14f433085be8333 0x6ac37c41f38b62 0xe6c552858b05ee 0xebc05f845f17c6)) (q (w 0x11ac35887f30bde 0x3bc0df821d0332 0xa4c1a789c281df 0xc2c27c84fb004a) (w 0x52c3908a151432 0x2f6441688251046 0xd0c1728d950dfe 0x136c038804901de))) (q (q (w 0x57417f80010d36 0x6003817f044a 0x219c26784d3173d 0x12600887da800f) (w 0x184c69686911061 0x3be159825280e3 0x1e1a0aec25d1ac5 0xd140ea4199835a)) (q (w 0x6660cc81d88357 0x6b60a383451b15 0x2da0eacc051321 0xe2c5c24117822e) (w 0xa345168c76844f 0x236451e82538da6 0x83c08b429f8716 0x1864516827e822f))))) (q (q (q (q (w 0xe9a152c23d1afe 0x28b40bd42ef85b2 0xd3e1c7837f0613 0x36ca1e0c54b18c5) (w 0x3ec38b440587e2 0xfbc0f840eb81d6 0x45c4cb40fb89f6 0x11ae07e888688bf)) (q (w 0x9da236cbdf079d 0x1c227ac02d0492 0xa4c119407194ca 0x9742ee898e8a23) (w 0x14c631486270496 0x23dc2bb81b7124d 0x2e520dbc0011222 0xb9c4a0453d85e2))) (q (q (w 0x14f429888090f86 0x23dc34d8927036e 0x26620dbc0011222 0x220a298c0010e06) (w 0x29340fc80e5035a 0x14c44d08bc707ee 0x448888f70d36 0xa4446141ad836e)) (q (w 0x8461088d4c836f 0xb946ca8ab11045 0x220c10888a48a63 0x249c47b80fd0206) (w 0x136c34d81ad0a62 0xdcc41d42118002 0x6da2accbe10ae2 0x15644d08bbd1482)))) (q (q (q (w 0x18ac312857d114a 0x1a6c29889270422 0x447b81ad09b6 0x22a407b88888003) (w 0x6de5ac85ec835b 0x18dc2d88919163d 0x84c2a6819a8423 0x157601e85d28a63)) (q (w 0xa0a2b4cd9b1591 0x15540ba4283890e 0x15a617885688aab 0x26322bacd8103e9) (w 0x185c5fc45b399a2 0x2b7a2d9c5b30c7b 0x39453046cd8472 0x1bfe18983150452))) (q (q (w 0x6661c48a3b0331 0x1c9e26784d31041 0x136c27d8ae1138d 0x1cc6688878e8e5b) (w 0x1d4626d89f51559 0x7c23aec64f0ba5 0x1e0450a873f0f86 0x190c14641f18efe)) (q (w 0x1dee20d851c8ec7 0x1e1e30984350831 0xf8414688d704ad 0x173c56f82f50072) (w 0x357c18d8ba70626 0x1efa12bc619047a 0x1fd23c5c07f00ee 0x214c2df85771a5e)))))) (q (q (q (q (q (w 0x20e437584730c6a 0x1e8e331844e8f2f 0x1f6e5bb8a5f170d 0x2ab40ad8019020d) (w 0x2aa45348a9f08a6 0x5443fa87fd1372 0x345c40b85c30296 0xfbc26d85b10842)) (q (w 0x52e3268a24820f 0x29a458f818109f5 0x2d743fa87fd1372 0x24942d884210b7e) (w 0x21cc53586111542 0x136c496891d1572 0x16741e285b682b7 0xc6c18b8bc70d1a))) (q (q (w 0x1bc42f418194ee 0x51c0fc821f031a 0x1e823eec881178e 0x1f74210878f13ca) (w 0x1f2c3e087411372 0x136c0c080e509f6 0x41e08388808303 0x39425483970fb5)) (q (w 0x20043d48dde872f 0x32ec27d87c10f8e 0x16c42108929072e 0x136c4a189250d3e) (w 0x1254327439787de 0xe46d344a98556 0xc5c3d0c5cf0b9a 0xa323edc6830d0e)))) (q (q (q (w 0xc5418d82f3046a 0x17342018a268fbb 0x195412685dc8fc3 0xc7c43b83e08bbb) (w 0x68410d8850863f 0x18b403180e50996 0x23442d88b5d1976 0x243448384db121e)) (q (w 0x448a854d156a 0x244c108890e8437 0x2dd427b42118c22 0x1fae1c888928c5b) (w 0x64a3fbcb610f1d 0x32c4444481d98fa 0x332405e483b8002 0xd9443940bd8ae2))) (q (q (w 0x1d4205ec0bd1992 0x185c43c887f05ce 0x21cc4408bf90dda 0x20ec05e89431992) (w 0x5fc2878392817b 0xd96000892b05cf 0xe4e2d883ef0dfd 0x29ac30b815b1245)) (q (w 0x5fc36c82e70dda 0xe0c1c9415b86ca 0xbc44d3899312be 0xa6e178829a85cf) (w 0xa6c37f89f117e5 0x250c0df8caf0b62 0x186c30b86ab05e2 0x20044f6429b97f2))))) (q (q (q (q (w 0x32ec27d86610f82 0x108434f85b101ee 0x258c4cb8bf31156 0xb9c14d8cd109b6) (w 0x186c4a1861709b6 0x1b0214dc5b317f2 0xb9e30b823d0fb6 0x1bb448e83971246)) (q (w 0xd940ad829b125a 0x2f627980bd02fe 0x2eca0adc6e51921 0x177465d83f512ba) (w 0xa6e18e80050b62 0xa6c66182ed0e35 0x1e3c4c586370ece 0x20043fd883f054a))) (q (q (w 0x18c4b087491372 0x1f1c534857b0af2 0x19403487cb0f82 0x2ca45a48ae700de) (w 0x53c44481ad10ca 0x27dc10e821f0ae2 0x37cc5e388a903f2 0x1435184db134a)) (q (w 0xd9600080bd063a 0x26a21c1c6590729 0xd96000836513f6 0xe4e2c0858b1041) (w 0xe564d68ba70f41 0x260a0adc15b0f9d 0x80457243979b8e 0x18b61f7862c8b67)))) (q (q (q (w 0x1f2237fccc906c9 0x37cc11488a301ee 0x265c4c983ef0302 0x1f2626d89591102) (w 0x41c0c0c2290301 0x250c05e831d000a 0x205a083c3ef06ca 0xfbc08381470302)) (q (w 0x41e1b28943017a 0xa6a0c0cdf31135 0x87c45c88570af2 0x1f2c3a486a3041e) (w 0x1f1c3fd87c11002 0x12945e384db09f2 0x1f044dc86cb0f1e 0x15c407b84f91692))) (q (q (w 0x257c55981470302 0x16c4083887912c6 0x2f435184db0f92 0x2c72083c3651286) (w 0x1e3c45087cf142a 0xe5c43f84211be6 0x136c0838957131a 0x186c1b28943017a)) (q (w 0xd9437f8a6b0c2e 0x41e2d88796817b 0x2f20c0c06f1679 0x184410d40bd93f6) (w 0x86e00089151612 0x16c414dc943121d 0x136c6a78aaf1976 0x1bb46e38ab5121a))))))) (q (q (q (q (q (q (w 0x29aa1b2c001122a 0xd9448081470422 0x244c31b821b10e2 0x1bb44868ab5120e) (w 0x448a84db1b8e 0x2c7a108c0bd122e 0x56e2d8875102b6 0x243c468869f020d)) (q (w 0x448a84db1286 0x1bb455a86cf121a 0x8446e38001122a 0x41e00080bd122a) (w 0x205c3e78a1511b9 0x16c41f784db163e 0x13ec18085c28423 0x86e50a89b30cfe))) (q (q (w 0x514180c0670321 0x338c0aa87b886cb 0x15341098a7f0a62 0x3940818d7b1142) (w 0x196421e421385fe 0x7dc6c08700872f 0x8fc20585d28a63 0x108c6b646ff8c32)) (q (w 0x102c01e86fe8f2f 0x1a0c2e7403d847e 0x184430d89588f93 0x20ee1148302902f) (w 0x9aa423cb5907c5 0x18dc65d426b8576 0x1afe30b86be8577 0xe8a2ddc5bb09f5)))) (q (q (q (w 0x1b842df48b38566 0x16c41f782110ea2 0x136c58f87cf1366 0x1be46418cfe8dc3) (w 0xe6c55282f71862 0x2f8c35883af017e 0x1d4617f8d4f016e 0x1bf41ac86ad0ae9)) (q (w 0x163c16c8a2d17e2 0x8742f78a3f076a 0xf0c55286fa8aeb 0x2eac43243c385b2) (w 0x92c13a8063010a 0xf0c1e9839d065a 0x15dc2bc86ad0e52 0x2dac14c8b49132a))) (q (q (w 0x15d4463814f13ca 0x26e43d4830f0452 0x1f043e387830e42 0x40c5f085710f96) (w 0x17bc4548be306ce 0x24ac61d82e50702 0x136c287821d0ea2 0x2694444894b05fe)) (q (w 0x21600081071352 0x2f8c58a857502f9 0x1d446e183810bde 0x27bc10e8d3b0f62) (w 0x22417f850f09e6 0x41c042888912c2 0x7fc43240858002 0x15c40378ae682fb))))) (q (q (q (q (w 0x15dc618892a8787 0x164c3428c6c8aeb 0x16a426888210daa 0x1ca62c7820f18ca) (w 0x26d43a8c7511255 0x2f841b987cb0e42 0x280c2a887291152 0x136c28784f3041e)) (q (w 0x2140bf89a9020e 0x1e0c55147298002 0x2d2457287cb03c6 0x50407e84db09f2) (w 0x23762c08820919b 0x7ec57283410ea1 0x136c2be88a90ae2 0x1d464d4814101fa))) (q (q (w 0xc3c30982291761 0x15ec5a489d314f6 0x24ac04981a908e2 0x7240e389610e2e) (w 0x1bc03280690682 0x1d2414c89b900c6 0x1f045738ae50e42 0x2f842b883730f96)) (q (w 0x86410f88a910ca 0x231c0a0875103f2 0x26a44a584db0e52 0x41c04280fd0002) (w 0x71e0aa833a810b 0x339c4c983ef0575 0x32ea14cc611102e 0x16c42108a9d0f46)))) (q (q (q (w 0x1ea44a189970d3e 0x13ec3e087c71002 0x1bb44c68bf312c6 0x1b0215dc4db0c7a) (w 0xdc445947298c2e 0x15c45b982988ea3 0xe041b388a30206 0x8744c986370bde)) (q (w 0xe0626d88811612 0xe023d1cb7309f9 0x1b121c0c3ef1286 0x41c089ef102e) (w 0x3940318ada8703 0x153410e8d39033e 0x23862be8d3c9167 0x136c44386371976))) (q (q (w 0x21a2481c3ef0b62 0x22cc48149198ae2 0x10841f782ff09b6 0xe0434f86e1026a) (w 0x21e466480848703 0x41c089ef13e6 0x16da1c0c085020e 0xb4c4d88b0d19fe)) (q (w 0x353c45148b385b2 0x15f445149039286 0xa6431b86730ab2 0xe0407e84db1326) (w 0xa660428611020e 0x18dc5508a0f1189 0x1e3c09a81410496 0x10843708bcf1976)))))) (q (q (q (q (q (w 0x26e42dc869f0b62 0xfbc27d87c11002 0xe8a370c0fd09b6 0xca415981e306e2) (w 0x36fc43689b5135e 0x1a8c17281470682 0x1f2c39087410f06 0x1562436c7c11372)) (q (w 0x2a8400f85bf0ce6 0x1f1c3fd85b910da 0x41c07e84db09f6 0xfbc370829917f2) (w 0x7e0838381010a 0xebc4598b8d14ed 0x226c2ac86c71862 0xa6626d89431a9e))) (q (q (w 0x21b42be8be11135 0x136c5598299123a 0xe042dc8085020e 0x7e04286ed003e) (w 0x21fa14cc6170d89 0x29ac30b83819992 0x255a370c01f010a 0x1bb448e48b38dda)) (q (w 0x167c2bb874292bb 0x260c2108b1f0a26 0x26e449189431a96 0x22845f087c110da) (w 0x371c26d850f0afa 0x1d0c6e388b28e87 0x1b8400f8085020e 0xaee15d89a6803f)))) (q (q (q (w 0xe8a370c943132d 0x35f419482b30526 0xd046df89b5158a 0x24b435182e5028e) (w 0x1e0c3a087210576 0x2fcc45584fb0f96 0x3f426d86ed0afa 0x1a943948cc91116)) (q (w 0x7e083801f010a 0x21621484271ad9 0xa3215dc6411041 0x26ba16ac2db05aa) (w 0x10a455341ed83da 0x27bc5b842db849e 0x184c5d843a392c2 0x162c2c082ba8e87))) (q (q (w 0x292400f42bb8dd6 0xa0a436c0011112 0x1baa141c5790af6 0x22ce3208403189e) (w 0x9d24bdc5770fbd 0x2534124896100f6 0x265459982f9060a 0x196c06582551786)) (q (w 0xe3c5ef83c90ca2 0xebc35881c10df2 0x136c28785b90d9e 0x21b40bf810705fe) (w 0x7c00082bf022e 0x1b3c15d87de8197 0x400f80cb1316 0x1b3c1b381c08197))))) (q (q (q (q (w 0x1cec3388a5b0616 0x25ec0658d7d078e 0x22a446381f90282 0x143c0518117057e) (w 0x21b407e817f003e 0x3582051c001020e 0xdbc4da40cb8da2 0x121c25287e28577)) (q (w 0x8043968ae315ca 0x20842a980cb1152 0x154443284d1099a 0x13cc2d3899f0b52) (w 0x5fc4a584db0a1e 0x15dc1a0814701fa 0x1cb2065c20f03be 0x864141899f02fa))) (q (q (w 0x252c28784f3037e 0x1da2141c57702fe 0xe7c1d08a5b0576 0x15bc4e0873b0eda) (w 0xa0c45481fb1afa 0x1b6406588c7119a 0xd040a380fd1296 0xa0e14982848197)) (q (w 0x2b1415981c30696 0x1e0c3908329136a 0x26bc5a481ed0faa 0x51c1a080cb1aaa) (w 0x28c4958c3b05ca 0x3f400f86d90a1e 0x7e000810710da 0x28e15f86cf0381)))) (q (q (q (w 0x24920e0ccc5110d 0x22020e1c943198a 0x153c43942859286 0x70c14242bb923a) (w 0x27bc51b82ba8387 0x24942a48d50850b 0xaee40b8bf9123a 0x31a20e0c1c11251)) (q (w 0x8443e786c71366 0xfbc34f84db163e 0x1b1c63442118b62 0x340a10dc9b30436) (w 0x200c5e789ed0caa 0xfbc2d882110436 0x414210869f09b6 0x84e31e8212860b))) (q (q (w 0xc141098cc916f5 0x70417f81c3044a 0x2b2c33189ec8427 0x32ec10d87a71006) (w 0xe02112c3ef0b62 0x332443943058c7a 0x7041098225060a 0x136c0e1869f0842)) (q (w 0x200c3af82b48383 0x86c09d81450e2a 0xfbc2d88211045e 0x1a7c07e84db1a2e) (w 0xe14377413b8842 0x15dc3288a848387 0x1f3c4018a9f153a 0x136c2d883ef0436))))))))) (q (q (q (q (q (q (q (q (w 0x84621086a50d46 0x41c00081c10509 0x1ae44f78a768383 0x371c108887e8427) (w 0x70410989431102 0xf3a0e0ccc9020e 0xe7439089b506ce 0x145c0f681f90faa)) (q (w 0xb9407e84db078e 0xf3a0f6c341028e 0x351c3ea421185de 0x84e35184db0a2e) (w 0xd3c108c21107a9 0x1a94467421b841e 0x7b42bb82858d9e 0x7b608381c10d46))) (q (q (w 0x602108c20f0421 0x339c42f814107de 0x240c5fc8be51182 0x136c49282bb08be) (w 0xafa15ac9430db2 0x25741428a370b3a 0x1fcc2ce89e2850b 0x29ac30b8a771246)) (q (w 0x4ec11289468577 0x136c14284210576 0x7b415a869f01fa 0xb6a09dc1070382) (w 0xaf452a41c182a2 0x16602c843c83db 0x26c2112c3bb08d9 0xad637d82858db6)))) (q (q (q (w 0xaee664813b10dd 0x1b3c37c84bb1815 0xb6e068833a857b 0x22e41d6820f0449) (w 0xbbe1ec8404844b 0x2f0a182c2c50669 0x26d418588e705c6 0x296c4f8836717be)) (q (w 0x9840fd818f0e76 0x5046b0889101ee 0x1b3c3528c6d115e 0xd3c4fd88e4869f) (w 0x32ea09dc2bb0276 0x1a7c2ed42bb87de 0xdbe162865e869f 0xaec4c2872911ed))) (q (q (w 0x136c361854912b6 0x220c07e86290c4a 0x3941134405999a 0x261417388f6844f) (w 0x15244ad82270576 0x189426d84f30d86 0x101448842278c52 0x34cc352813b044e)) (q (w 0x2b142de84fa8277 0x1f543e78721142a 0x3f426d8147135e 0xaee2a4891c844f) (w 0x22ba173c7730321 0xa8c1224405841e 0x4ee352813a88bf 0x2ee432d8bdf13e1))))) (q (q (q (q (w 0x23f2236c6db1362 0x4ec0008487803e 0x222452488fc8a9f 0x180c4d2456f8276) (w 0x90c2e745bd9316 0x16c2f645db8816 0x26b411e87a08c4b 0x180c47e898b0b6a)) (q (w 0x155a331c4450be6 0x1b6c4d88bb90cb6 0x2204443860110fe 0x1b6e2b7854f0db2) (w 0x358a396c6d10ddd 0x28b413e476d85ee 0xa142508bde8fc7 0x17a23f9c9f119b6))) (q (q (w 0x29243f948178cb6 0x21b452488f490db 0x153e2b7854f0db6 0x221a36dc7f311e9) (w 0x29ba3f9c8fb1492 0x23da436c40b047e 0x153e2a788831492 0x1fce00085fb0fe5)) (q (w 0x23360e480931765 0x153e2a787f30add 0x89a2b7c5fd1349 0x262c4958c3b0196) (w 0x23f400f846d0146 0x26742a7817f0a1e 0x4ca113c13b132a 0x504463442f885e)))) (q (q (q (w 0x89c4fd891488db 0x26c425042278276 0x89c250cbdf071e 0x2692113c13b132a) (w 0x245412b898b0bea 0x84e0a3821284af 0x95c065c99d0196 0x7c36780a31256)) (q (w 0x153c0bf850f11fa 0x258434f813b133a 0xf1a12bc2270276 0xafc53381f9026a) (w 0x84e109892b078f 0x26c410980cb0ae9 0x2abc5ef838f0d9e 0xe2c48a854f0722))) (q (q (w 0x273467d42138276 0x9f409a897b00c6 0xff412a8a6703f2 0x84c1a0892b057e) (w 0x23f400f8a2d0be6 0xe3c113869f133a 0xe445578bdf06fe 0x95c1c589150a9e)) (q (w 0x443dd42138276 0x26d2113c013001a 0x1d4c12bcac50a22 0x15d60f389108a23) (w 0xf1a27ac25509e9 0x29a40d543c787fa 0x26f44dc8ab10e7e 0xb944da87710ef2)))))) (q (q (q (q (q (w 0x244a0d5c69b09b6 0x12843f9c90f0bf6 0x418e80050356 0xd9c1c58391155e) (w 0x1b6e67486da9207 0xf1a4aec4a11355 0xf1e34d834712f6 0xf1c3f782f91785)) (q (w 0x9f4533802d009e 0x28b44ae83fd04aa 0x17cc5ef89030db6 0x2abc1bf838f0002) (w 0x84c4f8838b0722 0x17ec4c142138a9e 0x8f41ca46db9312 0x198c2fe8994872b))) (q (q (w 0x240e1ca89888cc7 0x143c4958c3b0195 0x15be2b789948197 0x7c06580a30942) (w 0x5fc287891511fa 0x2692065c6cf133a 0xe2c47e801f0cc6 0x4ec279899d0196)) (q (w 0x6aa065c2130a9e 0x4ee07e831d000a 0x2f7c09d83c71251 0x3f44f88367071e) (w 0x181c47d854f1226 0x6ae06580010426 0x23ec0d5838b1205 0x430386050be6)))) (q (q (q (w 0x13cc10984450196 0x6ae1a184388197 0x1ab41468ac1102d 0xf1e03d87868427) (w 0x1baa2a7c6d30ec5 0x153c37946638c82 0x2fa21c2c3850dde 0x37a4375454f8d3e)) (q (w 0xa63ce80288ec7 0x169a111c65b0445 0x14d464c478791ba 0x205e2c88bd48f3b) (w 0x226246ec2f11209 0x14b4611489985e2 0x25763018b6c9207 0x326a4bdc3dd17fd))) (q (q (w 0x1a7c54e498589c2 0x266e3588d0e931f 0x37620a4c4e30291 0x1a842ee49ad8d46) (w 0xf6041803c8bbb 0x268a311c6a30c45 0xf6c3c849a38d46 0x2161ed80848f23)) (q (w 0x13f24e3c69f1a19 0x3d414844fd8206 0x167e18e859e8523 0xcba4e6c20f1a61) (w 0x1a7c63d432f8d0e 0x7a60fe81e893c7 0x141424a8ccb0d89 0x1a0437585410d0a))))) (q (q (q (q (w 0x17e44c746c5965e 0x6661028198931f 0x7ca4e6c58f1399 0xfbc27d41f38c02) (w 0x27d6664886e93e7 0x2816340868d067d 0x283e26884cd0019 0x1ce2509cc8b0bbd)) (q (w 0xd743c347238e46 0x28962c587368f0f 0x22421d1c3a30f0d 0x19ec553478781ee) (w 0x1cc60a386a30e62 0x21ba515cad110f1 0x335447647878f0e 0x160e2c185a69477))) (q (q (w 0x295634186910671 0x229a36dc9490db5 0x324a4a4c8a10c02 0x17ec4ac4a618b02) (w 0x32c4774a6592be 0x273e4e7818e94ff 0x27c2336c1110cd9 0x1b3c4194a9d8942)) (q (w 0x2a7e131828c9067 0x7b61e781ed07a9 0x2a8612e86b51b61 0x20c61f383e31061) (w 0x8bc4ea83f314a1 0x1ece4ae87b294a3 0x23ae28b88eb09c2 0x212a551c48f0829)))) (q (q (q (w 0x4d40a0822500de 0xafc0fc818f032a 0x1dea112c21b17ca 0xbdc19f477b8aee) (w 0x14fc2284aad87fa 0x2ac607a889088a3 0x1034008801307c1 0xfb43cb4ab58822)) (q (w 0x146a3cbc45708aa 0x114a55cc0670846 0x51455c44838906 0x14fc22888429573) (w 0x13bc0094acb9136 0x2b4e0a38aee95a3 0x30a56dc4e31bb5 0x12c40084adf815a))) (q (q (w 0x10542824ae1891e 0x8a4031827a882b 0x2bb608687d695c7 0xd0c0c787730355) (w 0x26e44e9830a95df 0x63c39d873914b6 0x1a143498336961b 0xd0c3a78d94962b)) (q (w 0xd046e787808e9f 0x365258cc14f1b7e 0x362a59ec14f1726 0x26e46bc4b5d81ca) (w 0x1af441688230f06 0x8d41894b618d36 0x2194037896096db 0x53c0a3886a96e7))))))) (q (q (q (q (q (q (w 0xf94094850a96eb 0x2ad4009800d0022 0x4d46c64b778c82 0x2dee19b83390496) (w 0x284a57acaf508a9 0x19f455383290cf2 0xd9440f47318e62 0x284e0fc8b5c86cb)) (q (w 0x6aa5aec3b31a91 0x29441b24b8581ea 0x10521b2c3110456 0x2b8c3c244159a4e) (w 0x1994330824b08aa 0x1cc2330c98f179e 0x8742d64665828e 0x2ac40d547318a86))) (q (q (w 0x2244148837894a3 0xd9c36c886f14a2 0x98435e882d0e42 0xde668389f10d36) (w 0x1cc44fd88e519b6 0x1412528c6cf0ec6 0x2ad4006801307ca 0x150c6948581106a)) (q (w 0x2392558c9db0c82 0x139c5c78a3b06f2 0x341c4ed8ab116ee 0x2b7a1bcca5113f6) (w 0x12ba039c47d00e6 0x19745ae44af8a86 0x29464f88bdf0cbb 0x2ac43b1437986f2)))) (q (q (q (w 0x263a558c6cf0e62 0x142c01186851a7e 0x6ac4d180e501da 0x13c0ba40238196) (w 0x2bf42ce861d0886 0x45c35884f508fe 0x21cc10182bf01db 0x12544fd88330db2)) (q (w 0x2f7c4ed86cf1072 0x18c44f8837f145a 0x8c2df4443953a 0x1c844d989b91002) (w 0x365441688251046 0x26c444084430b62 0x1e244348a63153a 0x20cc28786d910fe))) (q (q (w 0x27c41b386351a0e 0x1b3c41c84950902 0x2e14489402393b6 0x136458f4443914e) (w 0x142c5658a9d1146 0x51c0d580e501ea 0x33742708d6c89eb 0x210a571cb1f143e)) (q (w 0x241c29f8b711426 0x268c2df802515c6 0x2a7448785b10f0a 0x110c27a890d0f26) (w 0x1c844d989b91002 0x1af441688251046 0xc740a38345000a 0x18d4683869b0db2))))) (q (q (q (q (w 0x12044fd89f106ce 0x276c3678839092a 0x263c31383648887 0x16fc4f1879b07f6) (w 0x19f4174822f13fe 0x21541888b2d0cf6 0xd1c06580f50522 0x26cc41687210e82)) (q (w 0x208c40089b9104a 0x1f7a174c69b1aee 0x27ec41982bf01da 0x276c3678839092a) (w 0x27c41bf8a2d17be 0x2252076ca9d0c62 0xac4076892505d2 0x341c2878a9d17be))) (q (q (w 0x27c41b389db0c6a 0x110c36788390902 0x110c07689010046 0x8e01189fb0a1e) (w 0x8e0118a9d0db5 0x4d40a78a4b10d5 0x19446c088231196 0x181c21086fd0d7a)) (q (w 0x21e41d983431102 0x221c3c48c430406 0x80e34d86d90aae 0x28b4125827908a5) (w 0xfa42e385c90842 0x2b2c54e88a30652 0x3d43c18aa90a16 0x2154416882b01ca)))) (q (q (q (w 0x51c34d82e51aee 0x232c69b4279868a 0x243c46886fd0ca2 0xd1413c8a9d1362) (w 0x341c419869b028e 0x19ec1a7427993f6 0x208c42a86511002 0x35dc07a89250dfa)) (q (w 0x247444a8a9d1362 0x20cc34d82790e3e 0x9e63ef89fb1a0e 0x2a74174cd7514c9) (w 0x16045c7820304f2 0x2ac40118b7709ce 0x341c4fd836706fe 0xc4a011c9db13e2))) (q (q (w 0xe2c51e823d0d1a 0x294401183788407 0x232c1ce8dae8047 0x9e60a388230c46) (w 0xfea1b2c53f1675 0x93c117870d143e 0x1fec19485c10b7e 0x1dc43bb89bd1372)) (q (w 0xd040a382e50616 0x23f21bcc5b10f2a 0x12041bc892b01da 0x32c28788391316) (w 0x276c31a86cf1296 0x2a744ca8a7b06ce 0x1974558888901ea 0x27ec48a89f117be)))))) (q (q (q (q (q (w 0xc2a076cd071152 0x51c17288cb0ee2 0x24ac32884210682 0x2e3c3ef86fd12c2) (w 0x3b45bb84e70b02 0x20cc4d8836713b6 0x222407a8a9d132a 0x27c45ef865d1562)) (q (w 0x341c45489fb122a 0xde62738b8e81db 0x17f44c5896116ee 0x211455880ed0bea) (w 0x27ec38289950cba 0x1b6454e8bdf1a0e 0x27c44ed8023134a 0x3b632f86fc8047))) (q (q (w 0x52a1fdc0d10251 0x20e4346838b16da 0x14fc26885a28297 0x114e5858dbe8887) (w 0x105227ac6cf1071 0x1a2c28245578d16 0x1d8c45a85568b93 0x188e3408d688aaf)) (q (w 0x1bcc37785c70b91 0x2ad45bb820a8b8f 0x198c00883e48417 0x141433681230d16) (w 0x188a091cab50416 0x82e2a086ef0b8e 0x23ec47685fd11e9 0x8e36280228b8f)))) (q (q (q (w 0x26cc41d45c994fe 0xe0e2c583828c47 0x1982313c21b1175 0x208c41588011552) (w 0x25bc30283431b2a 0x108401180cb12ce 0x22ec1a282068c63 0x227410d887b01ca)) (q (w 0x32c6f98a4d07ee 0x187431843f78d36 0x17241fb89090baa 0x25c44b389530c0a) (w 0x1702318c0cb0046 0x107433c88eb045e 0x1bec2bb8b3d0a2e 0x53c3a78635073a))) (q (q (w 0x128463688bb0de6 0x26e431889690d5a 0x365441288231366 0x25ac49983f71212) (w 0x25bc36786050d36 0x25c44a989670b92 0x2422318c0230196 0x227443d89fb0522)) (q (w 0xafc2be88bb043a 0x1724318891f1482 0x259c4a989710c0a 0x13d2318c0cb0046) (w 0x27742ce885308e6 0x13d64a186cf14ee 0x19863288577138d 0x1722331ccc910f5))))) (q (q (q (q (w 0x145227ac63109ea 0x208c13c89b90aee 0x353c6d14279828e 0x9e43a0891f044a) (w 0x24241a38d77105a 0x1084524887b0406 0x25bc3038a9d12d2 0x172427a80cb12a6)) (q (w 0x1722112c0230d36 0x8944b884f51b8e 0x2152112c0230196 0x13d61b383911b46) (w 0x27c2318c3e911f1 0x292443d82e509ea 0x1a6c06580230b92 0x22ec148889c89eb))) (q (q (w 0x13d448f81171a9e 0x1724524887b09eb 0x247a382c0cb0046 0x143c1c583f70146) (w 0x32c01185c91492 0xfdc382890887ef 0xfde01180cb128a 0x32c1fb86ed12e1)) (q (w 0xfde2e482250046 0x13d2382c61512e1 0x21ec48489690bf6 0x25bc5248203153a) (w 0x8c06585c907ee 0x8c11283f70e0a 0xe746d040238196 0xf6c1ee85128407)))) (q (q (q (w 0xf6e1c587ea844b 0x27b21eec2651ac5 0xcaa1fbc653084e 0x4743f7432b8496) (w 0x144e08e8aec89eb 0x9e22e4c41d11d5 0x51c69547058842 0x3e407487168e3f)) (q (w 0x66609281988f0b 0x1f5a3c4c79f0ebd 0x2a023c9c07b0106 0x8f462e47958c32) (w 0x6c00e85c48f3f 0x24a4303891c8fd7 0x124424785ca9077 0x22042fd88869087))) (q (q (w 0x23542eb8514908b 0x17ec453486b9372 0x181c45348d19146 0x341f248eb9136) (w 0x1f8c1d2876c921b 0x164e27385928edb 0x128a487c16b067d 0x1a4c3428bdf078a)) (q (w 0x51c1a2818e8947 0xd1c07a8d8a928b 0x271e0368c809347 0x378a4f6c4e3160d) (w 0x17824ffc421143e 0xc8640088cb0642 0x2baa509c58b14c1 0x17c21e4a4185be)))))))) (q (q (q (q (q (q (w 0x145202fc5e70bd2 0x184c6db45c98b92 0x243a524c68f0d0a 0x132c5ab490f84ca) (w 0x97435a8c48949b 0x29861f48cec94a3 0x3fc047806b0e25 0x197a035c22f07e6)) (q (w 0xb142f280ff896e 0x1bf43458a050a56 0x14822f2c6b10df6 0x1a2c389c5870a6a) (w 0x17b2502c6b7168e 0x197a532c4310c26 0x49c5df4a7b9782 0x1394296852094ff))) (q (q (w 0x2ac662a86bc9503 0x7960f181e5031d 0x13e227ec3ef09f9 0x1dd43744a839506) (w 0xdcc08185710616 0x29a43e180fa8eeb 0x2f8207dc4db0e7e 0x2aaa52ec10314ba)) (q (w 0x7340da4aab8b1e 0x7ae0f580d906b2 0x11ec26b4acb8dde 0x2e3c3b14ae388ee) (w 0x2b8e27386d115c6 0x2d3a30ac6150ec5 0x83c2d34aeb8d2e 0x2bf61e28c0a95db)))) (q (q (q (w 0x2484583c13f1b15 0x23c2585c6b91876 0x2cee5858b2d94ce 0x2cec2fd810112ed) (w 0x2bf4342856503d6 0xd1c3968bdf078a 0x28f410c8aaf1216 0x1b4445e887d12fa)) (q (w 0x32c57685a703f2 0xd1c1a188728203 0x21c41a2890095fb 0x1e7443a4b3b95fa) (w 0x11ec6948101167b 0x148c007843e8203 0x1bbc1ac81eb036a 0x1acc5658a4496bb))) (q (q (w 0x87c26b4acb96ba 0x168c23b847b0202 0x11ec56541018b4e 0x29cc57685a70da2) (w 0x2b2c10b84d69597 0x168c2d3847708f6 0x19345be88529597 0x25fc37786eb0556)) (q (w 0x1b4423b847b1596 0x25fa326c1010196 0x11ec3268615167a 0x40406585a30da2) (w 0x185601189648203 0x72a326c6071345 0x139c283856506b2 0x2b2c37786150da2))))) (q (q (q (q (w 0x40457685a70da2 0x8c5e589649597 0x2b8c2d3856503d6 0x168c565810109aa) (w 0x18520f5c6d10dde 0x135457181eb09d6 0x40608085a31596 0x11ec26b85350c29)) (q (w 0x7ae692810108ee 0x85c4cf80f110e9 0x7ae35c847b03d6 0x254c565c60712dd) (w 0xb5456f847c95c7 0x1bc478841110b6 0x316c22b897500c6 0x209441589b31552))) (q (q (w 0x25dc2ff86991aee 0x142c26083e901e2 0x73c0e886350b52 0x15940e18359039a) (w 0x21f448586ef0dd6 0x14fc273852d12aa 0x13bc52981eb0046 0x2cb2078c1010da2)) (q (w 0x25f43038b0b0756 0x22f40da81fb01b2 0xaac1468955113e 0x6d637783590dd6) (w 0x23c20e1c60712f9 0x21541728921022e 0x6d41d88aeb0386 0xd9c1ac82ab051a)))) (q (q (q (w 0x1bbc37589550aca 0x14fc27380f5068e 0x259444f887d1216 0x8c07881010da2) (w 0x268a0dac6d1147a 0x247c45d869d027e 0x7120e1cb4718da 0x1d2440f8311052a)) (q (w 0x20b4020806d0e42 0xd1c35e89a31562 0x1a5c0e141cf81ea 0xd9c5ef82b1039e) (w 0x254c51e89090dde 0x70e571893312d6 0x22ec0e7c6af18d9 0x21ec44e81c303f6))) (q (q (w 0x14d4539852d0346 0x40436880f1036a 0x150c29c861481e3 0x982078c10101e2) (w 0x32c485402d805a 0x8c47841b59212 0x7ae2c08c308387 0x1bc4a942958da2)) (q (w 0x23640ea42d590b2 0xcda0eac2f10716 0xf341708711180a 0xbc41c5824107fa) (w 0x1a5e1238be518ba 0x2a4c3798c6b1951 0xa1c1c7826911de 0x1adc0b489910676)))))) (q (q (q (q (q (w 0x23c417c800f0016 0x10b429047118046 0x240c0948506903f 0x23c446cc4e50a5a) (w 0x8c38888ef1a0e 0x2a744bb47118d2e 0x161409149338d32 0x13942968903168a)) (q (w 0x36440ac4a3d92fe 0x240c09185851502 0x56635b84e50a5a 0x1c44477829511e2) (w 0x255234bc0230d2e 0x299c5c781350c9a 0x227c1e28bdf0946 0x24cc15f81f91a9e))) (q (q (w 0x128e3cf890b12fa 0x1bcc377864304a5 0x28f40ac887d0946 0x1a5c01182950f3e) (w 0x28c34b41598d8a 0x299c09a89a284a7 0x242c12983c517be 0x353c44f893310fa)) (q (w 0x25f430082bf03f2 0x25d4362897f0d2e 0x1a5c14f81590046 0xe2c506814a84a7) (w 0xf1450680128297 0x5a46c883390b0a 0x353c15f88d905f2 0x1adc2968a930296)))) (q (q (q (w 0x1a5c14a815904a6 0x52c5d089648297 0x299c5ef414b8046 0xfbc62d4159878a) (w 0x181c0378ab084a7 0x28e5d080a2852b 0x314c6de80d103a9 0x268c2f9827683ab)) (q (w 0xc2c18886710452 0xd1c0c7873b14b6 0x92417c8554853f 0x25fc355863d066e) (w 0x95409a8b33053e 0xf141e48bdf02b2 0x242c0518367071e 0x227c0fc80f703aa))) (q (q (w 0x21f46a78117057e 0x52c06584f31742 0x45e06588f08147 0x207a051c0a30296) (w 0x28a0a5c5850a6a 0x16242d440a39742 0x21246be884a82b3 0x20b43a08d8b1b32)) (q (w 0x2a7c2f841d58d7a 0x2b74476429f8b6a 0xe3e29a8d52857f 0x23ba051c1530145) (w 0x32c6ab4117822e 0x1a3c29041538fb2 0x15563578a848947 0x180610e85390649))))) (q (q (q (w 0x1c4a326c57f0201 0x2adc29446718d5e 0x240b94697871e 0x1c4e2fe8dd48e23) (w 0x1e7e32c84371acd 0x63a40fc3731709 0x199200cc1930032 0x2126351824f0852)) (q (w 0x153a46cc21f018d 0x1f3626d82530f9a 0x1412499c3ad1439 0x1a4c2834a0d956a) (w 0x90c5d68af0943b 0xe1c1bd8308947b 0x177a184c2610422 0x151c0c98043008a))) (q (w 0xf8c1f28520808b 0x2484065891e8a8f 0x294e4a188ee8bbf 0x187c13685691579) (w 0x1aac1788bf9172a 0x4db 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,1031427681043259561),(2,1491011),(3,1135026966891560976),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,10330428900450345598981),(15,9150346227178059522133),(17,2072663),(19,130868728892618215167950853),(20,8043573137642443882629),(22,1044931881714360377),(23,8560262142083443769477),(25,98967322140813),(29,887312492832915590),(30,9298190447976543060101),(34,3992214526894900011516717763042348173910810631),(36,119860593524904),(43,70126220951332925597876358),(44,963883583378350223),(47,609138438975003871660595593416),(53,126034243265919892595023877),(56,8523301086195570884740),(57,4442283510989952532075843041722500),(66,262474421489161483201370275844),(70,1040449724912705683),(81,2072759),(88,12148007057),(89,1130525566757953671),(90,7637807826662960914582),(91,103366375317664),(94,54710128814497624928985140),(95,100616925159584),(101,16979255381),(103,130869245464505973024653331),(105,896324638145159302),(111,9076798002144061571207),(112,1031442525657964679),(113,7748447747163028619411),(117,15089819494548301324294),(118,1035949973911879854),(119,1324114369768120326),(120,1139532766213251156),(125,583944149899419076058556067327289436848148),(127,131407076188334),(128,139103120875736),(131,6235476935654773530676),(139,139102583947432),(145,626466878925328667387899576472),(150,954862087519273109),(153,1071984270166769830),(155,11342684313),(157,36573216159650315363590169),(164,129660504112334830194294803),(165,1108003719927685321),(166,103367511400510442348732423),(169,9335034403677772824780),(172,118211459940511),(173,20771297059784266967696001725559767062),(174,1040435979809603753),(187,963870386419859607),(189,11812569247),(190,9150233644879191466009),(192,1724207860542239893189139798081553),(193,981897982156111924),(194,19608222523853548101918147478410174484),(196,16712007895),(197,129659360333134167904780296),(204,959366237774930077),(213,11363739317949035880468),(214,9150287705672744869909),(216,118211795853513),(217,19608019637851744244579809760379093014),(218,1139528367697461300),(219,609136625549358419929361334407),(224,31133049957871486172020743),(225,16980295848),(227,9076622340864584392851),(229,837758051981418645),(231,16778977439),(234,215084378760917514850870832839092858961940),(242,84628312538155611974737940),(243,126035018231857714196570165),(244,389300641935232441916208542080267184160785),(245,16779010231),(246,16980082848),(248,423330872712768308349770304171725834862612),(249,886472666990899008051553533990),(257,7449862207),(259,2454463747326404766710301112606740),(261,1139547610292068540),(262,88521356574736),(264,12617851039),(265,8560329705972452130985),(269,16979927199),(272,10330901836137660358676),(273,1044962122512392367),(274,1540295950055694403),(275,981897982156275784),(280,1315079681447600132),(281,1315106069726666756),(291,139103523217576),(296,1324087980348203014),(297,107598382910852910686052425),(299,762659319474357768217977626628),(304,1376313),(309,1035927981732978822),(310,9187514501979400757429),(316,933438225492907838470896410649),(320,8744783615018199654548),(321,37480611392548597034950684),(322,16980418751),(326,12483674284),(328,36573843357952170841579545),(330,2454463750045971352009702375587857),(332,136904567357609),(333,1121495274603986996),(335,609138438938101360918879723692),(338,1031434827734524040),(342,84628017358723585962909721),(346,1139548161188864222),(347,981899631557943408),(348,126941269622481847775969294),(349,1121515616441270326),(350,139104731390142),(351,900812294114713609),(352,8560320678431896707232),(353,8191178623676855869590),(362,7822320286348798533641),(365,9076622340864584360083),(366,12483698833),(371,11400340052877007552520),(372,126457259958377),(375,262470492295739760873408970758),(381,9335160511064610136211),(382,100067639189659),(384,84627500849874128328622087),(385,13134590746619634556964),(386,1076464776828543126),(387,102762089250996398223433765),(388,12148006969),(399,69218419579299602711494788),(400,8376927353406708660923319938703415),(401,11437260579666835849238),(402,14497276064),(405,11437841605041729232918),(407,103369909891609126480044117),(409,114362699481241),(410,104465886920854),(414,1107989974220185750),(423,108202919607636519910301769),(424,32040297616812779986280454),(426,124826092160020613624643610),(430,14497210528),(432,16980476077),(433,130307430326444),(434,122060086567113),(436,9224480048821309071494),(439,131407076245671),(443,104465752653981),(444,125908779966665),(448,136904499298328),(449,16980435151),(450,139103590269085),(455,118211393167520),(457,136354408792184),(458,70126147101307335890870441),(459,8818584116408255832198),(460,118210990170247),(465,9150557926048433504280),(467,12819202207),(475,103366375243921),(476,999893686014959766),(477,100617059303574),(480,905324141154082951),(481,20770911641999851425840591751111409681),(483,571997214891512034342143697031),(491,767580554918506202195061628953),(493,139100904914972),(494,1040435979809603719),(495,16913375373),(496,108311694327940),(497,109411205955716),(498,116008275722372),(499,124804368744580),(501,3991994021428548795083833653973933368633999390),(507,886400735609443500039659511887),(509,6641530511650326749316),(510,12819292332),(511,11953940565911115702276),(514,11275608094),(516,7969952820925856006277),(521,954875284611965060),(522,8412688192243150454984),(523,1026937276696404133),(524,574473094970082794893888102536),(533,12027736546106405347334),(535,8781695141206782714022),(540,11363464596172743024660),(542,963883583378350214),(543,1035941177416278150),(544,1035945575462789254),(545,122060086550729),(548,126035128804232467466305562),(552,125908377215124),(553,1764723158218520291320311362822164),(559,851279296895164548),(565,684608721716158485),(566,9150296695277598482455),(567,14698561690),(568,15053020595190753755202),(570,112709740839044),(572,113809252466820),(574,120406322233476),(575,100616858050710),(577,99135754496000829826842632),(578,119687567270473414545522717),(579,9150125550796318367829),(580,703177750449056501326776868884),(582,126941195970631135958433804),(591,108203214755541699263078479),(592,16980435133),(593,9076820523440800456902),(596,138554371514557),(597,126941269766614630185615374),(599,14295883929),(602,702645112270397461),(611,126035128835749417312296977),(631,1126021967331434643),(632,981902380739747986),(634,64381941411478205394632756),(638,2535581006341135292618279110483997),(644,8449581680390569533588),(648,960734561463297070718536327172),(649,959350843269759088),(650,1540282755446259734),(653,232759024105024499357919133704),(655,122608969900183),(657,999917878962077846),(660,118211393167510),(663,125908511531209),(664,619044377067098614631819894934),(670,12282405030),(675,74357129233564148096352388),(679,12618036868861838114889),(682,139104194642135),(683,9335079440773625290952),(684,37783433354946641343717405),(685,138548666638360),(686,623991905946860888497117528197),(688,972894630990553221),(692,1107989424464371881),(695,1117019159479001161),(698,1032496398927426845150341120055),(702,1384605),(705,120411020066975),(713,120410818732189),(719,824256594182348823),(729,1866192158127677661704168086339601),(731,137455665397950),(733,102762421355449467036540948),(734,1117018059967373385),(739,126457260343401),(740,3969998171224803875597914686909062012364570628),(748,126458736918671),(749,8560320698774204096645),(750,108203030288100962167349295),(751,1139528367697477686),(754,999917327528419478),(757,118761551470739),(759,12617851040),(768,1761433),(778,139102583947348),(785,15385327713541937750117),(786,74357498236005667501695111),(787,1139527265299365918),(790,267426484283635825972804730953),(791,8523413684433733386406),(792,881501566824508218592654163972),(793,609138438605956388100018323558),(798,136904567087273),(804,138554371768524),(805,138554371768492),(806,139102919524567),(807,138554371571884),(811,1648379043718479918),(814,1695919),(815,131407076245678),(816,591802740230241978953385951254),(817,136903425425432),(818,2393581855892118372951245313064985),(822,118761551274131),(824,118211594494150),(831,15385134061506068627506),(843,84632740405331364879212564),(863,1121531562515169449),(866,16980582613),(869,124826203092707527279206455),(870,9335097462319832473769),(877,126459139006569),(879,14027448510),(880,1135044006637437030),(886,16711753897),(888,124824616379946375282081811),(894,15973728446),(895,1062975419631083653),(898,933438225492907840120163852313),(899,9297969744653545283605),(900,1751936540138848260),(901,2810165),(902,1769950938648330244),(903,1787965337157812228),(904,6715326495144419672197),(905,99136086636478846428848196),(906,1823994134176776196),(907,1842008532686258180),(908,13134568226422340083780),(909,1022563257273840241868556894227),(910,15503646895),(911,693272718202672635502240440345),(912,3547445),(913,84931392511760914035556374),(914,21763099804354644795244548),(915,1117012568382251128),(916,136905708314793),(917,3481873),(918,16980336828),(919,1751958533056086060),(920,14295892121),(921,14352044320389790793794),(922,7969961813278951940243),(923,999917878425231520),(927,3514649),(928,3547417),(929,8523301086195570999432),(930,3416349),(931,1866192158128120523177374324523020),(932,3547421),(933,1126035162209697998),(934,3547423),(935,36573843357957120254713887),(936,37782842856461103320588318),(938,1319612968828518444),(939,14698586266),(942,76170886956408317247062180),(944,14499618272979467206722),(945,139104999997649),(946,1783483730447679532),(947,14020088505352482938909),(948,1819512527466643500),(949,1842030525603495980),(950,8560329682331811233928),(951,124826092304153396034289690),(953,2531609),(954,309521886043722871594081992733),(957,103371385721188871769309206),(958,7674638256168252850185),(961,3547447),(962,15089733919008555704326),(963,756690509506453525),(964,2679079),(965,9297920205609078169724),(966,118761551708181),(967,12617964804669589348377),(968,262474119257666047147497807878),(969,905316443633033328),(970,8449626716386238996644),(971,29961965646353279914391515904291907012083186728964),(972,1135006070264963124),(974,127008291610825),(975,1044962122311327951),(976,70126147164364328548991125),(977,1393950400484699774318308261039289876105895956),(980,3481929),(981,15827774833589406449672),(983,1040435979809554582),(984,905316444572688532),(985,65804006608978724842772776996427079746),(986,80273342496875),(987,92368775725188),(988,1026900988382969956),(989,900800198816596040),(990,954843394345042004),(991,1134987379439861884),(993,3514711),(994,3449173),(996,1112516666678870180),(998,267426484357436314166170918985),(1001,2810167),(1003,80273342496880),(1004,981902380337037398),(1005,74659729681894429093699748),(1006,846776247426293908),(1007,16980361399),(1008,623991905946996016830192525476),(1009,1044937379474096264),(1010,137455464071340),(1011,819735405523927094),(1012,1035908187637710950),(1013,13134568226422339477509),(1014,684627416702812184),(1015,810728206269186100),(1016,657604719426961424),(1017,1035926878462746676),(1019,2109586025132282222282367259844616),(1020,3449189),(1021,3481957),(1024,3383655),(1026,3449191),(1027,3481959),(1032,569517707998579924663146971289),(1034,136903761657940),(1035,120410953269398),(1038,2109568691251464602314677927723016),(1039,93091900341310668878880793),(1040,1117012568181407864),(1043,138004749852849),(1044,14430101705),(1047,8560329705973257527462),(1048,70126220757662196286144644),(1049,2072749),(1050,14966947975),(1051,3416445),(1052,139104999997644),(1053,900819989153259574),(1054,16711999704),(1057,1044961022799651021),(1058,1035911485299957784),(1059,9076694401208206639236),(1060,31435871731103500307996679),(1062,959377233696596121),(1065,1126036811477139662),(1066,299617156655933670535884644372),(1077,1022570210552941656464167460886),(1078,1040457421494231173),(1082,1139537164461859022),(1083,1031423831812767891),(1090,1035941177416278159),(1095,36573474445607390108893204),(1100,1031424932129742981),(1110,1117003217701371920),(1113,1139538264443166921),(1114,1139529467276435661),(1115,711649014467035166),(1125,124825649627337670324174870),(1126,3166850113202627106908418604445470220431294481),(1127,139105000145118),(1128,1035913684323213340),(1129,122058073063596),(1130,124825059254940277282226198),(1131,9150490364358582894712),(1132,936845489248256136),(1133,14942159953224739758086),(1134,959367338091946117),(1135,12282380438),(1136,810740851860480021),(1137,299617156656046268773577433113),(1141,900805695502098460),(1148,881501563393400308432514744324),(1153,14430150789),(1154,959366238378991749),(1158,8043730788922128744582),(1159,74357461157846294518292615),(1164,5756068766866458976280),(1165,1026919679208005684),(1176,1026920778719633462),(1177,968374537145278614),(1178,8412616104406569263134),(1179,4990042282019735149658621567631494),(1180,125357748330601),(1181,120411020066971),(1182,1135032458745421929),(1183,13959954591),(1184,12618117933655130808342),(1185,16711999657),(1186,84629271876933286239608852),(1188,1026906485068472348),(1190,1116972980930379896),(1192,1139536064547561682),(1198,13134590742770001485897),(1206,1032472521277227706945060118553),(1213,32039670540121858879045636),(1218,12618104421206980812825),(1219,74357498236005667501957255),(1223,13208364209366677250121),(1224,1107986125593870486),(1229,1126030763625996460),(1231,74961592134362615101194385),(1233,299617156655902133792211673110),(1237,1035927977974374454),(1238,12617964804669790674951),(1239,12618104422856248696854),(1240,1564844),(1241,3416421),(1242,11363577188362450542617),(1243,972895731106570438),(1244,3383639),(1245,2810185),(1246,3383607),(1247,2393477854722759352341153754300436),(1248,292179541232660548004851425302),(1249,30225580658762184805892100),(1250,8560329680133324923046),(1251,99135754586070623149301765),(1252,15973728467),(1253,65892360838755939798630540),(1254,127005741015164),(1255,2393557092255444856382902600122388),(1256,19608019699756604890786126845876289553),(1257,1540282755446104086),(1258,93091014604860055328292869),(1259,93696104730989123407880214),(1260,93694961032856553415680031),(1261,2072812),(1262,16979927200),(1263,999917878962176150),(1264,972895731106177177),(1265,8296352310013454361379438493581316),(1266,12617964806318856790047),(1267,7969952822025367494789),(1268,93089501971846011145134105),(1269,138549270642718),(1270,12618104422856248205331),(1271,119305065267224),(1272,2072764),(1273,12544240880419607224340),(1274,16711483416),(1275,136350247354398),(1276,1866130252360779871084523250941964),(1277,2072757),(1278,1544781406935744532),(1279,32704912723338460771323661121564106354854406963204),(1280,118211795656857),(1281,1769631),(1282,118210990489783),(1283,16711999689),(1284,9298285048310816276510),(1285,2941271),(1286,8449590689239293116622),(1287,119860794826885),(1288,107598235323379625314820132),(1289,14966947952),(1290,3416405),(1291,8707894651363880632489),(1292,11363739315200122454036),(1293,74357498236005668642955430),(1294,118761551454356),(1295,12618036865012607426579),(1296,2109620692288900960889202582781972),(1297,972894631594926281),(1298,118761148981408),(1299,138554371571901),(1300,118210990096519),(1301,7379400274594278998037),(1302,12483698857),(1303,972894631259349140),(1304,689132664120836148),(1305,262470492037476332793191841836),(1306,2040023),(1307,16711876791),(1308,117110606307475),(1309,109962438058089),(1310,8560320691626036068485),(1311,11812462745),(1312,855787294636105873),(1313,3088693),(1314,9076798003793396162710),(1315,104465887019158),(1316,1040447525889581191),(1317,10671538318),(1318,18777454991821119596703364190488895496),(1319,1107989974219931795),(1320,1040435979809628329),(1321,136904701542484),(1322,124807321936022),(1323,609136625549358428175966994566),(1324,105015844151461),(1325,3416373),(1326,309510702520548154450635014173),(1327,2924885),(1328,120410818641989),(1329,1026904286045216792),(1330,74357461319993474833260710),(1332,3514709),(1333,2040040),(1334,107603732844937204911063108),(1335,1040457421158686884),(1336,255043456596755788029891911700),(1337,139102919516314),(1338,1531270607113969684),(1339,2040024),(1340,1040442026653720711),(1341,9076874571033704063154),(1342,3121509),(1343,1031441424804364421),(1344,1108007568553976006),(1345,841892317396752661897848201236),(1347,11363464596172743024676),(1348,1031427681043259565),(1349,9298203974172413624516),(1350,9298226493818341236872),(1351,9297978755151536250903),(1352,1031424932129874068),(1353,14430150852),(1354,12581147876616525348872),(1355,9335097462319832735908),(1356,93696104730989123407880230),(1357,9335160511064878760114),(1358,2072807),(1360,574474002033391393988452622470),(1361,1026935627428962436),(1362,16845750444),(1363,215426352397754669868924583958),(1364,3514697),(1365,1302685),(1366,9076640358012275703958),(1367,810733700538114069),(1368,299617156655915644590825308168),(1369,1026930674592751688),(1370,1031444175731146949),(1372,28412966823206172338888711),(1373,1130525565012910257),(1374,103366375415972),(1375,100617059377302),(1376,1040433780048076967),(1377,6936818032816711508108),(1378,11363577185613537116185),(1379,84629271876933285769805832),(1380,12685058222),(1381,954829648503144521),(1382,8560320698774472466596),(1383,2924873),(1384,9224371949235441213587),(1385,819741999438700567),(1386,99517749108884),(1387,93090424309049696622772249),(1388,2695449),(1389,12618104422856248451091),(1392,1076480171736342663),(1394,227806659927695028712764522516),(1395,227806659927586938473215590408),(1396,1324087980348203017),(1399,299599625423736802445373915156),(1400,8560320698775009263749),(1401,12618104419006816870422),(1402,2109568691251538389290972765929480),(1403,7379409246058533036055),(1404,1031443076219043973),(1405,762635447248203977815497285682),(1406,819738703185780789),(1407,972865490711134341),(1408,12819341493),(1409,1108007568553975958),(1410,118761685426323),(1411,2454463747325261064074681383067668),(1412,16712007833),(1414,1906761922446046244282941273456660),(1415,972895731307806868),(1416,135254829695135),(1417,113260906135695),(1418,116011228913830),(1419,104465752653969),(1420,26296424220610443178385433),(1421,12544348967910376710164),(1422,12544348967910376710169),(1423,12618036865013211799574),(1424,12617777297),(1425,16711852215),(1426,102767992528879749689917460),(1427,99136086640974748803276808),(1428,12544348966810663755796),(1429,2150128559605231334346751075393563),(1431,16712122581),(1432,1121523316177813670),(1433,963857191877664901),(1434,118211594469526),(1435,12752101536),(1436,1076464775821787280),(1437,819754098429468729),(1439,1108007566876008598),(1440,1108005919353659590),(1441,972895730301067411),(1443,16778977463),(1444,35666780080896418227863572),(1445,103915996954748),(1446,12685000861),(1447,137455463809183),(1448,2393581855892524277896355246293014),(1449,1026924081684324520),(1450,11812585629),(1451,2109568691251538281200733216997384),(1452,1107994922022486151),(1453,74960337616136971368841336),(1455,7933005268139679883414),(1456,299612925046751739997726367766),(1457,107598567378292548068548676),(1458,1761439),(1459,972869339471618183),(1460,12581210930860203229206),(1461,31133234447846165530722324),(1462,846776247694762153),(1463,100617126412445),(1464,118761014763680),(1465,9150485859658302169097),(1466,711652309847171095),(1468,972895730971967647),(1469,4989943235028163120981304092057673),(1470,136904701681880),(1471,138550545686580),(1472,12752126105),(1473,12617769105),(1476,130304745775264),(1477,9076843046387409543207),(1479,125908377288905),(1482,12282380454),(1483,1035945576267300947),(1484,963880278937100359),(1485,9076843046387410083975),(1486,1035928531757236384),(1487,1135026966690889852),(1489,9150287690829337960533),(1490,1071983718196297894),(1491,124807187701924),(1492,1044962122311188646),(1494,124806717800596),(1495,959376134184804486),(1498,986407080079966358),(1499,118761685827734),(1501,819742001116930071),(1503,1031423832416747653),(1504,1108016912255041711),(1506,1107986125795221654),(1507,12148088992),(1508,1040435979809628310),(1509,118761685926038),(1510,963870386419851397),(1511,13208332683068834390054),(1512,12282405014),(1513,7969952817076222886035),(1515,954848893111279751),(1517,4990002658265853808802149428289685),(1518,14496825439),(1519,16980091054),(1520,12544348966810663952413),(1521,1135011022027219100),(1523,1108016362969030822),(1525,7969930299079092404295),(1526,103366241173637),(1527,1130533264211607716),(1529,9298185943824139460677),(1531,118757524668552),(1532,16712007863),(1533,14315051745353585434628),(1534,68915708509049480019157140),(1536,102762421323924269040902169),(1537,1032498818955718821412696924228),(1539,126033652947595385855451156),(1540,16711868629),(1542,14647012062339038109700),(1543,137455463161951),(1544,1116994974048518160),(1546,93696104730989123407650835),(1547,8560104498502420471974),(1548,139103120842942),(1551,136352260620318),(1552,1866192152083048680728461419159572),(1554,16980304031),(1555,15973466271),(1556,972895731106570441),(1557,117108257226888),(1558,1139548160719118527),(1559,53199119357155448965939336),(1560,16779034807),(1561,1044962120431952038),(1562,88521222373392),(1563,767558489956262898957153460249),(1564,107599010140684363347304516),(1565,136353804632183),(1566,118211795820692),(1567,1126030763626258622),(1568,9150553421901131186296),(1570,7969898751338826875015),(1571,103366375415956),(1573,108203214755541699262603271),(1574,6896281739058667973788143892611076),(1576,103915996545052),(1579,299617156655915644590825324552),(1580,1603340298196131908),(1581,13134568226422474448964),(1583,1076487319165960304),(1584,107598235323386772811522116),(1585,7969898763983680381063),(1587,118211795779732),(1590,16779231391),(1591,76170185763930494244798588),(1592,9076798002144061317270),(1593,767558489734897463723427094553),(1594,8043748802220925706372),(1596,7969961829224622252167),(1599,7708197100478522779962659396091940),(1601,127005875388585),(1602,100617461145637),(1603,4990022473165680938130737479221394),(1604,9076870068535266361542),(1605,2941239),(1606,138000857333908),(1609,119860593524848),(1610,999917878961823879),(1611,7969952822025031950483),(1614,118211661054084),(1615,7564011834922329342097),(1616,53198639737299335484866695),(1617,7895918079571503816727),(1618,12544348966810663755801),(1621,767558491468895913001336619015),(1622,28317776302989068642133190450579977017154502541316),(1625,981886983952621719),(1626,16711868569),(1627,118761685901513),(1628,1035950524204638342),(1630,7969898762884168753285),(1631,16912810105),(1632,105015508467860),(1634,16711606425),(1635,124808865546388),(1636,2039961),(1639,14020088505352483135548),(1641,99135754586077220420763656),(1644,941365585241481360),(1645,125355600846953),(1646,108203214796074095909396553),(1647,1531289300422533140),(1648,103367622112502831582208031),(1649,972865490711117959),(1650,13134550211474074664996),(1653,126455112474729),(1655,12617965728),(1657,30830043577577798159613956),(1658,103366576545937),(1659,810731503327289365),(1660,3088695),(1661,12618036868861838139414),(1662,119860794826887),(1664,12618036868861838041110),(1666,100617461932180),(1667,2072733),(1668,99136086640974748803342353),(1669,16711999717),(1673,12282282134),(1676,31133566480230643780583444),(1678,138549740380273),(1679,99136086640974748669124625),(1680,2040021),(1681,9224480049372071608498),(1682,14899871901),(1683,118761551708293),(1684,14899937433),(1685,84626873647068672082255894),(1690,1071983720276615337),(1694,810733705034899477),(1696,1139545960554815687),(1697,70126147164367078200475797),(1698,93696104730988573517668377),(1700,15973605566),(1703,12282306717),(1706,232759024658426834214059188244),(1707,981901280825409620),(1708,93090424327065744601137181),(1709,8523395679932774531204),(1710,16980476061),(1713,1040435979809603750),(1714,591805464962424588981524570308),(1715,1071984270166999238),(1716,136905708339413),(1717,1040457421293019305),(1720,959366236768223379),(1723,13872496543862660440089),(1727,125906632220841),(1728,16040902799),(1729,1130538758682566816),(1731,84626873538978432130621448),(1732,1265578023664287800),(1733,299617156655915644590825324564),(1735,1107989974488637606),(1737,2040009),(1738,1693419987324559413),(1740,711654505246302225),(1741,1107986125593895081),(1742,16980304062),(1743,116010624778388),(1745,7822122094977765023765),(1746,954848886466486293),(1748,124825944802264998271008806),(1749,14430109849),(1750,8560329705974398263431),(1754,1031441426750709908),(1756,8560320698774741164228),(1757,117111478493317),(1759,11437373172956055117849),(1760,963883583378350217),(1761,972865490711109768),(1762,84626873547985631385362440),(1763,16711983273),(1764,84626873547985631519580168),(1765,84627943571747290721992712),(1766,117108257128581),(1768,93391585839274183843061782),(1771,124825059254940277282226201),(1774,16711999701),(1776,135802303979684),(1778,1135026966892191868),(1781,12282364064),(1782,127005875413161),(1784,16979968157),(1785,12148088989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216416a80f51499 0x2fc46c889d03f2 0x1b7c13782711a9e 0x360432f86c104d2) (w 0x15dc46986fd050e 0x2e5419c8b7b00b6 0x331443d84450d56 0xebc21085f90baa)) (q (w 0x16dc33086f884d3 0x9b448482690d1a 0x175422286ab075e 0x10844b385f90b62) (w 0x232c607851484d3 0x9a44b7426d9372 0x2d3c346833884d3 0x4d40a088bb077e))) (q (q (w 0x331443d86ab04d2 0x8645a683ce84d3 0x9c6068817484df 0x9a430fca5312d1) (w 0x114e172845284d3 0x242a330cac90fb9 0x161c2aa4a4d8046 0x127c20f844e8aab)) (q (w 0x294e32085d0893f 0x1a8412784250bc1 0x132c3d588088bc3 0x299e256843e8f57) (w 0x1e3a4ebc34313ad 0x1bb43db470b8e16 0x2a7e2c38b02950b 0x299c55bc20f16f1)))) (q (q (q (w 0x299e292852102e6 0x1bf256ec57f0b4d 0x10fc53384b7075e 0x29b2533c5870d5e) (w 0x29b64f983670cf2 0x2b7e35485370a41 0x2b8e1788ac90629 0xf941f1858715bd)) (q (w 0x30943ef817295bf 0x14ac38187bf0a72 0x2b7c4a685870a42 0x1f7e1f283e30d5e) (w 0xf4c1e7829d11a5 0x31b41da820f0d1a 0x2b7e352817502f2 0x2bae35283af167d))) (q (q (w 0x209e1e98827079d 0x1fc41e1c0f70785 0x7e410c821f002a 0x209e41386fc8fe3) (w 0x1fa4319894304cd 0x1e0c6a242678d4a 0x2c7c3db87d5020e 0xed437a88b704ce)) (q (w 0x1fc4413839d0766 0x364c53587bb0be6 0x11d423c83e30f6a 0x136c3f381470d46) (w 0x99e3528b2f0f7a 0x15f43f78b190029 0x51c3f887b7178e 0x2cbc3de84db0fce))))) (q (q (q (q (w 0x18ce3528c6d116e 0x89c376860f14ad 0x16dc429839d0c66 0x1a941f183e704ce) (w 0x8c3df87031042 0x11d423c87df0fb2 0x208456f8aeb08fa 0x1f6401187bf0e06)) (q (w 0x11f423a84790fbe 0x2a1441042278fda 0x1f6401187bf0e06 0x11f423a84790fbe) (w 0xfbc2b887a284cf 0xd9c1f3c6370c06 0x15f42f787b9002a 0x1fc407e87b70e52))) (q (q (w 0x1ef413387bb09b6 0x1c0c41086a5165e 0x89c2c788b70282 0x1f6401187bf0fda) (w 0x11f423a84790fbe 0x1fbc5e387b6802b 0x1ef426d87f1002a 0x1c0c41086a5165e)) (q (w 0x89c2c788b70282 0x99c3dd80230f7e 0x11e43ef87d90fda 0x2084664847d08ea) (w 0x1f6401187bf0e06 0x11f423a84790fbe 0x89e1da8a40802b 0x37a133c5430a19)))) (q (q (q (w 0x15fc06f44758b0a 0x1a542b1801288f3 0x26a223ec5b5086e 0x1f4c19145638046) (w 0x183e12d82748bdf 0x18b2319cdb91515 0x2e52316c6750ce6 0x19ce1788bd100b6)) (q (w 0xae23d1c7031301 0x3400a42b9900a 0x33f400987b59926 0x1c2c4da47b989a2) (w 0xdcc52e470b89b6 0x26cc50884f68f77 0x27143ee47bd942a 0x12cc06147d3862a))) (q (q (w 0x1f9e10a87dd8192 0x51c54387730325 0x1fb616b8b4c8fd3 0x19c12787230325) (w 0x264417b828c8fe3 0x286409f8dd090a7 0x295a45bc0f5068e 0x16d441746258c4a)) (q (w 0x1f8c17b815c9323 0xdcc18849c584ba 0x13a464b4a1181ea 0x295e2bf8a449483) (w 0x2a3208cc11904cd 0x102c37f846909a2 0xb06160839484cf 0x19de33b867d0ab1)))))) (q (q (q (q (q (w 0x19dc3dd86750ee9 0xe2c5134675868e 0x31d4216800c8cef 0x1fbc17d8ac08dff) (w 0x36b435986cd14ca 0x23943f985b510da 0x145217dc5f31236 0x51c4dc8dd71716)) (q (w 0x1dd6206850c8d9b 0x21b626984cf0305 0x2ea52ec651184d 0x2ce437c42cb8596) (w 0x5840ab87ee94cb 0x245c6048a4c8fdf 0x29ac51a81b494d7 0x1bfc29341b5922e))) (q (q (w 0x5b40b385468a4f 0x2409441679ab6 0x29ae1fd850682db 0x21b445881ff10a1) (w 0x7e42d385ad0b12 0x7fc40e486d8c9a 0x32dc0c1481d8996 0x244c2fe829a950b)) (q (w 0x2a2e2fa8c5a8537 0x41a546ca351229 0x241c47289110536 0x2a344858909122a) (w 0x24542a089150a92 0xa6c53b89148537 0x6be0d781f48537 0xede5b787ed076d)))) (q (q (q (w 0x1fb648386071225 0xb2a297c91b0a5e 0x19c38742cb897e 0x8fc3ca44bf80da) (w 0x13343ce81828f2b 0x2a3620f82ee9223 0x12b44e4c9c9136d 0x312c6554adf8962)) (q (w 0x245417d8a4c95db 0x2a1217dc6d9036a 0x293429a864d1166 0x1abc14282bc9167) (w 0xad635782b4850b 0x22ce459861911c9 0xcc634983310a55 0x1bba43ac58710e9))) (q (q (w 0x4fc6c580f707b6 0x1a741a28ab71162 0x2404438886d0ec6 0x242429a80a30c02) (w 0xbec526868b09ca 0x1b640da89151166 0x32dc5b8818287b7 0x293429a864d0432)) (q (w 0x34f458388b08ec7 0x6c42688909156e 0x1a7429a886d05f6 0x21c40518901068a) (w 0x6d448a8a4d0c02 0x60a0dac7630db2 0x14d432681b51852 0x2920dac3db149a))))) (q (q (q (q (w 0x137454640a58552 0x4dc44942fb89be 0x67c299813087b7 0x240078161032e) (w 0x1d8e5268798832f 0xa6c0cb8a4d16fd 0x8741ed81bf00ee 0xbe40b4833a832f)) (q (w 0x240c3f743db8d6e 0x14cc2728bca8f33 0x1ae414d45338f32 0x5b6007816c8f33) (w 0x34e28280d30ac9 0x2b0a055c0ab0189 0x159616b82dd169a 0x1fbe0fc852d0649))) (q (q (w 0x2d5c0728cd90a19 0x106c438890700de 0x214642884c1095a 0x60c436c6d50e95) (w 0x87c42884d11222 0x169c09a85a3095a 0x14b45e585871502 0x14bc357853309ca)) (q (w 0x319a297c7ef0536 0x1b3c46744118822 0x1fbe16380ba8a67 0xd601a84970825) (w 0xfbc31b871913e5 0x5ca209c9b3142a 0x161c2908bb709da 0xafc0c844978d5e)))) (q (q (q (w 0x21f407a889e857f 0x23fa38cc90b0a43 0x10d44c348518dda 0xd5c62348b38d6a) (w 0xd5c06e8bc886af 0x3445e440d781ae 0x1a541ad835f188e 0xbc42da86b501ae)) (q (w 0x17341558abc81af 0x16d4131828d0482 0xbc416d426381ae 0xc6216dc6b504c6) (w 0xaae12085cd0556 0xb6c1558bc10519 0x1ad406b82630bd2 0x2efa06bc2f10b6a))) (q (q (w 0x98e12185db0f42 0x16d435a8265036d 0x20c43db41b785e2 0x16d413180d7036e) (w 0x2bc41f041b785e2 0xf8c12182638b9e 0x16d42f485e704ca 0xb6e35a81b701ae)) (q (w 0x90c1abc0150fad 0x14042e7426384c6 0xff434a82410556 0x20bc02e833f0dea) (w 0xbc42da826304ca 0xb6c35a81b701ae 0x35c30688fa81af 0xaae2758a9a836f))))))) (q (q (q (q (q (q (w 0x90c006840f14a5 0xb6c1ed87de85b7 0xbc42da86b50556 0x10dc21d80d70bc6) (w 0x347447e42db836e 0xb6c06b860d0c12 0xeb40ba41b7836e 0x1ad46b18b590676)) (q (w 0x183447742db85e2 0x71c423435f81ae 0x23c20e3c2f11132 0x182447e43db8002) (w 0x18342f983db0c1a 0x6de1af81b701ae 0x28e46b183ab1591 0x178c0e382f105b6))) (q (q (w 0x35e0db86b501ae 0x35c423e840d0a15 0x2ebc20883e302d2 0x6dc06b843b09ca) (w 0xa7a06bc2f10d6a 0xdec56481b79782 0xbc435a8c4715aa 0x1b5c31741c781ae)) (q (w 0xb6e35a890e853f 0xd7e1fe8ac91511 0x17c417883dd1782 0x35c2da86b504ca) (w 0x15546168d9c87b7 0x161c29943dd8d9e 0x2f245e2835e8823 0xe1c0db447d8d6a)))) (q (q (q (w 0xd5c5f6837b1592 0x71c1ed847d01a2 0x35e06b82f10d6a 0x486087812106ad) (w 0x6de43d80cb10f9 0xfec285868b1861 0x16842cd8cb303b6 0xcc122849b0512)) (q (w 0x154455a85d108be 0x35c0af817102d6 0x182c5988d6b0022 0x9942da86b50bda) (w 0x71e1328d128067 0x91634a86f5067d 0xce1ab8033038d 0x363a19fc7a312f9))) (q (q (w 0xcc322828d07fa 0x16d435a85f10cb6 0xce1ab801104ca 0xa321edcab50b95) (w 0x29bc1118239155a 0x1eea111c6b50c1a 0x1740e3445f89b6 0x23f2019c3570066)) (q (w 0x447741c79476 0x11f60e388fd11e2 0x14064b880cb12fd 0x10d421d8b7d08f9) (w 0x23ba23ec3570066 0x1a4c28245e381fa 0x1ad423e8ab5108e 0x2ad411140338066))))) (q (q (q (q (w 0x173411c821288fb 0x88c122849505ee 0x34d430685b50d6a 0x25bc69e8b248447) (w 0x11f42788222848b 0x99421d805d0066 0x2962019c3570022 0x1e24077422385ee)) (q (w 0x3d46c342658856 0xd8632383608857 0x84e34486d70425 0x90c18a82f50029) (w 0x1abc54f447d8636 0xc9c077832889e3 0x320c2c380ec81df 0x3b635b8d9b075e))) (q (q (w 0x4022f3c3471b95 0xbfc05e41018b02 0x17c61c38b6c817b 0x28f2304c6a315b5) (w 0x14fc511462f824e 0x7ae36a81ea8c8f 0x11e23c4c16f1265 0x165456f447989d6)) (q (w 0xd7e1d5835e89d7 0x334a1d5c69f07ed 0x1acc0b343f78c0a 0x1e8e2ca89c882cf) (w 0x99214fc689053d 0x27bc1d142658096 0x1c7e1a0871e8747 0x1ef2229c34108a5)))) (q (q (q (w 0x8542b247b787de 0x81e34d82068acb 0xc82332c69f0cc9 0x1a8457643218d42) (w 0x99e04182668f7b 0x1fa23ebc06f1039 0x50c3f847df8682 0x1fc60fe88cc8fd3)) (q (w 0x1722220ca670881 0xd1c0ea4225844a 0x1162fb804483ab 0x265a2e4c69f13fd) (w 0x240ec9630bfe 0x17dc4c646bb8d76 0x2b0442245f7932e 0x305a417cd7f070e))) (q (q (w 0x29441d283fd145a 0xcbc68943a584ba 0x20c61d7825d02ba 0x211e279857d0261) (w 0x252420d8b6917c1 0x45449e891b0832 0x68409a884704ce 0x1a6c044819f1b86)) (q (w 0x17cc26d80cb09e6 0x45610e854b0002 0x13443278a271711 0xe401b84690ba6) (w 0x68400085f30196 0x2ea201bc54b043a 0xdc1ab8b6700ba 0x152c2f9819f1b86)))))) (q (q (q (q (q (w 0x33ac66d85b5043a 0x15a01bc001022a 0x336c2da85f302aa 0x239a01cc00119d6) (w 0x22443dd82e511be 0x23fc0cd810901aa 0x42622d85ac81ab 0x1e41ab80d50072)) (q (w 0x1aec26d80370102 0x454472821d0a96 0x3c02b40378196 0x4246e140398be6) (w 0x33ac2a5843506ae 0x16d401c40578002 0x466d8ceb01ae 0xd5c5b38ba88073))) (q (q (w 0x33ac2da80570072 0x152c00085f319b6 0x1b6c1e383568073 0x2243d882a51b86) (w 0x87401b8cbd0072 0xde00084f30a96 0xdc279857d0255 0x29e43f1837b0fa6)) (q (w 0x1ec15286db04be 0xe600085f306ae 0x7e407b857115c9 0x51c6f98bc71292) (w 0x24f436d83a51262 0x32c18f805794c6 0x1aec00085f309b6 0x1e601c800f006e)))) (q (q (q (w 0x17cc26d80cb00ad 0x265a02bc6bb0002 0x285458e8b250bf6 0x26ac4688ac70e76) (w 0x9dc55f882f04b2 0xc4c516828d00c6 0x8f46bf82a50be2 0x394068810f00ae)) (q (w 0x32c01c82f500f2 0xdc00085f309b6 0x20c15280568073 0x4b201cc0370072) (w 0xe401b84f30afa 0x18a42ba892680af 0x6ac48940798c56 0x20638186e71252))) (q (q (w 0x8cc159834b0ea9 0xa4c19380250652 0x4ec1728ac503e2 0x20448b892d028e) (w 0x285403c84fb09f2 0x136c065869b14b6 0x12941324079800a 0xca43c7894101ab)) (q (w 0x17ec0a382e51b7e 0x1a6c48b89a7125a 0x1dfc26d80cb0002 0x175c06a40d78f9e) (w 0x36fc194878f1282 0x24a4489814705ca 0x1dfc3e780d70e06 0x35626d80010d36))))) (q (q (q (q (w 0x222c49e85b900f1 0x296c06580010102 0x1e626d8a1509f2 0x20601c80370d76) (w 0x35e44580fd122d 0xdc06587070101 0x2f844cb40818072 0x353c12288d10bf6)) (q (w 0x32c00084f30fe6 0x36c5ca410989b6 0x1c412e88b307c6 0x17cc08485b51ad6) (w 0xdc01c8081142a 0x353c4a440718002 0x2384038893d1636 0x32c01b80390102))) (q (q (w 0xff2038ca150002 0x1b6c3a189c5046e 0x2040388083007a 0x15c00085f30196) (w 0x25042bb88d2807b 0x1a6c23f8135065e 0x2fc110827e80af 0x1b6c02b82d90472)) (q (w 0x17cc4708831108a 0x1cec01c80370002 0x1aec34d803d0f9e 0x15c06a855a80af) (w 0x1aec0658039007a 0x32fa01bc037088a 0x7d201bc0370196 0x8742a8403986b2)))) (q (q (q (w 0x3c0048032807b 0x11cc2da8d6b1542 0x181c4d3405788ee 0x84c3f2407192c6) (w 0x1ab42da85cb0c8a 0x71c49c82e90be6 0x20600080370d72 0x168a05fc70312bd)) (q (w 0x20424785a9007a 0x143c01b86b909e6 0x1c0c10e8886807b 0x40c07b87ed0582) (w 0x15c43818bbb111e 0x15c065807109e6 0x1ae40e3893905d2 0x143c00085f3006e))) (q (q (w 0x20601e858f0aee 0x33dc03c87cf19c1 0x1c0c09b8bc7118a 0x22e430388c480f3) (w 0x23ac10c807881ab 0xf42bb858f0102 0x17cc28780571076 0x24e435c81c70d76)) (q (w 0x32c01b807105d2 0xcac2f4403d8002 0xe5202bc6ad0dfa 0x1e64ec87ed1592) (w 0x324c36a86fb073a 0x284c02b86590cb6 0x33843ea87830e06 0x1aec2f984f3029e)))))))) (q (q (q (q (q (q (q (w 0x24e42da86b9038e 0xdc03882e90d5a 0x15e01e80010196 0x974550805d1a25) (w 0x16d428780819ad6 0x1bf436a8c5e81b7 0x163c38183b518da 0x36c41d805701aa)) (q (w 0x24e435c81c70be6 0xdc03882e90d5a 0x15e01e80010196 0x23ac0758137110d) (w 0x13ec2b6857108e2 0xc8c3bf8a1509ee 0x106c22385ed0496 0x136c34d89e5029a))) (q (q (w 0x24e42da81c70be6 0x257c35c82e90d5a 0x1c43818999128e 0x1e206dc0010196) (w 0x15ec06d87d50f06 0xa1c06a8bbb073a 0x1b543f28c6d0df6 0x1aec2f984f30aa6)) (q (w 0xba43568939038e 0x1c0c35c80570aee 0x4065803700e2 0x17bc4f24079863a) (w 0x106c12580d51776 0x359c2f4839d076a 0x1e464986590dfa 0x16d435d85f3063a)))) (q (q (q (w 0xf417486ad1272 0x1c438180570aee 0xf601b80010196 0x143c01e80811075) (w 0x16d435c81c70be6 0xdc00082e91272 0x15e1d682da807b 0x2adc2c48a0f02cd)) (q (w 0x259a03cc79d0a6a 0xc2a040c9750196 0xcda06dc2e50682 0xdcc4f440eb87fa) (w 0xd341a583268213 0x16d43058a1a821f 0x2640ed41158d66 0x1abc2c380de8257))) (q (q (w 0x28ac26d8ae48277 0x53643c81bf0ae2 0x53448381f9178d 0x136c2be889b0f76) (w 0xafa0a6c0cb12c6 0x8c47f416781ca 0x25cc01e89808357 0x1de20dfc5430a72)) (q (w 0x87c05b418b8316 0x347c496836710ce 0x1c845548ac5061e 0x34643ff87fd0cfa) (w 0x64205bc0fd19ca 0x76e0378d1f15b2 0x88626d89fd163d 0x222c0a38bf91259))))) (q (q (q (q (w 0x1722119c9811612 0x25b411787cf1006 0x51c0a28185016e 0x10844a7888b01ae) (w 0x2f4083869f0b62 0xd9c66488ff1342 0x258c47f8bf30422 0x28dc49640b7931a)) (q (w 0x1504664888b028e 0x265c4d380b712e6 0x17cc30d86110c2e 0x2de4c088ff0466) (w 0x2a3c0a08cc51115 0x2de4c080b71192 0x1f2449682291589 0x2fcc30b863d0e52))) (q (q (w 0x285407e84fb07d2 0x1f543e781070e42 0x136c4d08b1f0bfa 0x222c47f86e112c6) (w 0x2dc4b98cc910a2 0x2de69089a71302 0x2da05ec0fd13e5 0xd4c33f40b7946a)) (q (w 0x1c2417580cd182a 0xa5c47c87530e5e 0x16c46728c5b0042 0x39422840cd9366) (w 0x2dc4d4803d12e6 0x90c6cf41079302 0x29043df8baf13ce 0x186447f4145880e)))) (q (q (q (w 0x101c29f8469030b 0xf44b983791bca 0x1bf2108c0b71352 0x51448b89d7073a) (w 0x359465c8739137a 0x18c22e8053158e 0x41c1bc8de50422 0x51c34f85d5080e)) (q (w 0x26a401e89730a7e 0x1af2083c981016e 0x8462fb814584f2 0x1a7c2ea841b020e) (w 0x260405b89a9068a 0x1a7c2ea8210820f 0x84605b89a9068a 0x169c0fc878d1b15))) (q (q (w 0x2dc4d4834509ce 0x14fc0a38de50b02 0x17542fb803d12e6 0x8ce05b89a90d3e) (w 0x18c23183e90199 0x20946c58c571346 0xd1435e882d0f06 0x90c10c88aa8487)) (q (w 0x269c2ee85a503f2 0x14fc0a3894f1342 0x26342d8803d12e6 0x1af441188011092) (w 0xd1434f85d50bee 0x90e11980b71352 0x21400d8021158d 0x16c42e185bf0c72)))))) (q (q (q (q (q (w 0x20944d9882d0e82 0x861a2869f0d7a 0x18c56380e50a19 0x268401083e908c6) (w 0x1d0401e89730a7e 0x18241198211105a 0x26e40a3851709c2 0x17542fb86bd1046)) (q (w 0x90c2bb83450d3e 0x269c4c680b71352 0x37940c284608043 0x41c010840706f2) (w 0x26a401e89730a7e 0x9da010c981016e 0x41e11e8d7f145a 0x6160df811b17ed))) (q (q (w 0x84605b803d1351 0x1a8c214815116a1 0x29946c182e08467 0xebc1e983cf053a) (w 0x17ac3c58c2a8487 0x26a41088973037e 0x2af20dfc8ff016e 0x55c3df42459696)) (q (w 0x47c0df426582c2 0x1efa08fca011302 0x6e20c2c78b030a 0x277c1ac81cd0abe) (w 0x6140ab80e30e6a 0x25cc108898113c2 0x14e46cf831b023e 0x47c4b982111302)))) (q (q (q (w 0x13b429c8bca81c7 0x38c11d82650f7e 0x47c4b982111302 0x1dc29c819c81c7) (w 0x8444c080e302c2 0x26a2071c11f12e6 0x8444c080e3196a 0xbba071c11f12e6)) (q (w 0x67a0abc4dd09be 0x9943c5821d0a72 0x2604071811b0216 0x38e08f89730422) (w 0x46e27f815709f1 0x47e0b0853b1889 0x183a0abc0e311fd 0x61655f87bf009e))) (q (q (w 0x25ea0ceca7d0605 0xfbc27f89f30916 0x8641c48bfc8373 0x73612e876c837f) (w 0x1d8425f848308a9 0x99632b880d101e 0xa6a133c73317f5 0x2bcc19342798e06)) (q (w 0xa5e35189bd1372 0x174a13cc2791225 0x50428a429b8922 0x15f41db82428583) (w 0x174411f86208487 0x10b407642db8b96 0x3b65a38a050d1a 0x1e6448a80a316fd))))) (q (q (q (q (w 0xbbe08684f485c3 0x14e4484803d1215 0xc7e3cc89150a86 0x115a195c5551499) (w 0x4fc458432f80da 0xc060a183008697 0x2cec130819705dd 0x65e1708799122a)) (q (w 0x16b4177c48f0a19 0x60c01e8909032e 0xc942c0858b1216 0x2cec10e831f1a52) (w 0x60e1708799122a 0x65e03781ff18ad 0x244c3cc87631229 0xd3623d886c863f))) (q (q (w 0x7ec4848d3d1b15 0x309443888b10a5e 0xb84480869d0c02 0x6d43f6831f0306) (w 0x1e6448a8279122e 0xcac1648df11126 0xc7c13c89171b3a 0x6d61a588708307)) (q (w 0x245a164c325063d 0x4fc4588279184a 0x2404164853910e2 0x9e618f818305c2) (w 0x240410e820f0369 0x60e0c1827905c2 0x23c20dac4b91109 0x54a13cc98113ba)))) (q (q (q (w 0x54e5b88101144a 0xd7424881010fb1 0xb264ed853f0b5a 0x9e64be870304f1) (w 0x60a170c5811a51 0x1c64577431f9592 0x7e41b3838b0306 0x87443e813f0432)) (q (w 0x248413c820f117a 0xcfc13cc9f10146 0x3c62c080f0864b 0xcae2c0858b0fb1) (w 0x237412281130309 0x6166bf8a2d1522 0xc4c5a582c50df9 0xc8c2bb82e3073a))) (q (q (w 0x51c1258dd70652 0x91641687831046 0x18344b18705132d 0x1a6c12281070c32) (w 0x8f4071888b068a 0x222c34d83450d7a 0x21da122c02301c6 0x9fc02887bf0226)) (q (w 0x9142f9862f020e 0x8c11e8d7f145a 0x198451c8c6e848b 0x80443343239592) (w 0x1f8c031808718ae 0x143c010433f8c26 0xd2e01180e31116 0x265c1a5853d1259))))))) (q (q (q (q (q (q (w 0x614496434b8046 0x616011823d048a 0x138438787b304c9 0x146450f84a7138e) (w 0x26e44658aa90a2a 0x2094411882b1366 0x212433286bd049a 0x14f44968147068a)) (q (w 0x20742108185131a 0x1a6c4cb834b12c6 0x38c445894f1342 0x183408340e38046) (w 0x99649e86bc848b 0x251439f882b030a 0x89c07288670402 0xd1434d8ac90cc2))) (q (q (w 0x66445581571116 0x91407141998046 0x97c12c8322844f 0x81c0cc88c8848b) (w 0x198407281251156 0xd141228227127a 0x55c4458ded125a 0x1b456341998046)) (q (w 0x314419f80f312c6 0x33cc00c81f90796 0x375c304839d0096 0x253c34d8b610a2a) (w 0x222c1a281470baa 0x16219fc9b902ae 0x84c14f84b90c26 0xecc32d8701059a)))) (q (q (q (w 0xb4c19f85770d5a 0x664143828b0562 0x99441688230e82 0x24f46f6892d068a) (w 0x1a6c2878245044e 0x16601181571116 0x1994210802112c5 0x92c4cb850f127a)) (q (w 0x8c0ab888b068a 0x860c2805901c6 0x24b412a825b0645 0x8c02c80e30042) (w 0x16634e8d888043 0x38e23c84750021 0x1bea0abc52d15b9 0x66635681858daa))) (q (q (w 0x84e5d38d430635 0x7c2113c35b0519 0x7c61a08dbf028e 0x9160728d050969) (w 0x9964c0821112e5 0xa2e50987371925 0x169c2d6857f056d 0x16441a6429f871e)) (q (w 0x21e4376886e8563 0x257c37688fa856f 0x1a5c36d80588647 0x1b3c2c38875056a) (w 0x8c4be834300b3 0x3f461e896e867f 0x8c4be833f01ca 0xac422186fe867f))))) (q (q (q (q (w 0x139435785870ce2 0x14d410c829e8697 0xfa43448a1686a7 0x1b6c0a584ff0e96) (w 0x215431a84d914d2 0x15c433a87bb0ef2 0xd4c453881f06e6 0xd2c4b780fd0b0e)) (q (w 0xb941a1869d0d5e 0x218a0a5c33f134e 0x15dc1a5c5ab09aa 0x2bbc43581f90402) (w 0x207c1b9877110aa 0xb941a1869d01ea 0x13445094359828e 0x229c10c85ad0b4e))) (q (q (w 0xdc4b7853f06b2 0xcfc4d3814b12fa 0x26944af899311f6 0x10444be414b8646) (w 0x336a19fc6ad0046 0x292464a8d8b022a 0x125c09a80f503f6 0x19c45db88a7118a)) (q (w 0xd4c03c85870a6a 0xd0c34e831d0862 0x8642d3407982fe 0x7e4100834a822b) (w 0x207c3bc873f1a56 0x14fc1a18115114e 0x2bbc1b988a68697 0x16b407281f90432)))) (q (q (q (w 0x284c26884010a1a 0xf44b7853f0696 0x269c03c897d028e 0x257c19189a5067e) (w 0xdc4b740798296 0x52e29a853f12fa 0xc9c08782b30505 0x152c17042838652)) (q (w 0x2dc4145433f910e 0x8742a5833f0517 0x1e64af8079110e 0x32f439a811f06ad) (w 0x2f4c6718356867f 0xdc4b78a31109a 0x152c65e833f12fa 0x4ea19fc183043a))) (q (q (w 0x12d42b88ae509b2 0x229c0fd813f068a 0x24ec3ab434b910e 0xf44b7828b8516) (w 0x26944af829f12fa 0x3944e7429f8646 0x1004221850d0aee 0x284c1b28c9286a7)) (q (w 0x1394273897d06a6 0x7e41a2869d09b2 0xd4e10788c5027e 0x81c1d481990db5) (w 0x4ec237897d0396 0x2e3c1ab801101ca 0x284c2f583650a0e 0x83c4628219114e)))))) (q (q (q (q (q (w 0x60c1a9864713ce 0x72e19f8887068a 0x1b6c675824b020d 0x125c33e843118e6) (w 0x1a7418e834b1652 0x221c46288a7068a 0x17cc01b897d096a 0xf741a28058820f)) (q (w 0x28544de8107134e 0x362c0c7873b0e72 0x25bc01b84b512fa 0x83c462813f0396) (w 0x1a7414f81f90432 0xcfc44383450306 0xc8c4d2895f00f2 0x257c19189a50296))) (q (q (w 0xee01d8b0e806f 0x204202cc6730305 0xd5c17c808d09da 0x14ec08f8b5f15fe) (w 0xe9436d407982c6 0x66a046c5f319b6 0x41e2a28c630a26 0xa944b7808d0001)) (q (w 0x61788793120a 0x2360b8816906ad 0x96c1ab82f9148d 0x18c208fc3af066a) (w 0x6446d8a410eb2 0x7ec1038183008a 0x200433688a70522 0x209441187411366)))) (q (q (q (w 0x1b6c2d886bd105a 0x57428489931312 0x251c17c80dd01a2 0xf44b7853f0d36) (w 0x4d4076897d075e 0x141a00cc8fb023e 0x11601e896f0a7e 0x81c52882a50db5)) (q (w 0x3946a788a707f6 0x1e4c12d8b15008a 0xebc0bf801906ae 0x23ec08f80ed12fa) (w 0x5ac0b283568033 0x23ec08f8019118a 0x25bc29f828a8033 0x5bc4be8045807a))) (q (q (w 0x83c02240dd841e 0x16246388788808b 0x1144be85350d6e 0x184c0e6404581ba) (w 0x229c36d829081bb 0x295429f85610f2a 0x41d7896f0306 0x3b44be8b33007a)) (q (w 0x20c02288c501ba 0x5fc47d80190016 0xd5a00cc929134a 0x25bc0838dbb02aa) (w 0xf0403c897d007a 0x19cc1ab4045843a 0x28e4358856880f3 0x269401e896f00f2))))) (q (q (q (q (w 0x376076897c80f3 0x406e407980f2 0xd1c0c180790016 0x114443801904c2) (w 0x26944af80371252 0x2abc6d140018646 0x1a644bb40198306 0xf444e40378d36)) (q (w 0x13c19a4045913e 0x295c37f405180a2 0x1adc29a81691686 0x37629f8a2e80f3) (w 0x2604132802111fd 0x3b601182788043 0x32083ccc510f5 0x16040cc400d881e))) (q (q (w 0x52e1348952823f 0x1e8a0aec6390b81 0x16b20b4c659086e 0x250c473416b89a6) (w 0x72e4a189f48337 0x1a9c103c2190485 0x321437442698336 0x29a43fd883f0b8a)) (q (w 0x15c43168c010f8e 0x2cbc47688ef07de 0x224447686370c06 0x342c3538a0711e6) (w 0x9a40e589430336 0x23bc1f388ec8337 0x22441b98a0711e6 0x66c0c18ddd0032)))) (q (q (q (w 0x250c68581cb04d2 0x2274065889e8337 0x9e651a88f084d3 0x250c0cd80b70046) (w 0x23ea0cdc94311f6 0x52c4b2428b9286 0xbd408983188297 0x18dc1b98c7e853f)) (q (w 0xca43a8830a854b 0x1a8c3c087791b7e 0x145218cc2e5028e 0x119a0a8c1510846) (w 0x4ce232813315c2 0x18dc2b8862d0ab1 0x19646a4433f8c06 0xd4e2ab85ac8697))) (q (q (w 0x2c5a01dc03b0305 0x60a1accb211602 0xfbc4774315862a 0x283c017435b91da) (w 0xdee0a38ca2805f 0x13442668cfd1219 0x13c02d81328717 0x4c00887b4809f)) (q (w 0x4ce10b816a80b7 0x23ca0b5c6250a45 0x5aa1cac8fb0c06 0x14dc478416b8946) (w 0x23ca1d2c943107a 0x213a1d4cd0b1286 0x2d4c0728cf503b6 0x23ec4488389037e))))))))) (q (q (q (q (q (q (q (q (w 0x1b042f9826107de 0x342c4a183a90d4e 0x66c0e581470306 0x20f42a4894311da) (w 0x250c41e854111de 0x250c40a883c837f 0xafc05888ae83b7 0x2b943e581fb0e82)) (q (w 0x136c07b8571194a 0x66c0a381bf03b6 0x2dc13085490396 0x60c6858943048e) (w 0x28d44a188f1107a 0x6fe008890c8163 0x76e011894311e1 0x276c29986410655))) (q (q (w 0x20f429b81da848f 0xafe1a089be83b7 0xcae477870b11e1 0x22321d4c94311fd) (w 0x4fc0378c35041a 0x6560fc818f032a 0xd040c7877301b5 0x3d41738108841b)) (q (w 0xede2c0805a85cf 0x4ce09985a706ba 0x18446b4814d12a5 0xd04172817f0d4e) (w 0xe940a38a070162 0x281c476819b0396 0x36fc0f289ae829b 0x1dfc39d87cf0632)))) (q (q (q (w 0x23cc47b841301f6 0xd0418e800511de 0xe542f181470d46 0xe940e5819b1a16) (w 0x2c66ee814d0162 0xdcc0a6c1fb0419 0xbfc00c889d1176 0xea44a180b08033)) (q (w 0x114a058c28b03b6 0x12c42d1419b873a 0xe2a0e5c74b0dee 0xde45c7846909d2) (w 0x1aa45a041db880e 0xe5659b88528517 0x4d435583ad0776 0xe965388b6b11ce))) (q (q (w 0x169c268857f0091 0x1261c785350b5a 0x60a1a6c6af0699 0x1cbc28843898712) (w 0x9341ad83f10ef2 0xdc4553822101f6 0x136c10880fd06d6 0x23a447781170656)) (q (w 0x1a8422288f704c2 0x23c4210814705ca 0xcae1ac81828443 0x22443c385710749) (w 0x32c43788ff1556 0x2c447a820f1992 0xd6c69088ee86b7 0x3dc2d9427984f2))))) (q (q (q (q (w 0x15242d3435b89b6 0x163c13c88ed041e 0xda61b4840884f3 0xddc1ac81671981) (w 0x90c47382210306 0x285458e88910432 0x14643ea87cf0e82 0x50434f842109b6)) (q (w 0x153429b886f11e2 0x23d413088ed0d86 0x23bc13c88af0162 0x59e6c986a51a42) (w 0x59c47f8a35022d 0xe1c18941179a42 0x1d6412b41678482 0x322c63942218e2a))) (q (q (w 0x906350824d0bba 0x2882121c5f51871 0x46a12bc3f9045e 0x26da13cc67919ba) (w 0xd6635785951a82 0x14142c88ab506c5 0xd644ed85331066 0x8c47886af09ca)) (q (w 0x70e61281c286b3 0x6421b1cbed0305 0x3472036c06d01f2 0x341c68e43778146) (w 0x34721c7c11711fa 0x6aa0e1c8af0386 0x2c1a0d5c8f10e06 0xddc47343a58d3a)))) (q (q (q (w 0x23f413081fb074a 0xdde1c78891022e 0x28ec43787870386 0x161c2d380490a72) (w 0x45c47e803d11e2 0x14b40d54049871e 0x124477811711fa 0x70e1ac8d1c8357)) (q (w 0x23f402488ef0356 0x28140b54049822e 0x71c67585350862 0x161c35783770be6) (w 0x23f401e878711e2 0x21bc202838f022e 0x23f20b5c049043a 0x5ac47781170386))) (q (q (w 0x1a6c0a081968357 0x14fc47888ed1476 0x5ac47781ab0a5a 0x101410f886f109e) (w 0x23f41308049043a 0x4fc0cb4049822e 0x12447d41178d3a 0x19e42dd8ad68093)) (q (w 0x285441687210cf6 0x60a0b5c0fd104a 0x15c46104125824a 0x69e0d38354832f) (w 0x36aa0d5c2f50305 0x186447e41c389d6 0x8d611a8182838f 0x60a130c3130305)))))) (q (q (q (q (q (w 0xcf40c142f5862e 0xc5e1c381828627 0x4a218dc31b0305 0xbfc097412985fe) (w 0x4c617f8130825f 0x60a085c10b0305 0x49c0c141138226 0x8ee11d8182824f)) (q (w 0xe6a178c2f10305 0xbcc0c1433d85fe 0x8f611e818285e7 0xbf2124c2ff0491) (w 0x2f440c142fd85fe 0xd6656a818286ab 0x60a1bbcb5b0305 0x2eb40c14387974e))) (q (q (w 0xe6e17f8be2871f 0x60a1d4cc030305 0x17ac0c143bb988e 0xf1e4fd81828783) (w 0x4b21eecbaf0305 0x37840c1412d85fe 0x10165ce818287cf 0x34f2204c5690305)) (q (w 0x27340c1440f85fe 0xe00181828833 0x60a211cbc70305 0x176c0c1442d8fb6) (w 0x111e2f88182886f 0x60a091c2ff0245 0xbfc1fd43098612 0x116e33b818287f7)))) (q (q (q (w 0x60a22ecae30305 0x28e40c144659482 0x11be17f8a6a88cf 0x35a1afc35f0305) (w 0x98c0c140d785fe 0x486090818284c7 0x60a0b6c2ff02d9 0x29fc0c142ff88fa)) (q (w 0x11f6646818288eb 0x60a010c0210305 0x84c0c14245848a 0xa7e14f81828427) (w 0x27520b3c1670305 0x2b5a0c1c3f914ea 0x7400d84fb0cfa 0x11fe192897e87f3))) (q (q (w 0x1fba241c61f12e1 0xb946ac41ef83de 0x128e037842a8917 0xc2a253c50303b9) (w 0x12d61b383910a42 0x1ef466e81b90b7d 0x1dfc40187fb14d2 0x12d460387770ef2)) (q (w 0x16c412b86ef06ce 0x1a840bf897907de 0x95e2fe834105ca 0x25f412b824712e9) (w 0x1b0c2a489550d9e 0x259407e80b112ee 0x1ca44784247965e 0x222212bc6a512ea))))) (q (q (q (q (w 0x141a15bc445056e 0x37429f882109ce 0x348406e839306ca 0x12e626687b8896b) (w 0x16ac25c879d0699 0x1a3c284434d8b0e 0x11a402983dd04c6 0x173a232c46508c2)) (q (w 0x37c2a344cd871e 0x1394481850701a2 0x14b427885870d5e 0x26a425086f281bf) (w 0x13ae08e8af889ab 0x11840b6802b07c5 0x76c22884e90716 0x76e1bc8b8f080e))) (q (q (w 0x11140008d270029 0x5629a84e518f2 0x5600a81b100f1 0x4a03ccd2707f5) (w 0x4a4294852301a6 0x14d43408d2707f6 0x149a069c1b109ca 0x14d4071817314ae)) (q (w 0x14a45da80108253 0x4a2008c4330a6a 0x6c400a84e50d5e 0x15fc0698a44802b) (w 0xf0406885290026 0x3e0d88535001e 0x139429a8d2706ad 0x3e00780150732)))) (q (q (q (w 0x42009c0e306ad 0x43428283e102c2 0x6c427285351b76 0x44435780128023) (w 0x14d4008800f0ac2 0x14d428381b109ca 0x3b4241400f89ca 0xb941a183288023)) (q (w 0x5606582108027 0x121a022c0451151 0x34e4ce89a50c06 0x35ac0e686591b81) (w 0x17cc2fe89951a6a 0x262c4d288fd003e 0x1114287899d01a6 0x237a00fc03d1256))) (q (q (w 0x304461740d385f2 0x23f2071c28910ca 0x37aa094c853157e 0x1adc0948cef053a) (w 0x2a0a094c21d02c6 0x25fa0b0ca5b142a 0x7e00f892b0252 0x29a44208ccf09f1)) (q (w 0x13f2094c7790e42 0x25fa0b1c5fd0b62 0x2f3457f41739992 0x73619281728363) (w 0x2f2108c9b10df9 0x124432740bd92f6 0x2b4c1bd89208513 0x13a427381be86f7))))))) (q (q (q (q (q (q (w 0xe2e0a3820c837f 0x25fa1ccc11305e9 0x26c437c43e18046 0x63c125872287c7) (w 0x143401588d68867 0x1412228c53f080e 0x14fc203845109d2 0x12e40e3846488a3)) (q (w 0x1186203853f06f2 0xde425c81c708d1 0x71e22884070a7e 0x10fa1bcc4b90b45) (w 0x1aa429b828b08f2 0x275a145c0b108f6 0x60a023ca99008e 0xc1c3db4105820a))) (q (q (w 0x4041bc4183942a 0x2862183c5350b0e 0xa0a21fcd951486 0x215441681fb0f06) (w 0xd146ca843f074a 0xe92141c2e5027e 0xf92228c3450bf6 0x5b434284e906d2)) (q (w 0x208445a80dd0c8e 0x2a745ef81010cba 0x27c429f8d07078e 0x5fc6c986cf0a02) (w 0x406065832481bb 0x37618380ed01b9 0x21ec2a5821d02a5 0x21f410e82c882a7)))) (q (q (q (w 0x54e08081530046 0x364c1d142b7856e 0xc1c0a982b7043a 0x5ca06ec0dd088a) (w 0x1c420a9c0cb0202 0x1a9412342b78016 0x2bbc586897e848f 0x7e41a083670d8a)) (q (w 0xb26107831d06f6 0xb34169c2d30091 0xe744de83290496 0xa340c782bf0e72) (w 0x82c32186d31876 0xb24105c6f30dde 0x161425e84bb06f6 0xd04172831d0aee))) (q (q (w 0xb261ae820f03f2 0xd04172831d0415 0xb3461d84328417 0xf141e48bdf0d8a) (w 0xb9418e837b0416 0x82e10781f90682 0x240c166c3fb0a45 0x12cc25884ad0416)) (q (w 0x86425782c90b46 0x20e2105c0e506ba 0x37410584150d16 0xf1415e420b88e6) (w 0x141c342868b0dde 0xf82105c35d0416 0x3b410585410a5a 0x25fa105c20b0a5a))))) (q (q (q (q (w 0xb3215ec9611a02 0x4542d18507095a 0x161448184e50a5a 0x12bc105802310fa) (w 0xb2630080ec8417 0x18d40dc8d5d081d 0xfbc5458105008e 0x2204443887f073a)) (q (w 0x12741c182851832 0x37443c83430d3a 0x6dc2c2887b1106 0x1c843c1820b0592) (w 0x20944d98a15105a 0x11e34e83430d7a 0x21a42078a6d0915 0x181c44342cd87de))) (q (q (w 0x3741648879008e 0xb2651a8888808f 0xc1e023820b036e 0x5ca14cc2990091) (w 0x11c18386010046 0x14040118256808f 0xec405a43078416 0x86c02440b5870a)) (q (w 0xc1a1b4c8c70653 0x28d44c54307850a 0xc1e10583070102 0xc044bd895d1349) (w 0x26cc39f810509f6 0x1dfc3c08a5b142a 0x3f44ce8341093a 0xe743508c3707de)))) (q (q (q (w 0xda41c18c19132a 0x14044b889610b0a 0xd0410582e501ba 0x91a082c307008e) (w 0x16da183c0cb146a 0x2c641ce86cf0b16 0x341c4b28269008e 0x4141058307146a)) (q (w 0xca445d4369808e 0x82c082830706d2 0x82c3134105808e 0x341c6d243298092) (w 0x1814194828306d3 0x414023869d0db2 0xa0a194c20b12d6 0x1b646838da51596))) (q (q (w 0x25ac08280470d3a 0x2d444e43838416 0x21640c8842b026a 0x21541b38b8305aa) (w 0x20b43a08369041e 0x22ec4b786071aee 0x37419489670706 0x1a741a0820b05ca)) (q (w 0x40205ac105008e 0xca608280b5050a 0xa5642582951189 0x26cc2df83010371) (w 0x5ac1178741142a 0x1af421f882d104a 0x230c45f893507de 0xda607e869d0682)))))) (q (q (q (q (q (w 0x60c62c8c610179 0x28541f7816b045e 0xda205ec8251366 0x12740238329184a) (w 0x41405a810101ba 0x60e142893882d7 0x41405a810101ba 0x7e426785a8850b)) (q (w 0xa0c08b83a510c2 0x3f42c2816b050a 0xd0436c80b50202 0x2d6082869d008e) (w 0x37405a8d071135 0x8045c1885682d7 0x22e4172885506ce 0x3f434e895b0506))) (q (q (w 0x82c4a986d9008e 0x5ac05a80dd020a 0x270c2428c4c8507 0x1041fc8139181a) (w 0x5ac1418ab11346 0x20941498721142a 0x1af442a843f105a 0x1274172831d000a)) (q (w 0x4144ad869d0682 0x37405a895301fa 0x4040c180470416 0x82c08280b512a6) (w 0xad449c404181ba 0x32c4aa86cf0b0e 0x17cc0c4404781ba 0x2d40238960816b)))) (q (q (q (w 0x11e06e80cb12aa 0x14b43268a0d1271 0x2d6011895509ca 0x2d605a86c512c1) (w 0x37405a804712a5 0xbf415540478082 0x22dc06a40b594e6 0x3574114821b11d6)) (q (w 0x2d402d8641152e 0x24e417485b50d66 0x17cc02080dd063a 0x181c30088870092) (w 0x40400840b5808e 0x4602385ff016a 0x24e205ac02312f9 0x1804296864d0246))) (q (q (w 0x3743038011016a 0x2652008c0470082 0x444d285fd153a 0x25ba05aca35008e) (w 0x2040db8603060e 0x17cc2de8b090d8a 0x11e05a8011008e 0x3740588dc70b8d)) (q (w 0x4405a83e1008e 0x161c4d88c188023 0x3694207887a808f 0x2d60788d568103) (w 0x14b4326812312a1 0x3b402080f189ca 0x8c362897e81db 0x3b602080f101da))))) (q (q (q (q (w 0x262a078c361008d 0x4fc15a87d707de 0x269443289f712e2 0x15fc14586d112c2) (w 0x37410f80f100b6 0x4161a080110082 0x11c26a84a11711 0x10408286d910ea)) (q (w 0x11e1648a3501da 0xd9c1c8848b10d1 0xa0407289f2820b 0xb342df86790432) (w 0x18d4320887f07de 0x20944d98a150de6 0x1c8443d810510f2 0x37407686bd105a))) (q (q (w 0x48e1a180110d3a 0x48c09cc72d00b5 0x1c84020887b020a 0xd0c07686bd105a) (w 0x4e2082c0110d3a 0x4144da83670082 0xd0c35e882d0e42 0x3c402380110d3a)) (q (w 0x4407880b48023 0x460768041008e 0x32c080824712fd 0x18540768011036e) (w 0x7b2008c0ed0022 0x1852023c011043a 0x2d6008860102a6 0xb74283810d00e5)))) (q (q (q (w 0x135c052805b037e 0xd4c2d684eb116a 0xe445ef80b50a86 0x4410e804706fe) (w 0x22e2008c0dd0082 0xd1434e83a5052a 0x4600883c68083 0x25b4562849f0179)) (q (w 0x2aa4390882507de 0x20b43c187bd1056 0x208c40082e50b62 0x10c02583f6808f) (w 0x1ce0b9887c8087 0x2532052c39f13b1 0x2d6024807d00ea 0x12205ec2390091))) (q (q (w 0x97402440038006 0x3c62fc825281bb 0x4062f483970bd9 0x41648f803d1241) (w 0x2482091c4310ce1 0x12209cc0110146 0x9fc02441538476 0x5ce1c4831a82d7)) (q (w 0x1220c1c6af0309 0x1dc0244185846a 0x62630b804880ef 0x1220dbc25f0091) (w 0x82e4d881ed888e 0xc6c02482351361 0x8d611e80488437 0x42e08581ab05e9)))))))) (q (q (q (q (q (q (w 0x12211cc2750091 0x1a3418a423b84b2 0x91e35f8048847b 0x94e10e84230091) (w 0x262a12cca2d0091 0x1024024425d838e 0x9d6211840484bf 0x16da09bc1370091)) (q (w 0x9ec024427f904e 0x70e29c81c284f7 0xa062fe86071329 0x216c432803d10b1) (w 0x96e12d80488507 0xa166a28cf91aed 0x3c2145c20f127d 0x1540f741b98372))) (q (q (w 0x7be011813880ab 0xeaa149cb1d0029 0x1a1c19842958bea 0xad634e89d68557) (w 0x2dc2158c6af0561 0x14d41a642c98a7e 0x4e34e8012859b 0x1042183c5f90f99)) (q (w 0x93c11943158d5e 0x93e1ec82668467 0x4ca122c46b0489 0x1ab40804133842e) (w 0x60e4d881828203 0xe92133c6a10fd1 0x3f40f84329868a 0x76e29f81da83e3)))) (q (q (q (w 0x8f218cc3410631 0x89e3468359044e 0x542fc84db02b5 0xb64024415b87de) (w 0x8de11b804885b3 0x12216fc2df0091 0x186402443318c1a 0xd4e3098048869b)) (q (w 0x122139c2730091 0x2240244087810e 0x1fe03f80488113 0x12203ec07d0091) (w 0x1ec024407580ea 0x95612a804880f7 0x12211fc23f0091 0x9dc02440838106))) (q (q (w 0x12613e804884ef 0x173a066c6a10199 0xd661a3827d846a 0x2f9a1b0c0dd0bd9) (w 0x1ad41b043698d62 0x161c2208a8086c3 0x14b400784e50d5e 0xe0e0a3815a86ff)) (q (w 0x36221c2c3470041 0x1b467943918d36 0xc32025c04b0842 0xe5e07c81910036) (w 0x2e7c2cc86df0b51 0x268467980850902 0x8144a783971302 0xe7c46482650b26))))) (q (q (q (q (w 0xe5c38a89a10ed2 0x1a6c6bb882d0e42 0xe744a78981070a 0x101c1a6875c840b) (w 0x263404289630902 0xa3c1158cf30096 0x9944c089a1129e 0x8145b0428f8452)) (q (w 0x1c844e98397051e 0x27b428b84e1105a 0x35dc41189b90a2a 0x26041c283910d36) (w 0x253c386875b04a2 0x26e44e9839713da 0x35dc41687211046 0x26041c283910d36))) (q (q (w 0x2632102c0f51156 0x258c4d38db502ba 0x26044d08421010a 0xc340728cf304ca) (w 0x136428a88251366 0x253c28b84e10cf2 0x26e44e9839713da 0x35dc41687211046)) (q (w 0x26041c283910d36 0x21540878ae882bb 0xa3c10287690322 0x14543c189a102ba) (w 0x1d6c38a851709c2 0xe5c4f6894f0e1a 0x1c8441189b913a6 0xe4434d8d77105a)))) (q (q (q (w 0xff2087c981070a 0x57613d8d63046e 0x8161f485d117e5 0x94629584590a49) (w 0x5c4fc867d0e8d 0x220200bc01b003a 0x157200ec0b11992 0xb02147c23f0816)) (q (w 0xe164b0897f0842 0xc9a1c8c0dd1729 0xd8441d432799be 0x15dc16086cd0836) (w 0x1ab41458d2501aa 0x3564dc82e90be6 0x8c05fc0bf12c5 0x14fc2068a9312aa))) (q (q (w 0x231415688ea8747 0x1de439f828b01aa 0x37407540d58ee2 0xc3441d82e30d6a) (w 0x15c41d40eb9432 0x13a454381bd07ca 0x142c1b3837d0d26 0x3ac07281d703ba)) (q (w 0x35450888a70432 0xf7c3228229047e 0x173c421827d06b2 0x8c2da89a70b96) (w 0x181c4be8993110e 0x2a4c23b83a30bfe 0x17cc29f8543081a 0x6f632d8b4c80af)))))) (q (q (q (q (q (w 0x1a1410c81dd00be 0x39407a850b1152 0x150c4448a9308e6 0x8d42e5864107be) (w 0x17cc20685b50b9e 0x17e2a0853f00ae 0x2dcc0ebc2df0191 0x63c0c881f900c6)) (q (w 0x51c18687790e7e 0x1743d7418f85ca 0xd661b083fd087a 0x24ac1a0805f031d) (w 0x2a4c4bf847306b2 0xf7c42185431112 0x173c11a82290c8a 0x16d42e586410a7e))) (q (q (w 0x15c2a0840d0be6 0x14fc02b89610ade 0x19441f140578a82 0x74c1ea405f869e) (w 0x284418888a906ce 0x2f6c52a41d381ca 0xd040bd892b07fa 0x17c405872103a6)) (q (w 0x22244bf86eb1352 0x16bc34886890d06 0x21945b98b2683a7 0x202416f8aa90623) (w 0x331c05e805f03a6 0x174c34186890b5e 0x15c23b847307b6 0x265421085431112)))) (q (q (q (w 0x25842068a9312fe 0x150424c89a50a7e 0x21945b987aa869f 0x108416c82df00be) (w 0x16bc344868312c2 0x5044fb83d486fb 0x2dcc10084cb16ae 0x27415488a910ca)) (q (w 0x3941be81d3013e 0x150c4448057198e 0x1034549897f0842 0x12644d2853f12c2) (w 0xd0449541d38a82 0x7fc10c8b6f15ea 0x21940508b730996 0xaa60bd88c712c2))) (q (q (w 0xaa410f89b107a5 0x2f40bd88c70282 0x74c2e882db04e6 0x10842a1888900ae) (w 0x1034549897f132a 0x12644d2853f12c2 0x29520bdc34f0a82 0x50449588c7075a)) (q (w 0x8042658b57028e 0x22a41fd886516e6 0x2584444809f013a 0x2582018c03101ca) (w 0xa2c463409d8622 0x16a42bb8385013f 0x2aa43e1809d043e 0x331c018805f1012))))) (q (q (q (q (w 0x17445f786830b5e 0x124c4d2817b0452 0x150c44480570932 0x2a4c4bf89950842) (w 0x150429f8961081a 0xe6c16383ca8063 0x142c088828b0176 0x1d4320835709d2)) (q (w 0x324062849b00fa 0x11cc10f82df09a6 0x1944108405f881a 0x50416088cb0aee) (w 0xa2a0bdc9b90842 0x4d446541d38922 0x166c61383b90ca2 0x231c1d381d30936))) (q (q (w 0x2654210817b13ee 0x166c341874a83a7 0x2f424d85d117de 0x2743d281d30c8a) (w 0x25844ca842108e6 0x2b403a88d883a7 0x44c16980a106ae 0x59c23a831f0712)) (q (w 0x17443488387071e 0x103424d8031046a 0x1c9c24981d28063 0x222402b84770062) (w 0x1034549897f0a86 0xc62a089a50a7e 0x2743d2817b013d 0x27e4b089950842)))) (q (q (q (w 0xd5c27481130a15 0x17c064807d00ea 0x191404f821f05be 0xc4248864107be) (w 0x25fc02b853f134a 0x150c444840d1526 0x159405540318a82 0x163c236851a80bf)) (q (w 0x134062409f8aee 0x2dcc3ef404d8192 0x272c0ee805f06ce 0x22a427483e50432) (w 0x63c07280f50a16 0x8fc1ac892b0682 0x19041ef86450452 0xf6c421827d0b9e))) (w 0x25fc29f84730662 0x150c444840d1526 0xc42da84770a82 0xbf)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,917576),(1,125906699345972),(2,1491011),(3,1135026966891560976),(6,1031444175261311109),(7,14430150857),(8,2072631),(9,11437526291494960676886),(10,8322211925),(11,1866192151478474986872263139205125),(12,4300262072179287339365259423195158),(14,16710942744),(15,9150274177279327805494),(16,1135024762164027444),(17,2072663),(19,130868728892618215167950853),(20,8043573137642443882629),(22,1044931881714360377),(23,8560271153680745021573),(24,8486533717532369068152),(25,571997517196726891597939228804),(26,116561655931021),(27,126458199482487),(28,67102393602643073474748558),(29,65289927318511755197464628),(30,8120885333),(32,4056873153308542351553406345355284),(33,99136381775375726545264647),(34,1117010369560412188),(35,513165417539338675368273972143869051445273),(36,127555161342088),(37,3122222758188621402444514524088356479430737938),(38,7674638256168252833927),(39,574474001738252496559116836999),(40,104465886683271),(42,113262516691087),(43,1031443625975324777),(44,12282028084),(45,14631420108),(47,8449586183989860696096),(53,126034243265919892595023877),(54,84627500849889521692753925),(56,1135017065582633065),(57,117655797940248),(58,9731907719),(59,10268778631),(60,534854480019513913832874614837),(61,13490004103),(62,9731907717),(63,10268778629),(64,954848893110493205),(65,13490004101),(66,262474421489161483201370275844),(67,13490069641),(68,13490135177),(70,118209782145156),(78,6653244428708837631189820144926745),(79,5030589739234120181931986420703240),(81,2072759),(82,93694961019345754533568543),(88,2040039),(89,1130525566757953671),(90,1116972981668618360),(91,16913473660),(94,15369347237),(95,138551887863880),(101,16979255381),(102,2556434541387787902933573609886845891108347881546213138438),(103,130869245464505973024653331),(105,12282151059),(106,420626560424397274863540734566943208939545),(107,9297843628468399939605),(109,11363464595622852763668),(110,15503646887),(111,1761493),(112,1031442525657964679),(113,614070551430912195864778702864),(117,51179963569565708631645017238470426644),(118,1139527813914091573),(119,6288274921542192701679705044205574),(120,13134568225872584286281),(125,583944149899419076058556067327289436848148),(127,131407076188334),(128,70126220951341722898841734),(130,963886880704634934),(131,1121512867729408024),(132,93091900048575593386844185),(133,90170222338100),(135,2810185197326431202906402916830061997943078918),(137,117107988783156),(138,14899937437),(139,299612924271848873463508049937),(140,117111142981785),(141,841831266642862133021270769670),(143,15503941822),(144,86321663098932),(145,127008023134409),(146,117108525670452),(147,117107988668468),(148,93394131737687874129592340),(149,6936754982421794078865),(150,954848893111279669),(151,7822104116319625445429),(152,7822122130718134927413),(153,14496800913),(155,1286297),(156,16980295766),(157,118761685926023),(162,2454463747326995202153690555670553),(164,129660504112334830194294803),(165,75264044950195159594098772),(166,148569429399759833485304578068),(168,12617996332615961337863),(169,11074052148),(171,120410953392288),(172,118211459940511),(173,3800484190580992712726),(174,70126220757667145430663301),(176,126033911278573611454472212),(177,309519165776233371479642120221),(179,125906028175412),(180,127008090284239),(181,127555161325704),(182,702645114753835061),(185,90170490781748),(187,963870386419859607),(189,1022590460097354222048049881113),(190,9150233644879191466009),(192,1724207860542239893189139798081553),(193,122060489285804),(194,11611185204),(196,16712016101),(197,93391585744695292663595016),(199,2765575552780615219451344281287256714871250964),(202,693295083957529309346967789588),(203,20770911592477112768255760069680111636),(204,127008492970174),(205,57729417890313586323169300),(206,14056927950305112137764),(211,1022575346974888866813080494109),(213,12013690932),(214,9150287705672744869909),(215,67103463518288104782012558),(216,65289890285396626838331525),(217,19608019637851744244579809760379093014),(218,126457260597391),(219,15503515783),(220,484618584835427695060126949140759440310276),(222,131407143215261),(223,117112150016204),(224,31133049957871486172020743),(225,14430101657),(227,1117018615965098104),(229,1126035162209698008),(230,14362550358),(231,16778977439),(234,26255417329213563824569191810656813076),(235,936836693155217544),(237,70126147105811483126333493),(242,84628312538155611974737940),(243,126035018231857714196570165),(244,389300641935232441916208542080267184160785),(245,1794231),(246,11946795060),(247,2072790),(248,19608263120859801332292529906728214553),(249,886472666990899008051553533990),(257,7449862207),(258,623993114762018053080933376069),(259,16510279837),(261,12819251252),(262,18135916674775919785852948),(265,70126147123832480853164084),(269,105015978131508),(272,51177306289149382257757807293560307716),(273,860288146155643045),(274,484618917385840316845448570179328858570756),(275,138000387440692),(280,1315079681447600132),(281,31435871780660140451487751),(282,15369281588),(283,11611185285),(284,96768164659336),(285,15503581351),(286,138001326964788),(287,15369281669),(288,18777455066105985320142322010513727513),(289,13134644792563942072388),(290,824242302209400853),(291,136905708314840),(292,1026915284114505781),(295,262470492258846274375459053572),(296,74357129229057803381416086),(297,1253428),(298,12282355879),(299,136903559774294),(300,1523889),(301,12282290311),(302,1117009819066105956),(303,135252615290932),(304,103366039732276),(305,70126147164364874680680500),(306,138552828133500),(307,255037713055279365336571518983),(308,1139528367697264668),(309,1035927981732978822),(310,1022614039389716536647129546774),(311,12752109725),(312,7895918115861831000198),(313,15637815461),(314,126456119427124),(315,127555161342116),(316,3992296194164399131232347087298680238247149574),(317,127554490237064),(318,1044961022799544372),(319,136904097382560),(320,1117019159009239113),(321,1117010369560313872),(322,299617156655942678834852388889),(324,138554371612844),(325,1704095),(326,12483674284),(327,76170886956406664758100101),(328,36573843357952170841579545),(329,1531271707766267929),(330,13208377720165559361615),(331,124824800923965350285336598),(332,16711983320),(333,8560320689428623818916),(335,959370085729984564),(338,63145550647121569770728624058783793181),(341,8191322751510859112615),(342,84628017358723585962909721),(344,15436832983),(346,11437526295343385714710),(347,819742003801809029),(348,108505150873358752861700110),(349,1121515616441270326),(350,846825948168123464490605592598),(351,292172589650934328110566522900),(353,8191178623676855869590),(356,117111747322016),(357,131402243891334),(358,14430052512),(361,1450159),(362,7822320286348798533641),(364,1450157),(365,614089594595439601950572183685),(366,12483698833),(367,1450129),(368,14698610841),(371,309501936738399741272404443144),(372,126457259958377),(375,972894631527817364),(376,12282388532),(377,12550823988),(378,97867541938228),(381,262474421304676026416498253830),(382,100067571884085),(383,8449455543861774262324),(384,84627500849890621204365319),(385,13134590746619634556964),(386,1076464776828543126),(387,32644797613789417134792777),(388,10670776372),(393,1107989974219931700),(394,2072791),(395,12684992564),(396,8681180827412480487501765500149780),(397,103365100077108),(399,12685000756),(400,1022571721747150195295640870967),(401,16711024712),(402,14362288214),(403,56498477595642715806068502120257208340),(404,36573843213825437893599252),(405,10738606132),(407,99135754491495030840303621),(408,15638257893),(409,114362699481241),(410,104465886920854),(414,9298010295745312423989),(415,309519165702374335941498544157),(421,15503843518),(422,15638241481),(424,32040297616812779986280454),(425,15638257865),(426,12282150964),(427,9798992004),(428,574474002033391397288128471212),(429,227807264501285298820341743633),(430,14497210528),(431,125906900672564),(432,1044962122311188663),(433,103366039478324),(434,122060086567113),(436,130854635888806),(439,131407076245671),(443,74960337616120477553459252),(444,122060422185161),(445,963870386418819095),(447,8486470664934468501638),(448,136904499298328),(449,31133566489239492302921753),(450,6937198167393267421107041014636569),(451,124807187562548),(452,12684861492),(453,26296350433634148407255060),(455,124805576818740),(456,15503646898),(457,136354408792184),(458,9076653868811291984022),(459,762655691073441327905278967813),(460,959364588171845684),(461,1135011021691519029),(468,1032498816114906718314271637556),(475,14966964428),(477,103366375145524),(480,118761551192116),(481,2535511675048809988505931610243089),(491,767580554918506202195061628953),(493,71335183677961896652873934),(494,959376132037197876),(495,16913375373),(496,139104865665144),(498,116008275722372),(499,135802303840308),(501,3991994021428548795083833653973933368633999390),(511,11953940565911115702276),(521,1032479775865302696978226421780),(523,1026937276696404133),(524,127004264333364),(534,74659729681894429093560372),(535,8781695141206782714022),(539,8560320698774203703348),(540,11363464596172743024660),(542,963883583378350214),(545,122060086550729),(548,126035128804232467466305562),(552,299615645461743134557713145876),(553,26296424243129542303227924),(557,130305819648052),(558,100616992096308),(559,37782141979262745380798493),(560,9150616501986083668020),(563,117110606028852),(565,684608721716158485),(567,534854480019513913832874475573),(568,15053020595190753755202),(570,1031441424602669108),(574,137999716352052),(575,16644751446),(580,703177750449056501326776868884),(581,93090424327065744735379485),(582,126941195970631135958433804),(587,65289927250954462923260038),(593,84627500849889521961213969),(595,65592084914381524420501644),(596,138554371514557),(597,126941269766614630185615374),(602,117111478452344),(604,14631444681),(607,14647043593583743614985),(611,126035128835749417312296977),(614,8560320682279046381620),(631,1126021967331434643),(632,14430150806),(650,1540282755446259734),(655,122608969900183),(657,999917878962077846),(664,619044377067098614631819894934),(679,12618036868861838114889),(684,37783433354946641343717405),(685,138548666638360),(689,136347764326487),(705,120411020066975),(719,824256594182348823),(734,1117018059967373385),(748,126458736918671),(750,108203030288100962167349295),(751,1139528367697477686),(752,108202919607636518232317959),(754,999917327528419478),(755,84629271867924987003453448),(768,1761433),(772,1540282755446136851),(785,15385327713541937750117),(793,9298203974172413665476),(804,138554371768524),(805,138554371768492),(807,138554371571884),(814,1695919),(815,131407076245678),(817,136903425425432),(818,257522661221262925469661315097),(866,16980582613),(869,124826203092707527279206455),(879,14027448510),(888,124824616379946375282081811),(894,15973728446),(898,933438225492907840120163852313),(901,26297272838395678129823769),(903,1787965337157812228),(905,99136086636478846428848196),(906,1823994134176776196),(907,1842008532686258180),(909,1022563257273840241868556894227),(910,15503646895),(911,84628017354219986402648089),(912,3547445),(914,21763099804354644795244548),(915,1117012568382251128),(917,3481873),(919,1751958533056086060),(920,14295892121),(927,3514649),(928,3547417),(930,3416349),(932,3547421),(933,1126035162209697998),(934,3547423),(935,36573843357957120254713887),(946,1783483730447679532),(947,14020088505352482938909),(948,1819512527466643500),(949,1842030525603495980),(951,124826092304153396034289690),(954,1031443076219510932),(957,103371385721188871769309206),(958,7674638256168252850185),(961,3547447),(962,15089733919008555704326),(967,12617964804669589348377),(968,262474119257666047147497807878),(971,29961965646353279914391515904291907012083186728964),(974,127008291610825),(975,1044962122311327951),(976,70126147164364328548991125),(980,3481929),(989,37782068178775651660480541),(993,3514711),(994,3449173),(996,1112516666678870180),(1006,7637744768020833730696),(1008,623991905946996016830192525476),(1011,7637744766371566289032),(1013,13134568226422339477509),(1016,386578382959305066761281567924922548912145),(1019,2109586025132282222282367259844616),(1020,3449189),(1021,3481957),(1024,3383655),(1026,3449191),(1027,3481959),(1035,120410953269398),(1039,93091900341310668878880793),(1044,14430101705),(1050,14966947975),(1051,3416445),(1057,1044961022799651021),(1060,31435871731103500307996679),(1066,299617156655933670535884644372),(1110,1117003217701371920),(1125,124825649627337670324174870),(1130,124825059254940277282226198),(1137,299617156656046268773577433113),(1141,900805695502098460),(1164,5756068766866458976280),(1179,4990042282019735149658621567631494),(1180,125357748330601),(1182,1135032458745421929),(1190,1116972980930379896),(1218,12618104421206980812825),(1223,13208364209366677250121),(1224,8560329707622524969126),(1229,1126030763625996460),(1231,74961592134362615101194385),(1233,299617156655902133792211673110),(1238,12617964804669790674951),(1240,1564844),(1241,3416421),(1242,11363577188362450542617),(1244,3383639),(1245,2810185),(1246,3383607),(1248,292179541232660548004851425302),(1256,19608019699756604890786126845876289553),(1265,8296352310013454361379438493581316),(1266,12617964806318856790047),(1269,138549270642718),(1270,12618104422856248205331),(1275,136350247354398),(1281,1769631),(1282,118210990489783),(1284,9298285048310816276510),(1285,2941271),(1289,14966947952),(1290,3416405),(1294,118761551454356),(1295,12618036865012607426579),(1299,138554371571901),(1300,118210990096519),(1301,7379400274594278998037),(1305,262470492037476332793191841836),(1306,2040023),(1311,11812462745),(1315,104465887019158),(1317,10671538318),(1319,1107989974219931795),(1325,3416373),(1326,12751986799),(1327,2924885),(1328,120410818641989),(1332,3514709),(1336,255043456596755788029891911700),(1339,2040024),(1341,9076874571033704063154),(1344,1108007568553976006),(1347,11363464596172743024676),(1351,9297978755151536250903),(1353,14430150852),(1354,12581147876616525348872),(1361,1026935627428962436),(1362,16845750444),(1364,3514697),(1365,1302685),(1369,1026930674592751688),(1370,1031444175731146949),(1372,28412966823206172338888711),(1373,1130525565012910257),(1382,8560320698774472466596),(1383,2924873),(1384,9224371949235441213587),(1394,227806659927695028712764522516),(1395,227806659927586938473215590408),(1397,136904097325206),(1399,299599625423736802445373915156),(1400,8560320698775009263749),(1402,2109568691251538389290972765929480),(1403,7379409246058533036055),(1405,762635447248203977815497285682),(1406,819738703185780789),(1410,118761685426323),(1416,135254829695135),(1417,113260906135695),(1423,12618036865013211799574),(1425,16711852215),(1428,12544348966810663755796),(1429,2150128559605231334346751075393563),(1434,118211594469526),(1443,16778977463),(1444,35666780080896418227863572),(1446,12685000861),(1450,11812585629),(1451,2109568691251538281200733216997384),(1457,107598567378292548068548676),(1458,1761439),(1459,972869339471618183),(1461,31133234447846165530722324),(1465,9150485859658302169097),(1466,711652309847171095),(1472,12752126105),(1482,12282380454),(1483,1035945576267300947),(1484,963880278937100359),(1485,9076843046387410083975),(1489,9150287690829337960533),(1490,1071983718196297894),(1499,118761685827734),(1501,819742001116930071),(1509,118761685926038),(1511,13208332683068834390054),(1515,954848893111279751),(1518,14496825439),(1520,12544348966810663952413),(1525,7969930299079092404295),(1529,9298185943824139460677),(1551,136352260620318),(1552,1866192152083048680728461419159572),(1555,15973466271),(1560,16779034807),(1561,1044962120431952038),(1565,136353804632183),(1567,1126030763626258622),(1568,9150553421901131186296),(1590,16779231391),(1603,4990022473165680938130737479221394),(1604,9076870068535266361542),(1614,118211661054084),(1615,7564011834922329342097),(1616,53198639737299335484866695),(1622,28317776302989068642133190450579977017154502541316),(1636,2039961),(1646,108203214796074095909396553),(1650,13134550211474074664996),(1657,30830043577577798159613956),(1661,12618036868861838139414),(1668,99136086640974748803342353),(1679,99136086640974748669124625),(1680,2040021),(1681,9224480049372071608498),(1682,14899871901),(1684,14899937433),(1698,93696104730988573517668377),(1706,232759024658426834214059188244),(1723,13872496543862660440089),(1728,16040902799),(1733,299617156655915644590825324564),(1737,2040009),(1738,1693419987324559413),(1740,711654505246302225),(1746,954848886466486293),(1748,124825944802264998271008806),(1759,11437373172956055117849),(1761,972865490711109768),(1762,84626873547985631385362440),(1764,84626873547985631519580168),(1766,117108257128581)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6c20d83ff0fed 0xfc0db87170bda 0x1a1426c84e907ca 0x61c07c80e90a16) (w 0xd040c784f301ca 0x2ae4b0894b12fe 0x8fc05583591255 0x19041ef86450452)) (q (w 0xf6c421827d0b9e 0x16e424084730662 0x17c2da8477081a 0x103454988890062) (w 0x15c2a0853f0a86 0x2ae092817280bf 0x2b646489eb02b1 0x3162da83310b99))) (q (q (w 0xd5a07cc07f1b99 0x4966e1819f02be 0x496092805106ad 0xcd20accaf710f1) (w 0x21ca0afc25b02e2 0x8fc57841718146 0x5720b9c3310b6a 0xb4c124828d05ee)) (q (w 0x374024827b05b2 0x9ac13d415d86a6 0x624360418782d6 0xcec1118048831f) (w 0x129428b4049866a 0x55406941d38a32 0x55603a8ca081a7 0x12fa024c04904f5)))) (q (q (q (w 0x8ac2e04211943e 0xebc0af42238c7e 0x86e10d83cc82bf 0x8fe01183150649) (w 0x9ae00880a31239 0xaa600880a3123d 0x54c050c0a10935 0x4ec49b42c1882e)) (q (w 0x5a2163c6af0b0e 0xac04541698a5a 0xf4c5eb8239043e 0x1bf41698389058a) (w 0x26c4552826108fa 0x1a3457e8167046a 0x7e419489ea8623 0xb9442a836707a2))) (q (q (w 0x222c496869901ae 0xc5611f899712e6 0xdcc3a0819507a1 0x365442a882d06ce) (w 0x221c235869905ca 0x1c0c4b789931252 0x2f5c0454195862a 0x8e41c4821f0056)) (q (w 0x8d41e683d305ea 0x197c16982c5032a 0xae34682e90dea 0x123c15783c50b51) (w 0x191405e85d1006a 0x2fa01ac9b105b2 0x1c0c4b7408b847e 0x8fc1928265007a))))) (q (q (q (q (w 0xc4401586fc817f 0x16c300808b006a 0x1abc3a586890562 0x282015c0bf0b0e) (w 0xe242d0821f082e 0xf341e98277005a 0xa1c16982c50c96 0x1bf2016c6f50cbe)) (q (w 0x180457e802d0416 0xb1c34682b100b6 0x161c357874b0d16 0xac30e823f017e) (w 0x87c160402d8d72 0xe241e982770b42 0xb143258195079a 0x1bd432f828705a6))) (q (q (w 0xac402d82e90116 0x1d2c34582c70c02 0x8fc05f85870d5e 0xb435c802b0c3a) (w 0x1a6402386bc806b 0x222c496898d008f 0x2622050c99712e6 0x264c4948887008e)) (q (w 0x8fc050870312de 0x1bf44d881ed008f 0x22c015802d006a 0x1d2c346860105d2) (w 0xae05f85870d5e 0xebc5ca836f0df9 0x1abc3a5868d0056 0x752015c0bf0b0e)))) (q (q (q (w 0x3494056821f027e 0x161c06b828b0b52 0x1bea016c23f1116 0xb8c3468a0907ae) (w 0xb411a831f04c2 0xd1435e882d0f06 0x25cc445892d0d32 0x1abc2c3823f132e)) (q (w 0x36c373811a805b 0x3494453403581fa 0xc6c072811b0ae2 0x178401a8235063e) (w 0x208c3908a151002 0xd1435e882d104a 0x264c49488870d32 0xb4381899912de))) (q (q (w 0x12742c386510962 0xb632e80bf0386 0x232401ac6990509 0x2864cb888b125a) (w 0x24a444380351189 0x59c05087031326 0xe744d883b50d1a 0x161c01686fd0dee)) (q (w 0x2fc11f81c30d5e 0x6e400d8456805b 0x17740218669019a 0x2aa40788ce503e6) (w 0x1e0c50a89b31002 0x20b441288231056 0xd142d886bd008e 0x24b44c6869917e6)))))) (q (q (q (q (q (w 0x26844cb89731116 0xb4002849d134e 0xba401580bf0386 0x3c200dc23f0116) (w 0xc7c4d983a90dca 0xfbc35e8047104a 0x221c4c48699068a 0x1c0c4b789931252)) (q (w 0xba4045802d0036 0x2fc01581c30cba 0x1a6410288e28037 0xb64cb89731116) (w 0x91434c83471b15 0x1c0c4b78993110e 0xc7c51381f9005a 0x8dc1e683d306ce))) (q (q (w 0x2a9409a808d05b2 0xebc61885e50d12 0x11cc17485870036 0x8fc01581c30cba) (w 0x87c020401b817e 0xa32015c1f9041e 0xf4436b865b05b2 0x2322016c6fb0dfa)) (q (w 0xb41ce83b51a8a 0x35c4da83670056 0x1c843c186af0b0e 0x1c434e86bd105a) (w 0x18044b9888b068a 0xd611f80bf0036 0x219c020c21f0655 0xd420c88c9022e)))) (q (q (q (w 0x1c4445892d068a 0x2fc00d86010116 0x35144624035847e 0x1e0c016839d076a) (w 0xac42a882d06ce 0x1a7435785870d7a 0x221c4b780fd068a 0xb9405f801b0c02)) (q (w 0x10e01a87031252 0x196c14680bd1599 0x66437e86d700b6 0x13fa023c5b50df6) (w 0x26d42f386e7089a 0x1e0452d8a150e7e 0x231409f8d450efe 0x24e4023839d076a))) (q (q (w 0x22c07e80430be6 0x221c4b786af0b0e 0x1a7405f801b0c02 0x28601a87031252) (w 0xa3418f82d90799 0x1bec37e86d70cb6 0x7e40cb88a6815b 0x86c1ea8b5501ca)) (q (w 0xecc16c8317118a 0x2b41ce89b1076a 0x1e7a066c3450e06 0x2842f989390b6a) (w 0x24a444380cd0086 0x161c01a870312de 0x2fc00d86010d5e 0x30c43468390806b))))) (q (q (q (q (w 0x6c05f8587006a 0xd611f855a8037 0x10e10e85430b4d 0x15dc2c78a8f0a29) (w 0x365441189b90086 0xc944cb892d0842 0x1452050c23f0c02 0x10c2bb858f1776)) (q (w 0x2e646ca88231372 0x28438189931252 0x6c0458601064a 0x2c237404385d2) (w 0x13c408a813b06fe 0x6c2c384e50a5a 0x1c14496400b8086 0x1c1449440a1932e))) (q (q (w 0x35dc05087031326 0x2bf40058325006e 0x22c11f8043006a 0x89c37b400b85d2) (w 0x4ec25b83dd0cba 0x13942968a81058e 0x512021c5870d5e 0x264c4948b99068a)) (q (w 0xc9401b80210e06 0x2c12980350086 0x2e174801b047e 0x2a0437e84b7058d) (w 0x2862c384e50a5a 0x87407c80d30249 0xf4a066c3af0a86 0x128c4f5886705be)))) (q (q (q (w 0xd1c11f88ab0522 0x19f42cf8b1e81a7 0x264c453810905c6 0x1c844dc80d30e06) (w 0x35dc41688230e82 0x1ac410383af068e 0xeec107827081a7 0x97c13a831300b2)) (q (w 0x1ac4066803501a6 0x28401b8325075e 0xba400586b1075e 0x1a005c01b0116) (w 0xac10085ab02ae 0x22ac34e80f51346 0x14b408a8071125a 0x6c27881350b0e))) (q (q (w 0x1e11f8601006a 0x55c2da8ab50c65 0x7e42f989390b56 0xdcc07a8aef10aa) (w 0x24a4453869d05ca 0x4540b480070e06 0x13c409a85870a5a 0x2c30080350036)) (q (w 0xc5c01d4007847e 0x1c05683dd1362 0x13942968a810276 0x2c356801b0b0e) (w 0x1cc407282ee800f 0xf3c02d83670616 0x8742a1834b023e 0xed454782b48057))))))) (q (q (q (q (q (q (w 0xde11f892d073a 0x1a2c247836715f5 0x1ab437d85a9005a 0x26e40a8810e8077) (w 0x4c6df82b31046 0x36544168783028e 0x86438f88aa81a7 0x34c2bb803b03f2)) (q (w 0x47c02d802b006a 0x1d0439080370696 0xd0c172882d0f06 0x8fc038892d1b2a) (w 0x1c192800b0036 0x25406040378116 0x7f467983510896 0x18240a885150d7a))) (q (q (w 0xad405283a1114e 0x26f44dc872b104a 0xb3c431811911aa 0x1ddc52d8bbb118a) (w 0x134c24785770ee2 0xac50183d30982 0x150c10e87311a52 0xd0c4cc80050baa)) (q (w 0x47c02d892905ca 0x12c28a402b8696 0x86401d857713da 0x4c40f82b3114e) (w 0x1d0439089b91b7e 0x1c0c41688230f06 0x47c02d82e50686 0x3aa009c1470696)))) (q (q (q (w 0x8a405e80e501aa 0x2ad42e787751086 0x17cc49c80570b6a 0xac01a80131aee) (w 0x6c1a5811f00b6 0x1ae461d80050016 0xd0c0458007064a 0x4e01b87031252)) (q (w 0x452015c21d07a9 0xab44758219094e 0x289c509802b006a 0x173c2e6840d07be) (w 0x24e439f85b5017a 0xad43a787810be6 0xed416c8bbb118a 0xd0c009839d1362))) (q (q (w 0x8fc01b87031252 0x1c192800b0036 0x16d455a827c8027 0x231408b85f31272) (w 0xd2c08f80ad0b1e 0x2c356801b0116 0x218c1298035068a 0x6dc13b40378082)) (q (w 0x45c09383570be6 0xc5c462821b053e 0x26c41da82d9030a 0xd140208863006e) (w 0x8401a87031252 0x8fc003801304a6 0x1e005801b0116 0x4e1a5811f00b5))))) (q (q (q (q (w 0xf4c0b6859d1439 0x1bec5a382d902ea 0xbe417b828d18da 0x1c7410383350d1a) (w 0x33435680dd0722 0x1c0058037875e 0xd8c1ab403b8036 0xbc438e831f08ce)) (q (w 0x2c003803b00b2 0x163402d40078036 0xb3405f400b8b06 0x14fc2d3401b800e) (w 0xec2c583b68077 0x1c00d804b8592 0x10c43468a7a8037 0xebc5028b470dfa))) (q (q (w 0x11a02bc6af0b0e 0x17cc49e8071873a 0xca409f89c1132e 0x15c496869d08a2) (w 0x20a46d289731192 0xd438185870d5e 0x111411f8001017e 0x83c10c81f9000e)) (q (w 0x24f2045c01b043a 0x22ac14885f303b6 0x401a87031192 0x83c10c8445047e) (w 0x3c192801b043a 0x148a00dc08b000e 0x1e742188497009e 0x114419489970be6)))) (q (q (q (w 0x20a407b8057125a 0x7e410c820f1156 0x14d4166897313d6 0x2fc01a87030b0e) (w 0x94c00384450002 0x201ac23f0036 0x111411f80210e06 0x1c01a800f0036)) (q (w 0x1dc03f8356800f 0xa84153816a8037 0xefc0b785e48043 0x2bc02d40358b2e) (w 0x15e02680c70136 0x1de26984cf00b5 0x6d459a405780ae 0x161c29881f70d16))) (q (q (w 0x2974190408b8d5e 0x5c44454095873a 0xf4436b8258815b 0xd3414740af8df6) (w 0x3061fa8b62817f 0x21e16f808702d5 0x31e358825f0005 0x8641e982d304dd)) (q (w 0x12e410e833281a7 0x88c65640d583d6 0x17b421d82ca81af 0xf92075cb130bd2) (w 0x2edc01784ed009e 0x14d43ce84310246 0xe443488360805f 0xe443468b46809f)))))) (q (q (q (q (q (w 0x1b54277812e81e3 0x30c02d81dd00fa 0xba061c4d30132 0x20c1ab402f86a6) (w 0x1ab464440f780f6 0x125422d831a81f3 0x8d42e685cf0f42 0x3da087c5b50662)) (q (w 0x193c0b380210356 0x8d42e685cf092a 0x12208bc3530b6a 0x2644080805300ba) (w 0x37435685b50662 0x28fc55d802c8093 0x1ab42c783b518da 0x6840d8813080a7))) (q (q (w 0xc144cd405d9b86 0xaaa06ec287077a 0xcd45238c3f01fe 0xa206ec68d01ba) (w 0xd5a014c21f05ba 0x16c56888170876 0xbfa07fc05b0daa 0x21ca080c3890242)) (q (w 0x94c43f411984a6 0x1d403e83568243 0x1abc06e833880eb 0x37608e835680fb) (w 0x2360468a4f06ad 0x258208ec09b03ad 0x265414085f504ba 0x15c04b83568247)))) (q (q (q (w 0x15e03a82170fba 0x15c064809b00b5 0x15e03a82170e4e 0x1be203ac0790a0d) (w 0x291c19a868d06de 0x25e31b898a80f3 0x4961c682150255 0x1abc0af83af0119)) (q (w 0xdac1d08a32811b 0x11c43c2820d057e 0xdc4106412b827e 0x4fc238812b0f0a) (w 0x44051892a8257 0x4c61f8832e825f 0x1394296807509e1 0x26a4454857112e2))) (q (q (w 0x124416d4075825e 0x1a2436f84d7001a 0x3615881cf076a 0x99c5ab841f0255) (w 0x1a8417281ff027e 0x34620808a8277 0xac439382cd076a 0x21945b9813a801b)) (q (w 0xa040068727118e 0x252c4ce89950562 0x13044d2812f1352 0x361a082cd12c2) (w 0x30c26b848f0535 0xb641c680bd01d6 0x1e7c02389b1076a 0x161c00685b50662))))) (q (q (q (q (w 0x25c407e8219059a 0x1abc103892b1112 0x1541c680c2801b 0xac40cc88170306) (w 0x106c16f8727099e 0x1e9c68f844f10ca 0x262c2de83ef0826 0x3f42b3856d001a)) (q (w 0x13044b0852d12e2 0x86469282cd0b4e 0x26a4444858700ea 0x1d651a89a5025e) (w 0x1d2045c91910f5 0xdc43b240758c02 0x1c9c2d640bd86d6 0x30e10f852d02ae))) (q (q (w 0x28607883af0141 0x3d41a0818b0871 0x28449540eb86e6 0x280c6cc813501d6) (w 0x21945b986af09e2 0x26a4444852d0186 0x11a050c8a9025e 0x3bc198813f183e)) (q (w 0x127466e875f132a 0xc04098811b0e2a 0x200c53486670cd2 0x137c3bf873b0f4e) (w 0x1de4094866f0cf2 0xd0424587bb02c2 0x3d44a5899d05ca 0x36a2023c9a506e6)))) (q (q (q (w 0x2b9c39c866f0cf2 0xa41258b73031a 0x4d43288d81172a 0x1bf434686d703f6) (w 0x231c4ca828100fa 0xebc0f58b47011a 0x3d403a803501e2 0x222405089711152)) (q (w 0xa64d2858712c2 0x122c02380970251 0x161c014892b0682 0xdcc05089710d5e) (w 0x222403a88a901ea 0x25844d2812f1352 0x21945b98dc48053 0x28544de8326806b))) (q (q (w 0x3fa023c73b0e72 0x15405d82b10012 0x38c3f3872709a6 0x452004c0630192) (w 0x50c02340558a5a 0xfc40578221073a 0x13fc1b384df07de 0x296c50a816109f2)) (q (w 0x3f41a082e50e76 0x13740068d24808f 0x18ec31b84f91316 0x36c3bc812914d2) (w 0x269409789a900ea 0x1abc103892b0b0e 0x36444897101fa 0x6440ff80990011)))))))) (q (q (q (q (q (q (q (w 0x231c09f8c21006a 0x26c41d983b505b2 0x341b380af073a 0x1544b880fd008e) (w 0x161c103892b0682 0x1d401482190d5e 0x264b088891296 0xde2006c083017d)) (q (w 0x14d42c3802f0562 0xc7400f40098012 0x263008008803f 0x2d5a014c2df0471) (w 0x11e212813d00ce 0x90a02aca9509fd 0x19e1f784ff14be 0x1aa436185370011))) (q (q (w 0x180c4c140098012 0x8040c640758bfa 0x25fa03ec86516e6 0x23600480838ac6) (w 0x1bf204bc025049d 0x1ab410c802d037a 0x21945b98dc8805b 0x3940ee873f0132)) (q (w 0x114c463838d0f02 0xe741da89b11b7e 0x16a408f80768143 0x114c5b981f9073a) (w 0xb9407a82e7041a 0x244bf81470682 0x51c1a080a0815f 0xb4050c00912fe)))) (q (q (q (w 0x2be05788a90432 0x34a05dc0f50299 0x2ec45482190142 0x51c057858f118e) (w 0x2654004897f1256 0x17e02f8774817f 0x26544448037017d 0x81c49540bf8dce)) (q (w 0x4cc43281ff0716 0x15c450188a9118e 0x2fc4b8855101fa 0x2224004897f0dce) (w 0x2fe4ca86ad011a 0xbf41578d230c91 0x49411486d509ce 0xc3403b84d30132))) (q (q (w 0x1dfc0ff8a5b10ca 0x36fc15f88c705b2 0xb41ce83b51362 0xd041728c3b0d5a) (w 0x244bf892b028e 0x3722016c6d91a4a 0x1e044328b730e7e 0x26c46df88c70132)) (q (w 0x124c009839d076a 0x349401680e503ba 0x51c1a085770432 0x244bf88891256) (w 0x2341b988a906ce 0x138420e812a8187 0x7fc4e88ab9013e 0x26744a5886516e6))))) (q (q (q (q (w 0x51c1a08c3b12c2 0x231c004897f1256 0x27e1c984810b1e 0x327c08882df00ad) (w 0x22242c08393013e 0x5f40d940578432 0xed44d888c70132 0x68c2498013073a)) (q (w 0x349407281d903ba 0xb610c8057005a 0x22242bb80c3015d 0x2664958995011a) (w 0x8ec026843d1749 0x2845a6865b05ae 0x2ec45480570136 0x27c463821f0e4e))) (q (q (w 0x163c2c585810726 0x22244958147015e 0x22a2026c00912fe 0x1341b38373005a) (w 0x30ec4ca808d0132 0x24ac0a3834105ca 0xb6004897f1112 0x1e0418c81e31b7d)) (q (w 0x136c07d8b4915ca 0x51c016897101fa 0x252c4958c3b0682 0x244b0897f133a) (w 0xb605f808d1112 0x262a01bc0371329 0x81c02488a9067e 0xb401b897109b6)))) (q (q (q (w 0x26944bf89950d5a 0xb6046800912c2 0x2740aa81d10735 0x1e9406c817907a2) (w 0x232c52581f505a6 0x1b7c3288d810cbe 0x27dc1da828b184e 0x175404686d9118e)) (q (w 0x51c4d285fd0842 0xb44b088891256 0x135a01bc00912fe 0x12636f83d105be) (w 0x1c4c0728a610e4d 0x1dc43d280db013a 0x130437e86511196 0x22a410c85a90142))) (q (q (w 0x26942fe84210176 0x244bf814712c2 0x1f0c1088454809b 0x36fc14b87810f4a) (w 0x12042628049073a 0x22a451982190b52 0xdcc1b58371017a 0x15e42bd804d06ce)) (q (w 0x26744a58577006e 0x19941268147011a 0x17f444483410842 0x25fc495802d12c2) (w 0xda024c9a50012 0x262a01bc8c70b1e 0xe4c3b2805f0456 0x1c3c01b804d014a)))))) (q (q (q (q (q (w 0x36c54380e501d2 0xb7c10a83d106ce 0x42404e839d1152 0x1c843d48dbf00da) (w 0x1f543e887830e82 0x26744a58049057a 0x21240a382e5011a 0x25fc2108665049a)) (q (w 0x17f444483410012 0x24ac0168961134a 0x1c2c3738b6a806f 0x51c01b897101fa) (w 0x108404688891256 0x2584016800912fe 0x7d40b281ba806f 0x7ac46389f71496))) (q (q (w 0x1ac41d786fb0dae 0x1dc16e877c8093 0x1ce403e818d043e 0x1240a081fb1196) (w 0x25fc21088a901ea 0x1b5c0f589610012 0x1bf432886b10df6 0x1bf46c08207075e)) (q (w 0x26942fe85d51112 0xb435883af12c2 0x92c1b4404d806e 0x262c4c78bcf0ca2) (w 0x87c03b85ad0062 0x1f443d48807013a 0x163c1c988c7070a 0x22240f5804d0aee)))) (q (q (q (w 0x244bf84210baa 0x25844d2802d0bfa 0x2e8a018c037075e 0x5045b5804d840e) (w 0x154407e8a03118e 0xdc358803112e2 0x25fc4b0808d005a 0x66a016c8890012)) (q (w 0x394454801306e6 0x12d429f81150886 0x8c4d4802d1112 0x231a018c00912fe) (w 0xe741da89c103fe 0x267c26888650026 0x8640a3802d1a4a 0x8c4d487bb1152))) (q (q (w 0xc44b884db05ca 0x22241a0800912fe 0x18c1a984688027 0x7e410c88a901d6) (w 0x51c025853f0802 0x472018c00912fe 0x7e40ff8865115a 0x136c3dd8d551152)) (q (w 0x12e4018897101fa 0x163c2c08393118e 0xb941a080130aee 0xb4444892b1876) (w 0x25fc4ca80231352 0xd4c02740138012 0xbe407b815c8063 0xb40e380378722))))) (q (q (q (q (w 0xca027c013132a 0xdc09682f9001a 0x1ab410383910062 0x13c1d7834b03d6) (w 0x25fc4ca80230026 0x35a006c02d0012 0xe7c4de87fb0292 0x1a43b887770ef2)) (q (w 0xdcc075810908a6 0x39412088a910ca 0x7e44fb8219043e 0x262c2d8804b096a) (w 0x26744a581c70246 0xd0417285d5134a 0x25fc006808d028e 0x4e444802d0012))) (q (q (w 0xa2c6c081af0971 0x8e10c858f184e 0xc62bd81e30255 0x1d0439083970441) (w 0x33ec0f087d5019e 0x8c46380311aaa 0x26744a581f1073a 0x3f40a3869f0baa)) (q (w 0x117c45484db0382 0x244bf82e50682 0x8e1da80228063 0x15ec4cf817d0255) (w 0x25fc4ce894b0aee 0x26d2019c8890012 0x1f3c39081e70dc6 0x231c0198cfb0faa)))) (q (q (q (w 0x86401885b10046 0x15b42b381c11152 0x4c4b884db08be 0x51c1a082e50baa) (w 0x25fc006869f011a 0x8e444802d0012 0x15ec05484c30955 0x36fa018c653084e)) (q (w 0x1e0c3a0831903ca 0x13e45a487cb14d2 0x4c4b880fd09b6 0xd040a3808d0046) (w 0x3434f8889133a 0x1e2009c00912fe 0x5b413885a30b16 0x14fc25c820f0432))) (q (q (w 0xebc0f5804b096a 0x1754009892b0d62 0x8e004802d001a 0x20c011804d12e1) (w 0x4c49586b10012 0x309c6c080488067 0xde1d781df0b1e 0x5c39280930109)) (q (w 0x14640c681c90852 0x5044c281fb0de2 0x22a41b98037118e 0x1a7c2ea899d1296) (w 0x1f2c3a48741002a 0x3f427c87c11372 0x81c004897f09b6 0x1ac4019802312e2))))))) (q (q (q (q (q (q (w 0x111400680131256 0x1562006c889005a 0xe419e401389b6 0x2aac1e78d8105b2) (w 0xed410486fd147e 0x8e08680dc802f 0x8c00d8b670471 0x9cc1ed402d821a)) (q (w 0xce282868f0ba2 0xac01682a31361 0xae2a1821d1702 0x874029858f002d) (w 0x1964038832c802f 0x106c2f680f90496 0x1ab42da833113ca 0x26542bb87831372))) (q (q (w 0x2d244c587cb0f82 0x15c419f8be116d6 0x150c4b884db0206 0x26941728c3b001a) (w 0x244bf892b029e 0x15e40d48448805b 0x1dd41c98d28806f 0x5c463802d0056)) (q (w 0xe609789a9001a 0xd741448ab50065 0xb6410e873105c2 0x5c463802d0072) (w 0xce09789a9001a 0x8ac3b483a103d1 0x1ac0a4830f0e2a 0x204c40c874d0e42)))) (q (q (q (w 0x2e94328866b1036 0x147c13d83490c3a 0x67c4d88249051a 0x2d9c16782d305b2) (w 0x8c015801b007e 0x143424080e5021a 0x2a8c2bb839310ca 0xb8469484c10e4e)) (q (w 0xb944ce894b0e62 0x5c463814f043a 0xdcc004897f001a 0x262c31b89610b7a) (w 0xcc4d2812f1352 0x258401681b11256 0x5c004821d118e 0x6e006812f1352))) (q (q (w 0x40c2b88bdd1691 0x2584016801b12e2 0x231c0a7821d1876 0x3409789a9002e) (w 0x22a4004897f1256 0x224025805c8037 0x874004801b0a96 0x4dc006812f002e)) (q (w 0x19642174017801a 0x3406689708037 0x7c00b4023802e 0x7e0118961001a) (w 0x7c00b80d50019 0x5e09789a8801b 0x5ac2e682d90c9d 0x8e00481ee803f))))) (q (q (q (q (w 0xae2bb813515d5 0x63a016cd210019 0x58c12b40338d4a 0x2c44bb802d12ca) (w 0x3400481391302 0xe6004897d12aa 0x8e0068023016d 0x10842fe80950031)) (q (w 0xa4c690895312d2 0x114c3b8877914d2 0x3d4058814701b6 0xcc491401986e6) (w 0x2494690891f02c6 0x660588019123a 0x8041e982df10c5 0x114c1c5839d03f2))) (q (q (w 0x8c1b980191252 0x6601c80f5001a 0x5405b86c50551 0x2dac015854e8093) (w 0x136c058833f1306 0x1bc44f1402b8ae2 0x31b423888b902b2 0x30411786c70d92)) (q (w 0x17d414a82a50026 0x25644ab8ab30b62 0x20fc015892f12b6 0x29a44dc88010ff6) (w 0xa4c2b887c10f8e 0x2c8c0c7814b09b6 0x3d40bf80b10012 0xe4024800d0d56)))) (q (q (q (w 0xb0c1ca4013801a 0x23142bb820f075a 0x26e409a81410a9e 0xa4c2b887c116d6) (w 0x4591896f09b6 0x1aac02480131326 0x2c407a80390032 0xed42ec4001801a)) (q (w 0x4d45ba8a4b0b1e 0x22c43d808116d6 0x332443c8873005a 0x1cc006801d0162) (w 0x4e00080230012 0xe0200cccc9110d 0x21e40838163031e 0x7466480ad1646))) (q (q (w 0x6400986ab063a 0x346c9800d0002 0x3b405188948003 0x1b9c385401384d2) (w 0xfaa00cc42114e2 0x5042b685671006 0x56c0338413060e 0x63c45085b10c6e)) (q (w 0x17f400c88950d56 0x229444b8d931136 0x21a405888a30d3e 0x348444e80811992) (w 0x227c66480131156 0x4453800d0012 0x2609c89808003 0x26c41d982d916a9)))))) (q (q (q (q (q (w 0x1c000800d81a6 0x4e15489728003 0x2a00cc255066d 0x83c29f803b0592) (w 0x8e2b984888017 0x7c2338b9b06ad 0x5cc13e8495144e 0x1acc2da8331018a)) (q (w 0xa32015c001046a 0x37c1f0402d85a6 0xe601980071352 0x222201dc1cd10f9) (w 0xe1c2e64049800e 0x31425485ce809b 0x8d401c86d90662 0x4129404f8002))) (q (q (w 0xda024c04900a7 0x1c5a01bc4e10ad6 0x15e073847101e6 0x2aa02ec1ab0731) (w 0x1c4d2405f8002 0x25fc015804280cf 0x1c23080390db2 0x402e402b8002)) (q (w 0x274031802880bb 0xa639c87a50326 0xa5c46582030579 0x199412580291372) (w 0x258414089950842 0x7a014c1470a1e 0x98c24a83e71736 0xcc4062804f04fa)))) (q (q (q (w 0x17401c86d90b6a 0x8e200fc001046a 0x219412582df016a 0xa421082010cca) (w 0x269400f8281132a 0xac02f805d1152 0x8d4003846112c2 0x10a015c0010092)) (q (w 0xac1a28461003e 0xc6a021c0010092 0x1e94072817b062e 0x2dcc04e84cb16ae) (w 0xc2402088c710ca 0x13e00089610842 0x2194020c0010081 0x25fc0a3804f0402))) (q (q (w 0xa044ca88a90086 0x8d400f805f134a 0xac1a2846112c2 0x8e200fc0010092) (w 0xd7c18f805105a6 0x412d8003046a 0x8d402e8475129a 0x1c00f892b05e2)) (q (w 0x7e14c80038002 0xe3c2068a270b99 0x401c86d9099a 0x140c3e4818e8057) (w 0x7c11a82130056 0xe00080030312 0x7e1ab807f030d 0x5ac14e80210099))))) (q (q (q (q (w 0x5ac0168001046a 0x404130807b05e6 0x41a682350712 0x1a4c12885ce8043) (w 0x41a682350d22 0x10dc64e86948057 0x54004402d8002 0xe600389708013)) (q (w 0xc5a021c00105e9 0x418d404d8002 0x176000811280a3 0x8c202fc001024d) (w 0x4178406b8002 0x1c6000831e80db 0xdda039c00106a9 0x41e040778002))) (q (q (w 0x1fe000836280f3 0x10b2040c00107cd 0x418440838002 0x226000845c810b) (w 0x162045c00108cd 0x423e40598002 0x2560008234811b 0x54a04cc0010479)) (q (w 0x4085409b8002 0x28600080c6813f 0x43a051c00104bd 0x409040a58002) (w 0x2ae00081188153 0x7a000c001022d 0x25404f834d01c2 0x2043f087c8803f)))) (q (q (q (w 0x20e041818e8103 0x27e0038a351349 0x25f401e80331349 0xf6001896f013e) (w 0x2ca204fc0071255 0x26a2056c57104f2 0x9ac4b140af816e 0x91c3418080816b)) (q (w 0xd6a040c34d012a 0x21c02282830ae2 0xd3404a80030042 0x2062a480808043) (w 0x21e01d834512fd 0x7a041c1890105 0x1c4b08889005e 0x1a3c016401f8076))) (q (q (w 0x28a45e5802b0d16 0x161c357834d0a6a 0x2cc58283568057 0x280c0e582b7011a) (w 0xbc35785870056 0x25400389610a6a 0x7e23f801f02fe 0x82015c0531111)) (q (w 0x1c4b0802b028e 0xf400f80150a1e 0x2b200fc0030072 0x1ce40238a151002) (w 0x1a840fd84cb0e76 0x26544638865006a 0x2bc5b280410502 0x22a40d68011014a))))))))) (q (q (q (q (q (q (w 0x2674024817f001a 0xe401e800712fe 0x8600f84450006 0x10446381ff0505) (w 0x154405280291406 0x143c00380531112 0xf400f84450042 0x173a00fc003012a)) (q (w 0x72c02d86890806 0xbc1a688290562 0x161c35780950a6a 0x15417d8b568043) (w 0x6b42b88ae7008e 0xa044ca800d1152 0x25840528b730996 0x219409f81ff0042))) (q (q (w 0x2d9402080af118e 0x2674024817f0022 0xe401e8087000e 0x142008c01f0006) (w 0x61c1698bd700e2 0x2dcc1a6800102d6 0x7fc2b88ae700c6 0xa0c02281ad118e)) (q (w 0x51c020800d010a 0x54065804902fe 0x4428784db000e 0x2540018039003e) (w 0x196c55240018066 0x464d886fd0df6 0x163c1da820f04fd 0x451a809e802b)))) (q (q (q (w 0x2540408082803f 0x7c082892b0bbe 0x605080010006 0xe02e805f06ad) (w 0xd5c02f809b00a1 0xdb43b5401f8116 0x2b3c68f402186ea 0xb600089888053)) (q (w 0xce2728079190d 0xd6397875300d5 0x6201ec0a3003d 0x66358806d077a) (w 0x11614a8a0b03a5 0x264c51a838312f9 0xb6494802d0162 0x90c14a80970605))) (q (q (w 0x132424640478c6e 0x12631d85730126 0x6c0308c330171 0x6fa00dc1b7086a) (w 0x1204282883506ca 0x14fc121804707d2 0x16e2c78b1080a3 0x24438b81a50389)) (q (w 0x176519847106ea 0x6e03d83530035 0x8c3b383750069 0xc2011c0250ae6) (w 0x94023824f100a 0x9612186370606 0xb441d080a70571 0xc62ee824d0caa))))) (q (q (q (q (w 0x90c18180230049 0x1d144d98837006e 0x2fac28e40238c6e 0x154c27085790972) (w 0x267412183e900a2 0x3c4bf853f1316 0x96000803912c2 0x9c0e2822d1655)) (q (w 0x1d24100808f00d2 0xe7c17581a6804f 0x1fc436e802700ba 0x80402484710042) (w 0x1dec23140218e92 0x136427384b90b46 0x3c4bf853f0a0a 0x15ac2bc876e804f))) (q (q (w 0x8427086c90352 0x1fd43fc802707d2 0x200c14a80250ffe 0x16c401880230f9e) (w 0x1ec00d89950246 0x2dd40728003007e 0x27dc61d897f02ee 0x12c007800b096a)) (q (w 0x19c002803912c2 0x5fc495898b133a 0x1044328201002e 0x1c00688a90056) (w 0x2d9401940038002 0x2e29685870d5e 0x2bd43d38623009d 0x262c31b8421013a)))) (q (q (q (w 0x132c2de84450402 0x3e000886500de 0x26b40e980570319 0x1e9433c87411372) (w 0x80468f85bf0f5a 0x1c6a00dc14700de 0x1ea43cb82ed09c6 0x2d5c39c873d083a)) (q (w 0x8044c5899d00fa 0x51c432806f088a 0x13400840218002 0xfc0a8801f0aee) (w 0x11c43d287171372 0x272008c6ad0f2e 0x15ec20e82251376 0xfcc01080e70022))) (q (q (w 0x18dc4ce80370036 0x1bc26585bd088a 0xac0a3800f132a 0x21944c584c71366) (w 0x27dc02d401b8002 0x1074008401f918e 0x261407380f307da 0x1f3c0c68d1f1a12)) (q (w 0x7c00d873b0f4e 0x51c00789950d5a 0x1bc0058c3b12fe 0x80400185bd0996) (w 0x5c00688651152 0xac495817f0082 0x19c003899d1316 0xe0008039000a)))))) (q (q (q (q (q (w 0xc35880590079 0x67437440038072 0x26402183670452 0x1b1c5e58c8701a2) (w 0x1d2c4ca868b0d1a 0x2d9429a8829005e 0xac0bf85870d5e 0x18dc00688a90ae2)) (q (w 0x1c00b898b134a 0x172002c0010006 0x16c42fa80310182 0x1e441fa80488017) (w 0x15ec3c787670016 0x26e43fd883f0af2 0x1a403288c70e92 0x1f043e38a690f8a))) (q (q (w 0x2b9c5a480850f96 0x136c0a3835b0526 0x11140028c3b12fe 0x6b4495894b133a) (w 0x104432820102fe 0x3445485710056 0x5c4c589a50c6e 0x160008003000e)) (q (w 0xfbc2de84cb00a9 0x2694002896116e6 0x21940d688a90ae2 0x262c0208017001a) (w 0xc003802b02fe 0x28c03b40038002 0xc358807300b2 0x3441ab4003800e)))) (q (q (q (w 0x164051807f0112 0x1a94036801900e6 0x15e400540058006 0x2d243a487fb0fd6) (w 0x8cc0228ae70d96 0x15c43e587c10f8e 0x226c100829309b6 0x22e41bd89531456)) (q (w 0x16c431b82bb10ae 0x54690800d0d3e 0x17d453b80050082 0x2d44ab895b125e) (w 0xc8c43c895512b2 0x364c51a80530162 0x198a003c0010006 0x34840558b7502b6))) (q (q (w 0xec00e8005002a 0xc51a80530152 0x25ba005c001000e 0x232007c0031a42) (w 0x26cc13683030452 0x2d5c3d387a501ca 0x132c210863708aa 0x2594009889d0402)) (q (w 0x21641bd896912ce 0x54690800d05aa 0x1d435280050082 0x364c51a80b1001e) (w 0x400580070006 0xc002802c801f 0x46007800b000e 0x228426d82010785))))) (q (q (q (w 0x3c004897510ba 0xdec0068041000e 0x140018a35002a 0x216a009c0010016) (w 0x240ad82430052 0x104058801100ea 0xc51a801506f6 0x4c1f7800b000a)) (q (w 0x6000800f000e 0x217c46081811145 0x4c1f78001172e 0x10400a800d06f6) (w 0x2c00784f3000a 0xc0588a35000e 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,(R u1 Z3 1),(R u1 Z3 1)⟩,Z788,Z1749,Z2658⟩,⟨⟨Z182,Z3933,Z182,Z182⟩,(R u21 Z1053 21),Z1905,(R u121 Z2935 121)⟩,⟨⟨Z477,Z4034,Z477,Z477⟩,Z1296,Z2152,(R u127 Z3263 127)⟩,⟨⟨Z567,Z4131,Z567,Z567⟩,Z1532,(R u127 (R u112 Z2411 112) 127),Z3578⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R u1 Z836 1) 21),Z1773,(R Z2698 u120 120)⟩,⟨⟨(R Z294 u69 69),Z3953,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1106 85),(R u37 Z1960 37),(R u57 Z3014 57)⟩,⟨⟨Z502,Z4055,Z502,Z502⟩,Z1358,Z2217,Z3339⟩,⟨⟨(R Z617 u92 92),Z4158,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1570,(R u112 Z2479 112),Z3649⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R u1 Z90 1),(R u1 Z90 1)⟩,Z927,Z1815,Z2796⟩,⟨⟨Z379,Z3974,Z379,Z379⟩,(R u85 Z1166 85),Z2011,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z519,Z4090,Z519,Z519⟩,Z1397,(R u112 Z2261 112),Z3439⟩,⟨Z681,(R u127 Z1599 127),(R Z2563 u58 58),Z3707⟩⟩,⟨⟨⟨Z139,Z3912,Z139,Z139⟩,Z979,Z1865,(R u64 Z2861 64)⟩,⟨⟨(R u65 Z450 65),Z4011,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1231 u120 120),(R u57 Z2076 57),Z3166⟩,⟨⟨Z547,Z4111,Z547,Z547⟩,(R u85 Z1490 85),(R u101 Z2320 101),Z3517⟩,⟨Z727,(R u101 (R u65 Z1692 65) 101),Z2619,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3791,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u96 Z809 96),Z1753,Z2675⟩,⟨⟨Z187,Z3937,Z187,Z187⟩,(R u85 Z1062 85),(R u37 Z1912 37),(R u121 Z2939 121)⟩,⟨⟨Z486,Z4039,Z486,Z486⟩,(R Z1310 u58 58),(R Z2167 u122 122),Z3317⟩,⟨⟨Z579,(R Z4144 u120 120),Z579,Z579⟩,(R u96 Z1538 96),(R u112 Z2415 112),Z3602⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,Z883,Z1785,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z309,Z3958,Z309,Z309⟩,(R u85 Z1110 85),(R u37 Z1973 37),(R u121 Z3028 121)⟩,⟨⟨Z506,(R Z4061 u120 120),Z506,Z506⟩,Z1365,Z2221,Z3359⟩,⟨⟨Z622,Z4165,Z622,Z622⟩,(R u127 (R u96 Z1583 96) 127),(R (R u112 (R Z2485 u110 110) 112) u128 128),Z3656⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3896,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z934 u81 81),Z1822,(R Z2800 u120 120)⟩,⟨⟨Z405,Z3979,Z405,Z405⟩,(R u85 Z1170 85),Z2027,(R u57 Z3111 57)⟩,⟨⟨Z525,(R Z4096 u120 120),Z525,Z525⟩,Z1447,(R u112 Z2266 112),Z3458⟩,⟨Z697,(R u96 Z1646 96),Z2586,Z3713⟩⟩,⟨⟨⟨Z152,Z3918,Z152,Z152⟩,(R Z985 u81 81),Z1870,(R u64 Z2873 64)⟩,⟨⟨Z462,(R Z4020 u20 20),Z462,Z462⟩,(R u57 Z1245 57),(R u121 Z2100 121),(R Z3183 u58 58)⟩,⟨⟨Z554,Z4117,Z554,Z554⟩,Z1506,Z2336,Z3524⟩,⟨Z749,Z1712,Z2642,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z815 96),Z1758,Z2682⟩,⟨⟨Z261,(R Z3943 u20 20),Z261,Z261⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨Z492,Z4044,Z492,Z492⟩,(R Z1314 u58 58),Z2188,Z3322⟩,⟨⟨(R Z589 u44 44),Z4149,(R Z589 u44 44),(R Z589 u44 44)⟩,(R u96 Z1542 96),(R u127 Z2420 127),Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z904 u20 20),Z1799,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z334,Z3964,Z334,Z334⟩,Z1129,(R u101 Z1987 101),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z510,Z4080,Z510,Z510⟩,Z1381,Z2252,Z3408⟩,⟨Z651,(R u96 Z1587 96),(R u57 Z2490 57),Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3901,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z957 u20 20),(R Z1840 u44 44),Z2806⟩,⟨⟨(R u65 Z434 65),Z3990,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1192,(R u112 Z2048 112),(R u121 Z3137 121)⟩,⟨⟨Z532,Z4100,Z532,Z532⟩,(R u21 Z1461 21),Z2273,Z3475⟩,⟨Z705,(R (R u96 Z1656 96) u128 128),(R Z2592 u122 122),Z3721⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3923,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1025,(R u37 (R Z1888 u5 5) 37),(R u57 Z2922 57)⟩,⟨⟨Z469,(R Z4024 u20 20),Z469,Z469⟩,(R u121 Z1265 121),Z2112,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z558,Z4121,Z558,Z558⟩,Z1518,Z2348,Z3563⟩,⟨Z771,Z1727,Z2646,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3831,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u112 (R u96 Z819 96) 112),Z1763,Z2689⟩,⟨⟨Z287,Z3948,Z287,Z287⟩,(R u21 Z1085 21),(R u101 Z1941 101),(R u57 Z3001 57)⟩,⟨⟨Z498,Z4051,Z498,Z498⟩,(R Z1339 u122 122),(R Z2194 u44 44),Z3328⟩,⟨⟨Z613,(R Z4154 u120 120),Z613,Z613⟩,Z1546,(R u127 Z2428 127),Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,Z922,Z1809,Z2765⟩,⟨⟨(R Z350 u69 69),Z3969,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1154,(R u101 Z1997 101),Z3052⟩,⟨⟨Z515,Z4084,Z515,Z515⟩,(R Z1390 u92 92),(R u112 Z2256 112),Z3432⟩,⟨(R Z668 u69 69),(R u127 Z1595 127),Z2541,Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3907,(R u65 Z127 65),(R u65 Z127 65)⟩,Z969,Z1846,(R u127 Z2849 127)⟩,⟨⟨(R u65 Z443 65),Z4001,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1219 96),Z2064,Z3158⟩,⟨⟨Z543,Z4107,Z543,Z543⟩,(R u85 Z1481 85),(R u37 Z2287 37),Z3495⟩,⟨(R Z720 u110 110),(R u37 (R u1 Z1666 1) 37),Z2610,Z3735⟩⟩,⟨⟨⟨Z176,Z3928,Z176,Z176⟩,Z1038,(R u101 Z1894 101),(R u57 Z2926 57)⟩,⟨⟨Z473,(R Z4029 u20 20),Z473,Z473⟩,(R u121 Z1277 121),(R (R Z2140 u44 44) u58 58),(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z562,Z4127,Z562,Z562⟩,(R Z1524 u32 32),Z2395,Z3569⟩,⟨Z777,Z1732,Z2650,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z801 u32 32) u48 48),Z1750,Z2659⟩,⟨⟨Z183,Z3934,Z183,Z183⟩,(R u21 Z1057 21),(R u37 Z1906 37),(R u121 Z2936 121)⟩,⟨⟨Z478,Z4036,Z478,Z478⟩,Z1299,Z2158,(R u64 Z3275 64)⟩,⟨⟨Z568,Z4141,Z568,Z568⟩,Z1533,(R u112 Z2412 112),Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R u1 Z842 1) 21),Z1774,Z2700⟩,⟨⟨(R Z296 u69 69),Z3954,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1107 85),(R u37 Z1961 37),(R u57 Z3015 57)⟩,⟨⟨Z503,Z4057,Z503,Z503⟩,Z1362,Z2218,Z3341⟩,⟨⟨Z618,Z4159,Z618,Z618⟩,(R (R Z1577 u32 32) u63 63),(R (R u112 (R Z2482 u110 110) 112) u128 128),Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,Z929,Z1817,Z2797⟩,⟨⟨Z400,Z3975,Z400,Z400⟩,(R u85 Z1167 85),Z2021,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z520,Z4092,Z520,Z520⟩,Z1398,(R u112 Z2262 112),Z3449⟩,⟨Z687,(R u96 Z1634 96),(R Z2565 u58 58),Z3708⟩⟩,⟨⟨⟨Z141,(R Z3914 u120 120),Z141,Z141⟩,Z980,Z1866,Z2862⟩,⟨⟨Z455,Z4013,Z455,Z455⟩,Z1235,(R u57 Z2080 57),Z3168⟩,⟨⟨Z548,Z4112,Z548,Z548⟩,(R u85 Z1493 85),(R u101 Z2322 101),Z3519⟩,⟨Z734,(R u101 (R u65 Z1698 65) 101),Z2630,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u112 Z810 112),Z1754,Z2676⟩,⟨⟨Z189,Z3938,Z189,Z189⟩,(R u85 Z1066 85),(R u37 Z1913 37),(R u121 Z2940 121)⟩,⟨⟨Z488,Z4040,Z488,Z488⟩,(R Z1311 u58 58),(R (R Z2168 u110 110) u122 122),Z3318⟩,⟨⟨Z586,Z4145,Z586,Z586⟩,(R u96 Z1539 96),(R u127 (R u112 Z2416 112) 127),Z3604⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,Z901,Z1788,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z331,Z3959,Z331,Z331⟩,(R u85 Z1111 85),Z1983,(R u121 Z3029 121)⟩,⟨⟨Z507,Z4062,Z507,Z507⟩,Z1366,Z2222,Z3395⟩,⟨(R Z642 u5 5),(R u96 Z1584 96),(R (R u112 Z2486 112) u128 128),Z3658⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3897,(R u1 Z104 1),(R u1 Z104 1)⟩,Z936,Z1828,(R Z2801 u120 120)⟩,⟨⟨(R u1 Z408 1),(R Z3981 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1171 85),Z2030,(R u57 Z3112 57)⟩,⟨⟨Z528,Z4097,Z528,Z528⟩,(R u21 Z1449 21),(R u112 Z2267 112),Z3465⟩,⟨Z698,(R u96 (R Z1653 u92 92) 96),(R Z2588 u122 122),Z3715⟩⟩,⟨⟨⟨Z154,Z3919,Z154,Z154⟩,(R Z988 u81 81),(R u37 Z1873 37),Z2882⟩,⟨⟨Z463,(R Z4021 u20 20),Z463,Z463⟩,(R u57 Z1248 57),(R u121 Z2102 121),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z555,Z4118,Z555,Z555⟩,Z1507,Z2339,Z3525⟩,⟨Z751,Z1723,Z2643,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u112 Z816 112),Z1760,Z2683⟩,⟨⟨Z262,Z3944,Z262,Z262⟩,(R u21 Z1081 21),(R u101 Z1935 101),(R u121 Z2944 121)⟩,⟨⟨Z495,(R Z4046 u120 120),Z495,Z495⟩,(R (R Z1336 u92 92) u122 122),(R Z2191 u44 44),Z3323⟩,⟨⟨(R Z590 u44 44),(R Z4150 u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,Z1543,(R u127 Z2424 127),Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3870,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z906 u20 20),Z1800,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z343,Z3965,Z343,Z343⟩,(R u21 Z1140 21),(R u101 Z1988 101),(R u121 Z3039 121)⟩,⟨⟨Z511,Z4081,Z511,Z511⟩,Z1384,Z2253,Z3410⟩,⟨Z660,(R u127 (R u96 Z1588 96) 127),Z2511,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3904,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z959 u20 20),(R Z1842 u44 44),Z2812⟩,⟨⟨(R u65 Z437 65),Z3993,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1213 96),(R u112 Z2052 112),(R u121 Z3138 121)⟩,⟨⟨Z533,Z4103,Z533,Z533⟩,(R u21 Z1462 21),Z2276,Z3488⟩,⟨Z708,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z2593 u122 122),Z3722⟩⟩,⟨⟨⟨Z172,Z3924,Z172,Z172⟩,Z1028,(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨⟨Z470,(R Z4026 u20 20),Z470,Z470⟩,(R u121 Z1268 121),Z2117,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z559,Z4122,Z559,Z559⟩,Z1519,Z2349,Z3564⟩,⟨Z773,Z1728,Z2647,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3832,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u112 Z821 112),Z1765,Z2693⟩,⟨⟨Z288,Z3949,Z288,Z288⟩,(R u85 Z1103 85),(R Z1957 u110 110),(R u57 Z3002 57)⟩,⟨⟨Z499,Z4052,Z499,Z499⟩,(R (R Z1340 u92 92) u122 122),(R Z2195 u44 44),Z3330⟩,⟨⟨(R Z614 u92 92),(R Z4155 u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1551,(R u112 Z2466 112),Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,Z923,Z1811,Z2767⟩,⟨⟨(R Z352 u69 69),Z3970,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1156 85),(R u101 Z1998 101),(R u64 Z3070 64)⟩,⟨⟨Z516,Z4087,Z516,Z516⟩,(R Z1391 u92 92),Z2258,Z3433⟩,⟨(R Z669 u69 69),Z1596,Z2551,Z3672⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3908,(R u65 Z128 65),(R u65 Z128 65)⟩,Z970,Z1851,(R u127 Z2850 127)⟩,⟨⟨(R u65 Z446 65),Z4003,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1220,(R u57 Z2067 57),(R u64 Z3160 64)⟩,⟨⟨Z544,Z4108,Z544,Z544⟩,(R u85 Z1482 85),(R u37 Z2290 37),Z3500⟩,⟨(R Z721 u110 110),(R u37 (R u1 Z1672 1) 37),Z2615,Z3742⟩⟩,⟨⟨⟨Z177,Z3929,Z177,Z177⟩,(R Z1039 u92 92),(R u101 Z1895 101),(R u57 Z2927 57)⟩,⟨⟨Z474,(R (R Z4030 u20 20) u120 120),Z474,Z474⟩,(R u121 Z1280 121),(R (R Z2141 u44 44) u58 58),(R (R u127 Z3260 127) u128 128)⟩,⟨⟨Z563,Z4128,Z563,Z563⟩,(R u96 Z1527 96),Z2400,Z3570⟩,⟨Z778,Z1734,Z2652,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u96 Z806 96),Z1751,Z2661⟩,⟨⟨Z184,Z3935,Z184,Z184⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1907 37),(R u121 Z2937 121)⟩,⟨⟨Z479,Z4037,Z479,Z479⟩,Z1302,(R (R Z2164 u110 110) u122 122),(R u64 (R (R (R Z3287 u32 32) u48 48) u63 63) 64)⟩,⟨⟨Z573,Z4142,Z573,Z573⟩,Z1536,(R u112 Z2413 112),Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R u1 Z847 1) 21),Z1775,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3955,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1108 85),(R u37 Z1969 37),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z504,Z4058,Z504,Z504⟩,Z1363,Z2219,Z3351⟩,⟨⟨Z619,(R Z4162 u120 120),Z619,Z619⟩,(R u96 Z1580 96),(R u112 (R Z2483 u110 110) 112),Z3652⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3888,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z930 u81 81),Z1818,Z2798⟩,⟨⟨Z403,(R Z3977 u120 120),Z403,Z403⟩,(R u85 Z1168 85),Z2023,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z521,Z4093,Z521,Z521⟩,Z1404,Z2264,Z3452⟩,⟨Z692,(R u96 Z1635 96),(R Z2567 u58 58),Z3710⟩⟩,⟨⟨⟨Z146,Z3915,Z146,Z146⟩,Z982,Z1868,(R u64 Z2867 64)⟩,⟨⟨Z459,(R Z4017 u20 20),Z459,Z459⟩,(R u57 Z1239 57),(R u121 Z2093 121),(R u64 Z3172 64)⟩,⟨⟨Z550,Z4114,Z550,Z550⟩,Z1496,(R Z2325 u110 110),Z3521⟩,⟨Z743,(R u101 (R u65 Z1703 65) 101),Z2639,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z811 96),Z1755,Z2677⟩,⟨⟨Z190,Z3940,Z190,Z190⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1931,(R u121 Z2941 121)⟩,⟨⟨Z489,Z4042,Z489,Z489⟩,(R Z1312 u58 58),(R (R Z2169 u110 110) u122 122),Z3319⟩,⟨⟨(R Z587 u44 44),Z4146,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u96 Z1540 96),(R u112 Z2417 112),Z3610⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,Z902,Z1796,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z332,Z3961,Z332,Z332⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z508,Z4063,Z508,Z508⟩,Z1367,(R u112 Z2250 112),Z3399⟩,⟨Z647,(R u96 Z1585 96),(R (R u112 (R Z2487 u110 110) 112) u128 128),Z3660⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3898,(R u65 Z115 65),(R u65 Z115 65)⟩,Z954,Z1834,(R Z2802 u120 120)⟩,⟨⟨(R u1 Z415 1),Z3983,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1180,(R u112 Z2042 112),(R Z3129 u63 63)⟩,⟨⟨Z530,Z4098,Z530,Z530⟩,(R u21 Z1452 21),(R u112 Z2268 112),Z3467⟩,⟨Z700,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R Z2589 u122 122),Z3716⟩⟩,⟨⟨⟨Z156,Z3920,Z156,Z156⟩,Z1019,(R u37 Z1879 37),(R u57 Z2919 57)⟩,⟨⟨Z465,(R Z4022 u20 20),Z465,Z465⟩,(R u57 Z1251 57),(R u121 Z2106 121),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z556,Z4119,Z556,Z556⟩,Z1510,Z2346,Z3539⟩,⟨Z763,Z1724,Z2644,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3829,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u96 Z817 96),Z1761,Z2687⟩,⟨⟨Z264,Z3945,Z264,Z264⟩,(R u21 Z1082 21),(R u101 Z1937 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z496,Z4047,Z496,Z496⟩,(R (R Z1337 u92 92) u122 122),(R Z2192 u44 44),Z3325⟩,⟨⟨(R Z591 u44 44),Z4151,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1544,(R u127 Z2425 127),Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3872,(R u65 Z68 65),(R u65 Z68 65)⟩,Z920,Z1801,Z2753⟩,⟨⟨Z346,Z3967,Z346,Z346⟩,(R u21 Z1142 21),(R u101 Z1995 101),(R u121 Z3040 121)⟩,⟨⟨Z512,Z4082,Z512,Z512⟩,(R Z1388 u92 92),(R u112 Z2254 112),Z3412⟩,⟨(R Z665 u69 69),(R u127 (R u96 Z1589 96) 127),(R u121 Z2516 121),Z3666⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3905,(R u65 Z125 65),(R u65 Z125 65)⟩,Z967,(R Z1843 u44 44),Z2813⟩,⟨⟨(R u65 Z440 65),Z3995,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1214,(R u112 Z2055 112),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z541,Z4104,Z541,Z541⟩,Z1470,(R u37 Z2278 37),Z3491⟩,⟨Z718,(R (R u96 (R Z1658 u92 92) 96) u128 128),Z2594,Z3724⟩⟩,⟨⟨⟨Z173,Z3926,Z173,Z173⟩,(R Z1036 u92 92),(R u101 Z1890 101),(R u57 Z2924 57)⟩,⟨⟨Z471,(R Z4027 u20 20),Z471,Z471⟩,(R u121 Z1271 121),Z2135,(R u127 Z3252 127)⟩,⟨⟨Z560,Z4125,Z560,Z560⟩,Z1520,(R Z2353 u48 48),Z3566⟩,⟨Z774,Z1729,Z2648,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u112 (R u96 Z822 96) 112),Z1770,(R Z2694 u120 120)⟩,⟨⟨Z289,Z3950,Z289,Z289⟩,(R u85 Z1104 85),Z1958,(R u57 Z3003 57)⟩,⟨⟨Z500,Z4053,Z500,Z500⟩,Z1341,Z2196,Z3331⟩,⟨⟨(R Z615 u92 92),Z4156,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1553,(R u112 Z2468 112),Z3644⟩⟩,⟨⟨⟨Z87,Z3877,Z87,Z87⟩,Z924,Z1813,Z2770⟩,⟨⟨Z353,Z3971,Z353,Z353⟩,(R u85 Z1157 85),(R u101 Z1999 101),(R (R Z3076 u44 44) u58 58)⟩,⟨⟨Z517,Z4088,Z517,Z517⟩,(R Z1392 u92 92),Z2259,Z3436⟩,⟨(R Z670 u69 69),(R u127 Z1597 127),Z2557,Z3674⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3910,(R u65 Z129 65),(R u65 Z129 65)⟩,Z971,Z1854,(R u127 Z2852 127)⟩,⟨⟨(R u65 Z447 65),Z4006,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1222 96),(R u57 Z2070 57),(R u64 Z3161 64)⟩,⟨⟨Z545,Z4109,Z545,Z545⟩,(R u85 Z1487 85),Z2299,Z3503⟩,⟨(R Z723 u110 110),(R u37 (R u1 Z1677 1) 37),Z2616,Z3745⟩⟩,⟨⟨⟨Z179,Z3930,Z179,Z179⟩,(R Z1040 u92 92),(R u101 Z1898 101),(R u57 Z2928 57)⟩,⟨⟨Z475,(R Z4031 u20 20),Z475,Z475⟩,(R Z1282 u81 81),(R Z2142 u58 58),(R (R u127 Z3261 127) u128 128)⟩,⟨⟨Z564,(R Z4129 u120 120),Z564,Z564⟩,(R u96 Z1529 96),(R (R Z2406 u48 48) u63 63),Z3572⟩,⟨Z779,Z1735,Z2653,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3789,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u112 Z807 112),Z1752,Z2664⟩,⟨⟨Z186,(R Z3936 u120 120),Z186,Z186⟩,(R u85 Z1060 85),(R u37 Z1910 37),(R u121 Z2938 121)⟩,⟨⟨Z480,Z4038,Z480,Z480⟩,Z1305,(R (R Z2166 u110 110) u122 122),(R u64 (R (R (R Z3288 u32 32) u48 48) u63 63) 64)⟩,⟨⟨Z576,Z4143,Z576,Z576⟩,(R u96 Z1537 96),(R u127 (R u112 Z2414 112) 127),Z3598⟩⟩,⟨⟨⟨Z61,Z3861,Z61,Z61⟩,(R u21 (R u1 Z849 1) 21),Z1782,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z308,(R Z3957 u120 120),Z308,Z308⟩,(R u85 Z1109 85),(R u37 Z1972 37),(R u121 Z3027 121)⟩,⟨⟨Z505,Z4059,Z505,Z505⟩,Z1364,Z2220,Z3353⟩,⟨⟨Z621,(R Z4163 u120 120),Z621,Z621⟩,(R u96 Z1582 96),(R (R u112 (R Z2484 u110 110) 112) u128 128),Z3653⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3891,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z932 u81 81),Z1821,Z2799⟩,⟨⟨Z404,Z3978,Z404,Z404⟩,(R u85 Z1169 85),Z2024,Z3105⟩,⟨⟨Z522,(R Z4095 u120 120),Z522,Z522⟩,Z1410,Z2265,Z3454⟩,⟨Z694,(R u96 Z1640 96),Z2579,Z3712⟩⟩,⟨⟨⟨Z150,Z3916,Z150,Z150⟩,(R Z983 u81 81),Z1869,(R u64 Z2870 64)⟩,⟨⟨Z460,(R Z4018 u20 20),Z460,Z460⟩,(R u57 Z1242 57),(R u121 Z2096 121),(R u64 Z3174 64)⟩,⟨⟨Z551,Z4116,Z551,Z551⟩,Z1500,Z2335,Z3522⟩,⟨Z747,(R u101 (R u65 Z1704 65) 101),Z2641,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u112 (R u96 Z813 96) 112),Z1757,Z2681⟩,⟨⟨Z258,Z3941,Z258,Z258⟩,Z1076,(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨⟨Z491,Z4043,Z491,Z491⟩,(R Z1313 u58 58),Z2170,Z3321⟩,⟨⟨(R Z588 u44 44),Z4148,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u96 Z1541 96),(R u127 (R u112 Z2418 112) 127),Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,Z903,Z1797,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z333,(R Z3963 u20 20),Z333,Z333⟩,Z1128,(R u101 Z1986 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z509,Z4079,Z509,Z509⟩,Z1379,Z2251,Z3401⟩,⟨Z648,(R u127 (R u96 Z1586 96) 127),Z2488,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3900 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,Z956,(R Z1839 u44 44),(R Z2803 u120 120)⟩,⟨⟨Z429,Z3985,Z429,Z429⟩,Z1182,(R u112 Z2046 112),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z531,Z4099,Z531,Z531⟩,(R u21 Z1456 21),Z2269,Z3470⟩,⟨Z703,(R (R u96 (R Z1655 u92 92) 96) u128 128),(R Z2591 u122 122),Z3718⟩⟩,⟨⟨⟨Z159,(R Z3922 u20 20),Z159,Z159⟩,Z1022,(R u37 Z1882 37),(R u57 Z2921 57)⟩,⟨⟨Z466,(R Z4023 u20 20),Z466,Z466⟩,Z1256,(R u121 Z2109 121),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z557,(R Z4120 u120 120),Z557,Z557⟩,Z1517,Z2347,Z3559⟩,⟨Z767,Z1726,Z2645,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u112 Z818 112),Z1762,Z2688⟩,⟨⟨Z284,Z3947,Z284,Z284⟩,(R u21 Z1083 21),(R u101 Z1938 101),Z2999⟩,⟨⟨Z497,Z4048,Z497,Z497⟩,(R (R Z1338 u92 92) u122 122),(R Z2193 u44 44),Z3327⟩,⟨⟨(R Z612 u92 92),Z4152,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1545,(R u127 Z2427 127),Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,Z921,Z1808,Z2764⟩,⟨⟨(R Z349 u69 69),Z3968,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1144 21),(R u101 Z1996 101),(R u121 Z3041 121)⟩,⟨⟨Z513,Z4083,Z513,Z513⟩,(R Z1389 u92 92),(R u112 Z2255 112),Z3427⟩,⟨(R Z666 u69 69),(R u127 Z1592 127),(R Z2537 u81 81),Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3906,(R u65 Z126 65),(R u65 Z126 65)⟩,Z968,(R Z1844 u44 44),(R Z2830 u63 63)⟩,⟨⟨(R u65 Z441 65),Z3997,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 Z1216 96),(R Z2060 u120 120),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z542,Z4106,Z542,Z542⟩,(R u85 Z1475 85),(R u37 Z2284 37),Z3493⟩,⟨(R Z719 u110 110),Z1659,Z2604,Z3733⟩⟩,⟨⟨⟨Z175,Z3927,Z175,Z175⟩,(R Z1037 u92 92),(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨⟨Z472,(R Z4028 u20 20),Z472,Z472⟩,(R u121 Z1274 121),(R (R Z2138 u44 44) u58 58),(R (R u127 Z3258 127) u128 128)⟩,⟨⟨Z561,Z4126,Z561,Z561⟩,(R Z1521 u32 32),Z2382,Z3568⟩,⟨Z775,Z1730,Z2649,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3835,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u112 (R u96 Z823 96) 112),Z1771,(R Z2696 u120 120)⟩,⟨⟨Z293,Z3951,Z293,Z293⟩,(R u85 Z1105 85),(R u37 Z1959 37),(R u57 Z3013 57)⟩,⟨⟨Z501,Z4054,Z501,Z501⟩,Z1352,Z2214,Z3338⟩,⟨⟨(R Z616 u92 92),Z4157,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1565,(R u112 Z2470 112),Z3645⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,Z925,Z1814,Z2771⟩,⟨⟨Z376,Z3973,Z376,Z376⟩,(R u85 Z1159 85),(R u101 Z2000 101),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z518,Z4089,Z518,Z518⟩,Z1393,(R u112 Z2260 112),Z3437⟩,⟨Z671,(R u127 Z1598 127),(R Z2562 u58 58),Z3683⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3911,(R u65 Z130 65),(R u65 Z130 65)⟩,Z972,Z1861,(R Z2855 u120 120)⟩,⟨⟨(R u65 Z449 65),(R Z4009 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1225 96),(R u57 Z2074 57),(R u64 Z3162 64)⟩,⟨⟨Z546,(R Z4110 u120 120),Z546,Z546⟩,(R u85 Z1488 85),(R u101 Z2317 101),Z3505⟩,⟨Z724,(R u37 (R u1 Z1678 1) 37),Z2618,Z3746⟩⟩,⟨⟨⟨Z181,Z3932,Z181,Z181⟩,(R Z1041 u92 92),(R u101 (R Z1904 u69 69) 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z476,(R Z4032 u20 20),Z476,Z476⟩,Z1288,(R (R Z2143 u44 44) u58 58),(R (R u127 Z3262 127) u128 128)⟩,⟨⟨Z565,Z4130,Z565,Z565⟩,(R u96 Z1530 96),(R u112 Z2409 112),Z3574⟩,⟨Z782,Z1737,Z2655,Z3783⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
