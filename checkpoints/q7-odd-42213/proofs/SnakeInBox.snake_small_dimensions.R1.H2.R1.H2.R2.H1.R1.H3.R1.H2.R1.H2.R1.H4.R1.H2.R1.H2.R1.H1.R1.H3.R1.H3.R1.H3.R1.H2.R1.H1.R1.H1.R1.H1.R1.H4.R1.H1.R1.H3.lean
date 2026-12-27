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
private def s2722931 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106115624304800) (lf 3457383) (lf 9518817198302440767492)) (node (lf 47830836387863) (lf 941365585509941392) (lf 116560312827956) (lf 47830836387863)) (node (lf 125906229502117) (lf 1053968771944571074) (lf 138555109113976) (lf 125906229502117)) (node (lf 105015642742935) (lf 1024053) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 13355786375) (lf 7822338331541218279556) (lf 109961363914776) (lf 13355786375)) (node (lf 10330320810210796666888) (lf 188022327394326) (lf 116561118134336) (lf 10330320810210796666888)) (node (lf 792726454291169416) (lf 62129454243913) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12819341499) (lf 16712122584) (lf 12819341499) (lf 12819341499))) (node (node (lf 110512261177481) (lf 114912455614661) (lf 136350046027806) (lf 110512261177481)) (node (lf 837756402579759250) (lf 136903762043033) (lf 117661166649416) (lf 837756402579759250)) (node (lf 15906349229) (lf 1958123) (lf 15906349229) (lf 15906349229)) (node (lf 106115557073053) (lf 137454927200446) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 46731190542357) (lf 14027432133) (lf 12215189558) (lf 46731190542357)) (node (lf 10805829789) (lf 1827031) (lf 14362214486) (lf 10805829789)) (node (lf 106114751733905) (lf 2056439) (lf 106114751733905) (lf 106114751733905)) (node (lf 12953575607) (lf 3359031) (lf 12953575607) (lf 12953575607)))) (node (node (node (lf 1204359) (lf 1630403) (lf 3219847) (lf 1204359)) (node (lf 118207768879251) (lf 14698602707) (lf 12080513076) (lf 118207768879251)) (node (lf 56628540203047) (lf 1044961022799544484) (lf 56628540203047) (lf 56628540203047)) (node (lf 1107986125593821334) (lf 2040055) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 1122313) (lf 56630687899719) (lf 10201464856) (lf 1122313)) (node (lf 10330428900450345582600) (lf 9076798002144061571222) (lf 15772155968) (lf 10330428900450345582600)) (node (lf 1044931881915941000) (lf 66527500738633) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 9224227824150620029082) (lf 16980599003) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 6493974569610265067656) (lf 8560262142083443769540) (lf 12885426211) (lf 6493974569610265067656)) (node (lf 103914386186389) (lf 119311307448473) (lf 136352864600136) (lf 103914386186389)) (node (lf 12819226791) (lf 139104127590605) (lf 12819226791) (lf 12819226791)) (node (lf 139100905971869) (lf 8389533761) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 117110136283283) (lf 14027448519) (lf 14228455508) (lf 117110136283283)) (node (lf 10805813401) (lf 14967070935) (lf 15772450916) (lf 10805813401)) (node (lf 12148170899) (lf 2056403) (lf 12148170899) (lf 12148170899)) (node (lf 12819325111) (lf 3522871) (lf 12819325111) (lf 12819325111)))) (node (node (node (lf 10000343173) (lf 55531042054213) (lf 98965710602256) (lf 10000343173)) (node (lf 118208171532423) (lf 119311307415701) (lf 116560447045686) (lf 118208171532423)) (node (lf 127005338443943) (lf 9076870068535266394278) (lf 127005338443943) (lf 127005338443943)) (node (lf 66524279136309) (lf 2023655) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 92918464454791) (lf 118210990497927) (lf 116558702215196) (lf 92918464454791)) (node (lf 972861642219094152) (lf 14564384981) (lf 14227767363) (lf 972861642219094152)) (node (lf 1532079) (lf 136904835915945) (lf 1532079) (lf 1532079)) (node (lf 106115557187765) (lf 2072701) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 10403094675) (lf 8560262142083443753096) (lf 14362001443) (lf 10403094675)) (node (lf 8191210140077751713934) (lf 136903761928345) (lf 126458065109076) (lf 8191210140077751713934)) (node (lf 8781505959783715618958) (lf 1135037413930401964) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9298023808194401632412) (lf 3293443) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 117110136316053) (lf 14966972615) (lf 1925288) (lf 117110136316053)) (node (lf 12953329809) (lf 14966972575) (lf 15435956326) (lf 12953329809)) (node (lf 103915996881045) (lf 1728691) (lf 103915996881045) (lf 103915996881045)) (node (lf 12819226783) (lf 3457353) (lf 12819226783) (lf 12819226783)))) (node (node (node (lf 13221666949) (lf 117111478853765) (lf 11275534360) (lf 13221666949)) (node (lf 7895918115861830975622) (lf 117112082825364) (lf 136351656640566) (lf 7895918115861830975622)) (node (lf 1035923583082487942) (lf 1908841) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 35737953542169) (lf 16577650871) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 92918464454789) (lf 1646665) (lf 100066161770526) (lf 92918464454789)) (node (lf 120407194837147) (lf 14564384969) (lf 16643981379) (lf 120407194837147)) (node (lf 15906250925) (lf 128108474212521) (lf 15906250925) (lf 15906250925)) (node (lf 139100906021021) (lf 16980476092) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 1220629) (lf 1695939) (lf 917539) (lf 1220629)) (node (lf 35736342749209) (lf 1826911) (lf 136353669906516) (lf 35736342749209)) (node (lf 97318524493969) (lf 16040714415) (lf 97318524493969) (lf 97318524493969)) (node (lf 106115691405495) (lf 3375385) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 6641530511650192507012) (lf 62127843385361) (lf 100067638165556) (lf 6641530511650192507012)) (node (lf 99517413531813) (lf 14899871904) (lf 16644923512) (lf 99517413531813)) (node (lf 103366241058964) (lf 991317) (lf 103366241058964) (lf 103366241058964)) (node (lf 106115691421873) (lf 3539287) (lf 106115691421873) (lf 106115691421873))))) (node (node (node (node (lf 1106053) (lf 106115624206496) (lf 3506535) (lf 1106053)) (node (lf 47832447000599) (lf 14430150867) (lf 117659824472116) (lf 47832447000599)) (node (lf 125906229436549) (lf 13134568226422339960868) (lf 125906229436549) (lf 125906229436549)) (node (lf 855784546461073558) (lf 827477) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 11208417415) (lf 8412634141899923931268) (lf 116558433779736) (lf 11208417415)) (node (lf 10330428900450345598996) (lf 1540282755446259734) (lf 117660629778496) (lf 10330428900450345598996)) (node (lf 1044931881915957412) (lf 66527500755017) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12685107355) (lf 136905708339416) (lf 12685107355) (lf 12685107355))) (node (node (lf 110512261243017) (lf 119310502125765) (lf 1376291) (lf 110512261243017)) (node (lf 981886983952629915) (lf 14564368585) (lf 125357748158536) (lf 981886983952629915)) (node (lf 11879702695) (lf 1925347) (lf 11879702695) (lf 11879702695)) (node (lf 139101174472877) (lf 135255903944894) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 99516071190675) (lf 15906513101) (lf 12886278208) (lf 99516071190675)) (node (lf 10805829785) (lf 14967038111) (lf 136353804124246) (lf 10805829785)) (node (lf 797232803100295312) (lf 2023651) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 106115691307167) (lf 3408183) (lf 106115691307167) (lf 106115691307167)))) (node (node (node (lf 1597575) (lf 1728707) (lf 3416479) (lf 1597575)) (node (lf 100615582834823) (lf 14430134419) (lf 136351522422836) (lf 100615582834823)) (node (lf 56628540137479) (lf 1892455) (lf 56628540137479) (lf 56628540137479)) (node (lf 1107989974220062870) (lf 16712130791) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 40133852209157) (lf 118211393167559) (lf 136349643374616) (lf 40133852209157)) (node (lf 88520954929301) (lf 9076770979996205891734) (lf 12885819456) (lf 88520954929301)) (node (lf 10994736881380318609442) (lf 66528037642313) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 1548349) (lf 16980598971) (lf 1548349) (lf 1548349))) (node (node (lf 7674638256168252833928) (lf 7969930299079227113608) (lf 1597475) (lf 7674638256168252833928)) (node (lf 103914654638229) (lf 16711885001) (lf 138551887888456) (lf 103914654638229)) (node (lf 16040452263) (lf 139104127590573) (lf 16040452263) (lf 16040452263)) (node (lf 139100905906333) (lf 8121098305) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 117108525703317) (lf 14966989007) (lf 14362673238) (lf 117108525703317)) (node (lf 10805813393) (lf 14967070879) (lf 15301738596) (lf 10805813393)) (node (lf 12550856883) (lf 2056371) (lf 12550856883) (lf 12550856883)) (node (lf 12819325087) (lf 3375425) (lf 12819325087) (lf 12819325087)))) (node (node (node (lf 11074084997) (lf 117111747322053) (lf 116557896908816) (lf 11074084997)) (node (lf 118209782210711) (lf 118761551708356) (lf 117659958689846) (lf 118209782210711)) (node (lf 100616656707719) (lf 8781695141208057757862) (lf 100616656707719) (lf 100616656707719)) (node (lf 35737953558553) (lf 2023639) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 92919001325703) (lf 8486466157489772093634) (lf 125354795368476) (lf 92919001325703)) (node (lf 972865490711134344) (lf 119311441764553) (lf 14228676692) (lf 972865490711134344)) (node (lf 128655344124076) (lf 128108608430249) (lf 128655344124076) (lf 128655344124076)) (node (lf 106115557187741) (lf 16980590828) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 14161191059) (lf 1695949) (lf 15301640227) (lf 14161191059)) (node (lf 1318945) (lf 9150562459341049888920) (lf 14227955796) (lf 1318945)) (node (lf 1450033) (lf 1957999) (lf 1450033) (lf 1450033)) (node (lf 9298023808193998979228) (lf 3547567) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 117108525670533) (lf 16040714439) (lf 1376368) (lf 117108525670533)) (node (lf 7084274890716363292816) (lf 14967054497) (lf 136354877866086) (lf 7084274890716363292816)) (node (lf 103366241173668) (lf 1126035161941164210) (lf 103366241173668) (lf 103366241173668)) (node (lf 7084410014100092207262) (lf 3359063) (lf 7084410014100092207262) (lf 7084410014100092207262)))) (node (node (node (lf 13221798021) (lf 125907571875973) (lf 98966247473176) (lf 13221798021)) (node (lf 7896026205551489900690) (lf 118761551593620) (lf 138550679928886) (lf 7896026205551489900690)) (node (lf 1035927981531652230) (lf 62129454243941) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 66524816023605) (lf 2039929) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 92919001325701) (lf 12101532526851584983048) (lf 116558836432926) (lf 92919001325701)) (node (lf 120407060603027) (lf 16711885015) (lf 16644595832) (lf 120407060603027)) (node (lf 12684992677) (lf 136904835670185) (lf 12684992677) (lf 12684992677)) (node (lf 106115557138605) (lf 137455464202462) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 15944596496403) (lf 1794255) (lf 16643981347) (lf 15944596496403)) (node (lf 18143888220177) (lf 14967070935) (lf 138552693194836) (lf 18143888220177)) (node (lf 106114751783057) (lf 1076488969238724782) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115691405471) (lf 3473689) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 7822122132367603810436) (lf 14027448521) (lf 105565196386356) (lf 7822122132367603810436)) (node (lf 99517145063557) (lf 122060287901856) (lf 16913358972) (lf 99517145063557)) (node (lf 1499191) (lf 991285) (lf 1499191) (lf 1499191)) (node (lf 106115691421857) (lf 3318163) (lf 106115691421857) (lf 106115691421857))))) (node (node (node (node (lf 1204357) (lf 106115489988768) (lf 3539303) (lf 1204357)) (node (lf 47832447049751) (lf 14698586323) (lf 125356405981236) (lf 47832447049751)) (node (lf 1026915284316102788) (lf 130307766132933) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1107989974220161190) (lf 827445) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 13355901063) (lf 8412670172895966150788) (lf 117657945423896) (lf 13355901063)) (node (lf 10330428896601853558792) (lf 9076798002144061571270) (lf 125357211287616) (lf 10330428896601853558792)) (node (lf 8560081976655523119240) (lf 66528037642341) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16845873339) (lf 16712007896) (lf 16845873339) (lf 16845873339))) (node (node (lf 918828892453707908) (lf 128107132035271) (lf 12080021539) (lf 918828892453707908)) (node (lf 88521223397525) (lf 16711885013) (lf 126457259802696) (lf 88521223397525)) (node (lf 12819243183) (lf 2056427) (lf 12819243183) (lf 12819243183)) (node (lf 139101174472861) (lf 8389599345) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 117108257235091) (lf 15906480325) (lf 1597608) (lf 117108257235091)) (node (lf 10805829777) (lf 1827023) (lf 138552827412566) (lf 10805829777)) (node (lf 12282405043) (lf 2023635) (lf 12282405043) (lf 12282405043)) (node (lf 12953575599) (lf 3473719) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 1597587) (lf 1859779) (lf 3383707) (lf 1597587)) (node (lf 118207768879239) (lf 14698569875) (lf 138550545711156) (lf 118207768879239)) (node (lf 100617059377319) (lf 1612349146718330950) (lf 100617059377319) (lf 100617059377319)) (node (lf 35737953558581) (lf 16712130775) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 40133852274697) (lf 113812943986823) (lf 138548666662936) (lf 40133852274697)) (node (lf 119307280507029) (lf 9076798002144061472918) (lf 136352327729216) (lf 119307280507029)) (node (lf 1433773) (lf 136904835916005) (lf 1433773) (lf 1433773)) (node (lf 35738222026781) (lf 2056411) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 1234000593027235859) (lf 8560262138234951729288) (lf 13422362659) (lf 1234000593027235859)) (node (lf 88521357615255) (lf 14564270233) (lf 117661971955796) (lf 88521357615255)) (node (lf 16040583343) (lf 139104127393965) (lf 16040583343) (lf 16040583343)) (node (lf 7084401006900703232156) (lf 211114555015232) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 99516071190661) (lf 16040730831) (lf 15302197348) (lf 99516071190661)) (node (lf 12953329821) (lf 14967038159) (lf 136354743648356) (lf 12953329821)) (node (lf 12282388627) (lf 1859795) (lf 12282388627) (lf 12282388627)) (node (lf 12819292335) (lf 3506497) (lf 12819292335) (lf 12819292335)))) (node (node (node (lf 13221568645) (lf 125907840344261) (lf 136349106503696) (lf 13221568645)) (node (lf 118209782145159) (lf 118761551708308) (lf 125356540198966) (lf 118209782145159)) (node (lf 127005875314855) (lf 9076843046387410583718) (lf 127005875314855) (lf 127005875314855)) (node (lf 66524816023607) (lf 2023607) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 110511187370119) (lf 8486430125394151096454) (lf 136349911810076) (lf 110511187370119)) (node (lf 972865490711117960) (lf 136903762043093) (lf 14362894422) (lf 972865490711117960)) (node (lf 11879686309) (lf 136904835899593) (lf 11879686309) (lf 11879686309)) (node (lf 139101174472891) (lf 139105000063164) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 10403111059) (lf 1679555) (lf 15435874339) (lf 10403111059)) (node (lf 18144022470681) (lf 14967070875) (lf 15772319828) (lf 18144022470681)) (node (lf 62126769446929) (lf 16040911055) (lf 62126769446929) (lf 62126769446929)) (node (lf 1564735) (lf 3383707) (lf 1564735) (lf 1564735))) (node (node (lf 117110136348821) (lf 16040845519) (lf 16644374648) (lf 117110136348821)) (node (lf 303139) (lf 14899937488) (lf 138553901154406) (lf 303139)) (node (lf 103366241173652) (lf 1024121) (lf 103366241173652) (lf 103366241173652)) (node (lf 1581121) (lf 3473751) (lf 1581121) (lf 1581121)))) (node (node (node (lf 10134560903) (lf 125908377247941) (lf 100065759117336) (lf 10134560903)) (node (lf 7896026205551489900678) (lf 1761367) (lf 13087801408) (lf 7896026205551489900678)) (node (lf 128104984289447) (lf 57731273498697) (lf 128104984289447) (lf 128104984289447)) (node (lf 66524279119897) (lf 136905708339416) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 110511187370117) (lf 12101532530700077023240) (lf 117658348077086) (lf 110511187370117)) (node (lf 120407194820755) (lf 14564384921) (lf 16913031292) (lf 120407194820755)) (node (lf 15906218149) (lf 1117020816129425608) (lf 15906218149) (lf 15906218149)) (node (lf 106115557138589) (lf 137455464202430) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 15944596496389) (lf 1794243) (lf 16912449571) (lf 15944596496389)) (node (lf 35736342732825) (lf 1827035) (lf 125358687682646) (lf 35736342732825)) (node (lf 106114751766697) (lf 7584211025) (lf 106114751766697) (lf 106114751766697)) (node (lf 12953575611) (lf 3490073) (lf 12953575611) (lf 12953575611))) (node (node (lf 1237015) (lf 14027432137) (lf 13087703092) (lf 1237015)) (node (lf 125906229469349) (lf 14497218720) (lf 16643981424) (lf 125906229469349)) (node (lf 1396149973103861782) (lf 1024101) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 106115557105825) (lf 3514795) (lf 106115557105825) (lf 106115557105825))))) (node (node (node (node (lf 1597573) (lf 1614019) (lf 3482023) (lf 1597573)) (node (lf 100615582834835) (lf 14295916691) (lf 126455917625396) (lf 100615582834835)) (node (lf 1368103) (lf 1062977070778040484) (lf 1368103) (lf 1368103)) (node (lf 1107989974220161174) (lf 696373) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 7305658333200028598407) (lf 1630279) (lf 125354526933016) (lf 7305658333200028598407)) (node (lf 10330428900450345598984) (lf 8191327264458147414166) (lf 126456722931776) (lf 10330428900450345598984)) (node (lf 1044928033423917192) (lf 62129454227529) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16845889723) (lf 2072827) (lf 16845889723) (lf 16845889723))) (node (node (lf 96216999387271) (lf 128106595147913) (lf 12214255651) (lf 96216999387271)) (node (lf 103914654638235) (lf 14564368537) (lf 13422690376) (lf 103914654638235)) (node (lf 16040468655) (lf 1941613) (lf 16040468655) (lf 16040468655)) (node (lf 139100905971885) (lf 8389599297) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 117108525670547) (lf 15906480269) (lf 13423149128) (lf 117108525670547)) (node (lf 12953329823) (lf 1826975) (lf 126459138850916) (lf 12953329823)) (node (lf 12550840499) (lf 2023603) (lf 12550840499) (lf 12550840499)) (node (lf 12953575583) (lf 3506487) (lf 12953575583) (lf 12953575583)))) (node (node (node (lf 106662426886276) (lf 1613893) (lf 3211649) (lf 106662426886276)) (node (lf 118209782145171) (lf 1744981) (lf 105565330604086) (lf 118209782145171)) (node (lf 96218610196615) (lf 1612345848116068390) (lf 96218610196615) (lf 96218610196615)) (node (lf 31339772813337) (lf 16712130743) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 84122371432583) (lf 127008023060679) (lf 11275567132) (lf 84122371432583)) (node (lf 972865490711134356) (lf 9076798001593970114710) (lf 138551351017536) (lf 972865490711134356)) (node (lf 1532077) (lf 128108608659625) (lf 1532077) (lf 1532077)) (node (lf 35738221912093) (lf 2056379) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 10134659219) (lf 8560262142083443769480) (lf 14227767331) (lf 10134659219)) (node (lf 105014166282391) (lf 16711884953) (lf 125358553464916) (lf 105014166282391)) (node (lf 16040452239) (lf 1067481769849749676) (lf 16040452239) (lf 16040452239)) (node (lf 9298023808194401697948) (lf 3195139) (lf 9298023808194401697948) (lf 9298023808194401697948))) (node (node (lf 117108257235077) (lf 14027448463) (lf 15436415078) (lf 117108257235077)) (node (lf 12953329817) (lf 14967038111) (lf 138553766936676) (lf 12953329817)) (node (lf 1482805) (lf 1859763) (lf 1482805) (lf 1482805)) (node (lf 12819292319) (lf 3375433) (lf 12819292319) (lf 12819292319)))) (node (node (node (lf 11074183301) (lf 125908377215173) (lf 10200834072) (lf 11074183301)) (node (lf 6715326495144419672198) (lf 972894631594852500) (lf 12214730806) (lf 6715326495144419672198)) (node (lf 127004935774343) (lf 9076870068535266164902) (lf 127004935774343) (lf 127004935774343)) (node (lf 66524279136281) (lf 16577781975) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 110512261111943) (lf 8486466157489704943750) (lf 10603487262) (lf 110512261111943)) (node (lf 1269787) (lf 119311441764505) (lf 1597552) (lf 1269787)) (node (lf 12685025453) (lf 136904835899561) (lf 12685025453) (lf 12685025453)) (node (lf 139100906021045) (lf 16980590780) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 7748434236364146507923) (lf 1794253) (lf 1925155) (lf 7748434236364146507923)) (node (lf 18144022437905) (lf 1126021967331868826) (lf 14227996756) (lf 18144022437905)) (node (lf 106114751783081) (lf 16040911023) (lf 106114751783081) (lf 106114751783081)) (node (lf 35738356211743) (lf 3473683) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 117110136283269) (lf 1712209) (lf 16912810108) (lf 117110136283269)) (node (lf 319523) (lf 14899937440) (lf 1925232) (lf 319523)) (node (lf 99517749035156) (lf 991333) (lf 99517749035156) (lf 99517749035156)) (node (lf 96716463925156082222497824) (lf 3490135) (lf 96716463925156082222497824) (lf 96716463925156082222497824)))) (node (node (node (lf 11208302727) (lf 125908377182341) (lf 105563317338136) (lf 11208302727)) (node (lf 1253401) (lf 188022797295638) (lf 109964048269376) (lf 1253401)) (node (lf 128104984289445) (lf 66528037642343) (lf 128104984289445) (lf 128104984289445)) (node (lf 66524816023577) (lf 16712122600) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 110512261111941) (lf 12101532530700077006856) (lf 10604118046) (lf 110512261111941)) (node (lf 120409073901723) (lf 119311441666201) (lf 116561655005256) (lf 120409073901723)) (node (lf 12684992653) (lf 1941739) (lf 12684992653) (lf 12684992653)) (node (lf 139101174472885) (lf 137455464071358) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 29139004497941) (lf 1053962173398220994) (lf 12080971828) (lf 29139004497941)) (node (lf 35736342700049) (lf 14967038159) (lf 15772336214) (lf 35736342700049)) (node (lf 106114751766673) (lf 7584210993) (lf 106114751766673) (lf 106114751766673)) (node (lf 106115691372719) (lf 3309867) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 30238650343447) (lf 14027399313) (lf 109963242962996) (lf 30238650343447)) (node (lf 125905424130181) (lf 15504023779) (lf 16912449648) (lf 125905424130181)) (node (lf 1396146674501730326) (lf 1024085) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 106115624304816) (lf 3391845) (lf 106115624304816) (lf 106115624304816))))))
set_option maxRecDepth 65536 in
private def p2722931 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62a281c19508c1 0x61a0c1c18306ce 0x794099418b82ca 0x102c1ff41dd83ba) (w 0xf541f982a287ff 0xbb4152440b87b2 0x10341f945058726 0x103620683e087e7)) (q (w 0x141e051817d07b2 0xeea284c0830145 0x302285c36506d2 0xf62062c0c500a2) (w 0xa7e14f850d87e6 0x143e1d983690529 0xeca288c08502f9 0xe4c1544513874e))) (q (q (w 0xa9c1b282ac8a2b 0xab616f822b054f 0x145e03b8219052d 0x4ca28cc0e30165) (w 0x13220edc1db03c6 0x10820f1c2cf059a 0x78e0f1842b0596 0xa5228dc3a7076d)) (q (w 0x39c256451d80e2 0x6fc28d451f8882 0x39c17382f68a43 0xe9c0e383b68a47) (w 0x100420383f48a4b 0x12b419b84a48a4f 0x8bc155452988c6 0x14b610982928a57)))) (q (q (q (w 0xa9a297c3a70769 0x14ce17085318462 0xa6a29ac15d0265 0x3f40b945378426) (w 0x122403884d68a73 0x14f61c683a08a77 0xe8229fc1130311 0x5a40ba4541871e)) (q (w 0x6fc1db454380d2 0x151e1ca81868a8b 0x4ca2a4c1c9076d 0x4d4099454b8756) (w 0x12ee25d800e8a9b 0x4ca2a7c10d0305 0xe241cf41e983d2 0x154e07784a28aa3))) (q (q (w 0xb5a2aac2db0a61 0xe540c445578752 0x4ae1ef812a8ab3 0xb5a1efc3890741) (w 0x10a205dc28d0176 0x85c184428d8796 0x15761d383ba8ab7 0x157e0db81c70265)) (q (w 0xe7a2b0c16502ed 0x72c09945638716 0x5a402b45658372 0xfde1fe83f680af) (w 0x5ac09943e787ce 0x15a61f382a28acf 0x5fa2b5c3af0265 0x50c0ff43e787ce))))) (q (q (q (q (w 0x5940b9456d8292 0x15c60d383728adf 0x4ca1e9c3d307d1 0x4042b743e98222) (w 0x15d60d881328ae7 0xbac05cc0b905ad 0x5c0ba4577875a 0x4ee09d81748af3)) (q (w 0xf6c1f8c40707e1 0x15f61a583068af7 0x1424286c50d0541 0xf9c150457f8106) (w 0xd161a2856a87cf 0x15ae230819308c5 0x10e22c0c3a70779 0xa405344398102))) (q (q (w 0x161610f83088b07 0xf561ea83e102fd 0xaa21f0c21f0535 0x6ec2ba45878506) (w 0x73c09781d28aeb 0x73e16583a4825f 0x15d20e9c283052d 0x1626101820102b6)) (q (w 0x804102815f03b9 0x14f615d853c8b17 0xed41b5813502e5 0x9e411e41358272) (w 0x163e16283a08b1b 0x15e60b285790add 0x164614482db0549 0xe64047828b0555)))) (q (q (q (w 0x165604784ba8b27 0xe640f082e1077d 0x6fc27d85748b2f 0x6cc0e081328b33) (w 0x70617383be8367 0xe8e16583350745 0x28611e857b0141 0x1b405a801302ed)) (q (w 0x166e13e82fc8027 0xe72200c4070801 0x5d2203c38b065a 0x4e4102459d86d6) (w 0x16860ec81328b3f 0x168e1ca81e10309 0x136a2c3c2b10b0d 0x169e1ba85a586f2))) (q (q (w 0x16a62708229098d 0xc522a6c1450a99 0x59c2a643158042 0x1536102817502f2) (w 0x5ca2d5c071052d 0xdbc0bb45ad86de 0x16c616d82a68b5f 0x7a22d9c2e1054d)) (q (w 0x40c0bb41e983da 0xef40a581848b6b 0x52e1ca83a703da 0x5940c581490311) (w 0x4ee09d81768293 0x62a28ac2e10a29 0x14bc056813d03d2 0x52c2af817502e6)))))) (q (q (q (q (q (w 0xc3a056c39502ca 0x52c2af45b78452 0x85c08245b982ca 0xdca2ddc177052e) (w 0x2404d45bd80a6 0x76c101409b813a 0x8c0c2409d81ce 0x70c0da81328b7f)) (q (w 0x17040a385808b83 0xf1c1e584fe8b87 0x4cc0f583be8b8b 0xcfc1da41eb868a) (w 0x8040ba854d06d6 0xd841e1454d837e 0x152c1db43c18782 0x82411b43c3826a))) (q (q (w 0xd061a0835a846f 0x8d2119c2090465 0x83418042358412 0x89610382248603) (w 0x88a110c2070441 0xae41564223840e 0xd3e19f834e855b 0x62a1a8c33f06a1)) (q (w 0xe3c1cf435b871e 0x14ce15c85328b8f 0x4d22dbc31d0b6d 0xf440004135838e) (w 0x61e7800087a3 0xf72026c3d70099 0x102400043cf87fa 0xf461fd83d08003)))) (q (q (q (w 0x3a12cc259001d 0x81c007420b8416 0xf5e225800e840f 0x3a104c209001d) (w 0x954007420d841a 0x97612e800e84ab 0x3a1eec465001d 0x127400743fb8966)) (q (w 0x102625e800e87fb 0x3a225c4b7001d 0x11f40074465896a 0x36006825e801f) (w 0x97a003c00704bd 0x7e42e1400b8016 0x2c00684ba83f3 0x12ea12fc4f9000e))) (q (q (w 0x144223ec08b010e 0xf4c0be449d83ae 0xb74172800a8967 0x12de0a083b6896b) (w 0x9941b484bd869e 0x144628782950536 0x170e07e816902ed 0x133a2e4c1e90a8d)) (q (w 0x121a2e5c37906ee 0x7ca2e6c47f0452 0xe9c2ae83bf029a 0x174607d81768b9f) (w 0x174e24483250909 0x1756192832b0985 0x175e277832509fd 0x13ba25ec4bd0765))))) (q (q (q (q (w 0x81a2ecc37506ee 0xdec24245db850e 0x99425e45dd86ee 0x144c1d385df8526) (w 0x22c04383dc8bc3 0x7e40f28202810f 0x57c2d0408b8b82 0x7e6102820102b6)) (q (w 0x56c2f1c1df0405 0x8020fcc1f90b82 0x5c0b9408b8116 0x179e1b083b68bcb) (w 0xee41db81390a95 0x152e1d383be8273 0x5d400b813d0209 0xee41db836b02e6))) (q (q (w 0x57c0ad81328bd3 0x57e1c9854a82b7 0xf420f3c2ef03ce 0x341fe405b80b6) (w 0x14c2177c0070016 0x2542ca40918122 0xff60b2817487a3 0xff20f7c1ef0a95)) (q (w 0x6fc2b74531837e 0x6e00d82068b2b 0x14ae14182b30a55 0xbba2f5c0770811) (w 0x3410442ef8952 0x1c00584648953 0x7fa232c4df001a 0xf4415444df83be)))) (q (q (q (w 0x4ec2dd45ed8732 0x16ee28b816900d2 0xe6411880950555 0xf6c1f8823e8bdf) (w 0x17c60348294847f 0x4162b785790209 0x15ba202c3d30809 0xdac0bb45f3827a)) (q (w 0x8ac11884a88beb 0x34005844a8953 0x1a410445f789ee 0xc061a183008bf3) (w 0xd0e12780150491 0x5d22fdc069052d 0x5341a045e58bca 0x17fe0af855d0bfb))) (q (q (w 0x412300c28b0415 0x17cc1da41058b72 0x4161d385b9020a 0x88a21ec07f0879) (w 0x7b40c245f384ca 0x4340c24603821a 0xe3416083a08c0b 0x181e13d82fa8583)) (q (w 0x2d2304c271046d 0x11ca01ec03d00da 0x1602305c477078a 0x4f4297460d872a) (w 0x4f62b781650b92 0x59423881750156 0x4f2307c4710b72 0x4a09ec4710b72))))))) (q (q (q (q (q (q (w 0x183c09e8087015a 0x1502009c47102ca 0xe540454087859e 0x3bc238808b83c2) (w 0x21c23a819b08c6 0xf7a009c01308be 0x2b623a8087859e 0x80410281450785)) (q (w 0x11d40c8845f037e 0x4c2308471010e 0x66e18284bc827b 0x2b623185030159) (w 0x2b209ec013027a 0x4e009813d01de 0x11dc04383c508e9 0xc52009c4730026))) (q (q (w 0x98414040ad803e 0x2bc00e80b4827b 0x140e2d78308862b 0x5941c785bf06b5) (w 0xe9c2dc83b68a83 0x183e01181188b7f 0xf72308c1c50a35 0x61c0c2804f0046)) (q (w 0xe2c196839e87bb 0xa8c293830c865b 0xc3e293830e8547 0x152a293c2830525) (w 0xdfc23b46138712 0x17941ee83fc8c2b 0xf1423b43dd82ca 0x182e0df860a8c2f)))) (q (q (q (w 0x186616182170525 0xf7a1f9c3f30541 0x182c23a861b858a 0x182c1bf84688c17) (w 0xf02305c1bf08ee 0xe541ee461d828e 0x146c23b43dd83c2 0x11a230fc60b06fe)) (q (w 0x11d41ef861f058a 0x10641ee8461032e 0x7e21eec60b0026 0xe1c23441f981e2) (w 0x11d4230838f0b1e 0xf7422f819d031e 0x18521eec0130832 0x163c23484710b7e))) (q (q (w 0x66422f856b071e 0xf74231819f08ea 0xbd2009c0130832 0x20c150419f84f6) (w 0x7fc26f85a087bb 0xa4c00c829489bf 0x168607782f68ad7 0x5e40ba81690035)) (q (w 0x182e02f80a28037 0xa6a28ec2c70a39 0x5e230fc0730432 0xb941e0462181fa) (w 0xa5e10b82968c47 0xed61d381c30769 0x12cc1fc46258696 0xe9c0f881c08967))))) (q (q (q (q (w 0x9cc2ae46278712 0xa9401282a88c53 0x18ae132834e804b 0x29a316c38d073d) (w 0x17f41df462f805a 0x18c61c485fd8776 0x14b216ac2d505ed 0xa52319c2830566)) (q (w 0xda4012463580d6 0xb8c048463786c2 0x9f410a824a8123 0x18ee10b829a8c73) (w 0x2a31ec2870415 0xa522aac2ad0aaa 0x18e42aa463f850e 0xd601a808d0462))) (q (q (w 0x155602780530a29 0x166a2abc2db0aad 0xeb416b463981a6 0x9b41e0464185ba) (w 0xa14320464384d6 0x191e01282088c8b 0x192614983690765 0xd42325c26104c6)) (q (w 0x8d4152464d8282 0x149e10b85268c9f 0x165a328c2890551 0x1c40bb4597874e) (w 0x3f403181768ca7 0x195e07e85608cab 0x136a32cc2910611 0x140232dc4a10792)))) (q (q (q (w 0x197627e84ad0792 0x2c003800d07f5 0x59c0b944d589aa 0x14d2330c0fd0cbf) (w 0x8411b453582ae 0x198e124825104e6 0xe72295c3970a55 0x1a402b4665858a)) (q (w 0xa242ab4057850e 0xda41b281c08aaf 0x9ec13e800a8ccf 0xc8c19584f08cd3) (w 0x18360f4860c8cd7 0x1034336c08302f9 0x5040d081328cdf 0x17da338c3b70766))) (q (q (w 0x182a2fbc4f7000e 0xb2405a40d581aa 0xcdc221460b8086 0x19d607e84528ce7) (w 0x15e40ba804f07ad 0x15040c2810d0abe 0xe3c0b2845706b6 0x7a407c81048cef)) (q (w 0x115c0f6855f02e6 0x69c2de467982ca 0x45409983d70602 0x59422b80f90226) (w 0x3f422141a7871e 0x7b42af81730cf2 0x110a0f6c16508ae 0xf7a0f6c1ed0cee)))))) (q (q (q (q (q (w 0x3e40f445bd8596 0x15062a084570cef 0x19e622e83c908b1 0x15041eb467b83da) (w 0x15e40ba8173009e 0x77c302454182ca 0x110c2a085750c0b 0x59422b867b0892)) (q (w 0x19e42244541871e 0x7b40a484570aea 0x69a0f6c38f0a82 0x5d40b9844301fa) (w 0x5240c481ed0af2 0xe3c0b2854106b6 0x7b603b85d0834f 0x116a04ac0950a7d))) (q (q (w 0x7fa1adc1a7078e 0x110c086811d0aea 0xd6c22481e10b46 0x137a08ec16508ae) (w 0x6fc2ca80f9023e 0x110c08e845d08ae 0xd6e1e58458823b 0x47422481a708b6)) (q (w 0x137e1ad8448823b 0x15d422e83c70891 0x18c03683d68a7f 0x4cc18085708a83) (w 0xc0622b80f901fa 0x15c60b281a102e5 0x4cc0b981c70a7d 0x115c02983010ae2)))) (q (q (q (w 0x62408a818b0292 0x14e0d3845b02ca 0x15c409981370bc9 0xf5c07d80110252) (w 0x5240c5811300a6 0x4740b284570312 0x3ec008812680a7 0x7433b812681f7)) (q (w 0x115c0c080fb07ae 0x117207dc04f023a 0xde42274115878e 0x61401183d703da) (w 0x594029804f01f6 0x14e1ca81a708b6 0x45207dc1df0a9d 0x69c22d84570abe))) (q (q (w 0x44c02a8098822b 0x59408a81748133 0x5941ca860300a6 0x115c2ba8174822b) (w 0x454224805302ca 0x14c08685a280a7 0x110c0b281150892 0xcc017816280a7)) (q (w 0x4d40a2808d0166 0x153410282010a82 0x116a059c1bf01de 0xb842a541158582) (w 0x2cc26f411d8726 0xdc40bb40b3822a 0x21428c8436822b 0x197c29a413580fa))))) (q (q (q (q (w 0x6fc0778205023e 0xf2c224411f88ae 0x116c22c8443023e 0x1504057411f87be) (w 0x4d421b803301c6 0x14c223807d010a 0x194c1818674815f 0x143c1b8820f068e)) (q (w 0x113c03882950536 0x5fc1f183ff06f2 0x14c22380f501ee 0x110c05783df08b6) (w 0xf0a057c0b308a2 0x6fc077820502ae 0x110c05781950892 0x116c029844708ae))) (q (q (w 0x150400d40af87be 0xc9422c40b38abe 0x38e05783df08b6 0xc2408881170165) (w 0x115402182ff024e 0x1164195831f089a 0x115c071845301fa 0x2bc08f83df08b6)) (q (w 0xde422d40438886 0x10c163844f059e 0xdac29c84428087 0x6fc1bb84530a8a) (w 0x116a057c35b0892 0xf72059c0af0aa2 0x8a4071c40307ee 0x114c22a84510b6e)))) (q (q (q (w 0xcdc198853d089a 0x116c05984430676 0x3dc0218417015e 0x1542021c053088e) (w 0x99411040538676 0x2ce3398550815f 0x1174059837d08a5 0xf1422e40b38086)) (q (w 0x1164059845b0086 0x3bc038860a8087 0x3d614385ba8167 0x114a07bc1b10cc1) (w 0x10c2228337070a 0x116a08fc4430aa2 0x10c222811f06f6 0x47e13582fc8087))) (q (q (w 0xbda09ac0ef0b42 0xae4048418b85c2 0x65615985268123 0xd204ac3990129) (w 0xe4c2ff4035857e 0xc4c1b18316834f 0x8860b48654838f 0x1052135c2870be1)) (q (w 0x12ea159c4750082 0x165215fc475006e 0x17402d42c181f2 0x16742a4405b8086) (w 0x72603a805d8392 0xbf2167c2650771 0xe540f7430184fe 0xa7e14f80a283df)))))))) (q (q (q (q (q (q (q (w 0x292181c2290619 0xa82189c1970106 0x1dc2fc42a18452 0xb1c07780b4862f) (w 0x13ac19484c6864b 0xd5c0e343298baa 0xd1e08781208677 0xa4a08fc11f05ed)) (q (w 0x84153435b8562 0x8bc2c843c3803a 0xd2c1d943c7872e 0x10c00043d7897a) (w 0x10e021812a8003 0xa7a095c3890ab9 0xfde03083e38106 0xa2c1cc808f0551))) (q (q (w 0x100e1b583b287ff 0x4c609681310399 0x60c2e4810d0acd 0xf2c1e284ae882f) (w 0x1bc164829a886f 0x4412542c98432 0xa62221c2190536 0x63c336444580ee)) (q (w 0x112619b8550888f 0x61a0e7c335039d 0x144a19ac1850c1e 0x113627d833f867e) (w 0x113e00c80510411 0xd6a228c3310ac5 0xa0c2b5435b8506 0x11561b3817288a7)))) (q (q (q (w 0x115e274833708e1 0x115c19f837d09f5 0xf14226433f8aa2 0xcfe27b833f09f2) (w 0x7ba039c07307c1 0xe442ae41ef85ce 0x165400b807a889b 0x6fc2f440178a62)) (q (w 0x106c290842c80f7 0x7640ef813288af 0x183222cc33f030e 0xcfc0f4445b867e) (w 0xe540f0854a83d3 0xe540f083be88bb 0x11e422e847a88e3 0xe441ab855c88f3))) (q (q (w 0x146c253855f095f 0x772253c33f0a42 0xcfc09941dd867e 0x76e19f81da8267) (w 0x15d226fc33f0ac9 0xcfc0d944e9867e 0x27619f809c8367 0x157a27bc33f0b81)) (q (w 0xcfc0f544f9867e 0x13ee19f85b883d7 0x1a287c33f0b11 0xcfc2c54007867e) (w 0x4e619f81388a33 0x2a0adc33f02b5 0xcfc006400b867e 0x12d619f84b4801b))))) (q (q (q (q (w 0x16fa082c33f0209 0xcfc0454527867e 0x12a619f84a88117 0x7e201ac33f0069) (w 0xcfc33841f9867e 0x14d619f85348a73 0xfa229fc33f0cd1 0xcfc20b43e9867e)) (q (w 0x105e003800e867f 0xbd41d9827d069d 0xefa292c3a70a4a 0x10222a0c39503d2) (w 0x9ec29f8007001a 0x98c25e454d84fa 0x8040ab81b28a9f 0x6ce07681e10406))) (q (q (w 0x8142afc1bb03b9 0x77410045638406 0x158c0ab815d09d2 0x105a2b2c0ef0ac7) (w 0x77220bc00d0016 0x159e100820502ba 0x80a2b8c3c50919 0x70c0da81dd0a6a)) (q (w 0x76429a42038ace 0x178a2b3c2050402 0x159c0da84f70a6a 0xff627d83fc8acf) (w 0x15d61b381670b9d 0x15740a683a70a71 0x33404c4579877e 0x4cc0b581a9030a)))) (q (q (q (w 0x140a04cc395067e 0xd5c29c416b8672 0xe440d4c55d0a96 0x140e1e58496867f) (w 0x15d42c4c1f10a95 0x18840bb84f906ce 0x43c093457581fa 0x16761a983c08b17)) (q (w 0x107a2dbc4df0a35 0x140c247428d851a 0x123e0898558883f 0xd1206ac08101a9) (w 0x3f42b7434582ba 0x55c0ae80988a07 0xeea04cc1e103fe 0x8de11b827104e6))) (q (q (w 0x13a404c834503fd 0x7842d1810d0ac6 0xd5c2c0409982ca 0x3f40b541e18722) (w 0x22e077808a82d7 0x11620ecc1d90265 0x14d409442718bce 0xd1607e80f70672)) (q (w 0x2720edc15d03b5 0x77c0ec409d8a6a 0x13e40a2812083b3 0x10d4030842a8ab3) (w 0x16ee30284e88b73 0x12ea2acc1710ab1 0x1b4031847d091e 0x123e0b285ba88fb)))))) (q (q (q (q (q (w 0x13ba23ec16508f9 0xcdc2e345bb8a4e 0xc3c1ee45bb8b76 0xecc13182f8861f) (w 0x16fe1d382e7097a 0x97a1a3c3470975 0xd2420142eb85d6 0x15d417282dd04be)) (q (w 0x18722bac0fd02ee 0x43c25a81210ab2 0x146c1d984f90692 0x4ca2acc3a701fa) (w 0xf2427e45c18afa 0x19842d685c08b93 0x49c094814309f2 0x13e41b385888b83))) (q (q (w 0x3422c4c17902ee 0xafc2c540d1829e 0x5a400c82070266 0x16b40b983090afa) (w 0xce407e866102f2 0xec0198408829f 0x6fc2c485ce8afb 0x5dc1b38179036e)) (q (w 0x162e1a7852e8b13 0x10ca2e0c0fd0b81 0x17602c806100ba 0x17460a0826506a1) (w 0xc241838019015d 0xd8c1b381770033 0x59c07c8132815f 0x19321b3c17502f2)))) (q (q (q (w 0x81a10ac307042a 0x97a0b5c16b0b86 0x8fc05345778aee 0x170e0a68538847f) (w 0x8f22eac3a70381 0x11f41fe45e387e2 0x7d432e43fd8a02 0x12b223ec3b106f2)) (q (w 0xff41bc847d0aca 0xff61bc84990856 0x171c19b8383084d 0xff61fe8087083a) (w 0xa741d880990cb9 0x140220ec379013e 0x126420e83790a4e 0xe0c275441d86f2))) (q (q (w 0x11f62e383370792 0x11f404c83830a51 0x27c14e85c706f2 0xe0c24a4099883a) (w 0x107404c8551066e 0x11f61c185ba8133 0xcdc07e80af073d 0x14c1c184950a53)) (q (w 0xff420e809908fa 0xd542264099851e 0xff61c184ec86ab 0x1b425d80330ab1) (w 0x5ec1fe82210aea 0xde428081f506f2 0xbfc197801880db 0x886264822909e6))))) (q (q (q (q (w 0x75c1e080d10881 0x13c02881f703aa 0xacc01f82bf02aa 0x53c2e081ab09f2) (w 0x3f42c482210672 0xf3c1f6838309da 0xfdc2bf850905b2 0x10ac2dc819301ba)) (q (w 0x10d40bd828f00da 0x140427e83a70a92 0x1484256405186f2 0x2641bf850100a2) (w 0xb9412f405186f2 0xbc4175406d85ba 0xdfc1c184ee81a3 0x139a0a7c551066e))) (q (q (w 0x152421942218892 0x64c2bf83a701ba 0x884114842700ba 0x53c04384510706) (w 0x17614780530a52 0x26402e83830985 0xa3c02880530a52 0x2660a7805080bb)) (q (w 0x14a429083830949 0x17404c8053051e 0x12cc150405180a2 0x2661c1848480bb) (w 0x17630981d500b9 0x14424584490131 0x9f412f405186f2 0xd8c184409984f6)))) (q (q (q (w 0x46e0a1811a829f 0x1420a1c3370739 0xb7412f4221870e 0xace06c80a28543) (w 0xe92175c337073d 0x78c2cd42f1866e 0xd642bb439d8992 0x7c41df83c106ca)) (q (w 0xecc1db834909be 0xd2c29743cf874e 0xecc1a480d087db 0xaca068c3a7079e) (w 0x14e40e042b38102 0x76c10043cf8c4e 0x4e20edc0e7040a 0xb442334139828a))) (q (q (w 0x18940ee42d18742 0xb421fec3bf07ef 0x9d42a542d18712 0x117a1dec3a7077a) (w 0x107611083870a42 0x7c427c83ed03d5 0x107423141eb8a96 0x88423a441d8442)) (q (w 0xc9c27e442786f2 0x40c184443389da 0xd5c188421b8436 0x70c0ee81e08623) (w 0xfa418841e189ee 0x116a188c3910266 0xd042c043e986ae 0x11361a483b28683))))))) (q (q (q (q (q (q (w 0xd0223ec38708bd 0x6840e64341877a 0x12562a783b2890b 0xa82259c2a105ed) (w 0xd2429c83bf077a 0xe9c28d83b30262 0xf1e15c83c68543 0x114a0f6c16503d9)) (q (w 0x66c1d244538562 0xb141b2829304ca 0x66e2c783610766 0x10ba1d2c31d0605) (w 0xcb423644c38a92 0xfb40f444df8706 0x52c19a810509f6 0x137c23e8165071e))) (q (q (w 0x12f431c83e2820b 0xe9c165852505b2 0x118400984190746 0x11f4082838908ce) (w 0xb9c0f5414b85a2 0x15fc06e84c283d7 0xb4600983a7083a 0x8a416880870831)) (q (w 0x4140a5846f08c2 0x416110847d09be 0x2a606f802d0151 0x1a06fc10508e9) (w 0x28a082c27d04f6 0xf541ec414b81ba 0x37e11080de85a3 0x181a19ac11f0965)))) (q (q (q (w 0xe7419a43a385ca 0x1064030842e866b 0x11f404383a70a92 0x6840f9406181be) (w 0x13e206fc1310682 0x18423a4131895e 0xb742fb40618442 0x131c18f84c483e7)) (q (w 0x1861bc8060863f 0x102c051434188d2 0xf56142825e873b 0x146a1f1c0670c7d) (w 0x12dc28943ed83c2 0xb0c180440b874e 0x80409c82048603 0x80619885c68273))) (q (q (w 0xf6a102c1450265 0x2a401682790bc6 0x94414280988153 0x26610c803f0ad6) (w 0x8661c583310cc9 0xf6e2db840b07d1 0xdac1b885df0805 0x6b40d7804287d3)) (q (w 0xe4417381a88087 0xe2c33241a9874e 0x12b410c84a0835b 0xcbc2df8440835f) (w 0x6a422044038662 0x6b40d4843a883b 0x1841598403083a 0x10720d6c0a301a6))))) (q (q (q (q (w 0xe2c2ea42198432 0x75410c84d90876 0xf642068447093a 0x18404181af035a) (w 0xb0c31d41ad831e 0x2c0068206835f 0x12b210cc21f043a 0x2e20cec19d0332)) (q (w 0x144205cc3a9050a 0x10e2159c2c3035e 0x68c0e6438b8106 0x12602380488807) (w 0x986130826d0015 0x1272111c2230525 0x2160c680850ad2 0x132207cc0f902e5))) (q (q (w 0x48a0c6c415005a 0x1e414c441d82e2 0x34003800b0416 0x14e2217c3490432) (w 0x188a0f8c3a703e2 0x36c31741e583ca 0x88e2b582228873 0xbf2230c2290545)) (q (w 0x177223ec2c701de 0xf2c23144b38a42 0x1c4288446388e6 0x82c14944b7858e) (w 0x12d410c8007001a 0xd2416385a105ba 0xdec22f44b58a26 0x18d420144c38a42)))) (q (q (q (w 0x146c14286410a3a 0xf2c1774403858e 0x130c23144c58bee 0x974017804888c7) (w 0x1261638134805f 0x13dc09ac35903c9 0x147424241e58a36 0x3a413686430a16)) (q (w 0xb94163811f05ea 0x11f425a8494890b 0xdec22b447d874e 0x38c18644578762) (w 0x121c2e683c106a6 0x102c1bd83ed03ba 0xdec23c40e38a42 0x38e29081f501c6))) (q (q (w 0xfb418fc66b063d 0xb7430c845701c6 0x11f4259842f050a 0x38e28986110a42) (w 0x151407e836b02e5 0x7940714173837e 0x7961bb84ea81c7 0x79222bc3770949)) (q (w 0x79607184570796 0x43c0188047004d 0xa04119813304ba 0xa6417c8391043e) (w 0x324063809b0b9e 0xd241d380b90176 0x102c20182dd0a26 0xa1432081a30c32)))))) (q (q (q (q (q (w 0x7542ce40278a36 0xf4c200817d0606 0x11e1ee83f907ea 0xa7426384f10b52) (w 0x11a05cc1970106 0x20c253849f0452 0x4c405c4047832e 0x9c0e680470796)) (q (w 0xb74231829d02f6 0xa3428d86410346 0x131420182850c32 0x102c28981e50692) (w 0x150420f402781c6 0x131416e80270177 0x7941a4840b074e 0x1222013c0e30a26))) (q (q (w 0xdec23d40c986f6 0x32607180c90796 0x11a098c2c3033d 0xd5406480b90796) (w 0x102c28d8485051a 0x9c07182e50262 0xe9c01382e50176 0x18f2013c0e30816)) (q (w 0x9442f08037007e 0xca424a82650586 0xc6428983a7097a 0xb9416e84c4806f) (w 0xd54098831e808f 0xbfc0d183108173 0xa143208619063e 0xd2402380b9098a)))) (q (q (q (w 0x102c0138319006e 0x118c07185130a36 0x122c1c284ec804f 0x132023c521006f) (w 0xac00083030802 0xfcc08583d9014a 0x8a40c78083061e 0x2dc264849906a6)) (q (w 0x190430c845d0782 0x11c217828505ba 0x102c0ee85130972 0x10ac02f83ed09e6) (w 0x146c27b813508fa 0x184421a85210916 0xae14286188003 0xc8427684c9085e))) (q (q (w 0x103c23e80010636 0x14841e684f3026a 0x7d41f684f70c22 0x144c01384fd0762) (w 0x9c01b40018a36 0x1040ac8346806f 0x1444079807702e2 0xe9c25e82c30b36)) (q (w 0x146c27c84b70392 0x1444179804a8083 0x54c02c84150052 0x7dc0a58439014e) (w 0x132433783eb07b2 0x75c02b84750082 0xb9c220809b0186 0x95c24a81ab053a))))) (q (q (q (q (w 0x144c1d384bd04ce 0x37428d81b702f6 0x12b40c981c9086a 0x10625b842b0106) (w 0xd940ac841d0531 0x6dc0e485cf01e6 0xa6402c80a8808f 0x7c40728667082a)) (q (w 0xc3c23a8107008e 0x13cc19e84c90452 0xbe417a84af0586 0x13e421581930082) (w 0x13f40bd8037096e 0x9c00084ad0a36 0xe9c25e8265092a 0x2ac2a340378a26))) (q (q (w 0xb1c1f4851105fa 0x1e2020c3a7092a 0x17c14f4047809e 0x7a41df82d9086a) (w 0x2041ca83a70816 0x674256844101b2 0x1322025c48b0856 0x32c159404d88c2)) (q (w 0x13cc02682c30b36 0x116c1a9851b07b6 0x102c0f483bf05b2 0x11040408395074e) (w 0x7bc025404d83de 0x13ec20581e90082 0x7a4020842b009a 0x9c25e80370932)))) (q (q (q (w 0x4205851b074e 0x100c242825e806f 0x52a020c40b0a36 0x13cc26482290a1a) (w 0x17c1b283910c32 0x12b40c984350542 0xd24020842b0106 0xc42025c48b0a26)) (q (w 0xc0c27982ff065e 0x11d407583010992 0x7dc1af8155082a 0xf94206840107d6) (w 0x11040eb80d9093a 0x13f402580d10372 0x64c28d81ab0816 0xd24020842b095a))) (q (q (w 0x9c0008513006e 0x186409883d48097 0x4941ec8582809b 0x8ea02bc14707e6) (w 0x49401480a70af6 0xc1402b83c1028a 0x156202bc229041e 0x2a425d84150062)) (q (w 0xa64222805900d2 0xd940f585ce8137 0x3f408380570136 0x13cc1148475061e) (w 0x13e421a80dd095e 0x20c02581c9036e 0x146c27e817b0326 0x1b402684c9095a))))))))) (q (q (q (q (q (q (q (q (w 0xdc1a480410856 0x601380010a26 0x12641ca81e90a95 0xdc1a4806d0002) (w 0x62058513004e 0x94404c8287057d 0x11d426482c30a5a 0x12542768265064e)) (q (w 0xde18c84fd097a 0x1324190833f09e5 0xdc1a4806d009a 0x13f41d385130002) (w 0x3e42c54001804e 0x9e25e836b037e 0xde161827d05e9 0x88a020c3a70979))) (q (q (w 0x12e24a864b06d2 0x13610c842f0c91 0xda4226800b0415 0x13414983e300e6) (w 0xc84237404d8432 0x202bc47308ce 0x1b61a080018336 0x18400085cb09b1)) (q (w 0x18c4129804080e7 0xe9c1ef820305e6 0xd6429c404188a2 0xb64318812b0a96) (w 0x2661c483a7010a 0xd4c22384050749 0xb9c0e0812b03aa 0xe241d380990876)))) (q (q (q (w 0x403084d10452 0x20428680d48133 0xd4c16c82a28137 0x72c129845b0c62) (w 0x26c218851b097a 0x12440f7843b0102 0xc9c26882290132 0x18426b83a7099e)) (q (w 0x89c04240998002 0x444257833b05b2 0x17c21d84310b6e 0x80424881ad0352) (w 0x21c21180990662 0x18400080410942 0x10c0fb405f8736 0xe741af83eb00b6))) (q (q (w 0x20c06e82a30cde 0x10e187810b0212 0x75c02182d900b9 0x8a426984b10876) (w 0x20c00080610942 0xe2422884d1079e 0x152421880870846 0x403084d7074e)) (q (w 0x10c29384908087 0x1144268831d0082 0x4267805f0902 0x149c240404380c2) (w 0x108c0c981990922 0x10c02084a1010e 0x425f807300da 0xdec240404180c2))))) (q (q (q (q (w 0x104030804382e6 0x135a02dc00100da 0x16c250805d8796 0x1b202dc00100c2) (w 0x16c26c80410892 0x172a020c00100c2 0x14c26c405b8002 0x104000806100b6)) (q (w 0x73c26c405b80da 0x17402184a080bf 0x4030806d00b6 0x4020805b00be) (w 0x3f42ca400180c2 0x10e003820a8083 0xa9202dc2e503e5 0x16d202ec2e10572))) (q (q (w 0xac4152405f80ee 0x31c060406d8506 0x15606680550346 0x86c25d4073876e) (w 0x1de0488245092a 0x21612b825b0501 0xea404286190929 0xf5c03b81cc8133)) (q (w 0x19441538363076e 0x155c03980bd017e 0x39c07083a904ae 0x26203bc2f505ee) (w 0x26e26c8099850a 0x18427180770501 0xbd412b825b0136 0x125203bc2f701ca)))) (q (q (q (w 0xea4042809b839e 0xbdc07282f500ee 0x2161e584e080ef 0x19440a7810304b9) (w 0x2441538241048a 0x21604284a2814b 0x1dc0008495014a 0x73406680bd05ea)) (q (w 0xbdc07380e1017e 0xea41db83b30282 0x39412b825b0502 0x212052c2f505ee) (w 0x1dc00080a50aae 0x69a03bc2f701ce 0x2411a40a5878e 0x68c02a80c1054e))) (q (q (w 0x1cc32840a9876e 0xea412d80a9072e 0x1ce2ab807705ee 0x96c03980eb0501) (w 0x1ce17a82f704ae 0x5041a784070c61 0x1cc27183b70766 0x1841d4825704b6)) (q (w 0x29427140a986f2 0xea412d80a90136 0x26e1bc806105ea 0x312052c0010999) (w 0xa1414a82d70346 0x1cc1db80a50752 0x26c03b82f70752 0x428a84cc80e7)))))) (q (q (q (q (q (w 0x26417b82d700aa 0xbd4039809b04fe 0x29202ac3a9076e 0x9fc04c80550512) (w 0x15604d82f500e6 0x11c2039c37b0905 0x9c203bc3a905ba 0x2660b281bf0582)) (q (w 0x58c2b685e70309 0x6fc08081d903fe 0x1ec0fc859502ca 0xee429585f280f7) (w 0x70c08c846906b6 0x23c22c8189025a 0x5b400480050732 0xa9204dc00108d6))) (q (q (w 0x1e414a40a98456 0x2ae14182b108a6 0x26c234861108d6 0x13204dc07b0002) (w 0xac422985ed05be 0x191a05bc4e30506 0x13416f806d07fe 0xe6414182b108a6)) (q (w 0x11a403b846b0173 0x1ee000807b0136 0x2dc05c804100e5 0x1ec00080770082) (w 0xddc27140418336 0x10400084dd0336 0x6fc167802680e7 0x7ec167800c804f)))) (q (q (q (w 0x23c1ff818705be 0x6cc2b380ab02da 0xe64158835b004e 0x1ec03b804100e6) (w 0x9c2cb84cc804f 0x13c04c40278002 0x120a00bc531002e 0x165c0d98017070e)) (q (w 0x5e0138061051e 0x5c013806108d5 0xb7c15c80a8802f 0x22c2cb8016804f) (w 0x119403084d4802f 0x1ce1c9855c8083 0x1de07782bd0315 0x17203dc2db00a9))) (q (q (w 0xc04b405d8726 0x26610c82928117 0x76c0dd81b10139 0x82c15240138026) (w 0x184248409b8412 0x13a41b3409d8926 0x14d407b833c8153 0x120a055c121024e)) (q (w 0xb8403940b78002 0x2e60c8817c80e7 0x12ea05dc2e10b0d 0xaec15240bd8796) (w 0xb8405e80bf871a 0x2fa05ec20b0412 0x2fe105820905c2 0xaf40f3845d012d))))) (q (q (q (q (w 0xa9415783c50812 0xe4c05f84bb05c2 0x82412e80bd05de 0x2f6105825504b2) (w 0xe242c7837f07f5 0x420483c504be 0x95412c80bd08ca 0xb1c14d40bd84ba)) (q (w 0x30616f8024817f 0x1402061c2db0049 0x44c09040c58002 0x326000865c818f) (w 0x2f2065c3c509c9 0x34066c5f7000e 0xa9a068c27d0a7e 0x17ea06ac27304ea))) (q (q (w 0xb6c32840d9850e 0x2fe03580be81bb 0x176a070c1bf0c99 0xc5405a8295002a) (w 0x1a00ac0e9017e 0x3a05ac4a90456 0xbea007c08d0112 0x2d41554089819e)) (q (w 0x33e0018078817f 0x38e13c80d7047d 0x24e1cc80930b0d 0x117a072c53d0915) (w 0x394241848100a2 0x122a028c48b058a 0x1222028c05107be 0x174c0ca847f0656)))) (q (q (q (w 0x9ec1e3841681cb 0x9a4285850481d3 0xfdc1de40eb84da 0xe4c1fe40f98726) (w 0x42617081a68203 0x15c2022c13f0089 0x114c00740b7816e 0xadc1418514801f)) (q (w 0xe6c028400f801e 0x33e00480ce8217 0x466149844f05ad 0x49606982b10315) (w 0x28402c813d0535 0x89c20d847f005a 0x286208827704d2 0x3a420b83ad0bf9))) (q (q (w 0x9a407880a104fa 0x1b417b807d05ea 0xa0c158851505c2 0x1440728393001e) (w 0xe9c2bc400f824a 0x68409b820480a3 0x16cc145809680fb 0x2861c982e1054a)) (q (w 0x3961848585040d 0x40c074c0bd0895 0x32427140e581ca 0x7642748572824b) (w 0x10dc2e284aa8257 0x21604284e2825b 0x197209ec2e100a1 0x32c270413f825a))))))) (q (q (q (q (q (q (w 0x136403084e28197 0x5161a683b48283 0x24a05dc3930175 0xb7402a409385c6) (w 0x51e161852c80ab 0x3aa061c2890185 0x77c09540eb85da 0x52e0f183348257)) (q (w 0x4ba016c02d01c5 0xc8c27a40df81be 0x18426740e38996 0xde4250412f89ba) (w 0xb840124153895a 0x423b41558726 0x58e16385a482b3 0x139426d822108ed))) (q (q (w 0x6ba0b6c53d0c36 0x14041bc84db00b2 0x40c08a417182da 0x36420483170a2e) (w 0xce423b4103842e 0x85c161825102e7 0xde426d802b0a9a 0xf020bec16d0a02)) (q (w 0x40c24680b903aa 0x198c30483d9081a 0xa412380210626 0x5c4015854d02fa) (w 0xb0c041830b042e 0x5b4280837909b6 0x5b428085d909ca 0x5b42ec85008173)))) (q (q (q (w 0x15340b982488207 0x2e408182170056 0x14041bc84db0586 0x14d409140b982da) (w 0x1232081c0fd01ee 0x48e1bd85d901fa 0x5c60b683790a01 0x4fa0b9c0ff0251)) (q (w 0x58c135857d064a 0x5b4280817109b6 0x16642b7416388ee 0x58e038816282fb) (w 0x58c0c3c17109b5 0x102400e80c682c7 0x156c26d40c781f6 0x93a07dc3790246))) (q (q (w 0xf2c23d4189845a 0xfe01f81728317 0x122a0b9c3790901 0x2de244810b016e) (w 0x122c05b800f02e5 0x122c244818b0216 0xe8c020400f8216 0x1192020c59b00aa)) (q (w 0xbf408f826300aa 0x3a05bc5130586 0xdec007410b89d2 0x32c0b9c51b037e) (w 0x2161cd80850197 0x7b40be8069018d 0x31e07b85350cae 0x13a405485430bd5))))) (q (q (q (q (w 0x10b414e80b88153 0x168a07bc00102c6 0x13d407b849b02ca 0xd7418640f78002) (w 0xfd41f88401047a 0x13fc24d802907ba 0x176409180c70156 0x38c0b1842d0736)) (q (w 0x13d407b84cb0452 0xcbc08140ab8002 0x44405440c78156 0x8a427a80e3822e) (w 0x20c063810707ce 0x40b1842d032e 0x40e00085d881ef 0x407180c70bb1))) (q (q (w 0x8a405c84ca818f 0x13d414e85d7061e 0x40b1842d020e 0x83205cc0c70156) (w 0x3ec01f816b00d2 0x2e407b84cb0672 0x2ac0008157021e 0xd14265403f818e)) (q (w 0x2a4081801f01ee 0x31c0558001007e 0x43408980a8807f 0x31c055803f0936) (w 0x304005403f8002 0x19640bc40a98186 0x69409940ab8b5a 0x16c30385f68173)))) (q (q (q (w 0x108402984188183 0x131c0298472818f 0x14c1bd84fc80a7 0x3de1bc84d681c7) (w 0x3da07dc0ed05ed 0x166c06041038586 0x3d418a80e88183 0xde426b853b0166)) (q (w 0x3c07782cd007a 0x30416a8644807b 0x13f4263837909ae 0x16414f40b380a6) (w 0x84c01b829b05b2 0x16c09885f6806f 0xa0c14284e1006e 0x10fc03f80d3032e))) (q (q (w 0x14842ec403781ce 0x10a400780370c32 0x38c05980f7007a 0x40c02984fd098e) (w 0xde263805309fa 0x13fa00dc01b03a5 0x125c27e801706ea 0x60a01bc053006e)) (q (w 0x2d200fc01f003a 0xae4047859301ba 0xb0c29b403d8732 0x61c01f847680a7) (w 0xdf4236403f89ca 0x11aa02dc451065a 0x5b4000808f8a7a 0x133a02dc45100b6)))))) (q (q (q (q (q (w 0x93a059c37f06fa 0x2d612681c704c2 0x3a025c04b05f9 0x157c287401b8036) (w 0x5d400740c18a32 0x3d6082834281c7 0x2d207bc0830879 0x33200ec01d0046)) (q (w 0x135a05ac00d0016 0x2c02140cd8cb6 0x40e0c785068087 0x1cc075808901a9) (w 0xbd2044c2e10212 0x3562fe83bb04da 0x3ae05a853f0311 0x3a082c38d0b21))) (q (q (w 0x304007410f837a 0x44603086148183 0x23c088861b08d1 0x44611b8442811f) (w 0xe4c17686290a09 0xba410c862a822f 0x144c028840b0526 0x11ac1c98283022e)) (q (w 0xf140ac41178002 0xde423a412388d6 0xac40914131811e 0x4c4234808f08ea) (w 0x48c08b86168247 0x23c23a813108d2 0x1d4007408f88e6 0x45e0b4800e80eb)))) (q (q (q (w 0x3a091c33908e9 0x6ec007413182ee 0x1c6038800e82b3 0x1e20b1c179001d) (w 0x18c007407982de 0x1a6034800e80c7 0x3a0b2c165001d 0x3f4007416782ce)) (q (w 0x5a62d5800e81fb 0x3a09dc13b001d 0x524007416b89f2 0x5d62d7800e8293) (w 0x3a0bbc26b001d 0x158400741798a42 0x60e18b800e82fb 0x3a0c4c455001d))) (q (q (w 0x140c007418b891e 0x6562b1800e8323 0x3a057c0af001d 0x5bc06f41998436) (w 0x1360b7804c81bf 0x11a009c013001d 0x384007404782de 0x36606c800e81c3)) (q (w 0x3a0cec543001d 0x394007412b8256 0x33e0b780ce81cb 0x3a02fc05f001d) (w 0x454007416f8bea 0xfe01f800e822b 0x138a007c0ab001d 0xe1c26640ab810a))))) (q (q (q (q (w 0xbac235419f8b1e 0x10aa0d0c38909ba 0x5aa063c239018e 0xc1407c852f01be) (w 0xf0c075824b044a 0x1ec17080a10006 0x9cc13d82530112 0xe4c15c85b70212)) (q (w 0xe08e8073029a 0xa5a044c27b01a1 0x840c180e506da 0x8606c824904a2) (w 0x52050c1750611 0x9404d4015858e 0xa0c2298295009e 0xac405d82e10726))) (q (q (w 0x14040f083b8804b 0x1be03783e08137 0x8e401b856b0179 0x2ee15c82830bde) (w 0x2ec01ec6330079 0x9fc07982f68177 0xb2400382db05ea 0x9c15c80930c3e)) (q (w 0x18cc05d82830732 0xae414185ef01d2 0x4640064007807a 0x11c03c82ad054e) (w 0xa0c15c83610ad6 0x37405f40278c66 0xf615c80a9012e 0xae415685b10015)))) (q (q (q (w 0xe4c01e400b8462 0x1e31980070506 0x3416d80270ca1 0x240bb804f055a) (w 0x3a2004c6330572 0x24414182b90ad6 0x3a2003c009000e 0x23400540098152)) (q (w 0xb240328293040e 0x2e31982830572 0x187c03383930011 0xa0c15c800b000e) (w 0xa0c15c82950c66 0x2601b84aa800f 0x138a005c06102e1 0x9e042800d810e))) (q (q (w 0xde1c580f70925 0xf614382850085 0x138a021c0690261 0x41c168404f8002) (w 0x1a407440678146 0x224091802080d3 0x8610b82c30056 0x8d2015c08905e9)) (q (w 0xe3415d81050186 0xaa03cc05b04b6 0xae15c82e100aa 0xd9414381110415) (w 0x192c0298147019e 0x13dc02a813504be 0xb0c308817907da 0x16f41d381410a36)))))))) (q (q (q (q (q (q (q (w 0x1840654053813e 0xac0b9805280ab 0xb34077804080a7 0x154c05b40418846) (w 0x1540208001084a 0x21e063804183ea 0x21c07785bd0295 0x14c11c802b0082)) (q (w 0x18402a800c8057 0x16002808a801b 0x138a020c389033d 0x63c0cd837b053e) (w 0x39c0bd803701a6 0x21e0ab808e80a7 0x10340bf810702a2 0x28c08183d903aa))) (q (q (w 0xedc1a583ab0266 0xb7c02940898772 0x222029c11f05b2 0x19c0a84089831e) (w 0x2240fd81fd09ee 0x34c0c7817b006e 0x11c153403781ce 0x9a401b8453008f)) (q (w 0x14c17a826f04da 0x16408f80ed0092 0x88c1b484bc806f 0xde129802b006e) (w 0xda41db81fb0779 0x47c01b829506ca 0xb14158804e806f 0x11a01bc173006e)))) (q (q (q (w 0x3ec17a829504d2 0xb7c22982830562 0x12401b8001084a 0x11e29e842a806f) (w 0x682024c2f1011d 0x3e401b81410002 0x4bc29e84ec80a7 0xde1c2803700a6)) (q (w 0x14e030853d0081 0xca201bc37b006d 0x13041d382e10202 0x18b202cc02b00c2) (w 0x16426440678632 0xac03084c100ce 0x1ec04c832880b3 0x426082830562))) (q (q (w 0x19c0cd84c880cf 0x19c02c84be80cf 0x13ca02cc0370056 0xdec27e832107da) (w 0x135a033c53d00b2 0x66c097832700a6 0x19c1bd80590866 0x16c224805680a7)) (q (w 0x19c02780530056 0x7740af405386f6 0x1342f0405785c2 0x13614182b100f6) (w 0x5cc000819b09c5 0x15a026c037009a 0x8442764059828a 0x136403f8101005a))))) (q (q (q (q (w 0x132427e84150a3e 0x2d416d80790752 0xac0fa80f100b2 0xb60c78053006e) (w 0x15c04d81e10b3d 0xdc01683b10212 0xdec023853d009a 0x15402084e2805b)) (q (w 0xb4052802d00c2 0x3bc09c402d809a 0x340524041805a 0xba006c02d00ee) (w 0xf40ad829500ca 0x192c1408045016a 0xb1c02582fd00de 0x6d40e284f7001a))) (q (q (w 0xdc01680ef0082 0x1332006c1790056 0x1374055819b0706 0xc425d402b8002) (w 0x23a016c08f0072 0xde4248402f8322 0xde117805c8063 0xe2404782eb0055)) (q (w 0xf6094808e8073 0x23a020c10f02c5 0xcdc04740338066 0x11e07e808e808b) (w 0x12e03181170261 0x38a026c121011d 0x50c047405386d6 0x3bc0ca808e80ab)))) (q (q (q (w 0x1660c5808e80af 0x23a00ac06b0029 0xcac279405b824e 0xde4209405d8642) (w 0x2540474061882a 0x44c047406382ca 0x19e1c9813c80cb 0xdac09d80b900a5)) (q (w 0x1ae1bf800a80a7 0x23a037c15d011d 0xcbc047407782c2 0x1ee19c808e80f3) (w 0x23a03fc333011d 0x434047403b8076 0x22e07f808e8113 0xaa2046c0470611))) (q (q (w 0x1632047c2af0486 0x2462648415031a 0x206114808107e5 0xc1a020c0750081) (w 0x161203ac2ff00f2 0x22e03c82ff0116 0x16e01e811b00b5 0x5f2049c045073d)) (q (w 0x19c0424095808e 0x5c24840858002 0x193a04bc4a1001a 0x2661c982e102aa) (w 0x169a04dc0850259 0x3c406040a3810a 0x42c03781fe8153 0xf041d783570266)))))) (q (q (q (q (q (w 0x14c1dd40b5877e 0x5541398183026a 0xa0c158806d0132 0xfa029c2e10726) (w 0xdec029809986ea 0x2de05180850136 0x60c0ee81590035 0x1b40aa837b016a)) (q (w 0x26c17082830562 0x6e05b83910146 0x26c00d837b0131 0xf14004401b810a) (w 0x26c0fa8085007e 0x28c003837b0472 0x1f402640078036 0x16401740098302))) (q (q (w 0x74105401b872a 0xdc2d980f50516 0x1fc15c83c7045e 0x9940708162803b) (w 0x11c18383090032 0x4fa00cc2ff00f2 0xfe0fa803780ce 0x5e00680170931)) (q (w 0x12b400b83810a01 0x1dc026403f807e 0xe8415d803e80b3 0x138a01fc03f071a) (w 0x19e1c0803f018a 0x5e28080170959 0xf4183806f06a1 0xfe01f8038807b)))) (q (q (q (w 0x5b2036c3890125 0xfe1c08067007e 0x24a033c03909c9 0x1c01f406f871e) (w 0x1f604b84da807f 0xf40ce80ad01d1 0x22c04682650c9a 0xe5c17f807900ea)) (q (w 0x1a203fc03f008e 0x594031809500be 0x940274063807e 0x9603680070a02) (w 0x2c2013c0270849 0x3a4019804d0046 0x59c0e8821f026e 0x4c400a804b02d2))) (q (q (w 0x1c41638163022a 0xfc02380250762 0x8e003842a802b 0x1e403a85d10611) (w 0xfc02380250762 0xfc02b80148067 0x45c02140158046 0x10601f80408047)) (q (w 0x92021c00709f9 0x14a021c0430792 0x138c02184ad00fe 0x1c01080250762) (w 0xfc011404f807e 0x24401480588047 0xfcc1ec83ef014e 0x13cc114830f020e))))) (q (q (q (q (w 0xa604184c900ba 0x9940c480ad0079 0x1d4019808d01ca 0x941d882ff00f2) (w 0xce01f80470046 0x41c03b802d0099 0x8a406d830f082a 0xcc02e84f30052)) (q (w 0x104011843509fa 0x13240278043095a 0x5402380070042 0xcc029402d807e) (w 0x65c0108193095a 0xf601f8015005a 0x1104048808107dd 0x132411480130152))) (q (q (w 0xfc0544013807e 0xf400984e28083 0xcc27e805d09e6 0x64c01084c9095a) (w 0xfc00a802d032e 0x7c043804c8027 0xbc023812b0216 0x12ec092803f00ca)) (q (w 0x11c031802300be 0x1c009849902ca 0x560248013807e 0x5d410e864d060d) (w 0xfc01283b10142 0xa440a78092803f 0x54023800f003e 0x3e01f8013008a)))) (q (q (q (w 0x4e074803b00b5 0xdbc1b8808f0611 0x5601f807b008e 0xfc0cc860106e5) (w 0x860058066803f 0x592011c00709b1 0xfc0b54025807e 0xce01f8148805b)) (q (w 0x2ba01dc03f0311 0xfc0b7403d807e 0x11e01f80468087 0x12a024c03f00ad) (w 0xfc00d404b807e 0xbe01f802e8037 0x62026c03f0129 0xd40094019807e))) (q (q (w 0x4e023804b00f6 0xd601d8215029d 0x13f201dc03d0125 0x3c26b837900da) (w 0xfe0038498807b 0xd2025c16d0a01 0x1ec023805506c6 0x61c0108140806b)) (q (w 0xd61658034809f 0x4a01dc0450075 0x1c264842b003a 0xdb400f4013804e) (w 0x14cc28a801506d2 0xb841c9807b0572 0xc1e4804a802b 0x7404f803d001e))))))) (q (q (q (q (w 0x18dc2aa80e88007 0x148c06a80050086 0xb8400a8003095a 0x132415c801d0726) (w 0x4c04f8047000e 0x12406440038156 0x8c0358002800b 0x12401b4003801e)) (q (w 0x4e00384e30856 0x4fa00ac3c90079 0x12a00ec1f500a2 0x36256800d06fe) (w 0x138c1c982e1003a 0x760078023000e 0x1600e80070009 0x3c01180150015))) (q (q (w 0x35c030400b803a 0xa429180410882 0xb4c00581530032 0xa7400380050856) (w 0xf40018239003a 0x32001c00f008e 0x8c00380130326 0x8c2138003001e)) (q (w 0xfa001c06d001e 0xea002c0030a7a 0x126404e8047006a 0xc00780050062) (w 0x16003804e8007 0x6141e880110011 0x140401680890066 0xbc0238025000e)))) (q (q (q (w 0xf240018399009a 0x26001806f007a 0x3c32d800f014a 0x12005c1f5007a) (w 0x540058009001e 0x1c00d84ac800b 0xc03780050006 0x4742e180728007)) (q (w 0x1c28083a709c6 0x600385010002 0x600080070b91 0x16000853d0041) (w 0xf7c0b682b50071 0x14f401540098002 0xc000800909b6 0x33430d80008013))) (q (q (w 0x260fa80090762 0x1ac2704005800a 0x2400283c90a7a 0xdf427640018002) (w 0x1c00080170006 0x186c059807c800b 0x600180050002 0x14f4000837f0041)) (w 0xa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2722931 : (runProg 5 (evenMask 217) (s2722931,get4 s2722931 0) p2722931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h58 h64 h81 h92 h110 h112 h120 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1655 u92 92) u128 128),Z3789,(R (R u1 Z18 1) u5 5)⟩,⟨Z519,(R Z2060 u120 120),Z4039,Z519⟩,⟨Z927,(R Z2537 u81 81),Z4165,Z927⟩,⟨Z1384,(R u58 (R u57 Z2953 57) 58),Z1384,Z1384⟩⟩,⟨⟨(R u65 Z118 65),Z1760,Z3928,(R u65 Z118 65)⟩,⟨(R Z587 u44 44),(R (R (R Z2194 u41 41) u44 44) u59 59),Z4068,(R Z587 u44 44)⟩,⟨(R Z1036 u92 92),Z2653,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u85 Z1475 85),(R (R (R Z3101 u92 92) u122 122) u128 128),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z186,Z1845,Z3978,Z186⟩,⟨(R Z665 u69 69),Z2259,Z4104,(R Z665 u69 69)⟩,⟨(R u85 Z1111 85),(R u101 (R u85 Z2742 85) 101),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1540,(R (R u127 Z3261 127) u128 128),Z1540,Z1540⟩⟩,⟨⟨Z472,(R u101 Z1932 101),(R Z4018 u20 20),Z472⟩,⟨(R u112 Z807 112),(R u127 (R u112 Z2414 112) 127),(R Z4129 u120 120),(R u112 Z807 112)⟩,⟨Z1225,(R u121 Z2935 121),Z1225,Z1225⟩,⟨(R u127 Z1586 127),Z3572,(R u127 Z1586 127),(R u127 Z1586 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 (R u65 Z1698 65) 101),Z3868,(R u65 Z25 65)⟩,⟨Z542,(R u121 Z2102 121),(R Z4046 u120 120),Z542⟩,⟨Z954,(R Z2591 u122 122),Z954,Z954⟩,⟨(R Z1391 u92 92),(R u127 (R u121 Z3026 121) 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨Z141,Z1773,(R Z3936 u120 120),Z141⟩,⟨(R Z591 u44 44),Z2219,Z4074,(R Z591 u44 44)⟩,⟨(R Z1041 u92 92),Z2661,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1496,(R u121 Z3137 121),Z1496,Z1496⟩⟩,⟨⟨Z400,Z1865,Z3987,Z400⟩,⟨Z703,Z2264,Z4111,Z703⟩,⟨(R u85 Z1166 85),Z2796,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1545,(R u64 Z3279 64),Z1545,Z1545⟩⟩,⟨⟨Z495,(R u101 Z1985 101),(R Z4023 u20 20),Z495⟩,⟨(R u112 Z816 112),(R u127 Z2420 127),Z4143,(R u112 Z816 112)⟩,⟨(R u121 Z1271 121),(R u121 Z2940 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u127 Z1592 127),Z3579,(R u127 Z1592 127),(R u127 Z1592 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1726,Z3901,(R u65 Z63 65)⟩,⟨Z556,Z2158,Z4054,Z556⟩,⟨Z969,Z2642,Z969,Z969⟩,⟨Z1398,(R u127 (R u121 Z3036 121) 127),Z1398,Z1398⟩⟩,⟨⟨Z173,Z1800,Z3950,Z173⟩,⟨(R Z615 u92 92),(R u112 Z2250 112),Z4081,(R Z615 u92 92)⟩,⟨(R u85 Z1066 85),Z2682,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1527,Z3158,Z1527,Z1527⟩⟩,⟨⟨(R u65 Z437 65),Z1870,Z3997,(R u65 Z437 65)⟩,⟨Z776,Z2269,Z4117,Z776⟩,⟨Z1180,(R Z2803 u120 120),Z1180,Z1180⟩,⟨Z1550,Z3325,Z1550,Z1550⟩⟩,⟨⟨Z501,(R u101 Z1995 101),(R Z4029 u20 20),Z501⟩,⟨(R u112 Z823 112),(R u127 Z2428 127),(R Z4150 u120 120),(R u112 Z823 112)⟩,⟨Z1331,(R u121 Z2944 121),Z1331,Z1331⟩,⟨(R u127 Z1599 127),Z3656,(R u127 Z1599 127),(R u127 Z1599 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1753,(R Z3922 u20 20),(R u65 Z70 65)⟩,⟨Z560,(R (R Z2168 u110 110) u122 122),Z4062,Z560⟩,⟨(R Z985 u81 81),Z2647,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1406,(R u121 Z3041 121),Z1406,Z1406⟩⟩,⟨⟨Z179,Z1818,Z3965,Z179⟩,⟨Z648,(R u112 Z2254 112),Z4097,Z648⟩,⟨(R u85 Z1106 85),Z2689,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1536,(R (R (R Z3210 u110 110) u122 122) u128 128),Z1536,Z1536⟩⟩,⟨⟨Z459,(R u101 Z1894 101),(R Z4009 u120 120),Z459⟩,⟨Z783,Z2382,Z4121,Z783⟩,⟨Z1214,(R u127 Z2852 127),Z1214,Z1214⟩,⟨Z1580,Z3432,Z1580,Z1580⟩⟩,⟨⟨Z506,Z2030,Z4034,Z506⟩,⟨Z920,(R (R u112 (R Z2485 u110 110) 112) u128 128),Z4157,Z920⟩,⟨(R (R Z1340 u92 92) u122 122),(R u58 (R u57 Z2949 57) 58),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z1634,Z3724,Z1634,Z1634⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1657 u92 92) u128 128),Z3791,(R u65 Z19 65)⟩,⟨Z522,(R u121 Z2093 121),Z4040,Z522⟩,⟨Z929,(R Z2564 u49 49),Z929,Z929⟩,⟨(R Z1388 u92 92),(R u58 (R u57 Z2954 57) 58),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨(R u65 Z128 65),Z1761,Z3929,(R u65 Z128 65)⟩,⟨(R Z588 u44 44),(R (R Z2195 u44 44) u59 59),Z4069,(R Z588 u44 44)⟩,⟨(R Z1037 u92 92),Z2655,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u85 Z1481 85),(R (R Z3102 u92 92) u122 122),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z187,Z1846,(R Z3981 u20 20),Z187⟩,⟨(R Z668 u69 69),(R u112 Z2260 112),Z4106,(R Z668 u69 69)⟩,⟨(R u85 Z1156 85),(R u101 (R u85 Z2745 85) 101),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1541,(R (R u127 Z3262 127) u128 128),Z1541,Z1541⟩⟩,⟨⟨Z488,(R u101 Z1934 101),(R Z4019 u20 20),Z488⟩,⟨(R u112 Z810 112),(R u112 Z2415 112),Z4130,(R u112 Z810 112)⟩,⟨(R Z1231 u120 120),(R u121 Z2936 121),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1587,Z3574,Z1587,Z1587⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 (R u65 Z1703 65) 101),Z3875,(R u65 Z27 65)⟩,⟨Z546,(R u121 Z2106 121),Z4047,Z546⟩,⟨Z956,Z2594,Z956,Z956⟩,⟨(R Z1392 u92 92),(R u121 Z3027 121),(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨Z156,Z1796,Z3937,Z156⟩,⟨Z592,Z2220,(R Z4075 u120 120),Z592⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2664,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1500,(R u121 Z3138 121),Z1500,Z1500⟩⟩,⟨⟨Z405,Z1866,Z3990,Z405⟩,⟨Z709,(R u112 Z2266 112),Z4112,Z709⟩,⟨(R u85 Z1168 85),Z2797,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1546,(R u64 Z3282 64),Z1546,Z1546⟩⟩,⟨⟨Z498,(R u101 Z1986 101),(R Z4024 u20 20),Z498⟩,⟨(R u112 Z818 112),(R u127 Z2424 127),(R Z4144 u120 120),(R u112 Z818 112)⟩,⟨(R u121 Z1274 121),(R u121 Z2941 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u127 Z1595 127),Z3614,(R u127 Z1595 127),(R u127 Z1595 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1749,Z3907,(R u65 Z64 65)⟩,⟨Z557,(R (R Z2164 u110 110) u122 122),Z4055,Z557⟩,⟨Z970,Z2643,Z970,Z970⟩,⟨Z1400,(R u127 (R u121 Z3037 121) 127),Z1400,Z1400⟩⟩,⟨⟨Z175,Z1812,Z3953,Z175⟩,⟨(R Z616 u92 92),Z2251,Z4082,(R Z616 u92 92)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2683,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1529,(R (R (R Z3205 u110 110) u122 122) u128 128),Z1529,Z1529⟩⟩,⟨⟨(R u65 Z441 65),(R u101 Z1889 101),Z4001,(R u65 Z441 65)⟩,⟨Z777,Z2273,Z4118,Z777⟩,⟨Z1182,Z2806,Z1182,Z1182⟩,⟨Z1552,Z3339,Z1552,Z1552⟩⟩,⟨⟨Z503,(R u101 Z1996 101),(R (R Z4030 u20 20) u120 120),Z503⟩,⟨Z824,(R u112 Z2468 112),Z4151,Z824⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R u121 Z2945 121) u122 122),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z1600,Z3716,Z1600,Z1600⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1754,Z3923,(R u65 Z71 65)⟩,⟨Z561,(R (R Z2169 u110 110) u122 122),Z4063,Z561⟩,⟨(R Z988 u81 81),Z2648,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1407,Z3052,Z1407,Z1407⟩⟩,⟨⟨Z181,(R Z1842 u44 44),Z3970,Z181⟩,⟨Z651,(R u112 Z2255 112),Z4098,Z651⟩,⟨(R u85 Z1107 85),Z2693,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1537,(R (R u127 Z3258 127) u128 128),Z1537,Z1537⟩⟩,⟨⟨Z460,(R u101 Z1895 101),Z4011,Z460⟩,⟨Z788,(R u112 Z2409 112),Z4122,Z788⟩,⟨Z1216,(R Z2855 u120 120),Z1216,Z1216⟩,⟨Z1582,Z3436,Z1582,Z1582⟩⟩,⟨⟨Z507,(R u112 Z2042 112),Z4035,Z507⟩,⟨Z923,(R (R u112 Z2486 112) u128 128),Z4159,Z923⟩,⟨Z1341,(R u58 (R u57 Z2950 57) 58),Z1341,Z1341⟩,⟨Z1635,Z3756,Z1635,Z1635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1658 u92 92) u128 128),Z3792,(R u65 Z21 65)⟩,⟨Z531,(R u121 Z2096 121),Z4042,Z531⟩,⟨(R Z932 u81 81),Z2579,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1389 u92 92),(R u58 (R u57 Z2955 57) 58),(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨(R u65 Z129 65),Z1763,Z3930,(R u65 Z129 65)⟩,⟨(R Z589 u44 44),Z2217,Z4071,(R Z589 u44 44)⟩,⟨Z1038,Z2658,Z1038,Z1038⟩,⟨(R u85 Z1482 85),(R (R (R Z3104 u92 92) u122 122) u128 128),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1850,Z3983,(R Z298 u69 69)⟩,⟨Z698,(R u112 Z2261 112),Z4107,Z698⟩,⟨(R u85 Z1157 85),(R u101 (R u85 Z2746 85) 101),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1542,(R u64 Z3275 64),Z1542,Z1542⟩⟩,⟨⟨Z489,(R u101 Z1937 101),(R Z4021 u20 20),Z489⟩,⟨(R u112 Z812 112),(R u127 (R u112 Z2416 112) 127),Z4131,(R u112 Z812 112)⟩,⟨(R u121 Z1265 121),(R u121 Z2937 121),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u127 Z1588 127),Z3577,(R u127 Z1588 127),(R u127 Z1588 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 (R u65 Z1704 65) 101),Z3881,(R u65 Z32 65)⟩,⟨Z547,(R u121 Z2109 121),Z4048,Z547⟩,⟨Z967,(R (R Z2615 u49 49) u59 59),Z967,Z967⟩,⟨Z1395,(R u121 Z3028 121),Z1395,Z1395⟩⟩,⟨⟨Z159,Z1798,Z3938,Z159⟩,⟨Z595,Z2221,Z4076,Z595⟩,⟨(R u85 Z1060 85),Z2675,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1503,(R u127 (R u121 Z3143 121) 127),Z1503,Z1503⟩⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z1868,Z3993,(R (R Z429 u25 25) u41 41)⟩,⟨Z751,(R u112 Z2267 112),Z4114,Z751⟩,⟨(R u85 Z1170 85),Z2799,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1547,(R u64 (R (R Z3287 u48 48) u63 63) 64),Z1547,Z1547⟩⟩,⟨⟨Z499,(R u101 Z1987 101),(R Z4026 u20 20),Z499⟩,⟨(R u112 Z819 112),(R u127 Z2425 127),Z4145,(R u112 Z819 112)⟩,⟨(R u121 Z1277 121),(R u121 Z2942 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u127 Z1597 127),Z3618,(R u127 Z1597 127),(R u127 Z1597 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1750,Z3915,(R u65 Z65 65)⟩,⟨Z558,(R (R Z2166 u110 110) u122 122),Z4057,Z558⟩,⟨Z971,Z2644,Z971,Z971⟩,⟨Z1401,(R u127 (R u121 Z3038 121) 127),Z1401,Z1401⟩⟩,⟨⟨Z176,Z1814,Z3958,Z176⟩,⟨(R Z617 u92 92),Z2252,Z4084,(R Z617 u92 92)⟩,⟨(R u85 Z1103 85),Z2687,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1530,(R (R Z3206 u122 122) u128 128),Z1530,Z1530⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1890 101),Z4003,(R u65 Z443 65)⟩,⟨Z778,(R u101 Z2317 101),Z4119,Z778⟩,⟨Z1202,(R u127 Z2849 127),Z1202,Z1202⟩,⟨Z1553,Z3341,Z1553,Z1553⟩⟩,⟨⟨Z504,(R u101 Z1998 101),(R Z4031 u20 20),Z504⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u112 (R Z2482 u110 110) 112) u128 128),Z4152,(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u58 (R u57 Z2947 57) 58),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z1606,Z3721,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1755,Z3924,(R u65 Z116 65)⟩,⟨Z563,Z2170,Z4066,Z563⟩,⟨Z1022,Z2650,Z1022,Z1022⟩,⟨Z1410,(R (R Z3099 u122 122) u128 128),Z1410,Z1410⟩⟩,⟨⟨Z182,(R Z1843 u44 44),Z3971,Z182⟩,⟨Z657,(R u112 Z2256 112),Z4100,Z657⟩,⟨(R u85 Z1109 85),(R Z2694 u120 120),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1538,(R (R u127 Z3259 127) u128 128),Z1538,Z1538⟩⟩,⟨⟨Z470,(R u101 Z1898 101),Z4013,Z470⟩,⟨Z789,(R u127 (R u112 Z2411 112) 127),Z4125,Z789⟩,⟨Z1219,(R u64 Z2867 64),Z1219,Z1219⟩,⟨(R u127 Z1583 127),Z3437,(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩,⟨⟨Z512,(R u112 Z2048 112),Z4037,Z512⟩,⟨Z924,(R (R u112 (R Z2487 u110 110) 112) u128 128),(R Z4162 u120 120),Z924⟩,⟨(R (R Z1364 u25 25) u59 59),(R u58 (R u57 Z2951 57) 58),(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩,⟨Z1646,Z3763,Z1646,Z1646⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u101 (R u65 Z1692 65) 101),Z3830,(R u65 Z23 65)⟩,⟨Z541,(R u121 Z2100 121),Z4043,Z541⟩,⟨Z936,(R Z2589 u122 122),Z936,Z936⟩,⟨(R Z1390 u92 92),(R u58 (R u57 Z2956 57) 58),(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨Z139,Z1765,Z3932,Z139⟩,⟨(R Z590 u44 44),Z2218,Z4072,(R Z590 u44 44)⟩,⟨(R Z1039 u92 92),Z2659,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u85 Z1488 85),(R u127 (R u121 Z3132 121) 127),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨Z332,Z1854,Z3985,Z332⟩,⟨Z700,(R u112 Z2262 112),(R Z4110 u120 120),Z700⟩,⟨(R u85 Z1159 85),Z2753,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1544,(R u64 Z3277 64),Z1544,Z1544⟩⟩,⟨⟨Z492,(R u101 Z1941 101),(R Z4022 u20 20),Z492⟩,⟨(R u112 Z813 112),(R u127 (R u112 Z2418 112) 127),Z4141,(R u112 Z813 112)⟩,⟨(R u121 Z1268 121),(R u121 Z2938 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u127 Z1589 127),Z3578,(R u127 Z1589 127),(R u127 Z1589 127)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1712,Z3888,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z554,Z2117,Z4050,Z554⟩,⟨Z968,(R (R Z2618 u49 49) u59 59),Z968,Z968⟩,⟨Z1397,(R u121 Z3029 121),Z1397,Z1397⟩⟩,⟨⟨Z172,Z1799,(R Z3943 u20 20),Z172⟩,⟨(R Z614 u92 92),Z2222,Z4077,(R Z614 u92 92)⟩,⟨(R u85 Z1062 85),Z2677,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1514,(R u127 (R u121 Z3144 121) 127),Z1514,Z1514⟩⟩,⟨⟨(R u65 Z434 65),Z1869,Z3995,(R u65 Z434 65)⟩,⟨Z756,(R u112 Z2268 112),Z4116,Z756⟩,⟨(R u85 Z1171 85),(R Z2802 u120 120),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1549,Z3319,Z1549,Z1549⟩⟩,⟨⟨Z500,(R u101 Z1988 101),(R Z4027 u20 20),Z500⟩,⟨(R u112 Z822 112),(R u127 Z2427 127),Z4146,(R u112 Z822 112)⟩,⟨Z1288,(R u121 Z2943 121),Z1288,Z1288⟩,⟨(R u127 Z1598 127),Z3652,(R u127 Z1598 127),(R u127 Z1598 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1752,Z3920,(R u65 Z69 65)⟩,⟨Z559,(R Z2167 u122 122),(R Z4061 u120 120),Z559⟩,⟨Z972,Z2645,Z972,Z972⟩,⟨Z1404,(R u121 Z3039 121),Z1404,Z1404⟩⟩,⟨⟨Z177,Z1817,Z3961,Z177⟩,⟨Z618,Z2253,(R Z4096 u120 120),Z618⟩,⟨(R u85 Z1104 85),Z2688,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1533,(R (R (R Z3207 u110 110) u122 122) u128 128),Z1533,Z1533⟩⟩,⟨⟨Z455,(R u101 Z1891 101),Z4006,Z455⟩,⟨Z782,(R Z2325 u110 110),(R Z4120 u120 120),Z782⟩,⟨Z1213,(R u127 Z2850 127),Z1213,Z1213⟩,⟨Z1559,Z3407,Z1559,Z1559⟩⟩,⟨⟨Z505,Z2011,(R Z4032 u20 20),Z505⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u112 (R Z2484 u110 110) 112) u128 128),(R Z4155 u120 120),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u58 (R u57 Z2948 57) 58),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z1627,Z3722,Z1627,Z1627⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1758,Z3925,(R u65 Z117 65)⟩,⟨Z565,(R (R (R Z2193 u41 41) u44 44) u59 59),Z4067,Z565⟩,⟨Z1028,Z2652,Z1028,Z1028⟩,⟨Z1413,(R (R (R Z3100 u92 92) u122 122) u128 128),Z1413,Z1413⟩⟩,⟨⟨Z183,(R Z1844 u44 44),(R Z3977 u120 120),Z183⟩,⟨Z660,Z2258,Z4103,Z660⟩,⟨(R u85 Z1110 85),(R u101 (R u85 Z2736 85) 101),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1539,(R (R u127 Z3260 127) u128 128),Z1539,Z1539⟩⟩,⟨⟨Z471,(R u101 (R Z1904 u69 69) 101),(R Z4017 u20 20),Z471⟩,⟨Z794,(R u112 Z2413 112),Z4128,Z794⟩,⟨Z1222,(R u64 Z2868 64),Z1222,Z1222⟩,⟨Z1584,Z3524,Z1584,Z1584⟩⟩,⟨⟨Z518,(R u112 Z2055 112),Z4038,Z518⟩,⟨Z925,(R u121 Z2516 121),(R Z4163 u120 120),Z925⟩,⟨(R (R Z1365 u25 25) u59 59),(R u58 (R u57 Z2952 57) 58),(R (R Z1365 u25 25) u59 59),(R (R Z1365 u25 25) u59 59)⟩,⟨(R (R Z1654 u92 92) u128 128),Z3776,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2722931 ok2722931)
