import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2720930 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819325083) (lf 129757943038128) (lf 9518817198302440767492)) (node (lf 29139004497941) (lf 125908377182341) (lf 3162371) (lf 29139004497941)) (node (lf 981886983952621714) (lf 122610110881943) (lf 117657945423896) (lf 981886983952621714)) (node (lf 12684992653) (lf 1603340847951945764) (lf 136351656640566) (lf 12684992653))) (node (node (lf 13221666949) (lf 139101174472885) (lf 16980549845) (lf 13221666949)) (node (lf 117110136283269) (lf 1695949) (lf 3391797) (lf 117110136283269)) (node (lf 35736342749209) (lf 14967087323) (lf 105563719991326) (lf 35736342749209)) (node (lf 106114751783057) (lf 1044962122311188646) (lf 15436636262) (lf 106114751783057))) (node (node (lf 92918464454791) (lf 140200686117051) (lf 136905574121688) (lf 92918464454791)) (node (lf 100615582834823) (lf 16040730831) (lf 3514795) (lf 100615582834823)) (node (lf 125906229502117) (lf 16980353181) (lf 16912449571) (lf 125906229502117)) (node (lf 12282388627) (lf 1958123) (lf 139652204838996) (lf 12282388627))) (node (node (lf 87420906365063) (lf 9371806279240076607646) (lf 1139548161054703836) (lf 87420906365063)) (node (lf 84122774184073) (lf 14698602707) (lf 11275468816) (lf 84122774184073)) (node (lf 1044931881915957384) (lf 140202699612375) (lf 100067638165556) (lf 1044931881915957384)) (node (lf 104465886920854) (lf 16040911023) (lf 16643981419) (lf 104465886920854)))) (node (node (node (lf 1204359) (lf 35738221977629) (lf 2007219) (lf 1204359)) (node (lf 86321931657363) (lf 56630151028807) (lf 3416479) (lf 86321931657363)) (node (lf 846763051944411276) (lf 999917878962176150) (lf 139648178307096) (lf 846763051944411276)) (node (lf 11879702695) (lf 9003074085041039229124) (lf 12885491776) (lf 11879702695))) (node (node (lf 10134560903) (lf 103915996946589) (lf 16443416757) (lf 10134560903)) (node (lf 17044108140563) (lf 1794255) (lf 3547567) (lf 17044108140563)) (node (lf 35736342732817) (lf 68725718556701) (lf 117658348077086) (lf 35736342732817)) (node (lf 11879686313) (lf 57731273498697) (lf 17047249022) (lf 11879686313))) (node (node (lf 92919001391241) (lf 106115691307167) (lf 17114833147) (lf 92919001391241)) (node (lf 118208171532435) (lf 16040714383) (lf 3506533) (lf 118208171532435)) (node (lf 1368103) (lf 9298154428528259072156) (lf 12886278208) (lf 1368103)) (node (lf 11363464596172608667668) (lf 68726792429645) (lf 136353804124246) (lf 11363464596172608667668))) (node (node (lf 792713258540826760) (lf 12953567420) (lf 1139544861982818492) (lf 792713258540826760)) (node (lf 84122707067016) (lf 186923151433796) (lf 126453501706256) (lf 84122707067016)) (node (lf 1532077) (lf 140202699579551) (lf 117659824472116) (lf 1532077)) (node (lf 66524279136309) (lf 140203773452495) (lf 138555109113976) (lf 66524279136309)))) (node (node (node (lf 1089541) (lf 106115557187765) (lf 1859763) (lf 1089541)) (node (lf 117110136283283) (lf 127008023044231) (lf 3375385) (lf 117110136283283)) (node (lf 1302559) (lf 14564384981) (lf 13087506460) (lf 1302559)) (node (lf 16040452263) (lf 9003074085041038983332) (lf 15772155968) (lf 16040452263))) (node (node (lf 11208417415) (lf 7084401006900703232156) (lf 991287) (lf 11208417415)) (node (lf 47830836387863) (lf 14832771277) (lf 3244363) (lf 47830836387863)) (node (lf 10773132750418740527108) (lf 139103053766869) (lf 138549069316126) (lf 10773132750418740527108)) (node (lf 106114751733905) (lf 16712016103) (lf 16643981384) (lf 106114751733905))) (node (node (lf 15944059559941) (lf 140200551866551) (lf 17114816699) (lf 15944059559941)) (node (lf 118209782210711) (lf 14027448465) (lf 3187075) (lf 118209782210711)) (node (lf 127005875314855) (lf 17114587355) (lf 14228455508) (lf 127005875314855)) (node (lf 1098977826827436180) (lf 16980484301) (lf 15772450916) (lf 1098977826827436180))) (node (node (lf 936845489248239752) (lf 1614019) (lf 140204511707326) (lf 936845489248239752)) (node (lf 17044376608787) (lf 1531274456545656852) (lf 86871619387416) (lf 17044376608787)) (node (lf 1417261) (lf 14899970256) (lf 105565330604086) (lf 1417261)) (node (lf 35737953542169) (lf 16040960177) (lf 35737953542169) (lf 35737953542169)))) (node (node (node (lf 13221568645) (lf 139100906021045) (lf 16712114405) (lf 13221568645)) (node (lf 117108257235077) (lf 12101532530700077023300) (lf 3522845) (lf 117108257235077)) (node (lf 999903581552427150) (lf 16711885013) (lf 126454307012636) (lf 999903581552427150)) (node (lf 1450033) (lf 128108608413863) (lf 14228676692) (lf 1450033))) (node (node (lf 1122313) (lf 9298023808193998979228) (lf 843863) (lf 1122313)) (node (lf 118207768879251) (lf 13758931085) (lf 3473749) (lf 118207768879251)) (node (lf 99517145063557) (lf 16980353237) (lf 12885426211) (lf 99517145063557)) (node (lf 12282405043) (lf 15638241449) (lf 126458065109076) (lf 12282405043))) (node (node (lf 112710479126669) (lf 140200551833759) (lf 8389501021) (lf 112710479126669)) (node (lf 10330428900450345598996) (lf 1712273) (lf 3383707) (lf 10330428900450345598996)) (node (lf 128104984289447) (lf 14967038111) (lf 1925288) (lf 128104984289447)) (node (lf 105015642742935) (lf 139104127590573) (lf 15772467302) (lf 105015642742935))) (node (node (lf 10403111059) (lf 1613893) (lf 8523849849) (lf 10403111059)) (node (lf 102815008792731) (lf 9003002017000365523092) (lf 105563317338136) (lf 102815008792731)) (node (lf 15906250925) (lf 1053968771944571074) (lf 116560447045686) (lf 15906250925)) (node (lf 12819341499) (lf 130857723298000) (lf 12819341499) (lf 12819341499))))) (node (node (node (node (lf 1106053) (lf 16845889723) (lf 2056437) (lf 1106053)) (node (lf 46731190542357) (lf 954875284410613892) (lf 3187075) (lf 46731190542357)) (node (lf 1286173) (lf 119311441649815) (lf 126454038577176) (lf 1286173)) (node (lf 15906349229) (lf 1603338648727093284) (lf 138550679928886) (lf 15906349229))) (node (node (lf 13221798021) (lf 106115557073053) (lf 16980549813) (lf 13221798021)) (node (lf 7822122132367603810436) (lf 1679555) (lf 3506485) (lf 7822122132367603810436)) (node (lf 35736342749201) (lf 14832853147) (lf 13087522846) (lf 35736342749201)) (node (lf 12953460911) (lf 1071984270166769830) (lf 16643981379) (lf 12953460911))) (node (node (lf 92919001325703) (lf 106115691372719) (lf 16712106216) (lf 92919001325703)) (node (lf 118207768879239) (lf 14966972615) (lf 3391845) (lf 118207768879239)) (node (lf 125906229436549) (lf 139103053717709) (lf 17046683683) (lf 125906229436549)) (node (lf 1482805) (lf 1925347) (lf 125358687682646) (lf 1482805))) (node (node (lf 96217938927759) (lf 1581121) (lf 1139548161054703804) (lf 96217938927759)) (node (lf 119307280507029) (lf 14430134419) (lf 105562780467216) (lf 119307280507029)) (node (lf 1044931881915941000) (lf 140202699612319) (lf 105565196386356) (lf 1044931881915941000)) (node (lf 855784546461073558) (lf 17114718415) (lf 16644923512) (lf 855784546461073558)))) (node (node (node (lf 1597575) (lf 68723839311925) (lf 2056419) (lf 1597575)) (node (lf 99516071190675) (lf 56630687899719) (lf 3547567) (lf 99516071190675)) (node (lf 990878240020267148) (lf 972895731106496662) (lf 86871887822876) (lf 990878240020267148)) (node (lf 12819243183) (lf 9003074085041039229092) (lf 116561118134336) (lf 12819243183))) (node (node (lf 11208302727) (lf 139100905971885) (lf 1040505) (lf 11208302727)) (node (lf 30238247673875) (lf 1925327) (lf 3408201) (lf 30238247673875)) (node (lf 35736342700049) (lf 14832853205) (lf 125354929586206) (lf 35736342700049)) (node (lf 106114751766673) (lf 66527500738633) (lf 14227767368) (lf 106114751766673))) (node (node (lf 684626317392527492) (lf 140200686117039) (lf 16980599003) (lf 684626317392527492)) (node (lf 118209782145171) (lf 1712209) (lf 3482023) (lf 118209782145171)) (node (lf 100617059377319) (lf 1826911) (lf 1376323) (lf 100617059377319)) (node (lf 846776247694688404) (lf 16980484325) (lf 138552827412566) (lf 846776247694688404))) (node (node (lf 936828446616682632) (lf 106115624304816) (lf 2089087) (lf 936828446616682632)) (node (lf 118757524684948) (lf 186923151433748) (lf 136349106503696) (lf 118757524684948)) (node (lf 1925293) (lf 140202699514015) (lf 126455917625396) (lf 1925293)) (node (lf 35737953558553) (lf 140203773452463) (lf 139654620758136) (lf 35737953558553)))) (node (node (node (lf 9463472261) (lf 106115557187741) (lf 1728691) (lf 9463472261)) (node (lf 86321931657349) (lf 1035945575865442498) (lf 3408153) (lf 86321931657349)) (node (lf 87421577519247) (lf 16711885015) (lf 10469572636) (lf 87421577519247)) (node (lf 12819226767) (lf 1892455) (lf 136352327729216) (lf 12819226767))) (node (node (lf 13355901063) (lf 9298023808194401697948) (lf 1040487) (lf 13355901063)) (node (lf 30238247673863) (lf 15906513101) (lf 3375445) (lf 30238247673863)) (node (lf 99517413531813) (lf 121510733455517) (lf 139648580960286) (lf 99517413531813)) (node (lf 12953460905) (lf 15638257833) (lf 16912449608) (lf 12953460905))) (node (node (lf 42333143965709) (lf 140200551866527) (lf 16846119099) (lf 42333143965709)) (node (lf 118209782145159) (lf 1712333) (lf 3416479) (lf 118209782145159)) (node (lf 127005875364007) (lf 14967070879) (lf 14362673238) (lf 127005875364007)) (node (lf 9002857884217955877012) (lf 16980484269) (lf 136354743648356) (lf 9002857884217955877012))) (node (node (lf 10134659219) (lf 1630403) (lf 140204511576254) (lf 10134659219)) (node (lf 32437673631771) (lf 9003002018649834406084) (lf 11275534360) (lf 32437673631771)) (node (lf 7315234853) (lf 14899937488) (lf 12214362166) (lf 7315234853)) (node (lf 66524816023605) (lf 16040927409) (lf 66524816023605) (lf 66524816023605)))) (node (node (node (lf 11074117765) (lf 139100906021021) (lf 16712114389) (lf 11074117765)) (node (lf 117110136316053) (lf 12101532526851584983048) (lf 3178789) (lf 117110136316053)) (node (lf 18144022470681) (lf 14564368537) (lf 136349911810076) (lf 18144022470681)) (node (lf 106114751783081) (lf 131407143297191) (lf 14362001475) (lf 106114751783081))) (node (node (lf 40133852209159) (lf 1564735) (lf 843831) (lf 40133852209159)) (node (lf 87421443301511) (lf 8707854109071898083468) (lf 3490133) (lf 87421443301511)) (node (lf 125906229469349) (lf 14832803997) (lf 14362001443) (lf 125906229469349)) (node (lf 12550840499) (lf 136904835899561) (lf 15772319828) (lf 12550840499))) (node (node (lf 112711552868493) (lf 140200551768223) (lf 68726792364093) (lf 112711552868493)) (node (lf 10330428896601853558792) (lf 14430150867) (lf 83572547584016) (lf 10330428896601853558792)) (node (lf 792726454291169416) (lf 17114587343) (lf 16644374648) (lf 792726454291169416)) (node (lf 104465887019174) (lf 9298226494919463764140) (lf 136354877866086) (lf 104465887019174))) (node (node (lf 14161207443) (lf 55531042054213) (lf 8523849793) (lf 14161207443)) (node (lf 120407194837147) (lf 1761367) (lf 13087473688) (lf 120407194837147)) (node (lf 12684992677) (lf 1876069) (lf 117659958689846) (lf 12684992677)) (node (lf 12685107379) (lf 130857723297968) (lf 12685107379) (lf 12685107379))))) (node (node (node (node (lf 1204357) (lf 9224227824150620029082) (lf 2007267) (lf 1204357)) (node (lf 46732801155093) (lf 1026932878448541828) (lf 3227907) (lf 46732801155093)) (node (lf 85837127663781805736280084) (lf 122609976533143) (lf 136349643374616) (lf 85837127663781805736280084)) (node (lf 15906218125) (lf 130307497681061) (lf 139650191573046) (lf 15906218125))) (node (node (lf 79187223900077411688054791) (lf 139101174472877) (lf 16443547861) (lf 79187223900077411688054791)) (node (lf 7822230220957683957892) (lf 1794253) (lf 3522869) (lf 7822230220957683957892)) (node (lf 18143888220177) (lf 9224371956933029675162) (lf 10603790366) (lf 18143888220177)) (node (lf 106114751766697) (lf 1071983720075411622) (lf 16644595832) (lf 106114751766697))) (node (node (lf 84122371432581) (lf 106115691372703) (lf 16712106200) (lf 84122371432581)) (node (lf 118209782161559) (lf 16040714439) (lf 3424613) (lf 118209782161559)) (node (lf 1026915284316102788) (lf 139103053717661) (lf 12080971828) (lf 1026915284316102788)) (node (lf 1387141674337476628) (lf 2056427) (lf 126458199326806) (lf 1387141674337476628))) (node (node (lf 113810124955783) (lf 96716463925156082222497824) (lf 1139548161054572732) (lf 113810124955783)) (node (lf 119307280507017) (lf 8043744303020015894674) (lf 13087408144) (lf 119307280507017)) (node (lf 10994736881380318609442) (lf 140202699579599) (lf 13087703092) (lf 10994736881380318609442)) (node (lf 35737953558581) (lf 17114718383) (lf 16913358972) (lf 35737953558581)))) (node (node (node (lf 1597587) (lf 68723839311901) (lf 2056403) (lf 1597587)) (node (lf 117108257235091) (lf 127008023109831) (lf 3358983) (lf 117108257235091)) (node (lf 990895282651873428) (lf 999917878962077846) (lf 11275567132) (lf 990895282651873428)) (node (lf 12819226791) (lf 8707908163813707907236) (lf 117660629778496) (lf 12819226791))) (node (node (lf 13355786375) (lf 139100905971869) (lf 991335) (lf 13355786375)) (node (lf 17044108140551) (lf 1794243) (lf 3457353) (lf 17044108140551)) (node (lf 303139) (lf 16980353243) (lf 126454441230366) (lf 303139)) (node (lf 12953460909) (lf 15638257893) (lf 14362001480) (lf 12953460909))) (node (node (lf 756683911430455428) (lf 140200686117023) (lf 16980598971) (lf 756683911430455428)) (node (lf 100615985488007) (lf 44535523123217) (lf 3252619) (lf 100615985488007)) (node (lf 127005338443943) (lf 69825364418591) (lf 1597608) (lf 127005338443943)) (node (lf 1098981675319574692) (lf 15906676941) (lf 139652339056726) (lf 1098981675319574692))) (node (node (lf 936845489248256140) (lf 12953567408) (lf 140203773386943) (lf 936845489248256140)) (node (lf 118757524684936) (lf 186922681532436) (lf 139647641436176) (lf 118757524684936)) (node (lf 1532079) (lf 122060556402896) (lf 136351522422836) (lf 1532079)) (node (lf 66524816023607) (lf 9372022478413690945710) (lf 139654889193596) (lf 66524816023607)))) (node (node (node (lf 10000343173) (lf 139101174472891) (lf 1126034062429536434) (lf 10000343173)) (node (lf 99516339658901) (lf 963883583311200390) (lf 3490073) (lf 99516339658901)) (node (lf 999886538786652302) (lf 14564384921) (lf 116558702215196) (lf 999886538786652302)) (node (lf 16040583343) (lf 131407277777095) (lf 138551351017536) (lf 16040583343))) (node (node (lf 13356032135) (lf 9298023808194401632412) (lf 1040471) (lf 13356032135)) (node (lf 47832447000599) (lf 14832738501) (lf 3391829) (lf 47832447000599)) (node (lf 95119098552453) (lf 139103053766813) (lf 1376291) (lf 95119098552453)) (node (lf 11879653521) (lf 136904835915945) (lf 17046683720) (lf 11879653521))) (node (node (lf 86321394720901) (lf 105015642808479) (lf 9372081034554964132026) (lf 86321394720901)) (node (lf 1253401) (lf 14027432081) (lf 3441021) (lf 1253401)) (node (lf 127005875298439) (lf 14967038159) (lf 15302197348) (lf 127005875298439)) (node (lf 1098981675319459988) (lf 15906480301) (lf 138553766936676) (lf 1098981675319459988))) (node (node (lf 10403094675) (lf 1728707) (lf 140203706269886) (lf 10403094675)) (node (lf 50029859676187) (lf 9003002018649834406036) (lf 98966247473176) (lf 50029859676187)) (node (lf 11879686309) (lf 14765719760) (lf 13087719478) (lf 11879686309)) (node (lf 66524279119897) (lf 15906709713) (lf 66524279119897) (lf 66524279119897)))) (node (node (node (lf 13221601413) (lf 106115557138605) (lf 16712114357) (lf 13221601413)) (node (lf 99516339626117) (lf 12101532530700077006856) (lf 3227941) (lf 99516339626117)) (node (lf 35736342749213) (lf 16711884953) (lf 139648446742556) (lf 35736342749213)) (node (lf 97318524493969) (lf 1071984270166999238) (lf 14362894422) (lf 97318524493969))) (node (node (lf 40133852209157) (lf 106115691405495) (lf 712759) (lf 40133852209157)) (node (lf 100615985504407) (lf 14027448519) (lf 3539285) (lf 100615985504407)) (node (lf 125905424130181) (lf 16980353229) (lf 15435874339) (lf 125905424130181)) (node (lf 12148170899) (lf 16712016041) (lf 136353669906516) (lf 12148170899))) (node (node (lf 112710479093893) (lf 7084410014100092207262) (lf 1711436585126035516) (lf 112710479093893)) (node (lf 10330428900450345598984) (lf 14698586323) (lf 85771570872336) (lf 10330428900450345598984)) (node (lf 1044931881915957412) (lf 14966972575) (lf 16912810108) (lf 1044931881915957412)) (node (lf 104465887019158) (lf 17114718439) (lf 138553901154406) (lf 104465887019158))) (node (node (lf 7748434236364146507923) (lf 125908377247941) (lf 8523817025) (lf 7748434236364146507923)) (node (lf 837756402579759250) (lf 1540282755446259734) (lf 10201137176) (lf 837756402579759250)) (node (lf 11611185293) (lf 59930430971941) (lf 125356540198966) (lf 11611185293)) (node (lf 12685107355) (lf 130857723101360) (lf 12685107355) (lf 12685107355))))) (node (node (node (node (lf 1597573) (lf 1548349) (lf 2007251) (lf 1597573)) (node (lf 46732801187861) (lf 1630279) (lf 3252619) (lf 46732801187861)) (node (lf 85837127663781805736230924) (lf 999917878962176198) (lf 138548666662936) (lf 85837127663781805736230924)) (node (lf 8707709976289488437388) (lf 128108474179749) (lf 13087801408) (lf 8707709976289488437388))) (node (node (lf 9597689991) (lf 139101174472861) (lf 16443547829) (lf 9597689991)) (node (lf 1237015) (lf 1695939) (lf 3408193) (lf 1237015)) (node (lf 35736342732825) (lf 1810525) (lf 116558836432926) (lf 35736342732825)) (node (lf 97318390276241) (lf 1908841) (lf 16913031292) (lf 97318390276241))) (node (node (lf 92919001325701) (lf 140200686117047) (lf 16712007896) (lf 92919001325701)) (node (lf 100615985488019) (lf 16040845519) (lf 3457381) (lf 100615985488019)) (node (lf 1026919682631049348) (lf 139103053652125) (lf 12215189558) (lf 1026919682631049348)) (node (lf 1387141674136010772) (lf 1941613) (lf 15772336214) (lf 1387141674136010772))) (node (node (lf 927837191354310790) (lf 106115624304816) (lf 1139548160517701820) (lf 927837191354310790)) (node (lf 119307280490633) (lf 1744981) (lf 117657408552976) (lf 119307280490633)) (node (lf 1433773) (lf 122609976598687) (lf 12080185396) (lf 1433773)) (node (lf 31339772813337) (lf 16040714415) (lf 17047576702) (lf 31339772813337)))) (node (node (node (lf 106662426886276) (lf 68723570810909) (lf 2056371) (lf 106662426886276)) (node (lf 99516339626131) (lf 118211393151111) (lf 3383707) (lf 99516339626131)) (node (lf 990895282651824268) (lf 999917328870719638) (lf 98966515908636) (lf 990895282651824268)) (node (lf 11745419407) (lf 9003056068993060733092) (lf 126456722931776) (lf 11745419407))) (node (node (lf 11208351879) (lf 139100905906333) (lf 991319) (lf 11208351879)) (node (lf 30238650343447) (lf 1053962173398220994) (lf 3162443) (lf 30238650343447)) (node (lf 1351717) (lf 14832853149) (lf 136350046027806) (lf 1351717)) (node (lf 11879686289) (lf 128108608659625) (lf 15435874376) (lf 11879686289))) (node (node (lf 756688309476966532) (lf 105015911309471) (lf 17114816731) (lf 756688309476966532)) (node (lf 118208171532423) (lf 1712335) (lf 3449251) (lf 118208171532423)) (node (lf 100616656707719) (lf 14967070935) (lf 1376328) (lf 100616656707719)) (node (lf 1098981675319574676) (lf 15906676909) (lf 126459138850916) (lf 1098981675319574676))) (node (node (lf 936845489248256136) (lf 12953551024) (lf 140204511707358) (lf 936845489248256136)) (node (lf 118757524668552) (lf 1531274456545656852) (lf 85772107743256) (lf 118757524668552)) (node (lf 128655344124076) (lf 14899970264) (lf 139650057355316) (lf 128655344124076)) (node (lf 66524279136281) (lf 16040960209) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 11074084997) (lf 103916399665309) (lf 16980582645) (lf 11074084997)) (node (lf 99516071190661) (lf 1035941177349128326) (lf 3522841) (lf 99516071190661)) (node (lf 999903581552459926) (lf 136903762043033) (lf 117658213859356) (lf 999903581552459926)) (node (lf 16040452239) (lf 131407277777063) (lf 139650862661696) (lf 16040452239))) (node (node (lf 7305658333200028598407) (lf 9298010295745849426076) (lf 1040439) (lf 7305658333200028598407)) (node (lf 100615582834835) (lf 15906480325) (lf 3424597) (lf 100615582834835)) (node (lf 125905692598437) (lf 14832804045) (lf 12214255651) (lf 125905692598437)) (node (lf 12953460881) (lf 16712016101) (lf 117661971955796) (lf 12953460881))) (node (node (lf 95118293082253) (lf 140200551833775) (lf 2072701) (lf 95118293082253)) (node (lf 10330320810210796666888) (lf 14027432081) (lf 3506557) (lf 10330320810210796666888)) (node (lf 1035923583082487942) (lf 17114587351) (lf 15436415078) (lf 1035923583082487942)) (node (lf 1499191) (lf 139104127590605) (lf 139653278580836) (lf 1499191))) (node (node (lf 14161191059) (lf 1859779) (lf 1148555359906676926) (lf 14161191059)) (node (lf 87421711769747) (lf 9002984002601856041108) (lf 100065759117336) (lf 87421711769747)) (node (lf 12685025453) (lf 15504023779) (lf 12214403126) (lf 12685025453)) (node (lf 66524816023577) (lf 15906513073) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 11074183301) (lf 106115557138589) (lf 16980549861) (lf 11074183301)) (node (lf 117110136348821) (lf 12175328519692063703106) (lf 3244331) (lf 117110136348821)) (node (lf 18144022437905) (lf 1117012018962530456) (lf 11275583518) (lf 18144022437905)) (node (lf 11879702697) (lf 1071984270166999206) (lf 15302418532) (lf 11879702697))) (node (node (lf 40133852274697) (lf 106115691405471) (lf 2039929) (lf 40133852274697)) (node (lf 118208171548823) (lf 14966989007) (lf 3359063) (lf 118208171548823)) (node (lf 99517413499013) (lf 14832738461) (lf 16643981347) (lf 99517413499013)) (node (lf 12550856883) (lf 1941739) (lf 138552693194836) (lf 12550856883))) (node (node (lf 43433863667727) (lf 9371810785588751483038) (lf 139104127525053) (lf 43433863667727)) (node (lf 10330428900450345582600) (lf 14295916691) (lf 86871082516496) (lf 10330428900450345582600)) (node (lf 1044928033423917192) (lf 17114587295) (lf 17047027838) (lf 1044928033423917192)) (node (lf 100617260679318) (lf 16040911055) (lf 139653412798566) (lf 100617260679318))) (node (node (lf 1220629) (lf 125907840311429) (lf 8389599297) (lf 1220629)) (node (lf 981886983818403986) (lf 122610110881991) (lf 116558433779736) (lf 981886983818403986)) (node (lf 15906218149) (lf 1603340847951945796) (lf 126456051843126) (lf 15906218149)) (node (lf 16845873339) (lf 130857454665904) (lf 16845873339) (lf 16845873339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7522f7c1ed0a8d 0x8a40e5c1cb0812 0x7722f8c09d027e 0x4e40e545f38372) (w 0x5f408445f5813a 0x92c0b745f782f6 0x134c26145f98482 0x123c25f82fc8987)) (q (w 0x119a247c0dd0922 0x712233c4690806 0xd941834469810a 0x12fe26c84be8923) (w 0x95c238819103c5 0x119c10d822f02de 0xe3420283908bf7 0xe46208839e871b))) (q (q (w 0xa122fec40d08dd 0xbcc17a83cb0042 0xb74210844b08c2 0x43c0fe81008bff) (w 0x112423046018216 0x2040e246038842 0x107421185e88c0b 0x8fc124816e8c0f)) (q (w 0x182618e85b0847f 0x1124232460b89fa 0x129e26984a68c1b 0x15742aa83cb0c05) (w 0x1112307c5510abe 0xc6c2a84611882e 0x185612d816e8c27 0x12d230bc25903b9)))) (q (q (q (w 0x129c250461989a6 0x133c25b426584ca 0x12de2248462894f 0x9ba30dc1a502dd) (w 0x26c2a2461d8366 0xf2c233461f8aa2 0x188e0a781de8c43 0x72a312c1bd039d)) (q (w 0x88423246278266 0x53c01b46298846 0x8b42118464806f 0x18b621a85ea8c57) (w 0x5ba317c44d02dd 0x134c250463182ea 0x16962d2800e8c67 0xd1c31ac3d108cd))) (q (q (w 0x18de26084a2868f 0x132c25c46398976 0xe0c176863b898e 0x18fe11681ce8c7b) (w 0x12ea320c25102dd 0xd6418644bb8982 0x190e20981de8983 0xdb2322c44b0649)) (q (w 0xf2c1fd4647867a 0x192e1af83728c93 0x1182326c3410c55 0x17ee2fd864f8812) (w 0x3a328c1b304d9 0x108c31f45238a46 0x89c137463f8372 0x133e26784d48ca7))))) (q (q (q (q (w 0x105232ac09301dd 0x1124237445388a6 0x864115816e8caf 0x196e0dc81d08cb3) (w 0x12aa32ec41b0885 0x5ba32fc4b509a6 0xba210dc21b045e 0x5ba174c489096a)) (q (w 0x7440e7824f02f6 0x1892244c1b90be6 0x23c31f44b5811e 0x19860df816e8c4b) (w 0x1052331c09d0c7d 0x8f413446658896 0x19a620b84428ccf 0xfec15e83d5055d))) (q (q (w 0xfe21eac27307fe 0x11ba335c3ff02f2 0x110c223840305fe 0xfe433583da8cdb) (w 0x19c6228816e8cdf 0x143a24bc48b092d 0x1074221450f8106 0x129e25384d48ce7)) (q (w 0x121624384850001 0x121e0c6818904cd 0xfec1ff82b307b5 0x45e07c811689ab) (w 0x732229c2e108a5 0x5340b746758372 0x122e24584a48cef 0xa7a0b2c49f02c9)))) (q (q (q (w 0x8440b7449f8962 0x8a410b816e894b 0xd8c07d8324842f 0xe406f44b1889e) (w 0x128426984928cf3 0x12ae26184aa8943 0x73a269c01f039d 0x132c256467b82f6)) (q (w 0x143e042850e895b 0x124a33ec3d90715 0x1204000467f8c32 0x91c23840018906) (w 0x120e1e286708903 0xbac338c67f01b1 0x1a0e33f82ea8d03 0x11c2342c1510abd))) (q (q (w 0xa041c746878892 0x125431b81c48d13 0x6be0d7806c892b 0xb7e16f81c10829) (w 0x11da31bc0f700f9 0x63c034468b84a6 0x1a2e228868a80d3 0x8e2252c21d0949)) (q (w 0x111a119c23302d2 0xb0c14a4239863a 0x110c336840308de 0xe6c1cc803504e6) (w 0xc4c21e85cc8cdb 0xe643368585088e 0x10521ccc66d0d0a 0xacc1fd466d85c6)))))) (q (q (q (q (q (w 0x63c03342b387fe 0xa2c1a682fc831f 0x9a40d084a485fb 0xca4175434d84da) (w 0x1a3618984448d0b 0x118c20781750399 0x19fc06b468f82f2 0x1a4e18c84448d23)) (q (w 0xec422146958836 0x59c0b4825e8d2f 0x1a6e1f5816e8d33 0x1a3232fc65f0539) (w 0x133c262469d883a 0x6e42698674898b 0x134e06585a4899f 0x1a7e123835708e5))) (q (q (w 0x84e109822302dd 0x402350c35f08e5 0x1a8e084810f065e 0x732352c68301ad) (w 0x1a9e0b481bb028a 0x1aa6019803503bd 0xe7a14dc4ab0535 0xac07646ab86ee)) (q (w 0x7740c681570d5b 0x5c0e846af83be 0x9b2358c09701de 0x90c10946b38346) (w 0x199a35ac26d04de 0x6b40d1816f0426 0x129c22e46678d6a 0x18ee31d837e894f)))) (q (q (q (w 0x8fa07ac0f50209 0x1ade134826f035a 0xdca35cc2cf06e5 0xdba35dc2cf06aa) (w 0xfcc13646bd865e 0x55a35fc24708e2 0x76c0ee81890182 0x11c41cb81da8d83)) (q (w 0x132c2634397848e 0x3b400a80ea898f 0x1b0e1d884468997 0x9ba362c18904d9) (w 0x92c2fc84a50356 0x103c0e7434d869a 0x90c0d6816e8d8f 0x1b26134826f047a))) (q (q (w 0x1b2e12186c503b5 0x812366c23d02dd 0x91c0ed40f981f2 0x5400b81ca8d9f) (w 0x1b4e1e584628da3 0x18c236ac31501d9 0xb41d046318316 0x7540dd86308daf)) (q (w 0x7420eac26f039e 0xc3236cc4050822 0x68c25246db869e 0x120620184808dbb) (w 0x129236fc15503bd 0x1b86137826d0486 0x97a371c0630231 0xf740ab46e583f2))))) (q (q (q (q (w 0x1b9e23881db07ca 0x8d2320c2570c81 0x50c0e846e982da 0x6440ed46eb884e) (w 0x112412b84710323 0x17cc0c681de8ddb 0x11340b786ef8372 0x17cc37786e48de3)) (q (w 0x19ee33d81d08dcb 0x5fc379c6410be5 0x73c0e684b701c6 0x6e421186ed0cb2) (w 0x1bd616c807081c7 0x73c37784890dc9 0x91c2f946f78372 0x6e437686588df3))) (q (q (w 0x1bee24184708ddb 0xbc237ec41d0889 0x8fc13646918d22 0x89410a816e847f) (w 0x1c0604386848dff 0x1c0e0b3816d046d 0xe72382c40f08e1 0x10bc316470786ee)) (q (w 0x11cc1f284828c5b 0x2f430b470988ea 0x1854384470b8372 0x1b2230ac3dd0d16) (w 0x9ba36ec6e10dba 0x11ca386c21d035a 0x1c3e241816f04a6 0x75420783bf08c5)))) (q (q (q (w 0x7561108269039e 0x1c462d9827b0ba9 0x6e00d817d0289 0x1152017c02f031d) (w 0xf041f6417d878a 0xa4e1398292831f 0xde214bc273052d 0x9cc14a437984ee)) (q (w 0xb9613a82e4852b 0xa12141c2710505 0xefc1ed428584e2 0xfb620e867487b7) (w 0x4c222ac41d0cb5 0x79c234412d825a 0x11a620f867c8263 0xbf232dc4250d11))) (q (q (w 0x8ac34742fd8162 0x5ae0b583d48cfb 0x12221eac2ad0bfd 0x11242fd44898dde) (w 0x9624680248bf7 0x9214fc4af053d 0x12a424c402589b2 0xa7e268829e891b)) (q (w 0x3a24cc4cd0939 0x9d400742a7854e 0x9c6138800e84eb 0x3a139c273001d) (w 0xa8c007427784ee 0xab6156800e8547 0x3a24ec54d001d 0x166400744a98b3e))))))) (q (q (q (q (q (q (w 0x13362c3800e895f 0x3a268c5a7001d 0x167400744d98b52 0x15d62ba800e8a9b) (w 0x3a2c3c5a1001d 0x159400744fb89f6 0x1396272800e8acb 0xaba007c511001d)) (q (w 0x1c157400d801a 0x2e00582ae800f 0x19f2157c41d099d 0xa941ea44cf8846) (w 0x2c00685a4854b 0x16921eac5e3000e 0xe82288c0c1016e 0xb4c1fc459982a2))) (q (q (w 0x8d40e7459d879a 0x8d620784510cf6 0xfea2cfc64103b9 0x9722d0c3b307ba) (w 0x112432b8473032a 0x175c13d85b48b4f 0x17fe09c81d08b53 0x1a26211867d8372)) (q (w 0x1a3e2da83ab0bad 0x1c4e29583ab0a49 0x1c5623f847d0bd9 0x9d211ac4030469) (w 0xdb238bc643029e 0xeac2d94719859e 0x94431843ab8baa 0xe440b0815f03b6)))) (q (q (q (w 0x1c6e0a883dd0766 0x1c761ee83b30721 0x1c7e06080b70939 0x1c861ee8151073d) (w 0x9a40d081ab0d99 0x90c13646cd84de 0x1c9600f81cc8e47 0x5bc353c6a70376)) (q (w 0x9bc13484cf0316 0x20c17841d583aa 0x19fe33f82f08e4f 0x18cc0e2472981be) (w 0x11940bc862e8e57 0x1124239462f88ce 0x88421181d48e5b 0x7c0bf814483ab))) (q (q (w 0x119420781cd039e 0x1a9c0e741cd88ce 0x6840b746a78376 0x6ec07c41a18356) (w 0xb8c064807c81f3 0x32604780f7037a 0x1a020d5c61905d5 0x1134232472f815e)) (q (w 0x1c00584d88e63 0x34c26947338bce 0x1cd61e984b689a7 0x1cb239bc1b9039d) (w 0xf741ff473984b2 0x1cf61ee84748e77 0x12a239fc4290b7d 0x12a6003800d0016))))) (q (q (q (q (w 0x195a39fc4230e7d 0x8ac39a474187c6 0x6b413547358846 0xe7a135c24d0e12) (w 0x15323a1c3e102a6 0x171c00680070016 0x1d1e2fc87088e8b 0x6b40d185f90df5)) (q (w 0x195c0ca870e8df7 0x512387c7350e5a 0x1a6420e8675055e 0xe720a2c5f30dca) (w 0x1cca157c46f0816 0x185a399c5e7001a 0x68c0b7474981a2 0x11bc2f3474b835a))) (q (q (w 0x11d23a6c3c1078a 0x6c084474f87d6 0xf0c1bc475183a6 0x1c9639281ce86f3) (w 0x1d223a9c2e304e9 0xf8c33747498372 0xf441a186028cdf 0x27c10b81ce8687)) (q (w 0x1d5e15b82848eab 0x4e037801300d9 0x3623acc14b03b5 0xd84183475b8926) (w 0x4b60b9812c8ebb 0xe7a0b9c3b30e41 0xe66235839d0732 0xe54390c2c5052d)))) (q (q (q (w 0xb0c1828294872b 0x80c0be43058066 0x1d7e18b844482fb 0x5bc1e5820308c5) (w 0x884137818b099e 0x1572267c41f0ab2 0xf6c1fe476188fe 0x1d9623e855a8ec7)) (q (w 0x6e42cf817f096d 0x7723b3c4230cea 0x6e422686ef04be 0xe1417284148ed3) (w 0x119404586a7065a 0x1bdc12f867508c6 0x156437781dd0dca 0xb9c3b484230372))) (q (q (w 0x97e17d811104c6 0xb96309861f01d5 0x3b4045802b0939 0xc540ef86f70d62) (w 0x77a1c2c1b90ab2 0xc743b246138372 0x1274309802b01da 0x147c244808b012e)) (q (w 0x154c2af855904be 0xb942118263070a 0x156436e425f8386 0x97c376876685cb) (w 0x97e2ac82e50a92 0x154c071831d0c59 0x97c38f80c50d62 0x38e2ac81b90846)))))) (q (q (q (q (q (w 0x118212fc31d0c21 0x1d2c39142e58796 0xe1636482150dfe 0x97c2ad81f30a92) (w 0x38e2ac80e30a8a 0x8840ea84cf04d1 0x97c2ad41d58ab2 0x7542a281e90913)) (q (w 0x12220eac0e30a8e 0x38c0ea85490bde 0x15120eac76101c7 0x1112244c31d0dfa) (w 0x1b0c35744cf863a 0xc7438f84cf0812 0x17be21c8556899f 0x132c06285530d86))) (q (q (w 0x12240f28547099e 0x7560ea855b063a 0xbb2244c4c706fd 0xf7437d44cf8c76) (w 0x8e40f4855a8c23 0x1bec36083f30a8e 0x9a4252854503f6 0x18440d1874b0482)) (q (w 0x9062ac81d50a92 0x154a1cac39508dd 0x10cc2ab43f38872 0x18ee23c855a8c3f) (w 0x1b0a0f4c1e90a89 0x1a9e21a8553062a 0xcc15e86c3052d 0xc5418383730612)))) (q (q (q (w 0x187a357c68d080e 0x7a42a3461f8d4e 0x157430f863a83d3 0xac36b40e381c6) (w 0x18ee1e684008c3f 0x91c12584a503d1 0x9042ac826d04de 0x1112120c55b03d3)) (q (w 0x7a42a4424b8832 0x7a6071855f03aa 0x1afc353c43d0a8d 0xc7411c84450806) (w 0x7542a481e90ab6 0x9020f4c0e30abe 0x7a42a983570d5e 0x7542a480e30abe))) (q (q (w 0x756062830881c7 0x1bfc13383f1096d 0x3ba0f4c68707ca 0x17e41344241808a) (w 0xa407742678e1a 0x5041c546af81d6 0xddc1c546b1879e 0xede1db84428d7f)) (q (w 0x1c9a0c8c1950321 0x1c1436746c184f6 0x55a367c15307d6 0xc424e46d78062) (w 0x1b960ee81db00e6 0x18f21dbc419076d 0x1b9439b46ed84f6 0x1b22372c1b90e4a))))) (q (q (q (q (w 0x156c0f785470ab2 0x1bee07184f3083a 0x64423c84810abd 0x7bc2a386fb094a) (w 0x1074211855b0aba 0x38c27985590812 0x151c0dc86ca8903 0x129407184f303de)) (q (w 0xbf428f46fb8ab2 0x1bec34a855a85fb 0x155c11f82fc8e0b 0x156434b81a30a9e) (w 0xca417584b3097e 0x154c07184f30106 0x1be42a341a38d1a 0xfc06b80a7016a))) (q (q (w 0xd34270854f024a 0x12f424b81a30abe 0x1544194808305d6 0x156c34685530e0a) (w 0x884286855d0df6 0x156410f84a5043a 0x68e24080e309e6 0x68c13482470d4d)) (q (w 0xd3612386e485fb 0x156c34682fd0aa5 0x68c1a6854703de 0xbf624080e309e6) (w 0xbf41a6c4350abd 0xbf6240868d0aa6 0x9a4370823d0c61 0x7bc2a386750ab2)))) (q (q (q (w 0x38c27982fd0ab6 0x1b0a0d1c4810346 0x10cc2a985570626 0x151c123855f086a) (w 0x13cc0fa855b03ce 0xbf60d1854501c6 0xc41d886cb02ad 0x111c20481dd03b6)) (q (w 0x156c0f38547088a 0x13cc0d1854503ea 0x17ba240c2fd01c6 0x156c18985530762) (w 0x13cc0d1854503ea 0x1b9c1a644bf81c6 0x10240ee81db0062 0xbf425f84430806))) (q (q (w 0x79c2a383130aa6 0x68c2a281f50ab6 0x68e24080e309e6 0x151420e868d07e5) (w 0x15240fb855b03e2 0xbf607184f30346 0xbf41f9c6970aad 0x156c0f88545083a)) (q (w 0x13cc0d1854903ee 0x8417a40e381c6 0x19fc06c41a385e6 0x120604080d885fb) (w 0x71225fc3bd0a95 0xf9423a44e18c72 0x1b2e21885a28a97 0xdc2370c11b0e5d)))))))) (q (q (q (q (q (q (q (w 0xf7423746e585b2 0x17602e86008dcf 0x11d2300c3550e31 0x71237cc3e306b6) (w 0x89c23246fb810e 0x1c661af84748e0b 0x193238fc297061d 0xb4c1ba47278892)) (q (w 0xc24161830a8e5f 0x1d8618e80ea8587 0xbda3b2c04901d1 0xc2217ac2f5056a) (w 0x111a3b3c3070066 0x12fe25f87698626 0x15ca3b5c3cb0715 0x12fe25f859b087a))) (q (q (w 0x10142cdc3dd0731 0xef4221476d8886 0x3723b8c41d0edf 0xa3c18740dd807e) (w 0x1dce02180e8851f 0x1b2a3bac41f05c9 0x1d9a25fc573097e 0x88430e4573881a)) (q (w 0x1dde0c583fc8d97 0x1b4a322c34f0c89 0x138417646d3883e 0xd4422783248ef3) (w 0x1df620b868c8ef7 0x111a3bfc2e10ecd 0x1640384781877a 0x4bc0b142d785ae)))) (q (q (q (w 0x1e161f383fa8f07 0xc223c3c297060d 0x5440af478985c2 0x107c22482e48f17) (w 0x104e20981dc85cb 0x1e3619c842105e5 0x77a3c7c3390c05 0x10a40e8479182a2)) (q (w 0xec433447938136 0x6e421381d08f2b 0x1e661ab846e8f2f 0x1e5a3a0c35b0e81) (w 0x10e42e7479b8276 0xb3c33745cf8b86 0x34257466f8542 0x12be2dd800b000e))) (q (q (w 0x1d4a07cc25301f1 0x94e18683090522 0x42e19f80590215 0xfea2ddc19b0c35) (w 0x119c10d83e1033e 0x5340cf81608c37 0x1e761ee83a28ea7 0x19123cfc3770b31)) (q (w 0x3fa322c32d05c2 0x190434340ff8402 0x60c0fc816e8403 0x12023d0c46508c2) (w 0x540ad44818236 0xb843ae401f803e 0x3fe07f81148ebb 0x45606283150619))))) (q (q (q (q (w 0x1d623cfc3af0f3d 0x31418547598486 0x10a405085fe8f47 0x1e9606986228bff) (w 0x14fa08ac3570229 0x10b429e47a788fe 0x1eae04b86888f53 0x57a03ec40700f9)) (q (w 0x1aaa3d6c139002a 0xb6403746ab82a6 0x1ec61e884b68f5f 0x14da3d9c3570e59) (w 0xf7434345378862 0xade15b82828f6b 0x1aca3dbc12501bd 0x99c38684a50bf2))) (q (q (w 0x1ace123865084cf 0x1ee61cf82c50529 0x8e23b9c0c10ee5 0xf9437f47bb877a) (w 0xdbc15f83748f7b 0x1db61d8876c857f 0x10d42a1842f0a7e 0xbaa29ec4390a7a)) (q (w 0xec42cd47bf8c72 0x1f061de87688b37 0x14d629a853d0a76 0xdba3afc4170ebd) (w 0x11c07747c386ae 0x63e160818e8f8b 0x119a3e3c0230505 0xb4c20047c987a6)))) (q (q (q (w 0x10ac29f47cb87a2 0xf743d447cd8a6a 0x14fc1ab846f0f53 0x112429e853b0a6a) (w 0xdca3e7c7cd0a86 0x1f3c2a047d185b2 0x150429a87a68a83 0x14fc3d484748a83)) (q (w 0x91c29b47a78a6a 0x14f429d83570f4e 0x1f342a185410a72 0x12da29ac5350a7e) (w 0xecc3a94537882e 0xa9619882a48a73 0x19ba11ac4490469 0x10a43aa43318556))) (q (q (w 0x73621181cc8a77 0x1b3a29ec3b30c35 0x1b1c315453f84ae 0x10841a2809f045a) (w 0x15061de8668813f 0x10522a1c3bd0a91 0x150c339461b86f2 0xad615a87c68a87)) (q (w 0xa12315c31f06dd 0xbd617a8023070e 0x10bc1c3c4390bb5 0x12a62e884a88cdf) (w 0x17461e9822b08cd 0x1b3e1ab83150fa1 0x1d4e06180b909b1 0x1d5600480030149)))))) (q (q (q (q (q (w 0x3aa120c0970481 0xbe23d3c0b90116 0x10c42c247a9850a 0x15ea3e7c42b0f9b) (w 0x1f4e21787d18862 0x1f4c2c0843d0b91 0xe941e0869a8fa7 0x1a6e1ab830e874b)) (q (w 0x1f56169833f06e1 0x1a3ebc3110f19 0x2168c2d505a2 0x14d424240018a6a) (w 0x59629a8164890b 0x77a29ac2cb0801 0x1e2c1c880470a22 0xe440ef47d982a2))) (q (q (w 0x5441d7839e8fb7 0x52c0b747dd86ee 0x1f7e207844d03be 0x9ba3f0c4190edd) (w 0x1ef434347e38426 0x58400b815c8d0f 0x193e207864e8f7b 0x1f96215842d0bbd)) (q (w 0x43a3f3c31506e9 0xdfa0c2c1850306 0xa5c186429b8536 0x5b4118425384a6) (w 0x52c330430d82ce 0x1baa330c1e10b3e 0x82437d47e9812e 0x1fae0d985588df7)))) (q (q (q (w 0xe7a3f6c02d0529 0x3140ef47ef875a 0x3b403980ee8fe3 0x1fd608f80de8fe7) (w 0x1b5e0ed86d703b9 0x3a204cc09901dd 0xc435640938126 0x1ab623e85e68063)) (q (w 0x1d323fbc33b06e1 0x1d363f5859108fa 0x11ec22184170bc9 0xf0c1e083990bce) (w 0x16443a685e3076a 0x1f5a1ccc5590fd6 0x190c18445e585b6 0x1d361d985588c87))) (q (q (w 0xe7a3ebc47d0bc5 0xf0c1e080350e9a 0x1ab41ab83988ff3 0x178a356c7eb0b22) (w 0xbfc3a686ad088e 0xaac3fc82950732 0xf043a683a28557 0xbfc0ac839c85ff)) (q (w 0xaac2ac83c30782 0xaae05e80ec82b3 0x1e6217fc1b903b5 0x17621ccc3c1078a) (w 0xf160ac83c3885a 0x176421c87690b8d 0xf161e285e302b2 0x1a822e3c4390b8d))))) (q (q (q (q (w 0xe642e346ad84b2 0x15620acc1590bb2 0x179c3eb83c5077a 0x5663f5859102b2) (w 0xfea1ccc035052d 0xf060ac83bf0782 0x7c41e2c0850e55 0xf061de83c08b23)) (q (w 0xa661bf84ab0531 0x15621e0c3c10ab1 0xf0c0ac83bf0b42 0x179a0acc3c10bc6) (w 0xf042f181590856 0xe0c01c878282b3 0x4b41bf43bf853a 0x11c049412d8706))) (q (q (w 0xe0e0e086368127 0x7321e0c35f0e71 0x50c24e41cd8442 0x9ac11187088787) (w 0x13bc393850684d7 0x18fa255c4f50a12 0x5643784559812a 0x171e0aa83a08b43)) (q (w 0x77411e824302dd 0x11e42ca45d982b2 0xf7438345e388fa 0x56410045e7875a) (w 0x18de0ac86408403 0x18fe1bb83dd0fdd 0x195a320c40b0711 0xeb41c446f187d6)))) (q (q (q (w 0x5642fc472786ee 0x5be0ac816e8bf3 0x13522fdc1590bf5 0x56410d44d582b2) (w 0x85e0ac82168437 0x84a252c1590949 0x56435a421382b2 0x1ade0ac86b68d6b)) (q (w 0x1b7230ac1590c29 0x56431846dd82b2 0x1b260ac86c88c63 0x1bfa11fc159047d) (w 0x56432c46ff82b2 0x1bde0ac86f68cb3 0x167a379c1590de5 0x56438d459f82b2))) (q (q (w 0x1e0ac80068e37 0x18ba366c1590d99 0x5640d0462f82b2 0x2e0ac800a8343) (w 0x1c3a006c1590019 0x5643a3470f82b2 0x14ee0ac853a8e57 0x1d2a0f4c15903d1)) (q (w 0x564133473982b2 0x18460ac861084cf 0x199a1c2c1590709 0x5643d0466782b2) (w 0x16ee0ac85ba8e8f 0xb4229ec1590a79 0x5643f142d182b2 0x19de0ac86768e97))))))) (q (q (q (q (q (q (w 0x1982343c1590d0d 0x5643ef466182b2 0x1d3600684d082b3 0x1c006800b0b0d) (w 0x11d412d86588f07 0x1184306837107de 0x1e723ccc4490846 0x66c10947a18766)) (q (w 0x9bc10e85f88427 0x17e4134421d84da 0x8740cd81a5094a 0x9bc11185f8843b) (w 0x17e2111c1b304da 0x696134826f034a 0x1272384c6370e11 0x9b23ebc007001a))) (q (q (w 0x89410a85f90b76 0x8f42dd41a5834a 0x1c8a3efc26f04d2 0x1f7c10a86ff0b76) (w 0x96e12d854a8e47 0x195a2a5c1bb0b4d 0xfbe1b8846707de 0x2ec03280ff0231)) (q (w 0x1c005874c80cb 0xb3c18f83728177 0x4661f2865881ff 0x169e11686c70c99) (w 0x143c277808709e9 0xfbe10d83ee89eb 0x143e0fb81ed09ed 0x1332363c47f09f1)))) (q (q (q (w 0x85c313474d88fe 0x136a313c2570c6e 0x95c1f747e38246 0x5ba3f5c44908e6) (w 0x147a3f7c19f0352 0x1fe62ae85470782 0x1fee213813b0ce9 0x93e12a824f02dd)) (q (w 0x19d2330c6370cc1 0x27427d47fd8266 0x188a3ffc4ef011e 0x54438e48018372) (w 0xd7c3cc471d8f22 0xfbe37883ee8f33 0x6161a081850bf5 0xecc1ee81a907f5))) (q (q (w 0xfbe1a083ee8bf7 0x5ba378c00b0fad 0xecc2cc47d7847a 0x1e42401c7910822) (w 0xf1c1c048058372 0x201e0a881da8703 0x1f5a404c19f003d 0xf1c14d42438486)) (q (w 0x5841dc81468537 0xb3c1b847d782b6 0x93c08b816e9017 0xf2c20f8640822f) (w 0x1faa320c7750772 0x84c35a47eb8682 0x61433042138fbe 0xca410784a6830b))))) (q (q (q (q (w 0x2f407544a78e02 0x33406385a48d6b 0xed43dc83a08fbf 0x146c04185048f73) (w 0x5bc03c8204901b 0x17d420181330b4a 0x53c10b87370396 0x189c2f981db0296)) (q (w 0x177a407c1b90bd6 0x76c12b84390d2e 0x10740e782170296 0x203e21781b9101e) (w 0x18da408c6a90741 0x204e0ed815b02ee 0x1bda40ac5110de5 0x205e0dc867b0bb2))) (q (q (w 0x1ff23acc7590949 0x4e440a47fd842e 0x188c2d248158266 0x188e04b808b0a22) (w 0x1cc00180c10145 0x1d660dc87589033 0x6a43f6c7ed02c1 0x16640ca82c502de)) (q (w 0x10440f083b50722 0x188a40dc1df037e 0xed422146238372 0x11a609b8468903b) (w 0xf5240fc3e1073d 0x1f541678821865e 0x3e2411c37306de 0xf5207cc16f0906)))) (q (q (q (w 0xdd41ad8351067e 0x120a412c2d91046 0x1f40e7466b8cd6 0x1f60de808f01ee) (w 0x3de09386710d09 0xe1a338c35d07a9 0xd7440545398a72 0x67c1f383fc8d0b)) (q (w 0xe2a413c65908be 0x1342414c3cb0772 0x72a415c0470086 0xada416c095042e) (w 0x861c7838b0042 0x72c0dd813302dd 0x5ec13742b7839e 0xc0a3482f847e))) (q (q (w 0x15aa001c1750f72 0xc0b041758872 0x32001c40502be 0x86a418c32f067e) (w 0x11ec2c94833832a 0x1444402866e906b 0x19ba41bc5e90f56 0x188c40a86d902e6)) (q (w 0x188e217847b0bd6 0x188c36cc6dd0b25 0x16042828837085e 0xc7437e4623885e) (w 0x188e3b88622902b 0x133c41bc27b0b61 0x20e603f84270ba6 0x76c12b87fd0c6d)))))) (q (q (q (q (q (w 0x16940a788390ffb 0x17ac407808f013a 0x146c109859308f6 0x6e4217832908b2) (w 0x1b6623d86d89073 0x29c05886170a5d 0x10140b983869077 0x1ff241ec42f0bd6)) (q (w 0x23c04e85a5029e 0x10bc2f581b9101e 0xe438d83868ffb 0x146c40681270d4a) (w 0x164c41d883d0ffa 0x20e436c85eb043a 0x1b660dc842f01aa 0x16840b780290a71))) (q (q (w 0x189432685a5089a 0xe1a29cc5d10cc6 0x174a312c15d0766 0x1894097813b0dda) (w 0x86432c87ef0296 0x1cc2d04625885e 0x1cdc39284650146 0x18942d8464d8372)) (q (w 0x174429c880d0c9a 0x17a430380d505ce 0x131c1c04539885e 0xbac2d084b908c6) (w 0x4bc09980a300e6 0x1cdc33a87250ba6 0x20340dc82e70ff6 0x28c16788268147)))) (q (q (q (w 0xd04196833d07aa 0x181c2f48539064e 0x35421785810db2 0xeec33940a38ee2) (w 0x10f4051862285d7 0xe061f486568147 0xf521ddc33f1041 0x5d2231c35106b6)) (q (w 0x15b421a856f0eda 0x28e051842f02eb 0xe4416287ef0fd9 0x5443c88803037e) (w 0x188e21a85ec8a73 0x13aa312c1511035 0x5443dc464d8256 0x1bb60a883868db3))) (q (q (w 0x1bea3dcc6a904e5 0xebc3c546398c72 0x1e2e0e085a4875f 0x10bc3f6c47b0bd1) (w 0x203e38d866e8ffb 0x1ff42f58511008e 0x206e21785050b26 0x7040ef842f0dd9)) (q (w 0x203c02380430b4a 0x164c3fe85eb085e 0x10bc282881b085e 0x203e17d87d28ffb) (w 0x11ec2f547fd8ffa 0x124a410c42f1037 0x4ac06c8827878a 0x3dc28d882509d6))))) (q (q (q (q (w 0xc7c0f880850416 0x3de17380d505f6 0x964239840f1075 0x3dc058852f06be) (w 0x2084051843d0b02 0x164c3fe85e9085e 0x17ec1c340f7885e 0x9b431685f90306)) (q (w 0x3dc0d9842f04de 0xf541dd872e81ef 0x17ee411835306ba 0x14223fec35107a9) (w 0x1de2410c4f908f6 0x165c2d4820b03e2 0x10d4042876f0832 0x28c3c0831d1042))) (q (q (w 0x16443ad482181ee 0x1a823adc0b10242 0x208e3b782590806 0x1db4412c4390a05) (w 0x20e641080f70f76 0x1de241dc12101b1 0x21417d85cf04f6 0x16ba41ec1f10416)) (q (w 0x28c41e883f8872 0x210621c858e907b 0x1dbc20c876d107a 0x208641c80f71042) (w 0x208c41cc43d0b05 0x1dbc20c87109047 0x364249861905da 0x208c29880b10242)))) (q (q (q (w 0x141c0f880850c46 0x28c3dd88210b2a 0xed4223441981ee 0x10e421e857e8a63) (w 0x1b6430f80028c47 0xed440e840502a2 0x94431840038fc2 0x18c63dd85028c3f)) (q (w 0x70c17d84390006 0x20860ca84d4903b 0xed421e823909ed 0x28c21c881d0c62) (w 0x1db42c2423981ee 0xf1c29a44f78afe 0x12b425383bf0a6b 0x9ec17684b9098e))) (q (q (w 0xc1098518877f 0x9b40b38820894f 0xefc25345198e96 0xef40d980850386) (w 0x10f427b43bf85f6 0x106421c8435077e 0xefe051823901ee 0xfec2008191031d)) (q (w 0x15dc001883e831f 0x83c25e848b0262 0xbec28c85130e02 0x10641de81b30386) (w 0x28c11c837b01ee 0xc2e74131877e 0x70c17d843d0afa 0x4c407b80a30fc2))))))))) (q (q (q (q (q (q (q (q (w 0xc21c85dc8263 0x3dc0e1883905f6 0x1e4207bc0a30262 0xf52049c0930f16) (w 0x1f4a098c32d067a 0x3dc17d862d0fd6 0x10bc05180870a36 0x1ef41f883a28473)) (q (w 0xecc29e8511060a 0x17428840938126 0x1f4c1a08185016e 0xd7c1ad835107aa) (w 0x21c28d82390c5a 0x3dc05182fb00fe 0xbb202ec42f0a0a 0x19ba0c2c619106e))) (q (q (w 0x18b407b84490dce 0x204c02385108473 0xf1c233864f0f22 0x19bc31e84cf025e) (w 0x16c4217827b0dda 0xd6c1a883d5067a 0x17431680f70472 0xbec3e9842f0a0a)) (q (w 0xcf43a083d480bb 0x86c3064239865a 0x102c41443bf8682 0x19ba1f8c41f0eea) (w 0x1444023813d075e 0x4f621785050b02 0xf5433783e90fb9 0xf64230832d067a)))) (q (q (q (w 0x10d42f584490cc2 0x10bc2c0841f027a 0xfc409b8158827b 0x56620f83cb08c2) (w 0x1742e9843d0279 0x17ea02ec42f01ee 0x35417d82e7063e 0x124a09ec42f00ba)) (q (w 0x2c409080d9030a 0x7c4042813d0a5e 0x61621780a300ba 0xf54169831f06e9) (w 0xebe315868506a6 0xcf41ea835d01fd 0xbec17383af065a 0x17421780d501ee))) (q (q (w 0x2c4413848081ff 0x146c10480ff0a5e 0x1740f8842f030a 0x81c0e240ff8146) (w 0x17ac249860d0c66 0x2c4090843501b2 0x2141a0813d0a5e 0x107c051805d03e2)) (q (w 0x10bc07b80ff0ba6 0x4f61e0862c81ff 0x616217858101ee 0x36424986330df5) (w 0x49c0c2852f0162 0x7c404280ff0a36 0x10f421780a300ba 0x164c39180f680bb))))) (q (q (q (q (w 0xbec3e9842f00ba 0x616058883a81ff 0x3de07b854101fd 0xfca1d7c18b0c5d) (w 0xf6621c8541082e 0x112423882c70e59 0xfce03981de858f 0x158a20cc3d30bf1)) (q (w 0xc841ea44818a86 0x10bc07f855a8643 0x10641fd44a787b2 0x17ac30883dd0f6a) (w 0x176c25383a7086a 0x107c3b5441987b2 0x10662178418894f 0x16c2267c3eb073d))) (q (q (w 0x156a28cc42f07b2 0x19222a1c3d90c3a 0xea413685d3032a 0x156c07f85bb074e) (w 0x10642a182150dfe 0x106621783d90a32 0x8020e4c4a10391 0x10bc2c944a187ca)) (q (w 0x133a20cc41907b2 0x1282267c16f0cee 0xfe210dc21b045e 0xc84239422f87ce) (w 0xf44100863707c6 0x112425b846507a6 0x8e611c82e48643 0xb2c1e382870531)))) (q (q (q (w 0xb2e3a1816e8533 0x125c0c287f90699 0x75c22b8419097a 0x38c13d808505da) (w 0x1514353825f09e6 0x97c1db855484bf 0xeb435f425f8a9e 0x97e12f855a869b)) (q (w 0x1aaa1f3c1f90461 0xb1c3fe43f987d6 0xc341eb874708e6 0x112420f860d08c2) (w 0xc360dc85fe858f 0x1c3a1ebc1b90fd1 0x85c07c44a186d2 0x12de0dc854a81f3))) (q (q (w 0x9aa032c00900c9 0xecc29c424d849a 0x108c11684b484d7 0x1961548064896b) (w 0x17ba28cc27b05d9 0xe9c07b45398f2a 0x14e42a5c6690a87 0x15561d480f68a73)) (q (w 0x15f6095803f01bd 0x4f22c2c3530ce1 0xefc163413d8a72 0x10e42e985db07f2) (w 0x1a0430c83270a32 0x61409085eb0926 0x4f429784350162 0x1741d381f104c6)))))) (q (q (q (q (q (w 0x16042d8841904be 0x14e42b68505087a 0x61409e852e858f 0x174c28c84bd092e) (w 0x10f42c082c7083e 0x141420c81f10b62 0x160209ec5390ada 0x14e431642c7886e)) (q (w 0x1ef430f87d8877f 0x5441ee87b50a22 0x16c41d485db04d6 0x16041d382390ba6) (w 0x17411cc3bf087a 0x14e417d825f027a 0x14e42ad405d8832 0x93c3718116827b))) (q (q (w 0xc8408c8200822f 0xbec3e987350846 0x17629c805d077e 0x4f208cc43d0b01) (w 0x196415b42018a96 0x1ef41fb837084bf 0x9ac0a885110126 0x1442049c3410a7a)) (q (w 0x56432083f10046 0x24c2ed83a90ba6 0x16c41a083a70ee6 0x146c07f82fb0232) (w 0x141403f813d010e 0x15b4100805d010a 0x1fc2d340238402 0x8e011842300ba)))) (q (q (q (w 0x4f407f82fb0471 0x1741008023101a 0x5ac2674023885e 0x108c12f405d8fde) (w 0x1964398816e80ff 0x68403640938846 0x44c168806a81ff 0xcf4257411381f6)) (q (w 0xebc137413d865a 0xcc2cc415984d2 0x51a0d0c3b50db2 0x51e0ae87bd02fe) (w 0x16620c5c18b02dd 0x44a100c27704e6 0x34138411380aa 0x8e6140827d0016))) (q (q (w 0x372113c22702b1 0x86c1a340dd8256 0x1ae030806a84bf 0x3413a82710f19) (w 0xa94169800b000e 0xc6c19c8375057e 0x9f6142878c84d7 0x153a140c41f0699)) (q (w 0x125406c42858f02 0x7d40588081054b 0xfec1e58146856f 0x1cb2168c3b30cee) (w 0xc8622484210e8e 0xebe275803f0b61 0x9860b3816904c1 0xefe11285f90d0d))))) (q (q (q (q (w 0xefc2fc83d30a6d 0xfc63ab82f8877f 0x9760b3816904b9 0x37a1fbc40b0da5) (w 0xd1438241c98392 0x112c11c43458842 0xada1fcc7750c82 0x1ce411f851f0236)) (q (w 0x5641038225042a 0x156c27982270a1a 0x151413583390842 0x86c218854682b3) (w 0x157c3bd81fd0462 0x1b9a10ac2dd0672 0xf4c10a422786a2 0x1bc43a0855e842b))) (q (q (w 0x157a10ac3d1042a 0x85610a83390c06 0x85415bc47d0a91 0x157a10ac55b02b2) (w 0x854306855b056e 0x56619c81590842 0x7360ac83390399 0x3f4002809107e1)) (q (w 0x1d0437882dd0ef6 0x157c1a1878f0f32 0x86419c809f0842 0x157c19c84210c1a) (w 0x156c0e68159056e 0x8c22b860e839b 0x88415b833906f6 0xce40ac81cd0c42)))) (q (q (q (w 0x1e140b741598ab6 0x102c22684690fde 0xdc20e6c3b90796 0x2443d4421585a6) (w 0xb743bd80fd000a 0xade1ad880a8443 0x68c13e437b8672 0xdc20d1c3390842)) (q (w 0x8820a3c14707ea 0x11d40c68147013e 0x7f40cf83e504b6 0xb741a8877b0642) (w 0xd0c3c7860d07aa 0x10bc31683390842 0xdec316409f82b2 0x7341fc409f813e))) (q (q (w 0x56419c809f0eea 0xd6c1c0409f8d2a 0x27c21785bc828f 0x1744049409f8046) (w 0x1cb41f287468127 0x10f42bc41598cae 0x27e1ec809e839b 0xa52110c2dd0961)) (q (w 0x9f61ce839f006a 0x7a217fc15105fd 0x1a40ad41e9877e 0x15409c882d033a) (w 0x5ac0b740698092 0x113c2288743073a 0xf7430884710816 0x1d9c1ca419d848e))))))) (q (q (q (q (q (q (w 0x2843754321860e 0x100c20383208687 0xc4c1ab8445088e 0xb6c18883068643) (w 0xc26209830886e3 0xc1a1bdc3df0e0d 0x1aa414a4381880e 0xe840ef83df0606)) (q (w 0x84439c4303873e 0x1c3435b823f0423 0x21c2708700847f 0xefe0c686c4872b) (w 0xf6621586a10b99 0xa5a1f8c32d06dd 0x1eec2a943f58ece 0x27c2c643f98b92))) (q (q (w 0x170437385b88827 0x112c2158419885a 0xfbc21685c4888b 0xd14209847d0b9a) (w 0x112c222809f0622 0x1dd43ab434587e2 0x1403a82f985f2 0x11940fe846101fa)) (q (w 0x9241ec40758842 0x60c0b7823100ea 0x1194230832503fa 0x112c2db842105ba) (w 0x1d604f8345065a 0x196423e825b0b99 0x7f6225832d08ca 0x3f4002809105f1)))) (q (q (q (w 0x16dc16e832503fa 0x11942308219013e 0x1d4314873f0826 0xd14196844b08ae) (w 0x1d621585c0800b 0x15e20fec47d0831 0x162c03a869f0862 0x112c002831103fa)) (q (w 0x7bc2b8400587e2 0x48426f407583ee 0x47c27141ef8256 0x1f2208fc1ef0a42) (w 0x9ec1bf41fd844a 0x89616283fc8433 0x12ba118c42b0b99 0x156a124c7450046))) (q (q (w 0xe142a3875f0862 0xd1613885e485f3 0x38414b86db0019 0x1f5c1688755014a) (w 0x59c365831504d6 0x65432983bf02da 0x38617c819b04da 0x38419e82d30fcd)) (q (w 0x1d4c21b857481c3 0x38407586af0172 0xbe40d28315070a 0x38400f87c481c3) (w 0xbe418a819b077e 0x3861a783f0803f 0xbe400f86ff0c39 0x88200fc3150d76))))) (q (q (q (q (w 0xa341ce416d8666 0xd431f419b87d2 0x11f426c40358bce 0x120c0fd8396834b) (w 0x9b4134817702de 0x1ce20fdc2470a7e 0x88636b826d037e 0x15441da86730005)) (q (w 0xe17d84390b72 0xdca135c3cb0501 0xd5c32b4281862a 0xa061ab828085a3) (w 0xdba17cc2b106dd 0x130217dc34f0656 0x1272195c315017e 0x192199c565043a))) (q (q (w 0x1741ce406586ba 0xecc205844f08a2 0x17a202ec6e707ba 0x53c0ad435d813e) (w 0xed623f85ca872f 0x15ec0f985690f56 0x38c0fb850103da 0x22c04b854c877f)) (q (w 0xfbe060880087b3 0xfc605b80c10a99 0xed2209c09501d1 0xfc404586ef00fe) (w 0x15a41f783bf0a9a 0x7b40f985010af6 0x153203fc1f701c6 0xe520f6c043008e)))) (q (q (q (w 0xa341bd4395841e 0xbd617a82f686f7 0x5ba17bc3cd0711 0x1cba1dac5d9037e) (w 0x1c542cb43bf866e 0x1cc03c81088833 0x40619181008843 0xbb2191c42f0b99)) (q (w 0xd3c3c442ed8c32 0x94e1ac8252888b 0x111e1e683b90801 0x5ba0cbc19700cd) (w 0x1f042a2444b832a 0xffc0c1844a889b 0x15ba225c1f90802 0xda41264465886a))) (q (q (w 0x9140688308849b 0xda6226856c8613 0x5d61b481750ad1 0xda63ae877f052d) (w 0x65a187c0d1061d 0x17f424841978592 0x113621785688593 0xb0616082bd0591)) (q (w 0x195a164c47d0ac5 0xdea234c3e306ca 0x32c0ef437b875a 0x11240ac44918382) (w 0x1410a84ae82b3 0x16dc2348357027a 0x11f42df85c1013e 0xae4141400588fe)))))) (q (q (q (q (q (w 0x5dc0c5401d803a 0x18b4118413d83f2 0x2a4056848482ef 0x62e0fc87368153) (w 0x1dc0c5807b0be5 0x1cc2f94077884e 0x10540ff82030e6e 0x109c0dc837700ee)) (q (w 0x54c358816e80ef 0x1ee03b842706ee 0x62e03d81b907e5 0x5041c5818303a5) (w 0x6440b74215884e 0x1ec1cf818b042a 0x1de0dc837700ee 0x109c0a180210dd5))) (q (q (w 0x504010821480f7 0x50621381b906ee 0x6e41bb81551021 0x62c100849c8317) (w 0x6e41bb807b00ee 0x62e21386b080f7 0xb7411c82f70015 0xcc0f18203082a)) (q (w 0x109c0dc839b052a 0xddc3a1818b02de 0x9c2019c3df00f6 0x12720f1c38f0cb6) (w 0x5540f181430f3e 0x109c03b80330742 0x78a019c07b06ee 0xe740aa82730286)))) (q (q (q (w 0x1dc2138377073e 0xf0a019c03300f6 0xddc03b81e30276 0xa442e3407b884e) (w 0x9fc1ef800682ab 0xf0c1c741e384e2 0x5040b7845303c6 0xe843cf839d02a6)) (q (w 0x1ec03b84270372 0x54e1bb803302aa 0x9fc00384530595 0x5041398143071e) (w 0x1ec03b84270372 0x54c146837702aa 0x1992019c3ad0066 0x484285407785c2))) (q (q (w 0x19ec2cf86f680f7 0x2043db41418372 0x1c9c15a826a8287 0x1742a441538796) (w 0x1e4414b830a82ab 0xc7415541e38f4a 0x5de21f81768403 0x1b92101c0c507e1)) (q (w 0xd9416042158682 0x9ae09e844a8463 0xbb20f4c41703d1 0x11e42844271810a) (w 0x113c113427f8a0e 0xa5e23f8506844f 0x15d2155c1670dd1 0x9ce13982750f46))))) (q (q (q (q (w 0xad616982cf0951 0xae600480cb0e3d 0x1d9a160c20f0c09 0x8742b342cb86ae) (w 0x16cc1118513072a 0xb4129421d8046 0xcac18a84cb01da 0x9c4249402d817e)) (q (w 0x94e218857e817f 0x172a16ec58f070a 0xdca176c315085e 0x172a17bc36f0562) (w 0xe02185c4390f82 0xc2c2ae432b87ea 0xe0618985308617 0xe042e581a11071))) (q (q (w 0x157418585dd080a 0xe3e3e0855c8717 0x18942c1843d0b95 0xe2c1c7830b0bba) (w 0x15741de84430aba 0x3ec19783248617 0xc2c21785e881f7 0xe2e3818486864b)) (q (w 0xd8e227836308e5 0xe3e06180b909a1 0x6e404b808b0f71 0x3bc3d3882a872b) (w 0x172c18a83250b96 0x20ac36a439b864a 0xe6c04b808b071e 0xe3e2ae83250b96)))) (q (q (q (w 0x1b40388027032d 0x1b60c886d6804f 0xcaa038c43f02e9 0xef42204175880e) (w 0x65e02b81ae8323 0x159406982911005 0x5440d984910f7a 0x1c42b682c90766)) (q (w 0x15142b784650ad2 0x572148c71d035f 0xb260a881a90766 0xa42b280cb0899) (w 0x4d438d80710ada 0x4d60d782910592 0xe941f5830508ed 0x103c20881bf02de))) (q (q (w 0x6bc09a8637100e 0x4d62a2829102a2 0x15b409a842d0ad5 0x740c3413580e2) (w 0x4d42188560835f 0x9b2038c0710ada 0xff209ac2690422 0xcf41e88467027a)) (q (w 0xf740a3874505a6 0x10b42e287b5044e 0x99e13380708423 0x1f42134c65101c5) (w 0x11fc2c685530d66 0x1c2108c2110b96 0x8440bb4291894a 0x82413281c48423)))))))) (q (q (q (q (q (q (q (w 0xeb40c541c5810e 0xc4417d418b86ee 0xb26203814084cb 0x182211ac23500e1) (w 0x129217dc285087e 0xbac30e84d5032a 0x8c2a781b3077a 0x1c342d5869d0b5a)) (q (w 0x4d61428319026a 0x1c20cac3250b95 0x1c0c1104135826a 0x16b410e854e8443) (w 0x16ac14285b50626 0x153a10ec4fd03ce 0x87420d83190322 0x8820c8c2fb026a))) (q (q (w 0x1b2435982470eda 0x16d42bb81e90cce 0x4d609a81c30322 0x64618984350b59) (w 0x3ea09ac135050a 0xd5c38440fb86a6 0x7841c583b4843b 0xc8a110c2430be6)) (q (w 0x10bc28b428588f2 0xbee36e807085d7 0xc16015802903c1 0x6720dbc1b700dd) (w 0xe3c283419d83f6 0xcae04f821083f7 0x1a001c0030b6d 0x154a197c33f065e)))) (q (q (q (w 0xc0c361433f886a 0x10242cd855f02a2 0x13dc34b83b1080a 0x10d42bd43038726) (w 0xd4e1d887690606 0xc4c20281a1067d 0xc0c1a986c30d2e 0x189419f855e8343)) (q (w 0x684361876d0626 0xa341d141a186a6 0x10f40d0428d87be 0xe042af43038b9a) (w 0x19cc03843038606 0xcfe0c183da8627 0x1db418184370341 0xc0e1b5846e8343))) (q (q (w 0x17f420782f503a5 0x12540c242f588de 0x10f42bb86ad0a4a 0x100c105808503e2) (w 0x182c2d585890b5a 0x1e042a0876f0b66 0x197421f81350f82 0x6161de867300e2)) (q (w 0x6160c281910b69 0x1c20c8c1a10bdd 0x87c03843538dfa 0xc840c88552843f) (w 0x644219855e8323 0xb20c8c1a10aae 0x8e417943218d76 0xdae392807085e7))))) (q (q (q (q (w 0x1cf41c0c42d0aad 0xd5c2188547048e 0x6442ad842f0aa6 0x4c027438b8abe) (w 0xb4c323401380de 0x644215855a809f 0xb441ee838080df 0x6442ad806f0abe)) (q (w 0x11e41c5854880df 0x1bc2a9438188fe 0x156c1c0855d013e 0x1ddc238406f8322) (w 0x254038419187ca 0xaa41b08368812b 0x6f60de80708553 0x1c2118c2310501))) (q (q (w 0x4fc03842298452 0x4ce0998070827f 0x1c20e8c1d100e1 0x17cc03843698be2) (w 0x73e0e780708703 0x1c204dc09b00e1 0x72c03841d383a6 0xe2e2fa80708397)) (q (w 0x29204ec09d00e1 0x23c03840a58386 0x22e0458070811f 0x1c2048c09100e1) (w 0x2840384097812e 0xe6e20e80708143 0x1c21cfc42300e1 0x109c03843a18852)))) (q (q (q (w 0x4e609c8070874b 0x8da0dcc1b900e1 0x6ec03842378386 0x4ee09d80708377) (w 0x1c2119c1c30465 0x8ac038422d845a 0xec630380708457 0x1c21dac67500e1)) (q (w 0x198c03843c387da 0x85e10b807087b7 0x1c21efc45500e1 0x1b4403843ed8e1a) (w 0xfce385807087e3 0x1c21fac65900e1 0x1bbc03844078de6 0x32606480708823))) (q (q (w 0x1c220bc68900e1 0x14ec038441d8942 0x5160a280708847 0x1c2213c75100e1) (w 0x1eb403844298e92 0x11063c98070887f 0x1c2225c79b00e1 0x1e9c038444d8f2e)) (q (w 0x906120807088ab 0x1c2186c30d00e1 0x168403843d787ae 0x11c62ac807088cb) (w 0x1c2242c61300e1 0x12dc0384487902e 0x12763ac8070892b 0x1c2250c1c309e9)))))) (q (q (q (q (q (w 0x201403844a58ffe 0x3e607c8070895f 0x1c203ec07d00e1 0x189c03844b18ff6) (w 0x13064168070896f 0xf9a25ac4b500e1 0xbfc03841c38386 0x24e049807085ff)) (q (w 0x1c2034c06900e1 0x2054038423f847e 0x104e209807087cf 0x1c21f7c3ef00e1) (w 0x50403844cf8d3a 0x13863b880708283 0x1c21a1c34300e1 0xe3c03840338066))) (q (q (w 0x138e33e8070871f 0x1c21cac39500e1 0xf6403841fb83f6 0xb26164807087b3) (w 0x1c20c5c18b00e1 0x8442e4407185ea 0x13ce18a82a885eb 0x17320a1c03f0285)) (q (w 0x170a27ac43703d2 0x128c25d86c1076e 0x172c0f382c10652 0x6ec20a44f78b6e) (w 0x12dc17f44fd88a2 0x126c07880008a1b 0xb6c21282f28a23 0x131422e42f38622)))) (q (q (q (w 0x1fb42f5437f86fe 0x9ce13984fa884b 0x13621a2c34509a1 0x25c0e544c588f2) (w 0x113c1b0846e8a27 0xc96011832488df 0x147e0ea80c50591 0x18b2175c2eb0a35)) (q (w 0x160421c85db033a 0x16c07f419d885e 0x78c1ea804d05aa 0x111407682c300ce) (w 0x5a40b382e3062a 0x3142d281c10bb2 0x1dcc2ad404d8222 0x241738103014a))) (q (q (w 0x146c109855a8013 0x132a004c04d0012 0x2600480c5062a 0x1722009c2d90025) (w 0x260ce85810012 0x1361ab82f90501 0x16e35d813106e9 0x15ea033c21107f1)) (q (w 0x88c28b84f70d66 0x1404270876f0836 0x172409a855303d2 0x2962c680670422) (w 0x74207fc5e30831 0x8bc1fa419d8122 0x78e04f85c88383 0x4fe114813f03a5))))) (q (q (q (q (w 0x43a0e9c0850af9 0x752087c055013a 0x20cc23341d5862a 0x7a61a082d10f66) (w 0x18d2109c45b05e1 0xce415f4223867a 0xc6418881e2845f 0x8bc188832b045e)) (q (w 0x8be21b85ea83c7 0x17ac0a3843b0bb5 0x1df427a4147886e 0x10f42db40238046) (w 0x51c0f180230efa 0x6843c140238862 0x15042e4414787aa 0xa0604f81e380de))) (q (q (w 0x1cb215fc34f07a9 0x7f411783570bf2 0x1df414080230262 0x1462011c4310502) (w 0x20e04184c90976 0x19b20fec3f90a01 0xde409984fb08ca 0xfd425883b506d6)) (q (w 0x6e43d28791073e 0x38c0f982970822 0xc92140c4f90a1e 0x27c14b42c388fe) (w 0x13e4140850105ab 0xb5616a84f88503 0x13ec1b5839f052d 0xb5403f87a50196)))) (q (q (q (w 0x143c0f981b901c6 0x202216ac28109f2 0x141c1fa84170296 0x1e9406584fb0d8e) (w 0x6e407182c300fe 0xa0427c850f03e6 0x1e9427d428185aa 0x27c0a5807f0922)) (q (w 0x7cc18681b907ea 0x12dc0ed407f8a1e 0x1fc14b42c38372 0x13fc27c80e305aa) (w 0xbfc037407f8502 0xa0623e850881c7 0x4dc037429789f2 0xb562a0806e826f))) (q (q (w 0x1ba17cc4790a09 0x10cc28142ff8772 0xe1428382f90342 0x1ba17cc2470a12) (w 0xbe4363432b895e 0xdd6258806e85f3 0x1ba1dcc15100dd 0x86202ec35700ba)) (q (w 0x2cc00042198752 0xc543e240ab8156 0xfe604282a48167 0x1ba20bc3b300dd) (w 0x58c03744198272 0x25c059806e8837 0x11e41c740b380ce 0x115426785a5003e))))))) (q (q (q (q (q (q (w 0x11541994445862a 0x111426c4333862a 0xcce18a84550666 0xcca222c13300dd) (w 0x1ba059c0670166 0xcce07680438086 0x1ba09dc13b00dd 0xc54199445b8c3a)) (q (w 0x2ce03380b30186 0xcce04581bd03a1 0x1692120c24109d5 0x812061c0b90186) (w 0x56c03742058376 0x5360a6806e82b7 0x73e201840f039d 0x1ba257c76f00dd))) (q (q (w 0x127403744b189c2 0x13263dd806e893b 0x203a267c78100dd 0x2ce05984c905f6) (w 0x1ba1dec3bd00dd 0xc5c26744d98ca2 0x1bc0d98446862f 0x57e0af806e888f)) (q (w 0xd940cd840b0dcd 0xd9606284068337 0x8c20c3c1ad030d 0x1ab429441ad862a) (w 0x52c10b42318242 0x14b2270c1b903b6 0x1ba27ac50307e6 0x3dc036430d861a)))) (q (q (q (w 0xe6c2218719074e 0x9640dc842f0a0a 0x3de1d0869280db 0x6e41b582ab0dad) (w 0x3dc23f85048557 0x344280806d09fe 0x9641c083c103f6 0x15c21086a280db)) (q (w 0x8120b4c1690452 0x73c0b784fb00f2 0x13840a581690716 0x129425b82c30702) (w 0x4cc1cb41cf89de 0x1040ed8637034e 0x136c03781cf029e 0x1b4278811d0246))) (q (q (w 0x31436a40418372 0x1454051851700db 0x28c0368528839f 0xe9c0e7811d0a4e) (w 0x4cc0b184410982 0x1240dc8167034e 0x13d421c852880db 0xfcc0368365023a)) (q (w 0xf7c17541638082 0x1eba034c0690272 0x12415381b5005e 0xbc04b8068805f) (w 0x101c0ed80b702c6 0x6e4036863706ca 0xbe02083ef07e6 0x3140ec84e105d5))))) (q (q (q (q (w 0x144c07483df1026 0x6e404b8139008e 0x1394091852280d3 0x12dc1cd82ea80db) (w 0x3ac18a83810282 0x1a403680b70116 0x1a61f783f304c6 0x1a4094811d09bd)) (q (w 0xbe02083f3005e 0x14a4020c42f0a5d 0xbe017806e80d3 0xe02036c2410b49) (w 0x49c090850b04b2 0x23c2914139805e 0x101c25b814f06d2 0x1bc1c0861703be))) (q (q (w 0xbc09081b90272 0x1a8420183b48273 0x76c0a580f90266 0x1bc12c81b909c2) (w 0xc2aa852a8267 0xd4c07b87e1030a 0x14a403780410a52 0xd5c37240418a5a)) (q (w 0x3dc37c832e81ef 0x148c04e81690c6e 0x7bc02080cb01a6 0xbc09081390266) (w 0x110c2a182aa8083 0x98c28a82eb0736 0x31c007830d0a2e 0x9641e080d1019a)))) (q (q (q (w 0x49c09c80410a16 0x38a017c02f0242 0x138a020c02f04b2 0xecc20287b9087e) (w 0x5440dc81730f42 0x72a071c02f00de 0x95c31b82170bee 0xfa41ad847681ef)) (q (w 0x109c08684031062 0x47c3f184f0821b 0xd441ad800d0216 0x43410b83eb08ea) (w 0x2dc03c850d01ee 0x98c0dc80e300e6 0x1ce020802f0066 0x1e6093811d09e1))) (q (q (w 0x1ee03c807b09dd 0xbc0d0811d05d5 0x10bc294407380e6 0x684039806881c7) (w 0x11da039c041005e 0xcbc08083e908a2 0x3de02a810f0212 0x3de07b874f042d)) (q (w 0x12ac25284db05f2 0x484091850509f6 0xd5c01781a108d6 0x1ec03c80d30196) (w 0x1e60208073018a 0x2740b4863701ed 0x1e4278852303de 0xd5c06580d300f6)))))) (q (q (q (q (q (w 0xbc0208073018a 0x148a017c02f0656 0x25c045800f023a 0xbac08e80688083) (w 0x137a034c31d062a 0x142c2918129008a 0x3c02284dc80e7 0x2dc039811d0246)) (q (w 0x3e07586af01de 0x10440c803103bd 0x6e4034800f0136 0x139c21784ea801f) (w 0x6e401581de8063 0x1a600780bd0083 0xc4030803700dd 0x1a410082eb0252))) (q (q (w 0x19436f802d0526 0xde00780bd0372 0xc542d2842f07b1 0x3b410080970116) (w 0xf52032c0bd01d2 0xab41f383d9085e 0x39c15182a704e6 0x3540eb80970116)) (q (w 0xc43b2806e80d3 0xc7418a82eb0252 0xdc03280690d6a 0x7b2007c00f017a) (w 0xc54209806f085e 0x98c16483830d6a 0xde00780bd012a 0x16941b4824f0701)))) (q (q (q (w 0xb241c180370082 0x98c05e87610826 0x28a01bc00f012a 0x14bc29385290e26) (w 0x112c02480310246 0xc5418d8761006e 0x1bc007809501d6 0x14bc091806c8083)) (q (w 0x19621782028093 0x114018812301c5 0x3941f3804900ca 0x10406280c1016e) (w 0xbc38a4031806e 0xc7440d800f08e2 0x2541c7803101de 0x3e017800f08e2))) (q (q (w 0x1ba018c39b090d 0xbc14040378f4a 0xda020c121001e 0x11f429940378372) (w 0xc8a020c041005e 0x44c084404588fa 0x1aa024c05507e2 0xbc022402b8056)) (q (w 0xc3c38b806e808b 0xe0412783690f72 0x11406883590192 0x4a020c1b90082) (w 0x18c066814b0312 0x4e0dc825503b6 0x1b5a022c09d0091 0x1dbc20a824902fa))))) (q (q (q (q (w 0xa9c13b81a10736 0x1f7c15682750546 0x6e42118217008a 0x4c06380cd01a2) (w 0x14bc09085048027 0xbc00984b1008b 0x1ba009c00f0082 0x31c25284fb09c6)) (q (w 0xe6c09184f1019a 0x40c007850509b6 0x13a2024c0130082 0x3440d084e70872) (w 0x12409581ef09d6 0x1ba009c0410026 0x23c2728049829e 0x13ac01881df013a))) (q (q (w 0x10401781b90256 0x12425240558026 0xc6282803103be 0x3c01781b900aa) (w 0x15600980410206 0x3c01781b90061 0xc600980410206 0x55c0a2801b0055)) (q (w 0xf0c16c876f076e 0xe6c0ef8411042e 0xbc13181b90342 0x1aa00dc0550026) (w 0x45c182858500b2 0xb640308197049e 0xda403e85a48057 0xe0412a824f042e)))) (q (q (q (w 0x48400d852f0056 0x10400980550062 0x146c09385048027 0x49c23e851c8037) (w 0x98c14b8013005e 0xed2015c00f005e 0x12c400d402f888a 0x3e00780130056)) (q (w 0x4e1c280230ae9 0x1532015c09f09a1 0x161a015c02b068a 0x11241ab86e7085a) (w 0xa9c15182ad0492 0x13340d284d10056 0xf52009c4d10026 0xac12480130efa))) (q (q (w 0xa9c15184d1055a 0xae16c81b68027 0x132018c1e50df5 0x107c0a94041862a) (w 0x15617182b8809b 0x71202cc0b30a3d 0x117c0e0406183ca 0x1960d4806e80c7)) (q (w 0x1ba034c1b100dd 0x6d4037406b8366 0x1ce0cf806e80db 0x1ba023c04700dd) (w 0x57403740798296 0x1be0b0806e80f7 0x1ba038c3a100e1 0x11fc009407d80d6)))))))))) (q (q (q (q (q (w 0x2560fc82368117 0x26e009806b0e99 0x10c42ba82470989 0x22c266826d0026) (w 0x84c1e240138136 0x1864042827b0432 0xef43b4408b8986 0x28e00985a50137)) (q (w 0x161c05184390a99 0x4e00985a50342 0x1bd2051c24504d1 0x124400940bd80da) (w 0x27409f4017802e 0x3d2063c40f0806 0x106a066c51b101a 0x1cc0b740d180ca))) (q (q (w 0x9ec1bf40d380ca 0xd5415f40e38652 0x13ac036840081cb 0x3a6169844681cf) (w 0x3aa077c04701dd 0x304009408d811a 0x232060c7f301da 0x10c009408d816e)) (q (w 0x1bc0df80d281eb 0x26406040f78fe2 0x78403c816e8133 0x3062cf8637037e) (w 0x1ba080c13b0899 0x1ea081c3b9082e 0x892084c1db027a 0xac40c8410b857a)))) (q (q (q (w 0xf443d8846107ea 0x1ea086c39f0892 0x53440f410f888a 0x340094113882e) (w 0xcb4003c0070016 0x10b4129400b867a 0x12a415a82ba801b 0x19143bc827904f6)) (q (w 0x128407e82070302 0x1541e981e908ce 0x3438483c104a2 0x24c0f982e50f66) (w 0x5d418a82d107ca 0x2c22486e702b2 0x27c108846906ae 0x3f421685ae81fb))) (q (q (w 0xd5c22486e7000a 0x1f1a002c09f0422 0x34c1c484a70f96 0x18843ba81ff0816) (w 0x3f617f841f0796 0x1407e804d0fc9 0x3843978732809b 0x11f404f8211062a)) (q (w 0x45e28483150c02 0x122202cc39500b1 0x146420084b9078e 0x15f427682d900da) (w 0x11f404282710926 0xa641ff411d83ee 0xf8403983a307f6 0x45a08fc417029a))))) (q (q (q (q (w 0x105c08f8093023a 0x16d404f821108fa 0xee43e6409388fa 0x24c0058417051a) (w 0x8442d4868f0fca 0x13423e85d7013e 0x1623e80050b82 0x1c22026c42d05b9)) (q (w 0x1b9c02640938f92 0x27c10883570892 0x34c1fe404d800a 0x18c1fb84a6822f) (w 0xc1a031c2ff0276 0x10ac2cb411d8216 0x1f3a002c005009a 0x160268005070a))) (q (q (w 0x180411c83bf0345 0x3842f2833905b6 0x27c10880050622 0xf3c0328400800b) (w 0x10b42ee404d85fe 0x163a090c00508fe 0x1e1a090c121085a 0x2ea091c3570596)) (q (w 0x49e1d6837b0b3a 0x34c1ce816b0905 0x102c1ee8417023e 0x1c442ea83ab08a2) (w 0xd5c37383dd024e 0x11fc2d985bf032a 0x1407f8121044e 0xaf40c6866a8257)))) (q (w 0x179c31f8127052a 0x1b9c11383ad006a 0x9f201ac3dd08ea 0xb4c1b68311082e) (w 0xf7411380bb066e 0x11fc373840b0256 0x2ee00280ff0242 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1751936540138848260),(1,1121513969188003924),(2,2072697),(3,14631420108),(4,614076595801589187450920935455),(5,16980353230),(6,15436529785),(7,100609676443681),(9,9798992004),(11,7932924201697455186054),(13,9150287705672744706081),(14,14228693133),(15,139102650900633),(16,73753035317191154599231637),(17,16980123703),(18,124824173590529663033212935),(19,8818480512723286368396),(21,106112604029064),(22,118211325714585),(23,1098981675453751348),(24,11363577191111229612061),(25,127008962437172),(26,9408974511706931445884),(27,118209782014004),(32,140202162626713),(33,10268778631),(34,9150296712871999447073),(35,10268778629),(36,12282290311),(38,15369633965),(39,139103120851149),(42,8486502191234995904659),(44,67103352950435095296286772),(45,9335169512766306910328),(46,17114652887),(48,210469454010727376716709494813),(49,9335083947121696170036),(50,1450157),(51,14362550358),(52,12953460881),(53,1581233),(54,1450129),(55,127555161342088),(56,5172603778817996118932907646681140),(57,1450159),(58,864791192133902361),(59,9335151503865624060082),(60,12282355879),(61,127555161342116),(62,127556302192776),(63,864774699459485720),(65,13171430178925127639065),(69,8458074320866134392080423404871705),(70,972894629782560915),(71,86321663205428),(72,117107988783156),(73,9408979010358152233143),(74,9298019304593834606645),(75,84122639835188),(76,972894629782560904),(77,2040023),(78,86321663090740),(79,2072663),(80,117107988668468),(81,106115154305081),(82,140202094542912),(84,14647012049144898576388),(85,14351864157159685283844),(89,12953264180),(93,999912379859804225),(94,9731932296),(95,1265558229099126809),(96,140200014872726),(97,9150553418602596302968),(99,1130498624762978356),(100,968361341596360756),(102,386601978054487695099226113023435073650719),(104,127554959999112),(105,1523889),(110,84627500890423567606530065),(112,139102919524567),(113,309517654655852341340592898077),(114,1117015317564457080),(115,9150648037629305487376),(116,15369609409),(119,118757524668549),(122,84122438541444),(123,8560257624737571872904),(124,9408623198495705374772),(125,1126020317460029597),(126,139103590645972),(127,139654889734265),(128,125906363514932),(129,127005875372168),(132,8560140531148065652900),(133,129756265242800),(134,140204712763444),(135,1044931882184392756),(137,15503999151),(138,1148536115768516761),(139,130857723101370),(140,136351656640599),(142,71334814684527579455152304),(143,8523183949169985921092),(144,15436611705),(145,9408875424267852464334),(150,107605171312670934074556420),(152,1139547059999326328),(154,16711688264),(155,15369347237),(157,15369281588),(158,12819341489),(160,9002875899714097807412),(161,84627500849889521961213969),(163,981897982155620454),(166,15503581351),(170,1148544913472225344),(173,96768164659336),(175,127554490237064),(178,1783483730447679532),(181,8781695134059420057773),(182,1148538315798208669),(183,12483674284),(187,17047404665),(195,8707732500884695056524),(197,127008962355252),(199,76775497453693313171734704),(205,1148545463832207567),(206,9002970472558433034292),(208,2040039),(213,229254349103124),(214,140202162643097),(215,71334445664062866655125668),(220,12282388532),(221,12550823988),(222,12013690932),(225,7084410015748688412725),(228,148569731631237256790002532360),(229,103365100077108),(230,116560447070292),(232,1098976176620339252),(233,693272114366997164340728242193),(234,999917328870596761),(241,139102583193686),(253,138546787024920),(254,117655797940248),(264,14362288214),(266,139103120367761),(267,103915527053364),(268,13134568225872584286281),(269,1148557005885464733),(270,140202162446508),(271,106115556941876),(272,9298028308494554464406),(273,16980222140),(275,17114652891),(277,139100905906228),(278,139100905775156),(279,139654620708919),(280,631424985795300524084831723545),(281,1135012671898484789),(282,9408969986661927780404),(283,9298010295745312423989),(287,12953313332),(289,106115691372716),(293,16711983320),(294,1148536115432775837),(301,140202632143007),(302,864796144030818462),(303,1148557006959206557),(304,1144019320927789214),(306,14698602709),(307,17114341428),(309,127557309030589),(319,1144052854018744344),(321,116561924366468),(322,139652339048569),(327,8191322758109539254407),(328,106115557081140),(333,71632692189837809425088520),(335,14352044320389790793794),(338,18135953568264067204956180),(340,1148544363515281623),(343,9408911461862038290630),(345,130857454641328),(347,17114562767),(352,11363757330148387692569),(355,136351656697976),(357,1148536666665402503),(360,140204713033943),(362,2072825),(363,923334691171475592),(367,9224471039422963835027),(372,229254349103172),(374,1135026413377650809),(377,8449599697538193727694),(378,16644751446),(379,14899937485),(381,12953509940),(382,227806659411186194648897077268),(383,1908965),(385,1148555359906554015),(386,104465886683271),(388,8191327264457006440607),(389,16913473660),(393,16712007732),(395,16711868569),(400,118761685508249),(402,8322211925),(408,1148556459015700687),(409,1098968479300739124),(415,1135037413527748797),(417,1031441424602669108),(419,139101979771037),(422,1099008066954502308),(430,136347764326487),(433,140202430939295),(437,1098981675117879348),(440,122060220833990),(442,125906699345972),(444,15436906723),(445,127008962699471),(447,37782916828106975731023932),(450,16980123831),(451,136354877866071),(454,1062977070777794724),(456,1071984270166614182),(460,126457663250599),(461,16712114228),(463,16980549684),(464,16443416628),(466,16443547700),(471,1116971880478351369),(472,134698496884788),(474,1098981675453677620),(475,2040037),(476,15503646887),(477,1117014217448464504),(478,2040041),(479,14497259725),(482,15384967396431199903769),(491,1031424930250530868),(493,1139511321575858228),(502,12953428020),(506,139100905914420),(508,25691887528330433447272470),(520,100617059221556),(523,1908967),(524,11074052148),(525,127555161325704),(526,1148557007630098484),(529,959364588843016244),(530,1144052860461187137),(532,1148536114761687092),(546,11611185204),(553,9003029041897000100018),(554,972895727280873524),(557,1581244),(561,1148554259388268664),(562,9335183005420361007156),(564,140204712845519),(567,140203706245335),(576,136902083084340),(578,100616455241780),(581,3547445),(582,3547421),(583,232759024105024499357919133704),(584,118209782268051),(586,77078356052838589326934068),(587,3547417),(588,3252517),(590,106115557154868),(591,14610298737421724516418),(595,1139538264443338916),(598,3481929),(599,2040052),(602,139098758209588),(605,3514709),(607,1491011),(609,3416421),(611,3481957),(612,2039961),(613,118757524684933),(615,2040024),(617,9150553435095270719608),(618,9298230997419579277484),(620,1581246),(633,1148544363515273369),(638,9408938480159858057268),(648,88556251396616849887117316),(666,127555160875089),(697,1130525566757953671),(712,15384967399180247408665),(722,1116972980930379896),(724,1144039658134085701),(766,140203706269907),(768,120960776331471),(778,1148544913472061599),(781,9224471041622993944754),(785,15436529751),(790,17047683159),(795,140200551833772),(796,12581062299976127127581),(797,1044961021591658672),(801,8191327264456335212694),(805,140202229760159),(806,9150233644881338966041),(807,139104060407987),(810,972863841443577989),(815,12581147876616525348872),(819,12953510045),(823,16644882519),(828,10330793705214771929108),(831,1265562078530797588),(833,154487558414356),(837,1148548761762881695),(838,16712106199),(840,227806659411078104409348145160),(842,2040021),(844,1144019871287582878),(845,1148536116573946006),(850,27808429941757935089778696),(854,140204511256735),(860,14899937487),(861,14497276111),(862,122060489293981),(864,102762421323924269040902169),(870,106115490046097),(871,140202162200721),(880,227806658968459832730753114132),(882,14899970193),(892,17114456254),(900,140202632208556),(912,131407076188294),(916,227806659411186194648897060872),(917,140202632290476),(925,1148545463832150192),(941,1764780104971632271787431219634196),(945,76171108312835801694470316),(954,139105000005852),(958,16980582615),(974,1148545463832068262),(985,140204712845502),(991,169880721203220),(993,140202498261207),(999,17047142521),(1001,16644751542),(1002,14899847325),(1005,8781695141205171814550),(1010,17047535737),(1014,1135043454063018049),(1018,84626873547985631385362440),(1019,122060086575261),(1030,9150287705672744869909),(1037,1144050653183541313),(1042,126454038454296),(1047,106114684592287),(1050,1116998269227999352),(1056,126456722808896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720930,get4 s2720930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xd405d84170661 0x1407f812108fe 0xd5c2178210806b 0x1407f80350177) (w 0x4840aa80fe806b 0x3fc05d8035000a 0x540254035800a 0x2ee22c82188097)) (q (w 0x1a034c06904d9 0x10602081ad09e6 0x1cec15982cf000d 0xf74113841700d6) (w 0x3601a800d01ff 0x34090c24709b1 0xa14176400d806a 0x8da093c005062a))) (q (q (w 0x7e400382610d7a 0x9bc35d82f70642 0x340bb8005024e 0x9fa095c03500d6) (w 0xefc0034133800a 0x4fe35d80068273 0x45a0a2c00d0fc9 0x9140c18181004e)) (q (w 0x1b34136823d0486 0x99409c402785b2 0x4aa08bc3110d76 0x1c1a782e103aa) (w 0x9bc136826b05a6 0x51401a841700d6 0x49c35d800d02ee 0x49e006813302ee)))) (q (q (q (w 0xe3414180190835 0x1421585ec8033 0x343e7412b801a 0x14cc08d81c88267) (w 0x4bc417820f0102 0x199c03d80390a3a 0x1ac09983b900fa 0x5140068035082e)) (q (w 0x4ac23c812703ea 0x44c1bb84d4801b 0xfb4137829107c2 0x514002806b082e) (w 0x4a002c035001a 0x106a006c043008e 0xba01ac17902fe 0xc1a017c39f0456))) (q (q (w 0x11d420685730e42 0xd8c003404388e6 0xf8c1fe40478df2 0x113c17080fa80fb) (w 0xd8419a809281f7 0x11a412f821b000e 0x34622280d08127 0x1661ab80590229)) (q (w 0x49e0ec813d02b5 0x31618a80c50c85 0x94400680d30205 0xe443ed81db016e) (w 0x2de1ee84170772 0xf74237819b000d 0x5bc0dd81d08207 0x4ec1d281130042))))) (q (q (q (q (w 0x8620b83770316 0x105c039814d00dd 0x105c159810280df 0x312081c06b07ba) (w 0x34c0b540c586ae 0xd7c3458615055e 0x4ae113841707ba 0x94431b80d3021d)) (q (w 0x105c0dc83b903b6 0x4be0dd8452821f 0x1a02cc31500b1 0xd5c37c8473089e) (w 0x33e067828e8267 0x1e7203ac07500fd 0xbfc31d41398772 0x3dc248800c828b))) (q (q (w 0xe3207bc4170772 0xf3c09b8187003a 0x4dc0d7838c803b 0x16f209bc065079e) (w 0x53604d814b822e 0x39416b80450cf1 0x13ac10a806d06b2 0x141404281f103a6)) (q (w 0x174c13d80bf029f 0xb9c28285b101fa 0x1fb404d814d064e 0x1f5400340bf8136) (w 0x82c2c84151856e 0x10ec2c080930bd2 0x74c249805d0bb6 0x7c437285b109d6)))) (q (q (q (w 0x2fc2f583570a0a 0x24e04d8327029a 0x16c1b782d301c9 0xdbc1ab881a80b7) (w 0xc5402d85e9017f 0x24e04d83270126 0x16040ee86990385 0x88c180864f086e)) (q (w 0x17ac072805b07a2 0xd5c212835906ae 0x180400340e584c6 0x52a027c04f01c2) (w 0x13c2f4814d8652 0x54e04980e50a36 0x13aa0aac3270136 0xf1424981d30dca))) (q (q (w 0x55418885bd0b62 0x146c28281f10412 0xc9c04d809301ca 0x16e18a805a8127) (w 0x26c049831502a5 0x22c2494093864e 0x134c06040df81be 0x8c1c2858081cb)) (q (w 0xd3c1aa82f28047 0x17a40a6851a82a7 0x53604985930046 0x164c0a68667058d) (w 0x16020aac5eb0126 0x176c33381578876 0x164c0aa80ff029a 0x174a049c09b0126)))))) (q (q (q (q (q (w 0xebc3fa4145828a 0x214341414d89d6 0x5661ac830882ab 0x15c06d80390179) (w 0x15e297814d015e 0xb0408b87bf0b79 0x8c2f480930102 0x2f628281e70b26)) (q (w 0x9340aa80570e55 0x16f4042822f06ae 0x79c05e851b022e 0x15e2c985050126) (w 0x16f40d584930285 0x2042d88093022e 0x13ac333851b0a0a 0x1ac02b8581004e))) (q (q (w 0x5ec00c40bd8b26 0x29c110801d079e 0x1ac07482ff0d4a 0xdf40e340198cce) (w 0x2a424f82cd053a 0x33422e805100a6 0x12b426b80d7020e 0x12ec24b848b091a)) (q (w 0x1b0413d84bd0972 0x45c2de80190ba6 0x24c05e80a30a5e 0x2042d885a30bc2) (w 0xebc01185e9041e 0x1ac01384eb024a 0x15c2c086670a36 0x13a00cc5050b26)))) (q (q (q (w 0x76188833902a6 0x124c16781d301cd 0x16f407e83c50262 0x640f883cb003a) (w 0x7617f85b10a0a 0x17410e81570bb5 0x45c09b847b0bd6 0xbfc00e85e90466)) (q (w 0x6428d820904c6 0x7c431c86c0803b 0x174c0a585050b62 0x64049851b003a) (w 0xd0408b80fc803b 0xc4419d80be809f 0xf8c1dd40518032 0xb64372806d07fe))) (q (q (w 0x17ac0e9835709d6 0x2140d5847b0926 0x13c2f480510b7a 0x640f8809305fe) (w 0x13e00e85b10a0a 0x21413d867f029d 0x141404981170b7a 0xf1c03e40538032)) (q (w 0x1b41d4837f0776 0x13ac2ed82d90dca 0x17ac0e9835700ba 0x9ec1e2847b0926) (w 0x17a410580510b7a 0x7402785d300a6 0x141400c81f10126 0x98404a40198b62))))) (q (q (q (q (w 0x1ac136802d04de 0x7618a86bb003e 0x7e2c980190082 0x75c0ac80090a5d) (w 0x72004c019062a 0x16f4004801f0206 0x2600c8593022e 0x7602d86bb0261)) (q (w 0x51200fc019062a 0x184177819904f6 0xd2411d812905a6 0x13cc3e1804309d6) (w 0x11ec2f583570d9e 0x128c25d801f0bd2 0x45c2de80870062 0x242d8851b0126))) (q (q (w 0xe62016c019062a 0xd5c08a80c50d72 0x7c2f4847b0bd6 0xc5401685810012) (w 0x8bc2c040098032 0x6400480f700ba 0x3ac044800c8013 0x3432a401f81da)) (q (w 0x2400f80b90186 0x2600c83150032 0x2200cc65f05e1 0x49406b40098136) (w 0x172200fc4eb075e 0xa92016c00906ba 0x1724058820b03e2 0x243e940318012)))) (q (q (q (w 0x10e33785c88083 0x3fc316404f8012 0x13e00485c9009e 0x4ac1c340518b26) (w 0x242e4847b0bd6 0x14ba029c051005a 0x6c04080530062 0x14401685050a36)) (q (w 0xcec0b681508063 0xfe423d85bd0bd6 0x7c42e48581016a 0xb410585050012) (w 0x11ec016405380a2 0x1f54023405780a2 0x1fdc18f404784b2 0x18616c864b00b7))) (q (q (w 0xf74113816b0f39 0x10e42ed84170772 0x10f42c0870900ca 0x1724028847b0bd6) (w 0xdca03ec02d0012 0xd2c03e405b80b6 0x184326805280fb 0x15c2f5835f008e)) (q (w 0xc402885050012 0x105c09c8580808f 0xa1c14585db087a 0x2c423d848f0bd6) (w 0x1724023852f008a 0x141400485b103e2 0xb603e8051005a 0xc416b846300b5))))))) (q (q (q (q (q (q (w 0xb6403680570bd6 0x240168039075e 0xc6c04c402d8a0a 0x32018c02d0082) (w 0x10418d8031011a 0x2dc1c3400d805a 0xb4020847b0bd6 0x16f4192804f0b26)) (q (w 0x3600485c9001a 0x32016c2d50b95 0xc600485b70d2a 0x2405284370b99) (w 0x62020c0090af6 0x38c194803f0a6a 0x139c13d83a9041e 0x199c01385c30a2e))) (q (q (w 0x4d40358041076e 0xb40d085c50b1a 0xef401880850012 0xb423d8019801a) (w 0x1712020c00d0012 0x3400481a10876 0x30401a8400808b 0x139c05382d900da)) (q (w 0x124c01c803f01b2 0x170c118808b01be 0x15ec25783b70806 0x171402085cd008a) (w 0x7c41de80850342 0x2401680310032 0x6600485ad001a 0x133c18c80030399)))) (q (q (q (w 0xe00680190012 0x188a016c4350031 0xfc14d40318342 0x13b40c7828b0752) (w 0x4842ef85d70b52 0xedc01384430812 0x4d4035802d0062 0x6400683bd0342)) (q (w 0x340d08840804f 0x9e00180270032 0xd63ba840b094d 0xc600680310031) (w 0x14b201fc4390bbd 0x82c04281f10eb6 0xfc3568439064a 0x64001802d0342))) (q (q (w 0xef42218403004e 0x2092001c00d0062 0xc0fe81a10992 0x33a001c00d0012) (w 0x14001400986ce 0x3603c81da8007 0x1c19f83550239 0x9e001812e8033)) (q (w 0xc09d82ff0069 0xc60f58580805b 0x141201ac0670a01 0x6f40ce403f800a) (w 0x1408b85c88083 0x1060018040808b 0xc12022c43d0089 0x12403d815f027a))))) (q (q (q (q (w 0xd0c2d2804785fe 0xe9409d83750082 0x1402285810372 0xc17d40418006) (w 0xc641258040808b 0x2cc2c640418082 0xc0a027c0030a02 0x142de405187c6)) (q (w 0x2c167806280a7 0x742005c003005a 0xc0e5402d8006 0x16e001809080af) (w 0x282030c003012d 0xc1cd40638006 0x1ee001839e80cf 0xe9203ec0030741))) (q (q (w 0xc0dc40818006 0x21e001822c810b 0xed2044c0030761 0xc1ed408b8006) (w 0x2460018216811b 0xc4a049c0030521 0xc1fa40958006 0x2660018410812f)) (q (w 0x8d2050c0030191 0xc20e40a38006 0x2a60018422814b 0xdaa058c00304cd) (w 0xc21440b58006 0x2e60018454816f 0xf5a05ec0030901 0xc23240bf8006)))) (q (q (q (w 0x3260018484818b 0x3e2067c0030929 0xc25a40d98006 0x37e001814081b7) (w 0xca073c0030259 0xc0fd40338006 0x3ae001818a81d3 0x1c2047c003011d)) (q (w 0xc10f40718006 0x276001809c81ef 0x13f207cc003047d 0xc09d40fd8006) (w 0x2ce00180b281ff 0x3a081c0030831 0xc222400f8006 0x4560018332820f))) (q (q (w 0xdd2086c0030219 0xc080411d8006 0xbe001802e8203 0xda068c00301a1) (w 0xc24e40378006 0x31e00180c68243 0x162010c0030041 0xc08740598006)) (q (w 0x2c00285e88007 0x9c0a3400b876e 0x44c1a6816f079a 0x176c1bb80eb06f6) (w 0x10ec00280ff0102 0x2740094027876e 0x36612d80d8813b 0xedc2e48021070d)))))) (q (q (q (q (q (w 0x8601380050082 0x841db80050b01 0x9e18585e88043 0x1412020c09b0b79) (w 0x142c940eb8136 0x2fc08a8012821f 0x20601080ff0102 0xedc0108037007e)) (q (w 0xd62178034807f 0x3fc28280470101 0xd41db8021023a 0xb640254035807e) (w 0x17ac10e804d01a2 0xdc1db82ff08f6 0x35400580210202 0x10a005c005006a))) (q (q (w 0x1400580210066 0xedc087400b876e 0x2c010811d0242 0x16c03180128017) (w 0x18c081802c8043 0x32c06f403380fa 0xdc019801300b6 0x4a01ac07d010a)) (q (w 0x27201fc0db011a 0x240094043811e 0xef404a4009818e 0x12e23d80e8808f) (w 0x174a026c0050ba5 0x2c2e180050136 0x18e07b845a80b7 0x3d202dc43500b5)))) (q (q (q (w 0xc82040c0ed0996 0x38409f408d862a 0x21e18a8087068e 0x7618a877d0039) (w 0x7f4075847b01d2 0xc5c2c9408f800a 0x1407580958166 0x186a027c08f009e)) (q (w 0x32c24880c50772 0xbc05a801305c6 0x2c03d8085006e 0x23e05e8592805f) (w 0x9ec08f84330bb5 0xbc01a80970b7a 0x16c3be85b10b02 0x8a01ac263004e))) (q (q (w 0x10dc01a808f0136 0x42201ac005004e 0x25c03783b9002e 0xea401780370bb6) (w 0x10dc2c085b1010a 0x78c01a83a70886 0x1402d8089004e 0x1b8201ac47b002f)) (q (w 0x45c2de880d0652 0x3e4031852f0a36 0x13c01a859301aa 0x1ca201ac017000a) (w 0x26c01a404f84f6 0x2034194804e806b 0x13e28d80d50b7a 0x160423d80450b25))))) (q (q (q (q (w 0x26c01a8017000a 0x1402385c8802f 0x1fc2824017802e 0xd603180e9010e) (w 0x160401fc037007d 0x1be0fb81eb004e 0x164c2ca803f00e9 0x18c01a80d500de)) (q (w 0xd6031810f08f6 0x12c002801d0a09 0x1404a8504803b 0x64c049401d803a) (w 0x1a401c826f0056 0x12f424b801f01ae 0x203419485b10d82 0x1ac2f481170082))) (q (q (w 0x7ac05785930046 0x146c08d80d50b02 0x56a00fc52f006a 0x134c081802d002a) (w 0x25c03980790132 0x2140138089005e 0x7c0228835002b 0x5c02d801d000a)) (q (w 0x160423d8014803b 0x14282859303d6 0x5c00e808d01f2 0x10cc2e2401585ea) (w 0x540d080670d1a 0xca413d8690802b 0x146c06a85bd101a 0x760fb8030802f)))) (q (q (q (w 0x3ba00ac4350029 0x2e404080c300c2 0x8e005804c803f 0x11b400380cf00ed) (w 0xb443d98469021a 0xe4c1bc826300f6 0x542e485e90bd6 0x17a42f580a50016)) (q (w 0x27c00a80050b92 0x7a013c0050bd2 0x1428285c9062a 0xcc400c8070803f) (w 0xdc416282a101a6 0xb6c165802106ae 0x48c154800b0622 0x1f416d831101fa))) (q (q (w 0x9c22b839306f2 0x5400285eb0b92 0x2ec17440198016 0x9ec06e84930986) (w 0x9743b1402b815e 0x1f541dd813307c6 0x13ac16c806d0dca 0x8c13181110056)) (q (w 0x160400e835708ae 0x16c400f85c9004e 0x142f5801900a6 0x22015c0150016) (w 0x1c1f180510bfa 0x28407d87d501b2 0x17241ab802b0a5e 0x1e00a80050bd6)))))))) (q (q (q (q (q (w 0xbf407380ab0935 0x20340418329007a 0x1c28d801b009e 0xea400c805304f6) (w 0x7400285810b62 0x9c25f801f01aa 0x1e1c9866f0046 0x2600980a305bd)) (q (w 0x3604282570019 0x2603e80210011 0x18dc08381270115 0x1240ef81db0052) (w 0x1f401980a90012 0xba004c00d010a 0x1642824019812e 0x5400280070bd6))) (q (q (w 0x41c08180e48037 0x15a00ec0150bd6 0x15200fc0430122 0xd5c34d80650216) (w 0x16c41d480e3078e 0x134c00980c105c6 0x7c28d820d0ba6 0x642f48037003a)) (q (w 0x24029800d05ea 0xde400380050bd6 0x2c00a82630726 0x2b401d80248027) (w 0xa7c000805f0512 0x3cc24d849902ca 0x33408280e701e2 0x12e41e4848d098e)))) (q (q (q (w 0x1b0407184bd0966 0x5c42d883a904f6 0x3c06480c10292 0x14bc2e985a30bc2) (w 0x6c06a880d016e 0x7c28d8329041a 0x642f48037003a 0x24029800d05ea)) (q (w 0xde400380050bd6 0x4c00882630726 0x39a000c00b002a 0x123426381050a22) (w 0x5c25e84b90076 0x16c41d4827b0d82 0x4c0088001014e 0x146c406820d0652))) (q (q (w 0x6c06a801d003e 0xdc29780190bd2 0x168c00782f5016e 0x17ac0048053001a) (w 0x98c1c98379000e 0x2c00a80050ba6 0x1742ed40018872 0x142e485eb0002)) (q (w 0x1e0028119002a 0x142f580030bb5 0x11c00a8001000e 0x5400285ea8003) (w 0x1405885928007 0x2380030002 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h58 h59 h64 h80 h81 h92 h100 h112 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720930 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1487 85),(R (R u120 Z2911 120) u128 128),(R (R u1 Z18 1) u5 5)⟩,⟨Z471,Z1758,Z3317,Z471⟩,⟨(R Z670 u69 69),Z2203,Z3930,(R Z670 u69 69)⟩,⟨(R u85 Z1110 85),(R (R Z2563 u49 49) u58 58),Z4062,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1539,(R u121 Z2978 121),(R u65 Z70 65)⟩,⟨Z505,(R u101 Z1889 101),Z3564,Z505⟩,⟨Z783,(R u101 Z2304 101),Z3966,Z783⟩,⟨Z1216,(R Z2644 u123 123),Z4090,Z1216⟩⟩,⟨⟨Z173,Z1583,(R (R Z3099 u123 123) u128 128),Z173⟩,⟨Z546,(R u101 Z1987 101),Z3763,Z546⟩,⟨Z927,(R u112 Z2371 112),Z4013,Z927⟩,⟨(R u121 Z1277 121),(R u101 (R u85 Z2742 85) 101),Z4123,(R u121 Z1277 121)⟩⟩,⟨⟨Z331,Z1605,(R Z3205 u128 128),Z331⟩,⟨Z593,(R u121 Z2102 121),(R Z3900 u20 20),Z593⟩,⟨(R Z1040 u92 92),Z2420,Z4034,(R Z1040 u92 92)⟩,⟨(R (R Z1392 u92 92) u123 123),(R u120 Z2839 120),Z4156,(R (R Z1392 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1512,(R u121 Z2934 121),(R u65 Z25 65)⟩,⟨Z486,Z1771,Z3331,Z486⟩,⟨(R Z718 u80 80),(R Z2219 u123 123),Z3939,(R Z718 u80 80)⟩,⟨(R u85 Z1156 85),Z2588,(R Z4067 u100 100),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1543,(R u121 Z2982 121),(R u65 Z116 65)⟩,⟨Z513,(R u101 Z1895 101),Z3620,Z513⟩,⟨Z791,Z2348,Z3971,Z791⟩,⟨(R u120 Z1221 120),Z2650,Z4102,(R u120 Z1221 120)⟩⟩,⟨⟨Z184,Z1587,(R u121 Z3132 121),Z184⟩,⟨Z551,(R u101 Z2000 101),Z3782,Z551⟩,⟨Z936,Z2380,(R Z4019 u20 20),Z936⟩,⟨(R Z1314 u58 58),Z2770,Z4130,(R Z1314 u58 58)⟩⟩,⟨⟨(R Z400 u80 80),(R (R (R Z1655 u80 80) u92 92) u128 128),(R Z3210 u128 128),(R Z400 u80 80)⟩,⟨(R (R Z612 u80 80) u92 92),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3911,(R (R Z612 u80 80) u92 92)⟩,⟨(R u85 Z1062 85),Z2427,Z4040,(R u85 Z1062 85)⟩,⟨Z1398,Z2849,Z4165,Z1398⟩⟩⟩,⟨⟨⟨Z35,Z1527,(R u121 Z2943 121),Z35⟩,⟨Z495,Z1811,Z3432,Z495⟩,⟨Z724,(R u112 Z2250 112),Z3948,Z724⟩,⟨(R u85 Z1168 85),Z2593,Z4074,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1547,(R u59 (R u57 Z3003 57) 59),(R u65 Z128 65)⟩,⟨Z519,(R u101 Z1933 101),Z3665,Z519⟩,⟨(R Z904 u20 20),Z2361,Z3979,(R Z904 u20 20)⟩,⟨Z1225,(R u120 Z2678 120),(R Z4111 u100 100),Z1225⟩⟩,⟨⟨Z258,Z1592,(R u121 Z3144 121),Z258⟩,⟨Z557,(R u112 Z2046 112),Z3866,Z557⟩,⟨Z971,(R u112 Z2411 112),(R Z4023 u20 20),Z971⟩,⟨(R Z1338 u92 92),(R u120 Z2793 120),Z4143,(R Z1338 u92 92)⟩⟩,⟨⟨(R Z405 u80 80),(R u101 (R u65 Z1692 65) 101),(R (R Z3259 u123 123) u128 128),(R Z405 u80 80)⟩,⟨Z619,(R (R Z2143 u44 44) u58 58),Z3919,Z619⟩,⟨Z1076,(R (R u112 (R Z2485 u80 80) 112) u128 128),Z4050,Z1076⟩,⟨Z1406,(R u120 Z2889 120),Z1406,Z1406⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1533,(R u121 Z2974 121),(R u65 Z65 65)⟩,⟨Z500,(R Z1839 u44 44),Z3458,Z500⟩,⟨(R Z775 u80 80),(R u112 Z2261 112),Z3954,(R Z775 u80 80)⟩,⟨Z1182,Z2630,Z4082,Z1182⟩⟩,⟨⟨Z141,Z1552,(R u59 (R u57 Z3013 57) 59),Z141⟩,⟨Z542,(R u101 Z1938 101),Z3712,Z542⟩,⟨Z923,(R u112 Z2367 112),Z3987,Z923⟩,⟨(R u121 Z1265 121),(R u120 Z2686 120),Z4117,(R u121 Z1265 121)⟩⟩,⟨⟨Z288,Z1598,(R u64 Z3172 64),Z288⟩,⟨(R Z588 u44 44),(R u120 (R u112 Z2057 112) 120),Z3881,(R Z588 u44 44)⟩,⟨Z1022,(R u112 Z2415 112),(R Z4029 u20 20),Z1022⟩,⟨Z1384,Z2797,Z4149,Z1384⟩⟩,⟨⟨(R u65 Z443 65),Z1712,(R u64 Z3265 64),(R u65 Z443 65)⟩,⟨Z647,Z2168,Z3925,Z647⟩,⟨(R u85 Z1106 85),(R Z2537 u81 81),Z4054,(R u85 Z1106 85)⟩,⟨(R u85 Z1475 85),(R (R u120 Z2906 120) u128 128),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1488 85),(R u121 Z2931 121),(R u65 Z19 65)⟩,⟨Z472,(R Z1760 u100 100),Z3318,Z472⟩,⟨Z671,Z2205,Z3933,Z671⟩,⟨(R u85 Z1111 85),(R (R Z2565 u49 49) u58 58),Z4063,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1540,(R u121 Z2979 121),(R u65 Z71 65)⟩,⟨Z507,(R u101 Z1890 101),Z3569,Z507⟩,⟨Z785,(R u101 Z2311 101),Z3968,Z785⟩,⟨(R u120 Z1217 120),(R Z2645 u123 123),Z4097,(R u120 Z1217 120)⟩⟩,⟨⟨Z175,Z1584,(R (R (R Z3100 u92 92) u123 123) u128 128),Z175⟩,⟨Z547,(R u101 Z1995 101),Z3776,Z547⟩,⟨Z929,Z2372,Z4015,Z929⟩,⟨Z1288,(R u101 (R u85 Z2745 85) 101),Z4125,Z1288⟩⟩,⟨⟨Z334,Z1606,(R Z3206 u128 128),Z334⟩,⟨Z595,(R u121 Z2106 121),Z3903,Z595⟩,⟨(R Z1041 u92 92),Z2424,Z4035,(R Z1041 u92 92)⟩,⟨(R Z1393 u123 123),(R u120 Z2840 120),Z4157,(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1513,(R u121 Z2939 121),(R u65 Z27 65)⟩,⟨Z488,Z1773,Z3339,Z488⟩,⟨(R Z719 u80 80),(R Z2220 u123 123),Z3940,(R Z719 u80 80)⟩,⟨(R u85 Z1157 85),Z2589,Z4068,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1544,(R u59 (R u57 Z3000 57) 59),(R u65 Z117 65)⟩,⟨Z515,(R u101 Z1896 101),Z3653,Z515⟩,⟨Z794,(R u112 Z2356 112),Z3973,Z794⟩,⟨Z1222,Z2661,(R Z4103 u100 100),Z1222⟩⟩,⟨⟨(R Z189 u100 100),Z1588,(R u121 Z3137 121),(R Z189 u100 100)⟩,⟨Z554,Z2011,Z3830,Z554⟩,⟨Z967,Z2382,(R Z4020 u20 20),Z967⟩,⟨(R Z1335 u92 92),(R u120 Z2790 120),Z4131,(R Z1335 u92 92)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z1656 u80 80) u128 128),Z3211,(R Z401 u80 80)⟩,⟨(R (R Z614 u80 80) u92 92),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3915,(R (R Z614 u80 80) u92 92)⟩,⟨(R u85 Z1064 85),Z2428,Z4043,(R u85 Z1064 85)⟩,⟨Z1400,Z2850,Z4166,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1529,(R u121 Z2944 121),(R u65 Z62 65)⟩,⟨Z496,(R Z1812 u100 100),Z3433,Z496⟩,⟨Z761,(R u112 Z2255 112),(R Z3949 u100 100),Z761⟩,⟨(R u85 Z1169 85),Z2594,Z4076,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1549,(R u59 (R u57 Z3010 57) 59),(R u65 Z129 65)⟩,⟨Z520,(R u101 Z1934 101),Z3707,Z520⟩,⟨Z920,Z2362,Z3980,Z920⟩,⟨(R u120 Z1226 120),(R u120 Z2680 120),(R Z4112 u100 100),(R u120 Z1226 120)⟩⟩,⟨⟨Z262,Z1595,(R u121 Z3150 121),Z262⟩,⟨Z558,(R u120 (R u112 Z2051 112) 120),Z3875,Z558⟩,⟨Z980,(R u112 Z2412 112),(R Z4024 u20 20),Z980⟩,⟨Z1339,(R u120 Z2794 120),Z4145,Z1339⟩⟩,⟨⟨(R u65 Z434 65),(R u101 (R u65 Z1698 65) 101),(R (R Z3260 u123 123) u128 128),(R u65 Z434 65)⟩,⟨Z621,Z2164,(R Z3922 u20 20),Z621⟩,⟨(R u21 Z1083 21),(R (R u112 (R Z2486 u80 80) 112) u128 128),Z4051,(R u21 Z1083 21)⟩,⟨Z1407,(R u120 Z2892 120),Z1407,Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1536,(R u121 Z2975 121),(R u65 Z67 65)⟩,⟨Z501,(R Z1842 u44 44),Z3488,Z501⟩,⟨Z778,(R u112 Z2262 112),Z3958,Z778⟩,⟨Z1213,Z2639,Z4083,Z1213⟩⟩,⟨⟨Z150,Z1553,(R u59 (R u57 Z3014 57) 59),Z150⟩,⟨Z543,Z1957,Z3713,Z543⟩,⟨Z924,(R u112 Z2368 112),Z3997,Z924⟩,⟨(R u121 Z1268 121),Z2688,Z4119,(R u121 Z1268 121)⟩⟩,⟨⟨Z289,Z1599,Z3178,Z289⟩,⟨(R Z589 u44 44),(R u121 Z2093 121),Z3895,(R Z589 u44 44)⟩,⟨(R Z1036 u92 92),(R u112 Z2416 112),(R Z4031 u20 20),(R Z1036 u92 92)⟩,⟨(R (R Z1389 u92 92) u123 123),Z2804,Z4151,(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),Z1726,(R u64 Z3268 64),(R u65 Z447 65)⟩,⟨Z648,Z2170,Z3927,Z648⟩,⟨(R u85 Z1107 85),Z2541,Z4055,(R u85 Z1107 85)⟩,⟨(R u85 Z1478 85),(R (R u120 Z2907 120) u128 128),(R u85 Z1478 85),(R u85 Z1478 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1496,(R u121 Z2932 121),(R u65 Z21 65)⟩,⟨Z475,(R Z1761 u100 100),Z3321,Z475⟩,⟨Z694,Z2214,Z3937,Z694⟩,⟨(R u85 Z1112 85),Z2574,Z4064,(R u85 Z1112 85)⟩⟩,⟨⟨Z113,Z1541,(R u121 Z2980 121),Z113⟩,⟨Z510,(R u101 Z1891 101),Z3570,Z510⟩,⟨Z788,Z2325,(R Z3969 u100 100),Z788⟩,⟨Z1219,(R Z2646 u123 123),Z4098,Z1219⟩⟩,⟨⟨Z178,Z1585,(R (R (R Z3101 u92 92) u123 123) u128 128),Z178⟩,⟨Z548,(R u101 Z1996 101),Z3778,Z548⟩,⟨(R Z932 u81 81),Z2374,(R Z4017 u20 20),(R Z932 u81 81)⟩,⟨(R (R Z1311 u25 25) u58 58),(R u101 (R u85 Z2746 85) 101),Z4126,(R (R Z1311 u25 25) u58 58)⟩⟩,⟨⟨Z344,Z1627,(R Z3207 u128 128),Z344⟩,⟨Z600,Z2112,Z3905,Z600⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2425,Z4037,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1395,(R u120 Z2841 120),Z4159,Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1516,(R u121 Z2940 121),(R u65 Z32 65)⟩,⟨Z489,Z1808,Z3340,Z489⟩,⟨(R Z720 u80 80),(R Z2221 u123 123),(R Z3943 u20 20),(R Z720 u80 80)⟩,⟨(R u85 Z1166 85),Z2590,Z4069,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1545,(R u59 (R u57 Z3001 57) 59),(R u65 Z118 65)⟩,⟨Z517,(R u101 Z1898 101),Z3656,Z517⟩,⟨(R u21 (R u1 Z836 1) 21),(R u112 Z2358 112),Z3974,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u120 Z1223 120),(R u120 Z2674 120),(R Z4104 u100 100),(R u120 Z1223 120)⟩⟩,⟨⟨(R Z190 u100 100),Z1589,(R u121 Z3138 121),(R Z190 u100 100)⟩,⟨Z555,Z2018,Z3854,Z555⟩,⟨Z969,Z2401,(R Z4021 u20 20),Z969⟩,⟨(R Z1336 u92 92),(R u120 Z2791 120),Z4132,(R Z1336 u92 92)⟩⟩,⟨⟨(R Z403 u80 80),(R (R (R Z1657 u80 80) u92 92) u128 128),Z3257,(R Z403 u80 80)⟩,⟨(R (R Z616 u80 80) u92 92),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3917,(R (R Z616 u80 80) u92 92)⟩,⟨(R u85 Z1066 85),(R (R u112 Z2482 112) u128 128),Z4047,(R u85 Z1066 85)⟩,⟨Z1401,Z2858,Z4167,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1530,(R (R u121 Z2945 121) u123 123),(R u65 Z63 65)⟩,⟨Z497,(R Z1813 u100 100),Z3437,Z497⟩,⟨(R Z772 u80 80),(R u112 Z2256 112),Z3950,(R Z772 u80 80)⟩,⟨(R u85 Z1170 85),Z2626,Z4077,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1550,(R u59 (R u57 Z3011 57) 59),(R u65 Z130 65)⟩,⟨Z522,(R u101 Z1936 101),Z3708,Z522⟩,⟨Z921,Z2365,(R Z3981 u20 20),Z921⟩,⟨(R u120 Z1227 120),Z2682,(R Z4113 u100 100),(R u120 Z1227 120)⟩⟩,⟨⟨Z284,Z1596,Z3155,Z284⟩,⟨Z565,(R u112 Z2052 112),Z3876,Z565⟩,⟨Z982,(R u112 Z2413 112),(R Z4026 u20 20),Z982⟩,⟨(R Z1340 u92 92),(R u120 Z2795 120),Z4146,(R Z1340 u92 92)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 (R u65 Z1703 65) 101),(R (R Z3262 u123 123) u128 128),(R u65 Z437 65)⟩,⟨Z622,Z2166,Z3923,Z622⟩,⟨(R u85 Z1103 85),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4052,(R u85 Z1103 85)⟩,⟨Z1410,(R u120 Z2897 120),Z1410,Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1537,(R u121 Z2976 121),(R u65 Z68 65)⟩,⟨Z502,(R Z1844 u44 44),Z3491,Z502⟩,⟨Z780,(R u112 Z2268 112),Z3960,Z780⟩,⟨Z1214,(R Z2641 u123 123),Z4084,Z1214⟩⟩,⟨⟨Z156,Z1580,(R u59 (R u57 Z3015 57) 59),Z156⟩,⟨Z544,(R u101 Z1985 101),Z3715,Z544⟩,⟨Z925,(R u112 Z2369 112),Z4003,Z925⟩,⟨(R u121 Z1271 121),(R u120 Z2691 120),Z4121,(R u121 Z1271 121)⟩⟩,⟨⟨Z291,Z1600,(R (R Z3183 u58 58) u61 61),Z291⟩,⟨(R Z590 u44 44),(R u121 Z2096 121),Z3896,(R Z590 u44 44)⟩,⟨(R Z1037 u92 92),(R u112 Z2417 112),(R Z4032 u20 20),(R Z1037 u92 92)⟩,⟨(R (R Z1390 u92 92) u123 123),(R u120 Z2837 120),Z4152,(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨Z455,Z1755,(R u64 Z3271 64),Z455⟩,⟨(R Z665 u69 69),(R (R Z2192 u41 41) u44 44),(R Z3928 u100 100),(R Z665 u69 69)⟩,⟨(R u85 Z1108 85),Z2554,Z4057,(R u85 Z1108 85)⟩,⟨(R u85 Z1481 85),(R (R u120 Z2909 120) u128 128),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1500,(R u121 Z2933 121),(R u65 Z23 65)⟩,⟨Z478,Z1765,Z3322,Z478⟩,⟨Z697,(R Z2217 u123 123),Z3938,Z697⟩,⟨Z1128,Z2583,Z4066,Z1128⟩⟩,⟨⟨(R u65 Z115 65),Z1542,(R u121 Z2981 121),(R u65 Z115 65)⟩,⟨Z512,(R u101 Z1894 101),Z3615,Z512⟩,⟨Z789,Z2329,Z3970,Z789⟩,⟨Z1220,Z2647,Z4100,Z1220⟩⟩,⟨⟨Z181,Z1586,(R (R (R Z3103 u92 92) u123 123) u128 128),Z181⟩,⟨Z550,(R u101 Z1998 101),Z3780,Z550⟩,⟨(R Z934 u81 81),Z2375,(R Z4018 u20 20),(R Z934 u81 81)⟩,⟨(R (R Z1313 u25 25) u58 58),Z2753,Z4128,(R (R Z1313 u25 25) u58 58)⟩⟩,⟨⟨(R Z352 u69 69),(R (R Z1654 u92 92) u128 128),(R Z3208 u128 128),(R Z352 u69 69)⟩,⟨Z606,Z2117,Z3908,Z606⟩,⟨(R u85 Z1060 85),Z2426,(R Z4038 u100 100),(R u85 Z1060 85)⟩,⟨Z1397,(R u120 Z2842 120),Z4161,Z1397⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1519,(R u121 Z2941 121),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z491,Z1809,Z3341,Z491⟩,⟨(R Z723 u80 80),(R Z2222 u123 123),Z3944,(R Z723 u80 80)⟩,⟨(R u85 Z1167 85),Z2591,Z4072,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1546,(R u59 (R u57 Z3002 57) 59),(R u65 Z126 65)⟩,⟨Z518,(R u101 (R Z1904 u69 69) 101),Z3661,Z518⟩,⟨Z883,(R u112 Z2359 112),Z3978,Z883⟩,⟨(R u120 Z1224 120),Z2677,(R Z4107 u100 100),(R u120 Z1224 120)⟩⟩,⟨⟨(R Z191 u100 100),Z1591,(R u121 Z3143 121),(R Z191 u100 100)⟩,⟨Z556,(R u120 (R u112 Z2045 112) 120),Z3861,Z556⟩,⟨Z970,(R u112 Z2409 112),(R (R Z4022 u20 20) u100 100),Z970⟩,⟨(R Z1337 u92 92),(R u120 Z2792 120),Z4141,(R Z1337 u92 92)⟩⟩,⟨⟨(R Z404 u80 80),(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R Z3258 u123 123) u128 128),(R Z404 u80 80)⟩,⟨(R (R Z617 u80 80) u92 92),(R (R Z2142 u41 41) u58 58),Z3918,(R (R Z617 u80 80) u92 92)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R u112 (R Z2484 u80 80) 112) u128 128),Z4049,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1404,(R u120 Z2888 120),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1532,(R u121 Z2973 121),(R u65 Z64 65)⟩,⟨Z499,(R Z1814 u100 100),Z3439,Z499⟩,⟨(R Z773 u80 80),Z2259,Z3951,(R Z773 u80 80)⟩,⟨(R u85 Z1171 85),Z2627,Z4078,(R u85 Z1171 85)⟩⟩,⟨⟨Z139,Z1551,(R u59 (R u57 Z3012 57) 59),Z139⟩,⟨Z541,(R u101 Z1937 101),Z3710,Z541⟩,⟨Z922,(R u112 Z2366 112),Z3985,Z922⟩,⟨(R u120 Z1228 120),(R u120 Z2684 120),Z4114,(R u120 Z1228 120)⟩⟩,⟨⟨Z287,Z1597,Z3158,Z287⟩,⟨(R Z587 u44 44),(R u120 Z2053 120),Z3878,(R Z587 u44 44)⟩,⟨(R Z985 u81 81),(R u112 Z2414 112),(R Z4027 u20 20),(R Z985 u81 81)⟩,⟨Z1341,Z2796,Z4147,Z1341⟩⟩,⟨⟨(R u65 Z441 65),(R u101 (R u65 Z1704 65) 101),(R Z3263 u123 123),(R u65 Z441 65)⟩,⟨Z645,Z2167,Z3924,Z645⟩,⟨(R u85 Z1104 85),(R u121 Z2516 121),(R Z4053 u100 100),(R u85 Z1104 85)⟩,⟨Z1413,(R u120 Z2901 120),Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1538,(R u121 Z2977 121),(R u65 Z69 65)⟩,⟨Z504,(R u37 (R Z1888 u5 5) 37),Z3521,Z504⟩,⟨Z782,(R Z2273 u100 100),(R Z3963 u20 20),Z782⟩,⟨(R u120 Z1215 120),(R Z2642 u123 123),Z4088,(R u120 Z1215 120)⟩⟩,⟨⟨Z159,Z1582,Z3052,Z159⟩,⟨Z545,(R u101 Z1986 101),Z3716,Z545⟩,⟨Z926,(R u112 Z2370 112),Z4011,Z926⟩,⟨(R u121 Z1274 121),(R u101 (R u85 Z2736 85) 101),Z4122,(R u121 Z1274 121)⟩⟩,⟨⟨Z320,Z1603,Z3204,Z320⟩,⟨(R Z591 u44 44),(R u121 Z2100 121),Z3897,(R Z591 u44 44)⟩,⟨(R Z1039 u92 92),(R u112 Z2418 112),(R Z4033 u20 20),(R Z1039 u92 92)⟩,⟨(R (R Z1391 u92 92) u123 123),(R u120 Z2838 120),Z4153,(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨Z459,Z1757,(R u64 Z3277 64),Z459⟩,⟨(R Z669 u69 69),Z2201,Z3929,(R Z669 u69 69)⟩,⟨(R u85 Z1109 85),(R (R Z2562 u49 49) u58 58),Z4058,(R u85 Z1109 85)⟩,⟨(R u85 Z1482 85),(R (R u120 Z2910 120) u128 128),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
