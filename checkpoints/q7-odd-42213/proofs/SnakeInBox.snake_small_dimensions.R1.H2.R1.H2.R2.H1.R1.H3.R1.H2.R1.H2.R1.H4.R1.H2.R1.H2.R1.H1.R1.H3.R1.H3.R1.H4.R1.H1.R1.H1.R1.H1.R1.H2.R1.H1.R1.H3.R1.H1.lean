import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2544160 : Store4 := (node (node (node (node (node (lf 57349) (lf 100617059377319) (lf 12101424440460528091144) (lf 1157563659344150720)) (node (lf 918828892453707908) (lf 11215908654132681342992) (lf 14161584277) (lf 3457353)) (node (lf 84023517546408279781031942) (lf 101716973658265) (lf 53332689952801) (lf 105563317338136)) (node (lf 8191210140077751713934) (lf 106115691307167) (lf 131407076245678) (lf 123158187999296))) (node (node (lf 13221798021) (lf 57727112241161) (lf 1679437) (lf 3277077)) (node (lf 1812127763) (lf 12282388627) (lf 118211594469526) (lf 3293533)) (node (lf 118209782145159) (lf 12550824091) (lf 129757943185604) (lf 123155772080156)) (node (lf 53330676293661) (lf 1441187619047702560) (lf 140754200363192) (lf 138552827412566))) (node (node (lf 40133852209159) (lf 3288703013) (lf 14027448519) (lf 3375401)) (node (lf 86321931657363) (lf 828761849185206420) (lf 53332690034775) (lf 3252619)) (node (lf 828750302635278484) (lf 103916399665309) (lf 1071984270166999206) (lf 138549069316126)) (node (lf 106113677893785) (lf 178125984538628) (lf 140754468946108) (lf 139654889193596))) (node (node (lf 84122371432581) (lf 11879702695) (lf 12396576851988690042896) (lf 3424567)) (node (lf 6641530511650192507012) (lf 828762948696850582) (lf 140202833862871) (lf 86871082516496)) (node (lf 88521223397525) (lf 35738356244535) (lf 15638012073) (lf 126455917625396)) (node (lf 99517145063557) (lf 118211393167559) (lf 1153061708313116862) (lf 99517145063557)))) (node (node (node (lf 1204359) (lf 127005875314855) (lf 114912455614661) (lf 3227907)) (node (lf 96217938927759) (lf 106114751766697) (lf 14094467220) (lf 3244363)) (node (lf 87421443301511) (lf 136902151184553) (lf 140752589668560) (lf 126454038577176)) (node (lf 53328528793629) (lf 140200551866551) (lf 2056371) (lf 138551351017536))) (node (node (lf 10134560903) (lf 101716168335525) (lf 14027432133) (lf 3424537)) (node (lf 14161191059) (lf 33538661720085) (lf 6376104027) (lf 3440993)) (node (lf 18143619768341) (lf 35738222026805) (lf 129757942939812) (lf 138548935098396)) (node (lf 53330676293649) (lf 106115691421857) (lf 17114833147) (lf 136354475212896))) (node (node (lf 40134925950981) (lf 15906250925) (lf 14966972615) (lf 3522857)) (node (lf 10537312403) (lf 1396149973036613654) (lf 53332690001951) (lf 3506553)) (node (lf 87421711769747) (lf 106115557138589) (lf 1908841) (lf 105564391079976)) (node (lf 123708011454621) (lf 13490495621) (lf 210015244632158) (lf 123708011454621))) (node (node (lf 92919001391241) (lf 11745419407) (lf 123709085573265) (lf 3375425)) (node (lf 47830433718291) (lf 101717107974313) (lf 140202833862815) (lf 109960827043856)) (node (lf 846764701413228684) (lf 35738356211743) (lf 16980484269) (lf 139650057355316)) (node (lf 12148121765) (lf 118210990497927) (lf 141304359002305) (lf 12148121765)))) (node (node (node (lf 4630683653) (lf 127005338427527) (lf 1044945627757707400) (lf 3326211)) (node (lf 113811198828687) (lf 864788446912544936) (lf 188022797295686) (lf 3178833)) (node (lf 118207768879239) (lf 9150449853405433594024) (lf 1153045214564843680) (lf 139648178307096)) (node (lf 35736342749201) (lf 140200551833759) (lf 137454121795762) (lf 126457259802696))) (node (node (lf 11208351879) (lf 8560118005452542083208) (lf 15906480269) (lf 3375389)) (node (lf 7748434236364146507923) (lf 103915996995749) (lf 16846119067) (lf 3359079)) (node (lf 1261025489527685128) (lf 35738221977629) (lf 1612349146718330950) (lf 100066161770526)) (node (lf 123705863954589) (lf 141300197728417) (lf 17114816699) (lf 136354877866086))) (node (node (lf 40134926082057) (lf 12684992653) (lf 14966972559) (lf 3309867)) (node (lf 10537345173) (lf 1396149973036613654) (lf 52232909938719) (lf 3416479)) (node (lf 102815008776339) (lf 139101174472861) (lf 66527500509225) (lf 136350717116456)) (node (lf 123708011454609) (lf 1613957) (lf 141304358985967) (lf 123708011454609))) (node (node (lf 7379454313395251101828) (lf 16040452239) (lf 123709085524113) (lf 3522881)) (node (lf 30238247673863) (lf 106115288719513) (lf 140202699579599) (lf 136349106503696)) (node (lf 105014032031895) (lf 69823216672815) (lf 1957999) (lf 123157516910646)) (node (lf 56628003282983) (lf 127008023044231) (lf 141304224751841) (lf 56628003282983)))) (node (node (node (lf 13221568645) (lf 1035927981128999046) (lf 1695949) (lf 3514795)) (node (lf 7674638247921714299016) (lf 12282405043) (lf 1540282755446259734) (lf 3473751)) (node (lf 118209782145171) (lf 12819341499) (lf 15906709701) (lf 100066027552796)) (node (lf 35736342732825) (lf 9371810785588751483038) (lf 204517485248564) (lf 139651399532616))) (node (node (lf 13356032135) (lf 1433773) (lf 7449747535) (lf 3178789)) (node (lf 15944596496389) (lf 103916265447573) (lf 53332555702301) (lf 3244399)) (node (lf 101715094462601) (lf 68723839311901) (lf 128108608413863) (lf 123155906297886)) (node (lf 106113677910161) (lf 9445602264933595480224) (lf 139105067180221) (lf 2064508))) (node (node (lf 110510650499207) (lf 3288719399) (lf 53331750412361) (lf 3309873)) (node (lf 99516339626117) (lf 105015777091735) (lf 123710025195735) (lf 3506559)) (node (lf 981886983818403986) (lf 139100905906333) (lf 136904835915977) (lf 105565196386356)) (node (lf 29139809902597) (lf 47833655336967) (lf 140204578824383) (lf 29139809902597))) (node (node (lf 112710479126669) (lf 35737416605737) (lf 1794259) (lf 3227975)) (node (lf 47832446984211) (lf 136901614297241) (lf 9371954918371161194702) (lf 86871619387416)) (node (lf 8191075032088930599054) (lf 140200686117051) (lf 140203773452495) (lf 138550679928886)) (node (lf 56628540137479) (lf 1646665) (lf 1157564759124410592) (lf 56628540137479))))) (node (node (node (node (lf 141838207991812) (lf 96218610196615) (lf 12101532526851584983048) (lf 3162371)) (node (lf 87420906365063) (lf 106114751783081) (lf 1720516) (lf 3490121)) (node (lf 87421443301523) (lf 136901614280873) (lf 1585320401457348640) (lf 109961363914776)) (node (lf 1318945) (lf 140200686117039) (lf 139654017433774) (lf 126456722931776))) (node (node (lf 1543577607) (lf 10920940888539839889416) (lf 5436448837) (lf 3277079)) (node (lf 10134659219) (lf 12550824083) (lf 122060220711062) (lf 3211615)) (node (lf 7895918115861830975622) (lf 16845856923) (lf 129757943185572) (lf 126454307012636)) (node (lf 35736342700049) (lf 1441187619047604256) (lf 17181909176) (lf 139652339056726))) (node (node (lf 13745036271621) (lf 4094042157) (lf 14966989007) (lf 3424553)) (node (lf 99516071190675) (lf 846776247694688404) (lf 69825498701915) (lf 3375481)) (node (lf 828746454143238280) (lf 139100906021045) (lf 1044962122311188646) (lf 139648580960286)) (node (lf 123705863938201) (lf 13758963909) (lf 139105000063164) (lf 123705863938201))) (node (node (lf 92919001325701) (lf 12819243183) (lf 12396644407632502292496) (lf 3473719)) (node (lf 1237015) (lf 855785096552431766) (lf 123710025162911) (lf 98965710602256)) (node (lf 103914654638229) (lf 35738356244511) (lf 136904835670185) (lf 1474612)) (node (lf 12148088997) (lf 127007486189767) (lf 1148555359906676926) (lf 12148088997)))) (node (node (node (lf 9798992004) (lf 127004935774343) (lf 1044949476249747652) (lf 3252619)) (node (lf 113810124972175) (lf 97318390276241) (lf 1605780) (lf 3260747)) (node (lf 100615985504407) (lf 136902151184537) (lf 123709957996704) (lf 1245208)) (node (lf 18144022437905) (lf 140200551866527) (lf 1859795) (lf 139650862661696))) (node (node (lf 11208302727) (lf 6789194545579406164104) (lf 15906513101) (lf 3473689)) (node (lf 10403111059) (lf 1387141674136010772) (lf 6241869851) (lf 3490145)) (node (lf 13745439023113) (lf 35738222026781) (lf 1892455) (lf 139648446742556)) (node (lf 88521357631641) (lf 106115557171361) (lf 16980599003) (lf 138553498501216))) (node (node (lf 22541666230281) (lf 12684992677) (lf 16040714439) (lf 3162411)) (node (lf 12147925139) (lf 170428463505446) (lf 69825498701903) (lf 3539321)) (node (lf 102815008792731) (lf 139101174472885) (lf 66527500755017) (lf 109962437656616)) (node (lf 106113677861009) (lf 13490495621) (lf 210015244632126) (lf 106113677861009))) (node (node (lf 110511187435657) (lf 16040452263) (lf 123709085556937) (lf 3408193)) (node (lf 17044108140551) (lf 101717107974297) (lf 140202699612375) (lf 123154966773776)) (node (lf 846764701413179532) (lf 69823350956087) (lf 15906480301) (lf 105565330604086)) (node (lf 12148056197) (lf 127007083520135) (lf 141304358969569) (lf 12148056197)))) (node (node (node (lf 9463472261) (lf 127005875298439) (lf 1044949476249747592) (lf 3350935)) (node (lf 114910844559501) (lf 797232803100295312) (lf 188022797295638) (lf 3211601)) (node (lf 118209782161559) (lf 9150449853405433495704) (lf 140752589553824) (lf 86871887822876)) (node (lf 53328528793617) (lf 140200551768223) (lf 1024121) (lf 1638472))) (node (node (lf 13355835527) (lf 8560118009301034123400) (lf 1062963875027648652) (lf 3391773)) (node (lf 1220629) (lf 103915996995733) (lf 1126021967331868826) (lf 3457383)) (node (lf 1261025489527668744) (lf 68723839311925) (lf 1612349146718330918) (lf 105563719991326)) (node (lf 88521357598865) (lf 7121298999747529801888) (lf 1144052860663316666) (lf 138553901154406))) (node (node (lf 79791760605864921497911300) (lf 15906349229) (lf 16040714383) (lf 3326251)) (node (lf 99516071190661) (lf 1396149973036613654) (lf 69825364418639) (lf 3359103)) (node (lf 120409073901723) (lf 103915996946589) (lf 16712016103) (lf 138549740404776)) (node (lf 8264866511433774596240) (lf 1630279) (lf 141304358887647) (lf 8264866511433774596240))) (node (node (lf 7379454317793297612932) (lf 8781505959783715618958) (lf 1008921229322191048) (lf 3547567)) (node (lf 47830433718279) (lf 136902151184567) (lf 122609976598687) (lf 138548129792016)) (node (lf 122606218076311) (lf 69823216672799) (lf 69826438291535) (lf 126456051843126)) (node (lf 30239321546759) (lf 963883583378350214) (lf 141304224751809) (lf 30239321546759)))) (node (node (node (lf 11074117765) (lf 1384489) (lf 1794253) (lf 3547567)) (node (lf 7674638256168252850316) (lf 12550840499) (lf 122609976631495) (lf 3490135)) (node (lf 100615985488007) (lf 12685107355) (lf 15906709669) (lf 105563585773596)) (node (lf 53328528777241) (lf 9371806279240076607646) (lf 2039929) (lf 123159664394326))) (node (node (lf 7305658333200028598407) (lf 1532077) (lf 6375989319) (lf 3211559)) (node (lf 29139004497941) (lf 101716973625493) (lf 68725987057693) (lf 3285391)) (node (lf 101715631349909) (lf 106115557187765) (lf 127008828350631) (lf 126454441230366)) (node (lf 123705863954577) (lf 9445602264933327044768) (lf 141304224653501) (lf 2080894))) (node (node (lf 92919001325703) (lf 4228259887) (lf 53331750395977) (lf 3391797)) (node (lf 10537312389) (lf 101717107859607) (lf 140202833862875) (lf 3539327)) (node (lf 981886983952621714) (lf 7084401006900703232156) (lf 136904835915945) (lf 109963242962996)) (node (lf 1315079681447600132) (lf 56629748359175) (lf 1153061709118554334) (lf 1315079681447600132))) (node (node (lf 95118293049477) (lf 35737416605713) (lf 1728659) (lf 3293511)) (node (lf 47830836371463) (lf 106115288703145) (lf 8265145767599913156766) (lf 92369177608216)) (node (lf 8191210140627843104918) (lf 106115691372719) (lf 140203773452463) (lf 139650191573046)) (node (lf 10846928735012546469894) (lf 44535120453641) (lf 1157564759124410560) (lf 10846928735012546469894))))) (node (node (node (node (lf 1106053) (lf 127005338443943) (lf 12101532530700077023240) (lf 3187075)) (node (lf 96216999387271) (lf 97318524493969) (lf 1720468) (lf 3162443)) (node (lf 100615582834835) (lf 136901614280857) (lf 1585320401457250336) (lf 117657945423896)) (node (lf 18144022470681) (lf 140200686117023) (lf 2056419) (lf 1572928))) (node (node (lf 2617319431) (lf 10920940892388331929608) (lf 6241787981) (lf 3375385)) (node (lf 10403094675) (lf 837769598330101906) (lf 999917328870719638) (lf 3318163)) (node (lf 7896026205551422750854) (lf 9224227824150620029082) (lf 127558517031076) (lf 1277980)) (node (lf 53328528744465) (lf 1441187618913386528) (lf 16712007864) (lf 126458870415456))) (node (node (lf 22541666164741) (lf 11879686309) (lf 16040730831) (lf 3457321)) (node (lf 10268876947) (lf 846777897163456660) (lf 53332690001999) (lf 3424633)) (node (lf 828750302635278472) (lf 139100906021021) (lf 1071984270166769830) (lf 98967321215016)) (node (lf 106113677893777) (lf 13758963909) (lf 140754468831420) (lf 106113677893777))) (node (node (lf 110511187370117) (lf 16040468655) (lf 123709085573321) (lf 3506487)) (node (lf 17044108140563) (lf 855784546461073558) (lf 140202833862863) (lf 100065222246416)) (node (lf 720662262378037388) (lf 69823350956091) (lf 1117020816129196200) (lf 136351522422836)) (node (lf 11342749829) (lf 113812943986823) (lf 141304359002361) (lf 11342749829)))) (node (node (node (lf 1409359877) (lf 100617059360903) (lf 936859236700815496) (lf 3260675)) (node (lf 96217938911367) (lf 106114751766673) (lf 1761367) (lf 3293515)) (node (lf 118208171548823) (lf 136901614182553) (lf 140752589668512) (lf 136349643374616)) (node (lf 35736342749209) (lf 105015642808479) (lf 1859763) (lf 117661166649416))) (node (node (lf 13355786375) (lf 8560118009301034123428) (lf 14027432077) (lf 3490073)) (node (lf 14161207443) (lf 103916265447603) (lf 16846151899) (lf 3514795)) (node (lf 1261025489527685140) (lf 68723839311931) (lf 57731273252903) (lf 92369580261406)) (node (lf 88521357631633) (lf 106115557105825) (lf 16980598971) (lf 139653010145376))) (node (node (lf 40133852274697) (lf 11611185293) (lf 13893165199) (lf 3195179)) (node (lf 86321931657349) (lf 170428463505430) (lf 69825498701855) (lf 3187075)) (node (lf 120407194837147) (lf 106115557073053) (lf 66527500754985) (lf 117659019165736)) (node (lf 123705863905425) (lf 1679557) (lf 210015244501054) (lf 123705863905425))) (node (node (lf 110512261177481) (lf 12819226767) (lf 114912724066449) (lf 3440961)) (node (lf 30238650343447) (lf 136901614297269) (lf 122610245099679) (lf 126453501706256)) (node (lf 86441664369572614550798358) (lf 69823350956079) (lf 139104127393965) (lf 109963377180726)) (node (lf 810742502202318980) (lf 127008023109831) (lf 141304358969537) (lf 810742502202318980)))) (node (node (node (lf 10000343173) (lf 819750800968704134) (lf 1044949476249731208) (lf 3449251)) (node (lf 6493974569610265067656) (lf 864788446912512144) (lf 188022327394326) (lf 3359063)) (node (lf 100615985488019) (lf 9150449853405299277976) (lf 1892579) (lf 92369446043676)) (node (lf 53330676293663) (lf 7084410014100092207262) (lf 991285) (lf 136352864600136))) (node (node (lf 11208417415) (lf 8560118009301034107016) (lf 1695823) (lf 3440925)) (node (lf 15944596496403) (lf 99517816152213) (lf 53332555816989) (lf 3539303)) (node (lf 88520954929289) (lf 35738221912093) (lf 1612345848116068390) (lf 109961766567966)) (node (lf 106113677910169) (lf 9445602264933595545776) (lf 2072701) (lf 139653412798566))) (node (node (lf 84122371432583) (lf 15906218125) (lf 8781650092566125265038) (lf 3178801)) (node (lf 10268876933) (lf 101717107957927) (lf 69825364418591) (lf 3383707)) (node (lf 837756402579759250) (lf 139100905971885) (lf 15638257865) (lf 139649252048936)) (node (lf 1351717) (lf 47834058006599) (lf 141304358756543) (lf 1351717))) (node (node (lf 86321394720901) (lf 1450033) (lf 941365585509941392) (lf 3227973)) (node (lf 47832447000599) (lf 101717107875993) (lf 140202699579551) (lf 139647641436176)) (node (lf 122606218076303) (lf 106115691405495) (lf 69826438291503) (lf 1490998)) (node (lf 56628540153895) (lf 1035941177416278150) (lf 141304224555201) (lf 56628540153895)))) (node (node (node (lf 11074183301) (lf 26940786663433) (lf 1794255) (lf 3383707)) (node (lf 7674638256168252850312) (lf 12148170899) (lf 122060220809414) (lf 3539287)) (node (lf 118208171532423) (lf 16845873339) (lf 15637979301) (lf 109961632350236)) (node (lf 35736342732817) (lf 1581121) (lf 25233924200) (lf 1753174))) (node (node (lf 1122313) (lf 1532079) (lf 7449731143) (lf 3227943)) (node (lf 29138736029701) (lf 846777897163571364) (lf 12839492372788972978204) (lf 3482023)) (node (lf 6789122479188201341064) (lf 106115557187741) (lf 131407143297191) (lf 1294366)) (node (lf 123708011454623) (lf 9445602263833815416992) (lf 140754468946156) (lf 138555109113976))) (node (node (lf 110511187370119) (lf 7449485359) (lf 53331750395921) (lf 3424565)) (node (lf 12147990677) (lf 855785096552530086) (lf 123710025195679) (lf 83572547584016)) (node (lf 1286173) (lf 9298023808194401632412) (lf 16712016073) (lf 117659824472116)) (node (lf 99517413531813) (lf 56630687883271) (lf 1153061709118554302) (lf 99517413531813))) (node (node (lf 112711552966797) (lf 35737416572945) (lf 14698602707) (lf 3342663)) (node (lf 47832447049751) (lf 106115288703129) (lf 9371950412022486253726) (lf 98966247473176)) (node (lf 8191210140627843104910) (lf 106115691372703) (lf 131407143362735) (lf 109964048269376)) (node (lf 10847144907794660253702) (lf 57729796874249) (lf 1157564759124213952) (lf 10847144907794660253702))))) (node (node (node (node (lf 1204357) (lf 100616656707719) (lf 12101532530700077006856) (lf 3195139)) (node (lf 113809185431687) (lf 106114751783057) (lf 14094467220) (lf 3195211)) (node (lf 118207768879251) (lf 106115288604825) (lf 1585320401323032608) (lf 123155503644696)) (node (lf 35736342749213) (lf 105015911309471) (lf 2056403) (lf 136352327729216))) (node (node (lf 4765048839) (lf 10920940892388331913224) (lf 6241755205) (lf 3408153)) (node (lf 12013707411) (lf 1482805) (lf 1794139) (lf 3375457)) (node (lf 1253401) (lf 1548349) (lf 129757540286628) (lf 136349911810076)) (node (lf 53330676293657) (lf 106115691421873) (lf 140754200363192) (lf 1835104))) (node (node (lf 40133852209157) (lf 12685025453) (lf 14027448463) (lf 3506473)) (node (lf 99516339626131) (lf 1499191) (lf 69825498701911) (lf 3449251)) (node (lf 828750302635262088) (lf 106115557138605) (lf 1071983720075411622) (lf 100066832859176)) (node (lf 123705863938193) (lf 1646789) (lf 2089087) (lf 123705863938193))) (node (node (lf 110512261111941) (lf 12819226791) (lf 114912858284177) (lf 3522871)) (node (lf 30238247673875) (lf 106115288719541) (lf 123710025097375) (lf 105562780467216)) (node (lf 846764701413228692) (lf 35738356211759) (lf 16980484301) (lf 138550545711156)) (node (lf 99517413499013) (lf 127008023060679) (lf 141304359002337) (lf 99517413499013)))) (node (node (node (lf 2483200005) (lf 127005875364007) (lf 8560226109437932765320) (lf 3293443)) (node (lf 113810124955783) (lf 106114751733905) (lf 52232641372183) (lf 3342667)) (node (lf 100615582834823) (lf 7084382990303170461848) (lf 1153045214564843680) (lf 138548666662936)) (node (lf 53328528793625) (lf 140200551833775) (lf 1728691) (lf 123158724870216))) (node (node (lf 10134610055) (lf 8560081976655523119240) (lf 15906480325) (lf 3522841)) (node (lf 14161240211) (lf 101716973740181) (lf 14967070875) (lf 3539297)) (node (lf 1261021641035644936) (lf 35738221977645) (lf 61029808136231) (lf 98966650126366)) (node (lf 106113677910173) (lf 141300197728433) (lf 17114816731) (lf 1884262))) (node (node (lf 40134926016521) (lf 15906218149) (lf 16040845519) (lf 3244331)) (node (lf 99516339658901) (lf 170427993604118) (lf 69825364451415) (lf 3219847)) (node (lf 120409073885339) (lf 139101174472877) (lf 57731273269289) (lf 1376296)) (node (lf 123708011454617) (lf 13758931077) (lf 1720444884026638398) (lf 123708011454617))) (node (node (lf 110512261243017) (lf 16040583343) (lf 123709085556881) (lf 3506497)) (node (lf 47830836387863) (lf 106115288719529) (lf 140202699612319) (lf 1179664)) (node (lf 122606352326807) (lf 69823350956063) (lf 138554371571884) (lf 117659958689846)) (node (lf 1368103) (lf 127007486173319) (lf 141304358772929) (lf 1368103)))) (node (node (node (lf 11074084997) (lf 1035923583082487942) (lf 181425459019852) (lf 3482023)) (node (lf 7674566190327676371080) (lf 864788446778294416) (lf 1540282755446259734) (lf 3424599)) (node (lf 118208171532435) (lf 1531963) (lf 15906660549) (lf 98966515908636)) (node (lf 18143888220177) (lf 9371810785588751548590) (lf 1024053) (lf 138551887888456))) (node (node (lf 13355901063) (lf 163831125229612) (lf 5436465223) (lf 3490079)) (node (lf 29138736029715) (lf 103916265447589) (lf 68725987057741) (lf 3211631)) (node (lf 101715631349911) (lf 68723839311917) (lf 13208364209916567142438) (lf 117658348077086)) (node (lf 123705863954585) (lf 9445602264933595545760) (lf 141304224768237) (lf 2031736))) (node (node (lf 92918464454791) (lf 1433647) (lf 1712209) (lf 3211569)) (node (lf 12147957909) (lf 105015777091751) (lf 105785658223678075989245982) (lf 3441023)) (node (lf 981871590655615122) (lf 139100905971869) (lf 15638257833) (lf 100067638165556)) (node (lf 29140078370853) (lf 56630687899719) (lf 140204578824415) (lf 29140078370853))) (node (node (lf 95118293082253) (lf 35737416622121) (lf 1761491) (lf 3342661)) (node (lf 47830836371475) (lf 136901614297257) (lf 140202699514015) (lf 85772107743256)) (node (lf 7010483411371519295630) (lf 106115691405471) (lf 1648378493358686254) (lf 136351656640566)) (node (lf 56628540203047) (lf 1035945575865442438) (lf 141303956119745) (lf 56628540203047)))) (node (node (node (lf 13221666949) (lf 57727649128487) (lf 14631420108) (lf 3211529)) (node (lf 1543675923) (lf 12550856883) (lf 122060220809366) (lf 3277149)) (node (lf 118209782210711) (lf 12819325083) (lf 15906414757) (lf 117658213859356)) (node (lf 53328528777233) (lf 1441187619047702576) (lf 17181909224) (lf 136353804124246))) (node (node (lf 22541666164743) (lf 12483674284) (lf 7449862223) (lf 3309863)) (node (lf 10182836931262867980292) (lf 846777897163571348) (lf 1826911) (lf 3309941)) (node (lf 720660063086346376) (lf 139101174472891) (lf 1071984270166999238) (lf 136350046027806)) (node (lf 88521223381137) (lf 1613893) (lf 1153060609606910140) (lf 139654620758136))) (node (node (lf 110512261111943) (lf 7449468967) (lf 53331750363153) (lf 3359031)) (node (lf 12147925125) (lf 855785096552530070) (lf 123710025162959) (lf 85771570872336)) (node (lf 85837127663781805736280084) (lf 1564735) (lf 16712016041) (lf 123157382692916)) (node (lf 11611218085) (lf 12027736546106405347334) (lf 1153061709118423230) (lf 11611218085))) (node (node (lf 918828891648401540) (lf 11215841098488869093392) (lf 14430134419) (lf 3424585)) (node (lf 47832446984199) (lf 136902151184565) (lf 1843297) (lf 100065759117336)) (node (lf 8191210140627843072142) (lf 140200686117047) (lf 140203773255855) (lf 117660629778496)) (node (lf 10847144912193109417990) (lf 12101532530700077023300) (lf 1157564758855778496) (lf 10847144912193109417990))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f0e0c383690741 0x2a3e2c3d70921 0x1f2602a87c780c2 0x1f2e31486c70d51) (w 0xd4c16247cd8a06 0xb7a3e7c0d903ce 0x78416247d18532 0xdcc2e647d381b2)) (q (w 0xde41c1823e8fab 0x187434a849686f3 0x13243ebc1310c4a 0x1f6e17e82be8fb3) (w 0x13c424e47dd8692 0x1f8636a86948fbf 0x1a6430b86b30a69 0x153c0fa84970c2f))) (q (q (w 0x1b5432f47e387ae 0xb343f3c6250fcb 0x1f523f5c12d0fd3 0x16342a047ed899a) (w 0x12040f182c28fdf 0x21c04c47f18b1e 0x176a3f9c41f0102 0x2940aa47f58b0e)) (q (w 0xc6c0ad40a582c2 0x18920aac16502d6 0x586249815b8fc2 0x1a5c30a86d70b99) (w 0x139c26e841e8c2b 0x1fe6064800a8fef 0x1fee2418485003e 0x16f43fec5870909)))) (q (q (q (w 0x200607e82cc8fff 0x127a401c5a90b79 0x1b543694805821a 0x2026084800a900f) (w 0x1854249480b8206 0x37c1e48486901b 0xa8414f8158901f 0x204e2f288029023)) (q (w 0x1e0240ac3030b49 0x1e2240bc5f30be2 0x1eae40b87ab0bee 0x205e18082fd0e91) (w 0xdde1bb8381047d 0x18ca40cc1b50289 0x17a42e046338da2 0x35c242481b8b52))) (q (q (w 0x1cfc0de8786903b 0x17943c4481f8f52 0x17cc3c548218bda 0x1a1a3e0c8210f82) (w 0x16a42e048238d9e 0x209e1a5881a904b 0x1a9a414c70f0e22 0x20b6369882b8daa)) (q (w 0xd542e0482f8a0a 0x167a418c5e70b52 0x1b1c32e48338bca 0x1efc2f487868cbb) (w 0xb7a3e0c7c10f7a 0x158429048358722 0x1d2417a876a906f 0xbc418387469073))))) (q (q (q (q (w 0x20ac34a48399072 0x150a41dc4911057 0x1ab4355483d8412 0x141441fc66f0d57) (w 0x210e1e184829083 0x128a422c5a90b7d 0xdac2e6484787d2 0x212e36a86689093)) (q (w 0x19a2426c5e71049 0x6ac0bb484f8fca 0x214e06b871690a3 0x122a42ac289047d) (w 0x6ac0bc48578786 0x216e06b875a90b3 0x1d1242ec0d70ec9 0x205e40b8759060e))) (q (q (w 0x1d8a42fc0d70ed1 0x1a94346486181ae 0x218e11b84170ca2 0x2a432c29d057d) (w 0x77416248678196 0x21ae1a585c090d3 0x194e11b86130ca5 0xb8a436c4770909)) (q (w 0x21c61be886f840e 0xd2c0ee83790769 0x21d61ab85c090e7 0x201243bc5ad047d) (w 0x344429480589ea 0x1c5417a871890a7 0x21ee122823e90f3 0x21d243ec6d10cb5)))) (q (q (q (w 0x804171487f8b52 0xe261c4823e9103 0x1222369c84b0da5 0xf1c161884b8b1e) (w 0x17942d0488383c6 0x19b436386c4910b 0x1ac636a86b08d8b 0x124a328c651046d)) (q (w 0x1a9c443c61d0d2a 0x222e42783a09113 0xb3a446c3d10015 0x219a447c61d0cbe) (w 0xf3420f489181be 0x225600e848a9127 0x121423c8857083d 0xf1c24348579122))) (q (q (w 0x354062800a912f 0x115c01e84149133 0x227623b849e9137 0x1f2244fc8990909) (w 0x213c16447c98292 0x227e23b889e8593 0x228637e82ed0dfd 0x228417c83050ead)) (q (w 0x228e2cb870e9143 0xb2a452c3cd0905 0x30400548a786d6 0x222c16548a9819a) (w 0x19b2456c36b1157 0x13e2321c6430d8e 0x5fc0bb8449095e 0x13e61e38524895f)))))) (q (q (q (q (q (w 0x11ec24580db0015 0x68445648af8ff6 0x28c00548b18662 0x121424f801f1167) (w 0x65437c48b58906 0x228e45186fc916f 0x124245cc3bf07fd 0xb2c33286190d36)) (q (w 0x1a5a30cc36b098e 0x22ee36b86978d8e 0x22f60ca836f0745 0x187445fc6950921) (w 0x1aa4363867e9183 0x1aa628284050cff 0x1982461c5a90bb5 0xb2c462c6d70d8e))) (q (q (w 0x3f437c48c78b9a 0x232e02786dc9193 0x15ba45fc4c7117d 0x23362908525049e) (w 0xb02467c355047d 0xd0c467484b9096 0x234614c82c0919f 0x12ca469c4c70921)) (q (w 0x159c29048d5829a 0x23661b583a291af 0xd161a28359047d 0x1334282882d0b99) (w 0xc7c1cb435986de 0x18421cbc17f02f2 0xa7405846118c26 0xe1c125823e8c27)))) (q (q (q (w 0xa643e882c1057e 0x1a6e356869a91b7 0x31c43248dd8cca 0x237e1af85cc90cb) (w 0x1f42470c29f047d 0x238e37f86fd1142 0xe82472c5ab0b21 0x140a473c503107e)) (q (w 0x14e42cf483b9076 0x23ae2d8823e91d3 0x125c476c8dd059d 0x3bc3ec48ef81ea) (w 0x1a0e35686828fb3 0x23c611284050c8e 0x18ba477c8ef0ed5 0x23ce099862f8c36))) (q (q (w 0xef41dd834d06ed 0x38c09848f5835e 0x182c304800291ef 0x99c13083b48c13) (w 0x1f363e681328c17 0x4c247cc14b02f5 0x38c09648fb8096 0x238647082de91fb)) (q (w 0xa6415e48ff841e 0x192630d86489203 0x8fa30dc61b0ccd 0x7a44804667840a) (w 0x241617688d09207 0x100a327c64f046d 0x1a2420b490780a2 0x242619d823e8d13))))) (q (q (q (q (w 0xd061a98341047d 0x1ee2485c0510e9d 0x243e3dd890d8bca 0x24462d784ef11a9) (w 0x196e32d86d10c4d 0xafa039c01700e5 0x1af434046d18496 0x229a489c62b0d03)) (q (w 0xbb448049158cbe 0x24663e58506922f 0x148a48dc2ed0fa1 0x3b4168491d8ad2) (w 0x69c0cd871a923f 0x1f9e3f381309243 0x180e30286030005 0x1912302c37d0765))) (q (q (w 0x66c28146458d7a 0x249647684949247 0x1f62493c0f10261 0x53420f4929831e) (w 0x18a636386289257 0x24be096892d8cda 0x1772498c36905a1 0x3d43ba49338b52)) (q (w 0x24de0778730926b 0x1c9249cc0470265 0x131c3ce493b8176 0x24fe0598484927b) (w 0x24f401c84771169 0x22743ce48b5897e 0x24f629c85a505b6 0x5aa45fc61d117d)))) (q (q (q (w 0x1bbc1a28077035a 0x2cc05d845f0e4a 0x189435381330a0a 0x69c3ec873d117e) (w 0x2ec479869c9283 0x8fc0a5872511a6 0x1f6439e81811282 0x1e4c3b18051034e)) (q (w 0x1134224874f0f0a 0x6061e9848d07e6 0x16ac3ecc8a5083d 0x1e74224849b0b22) (w 0x14ec01c8181127a 0x1c2c47488b50be6 0xb5c16d820f0412 0x60629c85a505aa))) (q (q (w 0x2cc099889b0a09 0x1894457848b1242 0x22fc1e385f30d4e 0xf4c0c083e70f3a) (w 0x23a445a85390072 0xcc43b141818e16 0x245430e86690742 0x1c94490877506d6)) (q (w 0x17cc3c281ef0be6 0x1fec23b879c85af 0x1dd216bc03905ae 0xb5c477849b8c32) (w 0x60445a81ef07a6 0x243c38588e90be6 0x215a0c0c8e90b6a 0x223216bc03907c6))))))) (q (q (q (q (q (q (w 0x2244242848b08f6 0x6060c0803910af 0x854446c2ed0b49 0x205629c88149137) (w 0x178a452c5390b49 0x186422487550ffa 0x21b41e9874d07e6 0x8543a3874904ce)) (q (w 0xb5c45282ed05fe 0xe4448853d03de 0xf44292453d902a 0x11ec457c00b114b) (w 0xab415b87fd0b22 0xe4448853b0a72 0xb0414e88ae855b 0x7ac00548b59122))) (q (q (w 0x22d4158859108f6 0xe429c853b055a 0x14ee34a84948563 0x4c434ac0510f25) (w 0x3d429d861d0c4a 0x17b43c2879d034e 0xab42d082b10b66 0x604385853907a6)) (q (w 0xfcc20e823d0a7a 0x83c3ba803905ae 0x169417f835c855b 0xe415684770ff6) (w 0x8f411c81810a72 0xac6010800a855b 0x122c2c7847b0586 0xab401c8891090a)))) (q (q (q (w 0x14e401c88151136 0xb5e1c885e2855b 0x1ee229dc0bd0265 0x6060c0853d8b2e) (w 0x22aa30ec14902cd 0x20ac28243338666 0x244c09847fb892e 0x20ae1e8848a902b)) (q (w 0x122244dc4cd0b99 0x131c3aa48ab8166 0xa842c8474d8e9a 0x52405848b588f6) (w 0x6043b148bf8192 0x227c3ae4181855a 0x1d642f287690c32 0x2284182830b0ece))) (q (q (w 0xf4c0f785a50b3e 0x60409385390072 0x27403c8472855b 0x25a3b3c1bf012a) (w 0xbe42d248a180c2 0x23ce0c0853911df 0x190632f86d50c81 0x227e0c08039113d)) (q (w 0x7bc1e9849b0f39 0x121224dc89f11e6 0x17cc3c2489f88f6 0x126e29c849b0b3e) (w 0x14e424d890f0b3d 0x24560a681668937 0x4fa49ec30b0b49 0x1f2608681770f92))))) (q (q (q (q (w 0x6540d487410de6 0x141421c85769283 0x1f243a084cd0b9e 0x8dc32686cf0d6e) (w 0x9f413c83290de6 0x22a44a083a3115a 0x18643d0836b0072 0x1b54353866907a6)) (q (w 0x198436386d70cbe 0x1bca326c1ef114e 0x60c0df83a304fa 0x99c45887290c9a) (w 0x8543a9825704d2 0x1b542d28669061a 0x1e241b588a70cbe 0x1de401c81ef127a))) (q (q (w 0x60429c852b121e 0x167c479849b055a 0x1642156c5970a72 0x1a8a190c3230642) (w 0xc8e26b84171046 0x51a24dc0751141 0x237424a44d780de 0xc142d242d385a6)) (q (w 0x197e18287628c9b 0x24220c0c2ad0302 0x6042d242ad868e 0xb241d141818a72) (w 0x14e649783a48593 0x1e9a330c477090d 0x23a43dd86a38bd6 0xdbc2e646b78302)))) (q (q (q (w 0x1f9c48f46c789aa 0xa1c15646d581da 0xde23a9c3bb076e 0xd2c2df83b70ad2) (w 0x22404e47798b52 0x208e2fb85a28f93 0x22862a985150a85 0x1e00380050245)) (q (w 0x8fa454c07702d5 0x11fc25048b18af6 0x11dc25048dd8232 0x23ce08c800a91d3) (w 0x1ba2484c47902b1 0x8fa48fc0510096 0x177a19ec33d069a 0x15742d2434d89d2))) (q (q (w 0xdc01c82e0925f 0x25062258582927b 0x5124a1c5150a81 0x5c16049458056) (w 0x1f524a3c0d3028e 0x35c16047d589aa 0x252e23585129293 0x85a359c6bd0d65)) (q (w 0xb7416f8261021e 0x253600c84868d7b 0xafa4a7c5530b49 0x9841dd495181ae) (w 0x2556044827292a7 0x1b0a4abc20f05b9 0x8fa4acc4930fc2 0x52c192495b86ea)))))) (q (q (q (q (q (w 0x257e0a5816692bb 0x1e4a4a2c0351289 0x21ea4b0c79d07ae 0xb42a1487b84c6) (w 0xb1414d887a92c7 0x121a4b2c3bd057e 0x163415e496781ae 0x25ae2c682c092d3)) (q (w 0x144a4b6c2650bb9 0x10c4040496f8856 0x1846308800292e3 0xb724b9c4e10945) (w 0xb824a9c37b12a6 0xf5c16949758426 0x1dd407e873c85a7 0x25e6044817e92ef))) (q (q (w 0xe221ccc3190731 0x7ac1604389871e 0x25f613582dc92f7 0x25fe2d4838f0bba) (w 0xa643e8826705c1 0x1b4e36985ce9303 0xe663e889810731 0x178a368c6d10581)) (q (w 0x1bba4c1c35f0ae2 0x19cc338498584fa 0x19ce13082e28ce3 0x5aa4c3c3890fa1) (w 0x22ec24949898036 0xe6245dc4d50d8e 0xa6415f898111b6 0x262e12785c48733)))) (q (q (q (w 0x233a4c6c08b08a9 0x2524c7c29912fe 0xb724c8c02b0062 0xcfc11f4993806a) (w 0x9944994995869e 0x19cc1dd4997932a 0x14642de467386f6 0x1ecc19c87229333)) (q (w 0x1e5c19c871c8f67 0x266e2a887928f2f 0x267614c810b1069 0x23ac11f838b0bbd) (w 0xd2c4b283b6933f 0xa6414e812492cb 0x2676175899c9343 0x21c23eec0cf0fb9))) (q (q (w 0x6fc24d48718236 0x208e17f88228937 0x236a1d7c3af132d 0x183c00148db9302) (w 0x181e30380028c1f 0x8da001c60d0005 0x1a1420b42378c96 0x192e34384168c1b)) (q (w 0x105a342c68b082d 0x1a3c20b46878d1a 0x166635f8598882f 0x18da316c6ad0c59) (w 0x1b3411b46378d5a 0x1836366860c846f 0x192a303c6cf0c0d 0x1b0431e464b8d9e))))) (q (q (q (q (w 0x19d636086748c7b 0xa33cc6c10cf1 0x1aec34240038d76 0x19ee352867a8d0b) (w 0x183a345c6a50d41 0x1a94343460f8d4a 0x1a3617788708d0f 0xd62347c8ff05c5)) (q (w 0xe9c1d74359832a 0xebe17d8872874f 0x1fca350c5e90ef1 0xf2400546a5800a) (w 0x43c082800a8d5b 0x1afe1b488008d77 0x1b6c360c61b0599 0x3f41b987d50d9b))) (q (q (w 0x136c272841e8d9f 0x1f5612985c08ef3 0x1fce0f1829d0581 0xe82400c38905bd) (w 0xf5c3b048718d8a 0xda43bd48738eb6 0x78416048ff86de 0x2a4d1c299132f)) (q (w 0x269e40e89a588f6 0x26541d383830775 0xa1c146895a874f 0xeea4adc3bd076e) (w 0x265414389a986f6 0xe9c1db49ab92b6 0x26b64c882e0874f 0x16142a385710b95)))) (q (q (q (w 0x26c607184a0935f 0x21da4d9c01d0579 0x9262e285c10492 0x8fa43bc5a90bbd) (w 0x1822146c28d050e 0x130c2e649b581ce 0x26e62c384a0936f 0x25724ddc0b90265)) (q (w 0x11f446a49bd8536 0x2c24dfc5ab09da 0x188a058c47f022e 0x140a080c1010006) (w 0x39c1664623905a 0x27061be82de905b 0x1cc24e1c4c30a05 0x1d0a4e2c77b070a))) (q (q (w 0x27164e2837d06fe 0x17024e3c2e71201 0xe1443b49c98b5a 0xe00186209397) (w 0x11dc310c0dd0909 0x270e25a89c2939b 0x1f7a4e7c1f50a69 0x2d430749d187c2)) (q (w 0x27562f4887693a7 0x275e04180770129 0x26d24ecc2e705bd 0x17a44e549b581e2) (w 0x276e07682cc9397 0x4c2423c11d108d 0x201c2e6421d843a 0x277e27984a293bb)))))))) (q (q (q (q (q (q (q (w 0x172a479c12111e5 0x173a4f0c25b04ba 0xc4a12dc25b04ba 0x278e16282c30532) (w 0x11844f2c60d0d21 0xa6417382be93cf 0x25561c6895493d3 0x2fa4f5c39110ed)) (q (w 0x13d43c540038006 0x7544f140bf8e66 0x10ec21f853093db 0xd2c1a487288877) (w 0x27be1a589e8887f 0xb0a4f8c62f0d95 0x116434449f3919e 0xb9c1a5890093eb))) (q (q (w 0x1a7c05a84bc93ef 0x27e634486850c12 0x27ee16185890b81 0xd942e649fd8696) (w 0x1eec2f4878493ff 0x1672501c7b91403 0x14420249f193e2 0x141421c85c8940b)) (q (w 0xd941d04a078996 0x276614c89d89413 0x249a04fc09f0005 0x3c1114927807e) (w 0x28364f8812c9417 0xb92507c6830d91 0x3742444a118426 0x1b142ce4a1388ee)))) (q (q (q (w 0xcb450446c5874a 0x9dc13c86509413 0x141433f8406942b 0x27764ee86688cff) (w 0x190e1d186430449 0x225a50bc8f3093d 0x19c41d04a198196 0x287623b84a49437)) (q (w 0x212250fc9dd0741 0x24b40994a21900e 0x1b4e36983a29447 0x120a512c7e50599) (w 0x3744f44a278b0e 0x7d41114a298692 0x28b63f481309457 0x17223f3c7e705a1))) (q (q (w 0x23143f64a2f8ae2 0x188e31185cc8fdb 0xb32462c3bf0805 0x130c3434a3186d6) (w 0x130c3444a338996 0x186c1654a358996 0x28e6059886c946f 0x1b524d8c3d31361)) (q (w 0x20fc28146d586d2 0x28ee25d8502907f 0x129251ec5890581 0x141251fc0e307a6) (w 0x290609987cb8f96 0x107a521c3f10941 0x289433443e187c2 0x203e23b880e948b))))) (q (q (q (q (w 0x852512c36b1449 0x291e2a1853f04d6 0x121a4eec9dd0745 0x26cc15f4a498196) (w 0x292e13785809367 0x2a526c8771186 0xe344ab4a4f88fe 0x3741a082be94a3)) (q (w 0x13341b786d294a7 0x295e076873694ab 0x160a52cc5f30b45 0xda41664a5b888a) (w 0x10ec2824a5d81da 0x10e421b85308877 0x26a21dc43b0873 0xe9252fc09d0026))) (q (q (w 0x80416e427b84f6 0x298e275849c94c3 0x1502498c0ed1261 0x1ade2e3853f0d6e) (w 0x1412532c6ab0d91 0x1222533c1a508be 0x4c0404a698a3e 0x1442009c09b013a)) (q (w 0x17c42d14a6b88ca 0x29be2f585a294db 0x29c603280d3028d 0xe9a539c5f512c9) (w 0x163c4b343a786fe 0x251e4a3801912cf 0x168a4b1c02b12c5 0xac0a14a758bda)))) (q (q (q (w 0x22242814a7785c2 0x29e6089849e9113 0x24ca1d3c5e9074d 0x1840a34a7b8bd2) (w 0x29fe02e800a94fb 0x128424f844907e9 0x2a0e08481449503 0x51a542c0550366)) (q (w 0x170a543c1410052 0x11e42444a898ad2 0x14fc0c085409517 0x65426485048303) (w 0x154c28a8520951b 0x2241308094951f 0x25f6137897c9523 0x454549c11b0015))) (q (q (w 0x2a5e1e3848a952b 0x246a54cc2131141 0x17024c9c2991326 0x2a6e2d485e5131e) (w 0x206a54ec035042d 0xd40054a9f86a2 0x2a8616f82dd0146 0x2a8e2a985150301)) (q (w 0x1682552c0f50925 0x3cc3084aa78aa6 0x105c2498aa981d2 0x71414683bc9557) (w 0x2abe23b8482955b 0x120a558c5ed0bbd 0x98410b4ab3878e 0x26ae0e889aa956b)))))) (q (q (q (q (q (w 0x25ea481c3531205 0x4844744ab781b2 0x5bc0b981649573 0x2aee07a849482e7) (w 0x121255ec5150b21 0xac200fc483003e 0x2afe16282bf053a 0x4b2560c0bb0259)) (q (w 0x2afc2444ac3834e 0x131c1b58614958b 0x1b06360869c958f 0x3f426481891111) (w 0x36c1e4848a9593 0x2b362d485e29597 0xf8e2bc83e30a7d 0xb12567c09102fd))) (q (q (w 0x2b4e1808ad183c6 0x201236cc6d90b99 0x283c201480588ee 0x2b5627285e0941f) (w 0x171256bc24f03d9 0xd442e04ad986a2 0x2b7653485c495b7 0x1782567c4e7159d)) (q (w 0x1f8455d4adf89d2 0xd3c2df4ae18d86 0x7a2dfc5690b52 0x3544154ae388ee) (w 0x1446234851095cb 0x2b9e184855f0b4d 0x4b2574c55d0b3d 0x1124250415b82b6)))) (q (q (q (w 0x56c24c4aeb893e 0x2bb617f82be82b7 0x2bbe0d980690279 0x167a578c5e510ed) (w 0x29141d04af38ab2 0x2bd613e83a2948b 0x167a57bc5eb0b3d 0x3d424c4af98aa6)) (q (w 0x276e1b989da8933 0x127a57dc4770939 0x11dc57ec49d006e 0x844227858295ff) (w 0x1292580c5430a7e 0x2c042514b03823a 0xfc42a1803512e6 0x2c162b581ec92e7))) (q (q (w 0x1ffc24585190b3d 0x2c260268130960f 0x292e2ed8a4b0bbd 0x1692585c4c71091) (w 0x22ac5614b0d8abe 0x2c3e1e386609157 0x1b62588c4771085 0x12120b6c16d0c6e)) (q (w 0x1b6623b863781a2 0x1712589c3770765 0x73c286496f92de 0x6641d04b158bea) (w 0xda40c683a0962f 0x2c6e06b8a969633 0x149258ec47b112d 0x17d44354b1f8a2a))))) (q (q (q (q (w 0x136c2d784b29643 0x110c22285e09647 0x120c2c385bc964b 0x2ca6214842b164f) (w 0x15ba595c3050b45 0x11f457e4b2d84a6 0x2cc62ad85a4965f 0x172a599c4771565)) (q (w 0x20bc2e74b3586d6 0x18660fa8618905f 0xe8259bc3310d89 0x112c2ed4b398342) (w 0x2cf626485029677 0x59a59fc3f50939 0x21b25a0c1c1019e 0x11f424f4b4381ae))) (q (q (w 0x2d1e089889c968b 0x162c2928ad70a41 0x2c760628b1c95af 0x43c5a4c05d0289) (w 0x29de0878a769697 0x200a5a6c5e50b45 0x8241704b4f8bce 0x2d4e06b89ee96a3)) (q (w 0xb025aac55d11dd 0x5125abc1e30186 0x9340f64b5980de 0x2d761c882e496b7) (w 0x23425afc2e9057d 0x26f25b0c2e903c6 0xfc4527438b8716 0x5924dec4a3093e)))) (q (q (q (w 0x9942c14a4f80f2 0x78c14d82bc96c7 0x2156141885496cb 0x1c6a5b3c02103d9) (w 0x97c0fd4b6986ae 0x20f20fdc5310a6a 0x119c4c6483d8a2a 0x6a40ca86e0931b)) (q (w 0x22de0d388b696d7 0x2db623d80cb0c25 0xe1c4678a89047d 0xc7c0ac4a89871a) (w 0x1194235841e863f 0x152e2a587ae96df 0xb325b8c3891265 0x2dd63f28b7381ea))) (q (q (w 0x94c5bbc319047d 0x1d8a5bcc5c10b7a 0x2dee46783451276 0x13e25bec1851581) (w 0x11f45314b7f8a92 0xc7e18f817894c7 0x20f25c0c56b0a4d 0x114c2c0483d8aae)) (q (w 0x131c2494b8384e2 0x2e1e40386c6970b 0x168a5c4c4570131 0xf5c4944b8b85da) (w 0x37c4cb492980a2 0x2e360f189f6932f 0x22ea5c7c2630459 0xa644cb48bb81de))))))) (q (q (q (q (q (q (w 0x12fc2494b9185d2 0x250e10789429727 0x4ca33cc6790d71 0x35c4b2404b8096) (w 0x190632088a692cb 0x198e33186b30a65 0x24725cac58f0581 0x35c5774b9783d2)) (q (w 0x2e6e17f85a49733 0x2c4a50cc47b1431 0xcec5b24b13836a 0x112c1f9433b85f6) (w 0x14825cfc541173b 0xbdc2d24ba18856 0x2e9617c8a6c9747 0x167a5d3c5f10b3d))) (q (q (w 0x2b1c5c24ba98be6 0x29625d6c0f51757 0xa143e44baf85e6 0x2ec622185128f93) (w 0x25725d9c4250979 0xdfc53d495d853e 0x2ede0718492976b 0x264a5dcc30b14b1)) (q (w 0x17a42df499385da 0x268e17489a28b7f 0x293a5a0c3491681 0xc045ab4a4f838e) (w 0x2dfe5bf899a96af 0x2a6a1d7c5e9075d 0x65452a4a9b85da 0x26ae2fa89aa94ab)))) (q (q (q (w 0xa5614a8239052d 0x209214bc29d16ad 0x2e44e94b578bca 0x27ec2c38a6893a7) (w 0x21d24fdc5c10b8a 0x1c0a43ac0dd0ffa 0x230a465c91f1196 0x10bc2e24bbb8bce)) (q (w 0x2efe2388512977b 0x2f061eb80e90929 0x1b0a12ec25d0a65 0x3d409745339182) (w 0x2f0e07484929183 0x12125e2c3d70929 0x9040ed4bc79122 0x29f60698a7c83b7))) (q (q (w 0x2f2608380c30281 0x7a5e5c1cf028d 0x1e8a4cbc9970b1e 0x1d0a5e6c4cd0992) (w 0x1d0e5e68737098e 0x178a5e6c5d10b21 0x3f42494bcf8af6 0x2f4e26a849297a3)) (q (w 0x164c3d44bd581fa 0x2f662c7848497af 0x78c17e80d70582 0x22c6458854697b7) (w 0x14325eec45f0f25 0xa645af4bb19762 0x9ee0d1827a96bf 0x59c136825116ed))))) (q (q (q (q (w 0x9b60bd885902ca 0x128a3f9c0cb0fe5 0xb4242cc0350072 0x17225bbc37301fa) (w 0x3bc5e94bdf899e 0x3bc268849297a7 0x23fe47f861489a3 0x107a33ec67d07bd)) (q (w 0x2f8e2378be188d2 0x12225f2c5e713d5 0x6340984be78b16 0x10942814be981de) (w 0x157c5d14beb8a0a 0x2fbe36c872497db 0x1a7a44dc36f1135 0x1a7e5d986858d0a))) (q (q (w 0xf642bb86090d71 0x1ae63e288d3087a 0x15025d1c55b1745 0x2ece28a82090aae) (w 0x226c50dca1b0db5 0x285244dc19506de 0x2fc61d083a506c2 0x5aa51dc1a11475)) (q (w 0x26025f9c25504a6 0x2bc4844bf585d6 0x242617e8a70815f 0x2fde11c823d06b5) (w 0x150a5fcc2e91201 0x1a225fdc20b07e2 0x25ea5fec4c50982 0x178a5ffc0d305d6)))) (q (q (q (w 0x213c3e14c018712 0xf2406a848a8f87 0x122c00a840c9807 0x37c24440158792) (w 0xafc55f8966980b 0x151a55fc0d7150e 0xfc45814c07927a 0x51405181469607)) (q (w 0x302e0fa82ca9813 0x303657f8477167d 0x2a7616e8a9d05bd 0x19f2607c62d16f9) (w 0x2d9c290467d8c22 0x33409e4b678a46 0x30461e88526819b 0x125a07cc0f90925))) (q (q (w 0x1b2a563c4c7158e 0xcbc3294a37946e 0x1f843e24c138652 0x186c0fa88a6982b) (w 0xcdc4314c178d96 0x764113432d865a 0xd7c07182e49833 0x307617c85a29837)) (q (w 0x1f5a60fc1a70745 0xfd2610c18d01de 0x222c5b94c238072 0xdac36685ce9117) (w 0x2f12612c4c701ea 0x14bc4634c278fc2 0xdac61284c7158e 0x20fc1d24ac781ea)))))) (q (q (q (q (q (w 0x25164a28216907f 0xfd2511ca230749 0x440014c258066 0x30ae00e81ec9853) (w 0x172224cc4c70931 0x1242616c4cb0ae6 0x2852617c3d7099e 0x27942314c318c1e)) (q (w 0xa8408a88be93cb 0x109c28348bf88f6 0x195a619c45b080e 0x9fc02380410c0e) (w 0x30d621b84908caf 0x124261bc051080d 0xba43e84c3987a6 0x47c271889c9877))) (q (q (w 0x25664ac859c89c7 0xb3a491c4bb1245 0xe82012c0f5004a 0xd943284c3d86be) (w 0x36c4154c3f86da 0x33603180cc9057 0x2bd2438c8710b39 0x3cc0974af58352)) (q (w 0xcd461f4c41807e 0x2f962748be49887 0x2aa430883dd0929 0xc4134821687bb) (w 0x6c45ae839102fe 0x1cac5ae8712988b 0x13a46224c478e32 0x124421e85c8988b)))) (q (q (q (w 0x2da61a58b688b93 0x88c113825903fd 0x312614c8b5c83ff 0x892625c3571099) (w 0xb420edc22303b6 0x1c3a626c5cb0a5e 0x1c1c38886f71896 0x2f943cc4c4b8dfa)) (q (w 0xb82627c76d0e6a 0x17d41de4c5185d6 0x267439e4c538696 0x20a437e4c558eea) (w 0x315e10985429053 0x8fa46fc8df05bd 0xb7c62cc37506f6 0x282e0068a0a98b7))) (q (q (w 0x3e006800f044d 0xaaa62ec29918a1 0x1bfa62fc1d7065e 0x1daa630c6fd13de) (w 0x1e22631c71906a2 0xb124f9c75913e6 0xe2443b4c6585fa 0x16a42de87750ad2)) (q (w 0x31a6018821698cf 0x2d6a635c9eb0e79 0x27525adc5270036 0x17d43d64c6d86fe) (w 0x17a42f3878098df 0x31c4637878a98e3 0x1dac16b873298df 0x177a638c5a90bd2))))) (q (q (q (q (w 0x1aec4c34c7386fe 0x31d614c897b0da2 0x1d5c3ac85a918e5 0x1da43ac85e90ed2) (w 0x31e62bd8bba98ef 0x1da263dc56903d9 0x272e39787591396 0x2c4a63ec1030015)) (q (w 0x6c126807f051a 0x2d040b582c50296 0x2f1203fc2fd087e 0x46c171443f81c6) (w 0x1c4c4ce872a9683 0x17bc3d34c7f8e32 0x320607181408bdf 0x320e1bb88550765))) (q (q (w 0xafc1d7829b10a9 0x21521d7c34b058a 0x2152629cc530676 0xdd61de83b706ea) (w 0xcfc4ca88551351 0xc7c0bf437586ea 0x2c7a047c109011e 0xcbc328431f8aae)) (q (w 0x68c36f49a98652 0x32165c1817e963f 0x2f3a643c3930bc1 0x6cc36f4bcf8726) (w 0x6fc3704c898356 0xc7a644cc890e26 0xe245304c8b83c6 0xe241a0886894c3)))) (q (q (q (w 0x81c6284c8d871e 0x21be087886e98a3 0x1dc647c14b047d 0x32461a2816b02ce) (w 0x324e0d881c90e65 0x8fa64ac1e317f1 0x2b4264bc38d070e 0x20a43804ad186ae)) (q (w 0x24cc22784fa9933 0x13dc20f44fb90ee 0x2244284c9b89de 0x59c13683450baa) (w 0x92c2e248518356 0x9b60a4826c8497 0x2a64ec8cf0b81 0x1bdc64fc0c701b2))) (q (q (w 0x101e22b84069943 0x2a628c29918a1 0x328e02d8063052e 0x8fa5a8c29916a1) (w 0x1c3a4afc34512be 0x320a630c70118c2 0xa240a5c1670296 0x45400543b38766)) (q (w 0xe3454a82e29907 0x268c5af88cf0402 0x2d061038b409347 0xcec2b088550469) (w 0x42409e4ca583c6 0x40c1364ca780b6 0x2d04641888084db 0x20f44a08bb29907))))))))) (q (q (q (q (q (q (q (q (w 0x325c47c823e9953 0x32ae0db814091f3 0x2e7c2a14cad8216 0x25042a04b9f8ab6) (w 0x1b4462d8398995f 0x2e0c0be4c5b8532 0x32ce2ad85a09963 0x52a65ac1df1239)) (q (w 0xe2a0a5c34910d2 0x2aea1c5c23f11d6 0x3d409646178c2e 0x275e02b89d690d3) (w 0x8fa65bc569047d 0x73c6294cb9923a 0x2d944b48cb898a7 0x8c411a8261119e))) (q (q (w 0x78c03785610463 0x32e602d800a846b 0x32ee291842f0add 0x8fa118c1e30461) (w 0xafc162829b03ba 0x275e14589d6997b 0x168265fc18f1111 0xe145584cc18be6)) (q (w 0x32fe2648cbe9987 0x331638b83510eb1 0x178a663c5450f61 0x309c3124cc98afe) (w 0x332e2bc8bba984f 0x29be3d38a6f0f75 0x1512360c6c11789 0x24f40054ccd8ae2)))) (q (q (q (w 0xecc0b88166927b 0xece1c682e482e3 0x3332667c18d0259 0xa3c3024ccd87a6) (w 0x33461f985468c0b 0x334e2bd83931265 0x1efa422c5691089 0x335625f84d518da)) (q (w 0x1702667c0ef199d 0x28bc0c04cd7868a 0x23b64768492945f 0x249266cc2630491) (w 0x150429f81ef07a6 0x113c2298396924b 0x154c3b943978afa 0x33762df837899b7))) (q (q (w 0x16a42ee844f10ed 0x2e765ce8a4699bf 0x12a47dc1a511f5 0xcfc146404b834a) (w 0xdf40dc895b0776 0xb743058a9c99c3 0x233c422899e99c7 0x1602422c8770726)) (q (w 0x265440d499f84d6 0x16fc1bc8a7b0af6 0x148463d85248b7f 0xf2c0f585249037) (w 0xd601a854294f7 0x8b263dc57b0a81 0x78c65a88550cce 0xc7a19dc5150676))))) (q (q (q (q (w 0x19ca18fc3cb03ca 0x150a1e5c1b50216 0x316416e4caf995e 0x5dc26e881099cb) (w 0x198c167417782fe 0x196e32d82aa8cc7 0x204611f866718f5 0x8fa46bc3c511ad)) (q (w 0x326c4f5495d92ba 0x339e0cc872098f7 0x3332674c00503d9 0xf5c30c4ccd83de) (w 0x28be2c28a2e8c33 0x24ca5b8c57b16e1 0x139c28449338b02 0x42c0a24ceb88ca))) (q (q (w 0x13246354ced85f2 0x16b465b4c6b897e 0x15a464b895c99df 0x159c2de495d8b86) (w 0x33ce3438c3e99e3 0x33d62de858516cd 0x290267bc03f0261 0xd12520c1a700a2)) (q (w 0x27267cc5c119a6 0x33bc2e24cfb838e 0x24ca677c3450b82 0xc641ad493399be) (w 0xece10783b299fb 0x288e02881991445 0x92e2b4824b1239 0x250a67fc1bf0279)))) (q (q (q (w 0x321416b4d018af6 0x10ca642c3910216 0x159c1e2846d00f2 0x340e1f78542878b) (w 0x244046827119a1 0x9c614c8bfe811b 0x2d42437c2f510dd 0xbec1d74b5185d2)) (q (w 0x2ffe17f8cc0875f 0xe2a652c2fb1949 0xc1c629438b8682 0x8d6180823498a7) (w 0x23a1bac2ef06e9 0xba4646408f8012 0x52e17d814a991b 0xcea1cbc579072d))) (q (q (w 0x9a4046433b8aae 0x7de0fb825c811b 0x23fa12ec58911bd 0x6bc0b848df858e) (w 0x1fe0d5807e82e3 0xd5c06e8bd9057d 0x330617883a691ff 0x268a4ebc1ad13ad)) (q (w 0x107404749a385d2 0x9b6060826c811f 0xcea0a5c1af0295 0x3bc65f433b85f6) (w 0x237e2e388de997f 0x1fa1a2c34512b9 0x17c4579407f819e 0x21dc63c8b78819f)))))) (q (q (q (q (q (w 0x230602888c092bb 0x4ca63cc54f0f5d 0x29b2668c1a3009a 0x16241724d0585e6) (w 0xb3c29684949a0f 0x325c4bc88f89a13 0x15de33c857691f3 0x233a0f9c1f30cf9)) (q (w 0x19e6426883116e2 0x1892418c1990259 0x5340bd4979911e 0x6840d386f682f7) (w 0x4c401e840e9a17 0x13dc1c98cc8881f 0x31d61758c749993 0x14542a985790d6d))) (q (q (w 0x343e0d8850e9a1b 0x32f2169c1f505a5 0x15343a74d11919e 0x266e4cd874e9a27) (w 0x234c51b8ccd0b9d 0x1b0c40387e1098e 0x333626e850c946f 0xb7a51bc36b146d)) (q (w 0xfac0054d158b1a 0x54e0a984b29a2f 0x15c4172835f0b9d 0x38c2a185450b1a) (w 0x201c469849307a6 0x8fa68cc4c70fc2 0x17024e4c8cf1392 0x9bc6544d1b8b0a)))) (q (q (q (w 0x347626d841e9953 0x27241008b8f05b9 0xa640f185290b76 0x2e3e64a835505d2) (w 0x347e385806f0f25 0x14144e1843713cd 0x167c3ca4d2197d6 0x34960b0812c9a47)) (q (w 0x30fc1d04d2781d2 0x34ae5d387a69a53 0x17c46914d2d8f6e 0x2ca420f4d238f1e) (w 0x3334697c5131762 0x16a42f28cf89a63 0x206c00e8a9699f3 0x1454699c3c709f2))) (q (q (w 0x11646794d358aa6 0x2f7c52085cf17d6 0x1abc3128807098e 0x69c02881330c5e) (w 0xc5c13b886299e7 0xc9c11f84b51446 0x33bc2e0824b0e4a 0x29042818beb08b2)) (q (w 0x1eec2d48d0118d6 0x1abc62f8cf3121e 0x4cc313862f10fa 0x16d43c9877500a2) (w 0x15c40d385530a2a 0x154c6968d351546 0x290623c841e862f 0x1eda62fc4690a15))))) (q (q (q (q (w 0x1c2c3b1874f062e 0x227e064889e862f 0x272a635c37f19bd 0x272e25f84c70992) (w 0x1e9c3ba8d050f09 0x1d64682875e99e7 0xbcc3ba47578eae 0x154c3c285f30b42)) (q (w 0x17cc5534317862e 0x744c44aa785e6 0x15541e384f91036 0x225445249898a2a) (w 0xc5c3db4d0187a2 0xee41438248862f 0x976263825c8493 0x1544696c9f10265))) (q (q (w 0x1f544014d3580a2 0x16543ac47d58b52 0x34e62ca87629a6f 0xfec4694317862e) (w 0x34f62638a029a77 0x8fa69fc5950ed1 0x165437e4d41841e 0x1d406d816a9a87)) (q (w 0x351e045817e9a8b 0x352628a855509f1 0x22c0bf84430139 0x159c1e685269a97) (w 0xedc66c83bc9a9b 0x98e131823e99b3 0x1dd418b8ba30f6d 0x353e2ad8ba6862f)))) (q (q (q (w 0x32ce18485f31965 0x6644188c1b0741 0x14540f288a49837 0xc5e69c83169aa3) (w 0x1942654cca91765 0x2e12328c32b066a 0x13a44ae4d538fc2 0x3824aec5a90bce)) (q (w 0x122c2c3847b15b6 0x35561e385f51566 0x257a064c0c90c39 0x1514102820b0ff2) (w 0xf4c28a8cb51aa2 0x60c2e584950ae2 0x155c5d387270e7e 0x199430d869b0db6))) (q (q (w 0x28c4667883106d6 0xc5c07a812d1a72 0x18766a787868a8b 0x18722a2cd390a8a) (w 0x151431287e51462 0x151669c831701ea 0x172c2b885151249 0x186c3d486db0ab6)) (q (w 0x3d45188ac306d6 0x353e07a88868d37 0x2e7c01b8033095d 0x7bc28a88a106be) (w 0x1ccc24988ed0c2a 0x1e1c3c084c7031e 0x60c2e3848d0d36 0xce1fc80f5025a))))))) (q (q (q (q (q (q (w 0x1f845188b850f01 0x151401986250fca 0xce18b8d3901ea 0x2e9c39f895d0f7d) (w 0x151666784af8aae 0x18943f286bf095d 0x1eb2257c61d0a8a 0x1c843d4873919f2)) (q (w 0x3d466788311586 0x185669c87b68a8b 0x2bc63d68b9315e1 0x141c1ec84270801) (w 0x218c31e845b03fa 0x100626084c50c9e 0xcbc15582410749 0x9420084928557))) (q (q (w 0x3d4327863d03fa 0xb3c29581a70556 0x2dcc1b3836101ea 0x2dcc1af80f515e2) (w 0x1a0433786af0c2a 0x18bc43e87e50fc2 0x189c312862b0c5a 0xcc257821b0a8a)) (q (w 0xce3c283171a72 0x142c20a83c30fed 0x1e54378855708e2 0x33c691432f8e7e) (w 0x34e434d832f0ab6 0xf45618ccf0066 0x4b40d18183025e 0x1512067c31701ea)))) (q (q (q (w 0xc5c69c80cf095e 0x7f40138aba819f 0xaac197c64f0c7a 0x86c29587a9034e) (w 0x19bc3f0862710fa 0x2dcc1b383610c5a 0x1f9451884af059e 0x34e407a80cf0c4a)) (q (w 0xcbc1674401862e 0x2dcc1b3836101ea 0x100457881a70556 0x2dcc518835f095e) (w 0x21f43f287e10cde 0x33c31386250c5a 0x86c69c80f50a56 0x345c45040cf862e))) (q (q (w 0xc7e47681ef063e 0xc7a197c4c71a9d 0x18940968921113e 0x167c3e084c7065e) (w 0x18743be855b0f02 0x16d401980cf0f0e 0xce18b8d3901ea 0x33e30d86db0b99)) (q (w 0x110c1398c8f02f9 0x32cc3db431f888a 0x222a019cd390066 0x1da21b0c369031a) (w 0x2b0c312832f1066 0x32cc5d387590ebe 0x3d401987650ab6 0x1eda019cd39062e))))) (q (q (q (q (w 0xc5c163830f129e 0x2be2019cd390066 0x185401983178be6 0x33e0678b728067) (w 0x1c42200caf30e95 0x17c457c44439616 0x92e1258cf4895f 0x2de2019c0330e15)) (q (w 0x324c38d45458726 0x1504225841e8c3b 0x122433383cd0a86 0x14542c385ad0b56) (w 0x30e441e463d8aae 0x1d2e2ca87b68d37 0x1f5a3afc1a710e1 0x1ae21ecc04107b2))) (q (q (w 0x2aac5ef89b706da 0x33da35cc4c708b2 0x3cc1ec47c181e6 0x16ac23c88d487b3) (w 0x222e07a8b848fef 0x1dd246aca250d85 0x1ab42454a259746 0x289430a46ad913e)) (q (w 0x28c625787a6944b 0x1ae42824af18c2a 0x131c34186ab1866 0xaa40eb8d288d73) (w 0x1ae4337864703fe 0x2dc303863b0c1e 0x83c1a241d7817a 0x75c2a48d19145e)))) (q (q (q (w 0x14ac39287930e7a 0x201c3f084c70176 0x4a409580f301de 0x75e6a9874f0f0a) (w 0x2ec05986ad0e49 0x75c2ac8d190426 0xfac1e489a483af 0x15642098415090a)) (q (w 0x242c22b87930553 0x69c0988505007a 0x1e1435386250166 0x2a1e4c1d7098e) (w 0x642c5847b12c6 0x156415484850916 0x32445ec83b28553 0x1c9439e86ef035a))) (q (q (w 0x141422b82a917ba 0xf2407180ef0252 0x2ec05981d70d4e 0x18540198775098e) (w 0x33ca094caf1144a 0x336c51741d7873a 0x14ac5538c630b82 0x201c26385f3073a)) (q (w 0x256a1e4c0bb03ae 0x1bbc1798351038a 0x17cc53387750e4a 0xf243c986a7098e) (w 0x17cc57980bb03ae 0x4a601986150252 0x75e07a8bab0f09 0x15f452d43c99966)))))) (q (q (q (q (q (w 0x11e41e1853f083e 0x121424584090b16 0x1cf2154c77d0552 0x63c1248bf306ee) (w 0x23ec09886ef0306 0x2b6402888870c4a 0x17cc392874f06a2 0x3d405d80b303ae)) (q (w 0x1df20ebc3c9098e 0x1262154c2a90ab2 0x3d43f0888f03e6 0xe6c1378aa283e7) (w 0x7141248bf306ee 0x7cc31288fb0dd2 0x12245de841f086a 0x17042c385ad0b56))) (q (q (w 0x100438e835115b2 0x75c15485f315e6 0x14ac5788bab0792 0x2ec30a85c70166) (w 0xb1c01980b7017a 0x922094c12901ea 0x189409841d78702 0xaa61b28a1483e7)) (q (w 0x1d8a1cdc3a50742 0x2f9438941298252 0x33ba1e4c72b0e42 0x11e4449440199a6) (w 0x10d624284098916 0x1c4a1e4c3c90e31 0x2dc466b461592ba 0x9ca356c5a90faa)))) (q (q (q (w 0x81414280890726 0x8160d68c910af6 0x1eea142c0f5126d 0xc7c23941298252) (w 0x11ce356893a863f 0x11ca356c7cb0261 0x100449d44738bca 0xd843c044018bca)) (q (w 0x335a1b0c7390ee2 0x16a42f28aa30af6 0x2a7c2e0832706c2 0x179423984010e4a) (w 0x2ec25781290b52 0x235a019c74b0066 0xcc3b141298b16 0xd6e18d835a86c3))) (q (q (w 0x3ee30480fb0925 0x27d2200c1ad1921 0x11ce5f585051386 0x1d3a1b0c3610e15) (w 0x73459b86b9930a 0xfbc44941cd8306 0x1cf23c0c5ab135e 0x21404a47cb836e)) (q (w 0xdcc07e880c810b 0x3f446f8492901b 0xc1c653488789aa 0x242e1d9823e91bf) (w 0x5dc2e1808d196d 0x14541728d07053e 0x16242d6890a82ef 0xa7e2e285c10ad2))))) (q (q (q (q (w 0x120a485c4790909 0x2ec692493788f2 0x3bc0b08b7c9277 0x1a9a4adc70d02c3) (w 0x305431249af982a 0x2896077893a93eb 0x3f45b98c0f0cc9 0x55e0ab8324945f)) (q (w 0x259235fc7e50d7d 0x16424b2c1b505fa 0xf5c3eb4a6788f2 0x8e411d8394954f) (w 0x2bce2b3841e872b 0x28ba2a2c5a90a89 0x31646714a2f86e6 0x196e32d8132966f))) (q (q (w 0x58240ac8150809 0x30ac244416189aa 0x213c6054b718a4e 0x1f6e06b87da909f) (w 0x2df626a81851a49 0x2c2256ac38315a9 0x347458a4197832e 0x185a584cb4f0ace)) (q (w 0x16fc3b0887303ea 0x165464c874518ee 0x136c1ce85c70b6a 0x2bcc23c8ab31336) (w 0x1d164138b4f1612 0x2c8c40e863706b5 0x185a1adc84d08f2 0x2123b0c1f507ae)))) (q (q (q (w 0x34e2042c00b00aa 0x2dc2584c5ab1642 0xd3c1a585850b0e 0x224c2b385c50b7a) (w 0x2ec2584cb09083e 0x15fc56a4b15839e 0x33f256ac84d132a 0x111459287f5103a)) (q (w 0x13945d885090386 0x5f40558158964b 0x139c1bb809102fe 0x1d8c0b0873d037a) (w 0xd2c19f89950e4a 0x56620e834f06a2 0x12340fa89610c2d 0x161c56e89fc82c3))) (q (q (w 0xfbc2a346178b82 0x2cda4fec57d0422 0x1ebc0b0877505ce 0x37c065800b13fa) (w 0x8fc4cd8d390c2e 0x161c2c485ad1566 0x17142e08d1b0ad2 0x1d3c38587bb02b2)) (q (w 0x152c3c94159962a 0x78c2c482bc82c3 0xaf61a582fb10d6 0x107a30bc4650a11) (w 0x3821adc35b164a 0x185c5204add8146 0x11ac2844b259566 0x256e4ad872688d7)))))))) (q (q (q (q (q (q (q (w 0x89a59bc2f30b45 0x24da113c9851196 0x289a465c5ab1332 0x26662e285c10a32) (w 0x2c9e4498af3164d 0x2e9a5b8ccf1083d 0x31e43c94b939332 0x332a5d1c74f173f)) (q (w 0x13546104bab89ca 0x2f7e2a7876097b3 0x141a5f9c65117e1 0x303e22d8c0b8972) (w 0xd9c13bc2770745 0x2e45544bf397e6 0x4fc23d8a7e9843 0x202c615cc03090a))) (q (q (w 0x30840254c639806 0x23ec69084989843 0x1b2431787e10d56 0x3d426386cb0d86) (w 0xcbc11081f298ef 0x299c27d41f391da 0x2cf2110c5a90532 0x15dc1ef432f832a)) (q (w 0x234c297825f087a 0xdac07f85cf0596 0x318a07fc4c7170a 0xcd413d425f81a2) (w 0x10f650389e710c6 0x1f943f0880701fd 0x167410f88c681ff 0xdac4ee80ff0d86)))) (q (q (q (w 0x270c21e40ff898e 0x19c4355850517d6 0x201c4ff86cb0d92 0xdb413b421f898e) (w 0x9260e5824884ef 0x10f63ba8bd50e79 0x34e2297cc390819 0x173e3c285778696)) (q (w 0x33121e5c2f10795 0xf1c49b48c796d2 0x27762e7882491db 0xf1c4ffca270b81) (w 0x27764ee87ba944f 0xbc40e58b4b0015 0x1b8437c8b1d1806 0xeea59ec7310e6a))) (q (q (w 0x316414381cb05e2 0x259e4b387da97ab 0x9243778ab317b9 0x17042c385cd06be) (w 0x1b2440386ab0a0a 0xf1c4b342498d86 0x16542ce87631336 0x24fc69a42498492)) (q (w 0x4c24b3c70b0f26 0x2cc31789ef126a 0x16740288d350d96 0x12a49ac99b0f26) (w 0x27bc50389e70166 0x1dd42828beb1386 0x31dc31788070d56 0x131c36586c30d92))))) (q (q (q (q (w 0x7ce07a81f29873 0x84c0054c63898e 0x31de62c80cb05ba 0x1dd417389ef0532) (w 0x14545cb8a7b18c6 0x16742a48d130f5e 0x1c9449a83f91872 0x1c2c2ca876310ea)) (q (w 0x173c3a784c70492 0xbc466c424993ba 0x25943b149ef8306 0x1dd440685950e7a) (w 0x33ba406c4c713de 0x1cf439286ef03ae 0x1c2c0c7819b034a 0x107a0ebc183101a))) (q (q (w 0x173c0eb480d93fa 0x75e3c2824913ba 0x218c5f8836318a9 0x2fac25a84590d0e) (w 0x19c435585030a0a 0x167413c86cb0d92 0x266c3c986c510e2 0x233c58d872504ae)) (q (w 0x75c2ca876310ea 0x177a124c74f064e 0x321a12bc5a90a8a 0x95c39e43638afe) (w 0x1eec12484bf0992 0x1c9443f8d388493 0x8741d242578342 0x1b0c338862f111e)))) (q (q (q (w 0x249210ec0f50d96 0x344c3d785150af6 0x3d410e859d0a92 0x11e428b8488843b) (w 0x31ec27d82b90442 0x8743ba8389131e 0x200c2b38d39119e 0x1c2c3a7848d0faa)) (q (w 0xc9c3dd82570492 0x7d4331421d83ae 0x3fc2a888708443 0x281c343424986d6) (w 0x201c3558beb1386 0x9e461f86c30d92 0x131c36288710b3a 0x2c7453b800a84af))) (q (q (w 0xa64430827105d6 0xadc4be44fb8ec6 0x1ebc28a894316fe 0x1c9412b85491a26) (w 0x1d8c43a88cf0532 0xc9c12487750b2a 0x21d469c42498e9e 0x92412bc1a10e4a)) (q (w 0x1eea10ec1d7043a 0x2fd469c4249904a 0x1dd4363873d0216 0x167436188071092) (w 0xc5412e4517898e 0x2e1439280e310ea 0x1c2c4b383f9043e 0x212411f87750a2e)))))) (q (q (q (q (q (w 0x17042b485870b5a 0xe742cd82770b8a 0x87412484c70e9e 0x201c3f086cb0ce2) (w 0x95c0eb859d0d86 0x165427d425783ae 0x250c2be841e84bb 0xd842e089c90b56)) (q (w 0x235c07f877504ba 0x14542908d49049e 0x21d44c440ff878e 0x3fc0c181a10e4a) (w 0x344c4cd85510f5e 0x1d3c12482570a92 0x224207fc21d03ae 0x27ec4e485ab101a))) (q (q (w 0x316a0ebc5150b82 0x87606b82eb0216 0x307a07fc0ff0f4d 0x9260d086c51886) (w 0x95e69d89bb1555 0x3de24980f701f5 0x279a07dc6850979 0x95c20b8b851842)) (q (w 0x270c5f58505140e 0x30aa12bc4c70336 0xbf455f425d976e 0x170c1278b1289f7) (w 0x95c3854517851a 0x1144dd42579406 0x14ee022853a8b9f 0x1b0c331c807140d)))) (q (q (q (w 0x1d8a342c6c90d56 0x1a5c46946c598aa 0x141450384370dae 0x201c2e44697898e) (w 0x131c34b86a70fc2 0xcd413c83a48b93 0x2c6c601881a8d2f 0x145c21e46d7878e)) (q (w 0x2d4c2c4829b058a 0x21841a587db05fa 0x117c37785950ec6 0x1e142ce86c30fc2) (w 0x14ba28bc5b51406 0x2c74297c00b00ba 0x145c3c983c71806 0x141422b86c30fc2))) (q (q (w 0x145e2ce86c90d56 0x145e28b85b51a79 0x95a401c5550829 0x1f84365862f0b6a) (w 0x1b2435586c3100e 0x19f228bc5170b3a 0x4c405a803f07ba 0x1f845548495025a)) (q (w 0x1b2c31785cf0d86 0x1fc3b1403f882e 0x1f841638595087a 0x1fe392859d0d86) (w 0x1fc3ba82f10d1d 0x3440b5807900ee 0x13fc2e385ff038a 0xd8203fc7250b36))))) (q (q (q (q (w 0xd4403f870b126a 0x1f1439286ef0f5e 0x171c2ff83f908be 0x38c4db835f0b36) (w 0x2804342869f0926 0x1aac28288070a06 0x3fc3a785170d92 0x1b0c3f085b509fe)) (q (w 0x704615407f8b3a 0x28a469c41c581a2 0x71438580f50eea 0x71607187250f26) (w 0x1d6a1eec2fd11fd 0x1fc0e2467d8b2a 0x28042e385ff0926 0x167436187e10b36))) (q (q (w 0x13fc07f874f0a2e 0x274132898c80ff 0x2cc01e83d30802 0x18bc0968131092a) (w 0x22c36187e10d96 0x16d469e807e8117 0x122a03fc4ff01fe 0x119c04541c581a2)) (q (w 0x1fc69e8bea8117 0x16d42ce86c90d56 0x1b5a03fc4ff01fe 0x15244cd87af0a2a) (w 0xa641738c768a2f 0x7cc3ba468593d2 0xd2c53d8b970d0a 0x145c28a83610e16)))) (q (q (q (w 0x131c4cd87850f5e 0x1fc2a4854d1406 0x13fc07f85b50e9e 0x163c02a8ac480ff) (w 0x21843ed82fd027a 0x38c2bb85950ec6 0x1b0c3f081830926 0x7ce0cf86ef0b3a)) (q (w 0x7cc39283dd1a71 0x3fc2da8d3d00fe 0x1dd20f9c78509fe 0x1ebc1b08a29154a) (w 0x1c2c26387250f8a 0x16d43a78a0304ae 0x201c3f086cb0c5e 0x167436486ab0d86))) (q (q (w 0x1e1427f80ff03e6 0xf762ca886084af 0x107a12ec0d104b9 0x15de236846788ce) (w 0x352a342c19b0e15 0xa1c249841f01c6 0x122420084790702 0xa1c06e8d38850f)) (q (w 0x3241e2800b00b2 0xd4439e86ef1a8a 0x1c94263818f034a 0x60c2da8a030e16) (w 0x1e4c1e384ff01fe 0x1f840f982570d0a 0x16603f859d0d86 0x1dac638857f0689))))))) (q (q (q (q (q (q (w 0x1fdc20f85a90e66 0xf142ff87331936 0xc4c47f8d36850f 0x24843738287058e) (w 0x1df4380818f034a 0x166c12b81f300b2 0x16603f84ff01fe 0x11e40f9c80d0015)) (q (w 0x32406e848912be 0x2e5c53d87250e7a 0x66c0c788d70696 0xf1c385851506c2) (w 0x344c4cd85170f5e 0x1643c285490306 0xbac468405980fe 0x76403fc76310c2))) (q (q (w 0x12460a81ff03aa 0x1a2431f80f70002 0x1f843ba874f0d0e 0x2a3425a84590992) (w 0x1b2c32486bf065e 0x1b243558c0f0d86 0x165436240018b3a 0x1263a7868717e6)) (q (w 0x12d460786cb0ce2 0x141422c80590a06 0x17fc2ce86c90d56 0xe7427f80ff0b36) (w 0x12402c40f780b2 0x1aac60786cb0ce2 0x1304262859d0d92 0x87469c404981ee)))) (q (q (q (w 0x1d0c3438bf30ef6 0x131426080490e9a 0x16424680f7098e 0x1aac60786cb0ce2) (w 0x164000859d0d92 0x130425a85028003 0x600087928093 0x141422b8c030a5d)) (q (w 0x1b2435586c30fc2 0x34e207bcb1d078e 0xea000c0011636 0x107c02a80870426) (w 0x55403a80790016 0x6fc0688977116a 0x844005403b81c6 0x2340a488b10936))) (q (q (w 0x10044288239047a 0x1ebc07185150076 0x12443e2849307a6 0x116434f86ef094e) (w 0x14145f5845708be 0x1f8424685b50a06 0x16a436486ab0d86 0xee39280d10f26)) (q (w 0x22424d880902fd 0x117c37784010726 0x1560d5826d08ae 0xf5c2008bcf0f5d) (w 0x109c02783ff0dde 0x15428380fb1866 0x131426084c90e7a 0x1c94068803b097e))))) (q (q (q (q (w 0x16d42d487930e9e 0x1aac34184ff01fe 0x17fc000859d0d92 0xe7427f80ff0b36) (w 0x6ac12f403b80b2 0x2a1202ac73d0e4a 0x1b7c0058c850622 0x2b5c06885550e26)) (q (w 0x300c5598b1b0916 0x21e6448b1d078e 0xec07b84c900a9 0x2aaa000c59d0002) (w 0x1d3c38584590b9e 0x1f84365862f0f26 0x2fac28280490d86 0xee2ce86c90d56))) (q (q (w 0x105c4f38aa911f5 0x1c2c2e78c3501ef 0x124365862f0e9e 0x1b0c3f08beb0a0a) (w 0xfe42ce86c90d56 0x4c201dc0010076 0x1442e784171552 0x1e4c3a7870b181e)) (q (w 0x1aac02486cb0c5e 0x103a10ec4c50d92 0x167212bc3d3091e 0x146c4f1403f807e) (w 0x107c66488cf0b86 0x165444b876308f2 0x123c12b88310166 0x132439e870b078e)))) (q (q (q (w 0x1641ce85ff0b52 0x95e27f80ff0b36 0x14dc3b181ef1891 0x38c16b85710b2a) (w 0x95c55d84950eea 0x12fc36186b10fc2 0x17fc2d484c90e7a 0x1b2c317859b073a)) (q (w 0x12e428384570842 0xfe43a7870b007e 0x13fc07f8001043a 0x164024803b098a) (w 0x95e2ce86c90d56 0x107c11f847902a5 0xd845e783e303d2 0x1ebc28a8d490aaa))) (q (q (w 0x16a401f842104ae 0x17fc3a7870b0e7a 0x1314264821d07f2 0x3fc2cd803b097e) (w 0x124000839d09fe 0x1642ce86c90d56 0xc9c4c283a48077 0x159c21985c300f2)) (q (w 0xd14664841f1126 0x124c39e80f50eea 0x30d434f84a709a2 0x17fc392870b0b52) (w 0x3fc2cd85b50e9e 0x1b2c338839d09fe 0x1f845f5803b0002 0x115c02c85030d86)))))) (q (q (q (q (q (w 0x167436486ab0a0a 0x123c462848a807f 0x14469a81310166 0x1a0c365862f0f26) (w 0x54e385859d0d92 0x3dc13e800f0095 0x3ec348850708c2 0x6b4045400f8c1a)) (q (w 0x1b2c31788fb0dde 0x1dd466483448097 0x108420f804b01ea 0x1fdc0a983f9001e) (w 0x1c94385873d0b52 0x13fc2cd85b50bfe 0x1b2c324862f073a 0x12fc2ce86c90d56))) (q (q (w 0x1d3c26484c1098a 0x3fc000803b007e 0x1f1a000c05909fe 0x98442887670292) (w 0x22c40718cc90422 0x25843d784930a2a 0x8f4044853307a6 0x16a406884010472)) (q (w 0x154392873d0dde 0x3fc2cd848d0bfe 0x1b0c3f0839d09fe 0x6a40d081950b3a) (w 0x69c38580590002 0x1eba007c0590002 0xe4c5e7817f087e 0x1cf437784010112)))) (q (q (q (w 0x1f8439280d10b52 0x3c2ff84bf0d86 0x60c0ca81a10352 0x1641ce859d0002) (w 0xee27f80ff0b36 0x16a401d80870f25 0x13fc07f859b0bfe 0x6a40d08195073a)) (q (w 0x400784bf00b2 0x16400081a70e16 0x468985168003 0x164415a8896801f) (w 0xd8446b83e31482 0x1ebc2d485151a92 0x3c689899b0bfe 0xe7427f80ff0b36))) (q (q (w 0x6000854900b2 0x3e0008bdb1a71 0x1cc40a280d51015 0x1db40c4806f09ae) (w 0x1f2201dc1830e32 0xc04688403f8366 0x1b9c4058b988097 0x86c39988170eb2)) (q (w 0x302406a800a80ab 0x1dac03784d71696 0x16610d88390efa 0x21e39a825d0e25) (w 0x22e38c825f0ed9 0x1ba438e80d115dd 0x22c17a810b16b2 0x1d8c430804a8117))))) (q (q (q (q (w 0x6cc3e485950097 0x50a07bc0690e7a 0x300c18089a70212 0x347c3c9876310c2) (w 0x3fe000873d024e 0x50a084cbb70279 0x33fa09ec06f176e 0x1ba438e82f500d2)) (q (w 0x6fc37241538eda 0x4fc0a182f510f2 0x124c071815300de 0x42c577413f8436) (w 0x1db4374873505ea 0x3c3c2413d827a 0x1bba10ec6bf0287 0x115c22f821d01ee))) (q (q (w 0x1aac36180010a0a 0x15207bc59d0d92 0x165440b8759132e 0x6840c4819f001e) (w 0x3e000821b01ee 0x2a02ac7e117a1 0x237c0b880c9019a 0x1d6438b872f019b)) (q (w 0x205c42988c715a6 0x1540c1821b0b2a 0x1674361800f01ee 0xc0456841718002) (w 0xc042ab8230843b 0x1b7c38b872300d2 0x155c51b876884af 0x1cbc3718873040a)))) (q (q (q (w 0x14cc1eb8257043a 0x5c40d4859510a6 0x400780f700aa 0x3e1fc859d0d86) (w 0x1dd43e2869b0f5d 0x42ce86c30fc2 0x158420a400f801e 0x3fa02ac3c700de)) (q (w 0x1b0c0a186bf0b2a 0x206207bc00f0b3a 0x2c740378c031012 0x3320a1c3070e3a) (w 0x21c0a180d106a2 0x24dc23340cd860e 0x1b7c1e3805508da 0x77c62c41438e3a))) (q (q (w 0x2c103886f0456 0xa3c08480d5018a 0x2f7437480690396 0xbd422b80550efa) (w 0xcc461e886e80d3 0x354062885b0016 0x4245b0867c8213 0x1db403486cb0ce2)) (q (w 0x141407b845700aa 0x1f8400786c90d56 0x1a6000859d0d86 0x1c740688bdd027d) (w 0x1414034845700aa 0x1aac36187e10002 0x3dc007859d0d92 0x4f4346889880d3)))))))))) (q (q (q (q (q (w 0x86c41c8127167a 0x6240cf803b00b2 0x60c10d883902ba 0x1ba403a86ba8077) (w 0x2a5c0a9816b0eda 0x64c0a180d106a2 0x60c02c803b019a 0x6a404580868077)) (q (w 0x60c01d81950342 0x1f8400780f700d2 0x3e000859d0d86 0x2d8201dc8ff0e35) (w 0x1663ba876310c2 0x1672034cb610ed9 0xf5c45c408794ca 0xc045e787af1096))) (q (q (w 0x1d8c430804b03c6 0x1b2439e86830b52 0x132425f85950b3a 0xfa045c001001e) (w 0x1d8c02586ef1946 0x1eea01fc45708be 0x165439e803f0116 0x3c26484c70002)) (q (w 0x1cc46368732807f 0x3c26480fe8097 0x1c4a007c595007e 0x1be4399819b153e) (w 0x22e07a8bc4807f 0x1842066c0f51581 0x125a07bc0bd016e 0x303c5fe850507f6)))) (q (q (q (w 0x10dc25a89f881ff 0x14142818beb092e 0x2ff422e8c0a8213 0x187c07f80530212) (w 0x3405a86090c0e 0x1c6c10286e680a7 0x272c1d787830e66 0x3fe2648bc1009a)) (q (w 0x4261d78a9f0e2d 0x4243be88830eb1 0x231c00180f901fe 0x2cc006802500a6) (w 0x86c2da812d0262 0xa3c36f400381ea 0xe142f48a9f0772 0x18843f8848a801b))) (q (q (w 0x1c6c3ac80f981ba 0x694463803f001a 0xc0c1819b031e 0x186c31787e10d56) (w 0x167436586c30d92 0x42da85951932 0x220a001c5c7001e 0x1c2a006c0dd06ae)) (q (w 0xd5c07c403f801e 0x14a07fc6f701f3 0x1f84000821b0b6a 0x4c436486ab0d86) (w 0x4262ce86cb0c5e 0x4243b180f90e49 0x2b0c098861b004a 0x3d42ce86cb0c5e))))) (q (q (q (w 0x40018595007e 0x68407f86fc81f3 0xc2ca80f9034e 0x34fa001c00f0002) (w 0x1e2c029872b0296 0x9424984c70e86 0x1aac09681310166 0x1b2430d862f0fc2)) (q (w 0x3d42ce86cb0d86 0x86c24685b5007e 0x18fa07cc0030002 0x3fe0fe83df0cf6) (w 0xfc2ce8d4f0d85 0x15dc216831e8213 0x20c0f7809d012a 0xb3c1af805713ae))) (q (w 0xa3c6a28b730016 0x1bd41a880c90fee 0x131c3a1878b0e56 0x1b2c30d8109097e) (w 0x3d40cd81a50b3a 0x123407c8183007e 0x3e6001800109fe 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139503072822435927),(1,77078355597926642947383351),(3,963857191877664901),(6,1139521218791415965),(7,9334741618567454400599),(9,515044718053547161499015979150),(10,114362699792517),(15,1720453),(18,11437373169105750794247),(25,76473081297118850762317849),(26,8560329705973257265287),(29,9334917293592705237020),(31,9334597494033059864600),(36,12986944727088997072925),(37,77078356052819889910890526),(41,32156849617504985583941319303690351229809035649030),(42,114362699554969),(44,92919000645684),(52,7379512873935039954998),(57,7379454324941129851014),(63,100616321048628),(66,435807790236709231395010084996),(67,23690420328),(69,12618036865012607672345),(70,69823804974946434722029711),(71,67103020661321796974485639),(79,1918587497101152796676),(82,837758051981418645),(87,116010960257179),(88,7932901679850289528979),(95,8228216236355917185054),(100,846764701547470995),(102,84628017354219986402648089),(103,4685896380920115945497),(123,1842001386330562566),(124,76469022671118826411130935),(125,4575211414528572620828),(127,252563344724350988827498962950),(128,25993897505195122300600324),(148,1139538263235207369),(170,65892360838755939798630540),(171,5071142200200959281524266887250066),(172,5192925808547644659519846695772247),(173,28412966809682178847457300),(176,126457259958377),(182,38386863039891104856227862),(185,8227964015537009361036),(187,23112570682655023815752872180952346859487840403606),(189,67103463518288104782012566),(192,9187550532977523703905),(203,10330505459994743455761),(226,13154623641),(230,4563958157339735221328610928795677),(235,77380587548281240940880044),(237,732948758678933967724783665156),(249,69823804992963032254660740),(251,13208337187765825708079),(253,886453928013460628651850924038),(255,6004321182859828938078344638955526),(271,562209112598797912130182151523693559521305),(272,4058752127205888040982),(275,732920955156384628132028948516),(280,9335097437577800917128),(282,1139521218791415961),(283,213858904293420),(292,67132504472684763938067504254272380953),(293,77380587570814634790650024),(301,1720444882952527919),(305,105015844151468),(312,100617461899397),(315,11806488200064071442464),(317,11806208974138261053457),(322,819741999438700567),(326,106115355779217),(330,105564995911824),(331,99517144965267),(335,77380587548272444512133270),(340,14905541204448349921321),(341,96725429056282854917668884),(342,106115557138606),(344,108312969494662),(350,1153060605781254313),(356,19647332212727234408218646),(361,31133049917342388060495894),(363,9408965508355497320607),(395,139104932913345),(400,124258908332187),(401,38084668604606074516504606),(406,37782252628212986168188974),(409,37781330218940160975093792),(413,1139537712271237289),(414,106115557081245),(416,103915996954781),(418,9335178501820867928221),(422,9445881521098324426911),(428,572010484359241759),(429,5192928284427723216769049265799321),(432,1139537711398584407),(433,9445881505703953555615),(442,9445872482560169549984),(443,106115691282591),(444,140200686117036),(452,140200551833772),(453,9408654724793481027741),(458,864796144030818462),(459,591805161882311353947127013526),(460,76773873924016205959708820),(461,122113314269277611589181472),(467,9408978994412817670304),(473,8523220018653901873302),(484,76470314042282625911210012),(485,9445602261084432228505),(492,3468379739159299039239),(494,10268876921),(496,981902929958609095),(515,12102005421855090442248),(516,14161658004),(523,224306412503116),(538,1687700),(540,1612345848116158543),(541,108211847831768195266109472),(542,1540331138723078231),(545,945862962411823154380201713688),(565,1153045214564819145),(569,980554901272057160655507292189),(588,103367843486942513972305945),(599,139104932913377),(625,123709488029855),(636,127558517072036),(637,869298094323531929),(648,9445746397715132317841),(668,19647258394216945212899348),(669,10330415394599735599109),(670,2064437),(674,1153061709319495839),(677,126451958227017),(716,222109671292980),(735,140204712976577),(740,572010484829118496),(743,10330361346456203501573),(759,141304358510688),(769,213856219611140),(770,477901681466904744458668204177),(771,216055242866692),(772,218254266122244),(773,9445602263833815408807),(775,222652312633348),(777,7748447747163028619411),(778,77078356093389126370574364),(779,1153045214564835529),(780,314467903397401870129397424169),(781,3547447),(782,8301899612812734611484),(784,14094344349),(785,4685909895569302077472),(788,3449113),(790,3514649),(791,3547417),(793,3416349),(795,14094147737),(798,9335183031808640229524),(800,1337638912679927846),(801,257511175503540295367743766536),(802,3481897),(804,3547433),(805,216060075294796),(806,136904768397465),(807,217707194990636),(808,1819489987679600669),(809,224854020571180),(811,1480737233094692327419541605974025),(813,18135842811238431282331656),(814,3449141),(815,136901614051380),(816,14430011540),(817,15238595941778422620192),(819,1040433780048076967),(824,3547457),(825,77378373727311667563593878),(826,3252549),(828,77380661434351573471256757),(830,109963243364424),(831,257520848090832965900827885576),(832,3481929),(833,3514697),(834,83569393541149),(835,222657145061452),(836,217709342736460),(837,3318109),(838,869295344739147911),(842,109953914445833),(843,11806208965891655467037),(847,37480131907819716311875612),(848,9408978994412817653920),(849,141304358969440),(850,4422080338314117699579800034803847),(852,257520848090832965900962103304),(853,3514721),(854,29319919473846178935914504),(856,3383655),(857,3481959),(859,9408961004756541432034),(860,92368640942129),(861,100615582834820),(862,569509848836932697064733999257),(864,3800421132488084480022),(867,1720444882482896927),(870,210560637919254),(871,69824827285535),(872,828761849185280148),(873,38387453479834795660148768),(874,19647073881740212246355976),(876,14429692057),(929,1144031963700273247),(930,631425892895597246300537430103),(933,2031669),(937,77378373754333815486283921),(939,76473745379874716437102644),(943,36573843402994766265679897),(944,31435871731112846156963865),(956,140202833862860),(960,7748506942123434968247378591604798),(971,9298059818841827450941),(981,1157562001754161216),(985,9298194926832661831741),(992,10330568516987066195975),(993,11474167580812160262173),(994,1540287703718486089),(997,123705863905310),(998,29319919527889374464344072),(999,828761848849604741),(1000,855785096552554646),(1001,6936804533563372576901),(1002,140754603188397),(1003,28412966809682178847457288),(1004,14631452878),(1005,869298094323679385),(1006,869294245831483545),(1007,1148536116574019782),(1008,3383639),(1009,31133308234815862091358230),(1010,3383607),(1011,18740379517029239962648584),(1012,154485544902678),(1013,2287643980713353723924),(1014,1400689309610598431),(1015,1071984270166614182),(1016,950367835888459945),(1017,101167217844371),(1018,1153061708313116883),(1020,86321663099012),(1021,29319919505397767626555414),(1022,2056340),(1023,140754468831380),(1024,9408668240540568223894),(1025,1040445876622360712),(1026,140202162249881),(1027,3383679),(1029,87421443301508),(1031,118210990350469),(1032,77077581330138582339649705),(1033,140204713124076),(1034,257515709381291294091886379016),(1038,14094344345),(1039,9150310206077084893214),(1040,1157565308677881920),(1041,136904298733749),(1043,140204712665269),(1044,7121127828872801714200),(1045,1286277),(1046,1396149973036507155),(1047,38387453493361538668937248),(1048,10330469431197724491796),(1049,140204713124072),(1050,9408668240540568117398),(1051,1062973770363863209),(1053,3579091739247999762464),(1054,127006882062505),(1055,29319919527907518755242016),(1056,1445708813008764960),(1057,14094541001),(1058,9445881522747390468255),(1059,999917328266420359),(1062,140204712927420),(1063,1445712109395959849),(1065,84122639171612),(1066,106115355779241),(1067,1482886),(1068,122060220457095),(1069,900804048113434676),(1070,1116976830227611700),(1071,1143998427991883828),(1072,10268876852),(1073,3320765255823988736044),(1074,846777897163399315),(1075,99515802632324),(1076,10330568524683647590420),(1077,1153060609606557877),(1078,1761428),(1079,855784545856987271),(1080,4464580475937247166496),(1082,140754468380829),(1083,1153061709319749822),(1085,105015844151461),(1086,3416373),(1088,7010591510958125162646),(1090,1148557009912398008),(1091,572004985794387999),(1092,3579091739247999451158),(1093,12618144956902162227225),(1094,136904768413877),(1095,227052842434582),(1096,12147925126),(1097,14631420101),(1098,13154689157),(1099,14094508180),(1100,10268876934),(1101,572010483352567839),(1102,14899929238),(1103,1286291),(1104,136904701427878),(1105,138550545940504),(1106,127558516768901),(1107,1396185707835744294),(1108,6936754982421794029713),(1109,84632555888293857881956374),(1110,4685765761687045324832),(1111,1044959369370943622),(1112,77077544414117043620905126),(1113,83023128215684),(1114,137454121574547),(1115,711652310518341665),(1117,572004985794191385),(1118,11806488217657465503775),(1119,100615985537171),(1120,84628017435285879810891796),(1121,1153061709319880926),(1124,5829855722268025618455),(1125,140754468806875),(1126,1135034664614461636),(1127,139100905971886),(1128,828762948898160788),(1129,1540300898059345990),(1130,1697926882869567510),(1131,1139538264241840329),(1132,11806488200064608370720),(1133,6789226077373397647508),(1134,118210789040275),(1136,7010591510958058078358),(1137,75262642718388286111776792),(1138,1139534965237235890),(1139,29319919527907518889558048),(1140,14430027926),(1141,140204578291884),(1142,1794249),(1143,136904768413849),(1144,257515709381291302889053274120),(1145,118209782145156),(1146,9445602261634255151261),(1147,1261090910939324424),(1148,549700692145356836058130727057),(1149,10330613552982870114321),(1150,1261090910939324436),(1151,139100570427549),(1152,846777897297813668),(1153,828762948898234525),(1154,1121496924677243028),(1155,99135754459968184181399577),(1156,7416460411875863240837),(1157,1794196),(1158,141304358969468),(1159,141303955308668),(1160,1148538315596882077),(1161,2695449),(1162,8080520668986331078804),(1163,1121499673590669476),(1164,1265564827779727392),(1165,1121500773102297238),(1166,1139538264241578148),(1167,900799093062967305),(1168,864776896871931929),(1169,12987070831177568067609),(1171,10330424401798990340103),(1172,31133418915280303409061913),(1173,927853684095951003),(1174,2629913),(1175,16711753912),(1176,11437274089914821238809),(1177,9445881522747927412910),(1179,1794244),(1180,10330505461644010881029),(1181,28412966733120985450618902),(1182,7342632904285098229892),(1183,1720341),(1184,139654017376430),(1185,1071984270166646959),(1186,69520023813379008008290457),(1187,6789217058628868055173),(1188,828761849185206425),(1189,1153045213423935648),(1190,115458654150789),(1191,16711999672),(1192,846777897163571353),(1193,77378373727311667765043360),(1194,71937838568131166416920721),(1195,8523251547150365376687),(1196,544992735825420310),(1197,614065413200864268933652717599),(1198,1148557008704381087),(1199,76470978332270053733671060),(1200,117661166788679),(1201,1044962122310688903),(1204,1022420481855627428),(1205,1022418282630906004),(1206,9445881521095975510191),(1207,9445872500153832145056),(1208,1067447680156934276),(1209,8560329705975069728903),(1210,8523224525002509566087),(1211,100066162040855),(1212,154485075001366),(1213,828761849185075333),(1214,1076461478293684399),(1215,77380661434325732129390767),(1216,828762948898250902),(1217,1148555358832025663),(1218,79169199677481),(1219,9408668240540769550486),(1221,1153060605445644453),(1224,6494006103054195196039),(1225,1121500773102297223),(1226,139101174472878),(1228,140754468806844),(1229,109962438058089),(1230,1148518522441425049),(1231,131407076245671),(1232,7896021713497137275014),(1233,9334876759545986932884),(1234,14161068164),(1235,99516071067780),(1236,1819489987679658030),(1237,9335065917328413089937),(1238,3732416506929978754610264835981447),(1239,1589827299619561545),(1240,118211593429015),(1241,846777897163571333),(1242,1787959290313760772),(1243,1720444883154198590),(1244,138003139313814),(1246,1040453574142902404),(1247,1139531116677685405),(1248,7121271975400583717014),(1249,12987079838376621506589),(1250,869299739899117598),(1251,869298094457921700),(1252,1153060604975890604),(1254,14429888669),(1255,13208337187766832390185),(1256,1148536116574019785),(1257,1823973793681547270),(1258,1148557008100139198),(1260,869299193969549462),(1261,1396185707164459033),(1263,968387732626989206),(1264,210015244132399),(1265,614076294861681134167680811156),(1266,3542180230654153293840),(1269,9445881522747390484639),(1270,614076294861681134166875471909),(1272,18858582120),(1273,475422778704764485921533329460),(1274,1265568126448885833),(1275,1139516820879220900),(1277,1153060605445709972),(1278,1040455772629491847),(1279,140754468503740),(1282,99135754491495030974652441),(1284,11806488233050628382752),(1285,10920940888539839766533),(1286,4464580457792821968916),(1287,13909313446075121041416),(1288,8523251546600273789063),(1289,118210654806173),(1290,1819489987478298665),(1291,999917328870596740),(1292,13490364563),(1293,1724914395572043808),(1294,122060220711062),(1295,4685896368825488080928),(1296,1860056471401144375),(1297,180758892994059742028555821076),(1298,28412966733120985584869401),(1299,140754468544700),(1300,106115154485405),(1301,89464348038150891455676424),(1302,2287643980713353723912),(1303,38386604753960420403027993),(1304,139104932913248),(1305,1824027674583752780),(1306,1783495277937418316),(1308,1761301),(1309,12987070831177568362525),(1310,1130504673687797908),(1311,999917328869679127),(1312,14161658060),(1313,1040449725516660871),(1314,2398355985748178763798),(1315,70126220951332925597876358),(1316,115461875736723),(1317,9445881521098660233422),(1318,9445881522747927675086),(1319,8301958157414907936913),(1320,8523224525002509770911),(1321,828761849185288349),(1322,4685968444011913281567),(1323,7895918079571503816727),(1324,139104932602040),(1325,139654017458350),(1326,1396151622303997977),(1327,7674638256168252850309),(1328,77075810226508335091646633),(1329,140202431144134),(1331,137454121869490),(1332,130306222104724),(1333,9445746397715132653728),(1334,139104932864184),(1335,136901546721376),(1336,7416419879479216906373),(1337,76472859994754359898669204),(1338,140204444229816),(1339,6789226075723727536263),(1340,999917328870596761),(1342,6789217058628868120709),(1343,905307647540011140),(1344,8486470663288422318214),(1345,6789122482486937452679),(1346,828749752879423623),(1347,828750302635262087),(1348,9335178506219518599327),(1349,14698446996),(1351,136905037242564),(1352,52896666541324006669254792),(1353,824246153117843588),(1354,100615985488004),(1355,1646740),(1356,1121523314097315975),(1357,1148557009911996597),(1358,69520245219352135872135336),(1359,140204712665245),(1360,7010591510958326325380),(1361,136905171460193),(1363,255044061059611529606949158920),(1364,1842020078028251140),(1366,77378373745327715944472721),(1367,1761476),(1368,9408965514402811355326),(1369,1720521),(1370,1035925232349929606),(1371,828761849185149061),(1372,118210789040263),(1374,137454457340082),(1377,10330613566177009647636),(1379,38387195238940657437827097),(1380,3579082729297818148893),(1381,13490167941),(1382,1148557009174118590),(1383,68009715161149554038136982),(1386,9445881522747592007873),(1387,8560239617486827618436),(1388,1153060608667033757),(1389,1153060609606557853),(1390,6641530511650326749316),(1391,9445881514501254660255),(1392,1697904892972556313),(1393,1761413),(1394,1253509),(1395,140754200043689),(1396,17181909193),(1397,118211594543254),(1398,9187347846801680384148),(1400,139103724535904),(1401,139104127500494),(1402,11806353092076256960529),(1403,140204444549345),(1404,17181909223),(1405,14899929286),(1406,122060220809351),(1407,14899929223),(1408,76775349875234927529214087),(1409,8523395679382683246727),(1410,8744680027829260558468),(1411,140754468937876),(1412,77380587521260743023722617),(1413,14093884482798926438455),(1414,16711614633),(1415,14430052500),(1416,14430085321),(1418,1153045213558087833),(1419,11806208975238779346969),(1420,11806208974138932191257),(1421,13490364569),(1422,13490135187),(1423,5756032705080064180249),(1424,1139548159779283125),(1425,1148541614736162970),(1426,1153045214564810953),(1427,140754468683982),(1428,140754468610253),(1429,140754199945369),(1430,138554371571901),(1431,122060489285767),(1432,136904701313193),(1433,1761481),(1434,1720444884026400823),(1435,140754200043703),(1436,11806353092076257116189),(1437,9445881521098123239623),(1439,69521425950599287018160262),(1440,7010591510957722427527),(1441,14429888665),(1442,122060489285782),(1443,122060220588185),(1444,7416419867933875028103),(1446,140204713124024),(1447,140204713017569),(1448,1040432131384615062),(1450,136902688039065),(1451,140204713124028),(1453,8707881124070914588813),(1454,9408663734191356371094),(1455,846777347407683732),(1456,100617462030484),(1457,139654017433777),(1458,846779546632364201),(1459,8707908162161353261224),(1460,1139514621720789020),(1461,711647912471830561),(1462,99516138307731),(1463,123709689569481),(1464,1153060609606762702),(1466,1860034479021023257),(1467,11437553330685045162015),(1468,1153060609606541486),(1469,1139514621250707477),(1470,38386604645860834803892244),(1472,1017926228882333860),(1473,16040902799),(1475,1860056470931382303),(1476,6493907013966452818001),(1477,140754199961781),(1478,1139516820879220905),(1479,9335097444175004999849),(1480,100617462030469),(1481,1153060609539711164),(1482,950360688592978068),(1483,1139538264241643693),(1485,136904768495797),(1486,4848070369274782622717381442863238),(1487,126457259827241),(1488,1044959372391325892),(1489,126457260343401),(1490,1139547610023387289),(1491,139104932921569),(1492,139104932921537),(1493,1148557008704381135),(1494,4685909891719199383577),(1495,139104932602039),(1496,140752589545632),(1497,130857387352233),(1498,1148557009173881015),(1500,139104932602009),(1501,1148557009174143198),(1502,1153060606586691772),(1503,1153045213155164305),(1505,1540282755445891091),(1506,1540287703248609302),(1507,14094344326),(1508,7932928713543084351635),(1509,8301904129062719357064),(1510,9482775003198496850098),(1513,1540300897387798553),(1514,77378373722803669688328337),(1515,136354475253856),(1516,38386604821521011883319304),(1517,106115020169369),(1518,109957673000977),(1519,3800421132487614603289),(1520,1013429776953213073),(1521,123709689569425),(1522,1148557008301383839),(1523,15235317908),(1524,10330568530181138620424),(1525,1585320401457225760),(1526,16711606441),(1527,14429659164),(1528,122113313990051685577596960),(1529,122113313990048935858929693),(1530,824258249356419222),(1531,864795044384989340),(1532,846777347407683748),(1533,8560329705974398263431),(1535,1139547610493231285),(1536,9408965508355497320620),(1538,115461875736709),(1539,589329282504680839952236593287),(1542,1035949974515990728),(1543,12986944719391476154397),(1544,129757540024453),(1545,1842007985816510510),(1546,1860043277261791305),(1547,13909417045358889328681),(1548,89464347812967061796225029),(1549,53174799359225515085904818687573172244),(1550,140754199961753),(1551,11806353092076257017881),(1553,1035941177416278183),(1554,1035941177416278159),(1555,1265568125979009046),(1556,2545884884747113611270),(1558,1720444883556900943),(1559,12618144960200965808201),(1560,19647184611749197334495236),(1563,99135754491495030840434713),(1565,855784546662424726),(1567,1819524072808636460),(1568,10330568516986596392967),(1570,5172583969358076896419974768468118),(1571,440756830163169145189180882972),(1573,45943830283361617287807000),(1574,945879886450987568304639893526),(1575,76472860026247664137322526),(1576,6752323575429251383431),(1577,9335065917328211648665),(1579,8560329705973257527431),(1580,106115691372716),(1581,9371774752393350267028),(1582,824258248752439446),(1583,1013431975841890449),(1584,45944641940083268456448024),(1586,7121289988698641997972),(1587,1153061709319749686),(1588,1035923583082487951),(1589,9445881522746383933623),(1591,1157564200911634496),(1593,9445881521098123124919),(1594,1148518522441375892),(1598,716156463525970052),(1599,54709649410832983379918876),(1600,828750302635261975),(1601,57430765657768961332469892),(1604,725163654659670032),(1605,127006747828393),(1606,77076068480927015890034836),(1610,103366375415977),(1611,105015642783903),(1614,1153060609606459566),(1615,99516339626118),(1616,6678405983748827086872),(1618,905329640121639048),(1620,1144041311764406441),(1621,8301863582922177691796),(1622,8301863596116719902868),(1623,9371990951566763212966),(1624,72241804224151581202047130),(1626,1139538264241578153),(1628,761192459464155268),(1629,9298203972521199763620),(1630,6936804533563708219540),(1631,436899747228540953),(1632,9408978994412750373017),(1633,9408965514402811355295),(1635,74962182511230070920511590),(1636,1148555357825917087),(1638,1153045214363123871),(1639,10330568530181138620436),(1640,10330505479785952739345),(1642,626472620400485963268558086175),(1644,9445872482560505217184),(1646,140204712665279),(1647,1153061709319626942),(1648,77380587377133459648798865),(1650,7121271975400583823526),(1651,8264843959344669401113),(1652,810742502202318983),(1653,1153045213558153375),(1654,9187302795410767290504),(1655,140754468323485),(1656,140754468946125),(1661,68009751991577410062631048),(1662,7084410015749225414812),(1664,15571107973),(1665,8560329705973861367943),(1666,1139547610023469239),(1667,1130507972356915350),(1668,103374595031311085921034262),(1669,702645111263600673),(1670,140204444541135),(1671,9445746397715199418525),(1673,92367097765991),(1674,1022421581367271574),(1675,1040442028197036164),(1682,3468379716618840883220),(1683,3468379716618840866835),(1685,139104932921440),(1686,4464580457792821952520),(1687,1153060607929041056),(1688,1153060607928565919),(1689,9335097460668887367848),(1690,4464440851152645595156),(1692,1474681),(1696,1040433780786299047),(1697,98966248038424),(1699,67103020796430335752716433),(1700,15503794340),(1702,139103389196452),(1703,1860038328989442073),(1704,127558852354181),(1706,76472860030788104652783748)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544160,get4 s2544160 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544160 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0c40380030885 0x3e00780f90b3a 0x16543b485ff10e9 0x4c401280530e56) (w 0x69c07a8ac31116 0x18bc3f086ab001e 0x1b2c36186c90c36 0xc07c839d0b3a)) (q (w 0x86c27f859b0b6a 0x298446740038002 0x3e14c82e906aa 0x23fa012cb4110cd) (w 0x19c005405385d2 0x96c124406780be 0x19c4024821f0d0e 0x2fac36188070d96))) (q (q (w 0x17242ce86c90d56 0x1dd41c88c3a8093 0x124c07180ef0e7a 0x34e42ce86c30fc2) (w 0x3e601f80010006 0x1dd2006c00d0e31 0x2e343c241098006 0x4f669c81090002)) (q (w 0x1db2036c06d1949 0x1dec60a8049001a 0x4f42ce86c30006 0xfc0008d3901f2) (w 0xd7c44088ce801b 0x325417483270ebe 0x2564071800d0093 0x34e401f8001027a)))) (q (q (q (w 0x17a44e28876801b 0x268c1c8802481f3 0x3e43b582e91722 0x1a3443340f98096) (w 0x1dec3c58b911346 0x3e625f80f90e86 0x200209ec56109f1 0x240405981dd11fa)) (q (w 0xba414c800f16be 0x1b2c3178109001f 0xfc0008d390b3a 0x50e64b8b40827f) (w 0x1dec5c88a950091 0x132407c813f0e86 0x4246800d098e 0xe69c803f0006))) (q (q (w 0x1ebc5a880e312b1 0x1b2c317800e801b 0xc006400f8b3a 0x360008d390212) (w 0x1d0c3da8a9516a1 0x2e4400684c7001e 0xfc000848d0212 0x1bba001c0031a72)) (q (w 0xd44177873d0c0a 0x43c281830e4a 0x6940c7819b034e 0xe084803f0006) (w 0x1042006c3610e11 0x1bc58e83c71a2e 0x131c3dd400f9aa2 0xbec4b4813c807f))))) (q (q (q (q (w 0x5843c281e30696 0x12419d87848093 0x12669c80030002 0x12541b3802701fd) (w 0x1f843f282cd059e 0x223c2968496804f 0x189445540f98fc2 0x3e607a80f901ff)) (q (w 0x18943f287e11a11 0x21142dd82c28213 0x2b0c3dd813f8166 0x132439e8109098e) (w 0xf1c29480f9097e 0x3d42c5858d0a92 0x78c09e82350e16 0x3e6001800102c2))) (q (q (w 0x3fe07a8d4f01fd 0x1ed2013c0270c49 0x9c2638ac3027e 0x12fc26284c90e76) (w 0x1c2c07a80f901fe 0x14a42c6858b046a 0x5842a583c7027a 0x78c00185490436)) (q (w 0x32e411840278002 0x3e63858301052e 0x1fc42c840ff8a92 0x16a440883430536) (w 0x3fc5d687bb0213 0x322c28a8d51172e 0xc2a48001004e 0x9e69c80490eea)))) (q (q (q (w 0x110420f81291085 0x1bc02a89370822 0x5843858049878e 0x32c242406f8a92) (w 0x2e3c69c412988f6 0x15240008161078e 0x32a209fc0270006 0x78c1b0414b8712)) (q (w 0x21ba007cd49001e 0xdc5a883610296 0x112c65a800f07e6 0x4fc5d9883d0a2a) (w 0x40018549004e 0xdac4384001891a 0x3e1eb89068007 0x118c1e0827d1831))) (q (q (w 0x192c34486930cea 0x133c20184050846 0x274c154402789a6 0x6640998871074a) (w 0x1674365862f0ce2 0x183c074812c827f 0xe941b28a1513a6 0x18bc338819910e2)) (q (w 0x19420a5c59d0d96 0x9c3e241538c1e 0x5c600087a6804f 0x2c220e5cad50e89) (w 0xd6a0acc1cb02b2 0x2d3c42687d50ace 0x5c40ac87848397 0x7f62fa878482b3)))))) (q (q (q (q (q (w 0x8160b8815982b2 0x2e1c3e58d310e79 0x1b0c1ce81cb0f76 0x8764cd8d430b3a) (w 0x1cf45f280270f75 0x9e1eb87630eea 0x1d3c3b0805117d2 0x1b2c324862f0002)) (q (w 0x1b2434186c30fc2 0x5c4102821d0b3a 0x1dd210ec67d1336 0x305c28f894905d6) (w 0x1ffc3dd848b0b1e 0x1c2c43081cb103a 0x16743a782a7073a 0xf0455486768397))) (q (q (w 0x87e0cc85cf0262 0x3c50284230e4a 0x1a0c0e5874f00a2 0x167436586c90c5e) (w 0x8743c9887507ae 0x72e10281711336 0x32b210ec0d515ad 0x1c2c69c80d705d6)) (q (w 0x122a118c7750e7a 0x9c10f872501ba 0x3c50283bf0846 0xf5c000823100a2) (w 0x1f8436586490c5e 0x305c5c386c90d06 0x179c361874f0f76 0x72c3c9899b0b3a)))) (q (q (q (w 0x1942007c20502e2 0x3c3d7402793a6 0x72e23c8910801f 0x7145d881cd0e49) (w 0x344c3858861083e 0x5641e38937152e 0x2acc2c385bd0ace 0x1cf20e6c171001e)) (q (w 0x18bc667841f19d6 0x159c0e6859d0d96 0xf1c49b8d130b7a 0x2a5c0598ab30b0e) (w 0x736007817102b2 0x81654b83dd0e15 0xb9210fc85f0e21 0xe3410682318236))) (q (q (w 0x8d641583450016 0x9dc07481530295 0x1c940cc88310b9e 0x1cf460b8775046a) (w 0x333c62086710f76 0x8142ce86cb0c5e 0x2cc0ac81cd0bce 0x2a5c2c3858f08f6)) (q (w 0x344c3a781711566 0x2b82007c7af001e 0x186c07a836b189a 0x52e36188070d96) (w 0xba45c88c831391 0x100a0a9c76d0e6a 0x325c0a940118022 0x2a0a9c76d0e6a))))) (q (q (q (q (w 0x2fe406581dd0286 0x664438832716be 0xba45c880530e4a 0x14e3ba87630e7a) (w 0xd6a024c5610091 0x15a42b3884d0bce 0x314c3c24143969e 0x3c0b885950ec6)) (q (w 0x78c1808b9482b3 0x87c3b481cd890a 0x10f41808caa840b 0x2f14071876310c2) (w 0x216c0e6421f858e 0x1f8410f41cd8eb6 0x73402c859d0d86 0x5641ce8143040a))) (q (q (w 0x5c403785950092 0x17d415e4049801e 0x2acc2c5813c80b3 0x126024870a80df) (w 0x5c43c280590ec5 0x78c03741438b2a 0x5663ac877d00df 0x1de20a1c143001d)) (q (w 0x2d3c2f38c670ace 0x1f8404541cd8f76 0x181c4e989388117 0x732102c63b0c7e) (w 0x167436181710116 0x1e4c03787628117 0x1a43ad406f8116 0x945b04069952e)))) (q (q (q (w 0x1d8c1af8b9105d2 0x52c02987750e7a 0x16742ca806f1176 0x960248143001e) (w 0x11ec0338b6f0829 0x5841e38ab3126e 0x3c0b880250a92 0x614098400f8f5e)) (q (w 0xdac5ba402581de 0x4fc07981308093 0x2a541d940538332 0x2944389406f8e5a) (w 0x2cc19382b91836 0x34d2045c20f0532 0x262c4e4413f8332 0x1cb44ae87548287))) (q (q (w 0x73630a872a8297 0x2e4493860f17e1 0x7340cc8831016a 0x1eea0e6cb190296) (w 0x19c40e68327109a 0x23fc2ce86cb0c5e 0x1d542f38678839b 0x1a545f4421f8e8e)) (q (w 0x1cf41d98b7a846b 0x14469a813101c6 0x8d41e48c4f0332 0x50e46781428493) (w 0x95e4e989390c1d 0x1674365862f00a5 0x21a40cc871c80a7 0x4fc627425b9182))))))) (q (q (q (q (q (q (w 0x333c0a5825b0792 0x18bc00780010e16 0x8c209fc59d0d96 0xadc119414b8426) (w 0x29a42e14231845e 0xb1412ec5890b1e 0x97e1a582fd0fb6 0x170c136c51f0585)) (q (w 0x7fc46789ec850f 0x38c07982050766 0x66469a8131016a 0x18bc1ce852b0b36) (w 0x15442ce86cb0c92 0x2bc20ffc29900a2 0x170a102c00f0002 0x27f446789f30a3e))) (q (q (w 0xf341e8800b083e 0x161c2c7847b08f2 0x35c40e825f0916 0x97e15385150b6a) (w 0x30dc20f83bf1515 0x143c22b846f08d2 0x60c3738493097e 0x1f843418131032e)) (q (w 0x1b2c36186c90c5e 0x154402880f50b3a 0x27ec1a587490e02 0x3c0b8820504be) (w 0x278c12e82be832f 0x5c40fe819684bb 0x17d4189803a832f 0x166c0cb8b6913f6)))) (q (q (q (w 0x3c0b8820504be 0x27c4460403b858e 0x65e3a487010aa2 0x17142b3856903ad) (w 0x2cc0cb85f50696 0x5c4102825f0076 0x12fc0be403b801e 0xf4424480af0926)) (q (w 0x46c098800b0306 0xecc1c680e3022a 0x1f840128733011a 0x167436586c30c5e) (w 0x1dac2a880510532 0xd0c4678b690e92 0x123443a89fb0696 0x3c12f8c610a2a))) (q (q (w 0x814153803b0b6a 0x50a046c17103fa 0x27dc1738aa106f6 0x2be3a487470532) (w 0x159c2b481f3047d 0x2c842e285ad0b56 0xa7a0a1c5150696 0x1ccc07183b3119e)) (q (w 0x14414c8025025e 0x50c380876b0e36 0x15442ce86cb0c5e 0x149a012c0b3015e) (w 0xd7c54487810b6e 0xb8417280af8576 0x1ccc361811b100e 0xa6410981850b3a))))) (q (q (q (q (w 0x2c38d899b1a6a 0x31bc3a487010ed6 0x37c06e80250bea 0x404680b30196) (w 0x5c4102825f0a2a 0x2722012c03b001e 0x15a4005841f13fa 0x16ac06580df0ace)) (q (w 0xd2c59089fb0b8a 0x814012877d0bea 0x960b8800f0a2a 0xa1c00589fd119d) (w 0x11ec23c83d11126 0x207424585870b1e 0x73201dc51501ae 0x66407a899b0006))) (q (q (w 0xc4c47f86fb0e2a 0x3c01d859b058e 0x5c4012839d040a 0x23602987248007) (w 0x1c2c02880f5039a 0xc4c47f899b0006 0x3c01d859b058e 0x5c4012839d040a)) (q (w 0xb1c189825d064e 0xe74102803b0b36 0x1c2a001c00f004a 0x50e00782050076) (w 0x1c644ae80530ef5 0xd5c193800f0e62 0x2341244053840a 0x14411a80530532)))) (q (q (q (w 0x1b2c317874f0286 0x3c000899b0b3a 0x8141ab83270006 0x3042000c171004a) (w 0xa64037405383d6 0x1bec10f87471176 0x22d4508800a80df 0x1cb42d68387152a)) (q (w 0x1bc45d8299047e 0x145437d821f0e8e 0x324549406f801e 0x325c0dd872505ca) (w 0x1dd439e829903fe 0x1445f4822303de 0x192403782270e16 0x7ac2ce86cb0c5e))) (q (q (w 0x278c4cd81d503d2 0xec2cd80030002 0x5c4012839d040a 0x96c3854001801e) (w 0x1674365862f0e9e 0x2cc007803b1336 0x94102800101ba 0x83c4be8c068007)) (q (w 0x1c62046c6ff0016 0x34d466781990116 0x1b2c338862f011a 0x233c03785510b3a) (w 0x14541aa82b30572 0x37c06580b3001e 0x5da037c20501ba 0x84c14c82e1015e)))))) (q (q (q (q (q (w 0x224438c8713053e 0x4bc0c1819901c6 0x333c3a780511a6a 0x1b0c31788070286) (w 0x266c09f859d0d96 0x2cc06e800300de 0xec28a848d0002 0x3c0b88025040a)) (q (w 0x82c68140018f26 0x11ec23c800b1126 0x354428a84850916 0x101a001c0d70aae) (w 0x9941174025807a 0x199c11f89630fde 0x81402c87848077 0x4a037c1710002))) (q (q (w 0x9d40448231004a 0x60c0ce839f0dba 0x21c437c86710d06 0xdac44386cb0d92) (w 0x3fc38886f70b3a 0x1c92009c357064e 0x19a41d080258332 0x4c3dd836b0092)) (q (w 0xd5c1938c8b077e 0x155c65a83430cce 0x4e46787750a2a 0xa7414d803b0015) (w 0x18f400982868077 0x1bc0018d4d16c2 0x78c645803b0212 0x155c6a88cb5040a)))) (q (q (q (w 0x4e00785150002 0xec29185b90b21 0x14542ab8cb503c6 0x189441887248117) (w 0x3e407a87bb0092 0x32543ba80b30aae 0x4c06e84810116 0x322c65a8d510212)) (q (w 0x410285570a2a 0x1c72009c06f001e 0xc9c1ab8669162e 0x1a4143836b0092) (w 0x1c0c6a8803b0c7a 0x16415381590006 0x5c40f181090f32 0x8146458557196a))) (q (q (w 0x4c00785150002 0x3d413a85388077 0x16ec15c8153045a 0x1c740cc80b3064e) (w 0x1894434406981ba 0x1a464a876d0092 0x2c38e820b0332 0xec05980cb01ba)) (q (w 0x56408487991176 0x148c00180130e06 0xa9c0f18c8b00b2 0x155c6a88cb5040a) (w 0x3c28a81710002 0x2dbc1f5840a8003 0x2a5c49b80cb0016 0x155410281eb02e2))))) (q (q (q (q (w 0x3c0008d49078e 0x9fc11b86548003 0x3e1b288628007 0x504009c06118f9) (w 0x6cc5428899028e 0x126270889c8077 0x2cda02cc0df12f5 0x224c55740698bee)) (q (w 0x22e26f84d900df 0x120a046c2f31381 0x317a057c48b043a 0x6a428240c989ce) (w 0x106c20e847481f3 0x142407fc4791566 0x1dfa084c50d0376 0xc6c052413f8002))) (q (q (w 0x16ac23c84850966 0x42428685ab0b82 0x4c451f8404814b 0x1b2c364862f0d06) (w 0x50e2ca875c8213 0x54e0d1818d0dc1 0x54c399818b0dcd 0x5c601c82e482b3)) (q (w 0x17d40bbc4d90149 0x1d742ca879e8317 0x136c639419790d6 0x75e536879e839b) (w 0x62c435875d0b2a 0x1c9a0f9c5f50b56 0x3bc5be41fd94da 0x816536873e83ff)))) (q (q (q (w 0x1d9210eca6d0e19 0x135410e8a250eae 0xe7427f81fd040a 0x17d42d5886b058e) (w 0x7cc0e781bd0306 0x7f453687be83fb 0x16ac0e681f30002 0xeac2e041cd8bea)) (q (w 0x7362fa85ab039a 0x65a0f9c86b0285 0x62c2fa85ab05e6 0x17d42d581f2832f) (w 0x62c0cb81d70316 0x1d944ad873e8317 0x143459b8ccd097e 0x17d40c581cd10d6))) (q (q (w 0x26520cbc1270b56 0x144c38680ff17aa 0x17041a781cd166e 0x40cb85ab0bea) (w 0x17d42d58adb0316 0x7a462c83b681ff 0x62e4fb82e70696 0x3fc2de8bb115e5)) (q (w 0xbcc2b241978bea 0x26542dc89530496 0x62c2c4858506ea 0x7362c38ab30bea) (w 0x40e68b930f6d 0x65c2fa818b06c2 0x171428f89fe8317 0x65e2fa89f70696)))))))) (q (q (q (q (q (q (q (w 0x119400ac4490029 0x10642fa8b251aaa 0x1e540268aa6839b 0xd8459387b1039a) (w 0x1c3407f85f5032e 0x3bc66a80011a0a 0x341440f870d0de2 0x60c1ce84ff0002)) (q (w 0xb720c5c18b03a2 0x31641da82930c16 0xa641a585f503d2 0x65e17389ab13ee) (w 0x2b8c50b84df164d 0x7463cf81cd88ee 0x3fc0e68d050286 0x65e0c581970bea))) (q (q (w 0x7440e68b8d0285 0x65c0c580ff0bea 0x35042a341439a0a 0x61439a418b8a2a) (w 0x137c53541978e3a 0x7465d8841e839b 0x73c07f85f51296 0x44c27e41d78286)) (q (w 0x25bc4ca83cb0ce6 0x14345d8851308ea 0x73c66080ff0bea 0x50c17889ab03ae) (w 0x50e594847481ff 0x75e2bc83ed0a7d 0x14fa0f9c36b1489 0x1b820fec5150aa6)))) (q (q (q (w 0x816035806518fa 0x81439a80130dd1 0x4e0a38141150e 0x8160f5896b1149) (w 0x226a10ec2590595 0x154c292421f8662 0x8be0518122844f 0x4cc07180b311b5)) (q (w 0x309c41842318262 0xab465e42358176 0x13ac20f424985f6 0x24ca12cc4f10497) (w 0x159c2e1425b8bca 0x7e41ed853684bb 0x1784566860083f3 0xa1e5198c3e84bf))) (q (q (w 0x22842a08af71281 0x47c47c428f8aa6 0x14fc13585828527 0x1b342e642978a86) (w 0xaa62ac8a46853f 0x23a159c3031661 0x2bf2047c4e7036e 0x136457e42b589be)) (q (w 0x1644258841e856f 0x278a165c51507da 0x7ac02982e7165a 0x14545b0829912f6) (w 0xbc62d78a6685df 0xc6411c838306b9 0xba4103822a85eb 0xc1e5d088cc8457))))) (q (q (q (q (w 0x164c38743118816 0x43c62843138002 0x2de05b86068637 0x169218fc51d090d) (w 0x147424543278a3a 0x116c25b8506865f 0xd3e02886ac8677 0x121a1adc0211129)) (q (w 0x7623b8021003a 0x227427984ed0fb1 0x13cc449402188ee 0x14fc227849c86cf) (w 0x112c22784a286eb 0xe0e0288a2a8703 0x291a1c2c0510211 0x11ec5244035806a))) (q (q (w 0xebe4e98bf2873f 0x89a1d9c4d91689 0x13b444942278a2a 0x19440183f68773) (w 0x644d243c1800a 0x7145438147090a 0xcbc4a440198386 0x70e2d284850b1e)) (q (w 0xf1c24e893707c1 0x122a0e2c4771622 0x674321432f879a 0x110425143c5809e) (w 0x137c5d88509026e 0xf2e51086688793 0xf6e22f891919a1 0x127407183d31029)))) (q (q (q (w 0x1aa21eec477113a 0xf7425f834f1362 0xf7600280e0869f 0x2b621efc1f51159) (w 0xee21f0c59f0a32 0x131c06743b989e6 0xf8e0ae8852819f 0x29c24f84ad0b21)) (q (w 0x11dc24280a78146 0xfd21f5c8930a2a 0x18221faca63165e 0x141a020c0470082) (w 0x32c42f14087810e 0x1960328a7e87ef 0x202149c1ad0525 0x155c5fd425184a2))) (q (q (w 0x46417043ff8a2a 0x3544a644018542 0x10161e8866081ab 0x227206dc0db0ff1) (w 0x2c2203caff1166 0x241ee40b182a2 0xf761b5875e82a3 0x1672121c2430745)) (q (w 0x28d423943a391aa 0x2de413788c2881f 0x21b2210c5a90bbe 0x10b623b801f080e) (w 0x20221bc36b15e9 0x20604c809d037e 0x32d221ec26f0b05 0x2da21fc5150aae)))))) (q (q (q (q (q (w 0x162416e40b7817a 0xc6412382628887 0x98e2a8859c848f 0x1c7a18ccb5b0865) (w 0x2efa219c7050176 0xb6c309445d838e 0xb92230c299057e 0x83c4a1826f84de)) (q (w 0x16444758cae88c7 0x8f428a829908f6 0x32c23044658476 0x1644190831d08ca) (w 0xc7614c851508f6 0x94c190c0cb0585 0x83c11f81e90a46 0x118618e82990a2a))) (q (q (w 0xb942c885d90879 0x112c14c80a30152 0x145423085410a86 0x148c12982c28147) (w 0x2b45e340a983d2 0x28c054823f08c6 0xa6428a8009063a 0x2c0f588ae8147)) (q (w 0x14542a0821304a7 0x1204292431d8146 0xe242c881e90152 0x118c17289410bb2) (w 0x94c1098543006e 0xc7405182990a2a 0x154450782628147 0xfc462b431d80a2)))) (q (q (q (w 0x118e23e88e488c3 0x1ee2232c46f19f5 0x11b600084678b26 0x1e7405185530f6e) (w 0xb2c1e68488890f 0x1014005811916da 0x121c1f884771122 0x121e46e82cb8532)) (q (w 0xb9422785d70879 0x48410984a50a8e 0x101606f84048913 0x122420284870015) (w 0xa6428a84770b22 0xd5416144058596 0x83c137448783d2 0xb2c14c823f0316))) (q (q (w 0x9be1898704841f 0x160a244c31f0585 0x1c3a247c5b3083a 0x12462c987a11176) (w 0x12443bf8bd30e01 0x124e2ce86c30fc2 0x62c11f857d0811 0x1d020c5c4850596)) (q (w 0x1cdc00084098b26 0x126e0f48b80892b 0xb740a582b902ad 0x8f42c185b10712) (w 0x28320abc2130532 0x1244380415982b2 0x5660ac86f90e22 0x1e1c39f88bb0f7d))))) (q (q (q (q (w 0x2640ac879f0e1a 0x149c6a6842b0862 0xbc4be82e70576 0x2d8c071811b0052) (w 0x55c458820f047e 0x37400582130a8e 0xcbc05980df01ae 0x28c2a985490532)) (q (w 0x106409484050596 0x14541e6849b0836 0xab40f489c682af 0xbc421e415998b2) (w 0x172c3dd420f883e 0xcbe2ce86c3100e 0xd7c10785790f6e 0x15c40ab85490532))) (q (q (w 0xb2c28a82130a8e 0x1252107c0a30aa6 0x1edc3dd832f06de 0x634389432f8ae2) (w 0x151c2a4832e8863 0x154c20282cb0a2a 0x84c107814b0146 0x124c3c5432f8532)) (q (w 0xcbc3c3813f0e66 0x28c2a984050a92 0x83c16e82e70296 0x107a09fc2130532) (w 0x4fc0a5c57905e2 0x55c16582130a8e 0x25d209fc5150532 0xa6409f82eb021e)))) (q (q (q (w 0x15a41a1818a827f 0x7ac02982ef0586 0x4fc00580df04e2 0x154c14c851502ae) (w 0xe62029c1290146 0x28e14c86d11002 0x1ef209fc9850f09 0x64439c41578b2e)) (q (w 0x224c290418b8dd6 0x83c5828226841f 0xb2e2a985151126 0x7b2177c5eb1715) (w 0x1f0430442f18782 0x344c3d7432f8b9e 0xf062f48c6a8733 0x2c2202c5571aa1))) (q (q (w 0x17c458340b18546 0x12462f88b92887b 0xada102c0df0409 0xdec0ac42b788fa) (w 0xdd61f6837482b3 0xe0a147c515051d 0x109434f43838a9e 0x8761b8821c884b)) (q (w 0x343a0d2c1a507b5 0xcdc13d437189ba 0xcde1ab816a84f7 0x3192173c2e719c9) (w 0x35c0e140d381a6 0xf6e3ad81c3860a 0x2cd223ec4e115f9 0x124e0cc836b1436))))))) (q (q (q (q (q (q (w 0x1b0224acb2b0ec5 0x1abc331449b86d6 0x291a24ec6250c5e 0x5341fb44a787e6) (w 0x13bc2ef43f78b5e 0x2a1c00544ad8b5e 0x35400b8b948967 0x4445a440d581ae)) (q (w 0x12de14c82e081af 0x183c4e980e71419 0x18bc2e7867117e6 0x13060cc859d0d96) (w 0x1954696804304fd 0x194411b860f13a6 0x19c430d88d9043a 0xcac19a80f101ce))) (q (q (w 0x16741ee83a30d96 0xe8c07884c1034e 0x8de02887cc8087 0x2a7213fc3cf0915) (w 0x19c421b432b92fa 0x24dc20f43358db6 0x19bc35586628747 0x10ac17843dd8cd2)) (q (w 0x2a3c4668311049e 0xcd458542f1844e 0xcd61b58b388623 0xf5622c83d50d51) (w 0x141221bcd070bc5 0x7bc21b44c188b2 0x10de29885350ae2 0x25c2267c0790135)))) (q (q (q (w 0x1134612425584aa 0xa740618aec889b 0xab615687628187 0x1d8a268c34b0ec5) (w 0xad420f44d38b2e 0x2cc58742b5856e 0x13562738510856f 0x290a26bc2eb0145)) (q (w 0x4d44a344d98222 0x17602e8a82826b 0x31f2273c5f30a79 0xbfc497405d80ba) (w 0x2ba227cc7630f26 0x139e27c879309ce 0x1eba27cc7ed13b5 0xb3c3dc81f50066))) (q (q (w 0x33431287e50b2e 0xce38580f50ec6 0x5dc0e6896f083d 0x13f60e4850c839b) (w 0x92a288c4e70e95 0x2c4423b889d13a2 0x2f2406b800a8497 0x286425940d794e2)) (q (w 0xbf40e78a7110c2 0x17d40e645178ec6 0x203c00541cd8696 0x1d8c0e684668697) (w 0x11b6236879c839b 0x1edc3c98511039a 0x2cc69241cd89ce 0xf0c235848b097e))))) (q (q (q (q (w 0x1de430b841e8787 0x1b3c3dd85ef0786 0x13fc23b84790f3a 0x6f439e80ed0306) (w 0x73428b870b1566 0x1eda0e6c7930a22 0x107a1e1c4e708da 0x211c27984ed1622)) (q (w 0x4a43b1880f0016 0x1e4c28883c30ec6 0x35e17e80d688d7 0xdcc3dc86a10f75) (w 0x4b2276c7e90b26 0x3b427682b7856e 0x1e9c0c980d70e16 0x145401a41938f6e))) (q (q (w 0xe643dd824b07ce 0x1fa42ce83730a92 0x18b436480ed058e 0xbec3a788fb0497) (w 0x3b43d387b70326 0xada0c9c0d70e16 0x35c385818f01da 0x11ac39e87930786)) (q (w 0x14443b181cd0f4e 0xf0c06b870b0496 0x1edc235873d0f26 0x1b4288876309ce) (w 0x11ac39e81930dde 0x14443b181cd0786 0x1e4a06bc4e70f26 0x1b6288876300da)))) (q (q (q (w 0x8cc10180dd0491 0x1f4c43280670016 0xbec09381d30692 0x19c5ed870a80cf) (w 0x35c23581cd0f26 0x158403685110ec6 0x2d9442a40678f26 0x1d8c17d8067075a)) (q (w 0xada033c0d70a22 0x1edc0c180ed0496 0x1c2c4308b0e80db 0x1cf406b806700da) (w 0x139c28883c308d6 0x4641a540678f26 0x11b40ac89d90242 0x2e443b1406d8f6e))) (q (q (w 0x139c036876281af 0x165403387750f26 0x1d8a033c4e70f6e 0x43cd406d9452) (w 0x145465d82268327 0x80e0f681cd8aa6 0x8ce1f880351485 0x92613b89a90735)) (q (w 0x3402125c05309a5 0x2c15bc5530a2a 0x1ee21a5c515116a 0x15bc5b3424b8496) (w 0x22d4680800a8737 0x160c11c8b670b6e 0x167c230847706ea 0x14542a9805317da)))))) (q (q (q (q (q (w 0x92c1b0879c8787 0x20cc1e143e780a6 0x14540c088ef07ce 0x6063ba824b0aa6) (w 0xac4150847f1579 0x92e2a9851508c2 0x253a0bdc4ef02f5 0x17c40bb43c385e6)) (q (w 0x93c00e81ec87cf 0x760298a8f044e 0xf4600e83d111e5 0x224c23183b30bf9) (w 0xf0c57c894f05aa 0x1adc2a083d1003a 0x14542a9853f07da 0x26e42e8894085ab))) (q (q (w 0x148c5b3824b0472 0x2be402985530a2a 0xa5c11c89408497 0x1e9c2f88af70736) (w 0x2be41c0824b085e 0x145400e83d105aa 0x1dd40c080530aa6 0x123c54c834a803b)) (q (w 0x92e11c823b1282 0x154c28a85f10736 0x17f216acaf900a6 0xb521c0c79b06c2) (w 0x92c5b342d5885e 0x14541c085f105aa 0xf0c2a988ef15f2 0x92e57c86a300a6)))) (q (q (q (w 0x2a3c12782b703d9 0x1e6a16ac22700a6 0xd2a1b0c3610be2 0x10741cd823b0b66) (w 0x14c28a83f30832 0x84c16a83c70aa6 0x92c2a0853f0d6e 0x23bc57c836105aa)) (q (w 0x84e02985530a2a 0x92e55e823b0b65 0x1dd40c0801d0425 0xcba00ec77517da) (w 0x34400c41819786 0x84e1bd89568033 0x22f216ac051069d 0x33b2197c4cd1082))) (q (q (w 0x5aa035c06b0366 0x296c209434b8682 0x2284154826b0056 0xaa628a801d058e) (w 0x107a190c29d0641 0x31f40a0427f84fe 0x2cc4186870a869f 0x16b41518abc86c3)) (q (w 0x446088800a8547 0x253a185c30b129d 0x14f2182c763060a 0x26f21c0c7a7095e) (w 0x70c3b141118222 0x2a0e1c70b0702 0x21b400f80c509b2 0x1934178438188ee))))) (q (q (q (q (w 0x34341e385150ab2 0x8ee11d82a485e3 0x129c326856b19d1 0x34345478227119a) (w 0x7416385150aa6 0x44408389bc8737 0x4462e982b7020f 0x188a086c10d13bd)) (q (w 0xf0e26683730312 0x1c02185c30b0f09 0x228c18585531752 0x154c3808b9b0616) (w 0x29c005430b8616 0x340411983751126 0xb1c23b8aaf10da 0x154c28a8361003a))) (q (q (w 0x8ce2cb8304814f 0x1ada11dc23b0295 0xc1600e82c7173a 0x6cc5428a7d069d) (w 0x8ce119870a869f 0x70c551811115f1 0xf34004823a8223 0xadc1cd83050406)) (q (w 0xb1c326883305e2 0x154c28a8361003a 0x44608881c31546 0x22142bd8c9d061d) (w 0x154c55185a90bca 0x7416381110e1e 0xc2c1ce81c306c2 0x93448e41118466)))) (q (q (q (w 0x9d44c280990102 0x131c086879c8103 0x1cf41cb81830da6 0xac002808114aa) (w 0x154c4508035148e 0x11143dc874f0a2a 0xb1c2b884530896 0xdac1198361073a)) (q (w 0xc2c08887bb003a 0x2a8c20c870b0386 0x65419740358386 0x107c32682ca8103) (w 0xb1c05384a7000a 0xd43858361003a 0x17f2002c5530a2a 0xaa4225841f11ae))) (q (q (w 0xd8428a8aa315f2 0xc2c1ce81c309fe 0x1608880050ab2 0x106c1e38d331199) (w 0x1438583610c9a 0x2af201ac5530a2a 0x160c23c823d054a 0x107400e82c70b56)) (q (w 0x13fc57c864d0bfa 0x1c2c1858111073a 0x129c00481c31546 0x107428a8553006a) (w 0x741638361000a 0x1082002c70b0702 0x3d452b40358bca 0xdac35c82c88133))))))))) (q (q (q (q (q (q (q (q (w 0x43619c8492814f 0x17f2088c90b083d 0x2f3455e85230b6e 0x167c24282af0576) (w 0x70e28a85a505fe 0x80e2c7848104d9 0x89e24582bb044d 0x17f41a182030b85)) (q (w 0xf34054814b047e 0x161c2c782270902 0x7f445082110386 0x16942cf82ff0a2a) (w 0x89a0a5c8570aa6 0xfbc23c894f1126 0x1502108c8570296 0x84428a85530386))) (q (q (w 0x52e42b814b0072 0x8e424282bb0399 0xe4449828f08f2 0x4a428a825307de) (w 0x154c5d3894f044e 0xabc12581cc8073 0x70e4a784850576 0x43638f810d0efd)) (q (w 0x43407a80a70f09 0x1b3c30e410d8d4a 0x71c04c80a70efe 0xa44086815d0362) (w 0x70c2c784810152 0x15c40f7850b0306 0x2c0420e89fd088a 0xe414b81fd1142)))) (q (q (q (w 0x2bdc17f87b90f76 0xf344b98963174e 0x154c129894f044e 0x4a4002801d0a2a) (w 0x30da01cc14b0566 0x1d8a053c8c11226 0xce445640398072 0x162424440a98332)) (q (w 0x11d2086c5db0fea 0x52e495816500ea 0x1d8a0d8cbdd0ddd 0x3c412b41c381ba) (w 0x33a410a41c78ca2 0x112c2be88a10452 0xe4153801d058e 0x11e42d58abc839b))) (q (q (w 0x7f4579820e83fb 0x11ec15141fd854a 0x1994316812e841f 0x168c2ad830e8423) (w 0x49c00e82c70b3e 0x85601c82a7000a 0xf1c46b81cd0745 0x253c2a985151a92)) (q (w 0x240fe41cd887e 0xa5c2c183f3047a 0x83c00541fd8a2a 0x15f4657823f0416) (w 0xa9c00e82c703fa 0x10fc2a985150072 0x2aba0e6c1cd080a 0xdd41ff800b07d6))))) (q (q (q (q (w 0xc3c20281cd08ee 0x14542a9894f1546 0x28c418b82150bca 0x14093801d058e) (w 0xe2002c039054e 0x292a002c0050a7a 0xc0c3b1401d9676 0x2962f880a48073)) (q (w 0x45e23f8117093d 0x1d8a0e6c199163d 0xbfc3b141fd8692 0x1f7c22588c28417) (w 0x26cc3b1420f89e2 0x89e27b8d46842b 0x2ba114cb431a71 0x27343b140af878e))) (q (q (w 0x8ee26284c08467 0xfd2125c91b0ec5 0x1d8a126c41d09d6 0xc9c5ca426d853a) (w 0x29da13ac4850916 0x3741a5428f85f2 0xa5e17e876281bb 0xa760cc80bb0555)) (q (w 0x1d8a151c4fb0ec5 0x79c3b142a586a6 0x7760ee876283cf 0x1d8a154c7dd0ec5) (w 0x1f3c3b142ab8582 0xace3e88762855f 0x1d8a15bc2bf0ec5 0xd1c3b142bb85da)))) (q (q (q (w 0xb061618762857f 0x1d8a161c2c50ec5 0xa9c07042c58fa6 0x36606c876281c3) (w 0x1d8a063c0c70ec5 0xae43b140cb8196 0x37e06f87628573 0x1d8a164c2fb0ec5)) (q (w 0x7843b142cb8602 0xba6174876283c3 0x1d8a175c2eb0ec5 0xa6c3b142998532) (w 0x78e0f187628537 0x1d8a0f4c1e90ec5 0xa9c18a41eb83d6 0xbc6153830e85db))) (q (q (w 0x1d8a0f6c2a703d9 0xd543b142fb86ae 0xbfe40e876285fb 0x1d8a180c9010ec5) (w 0x236c3b14303922e 0xc2e1a08762860b 0x1d8a187c9050ec5 0x1b443b14315933a)) (q (w 0xc9e4678762862f 0x1d8a197c9870ec5 0x25ec3b143419302 0xd1e3a987628687) (w 0x1d8a1a4c6210ec5 0x26843b1434b934e 0xd564ec876286a7 0x1d8a1abca130ec5)))))) (q (q (q (q (q (w 0x28643b1436193c6 0xe06413876286eb 0x1d8a1cbca530ec5 0x264c3b1439b9122) (w 0xf4654d87628747 0x1d8a1f5ca710ec5 0x240c3b143ed9636 0xfc6435876287df)) (q (w 0x1d8a1f9cab70ec5 0x25243b143f59686 0x1016407876287ff 0x1d8a209c8d10ec5) (w 0x2f6c3b14419978e 0x108653e8762883b 0x1d8a21fc8750ec5 0x24243b144538fe6))) (q (q (w 0x118e602876288c3 0x1d8a235cbf90ec5 0x9c43b1446d97ea 0x11fe1538bf684e3) (w 0x1d8a240cc3b0ec5 0x316c3b1448998ba 0x124e6508762891f 0x1d8a1c5c38b0ec5)) (q (w 0x29cc3b1449f992a 0x12be6468762894f 0x1d8a269cc7f0ec5 0x23fc3b144d997fe) (w 0x13ce63a876289db 0x1d8a27dc7db0ec5 0xa9c67e42bd857a 0x36153800c8a23)))) (q (q (q (w 0x1d8a118c2310ec5 0x2e2c3b14205840a 0x14661538adc8a2f 0x1d8a28dcc650ec5) (w 0x4a43b1451d92a2 0xc6e18d87628253 0x1d8a28fc8230ec5 0xe7c3b1422b8456)) (q (w 0x14e0298762873f 0x1d8a177c2ef0ec5 0x28c3b1415982b2 0x94e12987628147) (w 0x1d8a18cc2a70631 0x327c3b14487890e 0x54615381508a4f 0x1d8a02cc0590ec5))) (q (q (w 0xcdc3b142e785ce 0x12de25b8762866f 0x1d8a294ca3d0ec5 0x34c3b1452b972a) (w 0x35606a876281a7 0x1d8a019c2a70065 0x135c3b1452d911a 0xc86190876289af)) (q (w 0x1d8a09ac1350ec5 0xd3c3b140c38186 0x80e1018762869f 0x2ba086c10d0ec5) (w 0x9d43b140af854e 0x37606e876284eb 0xb3a153c5f307c1 0x25bc0e842118422))))) (q (q (q (q (w 0x22a41c541d18bea 0x162c44b43e18616 0x1054016839b04a6 0x273a016c39f0816) (w 0xeb4139439f8d62 0x8f611e835d05ea 0x303c25a86870b31 0x68451d883b0476)) (q (w 0x8ee3f086a707ae 0x316417182710d75 0x1ddc0f78299062e 0x1d442a789cf0a6a) (w 0x1ea411d8787083a 0x8ee34c86b307ae 0x118217ac02911d1 0x18a40c0435d839e))) (q (q (w 0x606334866d0fc2 0x60459c8697187d 0x131c0d086870d12 0x349a0c0c4b9096a) (w 0x193c3e0860913a6 0x9dc2e78365187e 0xf7424e8b390d2e 0x60626381a10302)) (q (w 0x55a05ac0b51a4d 0x19c3c243dd8b2a 0x5260a4800a80cf 0xfac02e88610281) (w 0x224a02ec297036a 0x11dc5578aeb0766 0xfae1988a448767 0x2ce413b8697001d)))) (q (q (q (w 0x226454b400f8342 0x2c74032840d07ca 0x159c1ee43e5878e 0xf9420f83ed0632) (w 0xf1c02a84150aba 0x2c7403284790b16 0x2bc2ae815680ab 0x77c215856e815f)) (q (w 0x162c1e3813d106e 0x107a057c0af00aa 0x1654057413d8882 0x104446b813c815f) (w 0x15743a5413d8b16 0x1941e380af027a 0xfb458e847900aa 0x2643b740559566))) (q (q (w 0x164c3794065850a 0x4f601b8170815f 0x331a04cc0991191 0x1cfa0abc1ef03ea) (w 0x25e20b8c7bf0d9e 0x2752142c12d03de 0x23cc1aa431999ba 0x1014065800a87bb)) (q (w 0x179457443e5961e 0x20d417681c287db 0xbb62c38589090a 0x3e20f3c1e70581) (w 0x83c03740f988be 0xda407e83ea880b 0x1b1c1b78a1a87d7 0x1036077815a8817))))))) (q (q (q (q (q (q (w 0xb02121c24310e1 0x139c38642c183d6 0xfe402a87050002 0x134451344159666) (w 0x23b4593442b8bea 0x2b6c00a80e088c3 0x161c23d8b6f0c2e 0x2acc4768a9708c2)) (q (w 0x17d420a81270856 0x1654692879e802b 0x1940c183ab14da 0x55a070c1bd058e) (w 0x9cc141874f0b2a 0xd7c3f282cf03de 0x8fc09687eb0c4a 0x266424885690b5a))) (q (q (w 0x3840abc5c50b82 0x1144227844900ca 0x60c16384bf09be 0x3862fa8bb1037a) (w 0x9ca0abc5f502ad 0xea41d68995050a 0x60c163806502ae 0x14642514157837a)) (q (w 0x11040ab8ae3050b 0x3842848447088a 0x17d45d881c9162a 0x7fc40f40e18166) (w 0x16543df879f0e4e 0x10cc000872682af 0x337c53681570176 0x11dc2e083a90756)))) (q (q (q (w 0x72407084850b0e 0x2c541ce84ff1762 0xeac24840e18bea 0x55e2fa8a6d1762) (w 0x142424284410509 0x137c571847709fa 0x55c38680010e0a 0x3862fa8b1501c2)) (q (w 0x55e23b81770fb1 0x55c0bbc0010f39 0x2e8a0e4c0e10bea 0x542fa800515ce) (w 0x2c9a0e4c1c90f6e 0x7fe20d80e10bea 0x29e69280a7032d 0x29c38187e30019))) (q (q (w 0x1d3c1df809908ae 0x24dc6668513097e 0x29405983090756 0x17043a5843d14da) (w 0x7fc20f85ab15b6 0x38400a85f50f3a 0x3842fa81570392 0x17042d581d0801b)) (q (w 0x26600681cf0bea 0xa3424280c50109 0x2ca423a82511482 0xd444ca851315ca) (w 0x340e78099067e 0x3600a85f501c2 0x73c14b8861094d 0x13440e84085801a))))) (q (q (q (q (w 0x6f42fa83f10b56 0x3415e4099801a 0xdcc51640a58bea 0x1cdc0288065030a) (w 0x1e3438287a30e3e 0x21340428015058e 0x342fa843f09a2 0x12440b840158132)) (q (w 0x2943a780150002 0x26400684d1109a 0x4a415a800a802b 0x545578ae3177a) (w 0x13442fa83f10b0e 0x3d40ad400d801a 0x19607a849a802b 0x21841ad86bb09ad))) (q (q (w 0x61c1f5408580fe 0x24cc23f85c08133 0x2fec3a740a58b52 0x3b41b987ea814f) (w 0x183c12440c5831e 0x12bc16e40e18a76 0x164c38641298532 0x5c624f874e82af)) (q (w 0x39e07380f10c05 0x11605e80450cb5 0x303c02389b5081d 0x18b43558133025a) (w 0x337c2568b70817b 0x8ba0c2c5e50b52 0xe8c125800b022a 0xf843008362832f)))) (q (q (q (w 0x7261fa879c837b 0x146a0e8c1e30e9d 0x1eea0f1c3e303fa 0x1dd4392873d0786) (w 0x34e0f580d283ff 0x21ea0f5c15906a9 0xaa41de83b70536 0x78e14b81c103c6)) (q (w 0xd1a124c29b0649 0x6d427f86f10bf2 0x9462688377052e 0x12ec2638c811111) (w 0x6d442e8727033e 0x1ef40fe82970392 0xafc12887bf09a2 0x6d60da82a284a3))) (q (q (w 0xed2142c589056d 0xa361bc823f12da 0xa8e14b8a750f6d 0xa1414685e908cd) (w 0xa8c27d829b052e 0x7220f4c51b03d2 0x1543ca428d8002 0xa345dc87b68537)) (q (w 0x12ec0ff428d8f72 0x1d3a0ffc7a70e4a 0x7a40ff42a3961a 0xa6428e428d851a) (w 0x12ca146c297051a 0xa5c2fc80c301a6 0xa340f181c103d2 0x30e14b828d09da)))))) (q (q (q (q (q (w 0x2a1c0a08353056d 0x73c0e4848d052e 0x1dc2061c1b50186 0x7243d687390d9e) (w 0xd741ba800a81a7 0x6d614b81cf150e 0x123409280ad0909 0xa5c0a08a870392)) (q (w 0x49614b834f039e 0x2f2c06a8a8700e1 0x6d409281cf052e 0x114c06a8cb8824b) (w 0x49609282971796 0x6d606184d108cd 0x2b220e0c4950f6e 0x1ddc393873f0976))) (q (q (w 0x7a62c9872683c7 0x34a128c2510f51 0x2f5a069c1250b8e 0x70406987ad0bda) (w 0x30c26887b9024a 0x17b40da81e281a7 0x13443dc81fd0392 0x34e06980c30382)) (q (w 0x7fa0f1c29704e9 0x30c26887b903fa 0x1c2069c0d3024a 0xd3c543814701aa) (w 0x30c1d8829700ba 0x17620e81c101a6 0x1c60f181b50535 0x9443a1823b11a5)))) (q (q (q (w 0x1c9c24684f30f76 0x78c3d883d703fa 0xa5c06182ad0426 0x1c40da805d0532) (w 0x6d40f187a90392 0xa5c09a8bca80e3 0x174082810f0016 0x73c14b814100e2)) (q (w 0x16c3a7405d80e2 0x176430805c80b7 0x1ee2038c1f511e1 0x30e02e85971772) (w 0x194a069c1dd08d5 0xe841d2836504f2 0xc2a06ac2771826 0xba414c82dd0402))) (q (q (w 0x1d40308094824b 0x43c08282690016 0xcbc09286bd05ba 0xa64152830b0712) (w 0xbac14c851d05d6 0xb1c26983150dc2 0x5c54841b58b8e 0xc5c005838b00ea)) (q (w 0xb742498115061e 0xa6415d83a30496 0xfcc00540178722 0x20d40e0c11b022a) (w 0x20c10b41c98532 0x13d4149817f0472 0x18042ee41cf8722 0x78e17680dd04d6))))) (q (q (q (q (w 0x1e40e787050002 0xb940bd8227083e 0x7f638683910532 0x72c4aa857f04fd) (w 0x5cc0de827e83ff 0x2c03a80010396 0x46c08a87050926 0x72417481fd023e)) (q (w 0x1b7468580170e1a 0x6540d481b5116e 0xe740c184ff0342 0x1ee41778156802f) (w 0x6d600b870717ca 0x55a0dec46f099d 0xb820abc2c711c6 0x164c10b870d0576))) (q (q (w 0x55e14c8157071e 0xc0c15d82451359 0x164c15280770e1a 0x178a0e4c2990712) (w 0x107c3bc81690962 0x25c234846f0b02 0x5a6018802b00ee 0xa442328be10139)) (q (w 0x23ac11f8249029e 0xc4106830b02d2 0x55c0e482e50056 0x53e37b839d0532) (w 0x119404e84690221 0x9942588c00813b 0x5940aa87790472 0x24049846f01ba)))) (q (q (q (w 0x16bc20f40938386 0xa4413284551802 0x25c03b80790ef2 0x24e0e1809d0126) (w 0xbe01780370052 0x1b740a786f7073a 0x61c2e38c4b0322 0x5c38381b50df2)) (q (w 0xa9445440378306 0x27644f800a812f 0xdc04e8233000d 0x312c3838183029e) (w 0x61c37b80170b8e 0x6d437c81910dba 0x2c0558248802f 0x25c1628285047e))) (q (q (w 0x4a415981250402 0xba437b8493095e 0xa2c0ee822a806f 0x81c02b82dd0712) (w 0x1b7400b82e9006e 0x6d437c81870322 0xffa00bc1830532 0xde175829903ba)) (q (w 0xcbc08280d70015 0x5c18d82eb006e 0x11b44a28488806f 0x2a04bc2eb00af) (w 0x25c08781050842 0x60c0ce81870dc2 0xdc00b82eb062a 0x27609a86ba812f)))))))) (q (q (q (q (q (q (q (w 0x25c1758853028e 0xdc02b80170306 0x5e0c1801705d6 0x5fc240808918d1) (w 0x1c4c62384e90722 0x60c14c82c7039a 0x5c0cc818d0b8e 0x15e5dd8408806f)) (q (w 0x136c27281bd083d 0x9ac125873f00ae 0x85c55a838f04d2 0x37202bc299188a) (w 0xe2403b838f0306 0x60c02b82e502a6 0xa6401b8c4502a6 0x37202bc017031a))) (q (q (w 0x25e1c4838f00ee 0x4f401580310125 0x54c02b809705ca 0x60c1ce8299188a) (w 0x2a015c037002e 0x12bc10382af018e 0xba424082e1065e 0xae14c80370056)) (q (w 0x107c0c9807903c5 0x89c24081cf0f52 0xe445ae817b0496 0xac39086eb0e72) (w 0x49c0c1839d0532 0x6640c681a70346 0xb6c1f9402b802e 0x1782018ca950532)))) (q (q (q (w 0x3640ff82650c02 0xe4414c82dd0576 0xe2c18581e6806f 0x64c0b9803700af) (w 0xc416e82bb0f52 0x1d406c83910532 0x1bac39c811f152a 0x34c1c540318e42)) (q (w 0xba409282dd0402 0x118a01bc3910532 0x1d620f850f0852 0x161c03a857f00ad) (w 0x364274834d15be 0x1d606c82c080af 0x24413980c90529 0x1d62e880750616))) (q (q (w 0xe2c185807b02d5 0xe7406c80751992 0x60c27483f700ae 0xf3c5f3825280af) (w 0x142a03ac56501b2 0x15c20f807516de 0xdc14c82bb05b6 0x46c08a800b07ee)) (q (w 0x664015803109d2 0x5c0d181a7031a 0x15e1c8839d0306 0x161c29482b108c5) (w 0x36402b832b05ae 0x46c08a80370016 0xc414c84e90722 0x69c0c681990056))))) (q (q (q (q (w 0xde1ce80170346 0x2c8c20f84e518bd 0x8bc05580ad149e 0xbe01780070016) (w 0x70c1cb82010251 0xe7414c802f05d2 0xc401b81530466 0x69c0c681990056)) (q (w 0x60c00b81270346 0xbbc0f4402f873a 0xbc3898be50e52 0x6340cc802b0062) (w 0xe7400b81a3034e 0x61c37c401780a6 0x10c437b402b8332 0x634383402b8056))) (q (q (w 0x1c4a017c8b70e72 0x1c1a018c1a1032a 0x1b8201bcd0b19ce 0x1c4c005819d00c2) (w 0x2c03086de80af 0x41402b81870322 0x60c0a08a87028e 0x32b202bc2eb10c2)) (q (w 0x15e175805710c2 0xf8c17581830281 0x51c175809d00ae 0xbac02b83e30306) (w 0x10845b5818a80af 0x42c08781050016 0x15e02b82eb0306 0x15c00b82eb091d)))) (q (q (q (w 0x8cc382405790c2 0x18602b818d0626 0x1842c984ed0e81 0x25448f822280c3) (w 0x2c365801b0c92 0x7bc13482610b3a 0x1d3c54b839900e6 0x75408d812505ba)) (q (w 0xc1415b8a51071a 0x70c1cb88bf0556 0x15c0c1829904de 0x1baa030c23300c2) (w 0x1c1a039c6dd034e 0x264203ac1a30352 0x1dc005830310f6 0xe1c06c80c70616))) (q (q (w 0x123c1708341192e 0x1de14c87a90496 0x1c3412583ef192d 0x5c0c18077034e) (w 0x1d4039802f00c2 0xd0c005406180ae 0x70403040738926 0x18602b8299005e)) (q (w 0x11a423784710295 0x2a5404480d914be 0xa641c682dd04c2 0x1d414c839680eb) (w 0x1cfc0c6870c80eb 0x1d40c6873c80ef 0x15c385818300c2 0x46c08a807280c3)))))) (q (q (q (q (q (w 0xa6436e81910df2 0x1ce030815d00ae 0x18403981c102a5 0x70c24740618532) (w 0x1c32030c061002e 0x9ba039c7270332 0x94385407589c6 0x1c7a012c05700c2)) (q (w 0x164c03940618002 0x1ee02b80250576 0x1ec39484e300c1 0xaec03980370332) (w 0x1cc03a8057004a 0x9415d8057006e 0x18602b870a806f 0xdc14c81c3090d))) (q (q (w 0x107c683825c80e7 0x24544af8acf041a 0x325c08d82fb0386 0x59c00d814880eb) (w 0xbec293833706c2 0x60c1ce807300ea 0x9415d82e900ae 0xb640bc401b806e)) (q (w 0x1f406e407382fa 0xb9203ac38d192e 0x5cc0ba809b04c2 0x1e4527807501ba) (w 0xa642878371083e 0xdc0c184d50386 0xe7400b801b0bf6 0x1ca03ac0250576)))) (q (q (q (w 0x2c0a684dd0106 0x1d4237814b083e 0x70c45f845d09aa 0xaec2fd80370306) (w 0xe7400b801b004a 0x5c05786f0802f 0x68c01282bb0036 0x1840d387a700c2)) (q (w 0x5c2c98076802f 0x6e02b80250576 0x1d0400082330e6d 0x1dc030818d0036) (w 0x9415d80170056 0x2b8c005401780ae 0x296200dc47715fa 0x17441440258416))) (q (q (w 0x15e0028c0c806f 0x4d2030c00504b5 0x6ec26a40738272 0x1de14c82e680eb) (w 0x97a03cc4c507a9 0x174042407b800a 0x20e0d683e080fb 0x1d3a042c2390479)) (q (w 0xa243a74089861a 0x24e0ee874e8123 0x1d3a04ac2830e9d 0x158c3a740978abe) (w 0x2762ab874e8137 0x1d3a055c5610e9d 0xc243a740ad85ee 0x31e164874e815f))))) (q (q (q (q (w 0x1d3a031c0630e9d 0x7843a7405f80be 0x34e174874e8193 0x1d3a06bc2010e9d) (w 0x77c3a740d98412 0x4160f2874e81bb 0x1d3a085c2070e9d 0xe43a7410f8596)) (q (w 0x446116874e8073 0x85a08dc21b0431 0x86c0f6411f8436 0x4a610d82f0824b) (w 0x1484292824f0249 0x4d604485a4824b 0xa09cc0390b49 0x15ec03d400393c2))) (q (q (w 0x30c3c1407b8726 0x168a09ec0050e12 0x128461182e30baa 0x140898a7905f2) (w 0x216408f414995d6 0xb7c04b838f0baa 0xbe460e88ef05c2 0x4d20a5c0050226)) (q (w 0xe41514135812e 0x53e04d85a4829b 0x163c23d828f0015 0x55623b840482a7) (w 0x27428a81051149 0x55e1bf83dc820b 0x4e20b2c3e905e9 0x54c18f41398136)))) (q (q (q (w 0x9c4296886100fe 0x24f455c800a80ff 0x5a6056814e82cf 0x2a02092c58b0249) (w 0x99c08f416b88ee 0xa8408c840105be 0x47e0e884128233 0x44616e82470221)) (q (w 0x5ce1b685750b95 0x15741e381250905 0xab406b8076824b 0x224c3304077857e) (w 0x3407f876c82eb 0x138423e8b3e82f3 0x2bec2f0844b02f7 0x148a0bec4e108ee))) (q (q (w 0x2a0bfc56901ba 0xc0202dc05b00c6 0x32415540638126 0x42c09084b68317) (w 0xbf4031410b81a6 0x5c37f406381a6 0x35c1934121834e 0xe2447982dd042a)) (q (w 0xa6406980631002 0x51c081805a80c7 0x128c1e9839e8207 0x260c110418d81c6) (w 0x1674365861b05a2 0x63c380419183ea 0x6340c840bf817e 0x18e40ed418d8a9a))))))) (q (q (q (q (w 0x39e50580e70256 0x4ae58882590389 0x170c217857f083d 0x70c17d80830396) (w 0xc8a041c5a906ae 0x20c3928c0f0876 0x424254804d0dde 0x12342e38505010e)) (q (w 0x1aac36186b108ee 0x1ebc0b0859d0d92 0x23dc50e40838e7a 0x14c4043c3d307f6) (w 0xd7c2f185710106 0x1b0c358862f0b52 0x186c52e87af034e 0x20e0b0859d0d96))) (q (q (w 0x30a2026c04d0cad 0x1346968403004e 0x38c07884a507a6 0x307c12181f7059a) (w 0x1ebc041882d0ebe 0x165423b870b034e 0x19c42cd86010eea 0x1b0c35886cb0c36)) (q (w 0x8a42ce86c90d06 0x1cf2013c79302c2 0x13d4026c70b14ba 0x1b2c30d8775004e) (w 0x1e9c0b082290b3a 0x8a438540278f0a 0x95c0fb86508107 0x20b43af8c1f03f2)))) (q (w 0x10fc1af85710e4a 0x186c33888771186 0x1b0c35886cb0c5e 0x165423381a70b3a) (w 0x1ebc3ba804d09ea 0x1b2c30d80270106 0x1e4c0b082290b3a 0x9e09587850f4e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979533911),(1,115457101507427527786037264),(2,2040039),(3,963857191877664901),(6,139103321989175),(7,53171695937603870008635611007513075741),(8,99135754459968181027012613),(9,55616491349508640773226512),(10,28412966809694823700963348),(11,100609676443681),(12,123707407442073),(13,14899929234),(14,9445881521098660233415),(15,1720453),(16,14429708438),(18,139104932601908),(19,631418941535281505883193810984),(21,711654513232584737),(22,1044949476249731124),(23,1008893188150665249),(24,711654509541597217),(25,45942391126551853416054813),(26,140204713124062),(27,869264005636980760),(28,136901613223976),(29,101165741318289),(31,139644487065687),(32,1787969185918369801),(33,314473343821889584590173216793),(34,18135842833758628912242693),(36,140202833797270),(37,77078356052819889910890526),(38,1396202756104527927),(41,15503646772),(42,1646745),(43,1121518367436030152),(44,101167016222772),(45,84122438541352),(46,12953264180),(47,110510113611816),(48,1148557009912053934),(49,9408979006507377393704),(50,38387195193896964582727705),(51,589888),(52,136904298733751),(53,9187383872848443678865),(54,106115154288692),(55,14631493838),(56,2109625638609076444636702149255176),(57,689133765310586932),(58,1153045213557809297),(59,869298644212678696),(60,31435650370187261385113608),(61,77077544405123038908375199),(62,12282175540),(63,136901479833652),(64,4685909887870908629023),(66,5172638442649035714316601402818702),(67,693313525315266349264569368601),(68,136901614051368),(69,15101321431),(70,9187347844052699832470),(71,8301967165713808564359),(72,106114751766568),(73,95118829191208),(74,106114751782952),(75,16712015912),(76,3210026233041367851037),(77,136904835670056),(78,15638257704),(79,1918587497101152796676),(81,7084378487251285475380),(82,633902378470203568135435681845),(83,8560329705974397984808),(84,38388006751547118584045593),(85,15638011944),(86,136901614297128),(87,136902151184424),(88,968376734893375635),(90,3468379716619109343251),(91,1769943792292634630),(94,8701468186055689696468287898198036),(95,552186244368318229646720630817),(97,16711688345),(98,4685909874124731392020),(99,106115287646248),(100,90718635196456),(101,10000425012),(102,84628017354219986402648089),(103,4685909891718998056985),(105,101717106917416),(106,123624471543795897587802144),(107,100617059360808),(108,127005875298344),(109,10537312390),(110,11611185192),(111,10000310324),(112,53174799220542074362465852181838970886),(115,6003850750833714470338859465105429),(123,1842001386330562566),(124,12986944728737325260817),(125,4575211414528572620828),(127,139103321989303),(128,25993897505195122300600324),(129,55616491376532992619085864),(130,15503237160),(131,1040453574142926980),(132,62644372528673860516952405679890702344),(133,968374534258720808),(134,633902377916814773215571378228),(135,101715093651496),(136,574461306762619314506298589224),(139,122060220391571),(140,69521167556555819269013545),(141,1035927981061619753),(143,828762946682650664),(144,5608247083309310836769),(146,1121506816992649257),(148,7084382990301290471465),(154,16711360552),(156,136902686965800),(158,136896043286552),(159,105562780344361),(161,9445872491357806330000),(164,631424683600860768444978765974),(165,9408960992108868944025),(166,16710533160),(167,136902688047144),(168,702645114753835061),(169,9187428908844314689668),(170,1153061709319717079),(171,9408807857626910064692),(172,106115691372596),(173,28412966809682178847457300),(176,126457259958377),(178,118210989990023),(179,7932928714643803881604),(180,136902688038952),(181,1035946125218201734),(182,38386863039891104856227862),(184,103366374359080),(185,1720444883556638767),(186,119861197521044),(187,16980295801),(188,1139534414206214216),(189,77077507516134644034158792),(190,77380661330765482835902654),(191,1139538264241578024),(192,2576106208142118839890548996939801),(194,1148557009912053919),(197,6789203541231573303336),(198,8377266591294230477653911045333033),(203,616558824106055749874933071924),(210,29319845655362828647956497),(216,109960827248721),(225,10537312308),(227,381128381475420285982898465800179585048594),(232,11073388584),(235,9408884439714182652111),(245,106115154231348),(249,4685765761687045275670),(253,886453928013460628651850924038),(257,1067469123385524276),(258,127555697942580),(263,9445881522746920943823),(264,2029312998639262662664),(266,846777896961876020),(270,1396185707164606511),(271,4685909879623765975069),(280,693302039339739658793443860488),(281,14429691956),(282,255041944922882352690147565590),(283,240188780772654411993527296020),(294,1148544363515273416),(297,1044959368162885684),(298,130302598029444),(300,140202699579596),(305,206716306792489),(310,12013690932),(317,11806479192864682352657),(323,38386973868998526354579500),(332,12282388532),(334,96725429056282854917644313),(335,572008833883758614),(337,16711614504),(339,1139547608144421021),(341,828760198978109492),(348,103916265185332),(349,136901614297140),(353,846777896022474804),(361,31133049917342388060495894),(362,4361238031037259339522879969820697),(375,1148554809278128180),(381,139100905775156),(383,14094114868),(387,1135034664614502596),(392,38386973832963681350393873),(396,140204712902849),(398,4464440867097980248089),(400,103365100068916),(403,139100905914420),(406,37782252628212986168188974),(409,37781330218940160975093792),(410,96718751479049958212427805),(413,12987070831176427577376),(414,106115557081245),(418,9335178501820867928221),(420,14094147636),(421,84121633194036),(423,6789117975588439728180),(427,118210654609460),(428,572010484359241759),(435,1004422578101067935),(443,106115691282591),(448,140204712665140),(449,89464311009554755215458329),(450,62644372528673860516952405680494739481),(452,140200551833772),(458,864796144030818462),(461,10000318516),(465,1121500773101920308),(467,9408978994412817670304),(471,6490532021997884431945185305468934),(473,15101255830),(476,122609976516767),(480,1148557007093506231),(482,2109551357672841570808838131785745),(484,9445746393866841825433),(485,1445725305683058743),(488,1148557009911996468),(492,3468379739159299039239),(493,1121506268646277172),(495,38387195094810625283792928),(498,118210989965364),(499,1139547610023682263),(501,26296534901074885502820381),(502,140204713124041),(506,14429659188),(512,968375087236694163),(515,122060220309636),(517,4685864843627962040351),(518,28412966809682179250135060),(523,224306412503116),(524,14093959220),(530,4575211414528773963804),(534,1818839),(538,1687700),(539,7261734054629727131314445500604486),(540,1612345848116158543),(541,108211847831768195266109472),(542,139104932864148),(543,140754468184116),(545,1130507972424163494),(550,126457260597391),(563,2064505),(569,980554901272057160655507292189),(574,1148541614467727495),(579,1139508573870653492),(584,139104932864188),(588,103367843486942513972305945),(603,828762947891413044),(608,12986944728737727979552),(616,139101174472756),(620,1139547610493231156),(630,139100570230836),(636,572010482681241625),(648,7084410015748688412725),(651,140754199961652),(652,5756068781163868618805),(655,136904298733620),(661,950360687451996212),(662,136904768413748),(670,2064437),(674,1153061709319495839),(677,126451958227017),(735,140204712976577),(743,10330361346456203501573),(773,9445602263833815408807),(780,314467903397401870129397424169),(781,3547447),(790,3514649),(791,3547417),(793,3416349),(795,14094147737),(800,1337638912679927846),(802,3481897),(808,1819489987679600669),(814,3449141),(815,136901614051380),(824,3547457),(831,257520848090832965900827885576),(832,3481929),(833,3514697),(834,83569393541149),(835,222657145061452),(837,3318109),(852,257520848090832965900962103304),(853,3514721),(856,3383655),(857,3481959),(871,69824827285535),(874,19647073881740212246355976),(876,14429692057),(971,9298059818841827450941),(981,1157562001754161216),(985,9298194926832661831741),(993,11474167580812160262173),(1003,28412966809682178847457288),(1008,3383639),(1009,31133308234815862091358230),(1010,3383607),(1011,18740379517029239962648584),(1012,154485544902678),(1013,2287643980713353723924),(1021,29319919505397767626555414),(1022,2056340),(1026,140202162249881),(1027,3383679),(1029,87421443301508),(1033,140204713124076),(1040,1157565308677881920),(1046,1396149973036507155),(1047,38387453493361538668937248),(1048,10330469431197724491796),(1049,140204713124072),(1050,9408668240540568117398),(1055,29319919527907518755242016),(1057,14094541001),(1063,1445712109395959849),(1072,10268876852),(1073,3320765255823988736044),(1078,1761428),(1080,4464580475937247166496),(1086,3416373),(1090,1148557009912398008),(1097,14631420101),(1101,572010483352567839),(1103,1286291),(1107,1396185707835744294),(1125,140754468806875),(1132,11806488200064608370720),(1136,7010591510958058078358),(1139,29319919527907518889558048),(1140,14430027926),(1141,140204578291884),(1142,1794249),(1143,136904768413849),(1145,118209782145156),(1146,9445602261634255151261),(1158,141304358969468),(1159,141303955308668),(1166,1139538264241578148),(1168,864776896871931929),(1169,12987070831177568067609),(1171,10330424401798990340103),(1172,31133418915280303409061913),(1174,2629913),(1175,16711753912),(1176,11437274089914821238809),(1181,28412966733120985450618902),(1183,1720341),(1200,117661166788679),(1211,100066162040855),(1215,77380661434325732129390767),(1218,79169199677481),(1226,139101174472878),(1231,131407076245671),(1239,1589827299619561545),(1242,1787959290313760772),(1243,1720444883154198590),(1247,1139531116677685405),(1249,12987079838376621506589),(1264,210015244132399),(1266,3542180230654153293840),(1269,9445881522747390484639),(1274,1265568126448885833),(1282,99135754491495030974652441),(1284,11806488233050628382752),(1290,1819489987478298665),(1295,4685896368825488080928),(1297,180758892994059742028555821076),(1303,38386604753960420403027993),(1305,1824027674583752780),(1306,1783495277937418316),(1308,1761301),(1314,2398355985748178763798),(1318,9445881522747927675086),(1334,139104932864184),(1335,136901546721376),(1359,140204712665245),(1366,77378373745327715944472721),(1367,1761476),(1368,9408965514402811355326),(1372,118210789040263),(1374,137454457340082),(1379,38387195238940657437827097),(1381,13490167941),(1389,1153060609606557853),(1393,1761413),(1394,1253509),(1396,17181909193),(1401,139104127500494),(1405,14899929286),(1406,122060220809351),(1407,14899929223),(1409,8523395679382683246727),(1411,140754468937876),(1413,14093884482798926438455),(1427,140754468683982),(1433,1761481),(1436,11806353092076257116189),(1443,122060220588185),(1446,140204713124024),(1450,136902688039065),(1451,140204713124028),(1463,123709689569481),(1467,11437553330685045162015),(1473,16040902799),(1476,6493907013966452818001),(1487,126457259827241),(1490,1139547610023387289),(1491,139104932921569),(1493,1148557008704381135),(1495,139104932602039),(1496,140752589545632),(1498,1148557009173881015),(1501,1148557009174143198),(1516,38386604821521011883319304),(1519,3800421132487614603289),(1521,123709689569425),(1527,14429659164),(1543,12986944719391476154397),(1550,140754199961753),(1558,1720444883556900943),(1559,12618144960200965808201),(1560,19647184611749197334495236),(1593,9445881521098123124919),(1600,828750302635261975),(1604,725163654659670032),(1611,105015642783903),(1631,436899747228540953),(1633,9408965514402811355295),(1638,1153045214363123871),(1644,9445872482560505217184),(1648,77380587377133459648798865),(1654,9187302795410767290504),(1655,140754468323485),(1656,140754468946125),(1674,1022421581367271574),(1682,3468379716618840883220),(1685,139104932921440),(1686,4464580457792821952520),(1687,1153060607929041056),(1690,4464440851152645595156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2544160 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x9c233859500c5 0x27c0438010804f 0x11dc0988d2d0212 0x1b2434186cb0c5e) (w 0xa64069818a8023 0x17a4526406391e6 0xde2c980368107 0xa6403b821502ad)) (q (w 0x112c5dd846680ef 0x11dc013817b15f6 0x17a41078082804f 0x31c03b408388ee) (w 0x9c041846680ef 0x2bf42ca83e4804f 0x41a013c477004e 0x20e3858477003e))) (q (q (w 0x1343ba409f804e 0x1674365861b024e 0x24c11f404d813e 0x24e06580b10642) (w 0x24c04fc1050015 0x13403d8b03064e 0x1e142ca802708ee 0x16fc233404d88ce)) (q (w 0x18a026c027009a 0x100425b800b01be 0x18e06c80d30216 0x1ee23b847d0831) (w 0x2af413680a70015 0x75c29288930b5e 0x152408281d10a2a 0x1654031807b009a)))) (q (q (q (w 0x23ca013c477004e 0xe6c05182ab0192 0x13608580d30532 0x1b0c3ba818d0f5d) (w 0x1ee42d4802704c6 0x249c1d7801080c7 0x19c42a881a71a6a 0x14413186cb0c5e)) (q (w 0x20c3ba8785004e 0x463c9859500c6 0x38c2438389086d 0xe1409880b3010e) (w 0x1e143d780171a6a 0x1b0c31786b10f72 0x14402982630d96 0xa645a384770e16))) (q (q (w 0x443c980270aa2 0xc643dc40118b2a 0x2bf41f240118022 0x164c2ca84770022) (w 0xe6c43640118f4e 0x4423b847d0b2a 0x9e05981748023 0x3b41b487e9025a)) (q (w 0x1cf400884f109d6 0x4427a84e1005e 0xfd43ba870b0f0a 0xbe2ca87b90702) (w 0x165401780770099 0x69c05f402f8b26 0x9e0138d34809b 0x16541fa870b009a))))) (q (q (q (q (w 0x4427884eb0b8e 0x171c01b404d805e 0x9a01bc595009a 0xdc00884eb09e2) (w 0xd5c3894027805e 0x1ee44918027031e 0x167444986c90d56 0x1342ca8381006e)) (q (w 0x13c427584f5097e 0x1e9c01785510022 0x1cca013c01109c2 0xbe018871b0312) (w 0x11dc42180270f25 0x4427884eb083e 0x140406a84168023 0x20ba013c4c308b6))) (q (q (w 0xc626584590ae6 0xde35786b50875 0x141435388071859 0x962026c4590996) (w 0x243c2d4805399e2 0x18e21685b50f76 0x31439e89bf06cd 0x25c2d280ad0eea)) (q (w 0x10b403186d90e16 0x1edc43680b3155e 0x1ee599879280ef 0x68419a80bd0cdd) (w 0x2942b685108107 0xd45ab85e504b2 0x5aa043c0051026 0x24e28c81511666)))) (q (q (q (w 0x28e19883cb0669 0x21b400f81350125 0x1dc3db800508ee 0x27604e85228163) (w 0x14f205fc0970b41 0x325c47040b18162 0x1a2c50a80808193 0x20607d84bd08b2)) (q (w 0x20421284270cfd 0x19c431780e08103 0x1b6c07580e501ab 0x20425589b702da) (w 0x226c1b783290062 0x13342a78051034e 0xd42f280528063 0x143d740538b52))) (q (q (w 0x1cf206cc7b70103 0x1ec01880e18772 0x10b455786d90e16 0xc63dc806302ba) (w 0x2abc392821f01c1 0xe7404387bb085a 0x165c05880310f72 0x522018c0d90f6e)) (q (w 0x2d54089814b0b1e 0x21b400f809280c7 0x2ae200fc00508ee 0x232c094806f0892) (w 0x1e9a043c59f0b46 0x21b406d80870be2 0x21e36c839d085a 0xc404380971a55)))))) (q (q (q (q (q (w 0x2408c40878a7a 0x35c0644009800a 0x24e68a82e302fe 0x1ba043c087003d) (w 0x29b42f883c907ce 0x21c3d3806f8a7a 0x1e12018c7b70062 0xc4557801f054e)) (q (w 0x17043058442803f 0xd4467782f306f6 0x7c29e40878be6 0x2c605782a2803f) (w 0x10b41e682590f75 0x267c2ee40c9955e 0x35e16f82e30b12 0x27a00fc01f0f6d))) (q (q (w 0x1e1204fc4771606 0x7c3db80c30062 0x140c6078286803f 0x19bc357829d1672) (w 0x189c316862f10fa 0xa018c331034e 0xa7459c83a506ca 0x18cc403865d0cd6)) (q (w 0x2840af86310c6a 0x4cc01180470202 0x69c10f80311062 0xe05d81a50662) (w 0x28d4355845b0a0d 0xe8447389b50cde 0x8e1b581a7148a 0x16a018c377076d)))) (q (q (q (w 0x11e0a281410182 0x2860fa83690665 0x23d40d780910061 0x7c44f082248063) (w 0x116449680268123 0x1eda013c2370266 0x25c2cf40b18162 0x36608e80208183)) (q (w 0x1c9419880830005 0x28e400f848d00ee 0xe05887bb0f0a 0x1edc00185fd0181) (w 0xe38580b109fe 0xc3db85e50181 0x17940aa40038a7a 0x38c0104077849a))) (q (q (w 0x3140fa873d0422 0x69c01382d48163 0x2c43ba8baf0f0a 0x11dc00287af00a2) (w 0x2e7c03b8a390f76 0xc385853d000a 0xa8a001c7b7003e 0xc3c9401f815a)) (q (w 0x2b8c04584068007 0x9e23b87a7090a 0x1403b40038006 0xc09a87b680ef) (w 0x1edc03780028163 0x2fbc198833480df 0x7d445387e50cd2 0x30c3c280050f5e))))) (q (q (q (q (w 0x1c9410f873c8183 0x44c23b86370042 0x1eec3d380c10eea 0xc03780c30f0a) (w 0x1432010c0b10f6e 0x17ac2708049026e 0x282024c5eb0b46 0x201439e406f832a)) (q (w 0x1dc3dc87af00de 0x30c3c280050f4e 0x8402480630eea 0x2ccc05887b70006) (w 0x8628a809c8007 0x11ca024c1a71275 0x27d40998041135e 0x3a405d81a7098e))) (q (q (w 0x3dc11b4063846a 0x1be22d8425082e 0x1bc61780d50d39 0xf643eb86a901d2) (w 0x153c03c83d7098e 0x30c2037c1a700a2 0x25419e407786ca 0x2652018c8f50062)) (q (w 0x1e61db83bb012a 0x2561eb854f0d51 0x287a04ec4c70145 0x117c04a40a186d6) (w 0xf5c0384095809e 0x61c20540718a9e 0x1c2c06687748147 0x131c28286af0c5e)))) (q (q (q (w 0x1dd4517873c8163 0x1e7439287bb0e16 0x3d411a40c18006 0xf5c206873c818b) (w 0x202066c0bb0102 0x1e14385879300c6 0x6e40d840818f76 0x1c940c180c10162)) (q (w 0x1edc5d780030f3a 0x1e7439280810f76 0x14f43d387b70006 0x1bbc4d780f88103) (w 0x131c3d7873d0366 0x1c940618785043e 0xc040879d0f4e 0x1eec3c987b7000a))) (q (q (w 0x1e404a86ee8103 0xbcc066837d19c2 0x1e142f980150eea 0x1c2c4b080bb00c6) (w 0x1e7426380050f5e 0x20434287b70006 0x1e9c3dd87930e4a 0x6c435440638a7a)) (q (w 0x33b401d8549007a 0x2743ba82f911de 0x87c3d789610e7a 0x30c00284c70f0a) (w 0x1eec001879d0f6e 0x1e140d087930e4a 0x1e9c3db87250186 0x1e1201ec08100c6))))))) (q (q (q (q (q (q (w 0x8d41af84bf1562 0x2ec07a87eb002a 0x1ebc38589610eea 0x16a43db879d000a) (w 0xe4405240158006 0x13244f5804a80c7 0x2e22025c2c7097e 0x9543fd81d30052)) (q (w 0x38c0b780070246 0x2e0c13282a11026 0x1841d3897f01ae 0xbcc1e08bb50096) (w 0x141ce8c7306fe 0x1e2d485e50f3a 0x8d407780630e79 0x1c2c4b080070f0a))) (q (q (w 0x179400280150f5e 0xc3db879d007a 0x13dc5798812800f 0x1c0437c8cc309de) (w 0x1c0cd81a10312 0x1c9401e85a90f6e 0x15140c240078f26 0x1dcc1f5873b002b)) (q (w 0x1e7409385e5027a 0xa63db80050006 0x6141af884f0741 0xcc41f580890e7a) (w 0xa43ba8785169a 0x1e7400380c3007a 0xba014c7b70006 0xf42f28029002a)))) (q (q (q (w 0x1c943db80070186 0xf42f28007183a 0x1e29e87a70f6e 0x11200ac0030f39) (w 0xcc4050402983b2 0xfc03387bb0eea 0xf600a800707f2 0xfe38780c30f11)) (q (w 0xfe401e81a100cd 0x26c2cf403d800e 0x49c48687750066 0x208457440338f6e) (w 0xfb402a870e808b 0x2434574404b8f6e 0xce019804a80c3 0xf401981a10089))) (q (q (w 0xce00a80070f6e 0x1eda01ec3f900cd 0x3cc03b404582d2 0x12405a88e7107e) (w 0xa43dd84c70302 0xa601e8331008a 0x1c2a01ec0550e11 0x184014804580aa)) (q (w 0x1ac37340298f6e 0xfc5d7802f0e02 0xa40cd81a1033e 0x5400387b70066) (w 0x1e3d387250b2e 0x1dd4006c00d0f09 0x562cb80070f72 0x165c3dc80ff0f09))))) (q (q (q (q (w 0xbe03487848053 0x5600380290029 0xa63c280c30e15 0x1e743c980c50ee9) (w 0x1edc00280030f5e 0x2b45364033802a 0x232c03a8b26807f 0xfc511859f130a)) (q (w 0x2ec19887b90be2 0x1ebc11a80ef0e7a 0x1e743c987b7000a 0x1c01985970006) (w 0x2f8c2894033802a 0x2ec40a181b7199a 0x26409d873d0a26 0x2e943ba8a6d087a))) (q (q (w 0x165c3db87b90be2 0xc019879d0e16 0x2ba200ac007002a 0x1c3db87b90be2) (w 0x1e3928597002a 0x1fea00acacb0249 0x1cf40c181b101de 0x2bc0188cd9155a)) (q (w 0x1dd2018c5f306a2 0x131c0188bdf010e 0x2b6c54f85ad0f76 0x1ee41fc83d70be6) (w 0x19c3d387850052 0x1e7400380050f5e 0xc1a018c0030f6e 0x11a019c4830b16)))) (q (q (q (w 0x54a01fc1ab0206 0x2cc583404795ca 0x243c01a84bf1a4a 0x2b1c07a80358f76) (w 0x69c3dc80050f5e 0x1acc31d81fa8093 0xf641fe8699016e 0x56c3eb87fb092e)) (q (w 0x12e0d38793098e 0x1ebc025890f017d 0x1dd40b480ad000a 0x16141a2404b8092) (w 0x325c1c680dd123a 0x1cf405680970126 0x258402580e301de 0x1dd400287af02d2))) (q (q (w 0x1e9c3dc80070092 0x1edc001879d0062 0x1bc00a87928097 0x5600287af02ba) (w 0x1e7400387b9006a 0xc40d380030f6e 0x61201ac04b0f4e 0x1cf400a87bb0722)) (q (w 0x1dd4025803501de 0x1ee43d380310092 0x1c00187b70f3a 0x6fc0d88358802b) (w 0x16c0a781470e7a 0xd60688089007e 0xfe30c80550f25 0x1dd2023c0d1008d)))))) (q (q (q (q (q (w 0x243c01a8047007e 0x34444f8637160e 0x1e9c3dc80150e16 0x1c00280310f5e) (w 0xe00187b70f3a 0x124446581631a5d 0x1ee421e8ba70be2 0x165c00387b70006)) (q (w 0x1c0c061877c8007 0x560cd80bc800f 0xc7407183d311d1 0x2abc05983bf025e) (w 0x11ca018c05110da 0x130434340358082 0xfe60789c31466 0x443dd40418342))) (q (q (w 0x5e43c740478f3a 0x443cc40498efa 0x1654001404b8f1a 0x104328800e8007) (w 0x10600183f4801f 0x16e00182fb0b85 0xc02d82fb0405 0x1860bb87b880b7)) (q (w 0x14ac17f40638082 0xc43081d1021e 0x1e4c30c87ae80d3 0x1be001807e80d7) (w 0x1edc002806b0eea 0x1eea035c06900aa 0x1ac3db865f169a 0x1ec2035c0030f3a)))) (q (q (q (w 0xda43df82d31756 0x23c39f86cf01fa 0x1f43ca805b0eee 0x12143fe8ae50696) (w 0x1e9c21e84350916 0x154430806900d6 0x1e1a02ac0030f3a 0x10403180550052)) (q (w 0xc093805d0f72 0xb3441681c68083 0x186c31788d9043a 0x167443886cb0ce2) (w 0x104202ac36b0332 0xf9405583e900be 0x1c2a02dc003078e 0xe6c08f405d8082))) (q (q (w 0x2af202fc0d30216 0x18e13683210b72 0x8429283b9013e 0x10c2a481610a2a) (w 0x13e421f87350e3a 0x7442cd878f0bfe 0x4025801108ee 0x46001839d00b6)) (q (w 0x21b4065808b0035 0x2a008c0030022 0xb0c39a80df01b2 0x134406384f90642) (w 0x12c008877d0092 0x1740e887b90002 0x1c92008c00300b6 0x6e00180550466))))) (q (q (q (q (w 0x94a021c00300c5 0x14540108043014e 0x11dc0e885490a96 0x6c02340218006) (w 0x443dc80210002 0x54392401b80ba 0x31c27682c30166 0x1b240e8878509a2)) (q (w 0x5600180210b3a 0x1ee400a800d0f4d 0x11c00d805d0022 0x17a000c7b90002) (w 0x18400087750006 0x1b2c31780308003 0x8ca006c5510b3a 0x3402e40118006))) (q (q (w 0x6030800100f6 0x1042006c0030299 0xf941f4855d02ca 0x59a00ac003078e) (w 0x343db40098012 0x303c007401b8002 0x1abc01b80911386 0x18bc40386450cde)) (q (w 0x153c312862b0c5a 0x600087b6801f 0x4ca010c0150f25 0x1ebc3c2800f1472) (w 0x8402887250f76 0x14c23b83491242 0x40138003000a 0x6e00d87b900ba)))) (q (q (q (w 0x1ee400d80250001 0xcc016401b8006 0x1242010c3c70aba 0xc21e8a6d0572) (w 0x9e0018138804b 0x65c19382670221 0x74414c8171023e 0xc600180970072)) (q (w 0x1db456384d90ef9 0xc00287910f1e 0x1f5c35380348067 0x1dd424c80f50fc2) (w 0x131c0cd80b507ae 0x169a01ac7250f5e 0x1e943b880650f56 0x9c0188033006a))) (q (q (w 0xe404b84ed040a 0x1e7402e80050082 0x1ee400080250036 0x2b1c03340278006) (w 0xc429687748063 0x15743c940318006 0x1e9c00287af0062 0x2343c24031804a)) (q (w 0x1f5c11880e3001e 0xaec27687250336 0x24a43ba873d0532 0x131c02883d717be) (w 0x1e9c00287af0006 0x1e7402e80270062 0x1ee400080250036 0x157441987ba804b)))))))) (q (q (q (q (q (q (w 0x22143dd40278f26 0xc5ef8039012e 0x1eec1e887748063 0x17401280270062) (w 0x400d879d0f72 0x400287af0006 0xce40d083de8003 0x962c980008037)) (q (w 0x117c027827d00e1 0xe8419d832c804f 0x19bc3578173136e 0x1894316862f100e) (w 0x2e40114031809a 0xce3e189308047 0x1f9c099864101cd 0x1440fa854f0062))) (q (q (w 0xc6001836b034e 0x1aac19d8a351245 0x173c07389b50c8e 0x7d40cd80510266) (w 0xa0201ac0030a9e 0xfc120845f0cb2 0x2441c182250a0e 0x18bc40386450d5e)) (q (w 0x66c02886250c56 0x4c201bc54f03ea 0x66c0288037006a 0x7d405440358976) (w 0x9601287b6806f 0xfd438540298052 0xf7a01cc79d0006 0x1e3c0d380110f2e)))) (q (q (q (w 0x8a01fc5b50f22 0x1c8c3d980830976 0x8e2da80310022 0x1e9401b80110e41) (w 0x4ca011c03f0046 0x4438c800f127e 0x1db43b8812100a2 0x49c00280230ee6)) (q (w 0x94006801508ee 0x1c92007c0030002 0xac3ba81f30672 0x38c57f800b022e) (w 0x3c11983b30116 0xc57181270002 0x13d42038484801f 0x69c3dd86d50e7a))) (q (q (w 0x1e9c02881f508ee 0x143d787750f26 0x1cf419c80328047 0xc0fa82330e4a) (w 0x43404288ea8057 0x167c286801d072a 0x113411985eb02fa 0x15c57d844b000a)) (q (w 0xac3da401d8006 0x2c08b801d0ef6 0x22c57f84070236 0x34571800f0046) (w 0x1400085b5002a 0x92007c39d004a 0x16d4010400d801a 0x5600180250002))))) (q (q (q (q (w 0x3e01c800f0f39 0x19c00880350e49 0x143d787a70002 0x147c3c24011804a) (w 0x32400180250022 0x1dd4007800d0072 0x3224009400f8f3a 0x18645bb87030cbe)) (q (w 0xa7a008c00303ea 0x1bb432f81bf1902 0x5740e180110e12 0x131c188836b000a) (w 0xc58586db0c36 0x186400d871c8023 0x1c8c3d983348027 0x1b6c33880110026))) (q (q (w 0x4600285b51616 0x4e0128001008a 0x157401688ed16dd 0x6e0018025078e) (w 0xec377813f0789 0x1c9419c80a30e7a 0x1c2c1ed865f0032 0x4c3d3801b173e)) (q (w 0x3c012800503ea 0xdac000800d073a 0x1cc40540138006 0x1cec0db8141028e) (w 0x6439187b30146 0x4443087a70cbe 0x16d4009803d0e12 0x3c01280050002)))) (q (q (q (w 0x1e9a008c003001a 0x33c5ef87930036 0xdac01280050f5e 0x46006800f0022) (w 0x25dc39e84c90fc5 0x197c00186ef069e 0x1c2c001802710c2 0x9400780150f26)) (q (w 0x197c5374013801a 0x4c3858003004a 0x9400287af0022 0x2f7c00a87928023) (w 0x1ebc007800d0022 0x463ba8025000a 0x2f7c03340138052 0x3400780130022))) (q (q (w 0x3e4978024801b 0x94002800d0f5d 0x7c012400d8eea 0x4e1d1800a8023) (w 0xc15d82990011 0x164008879d0013 0x3401282bb0532 0x45400940158006)) (q (w 0xaec14c8391106a 0x24a439e40138006 0x1c2c00980198f5e 0x16d428b85fd0f26) (w 0x4414c8059000a 0xaec007801509fe 0x341ce802500de 0x1cd2009c0030002)))))) (q (q (q (w 0x12ec0058115197e 0x5640f5871d0746 0x4003877d00da 0xaec007829900b2) (w 0x62003c003004a 0x7ac1d1800b022a 0x1c014878502b2 0x16400280150026)) (q (w 0x4401282bb0532 0x218a003c003001a 0x10e421189e504f6 0x5cc50284031412) (w 0x201c340866f185e 0x18ac31687e10d62 0x2f6439e82310c4a 0x258402882ef0f76))) (q (q (w 0x1c2c3d787930f4e 0x5c0028b9f0576 0x1c03780010006 0x1640088009001e) (w 0x9400682bb0532 0x1e9a000c003002a 0x340038001005e 0x4a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h56 h58 h59 h64 h106 h108 h110 h114 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2544160 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z967,(R Z1840 u44 44),(R Z3316 u120 120)⟩,⟨(R Z298 u69 69),(R Z1206 u56 56),(R u106 Z2152 106),Z3656⟩,⟨Z538,Z1434,Z2444,Z3925⟩,⟨Z776,Z1587,(R (R Z2855 u117 117) u120 120),Z4070⟩⟩,⟨⟨(R u65 Z71 65),Z999,Z1905,Z3417⟩,⟨(R u1 Z417 1),(R u121 Z1277 121),(R (R Z2220 u108 108) u123 123),Z3747⟩,⟨Z558,(R u85 Z1490 85),(R (R u114 Z2588 114) u122 122),Z3952⟩,⟨Z793,(R (R Z1629 u28 28) u64 64),(R (R Z3100 u122 122) u123 123),Z4131⟩⟩,⟨⟨Z150,(R u21 Z1077 21),(R u101 Z1985 101),Z3508⟩,⟨Z486,(R Z1338 u122 122),Z2383,Z3854⟩,⟨(R Z614 u108 108),Z1532,(R Z2642 u123 123),Z3979⟩,⟨Z815,(R (R (R Z1737 u33 33) u42 42) u50 50),(R (R Z3207 u110 110) u122 122),Z4167⟩⟩,⟨⟨Z178,(R u85 Z1156 85),(R Z2034 u56 56),Z3575⟩,⟨Z506,(R Z1391 u123 123),Z2414,Z3897⟩,⟨Z698,Z1554,(R u114 Z2689 114),Z4043⟩,⟨Z923,Z1796,(R Z3262 u123 123),Z923⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z971,Z1845,Z3321⟩,⟨Z334,Z1219,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3665⟩,⟨Z543,Z1438,(R (R Z2482 u108 108) u110 110),Z3933⟩,⟨Z781,Z1592,(R u121 Z2941 121),Z4077⟩⟩,⟨⟨(R u65 Z116 65),Z1017,(R u101 Z1932 101),Z3434⟩,⟨(R u65 Z441 65),Z1305,(R u37 Z2278 37),Z3760⟩,⟨Z566,Z1501,(R (R u114 Z2593 114) u122 122),Z3959⟩,⟨Z797,Z1635,(R u121 Z3132 121),Z4138⟩⟩,⟨⟨Z157,(R u85 Z1106 85),(R u101 Z1995 101),Z3515⟩,⟨(R u106 Z492 106),(R (R Z1362 u25 25) u28 28),Z2389,Z3863⟩,⟨Z645,Z1538,Z2647,Z4019⟩,⟨Z819,(R u106 Z1753 106),(R (R (R Z3232 u59 59) u61 61) u64 64),Z819⟩⟩,⟨⟨Z184,(R u85 Z1167 85),Z2046,Z3614⟩,⟨Z516,Z1422,Z2418,Z3906⟩,⟨(R Z721 u110 110),Z1559,(R u114 Z2797 114),Z4049⟩,⟨(R u114 Z927 114),Z1800,Z3294,(R u114 Z927 114)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z981,(R Z1868 u108 108),Z3327⟩,⟨Z346,(R Z1230 u120 120),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3689⟩,⟨Z547,Z1442,(R Z2486 u108 108),Z3939⟩,⟨Z785,Z1598,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4107⟩⟩,⟨⟨(R u65 Z126 65),Z1039,(R u101 Z1941 101),Z3451⟩,⟨Z455,Z1319,(R u101 Z2322 101),Z3784⟩,⟨(R (R Z590 u28 28) u44 44),Z1512,(R (R Z2615 u49 49) u59 59),Z3965⟩,⟨Z807,Z1648,(R u121 Z3144 121),Z4151⟩⟩,⟨⟨Z161,(R u85 Z1110 85),(R u101 Z1999 101),Z3524⟩,⟨(R u106 Z498 106),(R (R Z1366 u28 28) u59 59),Z2395,Z3875⟩,⟨Z656,Z1542,Z2667,Z4031⟩,⟨Z823,(R u114 (R u106 Z1758 106) 114),Z3239,Z823⟩⟩,⟨⟨Z190,(R u85 Z1171 85),Z2055,Z3619⟩,⟨Z520,Z1426,Z2425,Z3915⟩,⟨Z762,Z1571,Z2806,Z4056⟩,⟨Z943,Z1811,Z3302,Z943⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z986 u81 81),(R u101 Z1889 101),Z3337⟩,⟨Z402,(R u121 Z1265 121),(R (R Z2196 u41 41) u59 59),Z3721⟩,⟨Z554,(R u85 Z1475 85),(R u114 Z2579 114),Z3945⟩,⟨Z789,Z1603,(R u58 (R (R Z2972 u42 42) u50 50) 58),Z4113⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1060 85),(R u37 Z1961 37),Z3488⟩,⟨Z470,Z1326,Z2344,Z3821⟩,⟨Z599,Z1516,Z2630,Z3972⟩,⟨Z811,Z1656,Z3193,(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨Z174,(R u21 Z1130 21),Z2016,Z3550⟩,⟨Z502,Z1373,Z2409,Z3885⟩,⟨(R Z669 u69 69),Z1546,Z2681,Z4035⟩,⟨Z897,Z1774,Z3252,Z897⟩⟩,⟨⟨Z288,Z1193,(R u121 (R u106 Z2096 106) 121),Z3645⟩,⟨Z528,Z1430,Z2429,Z3919⟩,⟨Z772,Z1583,Z2849,Z4063⟩,⟨Z956,Z1818,(R Z3311 u120 120),Z956⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z968,(R Z1842 u44 44),Z3317⟩,⟨Z331,Z1213,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3658⟩,⟨Z539,Z1435,(R (R Z2458 u44 44) u64 64),Z3928⟩,⟨Z777,Z1588,(R (R Z2856 u117 117) u120 120),Z4072⟩⟩,⟨⟨(R u1 Z90 1),(R Z1013 u28 28),(R u37 Z1906 37),Z3427⟩,⟨(R u65 Z434 65),(R u121 Z1280 121),(R (R Z2221 u108 108) u123 123),Z3752⟩,⟨Z560,(R u85 Z1493 85),(R (R u114 Z2589 114) u122 122),Z3954⟩,⟨Z794,(R (R Z1631 u28 28) u64 64),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4132⟩⟩,⟨⟨Z152,(R u21 Z1078 21),(R u101 Z1986 101),Z3510⟩,⟨Z488,(R Z1339 u122 122),Z2385,Z3858⟩,⟨(R Z615 u108 108),Z1533,(R Z2644 u123 123),Z3980⟩,⟨Z816,(R u106 Z1749 106),(R (R Z3209 u110 110) u122 122),Z816⟩⟩,⟨⟨Z181,(R u85 Z1157 85),(R Z2035 u56 56),Z3577⟩,⟨Z512,(R Z1392 u123 123),Z2415,Z3901⟩,⟨Z709,Z1556,Z2693,(R (R Z4046 u56 56) u120 120)⟩,⟨(R u114 Z924 114),Z1797,(R Z3263 u123 123),(R u114 Z924 114)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z972,(R Z1865 u108 108),Z3322⟩,⟨Z335,Z1220,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3666⟩,⟨Z544,Z1439,(R (R Z2483 u108 108) u110 110),(R (R Z3936 u56 56) u120 120)⟩,⟨Z782,Z1595,(R u121 Z2942 121),Z4078⟩⟩,⟨⟨(R u65 Z117 65),Z1036,(R u101 Z1934 101),Z3436⟩,⟨(R u65 Z443 65),(R (R Z1309 u25 25) u28 28),(R u37 Z2285 37),Z3762⟩,⟨Z567,Z1503,Z2594,Z3960⟩,⟨Z804,Z1644,(R u121 Z3137 121),Z4139⟩⟩,⟨⟨Z158,(R u85 Z1107 85),(R u101 Z1996 101),Z3517⟩,⟨(R u106 Z495 106),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2390,Z3864⟩,⟨Z647,Z1539,Z2655,Z4022⟩,⟨Z820,(R u114 Z1754 114),(R (R (R Z3233 u59 59) u61 61) u64 64),Z820⟩⟩,⟨⟨Z185,(R u85 Z1168 85),Z2048,Z3615⟩,⟨Z517,Z1423,Z2420,Z3909⟩,⟨(R Z723 u110 110),Z1560,(R u114 Z2798 114),Z4050⟩,⟨(R u114 Z929 114),Z1801,Z3296,(R u114 Z929 114)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z982,(R Z1869 u108 108),Z3328⟩,⟨Z395,(R Z1231 u120 120),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3690⟩,⟨Z548,Z1445,(R (R Z2487 u108 108) u110 110),Z3940⟩,⟨Z786,Z1599,(R u58 (R u57 Z2947 57) 58),(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z127 65),Z1040,(R Z1957 u110 110),Z3452⟩,⟨Z459,Z1320,(R Z2325 u110 110),Z3789⟩,⟨(R (R Z591 u28 28) u44 44),Z1513,(R (R Z2616 u49 49) u59 59),Z3966⟩,⟨Z808,Z1653,(R Z3155 u117 117),Z4152⟩⟩,⟨⟨Z164,(R u85 Z1111 85),(R u101 Z2000 101),Z3525⟩,⟨Z499,(R (R Z1367 u25 25) u59 59),Z2399,Z3880⟩,⟨Z660,Z1543,(R u114 Z2675 114),Z4032⟩,⟨Z825,Z1765,Z3245,Z825⟩⟩,⟨⟨Z191,Z1180,(R Z2058 u120 120),Z3620⟩,⟨Z521,Z1427,Z2426,Z3916⟩,⟨Z763,Z1572,Z2823,Z4058⟩,⟨Z944,(R Z1813 u97 97),Z3303,Z944⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z989,(R u101 Z1891 101),Z3339⟩,⟨Z403,(R u121 Z1268 121),Z2207,Z3722⟩,⟨Z555,(R u85 Z1481 85),(R u114 Z2580 114),Z3946⟩,⟨Z790,Z1605,Z3052,Z4124⟩⟩,⟨⟨Z139,(R u85 Z1062 85),(R u37 Z1969 37),Z3500⟩,⟨Z471,Z1328,Z2345,Z3823⟩,⟨Z603,Z1527,Z2636,Z3974⟩,⟨Z812,Z1657,Z3199,(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨Z175,(R u21 Z1131 21),Z2022,Z3564⟩,⟨(R u106 Z503 106),Z1375,Z2411,Z3886⟩,⟨(R Z670 u69 69),Z1547,Z2682,Z4038⟩,⟨(R (R Z908 u17 17) u50 50),Z1775,(R Z3258 u123 123),(R (R Z908 u17 17) u50 50)⟩⟩,⟨⟨Z290,Z1196,(R u121 (R u106 Z2100 106) 121),Z3649⟩,⟨Z530,Z1431,Z2430,Z3922⟩,⟨Z773,Z1584,Z2850,Z4064⟩,⟨(R Z957 u17 17),Z1825,(R Z3312 u120 120),(R Z957 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z969,(R Z1843 u44 44),Z3318⟩,⟨Z332,Z1214,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3661⟩,⟨Z541,Z1436,(R (R Z2460 u44 44) u64 64),Z3930⟩,⟨Z778,Z1589,(R u121 Z2939 121),(R (R Z4075 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1014 u28 28),(R u37 Z1907 37),Z3432⟩,⟨(R u65 Z437 65),(R Z1282 u81 81),(R Z2222 u123 123),Z3756⟩,⟨Z564,Z1496,(R (R u114 Z2591 114) u122 122),(R (R Z3957 u56 56) u120 120)⟩,⟨Z795,(R (R Z1632 u28 28) u64 64),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4134⟩⟩,⟨⟨Z155,(R u85 Z1103 85),(R u101 Z1987 101),Z3512⟩,⟨(R u106 Z489 106),(R Z1340 u122 122),Z2387,Z3860⟩,⟨(R Z616 u108 108),Z1536,(R Z2645 u123 123),Z4017⟩,⟨Z817,(R u114 Z1750 114),(R (R Z3210 u110 110) u122 122),Z817⟩⟩,⟨⟨Z182,(R u85 Z1159 85),Z2042,Z3578⟩,⟨Z513,(R Z1393 u123 123),Z2416,Z3902⟩,⟨(R Z719 u110 110),Z1557,(R Z2698 u120 120),Z4047⟩,⟨(R u114 Z925 114),Z1798,Z3291,(R u114 Z925 114)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z979,(R Z1866 u108 108),Z3323⟩,⟨Z343,Z1222,Z2170,Z3668⟩,⟨Z545,Z1440,(R (R Z2484 u108 108) u110 110),Z3937⟩,⟨Z783,Z1596,(R u121 Z2943 121),Z4104⟩⟩,⟨⟨(R u65 Z118 65),Z1037,(R u101 Z1935 101),Z3437⟩,⟨(R u65 Z447 65),Z1315,(R u101 Z2316 101),Z3763⟩,⟨(R (R Z588 u28 28) u44 44),Z1504,Z2604,Z3963⟩,⟨Z805,Z1646,(R u121 Z3138 121),Z4140⟩⟩,⟨⟨Z159,(R u85 Z1108 85),(R u101 Z1997 101),Z3519⟩,⟨Z496,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2392,Z3866⟩,⟨Z648,Z1540,Z2656,Z4024⟩,⟨Z821,(R u114 (R u106 Z1755 106) 114),(R (R (R Z3234 u59 59) u61 61) u64 64),Z821⟩⟩,⟨⟨Z186,(R u85 Z1169 85),Z2050,Z3616⟩,⟨Z518,Z1424,Z2421,Z3911⟩,⟨Z747,Z1562,Z2799,Z4053⟩,⟨(R Z930 u81 81),Z1808,Z3297,(R Z930 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z983 u81 81),(R Z1870 u108 108),Z3333⟩,⟨Z400,(R Z1233 u120 120),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3716⟩,⟨Z550,Z1446,(R u121 (R u114 Z2516 114) 121),Z3943⟩,⟨Z787,Z1600,(R u58 (R u57 Z2950 57) 58),Z4111⟩⟩,⟨⟨(R u65 Z128 65),Z1041,Z1958,Z3454⟩,⟨Z460,Z1322,Z2333,Z3792⟩,⟨Z596,Z1514,(R (R Z2618 u49 49) u59 59),Z3969⟩,⟨Z809,Z1654,Z3158,Z4153⟩⟩,⟨⟨Z172,(R u85 Z1112 85),Z2009,Z3545⟩,⟨(R u106 Z500 106),Z1369,Z2401,Z3881⟩,⟨(R Z665 u69 69),Z1544,(R u114 Z2676 114),Z4033⟩,⟨Z883,Z1770,Z3247,Z883⟩⟩,⟨⟨Z284,Z1182,(R Z2060 u120 120),Z3635⟩,⟨Z522,Z1428,Z2427,Z3917⟩,⟨Z765,Z1580,Z2824,(R (R Z4061 u56 56) u120 120)⟩,⟨Z945,(R Z1814 u97 97),Z3306,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z995,(R u101 Z1895 101),Z3341⟩,⟨Z404,(R u121 Z1271 121),(R (R Z2217 u108 108) u123 123),Z3724⟩,⟨Z556,(R u85 Z1482 85),(R u114 Z2583 114),Z3949⟩,⟨Z791,Z1606,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R (R Z4129 u56 56) u120 120)⟩⟩,⟨⟨Z141,(R u85 Z1066 85),(R u37 Z1970 37),Z3501⟩,⟨Z473,(R Z1336 u122 122),(R Z2354 u42 42),Z3830⟩,⟨Z612,Z1529,Z2639,(R (R Z3977 u56 56) u120 120)⟩,⟨Z813,Z1658,(R (R Z3205 u110 110) u122 122),Z4165⟩⟩,⟨⟨Z176,(R u21 Z1133 21),Z2026,Z3566⟩,⟨(R u106 Z504 106),(R Z1389 u123 123),Z2412,Z3895⟩,⟨Z671,Z1550,(R u114 Z2687 114),Z4040⟩,⟨Z920,Z1785,(R Z3259 u123 123),Z920⟩⟩,⟨⟨Z293,Z1199,(R u121 Z2102 121),Z3651⟩,⟨Z531,Z1432,Z2434,Z3923⟩,⟨Z774,Z1585,Z2851,Z4067⟩,⟨(R Z959 u17 17),Z1837,(R Z3314 u120 120),(R Z959 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z970,(R Z1844 u44 44),Z3319⟩,⟨Z333,Z1216,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3663⟩,⟨Z542,Z1437,(R (R Z2461 u44 44) u64 64),Z3931⟩,⟨Z780,Z1591,(R u121 Z2940 121),Z4076⟩⟩,⟨⟨(R u1 Z104 1),(R Z1015 u28 28),(R u37 Z1910 37),Z3433⟩,⟨(R u65 Z440 65),Z1288,Z2276,Z3758⟩,⟨Z565,Z1500,(R (R u114 Z2592 114) u122 122),Z3958⟩,⟨Z796,Z1634,(R (R Z3104 u108 108) u122 122),(R (R Z4137 u56 56) u120 120)⟩⟩,⟨⟨Z156,(R u85 Z1104 85),(R u101 Z1988 101),Z3514⟩,⟨Z491,Z1341,Z2388,Z3861⟩,⟨(R Z617 u108 108),Z1537,(R Z2646 u123 123),Z4018⟩,⟨Z818,(R u114 (R u106 Z1752 106) 114),Z3211,Z818⟩⟩,⟨⟨Z183,(R u85 Z1166 85),Z2044,Z3579⟩,⟨Z515,Z1421,Z2417,Z3903⟩,⟨(R Z720 u110 110),Z1558,(R u114 Z2796 114),Z4048⟩,⟨Z926,Z1799,Z3293,Z926⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z980,Z1867,Z3325⟩,⟨Z344,Z1225,Z2188,Z3670⟩,⟨Z546,Z1441,(R Z2485 u110 110),Z3938⟩,⟨Z784,Z1597,(R u121 Z2944 121),Z4105⟩⟩,⟨⟨(R u65 Z125 65),Z1038,(R u101 Z1937 101),Z3439⟩,⟨(R u65 Z450 65),Z1317,(R u101 Z2317 101),Z3764⟩,⟨(R (R Z589 u28 28) u44 44),Z1511,Z2613,Z3964⟩,⟨Z806,Z1647,(R u121 Z3143 121),(R (R Z4150 u56 56) u120 120)⟩⟩,⟨⟨Z160,(R u85 Z1109 85),(R u101 Z1998 101),Z3521⟩,⟨Z497,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2394,Z3868⟩,⟨Z654,Z1541,Z2657,(R (R Z4030 u56 56) u120 120)⟩,⟨Z822,(R u106 Z1756 106),(R (R Z3236 u59 59) u64 64),Z822⟩⟩,⟨⟨Z187,(R u85 Z1170 85),Z2052,Z3618⟩,⟨Z519,Z1425,Z2424,(R (R Z3914 u56 56) u120 120)⟩,⟨Z757,Z1563,(R (R Z2803 u117 117) u120 120),Z4055⟩,⟨Z936,Z1810,Z3300,Z936⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z985 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3335⟩,⟨Z401,(R Z1234 u120 120),(R (R Z2195 u44 44) u59 59),Z3719⟩,⟨Z551,Z1447,(R u114 Z2573 114),Z3944⟩,⟨Z788,Z1601,(R u58 (R u57 Z2953 57) 58),Z4112⟩⟩,⟨⟨(R u65 Z129 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1959 37),Z3465⟩,⟨Z462,Z1325,Z2343,Z3820⟩,⟨Z597,Z1515,(R Z2619 u59 59),Z3971⟩,⟨Z810,Z1655,Z3186,(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨Z173,Z1129,Z2011,Z3546⟩,⟨(R u106 Z501 106),Z1372,Z2408,Z3883⟩,⟨(R Z666 u69 69),Z1545,(R u114 Z2677 114),Z4034⟩,⟨Z894,Z1773,Z3251,Z894⟩⟩,⟨⟨Z287,Z1187,(R u121 (R u106 Z2093 106) 121),Z3641⟩,⟨Z525,Z1429,Z2428,Z3918⟩,⟨Z771,Z1582,(R (R Z2829 u53 53) u56 56),Z4062⟩,⟨Z954,(R Z1817 u97 97),Z3309,Z954⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z996,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3352⟩,⟨(R u1 Z408 1),(R u121 Z1274 121),(R (R Z2219 u108 108) u123 123),Z3746⟩,⟨Z557,(R u85 Z1487 85),(R u114 Z2586 114),Z3951⟩,⟨Z792,(R (R Z1628 u28 28) u64 64),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4130⟩⟩,⟨⟨Z149,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1972 37),Z3505⟩,⟨(R Z484 u42 42),(R Z1337 u122 122),Z2382,Z3848⟩,⟨(R Z613 u108 108),Z1530,(R Z2641 u123 123),Z3978⟩,⟨Z814,Z1712,(R Z3206 u122 122),Z4166⟩⟩,⟨⟨Z177,(R u21 Z1142 21),Z2029,Z3572⟩,⟨(R u106 Z505 106),(R Z1390 u123 123),Z2413,Z3896⟩,⟨Z694,Z1553,(R u114 Z2688 114),Z4041⟩,⟨(R u114 Z922 114),(R Z1788 u33 33),(R Z3260 u123 123),(R u114 Z922 114)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1205 u56 56),(R u121 Z2106 121),Z3654⟩,⟨Z532,Z1433,Z2435,Z3924⟩,⟨Z775,Z1586,Z2852,Z4069⟩,⟨(R Z962 u17 17),(R Z1839 u44 44),(R Z3315 u120 120),(R Z962 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
