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
private def s2544196 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539303) (lf 155653) (lf 155653)) (lf 53328528793617) (lf 105015911309471) (lf 129757943185572)) (node (node (lf 110511187370119) (lf 126454038577176) (lf 110511187370119) (lf 110511187370119)) (lf 127005875298439) (lf 127007486173319) (lf 110621361574202983892762670)) (node (node (lf 10268876947) (lf 11274838056) (lf 10268876947) (lf 10268876947)) (lf 12819243183) (lf 16040714439) (lf 1153061709118554302)) (node (node (lf 84122774184073) (lf 126458870415456) (lf 84122774184073) (lf 84122774184073)) (lf 101717107875993) (lf 53332555816989) (lf 3309867))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (lf 10805813401) (lf 17248542881) (lf 1071983720075411622)) (node (node (lf 86321394720901) (lf 123155772080156) (lf 86321394720901) (lf 86321394720901)) (lf 128104984289445) (lf 128106595147913) (lf 1657384043480219696)) (node (node (lf 17044108140563) (lf 123157382692916) (lf 17044108140563) (lf 17044108140563)) (lf 11879702673) (lf 5436416017) (lf 3187075)) (node (node (lf 102815008792731) (lf 138555109113976) (lf 102815008792731) (lf 102815008792731)) (lf 1414164371881811994) (lf 69825364418639) (lf 3391803))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (lf 1351717) (lf 581699) (lf 136904835915977)) (node (node (lf 113811198828687) (lf 126454441230366) (lf 113811198828687) (lf 113811198828687)) (lf 1532079) (lf 1794255) (lf 17181909176)) (node (node (lf 100615582834835) (lf 138550679928886) (lf 100615582834835) (lf 100615582834835)) (lf 99517816152213) (lf 1728659) (lf 3391763)) (node (lf 51131384602653) (lf 12685107381) (lf 140202699579599) (lf 3490121))) (node (node (node (lf 22541666164743) (lf 126453501706256) (lf 22541666164743) (lf 22541666164743)) (lf 30239321546759) (lf 56630151028807) (lf 8389500973)) (node (node (lf 12013707411) (lf 14362001443) (lf 12013707411) (lf 12013707411)) (lf 12684992677) (lf 15906480325) (lf 140754468946156)) (node (node (lf 7895918115861830975622) (lf 17047249022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1396149973036613654) (lf 122060220809414) (lf 3522847)) (node (lf 122606352326807) (lf 1564735) (lf 1585320401457250336) (lf 3539287)))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 1335429) (lf 1335429)) (lf 53328528744465) (lf 140200551833775) (lf 1892455)) (node (node (lf 110510650499205) (lf 138548666662936) (lf 110510650499205) (lf 110510650499205)) (lf 8486322024707295297670) (lf 8486466157489704943750) (lf 140203773255855)) (node (node (lf 86321931657349) (lf 123156577386536) (lf 86321931657349) (lf 86321931657349)) (lf 16040452263) (lf 16040714383) (lf 141304359002361)) (node (node (lf 6789122479188201341064) (lf 138553498501216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622745) (lf 12839492372788972978204) (lf 3211569))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (lf 10805780625) (lf 17248526513) (lf 7047274537)) (node (node (lf 918828891648401540) (lf 138548935098396) (lf 918828891648401540) (lf 918828891648401540)) (lf 6789194545579406164104) (lf 8560226109437932765320) (lf 1859795)) (node (node (lf 47830836387863) (lf 136351522422836) (lf 47830836387863) (lf 47830836387863)) (lf 11879653521) (lf 114912858284177) (lf 3260675)) (node (lf 120407194820755) (lf 12819325083) (lf 123710025195735) (lf 3178821))) (node (node (node (lf 9597689991) (lf 85771570872336) (lf 9597689991) (lf 9597689991)) (lf 10773132750418740527108) (lf 1859779) (lf 16712016041)) (node (node (lf 114910844559501) (lf 139648580960286) (lf 114910844559501) (lf 114910844559501)) (lf 1053944579064430754) (lf 1053962173398220994) (lf 16980599003)) (node (node (lf 118208171548823) (lf 14362001475) (lf 118208171548823) (lf 118208171548823)) (lf 103915996881045) (lf 1720516) (lf 3211543)) (node (lf 85837127663781805736230924) (lf 139100906021045) (lf 9371954918371161194702) (lf 3244363))) (node (node (node (lf 22541666164741) (lf 85772107743256) (lf 22541666164741) (lf 22541666164741)) (lf 88858040197222780681601030) (lf 56630687948871) (lf 16980484269)) (node (node (lf 14161207443) (lf 15435874339) (lf 14161207443) (lf 14161207443)) (lf 15906349229) (lf 1695823) (lf 140754468831420)) (node (node (lf 7896026205551422750854) (lf 13422649416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855785096552530086) (lf 999917328870719638) (lf 3227941)) (node (lf 7010483411371519295630) (lf 69823216672815) (lf 123709957996704) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (lf 123705863954589) (lf 12819341497) (lf 13208364209916567142438)) (node (node (lf 92919001391241) (lf 10940022812) (lf 92919001391241) (lf 92919001391241)) (lf 26940786647049) (lf 12101532530700077023300) (lf 1144045712696787118)) (node (node (lf 10268876933) (lf 136350717116456) (lf 10268876933) (lf 10268876933)) (lf 8781505959783715618958) (lf 5436465225) (lf 17249067257)) (node (node (lf 828750302635278472) (lf 138553901154406) (lf 828750302635278472) (lf 828750302635278472)) (lf 136901614280857) (lf 53332690001999) (lf 3473717))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (lf 8264866511433774596240) (lf 855787295642878112) (lf 8121032777)) (node (node (lf 87420906365063) (lf 92369580261406) (lf 87420906365063) (lf 87420906365063)) (lf 8560118009301034123400) (lf 647245) (lf 1024121)) (node (node (lf 47830836371475) (lf 13087719478) (lf 47830836371475) (lf 47830836371475)) (lf 12148170899) (lf 123709085556881) (lf 3449251)) (node (lf 981886983818403986) (lf 1548349) (lf 140202833862871) (lf 3211591))) (node (node (node (lf 10134610055) (lf 92368640737296) (lf 10134610055) (lf 10134610055)) (lf 12148088997) (lf 13758963909) (lf 893035)) (node (node (lf 7674638256168252850316) (lf 12080930868) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315267629) (lf 7315529805) (lf 16846119099)) (node (node (lf 100615985488019) (lf 15435874371) (lf 100615985488019) (lf 100615985488019)) (lf 846776247694688404) (lf 1605780) (lf 3424537)) (node (lf 846764701413228692) (lf 16980091061) (lf 9371954918370892693662) (lf 3490125))) (node (node (node (lf 40133852274697) (lf 92369177608216) (lf 40133852274697) (lf 40133852274697)) (lf 96218610196615) (lf 118211393167559) (lf 1957999)) (node (node (lf 15944596496403) (lf 16643981347) (lf 15944596496403) (lf 15944596496403)) (lf 4228259887) (lf 6375989319) (lf 210015244632126)) (node (node (lf 18143619768329) (lf 139651399532616) (lf 18143619768329) (lf 18143619768329)) (lf 855784546461073558) (lf 1558297154291458074) (lf 3424553)) (node (lf 8191210140627843072142) (lf 12819325087) (lf 140752589553824) (lf 3473761)))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (lf 10805829777) (lf 12819308721) (lf 1071984270166999238)) (node (node (lf 6198790635083801870468) (lf 10469531676) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920940892388331929608) (lf 12101532530700077023240) (lf 1657385143260479568)) (node (node (lf 12147990677) (lf 12080144436) (lf 12147990677) (lf 12147990677)) (lf 3288670225) (lf 6510223437) (lf 17249050849)) (node (node (lf 50029859676187) (lf 16912449643) (lf 50029859676187) (lf 50029859676187)) (lf 136901614182553) (lf 53332689936415) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (lf 1351843) (lf 1153025970560958624) (lf 13282196222757367775272)) (node (node (lf 113810124972175) (lf 13087522846) (lf 113810124972175) (lf 113810124972175)) (lf 1433773) (lf 12175328519692063703106) (lf 25233924200)) (node (node (lf 47832446984199) (lf 126456051843126) (lf 47832446984199) (lf 47832446984199)) (lf 6863008549520194945170) (lf 1008921229322158224) (lf 3383707)) (node (lf 51129505521691) (lf 68723570810925) (lf 140202833862815) (lf 3375433))) (node (node (node (lf 13355901063) (lf 13087408144) (lf 13355901063) (lf 13355901063)) (lf 6641602578041397330052) (lf 1679557) (lf 1925347)) (node (node (lf 1543675923) (lf 1335363) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 100344827939109294114897932) (lf 1711436585126035516)) (node (node (lf 118208171532423) (lf 16644595832) (lf 118208171532423) (lf 118208171532423)) (lf 170428463505446) (lf 188022797295638) (lf 3277083)) (node (lf 34636831121431) (lf 103915996946589) (lf 53332689952801) (lf 3408215))) (node (node (node (lf 84122371432583) (lf 13087473688) (lf 84122371432583) (lf 84122371432583)) (lf 127004935774343) (lf 118210990497927) (lf 8523735119)) (node (node (lf 29138736029701) (lf 17046683683) (lf 29138736029701) (lf 29138736029701)) (lf 4228243471) (lf 14966989007) (lf 141304358985967)) (node (node (lf 1261025489527685140) (lf 15772336214) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614297269) (lf 14698569883) (lf 3162411)) (node (lf 18144022470673) (lf 17114325175) (lf 15906709669) (lf 3359079))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3228009) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 18143888220177) (lf 140200551866551) (lf 127558517031076)) (node (node (lf 110512261111943) (lf 10201423896) (lf 110512261111943) (lf 110512261111943)) (lf 6715398561535624495238) (lf 127008023044231) (lf 140203773452495)) (node (node (lf 99516339626131) (lf 13087604776) (lf 99516339626131) (lf 99516339626131)) (lf 16040468655) (lf 13893165199) (lf 1153061709118423230)) (node (node (lf 101715094462613) (lf 15033262176) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297257) (lf 68725987057741) (lf 3326251))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (lf 123705863938201) (lf 12685090993) (lf 1908841)) (node (node (lf 95118293082253) (lf 126454307012636) (lf 95118293082253) (lf 95118293082253)) (lf 101716168319113) (lf 128107132035209) (lf 2056419)) (node (node (lf 30238247673875) (lf 126455917625396) (lf 30238247673875) (lf 30238247673875)) (lf 11879686313) (lf 6510223377) (lf 3195139)) (node (node (lf 120407194837147) (lf 139654620758136) (lf 120407194837147) (lf 120407194837147)) (lf 12819341499) (lf 69825364418591) (lf 3277117))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (lf 29140078370853) (lf 1614019) (lf 136904835915945)) (node (node (lf 1187857) (lf 15771877406) (lf 1187857) (lf 1187857)) (lf 1925295) (lf 1925327) (lf 16712007864)) (node (node (lf 118207768879251) (lf 139650191573046) (lf 118207768879251) (lf 118207768879251)) (lf 103916265447589) (lf 14698602707) (lf 3490067)) (node (lf 51129237020685) (lf 12685107357) (lf 122609976598687) (lf 3539273))) (node (node (node (lf 40133852209159) (lf 136349106503696) (lf 40133852209159) (lf 40133852209159)) (lf 56628540153895) (lf 56630687899719) (lf 7315497005)) (node (node (lf 14161191059) (lf 14362632278) (lf 14161191059) (lf 14161191059)) (lf 11611185293) (lf 13758931085) (lf 1153060609606910140)) (node (node (lf 7896026205551489900690) (lf 117661166649416) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 101717107957927) (lf 122060220809366) (lf 3178785)) (node (lf 105014032031895) (lf 34638576148511) (lf 1585320401323032608) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 1597573) (lf 1597573)) (lf 10625473221738958618640) (lf 140200551833759) (lf 1612349146718330950)) (node (node (lf 92919001325701) (lf 139648178307096) (lf 92919001325701) (lf 92919001325701)) (lf 1384489) (lf 1646665) (lf 1144045712696983758)) (node (node (lf 99516339658901) (lf 126455112319016) (lf 99516339658901) (lf 99516339658901)) (lf 12819226767) (lf 8781650092566125265038) (lf 141304359002337)) (node (node (lf 720660063086346376) (lf 139653010145376) (lf 720660063086346376) (lf 720660063086346376)) (lf 16711622837) (lf 1826911) (lf 3244337))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (lf 123705863905425) (lf 17248526497) (lf 66527500755017)) (node (node (lf 918828892453707908) (lf 139648446742556) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560118009301034123428) (lf 1044945627757707400) (lf 1859763)) (node (node (lf 30238247673863) (lf 138550545711156) (lf 30238247673863) (lf 30238247673863)) (lf 797232803100295312) (lf 123709085573265) (lf 3293443)) (node (lf 120409073901723) (lf 12550824091) (lf 140202833862875) (lf 3195205))) (node (node (node (lf 10134560903) (lf 86871082516496) (lf 10134560903) (lf 10134560903)) (lf 99517413531813) (lf 1613893) (lf 15638012073)) (node (node (lf 6493974569610265067656) (lf 11274616867) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1417261) (lf 1679437) (lf 16980598971)) (node (node (lf 100615582834823) (lf 14362894422) (lf 100615582834823) (lf 100615582834823)) (lf 846777897163571364) (lf 1720468) (lf 3277079)) (node (lf 88521223397525) (lf 139100906021021) (lf 8265145767599913156766) (lf 3260747))) (node (node (node (lf 40133852209157) (lf 86871619387416) (lf 40133852209157) (lf 40133852209157)) (lf 88859811084653856798556166) (lf 56630687883271) (lf 15906480301)) (node (node (lf 14161240211) (lf 15436374118) (lf 14161240211) (lf 14161240211)) (lf 15906218125) (lf 5436465223) (lf 2089087)) (node (node (lf 1253401) (lf 15772221512) (lf 1253401) (lf 1253401)) (lf 855785096552530070) (lf 1794139) (lf 3309861)) (node (lf 8191075032088930599054) (lf 69823216672799) (lf 140752589668512) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (lf 88521357598865) (lf 12819341489) (lf 131407277777095)) (node (node (lf 110511187435657) (lf 92369446043676) (lf 110511187435657) (lf 110511187435657)) (lf 10920688686960707141640) (lf 12101424440460528091144) (lf 7449944145)) (node (node (lf 12147957909) (lf 138549740404776) (lf 12147957909) (lf 12147957909)) (lf 1450033) (lf 6510223439) (lf 17249067233)) (node (node (lf 828750302635262088) (lf 139653412798566) (lf 828750302635262088) (lf 828750302635262088)) (lf 12416524441) (lf 69825498701911) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (lf 1335331) (lf 1153025970829459632) (lf 8121032745)) (node (node (lf 96216999387271) (lf 98966650126366) (lf 96216999387271) (lf 96216999387271)) (lf 8560118009301034107016) (lf 630851) (lf 991285)) (node (node (lf 47832446984211) (lf 109963377180726) (lf 47832446984211) (lf 47832446984211)) (lf 12550856883) (lf 123709085524113) (lf 3482023)) (node (lf 981886983952621714) (lf 33539064504349) (lf 123710025162911) (lf 3227975))) (node (node (node (lf 11208351879) (lf 98965710602256) (lf 11208351879) (lf 11208351879)) (lf 11342749829) (lf 1646789) (lf 909419)) (node (node (lf 7674638256168252850312) (lf 12214255651) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094009381) (lf 6241755205) (lf 9372081034554964132026)) (node (node (lf 118208171532435) (lf 15436636262) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163456660) (lf 1761367) (lf 3473689)) (node (lf 846764701413228684) (lf 12684992669) (lf 9371950412022486253726) (lf 3359055))) (node (node (node (lf 40134926016521) (lf 98966247473176) (lf 40134926016521) (lf 40134926016521)) (lf 127005338443943) (lf 127007486189767) (lf 8523735143)) (node (node (lf 29138736029715) (lf 16644333688) (lf 29138736029715) (lf 29138736029715)) (lf 7449485359) (lf 5302181903) (lf 210015244501054)) (node (node (lf 18143619751945) (lf 123159664394326) (lf 18143619751945) (lf 18143619751945)) (lf 12416639157) (lf 14967070931) (lf 3457321)) (node (lf 8191210140077751713934) (lf 17114325179) (lf 1892579) (lf 3490145)))) (node (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (lf 123705863954577) (lf 12819308705) (lf 1071984270166999206)) (node (node (lf 7379454313395251101828) (lf 13087506460) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10920940892388331913224) (lf 12101532530700077006856) (lf 1657385143260479536)) (node (node (lf 12147925125) (lf 13087703092) (lf 12147925125) (lf 12147925125)) (lf 11215841098488869093392) (lf 53331750395921) (lf 17249018081)) (node (node (lf 10404369013426501156891) (lf 16913358972) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9150418326558640242840) (lf 69825498701855) (lf 3473719))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368227) (lf 1153024871049330848) (lf 16712016103)) (node (node (lf 96217938911367) (lf 109961766567966) (lf 96217938911367) (lf 96217938911367)) (lf 1417379) (lf 1695949) (lf 141303956185273)) (node (node (lf 84022336846697872777953286) (lf 12214689846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1482805) (lf 1008921229187940496) (lf 3178761)) (node (lf 18143888187405) (lf 68723570810909) (lf 140202699612375) (lf 3408201))) (node (node (node (lf 13356032135) (lf 109960827043856) (lf 13356032135) (lf 13356032135)) (lf 1368103) (lf 1613957) (lf 2056427)) (node (node (lf 1234000593027235859) (lf 1597603) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12685025453) (lf 14027432133) (lf 141304224768237)) (node (node (lf 118209782210711) (lf 16912449603) (lf 118209782210711) (lf 118209782210711)) (lf 170428463505430) (lf 188022327394326) (lf 3326235)) (node (lf 86441664369572614550798358) (lf 139100905971885) (lf 1585320401457348688) (lf 3424599))) (node (node (node (lf 92918464454791) (lf 109961363914776) (lf 92918464454791) (lf 92918464454791)) (lf 100617059360903) (lf 127007083520135) (lf 8523735087)) (node (node (lf 29139004465157) (lf 17046986878) (lf 29139004465157) (lf 29139004465157)) (lf 7449600047) (lf 16040730831) (lf 141304358887647)) (node (node (lf 1261021641035644936) (lf 136353804124246) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12416639145) (lf 16846119067) (lf 3195179)) (node (lf 53328528793629) (lf 12819226783) (lf 15637979301) (lf 3424615))))) (node (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (lf 53328528777241) (lf 140200551866527) (lf 129757540286628)) (node (node (lf 84122371432581) (lf 15771828248) (lf 84122371432581) (lf 84122371432581)) (lf 8486322024707362447522) (lf 7896134315035445444742) (lf 140203773452463)) (node (node (lf 10537312403) (lf 109962437656616) (lf 10537312403) (lf 10537312403)) (lf 12819226791) (lf 16040845519) (lf 1153061708313116862)) (node (node (lf 88520954929289) (lf 15772418144) (lf 88520954929289) (lf 88520954929289)) (lf 136901614297241) (lf 53332555702301) (lf 3457327))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (lf 10805813393) (lf 12685090977) (lf 8121032807)) (node (node (lf 112710479126669) (lf 10469859356) (lf 112710479126669) (lf 112710479126669)) (lf 128105521160357) (lf 1044949476249747652) (lf 2056403)) (node (node (lf 47830433718291) (lf 12080472116) (lf 47830433718291) (lf 47830433718291)) (lf 97318390276241) (lf 101553310987325458780586000) (lf 3227907)) (node (node (lf 102814874558611) (lf 139654889193596) (lf 102814874558611) (lf 102814874558611)) (lf 12685107355) (lf 105785658228184424664121374) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3539327) (lf 4764917767) (lf 4764917767)) (lf 29139809902597) (lf 1630403) (lf 128108608430249)) (node (node (lf 82209907429036952849055752) (lf 136350046027806) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1532067) (lf 1794243) (lf 140754200363192)) (node (node (lf 87421443301511) (lf 13422362691) (lf 87421443301511) (lf 87421443301511)) (lf 103916265447573) (lf 14430134419) (lf 3277077)) (node (lf 85835946946058649289785356) (lf 16980091067) (lf 140202699579551) (lf 3162443))) (node (node (node (lf 40134925950983) (lf 138548129792016) (lf 40134925950983) (lf 40134925950983)) (lf 56628540203047) (lf 47833655336967) (lf 13429788191944845393964)) (node (node (lf 10403111059) (lf 15033172003) (lf 10403111059) (lf 10403111059)) (lf 15906218149) (lf 15906480269) (lf 140754468946108)) (node (node (lf 7896026202252887867526) (lf 123158724870216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107957911) (lf 118211594469526) (lf 3211553)) (node (lf 105014032031887) (lf 69823216705591) (lf 141302345375905) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 88521357631633) (lf 140200551768223) (lf 1612349146718330918)) (node (node (lf 110511187370117) (lf 86871887822876) (lf 110511187370117) (lf 110511187370117)) (lf 26940786663433) (lf 44535120453701) (lf 1144045712696983726)) (node (node (lf 10537345173) (lf 11275165736) (lf 10537345173) (lf 10537345173)) (lf 16040583343) (lf 1712209) (lf 17249067261)) (node (node (lf 828750302635278484) (lf 15772467302) (lf 828750302635278484) (lf 828750302635278484)) (lf 101716973658265) (lf 53332690034775) (lf 3375413))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (lf 15100813465) (lf 17248493745) (lf 66527500754985)) (node (node (lf 25840603766799) (lf 10603487262) (lf 25840603766799) (lf 25840603766799)) (lf 8560081976655523119240) (lf 1044949476249747592) (lf 1728691)) (node (node (lf 47830433718279) (lf 139650057355316) (lf 47830433718279) (lf 47830433718279)) (lf 12282405043) (lf 123709085556937) (lf 3326211)) (node (lf 837756402579759250) (lf 16845856923) (lf 123710025195679) (lf 3227973))) (node (node (node (lf 11208302727) (lf 9663963152) (lf 11208302727) (lf 11208302727)) (lf 11611218085) (lf 1459208065340948484) (lf 136904835670185)) (node (node (lf 7674566190327676371080) (lf 11275624488) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288703013) (lf 5436448837) (lf 17114816731)) (node (node (lf 118207768879239) (lf 15033172035) (lf 118207768879239) (lf 118207768879239)) (lf 846777897163571348) (lf 14094467220) (lf 3375385)) (node (lf 103914386186389) (lf 12685058221) (lf 9371954918371161194654) (lf 3293515))) (node (node (node (lf 40134925950981) (lf 10200834072) (lf 40134925950981) (lf 40134925950981)) (lf 88859811120685952352403462) (lf 98531217785703672605851654) (lf 139104127393965)) (node (node (lf 7748434236364146507923) (lf 1925155) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709976289488437388) (lf 6376005711) (lf 69826438225983)) (node (node (lf 18143619768341) (lf 136352864600136) (lf 18143619768341) (lf 18143619768341)) (lf 828762948696850582) (lf 6376104027) (lf 3309863)) (node (lf 8191210140627843104918) (lf 69823216607263) (lf 1153045214564843680) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (lf 10805829785) (lf 12819341473) (lf 128108608413863)) (node (node (lf 110512261177481) (lf 98966515908636) (lf 110512261177481) (lf 110512261177481)) (lf 10920940892388331929636) (lf 99135754491495030974873608) (lf 7449747505)) (node (node (lf 99516339626117) (lf 139649252048936) (lf 99516339626117) (lf 99516339626117)) (lf 3288719401) (lf 53331750395977) (lf 141304224751841)) (node (node (lf 1269787) (lf 16643981419) (lf 1269787) (lf 1269787)) (lf 16711622825) (lf 53332690001951) (lf 3522869))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (lf 303139) (lf 1153025970829459616) (lf 7047028777)) (node (node (lf 113809185431687) (lf 100066161770526) (lf 113809185431687) (lf 113809185431687)) (lf 385069) (lf 745549) (lf 1024053)) (node (node (lf 47830836371463) (lf 117659958689846) (lf 47830836371463) (lf 47830836371463)) (lf 12282388627) (lf 1008921229322191048) (lf 3514795)) (node (lf 1286173) (lf 68723570860085) (lf 140202833862863) (lf 3293511))) (node (node (node (lf 13355835527) (lf 100065222246416) (lf 13355835527) (lf 13355835527)) (lf 12148121765) (lf 13490495621) (lf 1941739)) (node (node (lf 7674638256168252833928) (lf 12215148598) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315234853) (lf 7315497029) (lf 2072701)) (node (node (lf 118209782145171) (lf 1925187) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 52232641372183) (lf 3490073)) (node (lf 846764701413179532) (lf 16980091053) (lf 1843297) (lf 3211601))) (node (node (node (lf 40134926082057) (lf 100065759117336) (lf 40134926082057) (lf 40134926082057)) (lf 100616656707719) (lf 113812943986823) (lf 7449927759)) (node (node (lf 15944596496389) (lf 16912449571) (lf 15944596496389) (lf 15944596496389)) (lf 3154436111) (lf 100949364644900102929432590) (lf 1720444884026638398)) (node (node (lf 10330320810210796666888) (lf 126458199326806) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101717107974313) (lf 16846151899) (lf 3506473)) (node (lf 1318945) (lf 12819292335) (lf 15235326117) (lf 3514795)))) (node (node (node (node (lf 1409359877) (lf 3539313) (lf 1409359877) (lf 1409359877)) (lf 15100813471) (lf 17248542905) (lf 1044962122311188646)) (node (node (lf 7379454317793297612932) (lf 109961632350236) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 92919941079177) (lf 114912455614661) (lf 1657385143260282928)) (node (node (lf 6641530511650192507012) (lf 109963242962996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702697) (lf 6510223433) (lf 1157564759124410592)) (node (node (lf 10404369013426501148690) (lf 17046683755) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1531963) (lf 69825364451415) (lf 3506487))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 1466531) (lf 1597507) (lf 15638257865)) (node (node (lf 113810124955783) (lf 117658348077086) (lf 113810124955783) (lf 113810124955783)) (lf 1532077) (lf 1794253) (lf 17181909224)) (node (node (lf 84023517546408279781031942) (lf 15772074038) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1387141674136010772) (lf 1761491) (lf 3211529)) (node (lf 33537319477269) (lf 68723570745373) (lf 122610245099679) (lf 3424585))) (node (node (node (lf 7305658333200028598407) (lf 117657408552976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 30239724216359) (lf 1630279) (lf 1941613)) (node (node (lf 10134659219) (lf 13422362659) (lf 10134659219) (lf 10134659219)) (lf 11879686285) (lf 15906513101) (lf 139105067180221)) (node (node (lf 118209782145159) (lf 16913031292) (lf 118209782145159) (lf 118209782145159)) (lf 170427993604118) (lf 1540282755446259734) (lf 3490077)) (node (lf 86441664369572614550765582) (lf 139100905971869) (lf 1585320401457348640) (lf 3473751))) (node (node (node (lf 110510650499207) (lf 117657945423896) (lf 110510650499207) (lf 110510650499207)) (lf 127005875364007) (lf 127008023109831) (lf 69826438291535)) (node (node (lf 10182836931262867980292) (lf 98967321215016) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 91277957943850287122137102) (lf 14027448463) (lf 140204578824383)) (node (node (lf 1261025489527685128) (lf 138552827412566) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12416639129) (lf 1126021967331868826) (lf 3244331)) (node (lf 18144022437905) (lf 17114325167) (lf 15906414757) (lf 3457383))))) (node (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (lf 53328528777233) (lf 105015642808479) (lf 129757942939812)) (node (node (lf 92918464454789) (lf 136349643374616) (lf 92918464454789) (lf 92918464454789)) (lf 8486285992611741450374) (lf 8486430125394151096454) (lf 131407143362735)) (node (node (lf 12147925139) (lf 117659019165736) (lf 12147925139) (lf 12147925139)) (lf 11745419407) (lf 14966972559) (lf 1148555359906676926)) (node (node (lf 101715094446217) (lf 136354475212896) (lf 101715094446217) (lf 101715094446217)) (lf 12416622761) (lf 68725987057693) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (lf 15100813469) (lf 12685025441) (lf 7047274569)) (node (node (lf 95118293049477) (lf 136349911810076) (lf 95118293049477) (lf 95118293049477)) (lf 128105521160329) (lf 936859236700815496) (lf 2056371)) (node (node (lf 30238650343447) (lf 15772057652) (lf 30238650343447) (lf 30238650343447)) (lf 11879686289) (lf 123709085573321) (lf 3252619)) (node (lf 102815008776339) (lf 16845873339) (lf 105785658223678075989245982) (lf 3547567))) (node (node (node (lf 4765048839) (lf 83572547584016) (lf 4765048839) (lf 4765048839)) (lf 10773096719422698307588) (lf 1728707) (lf 16712016073)) (node (node (lf 97316511015053) (lf 138549069316126) (lf 97316511015053) (lf 97316511015053)) (lf 1925307) (lf 1925339) (lf 17114833147)) (node (node (lf 100615985504407) (lf 13423370312) (lf 100615985504407) (lf 100615985504407)) (lf 101716973625493) (lf 14161584277) (lf 3162391)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 140202699514015) (lf 3195211))) (node (node (node (lf 13745036271621) (lf 139647641436176) (lf 13745036271621) (lf 13745036271621)) (lf 56628540137479) (lf 56629748359175) (lf 16980484301)) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (lf 12684992653) (lf 1062963875027648652) (lf 139105000063164)) (node (node (lf 7896026205551489900678) (lf 126457259802696) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107859607) (lf 122060220711062) (lf 3178789)) (node (lf 122608365592731) (lf 69823216705567) (lf 140752589668560) (lf 3211615)))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (lf 10805829789) (lf 9371806279240076607646) (lf 1612345848116068390)) (node (node (lf 110512261111941) (lf 10469269532) (lf 110512261111941) (lf 110512261111941)) (lf 57727112241161) (lf 44535120453641) (lf 1076488969238724782)) (node (node (lf 99516071190661) (lf 15771959336) (lf 99516071190661) (lf 99516071190661)) (lf 16040452239) (lf 53331750412361) (lf 141304358969569)) (node (node (lf 828746454143238280) (lf 136354877866086) (lf 828746454143238280) (lf 828746454143238280)) (lf 136901614280873) (lf 69825498701915) (lf 3391797))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 15100813457) (lf 17248493729) (lf 57731273269289)) (node (node (lf 43432789811215) (lf 10940039198) (lf 43432789811215) (lf 43432789811215)) (lf 8560118005452542083208) (lf 1044949476249731208) (lf 137454121795762)) (node (node (lf 47832447000599) (lf 12214362166) (lf 47832447000599) (lf 47832447000599)) (lf 12550840499) (lf 114912724066449) (lf 3350935)) (node (lf 981871590655615122) (lf 9224227824150620029082) (lf 123710025162959) (lf 3342661))) (node (node (node (lf 13355786375) (lf 10939924496) (lf 13355786375) (lf 13355786375)) (lf 99517145063557) (lf 13758963909) (lf 1117020816129196200)) (node (node (lf 7674638247921714299016) (lf 12080021539) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094042157) (lf 6241787981) (lf 17114816699)) (node (node (lf 118209782161559) (lf 15033983072) (lf 118209782161559) (lf 118209782161559)) (lf 828761849185206420) (lf 14094467220) (lf 3408153)) (node (lf 103914654638229) (lf 12685058205) (lf 9371954918371161129118) (lf 3342667))) (node (node (node (lf 22541666230281) (lf 10939990040) (lf 22541666230281) (lf 22541666230281)) (lf 100617059377319) (lf 98531217821735768159698950) (lf 1135037413930401964)) (node (node (lf 1220629) (lf 1925283) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 7449747535) (lf 210015244632158)) (node (node (lf 13745439023113) (lf 138551887888456) (lf 13745439023113) (lf 13745439023113)) (lf 855785096552431766) (lf 6241869851) (lf 3375401)) (node (lf 8191210140627843104910) (lf 12819325111) (lf 1153045214564843680) (lf 3440993)))) (node (node (node (node (lf 873787397950718084) (lf 3457393) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863954585) (lf 17248542909) (lf 127008828350631)) (node (node (lf 110512261243017) (lf 100066027552796) (lf 110512261243017) (lf 110512261243017)) (lf 10920940888539839889416) (lf 12101532526851584983048) (lf 7315529777)) (node (node (lf 10537312389) (lf 100067638165556) (lf 10537312389) (lf 10537312389)) (lf 3288703017) (lf 5436448841) (lf 17249050873)) (node (node (lf 32437673631771) (lf 16644923512) (lf 32437673631771) (lf 32437673631771)) (lf 16711622809) (lf 69825498701903) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (lf 319523) (lf 1153025970829394080) (lf 66527500509225)) (node (node (lf 96217938927759) (lf 10603749406) (lf 96217938927759) (lf 96217938927759)) (lf 10994736881380318609442) (lf 876621) (lf 2039929)) (node (node (lf 47832447049751) (lf 123157516910646) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 941365585509941392) (lf 3547567)) (node (lf 18143888236565) (lf 33538661785629) (lf 123710025097375) (lf 3342663))) (node (node (node (lf 11208417415) (lf 9664225296) (lf 11208417415) (lf 11208417415)) (lf 12148056197) (lf 13490495621) (lf 1958123)) (node (node (lf 1204243) (lf 1597475) (lf 1204243) (lf 1204243)) (lf 7315365933) (lf 7315628109) (lf 68726792364093)) (node (node (lf 100615985488007) (lf 16643981379) (lf 100615985488007) (lf 100615985488007)) (lf 34638307581975) (lf 188022797295686) (lf 3522841)) (node (lf 1302559) (lf 16980091037) (lf 53332690051105) (lf 3359063))) (node (node (node (lf 79791760605864921497911300) (lf 10201096216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005875314855) (lf 127008023060679) (lf 7449927727)) (node (node (lf 29139004497941) (lf 16912769148) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 14027448519) (lf 1720444884026638398)) (node (node (lf 10330320810210796666888) (lf 14362173526) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101717107974297) (lf 14967070875) (lf 3522857)) (node (lf 18144022470681) (lf 12819292319) (lf 15906709701) (lf 3539297)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 88521223381137) (lf 17248542897) (lf 1071984270166769830)) (node (node (lf 1155085) (lf 117658213859356) (lf 1155085) (lf 1155085)) (lf 97318121824393) (lf 110514274869385) (lf 1657385142991847472)) (node (node (lf 1237015) (lf 117659824472116) (lf 1237015) (lf 1237015)) (lf 97318524493969) (lf 53331750363153) (lf 3162371)) (node (node (lf 87421711769747) (lf 17047576702) (lf 87421711769747) (lf 87421711769747)) (lf 4228358203) (lf 52232909938719) (lf 3522871))) (node (node (node (lf 1543577607) (lf 3441023) (lf 1543577607) (lf 1543577607)) (lf 1859747) (lf 565315) (lf 15638257833)) (node (node (lf 113811198697607) (lf 123155906297886) (lf 113811198697607) (lf 113811198697607)) (lf 1433763) (lf 1695939) (lf 140754200363192)) (node (node (lf 87421443301523) (lf 136351656640566) (lf 87421443301523) (lf 87421443301523)) (lf 103915996995749) (lf 1794259) (lf 3457297)) (node (lf 51129505521685) (lf 11658900734477227884572) (lf 140202699612319) (lf 3457353))) (node (node (node (lf 1122313) (lf 123154966773776) (lf 1122313) (lf 1122313)) (lf 56628003282983) (lf 47834058006599) (lf 8389501005)) (node (node (lf 10403094675) (lf 13423108168) (lf 10403094675) (lf 10403094675)) (lf 15906250925) (lf 14027432077) (lf 141304224653501)) (node (node (lf 6715326495144419672198) (lf 17046683715) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396149973036613654) (lf 1540282755446259734) (lf 3522845)) (node (lf 88521357615255) (lf 139100905906333) (lf 12986944728738600452128) (lf 3490135))) (node (node (node (lf 92919001325703) (lf 123155503644696) (lf 92919001325703) (lf 92919001325703)) (lf 127005338427527) (lf 118211393151111) (lf 69826438291503)) (node (node (lf 99516071190675) (lf 100066832859176) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 14966972615) (lf 1153061709118554334)) (node (node (lf 1261025489527668744) (lf 139652339056726) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16711622839) (lf 68725987057755) (lf 3260715)) (node (lf 53328528793625) (lf 17114325151) (lf 129757943185604) (lf 3506535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fba4d3c4630aad 0x26ae3a889a9904e 0x1bca4d6c32d06d5 0xff416449af87d6) (w 0x1c4c2f843f387e6 0x1ce43eb855c9363 0x16544d9c17d0e9a 0x26de27180a8936b)) (q (w 0xd324dcc5950ab9 0x26f61e789bb8712 0x1f5a4dfc5c10ac1 0x270e3dc89c1907a) (w 0x1f7439987fd0c1d 0x18bc131855d0e67 0x20f43cb49c588c6 0x27261ad874d138f))) (q (q (w 0x166c4d749cb82f2 0x20d641b8834939b 0x273e1f4825d06b1 0x1d9c3be8247056e) (w 0x1c7c39287210e4e 0x1aac30d47678006 0x274e33986f093a3 0x6b60e580df0359)) (q (w 0x15644eac9c10e99 0x1c44ecc17d13af 0x1cc441f86f293b7 0x41400b47318fb6) (w 0x27762a4854b006e 0x1b844efc6a50a95 0x278e09b835a93c3 0x20ea4f2c6c70dc1)))) (q (q (q (w 0x4dc2ad49e7907a 0x27ae398855893d3 0x27b62d784710acd 0x27be08d84550a99) (w 0x6c2409c8351025 0x26e24f8c3350666 0x1c244f249b98252 0x24a4495892d13e7)) (q (w 0x27de1c786c293eb 0x27e638b871b1311 0x27ee4c4821d118d 0x27f61f883fb0591) (w 0xaba4ffc2150321 0x1c343724a0184a2 0x44c2a54a038d8e 0x28061c38a00940b))) (q (q (w 0x281e4c3821d1189 0x282638887171349 0x1f1a505c3950d89 0xe4c4884a0d9062) (w 0x85445f4a0f872e 0x1b1c3724a11845a 0x28561e88a029427 0x1faa50bc8891116)) (q (w 0x286e41d8a19907a 0x19043614a1d8bc2 0x288638486bc943f 0x24b429e85c50ac5) (w 0x1c0a511c91f1166 0x1c344d14a2587fe 0xdba513ca091342 0x19343624a298816))))) (q (q (q (q (w 0x23fc49f89331457 0x28be205836a945b 0x17fa518c4530955 0xe4c47f4a338c96) (w 0x28643eb4a3586fa 0x28de13b861c9433 0x15923f9c7f50fe5 0xe544434a3988ee)) (q (w 0x210a51dca0f10e2 0xe1c4384a3d8e6a 0x113c2a44a3f8712 0x290e36386e29483) (w 0x284a522c4790acd 0x1d2409d4a478e16 0x292608988948e93 0xd62525c3230591))) (q (q (w 0x154217ac2f905ea 0x44c47e42f9889e 0x293e41e8810949b 0x24a2528c64d0d85) (w 0x1cd43ae4a538226 0xe241c988fc8ebb 0x295e089892c94ab 0x178252cc2510695)) (q (w 0x1fa43e64a5b8fd6 0x297615b84b90f02 0x297e08383310699 0x155a530c107002d) (w 0x92c1a944f389e6 0x29961e886e494c7 0x299e10a83ff0871 0x1e0e15b872f0f05)))) (q (q (q (w 0xdba534c53d0a95 0x10ca535c3f704ea 0x29b61e8824b07e6 0x1b92537c33506d5) (w 0x1b2c1644a7187ba 0x177c50d89ae94e7 0x29260868a4894eb 0x29de25584db0959)) (q (w 0x1e3a53cc2d90591 0x256400b4a7b906e 0x11e42b2495991e6 0x29fe082855094fb) (w 0xdba540c6c714e1 0x100c1644a8384de 0x2a1611689208807 0xaba543c22d12e5))) (q (q (w 0x2092544c2390476 0x20f43fc4825904e 0x2a36356836c9517 0xada547c6c90af9) (w 0x293c41d47818f02 0x191413c82b09077 0x1ce43eb8558949f 0x1784549c7eb1523)) (q (w 0x22bc45c8016952b 0x8f41b688d49173 0x50400b4a978476 0x164c54a4a998296) (w 0x258454c89429537 0xa0c16083389533 0x2a7611d83950716 0x2a7e39c879706b9)))))) (q (q (q (q (q (w 0x5c01b80350c05 0x8ec2b1854b01ba 0x46c5304aa18a7a 0x15d422c84c894c3) (w 0xdc00b80e10d5e 0x14f4550854b0a92 0x8ec222896b090a 0x2a8630b861500b6)) (q (w 0x1542551c0350aa1 0x132400b844f022e 0x2a964ee853f0a82 0x177a553c4530a99) (w 0x116c2a64aa9840e 0x2ab629e85629557 0x2222557c11b1555 0x11642a44ab18d6a))) (q (q (w 0x2ad62bb85c89567 0x2ade0f881e909fe 0x1e7c2af87370fc1 0x2aee22986029573) (w 0x2ac255ec5410a91 0x1af255fc6bd0e2e 0x37400b4ac18e2e 0x15242a58563006e)) (q (w 0x152a561c53d0aea 0x2a761b18a9d01c2 0x2afe4398615157d 0x2aca54ec53d1539) (w 0xb043694ac58a7a 0x2b1e11d82830e22 0x2772564cab110e5 0x8ec22284850a7a)))) (q (q (q (w 0x90430049dd80b6 0x1f6e41387da9597 0x2b3e2ab8acd907e 0x1854361838b157d) (w 0x1ce43eb8556957f 0x2b4e41387bc95a3 0x2b5e24c8ad58fde 0x1b1c37f4ad98bc2)) (q (w 0x20fc413879895b7 0x2b7637983590f33 0x211a56fc13710d5 0xb943374ae180e6) (w 0xb22571c5ff0c06 0x209c3b843db87b6 0xf241ed4ae5902a 0xf6e196834e8793))) (q (q (w 0x15f2573c5930aad 0x199c2ff4ae98346 0x2bb6333860095d7 0xf2e1e583df0591) (w 0x1cb2577ca1b0de5 0xcc4076472d8e5e 0x2bc619986ae8e5f 0x1e74579c7f50fbd)) (q (w 0x2bde072816495eb 0xb2257cc3e10de5 0x1b243574afb8666 0x2b761f58adc95fb) (w 0x14742f04aff8b36 0x2c0e28e85e29603 0xb22582c6150d79 0x2bd41ae4b078d9e))))) (q (q (q (q (w 0x4bc584c55d15eb 0x4a44da4b0b8b26 0x2c363fa87c0936b 0x1cdc3ab4b0f8eea) (w 0x27f2588c17f0eaf 0x83c21d843907a6 0x2c5629185e09627 0x1c9639387250005)) (q (w 0x1c9e18282ff0865 0x2c5e18282ff086d 0x5f258cc1a103d9 0x47c0bc4b1b80de) (w 0x9f457d836a963b 0xcb41a54b1f8476 0x1dc64d487709643 0x1e7a3bbc7370eed))) (q (q (w 0x9cc164479f8e6e 0x147431a84989353 0x74a592c0751647 0x1cdc3ca4b278342) (w 0x1e561bc83da8e6f 0x1242594cad50bc5 0x1df415b4b2b8a3a 0x2cb603a84968efb)) (q (w 0xb223e4c7c90971 0xf1c1644b2f8782 0x206440b43c787b2 0x1242598c7f1102f) (w 0x20dc3a74b3395aa 0xd41a6478f8f1e 0x2cde170834c966b 0x1d4c59cc8190f7d)))) (q (q (q (w 0x2cf605182ec9677 0x2cfe28e852310b5 0x2c825a0c0a103a9 0x1c44284b4386f2) (w 0x26ac2f14b4580ea 0xde44d64b4782fe 0x2d2e33486009693 0x1d9a5a6c12706bd)) (q (w 0x1c7c0014b4f848a 0xfac5a6471f8e42 0x2d461fb84308e43 0x1d4c3b9c8190ee5) (w 0x1f7c51e86ee96a7 0x28f657a855a8fbf 0x5f2583c65b160d 0x8642184b558256))) (q (q (w 0x26d60ff89b496af 0x1c023a8c8270ea1 0xdfc49a4b598d8e 0x2d7609488b496b7) (w 0x2d3a5afc06b02fd 0x48c09583e5062e 0xd741ac8299052e 0x1ce439a87970eea)) (q (w 0x18d459187b90f82 0x1c5c582473580ea 0x2d3e1bc86c28e73 0x2d861c586150d85) (w 0x156a5b1c45b0c05 0xe2c36147d78fae 0x2d9e03a817c96cb 0x2a7a5b4c0f902fd))))))) (q (q (q (q (q (q (w 0x1cd44894b6b824e 0x266447a895b072a 0x1cd612d845d0d6a 0x2a743578ac3158d) (w 0x1cd449e8a9d872a 0x14f402d823b088a 0x2b0e2c585628e6b 0x1b0a563c6b51281)) (q (w 0x11dc23e8aa10e6a 0x1ce455f86170c2a 0x25f458589408e6b 0x111455284849617) (w 0x742552c05b0476 0x1ad45854b6d833e 0x2afc12d845d0e6a 0x28c06847358e72))) (q (q (w 0x2a9423b89dc9617 0x1cd435a8a0893bb 0x157450c85e08e6b 0x5f2552c5931433) (w 0x4a445d4b6f9676 0x2dce1bf86c296e3 0x15425bac7350c2a 0x114c2574b7788b6)) (q (w 0x241c2c9891496f3 0x4140cf80ec96f7 0x2dfe2a0833516fb 0xf8408f81f11165) (w 0x1bcc2ae89b903ea 0x1fbc41f87dd0bc2 0x1ef43df88271032 0x24b42c9851d164a)))) (q (q (q (w 0x247c48e88fd0e22 0x2d8455f845d16ea 0x11cc23e850309fe 0x7bc57b81f08f7f) (w 0x7d40ff83e11166 0x14742ae8aa50e62 0x4bc388892d0b26 0x1cd448e891f122e)) (q (w 0x16c22e87bf04ee 0x140c27f8b61157e 0x1efe582847308fa 0x3bc552cb110fed) (w 0x1d42c5854b0bba 0xe0c1b388fd0ac6 0x16c22284850a7a 0x22541028587153a))) (q (q (w 0x2dd4495892713ba 0x121429e86c31542 0x2afc30b84450476 0x1efc35e8b610e72) (w 0x2de230bc05b0c2a 0x5f42f1805f0a1a 0x8142c3874d0fd6 0x27743eb8895107a)) (q (w 0x247c4958927025e 0x2afc22e8735122e 0x1efc35e8b610e72 0xdfc30a861708ee) (w 0x1b0a30bc6150d86 0x185c30a8735872e 0x32c26f85348c2f 0x20f43b7473981a6))))) (q (q (q (q (w 0x152a3cbc7970f7f 0x68c0e847d78a82 0x2a7606f81ea93bb 0x2a861d683ab0d5d) (w 0x169c25c8a0d0fcd 0x283604b81928b4f 0x153255fc3910d85 0xf345974af78066)) (q (w 0x1bbc41d869a9623 0x2d8633d8315165f 0x17a25bac06f10bd 0x1ad44d24b798b66) (w 0x18025c1c7151703 0x2e1e3018b8589c2 0x17a25c4c44b0aa1 0x1c6c4c54b8b89ee))) (q (q (w 0xa625c6cb050c2e 0xb42574b8f95ca 0x2e4e29e854c9723 0x2c1658287111719) (w 0x2e361c2814706d5 0xa625cacb5302fd 0x5825cbc63500ea 0x15725ccc013001e)) (q (w 0x2c425cdc4630b46 0x2e7621c84350642 0x10d421d832707e5 0x2e862908498973f) (w 0x34a5d1c0c103dd 0x19cc3774ba5816e 0x65c0cc8a5c974f 0x66641d869e832f)))) (q (q (q (w 0x1fec413883f0ddd 0x2eae413883e9753 0x18725d6c71b0d81 0x5825d7c63b0be6) (w 0x7525d8c007000a 0x1a141644bb38146 0xc0c16d832a976b 0x15825dbc439086a)) (q (w 0x2cd45a14bb98b5e 0x16a42b04b35865a 0x15142b24b438a86 0x14f42b24bbb82aa) (w 0x2efe0aa8958977b 0x2f0621d82d906a5 0x216a5e1c53f0361 0x2c425e2c07500de))) (q (q (w 0x1ffa5e3c3d11336 0xf4c1644bc98fea 0x20c43d543c38786 0x2f2e32386c28f57) (w 0x5da3e0cbc90f81 0xdb25e4c4991676 0x1a425e6c05900b6 0xb8c0ea4bcf8a02)) (q (w 0x29862228a6097a3 0x20525e9c5f30c35 0xc141434815904e 0x1ab4546836b17ab) (w 0xfa42ce8a5c97af 0x13b4268866107ca 0x1a7c34d86f10dde 0x20f44138811107e)))))) (q (q (q (q (q (w 0x98c30887f90ff6 0x2f345ea4bd98ce6 0x53c2b2836d06d6 0x64c016834e97ab) (w 0x168c4d74bdb821e 0x209c41f86f697bb 0xfd41e146f78ff6 0xd3a5efc4390876)) (q (w 0x1bdc3064be18226 0x2f8e29685f08def 0x155a5d5cbab0ff5 0x20643fe4be58fba) (w 0x2f9e0a78a968ffb 0x16a42f54bd597aa 0x1efe3df87f897d3 0x1882056c0ad032d))) (q (q (w 0xbc2a6419788ba 0x2fae01785508ff3 0xd325f6c63b0d85 0x20543de4bef8226) (w 0x148424d86a10f7b 0xbfc21c481580e6 0xf3458889fd17e3 0x10ec19389fc97e7)) (q (w 0x2dc1884bf5886a 0x2fcc4fe832117ef 0x2fce5fa83cd1622 0x2fe612d845d0c39) (w 0x20825fdc27d06d1 0x2ffe2ac8bfd9382 0xeba600c3ef0591 0xfe41b44c038342)))) (q (q (q (w 0x301e0d081d0980b 0x29e2604c22d0319 0x13c30e4a798602 0xd4c1978a789817) (w 0x1532606c43b069a 0x17cc3104c0f8226 0x304e01786029823 0x180460ac6ab0695)) (q (w 0x3066290849a982f 0x1c0260dc6ab069d 0x13742f84c1d8606 0x308627280aa983f) (w 0x159a396c72d0005 0x1cc24d4c238b62 0xfd45f88368984b 0x309e140836c97e3))) (q (q (w 0x1842614c31910cd 0x2dc0f84c2b88c6 0x30be05880d2985b 0xd3a201c4090805) (w 0xc241b44c3184ae 0x1b1c20487011867 0x26b4182836c986b 0x1ef424c4c37865a)) (q (w 0x1ef629086730d3e 0x5a259bcb37069d 0x1a6a61cc007000a 0xbfc1b74c3b8ce6) (w 0x30fe20189ac987b 0x183a620c03103a9 0xb943744c4388c6 0x311e18c8846988b))))) (q (q (q (q (w 0x142a624c3f91359 0xc644324c4b8172 0x13402980ca989b 0x314618c885a989f) (w 0x58e0b3800d02c5 0x59e10e89fd0871 0x1fea629c05706d1 0xd545f347fb904e)) (q (w 0x8e411e8be0904f 0x31561818b0697cf 0x315e1ea83c50591 0x2d6262cc5a31165) (w 0x1c0262dcc570606 0x30f421c4c5d8d4e 0xfdc1b74c3d87ea 0x1d863d3876098bf))) (q (q (w 0xd3a630c5f70dc1 0x15444f086ad0bfa 0x1812631c113140a 0x319e3708c658d46) (w 0x2c1c16484050e05 0x1a9c32a86e298d3 0xf4421a834d181a 0xcb41988168981b)) (q (w 0x26de01989b698d7 0xce2142c23b0509 0x196c3694339847a 0x1a2e32b868a8da7) (w 0x1a3a244c4450911 0x195c346468f8cae 0x121e22284868d1b 0xa0a242c4450909)))) (q (q (q (w 0x8ec14442838476 0xa1e11d82868513 0x19ba348c6570d21 0x8e412c466f8caa) (w 0x31261b98c4884b3 0x2f3a53cc23914f1 0x42c4de4bcf8cae 0x199632886648217)) (q (w 0x9b2134c23704d1 0x8dc135426d846e 0x113621f844c84d7 0x11b2237c44108dd) (w 0x194c340446d8882 0x91e11a82468d03 0x29aa124c2350491 0x20c52749bd82ae))) (q (q (w 0x29ae47d8a98949f 0x2eb254cc3791669 0x4a45cd4b358716 0x2fd610c8bf49737) (w 0x2052279c5a109e5 0x10a462d48158632 0x2fce10c8bf28853 0x1ef2536c23914d9)) (q (w 0xd545ea47bd8c4e 0x2f663148bd897ab 0xa3b3c2350ecd 0x1c8c001472b8e56) (w 0xe39480028e47 0x36a394c74101b5 0x1de415b40db8e86 0x1d0e3bd82b68e83)))))))) (q (q (q (q (q (q (q (w 0xbf215bc77f056d 0x1e841d042fd8f0a 0x1de63e284b88743 0x12e23bdc7c70971) (w 0x1f3425c477f8f96 0x12e63e784b88f0b 0x13d226cc7d109b1 0x1f8c2b844f58fa6)) (q (w 0x13d641e84f48ae3 0xe82394c8370e51 0x206439f43a1906e 0xbf640c82fc8e7f) (w 0x36a3aac7f50ea9 0x1fd426c40db8fea 0x1d7e3d3875e89b3 0x1d023a3c82f0e8d))) (q (q (w 0x20bc3bc4741905e 0x1c8e41887228ef3 0x1dea3a1c8310e85 0x207c3b4477b9062) (w 0x1e8640f87ac8ed3 0x200a3d3c81f0f65 0x203400147ad903e 0xade40682b68007)) (q (w 0x1ed23bfc80d0efd 0x1fa439547b38fd2 0x1e163f487848e57 0x5a3adc7a50eb5) (w 0x111c00b44bf897e 0x110e2218016888f 0x5a3d2c8d7002d 0x111400b443d887a)))) (q (q (q (w 0x11262248016888b 0x5a262c4c5002d 0x251c00b47b59206 0x1f1e4ae80168f8b) (w 0x5a3e5c961002d 0x24c400b47cd9296 0x1f464a980168f9f 0x5a3e9c879002d)) (q (w 0x246c00b47e3929e 0x1fd642c80168fd3 0x132200bc89b002d 0x236c2644015802a) (w 0x2e00584c89007 0x200a008c0110991 0x8cc3d244c991de 0x10f646c843c8f4b))) (q (q (w 0x26f2224c23f0891 0x23343da480386f6 0x1f1646f87c48f6b 0x1f2a3e3c8f70f8d) (w 0x238c3e647cb91f6 0x1f3e46a87ce8f9b 0x1f4a3e8c8eb0fa1 0x239c3f147d390de)) (q (w 0x1fa646887e88fc7 0x5a3fac84f0fe9 0x2c7c1b740179122 0x205631a8814901b) (w 0x29b2209c4130851 0x19743024429870e 0x4400a89589033 0x256240fc9970016))))) (q (q (q (q (w 0xd6a417c14b0282 0x20de42288318f3e 0x4dc41ec3eb17ba 0x16ac2da8010909f) (w 0x21e61f589e290b3 0x226e1288331069d 0x1ed246bc40306d5 0x248a46dc1010222)) (q (w 0x248a477c91d08c6 0x93c1a749038ce6 0x110a498c32d1237 0x251e2a88a050a82) (w 0x2bc0ed80ad03b9 0x5043f440ad83ba 0x2b9435040af8296 0x76e03785230536))) (q (q (w 0x76a0eec2db18a9 0xff421c41db8632 0x3002209cc570826 0x10ec21a8321064e) (w 0x253e1fa84389297 0x254e4a58c570642 0x10d24aec44b0a9d 0x47c2b244138826)) (q (w 0xc0418580ca92c3 0x278e01a834a937b 0x126a536c51d0935 0xb7c5394b1f9652) (w 0x1c0a539c6e90dca 0xc841644b298d8e 0x48c3924c55864e 0x19cc131860c98b7)))) (q (q (q (w 0x31be2c786f298db 0x31c628985190971 0x5fa639c6a70dcd 0xcbc6014c7581ea) (w 0x8dc11a829498ef 0x16f42a18ae898f3 0x1d5c40e4c7b8d92 0x15140a980ec98fb)) (q (w 0x3b6081819f0662 0x40e044807d12b1 0x23cc4cb8c5510c5 0x24f446a8c5498ff) (w 0xc3a54c8190aa 0x201c332413d827a 0x286c2ee48078f0a 0x32161fb836a9907))) (q (q (w 0xcb41b98c8782b6 0x322e2c785dc9913 0x22d2646c5c51651 0x2322647c94307fe) (w 0x323e64783f707f2 0xa6a648c3731641 0x1b2c3724c9380be 0x325e05c80d0992b)) (q (w 0x171464cc3ff1651 0xc3a24c9b8e1a 0x1d1608c854a8007 0x16046454c9d8a7a) (w 0x138e27180aa9917 0x183264fc4770ac1 0x98c3074ca18ce6 0xfac2cd86f49947)))))) (q (q (q (q (q (w 0x41c08d843c994b 0x32a623a84a6994f 0x32ae2e185bd103d 0x1bba656c0f10e55) (w 0x9841ae4caf8cf2 0x2c00887ca9963 0x22406a4cb3933e 0x1c345944cb58142)) (q (w 0x30be03e8c2e996f 0x35265cc3730861 0x284044800b0a52 0x32f605180ca9977) (w 0xdcc1b54cbf8162 0x32e61fb8cb89983 0x1a621f3c3e70de5 0x316a661c6510ca6))) (q (q (w 0x1c3464c4c5b8256 0x894107884a9933 0x331e093835a998b 0x1bca522c1591489) (w 0xf8421b4cc993ce 0x29f60ac8a7c9997 0x333665a8c2f12b1 0x333e0a9815912b1)) (q (w 0x1bc25dfc15d177d 0x27f2178c2f105e6 0x3bc0bf4cd18146 0xcb41b9834c99a7) (w 0x2fde2038bf699ab 0x2ab266bc40b1651 0x5543e34cd9823e 0x8d414b4cdb82ba)))) (q (q (q (w 0xc07e4cdd846e 0xf441e788a88007 0x337e1e88cd481fb 0x5f4670c7571059) (w 0x26942e288c699c7 0x339e03a829699cb 0x2c82674c50f0f91 0x10ca675c37307a2)) (q (w 0x3c42c44ced87f2 0x1f243bf87250fca 0xd4435386e499df 0x1bba679c3d119e3) (w 0x28544ce4cf58ca6 0x338435c4cf79332 0x1ae267cc17d19c3 0xa5c67dc7731052))) (q (q (w 0x33fe03a849899fb 0x165c2f084ef0ddd 0x33061968cc089df 0x110a680c0d90005) (w 0x1d40bf4d038072 0x341e28f849a9a0b 0xa5a5aac06116a9 0x112c5c940238046)) (q (w 0x28e629e8a389a13 0x5e2685c11b0f8d 0x1dcc14c4d0d99c2 0x2d4c14d4d0f8ea6) (w 0x20aa689c17f1a23 0x23dc5e34d15961a 0x3bc6844bc787a2 0x14f408c854e9a13))))) (q (q (q (q (w 0x340e11c8d029a2f 0x159a68cc05b0ad1 0xd7268dc11f0b16 0x542224d1d824e) (w 0x34864d5817c9a3f 0x5400580110f99 0x2b5424d4d2392f2 0x3332693c5e11a4b)) (q (w 0x2efc2b14ccd841a 0x34ae0838aa69a53 0x34b623c815d0ac9 0x178a697c53d0ad1) (w 0x96c14b4ad795ae 0x1d5c6698b929a63 0x349c669c7f70896 0x1b2c3734d338bc2))) (q (q (w 0x333c65585669a6b 0x1d4c59c849a9a6f 0x34ee35285489a73 0x335269ec3ff0e09) (w 0xa5a69fc3cf0232 0x98c14b4d418f7e 0x35164e4817c9a87 0x183a6a3c4cb103d)) (q (w 0x86421b4d419a82 0x2dae5b5874c9a93 0x1bba64fc53d193d 0x1e644e64d4b8ce2) (w 0x1bca390c7211a9b 0x166c4d24c839906 0x1e7c4004d4f918e 0x165c2c787849aa3)))) (q (q (q (w 0x165c2c787c89aa7 0x355e3cf83589aab 0x32ce4cf80151965 0x25826acc0ef14d1) (w 0x171445b496188ba 0x1d540ba4d5b92be 0x2d4c0be4d5d8f3a 0x14d26afc29916a7)) (q (w 0xc345884d6189ee 0x8645fa8bf3173a 0x358e2c385dc97e7 0x359611e82390695) (w 0x11ba6b3c6a7069d 0x11742b447b18f62 0x26ac2f04d69823e 0x15926b6c17f1ad7))) (q (q (w 0x34942ed4d6f8906 0x46408d80169a4b 0x35ce1e783529ae3 0x25ac45d8bf310b5) (w 0xf3c6b24d7591be 0x11e468f4d779122 0x14f44f74d1f88e2 0x35c60838d709af3)) (q (w 0x111411e8afd0991 0xc241414afd8892 0x15326bdc61d0c32 0x278c1a64d7d820e) (w 0x35fe186868e93c7 0x111a6c0cb2915b6 0x286c3774d838a8a 0x7526c2c5dd1437))))))) (q (q (q (q (q (q (w 0x101c5fd4d87814a 0x4641e3834c9b13 0x363661b83c89b17 0x22f26c7c0b10195) (w 0xe2c3604d91824e 0x36563cb82969b27 0x1a426cbc7170d81 0x1c46834d9989f6)) (q (w 0x366e031817c9a0f 0x25126cec11906a1 0x367e220843f0922 0x3686069802901a1) (w 0xda26d1c5990bc1 0x14f43574da584de 0x36a62dd85609b4f 0x2c1630c8b050c35))) (q (q (w 0x14042434dab8dd6 0x3940d94dad8c26 0x36c63f9882a9b5f 0x36ce104851f0bc1) (w 0x2aa6dac5fd0a9d 0xa606880d30052 0x17ba6dbc11f06dd 0x36ee2db8db98a4e)) (q (w 0x1c02597c673165d 0x1c543604dbd8d1e 0x370638786c09b7f 0x64a6e1c4ff0911) (w 0x2f026e2c08d021e 0x2f0638983f3079a 0x1ed26e3c7191819 0x104a6e4c13f028a)))) (q (q (q (w 0x1ab4607441387f2 0x37365ed802f1b97 0x121a3dec4630f79 0x1346054dcf809e) (w 0x374638886c09817 0x374e1b6804d031d 0x17826eaca930bb9 0x1c342094dd79b62)) (q (w 0x37663868b588827 0x15926edc0850325 0x1a3a6eec14f151a 0x1a82309c5010c26) (w 0x2042234ddf8a46 0x378e27f84869bc3 0x15146f2c5650ac6 0x37a60a281909bcf))) (q (q (w 0x1bd26f5c0790426 0x2cc42f14ded8ce6 0x12c0c94def8d3e 0x37ce2158df1831a) (w 0xe40c9842b06a5 0x306c3014df5805e 0x37e633486e69bef 0x23f26fdc53f0a9d)) (q (w 0x185c30d4dfd8d66 0x2140c446178c32 0x17cc2ff4dff8212 0x1974701c63b1c03) (w 0x30ce1868c329c0b 0x1ed2703c4530aa1 0x2d22704c11b020e 0x1832629c32d18a6))))) (q (q (q (q (w 0x12c0674e0b9756 0x383e231855c9c1b 0x9f43428c5d1809 0x384602b828698bb) (w 0x1ed2709c3d71405 0xdac1b480dd00ae 0x18ec2f986169c2b 0x386609785589c2f)) (q (w 0x10ca70dc63b0d7d 0x13cc27a4e1d85be 0x13ce4e0867908be 0x2e9c27ac83b0d31) (w 0x14f42a4483b8ce6 0x1c0c6198b069c3f 0x10c2710c4030e0a 0x32a711c21918aa))) (q (q (w 0x1c443814e258062 0x38a622985489c4f 0x30623dec0710f79 0x27042ad4e2b80e2) (w 0x38be18187049c5b 0x38c659083ef14f1 0x7c2719c7b90931 0x2e9a71ac36f00a6)) (q (w 0x2eac3784e37959a 0x254e11789529c73 0xd6271dc15d1779 0x4bc2ad4e3d846e) (w 0x5f403888569c7f 0x390e2f986ae9c83 0x152a722c71b0bd5 0x3912723c549006e)))) (q (q (q (w 0x8142f14e49845a 0xac419488569c97 0x340a726c05f00e2 0x393e1a9834d0662) (w 0x394644c81a3116d 0x3942729c0f702f1 0x153a728c1ff040a 0x395608c83cf1c9e)) (q (w 0xe3c0be80751201 0x395e653854a871f 0x152c72cc0df0879 0x2caa72dc5791c8e) (w 0x2ce421f84410c46 0x397e3388e169cbb 0x3986382830f03e1 0x2c5272cc1111cb1))) (q (q (w 0x7ec6ea4e638402 0x255a732c1370b2a 0x11542a84e678d66 0x1acc48c4e69822e) (w 0x11043188b2a9cd7 0x38a44a24e6d887e 0x1ae2738c6311cdf 0x1ae25fece3f17fa)) (q (w 0x11044f44e719ce2 0x39ce075854a93d3 0x111a73ac0c103e1 0x23642a5854116ee) (w 0xcbc19881b09cef 0x39de72c8e769cf3 0x39ee1c6825106a5 0x2e2a73ec6b112b5)))))) (q (q (q (q (q (w 0x85c0d74b8b8b5e 0x11042ad4e7f8446 0x3a0e02f84929d03 0x1c12742cd15092d) (w 0x2c21e4e878b6a 0xf3c0d84e89802a 0x18dc24b4e8b874a 0x35ea746c43f0882)) (q (w 0x962747c4770be6 0xf5c3744e9185ca 0x3a562208ca29d27 0xd4a74bc3d70dc9) (w 0x1ae274cc251070e 0x18dc7468e9b9a2a 0xa3c35c4e8d80ea 0x3a345538944851f))) (q (q (w 0x240412b843d01d6 0x256c1e88ca71d32 0x2aac21e4e9d8d62 0x3a741a886ad0662) (w 0x1ac44ad83d1194e 0x39d62db8e749557 0x21da74ec47d1af5 0x38fa555ce771556)) (q (w 0x39de4a488211382 0x19a436383d50dc5 0x37c08b843c9d3f 0x2aae5558e6a9d43) (w 0x38fc4e088211ce1 0x37c7394e718882 0x3a9629e8e469d47 0x2dda753cea116ed)))) (q (q (q (w 0x2bdc0ea4ea98222 0x1b2c0d9820f1d42 0x1c5c21e86e50d4a 0x2aac4ab8e5b07ae) (w 0x3aae29585ee95ef 0xe54756c6490d89 0x3ac632386bc9d5f 0x5e2759c7170dc9)) (q (w 0x3ade71f8eb593aa 0x6c41d283ad1d65 0x2aac4ab8e5b15ee 0x158c27f856495ef) (w 0x3ae61c8834c9d67 0xd3275aceb50abd 0x29a44a44ebb8716 0x3afe1cb86c09d7b))) (q (q (w 0x3b0610980910311 0x1af2761c7091651 0x81475b4ec58c82 0x2bda75bc12f0882) (w 0x39344804af79d46 0x5f472e838f00ea 0x115412b803a871f 0x25142a580eb088e)) (q (w 0x1f7446c825b071e 0x4bc3ab817d00be 0x1f843af81c7013e 0x29a44a484411c7e) (w 0x65435a8919194e 0x2534102895b0b0e 0x11040978a3d1132 0x24646538a691292))))) (q (q (q (q (w 0x3aea04fc95b0d6a 0x329c04f83b11cf2 0x27e4ad86b51232 0x3ae40e3c6b51231) (w 0x1ab407581b1074a 0x27c43b8e590a96 0x3a9c21e409f92b6 0x2aac4ab8af7013e)) (q (w 0x158a1c7c92f1cb6 0x39cc1c7475f8b82 0x396c497809f1d42 0x27e57b8aab12ae) (w 0x2eb21c7c62f1d29 0x2afc48c4ca7872e 0x1c3c35e4abf8d6a 0x2e9c5d5860a9c9b))) (q (q (w 0x71a72cc4410ce6 0x18ec35e4e5b8716 0x396e72d895a9ce7 0x255c57b809f175a) (w 0x4bc2af409f9556 0x2aae1f58cc68abf 0x17b2362c38b0d89 0x1ad44ad4af7844e)) (q (w 0x1ffc5798e3e9cf3 0x3a8e29e85609d43 0x3a9e2b080590ac5 0x2a2c74a863b12a1) (w 0x251403a84970f72 0x24bc21f84410c8e 0x19244804eb98c46 0x356a75cceb91d8f)))) (q (q (q (w 0x4340d781d71cb2 0x15dc24189510a96 0x14f475385650b16 0x3475c8877029a) (w 0x159a6adc623013e 0x3a9a75cc15908fe 0x27dc48c4ec98a7a 0x18a472c49f78d6a)) (q (w 0x240435e871112be 0x3b242c586c3072a 0x42765cd5b013e 0x150c0084ecd89f2) (w 0x29dc2b2856709f2 0x29de0268057095a 0x173a767c1590ad1 0x15dc30f86fb0a0a))) (q (q (w 0x1594753815900ae 0x3b4635484830d7a 0x1af436187151cb5 0x15c5de4ed19da2) (w 0x25442418ed10c3a 0x356e04f8d5b1d96 0x39ca765c0570ac9 0x19ac12c4ed18e1e)) (q (w 0x3b563888e729da7 0x19044a28e5d17c9 0x1c5c72d4be58882 0x164c5f28e5b8d86) (w 0x39766cc84ac97cb 0x257c5f2871b1299 0x356c4a48ed51ce6 0x15442fb86bc97cb))))))))) (q (q (q (q (q (q (q (q (w 0x1c40be49e193c2 0x7d410d8e409daf 0x143431384909c83 0x2ce472085f11db3) (w 0x38fc3f087dd0eae 0x390621f8441025e 0x16e44af86271cb1 0x21dc10b85eb0b16)) (q (w 0xea46de4e419c82 0x6cc2e982c1075a 0x17ac2f8857709f2 0x14dc2f341b3801a) (w 0x8ac26084bd0aee 0x89c0d7422b9cfe 0x3b642f343ad8aee 0x38fc3ee8b39075a))) (q (q (w 0x39040d9822b10ee 0x10fc220848b0e36 0x25244a8894d001a 0x8ae2d18e588367) (w 0xeb637f8d7f0e05 0x25146bfc71b1d61 0x356c04f894d0366 0x38fa0d9cbe5125e)) (q (w 0x2c345954dbd8882 0x1104317838f0ffe 0xe643604e41887e 0x2caa72ccdbd10ee) (w 0x2ce4313843f0882 0x39044808e590fba 0x356c4a48eb1128a 0x6cc5f28951125e)))) (q (q (q (w 0x2ce43138b2a9c83 0x10fc2208e3f0fba 0x39fe32486c29cb3 0xe6672c88770732) (w 0x27da72cc593174d 0x27de384895b0c9a 0x257c5738acd1cb1 0x11041cc894513ee)) (q (w 0x256c3238abe8733 0x251428e8d9e93ef 0x21dc4af870913ee 0x2c345798dbd15ce) (w 0x24043148e950ffe 0x25440d98e410732 0x11046ad894917ca 0x18c474d41b3925e))) (q (q (w 0x27de4a283999cda 0x2afe03f83930561 0x240413c80831401 0x2464339863312a2) (w 0x1ae435986230dde 0x270457988211086 0x2806220859315ce 0x28044af870d1cf9)) (q (w 0x44c2a84a0193ee 0x255c500809e959b 0x114c5c94a018366 0x14f41cc8e6e97cb) (w 0x390629e8a409ab7 0x255a736c2091629 0x6cc50089491ab6 0x356e23f85689403))))) (q (q (q (q (w 0x39be365857b0361 0x14f474ac10d0a95 0x62c217818e9d37 0x3b6e4fe84309db3) (w 0x152a76ec6a50dc9 0xe944dd4edf8af2 0x3b7c00681b10756 0xeae35989190226)) (q (w 0xeac74a86a514e1 0x1ac4359895b1232 0x3b861c48c0c8757 0x6cc4ab83ab013d) (w 0x208435c43ab9402 0x256c1e88e989dc7 0x3bc75e4ee58d62 0x1d5c4e0817913d2))) (q (q (w 0x189435c882d1042 0x22dc4a8812703fe 0x23641948bf3149e 0x28c2527c38712aa) (w 0x1ae44a4862308f2 0x1fbc4e088251b7a 0x215c1048b150fd6 0xe644a28083149e)) (q (w 0x20841478a3c949f 0x4bc6de89b31382 0x387c4a4428f8882 0x10da147c28f1d7b) (w 0x315403e80cb19a2 0x226442b80b10342 0x81410488b71d16 0x23640fa81ff1ca2)))) (q (q (q (w 0x114c147800d12aa 0xe644a28a4f1202 0x293e0ff85dc851f 0xa3e43b828f1cd5) (w 0x32740068e6f14c9 0x334635989191cfa 0x3adc48080ef1dc9 0x384c35c88990c66)) (q (w 0x257c410895b1232 0x164c4e086b10d66 0xa3c66889491b7a 0x39f44ab428f90ee) (w 0x28041d5828e99a3 0x24bc0d98957013e 0x1c645328e6a851f 0xa3c4a681b312ae))) (q (q (w 0xeae04f800d1cde 0x17c42f584e11d99 0x154435287190dc2 0x88c0868edf0a96) (w 0x25341d5809f12aa 0x3b747384223851e 0x88c43b871907ae 0x24bc0d989570756)) (q (w 0x6ba111c28f129a 0x421d5c5770b66 0x159c373847f0cce 0x6bc0d88159074a) (w 0x255400683ab1cde 0x341d58ea6835f 0x39aa0d7c1af0af2 0xeae4a4853d0e8a)))))) (q (q (q (q (q (w 0x6ba2bcc6a51d4d 0x253411189490756 0x27c0d98957051e 0x6be60f86e8813f) (w 0x88e38c822d0bd5 0x3342147c5b31489 0x74204fc1b3013e 0x381a0d9c227079e)) (q (w 0x85c45b43ab8226 0x110471f89e910ee 0x25540088e8893d3 0x307e175866e9403) (w 0x180a668c541154d 0x1a945324dbd8be6 0x1ac44ad85490e32 0x16dc2f44e5188a6))) (q (q (w 0x14f473b86b89ce3 0x24bc31884410a96 0x299273bce51128a 0x17c0c54e7d8e32) (w 0x27a47408497023e 0x208441589c1161a 0x152c29e89490d72 0x21dc318843f0882)) (q (w 0x39444a2892f1cee 0x39de194843a93d3 0xf4438c8387045e 0x2c3424b807110ae) (w 0x3a3435c89011056 0x44c43b86b112b6 0x2514318843f0882 0x28024f4ce5113d2)))) (q (q (q (w 0x1c12728c5a90b5e 0x39aa740c4f909f6 0x3a9c22249e993d2 0x4dc55c88789d13) (w 0x2ae626d85f090f3 0x3a2e2a486a50dc1 0x2a3a766c4db09ba 0x3b7e7668a010a7e)) (q (w 0x1c6c772c3910d81 0x3ba638a8e789dcf 0x3ba4775c22d0be1 0x3572773cee71232) (w 0xe544808cc700de 0x35760938ee90d82 0x257c6e08425148d 0x226407b8d5d07d6))) (q (q (w 0x8741138857116e 0x21dc2f881f5045e 0x27a44ab8ee91dce 0x25426aece79125e) (w 0x2cd448c4e79871e 0x35764f489571aba 0x3b9e4f486bd12ad 0x3b9c4f4864912ad)) (q (w 0x257c43c88b69dcf 0x162c22085ab0b5a 0x3ba6174866e90f3 0x71e29f8e57038d) (w 0x124a72bc5431d4d 0x395c4a48e3f1386 0x10fc2208075038e 0x71e6ae850d125e))))) (q (q (q (q (w 0x21dc4f48e4912ad 0x255c6bf8945038e 0x18844a841c793d2 0x2a2c14c838f04b6) (w 0x12543e187b90eee 0x215c31a831900e6 0x14ac27d84f7128a 0x11040e38a010a4e)) (q (w 0x3574286892f087e 0x96c5d78950838f 0x1ddc5458299071e 0x1cc24a87c30f72) (w 0x215c31a8d7f8632 0x149c29584f7128a 0x143421f84411402 0x1a8c354857c9c93))) (q (q (w 0x3574724809f038e 0x71e49789e912ae 0x13dc4a28d7f10ad 0x110450085270a56) (w 0x3b7a6bfc50d087e 0x1af43118d7f0982 0x1c546ae809f125e 0x27a44ab81c712b6)) (q (w 0x252443c8a00813f 0x24bc04f8e5109f2 0x21e44a4409f9aba 0x3b9c48041c79ca2) (w 0x190c3614879813e 0x17962f28e449aff 0x255c49781c710f2 0x3aba0e3cd5d13d2)))) (q (q (q (w 0x71c50084f90bca 0x24046ae89e912ae 0x2c346cf409f813e 0x189c30581c78ffe) (w 0xe3c70189508bcb 0x1cc24a87b91516 0x240431a843f0882 0x27a44ab892f1d5e)) (q (w 0x251426e84db0a1a 0x27c29888570a5a 0x27a44ab871b1aba 0x25440e3838e813f) (w 0x1474311892f0c76 0x27c4a68647128a 0x25420e3c6bd1d8e 0x210c72c86ef1cbe))) (q (q (w 0x164c220855715e6 0x1c444af809f129a 0x270c6cf438f838e 0x251428e89a70c4e) (w 0x18ec73c8900887f 0x367c3dc8a8b0c92 0x24bc72d89450c46 0x14f471441c7838e)) (q (w 0xe3e1c78949092b 0xe3c4a241c7838e 0x27c4a681c70a3a 0xe3e545860e838f) (w 0x11dc6bd8a770c39 0x179226dc5f30c82 0x17964a284410ce6 0x255a42bca1d0de9))))))) (q (q (q (q (q (q (w 0x381c4a248798d62 0x255c04f894d0732 0x3adc75e49c3838e 0x270c07781191132) (w 0x2514359891908a6 0x27c4a6892f0732 0x178244cc1c712ae 0x114c252492f8b16)) (q (w 0x13fc28086fe9387 0x28062ca85dc93d3 0x399a53bc4870ac1 0xeac4fb4d5d838e) (w 0x27c4a6889910ee 0x357448c81c712ae 0x71e0898a68813f 0x63a44cc5430ac5))) (q (q (w 0x53c55649f78222 0x180c74885fe9abb 0x399c48c4e038d52 0x27c724c377070a) (w 0x396e0808cd09ca3 0x399e0a580810321 0x2b363598acd1231 0x394456686c312ad)) (q (w 0x374e0a58dd2959b 0x37044a68595087d 0x51c45b822b12be 0x14f44a48dd317ae) (w 0x27c46c854d0d5a 0x10840c8422b92a2 0x1ab4546836b009a 0x10f42a4809f0296)))) (q (q (q (w 0x188c11581010222 0x19245f686470d82 0x36341a6422b959a 0x256c48c832d0226) (w 0x255446c86b10d66 0x10fe1158957013e 0x2464088832d1861 0x50421e809f0d66)) (q (w 0x255c04f843f0296 0x8ae04f8e490456 0xdba21ec7090d81 0x14742f2443f87f2) (w 0x22de356836a8bcb 0x377246cc70b13c9 0x25324aac04d009e 0x254438d895f0bca))) (q (q (w 0x25145f686c11ba2 0x27c1be822b08a6 0x44c66f422b90f2 0x8ac4ad8e6b0bcb) (w 0x38745214879813e 0x255c1c28d96928b 0x8ac4ad809f10f2 0x21e617182588457)) (q (w 0xd320d3c1a7075d 0x9441ed495186ea 0x3a3443b4a4386ea 0x2242534a8d8456) (w 0x10162028c76959b 0x159c2b184831b05 0x360e181869098ef 0x3636128832f0695))))) (q (q (q (q (w 0x2972525c31d1495 0x9626eec3e507d2 0xbdc1344e1d8072 0x28da134c60b0c1e) (w 0x14a462542f78be6 0x12640b885e09897 0xb241e58d349c93 0x394631886b89a6b)) (q (w 0x2c00880150fa5 0x41c3974e6b910a 0x37454e4e798a82 0x3a361d481b0953b) (w 0x3a46293852d0021 0x271c75bc12f06b5 0xba41d182c89d7b 0x394a763c6e50dc2))) (q (q (w 0xac1544edf83ee 0x150c6d44ee7806a 0x7ae74681ea9b53 0x3a3628f82010bc1) (w 0xbda335c66b0c09 0x32c412342f78c7e 0x1df439587690272 0x142434742478f02)) (q (w 0x13ac2364769861e 0x3bbe2c985589ddb 0x233a778c7eb0bb5 0x21144e94ef38d6a) (w 0x1ad447a4ef58f3e 0x2ea65d4860c9def 0x3be61a680dd0f49 0x19241584efb9532)))) (q (q (q (w 0x41c3d24efd8096 0x300612a8c009dff 0x8cc1fa83c90696 0x3c061bc832d11da) (w 0x374781c11b0f49 0x3c045a48c531e0b 0x33a780ccdf06f2 0xa8477e40cf8a1a)) (q (w 0x1832150c05706f2 0xde43604efd8f7e 0x3c2631d88e89e0f 0x237403a8b5319b9) (w 0x26d2785c6230c8e 0x2d3a4dac07508c6 0x54445681f71e16 0x15c08f82570f4a))) (q (q (w 0x3c2e3ca83cf111e 0x3c2a786c51d15ad 0x15c77d80571e0a 0x358a77dc379065a) (w 0x464421888f0fe6 0x358e2d181ff0de6 0x23846b18b3511c9 0xd3406e87a502ba)) (q (w 0x23e458888ad1532 0x30141f083f507ee 0x23b41198efb06d2 0x3c0447a8379065a) (w 0xa8471882b09ac7 0x1e94629804b00ae 0x2a641a6834b01ba 0xa861bc832d11da)))))) (q (q (q (q (q (w 0xa8458883f51b49 0x23b41198d631196 0x2c42150c379065a 0xde461b88ed0466) (w 0x30045a44d638542 0x23b41508c370466 0xde41968d630696 0x300611b8c428543)) (q (w 0x358e5458c439e12 0x2e326d2c7111e0d 0x1bc42cd88ad07c2 0x18343fe8841174e) (w 0xcb431182370ce6 0x2cd447282a110da 0x1b0c6d288f911d2 0x18ec5a742a186f2))) (q (q (w 0x53c2b242a18542 0x369665088e8971b 0x38c631182370c7a 0x3bee5f085fb181d) (w 0x339e11a823719cd 0x23c248dc11b1235 0x3c161508f018d62 0x33aa77cc9e31df1)) (q (w 0x3c1447a8f0984a2 0x3c142f288f49e17 0x3c1618c8c788bcb 0x8cc38c8953109a) (w 0x43c4984f0f91da 0x1ac447a493186ea 0x9d407281609e23 0xdd4196891a9e27)))) (q (q (q (w 0x3c562c585589237 0x23d25e9c27d17a5 0xa8447886b119be 0x37413d8f029e2f) (w 0xda2781cc371e2e 0x3c0e1968f0307ea 0x3c0a78bc45d00b9 0x33ec6734f0386e6)) (q (w 0x3c6e22984a89e33 0x23c478586331195 0x7dc4474f1d8542 0x3bc45681791b16) (w 0xcb477c8cd502ae 0x23b45888373023e 0x20b43ab82331e06 0x3c7415088f10d72))) (q (q (w 0x1bba2f2c5e510da 0x3c3c7884d8b8b26 0x1bcc1f089ac9e1f 0x23c435c882113ce) (w 0x23e41b98f1d0542 0x3c3c47285931892 0x17941b98c4911f2 0x3c7435c882d0eee)) (q (w 0xa844788f0b1196 0x33040ae8ef88543 0x324412a82c907de 0x23b411983731622) (w 0xa844708f03065a 0x1796037817e8543 0x23a277cc1131819 0x18dc31688dd1d1e))))) (q (q (q (q (w 0x1832316c6231196 0x3282747c79b0ffa 0x1ab41a74f03846e 0xe2438c8c629e17) (w 0x3c3e4e38ee298c7 0x1c6453286a51c51 0x232c1c38a589e23 0x237453286a71e32)) (q (w 0x318c43687191e22 0x3c4446e4a5987a2 0xaaa52cca590c62 0x36341648a4b04e6) (w 0x232c474838704a2 0x8cc33486330c4a 0x318e31183d111da 0x364a788c12f06b9))) (q (q (w 0x296652c88f10e32 0x237278ec2551695 0x85421a4f1f8c8e 0x364c78c88f09e43) (w 0xe1c4654f2390da 0xd72791c6231e46 0x188c11b8f259e1e 0x323471888f89e4f)) (q (w 0x1e7c5458e3d07c2 0x22b435c882d1042 0x3c9c097812711c2 0x234c3118f2311ba) (w 0x364c478886d0542 0xc4c6a4884c9c63 0x1ddc14b8c7900de 0x8d411b86b9105a)))) (q (q (q (w 0x1b8c3528a7c9a93 0x18c43168c6311ba 0xf441c388cb1a92 0x238443682a107c2) (w 0x3bfa316cd9311e2 0x14f46bc8aa7148a 0x18c446e86f30b16 0x1e7c41088450d72)) (q (w 0x234c3168e3d138e 0x364c47888e10542 0x18b457f88ac8c5b 0x239415088d3046e) (w 0x2f9446e462d94b2 0x3232522c6b90c62 0x347471e88ad07c2 0xd143724aff846e))) (q (q (w 0x2bfc4e38821148a 0x238431688f90d8e 0x23c443682a111a6 0x1aa455d43459b26) (w 0x1b942a783430c5b 0x223c102817901de 0x18c446e84531502 0x38c452c88e50d72)) (q (w 0x271c410879d0eaa 0x21b41a2812f06ba 0xa844698d9311e2 0x23e2447c6c7046e) (w 0x1e74579888f1dde 0x21b41a2812f06ba 0x234c52c88e5046e 0x18cc35c43458542)))))))) (q (q (q (q (q (q (q (w 0xd161c48344911f 0xf846318f0f1c79 0x292c35384330dc6 0x8cc1288d8d0696) (w 0xd1415088d311da 0x29161e88d9311e2 0x31e41f083130865 0x20b43cf87771c7a)) (q (w 0x2914465888f0c66 0xd1415088d307a2 0x305a1a2cd9311e2 0x23c2522c2510c96) (w 0x271c41086b90e2e 0x81c58a4a81868a 0x21341898b56982f 0x2132646cf0518f2))) (q (q (w 0x35260fa8219162a 0x4bc6a48ac311c1 0x292c356886d0862 0x3a646c6834b0226) (w 0x22b464688cb04a2 0xd741f083eb023e 0x1e7c3bb87f31c7a 0x23e435c882d1056)) (q (w 0xf4438b870d11e2 0x234c4768233046e 0xd1452c88e50542 0x274c3398e0a8467) (w 0x2a2c51c8da491cb 0x3c64470882111ba 0x23c4465812f0d72 0xe241c5838710da)))) (q (q (q (w 0x47c15088d3046e 0x23b438688f891db 0x8dc1198a8106ba 0x8ce1a282a111a6) (w 0x23741c38c631489 0x23c431986311196 0x8cc1a283d10e2e 0xd16572869e8467)) (q (w 0x23b6338858b0e09 0x3742522c7990de1 0x3bf466e4a598716 0x232c47480750ce6) (w 0x188c11b86490c76 0x2b0e2c58ba69503 0x1ff43d288411d92 0x3bec3068df50662))) (q (q (w 0x21b43398113181e 0x14f431d8a8111d2 0x188c52c88f9046e 0x3c7c1c586c10d86) (w 0x310a3d2c38b0d86 0x2966311879b0ffa 0x21b408f838b13fd 0xd7409b88ad025e)) (q (w 0x238415088d3046e 0x358c3b742a18f4a 0x2964150805f052e 0x1e944708235046e) (w 0x8d632388dd0c46 0x8d611a86491195 0x2d9211bc2371e21 0x1c443624235846a))))) (q (q (q (q (w 0x1b162c385e28543 0x34aa1c6c38d1d81 0x85476d47a58a82 0xe1c1e08d8c915b) (w 0x2b96101817e94b3 0x8cc47a82351e01 0x121211acef30467 0x28dc30d8c0f8a02)) (q (w 0x28060ff8a009887 0x1af2631c47b0c39 0x1acc4784c8d8e22 0x337626e85fe91e3) (w 0xac2695c33306d1 0xe0c3614d498652 0x36361c28dbe9ac7 0x23d26d2c7150d79))) (q (q (w 0x153a6fac2351582 0x19246fa4e0b8d4a 0x3b6e1bf8d969c63 0x10e2779c23511ea) (w 0xc4c42683970452 0x31e4782886d07c2 0x1e7c3bb82371c7a 0x23a446e8c011002)) (q (w 0x232c38b863b0c8e 0x188c77988d31c62 0x8de11a88f51bea 0x2e92400c3931e41) (w 0x2e96048884d863e 0x17c2600cedd0a95 0x133c2c44c7989f2 0x233c11b88f09beb)))) (q (q (q (w 0xfe46ec42378466 0x38f608f85589c63 0x23d276ec59306de 0x271c57f4235846a) (w 0x339c540876f11f2 0x1ad447a864711ba 0x8dc47086bd0c46 0x3bda11bc233119e)) (q (w 0xdfc46982370e2e 0x3c0a11bc233119e 0x237447c8ce70f7e 0x18ec323843d11d2) (w 0x1b0c31186b511ea 0x8de11988cf046e 0x8dc46583950d85 0x8de11b88cb0c92))) (q (q (w 0x21b421ec3971b2d 0xa5a11ac235046e 0x2eac5d3423780be 0x644210836e8f7f) (w 0x233c11a88f090db 0x8ac43b42338466 0x8d62728c1e8457 0x3a7a43bc37918a5)) (q (w 0x14f43af48cb8e1a 0x233e3148c6c8ebf 0x10a2469c00d1bcd 0x44c4a344298e1a) (w 0x201e328880691bb 0x13ca470c71912a5 0x12ec29c44f38b42 0x13042e845398a76)))))) (q (q (q (q (q (w 0x1c24509453b8b9a 0x10262048c5c8b9b 0x218a279c51109e5 0x25622e8c911012a) (w 0x32b2474c9110106 0x36d2478c23301ea 0x1b943748cf10d4a 0x4644ef8a7091eb)) (q (w 0x2f14570887a91f3 0x254e1c186be928f 0x1ba2538c26306b9 0x275471f4a8189c2) (w 0x2b8629985f093ab 0x2bfe23181250ab5 0x18325e2c6490555 0x118c30542f385e6))) (q (q (w 0x314e5688820983f 0x156262ec12f02f5 0x1f9c2d24cad824a 0x118c2ad45a58ef6) (w 0x339e6a8835c8fcf 0xd72678ca610a95 0xb341244de78266 0xb360878dda8493)) (q (w 0x25fa6edc22d0325 0x2322779c59b0b2a 0x3bce77988bd0b26 0x156237cc6f90d5d) (w 0x168c2ac4ef7826e 0x262277fc1371df7 0x1ac44c34f018d62 0x3c16356854a9e07)))) (q (q (q (w 0x9441c48113069e 0x212c103888c9e23 0x7ec10088489e33 0x195c5da4f199e32) (w 0x31e42f54bb58c42 0xfdc1bd836e98f3 0x1a7c16888069e3f 0x28745d34f218d32)) (q (w 0x25461968950943b 0x226a5d1c40d1745 0x13c2b34f23820e 0x66437a4f278096) (w 0x2b3622a8acc8333 0x3bea794c59d0ddd 0x167c2ac4efb8252 0x1edc236459f8252))) (q (q (w 0x14c4295800a9e57 0x3cbe33486e09e5b 0x1772798c6a90a9d 0x2f62799c5e1099e) (w 0x8cc38f4bd98466 0x1c8e11987228e3f 0x1c92396c2330e59 0x8cc39547258466)) (q (w 0x1e0611987808e57 0x1e0a056c2330159 0x8cc3be47838466 0x1d0611987408efb) (w 0xada3a1c2330e85 0x8cc09e42b78466 0x29761198a5c827b 0xa677c23319dd))))) (q (q (q (q (w 0x8cc68040038466 0x316e1198c5a9a03 0x91a6eec2331bb9 0x1db413542338466) (w 0x1dfc3f242478e56 0x358a6facdf50fcb 0x18fc30d4d638c86 0x219279ac5f304ee)) (q (w 0x1cea79bc96f0a3e 0x66239dc0770e3e 0x147434f4f398a3a 0x2c00887e29e77) (w 0x12e279ec985002a 0x2a2c3064f3f8e5a 0x3d0635c82631042 0x3d0e2a281550ac5))) (q (q (w 0x3d16158802d0555 0x3d1e17582e903a9 0x2f0a4d4c23b1351 0xe246e240eb81d6) (w 0x3d2622f85569787 0x2c823a4c7230e91 0x120c30e4b2186ea 0x16343e44f4b84f2)) (q (w 0x9bc57d4f4d8b22 0x30c257dc36f11ae 0x15427a7c10f06ee 0x129a7a8c4550222) (w 0x3d4e22a85510056 0x1b8e32a865b0dc5 0x12127aac6b3132d 0x393c6e54f57809e)))) (q (q (q (w 0x3d660898df1069a 0x3d6e30d805b0c31 0x3d763e487a708d9 0xd62767c4831d9d) (w 0x98c5a64f5f84c6 0x3d860fe817c969b 0x3d8e764853d14ed 0x1c027b2c66114b9)) (q (w 0xe245f04f678e22 0x1b8e38b86e29ed3 0x38461b48e1106d5 0x266a7b5c7551dbd) (w 0x1b8e37189270d6a 0xa627b6c12f153d 0x1cb47954f6f80de 0x180470e85fe9e57))) (q (q (w 0x3dc608481889c3b 0x15627b9c45b0c09 0x1cc14c4f758266 0x50c080818e9eef) (w 0xdc06f84449ef3 0xcb41bb8be0806f 0x355e6ab882c97c3 0x3dee1c0814706dd)) (q (w 0x269a7bec15b06dd 0xe143604f7f9382 0x3e0e03a829a9f03 0xa1a6dbc3e11b6d) (w 0x38ea14fc04d053e 0xa16143828500b6 0x2082765c05b1d95 0x16c243438f871e))))))) (q (q (q (q (q (q (w 0x3e1e33b8a5c9f0b 0x3e261c586b5124d 0x118c3138e490ab9 0x3e244cd4e498a3a) (w 0x3e2636186bd0e2e 0x164c7c5c51d1439 0x3e3e4e087e69f1b 0x9a6134872b0ed9)) (q (w 0x362c41f87db134d 0x25841ae49a78b26 0x3df27c8c2630c22 0x1fec7c8893d07ee) (w 0x2e9c422883f0f3e 0xa147b1858b0b9e 0x131c26182c30a7a 0x269c4bc8649121e))) (q (q (w 0x267c38d89850ce6 0x191c4b586c10e22 0x3e24311863b131a 0x166c0ff8a1c850b) (w 0x14742c985da898f 0x3e46086818c9efb 0x118c7c9cacf174d 0x3e5e03c81909f2b)) (q (w 0x1c041c584110dc5 0x3e2414286bb133e 0x2c0a32bc6570cb6 0x3bd47af46bb954a) (w 0xce407388d28dc7 0x196c4d389791b4e 0x25ac1c58659058e 0x263432b86730c8e)))) (q (q (q (w 0xa141bf8f890c76 0x19666a88610858f 0x234e097846306ba 0x234c4bc85b31ec5) (w 0x261437183eb1186 0x25ac3398263058e 0x24f431d8647131a 0x130c1ca837f121e)) (q (w 0x195c7c482850c46 0x15424342c7910a 0xa141cb82c68987 0x316a163cf55050b) (w 0x316c3be465780d6 0x221601a82588dc7 0x1bba2afc5930abd 0x113233ec5970cfa))) (q (q (w 0x2df2461c72d0f5e 0x234e2a0833502a2 0x145424d84d30bc5 0x24f62758556921f) (w 0x126a292c06f0a49 0x984392496b80ea 0xf5c37349798efa 0x2f1c1638926930b)) (q (w 0x1954161865b0dce 0xa144cb86b11336 0xb0e0978a70850b 0xb1e092812d0e59) (w 0x155a32ac67b0ef9 0x16cc556465b88ba 0x1a624c6c15b124f 0x1ae24cbc69f05a2))))) (q (q (q (q (w 0xdec21c499b97fe 0x2a962328724933f 0x2df6097804106b9 0x112c27684f10921) (w 0x267e1fb899e89e3 0x64a6a8ca8b1dc5 0x1c647494da7805e 0x2dde08b8b769dc7)) (q (w 0x2e9a7aac03303a9 0x1ae44108f8993ce 0x3e6e0fd85e09f33 0x1c927b8c08b1ee1) (w 0x14342534f9d8272 0xb5e16b86a09f3f 0x3e427d0c51d0bb5 0x13c2b44f918442))) (q (q (w 0x184096817a9f47 0x3e9e09c872c9f4b 0xb1c396846b0ab5 0x140c05884889f53) (w 0x155a7d5c4a901a6 0x1bc14d4eed9dda 0x10ec38c88be9f5b 0x32e61e883731972)) (q (w 0x2504463837318bd 0x83c11388be9f5f 0xa5c12482989f63 0x3ece0d081e88493) (w 0xefe1df82b70f45 0x10ea21fc37d087d 0x21ca3d1c3d10e32 0x31244a04fb5942e)))) (q (q (q (w 0xa0430e4fb7934a 0x3eee57c84349f73 0xb2257ccaf906d5 0xdb41f783f50476) (w 0x8a7dec28506d6 0x1e402e4023803a 0xfdc21a4fbf8162 0x1d9e12187669f83)) (q (w 0x1727e1c6690c09 0x337c43a405d8162 0xe7c3794fc590e6 0x3f261eb88969f8f) (w 0x3f2e116837d0319 0x1df618b83150ef9 0x250a67bccf71249 0xd4a7e6c92d19be))) (q (q (w 0x2f1c1a94fcf8712 0x3f344d24fd18712 0x181401888789f9b 0x3f4e1fc8cb690f3) (w 0xda27eac7191315 0x3f527ebc23d0476 0xedc19e4fd58e1a 0x4cc06d4fd98486)) (q (w 0x3f6e1fc870281b7 0x3f762328065092d 0x30127efc2630c21 0x33ac4904fe186fa) (w 0x3f6a7f1c989126e 0x1c3449689170d8e 0x8414b4fe5925a 0x3f9e6f3872d004e)))))) (q (q (q (q (q (w 0x23ec4c5822d1dc1 0x10d2770cfd51116 0xa141c4822d1782 0x3fa633482589783) (w 0xfca770cee11259 0xa1416443f3850a 0x27f614289fc8593 0x2032214c2850851)) (q (w 0xa14589480d850a 0xf2e14283ca9627 0x2b8a1e3c285078d 0xa145884ae3850a) (w 0xf0e14283c29623 0x29e25efc28517bd 0xa142014a79850a 0x2fd61428bf48807))) (q (q (w 0x315a0b3c28502cd 0xa141e44c57850a 0x31a61428c688793 0x2e7261fc285187d) (w 0xa1446b4b9d850a 0x2e142800a91af 0x2e7a4a5c2851295 0xa145394b9f850a)) (q (w 0x31561428c5494e7 0x52008c2850021 0xa1442c4015850a 0x32ee1428cba90b3) (w 0x104a5f9c28517e5 0xa1468f4413850a 0x38861428e209a3f 0x2382711c2851c45)))) (q (q (q (w 0xa1476348e1850a 0x292e1428a4a9d8f 0x3a4226dc28509b5 0xa1469a4e91850a) (w 0x3cb61428f2c9a6b 0x26a2456c2851159 0xa1457d49a9850a 0x22cc64c892c850b)) (q (w 0x8ac06c874895f7 0xdcc1c4887481b3 0x1a0418a86a08e93 0x1a145e34c998d32) (w 0x1c4c1ff8705086a 0x3fb609f87c69fd7 0x284443f821d10d5 0x3fbe18984309423))) (q (q (w 0xdba7f8c00b0fd1 0xddc1a64ff382ae 0x1f3a7fac937065a 0xf8c2d24fe19fc2) (w 0x1f3a2d2cddd14ba 0x1f1a7fbc00b002a 0x3a440058ff9802a 0x1f427fdc52d0a4e)) (q (w 0x3ff600580150022 0x21227ffc6a30dfd 0xfca800c219041e 0x8744465003879a) (w 0x3fc2802cfb11142 0xfca7f8c0150022 0x401e21a843b0646 0x3f82804c11f0319))))) (q (q (q (q (w 0x8f4004800f0476 0x292c2184fe18026 0xcbc525500b93fa 0x35941a9834d0852) (w 0xf14525442987a2 0x8545339007201b 0xe4c38688d11166 0x2c00a87b4a00f)) (q (w 0x40465258438a01f 0xe4c456824d0565 0x1e8c52c8a4a915b 0x10d41f78a4a8f47) (w 0x292c4a750138876 0x253e80983c518ae 0x2f40f5c1eb03e1 0x77c7895015828a))) (q (q (w 0xb2419983af06d2 0x192c6fb41df850a 0x36f631f8dbc850b 0x37de00580111ff1) (w 0x3c4e11e8239069d 0x1f3a730c40d1cc1 0x1f3a7fcc0130012 0x6840cf82c9014e)) (q (w 0x3fe67fc81d503a2 0x22e2634ce6118d1 0xdb2730c0130012 0x32a5ccc23b1732) (w 0x4a476f5017816e 0x23541e58ff8a033 0x3f867f084129ff3 0x28c80dc1a10591)))) (q (q (q (w 0x40761e581d503a2 0x2c8280fc21d1169 0x10041644b2184a2 0xbdc4c94401880e) (w 0x89c1eb9012a043 0x40344cf502386f6 0xc7419181de933f 0x3e7a0efc3f90866)) (q (w 0x3e7e0bf85e100be 0x1222806cfb71255 0x14142e549e993d2 0x5a2e5cb2916b2) (w 0x409600580150022 0x3122813c2e10dd1 0x9441425029823e 0x40ae26e84a8850b))) (q (q (w 0x37da816c3350fd1 0x403a817c52b0a62 0x447fb500f8022 0xfbe1f782c89fef) (w 0xb2233bc6770d3d 0x2222603c3cb180e 0x6848054fc59f8a 0xc8c818c1d12017)) (q (w 0x3743f450338862 0x407e80f8936a06b 0x40de49b8cdf1311 0x40e611c8ceb11ed) (w 0x225a4cfc99f2025 0xaa2809c8a919be 0x1c64811503b80be 0x1c6410e899ea047)))))))))) (q (q (q (q (q (q (q (w 0x192c52582b2933f 0x62281ec25114b2 0xa7a81fc07f028a 0x10c40c4826f04ee) (w 0xa7e1fb81471ef6 0x10ec7bdc32313f9 0x292c0b348019002 0xfba820c3d5078a)) (q (w 0x55c3f143ef87ea 0x19ec378504382a2 0x16b42db8ff0a08b 0x9cc13c8ff8a08f) (w 0x100458c82c89ff3 0x8ec78f8e609633 0x133c2484e61801e 0x55c0a88958a093))) (q (q (w 0x41365e7861aa097 0x231261fc82f187d 0x2cdc7de504f83f6 0x2eac3085051865a) (w 0x41564218ba6a0a7 0x1afa7abcf570561 0x397c49150578c86 0x2d2a72fcba70dde)) (q (w 0x5144ac5059849a 0x298c818505b827e 0x14c440f4a63879e 0x2c1c20250318a56) (w 0x38b440844058592 0x1cce3998e3ea0bb 0x207a71fc12f02f1 0x16fc40f505f8b6e)))) (q (q (q (w 0x418e1048862a0c3 0x25b2832c0d310c5 0x1ec65f50678ba2 0x13cc22f8e32997f) (w 0x41ae33482c8a0d3 0x10c23d1c22d0f45 0x4fc3e7506d844a 0x1804270866ea0df)) (q (w 0xcbc12582c8a0e3 0x32fa839c34d06a6 0x11a450c4cbf864a 0x375283ac5910a26) (w 0x1c5c35f507783fe 0x3d9632f8f64a0f3 0x3c4c142889b0885 0x226e1ff8e26850b))) (q (q (w 0x165483b4f139166 0x41ee1eb8894a0ef 0x1c1a83ec61f131d 0x34e40be507f8d12) (w 0x420659c84989a73 0x207a7c7cf8f0e99 0x41822dac5ab0b6a 0x165478950618b8e)) (q (w 0x5147f64f138b16 0x143418986a09fdb 0x41be0a2906ea107 0x111271cce390c19) (w 0x96c1ae5085979a 0x5440ab87c6a10f 0x40cc0f181d0a113 0x118c7168e3283c7))))) (q (q (q (q (w 0x40ce19a89589c67 0x381634c844b1c09 0x178a845c5931f29 0x34aa846c2090a46) (w 0xdc2695ca4b083e 0x8742f54407880e 0x16ac40f508f8b72 0x424e0a0836ca123)) (q (w 0x42560a0814b0f89 0x425e23584691e7d 0xc7e192831f0591 0x289c38c8593130d) (w 0xca45a850998daa 0x7fc43188c516a3 0x426e1bd81f50412 0x25b284ec4850c41))) (q (q (w 0x404284fc98717c6 0x20041ea83c513fa 0xc745394801842a 0x164c66b89a2a023) (w 0x3f4c4d150a18b16 0x42962c585a32147 0x2312169c2d3077d 0x10ca850c5952142)) (q (w 0x1b1c0ef50a787de 0x385a0efc37b129e 0x2cc42f050a9979e 0x3dec21a4b318d32) (w 0x42ae6a586169ef7 0x8748208f7b0875 0x1d9e12287669ef7 0x29ca57acaf50ab1)))) (q (q (q (w 0xc4c14d50418602 0x1dc63b8829aa15b 0x186412d845d1479 0x15424250af8c36) (w 0x42c631d893880ab 0xfca60cc0731831 0x141459450b39196 0x35ea85ac6c70e02)) (q (w 0x82458d4c0f981e 0x42de4218d4a9637 0x26ac2f2c2090bc9 0x203285cc209162a) (w 0xf1462a50bb87aa 0xfdc10c894b0872 0x3446688817aa17b 0x42fe1c5837f122d))) (q (q (w 0x33ba860c5290951 0xc2434750c38a26 0x431e60182c8a18b 0x962864c21d1161) (w 0x315c50150cb85c2 0xfcc866cdd90d0a 0x434647990cf9196 0x3f02869c30f156d)) (q (w 0x19ec52e4fc1842a 0x26b608f89aca1ab 0x180a86bc27f0c39 0x180a7f4c5ff1fd2) (w 0x1bba86cc45704ae 0x18cc48246938d26 0x43763198892a1b7 0x2a265448a4b0561)))))) (q (q (q (q (q (w 0x376286fc6331229 0x18cc43850e18d0a 0x439631988fca1c7 0xaaa873c0ef19bd) (w 0x94482c8a4b1352 0x242a874c5f314b2 0x94c6de50eb8c66 0x26a4544445788ae)) (q (w 0x8540a38c3c9b7b 0x43be1818bd2a1db 0xda2826d04d0c39 0x16b44f850f187de) (w 0x43824f8c1f103d2 0x438662b83d507e6 0x431e1b8827d218d 0x274416490d30c39))) (q (q (w 0x1b6c863833306c6 0xd721b1c5f31c3a 0xdec4cf49d19d1e 0x2c00887c4933f) (w 0x404421b4e8f802a 0x4bc094901ea023 0x3c741f78e14a03f 0xdcc66f832d21b2)) (q (w 0x241487588ff0be6 0xfdc7eb50c78c46 0x1e3e3c7833ca1a7 0x431a879c99f1165) (w 0x2baa863c8cd0c4a 0xb643004aeb88a2 0x1b2437342d99c3a 0x43de29480cca1eb)))) (q (q (q (w 0x2d62855c6a32155 0x16dc2f350f98d1e 0x1b2c83550fb8a4e 0x43f633386e0a0d7) (w 0x19c43398e171101 0x1b843518e1ca1ff 0x3d7c3cc8deca203 0x440e030817c8f33)) (q (w 0x44162f58be3208d 0xf2c372906b0dd1 0x43e685a90f8a0d7 0x1212883c27d080d) (w 0x1a4430d86190502 0x19a48138b4aa213 0x442e10f8188a04f 0x29b2886cebd0e99))) (q (q (w 0x19d47c34b0f961e 0x14bc05284e68ceb 0x17aa7c3c66708a2 0x4245a05091a122) (w 0x2ec187909c8213 0xcc27140c18182 0x2d061968f4e89c7 0x2e8a7a7c14720dd)) (q (w 0xe1c2144ba38b8e 0x30ee3128c3a8853 0x2e62795c4411e55 0xe1c81e4b99847a) (w 0xf1e1e38404a07b 0x1e8a202c3551fc1 0x18d460c47a38726 0x20061c988009833))))) (q (q (q (q (w 0x398a4a7c37b129d 0x35948394e638b36 0x3d762208f5c9fc3 0x40525e0c7131781) (w 0xdf414f5015801a 0x298e1c38a62853f 0x3d92695c42d1a55 0x110484b4f658ca2)) (q (w 0x41ce389908ea0df 0x19d2847c63f21d1 0xc1c06046758ca6 0xbce13282f28183) (w 0x3faa57cc6a715f1 0x83c8054feb843a 0x41a62889068a017 0x24f20efc70d03bd))) (q (q (w 0x9dc7fc44ed89da 0x78e10781e2927b 0xd32056c1f90159 0x7e61ee81191e0a) (w 0x32fa202c37d0809 0x130480a4cbf841a 0xa7e10a829e9e0b 0x3dea531c20f14c5)) (q (w 0xe1c8474f7b8e32 0x3fae2dc8fea9ff3 0x317280ac12920ed 0x19cc37b507780ea) (w 0x423e27b86188def 0x36fa84bc64712e1 0x1a9c1b8509d86fe 0x417e2d6905ea1d3)))) (q (q (q (w 0x2c62682cd051221 0x111a200c401185a 0x9847954b198502 0x6ae0d583ae985b) (w 0x42421d7ca9f0e99 0x261c385909f18f2 0x2c3e587829aa123 0x10362e3840d20fd)) (q (w 0xcb45a08b37187d 0x43da61fc8f306ee 0x1a0c6d5507f8172 0x2c126d5c5f30c76) (w 0x17b284fccb30d0e 0x207a108c21120be 0x205c3cd50f78a56 0x44464db81d4a21f))) (q (q (w 0x22c2889c6331211 0x18c486d51158c66 0x445e31988cca1b7 0x39c288cc5ad0bd5) (w 0x11ec2224e718a4e 0xd544988a6aa237 0xf2464a82c89263 0x325635186e494d7)) (q (w 0x259a88ec6251245 0x275c0bc511f8c4a 0x3bb2891c1252243 0xd470347b38f66) (w 0x3bb62298abb1fd2 0x207a1b1c3631019 0x1b2c57891258a7e 0x2f4c30c82c908e6))))))) (q (q (q (q (w 0x2aec1728aeb11e6 0x18f42f984530bfe 0x17cc31e8eeca24f 0x44ae29585e8a253) (w 0x42d23ebc1050fad 0x165457d512d87f2 0x1af257dc58b0b26 0x2482897c6d513f2)) (q (w 0x5e2898c917213a 0x44d62f091339356 0x2dea89bc5950252 0x214289cc58b1fa6) (w 0x22c4038913ba17a 0x44e446691371ada 0x44ec45851398aa6 0x147489c81ff0412))) (q (q (w 0x36fc3208909120a 0x23fc1bf87170d7e 0xb6464b5139919a 0x19a405191091b32) (w 0x3b0a16cc5f30572 0x162c2c98943191e 0x3fda64bd1371ada 0x1ba434386c90cce)) (q (w 0x225c7e4906b0dca 0x1d428e8c97040a 0x1afc1bf88d51266 0x44bc7768e170e2e) (w 0x325e89c85f30c76 0x3fde1bf87171c35 0x2f3a64bcc9710ea 0x143425480cd061e)))) (q (q (q (w 0xb40188a1b0bc2 0x449c55d8fe90ce2 0x268c2f9863d08a6 0x1d428e8d6c9437) (w 0x109470586e4a213 0xd45d883ef101a 0x3fa42ff82e50432 0x18f42298abb1436)) (q (w 0x42e4431910912da 0x23cc2a985f321a2 0x428685088871222 0x1b9421b86cb18fd) (w 0x231445383f707ae 0x7d40ff8209040a 0x2032850c8872142 0x3fa42ff82e51762))) (q (w 0x2aec21782190842 0x17cc50d863d08a6 0x1c342a9910912da 0x244484c90b910c6) (w 0x325c443893f2142 0x1437 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,10920940888539839766533),(20,515044718053547161499015979150),(27,7342691439533838475398),(42,963883583378350223),(46,59847953106111429574983815),(79,1491011),(86,389300641935232441916208542080267184160785),(87,6752319063033396625460),(96,69823804974946434722029711),(103,6493907013966452818001),(108,16321605477540953281576964),(109,15827698258648691277843),(117,116010960257179),(118,968373436358566035),(126,103915996545052),(129,9150490364359119806584),(132,6936696433977102311557),(133,99517748977817),(158,212945636025492529259076435972),(177,963870386419859607),(179,77379554318928536482889887),(203,1071983720075149383),(204,38387453524886736060530736),(211,75564874335441879278280851),(213,75565944255605904046964895),(214,837758051981418645),(215,9445872500153832145056),(217,1013409432498028692),(227,14429888665),(237,32644834489234025563234321),(238,9408970012502665863330),(239,631425892489687806388143931544),(241,465521071594734423779281395860),(245,549711269803552101045015560334),(252,139100570427549),(264,633900261816902501809832304760),(273,139103322226841),(277,548888),(281,421967749017640905964235219188644524998660),(282,16913375373),(283,10921089541962360733732),(291,252559716987521837668862312452),(292,732948758678933967724783665156),(300,810742502202318980),(308,59485062437010571816014483202435497988),(309,10847144907794660253702),(310,10847144912193109417990),(321,819750800968704134),(322,60755311652698692363796612),(323,1035923583082487942),(324,1035927981531652230),(327,1013428127148531847),(335,6936800023366004318356),(336,140204444549301),(347,1806001728584532012),(353,11437445244293988294681),(355,15089828501747556081668),(356,102266259734690),(358,6789217058628868120709),(361,37480611392548597034950684),(363,13577272056596035665965),(364,1557204808429604284462352845824613131529038791466642808977),(376,210015244132399),(377,13208337187765825708079),(378,170427993677839),(379,127006882062505),(380,13758963860),(382,128452426897000134244352014),(399,837766848812695697),(412,837769598330101906),(418,1337629569448542256),(433,866192788927880441147105170839357030608853094042843113877989527625878),(454,54710129053215347442876561),(455,1697914241036107814),(460,66526963638339),(464,1878035133500973082),(469,13490364569),(470,9445881521098660233422),(471,154485075001366),(479,37480611392548597035008028),(481,103915527094429),(483,77075699505508196780597405),(484,1139514621721690274),(485,1139514621251829917),(493,828762948898160788),(499,1720444882952609823),(503,105015642783906),(505,140200551743650),(512,4503148070054836992469201363058833),(513,1148522920622260386),(514,1148557005482623129),(515,6752310067929776644246),(516,9445881510650212442287),(518,1148555357825917087),(521,9408978989464948064416),(532,1148557005348479124),(542,16980582553),(543,1148518521434742934),(545,887298196832829572),(546,896305396087570564),(547,950348591616016516),(548,124804368744580),(550,178125984538628),(555,127007083274373),(566,12027736546106405347334),(567,12027736550504854511622),(578,963883583378350214),(579,1035941177416278150),(580,1035945575865442438),(586,1761481),(604,15053020595190753755202),(607,932334193106534532),(609,1035941177416278159),(610,986377388634980484),(611,4685936918815528181785),(612,119860593524899),(620,129661279064764051601522700),(621,9187518998432269648040),(625,108313439338637),(630,188022327484495),(631,14094897809208430420000),(632,12101951378661038481481),(633,1860056470931497033),(634,1724939137671037008),(658,6815127335798129937043953392230409),(668,123159329702032),(669,1144037465621446814),(687,103367843486942513972305945),(696,1891563526716874778),(700,138003609215111),(719,1540281106178498585),(722,144295676237479092629783422816950273032236),(723,2555846082063747991168796903096350),(730,9408956494009484279928),(741,633902378470176560832933511326),(742,140204713124028),(744,9150490359409638965264),(754,10330613552982870097937),(777,131407277514926),(779,9187550532977523703905),(790,127557510439076),(810,14610393324560650289196),(811,119988581118654520838250505),(812,11474370266987869290534),(813,188029843783767),(818,1639378441399271468),(821,1017926228882333860),(823,138554371571884),(826,33551491928950896100589612),(827,13577272069241694453807),(830,1720444883556900943),(832,13503584176538181550126),(837,139654017630414),(838,139654017630382),(839,131407076245678),(840,139654017433774),(841,1720444883691094097),(861,29319845655344686706098184),(866,12987070831176628568093),(873,1144052860663316666),(881,2150098843603716468584700197396484),(891,4685941425714630213670),(892,9482775003198496850098),(911,1751936540138848260),(912,4685909874125201203225),(913,1769950938648330244),(914,1787965337157812228),(915,1153024871049322663),(916,1878015339741216787),(917,1823994134176776196),(918,1842008532686258180),(919,7748447747163028619411),(920,188574767759422),(921,31435871731111196889497625),(922,16712007833),(923,3547445),(924,554659404659050867546205044872),(925,178283314408939000453610389508),(927,3481873),(928,1751958533056086060),(929,1769972931565568044),(930,14094344349),(931,3186967),(932,101716972716056),(936,3449113),(938,3514649),(939,3547417),(941,3350811),(942,3514653),(943,140202162643094),(944,3547423),(947,421971238626495623837783361260723659489286),(948,16040902799),(952,13023869716791220797448),(953,3481897),(955,3547433),(956,14352044320389790793794),(957,14499618272979467206722),(958,1783483730447704105),(959,14794766178158820032578),(960,1819512527466643500),(961,1842030525603495980),(962,14942340130748496445506),(967,1265544484197007380),(970,1121496924677243028),(971,2548009),(972,4685936917165052977193),(975,3547447),(976,3252549),(977,9335065910730336518297),(978,13490364563),(979,3252551),(981,3219781),(982,3252585),(984,14462706768234515324934),(985,1002834798742294250698641571846),(986,756685010740740136),(990,38387195193896963441631249),(991,197370860855390),(992,2941257),(994,900800198816596040),(995,1134987379439861884),(996,14610298737421724516418),(997,1143994578694602878),(998,963850593599782998),(999,819735405523927094),(1000,1035908187637710950),(1001,684627416702812184),(1003,1286291),(1005,3449175),(1007,188574767890526),(1009,1008886589873487968),(1010,12876304794493026664514),(1011,1540287703248609302),(1012,810728206269186100),(1017,3514721),(1018,657604719426961424),(1020,115458654150789),(1021,3449191),(1022,3481959),(1024,9445872469364620648601),(1025,100616656642183),(1027,37480722203628425615786028),(1030,8523251547150365327510),(1033,3121521),(1034,486428896494166033),(1035,3481969),(1036,124257968619629),(1039,1117012568181407864),(1042,3449209),(1043,968375087236669593),(1047,9150409303414520447096),(1048,238048428613654),(1050,3416445),(1051,210560637919254),(1053,4685959440663499751504),(1054,572004985123102742),(1062,62870599741582824055120008),(1063,69824827285535),(1067,38387453493361538668937248),(1068,1148541615004549255),(1078,77680273136309051132657800),(1083,1121500773102297223),(1084,8707881124070914588813),(1090,810742502202318997),(1095,25233924137),(1100,122060489285782),(1101,1148555360644874399),(1110,574461004235953446478306025608),(1115,950363987329343638),(1116,711649014467035166),(1121,2804215883863232135172),(1125,17114833069),(1127,1612358492499664937),(1129,100615985537171),(1131,77075810226508334890238102),(1132,140204713017569),(1133,756688860038086696),(1134,815240603264663684),(1136,9335065912380543484049),(1138,572014334193418278),(1140,74960817064825511073480744),(1142,1153061705090981983),(1143,8486403092793753395252),(1144,14942159953224739758086),(1146,1153060605445709972),(1148,140754468380829),(1153,1035926878865449012),(1159,871608923411475771952847912968),(1165,100617462030469),(1171,123709487833238),(1175,1585389670891126816),(1176,76773541869104381845233790),(1182,5132021609105300274847721683320886),(1186,77380661434329030999867565),(1187,900803498021822473),(1189,77378189259870929595662481),(1191,9445872477061671829664),(1192,846777347407683732),(1193,1153058409375260841),(1194,7932928714642126086279),(1196,1116972980930379896),(1198,14094073925),(1200,118211593429015),(1205,99135754491495030840434713),(1212,17613609726801645310645872814238875652),(1218,139105000063133),(1222,123709488029855),(1227,1657385142991847469),(1229,544992735825420310),(1231,9335065911829848146079),(1235,4685968447312595968073),(1236,1040433780048076967),(1237,2892057),(1238,855785096552554519),(1239,1720444882952577055),(1240,140202833739936),(1241,28412966809682178847457288),(1242,31133418915280303409061913),(1243,108313439240333),(1244,12618009843414641926169),(1245,846776247694598292),(1246,7047444454062500708488),(1247,1148536116574019782),(1248,3383639),(1249,127557309112518),(1250,31133308234815862091358230),(1251,3383607),(1252,154485544902678),(1253,2287643980713353723924),(1254,1720444883153903647),(1255,1396185707164590121),(1256,4058752127205888016406),(1257,210015244574782),(1258,1265559328744988697),(1259,154487692648470),(1260,3468379716618840883208),(1261,28412966823192977729568785),(1262,8080520668986331078804),(1263,2056340),(1264,140754468937876),(1265,846777897163571333),(1266,140754603188460),(1267,3383679),(1268,77380661420840224095264902),(1269,572008835561537558),(1270,1013428127551529110),(1271,115462211281029),(1272,4564012633351515192303627992744078),(1273,140204713124076),(1274,8707673920001390084148),(1275,828746454143139973),(1276,141303955292256),(1277,1134995625105686558),(1278,105014904504479),(1279,828749752879464584),(1280,12986944727638752878617),(1281,17114833084),(1282,14094344345),(1283,1116981226327769118),(1284,141303955308668),(1285,140754200363177),(1286,7416419872882147139732),(1287,101715094208552),(1288,88517128732696),(1289,140754603188412),(1290,17114833077),(1291,815235103894503448),(1292,29319919505397767626555414),(1293,344404140433617736924874565063281528274964),(1294,4685936918816468107296),(1295,136904701452472),(1296,140204713124072),(1297,6641503475754548494366),(1298,1153061709118423199),(1299,141295700902008),(1300,9408668240539762811030),(1301,1153058407294894249),(1302,77378041676876500007567400),(1303,9408668240540568117398),(1304,127556839325832),(1305,1062973770363863209),(1306,101715093667880),(1307,8560329705973257527465),(1308,127008023060630),(1309,101712878960664),(1310,391851654179504150),(1311,101716972601368),(1312,14094541001),(1313,100617462030484),(1314,170982581846078),(1315,140204712927420),(1316,84122639171612),(1317,102266461036706),(1318,756688860037414952),(1319,12986944728738600050713),(1320,136902688047273),(1321,1116976830227611700),(1322,101715093651496),(1323,1143998427991883828),(1324,12550840489),(1325,1855536379099480096),(1326,262470492037476332793191841836),(1327,103366442524819),(1328,896315842521899142),(1329,6678482552090996744340),(1330,140754468946101),(1331,9445881484811152122009),(1332,1761428),(1333,9445872475962495828130),(1334,12101532540045925842952),(1335,855785096552300691),(1336,1396172513025007638),(1337,9445872479810987868322),(1338,314466089898014505589134327839),(1339,69521425950599287018160262),(1340,105015844151461),(1341,3416373),(1342,968389382095757447),(1343,13154623635),(1344,1153060606586691772),(1345,7010591510958125162646),(1346,810736453881167924),(1347,963858841211764822),(1348,8560127020898335375496),(1349,3383655),(1350,66525352976425),(1351,1139532766213980314),(1352,227055460081686),(1353,194070111248406),(1354,3579091736498750619670),(1355,101166009729078),(1356,1121499673590669445),(1357,4685909891720205828118),(1358,8191075032088595030158),(1359,227052842434582),(1360,124258908332187),(1361,13154689157),(1362,119989097659022580941733892),(1363,14094508180),(1364,106389051217826614903808017),(1365,1396185707164459033),(1366,14899929238),(1367,14094344325),(1368,138548666081304),(1369,1720525),(1370,9371954918370892693659),(1371,5152286701149998147341654684778638),(1372,1153045213423902880),(1373,127558517072036),(1374,1605779),(1375,8560081976655523029127),(1376,16980582632),(1377,210021687222375),(1378,1761485),(1379,138550679355445),(1380,138550545940504),(1381,129757943185445),(1382,936859236700397701),(1383,210562785665094),(1384,227055460081734),(1385,3449161),(1386,2892105),(1387,257520848017045989606123896840),(1388,257520848090832965900962103304),(1389,1153061709319880926),(1390,572008833413857311),(1391,5829855722268025618455),(1392,1153045213155164305),(1393,1135034664614461636),(1394,10330307299411780313096),(1395,1540300898059345990),(1396,9224371956382669463709),(1397,1139538264241840329),(1398,1139538264241840292),(1399,194072325898302),(1400,1126024165750956215),(1401,3514711),(1402,423386197419933718),(1403,1153045214564843677),(1404,115461676867485035196833886),(1405,9334863202562649808948),(1406,626461136084909589234153734276),(1407,12618036865012607426579),(1408,1585320401457192992),(1409,1585320401322975264),(1410,9187550532977523703934),(1411,1148555905367113890),(1412,3468379737511575207958),(1413,62870636653085369849487502),(1414,3514697),(1415,257520847316015657863791017992),(1416,103915996954786),(1417,9445561724838622781597),(1418,1585320401456857105),(1419,1153024870445277344),(1420,69823251432994492172615812),(1421,10330613552982870114321),(1422,1261090910939324436),(1423,257520848017045989605989679112),(1424,103366375415977),(1425,12101501001654193168392),(1426,12101501001654193168409),(1427,6936818032816711508108),(1428,1153061709319749822),(1429,12101532540045925859396),(1430,99135754459968184181399577),(1431,4685959440663499751472),(1432,33249445004549917436936224),(1433,13023869734385554604100),(1434,16711950517),(1435,828761849185280148),(1436,3481929),(1437,2695449),(1438,71333560125763489279221905),(1439,109960827248721),(1440,100617461899397),(1441,123709756727494),(1442,756683907134595081),(1443,29319845686869884097691656),(1444,1121500773102297238),(1445,1139538264241578148),(1446,93695551328666361425813529),(1447,136904768413877),(1448,56826302747958347606253713),(1449,1337586683192983560),(1450,10330424401798990340103),(1451,7010609525906457485457),(1452,1153061709319880894),(1453,1121513967375269942),(1454,6715326459403781218327),(1455,10330505461644010881029),(1456,4685959440662895386665),(1457,127558516768901),(1458,16712007861),(1459,10330505466592283009046),(1460,10330415389651463372805),(1461,1265541734411264025),(1462,6936696435076882399379),(1463,1481701871268839432),(1464,7379409246058533036055),(1465,16712007863),(1466,8264789916147530276873),(1467,1286277),(1468,1013428127618302111),(1469,9371909852130196578344),(1470,11437373169105750794247),(1471,824246153520529555),(1472,139654889193525),(1473,9482770505096359821365),(1474,1044959372122824868),(1475,127558517104804),(1476,1212485),(1477,1013428127551512736),(1478,968389381894627481),(1479,13614165527149926465544),(1480,8560226109437798293637),(1481,14430011540),(1482,1337586683192967176),(1483,10920801280799883444249),(1484,7896035226495378243736),(1485,103367843513964111937658905),(1486,77378263046846124922241169),(1487,77380661141591754940874897),(1488,12101532526851584565256),(1489,9408771818932743168154),(1490,62870599741582824055185553),(1491,210015244574814),(1492,4685968447862754492454),(1493,3137895),(1494,16711950520),(1495,136904701427878),(1496,963857191877664901),(1497,6936754982421794029713),(1498,631419243840446821342454792354),(1499,77380070854788595892617360),(1500,1013428127752904902),(1501,118210789040275),(1502,14430027926),(1503,9150553435095270719608),(1504,77077322882042025806602388),(1505,905323041642455173),(1506,9187307307807158878372),(1507,103915996954748),(1508,2109568691251538281200733216997384),(1509,16711753912),(1510,896317493198864519),(1511,139654017376430),(1512,6936754985170774499476),(1513,1071984270166646959),(1514,569517405582540486678446145689),(1515,569516195697485668369336287366),(1516,21104029996760417319555382555177254953),(1517,6789217068524942598277),(1518,1720444882482815007),(1519,77378041681410892001181853),(1520,100617461989529),(1521,1153045213423935648),(1522,14430052500),(1523,101167217795225),(1524,1153045214363574432),(1525,9933234309),(1526,16711999672),(1527,846777897163571353),(1528,9445561728687987351712),(1529,9445561727587401851025),(1530,9445579743635178774673),(1531,71937838568131166416920721),(1532,1044962122310148135),(1533,8523251547150365376687),(1534,4464580488032411901977),(1535,207264250781718),(1536,140754468438164),(1537,75564874335441879278280861),(1538,1148519072331612326),(1539,626450254497965287935378170004),(1540,1013411081497002132),(1541,1044962122310688903),(1542,77380587336599412325744788),(1543,4848070369274782622717381442863238),(1544,130857387475110),(1545,1044959369370869893),(1546,1022420481855627428),(1547,1585320401456832529),(1548,1477220814515675153),(1549,1022418282630906004),(1550,9445881521095975510191),(1551,13208364209916567281737),(1552,1067447680156934276),(1553,1148541614467629206),(1554,99135754491495030840434705),(1555,8523224525002509566087),(1556,1143993478645424169),(1557,108202919607636519171989542),(1558,2068998919981883341007817906733060),(1559,62871559003799854343397511),(1560,828761849185075333),(1561,1076461478293684399),(1562,77380661434325732129390767),(1563,828762948898250902),(1564,963870386419851397),(1565,13577375661930608123952),(1566,9445561728687785902230),(1567,77078171409751417705103480),(1568,6936718953624775065733),(1569,4706091024657542299553403883536518),(1570,1153060605445644453),(1571,684626311486185496),(1572,140200014946454),(1573,71939277553794800009076881),(1574,1134986279256465449),(1575,6494006103054195196039),(1576,900799095143538729),(1577,207264250781766),(1578,102266460979345),(1579,139100905914530),(1580,6641539505101927538740),(1581,14647012062339038109700),(1582,10330568524683177787400),(1583,828762947891486870),(1584,1153060609606885573),(1585,8560329705973458714759),(1586,138004548583588),(1587,1153060608667058340),(1588,633902377326244210292368334998),(1589,7896021713497137275014),(1590,13208440771110232317993),(1591,1720444883154198590),(1592,15053020599039849799746),(1593,139104060145843),(1594,10330320812410021150725),(1595,8523395679379461947524),(1596,140752589545632),(1597,1139531116677685405),(1598,3023129),(1599,1116994974048518160),(1600,837769598127751184),(1601,4685909895569302077472),(1602,828762948696793238),(1603,968375087236792479),(1604,118209782390943),(1605,12987079838376621506589),(1606,17114800360),(1607,105011816611870),(1608,103366375415972),(1609,10921089541962830520356),(1610,140754468757692),(1611,5132066193685544403935230737956884),(1612,7464832944337719897384996607475753),(1613,140204712845471),(1614,14429888669),(1615,127008492937417),(1616,1612358492567167014),(1617,13208337187766832390185),(1618,14093884489946423025695),(1619,16711950489),(1620,7674777890300112208007),(1621,9150589481488032718968),(1622,1540282755445891091),(1623,210015244501071),(1624,1396146123806261255),(1625,1144034165945630846),(1626,62871559003799854209179781),(1627,140204712902846),(1628,76471310414204573311565854),(1629,539803519761609985081052635269),(1630,53199119357155448965939336),(1631,6383334645262242160775),(1632,104465887043734),(1633,202317321011280),(1634,88521222373392),(1635,1396149973036556313),(1636,227057674731582),(1637,1153024870512328767),(1638,5030552625516973389041000359534712),(1639,9150553421901131186296),(1640,13490094227),(1641,13024369627894126944264),(1642,103366375415956),(1643,9445881522747390484639),(1644,14899929111),(1645,9298127387684947132540),(1646,1044959372391325892),(1647,139100503318676),(1648,18858582120),(1649,1697874653382623240),(1650,9298163434072474353694),(1651,197366028484630),(1652,980480551227314684194674253890),(1653,139100503318692),(1654,9445881487010712445104),(1655,168797668150216573936684183442075429158916),(1656,945865335302799494),(1657,1153060604975808660),(1658,210015244607582),(1659,69277554925620),(1660,4464580457792821968904),(1661,19932323944),(1662,4464580462741496823816),(1663,99135754491495030974652441),(1664,19949194611138482535448580),(1665,108312969494662),(1666,693321381599275541808357253140),(1667,99135754568056224505602065),(1668,14428971029),(1669,9297974246605583335548),(1670,4464580457792821968916),(1671,10367538570177045381128),(1672,257506036793989630105254789128),(1673,257506036793989633953746812936),(1674,3088713),(1675,118210654806173),(1676,8191322758106854899847),(1677,118210788319255),(1678,1396146123605008409),(1679,65894390187793823386845316),(1680,1589788262325731336),(1681,981902380337037398),(1682,257520848090887012944982867976),(1683,257520848090832965900827885576),(1684,74961592138865116760277112),(1685,9482450709936640147618),(1686,968389382095954055),(1687,122060220711062),(1688,10921224649951181832200),(1689,4360975585633199974114557438402568),(1690,9335115446478148223133),(1691,74961333834901890245099640),(1692,257515709381282286892631638024),(1693,2056388),(1694,1153061708313116831),(1695,12282405021),(1696,31435871654534059164729352),(1697,89464348038150891455676424),(1698,2287643980713353723912),(1699,1117012568180719693),(1700,8560118005452541927560),(1701,210022760964190),(1702,1400689309610598431),(1703,9372080983420290474079),(1704,24093073512),(1705,122408425186410819356295234),(1706,119688342092277903713206338),(1707,207262103035942),(1708,1761301),(1709,8191322758109539254407),(1710,122060220588185),(1711,257506036793998641153001570312),(1712,1008921229187940551),(1713,136904701305001),(1714,103366442524835),(1715,1130504673687797908),(1716,999917328869679127),(1717,1265564827913945120),(1718,29319919473846178935898120),(1719,1040449725516660871),(1720,99515802632220),(1721,828761848245624980),(1722,77378631981727593072410640),(1723,101167217795100),(1724,118210990350469),(1725,70126220951332925597876358),(1726,115461875736723),(1727,136904701313193),(1728,9445881522747927675086),(1729,139654017433777),(1730,4685968444013859799072),(1731,7564011834922329342097),(1732,8523224525002509770911),(1733,1720444884026662999),(1734,1139547610023387289),(1735,53198639737299335484866695),(1736,7895918079571503816727),(1737,17181909173),(1738,11474343210751126437896),(1739,16980582584),(1740,139654017458350),(1741,10330505461644010897415),(1742,846776247694688413),(1743,1477290635920277571),(1744,7674638256168252850309),(1745,12986944721041146249247),(1746,139104932921569),(1747,7268845915344198598789),(1748,140202431144134),(1749,140204444541135),(1750,1076488417469587590),(1751,981886983952621719),(1752,3088737),(1753,12986944728737324933137),(1754,130306222104724),(1755,828762947890700311),(1756,9445746397715132653728),(1757,9445746389468392456351),(1758,70126220771181243250581640),(1759,139104932864184),(1760,140204444491960),(1761,1035950524204638342),(1762,7416419879479216906373),(1763,76472859954220312709824660),(1764,6198822165229935296552),(1765,107764287692953),(1766,6789217058628868055173),(1767,1035941177416278153),(1768,17114800312),(1769,6789226075723727536263),(1770,3579091739247999451158),(1771,1697910392141512736),(1772,140204713033918),(1773,1013411081496985736),(1774,2576128490155799620174094440783916),(1775,13577290084191100600337),(1776,63778253305456582278062212),(1777,1035950523265114246),(1778,8486470663288422318214),(1779,1396163716931960851),(1780,6789122482486937452679),(1781,828749752879423623),(1782,1720444883556876350),(1783,33249297399069380650074144),(1784,828750302635262087),(1785,9482477735381621178503),(1786,2515281262251981717995589676318748),(1787,1135026966690889852),(1788,139104999669933),(1789,14698446996),(1790,98967321780264),(1791,55616491367525793297211525),(1792,129757943226564),(1793,8560239617486827618436),(1794,111230362923486585471762501),(1795,1646740),(1796,815243901531111464),(1797,16845930644),(1798,62870636553997930703454343),(1799,12618036868861838041110),(1800,69520245219352135872135336),(1801,17114833053),(1802,470472832268456841484048564264),(1803,136905171460193),(1804,1540282755446136857),(1805,140754200355000),(1806,8707908162161353261224),(1807,1761476),(1808,633902377326298265033976938658),(1809,57430913245237297223557265),(1810,53198824209243672341971077),(1811,1148555360644874430),(1812,1720521),(1813,12101532526851450413073),(1814,227054990180374),(1815,9445881505702812721327),(1816,140204713033911),(1817,31435871731116695655464968),(1818,549702808208366602769535254663),(1819,188574767833182),(1820,4685968447862754230310),(1821,118210789040263),(1822,188026622558295),(1823,10330568524683647590420),(1824,14430085321),(1825,137454457340082),(1826,136904298971296),(1827,1720453),(1828,7140255030607976863917086687698969),(1829,12986944727638283100185),(1830,140204444549345),(1831,7268863942938726662278),(1832,25233924169),(1833,10330415389651731947542),(1834,945857088965550214),(1835,122060489285767),(1836,1720444883556900951),(1837,13490135187),(1838,76775608134141813517041800),(1839,115461603062463551966527540),(1840,824251651481321502),(1841,1585336894332592145),(1842,3579082729297818148893),(1843,7416419880578728534151),(1844,13490167941),(1845,981897982155882520),(1846,1585320401456799761),(1847,1139548704904274066),(1848,1013423729102028959),(1849,17181909223),(1850,68009715161149554038136982),(1851,9445579743635648544913),(1852,99516138307731),(1853,846776247090618516),(1854,139104999973045),(1855,16711614633),(1856,1153061706366836926),(1857,12101681149487780249668),(1858,13909313446075121041416),(1859,9445881514501254799550),(1860,67103316034428948330987652),(1861,140754468831428),(1862,12986944728737324982289),(1863,981897982156275784),(1864,1013429776953188487),(1865,140754468831389),(1866,14094147737),(1867,140754468946077),(1868,103366241099924),(1869,14429692057),(1870,574474002033395901436303573126),(1871,140754603188397),(1872,1616840099679887385),(1873,14899929286),(1874,1761413),(1875,122060220809351),(1876,1253509),(1877,9445746397715132317841),(1878,140754199969961),(1879,17181909161),(1880,17181909193),(1881,118211594543254),(1882,28412966809682178847457300),(1883,1396163717401862169),(1884,999917328669073543),(1885,1121499673456427156),(1886,1860034479021023257),(1887,17181909145),(1888,55616823417926319323906193),(1889,1148557009912316094),(1890,140754200355017),(1891,9445872513896787853474),(1892,14899929223),(1893,118211594215559),(1894,140754468610253),(1895,8523395679382683246727),(1896,140204444541153),(1897,8744680027829260558468),(1898,17114800359),(1899,10330505461644010897425),(1900,1157509226941284488),(1901,16980582583),(1902,846808417636857872041712033879),(1903,10330415389101976133654),(1904,76776124264632270153220120),(1905,139104060448925),(1906,140754199945369),(1907,6789194545579406041221),(1908,138554371571901),(1909,140752589553817),(1910,9335097460668887367848),(1911,1540300898059345942),(1912,1855536379099578448),(1913,1144031963700273247),(1914,170982581788734),(1915,1540282755446136863),(1916,77380587336599412325744793),(1917,1540300897387798553),(1918,1337629569448730662),(1919,1540300897387995167),(1920,138553498476640),(1921,136354475253856),(1922,67103020661321796974485639),(1923,140754199961781),(1924,139100503318697),(1925,950360688592978068),(1926,31435650392701960785756168),(1927,20871848040),(1928,12148088985),(1929,631424987086559104494945886260),(1930,188031454339094),(1931,6124994650490130194503),(1932,711654512695975969),(1933,1044949476249747592),(1934,1139538264241643693),(1935,824251651682721942),(1936,7464233776522854857858349510787138),(1937,101167217844371),(1938,544992733207773206),(1939,122060220211335),(1940,1720444884026613847),(1941,30830486416546749686530052),(1942,1013429776952729733),(1943,140754468946093),(1944,15235317908),(1945,1585320401457225760),(1946,130857387352233),(1947,9298059812248247607377),(1948,314470019275885660304069607472),(1949,13577299091390355546160),(1950,1008926177124515936),(1951,262470492037476332790507159556),(1952,4464607518978239553577),(1953,122060220588179),(1954,8560118009301034123397),(1955,1067448230181314708),(1956,1540282755446333513),(1957,8560329705974398263431),(1958,119687567288493311217205314),(1959,716156463525953590),(1960,13490135173),(1961,114362699792517),(1962,7268863929742976516229),(1963,4706048928651060985213798170566822),(1964,846777897163423897),(1965,1071984270166999175),(1966,262474119257666047147497807878),(1967,1396172513494884393),(1968,10330316306611169271816),(1969,1035949974515990728),(1970,37782953658532082238308398),(1971,1148555360645005502),(1972,99517749035161),(1973,15827545123067422515222),(1974,1860034478551121945),(1975,89464347790445215167488017),(1976,55616823422432118175875205),(1977,129757540024453),(1978,1540282755446136851),(1979,89464347903039054343880721),(1980,968375085223272584),(1981,9335065912379603959967),(1982,12987079838376689066057),(1983,1860043277261791305),(1984,140754199961753),(1985,89464347903039054343864345),(1986,1035941177416278183),(1987,1139523419156750481),(1988,227057674805342),(1989,4685936918816468049952),(1990,4685936918815998287904),(1991,1265568125979009046),(1992,101165607100566),(1993,572013783833829446),(1994,572013783833829449),(1995,6789122479188201316487),(1996,572023680109699166),(1997,12986944728737794744349),(1998,119989097627488584571437060),(1999,58491711386937065727840588273484505108),(2000,1585320401457348681),(2001,8191322758105713942663),(2002,10330568516986596392967),(2003,123615875086332472095555588),(2004,1012738319093439244299231444996),(2005,315820256148460409418912161102249963167880),(2006,89464347790445215033270289),(2007,76169005104756330701701150),(2008,88521222914078),(2009,57430876234641815261855886),(2010,684616420914790424),(2011,9297974247153996890166),(2012,8560329705973257527431),(2013,115461861352940721228734558),(2014,828762948696899734),(2015,59847953106113079178043527),(2016,9445579743636588060825),(2017,1139534963693428900),(2018,5608476799325899751448),(2019,1720444882952626235),(2020,1139514621787815964),(2021,1013410531741188244),(2022,9371612591466857545780),(2023,846776246755074196),(2024,6678505071188242497660),(2025,140204712902839),(2026,141304223744096),(2027,104465954168995),(2028,11363433064927097757716),(2029,1153061709118423223),(2030,99135754523020228232028167),(2031,108202919607636518030991401),(2032,6936804533563708219540),(2033,8264880003536931700788),(2034,9335052399378812026932),(2035,556753465871342752221904209435695251767302),(2036,76473118397796776538341508),(2037,77077544409605747076489340),(2038,9297875169613139968124),(2039,855787295642746929),(2040,981897982156111924),(2041,7010591510957521100935),(2042,67706782689426603701436470),(2043,139104932913335),(2044,1139537711465832610),(2045,9298172442926567202940),(2046,1035947774888738918),(2047,1153061708313157854),(2048,88521356574736),(2049,1148522921024987298),(2050,88517128732700),(2051,77078355863674758847954974),(2052,828750302635261975),(2053,465521071705446415068332007579),(2054,9297834622371274080308),(2055,981897982156013608),(2056,77380587363624858850443424),(2057,6678423997596909879324),(2058,436899747228540953),(2059,53199193144132843315757192),(2060,10330568523584068886553),(2061,6420241645857945133211),(2062,626450254129021398712042291345),(2063,6715339975152680247319),(2064,9371837802787327950950),(2065,9335065911829848146077),(2066,981897982155915292),(2067,1153060608398868653),(2068,140200014946327),(2069,71637415024765417651994760),(2070,6752319077325906935860),(2071,9298172442926566744188),(2072,9150598490336890331256),(2073,9150409317707030757496),(2074,6641507992001781465140),(2075,8264956577926615924790),(2076,100617461981308),(2077,6789194545579406163977),(2078,905323042246508680),(2079,55616823422433217687486599),(2080,9445872481460993532066),(2081,8264965591174996852832),(2082,210015244238895),(2083,8302039248048468779060),(2084,99135754550044025355288644),(2085,9150409306713055330424),(2086,9371990951566763212966),(2087,9150296695278269636637),(2088,828762948898046100),(2089,14130701413602044723238),(2090,235304012013662),(2091,1153058409308160169),(2092,1139538264241578153),(2093,9150301217023463555192),(2094,202865734369302),(2095,9150598493085333971064),(2096,9408956492908697215096),(2097,9150233644883486449689),(2098,614081130122143145027645145104),(2099,9150202119684417191952),(2100,4685941416917530648584),(2101,1153060604506030237),(2102,7010609525906457469073),(2103,262474421489161483201370275844),(2104,9298203972521199763620),(2105,17114603679),(2106,3800466176182080241686),(2107,84628017435285879810891796),(2108,139104932921528),(2109,1139514621653581852),(2110,74962182511230070920511590),(2111,62569327476838052316414088),(2112,15680200880999730036744),(2113,1657439573716598888),(2114,60150848751903525773131908),(2115,170435509936150),(2116,9297983259302731743356),(2117,572013784035156041),(2118,1585320401322582033),(2119,8781695141208057848015),(2120,77078356169914583492591688),(2121,6789226075724599992467),(2122,7379521872338403491912),(2123,1144051210187161672),(2124,9482766000939929952343),(2125,614075085751340009213105807385),(2126,139104932864183),(2127,5152348603593309358403423781118078),(2128,2854839792377997310932894709010122718852079636),(2129,9335169516062693638264),(2130,76473708499910564120289311),(2131,77378189259870930535284898),(2132,9372067512758616572001),(2133,945862059296734858826667008094),(2134,10921269685947455537160),(2135,71939646596776401702412310),(2136,1121524412534538294),(2137,140204712648866),(2138,1153061709319626942),(2139,235311528403038),(2140,3579091711206292094993),(2141,76473081342175194511761558),(2142,77380587336600511837364369),(2143,136901613240372),(2144,70125335395027397794472072),(2145,1382790498151249048522658191463833430554361860),(2146,131407076245671),(2147,626452369970390983119626223656),(2148,1013402285939949598),(2149,851279296895164548),(2150,1148557008704094370),(2151,140204712976546),(2152,1148557009845280888),(2153,101167352012959),(2154,2576140874392338483305826174320684),(2155,8560329705973257461895),(2156,1044959371854258309),(2157,109962438058089),(2158,756690507426242588),(2159,1144006672785547369),(2160,1148557008704086178),(2161,756688308402987032),(2162,810740300024455220),(2163,139100503318549),(2164,1130507972356915350),(2165,1035920281392980070),(2166,9445561728687785894041),(2167,1044962119425335471),(2168,6789226075725002752162),(2169,626465668708074813820261269534),(2170,139104060399804),(2171,74961702832839809553277048),(2172,9445881522747927412910),(2173,1153045213558153375),(2174,140754468946125),(2175,9187163165677155262488),(2176,77380587570814631703576744),(2177,10330361346455935041543),(2178,77379554395491928366112820),(2179,8523220018653901873302),(2180,29319919442325929816432660),(2181,55616380669045303128760456),(2182,1265559328208117785),(2183,3023159),(2184,59546533366499309020938384),(2185,1008898683628757088),(2186,756691606937870366),(2187,92369916469353),(2188,1153045214363123871),(2189,8523301094991194112132),(2190,1035926878462746676),(2191,1035937873579024456),(2192,3468379716618840883220),(2193,3468379716618840866835),(2194,1117008719890710648),(2196,1139537712808100008),(2197,1013431975841890449),(2198,1153061709319626935),(2200,9335173996566737764404),(2201,1589788262325731348),(2202,29319919473846178935914516),(2203,29319661219429147404869652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544196,get4 s2544196 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544196 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aec7f480351881 0x449e2f9863d08a6 0x44be22d8aa316c5 0xd8c14082d90c35) (w 0x23cc897904b12b2 0xb663eb91270be6 0x1b9c35685f70a91 0x256414090e906e2)) (q (w 0x1f5c16c8b772096 0x231445383f707ae 0x286c0fa81ff040a 0x426438690b910c6) (w 0x221c2a985d52142 0xb6664b893f1222 0x4a44318a0715c1 0x5fc0bc896d00de))) (q (q (w 0xd8e4c389111a0a 0x23145f1905f0bd5 0x286e4c38719140e 0xd8e4c3871906c5) (w 0x341621b832114e5 0x108c13e8d4b17ed 0x1c644708d0518ae 0x2fde1fb874d13ce)) (q (w 0x112c120865d18cd 0x148460c8d130d42 0x306631a80750632 0xd9473780eb0d5d) (w 0x2dc0f881ef02a2 0xf5c1e28c570b16 0x23141fb8d0517ee 0x433c4d18719140e)))) (q (q (q (w 0xd96479898711c2 0x268c60c88631df6 0x1d344e088f3219e 0x17cc3a988171672) (w 0x44a44b689870e32 0x218a1b1c91106c6 0x286c2f881fd0a66 0x14ce0fa89870e32)) (q (w 0x47c06089f1220d 0x34140bd83d718ae 0x1c64479855306ca 0xfdc4b68075130e) (w 0x13dc40f4365918a 0xc0c36482110c42 0x10dc372866704fa 0x229c1eb8ee320d6))) (q (q (w 0xfdc1b288630406 0x261c38c88f3118a 0x8462f9853303ea 0xf5c83583f51a09) (w 0x7f40fb8863114e 0x1c6449f88f30422 0xb641b181f5130e 0x325c443893f1222)) (q (w 0x846670817e83fb 0x245a16cc0750c6e 0x433c49643638d66 0x2fde35988d106cb) (w 0x17842898f2b15cd 0x4945fb8c978b26 0x3e940bf817900d2 0x20ac3ab89c10fe6))))) (q (q (q (q (w 0x18cc35c882d1042 0x44825fbc2d90c12 0x7f27d2c5950252 0x2fde0fe8dfd17ee) (w 0xf5c850c6b31129 0x44ee35988b2a273 0x113289ec6b31259 0x449c48e513f89a6)) (q (w 0x2c628a0c1f50d66 0x45c35683710476 0x29b422585510a92 0x5c45bf91410c6e) (w 0x223c4158b0d023e 0x7f45fb83d707ee 0x2c6657d855882e3 0x20844e081710d66))) (q (q (w 0x42820b8c1fd111e 0x5c489d4b7f840a 0x2fdc0ff81fd16fe 0x7f41b181fd1bfa) (w 0x2dfe359887282e3 0x37f20b8c1fd02e2 0x45c0ea488f911e 0x3c542f44bf78142)) (q (w 0x428605c81f09e2b 0x18f455d513b8b6e 0x13e406951418be6 0x18128a1c0b903e2) (w 0x152a8a2c66708b2 0x9f48745147823a 0x452621b86e514e6 0x5c48a5c6b31241)))) (q (q (q (w 0x8ec874417183fa 0x3412874c6e52292 0x452638c8ae111be 0x1aac4f891050181) (w 0x43a41eb8c57220e 0x47c09488b307ee 0x27c646887190aa6 0x1bc48e8ae110a5)) (q (w 0x1acc4f8817b00ea 0x20b43ab8dfd0e32 0x1bc42550e9911e 0x5fc0bc81291162) (w 0x43a40fa821d045e 0x223c416875702e2 0x410421d417183fa 0x5c41b15041886a))) (q (q (w 0x5c60fe8b7f03fa 0x268a0fec64312a5 0xc0416449539dde 0x366427b86208603) (w 0x17cc13b8c42a1d3 0x28dc723911a9887 0x441e35586ad066a 0x7f2840d0810ea5)) (q (w 0x340c15441fd8e2e 0x292c773854d005e 0x54482586ad0666 0x200c1fb8f1f06d2) (w 0x340e479827706f6 0x25b443185d11a91 0x268c54d851d0a46 0xdec145855303be)))))) (q (q (q (q (q (w 0x35260fe88f304ee 0x2a2404a807b1885 0x35241eb83c50462 0x23cc13b837b129e) (w 0x154c0fe8d03130e 0x147429190669887 0x289c6958a9b0562 0xdec14586d51886)) (q (w 0x7f44c388f304ee 0x4a40ff863f1887 0x7f44c38d03118a 0x28dc6198bce9a57) (w 0x1b9464a86a70c36 0x12c8194a3784ee 0x2a2454183691e8a 0xf1462b8415084e))) (q (q (w 0x433c13b837b146e 0x7f44798719129e 0x1c44eb81769513 0x7dc544864512da) (w 0x23144318129214a 0x408c7bd88e1114e 0xdec0fe88f31a56 0xe5438b905682ef)) (q (w 0x5c40bb893f03fb 0x2a2633389e482ef 0x34ae2f9825316c5 0x15c26a4ce291239) (w 0xedc3c045718b3a 0x27047774ee78766 0x2e668698b989e8b 0x24b43a685a31521)))) (q (q (q (w 0x22cc09490cf02f2 0x7d41bd8f7b0d66 0x77a819c719129e 0x77e1bd8b9921c2) (w 0x117433887df15cd 0x2bec49682f71e6a 0x1f7e81986b31242 0xdbc1b480592059)) (q (w 0xbdc82c8d2b07de 0x3cd61bd82770be6 0xdec5cc81df0fbd 0x77e0bb81710aa6) (w 0x1f7e46a90cf1285 0x5de0bb81df06c5 0x253c883841506d1 0xdec13b8719146e))) (q (q (w 0x65c2ab41df8c8a 0x2dfa0cbc6f50ce2 0x358c443436382ee 0x5c40bb887506c6) (w 0x1c002816482e3 0x14c482380ab03e2 0x315c05b884d0196 0x234468283d707aa)) (q (w 0x24820b2c7190652 0xf840b281779632 0x7d445988531d7a 0x5e477f805f00e2) (w 0x20843ab89c118ba 0x4bc1aa8553105a 0x39441b281710d66 0x44120b2c6b311a2))))) (q (q (q (q (w 0x22cc0bb83638e32 0x27040bc8eff03ea 0x4bc41688210eae 0x150474b811c82ef) (w 0x1c6471485510d4a 0x4143f4484d88a6 0x1bbc33890ae946f 0x2bec2ac8af31086)) (q (w 0x17cc22b884d1242 0x1acc48e8645025e 0x23441b2816502e2 0x5dc48e41658d66) (w 0x43845cf41778d66 0x214c0bb892d0e1a 0x23f4468907700de 0x31740bc81f50d66))) (q (q (w 0xe6c447882d0eae 0x4bc1aa86b702ca 0x4145b6416582e2 0x2db6082895882ef) (w 0x164c5bfc12f1521 0x19b487b80d4a05b 0x1b944fe86c905d6 0x23cc38c8d050dd2)) (q (w 0x90431f82ac8cdb 0xf541e2833d1352 0x211437950338762 0x3adc2d190678f3e) (w 0x341433683e1118a 0x36a336c8f30e32 0x2dc12381ef032a 0x23141ae858b13fa)))) (q (q (q (w 0x1e4c80c89c716fe 0x40cc45382ef0f1a 0x19b41eb83d518ae 0x182447988630652) (w 0x17c1458355013e 0x4bc0bc81f502f6 0x19b61ca905681b7 0x18c035807101b5)) (q (w 0x1c64336812f02f6 0x540d481ee81b7 0x1a1c2c585f315da 0x21c18889590ab2) (w 0x2dc15382a300f6 0xca46828c572066 0x1c6433688f31ef6 0x187c27d8536a0af))) (q (q (w 0x11742f98aed0bda 0x80c4ed855b0b16 0x40cc45382a70546 0x218c80883d70846) (w 0x23145038f7b20ae 0xd7477f83e104b6 0x29ec4e389c11d6e 0x122c06d874f0e9a)) (q (w 0x19b447985d5025e 0xfac75e40db8e32 0x14cc0bc8a1b0e9a 0x1c6433680db12da) (w 0x7ba06dc12f0baa 0x13ec27c83112036 0x18e43d6878a8547 0xcf417782cf0636))))))) (q (q (q (q (q (q (w 0x19c4348869d0d32 0x187c3c688110482 0x11ec32e902d055a 0x14d487a848b0c8a) (w 0x29428682a30022 0x2c44fe80cb01a6 0xca44ac8279197e 0x23141eb8bf702ee)) (q (w 0x8240ff88a710c6 0x5e402f81f5040a 0xa2c097860902f6 0x36c4c388f30dd6) (w 0xa9c816874c854f 0x268a06dc0db130e 0x7f447980db219e 0x24a206dc17102ca))) (q (q (w 0x36e0b280db03fa 0x1d5483b912912d9 0x25b2153c9110f3a 0x2ce440b91291832) (w 0x1bc101817b0ea6 0xf5c1e288a718fe 0xfac50390410872 0x4bc1538eb707c2)) (q (w 0x268c38c85d51222 0x268a153c8f3219e 0x3adc1f08eef219a 0x4bc3a689c71382) (w 0xf5c893463991e6 0x7d4102896d114e 0x261c31c817920ee 0xd54488839b054e)))) (q (q (q (w 0x5c406d8165025e 0x59638b8e7281b7 0x419c75b40db81b6 0xa9e762890482e3) (w 0x25c231ccec512c9 0x1c5c76288df219e 0xd74023855c8d3b 0x1acc44340478272)) (q (w 0x36c3d6c8730f17 0x286e38a8e7293b7 0x21fc2c98d4b1c2d 0x2bb606d89db1436) (w 0x197460cd0272201 0x19c428e86350d32 0x205c2f9863b1c2e 0x3b1443d8aed1082))) (q (q (w 0x21fc0fe871710e2 0x276e06d89db1436 0x21bc4ed90cf1115 0x4424240db81b6) (w 0x2bb6318869893b7 0x187430d850113b5 0x1b242a789a908b2 0x18fc2f986a50d96)) (q (w 0x276e35989869353 0x26a2808c65b05ed 0x229a80dc6a51c52 0x110a813c0f70d66) (w 0x11642648011002a 0x11042ab503388b6 0x18c23289b28883 0x419e359893ea0af))))) (q (q (q (q (w 0x3b8c37286692035 0x434e1139040a037 0x3d1c4db83ef1a09 0x300287ac3d703aa) (w 0x3bc35988a707ae 0x3c7a87bc0db01ee 0x113278fc37b03c6 0x2c044b651018f52)) (q (w 0x310c54886450fd6 0x340c84d88c50252 0x2e246934b01930e 0x25b2621c51d0c6a) (w 0x83c6218d03a24e 0x4a40b7816d118a 0x24444c380db01de 0x29b20b6c3d71602))) (q (q (w 0x1d431a816f9712 0x218c1128d031887 0x2a443a687b91636 0xf5c580891102da) (w 0x24fc4539099130e 0x3dc87b87190d66 0x375a0b6c0db01de 0x340e7288b018a3a)) (q (w 0x24826ebc12d2205 0x234457d85a321e6 0x426e5ff8e50a133 0x77c459891d0252) (w 0x426446886eb133e 0x24743228f3483bf 0x23440ef89211a06 0x77c4904f35a132)))) (q (q (q (w 0x3fc20efcf35040a 0x14ac298854f0a7e 0x80c4b588530896 0x27c42f6817d0a1a) (w 0x162c2d188b3043a 0x22ca84cc0750e32 0x156409489f1043a 0x23f4894891d2132)) (q (w 0x15640968c9693e3 0x248457d82051a06 0x270458687f313e2 0x20b4410882b0eae) (w 0x3d40ef888f21ca 0x36c077860901e2 0x77e0b68929122e 0x3c7c49081ff1165))) (q (q (w 0x3bc13b90231e6a 0x382a4f8c3d711a2 0x89c77186e521ea 0x449a64bc3d70e32) (w 0x449a771c3d703ea 0x3b8c58a8853044a 0x248457d8c43123a 0x20ac58687f3192e)) (q (w 0xf5c4f888fd111e 0x36c07781df112a 0x5b4494891711a2 0x1b2429f8ae882db) (w 0x27c6703891c83bf 0x406a119c2430465 0x254a64bc3d70e32 0x164c09786eb0e62)))))) (q (q (q (q (q (w 0x5f45fb906292a7 0x91c01e804112b2 0x2314107817715ea 0x1d344a983e907d6) (w 0xd5404f812f205a 0xa2c64b89870b26 0x1061eb86090aa6 0x91e1eb871921a5)) (q (w 0x218c21883212039 0xfac4628b1b041e 0xf5c097895307c2 0x1d344798247130e) (w 0x91c4c385931522 0x229c020839b1222 0xd5407786b311e6 0x3e407b816d025e))) (q (q (w 0x3002020c0db01e6 0x3af441049538e32 0x27c672889f09803 0x2bb432e89a90dc1) (w 0x162c37685ed0a1a 0xf54600891d0aa6 0x2dfc10e895306c6 0x270440b8eff1166)) (q (w 0x1c644f888211052 0x318c3f4436381de 0x2a9c22b825b0a82 0x24743118af50be6) (w 0x208222bce510d72 0x248457d8457205a 0xd8e09780ef06c6 0x59c62a820310a5)))) (q (q (q (w 0x1d41ea83c502fa 0x87448e88952082 0x234438c9129048e 0x4bc58c416791fa) (w 0x59c49042479382 0x270477f88b3048e 0x223c41688210eae 0x10449483630736)) (q (w 0x36c0b68355025e 0x11120b3c1fd0083 0x113c2a0853f0992 0x152c239847b08aa) (w 0x5b632084ad095e 0x3df423284d31185 0x1d431a8b2514da 0x111a123c7eb0f72))) (q (q (w 0x150430e8c0b0476 0x1544017849f0d52 0xbe320816d0a96 0x153c42f844b1029) (w 0x410432e86a5044a 0xdfc1eb8e930dca 0x24dc45088e71212 0x5b650d87170c72)) (q (w 0x3f2437290b12155 0x164c38b86091fee 0x3bc07b816d13ce 0x367c123889286c7) (w 0x1afc820862307ae 0x1c5c2a9837f1732 0x23fa22bc51d0f72 0x7d422b809f048e))))) (q (q (q (q (w 0x1fac2c9851d0bc2 0x7d458a885a848f 0xdfc1eb9041044a 0x91c49988df113a) (w 0x5b42c983630fd6 0x3cc07c80f701de 0x36c02087171d8a 0x34144db416782ce)) (q (w 0x40140ea8f4713fa 0x22841eb88e7117e 0x1b94352854f107a 0x1b544fc83d71d26) (w 0x3dc450812f01de 0x286c06d804102ce 0x1df414d416d8082 0x1cc43cf83e50ece))) (q (q (w 0x11942ac87250fc2 0x4bc3b787b9164a 0x18d42c98355013e 0x164c0978a9100ea) (w 0x41aa123c893114a 0x40cc31a8687119a 0x17840b98a6d1c2e 0x112c81687b90fd6)) (q (w 0x1b9435286c90a9e 0x3bc28e824707ae 0x164c07980f901ee 0x157a0b9c71703fa) (w 0x4bc4e08a9f185a 0x103c1868e16848f 0x8946828f4713fa 0x91c3a68b1b10b6)))) (q (q (q (w 0x153c5408e8f09d2 0x1b9435286cb0d92 0x237c44e83d71d26 0x5cc38b8ec5054e) (w 0x3bc304816d03fa 0x3e407b80410dd6 0x4bc1aa80db01e6 0x147454a416782ce)) (q (w 0x25aa0b9c59302db 0x23f401282478c6a 0x5cc0968d631a02 0x14742f087ef15a6) (w 0x3fc2153c5931232 0x14fc227861709f6 0x1544320802f0d52 0x286c490891d0a96))) (q (q (w 0xdfc1eb904086c7 0xd8c15381f50e2e 0x286c49088d1112a 0xc645cb42a781de) (w 0x42f41b7885304b6 0x23f438b837f07ee 0x47c0948d631166 0x1fdc3f587771e8a)) (q (w 0x164c468851d0bc2 0x286c49082a7040a 0x12747dc8446854f 0xbc22a86a90a82) (w 0xbe32085510a96 0x3bc46882a7123a 0x103e1fd8d04854f 0x214c38b83d7203a)))))))) (q (q (q (q (q (q (q (w 0x7d40ff82091166 0x234444a836302e6 0x4bc0778a1b1242 0x1faa1b1c2a7122e) (w 0x12762f084579e8a 0x247424fc6411581 0x4bc1b1820502e6 0x286c49082a7122e)) (q (w 0x1060b380db0082 0x8ca0b3c891219d 0x268a0b9c355013e 0x1562119c0410d66) (w 0x1cea153c1290b2a 0xd8e04f88ff16fa 0x409a256c12f16b9 0x8ce06d82331c26))) (q (q (w 0x178479980432185 0x26e42cf8a0102fa 0x4a40ff85950abf 0x4a40ff855e8b3f) (w 0x26744af8ef31192 0xdfc820455f8aa6 0x1b5450483d7041e 0x18e647d80f71156)) (q (w 0x1cee03a8d631229 0x10406d86390465 0x1d5c39d817c8c73 0x154c77985e10fee) (w 0x147446481ff0252 0x262c01789710c72 0x23ec07782331436 0x14d2017c0db0082)))) (q (q (q (w 0x427c83542a38546 0x75436484e50c76 0x83c74986e5192a 0x23ec36a8a0907ae) (w 0x3dc45580ef0466 0x157a272c04101b6 0x157e3aa8af30fe6 0x1c943be86350d41)) (q (w 0x147482b89150cba 0x282434e866d1d26 0x1e7440d8eb707c6 0x3bcc46481ff0abe) (w 0xbc4a1812f09ca 0x262c4ce895f1156 0x3dc02086d50aa6 0x8cc50d80f301f2))) (q (q (w 0x35ac0be402f81b6 0x384c07b81668467 0xd92017c0db005e 0x10601788d10082) (w 0x22520b3c6a915d5 0x16742ac43659c26 0x1a7c331865489cb 0x1f243be85170d42)) (q (w 0x1c9409a85588abf 0x18e6106901c826b 0x3ccc2f08c8b19d1 0x198e02087ac8cab) (w 0x18ec855469d9fee 0x1cee38b83d70dca 0x3ca437a83e50abd 0x1eb63f8881721fe))))) (q (q (q (q (w 0x220c11581bf1efa 0x178241ec6350b26 0x8ac392883d0f5a 0x18d428e85931106) (w 0x98454f47ad81f6 0x1cec43487ad0272 0x27044f384f31eea 0x98650d887f0b26)) (q (w 0x3a4c32e90ff0d31 0x3df42f081bf10d2 0x1c5c13087eb1022 0x164c0fe88710c6a) (w 0x286c43f851d1116 0x21cc06d869d10ea 0x21ea06dc6630082 0x10433180db093e))) (q (q (w 0x7f62c28a5c81b7 0x10406d886f219d 0x30f462b904084c3 0x8b424fc71906fa) (w 0x20ba331c6b311e6 0x98408886630d66 0x1a762c582228cc7 0x20bc116837d1b4d)) (q (w 0x198c2a88fcb0d66 0xc6442f466384c2 0x1eb618c8f768e77 0x127a331c66313b5) (w 0x24844688261150a 0x168c5ff449f8cc6 0x51c08888b313e2 0x24a424f811f015e)))) (q (q (q (w 0x2be1308663125a 0x32a24fc0b10199 0x1c6482046638166 0xfac09b89ea907b) (w 0x162c82f88c5111f 0x1c6411185f11d9a 0x1acc4d1893f045a 0x40ca452c261015e)) (q (w 0x154438c88c398f2 0x3c5a4a9c54b0a7e 0x1574059827f00f2 0x4dc62b85370e62) (w 0x22cc3728e2907d6 0x3fc482386c90a7e 0x17c463c8ecd0b16 0x1fa454287190446))) (q (q (w 0x234413081010222 0x2bc4528917125a 0x22cc10b89529353 0x27c441089c11dfe) (w 0x24b449489171352 0x85e13080af114a 0x10e24a9c6b312b1 0x60c29b89bd0642)) (q (w 0x38a462b80ab0302 0x1b94797854b1d2a 0x411c364853f1872 0x17c463c8ecd1fe2) (w 0x234454287190446 0x9842a98217114a 0x4e465840af815e 0x60e1c9903e8303)))))) (q (q (q (q (q (w 0x2be05789db1241 0x111c10bc4430a91 0x2c00a84c9114b 0x25724edc0111353) (w 0xfbc406495d81de 0x98421e80ae93d7 0x27c629f854a815f 0x418250dc53f0a91)) (q (w 0x7845414a859512 0x253c7e9837b21f2 0x3dc8904a8987fe 0x2c6609782051583) (w 0x7c40f485770361 0x152c08084430176 0x17225aec5491c8e 0x2e660f681e90a0e))) (q (q (w 0x275e09489d71dbd 0x3dfc3f54bff910e 0x2d7407581e8985b 0xc4412d835d023e) (w 0x2b060948ac081d7 0x1e725aec6ad06d1 0x30e609b8eb71ed6 0x7c2631c8f32199)) (q (w 0x2dc8a181e9156a 0xafc7e888d0956b 0x4bc58d4c978472 0x218c038896c9963) (w 0x8541c48ef899d3 0x358e29f86ae9a03 0x367e11e823f0992 0x32326d3c4631365)))) (q (q (q (w 0x4742a74c8d8c8e 0x540058011088e 0x3a5633390330992 0xdfc20981e11451) (w 0x7a2514c3ff1d86 0xfac61c40bb8176 0x3af6840817e9873 0x12623c7c78f02fd)) (q (w 0x98c51e4b6f96de 0xf841ad4ee388c6 0x275e2d189d69df3 0x44824ddc1131375) (w 0x3a1a78bc5a303ee 0x80c76b43fd87fa 0x3cd635988d09e3f 0x8f41e883870695))) (q (q (w 0x4bc5b74f6b8472 0x3f2e0898fd09eef 0x88c2d588591351 0x1cca111c8d90cce) (w 0x248c4778fd184c6 0x234447e8fe5219e 0x1bac36a86b31f6a 0x14fc71490db0b56)) (q (w 0x384c46c82231d2a 0x118c3994ff7942a 0x1e4331500584c6 0x44f2262c4c50cc7) (w 0x8b463c501b9cfa 0xff634483fca047 0x28541fe8f3518ad 0x12043104f35948e))))) (q (q (q (q (w 0x44f2813c68704fe 0x1acc7da504787a2 0x182a82bc6eb0daa 0x23bc38286711d42) (w 0x234486783f31246 0x23be50a8e9f0d66 0x23bc750c6b31fc9 0x447a477ca150dd6)) (q (w 0x367c8674fe58c62 0x38a482b88ef1fca 0x199c74a853f0b56 0x23647098a150446) (w 0x1a9c1a542238d8e 0xf441c38a6504a2 0x367e29385e691df 0x449282bc0dd0239))) (q (q (w 0x179a831ce291b3e 0x198c22150818a5a 0x315c27181010642 0x3cbc74b854b1c8e) (w 0x1b2429f8a1b0dca 0x17c47668537103e 0x198e479822d2046 0x1b025ffcbff114d)) (q (w 0x318450d4f2f86fe 0x17dc69d4c618d92 0x3a2a84cc6e90dca 0x111a745d0331d2a) (w 0x43f4008909f8992 0x15243eb8b770d4a 0x3692745d0331d16 0x18a44b350aba132)))) (q (q (q (w 0x189c48550b18c6a 0x33b2861d0b1120a 0x3bc0bd4ced86f6 0x434e3179004a19b) (w 0x43ce45182051101 0x177450081fb10d1 0x43d62c285e29403 0x15046f045158a2a)) (q (w 0x62e7a8854b0316 0x43de43782051121 0xa287ec3d11bf9 0x341287fc0d105ce) (w 0x81471f51038452 0x441609789329c7f 0x164c4478fa50e91 0x223471f88b4a20f))) (q (q (w 0x2c54423511f90d6 0x17940978854a24b 0x449e2c9912502f2 0x32044488e3f10dd) (w 0x30c10c84371a0a 0x1b2c883911f224e 0x211a061c3730dca 0x129a640c869040e)) (q (w 0x3e92883c0930cb6 0x2a9c4598fb501de 0x43fc29f82190452 0x2d6434487691fe2) (w 0x42cc8708c5718aa 0x24744688853078a 0x340c36a81b50d66 0x1fcc2f085230a1a))))))) (q (q (q (q (q (q (w 0x199c31986b91056 0x411c1e8913913ca 0xf443598afaa23f 0x43b61be90ec95f7) (w 0x1acc83dc3d120f5 0x2bee57d911ea253 0x43f27e6ca571f99 0x114c50d4afb95f6)) (q (w 0x3a0429a8ff121fb 0x315c62a80b70052 0x234442988b32166 0x199c74f83c507a2) (w 0x6d410381fb13ca 0x411c0fa86b320f6 0x280c48a4afb95f6 0x411e85990b49d03))) (q (q (w 0x1b9288fcafb1425 0x44e62298d3b9a76 0x45362ca8d0312e2 0x30a66148ddf10cd) (w 0x27f461482191a09 0x23ec374865d0cd2 0x20a440b914d1192 0x377e86f8e810d72)) (q (w 0x7ec7da8d011191 0x24b447c88ab040a 0x377c35988fb0daa 0x12ba57dcafb223e) (w 0x9646334ddf8126 0x86487f8da10cce 0x399c45c4c67816e 0x396c7a8837d0452)))) (q (q (q (w 0x22d445d884b10d6 0x8a41be84389097 0x3a0477d88729d03 0xc84447891707ea) (w 0x437c63388b2a1bf 0x2c5428688530642 0x114c4e087f30bc2 0x1ae448e88211056)) (q (w 0x23448728d0318ae 0xf541eb85930d66 0xc847404c6787a2 0x3b7613e8edc9d03) (w 0x21a4740c3ef1d01 0x7ec0ff8f191f92 0x315c1ea83d703ae 0x317e0a38c5ea1bf))) (q (q (w 0x20b43cf80b701d5 0x20844f385931a96 0xfec87689170d72 0x21cc42988b30642) (w 0x81410381fb18ae 0x1acc83d88d121ca 0x7d41e883c507ae 0x441a075cafb18ce)) (q (w 0x3d42cf4c6788a6 0x372c4dd459f9f4a 0x3e9487388fe9a97 0xd8a6e5c593111e) (w 0x38fc7ba8b15003a 0x1d5c4e087f302fa 0x20b4410882b0f3e 0xd8e09783550b26))))) (q (q (q (q (w 0x2bcc42186931535 0x4bc1b186b90ab2 0x2c521b1c5931a06 0x2fd441588510fe6) (w 0x23fc86383730d72 0x21c46e588b106c6 0x23f447c88931a96 0x340c48284530d66)) (q (w 0x216a349c593119a 0x1a9471488df2206 0x3e944604d4b8dca 0x3414553821901de) (w 0x2184475888112ce 0x372e6a586e50d4a 0x29cc1188d89224d 0x3eec2198d6518aa))) (q (q (w 0x23e42a580ef0186 0xf846a58dcb04c2 0x1a9c3658ba70de6 0x1fcc58a86e50d4a) (w 0x2084415875713ce 0x18cc68186b9105a 0x3ac57d85930d26 0x1a4e14083688187)) (q (w 0x332a207c40f20d5 0x197435086f30626 0x29ce2c9851d0dd2 0x295447e8a4d1819) (w 0x44e448e4a4d919a 0x205c5398fbb0712 0x1ae4410882913ce 0x164c3598a4d0c66)))) (q (q (q (w 0x103c4284a4d83ea 0x81410488b11126 0x7d4466887103fe 0x8246828860881f) (w 0x1bcc44088eb07c2 0x36c539c1f5174e 0x30362c989e70dd6 0x1114665d0270021)) (q (w 0x41c08d86710c42 0x29ac2a586ef162e 0x19a433386a50d92 0x1ba43728c9514e6) (w 0x43dc4f381f50b26 0x1ae44108c0d11f2 0x3ac526840f0c66 0x42b2061c0c315f6))) (q (q (w 0x954254802900be 0x450431e84730482 0x21ec73584530172 0x164c7c490f3205a) (w 0x359446840eb83ea 0x11ce13189d0881f 0x1784482850d18cd 0xeac47e4a4d9a06)) (q (w 0x409c8074a738d66 0x23d453586c91c12 0x2bee2f988cd0dca 0x2c5e06183d12295) (w 0x30c58b8a131315 0x8645ba817c981b 0x205c61d4b7583ea 0x409c35c89811052)))))) (q (q (q (q (q (w 0x46c5358f3d0fc6 0x19a433386c9020e 0x1b9464a88f50cba 0x22fa6a5c8e70dd2) (w 0x44c6809037109e 0x11ca680c8e70daa 0x352c49044738ce6 0x2dd477c84369a97)) (q (w 0x1e7c0978eff117e 0x20844e0882d0eae 0x2dd6680887f0d72 0x3f8c1b98255214d) (w 0x352c1898b75126e 0x239c36a86b31242 0x303458b91131212 0x44c7fa40c38186))) (q (q (w 0x315c4e08edc962f 0x10b40c94b75882e 0x340628c90f4981b 0x83465a8c2f0f69) (w 0x15640988134985f 0x4d63f285888263 0x34a0c5ce3d0315 0x16266f580b1085a)) (q (w 0xf443f2c3891eb1 0xdac1998e229a97 0xdf45bac3f716ea 0x214c4598923122e) (w 0x352e6a5892c9acb 0x352a6c4c2bd1c45 0x154c3868ef3042a 0x1e40c44d4b8b26)))) (q (q (q (w 0x3b7603482c69b97 0x3d662208f751f4d 0x20b43cf80470e59 0x20844e08f750882) (w 0x14642c285da808f 0x31d60348c749f4b 0x13ba7d3c06916d1 0x20ac3f9882113ce)) (q (w 0x3eee67a899c89df 0xdcc19682571c29 0x242c130914119be 0x23fc45883f71f12) (w 0x293443883630b3e 0x27043f98b1510a2 0x20b4410882b0eae 0x243448086d50d72))) (q (q (w 0x2dec6818905122a 0x175406185530e1a 0xeac7a88fe88b3f 0xd8c8634fe988a6) (w 0x17cc7f4887104c2 0x167c311862521d6 0x2dec6818905122a 0x175406185530e1a)) (q (w 0x23fc69f826086c7 0x15645d3812f1216 0x2c544288a4d10e2 0x20ac4e089e70fe6) (w 0x1c345bd89151042 0x224c2ea80c30aa6 0x2a427d8c2e8b3f 0x75445890af201e))))) (q (q (q (q (w 0x14fc57590d91e3a 0x10bc097888f0a82 0x153c798842d147e 0x4640fc90c721d6) (w 0x1ae447e86230c4a 0x224c1eb859f0d66 0x2414229891506c6 0x154c3868b7b1a06)) (q (w 0x219a1b1c5d50186 0x3d722cfc97118ce 0x29362ab8559008a 0x3eec2cf8c679f32) (w 0x340c29185130e1a 0x17742f085810a1a 0x1fcc41089e71382 0x11327aec6b91056))) (q (q (w 0x1474591849100da 0x1a0415a88069f33 0x202c7cc84631932 0x194c3bc877b0f52) (w 0x352a15ac51d1e42 0x3682329cf5d0d66 0x12242818111181a 0x24c2c484a70f96)) (q (w 0x219c10a84531cb6 0x30363868ef312e2 0x219c31e84531bbd 0x30363868c0d12e2) (w 0x29326a5c70d1339 0x33dc0928c7520de 0x1acc2ab85591f6a 0x270441687570daa)))) (q (q (q (w 0x1fcc2ee85811042 0x319a092c6b91056 0x1474289812519ea 0x27042ee85e10b02) (w 0x20ac3f9882113ce 0xad2092c6530d72 0x205c4158b0d151a 0x3caa15ac6b91052)) (q (w 0x5f407880611f52 0x2704163855b02f2 0x20b43ab8c751042 0x3f4c4af40618972) (w 0xad46a58061013e 0x16442c686b31f6a 0x194c092858b0b26 0x167a030c6b90daa))) (q (q (w 0x68462a41258e1a 0x2f403e80d303d2 0x2fdc0bb8cb30f96 0x33147c388c9191e) (w 0x219c094812f07ae 0x222c455897111f6 0x4942adc11f0e1a 0x148c6fa856b0ab2)) (q (w 0x1b546a58d030a26 0x1ae2092c50d0882 0xe240fc459f9602 0x2a36359891c8ca7) (w 0x228a580c89d0ca6 0x12942a8863d021a 0x24ca633cb0108a6 0x21ec130812f1a7e))))))))) (q (q (q (q (q (q (q (q (w 0x12a26efc89d12ce 0x450431e82411926 0x1a414c4c9388a6 0x220409782c704da) (w 0x1edc6338ddf1926 0x1a543d9846d0eda 0x1174022859f174e 0x3ca42ab855905f6)) (q (w 0x33d42778df518de 0x17742f0850d024a 0x20b43bb86d50882 0x1fcc41089e71382) (w 0xd8c03086b91056 0x3032022c5d50186 0x4d42f1850d0a46 0x16442a9816b0456))) (q (q (w 0x164c6a586d50b1a 0x34c1908638824b 0x5e405c807d01de 0x2fdc2ad8cb30f96) (w 0x178c433850d1f0e 0x83c0bb8135211a 0x23ec4af83d703be 0x222c4558ef312e2)) (q (w 0x1d5c2a986d50e1a 0x162c41587f3105a 0x4942c685910b26 0x16442c68d4b056a) (w 0x1b5403080450b26 0x1fcc1b185d50186 0x388a022c6b91056 0x250c64783d706fa)))) (q (q (q (w 0x22ac77988fb1852 0xe746f3870d1116 0x326440587430e46 0x25ac036828d08c6) (w 0x154c48784911fba 0x165425984b70962 0xc5c18a84d31a02 0x14642f184d70d42)) (q (w 0x312a030cf330b26 0x5dc65987cb08ea 0xf5c0ef8cc51976 0x22ac77989711852) (w 0x164c2c585530e1a 0xc6433880610b2a 0x135c35086990626 0x3ccc28c8d010bc6))) (q (q (w 0x1fcc40b80450996 0x20ac414879f161a 0x175406186b9105a 0x17cc7f4404586c6) (w 0x188c86d90eb00c3 0xd8c3198044824b 0x26ec1978e22808b 0xf8447e8a5507a2)) (q (w 0x233435c86b31aae 0x7ec458820710a2 0x28d45ba426d808a 0x47c135826d11fe) (w 0x1db42ab855908ca 0x1e1442888b10cf6 0x160410381fb1e42 0x270402286d51f4a))))) (q (q (q (q (w 0x5ac1158829102e 0x2084279890d119a 0x20ac3f98f7d0a3a 0x24547ca890b0d72) (w 0x1754061870d16f6 0x194c6fe426d8aa6 0x2032136c26d1126 0xd8e1be83f71b12)) (q (w 0x3e942c08f490569 0x14742ed88211382 0x110635c882b0fe6 0x110445586532279) (w 0xd5c66444418daa 0x11c0368a6d1fce 0x13cc2ac84b90f3e 0x20b43bb882b161a))) (q (q (w 0x11e35c88211382 0x62464b83891ac9 0x23446b2446d8daa 0x1acc23681130963) (w 0x42268a6d00be 0x156408f80470276 0x1ea43a58f9908ca 0x7ec2c087790efe)) (q (w 0x27040fa8fa5040e 0x3eec0b5822b161a 0x14742ed89e70e1a 0x2084279882b0fe6) (w 0xa62259cf950d72 0x1c8c3a1806d062e 0x1d943d6820a896f 0x3dd41ab83e5096e)))) (q (q (q (w 0x11b225bc1d90456 0x1acc5368a4900be 0x1d1c09d8001089a 0x82c3b287630f56) (w 0x76408f816b03ea 0x181c2f9864e8277 0x112c32e82410c0a 0x1cc61286a10536)) (q (w 0x355a265c48b0632 0x27044168777096e 0x4c42af44ef9042 0x2924236413187ce) (w 0x1d943a18fc7067a 0x13bc098820b01b2 0xa44146805f00da 0x1a84536867b062e))) (q (q (w 0x4d426b84d30d32 0x8ac416873703ea 0x47c2ab84651f2a 0x14742ed84f30ab2) (w 0x5ac3868fbb0fe6 0x20ac5868829102e 0x20844e086d513ce 0x12dc09d40d98d72)) (q (w 0x12d46378f2905f6 0x156423284cb01b2 0x11047ca84b30aae 0x11435b8fbb0a3a) (w 0x279c4e0882d0eee 0x205c4158b0d1042 0x9b40b586b91052 0x3662ea80c30e1a)))))) (q (q (q (q (q (w 0xcbc1ad83e11c45 0x24b41e889bb0712 0x1ae4416879f0d66 0x42ec1b1413191f6) (w 0x250c647837d028e 0x27043f389930262 0x4c647d86b91042 0x3f9c407860f1931)) (q (w 0x1acc7e6413b8456 0x1354350828d0276 0x1554591849100ca 0x20b43bb879f0262) (w 0xad42a98ef30b2a 0x1b542c985910b1a 0x2c34414881702d6 0x1ae44108a8b1056))) (q (q (w 0x164c2ec84cb10ce 0x30c35b870d01b2 0x20b43bb80450baa 0x20a440b882b161a) (w 0x23fa032c26d0d72 0x242c1308d3f1c32 0x2dec1028e491126 0x20844e0855310e2)) (q (w 0x36641587f3161a 0x1d242ac83f71359 0x3e64232804710ea 0x160443987790f52) (w 0x3df42798fa50d66 0x220c445886b0b26 0x20844e0820503f6 0x1ae441587f3161a)))) (q (q (q (w 0x46413040478732 0x22ac7248c431326 0x2c3441089c11116 0x1b9a098c82b0fe6) (w 0x1a942a886190bee 0x1bbc3a281190ce2 0x22041eb85f304c2 0x464701413b90d2)) (q (w 0x82e451864f16ee 0x98408c8cc1112d 0x4d463783e10416 0x4bc22584d30a92) (w 0x47c09d896b1886 0x3e542ab855908ba 0x3eec2ed813109e6 0x20844f389c10daa))) (q (q (w 0x147441587f3161a 0x1adc061870d01b2 0x310a098c48b0baa 0x1d45928555219a) (w 0x11c09885931116 0x30c386839901b2 0x2c344168757008a 0x175403286b91056)) (q (w 0x196086818a808f 0x36629785291965 0x1574088811f1db1 0x129c2c4845d088a) (w 0x396c0498a1b01b2 0x23ec43388c908a6 0x2932049c70d12e2 0x279c4e08581195e))))) (q (q (q (q (w 0x20ac3f98fa51042 0x6545cc41318d72 0x15ac637857107c2 0x154c2ed8513149a) (w 0x156408f8fbb0baa 0x7d445d8f890262 0x3eec0fd89c1104a 0x3e9441089e70e1a)) (q (w 0x4c635c882b0fe6 0x18f409dc6b31245 0x3d4471483ab1c06 0x24c0988f8908a6) (w 0x20844e0804703ea 0x81c2ea80c30d72 0x362049c04503f6 0x25c443384531436))) (q (q (w 0x81c0498593181a 0x1c3402380450aa6 0x2922049c5d50186 0x2c0422985510d66) (w 0x1812049c0470126 0x164c7c441318d52 0x1f4841849e8317 0x41c1a387d30862)) (q (w 0x3ac2948e6a8417 0x3f146fd887b1902 0x2ac4fe865d0416 0x17fc575833b07a2) (w 0x18f4130825704aa 0x62c44085f32282 0x21ec445886b08a6 0x7ec87b8c8110e2)))) (q (q (q (w 0x7d436a81b5040a 0x377c2ac40eb8e1a 0x27044b885930316 0x82e2ea80c30e1a) (w 0x1564008811f2285 0x18e429f83fb0642 0x46489e426d8a9e 0x3e1c3e5807d04da)) (q (w 0x23244338bf702ee 0x22ac0ff820907ae 0x1c340fa88fb1116 0x9b622985d50186) (w 0x22046f681d90ab1 0x21a443a8d3f01b6 0x1a4a0ecc1ff111e 0x225c6b88341068e))) (q (q (w 0x954816901313fa 0x3e24879914104c2 0x1b544348891111a 0x27044f3870d03b2) (w 0x301c23d90d6851b 0x95c12a81190fa6 0x17cc8a0863d04c2 0x21bc435888102ee)) (q (w 0x36e06d813a8523 0x301c3e790d71271 0x95c09784ad08ba 0x155c33482390bf2) (w 0x150437383510ab2 0x153c79886a50d5a 0xa4406d81191a7e 0x7d414683d70316))))))) (q (q (q (q (q (q (w 0x82c13681d908a6 0x20a440b804701d6 0x30c386882d0eee 0x27044f380930baa) (w 0x36e02286b91042 0x312c190863d0d19 0x1f423a80d30952 0x2fdc65987cb0172)) (q (w 0x219c0bb80d91f0e 0x22ac10483d703be 0x162c2c98ef31116 0x3ac105845301b6) (w 0x175406185530e1a 0x1ddc410804503ea 0x1ae44148817105a 0x111a023c093008e))) (q (q (w 0x153c603853f1996 0x437488a81770232 0x2bac1e88f1d21b2 0x17cc130820503fe) (w 0x494875845321c6 0x188c0fa862521b6 0x1160228047222e 0x11e3578341154d)) (q (w 0x17842ee858118e1 0x5e0a280168127 0x22d206dcc570861 0x7d486f8801129e) (w 0x3ac73b8f1881d7 0x3ae0fa83931002 0xca40488ab501b5 0x6440888f4e81b7)))) (q (q (q (w 0x7ec04b8a0d116a 0x4960fa88971266 0x407206dc39301b5 0xe320ecc10d174a) (w 0x219c4968a571262 0x194446420b9286 0x2272032c8bb115e 0x76646f885b03b2)) (q (w 0x9b604b8e3d031d 0x22741c080912215 0x3b02146c93310b6 0x216c45d8381028e) (w 0x315a136c26d1266 0x18fc45682b104e6 0x2444968f951246 0x234442990070652))) (q (q (w 0x3c441c986b31166 0x340c10381fb008a 0xac64e08ef68523 0x78c0bb8f710fd1) (w 0x103c44a88b30306 0x2954524907b1cf6 0xac40fa828b0d66 0x1ae441082911a06)) (q (w 0x3e542584183808a 0x22cc10580eb028e 0x3c4480388d1122e 0x7ec10386b3008a) (w 0x1ae441081b51a06 0x404445140eb8306 0x225c20288ab1f2a 0x82e810894283c7))))) (q (q (q (q (w 0x62413c80e502d1 0x24e4048863f0c3e 0x23ac1f740e590aa 0x218419480a30862) (w 0x75c10080e505ee 0xa7c46040e583ea 0x24f430f429185ee 0xa4445a89390c7e)) (q (w 0x82c377867101ca 0x384c1eb81d503a2 0x434629845d08c6 0xa2c2a98a3503c6) (w 0x3ac68181f513ce 0x1ae441089c10306 0x192c25740e5808a 0x3947888a8c81d7))) (q (q (w 0x25c0754183808a 0x14340c180eb88a6 0x1ae441587f30bc2 0x37ac3f44183808a) (w 0x22cc4298e5b1ea2 0x33220f1c6b3123a 0x78a105c43107c2 0x7ec1038f110726)) (q (w 0x78e07280450306 0x87c0ec8ef71175 0x3ac44e852310b6 0x76602285e10a1a) (w 0x25c7a8801713fd 0x5e1c9889d1cb6 0x237c80580a70f89 0x40fc0ea81d102ee)))) (q (q (q (w 0x5c08683d71c0e 0x409200bc39300ca 0x3ac2978a1b0a52 0x19644e884908a6) (w 0x7640fa8ef7002d 0x20844e0804503c6 0x39435c882b0fe6 0x398406d87f483b3)) (q (w 0x51c40181110202 0x154c425826d07ee 0x10141458a3502d6 0x6d40fd8207024a) (w 0x7d41458a350baa 0x216c050909481b7 0x381c14681d51266 0x804032810d07ae))) (q (q (w 0x60c0fa80db002e 0x20844e080e503b2 0x3e7200bc0450d72 0x401c49640658266) (w 0x1c3469e40a19e22 0x1244010844c81b7 0x36c435c40218932 0x11435980a081cb)) (q (w 0x5e00b85950b26 0x1882050cfd31169 0x384c44641258d46 0x394a0c1c86b040a) (w 0x3cc39641d9825e 0x123c2ae41e381f2 0x10a4492426d8bc2 0x14547a6826c851b)))))) (q (q (q (q (q (w 0x13ac2c08cee84db 0x17842ee8f330aba 0x3d3428d90f48523 0x1cf413680770522) (w 0x7407887250e46 0x1dc214836480ef 0x5f40778b7d051a 0x27c14586d502f2)) (q (w 0x2122136c12f06aa 0x1c3470984370652 0x82483d818307fe 0x9b40fa820503fe) (w 0x1e7c3ab89c10fe6 0x1ae441688211056 0x11436a86b31f6a 0x330a0c1c6eb002e))) (q (q (w 0xca4105426d8a3a 0x28fc89282190417 0x1fcc359887307a2 0x223c410882b10d6) (w 0x164c022828b0d72 0xa3600b81831116 0x1dc4558a632279 0x164c779899d11f6)) (q (w 0x5f40778b7d0ab2 0x1d5c4e087f302f2 0x20b4410882b0f3e 0x1b54146812f0d72) (w 0x27c022828b0aa6 0x320203bc18306aa 0xf4451f81f90416 0x1ae441086b310e6)))) (q (q (q (w 0x1dc0fa80450516 0x5c0c1888b0b26 0x1ae45bf88208417 0x137c151428d8416) (w 0x96c06980cb01b2 0xf8403d8cbf0162 0x2fdc75b87cb06ba 0xf5c0bb81df0652)) (q (w 0x3bcc47d88ab10ce 0x1e7c146858b0b26 0x81410486b9105a 0x1dc0fa820b025e) (w 0x60c02285d50aa6 0x36608e8aa680ef 0x21d40228f0910e5 0x60e359801700ee))) (q (q (w 0x7e20efc64b1e35 0x2a0c87c420b86ea 0x4a4647837b0e1a 0x2472146c6eb023e) (w 0x5b45d8833501b2 0xa345418c330a7e 0x376454490f90b96 0xdec3868e1307f2)) (q (w 0x154c359891711a2 0x60c03b80450baa 0x77a06cc01704c2 0x214c04a8f9308ba) (w 0x1fac2f08b150a1a 0x24b47c6891d1f12 0x4ec02280d90d66 0x77a06cc01704c2))))) (q (q (q (q (w 0x1dc750416d8cb6 0x36606c85930b16 0x25481e428d942a 0x24cc46a8b1510aa) (w 0x3e243f540959f1a 0x1dc0228943012a 0x36204ac28d01b2 0x254146c0451e12)) (q (w 0x1c346478b28812b 0x200c08387ca8523 0x3bcc4a1891b19be 0x2aea148c58b0522) (w 0x1654148429f8c96 0x1142a980950b26 0x450204ac0d900ee 0x114681893304a2))) (q (q (w 0x25403b893901b2 0x2543ef893881b3 0xa3403b80d90b26 0x20847c48938812b) (w 0x10c41c386b904c2 0x1f3c2c98cbf13fa 0x2fdc0bb83291286 0x3f2445a88551c26)) (q (w 0x5c02288d5112e 0x7fc10281f500ee 0x5e0c180950412 0x1acc4598b5110a5) (w 0x7d4022837b2252 0x25410481ff040a 0x35c203bc0170306 0x82c4a8888d1006)))) (q (q (q (w 0x7fc00b807707a2 0x1140c18095040a 0x220203bc625002f 0x446c255409584c2) (w 0x34ac04b8e5b08a6 0x60e359911c81b3 0x362105c6311265 0x2472146d1410472)) (q (w 0x234406c82918c62 0x1dc04a813b0d66 0x1de00b8623008a 0x1dc0b580410305) (w 0x305414f4041802e 0x3f9412883d1070e 0x18c446f8ff880ef 0x11403b82512282))) (q (q (w 0x290200bc041002e 0x13dc244801102ce 0x25c0758a1b0956 0x18c444e404188a6) (w 0x1504083854a808b 0x3660058446812f 0x59e4c9862b12e1 0x4504146825104c1)) (q (w 0xa362318b2c8307 0x3f7a151c0172295 0x7d471a42b19aa2 0x21fc16c90430fc6) (w 0xdcc077811b020e 0x24dc81b8b1707ee 0x22fc15183d10562 0x3e54339858b0b46)))))))) (q (q (q (q (q (w 0x242406186d51faa 0x260400b896508c6 0x307a158d0db002e 0x3cd47fb42b58ce6) (w 0x2a2c15a913c85ef 0x2a3417b86b91042 0x1c64158813b21b6 0xf840f742b58562)) (q (w 0x1bc42c590c91162 0x19cc7ca8b9b017e 0x403c4388e0914d6 0x2fe4668905122a) (w 0x311c1f0822f086d 0x19cc61d86f10626 0xd1c82042fb942e 0x112c0fa86030472))) (q (q (w 0xf4464a828d05b2 0x8bc8a4436381de 0x30ec3788c5107c2 0xbec1b189710ce6) (w 0x19a408381b1017e 0x193c36a88f50cce 0x1b2c50a88f90d6e 0xf44374865d0d92)) (q (w 0x2c3441089e71382 0x1ae441488171056 0xad473e86a5140a 0x330205fd0db0562) (w 0x5ec49c811f07de 0x23d433480ef20ee 0x23ac4b3888100ea 0x20b43ab80bf1216)))) (q (q (q (w 0x1ba43528a050d72 0xac486d83d11cfa 0x2fe1588719056a 0x1522158c1291c59) (w 0x44470142b58d52 0xd8e53980be85f7 0x3bec74590fb1161 0x286c69d891507a2)) (q (w 0x242438c845305ee 0x1ae441089c1002e 0x2fc1b1862510e2 0x5c1d5914a86c7) (w 0xd9600b80bf10fe 0xb543ea85250535 0x134427688070ef6 0x20b43bb8c3b0d3e))) (q (q (w 0x3ca441488171382 0x1ae441089e70ce6 0x24dc097847285ab 0x86435989211972) (w 0xb54189831910be 0x1b547ea8efb117e 0x5c4c1894d0916 0x30c35c88211382)) (q (w 0xd8c05f83650c4a 0x12bc02784a485ab 0x143456185e686c7 0x20a44f388170d32) (w 0x406c33986b91042 0x1894370865d05ee 0xd9638c8e290d4a 0xb521c0ca571115))))) (q (q (w 0x220216ac0bf06ca 0x43ec81188c113ae 0x248c45186671ffa 0x39f474b86e11326) (w 0x114c50d871905ee 0xb544c08e290d4a 0x234205fc0bf002e 0x46c3e942d59ed6)) (q (w 0x4b4235855c86cb 0x118c57f8268825b 0x88e79a822284d3 0x2482020c64b0081) (w 0x2fc359887f1e22 0x38d802e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19949194611137382822494212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,139096341880919),(16,99143871166977702927867974),(17,10920940888539839766533),(20,515044718053547161499015979150),(23,76473081297118850762317849),(27,7342691439533838475398),(32,9335088446872562770073),(34,900805695502098460),(35,9224389965832772821157),(42,963883583378350223),(46,59847953106111429574983815),(48,9335097463417666338969),(50,14647106643980540108804),(59,9335088428728473034857),(73,1010265461440143036156815343645),(74,9334863232799689334808),(75,1482899),(79,1491011),(80,9408979010353990385694),(86,389300641935232441916208542080267184160785),(87,9372085527155850346583),(93,57430433512784046031290503),(95,1139537160837210199),(96,69823804974946434722029711),(97,9445872499601592754263),(103,6493907013966452818001),(108,65894242622850079749456006),(109,1148557009174118559),(114,23690420328),(117,114362699554969),(118,968373436358566035),(126,103915996545052),(129,9150490364359119806584),(132,6936696433977102311557),(133,99517748977817),(146,1130534363857469606),(150,12618036868861837647879),(152,129756533653668),(154,307041169708493860410606764060),(157,126455917781094),(158,212945636025492529259076435972),(177,963870386419859607),(178,16980582631),(179,9371981927318366920809),(182,103370832327901900572442711),(183,12101730702279431495688),(184,4685896380920115945497),(185,421967749017621098016838501415330152333316),(187,846764701547470995),(192,1396163716931985415),(193,9335097463417666347095),(197,1860056472005386327),(203,7748727289405614060789395989651518),(204,38387453524886736060530736),(211,75564874335441879278280851),(213,75565944255605904046964895),(214,837758051981418645),(215,9445872500153832145056),(217,1013409432498028692),(227,14429888665),(236,84628017354219986402648089),(237,32644834489234025563234321),(238,9408970012502665863330),(239,936859236700594312),(241,15089733919008555704326),(245,549711269803552101045015560334),(252,139100570427549),(254,17614238568165740544017971682778382365),(261,900819989153259574),(264,4464580457792821952520),(267,945844991988646020),(273,9445881522747591303255),(277,548888),(281,29319919473846178935914504),(282,16913375373),(283,10921089541962360733732),(291,12101424440460393652249),(292,732948758678933967724783665156),(300,810742502202318980),(304,1139537711398584407),(308,3992298914096982634969626104147750635345854468),(309,10847144907794660253702),(310,1657383493724545097),(321,819750800968704134),(322,60755311652698692363796612),(323,1035923583082487942),(324,1035927981531652230),(326,812120101642940573180854870041),(327,1013428127148531847),(328,900818889641631796),(335,124258304204964),(336,140204444549301),(337,1139533863107633239),(339,1540284404713381913),(344,1860034479557697561),(346,1859780),(347,1806001728584532012),(353,11437445244293988294681),(355,15089828501747556081668),(356,102266259734690),(358,6789217058628868120709),(361,37480611392548597034950684),(362,139099563647028),(363,13577272056596035665965),(364,4464440851152645595156),(376,210015244132399),(377,13208337187765825708079),(378,170427993677839),(379,77380661434348271110660183),(380,13758963860),(381,70125482946452091850399893),(382,128452426897000134244352014),(384,860289795288826018),(399,837766848812695697),(412,837769598330101906),(418,1337629569448542256),(433,1044949476249731207),(434,6678405983749633261592),(448,1143996227424518168),(454,9335088452364751527960),(455,1697914241036107814),(464,1878035133500973082),(469,13490364569),(470,9445881521098660233422),(471,154485075001366),(479,37480611392548597035008028),(481,103915527094429),(483,77075699505508196780597405),(484,1139514621721690274),(485,1139514621251829917),(493,828762948898160788),(503,105015642783906),(505,140200551743650),(510,1153061707440578735),(512,4503148070054836992469201363058833),(513,1148522920622260386),(514,1148557005482623129),(515,6752310067929776644246),(516,9445881510650212442287),(518,1148555357825917087),(519,103366442377268),(521,9408978989464948064416),(542,16980582553),(543,1148518521434742934),(545,887298196832829572),(546,896305396087570564),(547,950348591616016516),(548,124804368744580),(550,178125984538628),(555,1589840493960421398),(567,12027736550504854511622),(569,4685941425712012795926),(578,963883583378350214),(579,1035941177416278150),(580,1035945575865442438),(586,1761481),(590,38386973864500975047540758),(591,62870046294216368882516103),(598,819741999438700567),(604,15053020595190753755202),(607,932334193106534532),(609,1035941177416278159),(610,36391186522030295863961056291794813060),(611,4685936918815528181785),(612,119860593524899),(613,61151141169391590757809836333451255825),(620,129661279064764051601522700),(621,9187518998432269648040),(625,108313439338637),(626,1540300897656692758),(632,12101951378661038481481),(633,1860056470931497033),(634,1724939137671037008),(650,12986944719391476154397),(665,76473708580975357479624729),(668,123159329702032),(669,1144037465621446814),(687,539068416266701126643621672990807071080489),(696,15495837029652341907482),(700,138003609215111),(722,144295676237479092629783422816950273032236),(723,2555846082063747991168796903096350),(730,9408956494009484279928),(742,140204713124028),(744,9150490359409638965264),(754,10330613552982870097937),(777,131407277514926),(779,9187550532977523703905),(790,127557510439076),(796,76470978287233507569860753),(810,65803925514002631188525785215066701853),(811,119988581118654520838250505),(812,11474370266987869290534),(817,77380587624853980283347064),(818,1639378441399271468),(821,1017926228882333860),(822,140754200354985),(823,138554371571884),(826,33551491928950896100589612),(827,13577272069241694453807),(830,1720444883556900943),(832,13503584176538181550126),(837,139654017630414),(838,139654017630382),(839,131407076245678),(840,139654017433774),(841,8523251547150365376647),(846,139103321661535),(861,29319845655344686706098184),(866,12987070831176628568093),(873,1144052860663316666),(881,2150098843603716468584700197396484),(891,4685941425714630213670),(892,9482775003198496850098),(911,1751936540138848260),(912,4685909874125201203225),(913,1769950938648330244),(914,1787965337157812228),(915,1153024871049322663),(916,1878015339741216787),(917,1823994134176776196),(918,1842008532686258180),(919,7748447747163028619411),(920,188574767759422),(921,31435871731111196889497625),(922,16712007833),(923,3547445),(924,554659404659050867546205044872),(925,1008885487811043369),(927,3481873),(928,1751958533056086060),(929,1769972931565568044),(930,14094344349),(936,3449113),(938,3514649),(939,3547417),(941,3350811),(942,3514653),(943,140202162643094),(944,3547423),(947,421971238626495623837783361260723659489286),(948,16040902799),(952,13023869716791220797448),(953,3481897),(955,3547433),(956,14352044320389790793794),(958,1783483730447704105),(960,1819512527466643500),(961,1842030525603495980),(962,14942340130748496445506),(965,136349642825752),(967,18135842811238431282331656),(970,1121496924677243028),(971,2548009),(972,4685936917165052977193),(975,3547447),(976,3252549),(977,9335065910730336518297),(978,13490364563),(979,3252551),(984,14462706768234515324934),(986,756685010740740136),(990,38387195193896963441631249),(991,197370860855390),(992,2941257),(994,900800198816596040),(995,1134987379439861884),(996,14610298737421724516418),(997,1143994578694602878),(998,963850593599782998),(999,819735405523927094),(1000,1035908187637710950),(1001,684627416702812184),(1003,1286291),(1005,3449175),(1009,1008886589873487968),(1010,103366241026201),(1011,1540287703248609302),(1012,810728206269186100),(1017,3514721),(1018,657604719426961424),(1020,115458654150789),(1021,3449191),(1022,3481959),(1025,100616656642183),(1027,37480722203628425615786028),(1030,8523251547150365327510),(1033,3121521),(1034,486428896494166033),(1035,3481969),(1036,124257968619629),(1039,1117012568181407864),(1042,3449209),(1043,968375087236669593),(1047,9150409303414520447096),(1048,238048428613654),(1050,3416445),(1051,210560637919254),(1053,4685959440663499751504),(1054,9335065914579633848480),(1062,9335065921726190911620),(1063,69824827285535),(1067,38387453493361538668937248),(1068,1148541615004549255),(1078,77680273136309051132657800),(1083,1121500773102297223),(1084,8707881124070914588813),(1090,810742502202318997),(1100,122060489285782),(1101,1148555360644874399),(1106,89070240841860),(1115,950363987329343638),(1116,711649014467035166),(1121,1153045214296318112),(1125,17114833069),(1127,1612358492499664937),(1129,100615985537171),(1131,77075810226508334890238102),(1132,140204713017569),(1133,756688860038086696),(1134,815240603264663684),(1136,9335065912380543484049),(1138,572014334193418278),(1140,74960817064825511073480744),(1142,1153061705090981983),(1143,140754468380841),(1144,14942159953224739758086),(1146,1153060605445709972),(1148,140754468380829),(1153,1035926878865449012),(1159,871608923411475771952847912968),(1165,100617462030469),(1171,123709487833238),(1175,1585389670891126816),(1186,77380661434329030999867565),(1187,900803498021822473),(1189,77378189259870929595662481),(1191,9445872477061671829664),(1193,1116972980930379829),(1194,7932928714642126086279),(1196,1116972980930379896),(1198,14093426709),(1200,118211593429015),(1205,99135754491495030840434713),(1212,17613609726801645310645872814238875652),(1218,139105000063133),(1222,123709488029855),(1227,1657385142991847469),(1229,544992735825420310),(1231,9335065911829848146079),(1235,4685968447312595968073),(1236,119860593524870),(1237,2892057),(1239,1720444882952577055),(1240,140202833739936),(1241,28412966809682178847457288),(1242,31133418915280303409061913),(1243,108313439240333),(1244,12618009843414641926169),(1245,103366241173657),(1246,7047444454062500708488),(1247,1148536116574019782),(1248,3383639),(1249,127557309112518),(1250,31133308234815862091358230),(1251,3383607),(1252,154485544902678),(1253,2287643980713353723924),(1254,1720444883153903647),(1255,1396185707164590121),(1256,4058752127205888016406),(1257,210015244574782),(1258,1265559328744988697),(1260,3468379716618840883208),(1261,14631420108),(1262,8080520668986331078804),(1263,2056340),(1264,140754468937876),(1265,846777897163571333),(1266,140754603188460),(1267,3383679),(1268,77380661420840224095264902),(1269,8523224525002107011222),(1270,1013428127551529110),(1271,115462211281029),(1272,1794196),(1273,140204713124076),(1274,8707673920001390084148),(1275,828746454143139973),(1276,141303955292256),(1277,1134995625105686558),(1278,105014904504479),(1279,828749752879464584),(1280,871556941372119783321576857631),(1281,17114833084),(1282,14094344345),(1283,1116981226327769118),(1284,141303955308668),(1285,140754200363177),(1287,101715094208552),(1288,88517128732696),(1289,140754603188412),(1290,17114833077),(1292,29319919505397767626555414),(1293,1794244),(1294,4685936918816468107296),(1295,136904701452472),(1296,140204713124072),(1297,6641503475754548494366),(1298,1153061709118423199),(1299,141295700902008),(1300,77078356174430830591230111),(1301,1153058407294894249),(1302,77378041676876500007567400),(1303,9408668240540568117398),(1304,127556839325832),(1305,1062973770363863209),(1307,6641535013599545688116),(1308,127008023060630),(1309,101712878960664),(1310,391851654179504150),(1312,14094541001),(1313,100617462030484),(1314,170982581846078),(1315,140204712927420),(1316,84122639171612),(1317,102266461036706),(1319,12986944728738600050713),(1320,136902688047273),(1321,1116976830227611700),(1323,1143998427991883828),(1324,12550840489),(1325,1855536379099480096),(1326,262470492037476332793191841836),(1327,103366442524819),(1328,896315842521899142),(1330,140754468946101),(1331,9445881484811152122009),(1332,1761428),(1333,9445872475962495828130),(1334,12101532540045925842952),(1335,855785096552300691),(1336,1396172513025007638),(1338,314466089898014505589134327839),(1339,69521425950599287018160262),(1340,105015844151461),(1341,3416373),(1342,968389382095757447),(1343,13154623635),(1344,1153060606586691772),(1345,7010591510958125162646),(1346,77380661434360919185678456),(1347,963858841211764822),(1349,3383655),(1351,1139532766213980314),(1352,227055460081686),(1353,194070111248406),(1354,3579091736498750619670),(1355,101166009729078),(1356,1121499673590669445),(1357,4685909891720205828118),(1358,8191075032088595030158),(1359,227052842434582),(1360,124258908332187),(1361,13154689157),(1362,119989097659022580941733892),(1363,14094508180),(1364,106389051217826614903808017),(1365,1396185707164459033),(1366,14899929238),(1367,14094344325),(1368,138548666081304),(1369,1720525),(1370,345764107516461582118808967110381446242440),(1371,5152286701149998147341654684778638),(1372,1153045213423902880),(1373,127558517072036),(1374,1605779),(1375,8560081976655523029127),(1376,28412966733120985584869401),(1378,1761485),(1379,138550679355445),(1380,138550545940504),(1381,129757943185445),(1382,936859236700397701),(1383,210562785665094),(1384,227055460081734),(1385,3449161),(1386,2892105),(1387,257520848017045989606123896840),(1388,257520848090832965900962103304),(1389,1153061709319880926),(1390,572008833413857311),(1391,5829855722268025618455),(1392,1153045213155164305),(1393,1135034664614461636),(1394,10330307299411780313096),(1395,1540300898059345990),(1396,9224371956382669463709),(1397,1139538264241840329),(1398,13577348634285529759817),(1399,194072325898302),(1400,1126024165750956215),(1401,3514711),(1402,423386197419933718),(1403,1153045214564843677),(1404,115461676867485035196833886),(1405,5192923326017699232052750914486312),(1406,626461136084909589234153734276),(1407,12618036865012607426579),(1409,1585320401322975264),(1410,9187550532977523703934),(1411,1148555905367113890),(1412,3468379737511575207958),(1413,62870636653085369849487502),(1414,3514697),(1415,257520847316015657863791017992),(1416,103915996954786),(1417,9445561724838622781597),(1420,29319919505384022590332953),(1421,10330613552982870114321),(1422,1261090910939324436),(1423,257520848017045989605989679112),(1424,103366375415977),(1426,12101501001654193168409),(1427,6936818032816711508108),(1429,12101532540045925859396),(1431,4685959440663499751472),(1432,33249445004549917436936224),(1433,13023869734385554604100),(1434,16711950517),(1435,828761849185280148),(1436,3481929),(1437,2695449),(1438,71333560125763489279221905),(1439,109960827248721),(1440,100617461899397),(1441,123709756727494),(1442,756683907134595081),(1443,29319845686869884097691656),(1444,1121500773102297238),(1445,1139538264241578148),(1446,93695551328666361425813529),(1447,136904768413877),(1449,1337586683192983560),(1450,10330424401798990340103),(1451,7010609525906457485457),(1452,1153061709319880894),(1453,1121513967375269942),(1454,950363987329343654),(1455,10330505461644010881029),(1456,4685959440662895386665),(1457,127558516768901),(1458,16712007861),(1459,10330505466592283009046),(1460,10330415389651463372805),(1461,1265541734411264025),(1462,9150292207624044707960),(1463,257515709381291294091886379016),(1464,7379409246058533036055),(1465,16712007863),(1468,1013428127618302111),(1469,9371909852130196578344),(1472,139654889193525),(1473,9482770505096359821365),(1474,1044959372122824868),(1475,127558517104804),(1476,1212485),(1477,1013428127551512736),(1478,968389381894627481),(1479,13614165527149926465544),(1480,8560226109437798293637),(1481,14430011540),(1482,1337586683192967176),(1483,10920801280799883444249),(1486,77378263046846124922241169),(1487,77380661141591754940874897),(1488,12101532526851584565256),(1489,9408771818932743168154),(1491,210015244574814),(1492,4685968447862754492454),(1493,3137895),(1494,16711950520),(1495,136904701427878),(1496,963857191877664901),(1497,6936754982421794029713),(1498,631419243840446821342454792354),(1499,77380070854788595892617360),(1500,1013428127752904902),(1501,118210789040275),(1502,14430027926),(1503,9150553435095270719608),(1504,77077322882042025806602388),(1505,905323041642455173),(1506,9187307307807158878372),(1507,103915996954748),(1508,2109568691251538281200733216997384),(1509,16711753912),(1510,896317493198864519),(1511,139654017376430),(1512,6936754985170774499476),(1513,1071984270166646959),(1514,569517405582540486678446145689),(1515,569516195697485668369336287366),(1516,21104029996760417319555382555177254953),(1517,6789217068524942598277),(1518,1720444882482815007),(1519,77378041681410892001181853),(1520,100617461989529),(1521,1153045213423935648),(1522,14430052500),(1523,101167217795225),(1524,1153045214363574432),(1525,9933234309),(1526,16711999672),(1527,846777897163571353),(1528,9445561728687987351712),(1529,9445561727587401851025),(1530,9445579743635178774673),(1531,846764701413154949),(1532,1044962122310148135),(1533,8523251547150365376687),(1534,4464580488032411901977),(1535,614065413200864268933652717599),(1536,1697904892435685401),(1537,75564874335441879278280861),(1538,1148519072331612326),(1540,1013411081497002132),(1541,1044962122310688903),(1543,4848070369274782622717381442863238),(1544,130857387475110),(1545,1044959369370869893),(1546,1022420481855627428),(1547,1585320401456832529),(1548,77380587570814634790650024),(1549,1022418282630906004),(1550,9445881521095975510191),(1552,1067447680156934276),(1553,1148541614467629206),(1554,99135754491495030840434705),(1555,8523224525002509566087),(1557,108202919607636519171989542),(1558,1589827299619561545),(1559,4219238902654275056262650025615400),(1560,828761849185075333),(1562,77380661434325732129390767),(1563,828762948898250902),(1564,38386604753960420403027993),(1565,13577375661930608123952),(1566,9445561728687785902230),(1567,77078171409751417705103480),(1568,6936718953624775065733),(1570,1153060605445644453),(1572,140200014946454),(1574,1134986279256465449),(1575,6494006103054195196039),(1576,900799095143538729),(1578,102266460979345),(1579,139100905914530),(1580,6641539505101927538740),(1581,14647012062339038109700),(1582,10330568524683177787400),(1583,828762947891486873),(1584,140754468806875),(1585,9408979024652541608056),(1586,138004548583588),(1588,633902377326244210292368334998),(1589,7896021713497137275014),(1590,13208440771110232317993),(1593,139104060145843),(1594,10330361346456203501573),(1595,8523395679379461947524),(1596,140752589545632),(1597,1139531116677685405),(1598,3023129),(1599,1116994974048518160),(1601,4685909895569302077472),(1602,828762948696793238),(1603,968375087236792479),(1604,118209782390943),(1605,12987079838376621506589),(1606,17114800329),(1607,105011816611870),(1608,103366375415972),(1613,140204712845471),(1614,14429888669),(1615,127008492937417),(1616,1612358492567167014),(1617,13208337187766832390185),(1618,14093884489946423025695),(1619,16711950489),(1620,7674777890300112208007),(1621,9150589481488032718968),(1622,1540282755445891091),(1624,84628386433217748785111057),(1626,62871559003799854209179781),(1627,140204712902846),(1630,53199119357155448965939336),(1632,104465887043734),(1634,88521222373392),(1635,1396149973036556313),(1638,5030552625516973389041000359534712),(1639,9150553421901131186296),(1640,13490094227),(1641,13024369627894126944264),(1642,103366375415956),(1643,9445881522747390484639),(1644,14899929111),(1645,9298127387684947132540),(1646,1044959372391325892),(1647,139100503318676),(1648,18858582120),(1649,1697874653382623240),(1650,9298163434072474353694),(1651,197366028484630),(1652,9150485859658302169097),(1653,139100503318692),(1654,9445881487010645278889),(1655,168797668150216573936684183442075429158916),(1656,945865335302799494),(1657,1153060604975808660),(1659,69277554925620),(1660,4464580457792821968904),(1661,19932323944),(1662,4464580462741496823816),(1663,99135754491495030974652441),(1664,1585320400316006429),(1665,544988887534608416),(1666,77380587363624858380664977),(1667,99135754568056224505602065),(1668,14428971029),(1669,9297974246605583335548),(1670,4464580457792821968916),(1671,10367538570177045381128),(1672,257506036793989630105254789128),(1673,257506036793989633953746812936),(1674,3088713),(1675,118210654806173),(1676,8191322758106854899847),(1677,118210788319255),(1678,1396146123605008409),(1679,65894390187793823386845316),(1680,1589788262325731336),(1681,981902380337037398),(1682,257520848090887012944982867976),(1683,257520848090832965900827885576),(1684,74961592138865116760277112),(1686,968389382095954055),(1687,122060220711062),(1688,10921224649951181832200),(1689,4360975585633199974114557438402568),(1690,9335115446478148223133),(1691,74961333834901890245099640),(1692,257515709381282286892631638024),(1693,140754468503740),(1694,1153061708313116831),(1695,12282405021),(1696,31435871654534059164729352),(1697,89464348038150891455676424),(1698,2287643980713353723912),(1699,1117012568180719693),(1700,115460801101876),(1702,1400689309610598431),(1703,9372080983420290474079),(1704,24093073512),(1705,122408425186410819356295234),(1706,119688342092277903713206338),(1708,1761301),(1709,8191322758109539254407),(1710,122060220588185),(1711,257506036793998641153001570312),(1712,1008921229187940551),(1713,137454121869490),(1715,1130504673687797908),(1716,999917328869679127),(1717,1265564827913945120),(1718,29319919473846178935898120),(1719,1040449725516660871),(1721,828761848245624980),(1722,77378631981727593072410640),(1723,101167217795100),(1724,118210990350469),(1725,70126220951332925597876358),(1726,115461875736723),(1727,136904701313193),(1728,9445881522747927675086),(1729,139654017433777),(1730,4685968444013859799072),(1731,7564011834922329342097),(1733,1720444884026662999),(1734,1139547610023387289),(1735,53198639737299335484866695),(1736,7895918079571503816727),(1737,17181909173),(1738,11474343210751126437896),(1739,16980582584),(1740,139654017458350),(1741,10330505461644010897415),(1742,846776247694688413),(1743,1153045214564835529),(1744,7674638256168252850309),(1745,12986944721041146249247),(1746,139104932921569),(1747,255044061059611529606949158920),(1748,140202431144134),(1749,140204444541135),(1750,1076488417469587590),(1751,981886983952621719),(1753,12986944728737324933137),(1754,130306222104724),(1755,828762947890700311),(1756,9445746397715132653728),(1757,9445746389468392456351),(1758,70126220771181243250581640),(1759,139104932864184),(1760,140204444491960),(1761,1035950524204638342),(1762,7416419879479216906373),(1763,76472859954220312709824660),(1764,6198822165229935296552),(1765,55616491349509745386070151),(1766,6789217058628868055173),(1767,1035941177416278153),(1768,17114800312),(1769,6789226075723727536263),(1770,3579091739247999451158),(1771,10330568516987066195975),(1773,1013411081496985736),(1774,2576128490155799620174094440783916),(1776,63778253305456582278062212),(1777,1035950523265114246),(1778,8486470663288422318214),(1779,1396163716931960851),(1780,6789122482486937452679),(1781,828749752879423623),(1782,1720444883556876350),(1783,33249297399069380650074144),(1784,828750302635262087),(1785,9482477735381621178503),(1786,2515281262251981717995589676318748),(1787,1135026966690889852),(1788,139104999669933),(1789,14698446996),(1791,55616491367525793297211525),(1792,129757943226564),(1793,8560239617486827618436),(1794,111230362923486585471762501),(1795,1646740),(1796,815243901531111464),(1797,16845930644),(1798,62870636553997930703454343),(1799,12618036868861838041110),(1800,69520245219352135872135336),(1801,17114833053),(1802,470472832268456841484048564264),(1803,136905171460193),(1805,140754200355000),(1806,8707908162161353261224),(1807,1761476),(1808,633902377326298265033976938658),(1809,57430913245237297223557265),(1810,53198824209243672341971077),(1811,1148555360644874430),(1812,1720521),(1813,12101532526851450413073),(1814,227054990180374),(1815,9445881505702812721327),(1816,140204713033911),(1817,31435871731116695655464968),(1819,188574767833182),(1820,4685968447862754230310),(1821,118210789040263),(1823,84628386433217747979804692),(1824,14430085321),(1825,137454457340082),(1826,136904298971296),(1827,1720453),(1829,12986944727638283100185),(1830,140204444549345),(1831,7268863942938726662278),(1832,25233924169),(1834,945857088965550214),(1835,122060489285767),(1836,1720444883556900951),(1837,13490135187),(1838,76775608134141813517041800),(1839,115461603062463551966527540),(1841,1585336894332592145),(1842,3579082729297818148893),(1843,7416419880578728534151),(1844,13490167941),(1845,981897982155882520),(1846,1585320401456799761),(1847,1139548704904274066),(1848,1013423729102028959),(1849,17181909223),(1850,68009715161149554038136982),(1852,99516138307731),(1854,139104999973045),(1855,16711614633),(1856,77378004751891748539801745),(1857,12101681149487780249668),(1858,13909313446075121041416),(1859,9445881514501254799550),(1860,67103316034428948330987652),(1861,9445872496305608491160),(1862,12986944728737324982289),(1863,981897982156275784),(1864,1013429776953188487),(1865,140754468831389),(1866,76473302829214214172934296),(1867,140754468946077),(1868,103366241099924),(1869,14429692057),(1870,574474002033395901436303573126),(1871,140754603188397),(1873,14899929286),(1874,1761413),(1875,122060220809351),(1876,1253509),(1877,9445746397715132317841),(1878,140754199969961),(1879,17181909161),(1880,17181909193),(1881,118211594543254),(1882,28412966809682178847457300),(1884,999917328669073543),(1885,1121499673456427156),(1886,257515709381291294091886362632),(1887,17181909145),(1889,1148557009912316094),(1890,140754200355017),(1891,9445872513896787853474),(1892,14899929223),(1893,118211594215559),(1894,140754468610253),(1895,8523395679382683246727),(1896,140204444541153),(1897,8744680027829260558468),(1898,17114800359),(1899,10330505461644010897425),(1901,16980582583),(1902,123615875086324775648419849),(1903,10330415389101976133654),(1904,76776124264632270153220120),(1905,3800421132487614603286),(1906,140754199945369),(1907,14905446626656480772125),(1908,138554371571901),(1909,140752589553817),(1910,9335097460668887367848),(1911,1540300898059345942),(1912,1855536379099578448),(1913,1144031963700273247),(1914,170982581788734),(1916,170437120548886),(1918,1337629569448730662),(1919,1540300897387995167),(1920,138553498476640),(1921,136354475253856),(1922,67103020661321796974485639),(1923,140754199961781),(1924,139100503318697),(1925,950360688592978068),(1926,31435650392701960785756168),(1927,20871848040),(1928,12148088985),(1929,631424987086559104494945886260),(1930,12618586370693439086614),(1931,38386604645860834803892244),(1934,1139538264241643693),(1935,10330505459994743455761),(1936,7464233776522854857858349510787138),(1937,101167217844371),(1938,544992733207773206),(1939,122060220211335),(1940,1720444884026613847),(1942,1013429776952729733),(1943,17181909175),(1944,15235317908),(1945,1585320401457225760),(1947,9298059812248247607377),(1948,314470019275885660304069607472),(1949,13577299091390355546160),(1950,1008926177124515936),(1951,262470492037476332790507159556),(1952,4464607518978239553577),(1953,122060220588179),(1954,1860056471602651158),(1955,1067448230181314708),(1957,8560329705974398263431),(1958,119687567288493311217205314),(1961,114362699792517),(1962,7268863929742976516229),(1963,4706048928651060985213798170566822),(1964,123625283051928447866822660),(1965,1071984270166999175),(1967,1396172513494884393),(1968,10330316306611169271816),(1969,1035949974515990728),(1970,37782953658532082238308398),(1971,1148555360645005502),(1972,99517749035161),(1973,139100369002659),(1974,1860034478551121945),(1975,89464347790445215167488017),(1977,129757540024453),(1978,1540282755446136851),(1979,2109586024527819312467904303407112),(1980,968375085223272584),(1981,9335065912379603959967),(1982,12987079838376689066057),(1983,1860043277261791305),(1984,140754199961753),(1985,89464347903039054343864345),(1986,1035941177416278183),(1987,1139523419156750481),(1988,227057674805342),(1989,4685936918816468049952),(1990,4685936918815998287904),(1991,1265568125979009046),(1992,101165607100566),(1994,572013783833829449),(1995,6789122479188201316487),(1997,12986944728737794744349),(1999,58491711386937065727840588273484505108),(2000,1585320401457348681),(2001,8191322758105713942663),(2003,10330415394599735599109),(2005,315820256148460409418912161102249963167880),(2006,89464347790445215033270289),(2007,76169005104756330701701150),(2008,88521222914078),(2009,57430876234641815261855886),(2010,684616420914790424),(2011,9297974247153996890166),(2012,8560329705973257527431),(2014,828762948696899734),(2015,59847953106113079178043527),(2016,9445579743636588060825),(2017,1139534963693428900),(2018,5608476799325899751448),(2019,1720444882952626235),(2021,815247201072783484),(2023,846776246755074196),(2024,31435871731111196889522201),(2025,140204712902839),(2026,141304223744096),(2027,104465954168995),(2028,11363433064927097757716),(2029,1153061709118423223),(2031,108202919607636518030991401),(2032,6936804533563708219540),(2033,8264880003536931700788),(2034,126457259958377),(2036,9335097460668887269529),(2037,77077544409605747076489340),(2038,9297875169613139968124),(2039,855787295642746929),(2040,981897982156111924),(2041,7010591510957521100935),(2044,1139537711465832610),(2045,9298172442926567202940),(2047,1153061708313157854),(2048,88521356574736),(2049,1148522921024987298),(2050,31435871731112846156963865),(2052,828750302635261975),(2054,9297834622371274080308),(2055,981897982156013608),(2058,436899747228540953),(2059,53199193144132843315757192),(2060,10330568523584068886553),(2063,6715339975152680247319),(2065,140752589545625),(2067,1040455772629491847),(2068,140200014946327),(2069,71637415024765417651994760),(2070,15237582615368918556697),(2071,9298172442926566744188),(2072,9150598490336890331256),(2073,14631420101),(2074,6641507992001781465140),(2075,8264956577926615924790),(2076,100617461981308),(2077,6789194545579406163977),(2078,905323042246508680),(2080,9445872479811457532064),(2081,8264965591174996852832),(2082,210015244238895),(2083,1153061709319626914),(2084,99135754550044025355288644),(2085,9150409306713055330424),(2086,9371990951566763212966),(2087,9150296695278269636637),(2088,828762948898046100),(2089,14130701413602044723238),(2090,235304012013662),(2091,6641530511650326749316),(2092,1139538264241578153),(2093,9150301217023463555192),(2094,202865734369302),(2095,9150598493085333971064),(2096,9408956492908697215096),(2097,77380403053828802759696504),(2098,614081130122143145027645145104),(2099,136351656099893),(2100,4685941416917530648584),(2101,1153060604506030237),(2102,7010609525906457469073),(2104,9298203972521199763620),(2105,17114603679),(2106,3800466176182080241686),(2107,84628017435285879810891796),(2108,139104932921528),(2110,74962182511230070920511590),(2111,62569327476838052316414088),(2112,1153045214564819145),(2114,60150848751903525773131908),(2115,170435509936150),(2116,9297983259302731743356),(2117,572013784035156041),(2118,1585320401322582033),(2119,8781695141208057848015),(2120,77078356169914583492591688),(2121,6789226075724599992467),(2123,1144051210187161672),(2124,140754468806844),(2125,544987237797404694),(2126,139104932864183),(2127,65894242622850078675615876),(2128,67103020796430335752716433),(2129,9335169516062693638264),(2130,76473708499910564120289311),(2132,9372067512758616572001),(2133,1153060609539711164),(2136,126457259827241),(2137,140204712648866),(2138,1153061709319626942),(2139,235311528403038),(2140,3579091711206292094993),(2142,77380587336600511837364369),(2143,136901613240372),(2144,70125335395027397794472072),(2145,126457260343401),(2146,131407076245671),(2149,851279296895164548),(2151,140204712976546),(2152,1148557009845280888),(2153,3800421132487614603289),(2154,2576140874392338483305826174320684),(2156,1044959371854258309),(2157,109962438058089),(2160,1148557008704086178),(2164,76775312959219435050483878),(2166,1153022121666142361),(2167,1044962119425335471),(2168,6789226075725002752162),(2169,8486204919017993150497),(2171,734172511369699361),(2172,9445881522747927412910),(2174,1794249),(2175,515044718533180521813973803150),(2176,213310356627460),(2178,7379517332449589927959),(2180,29319919442325929816432660),(2182,1265559328208117785),(2183,3023159),(2184,59546533366499309020938384),(2185,1008898683628757088),(2187,92369916469353),(2188,1153045214363123871),(2192,3468379716618840883220),(2193,3468379716618840866835),(2197,1013431975841890449),(2198,1153061709319626935),(2199,15571107973),(2200,9335173996566737764404),(2201,1589788262325731348),(2202,29319919473846178935914516),(2203,29319661219429147404869652),(2204,140754468544700),(2205,68009715161141307633746065),(2206,139650057355385),(2207,178127125389316),(2208,15503794340),(2209,512564606734553706001419346056),(2210,139103389196452),(2211,7748443244663047078020),(2213,123157382897760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2544196 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f5411183811dc1 0x237c3d14381802e 0x1a747ca4399923a 0xe3435983810732) (w 0x1062a980bf0082 0xa7a1c0c71911dd 0x21ca1ccce290d52 0x1acc1c680410702)) (q (w 0x96c81d4041817e 0x118c3ab873318ba 0xa7c35c8965105a 0x292c74c8c1501de) (w 0x29641e883871fc6 0x1b54359892104a2 0xe36312801711ce 0xe6642682530731))) (q (q (w 0x3f5411183811259 0x104359838d002e 0x267c62c43e7817e 0xb541c089171f2a) (w 0x1acc1c6846317fa 0xe041cc891c8853 0x5ac35983e70852 0xf9e05f8041071a)) (q (w 0xf9c7f280770731 0x2fc020838d02d6 0x26041c0813a8083 0x10605f80170082) (w 0x4a403bc1f702f9 0xd434987e2817f 0x40dc19683f706e6 0x41c19d89371fc6)))) (q (q (q (w 0xc647d6413ba06e 0x142428281ee871b 0x6c412d83e10c42 0xcc4197835d06b6) (w 0x16c24243998d56 0x39aa1f3c6190c36 0x31145354429a04e 0x2d7c39543c98792)) (q (w 0x36d4373444191e2 0x26ec1a986a70d5a 0xd42236c3d10712 0x1ab4373848f8bfa) (w 0xf442a585510d4a 0x41dc09d44b18546 0x7dc41688bf0eae 0x21fc45082d91ca2))) (q (q (w 0x12c407781130232 0xa8c48480410daa 0x452a09dc01712ca 0x5c47380411ff2) (w 0x1c3417b413b8276 0xa8e0208017015e 0x23d217bc11308d9 0x1c6409d82a307a2)) (q (w 0x10a43e9446d8276 0x20b43ab90770853 0x19a416486b915f6 0x1b2c36490db0cce) (w 0x1c641e88e7d0dd2 0x11b407781070236 0x4ec15182f70be6 0x1d5c83b44b18082))))) (q (q (q (q (w 0x1c64679882d01de 0x445c466886f0d72 0xa8c17b84b10472 0xfd41e444b18276) (w 0xcb467583731c2a 0x27f405d43c991fe 0x4a41b988b50f9e 0x7d40bd883d023e)) (q (w 0xb2421482d900ea 0x1b2473786670cd2 0xf4473e86e90d96 0x1ae441687570be6) (w 0x1c6407783c90c6e 0x11b4083811b0232 0x10409d82a305ee 0x40e446a40bb8962))) (q (q (w 0xa8c36a84b10176 0x409c53540bb8276 0x199c33487c51d1e 0x1ba436481070236) (w 0x1c641e88e7d11ea 0x17cc15180bb11be 0x3dca05dc13b0082 0x1c3411142a384ae)) (q (w 0x4ec0208017015e 0xf140488dbc815f 0x17c441e8ecd0a6e 0x2ec1c080ae8447) (w 0x3fa413040af8276 0x10431e81830be6 0x60c03040bb815e 0x18605780410c7a)))) (q (q (q (w 0x302c79e847b2181 0x11c2a0853f088e 0x20b43bb838d10be 0x444c43f86db0d72) (w 0x8e400b80c31212 0x17fc57581830482 0x95c2f9863d08a6 0x10405791410176)) (q (w 0x11ec252401780c2 0x286c08384471d22 0x95c00b8e071c52 0x114c31e82390176) (w 0x5e02080af2282 0x1fac4e08a8b04d1 0x2b642f0806300d6 0x1d043c3404188c6))) (q (q (w 0x2be08f8b6e80c3 0x98205dc72d0125 0xf9437940c3887a 0x60e08d8c308277) (w 0x27da134cf8506dd 0x22dc2b142f7811a 0xf2638d8f2e8703 0x1522214d0331c3d)) (q (w 0x16a4214446da066 0xdfc64244b18b5e 0x12d61bf8bca8967 0x244a25bc25d12f1) (w 0xbec2a444d18d6a 0x16dc89542fb8aa2 0x13ae31a8f3a89ab 0x121a276c14f06e1)))))) (q (q (q (q (q (w 0x13be2b185650b86 0x186c30c805b0505 0x12f426085368a33 0x179c28dc53f1c52) (w 0x6b2292c5eb0436 0x14fc2a5857d074a 0x17ac36486e50d92 0x35a424c41ad8a4a)) (q (w 0x20ac3ab8b0d02fa 0x1acc48f43a5905a 0x15561bd8a828a4b 0x155e11e823f0d5d) (w 0x1c642adc5a90359 0x247c359897a8b13 0x16ac7ed458d94ca 0x172e6df897a8b3f))) (q (q (w 0x1624532891f0d66 0x229a2ecc7190d92 0x4a478b46079b7e 0x196e6df88c48ca7) (w 0x24a2349cdbf110d 0x168c3498ac12262 0xd542ea86070cb6 0x7d438c86c914ca)) (q (w 0x181e2ec822d043a 0x5c3038dbf1345 0x1c64364859f0bb2 0x167c21286e48b3f) (w 0x14922cfc7190d92 0xdfc2c645d994ca 0x16362c487190d92 0x162438c86c90bb1)))) (q (q (q (w 0x16262c4858d0b96 0x162c4948bff1189 0x29942f58f2f2232 0x1b2438c85890b3e) (w 0x3a0462b458d82d6 0x17c447988870a36 0x1b941ea859f1e5e 0x146e2c686c90e32)) (q (w 0x163638c8663110d 0x3a5c2c480170a35 0x10d228dc7190d92 0xdcc1e8825507de) (w 0x31e474a458999d6 0x146c2c48e970dc2 0xdfc327459f8e32 0x315c36e8bf11832))) (q (q (w 0x162435386a3129e 0x172e3528e290e32 0x10dc43183130f79 0x268c4b683ef1a0a) (w 0x42ac3348887131e 0x5c71485cb0dd2 0x162413086c70d4a 0x23ca2c4c59f0e32)) (q (w 0x34ea2cfc017213a 0x33ac1e886e90bfa 0x13fc7a945cb8e32 0x418c42685270bb3) (w 0x369a303c4bb0e32 0x263c303896d00e2 0x1c642e582611d16 0x5c84e88870a36))))) (q (q (q (q (w 0x221c4318129214a 0x175400b909d140e 0x167c2c4822f03ea 0x167e39383688b13) (w 0x9541f784330656 0x33ac19683d10e32 0x1b5481c837311c2 0x14f475291468b97)) (q (w 0x2a0463c84c88c0f 0x387c30383d7044e 0x181e38c801311c6 0x3a2a32dc5af1b3d) (w 0x14f47528d290b5e 0x3d0c744466392f6 0x3a9474585af1d46 0x149433146938a7a))) (q (q (w 0x1c6428d8693213a 0x162428d85cb0c0e 0x1a4c78485248b97 0x1c6478486630c0e) (w 0x42742e585890a36 0x10545418c568a4b 0x251c482458986f6 0x7dc45d45cb968a)) (q (w 0x16bc6dc4663913a 0x1a560378f608d27 0x26a234ec82711c5 0x1c647338be318f2) (w 0x14941be822d0a36 0x30f40a785d28d47 0x14dc0d78c5721da 0x1c642f58c790be2)))) (q (q (q (w 0x1a8c11684050a36 0x1016292837d11c2 0x163420280170d39 0x14941be8d8d02d6) (w 0x110c70f44058d46 0x4400a84c90a37 0x14da292c5311e5a 0x31e42d485251d9a)) (q (w 0x8b438c8eeb0bd6 0x1a762d78eaa8b1b 0x156c351cbe313b5 0x1c64116858d0d26) (w 0x85c32d80108b1b 0x57a10bc7190ab6 0x132434989ed043a 0x14f410b465b801e))) (q (q (w 0x156c2c684050cb6 0x28b210bce410e32 0x196e47f893f072a 0x28ea349c0751a41) (w 0x11f430c46db9632 0x55422146dd8d06 0x740bc472782ba 0x11ac399473d82fa)) (q (w 0x8bc069446b84ce 0x1d261cb89288e8f 0x69e36583c5034d 0x158225cc57f0971) (w 0x17c23a5c445088e 0x132a292c69d0a4a 0x202433244cb8a42 0x18ec30147638f06))))))) (q (q (q (q (q (q (w 0x1dee1e184348ecb 0x3f823bfc0dd02c1 0x18723c3c3871622 0x3fc23d1c23b047e) (w 0x247a3d5c5c10b76 0x1d467c47ad802e 0x8fc11d86208f67 0x1acc7e588d08f6f)) (q (w 0x1ef615f82390d62 0x155a3eac6b511ed 0x2a5a3efc6c70a7a 0x2400987cf070a) (w 0x4c3e7814f001e 0x2eba3f1c00f0012 0x200615f823b2152 0x2862404c70921f1))) (q (q (w 0x4122405c4630a3a 0x1ac447b482789a6 0x212e4718017107b 0x213611f82390c01) (w 0x53c6ae8de30ac9 0x150c264488f8a7a 0x99c23386108993 0x3afc38b87d49123)) (q (w 0x147436248ad90de 0x22de7b286988d8b 0x4c00488ad12a5 0x13dc24348ad801e) (w 0x23863238aba91ab 0x279c4e98db71c59 0x23441c48be691eb 0x23441e8840e9263)))) (q (q (q (w 0x22b47b488d0927b 0x22b64378239047a 0x1fa24a6c6230c15 0x8e45c3494f8d66) (w 0x2546300866f047e 0x188423e84c915f9 0x8ec00780090026 0x1be435e44c9847e)) (q (w 0x14f411f823d0c2e 0x8fc30b87a3179e 0x7fc3d947a3857e 0x22e44ac87b521b6) (w 0x56c3e9837f06f6 0xdc42768fd7023e 0x3c004823d0026 0x2562276c48b0476))) (q (q (w 0x3c00980091096 0x13b62768fd706fe 0x3c3589039129d 0x1ed24a9c0090026) (w 0x1edc321845d164a 0x37b433888eb0c36 0x1fbc4f38ad30dea 0x1f4c0ff85e10fd6)) (q (w 0x147411f823b0fc6 0xfe447d859b07c2 0x23cc27683f71172 0x3c00487cf12a6) (w 0x200447546438026 0x23cc32188e31f2a 0x23ec45c859b12a6 0x1f3c27683f907ee))))) (q (q (q (q (w 0x13b600780090026 0x20045d78dab0909 0x2f12321c23b001e 0x1fd44668329072a) (w 0x118c40582091fa2 0x190c3e88627115a 0x8e400780090026 0x154c276848b0476)) (q (w 0x8e415d89508477 0x1ac44ac42bb847e 0x4c004823b0deb 0x5c47b47b7801e) (w 0x4c11d89590f6e 0x23ca11dc00f0012 0x190e2a980170c86 0x13b411d812f1159))) (q (q (w 0x23441e78d9c8477 0x1ef468190f70d66 0xc6a3dbc239047a 0x1d4456406180c2) (w 0x192422587b514da 0x197415d86050c46 0x1fbc41a8ad30db2 0xec42c385db0fda)) (q (w 0x24f46bb840f11ee 0x2400988d10716 0x147411f8239001e 0x29a2207c7b711e6) (w 0x8643fa47bd823a 0x22bc1898319086e 0xf8468e8b970e22 0x2e9c7af826311f6)))) (q (q (q (w 0x18ec32487d10f6a 0x3c00480130576 0x197441d87d08fc7 0x280c37488fb1002) (w 0x3c00480130e2e 0x1ddc4f387e28feb 0x29b43e187b90f3e 0x14f403a85490896)) (q (w 0x1fd415d86490f6a 0x8ec3e684ed0a3a 0x23cc00780130012 0x1f5420747e38f6e) (w 0x1f541eb87bc8fab 0x2411d87cd0fc6 0x103c19d800f0026 0x1e8c475440f82d6))) (q (q (w 0x22b420786230c4e 0x8ec3e687b711e6 0x8ee00780130012 0x15840af8dad1a79) (w 0x22b43888aad02d6 0x103e29e800f0026 0x2400987cd0dea 0x13b41aa848b001e)) (q (w 0xaec47b823b0b16 0x1ed480288ac8f47 0x23cc31d86490fa2 0x2400987a3107a) (w 0xaec31184ed001e 0x155c26086d28577 0x13b629e82c51ec6 0x200437a47a38916)))))) (q (q (q (q (q (w 0x23ec2c987cd0f46 0x2400988f70576 0xaee11d858b001e 0xafc2648bcf0ac1) (w 0x8fc11c91450b16 0x164c3e6853d0576 0x4c004823b11f6 0x1acc16a44c9801e)) (q (w 0x2bb432e884d0c9e 0x1adc35c8829102e 0x189c15d851d0916 0x4c26487d10ce6) (w 0xb5647d800f0012 0x1ed44a687c11649 0x1af42b0864908ba 0x19cc16a88f30e2e))) (q (q (w 0x14f426487d1115a 0x4c47d85930f9a 0x8ec2c5800f0012 0xffc40442d58576) (w 0x5c32188af11e6 0xafc3ef88e30b2a 0x190e1f286f08993 0x122c15d84c905a9)) (q (w 0x125446f423b8476 0x256400b87cd0476 0xaee00780130012 0xb5646883891279) (w 0x4c4ac82bb1079 0x238215dc00f0012 0x237c11fc23f0472 0x1b4a11dc2bb0476)))) (q (q (q (w 0x155c16284ed0b52 0x16c420742bb8a7a 0xb1638d86bd1e5e 0xb1415d855b0c0d) (w 0x40143e686c10716 0x22b40b58eaf0f6a 0x3cbc3e887cf0c4e 0x8ec473871b1ce6)) (q (w 0x3c004823f0f8a 0xfac3cc423f8026 0x31e40fa82d88577 0x156c10b90330f8a) (w 0xd443e980ef1c3e 0x3dac5e382d50f6a 0x239c15f8239047a 0x1f3436a833b0476))) (q (q (w 0x2411f8959002e 0x239c38c800f0026 0x8fc4ac883d0476 0x85e00780130012) (w 0x8ee0ad83f706e1 0x8fc4ac8217129d 0x260098009001e 0x146a007c15b0801)) (q (w 0x2445242178012 0x18641848690847b 0x2c4475d423f8c3a 0x21145d342bf865a) (w 0x20dc37942c58f3e 0x103e2d885608803 0xdfc7ed86a706d5 0x77421a44c987f2))))) (q (q (q (q (w 0x35ea0eec7050872 0x191c57144ed8c82 0x18141708bd08a37 0x16bc75345579e8e) (w 0x1b4e2d48ea68c0f 0x11f4357857b0029 0xdcc61840158be6 0x1b346b1457b865a)) (q (w 0xdd413a82a88deb 0x1c2e38581ac8f47 0x12943dbccdd15c5 0x96401684a88f7b) (w 0x2b8c2ff82e509ba 0x312402b8c048f8b 0x1f323e8c32d06e6 0x26a23e9c08500f2))) (q (q (w 0x127a3eac52d1d22 0x17ec2a647e380fa 0x1b0a400c3530feb 0x20ee2a888378bf6) (w 0xe464968a570722 0x20ea426c2511259 0xd0e4d183490686 0x8ca41dcb530535)) (q (w 0x22e60ff88af80ea 0x24b246fd0d312e1 0x1ab440048e18716 0x24f61a688eb8d86) (w 0x268c86990970d85 0x25345f68992929b 0x44224a6c9151346 0x1f2c0778ec90b16)))) (q (q (q (w 0x14f412b8801212e 0x253e52f897f0d86 0x425c28e9137191d 0x1f2c07788771346) (w 0xcb454c86c3069a 0x222c4a7894d1286 0xd0c4708a5f122a 0x268c4968391109a)) (q (w 0xe2c08c893c909b 0x222c42682051156 0x268c49683910686 0xd0c59a898a8687) (w 0x2e021a1c9a3125a 0x1ba45c0439193c2 0xd412c85f905c2 0xcec5c186bd0722))) (q (q (w 0x114c7018e2885c3 0xe4670380350c8e 0x323a426c6b5144d 0xae44c98e11136a) (w 0xd5448a82590c76 0x36541ae48e186fe 0x264c1308b80927b 0x213435e494da1a6)) (q (w 0x253e29e85490bf6 0xcec4a7894d12fd 0x253644589151346 0x152401a86ad11c1) (w 0xcec5b985fb0aa2 0xb8644582e11316 0x14f42a485fb16e5 0x25344a182e112fe)))))))) (q (q (q (q (q (q (q (w 0xe455142e19346 0xe44170897091c3 0x32a170c9a30676 0xf0a4a6c0d509fa) (w 0x10f45c0494f8642 0x254e2de889892a3 0xb864d1895105c1 0x1b024a8c5951015)) (q (w 0x2862152c6bd054a 0xa924afc5910a1e 0xa964d182e1109a 0x14f401c80350a99) (w 0x170c2de846c85c3 0xd0a426c53d155a 0x120c5d742a5854a 0xe5438d8eac8687))) (q (q (w 0x17cc7a5891492f3 0x25c431181670c6e 0x245412987ca82cf 0x59e4b8863702ce) (w 0x18dc48a82512279 0xa9435c849512e2 0x3e7c68d81788f97 0x27f47f74983840a)) (q (w 0x7dc3bb88c90536 0x1f2c16c882d03ea 0x1d4152824111f6 0x22ac0b3849512e2) (w 0x41c1a38349122a 0x3bc12882550232 0x222c89e82a5092a 0x1acc52b4167854a)))) (q (q (q (w 0x15820b3c2a502ce 0x26921a4c6190a0a 0x59c53447cb8d62 0x23ee03a8d4282cf) (w 0x162c4cec0750749 0x26a623e8bb8933f 0x35f20d5c6d10355 0x1f425446d18a82)) (q (w 0x198436c49ad88f6 0x5c3e543bd877a 0x59e152816712fe 0x1132152c2e309c5) (w 0x31e474542e3899a 0x415c38c82270ab6 0x138e29e854b1d4a 0x1d923e5c5a91131))) (q (q (w 0x16f481947658be6 0x275e1e88ee89133 0x1b024fbc5f31609 0x1f2a506c5d513f2) (w 0x150c2a58e4720ae 0x270e32389c2942f 0x11c668f84710015 0x27047b68bf90ab9)) (q (w 0x38144b54a2d825e 0x42fc51687b91022 0x17cc35f8eaf11fa 0x385c338851d0c76) (w 0x161c524854a945b 0x28fe22c8550946b 0x2936298852b1fe1 0x248a52ac39717d9))))) (q (q (q (q (w 0x1c0214cc29904c6 0x50c3f44a57976e 0x3ffc3104a63829a 0x1adc3a48dd094d7) (w 0x98c67388ce8e93 0x2a0e2dd846c94e7 0x24ac3848ec3216a 0x24ac46890b30a7a)) (q (w 0x434c2b98d489513 0x3b0c85a88fd1fe2 0x1d248598eaf10e6 0x234435b89f50cce) (w 0x247c73989230dd6 0x15ce49587091512 0x202c546ceb11239 0x248445981ff0252))) (q (q (w 0x162c7f885ab0b7e 0x199c2018ec3216a 0x3e0443989f51d3e 0x39cc4918573122e) (w 0x234435b8a89123e 0x15ce49587090dd6 0x27d620d84fb0bdd 0x191c22982b51dd9)) (q (w 0xd72544c91d1256 0x2a661318a97858a 0x24723dfc7bf119d 0x391c3f44aa39796) (w 0xe5438b8a2a9583 0x28ae495891d1512 0x422c544cbed1245 0x2b0e5158573125a)))) (q (q (q (w 0x28ac2b9908b1259 0x248c1cb826095db 0x2b0e561892b15da 0x2bb649583951b2d) (w 0x31dc0ac81530e95 0x47c22e8b6e95f7 0x2bf629e8aad0ac2 0x162c457896115b1)) (q (w 0x18d428e896195fa 0x23f429e8a2b00ea 0x2b66561891f15da 0x2b62576c0050239) (w 0x298a56cc895040a 0x2c0629e8a639c8e 0x2b64439843d1255 0x1af42fb8e9295b3))) (q (q (w 0x1c5c29e85490bef 0x2b64561891f1256 0x162c21285ea9587 0x247c6df90ab1f2a) (w 0x1c545158573125a 0x15ce56189211256 0x14f474584e31d65 0x24ac38a85730ab6)) (q (w 0x138e5618921194e 0x138c2b9ce731245 0x24ac56189210e2a 0x17c42d48a4c89c7) (w 0x39cc14c4a2b8bd6 0xa6634f881d0eee 0xc64429822f1455 0x21cc03a871b0532)))))) (q (q (q (q (q (w 0x214a14cc635194e 0x143429085ef045e 0xa6473989029457 0x28ac1ca88fd217e) (w 0x106c72242998e36 0x1c6c2d887050d82 0x434c76889229457 0x22ca561cca710e6)) (q (w 0x162c2d986f707d6 0x247448b82630532 0x1c6c7588f2f175a 0xa6647e89230c52) (w 0x1a942bc8dad081d 0x27d4381440f8b62 0x39346e0840f075a 0x39cc2d8871b1d62))) (q (q (w 0xa62207c71b1456 0x1b0214ccbad072a 0x191c48e90d3217e 0x329c439871b11fa) (w 0x19244918299123e 0x1bdc38d8a0a8def 0x282e85f86be93eb 0x1bdc50590d31519)) (q (w 0x329c43988fd0e36 0x27d414c891f1246 0x1bde358892a8533 0x27d63f589e71cbd) (w 0x18bc59287c10c21 0x176c28689c28c23 0x374449447c193ea 0x2c6c2918d6a9387)))) (q (q (q (w 0x28b44914a0b8412 0x2472515c63521a6 0x1c445158a2d991a 0x21cc1ca88fd1252) (w 0x28ae49490bf072e 0x3ac448e90d30ae5 0x23f485f891f0e22 0x270c1cb8873072a)) (q (w 0x42fc6e845739252 0x23f41ca8dd095b3 0x1d263a48928960b 0x214c58ac1271415) (w 0x162c2e28c551166 0x234438087050d9e 0x15cc20789210e22 0x23f485f874910e6))) (q (q (w 0x2c5e49489c3072a 0x1a9435e86130ac1 0x2c5445946138e06 0x184e309858b0b8a) (w 0x1d5c5b38ec51239 0x136c48e481d903a 0x7fc093881d09d6 0x17142e088b30d1e)) (q (w 0x214c62a86cf0e06 0x2c5c33883030c26 0xe541bf90bf11fa 0x248438888d11386) (w 0x21cc4948573081e 0x3742309c3130e92 0x184e49486130832 0x1d4457858b15f9))))) (q (q (q (q (w 0x49c51686cf8c6a 0x24843a4887303fe 0x1d264948573081e 0x1c443a4851d1519) (w 0x24a42b9840f1242 0x29a23a4c92915b2 0xf0c18781ef039a 0x17141078705086e)) (q (w 0x23443a488b307fe 0x184c49485730e22 0x24720e6c929160a 0x184e58185738c8e) (w 0x49c51147498d7a 0x44cc3a4481d823e 0x1bac40e8a6901de 0x138c2c385530e22))) (q (q (w 0xe5c4398205217e 0x24840e688951386 0x247a207c929081e 0x23f485f840f1586) (w 0x3dba3a4c929072a 0x1d24546481d8632 0x374449089290e22 0x1fdc30947499252)) (q (w 0x152c0778e3f0eae 0x28ac35e8f130d4a 0xe5c85f8873040a 0x247c3a485871ba2) (w 0x1c440e68895081e 0x397a0e6c92909c6 0x15642c98af31086 0x4bc0e6892d0b26)))) (q (q (q (w 0x24a41cb8873217e 0xa5c1ab86f2881f 0x3f7c22e87c08c27 0x136c49189030c52) (w 0x20fc28e87fb123a 0xdfc4fa8e5f0bb6 0x24b485f839511fa 0x24a4207891f039a)) (q (w 0x1d262e1889889b7 0x1f0613187211166 0x3b243e083431245 0x391c08287e91d96) (w 0x225429e8a690a92 0x1d921a1c4e30b0e 0x234457d82e108b6 0x136c2cd88b30b16))) (q (q (w 0x21cc207891f0686 0x42fc1ca88fd072e 0xb860e6892d1252 0x18a43e0ccd913a1) (w 0xb8449182631206 0x247c1a184db0b16 0x42fc47e8873081e 0x7344968395072e)) (q (w 0x162c3e042e19252 0x2a8a1a1c2631752 0x24a41a1891f134e 0x240c0e6892d05c2) (w 0x2a240e6892d0c12 0xe021a1c2e11252 0x166c45983f702b6 0x147436743818b16))))))) (q (q (q (q (q (q (w 0x21cc45981ff1546 0x24a408f814f02b6 0x136e5518928881f 0x1d48848d091a4d) (w 0x177a367c51d03fe 0x24b429e8a3513ea 0x7ec44a45df89c6 0x1b3c4398f910bbe)) (q (w 0xe0420784db0a3a 0x245c0e6892d1252 0x2e9a26dc2e10686 0x1854491890320a6) (w 0x96c361856508ba 0xfdc259836f0d5a 0xe0420784db1166 0x245c17081cd125a))) (q (q (w 0x15ca1a1c9290686 0x2fb44918903134e 0x24b41a1891f0d86 0xd0e49482e1039a) (w 0x24a41a186291511 0x39fc494434385c2 0xb861a188fd05c2 0xd0e31a83170d41)) (q (w 0x252a0b8c59302e1 0x39ca1c0cbdf129e 0xb8449082990e36 0x7360e6892d1252) (w 0x292214cc7ad0ded 0x15d435742e1836a 0x152c06e80e10ac6 0xa42070c5f30a7a)))) (q (q (q (w 0x391c81a4291892a 0x11b43e586d30a96 0xce2207c53d1352 0x38ec35786910582) (w 0x120c2ba87ab0c42 0x12f429e8ecb1d4e 0x17cc29e80e11582 0x21ca259c53d08da)) (q (w 0x147453188fd1172 0x18fc31e88b3123a 0x15841a4858b0b86 0x12cc759847d023e) (w 0x17cc29e840f1242 0x12ce2cd8d02881f 0x136e6d48e57090d 0x1c922b9c15b0ad1))) (q (q (w 0x178a2efc06b00c6 0x1aa428d40e581ca 0x3d8a28dcaa708a6 0x2aa2367c4c10b52) (w 0x170c7f846f78a46 0x12543d647c18b7a 0x138e36a84e31252 0xc8410c80b721fd)) (q (w 0x166c0ff85e08f5b 0x2360468de08fd3 0x124424d804308dd 0x3e106800e8087) (w 0x215a173c2e70155 0x1c9432a446f87d6 0x20fe28e87e88ff7 0x226619a815506d9))))) (q (q (q (q (w 0x73245cc45314fd 0x2474271892b0d62 0x1fe608887f891fb 0x2e4a48bc11117d5) (w 0x3acc541491f88b6 0x252e580853d0ac6 0x24ac2718d031239 0x248445981fb0d62)) (q (w 0x22542c585a90f82 0x152481984591d36 0x240c305494f8a7a 0x354420789230522) (w 0x2c044a7856708ba 0x3acc4a5892d0522 0x103e0e68b010a7a 0x28da0e6c6b70399))) (q (q (w 0x374222460b822e 0x240e7518ec9155a 0x3fc2491c59b149d 0x159c2bc847f15d2) (w 0x20fc45987c102b2 0x29a429e860b11fa 0x1ae441587f3158a 0x24a4148840f10e6)) (q (w 0x345764579839a 0x152401b857c907f 0x15f666c8d0c806f 0xa444398895040a) (w 0x15e40e6892901de 0x1fea47ec40f14d2 0x484271891d00d6 0x1f0435888b31256)))) (q (q (q (w 0x5fc01f88fd0b16 0x15e444a82051a1a 0x20b441587570fe6 0x21cc49289190d72) (w 0x7344948291081e 0xfe5628a6901de 0x4862d485af1fe1 0xa4443981f70af9)) (q (w 0x138e20780ef1252 0x80c4298a4d16f1 0x103c4398d0d03ea 0x2e2a2bcc29101de) (w 0x15f603888530436 0x5fc0fa8a9d03d5 0x27b4281891d0afa 0x1d5c2bc811f0ace))) (q (q (w 0x138c45986b9105a 0x24a4148840f10e6 0x7347f881b501de 0xfc490812114d2) (w 0x103c0da8a17158a 0x182a0f5c03f1242 0x4840f588951d4e 0x29a4562803f1242)) (q (w 0x82476b403f8a7a 0x7ae6aa86548243 0x2c9a148c0b101a1 0x103e1908c550786) (w 0x20b21d6c6cd0759 0x1eaa271c6b91062 0xfc496853d1566 0x3b1c1868ada807f)))))) (q (q (q (q (q (w 0x29a22bcc6c70e06 0x15f629e8e471206 0x1a4201fc8d1007e 0x1c9c51c460b861a) (w 0x18fc82c445588aa 0x5244ff46558be6 0xe8c16d83008e4f 0x308c2a2815e85b7)) (q (w 0x373a180c5b10ac2 0xe8e75985650942 0x3eca250c52f0fc5 0x15161068c5507e2) (w 0x139a2b0c6370d71 0x172c0bd44e790f2 0x21f407b889e8b97 0x39c42d68df68f57))) (q (q (w 0x1f8e3d287c68f83 0xcb41a683670e5d 0x2f4c186837086cf 0x2c1c826472f84fa) (w 0x17cc19685410d5e 0xb0615e82c10026 0xe9c160810706cd 0x17cc2a086af1542)) (q (w 0x41c1a842c1865a 0x95430082e906cf 0xcb42f9827d0592 0x182a3fdc2c10026) (w 0x38c1b886af0dfa 0x1874280832d01ba 0x3762f987fb0c36 0x95430082e906a1)))) (q (q (q (w 0x1cbc0748cf081c7 0x187406e80e30592 0x3400982c10ff6 0x110a009c32d0be6) (w 0x95c06ec60316c6 0x186c30c8281088a 0xb0600480130be6 0x37606e82570479)) (q (w 0x95407185470c05 0x2f3c37e84030d5e 0x187402c872f06e2 0xcb42f980dd0502) (w 0x4e16080090026 0x1d431b8e850ac1 0xb062418fb881c7 0x2f341b683f702c1))) (q (q (w 0xba6196837306d2 0x2d041bb90932109 0xfd45884377865a 0xdcc1748a5f06d2) (w 0x1ac448942e9865a 0xba2357c0170c33 0x4c004861506ee 0x5422c854e8027)) (q (w 0x247c22281551cf2 0x4c241853d14c2 0x241a009c009065a 0x95433540158d5e) (w 0x2c4412a8c9085d3 0x24186837787de 0x4c2f982810c42 0x4c1b983688027))))) (q (q (q (q (w 0x42009c281065a 0x309a30ac6830dea 0x46c2bd466b8296 0x4e04b8013047a) (w 0x26822bdc2551f85 0x40cc2ff46f58d6a 0x244431a896c8dfb 0x3b4c3b2472fa1b6)) (q (w 0x18ec2f990330dfa 0x20c63878f068ff7 0x12fe0808111097d 0x1a721b2c10706c9) (w 0x3dc572469d845e 0x12ec25e85c890a7 0x21ce31d89f68b93 0x8f20a2c1451b95))) (q (q (w 0xd4c12b834d0662 0x212c3ef883c90f3 0x6840f747df87e6 0x20f6386912c83df) (w 0x1c2a1fec71307f9 0xfd42aa470b8b56 0xd9608983648aab 0x422425c37d1f81)) (q (w 0x86c89d4109843e 0x22ce38a89e0912b 0x69a468c7152155 0x150c36941a787e2) (w 0x132638884c88a87 0x1d8a1bbc3f506ed 0x11f41a446518ca2 0xa36317828c8693)))) (q (q (q (w 0x21b2369c00918d1 0x117c4af476386fa 0x23ee31788fa90db 0x38ca207c225081d) (w 0x7fc89b48fd8c4e 0x24762ca8a009233 0x172a267c4cf1be9 0x18d42af45cb82d6)) (q (w 0xe6626083988abf 0x2642265c28b0995 0x244a315c96f0c56 0x18944c849218c66) (w 0x1f063e085e88c4b 0x2bda492c63112dd 0x18dc489492d8e26 0x2e343e7494b92de))) (q (q (w 0x11ba222c445088e 0x1ad44c8446f8b36 0x253e1b990f08f9f 0x1e003800d0139) (w 0x1282087c10f1f9d 0x28c0e944a1814a 0xfec4fe83c312bf 0x270e2d88ea6934f)) (q (w 0x1a624f0c5b30bd5 0x16bc2f449ed8ca2 0x5741b849f58a56 0xf2e1e586e686e3) (w 0xb8e24c82e3092d 0x283224cc6b31255 0x2b146fb49f7872e 0x26441318b9693ff))))))))) (q (q (q (q (q (q (q (q (w 0x244a500ce73189a 0x1c44324a0d9cfe 0x244c1ca8a0c942f 0x1a163428b06941b) (w 0x2392511c70f1d61 0x1e5c1af4a2b84c6 0x27ec4f0435f972e 0x1e5e2ea8127118e)) (q (w 0x280434e86cf13fd 0x1e5c1ae879b0ee6 0x222424590d312fa 0x18242ea89f913ee) (w 0x3ac234eca0d04c6 0x25bc367c5d513f2 0x27e4739469d8d3a 0x1a7634e89910baa))) (q (q (w 0x25043cbc9f91e5d 0x11b24f0c5d50d3a 0x1e5a4fbc11f1d66 0x275c30249ff8baa) (w 0x95c35686a906a2 0x23dc3e38a6113de 0x244a4ebc4530da2 0x12bc312864b1fa2)) (q (w 0x43f47fd84530c12 0x1262312c9e11342 0x13c24484bb13ae 0x27844d086090c4a) (w 0x3c92312c45d12fa 0x188c325891304c6 0x114c87e8ffb094a 0x4bc4f089a10c4a)))) (q (q (q (w 0x292c155462592fa 0x192c52c83870557 0x98c48989d784a2 0x1acc4958f2504b6) (w 0x296415549ef91ee 0x2192155c38704a2 0x9444954a018412 0x4bc806492b8d66)) (q (w 0x94c1594a0d823e 0x121402c8ab6945b 0x2f3c28080c1061a 0x4bc2c98a988183) (w 0x1b342df8702946b 0x2644845896e946f 0x29363388f389493 0x25ba527c6ad1409))) (q (q (w 0x231c2ca80811a06 0x1f1c72d809a94c7 0x30244c4818314c6 0x85411481f5031e) (w 0x63e7888a4f031a 0x23ae21588eb17dd 0x63c4d08ee5031a 0x26844758ee4831f)) (q (w 0x2ce45c48c2491d7 0x252c79b85590fba 0x16544758e0712de 0x8544c48865118e) (w 0x3c44489822d0452 0x2372475c18f023e 0x23dc0eb8c6b17b6 0x23ac6f8818f0aa6))))) (q (q (q (q (w 0x231c6e68fec91bb 0x23ac0c7819311ba 0x237642789a4831f 0x22165538cf11109) (w 0x22142a080dd0931 0x450422985ff05ca 0x12662f988f708f6 0x17fa442c1ff1a19)) (q (w 0x1ef2475c4512056 0x12662f9849908a6 0x24a3decbc71921 0xc392872d1e9a) (w 0x5340a187c69297 0x293e49086b88287 0x71c4be8113031d 0xb4785418f8712))) (q (q (w 0x512016c1130ff2 0xcb41b641458426 0x1f1c02587a294c7 0x116417445558aaa) (w 0x49c5b58b668f47 0x23c40918d0c94ff 0x2a364958aba9513 0x5fa4a2c3d51289)) (q (w 0x38e254cc1791dba 0xe443164a9d84c6 0x4a44a843918a92 0x1a3c58387068c5b) (w 0x2a8e31b8cfe8d1f 0x1474554c5871c95 0xb245838af09567 0x143e28785e09583)))) (q (q (q (w 0x734494803f0531 0x7360478a2c807f 0x308214cc6610685 0x13041d642eb85d6) (w 0x1a7c16880608687 0x140c26140618d32 0x388c19781aa85a3 0x14d427c8f048357)) (q (w 0x1e406980cb09be 0x3fc75d40cb8162 0x137c05540ff8662 0xc2c1d6c9bd01a6) (w 0xb6e58883cd05b6 0xeb615c83210759 0x31e426e870b1a45 0x22f2261c8d90be2))) (q (q (w 0x137e1f083ff169a 0xfa330cb11007d 0x1ad401f43d187a2 0x1ef4083855491b3) (w 0x29645258a431236 0x297c685455591ee 0xe1c47b8b110f0e 0x5c47b89d68f0f)) (q (w 0x15545fe89409237 0x18ac0c788891256 0x264448d896f08c6 0x18fc1554555802e) (w 0xaae00b88f70aaa 0x18ae13c82730f0d 0x96c51e84631322 0x63c444812f0556)))))) (q (q (q (q (q (w 0x18ac155491b802e 0x41c22442ab802e 0x192c54681cd050a 0xc74138891b12de) (w 0xaac2aa8387002e 0x246c81e896e839b 0x23dc0e68787009a 0x7361558555002e)) (q (w 0x250413782750f0d 0x5c1558555039a 0x1d42318d40839b 0x43f47fd84a6850b) (w 0x1fcc16380928557 0x3434108882b00d2 0x26242c982050d72 0xa144b784530556))) (q (q (w 0x34fc454895b1332 0x63c44489131242 0x335407787bd0482 0x16c12d87d1134a) (w 0x1f1c1408991009a 0x2c4452f832d13c6 0x3eba140c37311ee 0xa164a088c72112)) (q (w 0x1f444d282810ca6 0x33544f180ef0f8e 0xdcc47b8b1114be 0x250469f88a9065a) (w 0x266a140c18f1112 0x47c0c182850b46 0xdcc602836f134a 0x3282142c941065a)))) (q (q (q (w 0xaae35c88211516 0x27043f38aa712dd 0xaac50686b91042 0xcec0c187c70a82) (w 0x63c444828504b6 0x25041b9832d01de 0x112610c8e248557 0x2644142827b0555)) (q (w 0xfd41b9832d17f6 0xaae14089211282 0x244c03a87a512dd 0x33f22aac18f1112) (w 0x15543e3462b84b6 0x155422488648aab 0x904315805f00de 0x24840c788891226))) (q (q (w 0xc1e17f830704f6 0xd3a224c1071a15 0xcb413d8449060e 0x2ec43f1430786e6) (w 0xc1c46386531f6e 0x904315807512de 0x9ec1558449069e 0x248414083f5050a)) (q (w 0xdcc0c788891226 0x250469f88a9065a 0x1fd415042818aa6 0xa161b9832d069e) (w 0x26947c68bcb12dd 0xdcc0b08541050a 0x27844c482050aa6 0x34fc454818f1112))))) (q (q (q (q (w 0x60c84442858892 0x30dc13d8991050a 0xcb41b983f517f6 0xddc43b42859342) (w 0x23dc14282bf0892 0xddc1b442859342 0xdcc47b8281050a 0x2e4a140c941065a)) (q (w 0x336c224834f0072 0xe64be832d02ba 0xdb48288ecb0891 0xa044be853d0072) (w 0xe64a08373065a 0x25bc4c4828f118d 0x5e403a820503ee 0x9541a5428182f6))) (q (q (w 0x23dc1fd89fd1622 0x49c0fb89ca850b 0x22241f08285118e 0x3bc08c88a9031e) (w 0x26f401882da850b 0x1a540be886500be 0xf3c1f088f71392 0x7dc0938415178e)) (q (w 0x231c0c7888901fa 0xd341a78b3713fa 0xa3e01c891311ee 0xa3a140c9c90501) (w 0x42142c039050a 0x231c4fe89530f46 0xa0408f81271d66 0x63c44488f701de)))) (q (q (q (w 0x9541a9428f87c2 0x23dc1fd89fd1622 0x1d45f2896e8543 0x49c0fb89c902fa) (w 0xa8615088c68557 0x63c444828f0556 0x3274454428f87c2 0x4bc271428f851e)) (q (w 0x63c444828f12fa 0x331c150428f87c2 0x3c3c1f0818f1112 0x1aac356828f0892) (w 0xe44908913050a 0xcc455787c6850b 0x18f424c428f8d5a 0xaae67d88fa8543))) (q (q (w 0x21944638c55202d 0x23dc0fa820303ee 0x6a474e9032857f 0x49c73c897d118e) (w 0xafc67c811f025e 0x17d415282ab1322 0x153c4b780070bf6 0x60c3e385410f4a)) (q (w 0x3f40c7888906aa 0xd3c12083cf0782 0x2484147834d178e 0x1e22489130072) (w 0x153c2a08183088d 0x1c03a896f08a6 0xa3c0c7888911ee 0x42003c4491226))))))) (q (q (q (q (q (q (w 0xa02147c5430c0e 0x231c077812707d6 0x269475385b30a96 0x244c64e89c31152) (w 0x1c01c818f1112 0xb644b742818a7a 0x1d5c3f98982854b 0x20b4415847908a6)) (q (w 0x81416c86b912de 0x262407781191152 0x222215fc18f1112 0x7aa16dc18f05b2) (w 0x20ac58687f3121e 0x1ddc12443078d72 0xb8c4c887c304c6 0x33942b4845d0906))) (q (q (w 0x1cb43b587af060e 0xb6c07a88f118b6 0x256c4cc833b040a 0x25bc03a853d007a) (w 0x47c4c482bf17ca 0x63c4448123024e 0x1c742418bb485b7 0xaac16482ff1322)) (q (w 0x90412a84350862 0xd4c10786ab065e 0xb6c07e88a9069a 0x1adc47b8127118e) (w 0x222415f8be512de 0x1c7421942db831e 0x120c3108bb51b06 0xb244c8825b204e)))) (q (q (q (w 0x90412a82ab127a 0xd341a986ab065e 0x222403a86b711ee 0x8143d942ab831e) (w 0x25bc16d82ab01fa 0xa044c482bf17ca 0x24840c788891226 0xa0600382850072)) (q (w 0x27ba155c12f0f65 0x814155896f025e 0xa844c842db9312 0xaac4b782db05c7) (w 0x24844898989040a 0xb8a17fc18f1112 0xbfc0c788890c4a 0xb8e01c828112fa))) (q (q (w 0x3d42ce87250abd 0x41dc2ac83e501e2 0x1d5c4e0881706b6 0x20b441088290f3e) (w 0x3fac4d286b920d2 0x4bc4ad8999118e 0x2224869899100ea 0x338405f4499831e)) (q (w 0xb8c4b780750932 0xf4490891305fe 0xe4140897d000e 0xe32003c18f1112) (w 0x315441688650eee 0x222447b84310d72 0x313441d42e3831e 0x7d4112886500de))))) (q (q (q (q (w 0xd4c197824105c6 0x3f44548119069a 0xa044be812f000e 0x63c4448913050a) (w 0x3db2003c0391242 0x25f44c8828184c6 0x1d44b78be50542 0xa142c8211226)) (q (w 0x98c2358de70046 0x25ba011c7770f3e 0x8c4c882a102de 0x20b43ab895b18ba) (w 0xcec142882b161a 0x262448989210d72 0x222401c88a90232 0x112c68b4023831e))) (q (q (w 0x25f45f2896f14da 0x22a408c82850046 0x248435c882b161a 0x63c44480391312) (w 0x2224600897c8047 0x327435c83e1031e 0x17b442c87c682df 0x1a1c18841a5834a)) (q (w 0x294059801104fe 0x132c15188650f8e 0x1ddc35b89130be6 0x205c4158b0d105a) (w 0x5dc49086b91052 0x75411a81d10346 0xbe43e042858232 0xa1416442e39ff6)))) (q (q (q (w 0x132c43280a318aa 0x1adc47b8a731322 0x1ddc0b7812f03aa 0x205c4158b0d105a) (w 0x68449086b91052 0x7440d182e312de 0x32744be884f118e 0x63c44489130072)) (q (w 0x22a401182270232 0x38bc1e341a381fa 0x3240d242858b72 0x21945fb80a518aa) (w 0xb7414288c70d2a 0x68c4d28713086e 0x23dc35c882d0eae 0x89c08c81d503a2))) (q (q (w 0x222464e897d025e 0x22a4011816f031e 0x244c01c892101fa 0x25bc57088648047) (w 0x25f44ec807500de 0x1522064c58b0b62 0x29cc4c8416f9572 0x2fa40b78df71352)) (q (w 0x165404941a38a7a 0x1cb44b78be512fa 0x1d5c3f98b5516ce 0x20ac07780f101ea) (w 0x266435c8d0d105a 0x22240fb812712b6 0x19cc4e841a5831e 0xb8e0938472850b)))))) (q (q (q (q (q (w 0x14f475384490a95 0x290407782a485ff 0xbfc2d48df70a96 0x14f417189911352) (w 0x1c4c4d288dd12fa 0x231c0fb81a51312 0x25ba0d2c18f1112 0x7dc09382a10f66)) (q (w 0x8c0c78889118e 0xa9648980391242 0xaac150c2a112dd 0xb8e49089130557) (w 0x434c4b7862505b5 0x140438242db92fa 0x5bc06483011bee 0x68c5f489a51386))) (q (q (w 0x2224463812706aa 0x1122064c53d031e 0x25bc0b7cbe5057e 0xb6c0648a7f0347) (w 0x7dc152899104c6 0x6940c78889118e 0x244c01c89210046 0x25bc0778be48193)) (q (w 0x22244e48b6702f2 0x22244638127031e 0xb8c4c841a5831e 0x694152c97d05b6) (w 0x231c0fb80c907c2 0x24840c788891226 0x8a064c0230072 0x222401c8921054a)))) (q (q (q (w 0x426a0d2c913031e 0x17b42c582bf825e 0x22244be8df70a62 0x16dc75542e3831e) (w 0x69410188650192 0xbfe0c788890046 0xc061e68327086d 0x126a239c6cd0e05)) (q (w 0x1d5c586907712ba 0x1ae403a882d1056 0x14fc2d685ed0a1a 0x25f406482ff05c6) (w 0x219448980391242 0x222401181a50406 0xf941d042e3831e 0x157c0c0872485ff))) (q (q (w 0x3d40db81bd05fe 0x1d5c40b907701e2 0x20a42d0859d0f3e 0x269415f882d1046) (w 0x266417187130ac2 0x8c489803912b6 0x6940c7888912fa 0x8c16d89910542)) (q (w 0x63c44480391242 0x81415541a59226 0xb6c4c881a51312 0x63c444891312fa) (w 0x69601180391242 0x3d43ab8c5b16cd 0xc1c2b082d9105a 0x3942150c075040a))))) (q (q (q (q (w 0x339428e82ab874a 0x5bc4b780750542 0x256c4cc8989040a 0x14f40eb818f1112) (w 0x1f1c224891e857f 0xafc493815302b2 0x248448980c9034a 0x293a064c0230072)) (q (w 0x63c444806f19c6 0x69648980c903ea 0x219411787b30345 0x7d40c78889034a) (w 0x68e48989210192 0x3cdc1508ce50555 0x8640b7896f128e 0x49c46389fb043a))) (q (q (w 0x256c4cc853d0346 0x3240fa818f1112 0x244c01c89210046 0x8c06481f5054a) (w 0x222448980391242 0x381424d4023831e 0x40b428e87b91022 0x385c70d8671144e)) (q (w 0x3264d0869d1312 0x5be0ff8595115d 0x434c4c886350191 0xe2c489896f00ea) (w 0x8c4d0818f1112 0x28d44d240c98072 0x32450f8dd11322 0xe2c0c788891226)))) (q (q (q (w 0x8c4d0869d1312 0x47c54b40c98072 0x117475185650b16 0x264433982630c22) (w 0x2f2c4d2863b12de 0x25f429e8dd10d86 0xe2c34e89890192 0x222401c80231342)) (q (w 0x12ca011c18f1226 0xe9c164403983fe 0xc9c4fe81ee8193 0x5c4b141a398aa) (w 0x7be080823c834b 0x3732152c14d1add 0x3b9401f4185830a 0x2060408de88557))) (q (q (w 0x20409fc13f0479 0xafe2dd83428103 0xb6608b81050479 0x355216dc6b512dd) (w 0x353455542e398b6 0x37521d0c8bb060f 0xbc417e43a78b0e 0xfa417a867f04ca)) (q (w 0xbd611385ea84cb 0x8f217ecdf10479 0xbdc5ea8d2d066a 0xbde0a7853d1472) (w 0xfa24cc6b3007d 0x134253437386e6 0x164253449b80b6 0x5740aa823c8967)))))))) (q (q (q (q (q (q (w 0x134025836e89c7 0x1686358896e8aab 0x12622d4cd3f007d 0x73400345ad9912) (w 0x5c4ba400792fa 0x17d600b8972839b 0x1a42303cac7007d 0x41c43b246258e22)) (q (w 0x964315c63b0be6 0x1a561c58bec8cff 0x181e73987170c0e 0x7c234ec9e71b15) (w 0x3814536478780b2 0x185c338851d0c6a 0x44ba30bc63b0be6 0x38723d1c63b0be6))) (q (q (w 0x205c30b47af8cde 0xdfc5f646179672 0x27844c446078c0e 0x11ce2d584728f67) (w 0x8f23dec6b50f65 0x19b23e0cbf702ee 0x1d5c58e466d8e22 0x1f8e5b08a5c8f8f)) (q (w 0x1f9e73487d70479 0x16544a1889b1169 0x362a42cc58b0b26 0xfd45fd44f589ea) (w 0x11f42e1856891bb 0x23de03a896088fb 0xfe44a2491b8a3a 0x231c0ff8b669243)))) (q (q (q (w 0x4a40b7492992de 0x24ae35a897c82df 0x397249ec3f71fe5 0x2ebc2768309009a) (w 0x13b62f9860706aa 0x357a1b3c33106cd 0x30c5c0406f80de 0x1a5401f40c38676)) (q (w 0x35ca061c0c30d2b 0xe546bf49458716 0xd2415c862492a7 0x17cc31d88730c56) (w 0x39cc38b853d02ce 0x2362061c0c312fe 0x4644a246258716 0x19b4061462b807e))) (q (q (w 0x4fe09f818c8187 0x1ec2336c2d914d1 0x8640f847238e46 0x14645e784ec8f63) (w 0x18ec2f9860706aa 0x14663418e8689db 0x21ce34184f714d5 0x320a4a2c1fb14e9)) (q (w 0x25762cd83eb03f6 0x25865cf90031739 0x185630a84bd0ff5 0x2b223fdc2b90cfd) (w 0x18ec5b28a5502ca 0x1d965c287649307 0x84c6f582cd027d 0x44e089803e827f))))) (q (q (q (q (w 0x14fc721833f0dcd 0x1c242bc42cd8d92 0x266e0978d90867f 0x14b42938e9101b1) (w 0x14b6005909e81b3 0x123e3568547091d 0x151e83b8b3b12d5 0x2abc08d88e11e15)) (q (w 0x33416e80aa91c3 0x162c75140cd81a6 0x26f633c885685bb 0x1d924e4cd550f92) (w 0x186a3b2c63b0be6 0x9aa060c61d0182 0x46401f426b8256 0x14b6008852c93a3))) (q (q (w 0x360c11f83091ead 0x1d540bd49d78d22 0x2bbc3f449d98f3a 0x14924f7c59b07d6) (w 0x1e7c5554525845e 0x355409d4a0d908a 0x13745c88258943f 0x1ebc70e84510eca)) (q (w 0x3b544a984ed0572 0x19040b286950676 0x1ef434a44518be6 0x1ad434a44ed82ca) (w 0x2ab407382168c83 0x39cc37c86fb1d92 0x14f42f987a31c2e 0x1a444a987fa81cf)))) (q (q (q (w 0x18ec70b834901ce 0xcec29e8ea50be6 0x24ac27681650d2a 0x1852073c69502ca) (w 0xae45d7904d0a02 0x1433f82bd0672 0x3434a833b02ca 0x154c228863b181e)) (q (w 0x181c1aa85f301ce 0x40b42c98a5a842f 0x39c4c186070186 0xd263bc91008673) (w 0x96c1ae86170f35 0x4bc1458075042e 0x11444b789830c0e 0x19043d98e1701ce))) (q (q (w 0xf0c3e0421782ca 0x22a4432868704f2 0x82446389d70182 0x213c1ca81f5040a) (w 0x244c06186eb0672 0x17cc31d8e17042e 0x154c4f080090c0e 0x1ecc28e898301ce)) (q (w 0x594228864112de 0x30e38a81ac8183 0x39e55583eb1de9 0x3620b2c65f1bb9) (w 0x43f471484af0a82 0x3e5448341ad88a6 0x152a10bc58b0b66 0xfa01bc6c9006e)))))) (q (q (q (q (q (w 0x364c01f4339879e 0x13b61c5803e88a3 0x17ac2dc82171229 0x87438d80c11216) (w 0x44645f1900e842f 0x87410b89051b76 0x27a47a942178e36 0x3042d583428c0f)) (q (w 0x1b040738a3a8687 0x30448586b7122a 0x23fc10b88b10e36 0x411c74542178792) (w 0xe5c1c5803f09a2 0x233410b8dc10686 0xf341a542178e36 0xfc4601438b84aa))) (q (q (w 0x37421e7c3cf065e 0xbe428d43f18c4a 0x29a4483908b120a 0x146e060890b0daa) (w 0x245428d811911b1 0x46610b890907e2 0x6340c989171b91 0x22c44288deb11b6)) (q (w 0x7ec10388711476 0x7d408c8893040a 0x46610b89090d6e 0x36142c5857d16f5) (w 0x242446688930b0e 0x2454060890b0ce6 0x241c34e874c8b57 0x185608f815902f2)))) (q (q (q (w 0x21440588545185d 0x2874482850d0a46 0x23344838b7b1f1a 0x85c48480c11216) (w 0x3e2c4824617922a 0x14f42be8a7d0b16 0x19cc46686150c2e 0x21c407780c11216)) (q (w 0x146c08b87b5021a 0x16ac3eb8909122a 0x185610b83f10232 0x14741bf8bcb1209) (w 0x22c418384c711fe 0x146c08688710c2a 0xfc448a81190b56 0x85c48480c11216))) (q (q (w 0xfc65068ca48233 0x10a228dc67308dd 0x30446682bf208e 0xafe08c89130e2e) (w 0x318421485c30af9 0xfc445886bd119a 0x23fc060890b0ce6 0x21c415f89151db6)) (q (w 0x4644898717087a 0x245215fc2171212 0x31844828a212116 0x3044858a1b08a6) (w 0x18562c58b188b57 0x384c2bc8a3b1126 0x242435b88cd1ba2 0xfc76d88ff042e))))) (q (q (q (q (w 0xafc48387171b26 0x224a30bc1191226 0x34ec1eb86c10db6 0x2dec8458905089e) (w 0x16ac8078617122a 0x2424060890b0d6e 0xfc76d88ff042e 0xafc48387171b26)) (q (w 0x2412227c1191226 0x304485908b1d62 0x241c38b82171212 0x16ae08c8913057e) (w 0x4bc07b82051395 0x42d451d889307c2 0x16ac48a8dd11c26 0xfc15f8907089e))) (q (q (w 0x1c5c76d8d9311fe 0x85c48481191226 0x140456d41198d6e 0x15e210bc5c1137e) (w 0xafe29e82171506 0x23343868017120e 0x113e30c81191222 0x244c08c86b11221)) (q (w 0x16ae4f1803e8af3 0x185e0528c4f0f81 0x245408c844f1221 0x186624a8014889f) (w 0xbda312c1191222 0x71c24c42f786fa 0x33bc62d8d9a8c77 0x195c686464181ea)))) (q (q (w 0x23fa320c6410422 0x35542c386410b5a 0x24041028d0101ca 0x22c428e90db121a) (w 0x1fcc41687570072 0x18944828e511056 0x163c2cb81191222 0x16b622786eb16f6)) (q (w 0xbea24cca610931 0x327401f42fb88a6 0x195e5a4803e8c83 0x72e0f981cb03e1) (w 0x136e26085bb09b5 0xfa33fc51d1665 0x20dc78543318662 0x34ac54b0aa2))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,19949194611137382822494212),(3,9298122884637088776313),(4,163),(5,119860593524869),(7,549710363957796167558068674705),(8,119860593524871),(9,15503646901),(10,117659019452456),(11,16979533911),(16,99143871166977702927867974),(17,138550613180540),(20,515044718053547161499015979150),(22,828761847507263621),(23,76473081297118850762317849),(27,76472749431397802812129414),(28,4686017983608351088665),(31,1474612),(32,1159778962777560040827400522064850776775458841),(33,6653437518339196800118881595760708),(34,900805695502098460),(35,9224389965832772821157),(42,963883583378350223),(46,59847953106111429574983815),(48,7464199112992829002547930111213584),(50,14647106643980540108804),(55,257506036793998641153001570321),(59,10330316308810393894920),(64,60755311558117602966560900),(70,7785431311701242953865),(73,1010265461440143036156815343645),(74,9334863232799689334808),(75,1482899),(79,1491011),(80,9408979010353990385694),(86,389300641935232441916208542080267184160785),(87,373889326887302676429458841608),(93,58488181990143065298071515038870454276),(95,10330568511489306730504),(96,2040039),(97,1139547610023706843),(100,1130507421997170850),(101,4543754980432328064379527609065607),(102,515044717463179285298995593348),(103,6493907013966452818001),(108,68010121084113462272213138),(109,1148557009174118559),(110,8560307163233692827782),(112,127008291610771),(113,4464440867097980248089),(114,4464580493531446640672),(115,572013781216124953),(117,114362699554969),(118,968373436358566035),(126,103915996545052),(127,1121499673456222355),(129,9150490364359119806584),(132,846763051877277829),(133,99517748977817),(135,846776246755074181),(137,10268876852),(140,16711483432),(144,10330613570575056158737),(146,1130534363857469606),(150,12618036868861837647879),(152,129756533653668),(154,307041169708493860410606764060),(157,1720444882952609847),(158,212945636025492529259076435972),(159,6789217058079112331409),(161,9298127371192272715900),(162,6789117975588439728263),(177,963870386419859607),(178,21104030004188964360348868416266231852),(179,17047003262),(182,103370832327901900572442711),(183,29319661219451688064376857),(184,4685909891718998056985),(185,421967749017621098016838501415330152333316),(187,846764701547470995),(192,1396163716931985415),(193,101167217918085),(194,6789217054780443140229),(197,1860056472005386327),(199,138550613057660),(203,7748727289405614060789395989651518),(204,38387453524886736060530736),(209,549698878387692532640177594510),(210,1139528366891671624),(211,1139513522008613011),(213,542275168120232788854517784721),(214,1044958822098288776),(215,9445872500153832145056),(217,1013409432498028692),(227,14429888665),(229,67102393467518591308046478),(230,1139537163924217958),(236,84628017354219986402648089),(237,32644834489234025563234321),(238,633902378396380561943664279712),(239,936859236700594312),(241,15089733919008555704326),(245,65803925514002631188444720421774032925),(247,84122639843460),(252,139100570427549),(254,17614238568165740544017971682778382365),(261,900819989153259574),(264,4464580457792821952520),(267,9445881522746920943823),(273,23386847557382483340147797702555330781801264447641),(277,548888),(281,29319919473846178935914504),(282,16913375373),(283,10921089541962360733732),(285,968374537145335967),(286,9798992004),(287,9371990951566763475142),(291,12101424440460393652249),(292,732948758678933967724783665156),(300,810742502202318980),(304,1139537711398584407),(306,128462463042712374295846959),(308,569514685130579030131716055190),(309,727939572737552810368399777815),(310,1657383493724545097),(320,15237474523478155927577),(321,819750800968704134),(322,4685941425712012771350),(323,1035923583082487942),(324,1035927981531652230),(326,99135717629532080812924953),(327,1013428127752880263),(328,62870636594538024132509831),(332,13577366632189015728169),(335,124258304204964),(336,172883549119465925126365042250046454865945),(337,129757540163717),(338,1040449725516685447),(339,1540284404713381913),(341,140754199715892),(344,1860034479557697561),(346,1859780),(347,1806001728584532012),(349,4685936917164583100447),(351,1153061709319692450),(352,8560329705974398378119),(353,11437445244293988294681),(354,170982581788766),(355,15089828501747556081668),(356,102266259734690),(358,9335115477817383887013),(360,126457260597391),(361,37480611392548597034950684),(362,139099160911924),(363,13577272056596035665965),(364,10537312390),(365,138551887462453),(366,14430027871),(368,86321931657268),(369,21103644608692608973194863281422131204),(371,918838238302544004),(372,1017926228882399405),(373,130302598029444),(376,210015244132399),(377,13208337187765825708079),(378,140752589668509),(379,968384433085546649),(380,13758963860),(381,1044945626549518489),(382,6789122479188067106948),(383,15385156547615750807578),(384,9445588749185904279697),(387,572010482681241625),(399,837766848812695697),(408,12013690932),(412,12684861492),(415,1148557009912316066),(417,1153061709051338971),(418,1337629569448542256),(420,32039854985043497856811012),(431,180757986115227590320183255062),(433,1044949476249731207),(434,99515802632216),(435,103366241058963),(440,7932955736241568268423),(441,12416639028),(443,105015642857634),(448,77378041681403195285545105),(453,101167217918125),(454,10920940888539705581585),(455,1697914241036107814),(456,9187523494334980063400),(460,421988520639291051062365391593919444606998),(464,60452120723869234775908377),(465,8597218684474540343433),(466,62644372528673860516952405679890702344),(467,37782510954693657238937622),(469,13490364569),(470,472945991415284149890908749956),(471,154485075001366),(478,1711436584051908637),(479,37480611392548597035008028),(481,103915527094429),(483,77075699505508196780597405),(484,16711950519),(485,9335178530957926088861),(487,1126002723327828125),(488,16980090932),(493,828762948898160788),(499,71939646596776410226475208),(503,105015642783906),(504,4685968444011242053657),(505,140200551743650),(510,140202833731759),(512,572008833883758614),(513,1148522920622260386),(514,16980385975),(515,6752310067929776644246),(516,9445881510650212442287),(518,1148555357825917087),(519,6530877072654526980236),(521,9408978989464948064416),(532,14631493838),(542,16980582553),(543,1148518521434742934),(544,8215069157966257656968425051930630),(545,887298196832829572),(546,64985740238497216365363254),(547,950348591616016516),(548,1135006621899997308),(550,178125984538628),(551,11275321384),(552,17181909044),(554,8523364146487838040226),(555,1589840493960421398),(565,3837386685925652897799),(566,14631452878),(567,38387453493353840409575455),(568,8043748802220925706402),(569,1153061707440677054),(574,8523364151436311257238),(578,963883583378350214),(579,1035941177416278150),(580,1035945575865442438),(583,1067469123385524405),(586,1761481),(588,896305396288897145),(589,936859236566360199),(590,38386973864500975047540758),(591,62870046294216368882516103),(592,61964864567030738534408327),(598,819741999438700567),(600,15101321431),(601,7674750865950549016711),(602,16711753911),(603,2150098843603716459575852614696964),(604,1010196854899879905402200621122),(607,932334193576419462),(609,77380661434348274197987414),(610,36391186522030295863961056291794813060),(611,4685936918815528181785),(612,1148554809076801686),(613,911223011752837723441227702289),(615,307041169708493862060008423452),(616,138549739823144),(618,1013423726350557329),(620,129661279064764051601522700),(621,1148544363515273416),(623,6288178391236631844900708657995801),(625,118209782145156),(626,1540300897656692758),(627,71334962222445873614717096),(629,13577299087540454031401),(630,16711622708),(631,69521167673658756234920070),(632,12101951378661038481481),(633,1860056470931497033),(634,38387453542906633269207120),(647,12986944728737727979552),(650,12986944719391476154397),(652,9445881510652964102334),(653,38387195238936808475852831),(658,1153045214296465553),(662,981900731069595794),(665,76473708580975357479624729),(668,123159329702032),(669,1144037465621446814),(673,123709756727431),(674,53500944979185885357678734),(675,2109586024527819303460705652645908),(682,855785096552194183),(683,8338811121962176454804),(685,1153060607929049303),(687,65804250032556289356926093745115840553),(688,206716306792489),(696,15495837029652341907482),(697,8191322758108935544991),(700,16912810024),(701,1139534963693494445),(702,14899929250),(708,76471531784136808924979350),(710,139103322169497),(719,77378263064862174108598447),(720,138551887863880),(722,144295676237479092629783422816950273032236),(723,2555846082063747991168796903096350),(724,12282208308),(725,846777896961876020),(726,6198542910159751192601),(730,9408956494009484279928),(740,1144037465621446861),(741,84632186827337429963423764),(742,140204713124028),(744,9150490359409638965264),(748,1004417080006090885),(751,14647043593583743614985),(754,10330613552982870097937),(762,1139533865389334624),(763,1153060609539481757),(771,5192928283521213364543607652008069),(773,139654017433791),(776,272377942061635888737165819929),(777,63476640706440619343634452076992585736),(778,67401193503709283850887193),(779,507612242114533903334986981521),(780,110512193871912),(786,13490257960),(789,136900204798004),(790,31133418915280302805082137),(796,76470978287233507569860753),(797,14429659257),(800,14429691956),(801,1720444884026351671),(808,4575283464424686731308),(809,4685864824934183936020),(810,139103724478633),(811,1121500773102043188),(812,11474370266987869290534),(813,9445552686847001804840),(816,103915527094324),(817,7379409283991684259865),(818,1639378441399271468),(821,8523224525002509590663),(822,14429692038),(823,138554371571884),(826,33551491928950896100589612),(827,13577272069241694453807),(830,1720444883556900943),(831,13023869743731403440196),(832,13503584176538181550126),(834,9408970012505484394658),(837,139654017630414),(838,139654017630382),(839,631418941461453996091661189282),(840,139654017433774),(841,13023730101353877544982),(842,136901547171988),(849,9445746395516042289312),(855,92367097618472),(861,29319845655344686706098184),(866,12987070831176158806045),(871,136904298799228),(872,13154820243),(873,77380661294707545067479190),(878,9408884439714182652111),(881,2150098843603716468584700197396484),(890,138555109081141),(891,12986944728738600034321),(894,1062977070576648398),(901,140204712927451),(911,1751936540138848260),(912,4685909874125201203225),(913,252565762797351157964002607108),(914,1787965337157812228),(915,968375085625974920),(916,1878015339741216787),(917,1823994134176776196),(918,1842008532686258180),(919,136352864993385),(920,188574767759422),(921,31435871731111196889497625),(922,16712007833),(923,3547445),(924,554659404659050867546205044872),(925,1008885487811043369),(926,1261025489527685125),(927,3481873),(928,1751958533056086060),(929,1769972931565568044),(930,14094344349),(931,8301971678658546483336),(932,122609976516767),(933,8191322731717166416004),(936,3449113),(938,3514649),(939,3547417),(941,3350811),(942,3514653),(943,140202162643094),(944,3547423),(945,9482450703888252321928),(947,421971238626495623837783361260723659489286),(948,16040902799),(952,13023869716791220797448),(953,3481897),(955,3547433),(957,77378263046842276631543965),(958,1783483730447704105),(959,7895918115861831000198),(960,1819512527466643500),(961,1842030525603495980),(962,14942340130748496445506),(963,67102725648525156399825031),(965,136349642825752),(967,18135842811238431282331656),(970,1121496924677243028),(971,136901479596128),(972,4685936917165052977193),(975,3547447),(976,3252549),(978,13490364563),(979,3252551),(981,7895909108658213396501),(982,62871669742819338093822097),(984,8191210140077483237518),(985,138555176222816),(986,756685010740740136),(987,1135034664614502596),(990,138555175993397),(991,572013783833567273),(992,6936696435076882374790),(994,5111741692610174654446930568216741),(995,1950141653927010324),(996,14610298737421724516418),(997,123709756727446),(998,963850593599782998),(999,138553900974133),(1000,140200014946439),(1001,7895895594564756512854),(1002,1013429776953229513),(1003,1286291),(1005,3449175),(1007,140200551743609),(1009,1416244339703584962412580472470321737958260777),(1010,103366241026201),(1011,13490167942),(1012,12987079838375883300889),(1017,3514721),(1018,128107198849172),(1020,115458989695109),(1022,3481959),(1024,8597128597636841382036),(1025,100616656642183),(1027,37480722203628425615786028),(1028,9408979025202230313134),(1029,31133418946813199529541654),(1030,8523251547150365327510),(1033,3121521),(1034,486428896494166033),(1035,3481969),(1036,124257968619629),(1038,10920940888539839799313),(1039,1117012568181407864),(1042,3449209),(1043,12101532537847171063878),(1047,9150409303414520447096),(1048,1148554809278128309),(1050,3416445),(1053,257506036793989633953746829320),(1054,140204712779959),(1055,810733705035423879),(1061,1153024870982082713),(1062,14429708438),(1063,69824827285535),(1065,10330415388002196004872),(1067,38387453493361538668937248),(1068,75567051024171495647273014),(1078,3579060206902842753046),(1081,77380661335267432793235622),(1083,1121500773102297223),(1084,846777897163325574),(1090,36573843402976072084668436),(1095,8486470657789723353222),(1096,108202919607636518232317959),(1098,8301967182756440096913),(1100,968375087236694163),(1101,1148555360644874399),(1106,89070240841860),(1110,1335320),(1111,240188780329932554224498057238),(1113,139104932864148),(1115,61147023379684830647246023138948366382),(1116,13490167955),(1121,1153045214296318112),(1125,17114833069),(1127,1612358492499664937),(1128,139104932864188),(1129,100615985537171),(1130,1035942826683719814),(1131,77075810226508334890238102),(1134,1040432681274720431),(1135,628933990896997336276363714585),(1136,12349513861),(1138,572014334193418278),(1140,74960817064825511073480744),(1141,8560307176430450032776),(1142,1153061705090981983),(1143,140754468380841),(1144,14942159953224739758086),(1146,1022594089789682378350453776454),(1147,4361238031037259339522879969820697),(1148,140754468380829),(1149,89464311009554755215458329),(1150,3800421136337113104392),(1153,999917325649092740),(1159,871608923411475771952847912968),(1164,3579060207449779937300),(1165,532377689335602942868663304217),(1166,106391228194838840603238431),(1167,14429618309),(1168,9445881522744840347821),(1169,12987079838376688607257),(1170,1135017065582633065),(1171,123709487833238),(1172,5679698671254388260722213331869718),(1173,138552827101237),(1174,1148541614937473181),(1175,1585389670891126816),(1176,10939998260),(1182,828762947891486855),(1186,314466089898014505589134319645),(1187,900803498021822473),(1189,3925075450783618357533252707112160277534130180),(1190,7637744768020833730696),(1191,6752323580378328907938),(1192,31133418915280302805082134),(1194,7932928714642126086279),(1196,1116972980930379896),(1198,4685909894467307167773),(1199,6936754982421794078865),(1200,77380661123575707163951249),(1205,99135754491495030840434713),(1212,16711950505),(1218,139105000063133),(1222,123709488029855),(1227,1657385142991847469),(1229,963857185367072791),(1230,62644372528673860516952405680494739481),(1231,62644230539395197696144454300842852377),(1235,57732185352341787077984401),(1236,1040455223410835663),(1237,2892057),(1238,70126220870269782511984775),(1239,1720444882952577055),(1240,140202833739936),(1241,28412966809682178847457288),(1242,31133418915280303409061913),(1243,108313439240333),(1244,12618009843414641926169),(1245,103366241173657),(1246,38386973864497126689980448),(1248,3383639),(1249,1148541614467727495),(1250,31133308234815862091358230),(1251,3383607),(1252,65799361919845607571282826844671819808),(1253,2287643980713353723924),(1254,1720444883153903647),(1255,1396185707164590121),(1256,10537312308),(1257,210015244574782),(1258,1265559328744988697),(1260,1400633229484130312),(1261,14631420108),(1262,8080520668986331078804),(1263,2056340),(1264,138555177050236),(1266,140754603188460),(1267,3383679),(1269,8523224525002107011222),(1270,7464233776522854812820152871403564),(1271,4685909887870237401113),(1272,1794196),(1273,140204713124076),(1274,1013428127551193233),(1275,119861197553687),(1276,141303955292256),(1277,1134995625105686558),(1278,105014904504479),(1279,136904298651772),(1280,9297807599672186118169),(1281,17114833084),(1282,14094344345),(1283,1116981226327769118),(1284,141303955308668),(1285,3579091711206292111377),(1287,101715094208552),(1288,88517128732696),(1289,140754603188412),(1290,17114833077),(1291,9297807599670575439881),(1292,29319919505397767626555414),(1293,1794244),(1294,4685936918816468107296),(1295,8032780027623381437812186888495159),(1297,140204444491977),(1298,1153061709118423199),(1299,141295700902008),(1300,77078356174430830591230111),(1301,4685941425712482672681),(1303,9408668240540568117398),(1304,127556839325832),(1305,1062973770363863209),(1306,38387195238940656766623769),(1307,1153061707037786271),(1308,127008023060630),(1309,101712878960664),(1311,1679508),(1312,14094541001),(1314,170982581846078),(1315,140204712927420),(1316,76170813038785297184989271),(1317,102266461036706),(1318,591773726010544204055465934896),(1320,136902688047273),(1321,1116976830227611700),(1323,633902378359342955308560679056),(1325,1855536379099480096),(1327,103366442524819),(1328,896315842521899142),(1329,828762948898177174),(1330,140754468946101),(1331,9445881484811152122009),(1332,1761428),(1334,12101532540045925842952),(1335,855785096552300691),(1336,1396172513025007638),(1337,572013781216206870),(1339,69521425950599287018160262),(1340,105015844151461),(1341,3416373),(1344,1153060606586691772),(1346,77380661434360919185678456),(1347,963858841211764822),(1348,67294621715684885394545247845221556230),(1349,3383655),(1351,1139532766213980314),(1352,227055460081686),(1353,194070111248406),(1354,3579091736498750619670),(1356,1012719580152844817852717539348),(1357,4685909891720205828118),(1358,38387453524891682654838825),(1359,227052842434582),(1360,124258908332187),(1361,99136381680793537099407385),(1362,119989097659022580941733892),(1363,14094508180),(1364,12987070831176628543513),(1365,1396185707164459033),(1366,14899929238),(1368,138548666081304),(1369,12987070831176158781465),(1370,345764107516461582118808967110381446242440),(1371,5152286701149998147341654684778638),(1373,127558517072036),(1374,1605779),(1375,8560081976655523029127),(1376,77077359874610465344946338),(1379,138550679355445),(1381,129757943185445),(1382,936859236700397701),(1383,210562785665094),(1384,227055460081734),(1385,3449161),(1386,2892105),(1387,257520848017045989606123896840),(1389,1153061709319880926),(1390,572008833413857311),(1391,5829855722268025618455),(1393,1135034664614461636),(1395,1540300898059345990),(1397,1139538264241840329),(1401,3514711),(1402,423386197419933718),(1404,115461676867485035196833886),(1407,12618036865012607426579),(1409,1585320401322975264),(1412,3468379737511575207958),(1413,62870636653085369849487502),(1414,3514697),(1415,257520847316015657863791017992),(1417,9445561724838622781597),(1420,29319919505384022590332953),(1423,257520848017045989605989679112),(1424,103366375415977),(1426,12101501001654193168409),(1429,12101532540045925859396),(1431,4685959440663499751472),(1432,33249445004549917436936224),(1434,16711950517),(1435,828761849185280148),(1436,3481929),(1438,71333560125763489279221905),(1439,109960827248721),(1440,100617461899397),(1441,123709756727494),(1443,29319845686869884097691656),(1445,1139538264241578148),(1447,136904768413877),(1450,10330424401798990340103),(1451,7010609525906457485457),(1452,1153061709319880894),(1453,1121513967375269942),(1454,950363987329343654),(1456,4685959440662895386665),(1457,127558516768901),(1459,10330505466592283009046),(1460,10330415389651463372805),(1462,9150292207624044707960),(1463,257515709381291294091886379016),(1464,7379409246058533036055),(1468,1013428127618302111),(1472,139654889193525),(1476,1212485),(1479,13614165527149926465544),(1481,14430011540),(1482,1337586683192967176),(1486,77378263046846124922241169),(1488,12101532526851584565256),(1489,9408771818932743168154),(1491,210015244574814),(1493,3137895),(1494,16711950520),(1496,963857191877664901),(1497,6936754982421794029713),(1498,631419243840446821342454792354),(1501,118210789040275),(1502,14430027926),(1503,9150553435095270719608),(1504,77077322882042025806602388),(1505,905323041642455173),(1508,2109568691251538281200733216997384),(1509,16711753912),(1515,569516195697485668369336287366),(1516,21104029996760417319555382555177254953),(1518,1720444882482815007),(1520,100617461989529),(1522,14430052500),(1527,846777897163571353),(1529,9445561727587401851025),(1530,9445579743635178774673),(1531,846764701413154949),(1538,1148519072331612326),(1541,1044962122310688903),(1544,130857387475110),(1545,1044959369370869893),(1546,1022420481855627428),(1547,1585320401456832529),(1549,1022418282630906004),(1550,9445881521095975510191),(1557,108202919607636519171989542),(1558,1589827299619561545),(1562,77380661434325732129390767),(1564,38386604753960420403027993),(1565,13577375661930608123952),(1566,9445561728687785902230),(1567,77078171409751417705103480),(1568,6936718953624775065733),(1572,140200014946454),(1576,900799095143538729),(1578,102266460979345),(1579,139100905914530),(1581,14647012062339038109700),(1583,828762947891486873),(1584,140754468806875),(1585,9408979024652541608056),(1586,138004548583588),(1589,7896021713497137275014),(1590,13208440771110232317993),(1593,139104060145843),(1594,10330361346456203501573),(1596,140752589545632),(1597,1139531116677685405),(1598,3023129),(1599,1116994974048518160),(1601,4685909895569302077472),(1603,968375087236792479),(1605,12987079838376621506589),(1606,17114800329),(1607,105011816611870),(1613,140204712845471),(1615,127008492937417),(1617,13208337187766832390185),(1620,7674777890300112208007),(1621,9150589481488032718968),(1622,1540282755445891091),(1624,84628386433217748785111057),(1626,62871559003799854209179781),(1627,140204712902846),(1630,53199119357155448965939336),(1632,104465887043734),(1634,88521222373392),(1638,5030552625516973389041000359534712),(1639,9150553421901131186296),(1640,13490094227),(1641,13024369627894126944264),(1643,9445881522747390484639),(1644,14899929111),(1645,9298127387684947132540),(1647,139100503318676),(1652,9150485859658302169097),(1653,139100503318692),(1654,9445881487010645278889),(1655,168797668150216573936684183442075429158916),(1656,945865335302799494),(1659,69277554925620),(1663,99135754491495030974652441),(1664,1585320400316006429),(1665,544988887534608416),(1666,77380587363624858380664977),(1667,99135754568056224505602065),(1668,14428971029),(1670,4464580457792821968916),(1671,10367538570177045381128),(1672,257506036793989630105254789128),(1673,257506036793989633953746812936),(1674,3088713),(1675,118210654806173),(1676,8191322758106854899847),(1678,1396146123605008409),(1681,981902380337037398),(1682,257520848090887012944982867976),(1686,968389382095954055),(1687,122060220711062),(1688,10921224649951181832200),(1689,4360975585633199974114557438402568),(1690,9335115446478148223133),(1691,74961333834901890245099640),(1692,257515709381282286892631638024),(1698,2287643980713353723912),(1699,1117012568180719693),(1703,9372080983420290474079),(1705,122408425186410819356295234),(1706,119688342092277903713206338),(1708,1761301),(1709,8191322758109539254407),(1710,122060220588185),(1712,1008921229187940551),(1715,1130504673687797908),(1718,29319919473846178935898120),(1719,1040449725516660871),(1722,77378631981727593072410640),(1724,118210990350469),(1728,9445881522747927675086),(1729,139654017433777),(1731,7564011834922329342097),(1735,53198639737299335484866695),(1739,16980582584),(1740,139654017458350),(1743,1153045214564835529),(1744,7674638256168252850309),(1745,12986944721041146249247),(1746,139104932921569),(1751,981886983952621719),(1753,12986944728737324933137),(1757,9445746389468392456351),(1759,139104932864184),(1760,140204444491960),(1761,1035950524204638342),(1762,7416419879479216906373),(1763,76472859954220312709824660),(1768,17114800312),(1769,6789226075723727536263),(1770,3579091739247999451158),(1771,10330568516987066195975),(1773,1013411081496985736),(1774,2576128490155799620174094440783916),(1778,8486470663288422318214),(1783,33249297399069380650074144),(1784,828750302635262087),(1785,9482477735381621178503),(1788,139104999669933),(1789,14698446996),(1791,55616491367525793297211525),(1792,129757943226564),(1793,8560239617486827618436),(1795,1646740),(1796,815243901531111464),(1797,16845930644),(1798,62870636553997930703454343),(1799,12618036868861838041110),(1801,17114833053),(1807,1761476),(1808,633902377326298265033976938658),(1809,57430913245237297223557265),(1811,1148555360644874430),(1812,1720521),(1813,12101532526851450413073),(1814,227054990180374),(1816,140204713033911),(1819,188574767833182),(1820,4685968447862754230310),(1821,118210789040263),(1823,84628386433217747979804692),(1824,14430085321),(1825,137454457340082),(1827,1720453),(1831,7268863942938726662278),(1832,25233924169),(1834,945857088965550214),(1836,1720444883556900951),(1837,13490135187),(1841,1585336894332592145),(1842,3579082729297818148893),(1844,13490167941),(1846,1585320401456799761),(1850,68009715161149554038136982),(1854,139104999973045),(1855,16711614633),(1857,12101681149487780249668),(1861,9445872496305608491160),(1862,12986944728737324982289),(1866,76473302829214214172934296),(1867,140754468946077),(1869,14429692057),(1873,14899929286),(1874,1761413),(1875,122060220809351),(1876,1253509),(1879,17181909161),(1881,118211594543254),(1882,28412966809682178847457300),(1884,999917328669073543),(1885,1121499673456427156),(1886,257515709381291294091886362632),(1889,1148557009912316094),(1891,9445872513896787853474),(1892,14899929223),(1893,118211594215559),(1894,140754468610253),(1895,8523395679382683246727),(1901,16980582583),(1903,10330415389101976133654),(1905,3800421132487614603286),(1907,14905446626656480772125),(1908,138554371571901),(1911,1540300898059345942),(1912,1855536379099578448),(1913,1144031963700273247),(1916,170437120548886),(1918,1337629569448730662),(1919,1540300897387995167),(1920,138553498476640),(1921,136354475253856),(1926,31435650392701960785756168),(1928,12148088985),(1930,12618586370693439086614),(1934,1139538264241643693),(1935,10330505459994743455761),(1936,7464233776522854857858349510787138),(1937,101167217844371),(1939,122060220211335),(1940,1720444884026613847),(1943,17181909175),(1944,15235317908),(1945,1585320401457225760),(1949,13577299091390355546160),(1950,1008926177124515936),(1951,262470492037476332790507159556),(1952,4464607518978239553577),(1954,1860056471602651158),(1955,1067448230181314708),(1957,8560329705974398263431),(1958,119687567288493311217205314),(1961,114362699792517),(1962,7268863929742976516229),(1964,123625283051928447866822660),(1965,1071984270166999175),(1969,1035949974515990728),(1970,37782953658532082238308398),(1971,1148555360645005502),(1978,1540282755446136851),(1979,2109586024527819312467904303407112),(1980,968375085223272584),(1981,9335065912379603959967),(1982,12987079838376689066057),(1983,1860043277261791305),(1985,89464347903039054343864345),(1986,1035941177416278183),(1987,1139523419156750481),(1988,227057674805342),(1991,1265568125979009046),(1994,572013783833829449),(1995,6789122479188201316487),(1997,12986944728737794744349),(2000,1585320401457348681),(2001,8191322758105713942663),(2003,10330415394599735599109),(2005,315820256148460409418912161102249963167880),(2008,88521222914078),(2010,684616420914790424),(2014,828762948696899734),(2015,59847953106113079178043527),(2018,5608476799325899751448),(2019,1720444882952626235),(2023,846776246755074196),(2024,31435871731111196889522201),(2025,140204712902839),(2028,11363433064927097757716),(2029,1153061709118423223),(2031,108202919607636518030991401),(2034,126457259958377),(2048,88521356574736),(2052,828750302635261975),(2058,436899747228540953),(2060,10330568523584068886553),(2063,6715339975152680247319),(2065,140752589545625),(2067,1040455772629491847),(2068,140200014946327),(2070,15237582615368918556697),(2071,9298172442926566744188),(2072,9150598490336890331256),(2073,14631420101),(2078,905323042246508680),(2080,9445872479811457532064),(2081,8264965591174996852832),(2082,210015244238895),(2085,9150409306713055330424),(2086,9371990951566763212966),(2087,9150296695278269636637),(2090,235304012013662),(2091,6641530511650326749316),(2093,9150301217023463555192),(2094,202865734369302),(2095,9150598493085333971064),(2096,9408956492908697215096),(2098,614081130122143145027645145104),(2099,136351656099893),(2100,4685941416917530648584),(2101,1153060604506030237),(2102,7010609525906457469073),(2105,17114603679),(2106,3800466176182080241686),(2107,84628017435285879810891796),(2108,139104932921528),(2110,74962182511230070920511590),(2111,62569327476838052316414088),(2112,1153045214564819145),(2114,60150848751903525773131908),(2115,170435509936150),(2116,9297983259302731743356),(2117,572013784035156041),(2118,1585320401322582033),(2119,8781695141208057848015),(2120,77078356169914583492591688),(2123,1144051210187161672),(2124,140754468806844),(2128,67103020796430335752716433),(2129,9335169516062693638264),(2136,126457259827241),(2137,140204712648866),(2138,1153061709319626942),(2139,235311528403038),(2140,3579091711206292094993),(2142,77380587336600511837364369),(2145,126457260343401),(2146,131407076245671),(2149,851279296895164548),(2151,140204712976546),(2152,1148557009845280888),(2153,3800421132487614603289),(2154,2576140874392338483305826174320684),(2156,1044959371854258309),(2157,109962438058089),(2160,1148557008704086178),(2164,76775312959219435050483878),(2167,1044962119425335471),(2169,8486204919017993150497),(2174,1794249),(2178,7379517332449589927959),(2180,29319919442325929816432660),(2182,1265559328208117785),(2183,3023159),(2184,59546533366499309020938384),(2188,1153045214363123871),(2192,3468379716618840883220),(2193,3468379716618840866835),(2199,15571107973),(2202,29319919473846178935914516),(2204,140754468544700),(2207,178127125389316),(2208,15503794340),(2209,512564606734553706001419346056),(2210,139103389196452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2544196 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7a1c2c3851ba5 0x2662178c67b05e2 0xe2401f469d802e 0x2c2c0f289a68713) (w 0xfa0f2c9fd064e 0xf6401f43278fca 0x92e125803e87b3 0xfa085c10b007d)) (q (w 0xd3c01f434b8696 0xd361a6803e869f 0xfa1bcc379007d 0xf3401f43c18782) (w 0xd461a8803e879b 0x4721a9c353007d 0x45401f411d8676 0x41e083803e822b))) (q (q (w 0xfa08dc11b007d 0xe1c01f4347868e 0x93e127803e870f 0xfa1bac375007d) (w 0xd0401f432d865a 0xcbe197803e8683 0xfa128c251007d 0x95c01f425584aa)) (q (w 0xe6e19d839a84af 0xfa12cc33b04b1 0x281401f43dd87ba 0x1b6e3ca803e8d3f) (w 0xfa37ccc49007d 0x2e7401f46fb966e 0x1de660a803e8ecb 0xfa3cacc1b007d)))) (q (q (q (w 0x3b401f47458e8a 0x1e8e635803e81db 0xfa3d7ccc1007d 0x33ac01f47e599be) (w 0x20de68b803e8ff7 0xfa3d2c7a5007d 0x3f401f48d9942a 0x236e704803e81fb)) (q (w 0xfa480cbf3007d 0x35d401f487790ee 0x244e6e2803e921b 0xfa1d5c3ab007d) (w 0x6cc01f49159d76 0x245e727803e8367 0xfa4a9ca65007d 0x395401f49839cfa))) (q (q (w 0x71e0e3803e934f 0xfa4dfc33b1c05 0xf6c01f49d79af2 0x278e678803e87b7) (w 0xfa4f4cf11007d 0x3c8c01f48f991f2 0x2836530803e940b 0xfa50acbc3007d)) (q (w 0x2f0401f4a219682 0x28f681e803e945b 0xfa521d029007d 0x2c8401f43c7878e) (w 0x29566e3803e949f 0xfa0fcc1f9007d 0x30fc01f4a599e3a 0x298686c803e94bb))))) (q (q (q (q (w 0xfa4ddc9bb007d 0xcec01748ef91de 0x299619d8e94805f 0xfa04ac33b0129) (w 0xcec7454047808e 0xe661cc803e94d7 0x982151c2a3007d 0xcec82b42618676)) (q (w 0x29f67e7803e94eb 0xfa53fcbef007d 0xcec3e24097812e 0x2006400803e8f8b) (w 0xfa541c33b2195 0x1b4401f4a8d966a 0x297e52f803e8da3 0xfa3e8c7d1007d))) (q (q (w 0x20c401f40138026 0xdde1bb803e9063 0xfa06ec0dd007d 0xcec27342e985d2) (w 0xd961b2803e89cf 0xfa41fc33b107d 0x60c01f487990f2 0x15ee2bd803e8307)) (q (w 0xfa4a7c94f007d 0x63c01f4a6394c6 0x2a5e6b3803e831f 0xfa1c8c33b0721) (w 0xb401f410f821e 0x2abe5f0803e805b 0xfa55ccb4f007d 0x6ac01f4007800e)))) (q (q (q (w 0xc06180803e8357 0xfa1b3c367007d 0x112401f4185830a 0x3fe07f803e8893) (w 0xfa011c023007d 0x4fc01f496192c2 0xb36166803e827f 0xfa247c48f007d)) (q (w 0xe2c01f48e191c2 0xf3e1e7803e8717 0xfa17dc33b05f5 0x30f43bd403f8d2a) (w 0x55c0a887cc8677 0x1a56038885282af 0x1b8a3bdc0750d75 0x2d6a371c35d139e))) (q (q (w 0x25d41ca8907119e 0x214e3cd87fd0182 0xa5a2e6c5cd12fd 0x1a431486731dfa) (w 0x3044ba8263048a 0x241c2768b5b0b9a 0x214c37148cf872a 0x98c4a489770766)) (q (w 0x17347ec80c112ea 0xe5448384ed16b6 0x214c4bf45cd919e 0x25ca467c3d71406) (w 0x341473a885d03b6 0x48c095820f0ece 0xf841f288bd023e 0x25dc1ac8d1d06ba)))))) (q (q (q (q (q (w 0x280c4bf894911c6 0x233c1eb86e90cba 0x41ac3338d230c52 0x238c37486e50d92) (w 0x241c5ad826309da 0x1c5c0608975072a 0x1c5c2fb41db87ae 0xc5c03486e28bef)) (q (w 0x27ca14ac295052e 0x42d451b8d230cce 0x98c68e84df117a 0x25d41ca890716b6) (w 0x137e4bf87170182 0x2d6433886290c19 0x137c3cd87fd2166 0x2d6c13188e312fe))) (q (q (w 0x3044ba8395120e 0xec42e644df8e2e 0x183642984de8b9b 0x227c3d585cd0679) (w 0xf943b3816b03b6 0x25dc09184df06b2 0x18341ae812b1292 0xe54483826309da)) (q (w 0x76e5ad80c112ea 0x1e443b986290529 0x48c095876703b6 0x18341ac835d07ca) (w 0x13b44a4897709be 0xe544838b5b04c6 0x13b449580c112ea 0x4ae4ec835c8247)))) (q (q (q (w 0x90c1ac83e50dc5 0x31e44ed41db848a 0x221a0d7c719035e 0x2b344ac42959446) (w 0x149c3ea44df80fa 0x129423d80dc8a4f 0x173636885f30c7a 0x283406e86a9154d)) (q (w 0x1b4425284af009e 0x153411a81308c1b 0x256412b811b0076 0x1eb4330403b8da2) (w 0x1b8e3ca86028263 0xfbc1b78a21105d 0x24fc12d832d0df6 0x24443178ca30c1e))) (q (q (w 0x1ff423188f313d2 0x148c832460f8fba 0x151443147958a1a 0x83c47985230f2a) (w 0x1eb61ff89a28f37 0x2db23eac04b1779 0x8b450a47fd9cd2 0x444541860490a7)) (q (w 0x4462a485510d52 0x29d2467c0f12245 0x1acc37a49d99c8e 0x204089818c942b) (w 0x2061c482151226 0x1bfe37f84210e0d 0x231c4be898d1281 0x156c46149139312))))) (q (q (q (q (w 0x22d470f821d0e32 0x1eba461c405126a 0x22fc49b815b0d66 0x230e48988c312e6) (w 0x1a011c6b30045 0x8c2a9837b0d66 0xfa446180171282 0x40ca011c3e107da)) (q (w 0x14f470f8eb30f96 0x218c63f8cbc87db 0x1c3449047cb857a 0xd4435687449187) (w 0x7e420e88f88e8b 0x114c1c8491392fa 0xad615a8aba8723 0x191c7038bcb068e))) (q (q (w 0xe5c43e492188a6 0x8a421841238246 0x20a472843218642 0x1cc319829b0ee6) (w 0x200439a498d92c6 0x44c1c4897b0e6b 0x90418c898c9447 0x26361c4811306a6)) (q (w 0xc841d686b11225 0x217411487d30166 0xb245538a23131a 0x954356832f0f9a) (w 0xd4c1a68a5f04ae 0x241c1c4811311c6 0x37cc15540b393d2 0x1ac41c4811312f6)))) (q (q (q (w 0x1ab42a081830f9a 0xf444be83890d3e 0x10f44be40b38166 0xeb435a80b2875b) (w 0x2a5c52b43ad92f6 0x1f361978bb48d3f 0x2f62150c6370541 0x24fc43189a10632)) (q (w 0x1f4e4ca897b131e 0x129c23a84bf1c0d 0x114c72d8009011a 0x139c3338a14897f) (w 0x191c25f852d0756 0x1aa422980eb095e 0x396c004808d0a7e 0xbec32386f481d7))) (q (q (w 0x93426e866e85f7 0x1aa4229829f1466 0x2a17dc2fb01d6 0xc5433b400b89ee) (w 0x7f62c081fc897f 0x14b217dc6b305f5 0x28cc25584dd09ee 0x14fc35484530c96)) (q (w 0x3ac72d8009011a 0x26fc575800a8cef 0x1b9a005c6a90956 0x14b426e81118222) (w 0x442471c53f0d4a 0x289c56d41118d4a 0x1a84408818b1346 0x261c4c788630632))))))) (q (q (q (q (q (q (w 0x197435983ad1222 0x13ec29484f90222 0x188c323863d11c6 0x114c17d86d50016) (w 0x364286808d0a7a 0x396c29f800901d6 0x1ac40c7400b8cee 0x38a400583aa811b)) (q (w 0x3ae2948ca88017 0x44629182070bc5 0x24d217dc6b11281 0x35b21d5c4ad1336) (w 0x3c9c25546778b26 0x280444448e388f2 0x150429f852c9227 0x14fe2fa8f008a5b))) (q (q (w 0x28f22fac99b15bd 0x98c83e498d8106 0x213c462499b84b6 0x96c1d74a019346) (w 0x12842e943af82f2 0x3ae03e80eb0022 0xc6412088190d35 0x205c0758863071a)) (q (w 0x2e9c42288410eee 0x192c4c789110ce6 0x1aa44d186230c7a 0x25642a489b106c6) (w 0x17a473487d70b16 0x149c24a81f508a6 0x2c443898721fa 0xc4c22e8bd881d7)))) (q (q (q (w 0x253c3a384a7127e 0x2c403e898f1222 0x17344c682e90936 0x114c004811d12b2) (w 0x149c4ca89570016 0x268c24a897b21fa 0x18f424442e9a0e6 0xba4002912f1ea6)) (q (w 0x1ab4354854120be 0x15242a885e909aa 0x149c24a81f508a6 0x14cc4d0898721fa) (w 0x80c43181f7118a 0x2c44380eb114e 0x13fc26f84a681d7 0x14a405c8ccd0346))) (q (q (w 0x1f9c250852c85d3 0x2445c82e90a92 0x82443181f508a6 0x81445381ff118a) (w 0x3ae005888701d6 0x22403e88b90479 0x1226291891885d3 0x268c31e8ba7131d)) (q (w 0x17a44d883630b16 0x1d344f38489130e 0x3bc08b895902ea 0x218c02f80eb08a6) (w 0x12544bd81291172 0x1544005888705d2 0x25ea1b1c8c508a6 0x256447184898912))))) (q (q (q (q (w 0x22e470380ef022e 0x149c27c84a3130e 0x221c22988c506c6 0x130417488630016) (w 0x128c4df854886c7 0x128608b89d108a6 0x72c18683ff0d19 0x148c6b641cb8a16)) (q (w 0x72c2c585b7130e 0x221c22984a50c7a 0x2f407780eb0016 0x41408b895908ea) (w 0x2564145804b0942 0x17c082811711d2 0x15441b182e910c6 0x1f1455d40bd88a6))) (q (q (w 0x1792082c45315d6 0xc6429186a118fa 0x162c59789a28397 0x72c4c385e91362) (w 0x128c4c784e70cba 0x114c08286230c7a 0x20c02780ef110e 0xba4431831912b2)) (q (w 0x274445c811711d2 0x276a082c00b1c0e 0x2f422981051436 0x2f43548e28817b) (w 0x4164e88550817b 0x25ec09485950465 0x3ac005888717ca 0x218c29188c500be)))) (q (q (q (w 0x83c1138987044a 0x125424441cb817a 0x231443181cb01de 0x89c1078225130e) (w 0x2f60058887017a 0x162c2c987ad03d9 0x7b618a8ee68397 0x1e141228d13067a)) (q (w 0x4b428985810e5a 0x72c6b685dd0126 0xa2c31480990432 0x270453d899512ae) (w 0x1d5c3fb8d010e9a 0x1ad44d0802f131e 0x3dc02f817f0e9e 0x1da40f94099910e))) (q (q (w 0x162c4d180db2166 0x17442918e6d0cee 0x37c15388c50132 0x20fc08e8a7501ae) (w 0x1d344e080090056 0x268401787570fee 0x17c075817f0d6a 0x221c05e88a701ee)) (q (w 0x334411e40998016 0x36e3128083011e 0x1a820e5d0b3196d 0xc642c08591100e) (w 0x7ce291908d1cda 0x33440f9810310c5 0x26406d8fd90c52 0x1d4c40b8a7b12ae)))))) (q (q (q (q (q (w 0x263c3ab87f71a02 0x1d3c35a89a1005e 0x3dc02f80eb02fe 0x2c44380bd114e) (w 0x3140e1908c8133 0x36e04c87a4818b 0x218c29183190189 0x1cfc06d823d0112)) (q (w 0x252c01e8dd70ea6 0x3ac4ca89571a02 0x3d4078809900be 0x2c44380bd114e) (w 0x31672c89a28113 0x24fc00986f9131e 0x279c0be811f025e 0x2243fb87eb0eae))) (q (q (w 0x2c443805f01d6 0x1a5c14d40898132 0x18a412085e30db2 0x26844c783db0b0e) (w 0x36e3f2801306e6 0x298460586d112b1 0xb0c4c785f30c7a 0x271c04c8453127e)) (q (w 0x17c044817f0e9a 0x40e075800b110e 0x41c52f83b101b5 0xdcc0c1855512b2) (w 0x1fdc0818377065a 0x1d4c3ab88350ee6 0x24044817f0e9e 0x2f4453805f01d6)))) (q (q (q (w 0x22604c800b110e 0xe1c4ac81070dc5 0x192c4c6808f04a2 0x2404c80890c4a) (w 0x12544bd408988a6 0x5d2044c089011f 0x26609782631a1e 0x36e1bb837306dd)) (q (w 0x218c18c8099127e 0x12c026898f0c46 0x8f42e6860d00fa 0x3bc015811d11d2) (w 0x2c44384530012 0x149c05e805f01d6 0x261c24a897b21fa 0xae22985510112))) (q (q (w 0x2262da87130bdd 0xae2298abd0055 0x4a43f283a71341 0x138c3d740998b2a) (w 0x4b463a80ba817b 0x38dc467874d0fd6 0x26544ab85931f12 0x126c202803a8177)) (q (w 0x2ec4c390fd0a4e 0x114c06d88d71346 0x263c2d488a71222 0x2f44bd80130716) (w 0x28f41bb832d0306 0x2c44380eb0056 0x12cc01d40bb8012 0x114c87e8527080a))))) (q (q (q (q (w 0x3e244d1403b8056 0x1dfc0bc87d10e9a 0x261c2ca809901de 0x47c82588c50076) (w 0x60c05e897b0176 0xcb41bb88a7131e 0x2c44385a90026 0x252a01dc00901d6)) (q (w 0x38fc63a8d0101e2 0x2a7c04cc74d0fd6 0x11a081c2630177 0xd3435386ab0d5a) (w 0x11e4e8833906a6 0x275c0bac1070479 0x11ac08141c397ca 0x40b404c41038c52))) (q (q (w 0x23640fc89a3114e 0xf423d88eb15c6 0x18f453087a512b2 0x221c4ab84530be6) (w 0xec49f80eb132a 0x2451e89110016 0x40c45340998056 0x4bc04c898f008e)) (q (w 0x3ac4ca888712ae 0x2444005803b127e 0x23c0158009147a 0x8bc3e989a2808f) (w 0x255c84085e90e26 0x162c5844099892a 0x11d400880990207 0x238435284471306)))) (q (q (q (w 0x11744c782631c52 0x25ec25385cd025e 0x43f424a85270da2 0xec49f8047130e) (w 0x114c0048a3d1222 0xee015800b110e 0x2ea023c2c3127d 0x24fc131846b025e)) (q (w 0x221c488899512ae 0xe1c48886290177 0x229c8a0898f06e6 0xec07589d1068e) (w 0x7ce24a897b0016 0x3ac00583730175 0x18a424a897b0076 0x11a05dc911131e))) (q (q (w 0x221c3a689c706e6 0xf1a023c911131e 0x14b438388c50d12 0x2bd4052858b0b2a) (w 0x218c1f9822503aa 0x98c65882551346 0x24fc1a8812f146a 0x1ab435283730672)) (q (w 0x263c05d8047114e 0x2c443803b0012 0x7cc553849512f6 0x13ec29640479222) (w 0x11ec7ad84a911d6 0x114c004863d01ba 0x94414f40bb8a82 0x2a9c79880bb008e)))))))) (q (q (q (q (q (q (q (w 0x11e015845303e6 0x26409782630205 0x199c4c78373127e 0x11d430289110a5a) (w 0xd1c325845d141a 0x6b425385cd0d52 0x43f42938e291c0e 0x12544bd8047130e)) (q (w 0x221c22980090076 0x1bd201dc02b0016 0x24fa023c4e70cce 0x2ec45eb89a301ce) (w 0x87421786ff140e 0x1a944c78987110e 0x140411e85e90bce 0x11c296847509fe))) (q (q (w 0x2471486a90a82 0x129c24a803b0016 0x149c257864b0c7a 0x114c015898721fa) (w 0x2a646eb81e2808f 0x2ee37a803a8133 0x39e2c8846915a1 0x44d2081c0f91d69)) (q (w 0x40c22e81df0a1a 0x11c07c802b01d6 0x40e00588870076 0x4a449f88031189) (w 0x2c4438103025e 0x40e00c88b912b2 0xefc7098fc71345 0x1d3418a831713ce)))) (q (q (q (w 0x9143c78b691a26 0x40c488862900d2 0x1b540758995036a 0xec017898f01f2) (w 0x40e00588870176 0x1fdc0d6c7830125 0x1d5c1db83b3062a 0x91463a878f1a26)) (q (w 0x255c488862900d2 0x78e44380f9132a 0x1fdc2f0850d02d9 0x3ac3a687571382) (w 0x2d5a0b6c0470056 0xec41bd832907ee 0x3eac2c48cec83e7 0x2e9c18f89a3144e))) (q (q (w 0x1d6c286819d073a 0x72404985e10ade 0x279c3ae87f3038a 0x7cc19e878d0f26) (w 0x7c00d806710c6 0x5fc462811f127e 0x5b480c817903b2 0x26544ab84530012)) (q (w 0x3e400086d50056 0x229c0f1864b0aa6 0x2ec017898f0206 0x3ac01d8047110e) (w 0x1c3451240018016 0x268c00dc6c7118a 0x164c2ca858b003f 0x23c05d80470002))))) (q (q (q (q (w 0x58c0eb801e8003 0x2c24a80bb1fa6 0x1d344e08eef1346 0x25ec02380eb02f2) (w 0x47c0058887092a 0x210c794813480cf 0x37543f58af31e66 0x164c3398a910ab2)) (q (w 0x384c4d1408fa0ea 0x19c07b88a7011e 0x3ac4ca8957023e 0xbc4c780470daa) (w 0x2c44380bb0076 0x276a033c49512f6 0xb1c0bc41038a52 0x268c2c981638126))) (q (q (w 0x3dc0ec893f1fa6 0xec075899512ae 0x2c44380010176 0x1d34023849512f6) (w 0x1e6c462416d8fd6 0x23c11e8129016a 0x8942b589db17ee 0x218c28984cf1f0e)) (q (w 0x164c2ee8e6d0bc2 0x22e470983d71346 0x255c3f5816d114e 0x1b5401580eb132a) (w 0xec017898f008e 0x25ec00588870176 0x312033c067092a 0x3120b6c9e71c26)))) (q (q (q (w 0x316097893f1fa6 0x24fc58c8595003d 0x3147a289a31fa6 0x263c023816d114e) (w 0x221c05d803b005e 0x279c24a897b0016 0x29944f2401f80ce 0x384c386883d0b7e)) (q (w 0x162c5d389a280cf 0x406446240c593ce 0x1d5c0ec893f00ce 0x384c45380930fee) (w 0x4b4656872d018a 0x3ac4ca89571382 0xbc4c780470002 0x2c44380bb0076))) (q (q (w 0x7c2c5849512f6 0x229c07b816280cf 0xec4ca89571c26 0x1fac3a680010176) (w 0x221c24a897b00ce 0x11c00f858b0016 0x15ac4ed400181d6 0x1b540da8f87026a)) (q (w 0x14b408e8aa6818b 0x13fc0068005018a 0x1e6a096c00b1b86 0x31404780b9023e) (w 0x244404c8093114e 0x172429d812d03be 0x143428980011346 0x3ccc73685e110c6)))))) (q (q (q (q (q (w 0x19c3a687eb0bba 0xbc4c7801f0b16 0x2ec36a849512f6 0xac01d80470baa) (w 0x255c443899501d6 0x125486d40018016 0xae10d85e8803f 0x47c08b8edf1125)) (q (w 0x2eec5de88db0f6a 0x120c24c402f9c76 0x23fc0178ba71216 0x20b43ab88cd135e) (w 0x7c35c882113ce 0x15e2017c63b10e2 0x5e40fa85eb0e32 0x1d5c017858b19b2))) (q (q (w 0x21c400f86b9105a 0x1342017c0ef0c76 0x3a8c7538a0d006e 0x7d45bc853113b6) (w 0x14f446681790b96 0x11e2d980ef092a 0x1244428850d0055 0x11742a4844b1c56)) (q (w 0x16cc023811f0ace 0xae24a89050a7a 0xac458802f089d 0x20ac586882d0eae) (w 0x18ec438801f0d72 0x5e2015c53d0a96 0x21444fa81f519b2 0x3bc70f844b1c56)))) (q (q (q (w 0x2c3401585af14d2 0x1ae4416882b0eae 0x241431d8871003e 0xd4200ac015092a) (w 0x3454683401f84aa 0x8945fb402b8d72 0x1904483402f87ae 0x340a023c6b30d5e)) (q (w 0x224c10289050b5a 0x5600a8909008e 0x241c00a81c710e1 0x5630c86b30d5e) (w 0x2442023c2170851 0x10a200ac0150232 0x279c17840678b82 0x23e41488171042))) (q (q (w 0x25e422890970721 0x1c644bf80171346 0x26c204cc4950916 0x1c2c2938a47084a) (w 0x181c22340bb9b82 0xbe4520883f0a82 0x1c2c1fe881f1d9a 0x384c46c90cf18ae)) (q (w 0x1b1c38c88f3148e 0x236205dc16b0176 0x26405d80c58d66 0x2a1c2614099892a) (w 0x1c642ea801710fa 0x3702075c2950177 0x3ac1169091072e 0x122c2ea84950176))))) (q (q (q (q (w 0x3ae005888a8177 0x1a8a04cc0990176 0x21ac50891191b76 0x18a43398a9d07d6) (w 0x3044bc81191102 0x2c43e8017110e 0x125404c87190baa 0x1c641e891388133)) (q (w 0x46687e8a6a8177 0x367c74b85d90239 0x464352854101b2 0x2471490fd1c0e) (w 0x1c6404c816b0176 0x1acc890897a8133 0xeac0fa84251b7e 0x266a05dc21d06aa))) (q (q (w 0xc4418e80150d66 0xf844e3835d04b6 0xb240bc89cb0e9a 0x19a4365800901b3) (w 0x1ba4372909911a2 0x141427f83ab0176 0xd542c585af0a0e 0x1c6463c821d03ea)) (q (w 0x19a436580d88177 0x1ba4372909911a2 0xc4206cc0090e32 0x10542138c57075e) (w 0x7d41aa83ab01b2 0x159a06cc009043a 0x364752811994ea 0x179c27e84fb09ee)))) (q (q (q (w 0x31e411390230176 0x281a05dc0ef0e32 0x268c4bd88a70ca6 0x5c45340d98d66) (w 0x36fc06c80f70f56 0x1b9420a8425216a 0x2ec2a586a50a7a 0x408c2ea8c79044e)) (q (w 0x383c4bd40bb8e32 0x109446840d992da 0x47638c8dbf18f2 0x179c2a584f70231) (w 0x16bc752853d05ea 0x474443801710fa 0x2ee38c90230176 0x11b208cc3930029))) (q (q (w 0x5c4b1853d0ab6 0x25e4861411d8e32 0x26408e896d0182 0x156c535411d8176) (w 0x58e318811c825b 0x2ec2c687190259 0x30475790c282db 0x88a0cec0990e32)) (q (w 0x98432a822d141e 0x25ec3138635131e 0x1c64004819d0e5e 0x47431180bb0132) (w 0x29aa08ec16302da 0x58e25e80bb0e32 0x5b64bd81231b7d 0x1434338905d0d31))))))) (q (q (q (q (q (q (w 0x6762da85ed0e0a 0x162c05b85370bd9 0xc4461c8f95118a 0x10440ce868b1346) (w 0x1ccc12d812f084a 0x6764c7896d08c6 0x3dec4628f8f1dbd 0x434c00a8a4b033a)) (q (w 0x221c453898f025e 0x98408e809912da 0x197474b86b302da 0x1b9462b83c50dc2) (w 0x2ec0b189db0d92 0x198a0cec0090e32 0x2520e2d1210a8e 0x14340e2887b138a))) (q (q (w 0x162c00a844b0bea 0x109450d91190be2 0x36fc06180ef072a 0x3a5c372819d1166) (w 0x5b40b189db0d92 0x47405d80990e32 0x2ec38c812d0d66 0x1b9436481ae8187)) (q (w 0x476061822d0e32 0x31542a581010989 0x14dc17389db0a5a 0x315c2f88ea91d9a) (w 0x8b408e83c507ae 0x1c6405d80090186 0x44c52a40bb8132 0x2ec11682d50712)))) (q (q (q (w 0x4b627d908e823b 0x254c36483d1035d 0x58e05d821d0e32 0x5b638c80bb11dd) (w 0xeac0fb83eb1a89 0x25fc44f88bd00ea 0x2641aa896310fa 0x23e41e88a47023a)) (q (w 0x2660b180bb0e32 0x26400b88d11401 0xf44523816d002a 0x110a04cc1630176) (w 0x3a945408097051e 0x1a9400480991c3e 0x2ec1e8871912a6 0x266338850a812f))) (q (q (w 0x5205dc2130195 0xfac4e540cb9e96 0x256208ec1ff024e 0x58e00a808700f6) (w 0x101a0b6c117123d 0x1e2a0cec15d04f6 0x21bc62b86e90e2e 0xfbc334837707ea)) (q (w 0x1ac444341af90de 0x21bc5588376838b 0x293c00a41af835e 0x3e4034878e8393) (w 0x1d45ca88fa80d3 0x1ac62d81ea81f3 0x1fcc0bf81790a2a 0x48c6cb41df8eaa))))) (q (q (q (q (w 0x25c20289348247 0x27cc32e8b3083c7 0x8f40a8877e83d7 0xd6a0f9c8770cae) (w 0x86e3398213948a 0x2ca111c04f1779 0x1c4415540b3838e 0x8ce1598014838f)) (q (w 0xd3213dc33906a5 0xddc05e429587a2 0xa9e355834c853f 0x29f2128c2510029) (w 0x1eba159c2e10672 0x95c08742c387de 0xb561bb87ae821f 0x29e2173c07f0479))) (q (q (w 0x42c21d8435065e 0x42e1c482210566 0x37c2159c2291f2d 0xb861c4822105c2) (w 0xc6408880730ee1 0xfcc397832110c6 0x25b414588f30e3a 0x4462c386d50baa)) (q (w 0x1d92174c27f0c41 0x8542ea88630e3a 0xf4447989fd0712 0x164c8048dd485e3) (w 0x294c45382070b0e 0xce41c480b3042a 0xbc44d183d11342 0x85419342f1879a)))) (q (q (q (w 0xbe6353834c85eb 0xfcc1648c1d0865 0xbe41978255061b 0xc4653e82390712) (w 0xb241708111114d 0x289c12a88790002 0x261c4f480150622 0x9041c4832f038e)) (q (w 0x29f411c8a2d0dd6 0x232088c38914fe 0xe2417c830d0e1a 0x26ec1978a7d0472) (w 0x44653e82550222 0xb220e3c0170165 0x21e4338845d05d2 0x263c2378a1904aa))) (q (q (w 0x8e4153908b0a3a 0x25b2170c1370b26 0x7ec17082e98016 0x261c46288a7127e) (w 0xe2414a832f087a 0x29f40888167038e 0x71e0c780b30fca 0x26ec35683890e69)) (q (w 0x23144d7893e852b 0x24e45ee88c085c3 0x229a170c2e10182 0x1fcc7be8587052a) (w 0x164c84582e11086 0xa5417442e18166 0x39fc00a429585c2 0x1e7c1b0826305c3)))))) (q (q (q (q (q (w 0x26bc1f58981108a 0x22fc06081370b46 0x2cc14a8987126e 0x44453e81670712) (w 0xcb453f4295838e 0x71c3588389052a 0x3fc08782fc838f 0x88408883890e3a)) (q (w 0x71c0fc81c70216 0x1e8c1a640ff8712 0x154c1c48df1031a 0xbd407f822d0166) (w 0x22fc427893681ff 0x229c2c3895c8217 0x262a087c93f118a 0x263a085c0b30216))) (q (q (w 0xa6c13186231c02 0x1e9411e41118526 0xe241168df110a6 0x5a4074854a838f) (w 0x6346f880b30aa6 0xe2409f822d0712 0xb46f8809a81d3 0x3a411683891bb6)) (q (w 0xb417340e9838e 0x3a41c48ddb140a 0x3fc1e8808c81d3 0x3644368680811b) (w 0x1cbc4b6880f1bde 0x2b41f1800b0f06 0x270436c83bd0cbe 0x1fb43f58761106a)))) (q (q (q (w 0x148c18c86f70fee 0x218c2c38595026e 0x265449f88a7118a 0xaac00a808d130e) (w 0x10e40fa822913d2 0xe240b5822b14ce 0xce41d880b30aa6 0x1bac07483d1031e)) (q (w 0x198417783cd07e6 0x3992056c0ff1262 0x24fc45388c50b0e 0x63c19c898701b3) (w 0xaac35880b307a2 0x3fc07483d1031e 0x95c82d818c82d3 0x109c34f82ab011a))) (q (q (w 0xe241e08a4b18aa 0xf3449883f3015a 0x261a056c16901fe 0x63c15586b105e2) (w 0x2b407480ff07a2 0x261c08789a282d3 0xf440c78339011a 0x5a405680e901fe)) (q (w 0x1bac08540ad8556 0x1c44781410b81d2 0x3a4056810b1316 0x42e07f83d1031e) (w 0x2cc388808d01b1 0x2b41e8818f0672 0xfa06cc10b01fe 0x3a438e803f8712))))) (q (q (q (q (w 0x3fc1e880d9015a 0x64c016809a81b3 0xe24040813f1be2 0x2b406c80ff0856) (w 0x234174402d93d2 0x183c5734081807e 0x118c5578a5d02ce 0x198446e803f131e)) (q (w 0xcb41c480ff1262 0x2cc040808d005a 0xfe046803f130e 0x8f41c481851bb5) (w 0xfc01681410296 0xfc1168389031a 0xfe03f8014805b 0x1b62016c1130059))) (q (q (w 0x774713407f9072 0x2eac7ef40818e22 0x2363398629174e 0x1c9a056cbad126d) (w 0xe5c06081490746 0x1fe40a183a28167 0x3b2c3b140d98a7a 0x3a629e814f111e)) (q (w 0x3a44a082bb05c1 0x353c4c889a50d82 0x14f405988c71ba2 0xe5c36180d90f66) (w 0x250206cc0c1087a 0x294400a82f70576 0x2cc4638d4f01b2 0x14f46e886c3134a)))) (q (q (q (w 0x30421e89910f66 0x2c4b740b3872e 0x264435b83ad2116 0x37444d287b30182) (w 0x2ce21e80b3072e 0xeb206cc00b1265 0x3a62c585931aba 0x2ce01686b50165)) (q (w 0x419a07fc6b50059 0x2cc0168ecb087e 0x5ac4568445029a 0x43e359802c8217) (w 0x1ad41fa8ec71341 0x43c49f876306de 0x3b2c75985cf0aea 0x42c059802d1d4e))) (q (q (w 0x11140a68191045a 0x1c9c7bc816b115a 0xaa42fd8abe8217 0x189c00a81990626) (w 0x268c1f587990ce6 0x147c39388c50b76 0x644116898712da 0x53415980b310c6)) (q (w 0x13844f2410f8b16 0x43c2e780110e1a 0x16c07f89a10a92 0x8b4085872709fe) (w 0xa944c7814d0322 0x460a68bbd0166 0x158a02dc2af0029 0xb4359814d0022))))))))) (q (q (q (q (q (q (q (q (w 0x4dc54f40118016 0x170c2de8f3c81ff 0x390401b84708217 0x411201bc4790a7a) (w 0x18c44c740238046 0xf645d9410f8c4e 0x50600b889e827f 0x14f47538ea50e95)) (q (w 0x52e00b89348287 0x5362dd85c113b5 0x365a0b3cc650dcd 0xb47da416989da) (w 0x63619b81a6830b 0x3ae20c8c70f0685 0x56c0ab41938b86 0x42e2d9810a82af))) (q (q (w 0x20220d3c0c11ec5 0x87c6ff41c78182 0x87e112838083bb 0x21ca114c32d129d) (w 0x18a425f422d89f2 0x37600480dc8527 0x68a14ac20d0f81 0x156c29241a3841e)) (q (w 0x4c619c81308557 0x5ca157c20d0c2d 0x18d45874173848a 0x1bec06482f88567) (w 0xc8c00a40c98d4e 0xba6192801485cf 0x52125c24b0029 0xca400a42f1863a)))) (q (q (q (w 0xbde324801485eb 0x5217ec64d0029 0x192c00a43118c7e 0xc7e3228014863b) (w 0x52190c3830029 0xdec00a4323872a 0xc9e1c38014864b 0x52048c0910029)) (q (w 0x21c00a408b8116 0x1ee03d8014810f 0x52041c0830029 0xdd400a424f849e) (w 0x9be13780148653 0x52138c2710029 0x9e400a427384e6 0x9de13b801484f3))) (q (q (w 0x52126c24d0029 0xa7400a425384a6 0x9d613a8014853b 0x52154c2a90029) (w 0xa2c1414015855a 0xa1e14582868507 0xcaa12cc28b04b1 0xa2c32742ad8516)) (q (w 0x26e145809a8657 0xe6a04ec28b0139 0x1714697428b8516 0xd0e1288602866f) (w 0x17fc30182e504b1 0xd8613b861c84b3 0xdba11cc2391149 0x1afa1b1c277064a))))) (q (q (q (q (w 0x15c42af43758646 0x6dc078872505fe 0xd5404f80f5037a 0x29b4269813486f7) (w 0xe0e19380068703 0xe1e06080b31101 0xe2610383d7114d 0x14f42a58d2d0ff9)) (q (w 0x9dc1928c048723 0x121402c880c8727 0x1661b083ef064a 0x25b44318ce91741) (w 0xac623182b086c3 0x342148c40f0521 0x1c0a024c0d50092 0x8f21cac7050d0a))) (q (q (w 0xdea148c8d30522 0x274413d437b837e 0xe5e02580d284f7 0x65a1cdcb7110f5) (w 0xdbc1b683e10d56 0x270413b8a91023e 0xfc008419793ce 0x9d40ae836e873b)) (q (w 0x2ef475982688747 0x101443a42698a7a 0xeae1918dd0874f 0x30426d875f08d9) (w 0x45c48143af8a7a 0xd7c069873a822f 0x106c20c809d04c6 0x3744382832307c2)))) (q (q (q (w 0x116c27189370e22 0x47c4b2887f1302 0x23540d3850105a2 0x304751853d1d4e) (w 0x239c03381171726 0x19e1d780c109b6 0x261a04ec4ed1ba1 0xe1411e406780ce)) (q (w 0x11a08bc6ad0a82 0x94c5b140478a7a 0x2f20d3c3110be6 0x11e43ea40bd87f2) (w 0x159422e808c870b 0x14f476481590b16 0xfac0938212811b 0xbf419186c28427))) (q (q (w 0xb7622e82dc875f 0x421e0c45d0cb1 0x14f41be800512aa 0x159c16881f08023) (w 0x14f408c839c878b 0x45c3fa4005800a 0x288455c8113155e 0x421471d823c8227)) (q (w 0x4663548258822f 0x88a12cc53d1bc9 0xc1414342238096 0xcd40aa889906d6) (w 0xdbc13782c8850f 0xc1646b84030666 0x14fa1cec25107b5 0xf6e05989870aa6)))))) (q (q (q (q (q (w 0x177a1f1c07b1b1d 0x4642a4440395fe 0x8a208cc64708a6 0x8a61e6866104de) (w 0x24ca1e6d0331725 0x29da203c097080a 0x258220ac5b11386 0x32437f4419845e)) (q (w 0x140450685eb07fa 0x14f475184151386 0x106c38240c98b62 0x2644869894087fb) (w 0x146423989da8837 0x28c17482ec884f 0x934300442b849a 0x22c11e44338cd2))) (q (q (w 0x93c1a7403f807e 0x93e13689688117 0xca413a815d14c5 0xf6e1ed897284db) (w 0xaa2167c2cf05ad 0x2d44ed42d784a2 0x2d602480d3014a 0xe3a069c25b1855)) (q (w 0xf1a133c46704ce 0x83c21882e705e2 0xe9c444438f87fe 0x10ee2898da2874f) (w 0x2222215c6690855 0x41b221ec8c703fe 0xc9c1c7444385ea 0x814680438f8672)))) (q (q (q (w 0xbb426e8534888b 0xbb605180d5129a 0x2b021edc3db10fd 0x10245ae86ab1186) (w 0xfe419282770726 0x18c443d43938e1a 0x28c17480d48813 0x56402e40d5841a)) (q (w 0x176241827900f6 0x10fe71890c5087d 0x2baa227c67513d9 0xd42228c5f30c7a) (w 0x2ed208ac1151882 0xcbc68e825b027e 0xf6400f413f8d56 0xe563ef8394803f))) (q (q (w 0xf7412a86691679 0x11a6016887487b3 0x8f2235c1591ab5 0xf8a03dc07b010e) (w 0x5b44ed823d014a 0x3e1402b8568810f 0x11be0a9823c82db 0x138c19683290115)) (q (w 0x11c63868d808117 0xb9c17887df0d1d 0x13c16b44738012 0xb5a23ac4871f0a) (w 0x11d42b4816d0096 0x3cec29c809882db 0x12c16b831305ea 0x11fc2b4805700a2))))) (q (q (q (q (w 0x1461938fe50a7a 0x1bac35986b10309 0x2438980c88133 0x8a42d580bc8193) (w 0x89439c40bd865a 0xb443c3848688f7 0x1fcc6808cee88ff 0x15b42cc801d0006)) (q (w 0x35c41583a504ce 0x1ae468180e5110a 0x26642b4812702be 0x11d40b689411322) (w 0x3f9429e847108e6 0x27c359832702d6 0xe04c81ff0a3a 0x3f20afc8d91281))) (q (q (w 0x14467789170a2a 0x205c0318cf71726 0x15b4077801d0fe6 0x34344158829074a) (w 0x49c35c8d0301ca 0x7fc00184e902be 0x2647f2853d0dd6 0x27c35983270192)) (q (w 0x85c23840038a3a 0x231a00ec53d0e1a 0x7406489890006 0xe35886b3064e) (w 0x1ce416b80b70511 0x13a417a821902da 0x17c03885a710ca 0x3941d2856d0b0a)))) (q (q (q (w 0x147410286b91a06 0x154c4c489991152 0x2647f2853d0dd6 0x27c193801d0192) (w 0x1acc001838f03ae 0x2f2001c6b10012 0x1acc0018009064e 0x70a001c01d0b42)) (q (w 0x14f40018ea70d66 0x7602e82948007 0x8f2028c009219d 0x89409f40bd834e) (w 0x117407e88a9069a 0x33bc43288270a2a 0x1cf42b6806301de 0x3941d281790242))) (q (q (w 0x49c358843b1a06 0x1acc193853d03fe 0x20b43ab879f00a2 0x93c41587f3161a) (w 0x327c35c8829102e 0x18e004851d0006 0xa9c13c84830f99 0x27444d3824b069a)) (q (w 0xc9c29e827b0672 0x4fe35980030012 0x18c4638aa91119 0x4fc00180510a3a) (w 0x168435c882b0fe6 0x3c040018051193e 0x14404c809f05f6 0x13c42d340638006))))))) (q (q (q (q (q (q (w 0x15b42c28b0d1726 0x1ae468180e51056 0x26644548449040a 0x147404f86eb0aa6) (w 0x4fc02886b30d62 0x14f40018ecf03ae 0xc0288c9f0b42 0x18c02880991e02)) (q (w 0x46c04540638006 0x9b444c8a63047a 0x3a8a045c2770652 0x2429e89c313c6) (w 0xcc4065823c8133 0x180c81986cd1c86 0x69c12885f30dba 0x22c04c80630c46))) (q (q (w 0xe29e80030d66 0x22a2031ca890881 0x14744ce82050c82 0x72c2b086370a7a) (w 0x2400186eb030a 0x2435981cb12de 0xc75381c28007 0xe35886b30a7a)) (q (w 0x3c0203bc12700ed 0x22a2001c003018a 0x2834534408b8d6a 0x14f475189c30d66) (w 0xafa001c0090006 0xf3204cc0090e1a 0x10f468140c581de 0x162c46c8989031e)))) (q (q (q (w 0x1acc00185c50b62 0x138c537823c81cb 0x39635880e4827f 0x39435988d90b41) (w 0x16ec4ed853d1482 0xe8a001c0030b82 0x170c00740e587ee 0x199c3348c7b13b6)) (q (w 0xc54275400f8012 0x165c4de415f8cf6 0x113a0b6c85721aa 0x147c6994185932e) (w 0x63e4b6886319d2 0x72e28e867f0bc1 0x11743fb87c71779 0x72e28e81cb0bc2))) (q (q (w 0x391c65580371a6d 0x44b640379c82 0x8f2125c10f042f 0x99e29e8101054a) (w 0x29d441f849504b1 0xa26188860084b3 0xf4152c91f0479 0x5fc07780f3027a)) (q (w 0x154c3a88fa716ce 0x96201ec07512ae 0x30429e8a691c8e 0x4f61ef842a81e7) (w 0x1ec11e803505d9 0x18e40e983e3033e 0xba41ef82b9041a 0xa1a01ac0090146))))) (q (q (q (q (w 0x52006c0c1001a 0x8f487782531826 0xc442f982c1209a 0x27642a5401584ee) (w 0x387c2fb80f2841b 0x41545868b2484a7 0x166c0ff9108850f 0xdfc1fa859e854f)) (q (w 0x19cc1f08a9c8583 0x19a416082c885af 0x1b9437486a70d96 0x10f2160c0090e2e) (w 0x24ca174d1090d6a 0x12543a482e90742 0x15f470f82e98b16 0xbee0048a6901de))) (q (q (w 0x2341318add10d5 0x3cbc17d888110ea 0xb642be858b0182 0xbee00480f314d2) (w 0x19cc1438c510331 0xa9c4b34199967e 0x17ec17681991182 0xfbc20f84170842)) (q (w 0x9a4858845d07c2 0x138c71d893d0d86 0x391c060837f1a5a 0x3bc70f857d0b16) (w 0x29a416c8ecb0446 0x15f417480090a7a 0x3cc53480ef1c3e 0x94c558800905f6)))) (q (q (q (w 0xb820ccc2530f7a 0x6660cc82238646 0x1ec0e980df03a9 0xfbc12682ed0146) (w 0x2411282f50886 0x250c709889681bf 0x25c40ff81ca83a7 0x1d24858814d1192)) (q (w 0x162c060849508b2 0x3bc70f844b0afa 0x1c020a6c00914d2 0xdac1b786a7218a) (w 0x9360a682228397 0x387c2dd85c12065 0x664126888b0afa 0x3234033424d8012))) (q (q (w 0x664126898b01e6 0x391c22a825880cf 0x243a0ccca690a92 0x1d4c3f781351672) (w 0x5fc01e858f0b2e 0x1d44ab89952212 0x34d201ec2a70c6a 0x2c40ce804d0f96)) (q (w 0x3c14a8c7306e2 0x234c01e820910c6 0xa9c46283f7041e 0xd541eb81b50daa) (w 0x3e004839112da 0xf3401ec46b0479 0x31ec469819d8e92 0x2ce43f887e9118a)))))) (q (q (q (q (q (w 0x2e4c48f844b14da 0x1d429e800f01de 0xe444b6851d0c6a 0x2ce43fb890e801f) (w 0x165c3a98757026a 0x1d4884817f0b1e 0x134092424d8c6a 0x1f2c6fc898f009e)) (q (w 0x7944fe87991b32 0x151421883e107f6 0xbc14a8ccf0162 0x9342eb820910c6) (w 0x265415388c5041e 0x6d437586d512ae 0x25b4007893f07ae 0x672092c0090002))) (q (q (w 0x23141078c7b02ee 0x29b43e1879f1556 0x3bc5c9891f0896 0x25b403a8635024a) (w 0x24fc1eb853d0002 0x261c007828b001e 0x82007c067110e 0x15cc3d08b3908ba)) (q (w 0x23142c58d550ea6 0x1474153910902fe 0x44b680750c6a 0x8629e8957132a) (w 0x344c3c78d5303d9 0x3dc10280752212 0x2429e8198824b 0x3dc10280208333)))) (q (q (q (w 0x10a010c887114e 0x1e9c1318b39089a 0x9140ed87530f42 0x5fc3ce85971aaa) (w 0x14740ef9109024a 0x44b680750c6a 0x3dc1028957132a 0x229c2c28021127e)) (q (w 0x221c4c38553001e 0xfec21b400f80ce 0x27bc4624021841e 0x4fc16c891e8087) (w 0x39619283f701ca 0x5600a82771131 0x23142cd818f0496 0x37c431820901ca))) (q (q (w 0xf5c3758987064a 0xb6415240df8002 0x11ac6a3813481cb 0x26542c5858f0b2e) (w 0x263a092c53d12ae 0x35b450e8ce900ba 0x21a09ac96d0a3a 0x1ec043c9fd2286)) (q (w 0x31ec107813d05ea 0x1d24767413d8012 0x63c077824b1726 0x147429e81251ada) (w 0x8240008ce912da 0x3940ac813d10c6 0x1b541078c7b02ee 0x24fc02183d7036a))))) (q (q (q (q (w 0x44b6851d01be 0xd40434043930e 0x5dc63d82f500f6 0xd6004820f07ae) (w 0xb6411e8f551725 0x37e013844c810f 0x1bb41ac826b06b5 0x354c790876d0ce6)) (q (w 0x19ec79041258b2e 0x182092c597024a 0x27243e483e90cf2 0x1c43ab817918b6) (w 0x35b409d87f700d6 0x1ae28e81250bc2 0x2ce419e80df0925 0x5fc17787531dce))) (q (q (w 0x35c0c685df0592 0x15a43d0823d08ba 0x162c6a98d551d9e 0x2407b82050a7a) (w 0x2dc0c682c881af 0x450c39c823d01bf 0x33a410c82f500ba 0x27f406b8d6d00be)) (q (w 0x69c2f98ccf0866 0x1e4c03586230496 0x77c3ce881b1086 0x81436a8957132a) (w 0x44b6851d01ee 0x37e202ec009130e 0xccc13782c918ae 0x56c643836f0d4e)))) (q (q (q (w 0x1ae004832507ee 0x1614035805d127d 0x261c02188a70b02 0x54263898e80bb) (w 0x231408e893f064a 0x44b6851d00ba 0x229c07b89870dd6 0x14f401b40438086)) (q (w 0x3c02140378012 0xafa007c067110e 0x3c021c9a3144e 0x3e00486d500ce) (w 0x33343ca80d501bd 0x25b443185d105ea 0x83c286851d0a46 0x428440f405d8012))) (q (q (w 0x31ec1fb815b1956 0x3c37a40d5844a 0x3b3c05e400f80ce 0x8944af40678a7a) (w 0x101449f40bd87a6 0x37e37a80d7812e 0x49625880090af9 0x140f7400f801e)) (q (w 0x3c29e854b1c8e 0x268c16b847e800b 0x8540c987491a6e 0x24fc125898f1936) (w 0x4f622c800b0022 0x10c09fc59b0575 0x4449f813d118a 0x404133823d131e)))))))) (q (q (q (q (q (q (w 0x14f42a58e470a92 0x1400489a1001e 0x3a6c4534005930e 0x3c4c380050b0e) (w 0x4f62c686f4800b 0x3c05980df0009 0x4743a488c4800b 0x14f42a4820d0ac6)) (q (w 0x3e44388a701ee 0x1ce2028c0511345 0x6348a182c9016e 0x69c219823d13fa) (w 0x2417a83110be6 0x261c0078050816f 0xe4c00a400f8dea 0x24007893f064a))) (q (q (w 0x1a54030400f8dea 0x1ffc17987570c86 0x37bc3fb881b1086 0x25b428e8b0303be) (w 0x19cc1f888c5006e 0x8144ab8995000a 0x263c125804301ee 0x2312021c0090daa)) (q (w 0x268c28e806b098e 0x263c0cc809912da 0x221c4538043127e 0x3e37a800f130e) (w 0x8248468cd3163d 0x56401a886319d2 0xdc0bb896d010e 0xfc4462820f00ba)))) (q (q (q (w 0x144c7824b0ce6 0x261c70989a307ae 0x170c0628134806b 0x5dc0438ecf0b16) (w 0x2aac462820f18f6 0x1458187f70f3e 0x384c4d1853d07ae 0x74431404392da)) (q (w 0x760ff8209118a 0x15c30f867107e1 0xc7c23b87e7118a 0x7402180371472) (w 0x384c4d183d7006a 0x41544c7401d930e 0x248c3f980150b36 0x24fc192806b118a))) (q (q (w 0x1470989a3003a 0x54c2b44015930e 0x3c00a8886803b 0x1dec4b6400f8dea) (w 0x81407b8001002b 0x261c4438005114e 0x342458f4035801e 0x18d428e8075002a)) (q (w 0x28ac4c7401592da 0x27f405e81e71d9e 0xd54145843107c2 0x137463940378012) (w 0xabc052823b0522 0x151401b893f01aa 0xbc14a8ccf0162 0x7fc10488c510c6))))) (q (q (q (q (w 0x141eb801503ea 0x18d429e8987110e 0x3e004800f12da 0x242a280c7081d) (w 0x268c00786f4802b 0x384c37a400f806a 0x3e0008035001e 0xb2201ac00907e5)) (q (w 0x244fe40378012 0x1460048b128087 0xf0a02bc0090cc1 0x245fa405d8012) (w 0x21e0048c5680d7 0x111a04cc00918a9 0x2420940a58012 0x3160048e20817b))) (q (q (w 0x2832063c0091c45 0x241f740d58012 0x56e00483c6826b 0x43820bfc0092179) (w 0x2431c418f8012 0x66600490408327 0x34120cec0091451 0x244f541db8012)) (q (w 0x79e004821e83cb 0xdda0f6c0091205 0x241e541ef8012 0x6ae00481aa841b) (w 0x24020d1c0090345 0x24306421f8012 0x936004833e8477 0x4c206dc00901b5)))) (q (q (q (w 0x2419d41318012 0x96600482c284a7 0x202133c00905a9 0x2418640818012) (w 0x50e004814284d3 0xafa02cc00900b1 0x2414f426b8012 0x45e004811684df)) (q (w 0x8a2143c0090831 0x2418242298012 0x2600483948517 0x29a47528a7507d9) (w 0x3a9c16c4291801e 0x3c29e8a690962 0x2e3c275400f8522 0xa4631a867304c6))) (q (q (w 0x52600781491099 0x173c75480e10479 0x14f46b78eb30ac6 0x23142cd894481c3) (w 0x25b428e80050292 0x3844474149930e 0x24fc0a78011109a 0x4600786eb0292)) (q (w 0x3864e7910f02bd 0x5264d18a2704d5 0x1bd445386d50022 0xbd415440118002) (w 0x4409e800e829f 0x4f602184348023 0x57e03983190521 0x3e0078e9b0021)))))) (q (q (q (q (q (w 0x460a281dd12b1 0x1ddc56988170995 0x7763218780828b 0x14410782e70279) (w 0x9ae3218060827b 0xa4c18a825f171d 0xa4e1bf817e84bf 0x3a14fc0c10f9d)) (q (w 0xbdc35e42a58446 0xabe0ac884c854f 0xb742ed42bb8cda 0x1d5c59c87f7164a) (w 0x11a15fc51d0ea6 0x176a023c4db0e12 0x11742c58b2515aa 0xb0e28e8bbd155a))) (q (q (w 0x54c4608a711169 0x162c3cf8ec9047a 0x112c4b58d250f86 0x3bc48f854d09c6) (w 0x7fc161811f02f6 0x1d406082bf11ee 0x304858853d0a3a 0x3a8c1e08a70857f)) (q (w 0x10a442685c3023e 0x98c09f8c6110d6 0x3b6c38b88750d7a 0x4fe06088810ce6) (w 0x42c409f80471115 0xafc55882bf0182 0x160078005054a 0x3ca09fc32105c1)))) (q (q (q (w 0x21ec1f888bb0576 0x3c06089670ce6 0x3b6c49940f3800a 0x3ce007800501e6) (w 0x304079804712e1 0x1416d8005001e 0x3c38b82a6800b 0x11e00780050f7a)) (q (w 0x98c63089f70255 0x3b6c38b89370d7a 0x356406089810a7a 0x3a9425881ec81e7) (w 0x1ef429e80f30a96 0x11c03a800f000a 0x11c092887e808f 0x25c16d4047800a))) (q (q (w 0x11c4b283c91266 0x3c059800f000a 0x1e1c2424005892a 0x8fc3058691061e) (w 0x261a007c12d07ce 0x34c47a404781be 0x34e23186731516 0x186c15c868700b1)) (q (w 0x17cc1888277209a 0x263c845898680b3 0x144bd826101ae 0x15fc2c187e281bf) (w 0x37c10b40f38b26 0xd7a06fc9a31342 0xc5409783e904ba 0x37e35a80de824b))))) (q (q (q (w 0x3d343a689c10805 0x4bc58c8e3f16de 0x4ae07b820508c6 0x38c42c586711661) (w 0x1974095893f1fa6 0x26544ab858513ca 0x384c453820512f6 0x35c4c3851d000a)) (q (w 0xc940bf412b92da 0x7644dc893f118a 0x33a403a87571382 0x2c0c56b87f70fd6) (w 0x118c102851d0256 0x263c12588a7130e 0x289c1308e1301ae 0x37c375897b1342))) (q (q (w 0x1ad4443800512da 0x17cc14440df8002 0x4b661685e08257 0x39e073851314b5) (w 0x48609089ab1b65 0x144bd8a9b1345 0x10d20f6c96d0a3a 0x8541ff82f1010e)) (q (w 0x6a10bc70d14ce 0x144bd858b0b2a 0x202c868898e8037 0x25ec4d081ed0036) (w 0xdc96d000a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644644984),(1,17114521721),(2,14429388853),(3,9298122884633263546420),(4,9445881510652762488953),(5,1646745),(6,9187446923794593243177),(7,42207694957195736802206397437651976351),(8,41209800226411852443926134648843935864),(9,15503646772),(10,797224555756306577),(11,16979533911),(13,614078710351862363373825163286),(14,8191322758108935348371),(15,801735851965055028),(16,9445579739238004678813),(17,14093884497644615368751),(20,515044718053547161499015979150),(21,36573843402999164714557457),(22,1253428),(23,139098758193285),(26,17114325164),(27,12483674284),(28,4686017983608351088665),(29,136352931708980),(30,67103316034433346176172164),(31,84122438541352),(32,1159778962777560040827400522064850776775458841),(33,12819202207),(34,900805695502098460),(35,136347495694389),(36,7674638256168252833927),(40,1153022671489065117),(42,963883583378350223),(43,12685000756),(44,9371986438619542249512),(45,8560118003803140194344),(46,12685000861),(48,7464199112992829002547930111213584),(49,551303959846201858501573403581656475049990),(50,14647106643980540108804),(51,8523395679379260588072),(52,18135842833758628912242693),(53,1153024871049191569),(55,257506036793998641153001570321),(59,10330424396301230874632),(61,80274080735272),(63,1927609367239819324),(64,9408960995957629452448),(65,110510113611816),(67,16980091054),(68,77078171598917448884289656),(69,138548934516764),(70,64985629476957533373915177),(71,1697926885487018031),(72,84122371432488),(73,1010265461440143036156815343645),(74,9334737104521325355032),(75,16980385847),(76,12483698833),(77,7379346223155702169641),(78,17114800180),(79,1491011),(80,9408979010353990385694),(82,116008275722372),(86,1121497474499608630),(87,373889326887302676429458841608),(89,2039961),(90,539804727765020336780639010951),(91,344404141326122990067353052044233414852648),(93,554657590384801166672232849543),(94,1148557005549920416),(95,10330568511489306730504),(96,2040039),(97,1139534410983858229),(98,77380661294714143680905388),(99,7010609527006505984145),(100,77077507516134643362889780),(101,8560329705974397984808),(102,515044717463179285298995593348),(103,6493907013966452818001),(105,1022594089789506725320602607689),(106,109411407282228),(107,139104865755256),(108,100065826373686),(109,100616455241780),(110,1044959368162885684),(111,136349643374645),(112,4685909884021946834985),(113,4464440867097980248089),(114,118208037273734),(115,3800466180030908194848),(116,6752197451547725799519),(117,139651466641432),(118,968361341596360756),(121,11602063189908546967588447951701821535042719285289),(124,255037713018322819097787834388),(126,103912170749980),(127,1860034478551121951),(129,981899631423725713),(130,13154623540),(131,10000425012),(132,846763051877277829),(133,1004420928095117408),(135,136354877743177),(136,49186466465990533247032908791467507720),(137,136901479833652),(138,6936777500419930759220),(139,7932928714643803881604),(140,1121506816992649257),(141,10000310324),(142,4685909874124731392020),(144,3579091728798478155793),(145,139104932773974),(146,38386604835026314281164825),(149,129757875568680),(150,31133418946813199999639584),(152,7674764372901677375540),(154,12819292332),(157,1720444882952609847),(158,9445579743634977431592),(159,16711606312),(160,1139528363938881564),(161,14899929234),(162,1072184537922748832362988380177),(164,9335169512210577719416),(165,1139528365683712054),(166,9187446891902983807001),(167,6789149506832943874088),(171,824246153117728854),(173,9408623198495705374772),(175,38387195238932960185229329),(177,9150242665829321605160),(178,21104030004188964360348868416266231852),(179,1139540461251690660),(180,16980582452),(182,1416241615949065265644263189088346606219395104),(183,29319661219451688064376857),(184,4685909891718998056985),(185,51509734987502575441508606129801043986),(186,81922609938484),(187,846764701547470995),(191,9445872477612367143057),(192,1396163716931985415),(193,101167016222772),(194,500916249372878663477133166220098841034798),(197,1860056472005386327),(198,139100771573907),(199,140204712976573),(200,140204444491995),(201,9334836215053907296401),(203,1022608294705032899583736995880),(204,1153060605445734560),(206,9408979025199075999903),(209,8191151593282797183118),(210,1139528366891671624),(211,15503237160),(213,66195699233426852631683124),(214,58488181990143065298188617976775966749),(215,105015642619928),(217,1013396238157119540),(225,118210989965364),(226,136349643415576),(227,1148557009912053934),(228,103366374359080),(229,633902377621545253253825355926),(230,1139537163924217958),(233,1139510769739022364),(236,84628017354219986402648089),(237,9445872480911237578897),(238,1000371008844328908163721314348),(239,583945645280939089262663028902021004730388),(241,139103322161238),(242,1040432681274671254),(243,1153022671958810769),(245,5172640921850745383660224130973728),(247,12819292212),(249,616558824106055749874933071924),(252,139100570230836),(254,2150175606465101724096830399414301),(261,900819989153259574),(262,1139548160517324957),(264,4464580457792821952520),(265,572017629506822169),(267,9408978989463337377832),(269,572013781686083606),(271,1153022670348099636),(273,2039848),(276,103916130172968),(277,548888),(278,9445881510651890360486),(281,8560118009300698333224),(282,16913375373),(283,10921089541962360733732),(284,90719508283524),(285,1044949476249731124),(286,9798992004),(291,12101424440460393652249),(292,732948758678933967724783665156),(294,140204713124062),(295,1657434621216620641),(296,11073388584),(297,77378263046847224299626646),(298,11611185204),(299,11074052148),(300,100616857894964),(303,3837386682076825460744),(306,128462463042712374295846959),(307,12282150964),(308,77380661420817132471910572),(309,520012603719138476814966405655508006797328),(310,968374534258720808),(311,118209781989428),(312,96218475716648),(313,127005338427432),(314,100616522227752),(315,127005875298344),(316,127004801294376),(317,101166076895284),(320,15237474523478155927577),(321,819750800901324841),(322,4685941425712012771350),(323,9445881507351677247540),(325,9408668240540165390376),(326,99135717629532080812924953),(327,1013428127752880263),(328,314467903397338809837868621832),(329,9445872513346495045777),(330,846764151657341062),(332,13577366632189015728169),(334,91820295004200),(335,138555176042549),(336,21103948867120188807617410311779491865),(337,129757539770420),(340,6789194543930004275240),(341,1153060607929016465),(342,797232803100098601),(343,14429708423),(344,15237474523479363805209),(345,29319144656560684773179400),(346,127556839309476),(347,1806001728584532012),(352,139104932561079),(354,170982581788766),(355,15089828501747556081668),(358,9335115477817383755828),(359,1657381842846195757),(360,126457260597391),(361,37480611392548597034950684),(365,138551887462453),(369,21103644608692608973194863281422131204),(371,11879686184),(373,130302598029444),(374,37222440829417028666069541997725753480),(376,11879702568),(378,11879456808),(380,1130506872912248884),(382,136904835670056),(383,15385156547615750807578),(384,9445588744786985230388),(387,572010482681241625),(392,15638257704),(398,15638011944),(401,16711622696),(403,12415565864),(404,101717106917416),(405,1117020816129196073),(406,12282388532),(407,12550823988),(408,12013690932),(411,1148536115768320150),(412,12684861492),(416,98417364869172),(417,1044959371517657128),(418,1337629569448542256),(419,101715899752500),(420,32039854985043497856811012),(421,846777896962129972),(423,828760198978109492),(424,846774597487591476),(425,846777896022474804),(431,180757986115227590320183255062),(432,812163626551371781150496833561),(433,1040435979809374248),(434,81922609283096),(435,103365100068916),(441,12416639028),(442,140754200363048),(444,136901614297140),(445,2574904578716223879363725489534056779751555359330963464198),(448,3657491010227395535627129187654219140862017544),(449,9298122851647712821288),(450,118210989990023),(451,16710942744),(452,76473708526932162018287633),(453,101167016550452),(454,10920940888539705581585),(459,62870636594533626086015111),(460,421988520639291050457201501006548221460502),(461,7379409281793667956759),(462,828762946682650664),(466,62644372528673860516952405679890702344),(467,1013393487364014104),(469,17114800168),(470,117658012811350),(471,16711753768),(478,1711436584051908637),(479,37480611392548597035008028),(482,569519521387264314457717989526),(484,16711950519),(486,119861197521044),(487,1126002721851416628),(488,16980090932),(492,9334845229949743407156),(493,123159664394264),(494,139100905775156),(504,4685968444011242053657),(510,9445881514501053292705),(512,572008833883758614),(514,16980385975),(515,139103322046536),(516,900803496478842904),(518,1148555357825917087),(522,77077507516134644034158792),(525,623991299749632836744430034969),(531,9445881510652964077758),(537,1139538264241578024),(542,9297870665461944557601),(543,77078356088875083195687062),(545,7010609525905182302248),(546,1585320400315981849),(550,178125984538628),(552,139103724740809),(555,1589840493960421398),(564,100059182432280),(566,14631452878),(567,968361341193601156),(573,554659404659050865896937603208),(574,8523364151436311257238),(583,1067469123385524276),(586,1761481),(590,38386973864500975047540758),(591,62870046294216368882516103),(598,819741999438700567),(600,15101321431),(602,16711753911),(603,2150098843603716459575852614696964),(604,1010196854899879905402200621122),(612,1148554809076801686),(613,911223011752837723441227702289),(620,129661279064764051601522700),(626,1540300897656692758),(630,16711622708),(631,69521167673658756234920070),(633,1860056470931497033),(634,38387453542906633269207120),(647,12986944728737727979552),(650,12986944719391476154397),(653,38387195238936808475852831),(673,123709756727431),(682,855785096552194183),(683,8338811121962176454804),(688,206716306792489),(696,15495837029652341907482),(701,1139534963693428788),(722,144295676237479092629783422816950273032236),(724,12282208308),(730,9408956494009484279928),(754,10330613552982870097937),(776,272377942061635888737165819929),(777,63476640706440619343634452076992585736),(778,67401193503709283850887193),(789,136900204798004),(790,31133418915280302805082137),(800,14429691956),(801,1720444884026351671),(808,4575283464424686731308),(813,9445552686847001804840),(818,1639378441399271468),(821,8523224525002509590663),(823,138554371571884),(830,1720444883556900943),(840,139654017433774),(841,13023730101353877544982),(846,68177841971287),(861,29319845655344686706098184),(866,12987070831176158806045),(871,136904298799228),(873,77380661294707545067479190),(877,1121496923536261172),(890,138555109081141),(892,140200014692404),(894,1062977070576648398),(911,1751936540138848260),(912,4685909874125201203225),(913,252565762797351157964002607108),(916,1878015339741216787),(917,1823994134176776196),(920,188574767759422),(921,31435871731111196889497625),(923,3547445),(928,1751958533056086060),(929,1769972931565568044),(930,846766900436434996),(932,122609976516767),(939,3547417),(947,421971238626495623837783361260723659489286),(948,16040902799),(953,3481897),(955,3547433),(956,1022420481855488052),(958,1783483730447704105),(960,1819512527466643500),(961,1842030525603495980),(962,14942340130748496445506),(971,136901479596128),(972,4685936917165052977193),(975,3547447),(984,8191210140077483237518),(985,138555176222816),(987,1135034664614502596),(990,138555175993397),(991,572013783833567273),(996,14610298737421724516418),(999,138553900974133),(1005,3449175),(1010,139100503048244),(1012,12987079838375883300889),(1017,3514721),(1021,139100503179316),(1024,8597128597636841111604),(1029,31133418946813199529541654),(1033,3121521),(1034,486428896494166033),(1035,3481969),(1038,10920940888539839799313),(1042,3449209),(1047,9150409303414520447096),(1048,1148554809278128180),(1050,3416445),(1051,118210654609460),(1053,257506036793989633953746829320),(1054,140204712779959),(1061,1153024870982082713),(1063,69824827285535),(1068,75567051024171495647273014),(1078,3579060206902842753046),(1083,1121500773101920308),(1096,108202919607636518232317959),(1098,8301967182756440096913),(1101,1148555360644874399),(1111,240188780329932554224498057238),(1113,139104932864148),(1115,61147023379684830647246023138948366382),(1116,13490167955),(1121,1148557005549920429),(1125,17114833069),(1128,139104932864188),(1130,1035942826683719814),(1132,17114832948),(1134,1040432681274720431),(1135,628933990896997336276363714585),(1138,572014334193418278),(1142,1153061705090981983),(1144,14942159953224739758086),(1148,140754468184116),(1149,89464311009554755215458329),(1150,3800421136337113104392),(1158,77378631981667668346519568),(1161,9297843639466133823521),(1162,1121499673254854708),(1164,3579060207449779937300),(1165,532377689335602942868663304217),(1166,106391228194838840603238431),(1167,14429618309),(1168,16711753780),(1170,1135017065582633065),(1171,123709487833238),(1172,5679698671254388260722213331869718),(1173,138552827101237),(1174,1148541614937473181),(1175,1585389670891126816),(1187,900803498021822473),(1192,31133418915280302805082134),(1196,1116972980930379896),(1205,99135754491495030840434713),(1218,139105000063133),(1227,1657385142991847469),(1231,62644230539395197696144454300842852377),(1236,1040455223410835663),(1238,70126220870269782511984775),(1241,28412966809682178847457288),(1242,31133418915280303409061913),(1243,108313439240333),(1248,3383639),(1249,1148541614467727495),(1251,3383607),(1253,2287643980713353723924),(1254,1720444883153903647),(1256,10537312308),(1257,210015244574782),(1258,1265559328744988697),(1261,14631420108),(1262,8080520668986331078804),(1263,2056340),(1264,138555177050236),(1267,3383679),(1271,4685909887870237401113),(1272,1794196),(1273,140204713124076),(1276,141303955292256),(1277,1134995625105686558),(1279,136904298651772),(1281,17114833084),(1283,1116981226327769118),(1284,141303955308668),(1285,3579091711206292111377),(1287,101715094208552),(1289,140754603188412),(1291,9297807599670575439881),(1292,29319919505397767626555414),(1294,4685936918816468107296),(1295,8032780027623381437812186888495159),(1299,141295700902008),(1303,9408668240540568117398),(1304,127556839325832),(1306,38387195238940656766623769),(1309,101712878960664),(1311,1679508),(1313,140200013889559),(1316,76170813038785297184989271),(1318,591773726010544204055465934896),(1324,1139538264241578036),(1327,103366442246196),(1330,76473302829214212562288693),(1332,1761428),(1333,9445872496305608261685),(1334,12101532540045925842952),(1336,1396172513025007638),(1337,572013781216206870),(1346,77380661434360919185678456),(1349,3383655),(1350,16711950388),(1351,1139532766213980314),(1352,227055460081686),(1353,194070111248406),(1354,3579091736498750619670),(1359,227052842434582),(1360,124258908332187),(1361,99136381680793537099407385),(1362,119989097659022580941733892),(1363,14094508180),(1364,12987070831176628543513),(1368,138548666081304),(1369,12987070831176158781465),(1370,345764107516461582118808967110381446242440),(1371,5152286701149998147341654684778638),(1379,138550679355445),(1381,129757943185445),(1383,210562785665094),(1385,3449161),(1393,1135034664614461636),(1401,3514711),(1404,115461676867485035196833886),(1409,1585320401322975264),(1414,3514697),(1420,29319919505384022590332953),(1423,257520848017045989605989679112),(1426,12101501001654193168409),(1429,12101532540045925859396),(1432,33249445004549917436936224),(1436,3481929),(1439,109960827248721),(1441,123709756727494),(1443,29319845686869884097691656),(1445,1139538264241578148),(1450,10330424401798990340103),(1456,4685959440662895386665),(1463,257515709381291294091886379016),(1468,1013428127618302111),(1472,139654889193525),(1476,1212485),(1481,14430011540),(1489,9408771818932743168154),(1491,210015244574814),(1496,963857191877664901),(1497,6936754982421794029713),(1502,14430027926),(1503,9150553435095270719608),(1508,2109568691251538281200733216997384),(1509,16711753912),(1541,1044962122310688903),(1544,130857387475110),(1547,1585320401456832529),(1557,108202919607636519171989542),(1562,77380661434325732129390767),(1564,38386604753960420403027993),(1565,13577375661930608123952),(1581,14647012062339038109700),(1583,828762947891486873),(1584,140754468806875),(1585,9408979024652541608056),(1590,13208440771110232317993),(1593,139104060145843),(1594,10330361346456203501573),(1596,140752589545632),(1597,1139531116677685405),(1599,1116994974048518160),(1601,4685909895569302077472),(1605,12987079838376621506589),(1606,17114800329),(1607,105011816611870),(1621,9150589481488032718968),(1626,62871559003799854209179781),(1634,88521222373392),(1639,9150553421901131186296),(1643,9445881522747390484639),(1645,9298127387684947132540),(1652,9150485859658302169097),(1663,99135754491495030974652441),(1664,1585320400316006429),(1665,544988887534608416),(1670,4464580457792821968916),(1672,257506036793989630105254789128),(1676,8191322758106854899847),(1688,10921224649951181832200),(1692,257515709381282286892631638024),(1705,122408425186410819356295234),(1712,1008921229187940551),(1729,139654017433777),(1731,7564011834922329342097),(1744,7674638256168252850309),(1746,139104932921569),(1751,981886983952621719),(1753,12986944728737324933137),(1759,139104932864184),(1760,140204444491960),(1774,2576128490155799620174094440783916),(1788,139104999669933),(1789,14698446996),(1797,16845930644),(1798,62870636553997930703454343),(1801,17114833053),(1807,1761476),(1811,1148555360644874430),(1813,12101532526851450413073),(1814,227054990180374),(1816,140204713033911),(1819,188574767833182),(1820,4685968447862754230310),(1823,84628386433217747979804692),(1825,137454457340082),(1832,25233924169),(1841,1585336894332592145),(1844,13490167941),(1846,1585320401456799761),(1857,12101681149487780249668),(1862,12986944728737324982289),(1873,14899929286),(1874,1761413),(1875,122060220809351),(1886,257515709381291294091886362632),(1889,1148557009912316094),(1895,8523395679382683246727),(1901,16980582583),(1903,10330415389101976133654),(1905,3800421132487614603286),(1907,14905446626656480772125),(1908,138554371571901),(1911,1540300898059345942),(1912,1855536379099578448),(1913,1144031963700273247),(1916,170437120548886),(1919,1540300897387995167),(1926,31435650392701960785756168),(1930,12618586370693439086614),(1935,10330505459994743455761),(1936,7464233776522854857858349510787138),(1951,262470492037476332790507159556),(1952,4464607518978239553577),(1954,1860056471602651158),(1955,1067448230181314708),(1964,123625283051928447866822660),(1970,37782953658532082238308398),(1971,1148555360645005502),(1978,1540282755446136851),(1979,2109586024527819312467904303407112),(1982,12987079838376689066057),(1983,1860043277261791305),(1985,89464347903039054343864345),(1988,227057674805342),(1994,572013783833829449),(1997,12986944728737794744349),(2000,1585320401457348681),(2001,8191322758105713942663),(2008,88521222914078),(2014,828762948696899734),(2015,59847953106113079178043527),(2018,5608476799325899751448),(2024,31435871731111196889522201),(2028,11363433064927097757716),(2029,1153061709118423223),(2048,88521356574736),(2058,436899747228540953),(2060,10330568523584068886553),(2063,6715339975152680247319),(2067,1040455772629491847),(2071,9298172442926566744188),(2072,9150598490336890331256),(2073,14631420101),(2081,8264965591174996852832),(2085,9150409306713055330424),(2087,9150296695278269636637),(2093,9150301217023463555192),(2095,9150598493085333971064),(2096,9408956492908697215096),(2100,4685941416917530648584),(2105,17114603679),(2107,84628017435285879810891796),(2108,139104932921528),(2111,62569327476838052316414088),(2115,170435509936150),(2116,9297983259302731743356),(2117,572013784035156041),(2128,67103020796430335752716433),(2129,9335169516062693638264),(2136,126457259827241),(2139,235311528403038),(2140,3579091711206292094993),(2153,3800421132487614603289),(2164,76775312959219435050483878),(2169,8486204919017993150497),(2178,7379517332449589927959),(2180,29319919442325929816432660),(2182,1265559328208117785),(2184,59546533366499309020938384),(2192,3468379716618840883220),(2199,15571107973),(2207,178127125389316),(2208,15503794340),(2209,512564606734553706001419346056),(2210,139103389196452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2544196 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e401b818d0479 0x17cc30f8b4b04e6 0x6220c6c311034e 0x63430f905b053a) (w 0x7b610a8311034e 0x3a62c580e92145 0x16544d182171189 0x42dc0c6423f8b26)) (q (w 0xcf4777824115e6 0x422c4c78a910f1a 0x144bd845d1346 0xe24888424b92da) (w 0x1504431854f114e 0x3df401f8091037e 0x416c21987eb0312 0xc440d385f31522))) (q (q (w 0x263c0fa89a101be 0x3bc002897b2116 0x268411f824b04bb 0x144bd89a301be) (w 0x112c741424b92da 0xc442f9860300b6 0x96c12e833d0482 0x1e7c39b8b3906ba)) (q (w 0x92c2ae87e10fba 0x37c4d0823f0a3a 0x25ec4d1908b131e 0x317a125c96d000a) (w 0x37c125893f04ee 0x25ec4d1908b131e 0x622125c96d000a 0xf5c0488109105e)))) (q (q (q (w 0x24fc4538863021a 0x231442781fb0402 0x268406f89a30496 0x92e0fa800512f6) (w 0x384c10b904f114d 0x40413c823884bb 0xc440c681ed0c3e 0x15bc0cd4101834e)) (q (w 0x1d6439587290372 0x92a0c6c2b70f02 0x66e06f89a104ba 0x15655b850300a9) (w 0x37c00d8a0f0335 0x3dd409d84b68337 0x6e64e089e7153e 0x1f6439883e50319))) (q (q (w 0x6e43f58f7d1dde 0x3842c98243048a 0xcf4548878c831b 0x6e62c98465031a) (w 0x1cdc0c0818d0679 0x6e42ae87e10f3e 0x9fc7df418d8b26 0x42414a819320b6)) (q (w 0x218c0df88a707ae 0x1fac40884cb1efa 0x3bc31a876f0f72 0x7b622e8f450373) (w 0x24fc0c68ee3131e 0x26840eb80df06fa 0x255c4ca800512f6 0x2ce45c48b2a8473))))) (q (q (q (q (w 0x18d411c855d0fba 0x24fc0c680ef0b26 0x25b40eb80df06fa 0x255c4ca800512f6) (w 0x268c1ff8c628473 0x24fc771898f0472 0x25b44d080df06fa 0x66c00d800512f6)) (q (w 0x263c0f680de8473 0x26840eb818d1dc6 0x255c4ca800512f6 0x416c01788a683db) (w 0x3df402a8863037e 0x1fac0dc83e10996 0x1cc43bb8b39102e 0x15743f087dd1382))) (q (q (w 0x18d40fa80df03da 0x164c3758ee3131e 0x25b42ea81d7031a 0x2654002897b1342) (w 0x63c21a402f92ae 0xbc4d18a2707fe 0x25b44d08ee3131e 0x6c0fa800512f6)) (q (w 0x229a017c2390336 0xb7c63f820d040e 0xaf41ea86a70862 0x263c0f2827d06d6) (w 0xfdc4d1836f2116 0xbc49f80bd028e 0x268406f897b0472 0x6c0fa896d000a)))) (q (q (q (w 0xdf441781e4805f 0x28c4c7884f127e 0x4244d181d52116 0x218c0868e1307ae) (w 0x23140fd8201114e 0x25b400d81f5005e 0x144d0897b01be 0xbc402e401b8002)) (q (w 0x6a017c051027a 0x10445d9401b8d6a 0xa2a01ac03500a3 0x231409b893f1186) (w 0x1764d0811f042e 0x10d421c82f1010d 0x7a42bb86fc827b 0x1b7c187868703e2))) (q (q (w 0x7c2043c5f3010e 0x10c46c185090a0a 0x154080813d010e 0x17cc18884330086) (w 0x4dc4628087842a 0x1744d1908b131e 0x175408f89a112f6 0x4064b6800501be)) (q (w 0xbb20a3c03f0311 0xfc43188a705ca 0x7d410081fb0dce 0x178446286a7066a) (w 0xfdc1b683d505ce 0x9dc1b181e50fd6 0x263c080893f032e 0x25b408f851d2116)))))) (q (q (q (q (q (w 0x268c4d0823f0baa 0x144bd80df00ba 0x1ad406f8a0f0036 0x5143f8403f8002) (w 0x18d460b87f70fde 0x144bd859312da 0xa0c3488c1080bb 0x15405d8ab52286)) (q (w 0x10b40ed4055842a 0xdf42ea80550846 0x422c4c789a1042a 0x1564b6897b1346) (w 0x10c20886690dd1 0x1744318055083a 0x231401f811f114e 0x6c1be893f026e))) (q (q (w 0x25ec4d189a101be 0x44fc40a4055800a 0x1c7c0b387a90cba 0x6600c803108b6) (w 0xc633386690151 0x1eec26b82ff0ca1 0x26dc53688150596 0xc43738e0b0896)) (q (w 0x255c43180730032 0x38431a81390266 0x6540ea896d007e 0x231410a810d03a2) (w 0x37c4bd801b026e 0x2ee4d0800507ae 0xa6a080cab50325 0x1e7c3bb82ff0ece)))) (q (q (q (w 0xc647be87f70fda 0x255c43180bb00e6 0x18d409c8133132a 0x7440ca803f12da) (w 0x4dc4628215021a 0x25ec00d837d127e 0x268400283d701be 0x64c1fd8ab4828b)) (q (w 0x1540868145002a 0x231410a811f0baa 0x6c1be893f026e 0x144d080df12f6) (w 0x21405240559346 0x174453408580f2 0x15040428863028a 0x268c02a81870a96))) (q (q (w 0x1b4a02ac03f01be 0x17638688cb150a 0x231410a811f00aa 0x6c1be893f026e) (w 0x144bd89a101be 0x10a02ac6b50002 0x1dcc309405180a2 0xcf43c6879113ce)) (q (w 0x194036824501f6 0x164c2c285810f92 0x117c56786ee80cb 0x5dc00840858cf2) (w 0x47c1eb810d0176 0x231410a89a100aa 0x144bd801b026e 0x21403240a581be))))) (q (q (q (q (w 0x29445385930c6a 0x25ec00d899512ae 0x1964b6803f000a 0x1bcc0c48357046d) (w 0x4ec0b9833d01de 0x1e7c3bb873713ce 0x1947d087f70fd6 0x47c4ca859301c2)) (q (w 0xfc4b6863500aa 0x4dc46282150266 0x37c002897b0036 0xfc02e89a2807f) (w 0x25ec09b88c5042a 0x268400d811f01be 0x4345d9403f800a 0x178443181fb114e))) (q (q (w 0x10843f988c51d1a 0x2be41b5884307ee 0x19a46fc86e918e6 0x37c28e83d501d2) (w 0x268c845898f03ca 0x47c4b6800512f6 0x20f40f2843e80bb 0xfc49f805d1186)) (q (w 0x6c08f80df1342 0x6e00086b500aa 0x16142c0886d0f09 0xefa01fc1c11dce) (w 0x1cc440b83e5059e 0xfc02ac5590fba 0x164c00d899512ae 0x283c07086350a3a)))) (q (q (q (w 0x25b406f837d127e 0x3df44d1800512f6 0x268c002897b08ae 0x1b5c079403f92da) (w 0xfe35a803e80cb 0x17843c284f30fd5 0x70477385850b02 0x218a042c51d0b26)) (q (w 0x664ab81090032 0x1b9c159844b1c15 0x218c01880730632 0x75400c896c814b) (w 0x6c1d880df021a 0xc44ef86e68033 0x268400c810d03aa 0x229c01f81330272))) (q (q (w 0x255c4ca80e1010a 0x283c42788c5042a 0xdf449f801b0762 0x144bd896d01be) (w 0x1e408040bb9346 0x8f405d801500a2 0x229c08681770032 0xec44ca8957010a)) (q (w 0x213c46282150036 0x283c4d180e10baa 0x4e4099811f12da 0x37c1be893f007e) (w 0x564d0800512f6 0x5cc395806d0c25 0x205c09d82cf0f02 0x1fc43cf877713ce))))))) (q (q (q (q (q (q (w 0x164c7be87f70fd6 0x4cc07086350a3a 0x19e427a406d8272 0xed41dc86d700ca) (w 0x18d401f806d002a 0x6c4ca89570a3a 0x144bd89a312da 0x37c1be893f141e)) (q (w 0x16041f4816c802b 0xedc04281c10b0a 0xfe28e85930766 0x4340bb905b028d) (w 0x130423d407981be 0xea401b8daf0616 0xbd422180a30312 0x398a042c2210122))) (q (q (w 0x4dc54888630fd6 0x69c03c88c5010a 0x88408681d503a2 0x26544ab803f114e) (w 0x175400d83b101be 0x422c4c780150b26 0x25b44d1800512f6 0x147a2897a80f3)) (q (w 0x21408f8086810b 0x1fac4e08eff118a 0x1754845898f002a 0x25b403c8f7d01be) (w 0x1bd4002897b1346 0x422c02c898e80f3 0x24fc4bd89a312da 0x15202cc00500f2)))) (q (q (q (w 0x38431a851d0b26 0x1644ab8995007e 0x144bd896d0036 0x293431040559346) (w 0x17cc05282d3073e 0x26c027804d0632 0x440c4801910c6 0x15408f81330272)) (q (w 0x229c086817703aa 0xec44ca8957007e 0x85400a85930036 0x18d406f884f118a) (w 0x422c4c7805901c2 0x25b44d1800512f6 0x1b422b40119342 0x26544ab80111efa))) (q (q (w 0x268c002897b0036 0x4635a896d00b2 0x25ec2c981f50939 0x664b6851d000a) (w 0x14742c981c11529 0x26c639866a807f 0x6247a380a70146 0xab2026c1d503ca)) (q (w 0x153c21886ad11ba 0x4240538033026a 0x4340ea804d105e 0x17400c803f114e) (w 0x5400d83b101be 0x263c008893f00b2 0x26844b689a32116 0x2a4200cc00512f6))))) (q (q (q (q (w 0x647be87eb00ba 0x25ec00a85931342 0x24fc4b689a3000a 0x19464140198022) (w 0x1cc10083e120d2 0x88443188c5086a 0x1c7445381e71096 0x1b541dd83b50772)) (q (w 0x26544ab86350032 0x25b400d83b101be 0x25ec4d185930baa 0x24fc02c8015000a) (w 0x289c50940118022 0x268400d83b10dd6 0x11c00086b50022 0x1804173866e8003))) (q (q (w 0x148447e40118466 0x24e200ad01f00e2 0x660608387025e 0x3041c381d91271) (w 0x22ac845889c8037 0x544c040339146 0x21ea00ac3db12ca 0xfe8458f45220a)) (q (w 0x1fdc3f587570036 0x216a023c5930bc2 0x2184433885f2116 0x3dc08e404d90ba) (w 0x3041c389391182 0x24cc1f888ba809f 0x21ea02ad08b0ce6 0x13c02a8059a116)))) (q (q (q (w 0x23242568950809f 0x13c445899312e2 0x22fa027c0c10066 0x262c45089371872) (w 0x14091804f07b6 0x147448c404f8002 0x15607b80c11182 0x1d3476f405da116)) (q (w 0x259c1cd88bb1f12 0x220202ec0c100ba 0x166060805d00b2 0x17646481291015) (w 0x13c0238219167d 0x14091803303ea 0x11e0008edb0182 0x1c423186271eed))) (q (q (w 0x25c44338943167e 0x11c10c888b1326 0x7d40608edb009e 0x11e00080050246) (w 0x3b6c10c80150099 0x262c7ca85a3117e 0x48c060898112ca 0x560008005008e)) (q (w 0x406086b51491 0x11e5c080051256 0x5600080150f7a 0x54027c0b30001) (w 0x4f485c804c802b 0xdfc02a83f702fe 0x1d5c0ec89390e2e 0x2542f080f70fee)))))) (q (q (q (q (q (w 0x164c060908b0a3a 0x15600080050246 0x5402a908b21e5 0x30400281230066) (w 0x1d340ec40558002 0x21ec102803f1266 0x216c0bf8058807f 0xdfc7c487eb1cda)) (q (w 0xfc43d85930e2e 0xcc02a80c112ce 0x406080050246 0xc8c1f0813c807f) (w 0x1c5c869812f1396 0x3dc4b880151286 0x264c019888b040a 0x1409180c1007e))) (q (q (w 0x251c75e40558002 0x1661fb817f027a 0x16202ecef300b9 0x17402cc71706fe) (w 0x118c28e862700aa 0x264c4b880f7040a 0x304019803f1116 0x40028123002a)) (q (w 0xfe4ea81d88067 0x1640bf85210099 0x304002871706fe 0x3dc01f89370002) (w 0x168c45f84630c4e 0x26044b283db1f2a 0x14091898b0182 0xf5402140558002)))) (q (q (q (w 0x166191813d00d6 0x1648698293126d 0x154101871710be 0x22847ca85a3117e) (w 0xf6c4b2898b1302 0x30400281230066 0x11c00ac0150002 0x13c00080150f7a)) (q (w 0x1fdc4978e26802b 0x3dc4e5875707c2 0x1b1c04a80190036 0x226c01f886a8037) (w 0x4b4363858b0b2a 0x6e28e801b08c6 0x6c49c88590259 0x48c28e86c70182))) (q (q (w 0x7aa00dc0050002 0x162c35f86710c46 0x1c247ed837f1c62 0x335c05040338d8e) (w 0x11e1aa858b0b2a 0xca027c58b0499 0x5400d80010a3a 0x8c402580ce8037)) (q (w 0x2ec40b082eb1432 0xcd44f9811f03c2 0x30d40e587690606 0x38c402381c7017a) (w 0x3f6c1fc837f107a 0x1b1c38481230182 0x171c53289f2808f 0x7ec435889b0b7e))))) (q (q (q (q (w 0x1b1c000801b040a 0x13c405401b802a 0x4bc0238896809f 0x228c2318869009e) (w 0x400281230182 0xc240ce8896808f 0x1640e38f6721a6 0x824446884907fe)) (q (w 0x228c02381f503fe 0x48c060801b10d2 0x5436380010e12 0x1854761401b800a) (w 0x3dc09789cb07c2 0xbac7064047840a 0xcd44f98bb102c2 0x72c3b4830302fe))) (q (q (w 0x143459f81c7186a 0xfe41bf883d1c62 0x24cc38480c10066 0x21ec44e8205008e) (w 0x1409180150036 0x6e00080b30002 0x7d442f8059117d 0x1d340ec8f1f1dbe)) (q (w 0x1c24869812f1c5a 0xce060898108c6 0x162c0e5811f2241 0x3f6c1fc837f107a) (w 0x438481230182 0x11e00283db0d8e 0xdfc02381f50179 0x228407b8033126e)))) (q (q (q (w 0x48c00d83db12ca 0x6e00a8001000a 0x2ac2019c0051255 0x3043e78463007e) (w 0x2ac201fc0010166 0xcc01f82050166 0x6c56380010036 0x86450b8bc8807f)) (q (w 0x132404088c7023e 0x256c020858b0b2a 0xdfc1fc846306aa 0x3dc313851d0d6a) (w 0x10403a8ebc8083 0x1474231862701ee 0x2ac2020c29f1562 0x400a8041040a))) (q (q (w 0x2cc00d8033007e 0x5600d808b0002 0x5600a801b05b5 0x54000801b0f79) (w 0x14091892a802b 0x28241ba401b8002 0x1d344e38a7105fa 0x3044c9812f03b2)) (q (w 0xce2c980eb1286 0x1faa01fc24500d1 0xb1c04980418316 0xfe07b9121007e) (w 0x7f4374865d16c1 0x11c02085dc808f 0xfc1d883b3076e 0x1c5c32d862901ce)))))))) (q (q (q (q (q (q (q (w 0x30449c893b013e 0x2c644a189410002 0x2c04a403f8916 0xbf451d90788083) (w 0x220a027c001008f 0x3f640d640558166 0x1e343f583e907ca 0x222a032cf890f32)) (q (w 0x3d6404940698166 0x1943f5835d01f6 0x1a47c482c51c6e 0x13c131809f00aa) (w 0x2222020c0010082 0xcc020804f8166 0x36443a40418002 0xcc01f848b0082))) (q (q (w 0xce00a801b0002 0x11c3df80b310e9 0xe1c0348593009e 0x6c00a8033040a) (w 0x540008c8d0002 0xcc25a80008067 0xdd2019c6b5002a 0x3234455403f85fa)) (q (w 0x10606088a3146a 0x10401f87170115 0x10425a88968083 0x10400588688083) (w 0x1444f80150002 0x27e401f400b8066 0x1d344e386b514e2 0xce09780c11302)))) (q (q (q (w 0x3f4422e86471461 0x1ecc4fc80590c52 0x217c35a80c11302 0x7d410188bf00be) (w 0xcc0ec901902f6 0x1e5a019c0f7025e 0x228401989370d6a 0x5400583db12e6)) (q (w 0x24d2005c001000a 0x6444a140158792 0x31e42c58a6b1f2a 0x24e446884250bd6) (w 0x5ac06080c31266 0x1ecc00d8dbf13f2 0x1ad4000800b0baa 0x435a89fe8037))) (q (q (w 0xe9a00dc00b0036 0x17543d980b30186 0xeb443e40338002 0x6c35a8032807f) (w 0x1b3c000401b8016 0x2e35a801b0016 0x1fa200dc12312f9 0x164c46081291526)) (q (w 0x1c5c1918993005e 0x26441c3851d1c26 0x6c060898112ce 0x3e542d18fb08067) (w 0x1ecc4fc83d70332 0x2872020c01b2116 0x6640fa8225167e 0x25bc2c983d70e2e))))) (q (q (q (q (w 0x10600d804112ca 0x66401781f500b9 0x1a4504897107ae 0xc8c020898b134a) (w 0x18b2020c0330036 0x13c4b788c7087a 0x384c191802f0f66 0xcc02087110166)) (q (w 0x14000801b0016 0x132017c001075e 0x100450583e103b6 0x6641bf89390032) (w 0x264c4608593041e 0xf5c38b8e1302de 0x259c4c883870a3a 0x6c00580c11302))) (q (q (w 0x66000802f000a 0x434c49b908b03a5 0x25c451a89328067 0x384c160803312ca) (w 0x94a019c1b507ae 0x79c1078913015e 0x231c6478a0906fe 0x118c20d90d300ea)) (q (w 0x25bc4da908b0a3a 0x6c00580330f66 0x30401790b1000a 0xce00c80010166) (w 0x13c8458e1300d1 0x6401983db10f6 0x400d800b0166 0x39a408c4005800a)))) (q (q (q (w 0xbc00280010016 0x152435487b6800b 0x73c63c8a6a8033 0x369438a88d118c2) (w 0x144f088b3021a 0x635a800b0002 0x264a002c0b310f5 0xf2449c400b91be)) (q (w 0x2cc435402f8182 0x2cc1e488748067 0x30401789808083 0x231c4278940805f) (w 0x17c0a980b6808f 0x19c76790011092 0x112c3a4802b14da 0xc442f9888d0c06))) (q (q (w 0x22ac4518045060e 0x77a015c53d0916 0x1161aa809f040a 0x13633c85970ddd) (w 0x13e6d9858b0749 0x158431b899f1a05 0x162c76740558a3a 0x1760e6899080b3)) (q (w 0x2a8a032c1411151 0x231a033c45f0a22 0xaac42a406b96f2 0x38aa036c719080a) (w 0x1b670f806d0896 0x38c08f845d1779 0x387c077844b02f6 0x2d0a039c07514d2)))))) (q (q (q (q (q (w 0x14348178aa308ba 0x20844f3802280f3 0x2060f1897c8047 0x21604b84051285) (w 0xd243e48aa5092d 0x22e767823c810f 0x2461d380971111 0x13e104851f009d)) (q (w 0x24e49a80031285 0x2564d2800312f9 0x20ac3f98071009d 0x1c60a58940809f) (w 0x322c6a9850f0f09 0xcd47de409b8a2a 0x23b47bf40a182aa 0x25ca052ca8b1856))) (q (q (w 0x2144c540818102 0x21604a80810006 0x40a053c5c32141 0x1d2401e40af8a5e) (w 0xf629e9033123e 0x2592059c69d12ed 0x5c04040b7880e 0x8f403e80b48177)) (q (w 0xc4b8407d996a 0xc44f40b592c6 0x160c25c40bd9156 0x635980008187) (w 0x26a03ec0af00f9 0x361c4ed409b840e 0x19cc7a040af93ba 0x3660008112819f)))) (q (q (q (w 0x422206fc0010059 0x41968a2f0306 0x1114047818481c3 0x1fcc102851d1916) (w 0x19cc41488171056 0x265c2868b7881c7 0x30ec28b866481cf 0x2014101831b00c2)) (q (w 0x1d0c3a080630f12 0x27ec01180e70f02 0x190c46380e31312 0x222433982131122) (w 0x22a404a899912b6 0x2a2c4168757124a 0x20a440b882113ce 0x9ec24a896f1ca2))) (q (q (w 0x37c4be8251064e 0x302c11e40238002 0x1384774801114be 0xc4409581a70686) (w 0x419382510be6 0x250411481c880c7 0x403189910046 0x33144e880ae8047)) (q (w 0x231c45480fd10ca 0x256c18382a1009e 0x42b0853d1332 0x33e31980ce81c7) (w 0x846d0828321d1 0x3b476781a3047a 0x22a407e85c30172 0x38c38e88c703ea))))) (q (q (q (q (w 0x175418380550542 0x14f44cc895b0d6e 0x431983550006 0x22a403b806a8043) (w 0x26243208079045e 0x1d426588650042 0x26442f9849512de 0x1ddc5868817019e)) (q (w 0x20b441588290eae 0x222435b86330d72 0x8c06f897d012a 0x60c66d40218002) (w 0x2504196826706e6 0x86000897d0042 0x1c1b982811281 0xe0c31986b91042))) (q (q (w 0x8e00088890aa6 0x2a9c4d685410479 0x95c3db838d10ca 0x450431e8241068e) (w 0x114c011805d0be6 0x1ae44168777000e 0x842a983830c66 0x8e00080df1112)) (q (w 0x18cc7be82a10701 0xe5a02ac06700ea 0x16dc05c88950346 0x2bc14a8051205e) (w 0x146000833913ba 0x2624028837b00c9 0x256c02384e500aa 0x1fcc41288231332)))) (q (q (q (w 0x27040c08829102e 0x2c34033879f1042 0x7d483b80ef1056 0x20b43ab807502fa) (w 0x4bc1c186330d72 0x154c00383731282 0x7c0ad40478002 0x382c05786ad081a)) (q (w 0x112c03280fd0a9a 0x3bc4948a6d040a 0x1d40be81f520ee 0x26944a0812f0eae) (w 0x2c342658865008e 0x20a440b86b71056 0x18cc35c882d0eee 0x1c1b9802312de))) (q (q (w 0x37c44485530706 0x109a028c0010042 0x3f401acd87006a 0x156000871300ca) (w 0x16e41ff83010011 0x1c4c02a8077118e 0x11c4d280511312 0x5f4077886503ea)) (q (w 0x106c03a90770996 0x2c3440b802312de 0x20ac41487570eee 0x4bc31986b9105a) (w 0xe0c00383731282 0x222435b80210aa6 0x12aa003c00101be 0x70c18e84790106))))))) (q (q (q (q (q (q (w 0x182004c00108a6 0x190c4cb87810136 0x20844f38673011e 0x20a440b882b0fe6) (w 0xc4406540218a3a 0xd9443480211102 0x21fc1a981f90ef2 0x394404883d1064e)) (q (w 0x220c11582510812 0x2443d80031116 0x37c003801710fa 0xd941ce40218002) (w 0x8443a832904da 0x1c00b80df10fa 0x12c40a140218002 0x8f2011ca69020e))) (q (q (w 0xd4c45d811b055e 0xf44193830706ce 0x1c00b80b5016e 0x4004802104a2) (w 0x99428e826a808f 0x3bc022802b0ce6 0xc9c0fc8353009e 0x9442ea824f07a2)) (q (w 0x1e7c00480030a7a 0x2c3441089e7105a 0x1ae441488171056 0x3a9a015c0010c62) (w 0x19cc10988bf0216 0x1de48a2853d1302 0xc9c1a9811b047a 0x412883d106ce)))) (q (q (q (w 0x9e4605805a80a3 0x8f402880558622 0xd9c3bc83530236 0x412883d1064e) (w 0x11c003802b012e 0x3464154402b8042 0xbd403d858b023e 0x219c11e8d031a1a)) (q (w 0x13c077811b040a 0xd9c0fc8353017a 0xac04283d1064e 0x5c02386310d72) (w 0x14f40108251000e 0x5d2015c0010006 0xca4136839d0306 0x15a2023c001065a))) (q (q (w 0x47c066858b1ac2 0x8640588d0300f6 0x81442a8d0d047a 0x13c077811b116a) (w 0xd4c01c8897228a 0x24dc1b381f90ef2 0x2c3403683d1064e 0x24c1058e511056)) (q (w 0x2401580471266 0x94400380170a7a 0xad2015c0010042 0x9440d28453063a) (w 0xe600080070056 0x44e883dd0e89 0x13e46c897e808f 0xd4c44f80ef008a))))) (q (q (q (q (w 0x2ec1e8832703f2 0x5c01c8e511056 0x2cc0108251000e 0x1c2010c0010056) (w 0x94401580210ff6 0x21ea010c001000e 0x20da015c0df092a 0xd9c63d89d1007a)) (q (w 0xb8c7c440398002 0x1461aa809f14e6 0x14f422d87490115 0x127c2e1853480b7) (w 0x216c02f8ecf0432 0x1794108823d05d6 0x18145c980ef0236 0x259c2f9914500b6))) (q (q (w 0x8142228c7500a2 0x14f41b38039113a 0x20ac3f988210baa 0xc1c45d83d112d2) (w 0x1d5c24a8017016a 0x431986b9105a 0x2bc0ac80a68073 0x44e880ed01ca)) (q (w 0x54c05389da80c3 0x11642fe805b059a 0x1b2c06340658002 0x2e4c1a083471c86) (w 0x31d4028896700ca 0x18444e8205088a 0xe34021885b0432 0x22ec01c824104aa)))) (q (q (q (w 0x2d44b4830707a2 0x1d5c3bb87f3092a 0x1ae441688211056 0x4319853d002e) (w 0x125401189648073 0x84003802b0072 0x46c13740238002 0x24cc01cc7e50057)) (q (w 0x40038023092a 0x222c63688808047 0x1ae44108a8b0006 0x1d2400e40658c6e) (w 0x11744e6886b00b6 0x7629e844b1656 0x3e6a033caa10361 0x16f4033406b8b36))) (q (q (w 0x2c40ac8ecf03d2 0x1ac43582190086 0x21a45c9810706ca 0x17cc00e88370af6) (w 0x132c28e884700ca 0xc445853d0d6e 0x20844f3882d0eee 0x205c41587f3161a)) (q (w 0x431b86b91052 0x21d40158fc48007 0x8401180070006 0x21fa001c00101be) (w 0xe06f80030122 0x1ae4416875700e5 0x4320401d8c6e 0x8c00e80028057)))))) (q (q (q (q (q (w 0x45401840038042 0x7544c2807d0d5a 0x37ec705842d154e 0x274447c88b9041e) (w 0x41e8845303f2 0x316c50f877c803b 0x6aa011c17d0536 0x41fc4ed8dfb068e)) (q (w 0x217410c802300be 0x95c021838d0156 0x18f42288a590482 0x14402e85f32282) (w 0x227c1028d0118ea 0xc1c45e83d1003a 0x1ddc3ab89490166 0x1fcc41089e7105a))) (q (q (w 0x8431986b91056 0x1c00b800310fa 0x76000845301be 0x14c2c587b11de5) (w 0x5e408f80db174e 0xe3411e820510ba 0x95c0778107113e 0x1f942d481ef0482)) (q (w 0x1d5c009805d0ff6 0x20844f3882d0eee 0x21f401086330d72 0x37c00380170006) (w 0x227a011c0010dd6 0x29b4150844b020a 0x1c400e81a500ea 0x2c344a480b30046)))) (q (q (q (w 0x8431986b91056 0x1c00b800310fa 0x5c027800101be 0x2040008003000e) (w 0xe00380170006 0xaa42c5804b1f45 0x197417882711662 0x1a9c6fc8c73006e)) (q (w 0x9441e8834b065e 0xe1425540078002 0x114c0e184790c8e 0x274440040178002) (w 0x246c10288a901fa 0x222429e84ed0d86 0x25bc31787b301be 0x88c0608991002e))) (q (q (w 0x7600080031342 0x221a006c00d022d 0x8600180df0446 0x280c4d18673000d) (w 0x147429e898f021e 0x46c4ac800912da 0xd9c111832706a6 0x154000825107a2)) (q (w 0x229c08d820512b2 0xd9c0fc877906a6 0x7400183d1064e 0x4111802104a2) (w 0x256422c828e800f 0x29a47528e1f020e 0xc1118007130e 0x2ba003c0010a7a))))) (q (q (q (q (w 0x218c462811f014e 0x112c0af851b1a72 0x20dc49f842f083a 0x16a40fc89d111f2) (w 0x147431a807507a2 0x2600080d7130e 0x1dbc47889e703b9 0x15a2010c8fb01f2)) (q (w 0x3748a281591956 0x8e000853d0d56 0x163c2c2881b1e41 0x3bc88486bb008a) (w 0x9041b3802306a2 0x117423084670042 0x146c18b8611118a 0x26541e8829104c6))) (q (q (w 0x97c339832b12ae 0x229c03a86350a3a 0x35c4c3898f0012 0x37c443803b12da) (w 0x4001801d000e 0x8600080388013 0x23141ec804300c1 0x7fc1898863114e)) (q (w 0xa440af81f5040a 0x1d41e8898f0012 0x35c4c3803b12da 0x37c4438021127e) (w 0x4001801d000e 0xd9c02d854e8013 0x8e00083d10a7a 0x16f454781a900b5)))) (q (q (q (w 0x333c23e83cd1726 0x429e802304ae 0x442402c89588047 0x8c07781070236) (w 0x24fc4f788c50a7a 0xec4b6851d0042 0x8e00080d7130e 0x20dc0768c7b0079)) (q (w 0x8c10288a713a2 0x147400489ef118a 0x35c4c3803b12da 0x37c4438021127e) (w 0x4001801d000e 0x5a400e80030292 0x1542003c001003a 0xf742a58985091e))) (q (q (w 0x268a004c00113a2 0x1fdc46c85e10b26 0x14741028e3f0eae 0xd4c49f88a701de) (w 0x94419381c9008e 0x261c1e8803b12da 0x2200ec00101ae 0x2600089d113be)) (q (w 0x263c0978013127d 0x14742c9908b115e 0x284c4d140218002 0x229c1028021144e) (w 0x35c4c3801d0012 0xec4b6897b07a2 0xc06f88871342 0x88c001c001000e))))))))) (q (q (q (q (q (q (q (w 0x191c00c823a8013 0x4001896f08a6 0xde407088c68033 0x6c00c841b136a) (w 0x1ecc06f8889000e 0x2400180c11322 0x422c00c40098002 0x1ecc4c88009134a)) (q (w 0x1c001801b0182 0x1c0b48002800f 0xc6403740038002 0x2601681c4800f) (w 0x2ba00cc6b10005 0xa00dc0010672 0xd2004c0010012 0xa1c11789d10672))) (q (q (w 0xd3a00ec0010e26 0x9ea011c331020e 0x592016c001064e 0x19f44e986990b1e) (w 0xd5404f8673143a 0xb443d883608063 0xffc2e2833708ba 0x43c08f8127118a)) (q (w 0x421c154403592da 0x5f402f8ce905ea 0xef401889a3006a 0x20d44f38ad3102e) (w 0x1fbc3f8879f0eae 0x2aa43fb87ed0fd6 0x43c4c782050b0e 0xc9c0168063114e)))) (q (q (q (w 0xc36a89870a3a 0x25b44ca82510012 0xc600080190076 0x47c09389271189) (w 0x16cc66783c4806b 0xf841f588c5140e 0xd410d80398baa 0x18c4c780c91346)) (q (w 0x25ec0188ea5064e 0xec00480030daa 0x8a018c0010032 0x148469c40238002) (w 0xd8402f814e806b 0xc9c3a687b902fa 0x1ccc12d8e2d0002 0x25b4087898f08c6))) (q (q (w 0x302c008403d825e 0x4ac1a180dd09c2 0xc36a85f30622 0x412883270046) (w 0xbd40b182a88023 0x80c399886304b6 0x43c4c7803d08c6 0xb401188a70022)) (q (w 0xec4b68031064e 0x400482510032 0x142c34380368023 0x2e40d084810146) (w 0xa540ea85b70a56 0x274419c801b0366 0x229a00dc001045e 0xb600c80010c82))))) (q (q (q (q (w 0x23c43bb876b0491 0x2c7c3fb8467004a 0x14745818f0d168e 0xd5404f82630c5e) (w 0xec008896d00ea 0x161c00482050032 0x96000802d0006 0x279c5aa804d0e45)) (q (w 0x1fac07880f50eae 0x2c0c78686bb0fee 0x1d41aa809f0c6a 0x81401d801112da) (w 0xb400185870012 0x400c897b004a 0x47c19b88c4804b 0x11743ab817d00ee))) (q (q (w 0x18d45818f0d0fee 0x8142c380251346 0xec4b680750006 0x25ec01680090022) (w 0x2392012c0010032 0x18bc13186090072 0xff4044402d92da 0x12ec28080c90e26)) (q (w 0x270c20a8ea311aa 0x182401689a30b62 0x3a9429e803b0022 0x644bd8025130e) (w 0x3545a1402d8002 0x26a4236854b0a86 0x944c3802d131e 0x400c897b0a7a)))) (q (q (q (w 0x10dc1e78c7e804b 0xf840fa83390d4a 0x8438e81210a96 0x1b54375859302e2) (w 0x23142ea89d1025e 0xec4b6851d02de 0x4401280090006 0x372016c0010032)) (q (w 0x17ec8138ba3033e 0x382c00f835102b6 0x83c1ff87070d4e 0x268c34190610672) (w 0x14740b788c5005a 0x17cc51f89f113b6 0x2401290d3131e 0x6401d896d0022))) (q (q (w 0x377200fc00113a2 0x1e7c4e0835b09ca 0x20543e187b90cbe 0xb2c2ab844b12d6) (w 0x6c43180a90a42 0x27c4279069118a 0x4bc03a899506aa 0x75411a82a30c6a)) (q (w 0x274451f82270672 0xc36a801f130e 0x94869898f0be6 0xec4b680110012) (w 0xd7a00dc0010032 0x8b41f0831904b6 0x24b421388630a6e 0x268c2da8713003a)))))) (q (q (q (q (q (w 0x7c4c38a3f0036 0x434c4c7812f13a2 0x25b40088009004a 0x6e00080190076) (w 0x761f5910d00ed 0xd200fc2050041 0x16941ad40218406 0x20ea016c355013e)) (q (w 0xb2c18b866f1596 0x270454884e5005a 0x34e43a68517138e 0x41a4092812f02fa) (w 0x2b8c225863500ea 0x136403f40318be6 0x3cfa01ac65f0a2e 0x271c4e0818109ca))) (q (q (w 0x25aa01bc355013e 0x1ee436c8f830d2e 0xd401b88330ede 0x3d40dd81bf037a) (w 0x1d4834812f01e2 0x145c01640358c6a 0x2a4459c84e512d6 0x1d4c18b89c71382)) (q (w 0xd483b8d110e9a 0x1d48348125025e 0x3c02440358c6a 0x19bc1b382df12b2) (w 0x90430082351dd2 0x844318031006a 0x1b548978ae30896 0x263c2f98553132a)))) (q (q (q (w 0x281c375863521a6 0x231451f905f025e 0x7c4c38075003a 0x9400d88a70006) (w 0x24008803b12da 0xa2007c0010032 0x2640588ddd0596 0xd9c197895906b6)) (q (w 0x27c22d85fb06a2 0x281c834899506aa 0x270427289c7001e 0x143409885170e9a) (w 0x4bc03a801d118a 0x18d440b84cb10c6 0x28fc3a987731672 0x9400d88a7003e))) (q (q (w 0x24008803b12da 0xa2010c0010032 0x95441d80298626 0x2e41cc83510482) (w 0x4c40108dfb13b6 0x34e424b850d08ba 0x281c46290d3131e 0x229c00f8a3f003a)) (q (w 0x218c3a689c70036 0x2ce431a88170996 0x1d40be87530ee6 0x24012812f0022) (w 0x400c803b12da 0x1bc40b286988063 0xa6422e850b0ce2 0x18d41aa809f16de))))) (q (q (q (q (w 0x1d4c40b874d13ce 0x344201ac07502fa 0x3d4013802d062e 0x145c24683490aba) (w 0x40c44ed80b9006a 0x218c018844b1bf6 0x2ce440b84e50996 0x1d4c4e389c10ee6)) (q (w 0xd5404f817d0e9a 0x41a4092812f132a 0x231451f905f0c6a 0x7c4c38075003a) (w 0x9400d88a70006 0x24008803b12da 0x5ea016c0010032 0x1d5c40d818106f6))) (q (q (w 0x1eec5868ad30f3e 0x1d4834812f0f86 0x204c34c40318c6a 0x1ea4226865f0db2) (w 0x3d40df81bd0e3e 0x190c45b403581e2 0x27044f3881709ca 0xd483b874d0ea6)) (q (w 0x276c05c850b0ce2 0x11742328dfb2062 0x27c1238cff0896 0x41a4092812f06aa) (w 0x218c82f863500ea 0x1f6c2b840358406 0x6dc0df808709ca 0x44201bc0f101ea)))) (q (q (q (w 0x90412a85f90052 0xb7c06840298002 0xa430282350cde 0x1dcc6fd89db0172) (w 0xdc83b87530042 0xc401a850d0a2e 0x3c016820310c6 0xd5404f86d5147e)) (q (w 0x434c4c785f3132a 0x261c462863520d2 0x1d400e801f140e 0x6c45380110006) (w 0xec012896d025e 0x3e00080090032 0x1562010c5311e29 0xf947b286990dda))) (q (q (w 0x4941aa809f06b6 0x139431a807520d2 0x3be40f84029825e 0xa428680cd0096) (w 0x218c058802120be 0x1dcc59c88170996 0x1d343a989c71382 0x41c08d907712b2)) (q (w 0x261c503800f01de 0x1d400e88c5003e 0x229c00880030c6a 0x944b6812f0036) (w 0x400c80090076 0x764e38ef8801f 0x8bc00e8021084d 0x218c36289870e26))))))) (q (q (q (q (q (q (w 0x2ce440b87f70996 0x1d4c3ab89c10ee6 0x263c03a817d0e9a 0x44001863521a6) (w 0x25b4097801b114e 0x268c004803b004a 0x460008019001e 0x7dc4c390731189)) (q (w 0x3c4d18011040a 0x2400c801b114e 0x60c0ae823c801f 0xdcc1c582590142) (w 0x46000832d113e 0x15c2aa82f10551 0x9d40e4825103de 0x8c0c189590002))) (q (q (w 0x24fc19682510652 0x6e0008019001e 0xe2c7de8183177d 0x24fc196897b06e6) (w 0x76000800f0032 0xd240138d3101b5 0xa3467f904b099a 0x168c3b787b9118a)) (q (w 0x3e5483480d30b3a 0x18bc03a8957132a 0x7423180090036 0x4c4c7803b12da) (w 0x24fc19683730306 0x7e000800f0032 0x231405f82b10e99 0x7c4d186f92096)))) (q (q (q (w 0x16a41b988a70306 0x25b400d8075003a 0x4c4c7832d0076 0x2400c800f127e) (w 0x11bc27740098002 0xfac019800f811a 0x14f406086731c72 0xe1c13180050c5e)) (q (w 0x66000809c8027 0x11a400c801300d1 0x2411180171d4a 0x2435b803f0002) (w 0x6e11180088027 0x7600089210011 0x25c4390800f1175 0x2a3404e826312ca))) (q (q (w 0x429e80c112ce 0x2234102891a803f 0x14f4390802b001e 0x3a9400f80c12162) (w 0x861318009002e 0x38e41f5800f117d 0x14f413180210ce6 0x30400b90b11d4a)) (q (w 0xac879400f8012 0x5ac00789811236 0x7c06090b10a7a 0x2a3400480171d4a) (w 0x22007c0010012 0x262a00fc00f029a 0x22010c001013a 0x82011c001151a))))) (q (q (q (q (w 0x4c0078023003e 0x225a007c0090036 0x2b448d82050056 0x42c4007893309da) (w 0x24060853d002e 0x3e000801b0026 0x227c10288f1168d 0x1e043c183390186)) (q (w 0xc4c18b82190862 0xa4442e846108ce 0x25dc28e815f0c22 0xf941f0896300ea) (w 0x38e41f588bd07d2 0x413186290ce6 0x14841a2881c802f 0x87c21c885d0626))) (q (q (w 0x5c4b9871b043a 0x38e41f083eb117a 0x2f2c4bf89630ce6 0x13b41318003013a) (w 0x2406089750c52 0xcbc13440178002 0xce412a891505f2 0x1c4427689d10c56)) (q (w 0x24d200fc0010012 0x4c00d800f002e 0x2484002400f813e 0x1a2009c0010012) (w 0xe1c009908b0032 0x1faa009c009001e 0x243200bc91d01fe 0x8142c38017000e)))) (q (q (q (w 0x13b4388801f113a 0x28d4314801d0016 0x30400190d304c6 0x4c097816b0012) (w 0x1e000801b001e 0x31a005cbcb0011 0x274419c8915065e 0x22bc1f0886121e6)) (q (w 0x5ac2c981711416 0x5bc46084ed025e 0x5e00080c10a3a 0x228c87986930d89) (w 0x259c00b8993003e 0x6c00384ed0016 0xc009816b025e 0x400780090182))) (q (q (w 0x2454683da800f 0x25c2009c0010aa6 0x2c4b28dc1050a 0x434c131862909da) (w 0x3c009812f0012 0x4e00080070036 0x1c0098a8d1301 0x1e00080090182)) (q (w 0x2ce410287f10d89 0xeac00f8b25112e 0x24cc231908b1286 0x24e400780030016) (w 0x1c27684690182 0x13b405680010012 0x1e0008009000e 0x1adc01f800d027d)))))) (q (q (q (q (w 0x241bc832d0306 0x4fc004400f8002 0xcb400689628027 0x8f200bc00106f2) (w 0xcb4006401990ee 0x22ba006c00106f2 0x47c0ab82051de6 0x16a4133809d0022)) (q (w 0x5c007800d0a3a 0xcb40c180130016 0x4004800706f2 0x28bc0a88018801f) (w 0x41bc832d0816 0x54480a88ba8023 0x227443b8587047a 0x142d481ef04ce))) (q (q (w 0x2c19681830006 0x16000800906f2 0x96c052858b1de1 0xda438880c50b0e) (w 0x6bc1c5806910d2 0xe1c845851d0b52 0x4c858832d0006 0x3641bc800b0182)) (q (w 0x5e00080050012 0x1fcc0b78ab31119 0x90414b87750a3a 0x8f436d825b02a2) (w 0x99c43b81f306d2 0x5c03a85a903de 0x42c40078553000a 0x36406080030016)))) (q (q (q (w 0x241bc832d0306 0xe00080070026 0xc1aa801512e5 0xcb40c18013001a) (w 0x4004800706f2 0x3e02083da800b 0x410c7ca85a3117d 0xf2413389651316)) (q (w 0x60c01780050016 0xd540018379065a 0x560008009000e 0x3140fb858b1365) (w 0x1c4423180751142 0x259445f85a90716 0x5452188310022 0x34002802f001e))) (q (w 0x60c00980030016 0x1c1aa832d06f2 0x10012 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h44 h56 h58 h59 h64 h96 h106 h108 h110 h114 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2544196 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3792,(R u1 Z5 1),(R u1 Z5 1)⟩,Z786,Z1591,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z176,Z3933,Z176,Z176⟩,Z982,Z1810,Z2832⟩,⟨⟨(R u106 Z489 106),Z4020,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1157 85),(R u101 Z1996 101),(R Z3259 u123 123)⟩,⟨⟨Z593,Z4134,Z593,Z593⟩,Z1428,Z2333,Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z815 96),(R u96 Z1642 96),(R Z2646 u123 123)⟩,⟨⟨Z284,Z3952,Z284,Z284⟩,Z1028,Z1854,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z513,Z4041,Z513,Z513⟩,(R u96 Z1216 96),(R u56 Z2030 56),Z3318⟩,⟨⟨Z647,Z4165,Z647,Z647⟩,(R (R Z1470 u25 25) u61 61),Z2399,Z3591⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,Z883,(R u37 (R u1 Z1672 1) 37),Z2681⟩,⟨⟨Z346,Z3974,Z346,Z346⟩,(R u85 Z1066 85),(R u101 Z1895 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z541,Z4063,Z541,Z541⟩,Z1322,(R u121 (R u106 Z2100 106) 121),Z3403⟩,⟨Z687,(R u96 Z1527 96),Z2425,Z3658⟩⟩,⟨⟨⟨Z149,Z3911,Z149,Z149⟩,Z944,Z1771,(R u56 Z2768 56)⟩,⟨⟨(R u65 Z440 65),Z3997,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1107 85),(R u101 Z1937 101),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z560,Z4102,Z560,Z560⟩,(R (R Z1367 u25 25) u59 59),(R (R Z2217 u108 108) u123 123),Z3467⟩,⟨Z757,Z1553,(R (R Z2460 u44 44) u64 64),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R u65 Z22 65),(R u65 Z22 65)⟩,Z795,Z1597,Z2594⟩,⟨⟨Z180,Z3938,Z180,Z180⟩,Z988,Z1817,Z2852⟩,⟨⟨Z496,Z4025,Z496,Z496⟩,(R u85 Z1168 85),(R u101 Z2000 101),Z3291⟩,⟨⟨Z612,Z4139,Z612,Z612⟩,(R u96 Z1432 96),(R Z2354 u42 42),Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z820 96),(R u96 Z1647 96),(R u56 Z2654 56)⟩,⟨⟨(R Z296 u69 69),Z3959,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1036,Z1867,(R u121 Z2942 121)⟩,⟨⟨Z519,Z4047,Z519,Z519⟩,(R u96 Z1225 96),Z2044,Z3323⟩,⟨Z657,(R u85 Z1487 85),Z2409,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3896,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z908 u50 50),(R u101 (R u65 Z1704 65) 101),(R u114 Z2688 114)⟩,⟨⟨Z395,Z3980,Z395,Z395⟩,(R u85 (R Z1075 u69 69) 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z3137 121)⟩,⟨⟨Z545,Z4083,Z545,Z545⟩,Z1331,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3424⟩,⟨Z697,Z1533,Z2429,Z3665⟩⟩,⟨⟨⟨Z155,Z3918,Z155,Z155⟩,Z957,Z1782,(R u114 Z2797 114)⟩,⟨⟨(R u65 Z447 65),Z4003,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1111 85),Z1958,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z564,Z4108,Z564,Z564⟩,(R Z1389 u123 123),(R Z2222 u123 123),Z3491⟩,⟨Z771,Z1571,(R (R Z2483 u108 108) u110 110),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,Z807,(R u96 Z1633 96),(R Z2619 u59 59)⟩,⟨⟨Z184,Z3942,Z184,Z184⟩,Z1001,(R Z1839 u44 44),(R Z2856 u120 120)⟩,⟨⟨(R u106 Z500 106),Z4031,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1180,(R u56 Z2017 56),(R u96 Z3297 96)⟩,⟨⟨(R Z616 u108 108),Z4152,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1436,Z2387,Z3568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,Z825,(R u96 Z1653 96),(R u56 Z2664 56)⟩,⟨⟨Z331,Z3963,Z331,Z331⟩,Z1040,(R u37 Z1873 37),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z525,Z4052,Z525,Z525⟩,(R u121 Z1271 121),Z2052,Z3333⟩,⟨(R Z669 u69 69),Z1500,Z2414,Z3644⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3900,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u114 Z924 114),(R u114 Z1750 114),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z403,Z3984,Z403,Z403⟩,(R u21 Z1080 21),(R u37 Z1908 37),(R u121 Z3150 121)⟩,⟨⟨Z550,Z4089,Z550,Z550⟩,(R Z1339 u122 122),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3434⟩,⟨(R Z720 u110 110),(R u96 Z1539 96),Z2433,Z3677⟩⟩,⟨⟨⟨Z159,Z3922,Z159,Z159⟩,Z968,Z1796,Z2806⟩,⟨⟨Z460,Z4011,Z460,Z460⟩,(R u21 Z1131 21),(R u37 Z1969 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z570,Z4113,Z570,Z570⟩,(R Z1393 u123 123),(R (R Z2299 u41 41) u61 61),Z3510⟩,⟨Z775,(R u96 Z1582 96),(R (R Z2487 u108 108) u110 110),Z3761⟩⟩⟩,⟨⟨⟨⟨Z35,Z3830,Z35,Z35⟩,(R u96 Z811 96),(R u96 Z1637 96),(R Z2641 u123 123)⟩,⟨⟨Z188,Z3947,Z188,Z188⟩,(R Z1014 u28 28),(R Z1843 u44 44),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u106 Z504 106),Z4036,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u56 Z1201 56),(R u56 Z2025 56),(R u96 Z3306 96)⟩,⟨⟨Z622,Z4158,Z622,Z622⟩,Z1440,Z2391,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R u65 Z862 65) 85),(R u96 Z1657 96),(R Z2671 u50 50)⟩,⟨⟨Z335,Z3968,Z335,Z335⟩,(R u85 Z1060 85),(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z532,Z4058,Z532,Z532⟩,Z1282,(R Z2062 u120 120),Z3341⟩,⟨Z675,Z1518,Z2418,Z3652⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3905,(R u65 Z129 65),(R u65 Z129 65)⟩,Z930,(R u114 (R u106 Z1755 106) 114),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z408 1),Z3991,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1103 85),Z1931,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z556,Z4098,Z556,Z556⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3446⟩,⟨Z730,Z1543,Z2444,Z3718⟩⟩,⟨⟨⟨Z172,Z3927,Z172,Z172⟩,Z972,Z1800,(R u56 Z2814 56)⟩,⟨⟨Z473,Z4015,Z473,Z473⟩,(R u21 Z1143 21),(R u101 Z1986 101),Z3239⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4128,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1424,(R u101 Z2320 101),Z3517⟩,⟨Z779,(R u96 Z1586 96),(R u114 Z2580 114),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3795,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z788,Z1592,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z177,Z3934,Z177,Z177⟩,Z983,Z1811,Z2849⟩,⟨⟨Z491,Z4021,Z491,Z491⟩,(R u85 Z1159 85),(R u101 Z1997 101),(R Z3260 u123 123)⟩,⟨⟨Z594,Z4135,Z594,Z594⟩,Z1429,Z2343,Z3525⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,Z816,(R u96 Z1643 96),Z2647⟩,⟨⟨Z287,Z3954,Z287,Z287⟩,Z1029,Z1863,(R u121 Z2939 121)⟩,⟨⟨Z515,Z4043,Z515,Z515⟩,(R u96 Z1219 96),(R u56 Z2031 56),Z3319⟩,⟨⟨Z648,Z4166,Z648,Z648⟩,(R u85 Z1475 85),Z2401,Z3602⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,Z894,(R u101 (R u65 Z1692 65) 101),Z2682⟩,⟨⟨Z353,Z3976,Z353,Z353⟩,(R u85 Z1068 85),(R u101 Z1896 101),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z542,Z4064,Z542,Z542⟩,Z1325,(R u121 Z2102 121),Z3408⟩,⟨Z689,(R u96 Z1529 96),Z2426,Z3660⟩⟩,⟨⟨⟨Z150,Z3915,Z150,Z150⟩,Z945,Z1773,(R u56 Z2769 56)⟩,⟨⟨(R u65 Z441 65),Z3998,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1108 85),(R u101 Z1938 101),(R Z3206 u122 122)⟩,⟨⟨Z561,Z4104,Z561,Z561⟩,Z1369,(R (R Z2219 u108 108) u123 123),Z3469⟩,⟨Z762,Z1565,(R (R Z2461 u44 44) u64 64),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z798 u32 32),Z1598,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z181,Z3939,Z181,Z181⟩,Z989,Z1818,(R Z2853 u120 120)⟩,⟨⟨Z497,Z4027,Z497,Z497⟩,(R u85 Z1169 85),Z2009,Z3293⟩,⟨⟨(R Z613 u108 108),Z4140,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u96 Z1433 96),Z2382,Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,Z821,(R u96 Z1648 96),Z2655⟩,⟨⟨(R Z298 u69 69),Z3960,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1037,(R Z1868 u108 108),(R u121 Z2943 121)⟩,⟨⟨Z520,Z4048,Z520,Z520⟩,(R Z1231 u120 120),Z2046,Z3325⟩,⟨Z660,(R u85 Z1490 85),Z2411,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3897,(R u65 Z116 65),(R u65 Z116 65)⟩,Z920,Z1712,(R u114 Z2689 114)⟩,⟨⟨Z400,Z3981,Z400,Z400⟩,Z1076,Z1905,(R u121 Z3138 121)⟩,⟨⟨Z546,Z4084,Z546,Z546⟩,(R Z1336 u122 122),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3427⟩,⟨Z698,Z1536,Z2430,Z3666⟩⟩,⟨⟨⟨Z156,Z3919,Z156,Z156⟩,Z959,Z1785,(R u114 Z2798 114)⟩,⟨⟨(R u65 Z450 65),Z4004,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1112 85),(R u37 Z1959 37),Z3211⟩,⟨⟨Z565,Z4109,Z565,Z565⟩,(R Z1390 u123 123),Z2276,Z3495⟩,⟨Z772,Z1572,(R (R Z2484 u108 108) u110 110),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,Z808,(R u96 Z1634 96),Z2626⟩,⟨⟨Z185,Z3943,Z185,Z185⟩,(R Z1010 u28 28),(R Z1840 u44 44),(R u56 Z2865 56)⟩,⟨⟨(R u106 Z501 106),Z4032,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1182,(R u56 Z2019 56),(R u96 Z3300 96)⟩,⟨⟨(R Z617 u108 108),Z4153,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u96 Z1437 96),Z2388,Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,Z830,(R u96 Z1654 96),(R u56 Z2665 56)⟩,⟨⟨Z332,Z3964,Z332,Z332⟩,Z1041,(R u37 Z1874 37),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z528,Z4053,Z528,Z528⟩,(R u121 Z1274 121),Z2055,Z3335⟩,⟨(R Z670 u69 69),Z1506,Z2415,Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3901,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u114 Z925 114),(R u114 (R u106 Z1752 106) 114),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z404,Z3985,Z404,Z404⟩,(R u21 Z1081 21),(R u37 Z1910 37),Z3155⟩,⟨⟨Z551,Z4090,Z551,Z551⟩,(R Z1340 u122 122),Z2170,Z3436⟩,⟨(R Z721 u110 110),(R u96 Z1540 96),Z2434,Z3680⟩⟩,⟨⟨⟨Z160,Z3923,Z160,Z160⟩,Z969,Z1797,(R u56 Z2811 56)⟩,⟨⟨Z462,Z4012,Z462,Z462⟩,(R u21 Z1133 21),(R u37 Z1971 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z576,Z4124,Z576,Z576⟩,(R u96 Z1421 96),(R u101 Z2313 101),Z3512⟩,⟨Z776,(R u96 Z1583 96),(R u121 (R u114 Z2516 114) 121),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,Z812,(R u96 Z1638 96),(R Z2642 u123 123)⟩,⟨⟨Z190,Z3948,Z190,Z190⟩,(R Z1015 u28 28),(R Z1844 u44 44),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u106 Z505 106),Z4037,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1203 u32 32),Z2026,(R u96 Z3309 96)⟩,⟨⟨(R Z642 u5 5),Z4159,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1444,Z2392,Z3577⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,(R u85 (R u65 Z868 65) 85),(R u96 Z1658 96),(R u114 Z2675 114)⟩,⟨⟨Z343,Z3969,Z343,Z343⟩,(R u85 Z1061 85),(R u101 Z1889 101),Z3096⟩,⟨⟨Z533,Z4059,Z533,Z533⟩,Z1288,(R Z2063 u120 120),Z3351⟩,⟨Z682,Z1519,Z2420,Z3653⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3906,(R u65 Z130 65),(R u65 Z130 65)⟩,Z936,(R u114 (R u106 Z1758 106) 114),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3992,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u85 Z1104 85),(R u101 Z1932 101),Z3186⟩,⟨⟨Z557,Z4099,Z557,Z557⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3449⟩,⟨Z747,Z1544,(R (R Z2456 u44 44) u64 64),Z3719⟩⟩,⟨⟨⟨Z173,Z3928,Z173,Z173⟩,Z979,Z1801,(R u56 Z2815 56)⟩,⟨⟨Z476,Z4016,Z476,Z476⟩,(R u21 Z1144 21),(R u101 Z1987 101),Z3245⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4130,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u96 Z1425 96),(R u101 Z2322 101),Z3519⟩,⟨Z781,(R u96 Z1587 96),(R u114 Z2583 114),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,Z790,Z1595,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z178,Z3935,Z178,Z178⟩,Z984,Z1813,Z2850⟩,⟨⟨(R u106 Z492 106),Z4022,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1166 85),(R u101 Z1998 101),(R Z3262 u123 123)⟩,⟨⟨Z596,Z4136,Z596,Z596⟩,Z1430,Z2344,Z3540⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u96 Z817 96),(R u96 Z1644 96),(R u56 Z2652 56)⟩,⟨⟨Z288,Z3955,Z288,Z288⟩,Z1030,(R Z1865 u108 108),(R u121 Z2940 121)⟩,⟨⟨Z516,Z4044,Z516,Z516⟩,Z1220,Z2033,Z3321⟩,⟨⟨Z650,Z4167,Z650,Z650⟩,(R u85 Z1481 85),Z2406,Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R u1 Z103 1),(R u1 Z103 1)⟩,Z897,(R u101 (R u65 Z1698 65) 101),Z2683⟩,⟨⟨Z379,Z3978,Z379,Z379⟩,(R u85 Z1069 85),(R u101 Z1898 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z543,Z4079,Z543,Z543⟩,Z1326,(R u121 Z2106 121),Z3417⟩,⟨Z692,(R u96 Z1530 96),Z2427,Z3661⟩⟩,⟨⟨⟨Z151,Z3916,Z151,Z151⟩,Z954,Z1774,(R Z2778 u50 50)⟩,⟨⟨(R u65 Z443 65),Z3999,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1109 85),(R u101 Z1941 101),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z562,Z4105,Z562,Z562⟩,Z1370,(R (R Z2220 u108 108) u123 123),Z3470⟩,⟨Z764,Z1566,Z2481,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,Z805,Z1599,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z182,Z3940,Z182,Z182⟩,Z995,Z1819,(R Z2854 u120 120)⟩,⟨⟨(R u106 Z498 106),Z4028,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u85 Z1170 85),Z2011,(R u96 Z3294 96)⟩,⟨⟨(R Z614 u108 108),Z4149,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1434,Z2383,Z3563⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z822 96),(R u96 Z1650 96),Z2656⟩,⟨⟨Z308,Z3961,Z308,Z308⟩,Z1038,(R Z1869 u108 108),(R u121 Z2944 121)⟩,⟨⟨Z521,Z4049,Z521,Z521⟩,(R u121 Z1265 121),Z2048,Z3327⟩,⟨(R Z665 u69 69),(R u85 Z1493 85),Z2412,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3898,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u114 Z922 114),(R (R Z1737 u42 42) u50 50),Z2693⟩,⟨⟨Z401,Z3982,Z401,Z401⟩,(R u21 Z1077 21),(R u37 Z1906 37),(R u121 Z3143 121)⟩,⟨⟨Z547,Z4085,Z547,Z547⟩,(R Z1337 u122 122),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3432⟩,⟨Z703,(R u96 Z1537 96),Z2431,Z3668⟩⟩,⟨⟨⟨Z157,Z3920,Z157,Z157⟩,Z962,Z1788,Z2799⟩,⟨⟨Z455,Z4006,Z455,Z455⟩,Z1128,(R u37 Z1960 37),Z3231⟩,⟨⟨Z566,Z4111,Z566,Z566⟩,(R Z1391 u123 123),(R u37 Z2278 37),Z3505⟩,⟨Z773,Z1573,(R Z2485 u110 110),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z809 96),(R u96 Z1635 96),Z2630⟩,⟨⟨Z186,Z3944,Z186,Z186⟩,(R Z1011 u28 28),Z1841,(R u56 Z2869 56)⟩,⟨⟨Z502,Z4033,Z502,Z502⟩,(R u56 Z1189 56),Z2022,Z3302⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,(R u96 Z1438 96),Z2389,Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R u1 Z836 1) 21),(R u96 Z1655 96),(R u56 Z2666 56)⟩,⟨⟨Z333,Z3965,Z333,Z333⟩,(R u21 Z1044 21),(R u37 Z1875 37),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z530,Z4055,Z530,Z530⟩,(R u121 Z1277 121),(R Z2058 u120 120),Z3337⟩,⟨Z671,Z1507,Z2416,Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3902,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u114 Z927 114),(R u106 Z1753 106),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z405,Z3986,Z405,Z405⟩,(R u21 Z1083 21),(R u37 Z1911 37),Z3158⟩,⟨⟨Z554,Z4092,Z554,Z554⟩,Z1341,Z2188,Z3437⟩,⟨(R Z723 u110 110),(R u96 Z1541 96),Z2435,Z3690⟩⟩,⟨⟨⟨Z161,Z3924,Z161,Z161⟩,Z970,Z1798,(R u56 Z2812 56)⟩,⟨⟨Z470,Z4013,Z470,Z470⟩,(R u21 Z1141 21),Z1983,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z586 u28 28),Z4126,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1422,(R u101 Z2316 101),Z3514⟩,⟨Z777,(R u96 Z1584 96),(R u114 Z2577 114),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3832,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 Z813 96),(R u96 Z1639 96),(R Z2644 u123 123)⟩,⟨⟨Z191,Z3949,Z191,Z191⟩,Z1018,Z1845,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z506,Z4038,Z506,Z506⟩,(R u96 Z1213 96),(R u56 Z2028 56),(R Z3311 u120 120)⟩,⟨⟨(R Z644 u5 5),Z4160,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1447,Z2394,Z3578⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,(R u85 (R u65 Z873 65) 85),Z1659,(R u114 Z2676 114)⟩,⟨⟨Z344,Z3971,Z344,Z344⟩,(R u85 Z1062 85),(R u101 Z1891 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z538,Z4060,Z538,Z538⟩,(R (R Z1309 u25 25) u28 28),(R u121 (R u106 Z2093 106) 121),Z3352⟩,⟨Z683,Z1520,Z2421,Z3654⟩⟩,⟨⟨⟨Z139,Z3908,Z139,Z139⟩,Z941,Z1765,Z2753⟩,⟨⟨(R u65 Z434 65),Z3993,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1105 85),(R u101 Z1934 101),Z3193⟩,⟨⟨Z558,Z4100,Z558,Z558⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3456⟩,⟨Z749,Z1545,(R (R Z2458 u44 44) u64 64),Z3721⟩⟩,⟨⟨⟨Z174,Z3930,Z174,Z174⟩,Z980,Z1808,Z2823⟩,⟨⟨(R Z484 u42 42),Z4017,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1154,(R u101 Z1988 101),Z3252⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4131,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u96 Z1426 96),(R Z2325 u110 110),Z3521⟩,⟨Z782,(R u96 Z1588 96),(R u114 Z2586 114),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,Z792,Z1596,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z179,Z3937,Z179,Z179⟩,Z985,Z1814,Z2851⟩,⟨⟨(R u106 Z495 106),Z4024,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u85 Z1167 85),(R u101 Z1999 101),(R Z3263 u123 123)⟩,⟨⟨Z605,Z4138,Z605,Z605⟩,(R u96 Z1431 96),Z2345,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z819 96),(R u96 Z1646 96),(R u56 Z2653 56)⟩,⟨⟨Z290,Z3958,Z290,Z290⟩,Z1035,(R Z1866 u108 108),(R u121 Z2941 121)⟩,⟨⟨Z518,Z4045,Z518,Z518⟩,(R u96 Z1222 96),Z2042,Z3322⟩,⟨Z656,(R u85 Z1482 85),Z2408,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3895,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z906 u50 50),(R u101 (R u65 Z1703 65) 101),(R u114 Z2687 114)⟩,⟨⟨Z382,Z3979,Z382,Z382⟩,(R u85 Z1073 85),(R u101 Z1901 101),(R u121 Z3132 121)⟩,⟨⟨Z544,Z4080,Z544,Z544⟩,Z1328,(R u106 Z2152 106),Z3422⟩,⟨Z695,Z1532,Z2428,Z3663⟩⟩,⟨⟨⟨Z152,Z3917,Z152,Z152⟩,Z956,Z1775,(R u114 Z2796 114)⟩,⟨⟨(R u65 Z446 65),Z4000,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1110 85),(R Z1957 u110 110),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z563,Z4107,Z563,Z563⟩,Z1375,(R (R Z2221 u108 108) u123 123),Z3488⟩,⟨Z766,Z1569,(R (R Z2482 u108 108) u110 110),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z806 96),Z1605,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z183,Z3941,Z183,Z183⟩,Z999,Z1825,(R Z2855 u120 120)⟩,⟨⟨Z499,Z4029,Z499,Z499⟩,(R u85 Z1171 85),Z2016,Z3296⟩,⟨⟨(R Z615 u108 108),Z4151,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1435,Z2385,Z3564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z823 96),(R u96 Z1651 96),Z2657⟩,⟨⟨Z309,Z3962,Z309,Z309⟩,Z1039,(R Z1870 u108 108),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z522,Z4051,Z522,Z522⟩,(R u121 Z1268 121),Z2050,Z3328⟩,⟨(R Z666 u69 69),Z1496,Z2413,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3899,(R u65 Z118 65),(R u65 Z118 65)⟩,Z923,(R u106 Z1749 106),(R Z2698 u120 120)⟩,⟨⟨Z402,Z3983,Z402,Z402⟩,(R u21 Z1078 21),(R u37 Z1907 37),(R u121 Z3144 121)⟩,⟨⟨Z548,Z4086,Z548,Z548⟩,(R Z1338 u122 122),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3433⟩,⟨Z709,(R u96 Z1538 96),Z2432,Z3670⟩⟩,⟨⟨⟨Z158,Z3921,Z158,Z158⟩,Z967,Z1791,(R Z2803 u120 120)⟩,⟨⟨Z459,Z4008,Z459,Z459⟩,Z1129,(R u37 Z1961 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z567,Z4112,Z567,Z567⟩,(R Z1392 u123 123),(R u37 Z2285 37),Z3508⟩,⟨Z774,(R u96 Z1580 96),(R Z2486 u108 108),Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3829,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z810,(R u96 Z1636 96),Z2636⟩,⟨⟨Z187,Z3945,Z187,Z187⟩,(R Z1013 u28 28),(R Z1842 u44 44),(R u56 Z2875 56)⟩,⟨⟨(R u106 Z503 106),Z4034,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u56 Z1195 56),(R u56 Z2023 56),(R u96 Z3303 96)⟩,⟨⟨Z621,Z4157,Z621,Z621⟩,(R u96 Z1439 96),Z2390,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R u1 Z842 1) 21),(R u96 Z1656 96),Z2667⟩,⟨⟨Z334,Z3967,Z334,Z334⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1876 37),Z3052⟩,⟨⟨Z531,Z4056,Z531,Z531⟩,(R u121 Z1280 121),(R Z2060 u120 120),Z3339⟩,⟨Z672,Z1517,Z2417,Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3904,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u114 Z929 114),(R u114 Z1754 114),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z406,Z3990,Z406,Z406⟩,(R u21 Z1085 21),(R u37 Z1913 37),Z3178⟩,⟨⟨Z555,Z4097,Z555,Z555⟩,Z1358,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3439⟩,⟨Z724,(R u96 Z1542 96),Z2439,Z3716⟩⟩,⟨⟨⟨Z164,Z3926,Z164,Z164⟩,Z971,Z1799,(R u56 Z2813 56)⟩,⟨⟨Z471,Z4014,Z471,Z471⟩,(R u21 Z1142 21),(R u101 Z1985 101),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z587 u44 44),Z4127,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1423,(R u101 Z2317 101),Z3515⟩,⟨Z778,(R u96 Z1585 96),(R u114 Z2579 114),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,Z814,(R u96 Z1641 96),(R Z2645 u123 123)⟩,⟨⟨Z247,Z3951,Z247,Z247⟩,Z1021,Z1848,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z512,Z4040,Z512,Z512⟩,Z1214,Z2029,Z3317⟩,⟨⟨Z645,Z4161,Z645,Z645⟩,(R u21 Z1449 21),Z2395,Z3579⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1666 1) 37),(R u114 Z2677 114)⟩,⟨⟨Z345,Z3972,Z345,Z345⟩,(R u85 Z1065 85),(R u101 Z1894 101),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z539,Z4062,Z539,Z539⟩,Z1319,(R u121 (R u106 Z2096 106) 121),Z3395⟩,⟨Z684,(R Z1524 u32 32),Z2424,Z3656⟩⟩,⟨⟨⟨Z141,Z3909,Z141,Z141⟩,Z943,Z1770,(R u56 Z2767 56)⟩,⟨⟨(R u65 Z437 65),Z3994,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1106 85),(R u101 Z1935 101),Z3199⟩,⟨⟨Z559,Z4101,Z559,Z559⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2196 u41 41) u59 59),Z3458⟩,⟨Z751,Z1546,(R Z2459 u64 64),Z3722⟩⟩,⟨⟨⟨Z175,Z3931,Z175,Z175⟩,Z981,Z1809,Z2824⟩,⟨⟨Z488,Z4018,Z488,Z488⟩,(R u85 Z1156 85),(R u101 Z1995 101),(R Z3258 u123 123)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4132,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u96 Z1427 96),Z2332,Z3522⟩,⟨Z784,(R u96 Z1589 96),(R (R u114 Z2588 114) u122 122),Z3791⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
