import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 57349) (lf 57349)) (node (lf 86441664234464075638292494) (lf 12885426211) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 12819325083) (lf 12839492372788972978204)) (node (node (lf 84122371432581) (lf 3457327) (lf 84122371432581) (lf 84122371432581)) (node (lf 1859747) (lf 16643981366) (lf 1859747) (lf 1859747)) (lf 11806208975238779502624) (lf 128108608413863)) (node (node (lf 12013756563) (lf 3162463) (lf 12013756563) (lf 12013756563)) (node (lf 385059) (lf 131956831289446) (lf 385059) (lf 385059)) (lf 12101424440460528091144) (lf 68726792429613)) (node (node (lf 88520954929289) (lf 136349106503696) (lf 88520954929289) (lf 88520954929289)) (lf 97318524493969) (lf 1712209) (lf 17181909224))) (node (node (node (lf 1089541) (lf 3293455) (lf 1089541) (lf 1089541)) (node (lf 855771350710796430) (lf 1925155) (lf 855771350710796430) (lf 855771350710796430)) (lf 68723839311901) (lf 53332690034775)) (node (node (lf 9887797121270329483268) (lf 3359035) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 125905424130181) (lf 14362001475) (lf 125905424130181) (lf 125905424130181)) (lf 7121298999747529801888) (lf 57731273269289)) (node (node (lf 10537312403) (lf 3539301) (lf 10537312403) (lf 10537312403)) (lf 7315234853) (lf 630851) (lf 9298226494919463764140)) (node (node (lf 10404369013426501148690) (lf 126454038577176) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8855301943827497320616) (lf 114912858284177) (lf 1711436585126035516))) (node (node (node (lf 13221666949) (lf 3473689) (lf 13221666949) (lf 13221666949)) (node (lf 53328528744465) (lf 123156577386536) (lf 53328528744465) (lf 53328528744465)) (lf 139101174472877) (lf 123709890896033)) (node (node (lf 87420906365063) (lf 3522881) (lf 87420906365063) (lf 87420906365063)) (node (lf 127005338427527) (lf 16912449603) (lf 127005338427527) (lf 127005338427527)) (lf 11953940561512599404548) (lf 132506789404873)) (node (node (lf 47830433718291) (lf 3408249) (lf 47830433718291) (lf 47830433718291)) (lf 7449485359) (lf 6241787981) (lf 8855513644349823500462)) (node (node (lf 85837127537679366701088780) (lf 117658213859356) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 103916265447573) (lf 8855446076609906966672) (lf 140754267521214))) (node (node (node (lf 7305658333200028598407) (lf 3211559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106113677893777) (lf 12080472116) (lf 106113677893777) (lf 106113677893777)) (lf 35738356146207) (lf 1603340847750348836)) (node (node (lf 114910844559501) (lf 3244363) (lf 114910844559501) (lf 114910844559501)) (node (lf 128104447402149) (lf 131955757547606) (lf 128104447402149) (lf 128104447402149)) (lf 118211393167559) (lf 9150666052579048063144)) (node (node (lf 118208171532435) (lf 85771570872336) (lf 118208171532435) (lf 118208171532435)) (lf 1450033) (lf 15906480269) (lf 9445818464107209818288)) (node (node (lf 121508719730829) (lf 13087522846) (lf 121508719730829) (lf 121508719730829)) (lf 106115288604825) (lf 14430027926) (lf 141304224751809)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 88521357615255) (lf 1335363) (lf 88521357615255) (lf 88521357615255)) (lf 9224227824150620029082) (lf 16980353243)) (node (node (lf 110511187370117) (lf 3309873) (lf 110511187370117) (lf 110511187370117)) (node (lf 29139809902597) (lf 109964048269376) (lf 29139809902597) (lf 29139809902597)) (lf 1441187619047604256) (lf 1071984270166999206)) (node (node (lf 29138736029715) (lf 3318163) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417379) (lf 16108052592) (lf 1417379) (lf 1417379)) (lf 12101532530700077006856) (lf 139104396091621)) (node (node (lf 720660063086346376) (lf 10200834072) (lf 720660063086346376) (lf 720660063086346376)) (lf 132503030849681) (lf 53331750412305) (lf 140754200363192))) (node (node (node (lf 1409392645) (lf 3178773) (lf 1409392645) (lf 1409392645)) (node (lf 35736342749213) (lf 16107462768) (lf 35736342749213) (lf 35736342749213)) (lf 95507501207548606221221916) (lf 53332689936415)) (node (node (lf 95118293082253) (lf 3195197) (lf 95118293082253) (lf 95118293082253)) (node (lf 6641602578041397330052) (lf 15301640259) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9445602264933327044768) (lf 66527500738633)) (node (node (lf 10537345173) (lf 3309933) (lf 10537345173) (lf 10537345173)) (lf 11879686285) (lf 12175328519692063703106) (lf 13503521126143666995278)) (node (node (lf 120407060603027) (lf 136349643374616) (lf 120407060603027) (lf 120407060603027)) (lf 12550824083) (lf 123709085556937) (lf 139105067180221))) (node (node (node (lf 1543577607) (lf 3277083) (lf 1543577607) (lf 1543577607)) (node (lf 88521357631633) (lf 131952670539816) (lf 88521357631633) (lf 88521357631633)) (lf 139100905971869) (lf 140752589652128)) (node (node (lf 96217938911367) (lf 3227973) (lf 96217938911367) (lf 96217938911367)) (node (lf 1035923583015338118) (lf 125357748158536) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 13490495621) (lf 128108608430249)) (node (node (lf 30238247673863) (lf 3506553) (lf 30238247673863) (lf 30238247673863)) (lf 4228243471) (lf 7315628109) (lf 13577312605488510992464)) (node (node (lf 88521223397525) (lf 10469859356) (lf 88521223397525) (lf 88521223397525)) (lf 828761849185206420) (lf 1802436) (lf 17249050873))) (node (node (node (lf 22541666164741) (lf 3408169) (lf 22541666164741) (lf 22541666164741)) (node (lf 123708011454617) (lf 138550545711156) (lf 123708011454617) (lf 123708011454617)) (lf 11732417495893935570974) (lf 128108474179749)) (node (node (lf 7674638256168252850316) (lf 3490125) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318121808009) (lf 126458870415456) (lf 97318121808009) (lf 97318121808009)) (lf 118210990497927) (lf 893035)) (node (node (lf 963853893275631750) (lf 92368640737296) (lf 963853893275631750) (lf 963853893275631750)) (lf 62126769446959) (lf 5436465167) (lf 2056371)) (node (node (lf 8117414157133615939724) (lf 125354929586206) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 864792845361676440) (lf 1558297154291458074) (lf 141303956250849)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 87421577519247) (lf 14362001443) (lf 87421577519247) (lf 87421577519247)) (lf 68723839311931) (lf 16980386013)) (node (node (lf 110512261177481) (lf 3473717) (lf 110512261177481) (lf 110512261177481)) (node (lf 55528894275589) (lf 126456722931776) (lf 55528894275589) (lf 55528894275589)) (lf 106115691389105) (lf 1908841)) (node (node (lf 29138736029701) (lf 3473761) (lf 29138736029701) (lf 29138736029701)) (node (lf 1925295) (lf 16913358972) (lf 1925295) (lf 1925295)) (lf 114912455614601) (lf 139104396091565)) (node (node (lf 828750302635262088) (lf 10200989720) (lf 828750302635262088) (lf 828750302635262088)) (lf 106114751766673) (lf 53331750395921) (lf 2056411))) (node (node (node (lf 9463472261) (lf 3326229) (lf 9463472261) (lf 9463472261)) (node (lf 35736342749201) (lf 16912769148) (lf 35736342749201) (lf 35736342749201)) (lf 139101174472891) (lf 53332690051153)) (node (node (lf 112711552835717) (lf 3244351) (lf 112711552835717) (lf 112711552835717)) (node (lf 30239724216359) (lf 876611) (lf 30239724216359) (lf 30239724216359)) (lf 581699) (lf 66528037642281)) (node (node (lf 99516339626117) (lf 3342703) (lf 99516339626117) (lf 99516339626117)) (lf 15906218149) (lf 1925325) (lf 132507192058031)) (node (node (lf 981886983952629915) (lf 10940022812) (lf 981886983952629915) (lf 981886983952629915)) (lf 169328817643556) (lf 123709085556881) (lf 1153060609606910172))) (node (node (node (lf 4765048839) (lf 3490077) (lf 4765048839) (lf 4765048839)) (node (lf 106113677910169) (lf 105565196386356) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401697948) (lf 15504023779)) (node (node (lf 927837191354310790) (lf 3342663) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 10920688686960707141640) (lf 131954818023496) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 15369543813) (lf 136904835899593)) (node (node (lf 30238650327047) (lf 3391869) (lf 30238650327047) (lf 30238650327047)) (lf 11879702671) (lf 14832771277) (lf 132507192107241)) (node (node (lf 121506572230797) (lf 138548935098396) (lf 121506572230797) (lf 121506572230797)) (lf 4228309015) (lf 14765555860) (lf 17249018097))) (node (node (node (lf 40134926016521) (lf 3522857) (lf 40134926016521) (lf 40134926016521)) (node (lf 8265006124671624773784) (lf 13422362678) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 12953575611) (lf 1044961022799544484)) (node (node (lf 1543675923) (lf 3244369) (lf 1543675923) (lf 1543675923)) (node (lf 6789194545579406164104) (lf 138553498501216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007486173319) (lf 1925347)) (node (node (lf 10330320810210796666888) (lf 9664225296) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 62126769446957) (lf 100949364644900102929432590) (lf 991319)) (node (node (lf 52231030448159) (lf 136350046027806) (lf 52231030448159) (lf 52231030448159)) (lf 4228358203) (lf 137453719216282) (lf 9482761497348356702400)))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 1597575) (lf 1597575)) (node (lf 720663361889681550) (lf 15301640227) (lf 720663361889681550) (lf 720663361889681550)) (lf 35738221977629) (lf 14832738461)) (node (node (lf 7379454317793297612932) (lf 3408183) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 95119098552453) (lf 136352327729216) (lf 95119098552453) (lf 95119098552453)) (lf 106115557171361) (lf 66528037642343)) (node (node (lf 86321931657363) (lf 3391845) (lf 86321931657363) (lf 86321931657363)) (lf 1417261) (lf 8560226109437932765320) (lf 130307497500845)) (node (node (lf 50031738740763) (lf 109961363914776) (lf 50031738740763) (lf 50031738740763)) (lf 132504104607913) (lf 62128917192721) (lf 68726792364093))) (node (node (node (lf 10000375941) (lf 3293463) (lf 10000375941) (lf 10000375941)) (node (lf 35736342732817) (lf 11274838056) (lf 35736342732817) (lf 35736342732817)) (lf 106115557138605) (lf 1585320401457348640)) (node (node (lf 43433863667727) (lf 3408193) (lf 43433863667727) (lf 43433863667727)) (node (lf 88859811120685952352403462) (lf 16107044931) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1613893) (lf 136904835916005)) (node (node (lf 6641530511650192507012) (lf 3482023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1433647) (lf 1794243) (lf 16040911055)) (node (node (lf 51129237069845) (lf 105563585773596) (lf 51129237069845) (lf 51129237069845)) (lf 103916265447603) (lf 132505178546321) (lf 1153060608667254972))) (node (node (node (lf 13355835527) (lf 3522847) (lf 13355835527) (lf 13355835527)) (node (lf 123708011454623) (lf 117659824472116) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244535) (lf 1603340847951945796)) (node (node (lf 114908697059469) (lf 3490121) (lf 114908697059469) (lf 114908697059469)) (node (lf 10920940892388331913224) (lf 125358687682646) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 56630687899719) (lf 136905372803241)) (node (node (lf 118207768879251) (lf 3506557) (lf 118207768879251) (lf 118207768879251)) (lf 16040452263) (lf 15906480325) (lf 141303419347153)) (node (node (lf 121506840682637) (lf 98966650126366) (lf 121506840682637) (lf 121506840682637)) (lf 136902151184565) (lf 1761478) (lf 17248952513))) (node (node (node (lf 110510650499207) (lf 3260715) (lf 110510650499207) (lf 110510650499207)) (node (lf 319523) (lf 15435874358) (lf 319523) (lf 319523)) (lf 12819325087) (lf 61029808136231)) (node (node (lf 10403094675) (lf 3359063) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034123400) (lf 136354743648356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8486466157489704943750) (lf 62129722662989)) (node (node (lf 1261025489527668744) (lf 123154966773776) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 62126769446929) (lf 16040714439) (lf 712759)) (node (node (lf 34636696838159) (lf 12080021539) (lf 34636696838159) (lf 34636696838159)) (lf 12685107379) (lf 68725718605853) (lf 3227907))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 86441664369572614550798358) (lf 12886237248) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 16845889723) (lf 15101305051)) (node (node (lf 92918464454789) (lf 3178801) (lf 92918464454789) (lf 92918464454789)) (node (lf 1351717) (lf 16912449590) (lf 1351717) (lf 1351717)) (lf 1441187619047702576) (lf 127008828350631)) (node (node (lf 801725406134829203) (lf 3211615) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 483375) (lf 136354877866086) (lf 483375) (lf 483375)) (lf 99135754491495030974873608) (lf 110016382146554406048989228)) (node (node (lf 101715631349911) (lf 138548129792016) (lf 101715631349911) (lf 101715631349911)) (lf 132503030849705) (lf 53331750412361) (lf 140754200363192))) (node (node (node (lf 1409359877) (lf 3457297) (lf 1409359877) (lf 1409359877)) (node (lf 1318945) (lf 1335403) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 53332690034719)) (node (node (lf 9887797121271134789636) (lf 3391803) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 99517413499013) (lf 14362894422) (lf 99517413499013) (lf 99517413499013)) (lf 9445602264933595545776) (lf 66528037642341)) (node (node (lf 12147925139) (lf 3359079) (lf 12147925139) (lf 12147925139)) (lf 7315365933) (lf 745549) (lf 1957999)) (node (node (lf 87421711769747) (lf 10201423896) (lf 87421711769747) (lf 87421711769747)) (lf 8855301943827497320592) (lf 132506252353743) (lf 1711436585126035516))) (node (node (node (lf 13221798021) (lf 3490073) (lf 13221798021) (lf 13221798021)) (node (lf 53330676293657) (lf 125355600674856) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472861) (lf 141302345474209)) (node (node (lf 113809185431687) (lf 3547567) (lf 113809185431687) (lf 113809185431687)) (node (lf 783718705347707014) (lf 16913031292) (lf 783718705347707014) (lf 783718705347707014)) (lf 13758963909) (lf 132506789404841)) (node (node (lf 17044108140551) (lf 3424633) (lf 17044108140551) (lf 17044108140551)) (lf 4228243495) (lf 7315529805) (lf 1974385)) (node (node (lf 85837127663781805736280084) (lf 123155772080156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101716973625493) (lf 8855446076609906933904) (lf 17181917374))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (node (lf 123708011454621) (lf 15772057652) (lf 123708011454621) (lf 123708011454621)) (lf 34638576148511) (lf 13134568226422339960868)) (node (node (lf 6493974569610265067656) (lf 3260747) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 101716705222823) (lf 136353804124246) (lf 101716705222823) (lf 101716705222823)) (lf 127007486189767) (lf 8855486620552901755048)) (node (node (lf 118208171532423) (lf 86871082516496) (lf 118208171532423) (lf 118208171532423)) (lf 35737416622121) (lf 1695823) (lf 9445818464106941382832)) (node (node (lf 6936696433977169445004) (lf 109961766567966) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184553) (lf 1794139) (lf 141304224686305)))) (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521357615247) (lf 1597603) (lf 88521357615247) (lf 88521357615247)) (lf 1548349) (lf 14832853149)) (node (node (lf 110512261111941) (lf 3326257) (lf 110512261111941) (lf 110512261111941)) (node (lf 55528894308389) (lf 117660629778496) (lf 55528894308389) (lf 55528894308389)) (lf 1441187618913386528) (lf 1044962122311188646)) (node (node (lf 29139004465171) (lf 3375457) (lf 29139004465171) (lf 29139004465171)) (node (lf 1532077) (lf 16643981419) (lf 1532077) (lf 1532077)) (lf 114912455614661) (lf 132507057823949)) (node (node (lf 828750302635278484) (lf 10939990040) (lf 828750302635278484) (lf 828750302635278484)) (lf 106114751766697) (lf 53331750395977) (lf 2072827))) (node (node (node (lf 2483134469) (lf 3195157) (lf 2483134469) (lf 2483134469)) (node (lf 53328528793629) (lf 16643981347) (lf 53328528793629) (lf 53328528793629)) (lf 95509714816837451367415836) (lf 12913153249393756520478)) (node (node (lf 112710479126669) (lf 3277117) (lf 112710479126669) (lf 112710479126669)) (node (lf 8412490009117514285188) (lf 15302418532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9445602263833815416992) (lf 66527500738601)) (node (node (lf 99516071190661) (lf 3162479) (lf 99516071190661) (lf 99516071190661)) (lf 15906250925) (lf 1695949) (lf 13503516619794991923246)) (node (node (lf 102815008776339) (lf 138548666662936) (lf 102815008776339) (lf 102815008776339)) (lf 837768498751226002) (lf 132505178579145) (lf 141304224653533))) (node (node (node (lf 1543626759) (lf 3293467) (lf 1543626759) (lf 1543626759)) (node (lf 106113677910173) (lf 136350717116456) (lf 106113677910173) (lf 106113677910173)) (lf 139100905906333) (lf 1153045214430625952)) (node (node (lf 113810124955783) (lf 3293509) (lf 113810124955783) (lf 113810124955783)) (node (lf 1384489) (lf 126457259802696) (lf 1384489) (lf 1384489)) (lf 125907571875973) (lf 136905372803301)) (node (node (lf 47830433718279) (lf 3539321) (lf 47830433718279) (lf 47830433718279)) (lf 91277957943850287122137102) (lf 7315496973) (lf 13577312605488510992432)) (node (node (lf 86322065875085) (lf 15771861020) (lf 86322065875085) (lf 86322065875085)) (lf 846776247694688404) (lf 1802388) (lf 17249050865))) (node (node (node (lf 40133852209157) (lf 3424553) (lf 40133852209157) (lf 40133852209157)) (node (lf 123708011454609) (lf 12885426230) (lf 123708011454609) (lf 123708011454609)) (lf 11732417495893667069982) (lf 130307497435301)) (node (node (lf 7674638256168252850312) (lf 3359055) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101716168319113) (lf 15772418144) (lf 101716168319113) (lf 101716168319113)) (lf 127007083520135) (lf 909419)) (node (node (lf 963857191877664902) (lf 98965710602256) (lf 963857191877664902) (lf 963857191877664902)) (lf 35737416605737) (lf 6375989319) (lf 1859763)) (node (node (lf 8117414155484147122316) (lf 126454441230366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1116994424494424216) (lf 16846135515) (lf 141303956250817)))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1597573) (lf 1597573)) (node (lf 105014032031895) (lf 14362632278) (lf 105014032031895) (lf 105014032031895)) (lf 68723570860085) (lf 15101304989)) (node (node (lf 110512261243017) (lf 3506485) (lf 110512261243017) (lf 110512261243017)) (node (lf 88253503491431971867082756) (lf 12885778496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691389089) (lf 62129454243941)) (node (node (lf 29139004465157) (lf 3490145) (lf 29139004465157) (lf 29139004465157)) (node (lf 1532067) (lf 136355548954736) (lf 1532067) (lf 1532067)) (lf 128106595131529) (lf 132507057627309)) (node (node (lf 1269787) (lf 105563317338136) (lf 1269787) (lf 1269787)) (lf 132504104607917) (lf 62128917192777) (lf 2056379))) (node (node (node (lf 10000343173) (lf 3162391) (lf 10000343173) (lf 10000343173)) (node (lf 53330676293663) (lf 98967321215016) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665309) (lf 53332555735073)) (node (node (lf 112711552966797) (lf 3277119) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239321546759) (lf 1925187) (lf 30239321546759) (lf 30239321546759)) (lf 1614019) (lf 62129453998121)) (node (node (lf 10537312389) (lf 3408241) (lf 10537312389) (lf 10537312389)) (lf 15906349229) (lf 1695939) (lf 16175194319)) (node (node (lf 981886983818403986) (lf 92369446043676) (lf 981886983818403986) (lf 981886983818403986)) (lf 169328817643540) (lf 132505178579089) (lf 1153060609606910140))) (node (node (node (lf 10134560903) (lf 3522845) (lf 10134560903) (lf 10134560903)) (node (lf 123705863954585) (lf 12080144436) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808194401632412) (lf 8634112179769926238370)) (node (node (lf 26939175837705) (lf 3408201) (lf 26939175837705) (lf 26939175837705)) (node (lf 10920940892388331929636) (lf 136352864600136) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 8412634141899923931268) (lf 136904835899561)) (node (node (lf 84023517438318590189256710) (lf 3416479) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040468655) (lf 15906513101) (lf 141303419363565)) (node (node (lf 121508719730843) (lf 10603487262) (lf 121508719730843) (lf 121508719730843)) (lf 1396149973036613654) (lf 1761367) (lf 17249018081))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 40134926082057) (lf 40134926082057)) (node (lf 8265006124671624773776) (lf 14362001462) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691307167) (lf 1062975421309026468)) (node (node (lf 1812111379) (lf 3260753) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034123428) (lf 126459138850916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127008023044231) (lf 2056427)) (node (node (lf 1261025489527685140) (lf 13087408144) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 35737416572945) (lf 14027448519) (lf 991287)) (node (node (lf 17044242358287) (lf 138549069316126) (lf 17044242358287) (lf 17044242358287)) (lf 4228341787) (lf 1810525) (lf 3162371)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 855771900802187414) (lf 15302156388) (lf 855771900802187414) (lf 855771900802187414)) (lf 68723839311925) (lf 16980353181)) (node (node (lf 1155085) (lf 3473719) (lf 1155085) (lf 1155085)) (node (lf 125905692598437) (lf 138551351017536) (lf 125905692598437) (lf 125905692598437)) (lf 106115557105825) (lf 62129454243913)) (node (node (lf 99516071190675) (lf 3424613) (lf 99516071190675) (lf 99516071190675)) (lf 3288703013) (lf 1044945627757707400) (lf 9298240007368016167116)) (node (node (lf 10404224882845128286226) (lf 117657945423896) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 132503030800529) (lf 101553901283135817486237712) (lf 208915598770268))) (node (node (node (lf 11074117765) (lf 3375385) (lf 11074117765) (lf 11074117765)) (node (lf 53328528777233) (lf 13087604776) (lf 53328528777233) (lf 53328528777233)) (lf 106115557138589) (lf 12986944728738600452128)) (node (node (lf 9961593097067841052678) (lf 3440961) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 96218610196615) (lf 16107724912) (lf 96218610196615) (lf 96218610196615)) (lf 55530505183301) (lf 128108608659657)) (node (node (lf 1237015) (lf 3539313) (lf 1237015) (lf 1237015)) (lf 3288719399) (lf 1925339) (lf 16040911023)) (node (node (lf 51131384569883) (lf 10469531676) (lf 51131384569883) (lf 51131384569883)) (lf 101716973740197) (lf 132506252353681) (lf 17249034479))) (node (node (node (lf 11208417415) (lf 3178789) (lf 11208417415) (lf 11208417415)) (node (lf 88521223381137) (lf 123157382692916) (lf 88521223381137) (lf 88521223381137)) (lf 35738356244511) (lf 1603340847951945764)) (node (node (lf 114910844559503) (lf 3539273) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318121824421) (lf 126458199326806) (lf 97318121824421) (lf 97318121824421)) (lf 47833655336967) (lf 132506789159081)) (node (node (lf 87421443301511) (lf 3539325) (lf 87421443301511) (lf 87421443301511)) (lf 16040583343) (lf 13758931085) (lf 9445818464107210014928)) (node (node (lf 121508719763613) (lf 10603642910) (lf 121508719763613) (lf 121508719763613)) (lf 101716973658265) (lf 1761430) (lf 17248821441))) (node (node (node (lf 92919001325703) (lf 3309867) (lf 92919001325703) (lf 92919001325703)) (node (lf 1351843) (lf 876598) (lf 1351843) (lf 1351843)) (lf 12819226783) (lf 13208364209916567142438)) (node (node (lf 12013707411) (lf 3359067) (lf 12013707411) (lf 12013707411)) (node (lf 8560118009301034107016) (lf 138553766936676) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1646665) (lf 68727060930637)) (node (node (lf 88520954929301) (lf 125353990062096) (lf 88520954929301) (lf 88520954929301)) (lf 91882494582086001678942224) (lf 13893165199) (lf 2039929)) (node (node (lf 52228882882575) (lf 12080930868) (lf 52228882882575) (lf 52228882882575)) (lf 12685107355) (lf 68725987057741) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3326211) (lf 548869) (lf 548869)) (node (lf 86441664369572614550798350) (lf 548899) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12550824091) (lf 139103322218715)) (node (node (lf 110510650499205) (lf 3211569) (lf 110510650499205) (lf 110510650499205)) (node (lf 29140078370853) (lf 12885450816) (lf 29140078370853) (lf 29140078370853)) (lf 1441187619047702560) (lf 131407143297191)) (node (node (lf 1220629) (lf 3277151) (lf 1220629) (lf 1220629)) (node (lf 10994736881380318609442) (lf 138553901154406) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 12101532526851584983048) (lf 110016824881924623630434348)) (node (node (lf 101715094462601) (lf 85772107743256) (lf 101715094462601) (lf 101715094462601)) (lf 106114751783057) (lf 62127843434569) (lf 17181909176))) (node (node (node (lf 2483101701) (lf 3490065) (lf 2483101701) (lf 2483101701)) (node (lf 18144022470681) (lf 1925283) (lf 18144022470681) (lf 18144022470681)) (lf 68723570810909) (lf 53332690001999)) (node (node (lf 86321394720901) (lf 3522875) (lf 86321394720901) (lf 86321394720901)) (node (lf 125906229502117) (lf 15033172035) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933595545760) (lf 62129454227529)) (node (node (lf 86321931657349) (lf 3178861) (lf 86321931657349) (lf 86321931657349)) (lf 11879686309) (lf 745551) (lf 62129856897103)) (node (node (lf 102815008792731) (lf 15771828248) (lf 102815008792731) (lf 102815008792731)) (lf 12550840499) (lf 123709085573265) (lf 1711436585126035516))) (node (node (node (lf 7231862348606289805445) (lf 3522841) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53330676293649) (lf 126455112319016) (lf 53330676293649) (lf 53330676293649)) (lf 103915996946589) (lf 140752589652176)) (node (node (lf 96217938927759) (lf 3178821) (lf 96217938927759) (lf 96217938927759)) (node (lf 1035923583082487970) (lf 117661166649416) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 125907840344261) (lf 136904835915977)) (node (node (lf 30238650343447) (lf 3449251) (lf 30238650343447) (lf 30238650343447)) (lf 3154436111) (lf 5436448781) (lf 62129856946281)) (node (node (lf 85837127663781805736280076) (lf 125354795368476) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 846777897163571364) (lf 8855446076609772716176) (lf 17181819070))) (node (node (node (lf 22541666164743) (lf 3309863) (lf 22541666164743) (lf 22541666164743)) (node (lf 106113677861009) (lf 131953475846196) (lf 106113677861009) (lf 106113677861009)) (lf 34638307647519) (lf 130307497681093)) (node (node (lf 7674566190327676371080) (lf 3293515) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101716168335497) (lf 138552827412566) (lf 101716168335497) (lf 101716168335497)) (lf 113812943986823) (lf 9150634525732254580904)) (node (node (lf 711652314142883974) (lf 9663963152) (lf 711652314142883974) (lf 711652314142883974)) (lf 62125695688745) (lf 5436465223) (lf 9445818463007429755056)) (node (node (lf 8117288054694580748428) (lf 117658348077086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136902151184537) (lf 6376104027) (lf 141304224686273)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 105014166282395) (lf 13422362659) (lf 105014166282395) (lf 105014166282395)) (lf 35738222026805) (lf 139103053766813)) (node (node (lf 92919001391241) (lf 3391797) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528088969221) (lf 123158187999296) (lf 55528088969221) (lf 55528088969221)) (lf 106115691421881) (lf 1071984270166769830)) (node (node (lf 15944596496389) (lf 3408225) (lf 15944596496389) (lf 15944596496389)) (node (lf 1433763) (lf 16644923512) (lf 1433763) (lf 1433763)) (lf 128106595147973) (lf 132507057823917)) (node (node (lf 828746454143238280) (lf 92369177608216) (lf 828746454143238280) (lf 828746454143238280)) (lf 97318390276241) (lf 62127843418185) (lf 16980599003))) (node (node (node (lf 2483200005) (lf 3277077) (lf 2483200005) (lf 2483200005)) (node (lf 35736342749209) (lf 16644333688) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187765) (lf 12913148743045081579550)) (node (node (lf 95118293049477) (lf 3162431) (lf 95118293049477) (lf 95118293049477)) (node (lf 8412526040113556504708) (lf 15435874371) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1597507) (lf 57731139051561)) (node (node (lf 10268876933) (lf 3260783) (lf 10268876933) (lf 10268876933)) (lf 12684992677) (lf 1679555) (lf 16175194343)) (node (node (lf 837756402579759250) (lf 86871887822876) (lf 837756402579759250) (lf 837756402579759250)) (lf 1482805) (lf 114912724066449) (lf 141304224522429))) (node (node (node (lf 2617434119) (lf 3326235) (lf 2617434119) (lf 2617434119)) (node (lf 123705863954589) (lf 138549740404776) (lf 123705863954589) (lf 123705863954589)) (lf 7084401006900703232156) (lf 140752589553824)) (node (node (lf 113811198828687) (lf 3342661) (lf 113811198828687) (lf 113811198828687)) (node (lf 22542605918217) (lf 13422649416) (lf 22542605918217) (lf 22542605918217)) (lf 15369609413) (lf 132506789388489)) (node (node (lf 47832447000599) (lf 3187075) (lf 47832447000599) (lf 47832447000599)) (lf 11879702695) (lf 100344827939109294114897932) (lf 13577312605488242360368)) (node (node (lf 103914386186389) (lf 131951865233436) (lf 103914386186389) (lf 103914386186389)) (lf 846777897163456660) (lf 1605780) (lf 17249050849))) (node (node (node (lf 22541666230281) (lf 3457321) (lf 22541666230281) (lf 22541666230281)) (node (lf 7084274890716363292816) (lf 548918) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11732412989545260630046) (lf 1062977070778040516)) (node (node (lf 7674638256168252833928) (lf 3178833) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 128104447385737) (lf 131956428636256) (lf 128104447385737) (lf 128104447385737)) (lf 127008023109831) (lf 1941739)) (node (node (lf 963857191810515078) (lf 9664118800) (lf 963857191810515078) (lf 963857191810515078)) (lf 62125695672361) (lf 7449731143) (lf 16779067570)) (node (node (lf 8117414157133615890572) (lf 15771877406) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1116998273120665752) (lf 14832853147) (lf 141303956119745)))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 1204359) (lf 1204359)) (node (lf 105014031999119) (lf 15033172003) (lf 105014031999119) (lf 105014031999119)) (lf 68723570860061) (lf 139103322218701)) (node (node (lf 6198790635083801870468) (lf 3522869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88255274378863047984037892) (lf 15772155968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197744817) (lf 66527500755045)) (node (node (lf 10182728842672787832836) (lf 3514795) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1925307) (lf 138554572243056) (lf 1925307) (lf 1925307)) (lf 1044949476249747652) (lf 139104127590605)) (node (node (lf 32437673631771) (lf 10201096216) (lf 32437673631771) (lf 32437673631771)) (lf 132503030833297) (lf 53331750363153) (lf 16846119099))) (node (node (node (lf 11074084997) (lf 3211543) (lf 11074084997) (lf 11074084997)) (node (lf 35736342732825) (lf 11274731560) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021045) (lf 1585320401457348688)) (node (node (lf 918828891648401540) (lf 3350935) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 56628540153895) (lf 1597547) (lf 56628540153895) (lf 56628540153895)) (lf 1630403) (lf 66527500509225)) (node (node (lf 12147990677) (lf 3441009) (lf 12147990677) (lf 12147990677)) (lf 15906218125) (lf 1794255) (lf 16175194287)) (node (node (lf 981886983952621714) (lf 98966515908636) (lf 981886983952621714) (lf 981886983952621714)) (lf 169328347742228) (lf 132506252353737) (lf 1153060609606779068))) (node (node (node (lf 11208302727) (lf 3359007) (lf 11208302727) (lf 11208302727)) (node (lf 106113677910161) (lf 13087703092) (lf 106113677910161) (lf 106113677910161)) (lf 9298023808193998979228) (lf 1876069)) (node (node (lf 82209907429036952849072136) (lf 3424585) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 10920940888539839889416) (lf 138551887888456) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1630279) (lf 128108474212521)) (node (node (lf 84023517546408279781031942) (lf 3441021) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819226791) (lf 14027432077) (lf 132507192107217)) (node (node (lf 88521223348365) (lf 10940039198) (lf 88521223348365) (lf 88521223348365)) (lf 106115288703145) (lf 52232641372183) (lf 17249018049))) (node (node (node (lf 84122371432583) (lf 3195179) (lf 84122371432583) (lf 84122371432583)) (node (lf 1335331) (lf 15033172022) (lf 1335331) (lf 1335331)) (lf 12953575599) (lf 1062977070777794724)) (node (node (lf 1812127763) (lf 3293521) (lf 1812127763) (lf 1812127763)) (node (lf 8560081976655523119240) (lf 15772450916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7896134315035445444742) (lf 1941613)) (node (node (lf 1261021641035644936) (lf 109960827043856) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 62126769446953) (lf 16040730831) (lf 843863)) (node (node (lf 52228882915351) (lf 11274616867) (lf 52228882915351) (lf 52228882915351)) (lf 1414164371881811994) (lf 68725987057755) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 3244303) (lf 1597587) (lf 1597587)) (node (lf 855771900802187406) (lf 15435874339) (lf 855771900802187406) (lf 855771900802187406)) (lf 35738221912093) (lf 139103053652125)) (node (node (lf 24740957921293) (lf 3506487) (lf 24740957921293) (lf 24740957921293)) (node (lf 99517145063557) (lf 13422362691) (lf 99517145063557) (lf 99517145063557)) (lf 141300197728433) (lf 62129454243881)) (node (node (lf 10268876947) (lf 3457381) (lf 10268876947) (lf 10268876947)) (lf 4094042157) (lf 1044949476249747592) (lf 8855504637150434525356)) (node (node (lf 10404368998033204142098) (lf 123155503644696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 132504104607889) (lf 123709085573321) (lf 208915598770236))) (node (node (node (lf 13221601413) (lf 3408153) (lf 13221601413) (lf 13221601413)) (node (lf 53330676293661) (lf 109962437656616) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472885) (lf 1585320401457250336)) (node (node (lf 9961593105863934074886) (lf 3473729) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 127005338443943) (lf 16643981379) (lf 127005338443943) (lf 127005338443943)) (lf 55530236715013) (lf 128108608659625)) (node (node (lf 17044108140563) (lf 3252619) (lf 17044108140563) (lf 17044108140563)) (lf 4228259887) (lf 1053962173398220994) (lf 131407143362735)) (node (node (lf 51129505521685) (lf 13087506460) (lf 51129505521685) (lf 51129505521685)) (lf 101716973740181) (lf 8855446076609906966728) (lf 17248936127))) (node (node (node (lf 13355901063) (lf 3227941) (lf 13355901063) (lf 13355901063)) (node (lf 106113677893785) (lf 125356405981236) (lf 106113677893785) (lf 106113677893785)) (lf 35738356211759) (lf 13134568226422339960868)) (node (node (lf 114908697043081) (lf 3162443) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716168335525) (lf 14362173526) (lf 101716168335525) (lf 101716168335525)) (lf 98531217785703672605851654) (lf 136904835670185)) (node (node (lf 118208171548823) (lf 3383707) (lf 118208171548823) (lf 118208171548823)) (lf 16040452239) (lf 15906611405) (lf 9445818464107210014896)) (node (node (lf 103914386137229) (lf 105563719991326) (lf 103914386137229) (lf 103914386137229)) (lf 136901614280873) (lf 14430027926) (lf 141304224751857))) (node (node (node (lf 110511187370119) (lf 3326251) (lf 110511187370119) (lf 110511187370119)) (node (lf 1368227) (lf 1925174) (lf 1368227) (lf 1368227)) (lf 864796144299262110) (lf 128108608643271)) (node (node (lf 10403111059) (lf 3391835) (lf 10403111059) (lf 10403111059)) (node (lf 368675) (lf 15435915366) (lf 368675) (lf 368675)) (lf 44535120453641) (lf 68727060930605)) (node (node (lf 84122774184073) (lf 15771762704) (lf 84122774184073) (lf 84122774184073)) (lf 91882494649641645491191824) (lf 16040714383) (lf 25233924200)) (node (node (lf 52231030431767) (lf 442403) (lf 52231030431767) (lf 52231030431767)) (lf 16845873339) (lf 53332555702301) (lf 3260675))))) (node (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 86441664369572614550765582) (lf 1597475) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 16845856923) (lf 123709890977949)) (node (node (lf 92919001325701) (lf 3244337) (lf 92919001325701) (lf 92919001325701)) (node (lf 55528357437477) (lf 13087801408) (lf 55528357437477) (lf 55528357437477)) (lf 11806208975238779502624) (lf 1071984270166999238)) (node (node (lf 15944596496403) (lf 3293535) (lf 15944596496403) (lf 15944596496403)) (node (lf 1433773) (lf 16107044971) (lf 1433773) (lf 1433773)) (lf 12101532530700077023240) (lf 110016824868412175078228012)) (node (node (lf 101715631349909) (lf 86871619387416) (lf 101715631349909) (lf 101715631349909)) (lf 132504104607919) (lf 62128917192783) (lf 16712007864))) (node (node (node (lf 4630585349) (lf 3522833) (lf 4630585349) (lf 4630585349)) (node (lf 18144022470673) (lf 16107044899) (lf 18144022470673) (lf 18144022470673)) (lf 68723570745373) (lf 53332690001951)) (node (node (lf 95117487743109) (lf 3178813) (lf 95117487743109) (lf 95117487743109)) (node (lf 125906229436549) (lf 15033983072) (lf 125906229436549) (lf 125906229436549)) (lf 9445602264933595480224) (lf 62129454227497)) (node (node (lf 99516339658901) (lf 3195245) (lf 99516339658901) (lf 99516339658901)) (lf 12685025453) (lf 745539) (lf 62129856897071)) (node (node (lf 120407194837147) (lf 131951596797976) (lf 120407194837147) (lf 120407194837147)) (lf 12148170899) (lf 132505178595473) (lf 141304224768221))) (node (node (node (lf 1105927) (lf 3244315) (lf 1105927) (lf 1105927)) (node (lf 88521357631641) (lf 15771959336) (lf 88521357631641) (lf 88521357631641)) (lf 139100905971885) (lf 123709823778976)) (node (node (lf 113810124972175) (lf 3195205) (lf 113810124972175) (lf 113810124972175)) (node (lf 1035920284480454790) (lf 123158724870216) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 15369576645) (lf 136904835915945)) (node (node (lf 47830836387863) (lf 3473785) (lf 47830836387863) (lf 47830836387863)) (lf 7449468967) (lf 6241755205) (lf 62129722695761)) (node (node (lf 85837127663781805736230924) (lf 126454307012636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 846777897163571348) (lf 14832672917) (lf 16779165886))) (node (node (node (lf 40133852209159) (lf 3375401) (lf 40133852209159) (lf 40133852209159)) (node (lf 123705863905425) (lf 136351522422836) (lf 123705863905425) (lf 123705863905425)) (lf 11732417495893935570990) (lf 130307766132933)) (node (node (lf 7674638247921714299016) (lf 3342667) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101716705222821) (lf 125359358771296) (lf 101716705222821) (lf 101716705222821)) (lf 127008023060679) (lf 9150666052579047833768)) (node (node (lf 963857191877664914) (lf 10939924496) (lf 963857191877664914) (lf 963857191877664914)) (lf 35737416622097) (lf 6376005711) (lf 2056419)) (node (node (lf 8117414157133615939732) (lf 123155906297886) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614182553) (lf 6376087579) (lf 141304224555201)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 105014166282391) (lf 13423108168) (lf 105014166282391) (lf 105014166282391)) (lf 35738222026781) (lf 15101305037)) (node (node (lf 110511187435657) (lf 3424565) (lf 110511187435657) (lf 110511187435657)) (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (lf 106115691421857) (lf 1071983720075411622)) (node (node (lf 29139004497941) (lf 3440993) (lf 29139004497941) (lf 29139004497941)) (node (lf 1532079) (lf 16912449643) (lf 1532079) (lf 1532079)) (lf 110514274869385) (lf 139104396091597)) (node (node (lf 828750302635278472) (lf 98966247473176) (lf 828750302635278472) (lf 828750302635278472)) (lf 132503030833321) (lf 62128917192781) (lf 16980598971))) (node (node (node (lf 4630683653) (lf 3293461) (lf 4630683653) (lf 4630683653)) (node (lf 53328528793625) (lf 16912449571) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187741) (lf 1843297)) (node (node (lf 112710479093893) (lf 3211583) (lf 112710479093893) (lf 112710479093893)) (node (lf 1368103) (lf 15436636262) (lf 1368103) (lf 1368103)) (lf 565315) (lf 66528037642313)) (node (node (lf 12147957909) (lf 3285391) (lf 12147957909) (lf 12147957909)) (lf 11611185293) (lf 1794253) (lf 132507192058063)) (node (node (lf 981871590655615122) (lf 10469269532) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538661720085) (lf 132506252353741) (lf 139104127525053))) (node (node (node (lf 4764917767) (lf 3440925) (lf 4764917767) (lf 4764917767)) (node (lf 88521357598865) (lf 12080037940) (lf 88521357598865) (lf 88521357598865)) (lf 9298023808194401697964) (lf 1153045214430625952)) (node (node (lf 927837190414786694) (lf 3227975) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 26940786647049) (lf 15772221512) (lf 26940786647049) (lf 26940786647049)) (lf 13758931077) (lf 132506789388457)) (node (node (lf 30238650327059) (lf 3219847) (lf 30238650327059) (lf 30238650327059)) (lf 12819243183) (lf 14027432133) (lf 13577312604388730732592)) (node (node (lf 103914386186381) (lf 136349911810076) (lf 103914386186381) (lf 103914386186381)) (lf 34638307581975) (lf 14765555860) (lf 17249050817))) (node (node (node (lf 40133852274697) (lf 3506473) (lf 40133852274697) (lf 40133852274697)) (node (lf 8264866511433774596240) (lf 1597494) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691405471) (lf 1062977070778040484)) (node (node (lf 1204243) (lf 3211601) (lf 1204243) (lf 1204243)) (node (lf 128105521160329) (lf 136354475212896) (lf 128105521160329) (lf 128105521160329)) (lf 118211393151111) (lf 1958123)) (node (node (lf 1253401) (lf 105562780467216) (lf 1253401) (lf 1253401)) (lf 35737416605713) (lf 7449862223) (lf 991335)) (node (node (lf 1302559) (lf 131951999451166) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 16846119067) (lf 141303419248833)))) (node (node (node (node (lf 1335431) (lf 3260685) (lf 1335431) (lf 1335431)) (node (lf 7010483411371519295630) (lf 15033720928) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738221977645) (lf 16980353229)) (node (node (lf 7379382255801213173892) (lf 3359031) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 99517413531813) (lf 131954281152576) (lf 99517413531813) (lf 99517413531813)) (lf 141300197744801) (lf 57731273498665)) (node (node (lf 10182836931262867980292) (lf 3539297) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1053944579064430754) (lf 138555109113976) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 936859236700815496) (lf 139104127590573)) (node (node (lf 50029859676187) (lf 13087473688) (lf 50029859676187) (lf 50029859676187)) (lf 106114751733905) (lf 62127843385361) (lf 2072701))) (node (node (node (lf 13221568645) (lf 3277079) (lf 13221568645) (lf 13221568645)) (node (lf 53328528777241) (lf 105564391079976) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021021) (lf 12986944728738600452128)) (node (node (lf 918828892453707908) (lf 3375425) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 88859811084653856798556166) (lf 1925315) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1859779) (lf 132506789404901)) (node (node (lf 12147925125) (lf 3457393) (lf 12147925125) (lf 12147925125)) (lf 8707709976289488437388) (lf 1925327) (lf 132507191861423)) (node (node (lf 1286173) (lf 10469425180) (lf 1286173) (lf 1286173)) (lf 1387141674136010772) (lf 123709085524113) (lf 1139548160517701820))) (node (node (node (lf 13355786375) (lf 3490079) (lf 13355786375) (lf 13355786375)) (node (lf 123705863954577) (lf 109963242962996) (lf 123705863954577) (lf 123705863954577)) (lf 1564735) (lf 59930162274341)) (node (node (lf 82209907429036952849055752) (lf 3457353) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 10920940892388331929608) (lf 123159664394326) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 47834058006599) (lf 136905372803273)) (node (node (lf 87421443301523) (lf 3473789) (lf 87421443301523) (lf 87421443301523)) (lf 11745419407) (lf 14832738501) (lf 141303419363537)) (node (node (lf 103914654638229) (lf 92369580261406) (lf 103914654638229) (lf 103914654638229)) (lf 106115288703129) (lf 1540282755446259734) (lf 17248952545))) (node (node (node (lf 92918464454791) (lf 3244331) (lf 92918464454791) (lf 92918464454791)) (node (lf 303139) (lf 15301640246) (lf 303139) (lf 303139)) (lf 12953575583) (lf 1892455)) (node (node (lf 10134659219) (lf 3342673) (lf 10134659219) (lf 10134659219)) (node (lf 8560118005452542083208) (lf 131956697071716) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8486430125394151096454) (lf 68727060930661)) (node (node (lf 1261025489527685128) (lf 117657408552976) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 62125695639569) (lf 14027448463) (lf 843831)) (node (node (lf 52231030431771) (lf 11275624488) (lf 52231030431771) (lf 52231030431771)) (lf 12819341499) (lf 53332555816989) (lf 3195139)))) (node (node (node (node (lf 873787397950718084) (lf 3260687) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 855771900802154638) (lf 15436374118) (lf 855771900802154638) (lf 855771900802154638)) (lf 68723839311917) (lf 9298167940976811278492)) (node (node (lf 42333143965709) (lf 3522871) (lf 42333143965709) (lf 42333143965709)) (node (lf 125906229469349) (lf 13423370312) (lf 125906229469349) (lf 125906229469349)) (lf 141300197728417) (lf 66527500754985)) (node (node (lf 99516339626131) (lf 3506533) (lf 99516339626131) (lf 99516339626131)) (lf 7315267629) (lf 1044949476249731208) (lf 9298240007368015970476)) (node (node (lf 10404369013426366930962) (lf 125354526933016) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 7084346957107568115856) (lf 132505178595529) (lf 208915598639164))) (node (node (node (lf 11074183301) (lf 3424537) (lf 11074183301) (lf 11074183301)) (node (lf 35736342700049) (lf 117659019165736) (lf 35736342700049) (lf 35736342700049)) (lf 106115557073053) (lf 1585320401323032608)) (node (node (lf 9961593105864873598982) (lf 3506497) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 127004935774343) (lf 16644595832) (lf 127004935774343) (lf 127004935774343)) (lf 11953832472922519257092) (lf 136905372803303)) (node (node (lf 30238247673875) (lf 3375481) (lf 30238247673875) (lf 30238247673875)) (lf 3288719375) (lf 5436448837) (lf 16040714415)) (node (node (lf 51131384569877) (lf 109961632350236) (lf 51131384569877) (lf 51131384569877)) (lf 103916265447589) (lf 8855378520966094717072) (lf 17181917422))) (node (node (node (lf 13356032135) (lf 3309861) (lf 13356032135) (lf 13356032135)) (node (lf 123705863938201) (lf 126455917625396) (lf 123705863938201) (lf 123705863938201)) (lf 35738356211743) (lf 1603338648727093284)) (node (node (lf 114909770817677) (lf 3195211) (lf 114909770817677) (lf 114909770817677)) (node (lf 92919941079177) (lf 15772336214) (lf 92919941079177) (lf 92919941079177)) (lf 98531217821735768159698950) (lf 9150666052579048063176)) (node (node (lf 118207768879239) (lf 83572547584016) (lf 118207768879239) (lf 118207768879239)) (lf 8781505959783715618958) (lf 14832738445) (lf 8892402629997261095088)) (node (node (lf 121506572181645) (lf 10603749406) (lf 121506572181645) (lf 121506572181645)) (lf 136901614280857) (lf 14430027926) (lf 141304224751841))) (node (node (node (lf 110512261111943) (lf 3440943) (lf 110512261111943) (lf 110512261111943)) (node (lf 1466531) (lf 16107044918) (lf 1466531) (lf 1466531)) (lf 1581121) (lf 131407277777095)) (node (node (lf 12013723795) (lf 3277149) (lf 12013723795) (lf 12013723795)) (node (lf 483373) (lf 15772467302) (lf 483373) (lf 483373)) (lf 12101532530700077023300) (lf 68726792429645)) (node (node (lf 101715094462613) (lf 131951059927056) (lf 101715094462613) (lf 101715094462613)) (lf 106114751783081) (lf 1071971074416623758) (lf 141303956185273)) (node (node (lf 86440483642843358226989070) (lf 1335350) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 12819325107) (lf 68725987057693) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c66114845f0909 0x243a58dc61b139d 0x2c7e41f8b1d928a 0x4c415184450799) (w 0x2c8e14e83cc9643 0x2c962388475062d 0x2462593c7db0c9d 0x2ca6499891992a6)) (q (w 0x175a05ac55b0169 0x257447c4b2b8c4e 0x2cbe4ae8896965b 0x254c4a84b319076) (w 0x1e6c59ac90d1667 0x2a59cc639166f 0x33a59dc06500d2 0x10426940cf86ba))) (q (q (w 0x1ec42e485cb0e12 0x3e40d64b3d8f1a 0x48400f41ad8392 0x7262e485cb0082) (w 0x176a59fc78b0f61 0x56c00f4b4182ba 0x13242e64b4382ae 0x24ca5a3c137168b)) (q (w 0x1d243cd8b499666 0x2d3608783b29697 0x28da595c1471655 0x1e1a5a7ca9907ce) (w 0x1f7c5464b5187ba 0x1fb454d4b538fc2 0xc5a5a9cb5315e2 0x1ed2237c46f08e6)))) (q (q (q (w 0x172a5aac78b0f9e 0x25144274b57825e 0x254c45c484f911e 0x2d6e1f28b4e96b3) (w 0x2d763ea87c91535 0x237a5afcb5b0f11 0xf845254b61929e 0x1ed25a7cb4f16b6)) (q (w 0x10f45aa4b5b8f16 0x2d964ae890a96c7 0x292a5b3c7db0c91 0x1e025b4c3db07be) (w 0x2db63628b6b8f92 0x2ba45638af115de 0x2dc64a2888e96df 0x2a625b9c5db14b1))) (q (q (w 0x2dd65ae8b170f9e 0x23e25bbc6dd0f11 0x24544894b6596ca 0x18f45bdc8bf16f3) (w 0x2dfe5ac888c96fb 0x18ea5c0c5db15c5 0x243431d4b8396f2 0x2e1e27385dc970b)) (q (w 0x26344c983e31351 0x254c4864b89969e 0x2e3626185c89717 0x2da451983e714cd) (w 0x2e3e3c587b296d3 0x207a5c8c4e90bbd 0x1f345ad47ff8ffe 0x2e4e59788b6903f))))) (q (q (q (q (w 0x26d25cac6d70f11 0x20d40a94b97825e 0x20d61c5831682a7 0x1eda5ccc4c30ba1) (w 0x293a5cdc5f30dea 0x1b743c34b9d825e 0x2e8638487b8973f 0x214241cc8031071)) (q (w 0x24244724851901a 0x2e8e182852910f6 0x2e963778735062d 0x48c5d3c3a7078d) (w 0x2eae091801e9753 0x21f25d6c4e9003d 0x1ed243ec305100e 0x115c2444baf8892))) (q (q (w 0x2ece12381889763 0x172a5cbc129172d 0x186429e4bb58c36 0x2dec2444bb78c16) (w 0x7e60fd81f90c7a 0x2ee628d854f0a39 0x7a5ddc9531119 0x1ee255fca2d157e)) (q (w 0x224a30ec61d0e1e 0x4842e84bbd922a 0x2eba5dfc4c30c32 0x122a5d7c61b0f16) (w 0x1f243c14bc196fe 0x2eb625a8bac9787 0x2f1612f824713cd 0x2f1e13d827d05ed)))) (q (q (q (w 0x22ec5e4c9451285 0x248e4ae89229797 0x19125e6c78d0be1 0x21ec1824bcf8c2a) (w 0x200e18c880310f7 0x19325e8c611103d 0xf9c5774bd384a6 0x6a42f84bd59482)) (q (w 0xe2c14b82fa8353 0x57c0ac801e97af 0x16c1bf82f897b3 0x3fc1d2816d062e) (w 0x6425ebcbd7178e 0x7a5edc25d024e 0x5644f0c9d513c2 0x27925eec15d02be))) (q (q (w 0x2f745098aa31686 0x1b6c1cc82f89687 0x13b42718ac497bb 0xb0c18783aa97bf) (w 0x2f8613e83e307b2 0xeac5f1c3ff0f8d 0xb0c1aa87c697cb 0x1db407f8be507ba)) (q (w 0x17342ab853d0bd6 0x2f96567827d0b96 0x25543cf87c915a9 0x10641d9888f1016) (w 0x2f9c3ea8a8897cf 0x26fc2e48a570be6 0x7c0998041026e 0x176c5f2810501ee)))))) (q (q (q (q (q (w 0x2f963c0878704fa 0xecc5b8cb7112a9 0x10945f4c79f17cf 0x7225f5c10f0bfe) (w 0x25144aa41c9976e 0x2fb65b8879e976f 0x4dc5d54bef876e 0xdd45e083b69757)) (q (w 0x2f9427a4bf18516 0x1a14340805f096a 0x1bdc3d24be58d06 0x1f445728ae10bfe) (w 0x223c40589550f92 0x1f845454bf38766 0x2fd6212841915ca 0xaa45fbc03f0b99))) (q (q (w 0x19b433882dd0662 0x2fd45f98ad9098e 0x1e1c13e8a59021e 0x17ac3b64bf58f02) (w 0x7c29e83a717f3 0x17342e584c90986 0x9f45fa8bfb9756 0x7244e04bf595be)) (q (w 0x18645cc4bf597ea 0x14f42f587c697fb 0x17342e584c317ff 0x47400f4c01896a) (w 0x300625a8c01025a 0x270456c841917e5 0x10401f81250ce2 0xf7c52c83e51516)))) (q (q (q (w 0x2dfc1d94bf3820a 0x279420c8b191807 0x3e408c82171382 0x5fc0c38bf3003e) (w 0x29cc1f28a8b020a 0xd541ab83df14b2 0x2fce13e83e70586 0x63a602c66f15b1)) (q (w 0x61410f4c07811e 0x8cc4bb89e501d6 0x1e7a604c223048a 0x17ac30f4c0b8be6) (w 0x17342e581c9099e 0x7c09b87c7181b 0xf4a607c4b502c2 0x117c58c8b939726))) (q (q (w 0x5fc6068bd89823 0x26441ef8a4e97b3 0x1bdc337899e9827 0x303400f4c158dea) (w 0x4142ed87c702c2 0x2c641d98457130e 0x202c45c888f090a 0x1e944a889551012)) (q (w 0x26ac4d385ff182a 0x8f420c87c90fa2 0xb744c28991131e 0x26944c681c907ba) (w 0x1e1c5c4827d0c5e 0x2d644a8488f8ef6 0x21a260bc48516b3 0xb4c60cc88d12a6))))) (q (q (q (q (w 0xa2c1ba86a70762 0x30765b883b09837 0x22ea60fc1250321 0x722610c86b128a) (w 0x138c6004c2389c6 0x3006342805f04fa 0xc14414894d10e5 0x300c2454c25822a)) (q (w 0x30a62638670984f 0xec2615c7950ed9 0x2fb621285ff17da 0x26425fdc27d17f5) (w 0x139c4cd8c2d8ef2 0x1e7c0828be6985f 0x3dc00f4c318b96 0x17242e585db0082))) (q (q (w 0x3fc2ed4c338bd6 0x30cc3b683e917c2 0x13b4447853d0596 0x9f425a8c2d1336) (w 0x2694341868500be 0x2f8634087810f0e 0xb2c619c7d507d1 0x2f8429584f5111e)) (q (w 0x1a0c342805f096a 0x1a043c38781185e 0x1d3c1418c14911f 0x164c1ba86b305a6) (w 0x30d6119898697c3 0x17c13e84b50391 0x1e6c2f985c8986f 0x254446a84ff0972)))) (q (q (q (w 0xa0c404880b182a 0x2f841698933126a 0x2f8635983750b26 0x12e461cc3c30b99) (w 0x23643a784ff182a 0x21bc405880d126a 0x26ac26a8be110d6 0x269c35983750b26)) (q (w 0x266415787c90fa2 0x26341ec89930f02 0x1a04447878707ba 0x2352447cc2f0d06) (w 0x30564878be1928a 0x30ee31e8c2f8a0e 0x1fe261ec78b0f7d 0xcc438f4c3f927a))) (q (q (w 0xc5a620c66d0ce2 0x25144354c43888e 0x173a623c935188b 0x10d46214c498be6) (w 0x2c61f88e0886b 0x2cdc31a4c3f8a52 0x312e3b487c69887 0x313640489510f3d)) (q (w 0x3102627cb350f3d 0x106c1d84c5189a2 0x20244a8879c98a7 0x10dc225831698ab) (w 0x315e145865e8897 0x40a402c8071009 0x21428f4807874e 0x2e9e08f8ba698b3))))))) (q (q (q (q (q (q (w 0x316e353828b05a5 0xecc31f8b8b1119 0x317659a863e9717 0x317e14586ad0cbd) (w 0x29fa630cb7b0909 0x1e7a631ca770dee 0x2dfc2424c17982e 0x18fa633c3b318cb)) (q (w 0x313c31c4c698b26 0x1d8c195875a98d7 0x2cac5b2863898db 0x1bdc6024c6f845e) (w 0x1de45274c058dea 0x31ce3bc8a6a98e3 0x1c8263ac6810f01 0xb0a63bc75b18da))) (q (q (w 0xc5a63cc34d05c6 0x2d643ce4c7b8f26 0x31fe20d848b18fb 0x32063d28b331079) (w 0x21bc641c91511b1 0x164c16b8507190b 0x2112643c3750d66 0x322e0bc8c89901e)) (q (w 0x32361ba86f718fd 0x2a647c13b02ed 0x2b62648c7fb0ff2 0xd342514c938dee) (w 0xd342534c9586aa 0x154c3904c9786aa 0x321a64cc75d0ec6 0x1ab42824c9b80e6)))) (q (q (q (w 0x327e0d2821a993b 0xaa2650c06d02ed 0x1cc64e4ca38086 0x24c643e8930993b) (w 0x21aa652c41f0822 0x21c2435c63f163a 0x203c44f4871901e 0x18fc60a8500913f)) (q (w 0x329e15e8316963b 0x32a62c986b30a0d 0x6940f44cab80e6 0x32b6407889483d3) (w 0x2c72657cc150c7d 0x25bc03985930482 0x2c765448a37152e 0x1654435c86b05a1))) (q (q (w 0x1cc643897f06e6 0x16644354cb18486 0x2b444ba837500da 0x13fa435c2431962) (w 0x21dc1824cb18b26 0x32ce22b87c690ef 0x14a265ac6ad15ed 0x10b418b4cb791c2)) (q (w 0x111421983169973 0x32f65ac87a49977 0x244449bc939126d 0x330631f874f197f) (w 0x2c52661c7c915f5 0x17c2662c7c90fa2 0x33263c88cc7834e 0x332e44689531079))))) (q (q (q (q (w 0x316a666c91911a5 0x21c416a4c5b86ea 0x1cc3598ca911b6 0x333e5448a37152e) (w 0x24ea668c91910d1 0x203e460874f101e 0xf1a669c0350131 0x24e446b4cd5865a)) (q (w 0xeaa66bc84111af 0x335c0bc41018202 0x164c2cc897499b3 0x29ac64d8a3499b7) (w 0x1cc66c8ca899bb 0x336658f863e9953 0x1fe459d4cdf82f2 0x1c5c3374b3b8ff6))) (q (q (w 0x90c11b89b899c3 0x3396598817699c7 0x1fce3fa87f30015 0xb4a3fac1a30435) (w 0x24e44364ce790d2 0x31ba674c84110db 0x1bcc63d4c6f8c4e 0x33ae62688b898f7)) (q (w 0x5240bb4ced8916 0x33c64a2883e99df 0x1e2c3e04cf39176 0x31e613e8c7899eb) (w 0xed267bc14713b5 0x1ac0bc4cf99996 0x5da67ec11119f7 0x17cc2e54cff80c6)))) (q (q (q (w 0x5cc31f81051a03 0x2b12681c83b1216 0x28fc64d8bdf17ea 0x12d45458adf15c2) (w 0x17c157827d09aa 0x2b125fac6830d02 0x2a2c5708a3f1936 0x341e2c0851e9a0b)) (q (w 0xeca684c59315c1 0x31d2685c809111a 0x138c5fd4d0d8f92 0x2fee341805f096a) (w 0x172c2ab86090a79 0x2d42687c4b50b9a 0x1de451a4d118d02 0x345634087869a27))) (q (q (w 0x2ffa68bc779147d 0x13b42e585cd0aae 0x345c5238685096a 0x2eac1618a3506aa) (w 0x344425a827d00be 0x27bc64d89e297ff 0x31bc074821d163a 0x7840ed81d30972)) (q (w 0x2fd42e585cd0be6 0xabc26a87c50fa2 0x13d42b9888f0d0a 0x19c20f0c05f096a) (w 0x7842294b1d89a2 0x344413e8bab07b2 0xc3c1838bff1a1a 0x12d41a6835506ae)))))) (q (q (q (q (q (w 0x78602f831117f6 0x1f543e887791a09 0xabc26a81e10f06 0x2fec688888f0d02) (w 0x1f5466e41e18622 0x1f4453f4bf589aa 0x7845388c7517ea 0x2fec688888f055e)) (q (w 0xf6422941e18622 0x78427681c90f0e 0x1a0402f827d096a 0xc4418783071a1a) (w 0xe9c607816483c3 0x155c29e85eb0eda 0x13b42e585cd0bb6 0x343434186850c5e))) (q (q (w 0x12d413e805f1756 0x172a5fac31106aa 0x12d413e805f1756 0x31be02185cc981f) (w 0x21ac07581d901cd 0x1734335875f199e 0xa0c6698c6f0556 0x17cc30f8c4b0796)) (q (w 0x1a0415784d5181e 0x9f45d5888f0d0a 0x2ffc3178d0d1a22 0xd341aa8357060e) (w 0x15cc29a852b03c2 0x2fec25a8bf509ea 0x32520ecc05f0622 0x7840ec83d90faa)))) (q (q (q (w 0x786679817683b3 0x2fd6039886b8916 0xb0a5ffc07302ed 0x17c13e8d1103b2) (w 0x303e088817883b3 0x31be14586ad05a9 0x72654a81c91371 0x176a619c3e31865)) (q (w 0x2b7c61b4c958276 0x1e741418c049937 0x68c0f34c058762 0x87c124896c999f) (w 0x1214245845706f2 0x244c09d880d117e 0x31fa68cc63d0bae 0x25b4628837918c6))) (q (q (w 0x87c0d18249003e 0x29fc53e8a830442 0x1fe467e800a9a37 0x17ec29488e10ff6) (w 0x203441f89130c7e 0x121445d88bf1016 0x5040a58d1b08ae 0x29ec4fe8a6d0276)) (q (w 0x164c541841b0486 0xe3407647f994fe 0x1bc4b682490152 0x202c41f817700c6) (w 0x11e424283171176 0x21aa3fdca7d08ae 0x9244b6806f06f2 0x346c0b480fd043a))))) (q (q (q (q (w 0x346431087f90ff6 0x135425a8b2b13b6 0x29cc541841b0486 0x3a23fcca7f0b26) (w 0x31ec12487fb8152 0x189c3e3896d13b6 0x18f422b836106f2 0x22dc48584850916)) (q (w 0x90c3fc88f91022 0x164c5398a830836 0x17fc5c547f994fe 0xaf43fc89b7021e) (w 0x138c538859319ba 0x158c2bd857309da 0xabc13e84d50a56 0x1a0c342868100be))) (q (q (w 0x29ac20d824314fe 0x30dc4db47f99506 0x1f543e887f917d6 0x34344478a8314fa) (w 0x48426985cc8ff3 0xb741d5866f001e 0x9f425a87870eda 0x139c3bc8c9a9017)) (q (w 0x1bb437982c31016 0x30dc18883150a62 0x1a0c340805f04fa 0x1de46028ae0862b) (w 0x22e4404888d12a2 0x2f7a298c41b090a 0x18fc3bc84ed1a12 0x1e7c4a88809121a)))) (q (q (q (w 0x23944018c7a9013 0x2b746828529057a 0x17d43bc8aa11422 0x11643e388090bf6) (w 0x1f44298845708ba 0x1a04157827d09aa 0x223c12186830d0a 0x138c27685630836)) (q (w 0xc563fc81d9062a 0x14c627687791381 0x1722401cc951a05 0x133c19b88098aba) (w 0x7c29e84510162 0x5843c8879318f6 0x117c4d685db0f8e 0x225c64a83d308ae))) (q (q (w 0xaf416e88031022 0x1e1c2c98c7907d2 0x1de44e084e7137e 0x272c3e889cd0a62) (w 0x17c157827d096a 0x76468686850d02 0xc5444782430ff2 0xeca058c88f17d6)) (q (w 0x5cc18ac843177a 0x106408785db0276 0x90c2768c3713a2 0x14c66868b11111e) (w 0x14c4401c77915c9 0x2c63fc8d0d0162 0x43c2ff84251715 0x30dc0e4859319c6)))))))) (q (q (q (q (q (q (q (w 0x2a2c27384ed1512 0x2a543e88a970ef2 0x9f425a80b11536 0x1fe4686888f00be) (w 0x2d9431e40b18faa 0x335c0bb41c98bae 0x175e626883c8a63 0x31ba3fcc4d10ba1)) (q (w 0x31c452c480b80e6 0x204623c87c6901b 0x20fe0ec80b11019 0x1de4541486b89da) (w 0x31d247ccae511c3 0x322c48b486b90d6 0x7c0828c0c96cb 0x4ec0b087c702e6))) (q (q (w 0x2c6422b89d916e6 0x230c45f8845090a 0x18fc4898917122a 0x10843e88a650b26) (w 0x298c2e9862f04fa 0x211653485ff046e 0x293c4228c3314a1 0x2c45318c37136a)) (q (w 0x12d427a878717ca 0x764686888f0d0a 0x17c340886b0f02 0x7663bc8a588163) (w 0x2c4273883f0f01 0xdd467640b18d02 0xeca41fc7d114ca 0x2ac2de48459126)))) (q (q (q (w 0x21ae12d80e301d6 0x392447cb7b0c7d 0x1c464349138102 0x38c2aa85bc977b) (w 0xf9c3c3455581d6 0x30160d381e697cb 0x1e1a606c3551801 0xf9c5264c3387ca)) (q (w 0x139c56a878700e2 0x1de40fc8ae501aa 0x24e444b882307a6 0x122445b88bd12ba) (w 0x27cc1bc859908be 0x7e612d82471306 0x18c038886b1305 0xb0c5268357190e))) (q (q (w 0x2b543c383e718f2 0x9f415784e709da 0x3314317805f09aa 0x1a040588b5d0fa2) (w 0x2c4461148239a1a 0x21ae13e84b500be 0x15cc03180eb1305 0x2b5427a8c87177a)) (q (w 0xb0c526835710d6 0xabc3c383e718f2 0x17c25a84d504fa 0x1a040588b5d198a) (w 0x7e2411cd0d1046 0x2a0c15788230446 0x2c46868cc516ba 0x61c2e541f98d02))))) (q (q (q (q (w 0x14ac29a861f0f0e 0x18bc02f84b509ea 0xf9c60682c29047 0x17c13e88230f0e) (w 0x2c468681f91622 0x60c2ed41f98d02 0x2c40fc87871047 0x15544c141f98d02)) (q (w 0xd5c6438bbd00c6 0xf9c63c82c3149a 0x139c2768ad50f0e 0x17c26a827d055e) (w 0x2d743e88cc50c5e 0x7e468686810162 0x1a043c08d0d11f2 0x155663283b083f3))) (q (q (w 0x1db2435c6f70f35 0x1e7244bc407080a 0x240a606c6fd0846 0x2d86316852916c2) (w 0x113a611c0a51225 0x1e4c408444f87f6 0x313604981909023 0x26e2632c3730915)) (q (w 0x187c2e54c8b884a 0x1f546398a8a9937 0x96c0c38c9a99af 0x321c4b6806301d6) (w 0x29c42958573177a 0x1f1c600879109ea 0xb0c51a835706aa 0xf9c63c8a7f14fa)))) (q (q (q (w 0x9f415787791a2a 0x1a1402f84b509aa 0x7e43cb80b10c5e 0x33b264dccd70fa2) (w 0x172c2b985f31812 0xd5c1aa8c0109ea 0x2fcc51f82c306ea 0x2b843c383e718f2)) (q (w 0x12d413e8c9b15be 0x2c4341868100be 0x7e466b841b0fa2 0x302620d8c1a97e7) (w 0xd542ed8bd90f8d 0x1e1c1f382c30622 0x1a0402f84b504fa 0x7e43cb862f0d0a))) (q (q (w 0x2fcc0fcc4ed0162 0x1a161ef87868623 0x96c05b803d0b99 0x18c07580e7030e) (w 0x15cc5de8c8712d6 0x300427a8a570a56 0x17c25a84d5055e 0x1f445328a5114c6)) (q (w 0xb0c183835706aa 0xf9c1f28b6918f2 0x17c3bd827d07be 0x2c60fc83110162) (w 0x1e1a0fcc4391971 0x1152058c6810162 0x1e02188c4510616 0x2b5a058c6810162)))))) (q (q (q (q (q (w 0x114653a83578ef2 0x1e7222acb930911 0x15643374b9392aa 0x19ba5ecc671177b) (w 0x2fce38f8c411946 0xaa42a980890a3d 0x300626286710cda 0xa0c3ce86f50cdd)) (q (w 0x254c44689510762 0x279c22f84831172 0x14ac60084f51682 0x106c6048ae717e6) (w 0x12d413e82af14b6 0xb2c5788aeb00be 0xc1c3428aed06ea 0x17c13e8a750586))) (q (q (w 0xb2c3e486830d02 0x2c43ea8a8d0fa2 0x29d2341cc750fa6 0x13b422849518ef2) (w 0x2fce0588c750fa6 0x2bac0878c371385 0x2fec27a4c018162 0x30261f4878697f7)) (q (w 0x1f543418681075a 0x2fea60dc2cb18ea 0x2fcc575805f096a 0x31d43e98c1b14b6) (w 0x2eac2e64bf38162 0x245446c85050972 0x1cc35982d710de 0x13545f984e7158e)))) (q (q (q (w 0x1a0c4ce8375096a 0x1f4457687d5151a 0x296c02f827d055e 0x2c463a87d31836) (w 0x108411a848a8d07 0x31d43e9845091b3 0x34445204bf38162 0x2c463a87d30d06)) (q (w 0x8d464a817297f7 0x2bac61b89c31837 0x20f43e987d5151a 0x30041d9888d12a6) (w 0x2bc45fd8a5b0836 0x13b43ea8a8d0f92 0x2c463a87d317e6 0x26745ea8786911b))) (q (q (w 0x2c4340877b111a 0x1a063418c750fa6 0x256c46188950769 0x1d8c2a9875c8d07) (w 0xb5c67481788ebb 0xb5a446c0730d66 0x2f56359889580e6 0x2e8a5f9c0cd0439)) (q (w 0x1b820cbc195032e 0x1b8628b851b0b6a 0x1a2a5fdc7ed0f09 0xc5a600c6b90ca2) (w 0x2edc48d4c378e76 0x1cc036897498eb 0x10bc21f831698f3 0x231e4a788c6885f))))) (q (q (q (q (w 0x1b443c34c9b91de 0xe9415583c49947 0x12d45d54cb98616 0x335e36287869757) (w 0x12a266ec9451269 0x4bc1e44cfd870e 0x18542d4864e9a07 0x246e4a2891a9a0b)) (q (w 0x19324a2cc750cb5 0x22460f4d098b46 0x344637b879c9a1b 0x1e8a68ac4d50d1d) (w 0x346633187a398ea 0x62a48ec9391239 0x173268dc18f0066 0x1ae43c34d1d806e))) (q (q (w 0x235666e88d49a3f 0x165c66ec5090e9e 0x2edc4a14d2180e2 0x69420449438f3e) (w 0x2ede30887b88813 0x348e01980350799 0x34961aa805b0585 0x1a2a693c7090f65)) (q (w 0x4bc2e64d2980ae 0x34b63b583c49a57 0x193a697c3530f81 0x20140054d318aa6) (w 0x71c04e8196900b 0x142204ec2270386 0x3040754d3380e2 0x34de18784529a6b)))) (q (q (q (w 0xf2269cc4eb0a39 0x340b64cd599aa 0xdcc4bf4d3b801e 0x1bdc63e4d3d86ea) (w 0x230646188c09a7f 0x15fa6a0c5970e9d 0x31ec3e04d43818e 0x173426382aa9a8b)) (q (w 0x540b34d478792 0x9fc681416782d6 0x18442e5416b84f6 0x352e1a98c7a9a93) (w 0x35362208431062d 0x121a6a7c6510d0d 0x2a5a243c6f7197a 0x354e4b78d5186ee))) (q (q (w 0x26da42cc8c310b1 0x31ea6aaca830842 0x355e3e287c30e6a 0x356656a8421137d) (w 0x2b426adc8c10911 0x12aa6aec6b50d62 0x1f0a6afc4390726 0x358663d831708f2)) (q (w 0x358e01d832f0555 0x2d2067c57d019d 0x9f469240b5807a 0x358e13d8d629a4b) (w 0xb12163c27d058d 0x9fc1d542c584fa 0x13e625a84f88757 0x13da3a0c6ef0e81))))))) (q (q (q (q (q (q (w 0x12dc32944f7896a 0x13d625a84f48ca7 0xb0a269c4b309a5 0x9f416442c384fa) (w 0x1c6e376871a8593 0x1c7a38ec6ed0e39 0x1bb4390471f8dda 0xaae13d82aa8e43)) (q (w 0xab2154c27b0551 0x101408042ad84f6 0x101637487068203 0x1c0a382c6e90e09) (w 0x9e415c47038dd2 0xade13c82b68573 0x137a260c4af0981 0x12c426e44df8962))) (q (q (w 0xa4e13b829289bb 0x1caa25fc4af097d 0x1bac39447078dd6 0xa5613b82948e53) (w 0x2f6a395c1631721 0x96c6114bdb87ae 0x35961ec8bfa9847 0x32e25afc77b16bd)) (q (w 0x14e459e4cb98626 0x34861bb8d20967b 0x2a5ebc3d517ad 0x1fdc00548019002) (w 0x2e3fe800a8fef 0xc123fec8730609 0x21e4182487390ea 0x21d6440834a860b)))) (q (q (q (w 0xfd21a5c87f0695 0x228c1fa48799142 0xfd645283f490ff 0x14a2440c8dd0a51) (w 0x238c29448a191be 0x229647285289147 0x1532294c8e70a51 0x23ac2b8454d91d2)) (q (w 0x237647d85e88ae3 0x21522f4c8fd0bd1 0x257443c485592ba 0x15c64ae857090f3) (w 0x21fa46ec95d11b9 0x254c2f4487f92a6 0x21d649c88748bd3 0x210a412c9151049))) (q (q (w 0x245442b4843922a 0x153648a854c90af 0x209a429c8c310a5 0x230c1fa48279186) (w 0x22b64a688ac87eb 0x20ca40dc94d1035 0x25344804833929a 0x237e4a6892a9187)) (q (w 0x22023fec94d0ff9 0x253c4094881929a 0x20ae4a7882a9027 0x249a454c94f1151) (w 0x253c3fb48e3929e 0x21ce4a788728fef 0x2172450c94f1141 0x24f4431485d927a))))) (q (q (q (q (w 0x232649e88c890c7 0x24b2467c93d119d 0x24bc40b48e5925e 0x239e49788f2902f) (w 0xc12005c92f0015 0x24bc4514305925e 0x208648488209147 0x212a417c909105d)) (q (w 0x2424465484b9212 0x23a648488f49197 0x2002475c909120d 0x242445248019212) (w 0x213645a884c914b 0x2062418c8b51061 0x22d44454819916a 0x22d655b801e9117))) (q (q (w 0x7a299c533003d 0x281c00f44b38966 0x23d655a801e91e7 0x7a256c4ad003d) (w 0x12dc00f44b5896a 0x14b6296801e896f 0x7a29cc539003d 0x2aac00f48fb9476)) (q (w 0x240654f801e91fb 0x7a483ca87003d 0x2aec00f49099586 0x249e551801e922b) (w 0x7a495ca6f003d 0x265c00f492d955e 0x24e6553801e925f 0x7a49eca55003d)))) (q (q (q (w 0x26f400f494d92e6 0x7600e853c803f 0x14f24a7ca0b0a79 0x6429e40138026) (w 0x14f6512894e8033 0x194a45aca251169 0x9fc08046538502 0x23ce13a88f28203)) (q (w 0x12b247aca2311e9 0xa0425b44ad9412 0x23ee4fb88fa896f 0x240247eca1b11f9) (w 0x280c4834901941e 0x24265188908920f 0x249a48aca291229 0x27fc49549279426))) (q (q (w 0x24b650f892c9257 0x24e2497c98b125d 0x27ec49e4939942e 0x25364b3894c927b) (w 0x2cf200fc9b1003d 0x1acc690494f8a5e 0x257614583b492a7 0xec24b3c28b0cc5)) (q (w 0x106c4e849738516 0x1aac56449978832 0x131c28f49bd8d6a 0xaaa503c5b50d9a) (w 0x282e1e48cd5006a 0x2afa51dcbbb12e5 0x2c340098019003a 0x29be48c865a94ab)))))) (q (q (q (q (q (w 0xa2c37b8c1d0f39 0x2a7e19987b4950f 0x114c1e34aa38e3a 0x2a9e3b4879319aa) (w 0x2aae14f83a70791 0x1212557c4b90b99 0x1bdc6a04ab59796 0x1b6c28e4ab786f2)) (q (w 0xd6c23e4abb8b6a 0x2b0e3c58c3d0f86 0x2cf635186af1591 0x348653b86a914e1) (w 0x1a5634a86a31601 0x1a8e20d84211369 0x1912551caa30f61 0x117c5384d418b46))) (q (q (w 0x15645514d6793c6 0x2cfc3c58d698b92 0x1aa456a4d6b8c22 0x12e432c4d6d95f6) (w 0x35c65998d109adf 0x1d3a6b9c4191631 0x166416c8d75988e 0xc9c6a54d7780da)) (q (w 0x12a425287c30f8a 0xddc6bb44a988ee 0x224448e865a9a97 0x35e60a289f09aef) (w 0x173a6bdcbc10761 0x90c6464d7d8972 0x35fe1218c68991b 0xf126c0c40b0915)))) (q (q (q (w 0x32e665c83a5007e 0x360e1ba8d3f0915 0x14226c2cd6303d9 0x32bc2844d878b26) (w 0x195c43882d8995f 0x35fc6578cc1122e 0x164c03983750486 0x362e1218d829b13)) (q (w 0xaaa6c6c78b0f85 0xf141e3803f0662 0x363e3dc87b50ed2 0x32e61d28cb9078d) (w 0x36461c88385062d 0x358c16c806301d9 0x32426c9c2cb0506 0x163c2944d95827e))) (q (q (w 0x1da43db4d978b0e 0x2a405583cb0e3a 0x5e26ccc1ed1ac6 0x2e6c3a74d9b821a) (w 0x188c31c4b9b8c7e 0x10ac23685f71b3b 0x21cc6cb88a7115e 0x22be1f8887d0ffa)) (q (w 0xb5a204c3a50811 0x1efa6cfc177079e 0x2e3c37a874b0e46 0xdd42454da18f16) (w 0x1ba4375874a9b47 0x9e413b82d29b4b 0x36a60b081029b4f 0x47e08f81a3074e))))) (q (q (q (q (w 0x28b45868d911301 0x29f44ff8d909b57 0x32246cf4dad92da 0x2c41b4d9f90e2) (w 0x1346d7c155106f 0x25b413089b69b63 0x229449484049b67 0x36d643689469253)) (q (w 0x2be26dbc2b110ed 0x11aa6dcc6b10d4e 0x276a234c4690606 0x157438e446b88ee) (w 0x36f623b89f09b77 0x36fe21583051155 0x2d26e0c0c1043d 0x7b42e78d99066a))) (q (q (w 0x370e30d81350f6e 0x12da6e2c0c10965 0x1774264816302c2 0x1db432984e70a2e) (w 0x7b46b183ca9b8f 0x36626e4c61b026a 0x258c6ccc61b026a 0x36644db4dcb935a)) (q (w 0x11dc6c64dcd92da 0x8bc6e58dcf8f9e 0x1d0c11182370482 0x36644b74dcb8596) (w 0x904121822319c6 0x36663a182cb1b96 0x370e6e487691b85 0x12ca6e4c00b1059)))) (q (q (q (w 0x372e1d385db02c6 0x364e6c983250555 0x17342648dcb0796 0x372e4a588710596) (w 0xb5c083810d1b61 0x21c4644817902ee 0x24ac09d8b909b63 0x414091813702e6)) (q (w 0x252c6448db91b96 0x12fa6e8c96d13fe 0x374e32c865b051a 0x251c49b87cf1b41) (w 0x7026d0cdb90efa 0x9244dc4dd5820e 0x4d42e54dd792de 0x372a6edc61b1bb3))) (q (q (w 0x32544d68173020a 0x12244d88c8908be 0x26e46e6894b1182 0x164c2c08961137e) (w 0x2de43c58b9b0b32 0x1df44a389371292 0x377616587431b86 0x1cac0918137120d)) (q (w 0x280c4b78a891b96 0x4fc08381729bbf 0x367c59d88769bc3 0x1074244845908ba) (w 0x21c46d388c10916 0x364a59dcc891bc2 0x4142e683cd0992 0x377c4ee814502e6))))))))) (q (q (q (q (q (q (q (q (w 0xfb459d896f1512 0x21c464482cb02de 0x37445384d939296 0x251c49b8da51b26) (w 0x11844ed4dd19b72 0x369c3cb83ad115e 0x1224457cb9b1b4a 0x3744535848b083a)) (q (w 0x21c44608ddd1b26 0x16046d08da51296 0x1e2c5cd85990b26 0x251c49b894916f2) (w 0x364e6dc8d990efa 0x1d2c191c3231b7d 0x117422b87c70e46 0x375c244848b08b2))) (q (q (w 0x376c1384dbf9b4a 0x1e2c3cb83ad1b7e 0x1edc30d89b69b7f 0x1f1c391874b0dea) (w 0x1e2c6eb848908ae 0x156418c871c9ba3 0x122c3db85cf115e 0x29ac30d81350912)) (q (w 0x5bc6df8dd104e2 0x16646d387430c5e 0x22be6dc878b1736 0xe9c49584e10025) (w 0x29c46e3872b0bb2 0x1bd43db86170c12 0x1f1c37787230e96 0x18c535848908ae)))) (q (q (q (w 0x9c40f787731b62 0x164c6c988af036e 0x36843c58b9b0b02 0x23046cc862f02de) (w 0x21c46d3894916f2 0x1df44a389371296 0x1dcc53642719b72 0x48c09b84ac915f)) (q (w 0x9c645782709b27 0x29ca6ccc4e50a2d 0x9c61388da18ee6 0x88c11b8dc3139d) (w 0x367c0398ad29b7f 0x371e2ae87b49b87 0x29526e8c4e10bb1 0x2e3c3da855d0c12))) (q (q (w 0x185c5c64dd78f16 0x3e409b8bac9bbb 0x18242f885cb0bb2 0x28b46e88ddd14aa) (w 0x23542844ddf8f16 0x1bd425c8cdc91ab 0x186c09a87b70b9e 0x5146de8d8c99bb)) (q (w 0x2cec0bb8a9916ea 0x2af458587971912 0x245c49d8b9a9b7b 0x164c66e89cf1b7a) (w 0x1e2c6ef8ad300e6 0xb2c3a18dbf1b72 0x36f609b85ca99bb 0x9c45718cdd1501))))) (q (q (q (q (w 0x3376083880084e3 0x4c00c801d120d 0xb6432b874e9b7f 0x378e03985930a12) (w 0x122c6f2c77314d5 0x36e43be894b1182 0x10f42248ce30816 0x377c5694de784e2)) (q (w 0x24dc57c8db91bc6 0x22ec45e8c4517c2 0x379c5718a990916 0x102c21e844919c6) (w 0x214076427184e2 0x1f3c2534de7814a 0x37ae3e78d8c9bd3 0x129a69ac0791a69))) (q (q (w 0x58c6e04ded88ee 0x37be05480e29b83 0x18fa6f8c237136d 0x11ac6f44df38b1e) (w 0x15f40684de983de 0x50c0bb4df580f2 0x9544b64df780ca 0x37ee32d8a189bf3)) (q (w 0x15bc3a44dfd84ee 0x36560a48d949bff 0x88c11b87731b99 0x9c41bb87430596) (w 0x29c46fa8c3c9b9b 0x16042c980ed01d2 0x11d431f833512da 0x129c2f986170e3a)))) (q (q (q (w 0x37a43e78b55171e 0x2de41bb83610e86 0x37a66dc877d1292 0x18fc25c81051891) (w 0x1cc2c9850902f2 0x194c1d3876c9893 0x13a457f81650f16 0x37d62ec85db09ce)) (q (w 0x29aa6f4c7731bd1 0x380e3b98e0186ea 0x37a66e682711bd2 0x3816130824b12c5) (w 0x37d433b8dd10e81 0x1f0c61e847514e2 0x38046fc878b0f9e 0x31241bb874302de))) (q (q (w 0x32244a48c8316f2 0x1dcc6dc877d1296 0x32dc4648dd29beb 0x161c2c786231c03) (w 0x1bd431f86390b26 0x1f3c5aa8b8f0be6 0x2a2c4bb825513ca 0x37d45508add15b2)) (q (w 0xdd41bb8dcd1bd2 0x2de44a0891904e2 0x37366dc877d1292 0x9c46e6843d1c05) (w 0x48c3958abe9b9b 0x37a62e485cb0992 0x2626fac8590405 0x39c24980531a46)))))) (q (q (q (q (q (w 0x15e42be85e101d2 0x1c7419a8c3d0aea 0x2e3c6c68dd70c2e 0x10f45ba8ddf16aa) (w 0x37345718a991302 0x9c41b0837706ea 0x1d0c165816f0f2e 0x2b0437b86588133)) (q (w 0x2c3a138c4af1552 0x2a0a691c6e90f3a 0x1dbc5824dcd8ee6 0x380e08285ca9bbf) (w 0x35be09a8d6f0b9d 0x134a703c6f71be2 0x7b42e7855b007a 0x1dcc7034e09826a))) (q (q (w 0x1bdc599879b0be6 0x1df44a089191b9a 0x23146e94e079b72 0x1bac2b78e009c17) (w 0x250448c863d0e92 0x312437b8947126e 0x2de44a58c891906 0x3802706c77d1292)) (q (w 0x2722700c5870dee 0x38061388e011bb2 0x3832707cdd91371 0x17fc2fa85fb1c02) (w 0x373437b879b0be6 0x2504599891904e2 0x32246418e071892 0x1df44a48b791296)))) (q (q (q (w 0x1dcc53b4e019b72 0x380604c8e011c0f 0x196a706c4150f3d 0x4141e58e118506) (w 0x2afa709caf91b72 0x295269acde71a6a 0x16842d68de78c16 0x16b608f8d351bd2)) (q (w 0x4ec3b48e1302e9 0x135423b85e10f8e 0x16b456980731956 0xd846dc87490e46) (w 0x27c411183771302 0x273c21d8ae3045e 0x2f844ad8c891532 0x255c49b89551236))) (q (q (w 0x8dc1ba86f70f36 0x2647008b1715f2 0x164c69a8ad28b5b 0x17cc2d64de98b02) (w 0x27c408f8de91bb2 0x88c11b822f139e 0xddc4c0836115c6 0x374456945ad9c02)) (q (w 0x2f845bc8a551892 0x256430586191912 0x1e6c6ec895b12aa 0x2be437b8db9139e) (w 0x37a608285cc9893 0x4ec52a81730986 0x2d845c08dd10bc6 0x384e5718abd1616))))) (q (q (q (q (w 0x7140e180290141 0x365c40c887d082a 0x2b4c7098623032e 0x161c2c78c8910a6) (w 0x18e431f895b0b26 0x2af45858a2b0f36 0xdb41b283770dee 0x3856599879a9c27)) (q (w 0x2b8c6248b371c25 0x26458b8af90dee 0x273a2d6c5ad1c02 0x31262f985ff1bb2) (w 0x2e043958161157d 0x2e065718b4713e2 0x2afc0918aaf0cb1 0x16b2709cb4709d2))) (q (q (w 0x2647008b171892 0x385e4358af88b5b 0x1d3c5c0859315a5 0x8bc70b8957126e) (w 0x2be42d68b170dee 0x2e067008db90132 0x3744305861914a9 0x164c6604e178b96)) (q (w 0x385e09a8e169c33 0x386e0b08163157d 0x255448d8e130bb1 0x2e0470c8ad310d6) (w 0x2be437b8ae31b72 0x16b404c8e01162e 0x2647008b171892 0x16b63e78b8e8133)))) (q (q (q (w 0x30fa5c0c7230ec1 0x2c946c64c3f8286 0x1f942d687111893 0x384e1f683cc9c03) (w 0x1940bb804d05a9 0x1c1270cc8711912 0x38763748881124a 0x376c70fc7731be1)) (q (w 0x37b63ec8dec9c43 0x388e1be87fd1105 0x3732712c02f0cc5 0x22044764e219c42) (w 0x389e5838ab90b36 0x166c47788c71ba5 0x374e27385d8918f 0x238c463831f0e09))) (q (q (w 0x13ec2b3859b11de 0x1962471c9411232 0x2464471853f0a86 0x30f2471c77d1282) (w 0x29e43968e298f96 0xbc0bc4e2b94fe 0x38be64a81769c5b 0x2644718e3180da)) (q (w 0x18e431f894b1912 0x1df44a48b791c42 0x27fc7008a7e91c7 0x3272700c43d14fa) (w 0x3802719c4b1095e 0x195c64e4e358ee6 0x20cc0aa8e19009e 0x1c1470e89250c46))))))) (q (q (q (q (q (q (w 0x25246418e33063e 0x1cc0bb817901e2 0x3632382c94b1912 0x29ec5b04c9d8f96) (w 0x102c7088e129c3b 0x5bc70e81fd090a 0x55425e88369c23 0x250448c8e190cc6)) (q (w 0x3c44a48c831c66 0x3224039817702f2 0x327453f48379296 0x38763c587c6993b) (w 0x102c24284571939 0x188c41b82831c26 0x1c146fe8a6b1c22 0x38cc0bc8177020a))) (q (q (w 0x5bc53880730b16 0x322446080990596 0x320c4a089191296 0x1dcc2b3877d1292) (w 0x18e404c88e31c6a 0x25245bc8e210c7e 0x30fc5b047058efa 0x1c163828dcc906f)) (q (w 0x222e1be888b0a51 0x10ec53f8ded13b5 0x88c6f88a6b11c7 0xf4a61fc22f0486) (w 0xb5264ec33d0676 0x1ba43cd4e11851a 0x38d63b98c3e9c43 0x9dc16a4e3786c2)))) (q (q (q (w 0xc743d24e3984f2 0x1e7a71ec7011c77 0x1dcc0aa4e3f8822 0x45c31181558002) (w 0x5e40bb88a101e2 0x1bfc2cd80731c66 0x20ac41988e90f36 0x221444188891c1a)) (q (w 0x252c644837d1c46 0x2ccc71e8e211906 0x2de431f85671282 0x38ba415c77d1292) (w 0x10a2419c94b1912 0x22a43fb80a11baa 0x1942cd88ef1026 0x20cc409c07300d2))) (q (q (w 0xeb45b0879f0bce 0x2ccc710894b10a6 0x20ce2b3877d1282 0x277c0fc82551bd9) (w 0x2acc55c8a8512e2 0x3242419c8331412 0xb5409e8143051a 0x23b42cd807302ee)) (q (w 0x1d824efc881196e 0x2ab437a8dd58e5a 0x2a1433d86590fb2 0x246425884af1572) (w 0x19ee49f89231282 0x3224419862313bd 0x2ccc710894b10e2 0x160433d85671282))))) (q (q (q (q (w 0x1df44a48b790c7e 0x248e37f879a9067 0xc0c1a0833b1065 0xd841d6882b0672) (w 0x2ccc71b89231c7a 0x22221a0c77d1282 0xdf403984bf1196 0x9dc1808e390cbe)) (q (w 0x252c43883410006 0x246459989231c7a 0x45a180c77d1282 0x188c3cf842102aa) (w 0x5e40bb8ba301e2 0x23a42cd80731c66 0x322443d882f1072 0x159c7108c831296))) (q (q (w 0x25245bc863f1246 0x1df44a08b331c7e 0xd0664d859a82ab 0x38e432f8073097e) (w 0xd8c0aa800304ee 0x252c43883ad0602 0x18fc49185671c7a 0x2ccc4a48b791c6e)) (q (w 0xc063be89411232 0x37b2415cdc9022d 0x38c418048338496 0x252c64480991c6e) (w 0x384a180c77d0e0a 0x38d431c47058506 0x1df44a48b790602 0x2a0a180c3610132)))) (q (q (q (w 0x1a471648399c56 0x10f421d89d09113 0x23a6644894a9197 0x1d8a4efc53f097d) (w 0x67c1024c9b8e5a 0x37b603982d49b93 0x2f2712c28d1c49 0xbfc23382070ad2)) (q (w 0x22c440e888706fa 0xdf417f8466903b 0x206c3ff88831166 0x80c1008569017a) (w 0x1a440e8c9101e6 0x2f66fb817702e6 0x80629285230b35 0x119e5418e0114d5))) (q (q (w 0x324447f81070c01 0x1ed2292ccb71146 0x15a621e83cb0ed2 0x81a300c76f1071) (w 0x1df23ffc33d067e 0x1dcc233481d91d2 0x221e70181729073 0x1802451c8890cbd)) (q (w 0x141a458c7730132 0x1c0433148ff80e6 0x220c462837d097e 0x2316374865a897f) (w 0xc76380831d0f39 0x35f26fbcdd91375 0x26bc32f8e01826a 0x38dc7174e2b84ee)))))) (q (q (q (q (q (w 0xb3c3be894b1912 0x38b6078882a859f 0x26b2718c0430965 0x116c2424e359bb2) (w 0x32544434e378822 0x17cc720cc89110f 0x390e3be894b0486 0x39161e787990909)) (q (w 0x26da721ce430601 0x37e671a8df911c6 0xc0c19e833f1b91 0x212429484bf0c52) (w 0x4f400588050fe6 0x5e40398e0f1bf2 0x38ac1b083ad1c5a 0x20aa181c8a3118a))) (q (q (w 0x1b40bc80f11146 0xc0e71583ad0606 0x220431480bd0c79 0x1a403988c5097e) (w 0x7fa05ec17700da 0x2f419fc33d067e 0x383c4158df901e6 0x5dc0b9806900da)) (q (w 0xeb461f8e190606 0x38ac42c8c8906c2 0xc0e2ca8508817b 0xb3c72187730179) (w 0x252448c8b791bee 0x17fc3be894b1282 0x17cc45885fb0bea 0xf2a05ec0990602)))) (q (q (q (w 0x19467742cf820a 0x2f605e8e068603 0x4c00e801911f9 0x228e18f8e3a897f) (w 0x1f0c3e3872d0fe1 0x24643fe8e0a9163 0xb4a61fc77d1282 0x41461f83430e0a)) (q (w 0x32540bb817300e6 0x322423f82cb02de 0xfc420588711b4e 0x2304245841f0912) (w 0x272261fc77d1296 0x17fc3cc8c3f1ade 0x250448c85f30bf6 0x1df44a588c10916))) (q (q (w 0xa3403482d8987f 0x1dcc61f860099df 0x38b2300c0bd0132 0xb5c0bb8179009a) (w 0x37644db4c3f9b4e 0x37262f985ff1adf 0x5ca6fbc1371211 0x21b416b4df9903a)) (q (w 0x36d416c4e0b9082 0x4d470982830efa 0xb2c54d89b90892 0x5e467482d89b6b) (w 0x38ae64189489c33 0x180404c8dc908cd 0x1806396868c88cf 0x1c12233c77308cd))))) (q (q (q (q (w 0x1c160bc82d9020a 0x21a46e4c9190cbd 0x6d612581b49c77 0x383a700ce010a11) (w 0x3712721c243046e 0x172c2e480eb0246 0x25842dc839d168e 0x37644e689bf1362)) (q (w 0x18c0398e351b8b 0x172c091801e9c8f 0x26fc4b0808500f2 0x371671a8dc51bb2) (w 0x3712724c1350b9d 0x1df44a48c831c02 0x18cc7218e471c3e 0x88c11b822f0482))) (q (q (w 0x119e23380990be6 0x38c2319cd851c25 0x2f2c3be4d8584f6 0x33bc61f4bcb8916) (w 0x387e64488711c03 0x38c63be8e411295 0x18e46cf81fd1b61 0x12240bb8da71c66)) (q (w 0x32244388c8316f2 0x1df44a589491182 0x21c43824e4180e6 0x1c16165816f1912) (w 0x20542f380a10389 0x165464888050a52 0x3c4143858b0b06 0xb5c31f8639009a)))) (q (q (q (w 0x5dc0bc8cef05b2 0x3224438885316f2 0x1cc3be894b1292 0x36fe54a8dbe902b) (w 0x1e7c16b84271b6d 0x3244478859b00da 0x21c464483011bc2 0x18fc31c85671296)) (q (w 0x2ccc706894916f2 0x1782478c77d1282 0x383a6dbc13b09aa 0x102c4a14dc59b8a) (w 0x36d409a86330efa 0x1cc165816f19c6 0x90c11782411b8a 0x25b24a1c223046e))) (q (q (w 0x37c44718a7f073a 0x90411782230ee6 0x119c71889431b6b 0x384a4a1c099017a) (w 0x176c09d8173020a 0x21cc1a182d30506 0x122471f840b083e 0x2304165816f1796)) (q (w 0x252c4388da71912 0x1df44a08b331c42 0x4d42058dca9b8b 0x27744dc879f0492) (w 0x37145018a8912de 0x166c4778581017a 0x159c4a08b331246 0x25245bc863f0c72)))))))) (q (q (q (q (q (q (q (w 0x371604c84670efa 0x204a6e5c4211795 0x1e7c45084270bce 0x37147068dcb150a) (w 0x21c46d38853075a 0x23bc71080bd1296 0x2ccc491806d0b36 0x18fc31c85671282)) (q (w 0x119c3be894916f2 0x118424448138132 0x1c0454281551b8b 0x204c31188c71102) (w 0xeb4036859b11da 0x21c46d388c10132 0x18e42b380bd1296 0x2de431f89231c42))) (q (q (w 0x250448c8b331292 0x1c120aac4670efa 0x2ccc4a5879f0816 0x552380c77d1282) (w 0x119c05e870100e6 0x277c29f834082ab 0x198c1a183228683 0x250448c82d3118a)) (q (w 0xfc44a588711b4e 0x239c100862c85a7 0x10ac45388ab1186 0xfc42b382d3050e) (w 0x166c40c88f68403 0x166a050c5450142 0x2124473800b0a42 0x70407a85e70342)))) (q (q (q (w 0x384c08281730142 0x80420e865f0506 0x1c14032806d0682 0x2f2c244840b07e2) (w 0x230416583ad02de 0x250448c88531912 0x252c4388cef1b4e 0x2de431f86390ace)) (q (w 0x14ca005c77d1292 0x13842ef816102c6 0x185c3048dbf168e 0x280c54489dd1536) (w 0xa0c32f400b8016 0x1b408283411c26 0x102c0fe870502e6 0xb2c0b78bcb0912))) (q (q (w 0x33bc4a089191182 0x252c644856710e2 0x2640058de50efa 0x18e431f8943017a) (w 0x119c3be894916f2 0x2a4c40a400b82aa 0x1c1461f840b1c82 0xeb400580731c66)) (q (w 0x25246418c8908ce 0x252c4388cef1b4e 0x238a005c0bd0efa 0xf4c4db8dad1b66) (w 0x10a41f783f1192a 0xeb46e48287059a 0x250423f894b113e 0x286454806d0efa))))) (q (q (q (q (w 0x369c47885270c59 0x18e42b3894b10e2 0x38844a48b790c7e 0x11a43be89411666) (w 0x3d4394834a81eb 0x21cc6e482cd0ede 0x1e7c0508e0d084e 0x206c46188df0176)) (q (w 0x166c47788ed115a 0x2f24032806d0682 0x252c4388cef1b4e 0x388423f86390ace) (w 0x25245bc863f1246 0x38bc3be89411666 0x2863be894b1912 0x1f641668b810cf5))) (q (q (w 0x22844b8865f073a 0x231c71388ef0dea 0x246403683410b36 0x2ee23f85811282) (w 0x4f40a28a6d106d 0x28431180bb02ee 0x2ccc6448e211246 0x21c46778da71282)) (q (w 0x18fc31c85671296 0x2863be894916f2 0x286050847f1071 0x320c71987731b61) (w 0x21c403989491b4e 0x14a205dc77d1296 0x2ec311814514f6 0x30fc02680f1100a)))) (q (q (q (w 0x162c0bb817905ae 0x2c05080731c66 0x33bc31f86390ace 0x21c46418b791b4e) (w 0x1df44a589491912 0x119c05e8099075a 0x2866e88dbe8017 0x2ee2e685570c3d)) (q (w 0x2e3a05ec7331879 0x278207ac4470e22 0x2820aac019003a 0x3792050c60b0c32) (w 0x32e418b41a18486 0x8061ca83890383 0x36d20d0c1a10015 0x2e0d0800b0132))) (q (q (w 0x169c10c81d101d1 0x6860b180c10032 0xb3606385a701d1 0x12d2169c7cb16b5) (w 0xe4c2534323803a 0x1f6423b824b1aae 0x137c4678cb68683 0x2e0058e068697)) (q (w 0x26f434f8dd315e5 0x5da005c00b0d56 0x1dbc56d43ef963e 0x10a6396868887e3) (w 0x10ae1b1836b10f5 0x3d2005c00b1b41 0x6449344478f96 0x119e56f801d0026)))))) (q (q (q (q (q (w 0x1422234cb251aad 0x3802290c63d182a 0x122c45d8cf1188a 0x19ee1248d348a4f) (w 0x5e444480f1022d 0x2b4c0398caf02ee 0x32241d681b71c2e 0x38fc215882f122e)) (q (w 0x2c2c31f890d1666 0x10843cf47019456 0x24345998701139e 0x2d6471b47018c7e) (w 0x1c165d18b611c7e 0xfcc31688eb0855 0x214c24281c503ee 0x15143d2895b1182))) (q (q (w 0x10842b385230dfe 0x11b6459846c838b 0xb5a291c00b1501 0xb522a2c4891842) (w 0x38b41468e251c8a 0x2464180817702f2 0x234c4608c8910e2 0x12e4039850911b6)) (q (w 0x273c70b8e4915a6 0xeb42f985ff0c62 0x313a394cabd1456 0x11641fa48138842) (w 0x23bc3cf887312b6 0x714382859b0bce 0x1084409863f0ace 0x28ac5698e17139e)))) (q (q (q (w 0xdcc5718abd1616 0x32420e2c36b06c6 0x4fc1e788771c22 0x1214180817708b2) (w 0x256c4608c8910e2 0x334c07643cf8f3e 0x384c30c81a11ac6 0xfd612481350c66)) (q (w 0xf3c2058421139e 0x1c142f1862313e2 0x1c042c085670b16 0x26040e284fb00e6) (w 0xd841b9836306d6 0x2af45868b0b1456 0x5bc16580991626 0x2b8c54c85230e52))) (q (q (w 0x273a0e2c00b15f2 0x245c59d83cf9c2e 0xf3a2cdcabd1616 0x1ca45698ced0842) (w 0x2cec61f43cf95c6 0x245c25e8c8910e2 0x179e039863f195e 0x18ce158845d0a89)) (q (w 0x188c4f8820107e9 0x273c31987050bc6 0x26042058421083e 0x159c2c5859519da) (w 0x13ec03985e70b02 0xeb439481c5079e 0x2c345858a2b145a 0x2645898ae3157a))))) (q (q (q (q (w 0x148c1f68a9915f2 0x716005816f0596 0x5dc0a2813f0339 0x22dc45d887919e2) (w 0x6762088459090a 0x18cc293841f10f5 0x14a4426819d0856 0x1cc2908583114a)) (q (w 0x385c2e78ad30972 0x17ec2fa89cf026a 0x28ac1d685f30bfe 0x17a20cecabd1616) (w 0x22940a2813f0336 0x2b4c039858302ee 0x248c42589cf1c2e 0x28ac380842b1026))) (q (q (w 0x245c6448abd1616 0x18e44868b331c7e 0x370c244419b833a 0x245c460819b0b36) (w 0x2be40e2819d0c72 0x148c0058a9915c6 0x6763b387c68337 0x18045c386871a4a)) (q (w 0xb2c0e2c4e70e5a 0x2b4c34b8b030d22 0xf4a100caf90d5a 0x245c22f8145113e) (w 0x2b8c100819a879f 0x66e00580991626 0xe9c0918cd51a8d 0x13a42ec4201968e)))) (q (q (q (w 0x1486617863e87eb 0x30f20e0c4350381 0x1f2c07a81c10e6a 0x70658b8b0d145a) (w 0x148e67888bb0909 0x5e20e0c3ed0381 0x66c0e0452799e6 0x5bc16580991626)) (q (w 0x514298419b8016 0x20cc25c89f10a12 0x18c44e7843b1c92 0x222a0e0c5f30bfe) (w 0x327431f85950b16 0x2ccc597890f1146 0x5dc41e883b19e2 0x166e0a286230c52))) (q (q (w 0x1cb42f3c7771605 0x27c423b87c50bd3 0x2af4585859b0c67 0x1f64569807308fe) (w 0x2be435681c11626 0x2c4c5408ad300e6 0x1f6423441c186c2 0x1bd46ea8b0288d3)) (q (w 0x18fc3cd82b50b02 0x2ccc436890f05ae 0x5dc41e884119e2 0xacc25d834a8b37) (w 0xb5c2848507056a 0x5dc420886d11ae 0x1ab40a286230c52 0x18c42cd434b80e6))))))) (q (q (q (q (q (w 0x11dc4f881450696 0x2c2c0e085e90f8a 0x1cc57c86ad157a 0xe4c54087d915a6) (w 0x66c5168b0d08d2 0x70604c800b1626 0x11a40e080f5162d 0x66c3ec8b0d145a)) (q (w 0x70604c800b1626 0xd2e42088d70a11 0x5144c081770b2a 0x382425c89f104c2) (w 0x273c21d8e491066 0x166e56985f30bfe 0x10ec13086191c11 0xc7c18d865a8c63))) (q (q (w 0x66445046979232 0xdf423188850406 0x160c2c586971c46 0x243c3ff86370b2a) (w 0x20f441d8cf110aa 0x166c319814502ee 0x2af45858a2b06c2 0x1cc57c86ad08fe)) (q (w 0x2c4c54087d915a6 0xe1c5928d448333 0x1a3a101c7d90726 0x1d9c3c88a5509da) (w 0x28b423487bf0e26 0x2c0c3b087d9161a 0x18dc15782b50b02 0x33c4436890f05ae)))) (q (q (q (w 0x17a410187d91082 0xdf65168b0d0d5a 0x27c4231c4770f89 0x166c1be8177028a) (w 0x28b40cc85e90406 0x1cc57c86ad161a 0x2c4c54087d915a6 0x2c5c07a8c488333)) (q (w 0x28b43ec81c10332 0x2c5898ae3161a 0x29520ccc19b0132 0xad416a419b8c2e) (w 0x179c36081c48383 0xdf667283d2838b 0x7122cdcc750cb1 0x2b8c5408b130596))) (q (q (w 0x6660cc80990016 0x7162cf85ab14a9 0x10ec70486311bcd 0x14cc05280e88bd3) (w 0x182c0d080c70b4e 0x28b470485e90c62 0xe7408f843b161a 0x6842dc8d348343)) (q (w 0x27c44c0811f073a 0x8bc12089cf1532 0x66411182370486 0x2640058ae31626) (w 0x26635f87868017 0x134a0ccc7d10f09 0x6862e585cd0aae 0x3922f4c00f0246))))) (q (q (q (w 0x1ddc56546318492 0x1e0231bc6bf0c67 0x1cc31b86978fa2 0x18de005807314e2) (w 0x176c2ec805d02c9 0x5bc382c5e90e03 0x1ffe25c85048e53 0x210409b88d70b9a)) (q (w 0x58c26a8177096a 0x17a42ed85d90276 0x27fc35687291027 0x205631b8a7114ee) (w 0x155c40cc01309a5 0x24aa40dc5cb0b9a 0x287c409482f8032 0x115c1e982b51596))) (q (q (w 0x1afc27b87330f8a 0x17643e887810d22 0x2cbc0b7870502c6 0x176c09d81771076) (w 0x1efc3b386889067 0x20de35f87d10e5a 0x2c43df87670d0d 0x1f4435f88370e5a)) (w 0x106f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,74961813346609485027024921),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(76,136905372786872),(78,25942836127355921462632720756362311845709443399697),(80,8154429265013311250496),(88,1121523314164293729),(90,108313439240333),(93,9298167940976810885268),(94,140754468872399),(103,131401304367238),(122,1153060609002479789),(128,12081062043),(143,968373436358566035),(169,118477903297335521668382726),(170,70730204155725628113453086),(179,117658348617879),(181,101167217795225),(203,17613853160286055090968586459025743899),(204,16712081592),(205,9335169515515287289976),(206,15973769406),(208,125357748551812),(212,1126020867819806867),(214,837758051981418645),(218,65893578449967793822720146),(224,89464348038150891455676424),(226,9150670547930928717944),(228,29319919505397767626555414),(236,117659824218164),(240,1445673074249875464),(244,66497856896837421320347788),(252,8633945525140149616802),(256,7416419879479753851027),(257,8892402628895131967650),(312,13135216812939207835715),(329,10773132750418941878276),(330,10773348923201055662084),(340,810742502202318980),(341,1026915284316102788),(342,1026919682631049348),(347,10847144907794660253702),(348,10847144912193109417990),(353,95668787273862),(354,126455515512999),(355,126455112851590),(356,126455515504774),(358,72845418376549429549342860),(359,846776247694688277),(361,139104395952316),(384,10330424401798990340103),(385,99135754568056224505536520),(386,14794766160564486242338),(392,1135012671898681500),(394,154485410668564),(398,1711436584655921197),(401,579421832443704368047410167940),(415,86440004095051986280595478),(416,8892199941621052334237),(421,10367538587771379154952),(427,123159664394295),(446,18740379517029239962648584),(469,102266662445202),(487,13023694080253842677785),(503,1589788262325731336),(504,126458199482454),(506,14430052487),(514,13429788191944442740780),(516,75564874335441879479607453),(532,1085495069049110694),(533,122105418783587037975224354),(535,8633945525139679756445),(538,9335106447525834768546),(547,139104395632813),(549,9335106447525364908189),(551,9298023808193998979227),(552,15034138720),(554,19647332212727234408218646),(561,140753461846175),(563,981902380337037398),(564,1085496166010159266),(565,106115690315806),(566,14757679017633627095070),(567,8633945526239057166495),(579,2535581005434108737882547498123296),(596,9445602261633315635359),(598,80273342496835),(601,887298196832829572),(602,896305396087570564),(603,124804368744580),(607,8634103167071704154212),(608,1459221259950268420),(617,1026932878649892996),(622,12027736546106405347334),(623,12027736550504854511622),(634,963883583378350214),(635,1035941177416278150),(636,1035945575865442438),(656,257520848017045989606123896840),(657,1265547233580253216),(658,1382790497486574173689316830798016512346079236),(659,1445673074249859080),(660,15053020595190753755202),(662,923326993851793540),(664,1481701871268839432),(665,932334193106534532),(668,986377388634980484),(670,119860593524899),(674,257511175503540295367743766536),(678,129661279064764051601522700),(682,2398355985748044578848),(692,77380587498735597255950484),(696,124825649582289029129879566),(717,1715930838636208196),(726,139104060186812),(747,154489773064252),(755,136354877866039),(756,125357748822163),(768,1085495069048881318),(782,9445872508949925167261),(792,62870009391721022342922376),(793,126457259556919),(795,4888625275590935844559228760170505),(809,128658297356515),(829,5030552625516973389041000359534712),(832,136904701436071),(833,209460522156052),(834,136904768397465),(842,1080990362527146085),(843,16712081640),(849,810733703222796349),(880,5030607103040759198264794079887496),(896,118208104431762),(897,13429734148748914294828),(898,8412683681494750970008),(899,1648378493358686254),(909,1135039063399366860),(910,1080994217999302828),(911,1135039063399170220),(912,1135037413527748780),(916,8412683681494750969881),(917,118210990170247),(928,1080995317645164718),(942,9445818464106941358256),(977,1607853793696514108),(1017,14351864145614343290884),(1018,7010483411371720622227),(1019,14499438098204019703812),(1020,125908846542981),(1021,62870636653085369849487502),(1022,14352044302795457003554),(1023,12101951378659562012680),(1024,14942159955973048942596),(1025,138552827412535),(1026,15089733908562725355524),(1027,815236205016940691),(1028,15906480324),(1029,89464237222577360865640473),(1030,14362771508),(1031,11843318661460032880688),(1032,15973441695),(1033,310373245691212702284599551663898164928520),(1034,328070089070877844389366566575588549853209),(1035,3285261),(1036,70730573144651400432124101),(1037,8634103167071704121492),(1038,18858582120),(1039,139103322210492),(1040,3318031),(1041,118209916444825),(1042,3514641),(1043,3547409),(1045,163423802475829895813851561988),(1047,70730204155725627308146742),(1048,3350805),(1049,338961285071549494502634856174575235047432),(1050,70729281728435107755532450),(1051,136905372786785),(1055,42706500130277928152063897329645985824),(1057,3514649),(1058,235299515310100),(1063,2531613),(1064,3514653),(1065,3547421),(1066,3383583),(1067,3514655),(1068,3547423),(1070,3252517),(1073,3252519),(1077,1711436585461653596),(1078,3481897),(1080,3547433),(1081,14499618255385133416482),(1082,128452426897000134244352014),(1083,14610298719827390726178),(1084,1860020734991491098),(1085,14905446625006743552034),(1086,15089914065743839068194),(1087,1878035133500973082),(1088,14352044320389790793794),(1091,1261128856371462169),(1094,279796513545776008663348224020),(1095,1445708812874547232),(1098,89464347903039054343880729),(1099,15168135323),(1103,3547447),(1104,14499618272979467206722),(1105,1711436584051941421),(1106,14942340130748496445506),(1111,991299),(1112,76171551124778208997146814),(1114,129202415255684),(1120,3547457),(1124,3252549),(1125,869298644079050780),(1127,3252551),(1130,13614165544744260239368),(1131,3481929),(1132,11806479192864883712025),(1134,1860038329325281306),(1136,16912449623),(1138,3285359),(1140,3088665),(1141,3318111),(1145,80273342496803),(1146,80273342496875),(1148,16913186940),(1149,756685010740740136),(1150,1026900988382969956),(1151,99135754491495030974652441),(1152,900800198816596040),(1155,864771401797632064),(1156,1134987379439861884),(1161,62870046267194771252543621),(1162,1080944183911415920),(1164,3416421),(1165,3449189),(1166,3481957),(1171,963850593599782998),(1172,2515288693821595319438654726225964),(1173,80273342496822),(1174,1035908187637710950),(1175,684627416702812184),(1176,13540387563552236732450),(1179,3481969),(1180,1008886589873487968),(1182,810728206269186100),(1186,1715930838636208164),(1190,657604719426961424),(1191,9445872508950932054216),(1192,15033172055),(1193,4169450589554852831249),(1198,1387164214124421140),(1203,107598382910851808959569961),(1209,1387164214594281513),(1227,1134992872366907445),(1246,1026930674324283433),(1264,711649014467035166),(1283,1085493419378811016),(1285,68915560935102388437680265),(1309,1878056573977665577),(1322,1117012568181407864),(1335,1878060425221546020),(1347,4612194980714644938793),(1359,9445872513899875238061),(1361,77380587633869427754893516),(1363,76171587766038935874273428),(1365,8449437547607555735699),(1367,1212485),(1370,1697892797807820832),(1371,911161652015335430037306875921),(1373,8892344063958369771656),(1375,1116972980930379896),(1377,1153060605714186398),(1420,11806208974138932191261),(1421,1139547059998621724),(1422,1044961022799282309),(1423,2892057),(1424,828761848849604741),(1425,6936804533563372503173),(1426,1053948428495978658),(1427,1013430876397641888),(1428,3023205),(1429,12618009843414641926169),(1430,3383639),(1431,3383607),(1432,2547993),(1433,3416445),(1434,3121505),(1435,194072191795292),(1436,4612172460519766851616),(1438,1026930674324349033),(1439,140754468831452),(1440,14429708441),(1441,689133764974657566),(1442,13490094213),(1443,13490364549),(1444,3121521),(1445,37783101322573159686963280),(1446,1387141674135953433),(1447,833250051756654632),(1448,136904768397481),(1449,1157562001754161216),(1450,139102986444988),(1451,14765432985),(1452,3121473),(1453,140754468700348),(1454,141303955292224),(1455,9445854489600122683432),(1456,262472003637517751443241058334),(1457,139102986444981),(1458,1589788262325714952),(1459,123709823656096),(1460,833250051756556328),(1461,16980582632),(1462,139104932913353),(1463,8264699857353216622664),(1464,3121461),(1465,98966113534004),(1466,141295566651456),(1467,1153058407294894249),(1468,3514721),(1469,2892097),(1470,1445708813008764960),(1471,2629941),(1473,15827743316089871400992),(1474,15348127970173423058976),(1475,127008023060630),(1476,833231906056503320),(1477,29319845686885279139627028),(1478,14765629641),(1479,140754468831420),(1480,118210990096519),(1481,230905831325756),(1482,1153058409979388088),(1483,84122639171612),(1484,120960038019220),(1485,500954135271504611083693451522241779335200),(1486,84122639188020),(1487,136902688047273),(1488,9445872508951536042172),(1489,2150158270771006118241827568320546),(1490,1085498914319466658),(1491,846777897163399315),(1492,103366442524819),(1493,896315842521899142),(1494,7933005284632488460420),(1495,140754468380829),(1496,1441256888481480736),(1497,5866771764703841648776),(1498,16979828884),(1499,1153060608667295932),(1500,1044947826982305928),(1501,3416373),(1502,8560320698774472663204),(1503,112713432014995),(1504,1391648023012311072),(1505,139104932921528),(1506,725165861937872926),(1507,1044936279962443912),(1508,3449209),(1509,4464580475937112850464),(1510,139102986657946),(1511,1153060607928959181),(1512,16980385980),(1513,1153045213624918169),(1514,89464679944432381115809817),(1515,38884624925633510633441467725497163912),(1516,1044961022799618212),(1517,869294244422164616),(1518,72845197092194933510815880),(1519,1040445326731427912),(1520,3449161),(1521,137454926913715),(1522,136904768299161),(1523,209460992057364),(1524,563000534983155732),(1525,563003283292266521),(1526,563003283292323869),(1527,4612100382582011887636),(1528,279804976653788186213557207060),(1529,7637807826662960914586),(1530,180758892994059742028757147670),(1531,13154689157),(1532,124259646791858),(1533,136904298733752),(1534,112713432014996),(1535,10330505466592283009046),(1536,1121523316177813670),(1537,176475643224084),(1538,66499000599473590939918484),(1539,7416419867933875028113),(1540,9187523489386103898264),(1541,208922041360444),(1542,1711436585461260333),(1543,10330415389651463372805),(1544,19647258425745441542086678),(1545,1121498015665127448),(1547,4612100385331395133472),(1548,2531625),(1549,10331144990933307826196),(1550,209460992057380),(1551,6789122481387425824901),(1552,2629929),(1553,7674552683927042113669),(1554,17613447437810930165635489698295201796),(1555,2398346974700163563540),(1556,1044961022799585444),(1557,124259512311986),(1558,10201260056),(1560,990860643672752181),(1561,136904768495769),(1562,5829855727766254919704),(1563,8818597636552047034530),(1564,107764556144805),(1565,257520848090832965900962103304),(1566,17181941998),(1568,623994323983129723818510745796),(1569,4612172460519766851664),(1570,3449129),(1571,3023145),(1573,15973466291),(1574,7416419872882147139732),(1575,194072191664188),(1576,623994323983129723818510745733),(1577,1387177409069359140),(1578,229256563884092),(1579,13134550210372348321833),(1580,8560226109437798129797),(1581,89464680070542517336350758),(1582,1715924790516776992),(1583,13134536684180303421481),(1584,1589806406750928928),(1585,1080989263283986486),(1586,11806208974137992675345),(1587,2398355985748044546068),(1588,12987016787981905764384),(1589,4612122919274463854624),(1590,9445818464106941382829),(1591,89464237222577360865640456),(1592,12080308276),(1593,12885614656),(1594,3121509),(1595,5192920853161189796119410466488524),(1596,900799093062967305),(1597,138000387637410),(1598,176480005750844),(1599,4612172442924828983328),(1600,1265580222016356412),(1601,3514697),(1602,2695465),(1603,279803768023161519357078847496),(1604,3547417),(1605,7084252354570109820981),(1606,309519165702428369789835878425),(1607,1261090910939324424),(1608,14647012050793696116740),(1609,8412679136658873753686),(1610,1761303),(1611,9445602263833211363488),(1612,5192920853161189796119410466226348),(1613,9445818460808339390640),(1614,1396146124343336982),(1615,7010605009111549714582),(1616,10330361346455935041553),(1617,136904567234744),(1618,110923556113077952890388514),(1619,70730683680981960566825122),(1620,279803768023161506162335227924),(1621,99136086609449551411879961),(1622,3547445),(1623,257520848017045989605989679112),(1624,99136086640987943144570948),(1625,16779165759),(1626,8855464037675323433001),(1627,14610298737421724516418),(1629,8633927506343123763357),(1630,1445724207111176252),(1631,3023201),(1632,279807093712985204193264795680),(1633,1157562008733712484),(1634,141303955292272),(1635,1126020867819823261),(1636,120960977199261),(1637,2531609),(1638,2924873),(1639,66497856775239681491239059),(1640,2924841),(1642,828761849185280148),(1643,136904701452472),(1644,1265564827779727392),(1645,900799097895395409),(1646,1002751380351690879196421210116),(1647,29319845686869884097691656),(1648,9335097462319832473764),(1649,864776896871931929),(1651,15348159470078624317476),(1652,2433305),(1653,176480005619772),(1654,4612100385331260817440),(1655,89464348029139843910148101),(1656,3449113),(1658,140754468847806),(1659,711616573504430103),(1660,154484940767252),(1661,10330505461644010881029),(1662,77380144655278989221683360),(1663,1261083214357930006),(1664,1212509),(1665,828761849185206425),(1666,9445872500153832251552),(1667,1044945627622998097),(1668,1153054010859184288),(1669,229252201357332),(1670,7416419867934143488133),(1671,1139539362411241620),(1672,1711436585461653564),(1673,11275001896),(1674,1071983720075149383),(1675,117659018911784),(1676,309517654655852345188548050980),(1677,828750302635278469),(1678,9933234309),(1679,136904701681848),(1680,1026930674324283446),(1681,208924121587772),(1683,9445872513900143747260),(1684,8560329705971109666951),(1685,13154820249),(1686,1022420481855627428),(1687,1153058956312453295),(1688,9445800442560800989344),(1689,99135754491495030840434705),(1691,9298023808193663434908),(1692,8560329696077853819015),(1693,117658348609669),(1694,1080943079768596521),(1695,1445724207446794300),(1696,1153054010859290831),(1697,8781587041620981964945),(1700,16980385940),(1701,279807093712985176152765308945),(1702,9335106449725394895010),(1703,1071984270167023814),(1704,8855301881696700669969),(1705,8855301925678172479529),(1706,1134992872366907446),(1707,1153054008510087330),(1708,9298059818841827450941),(1709,1950094376940470304),(1710,1080973869852729385),(1711,77380144655275690485457056),(1712,9445786903721150791839),(1714,136904298733749),(1715,900806791725064255),(1716,77380587633869428358938844),(1717,1153060608935756001),(1718,9298185943824139755625),(1719,120958426202140),(1720,1878069771674361916),(1721,11806208971390018904093),(1722,10957874945921974403120),(1723,1391671665465532452),(1724,9150296695275450998807),(1725,2398346974700163596320),(1726,14765162565),(1727,106389641527147772022104089),(1728,1441255788969852960),(1729,37783101282017120587423776),(1730,108312969494662),(1731,99136086640987943144554504),(1732,2292169807269766144994206982414361),(1733,309519165702428369790305640473),(1734,17181941950),(1735,633901773084911518939671339176),(1736,8633945523490613641361),(1737,99515802632259),(1738,119988322814686348131360772),(1739,123314603042287727034376258),(1740,7674777890300112208007),(1741,10330320812410021150725),(1742,12986944727639021322271),(1743,8782540868951955669640180626825224),(1744,14362288214),(1745,11806425149670160670752),(1746,1657386792460812336),(1747,1333122667527872547),(1748,7932901679850289528979),(1749,9150454357554480742416),(1751,1744450650320982405170890815881220),(1755,14428987415),(1756,1117018059497611305),(1757,1080994217999442092),(1758,14765432965),(1759,981897982156210240),(1760,7932955723595909308551),(1762,11806208967541325561887),(1763,9445872513899875115196),(1766,16912449657),(1767,16980123807),(1768,14430101705),(1769,15503909065),(1771,9445872512798282973304),(1772,14765432989),(1773,16980025501),(1774,16980222153),(1775,138553901154425),(1777,500950148459321648334447408832095006826521),(1778,12885893184),(1780,1605653),(1781,16980123838),(1782,89464347903035205851840537),(1783,53199119357155448965939336),(1785,12987016787981905797152),(1786,130869688240410236721250326),(1787,9297974246605583335548),(1788,4464580457792821968916),(1789,13135108660576848740387),(1790,1603406818918072355),(1791,111225344855152483168288847),(1793,1802261),(1794,869283249304879120),(1796,68916889186249586876088477),(1797,10367538570177045381128),(1799,990897483285004316),(1802,229256563884124),(1804,257506036793989633953746812936),(1805,9150553421901131186296),(1806,16980492478),(1807,589386341519697416396723679664999426629640),(1808,208915598762076),(1812,16980517102),(1813,3088713),(1814,163423802475829896913564516356),(1818,990891434427269148),(1819,11806479192865621934111),(1820,1333122667058061320),(1821,1337626270712234020),(1822,14020088501504192159789),(1823,1711436584052072507),(1828,120959433875613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x305a41cc47b1aad 0x121241dc5ff0842 0x2cc41e9484998fa 0x18dc419800a9097) (w 0x17943164637902a 0x20ce0a2837c902b 0x1f44426c6bf0f01 0x222e3bb8a909113)) (q (w 0x2e3a419c45f1065 0x1cc53848a78f92 0x28a440989ee9153 0x5dc42088d71956) (w 0x17642ed84d50276 0x22ae3598cb49027 0xb5c456cce902ed 0x204c0f787289167))) (q (q (w 0x22a453887299156 0x84407248138c6e 0x35642c0824903c6 0x1bdc6c58cc10816) (w 0x846353837515aa 0x84468784ed0c65 0x17342e5803d0be6 0x176c02e8901026e)) (q (w 0x18c0b787050bb2 0x1cc5648acf18f2 0x1cc5448ad10bd2 0x122c3058d588423) (w 0x172c68788bb1036 0x2b2c09b8cf109da 0x4ec3bb890102ee 0x17a42ec85db00ba)))) (q (q (q (w 0x2a245688375159e 0x1bdc3a747058422 0x2f8449b8de29153 0x230e45d88bd188a) (w 0x1ca2462cd9f0911 0x18dc40987050422 0x245c46088c48423 0x1f1a31bc3750c7a)) (q (w 0x15cc2de47058af2 0x85410780e48e53 0x231e2ff86389027 0xf1246fc6f30f7d) (w 0x237a471c27f04f6 0x3d459248df8dde 0x239e3b483c881eb 0x7e4592873b0f89))) (q (q (w 0x1f543c248ed8872 0x844478c3d911df 0x2c7c31e42118016 0x248e27985dc91ef) (w 0x15cc072494382c6 0x17640528037018e 0x155c30584d31b7e 0x25bc09a85cd0b96)) (q (w 0x88c4efcce313ba 0x2cc6120822f0486 0x2cee09a8137003d 0xf401b80ed12c1) (w 0x134c394843b093a 0x172c6c28557079a 0xf642798b3b0b9a 0x26b224ec5e90fd6))))) (q (q (q (q (w 0x2e0609a8b3b02c6 0x1e1c371849d0bb1 0x18bc59887eb07b2 0x8dc111800b0596) (w 0x277a24ec2110482 0x90c111878507b2 0x238a4efc241045e 0x277a598c9b10876)) (q (w 0x8460058211093a 0xc8e27084e90645 0x17342ab860b02a9 0x2d1c09a8e351ba2) (w 0x362a0aac9ad13da 0x1f244f9449d8842 0x5543e889ef093a 0x2a4efc9dd13d2))) (q (q (w 0x642594c158fa2 0x173461fc01d185f 0x27fc09a860b0c32 0x31264db8a7d1ade) (w 0x2c2400e80191229 0x122470a88b898f3 0x182c63c83750dee 0x17342e584c30be6)) (q (w 0x1c1a65acb47026a 0xad415885871262 0x24dc1e9874f0e96 0x122445b88bd165e) (w 0xdd437b8411083e 0x26bc4e68d8b0d4e 0x51422f8cb51392 0x26e40508e0e9263)))) (q (q (q (w 0x130c3058c3e8143 0x2c4409a85cd0b96 0x27265a38a3113a2 0x172c261860b097d) (w 0x2bd44e281350b9a 0x312405089c91262 0x27265a387c91ba2 0x360c2c38ca50e0d)) (q (w 0x1d3c3a582b50562 0x24dc1e98dfd1b4a 0x22e445e8b2f1232 0xdd437b8489116e) (w 0x30544e44c3f8d4e 0x2726005821113be 0x29dc541849d14fd 0x20ec6624c1594d6))) (q (q (w 0x2c1424e8af2994b 0x2cbc1e982b51ba6 0x32941ba8489116e 0x32960a287c908be) (w 0x18ea65acdd31115 0x339a65cc74f197e 0x329465a4cd394de 0x277c3e887c9182a)) (q (w 0x272600582111392 0x9ec2058b810795 0x24546c1849d04fe 0x241c48488fd096a) (w 0x176c5a385d902c2 0x32f424549df83de 0x329620f86fd1703 0x1bdc2ff84211701)))))) (q (q (q (q (q (w 0x1cac3e489de996b 0x272400582110fa2 0x339603c851c9393 0xb0a59dc1231675) (w 0x339e345868706b2 0x33a603c85b90a39 0x33ce28e8bb90b81 0x1452329c6f10ca5)) (q (w 0x3542687c51d006e 0xad422a4d2586e6 0x2c146a2c45f1a6b 0x48c2e64d4793e6) (w 0x356615a85449aa3 0x1db430483a7105d 0x30543c58ddd1546 0x37445a38a7d1892))) (q (q (w 0x30563bb8b00905f 0x374465a893102a9 0x5146a3415586ea 0x1bb4617493193e6) (w 0xee41de88a70b9a 0x1db4304827f074e 0x1e143c58ddd1546 0x1e0436286530dae)) (q (w 0x2bcc0a28d448773 0xdd4498815513d2 0x55636286d7182a 0x12d2376c72b13bd) (w 0x2d1c274850d1aa2 0x55450189318bb2 0x20bc1dc86d70dda 0x194c36b8b471ba2)))) (q (q (q (w 0x1d020aac7810d8a 0x363461e83b986b6 0x20be6e388a68ddb 0x84400589c902a9) (w 0x51422f8c3e82ab 0x2c478815493bf 0x90c11b80a082ab 0x2c108815511e2)) (q (w 0x5563998c768143 0x2cfa108c77714e5 0x24ea60ac70f0c2e 0x1bdc244874f1b3e) (w 0x29cc2c983751186 0x1f443e48ae115ca 0x2a2c1218781185f 0x2b6456286ad00e6))) (q (q (w 0x30ba61fc00b0142 0x30be35680730486 0x2b6a624c77715b5 0x2c35f82118422) (w 0x24ea61fc0a1187e 0x1bdc24e874f1c3e 0xdd42c980730486 0x2d6c5724c778d5a)) (q (w 0x17cc245840b18ee 0x2b841ba8d891186 0x2c1d68c2f187e 0x1ab454582431542) (w 0x230e0508ad9158a 0x2a5adc0a114e5 0x90c4ef4c2f8d2e 0x2f7c39c857e93bf))))) (q (q (q (q (w 0x119c2c080c71892 0x17cc30c860b1982 0x90c03689771bb2 0x2a2c1ba86a709f6) (w 0x2f7e56c8ae10dee 0x2ccc4ad88b91189 0x4d45ef8d010f36 0xdd43538b5b1186)) (q (w 0x2b8424e89c10dee 0x2a2c1218ad9185e 0x2b844ef89e50142 0x2b945458b5b185e) (w 0x312224ec0a115b2 0x2c24e88c58d8a 0x12760508b5b1186 0x231424e8b6b0015))) (q (q (w 0x28400588c316b6 0x230e0a289e4893b 0x1e12462c3d90f09 0x1f5424e49df8fc2) (w 0x12741ec87850016 0x1bc181400b8016 0x13fc2b5863c8607 0xd9c6e24b5b8b06)) (q (w 0xb3e20582ce97bf 0x1bfe25d86ff0cb1 0x2a72617c55909a5 0x30fe25884af09fe) (w 0xc6075803101d1 0x18f2074c36f0915 0x117c1e9436f8c52 0x1a043444c49828a)))) (q (q (q (w 0x1e72680c68718ef 0x15e427b4d458836 0x4c25a4d478cfe 0x1734307860301ee) (w 0x25226b1c05d0b92 0x131c1554d6f96f2 0x9042ca863c9b13 0x36963ef87849b17)) (q (w 0x2da6d6c7d30f09 0xca401c855f03be 0x1ec201cc0e501d6 0xdc69541df8e12) (w 0x165c46a8ab68abf 0x36c648d865891ab 0x1efa101c72d0405 0x1546944db39a8e))) (q (q (w 0x30ee26c8c3a9a53 0x106c37b859b0f49 0x370e6b7863c9b6b 0x6426e2c7cf19e9) (w 0x31410b4dc98102 0x15e433f87409b97 0xde42cc8cc09bab 0x378e26c81c89bc3)) (q (w 0x1d4127815b031d 0x1d3465f863e9bcf 0x357c59284a49be3 0x62c0298190894b) (w 0x64424f83cc9c03 0x3622703c0370086 0x31743d24d898992 0xaaa706c59918bb))))))) (q (q (q (q (q (q (w 0x19ba707c3c919aa 0x1a22708c70d054a 0x19ba709c6870162 0x1b2c3c14e158ca2) (w 0x1ae4328866c9c2f 0x38a711c6f51c3f 0x389616180c5069a 0x385a6c4cd890ba1)) (q (w 0x1bdc59b4e178fba 0x110c30d8b549c4f 0x1ae43288e129c5f 0x38ce27385149c63) (w 0x38d612a8d910941 0x1722720c7d50f85 0x1a4c32d4e43898e 0x107c451848a9c8b))) (q (q (w 0x391e328876c9147 0x176a725c41b150d 0x1fb43244e4d81fa 0x172402085ca9c9f) (w 0x17b472684ad1ca3 0x395611b863e9ca7 0x395e36e86c709ed 0xf341e383a71b09)) (q (w 0x396e12181729cb3 0x4d421d8e590b9d 0x397e3bc8aa09cbb 0x1922730c0f90959) (w 0x397c5364e63830e 0x1cd43e24e539ca6 0x39860968e609ccb 0x1742733c5b50c89)))) (q (q (q (w 0x32c2734c1330992 0x39ae25784b10d5e 0x1a1a736c7731579 0x39c639c8e6f89c6) (w 0x1412739c72d0f7d 0x1ccc3e24e759c56 0x39e63088ac09cef 0x39ee00e80130959)) (q (w 0xcc41544e7d8b46 0x3a0622187b89cff 0x632741c2510315 0x110c3da4e858126) (w 0x39f62d78e7c9d0f 0x3a2614f83d50799 0x1732715ce2b0ef9 0x186c3db4e8b898e))) (q (q (w 0x1e2c22087b29d1b 0x4cc2564e8f8e2e 0x3a4e5da8e9181f2 0x6bc185830f1ac1) (w 0x1f245598a090366 0xf9c5cf41af9d26 0x315e2578c569d27 0x1f7c3c5847b0f85)) (q (w 0x2af472981ae9d2b 0x169432641af915e 0x3a6665689209d2f 0x1b5c34b4e9b876a) (w 0xecc42781c29d3b 0x39367268e5e909f 0xf1a74fc3dd1471 0x185c2e54ea187b2))))) (q (q (q (q (w 0x3a963e48d8c9d47 0x6ba753c6c50f01 0x213a0d7ca6d1c9a 0x1732427c425021e) (w 0x2ec2e54ea98aae 0x3aa675485ca8177 0x213c5298d930175 0x26ec55285ff046e)) (q (w 0x2ea427c1931582 0x213e42789951cc2 0x3986141836105e9 0x2a84755c4ed0bb1) (w 0x4c3bb8779155a 0x3a4455985cd099e 0x394c0d7884f095a 0x6be5368e4d14da))) (q (q (w 0x213e3e88c691571 0x1f5442782431509 0x39361b98488909f 0x1f0a73ecab31cf9) (w 0x1922748c4070802 0xf945fd4ead8c26 0x3ac63e987809d5f 0x1ae4759c7771559)) (q (w 0x3ade3f487849d6b 0x1e0275cc6131375 0x1ddc5364ebb8d72 0x3afe30985ca9d7b) (w 0x12b40d986131ca1 0x2ab207ec5db01fa 0xa2c74d4ec19d7a 0x3a4407e4c5798ae)))) (q (q (q (w 0x2af40d78e5f0fa6 0x3f65368e53115e 0x176a0d7c2570c99 0x1c72729c5d900ba) (w 0x13bc2ef4e918ab2 0x8cc2444e9b82c6 0x16c2ee4ec388be 0x3b1e3f487809d8b)) (q (w 0x192207ece5301f9 0x2ca43a44ec984be 0x392c5294ecb8cb2 0x3b361f386851472) (w 0x1922767c7190551 0xefc3374ed1849a 0x1c2438784d2877f 0x3b5603781769da7))) (q (q (w 0xee63df83b90f85 0x3f653680fd1cbd 0x38ae73586af1c55 0x397e03d83e105f1) (w 0xeca735c2c500c1 0x2e1c5564ed78832 0x3b6e0948bb49db3 0x192276ec4eb0a35)) (q (w 0x3b863f38edf84d2 0x3b8e22f822d0909 0x201a73ec0191cf9 0x39ea772c1590236) (w 0x2acc73e4e7b8032 0x2acc73d4e7d8b46 0x39ee1a787609567 0x19c2773c3350e3d)))))) (q (q (q (q (q (w 0x1e442f84ee98ca2 0x3bb62ba87c49dd7 0x2aca777c54f0b91 0x3aca778ceef179a) (w 0x10846764ef38d7e 0x19142f98e7906ea 0x26541ec8a85046a 0x39e63228eb907be)) (q (w 0x3ae612f826307d1 0x3ae675c86130c9d 0x10644ca83e51509 0xec475c89bb021e) (w 0xa2c4908c57195a 0x2aa473c8a5318be 0x2ab436286b9153a 0x29b425782cb0eee))) (q (q (w 0x315e34888af157a 0x28e473cc6c71d65 0x29b43c28c571d73 0x2af43c088af157a) (w 0x165c3a64c57915e 0x21347594ef586f2 0x2af45368c571572 0xccc38f4c57915e)) (q (w 0x3be630185f09def 0x22bc55e87d318ad 0x180c07e8eea98af 0xabc3478aac9dd7) (w 0x236c43882d70eee 0x1acc1bb80710a06 0x15cc55c8a9d12e2 0x39f42ce85a50aea)))) (q (q (q (w 0x12bc2588eeb1566 0x3bae62b858114da 0xabc5568c0104e1 0x21c448c82d70eee) (w 0x1c428188db11a6 0x2a744b886b306ee 0x16742d285731572 0x12bc2588ab31cfa)) (q (w 0x3be277dc7970b02 0x3bec07e8eeb0ece 0x29b44578abd18ae 0x1a3c3b38aa29dd7) (w 0x1ddc1578aad1802 0x140c46d887105ae 0x2a744b8837700e2 0x16942ba85731572))) (q (q (w 0x12c45598e7d0b3a 0x2ace3ef8581095e 0x184455985351de1 0x3f453687810d22) (w 0x3bac56087df18ae 0x1e0207ec8af157a 0x22bc55e8ab39cf2 0x3f607e8a3914da)) (q (w 0x3f273ec6c70f0d 0x3f64578abd0fa6 0x3bba775cc83187d 0x2f8445d4eef8aa2) (w 0xdd4038848b0a06 0x1a4473c8a851472 0x102c6d287810932 0x88c25784b10f72))))) (q (q (q (q (w 0x387c5564e798c92 0x234c48c82710eee 0x12bc25880710a06 0x39e45598a390d66) (w 0x16044578abd14da 0x2a742a9854f0aa2 0x25c42d78ab90b52 0x1f4c62b80fd0b62)) (q (w 0x3aca07ec8af157a 0x1de400548af8d8a 0x29b41ef89951567 0x29b262bc0fd154a) (w 0x315c3c24e79915e 0x3ace1ef878498af 0x315e5368eb518ad 0x2aa462f8eeb123d))) (q (q (w 0x294c75e8aad0d72 0x164c34884af18ae 0x3f45528e79153a 0x317e1f3878498af) (w 0x315e5368c571d71 0x1d3273cc77914d9 0x315c3c04eb986ea 0x246475a827098af)) (q (w 0x9c63488c3f11a6 0x172c72880f70959 0x213c2f985db1ca6 0xec40588e60909f) (w 0x294c20d85d90916 0x18c51c8aad07ba 0x13fc2808cab0d36 0x243c4608cad17c2)))) (q (q (q (w 0x90c3c3884f122e 0x29b413884af0962 0x2a8454e8c570f2e 0x12be07e8aa51cf2) (w 0x116422e82851849 0x120c1d883b3047a 0x236c4608cad0916 0x28e41ba86b3187e)) (q (w 0x294c20d878707ce 0x281425789950d0a 0x2a9400480051562 0x1e5c1388a9d01fa) (w 0x1f54542400594da 0x315a002cc57000a 0x1ddc76c40098faa 0x2a841f48e8b02fe))) (q (q (w 0x2453683ad1cf2 0x17cc5c54271800a 0x131c74585c9020a 0x9c474989950486) (w 0x2a1407e8aa50836 0x364a138c0050012 0x294a257ce8b1ca6 0x2a843c384af04e2)) (q (w 0x12b2138c0051cf2 0x39444dd81211ca6 0x31742f985ff0b96 0x265412186f70836) (w 0x2a941388aa91d9a 0x1e1c0048a8501fa 0x3a7a256ce791542 0x90c2568a531392)))))))) (q (q (q (q (q (q (q (w 0x9c45548ecd132a 0x2a943c38009150a 0x39e45508c5701fa 0x165368005115e) (w 0xfa467386510141 0x23c03c8a39132a 0x3b04273851d0122 0x2a7445787870012)) (q (w 0x16042cc859312e2 0x3f45528a6d000a 0x1a2a002ce791542 0x1b142738ce71d8a) (w 0x143e48ac08013 0x1944004400598ae 0x3f636b87808143 0x4a42e542718fba))) (q (q (w 0x16cc05580ec895b 0x1434b8ab8895f 0x1455c8a6d1de6 0x1452002ca6d1cda) (w 0x13842cf86cd098e 0x140616586e48963 0x12122d9c4e30a39 0x57c2ef484f847a)) (q (w 0x25c63998762915f 0x17624cac6270c71 0x281629a89c989ee 0x19b251ccea90c3e) (w 0x3a2a529c6711cfe 0x1f8c5d04a6d823a 0x2a863e48784953b 0x1722552c7dd0f05)))) (q (q (q (w 0x1040c64aa98c22 0x115c6ad4aad806e 0x106c08283b29563 0x2a9635f8aa49573) (w 0x2e2e14f811b0791 0x1212197c32f0551 0x168c0aa4c258836 0x10220aac7d70a56)) (q (w 0x31ec65d840988f2 0x30fe1ca8389062e 0x13e241ac37f1069 0x145428f857900ae) (w 0x15242f2852898af 0x364e02182a89ab7 0x1d9c337866d065a 0x1f743848ba10f62))) (q (q (w 0x350e2d08d429cc3 0x258e122823312c5 0x12a261ac2431869 0x1ee2254c7db04b2) (w 0x1df2736c4430fca 0x744974e798d5e 0x39fe4d280130032 0x6ca403c123100d)) (q (w 0x16a400c44018802 0xfdc18b4e9f8b3a 0x3ad63da87b10666 0x31e6584801318f1) (w 0x3af607d83bd0755 0x1e7401688051ab5 0x356e1d8879f0766 0xbd25d9c15b1765))))) (q (q (q (q (w 0x3b060418299071a 0x2e32766c7190ce5 0xc843d24b8d8c1e 0x2ccc5dd84230762) (w 0x314e13b8c528643 0x142276cc2d113e9 0x2344fa4eeb990a 0x3bc61bc837512ca)) (q (w 0x22ec3698c451db1 0x108465a848b1432 0x28a65ac27704f2 0x24ec06b874f0a96) (w 0xc4378871104a 0x30ec50e40a385fa 0x27d404986c7141a 0x189c2cc80a305a2))) (q (q (w 0x20b44e98965102e 0x26bc08a824704b6 0xc13c8691196a 0x28bc0b78277000e) (w 0xe1118ef100c6 0x27e420d8bc118a5 0x2842051c685000f 0x88c05180030bb6)) (q (w 0x3bc451781050316 0xb4460c8c528007 0xf7c1f389f913ea 0x3bc4001827704f2) (w 0x289c3ea8a0100c6 0xe3e48a2f0fa2 0x63411183df000d 0x1e3ea8a010312)))) (q (q (q (w 0xdd44fa83e70319 0x289c5178003000e 0x1f5450087d10f92 0x1f4c50a4003820a) (w 0x1de450840038006 0xb460ae800793fa 0x27d217ec77913f9 0x23cc22f80870a8a)) (q (w 0xbf4508815913fa 0x285411980a30d22 0x14c03182790fa6 0x28ba051c2d113a6) (w 0x28e051854b8f92 0x28c77887d1144d 0x152a051c7d51402 0xf4c44c8bbb18a6))) (q (q (w 0x274c13c89fd08be 0x1f54500813b05a2 0x102c59189f48a97 0x22dc242848906ea) (w 0xf4c3e88b2f144e 0x5644fe88f308be 0x1f54500827902be 0xf7c16889d30276)) (q (w 0x88c003854b13f2 0x152c4fc83df0322 0xe08280030146 0x38e2003c52302e5) (w 0x1b445068073115a 0x164c29040a38d22 0x3ac0ea80e685a3 0x148e37b865a83ab)))))) (q (q (q (q (q (w 0x1bdc6d38cd11bf9 0x1ae44fa8a1906ea 0x1e6a2a5c6910d8e 0x286437b8dfd18ea) (w 0x9dc13c8dec902f 0x20b61148484904b 0x369a437c06d02f1 0x18445ab489986ea)) (q (w 0x2c8e3b989fc92cb 0x28ac3e686910f01 0x1f343c04bc19646 0x31d65918a2b1877) (w 0x1b1465ac7771439 0x27f463a8b231456 0x1bd438b8dfa99a3 0x3a5421a8d61114e))) (q (q (w 0x288413a8c4913a6 0x24645918a2b0f9a 0xb544338b2f10d2 0x2f046688a0d00e6) (w 0x25944c4827704f2 0x2314500427593fa 0x2c8c51587cd04ea 0x27d43638cb484eb)) (q (w 0x2c8c5158c7504ea 0x1b1c50e427593fa 0x27f41ee87770f06 0x288665a89fc90cf) (w 0x28a5e0c2a519c1 0x289c0398c871b6e 0x90c36886cb141a 0xf644c48a01093a)))) (q (q (q (w 0xbf4508878507be 0x9e443389f50f02 0x33d2051c275142a 0x1dcc51542758e5a) (w 0x28e4fe80a310cf 0x17cc37a840b0f6d 0x91431f874f1796 0x27d263ac3790b32)) (q (w 0x1f2451548999132 0x28e4fe80a30ee6 0x2874668c3dd1cf9 0x1d326f6c9fd0eee) (w 0x1acc2c98bd5188e 0x38c40508723141a 0x1de45088279093a 0x1f4c50a8777143a))) (q (q (w 0x27d43e88a2706ea 0x27f43ea8a011bda 0x205c2f98b56893b 0xf7c3c38d1f0d22) (w 0x1f44513849d1312 0x1ddc50e80a3145e 0x152c513449d93fa 0x1e041ec86bf1402)) (q (w 0x1ddc50e849d0f0a 0x28e0518a2f13fa 0x1e0a24ec6f51c29 0x165431f454b8fa2) (w 0x286437b8dfc9bdb 0x1f643968c989bf7 0x7e45928cfc9c73 0x219a252c4a51abe))))) (q (q (q (q (w 0x13d2051c9fd0146 0x33f634488678af2 0x28646fe86f7144d 0x357e34886d30db2) (w 0x37f60518c5313f1 0x1e024cac22f1329 0x2eec6fe4e958faa 0x3bc62a9851e9db3)) (q (w 0x3402779c5530cd9 0xcd438e4ef98e5a 0x1cd46a64efb8ac2 0x3bfe195871c9dfb) (w 0x288277cc6bf1df1 0x3c063e887810d7e 0x164c0398eeb1049 0x283436888169dd7))) (q (q (w 0x184c5178a151dd6 0x26bc25c85f30c36 0x41408785cd0b96 0x3c0451380a313f2) (w 0x9dc3c083b50d22 0x1f5440bc0a313f2 0x28bc3e488169dd7 0x205e7758a011bfa)) (q (w 0x1f843c086c51441 0x3c0451383751402 0x37ec3688e949dd7 0x28345008eeb145e) (w 0x289c6d3882506ea 0x224448e886d1e02 0x28450e4817902e 0x1acc34e8a19141a)))) (q (q (q (w 0xb2c40b86a7104b 0x3c0451382fd1422 0x3004172851a902f 0x27f42638cb509ce) (w 0x27d417e8a110f0e 0x287265aca0d102e 0x32d450c86931ba6 0x1a447808a27141a)) (q (w 0x3942506c2fd1422 0x31a4479c8f30be6 0x1db4121890d01fe 0x28bc3dd8a151db2) (w 0x1e043e48d010fa6 0x19442ec85db09e6 0x1a6c50e86a51432 0x28045068f01144e))) (q (q (w 0x205c4fa878707c6 0x283617e8a110d22 0x176c6bf816111e5 0x274c6fd8cb51ca6) (w 0x24344488ee3123a 0x106c76c8c531172 0x1f243e98a2f142a 0x1e1c1f189fd1402)) (q (w 0x289c05189f90f02 0x27d417e8a111e02 0x2882479ca0d102e 0x205c4fa88f30d8e) (w 0x26243e48c5e902f 0xf944ef48f3902e 0x21b444883b093a7 0xdd420c8da713fb))))))) (q (q (q (q (q (q (w 0x23cc4fa89d31402 0x27e413b8edb135e 0x26247808a270146 0x28ba479c691102e) (w 0x2262506c8f31bfa 0x2834448891d1abe 0x3c045138ed910d2 0x22664798a2f0d22)) (q (w 0x2804479c3e511dd 0x226640b89891132 0x28bc20c8edb135d 0x27e413b8dfd076e) (w 0x316c41242778146 0x9dc448886d1b4e 0x280400189f506ea 0x1e043c38c3307ce))) (q (q (w 0x9e440b89891132 0xbf450880a313f2 0x2e1a001cf01144e 0x2c8c51540a382b2) (w 0x16bc3b240038006 0x16ec32642778e1e 0x110c30e427984ce 0x187609680ba85fb)) (q (w 0x3a3a40bc5611dcd 0x1f2c13a48258f9e 0xbf63f282fc84eb 0x2e2a44cc7d71a81) (w 0x18244a7498987b6 0x26be3528ab6929f 0x8024fac78b154d 0x1e2c41742018036)))) (q (q (q (w 0x27e61188bde905f 0x35aa0aac53702a9 0x1ba44944a018f9a 0x20ee11e883a9253) (w 0x1292506c0411c0d 0x1f6407a44a58fb2 0x28461b88ca481eb 0x170a46ac6a511a9)) (q (w 0x26222e1c5c50a56 0x1f2441745c5874e 0x26261eb8a0c905f 0x18da506c6cb1cc1) (w 0x1fc55f46378486 0x43466e4a159496 0x3bec0f64a198006 0xa441da4a1d8f72))) (q (q (w 0x289e2ac87b89443 0x134a515c7791515 0x3aa4334c0430cd2 0x3172517c12f1a56) (w 0x2c0a553c5930dee 0x5d255bc7710eea 0x2bd425f4b23829a 0x31a4537890c897f)) (q (w 0x2eac2e54b8b8dee 0x88412381b297bf 0x4ac6e441b3843e 0x56408d818a98a7) (w 0x7e45928e64994b 0x1ddc5744cb58872 0x7e415e8a3899bb 0x126c29d8d3b05e2))))) (q (q (q (q (w 0x39440c680bb04a2 0x21c00680110322 0xa741e6843b087a 0x7e61eb8b47025e) (w 0x2c1251cc77314f9 0x187c2e74d418eea 0x357e29685390966 0x2b426b5c5ff18b9)) (q (w 0x1aa659e8af70d52 0x2cf656f877515fd 0x369e13d812f1abd 0x36826e4c7bb0ed9) (w 0x1cec3e34da18ee2 0x2a043bc8ae29bf7 0xbc2703cda11bfb 0x1dc456b4e618576))) (q (q (w 0x24e42e285e89d1f 0x3b660978e01189a 0x2bb434a86f71a31 0x2bc45778cb511da) (w 0x10f424f84b916ee 0x17a42f982830816 0x340c1e385cd15ce 0x4bc1d385c516ae)) (q (w 0x7e476c8a1715d6 0x57c22845c587ae 0xf5c097807b031a 0x17160fc85c51272) (w 0x1a561eb849f0f09 0x246432e86f716e9 0x88c23f863b121a 0x23b459284a291db)))) (q (q (q (w 0x1a443138b130b32 0x26044f88ae317ba 0x57c02d8bd7106a 0x2c3457c826504a2) (w 0x24c7498c4d031a 0x134c25c84b30be6 0xa5c75485cd16ae 0xf341d383a50506)) (q (w 0x4bc74483c711c6 0x1e8c72248ed87ae 0x2c4c58186f70f47 0x17fc51786db0d92) (w 0x1a5457c8b17139e 0xf5c09782ed0322 0xa0c21d843d0816 0xa7c0fc85c511da))) (q (q (w 0x7e472f8da68d2b 0x642517c43b087a 0x17a25ebc49b05d2 0xa7c17c8a2f0126) (w 0x28be09783d717ae 0x14d45eec4f919e5 0xd6415e80bb1932 0x2afc18b85e902b2)) (q (w 0x127c02d8b5f161a 0xb7c0c8818d04ca 0xa7c34a8bd7145e 0xf5c23f812f04f6) (w 0x10b421e84390596 0x7e42e288ed0876 0x20d473083168d2b 0x2ec6af853b00f6)))))) (q (q (q (q (q (w 0xf2441ac27f074e 0x10f4216843b0d2a 0xf5c09788ed0872 0x20d22e2c5c503f2) (w 0x10e421e842d0876 0xf5c09783cd0792 0x32645ee469583f2 0x14d418b8359057a)) (q (w 0x17a40ac80bb0a76 0x10f4216849f1abe 0xa5c14f827b03f2 0x9945ed82e105b6) (w 0xb7c0c6805b0322 0xb6e1eb812f0d2a 0x16c16d8e591a55 0xf5c09782df031a))) (q (q (w 0x57c70342db8d2a 0x12cc03d818d05c3 0x4bc1e383a70b9a 0x17143bd81f907ae) (w 0xb8224fc69504f6 0xbb40c685c50ef6 0x1a5416d849f145e 0x3682170c3d7025e)) (q (w 0x6341708d5f02b2 0x10f421d8a2f05da 0x1a5413d82db093e 0xf5c09781f90b8a) (w 0x1a3c3778c3683f3 0x16642ca8ad085b7 0xbb63e48c3c85c3 0x127e19d83470e99)))) (q (q (q (w 0x24a229dc4770f85 0x17163a4874d063e 0x2fca074c23f01d1 0x2aac2f4469588f6) (w 0x15c2ef48358246 0x4a494c05311db 0x5da2d8c5b10b4a 0x2aae0a38a2f845a)) (q (w 0x2d7e31e85410c71 0x65a5ebc7dd0f01 0xc04e41978006 0x1fce00187f2813b) (w 0x20123fbc0030fed 0xc64848058006 0x2006001880097b7 0x21f243dc00310f5))) (q (q (w 0xc43b487d8006 0x1ff600187fc90ef 0xc12439c00310e5 0xc6d743058006) (w 0x2e8e0018ba297bb 0x1492215c0030855 0xc41545258006 0x2fce0018e2c9057)) (q (w 0x356a61bc0031b29 0x160c5d140038006 0x3246264851a989b 0x32664008865056d) (w 0x2b1265ac80110f5 0xa2c51f4d198b26 0x2341784d5b95b2 0x2b542ca89829abf))))) (q (q (q (q (w 0xcc4192875e9b2b 0xa54400885e864b 0x369e1768a8290bf 0x24e26d7c5930e99) (w 0x2bac00e80130032 0x122c22c842a9c5b 0x8f44634e5f890a 0x39863048e7e918f)) (q (w 0x26a2744c7731321 0x3b663e78e89118a 0x289a773c7731351 0x3bf46e24a278aae) (w 0xcd419981ec9dd7 0x329e13e8ca6866b 0xec41d9802d10bd 0x364405380e290bf))) (q (q (w 0xc3c2264efd8102 0x13cc3454f01860e 0x188465b4f03857e 0x4b42e84f058c4a) (w 0x4dc2e74f078992 0x34561578d149e13 0x124624a84910f09 0x1bbc47f8d1517a9)) (q (w 0x28e458644958de2 0x2c3602b84f49473 0xb625eac6b70d11 0x17c3434d158516) (w 0x3dc0c84f0b8d12 0x1ddc53e4f0d831e 0x1b443374f0f95fe 0x3c4e72989c89e23)))) (q (q (q (w 0x1e1a37ec6fd1745 0x2f8424a4f158da6 0x1d3c49d893510e2 0x3c5e135864e892b) (w 0x27f614589fd05b1 0x19ba78cc00b14c5 0x364c3364f1b8506 0x4740c64d938cde)) (q (w 0x3e425a4f1d82b2 0x184472840f98082 0x2dfe5bf84829e3f 0xf141e4812708a5) (w 0x35ee1458d7a9e43 0x3c8e12180730a89 0x54a792c41f1745 0x90c24441538fee))) (q (q (w 0x3ca603982d89e4f 0x2e8a795c05f1d89 0xebc2454f2d8e4e 0x3cc637c8cc09e5f) (w 0x1bc43778e131e1d 0x1bc43e98aea8de3 0x115c42446f18f02 0x3cce3bc8ade9e1f)) (q (w 0x32aa432c80110c9 0x12b44e54f3589aa 0x13fa256c5f30bfe 0x3c4a666c659199a) (w 0x2bfc3ba8adf0a6e 0x1bc452386dd0d8e 0x291e0cc8b088a6f 0x379c6868f0d1169))))))))) (q (q (q (q (q (q (q (q (w 0x25f44f689cb011e 0x88c1228233047a 0x1bc43628b3c811f 0x2bd46468f18916b) (w 0x106c4988a6292fb 0x12b43e38457090e 0x2c444be89a5011e 0x289437786f30f92)) (q (w 0x1b4457a853706ea 0x22d43c285d30de2 0x23e52388ef152a 0x195437186f70929) (w 0x2b3c3a182cb0d22 0x23fc33c8dae892b 0x22ec45e8be1126e 0x1f1c22b8f230912))) (q (q (w 0x125457a86b915fe 0x1bbc37982ed1622 0x164c1ba86f10d22 0x2a541218537148e) (w 0x12560478acf11de 0x18fa33cc6ef05d9 0x122445f8b79095a 0x19e458887c708ae)) (q (w 0x14dc1ba86ef0de6 0x2b3c2c988ef152a 0x12544d28a47011e 0x26945a08f32811f) (w 0x23c11989ed092a 0x23e53e88ef152a 0x23e0478dad15d5 0x29ba24ac5270915)))) (q (q (q (w 0x237a256c28b0dee 0x23e378808f0efe 0x149e2458c2105b1 0x13da29bcb6518d1) (w 0x23c51c467980b2 0x1bbe0178bf2811f 0x1bc640288cd0981 0x32d2379c4d511fd)) (q (w 0x184c323431d863a 0x10ae215848a916b 0x162c28485470c7d 0x19c3fb888491bf) (w 0x14223fbc37b00d6 0xacc5ed450980e6 0x52c402488590ee 0x150c20248ff8282))) (q (q (w 0x107c1b88482880b 0x26961218c2492fb 0x21824e5c5490e91 0x15ac27f486190e6) (w 0x289625c89ed8ace 0x64215bc861056d 0x20a408a4861806e 0x2ad43be41158fe6)) (q (w 0x28e61228e4c9053 0x5d2523c5f30c7d 0x1d32531c0650296 0x363253ec56f0ace) (w 0xcec15c4a958f9a 0xb6215cc2d505b2 0x1f9c6c74ab580da 0x1d245834acf887a))))) (q (q (q (q (w 0x2bae1bc874e95bf 0xd061a0843f1aad 0x2bd636085b50a29 0x1e7257fc07d1211) (w 0x3b644d54b098822 0xb416c4b11931e 0x15b43a44b3d8046 0x30403045658aca)) (q (w 0x1adc3968d4e8adb 0x26dc2218a6a96cb 0xdb41b288769843 0x1c243668674991b) (w 0x355e20983b09a1b 0x3b6622d846110ed 0x26b205fc349017d 0xec197434984a6))) (q (q (w 0x19443968bd48077 0x2f5635b866c865f 0x1212786c7170551 0x2f520dec1bf037a) (w 0x23c5924bd58ca2 0xc5e0478316964b 0x3142237c08f08dd 0x23c2254c51811e)) (q (w 0x32ee0478cba8897 0x10ba620c08f1881 0x23c6a6442f811e 0x10d604784349a9b) (w 0x4a6b0c08f1ac1 0x23c6c84013811e 0x6604780189b23 0x206a00ec08f0039)))) (q (q (q (w 0x23c234481b811e 0x2066047881888d3 0x12926b1c08f1ac5 0x23c07a44a5811e) (w 0x80e047820281eb 0x38d2191c08f0645 0x23c75a4e35811e 0x30fe0478c3e9d6b)) (q (w 0x16c274fc08f1d3d 0x23c71c45b1811e 0x3bf60478efc9c73 0x3baa653c08f194d) (w 0x3884587408f811e 0x3c660ab89089dd7 0x1d3a799c0131279 0x117443d4f3786ea))) (q (q (w 0x158419a871c9e73 0x15860f682d30f6e 0x3cee009801d1255 0x158279ec01d1211) (w 0x24b22b0c4490f16 0x3cfe009801d0032 0x3cca7a0c7670f7d 0x19ba799c01d0032)) (q (w 0x3d0e367829b0e1a 0x6c00880171255 0x4c00e88fa9e8b 0x399623d8e649e8f) (w 0x11ec18b4f49886a 0xe945d287c69e97 0x106c3d24ba58ed2 0x3ba635e8ee89e9b)))))) (q (q (q (q (q (w 0x3cf600980191e79 0x3d3e206841710f5 0x14f255dc0931575 0x37ea7a8c59d0b52) (w 0xd244e14dfb88f6 0x3d241694349978a 0x2bc79d42d38f96 0x104441440af9256)) (q (w 0x3d4e37b86629e93 0x24e27aac0c501c5 0xc5a08cc119024a 0x7b40f380a9034a) (w 0x97c4dc4f578896 0x2c444c94f5984d2 0x3d762bc87be9eb7 0x4c00e8019003d))) (q (q (w 0x14662a985189ebf 0x3d862da86db0ec5 0x3cea7a3c0191e8d 0x1c9c3a64f3b8032) (w 0x1b6c62b8f609ec7 0x1b3c15646db8732 0x13fa156c2f105f2 0x33f434542f98a82)) (q (w 0x297a62bc6c70a83 0x32fc3a64cfd8eea 0x32fe5988a028e9b 0x33827b0c6c70f05) (w 0x56c55f4f658536 0x1cc4344415782ae 0xc5c63d84089ecf 0x37b61228dec8813)))) (q (q (q (w 0x34c65518d310f61 0x26027b4c78b0f9a 0x1c5c18b4f6b81d6 0x121e1bc84869edb) (w 0x24227b7c2610941 0x1c7a7b8c08700f6 0x3dd63378f738ab2 0x2f6c7824f778ce2)) (q (w 0x3dee460893a9ef3 0x3df6417871d114d 0x1bf2666c6f71999 0x3dec24446fd8df6) (w 0x3e0623b8e409eff 0x1f1a7c1c3690911 0xd2c0bb4f858e7e 0x20e641c8d608697))) (q (q (w 0xc5a7c3cd3b1559 0x329c7b34f89874a 0x19c0ba4f8b862e 0x3c660ad8f189f1b) (w 0x146c28f857309f1 0xa8426586749f1f 0x1b745654f918daa 0x2dec2454f938d8e)) (q (w 0xd341644b7b8c7e 0x388a7cac2fb05ee 0x18fa711c7490972 0x327a7cbc2410b32) (w 0xde424a4c9f88f2 0x193a7ccc23f00de 0x1e4429d4f9b8b5e 0x19342a88eed14aa))))) (q (q (q (q (w 0x14ee23b82590c92 0x3e763ba877914f1 0x1e0a7cfc1a703c9 0x9f41794fa18da6) (w 0xde42444fa384f6 0x203c2414fa5848a 0x3e9e122848a901f 0x3ea6302861514a9)) (q (w 0x3eae22c845d1969 0x33d279cc4591e71 0x2e3a67ac73b08f6 0x112c3da47178e2e) (w 0x20964128b249f5b 0x3282433c86719cd 0x9044374ca18482 0x13541578c0090df))) (q (q (w 0xb644318c8c9f5f 0x325c7b348638572 0x3ec61ec8a4e992f 0x35827d9c6d10f01) (w 0x363423d84350e2e 0x3586397868c8e2f 0xc5a7dac25913ad 0x3c3433840c98192)) (q (w 0x1a945894f0d8cda 0x16c3454fb795f2 0x371639d8dc49f73 0x1a225e3c093178d) (w 0xa847744fbb8e76 0x27c04e44cb8996 0x2c946e2409d838e 0x240204fcd4d0882)))) (q (q (q (w 0x371600e80130032 0x3eea6b0c4e31ac1 0xc5a774c317194e 0x11e418b4fbb8e22) (w 0x39be3978e6e9f7b 0x270a39bc7370eb5 0x341544fbf846a 0x3d2e23c8f4a9f83)) (q (w 0x1d2a7e1c6b71c29 0x1e3c7b64fc59266 0x3f1e03281769edb 0x32a27e4c77714bd) (w 0x154c5514ca98486 0x1ed47b687b89f97 0xfdc2264f6d8896 0x3f2e7e587b09f9b))) (q (q (w 0x125603982350929 0x361a7e7c3691e9d 0x32160118b3d190a 0x122a392c7251e59) (w 0xa141d84b7d96fa 0x35863608d609e5b 0x9e205ec7cd0179 0x1f8c13b42798fae)) (q (w 0x3f4612688b484ef 0x1022737c6c11cdd 0x4477e44099976 0x37861228de09dfb) (w 0x14ea37ec6e90df9 0x1bac392453b8fb6 0xd0623b83408e4b 0x3bf25c5c6a51715))))))) (q (q (q (q (q (q (w 0x9fc5d24efd84ca 0xd063ec8340974b 0x2c8a7e9c7df1d4d 0x1c5c5614b2380e6) (w 0x2ac655889168e2f 0x3f5635986a11601 0x1ed43dc878f1f75 0x26427ddc44b0f1f)) (q (w 0x1bc0bc4fd787ce 0x3bfc2554fd9847e 0x1f428e4eff8f66 0x371e6e38b8e9fb7) (w 0x6ca6a1c7391a85 0x8d40b941b388f6 0x3f7e0d3821a9fbb 0x26127f0c7ab0cdd))) (q (q (w 0x26827f1c23d0486 0x1f2438b4fe5856a 0x16644478fa48e2f 0x11ec7c24fe7848a) (w 0x3fa604081889f0b 0x194435c87391a01 0x36341fb847c9fd7 0x1f744264f019e02)) (q (w 0xdc41b4887c9fdb 0x3fc627584b49fdf 0x10a613e82810851 0x6400e8013096d) (w 0x3fd63b387b49fe7 0x1a66532869914bd 0xbfe17f840d10bd 0x20f4206cbbb12b9)))) (q (q (q (w 0x3fde039885f82f2 0x11fc54083e91549 0x1a9c2068fc4954b 0x2f0c3628a709f8b) (w 0x29d41218e1900e6 0x1a9c14583751b4a 0x293c53f899107d2 0x2a945408a3514ee)) (q (w 0xfc6c44aa588fe 0x19b478683310f56 0x36262638c290f02 0x3fee35c8ff98ca2) (w 0x90c6548faf1119 0x3fb453f8a7106ea 0x13543ff4faf9ff6 0x3ebc61d8a748fff))) (q (q (w 0x2a965408aa50d72 0x3ebe30486171e8d 0x2a964c88aa51469 0x2d723a6c74d0c79) (w 0x1b143c08b5d8f2e 0x3fdc5384ffb954a 0x3fd464b4ffd94ee 0x26dc610861b1f76)) (q (w 0x29ac3f08a7f13fe 0x325e7fe8223046e 0x21927ddc5f318d1 0x361c15c8141097a) (w 0x21a44698a6302ea 0xae62068073107a 0x1a9c15c48658516 0x1453b8a710516))))) (q (q (q (q (w 0xae65278677192e 0x1453b886514e1 0x1afc527869114fe 0x2a9433b8ffb0572) (w 0x1e5c5a987808573 0x298e308864890cb 0x2d4c7fe822314ea 0x2d4c7538a4f0f2e)) (q (w 0xae655287970572 0x18f464bcb1f02e5 0x3a927fac627028e 0x3cea7fdcff508d6) (w 0x1ee439e878d0e2a 0x308430d8f6d0f6a 0x164c7fd8237136e 0x1f8453f89ff14e2))) (q (q (w 0x36247188fed14d6 0xae432886b910ca 0x3a0215ccaa5146a 0x27c5aa47158c36) (w 0x2a0415c899090cb 0x2c7401f85d08573 0x20740bc4aa589a2 0x308603986b5103b)) (q (w 0x2a7e3c58a9f167d 0x39fa59fc7390f8d 0x12226c4c6090c2e 0x7b2740c4851f9e) (w 0x30a27b6c0a50266 0xae27e7c6510d76 0xc1423642b98ee2 0x66e304819a860b)))) (q (q (q (w 0x1e02236c34f062d 0x2a047fdc7c90d8e 0x322460742b98572 0x182430b8f5e9ffb) (w 0x19441508b1c9fff 0x103c20e887aa003 0x12ec2c6854ca007 0x153c269454d8df2)) (q (w 0x197e013865e8b1b 0xae63bc87710571 0x2afa37cc121199d 0xc6c2454ccf8242) (w 0x3d8218dc417076e 0x362475a441787c6 0xbb44c3847b0e72 0x1e2c4c586271d4a))) (q (q (w 0x186c7d64d898f92 0x6400e84b29ec3 0x3eb626884cd0a7a 0x20a2802c8190b9d) (w 0x164c6e150078486 0x52c7e34dc39cf2 0x3cbe79782d89f8f 0x2104421886d117e)) (q (w 0x2b22804c37502ee 0x402e4558ad10d4e 0x1422806c23f1da9 0x102c414500f8d66) (w 0x1e2c67a8f60a023 0x1cc35990089ec3 0x33de0a68cf6a013 0x2a02809c5d31c0d)))))) (q (q (q (q (q (w 0x21c479750158ef2 0x175431e4f2f9182 0x3cbc46d89171956 0x164c12183752012) (w 0x5da804c6b300e6 0x285c7b048f791ee 0x1ce417650179386 0x406e3bc89b6a033)) (q (w 0x40244fb501d821e 0x280c5148a0f18ae 0x3d8400b827d0502 0x3a9c2e9901d1c5e) (w 0x4146a487c9202e 0x3d847ff5017821e 0x1afc13a84291d6a 0x43c67a9019202e))) (q (q (w 0x2b0a13ac7c90f16 0x186c71787b5086e 0x1e2c3e482752036 0x9d680982b9021e) (w 0xae673c8d6f1afd 0x39221bc27518e1 0x31c6269803d006e 0x3d5a08ac0050229)) (q (w 0xbc6424f578492 0x17f45d14c858d66 0x405e3b889a89ec3 0x2df62c9837516f9) (w 0x25a221bc4371859 0x182616c37506f2 0x406e278868f0afa 0x40762a785750031)))) (q (q (q (w 0x2aa280fc7e314c5 0xf9c73e502189a6 0x2dfe5bf8972a047 0x102c20c8b1b0f69) (w 0xf941ef8a509637 0x409e30485c8a04b 0x5e2015c02b0529 0x1e2c7395029862a)) (q (w 0x40b63b98a7ea057 0x40be4c0806f15a5 0x23e2208b25011d 0x40c613f82810ed9) (w 0x23c5928711114d 0x40ce0078c2e811f 0x3e8281ac7791255 0xc2c23e4fa187c6))) (q (q (w 0x3f347be5037860e 0x394461785c8a073 0x1b2c3c0503b8f62 0x3a1e30d8e86a07b) (w 0x141a81fc77914ed 0xc5472d45318a62 0x1a5a820c419021e 0x3be450f50438d96)) (q (w 0x9a480f50458502 0x1e3e6a6878ea03f 0x411e30486171c59 0x2682824c4750f89) (w 0x3944810504b8eea 0x3eb455450218c22 0x3b863088ee0a09b 0x1a3a824c73f2091))))) (q (q (q (q (w 0xb0639e82c109e2 0x4e239ec59d0c89 0x6d40f5504f81ee 0x414615a8ae8836b) (w 0x317c3c090190dc5 0x28343b383be98bf 0x1c240ef8e171742 0xf8c5bb41df8d96)) (q (w 0x61c3c58d30877f 0x28366a48da50c22 0x3bbc51384990c9d 0x2dde30890210b92) (w 0x34c65db8c2f1551 0x408270bc3c1026e 0x199c55450199dde 0x2b2a61dcc3b176e))) (q (q (w 0x3f567ea8ad10d3a 0x2a5c544869b1521 0x415602c821ea0a7 0x399673b8e651f79) (w 0x18fa72fd0031cbd 0x12227dec58b0bfa 0xd8e72f845d06c6 0x397e4c582371361)) (q (w 0x2a4282bc1351309 0x1c429050598eea 0xe261c483168a43 0x27ea1d0c3270741) (w 0x1ac45e548e391c6 0xdc479c505b86ea 0x158282ec48b090a 0x23fa2b0c61b026a)))) (q (q (q (w 0x1a46cd505f80d2 0x41860348c0e9b37 0x316c24f8f4f12e5 0x10741b5848a893f) (w 0x418e35d851e9e9f 0x19cc33a86510dcd 0xb6425c86f50506 0xddc0388d330e9e)) (q (w 0x17dc31c46e789f6 0x11747c14d338c42 0x22947c1d05d2006 0x24c36a851ea0cb) (w 0x357c4a65067898e 0x4400b827b04fa 0x1bac56f4d5f8036 0x400c82e46eb8dd2))) (q (q (w 0x35be6b7877c95bf 0x20122d9c5a10b65 0x417608890038212 0x197e60782910cbd) (w 0x198a834c6d51851 0x146a012c025004e 0x24c53684c71fe2 0x1abc5384ff1a002)) (q (w 0x153c336506b94fe 0x3fc2836c5bd0aa6 0x627f8cfcf04f6 0x146c2b984f91bba) (w 0x131c0499067204e 0x3b5e0878ed6a0df 0x41c613d828120d1 0x28cc4d98d7313ad)))))))) (q (q (q (q (q (q (q (w 0x3ed67da8a369ae7 0x41ce28f80570a29 0x4a416c4191059 0x141283ac59f0b56) (w 0x1b548375077805e 0x2ad61bb8ab4a0f3 0xcc438e8a270b9d 0x1f9c21e85690f72)) (q (w 0x33ec40045698c22 0x1e2c5514cfb9432 0x1de45384aa39a0a 0x1f743f28a989a0b) (w 0x311449b849ea0f7 0x22ec45e88a51776 0x122c31286211172 0x127e1ba859316fa))) (q (q (w 0x220a5bec77514f1 0x404a83ec37b0ffa 0xb6283fcf9d1fda 0xdd46c38f370cae) (w 0x24dc46b886d0b26 0x363445e8bb08caf 0x29fc53b83750cae 0x90c03988ab0ef2)) (q (w 0x18f45588d8c9157 0x164c1ba8d89047a 0x2ebc45589a7130a 0x404c6828d13086e) (w 0x22ae4a88f9d20fe 0x2ac611e824512c1 0x127a5d8c78b2075 0x10642c983751e62)))) (q (q (q (w 0x371463c88f5047a 0x647d78f331ffe 0x317c25f801d0026 0x17cc30d86090c2e) (w 0x1e0434880051d66 0x404c83f89511762 0x8f420c8d7a893f 0x1f2424f88aa91eb)) (q (w 0x2d74809449fa026 0x231463948ab893e 0x404c455849f086e 0x274c63948ab9f3a) (w 0x127e24f90131156 0x213470b8a0d086d 0x3e743ef8da51a92 0x385c6a448ab893e))) (q (q (w 0x18441e0881e918b 0x289c38e481f886e 0x207c2b483ec8e3b 0x22ac7ce8437093e) (w 0x5dc0a68a808ad3 0x8d424588bb19e2 0x363c54c840b06ea 0x1cc4e78569159e)) (q (w 0x3e7421b89a9175e 0x292c569849f0c22 0x15a645587711626 0x193c58d822317e1) (w 0x2a643c58a67020a 0x3b844b28d492032 0x127c3088b130ad2 0x1dc44558a4b15f2))))) (q (q (q (q (w 0x207e7718a808ad3 0x1f347ce902b0ad1 0x1b24345449f893e 0x164c375456989ce) (w 0x351454946eb960e 0x1cbc6a7495194c2 0x7c40fe817292cb 0x2836362868683e3)) (q (w 0x122c22f83751469 0x2b82513c233090a 0x18ea530ca7f0ef2 0x117c41d4acf8c52) (w 0x8f42ff883e960f 0x29441f38a330842 0x296a41fc3df07ca 0x26d4534883f0fa6))) (q (q (w 0xac4442483f87be 0x1d143a38570910b 0x12c027862b05ae 0x1bf45ed89030092) (w 0x21d2027c87710e6 0x12402582d70e8a 0xf4c3bc804f02a6 0x17e40dc8879110a)) (q (w 0x22f40028d450f3e 0x311459988b7165e 0xec414482851176 0x22e45dd83b30216) (w 0x3512024c3750906 0x271c328866f0dea 0x348c1418049138a 0x2eec5bf877f0762)))) (q (q (q (w 0x120c3bb88b91666 0x2bc2024c99706ea 0x5bc024804b8fa6 0x21d443b4049907e) (w 0xc43c856f110a 0xec41448bdb050a 0x53c0a881fb03ea 0x32dc2fc81148007)) (q (w 0x21ea027c00517b6 0x2e605c81f310f2 0x81208ac7d31385 0xc02780b90372) (w 0x20046a2879f0df6 0x22f40028151029e 0xecc59988b710aa 0x2eec1d88289050a))) (q (q (w 0x8a41ba84831172 0x22140ca887e8007 0x454001810b07a6 0xecc69182850512) (w 0x2ccc024804b0762 0x22dc45c8b2f1776 0x5bc00283750906 0xf4a001c83f132e)) (q (w 0x249444287f302a2 0x15240dc870310f2 0x42c0898d450f3e 0xa2c41688b7165e) (w 0x348c1148555050a 0x22e4599822918ce 0x1f445764049905a 0x2902001c0030fa6)))))) (q (q (q (q (q (w 0xe1f380030fa6 0x117c4f38b4106ad 0xe3bf80031d62 0xc025c7d314e9) (w 0x29fc6758a268007 0x2a0c4ed85ff0fa2 0x33b2027c997136e 0x271a05cc997047a)) (q (w 0x2ccc3bb87a5093a 0x289c2aa88b90506 0x2e44d6845f0466 0x319a05cc99707ce) (w 0x26b422f82331c06 0x275a085c5f30bfe 0x2e41ba89b3160e 0x2e64cb83e70216))) (q (q (w 0x27bc4e6845f0091 0x1405c80499492 0x36ba05cc99707ce 0x1c8c56a81138d66) (w 0x1ddc5828e310142 0xdd458c88bd126e 0x274466289f311f2 0x13c4cb80b9149a)) (q (w 0xc1f3877f107e 0x4561ba88f48173 0x293457d89d1198a 0x392c58389e8829f) (w 0x54e59987a482a3 0x35cc52188b90dee 0x392c0a889c4832b 0x53c024810b032a)))) (q (q (q (w 0x13c4cb83df0172 0xc41f800507ce 0x91431e40498fa2 0x2e62ff8aa6809f) (w 0x42e37b86a70e95 0x108c606828f1839 0x5463538662829f 0x14bc29a894f0b7d)) (q (w 0x16d47218fca832b 0x1914302878d032a 0x656302864904ae 0x6b20dcc7711515) (w 0x1e346a485f107f6 0x19243c687b50c0a 0x3cda0cac1950c0a 0x36dc28341ad9ef6))) (q (q (w 0x25246448c8302ee 0x50c40241f39296 0x5d20fac529027a 0x11043dc41fb8276) (w 0xc540b842058e22 0x3c7c09c8d48850b 0x184413186488513 0xa263f3801b0512)) (q (w 0x1cc637833b05b1 0x19f432943158516 0x1d82220c5d90eda 0xc8c57a449d8af2) (w 0x4c63c8f3f0966 0x13da2b8c019003a 0x5922fcc5730032 0x1cc1f7462b801a))))) (q (q (q (q (w 0x1bf63058cc887df 0x1c0e26386d50ce9 0x1c4639c84ed0d0d 0x5ca3a2c4251699) (w 0x149a011c1770046 0xdae121836b083e 0x149e4518e3f10ed 0x18fc53e85e516c1)) (q (w 0x1e2c3db47478c7a 0x194435c86868fe7 0x21568128a66905b 0x21ce5b2805f065d) (w 0x176243ac4231e59 0x32b446d4879896a 0x19142f98f4c90f7 0x203c45c85811666))) (q (q (w 0x1b746a3487f8906 0x115c3e287810bb2 0x21fe37b87d310fe 0x24aa4a7cdb11725) (w 0x165c3734a278ee6 0x2c6e35c86708dcf 0xeca392c7250e91 0x2c51f4b4d8836)) (q (w 0x9f4140868a96bb 0x2ec650984e71727 0x21325f8c77114b1 0x1b2c5294c0d8fd2) (w 0x30763bb892c94a7 0xf9c0048c5f9256 0x5c008801b0502 0x9fc1848f2098e7)))) (q (q (q (w 0x3e52664c31304f6 0x27dc36e80930ad2 0x1b1462f45699c96 0x5c008801b16d6) (w 0x33b63e88b9499d7 0x24f467685691451 0x31cc6518cc911fa 0x9f413d8ceb1462)) (q (w 0x4400d89070502 0x2341d14569802e 0x5c18482f31f2a 0x31ce186827d04f6) (w 0x24ec50b88c11f4d 0x5c1bc8ef510fe 0x63a675c6a50836 0x122c22f82231686))) (q (q (w 0x1d2c49d88c10906 0x25346af808d06c2 0x174c35286f719d6 0x6c00b80111256) (w 0x3c5450d408d8836 0x347c60e408d811a 0x23ec5a1ce4b1436 0x5c008892b011a)) (q (w 0x2365508a310036 0x23448a87772089 0x6c00b80111256 0x4400d8b42811b) (w 0x2d044ea4b43802e 0x285c2c9880f08be 0x1a6c20d801710fe 0xde46af487f8dee))))))) (q (q (q (q (q (q (w 0x1b4c50d4ceb86c2 0x33ac33b887f18e6 0x6645148b4313ee 0x332449e892b1462) (w 0x241c2b489011542 0x21fe00b80110036 0x21fc50f86c70d11 0x6645148b4313ee)) (q (w 0x28c449e808d0e46 0x9f45508cc91256 0x15a448089070502 0x23600d80170022) (w 0x392c50d86b91eed 0xa0413d83090f2e 0x1e2c81841999452 0x66443fca310ad3))) (q (q (w 0x23ec4838a1f208a 0x2341ef893d07ce 0x1ddc00d8011002e 0x5c008801b1256) (w 0x9fc1ef8d02811b 0x1ddc4954b4384f6 0x6c008801718e7 0x33ae51690451993)) (q (w 0x28b404687751425 0x19bc5b58f7299db 0xa0413d83090ce2 0x120e20d84829a0b) (w 0x23ea676cced1315 0x164c0e44d1386ea 0x1b1c5e34d2389b2 0x9f400b8c5707ce)))) (q (q (q (w 0x1ae45b54bc78502 0x6645188b6d1156 0x33b450f8bc711f6 0x284c5a1893d19d6) (w 0x241c4c58a2d011a 0x23600b80110036 0x6c00b8011144d 0x9f400b85409687)) (q (w 0x151c17c45418502 0x151e119882885f3 0x2f1e32485510a79 0x19ba675c7912061) (w 0x232676c28104f6 0x3aa4269408d9686 0x1e2c3e58d269a9f 0x357e22f8c669a4f))) (q (q (w 0x35ce10f857b0bc1 0xa0413d86cd1851 0x36262b984f69af7 0x286c6c7c6d11851) (w 0x27ec1eb816a9b63 0x27ec21e88e282d7 0x3b8e31486349b8b 0x2f6277ac7db0c99)) (q (w 0x20525ecc28104f6 0x2e8c4818e370ee2 0x1d042b188a10b8a 0xdc41b485490d7a) (w 0x3ae46d7874913ee 0x252c4a388c1126e 0xae46e18e790bca 0x1c8c5118a09061a))))) (q (q (q (q (w 0x23412186550d22 0x1716514859308fe 0x3c42ea805117b9 0x225459e8cab03fa) (w 0x2f84244817702f2 0x24d44608c8910e2 0xdd475c874d1276 0x28b436988fb00e6)) (q (w 0x5c008801b0b8a 0x90c34887231412 0x28a42c9847f011a 0x17567bf8dae8b8b) (w 0x1d063378bd90e3d 0x9ec18486d305da 0x38743f8474d8502 0x115c39188a18f8a))) (q (q (w 0x12e44f68ba29207 0x33b42e2867308b2 0x1fc437b87c51436 0x1bd42a485691462) (w 0x36bc3a4837106d2 0x9ec3a184571206 0x18bc5118a090502 0x90c6e185e50b26)) (q (w 0x24dc4a48c830572 0x11fc046877d128e 0x6c0088abf0d5e 0x37fc5d145c5802e) (w 0x28247a485fb0f32 0x179412188291446 0xda41b88947126e 0x1df44a588c11e4e)))) (q (q (q (w 0xae443f847f011a 0x90c2c986af1b86 0x3c9a15cc47f011a 0x4400d83dd1a26) (w 0xdc623f808d002e 0x238c1e4813508a5 0x26944fd83710ce7 0x9fc18489171182)) (q (w 0x11fc046831304f6 0x15a451882b9145a 0xdc63bc8f448573 0x33c41b88887124d) (w 0x31a42f989a51176 0x11fc04682430572 0x6c00885691462 0x1de45094799802e))) (q (q (w 0x2cec2e548879256 0x17fc2f9879913f6 0x23412182b918d2 0x5c2b48a3108fe) (w 0x384c6e487808573 0x27ea3ccc28104fe 0x1ae447d81990016 0x5c008801b0d8e)) (q (w 0x1e6443f847f011a 0x17142e98a1f0e86 0x52c41541998572 0x6fc8048c8501e2) (w 0x122c0bc817718d2 0x195c45e88411222 0x23ec47e807306ea 0x150462b86910d72)))))) (q (q (q (q (q (w 0x6c50f81991426 0xa0413e80170022 0x23412184fb1412 0x52e15c85c508fe) (w 0x72c2e641998eea 0x92426980e5043a 0x1bc4fb894d0e9a 0x15ec298806300e6)) (q (w 0x14ac26a8d890af2 0x26c478985d90276 0x117c4ea8beb0bb6 0x90c2c984fb1256) (w 0x28c434d847f011a 0x440cc89271d4a 0x115c2e280170036 0x52c33b87430572))) (q (q (w 0xc241ee86728e9b 0x11fc189827b04fe 0x1d344fd84571d4a 0x1d1a2e2c2b90b8a) (w 0x236c48b893b11be 0x23ec03983751b3e 0x288c504845f0b8a 0x11fc04682430b26)) (q (w 0x440cc814b0d36 0x24ac15c80170036 0x52e00b80110036 0xa0413d83090e81) (w 0xae62128a868333 0x66435c8cc91259 0x2ccc3d086f71436 0x102c2ff8635121a)))) (q (q (q (w 0x371465f88e31462 0x6c3a189fb07b2 0x280c2c980170022 0x17165a18a2d0296) (w 0x1d0c0cc86b91839 0x1d0600b80110036 0x32ac26a8c011839 0x9f400b80110036)) (q (w 0x1d1c7d089f68e8f 0x243c5f087410fc2 0x52c50185930c6a 0x1d1e5a18a2d1e8a) (w 0x52c5018b550e81 0x17cc5a18a2d1e8a 0xecc43d8d868e83 0x1cc2e481050972))) (q (q (w 0x66436988fb0b96 0x5c00d80110e86 0x17cc2e28b43145a 0x110c09c85ca8e9b) (w 0x17cc3a0840b0e9a 0x6c008814b1406 0x1d1c0b785c5075a 0xf9468f8a1e8e83)) (q (w 0x287a3a3c98b1992 0x1d04348869b0f32 0x28b40a58a030e8e 0x21ec28447419686) (w 0x23bc1f188fb12ba 0x17242e584b9020a 0x5c008801b11fa 0x134c09c85cc8e9b))))) (q (w 0x21ac51886170c36 0x17cc31a890d1666 0x164c27d816f0e9a 0x2d0c516814b1406) (w 0x23f435285c5075a 0x5c008801b0e82 0xb8b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,636377351706632983346751995969),(2,67),(3,19647332235236435579551764),(4,9187519004480523280552),(5,8412530502476195242009),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,1261025489527685125),(18,13134568226422339477509),(21,10773348923201055662093),(24,7674638256168252850309),(28,66800826099900788803485832),(29,98967322140813),(36,636377351706632984446465417281),(37,141303955062838),(39,12986944728737795022865),(70,12886237208),(71,9335174030108353093794),(76,136905372786872),(78,3166850113202627106908418604445470220431294481),(79,1139537712271302818),(80,9187519006129790722216),(81,1040449724912705683),(87,65894057934701073666195510),(88,1121523314164293729),(90,108313439240333),(92,309519165702428374188352077853),(93,1135030266030686356),(94,139104395993295),(95,9961593115210722435078),(100,6862963503626974257287),(103,131401304367238),(116,11806208974138261053457),(122,9335137974922920763554),(124,7342691439533838475398),(126,140754200436937),(128,12081062043),(133,111225787599531549271654441),(137,111225344864155832655675433),(138,34155881083301065054822429),(140,8264848494286016135264),(143,968373436358566035),(165,734148868178518081),(167,563012082606710829),(168,107598567396306944564469796),(169,1878069771338743868),(170,9298244508218461790415),(171,9150301217023463555192),(179,117658348617879),(181,106113812078644),(202,140754468741339),(203,2150128559605231334346751075393563),(204,1135039063063830691),(205,1139547059999326328),(206,15973769406),(208,125357748551812),(212,1126020867819806867),(214,97020466474680589358735401),(215,1153045213624918161),(217,539798078636114462374444023950),(218,36558191927280464109599749622318907532),(220,117660630065216),(222,11806335077677747380245),(224,89464348038150891455676424),(226,9150670547930928717944),(228,29319919505397767626555414),(234,62870636581021727692275848),(236,117659824218164),(239,77380587629366377950445736),(240,1445673074249875464),(244,66497856896837421320347788),(248,10330604557878645956628),(249,933471773221264109028178599944),(250,2150158270771006118226982751887364),(252,1008912431551160473),(253,1261090910469521416),(256,905324692319305875),(257,1085494516742758562),(258,9445872508950931841197),(264,15436791894),(312,139104932995273),(314,76473081297118850762317849),(315,9335137996365679403184),(316,132506251894929),(322,18135842793220184280825864),(324,9335065917328144490648),(329,10773132750418941878276),(330,10773348923201055662084),(340,810742502202318980),(341,1026915284316102788),(342,4888516330822665503396764843049092),(347,262474118076930293647676858374),(348,4612194980714175078429),(352,1040455772629491847),(353,95668787273862),(354,126455515512999),(355,126455112851590),(356,126455515504774),(358,72845418376549429549342860),(359,815249400095285269),(360,279805884528888644087987830792),(361,9335137989765656494239),(365,69823804902881143901438114),(368,1080973868241920017),(374,16980582638),(380,12101532537847171063878),(382,1139543210634780829),(383,6247229765882245932743214602797062),(384,10330424401798990340103),(385,99135754568056224505602065),(386,32038858770779428822024222),(392,1135012671898681500),(394,732891939054826197901163962393),(395,102266259734690),(397,96725429056282854917668884),(398,517249969057446105599272303691146228449284),(400,1878069770264682541),(401,65894390187793823386845316),(402,8892402627796626940069),(407,132506655170726),(410,8744747577974843482260),(415,86440004095051986280595478),(416,1085473623941308573),(420,725163659088871452),(421,257515709381282286892631638024),(427,123159664394295),(433,1000352269719158940293994381341),(437,2535558721303479567159450793091080),(439,12986944721041146249247),(440,1335383),(446,18740379517029239962648584),(452,8892168410377017901201),(464,8855301950424768430248),(469,102266662445202),(476,1153058959668330702),(479,1153058407294967977),(487,13023694080253842677785),(503,13023730101353877544982),(504,126458199482454),(506,14430052487),(512,981889732597473426),(514,13429788191944442781740),(516,6678505075586893078685),(518,1878056573507805204),(523,1153058409308233897),(532,132506722295971),(533,1000352269719158943043914375200),(535,869298643609600157),(538,1139514621721690274),(539,1139537711398584407),(544,1126028015249842354),(547,139104395632813),(549,1139514621251829917),(551,9298023808193998979227),(552,15034138720),(554,19647332212727234408218646),(561,140753461846175),(563,981902380337037398),(564,132504104566946),(565,106115690315806),(566,860289795288826018),(567,869299742987010207),(577,11806479192865823432752),(579,2535581005434108737882547497992209),(584,136902151233713),(586,180758892994059742028555821076),(590,77380144848943670346965168),(591,1139536063473451095),(594,8892199939423304171680),(596,1013416031379800223),(598,126035128889807458126962729),(599,72845344589573134576918664),(600,1085493418707771593),(601,887298196832829572),(602,896305396087570564),(603,124804368744580),(607,1026940575633997924),(608,1459221259950268420),(613,1040457421494231173),(617,1026932878649892996),(622,12027736546106405347334),(623,12027736550504854511622),(634,963883583378350214),(635,1035941177416278150),(636,1035945575865442438),(640,9150634525732254580777),(644,99135754491495030840434713),(652,71637415024765417651994760),(656,2109610786955640746853367567089681),(657,13134644792564009181220),(658,168797668150216573936684183442075429158916),(659,8032775134194596109512938606673952),(660,15053020595190753755202),(662,923326993851793540),(664,257515709381291294091886379016),(665,932334193106534532),(667,279803768724151286813908172808),(668,986377388634980484),(669,1117016415599321208),(670,119860593524899),(672,1044962121505898659),(674,257511175503540295367743766536),(675,36573843402994766265679903),(677,136905372795064),(678,129661463572743782413180940),(682,2398355985748044578848),(687,99516071092357),(688,1139536062198317213),(690,13577312604388730724423),(692,2072739),(694,59847953106111429574983815),(696,4564081967666118052877509807964262),(710,1026935627428962436),(717,1715930838636208196),(726,139104060186812),(728,1013429776952729733),(729,8560329695528098078856),(737,1080987069898621072),(738,6014147528119829471257),(746,2292184663456931848695686485114912),(747,154489773064252),(755,136354877866039),(756,125357748822163),(764,8486484173537817460935),(768,1085495069048881318),(782,9298167939323382669445),(789,711652314142883973),(792,62870009391721022342922376),(793,126457259556919),(795,18777455051249496808386898365258080264),(809,15436906723),(811,8620303887436636415292257262182408),(815,881497936615941439803562860549),(820,1049450876786745509),(825,41874576550438062997578145461125275700),(828,1035941177416278159),(829,5030552625516973389041000359534712),(832,136904701436071),(833,209460522156052),(834,136904768397465),(842,932341340871843994),(843,16712081640),(844,8855473082259047522356),(849,810733703222796349),(852,1080989268317249641),(877,42540184495352216030265569345459986601),(880,5030607103040759198264794079887496),(883,4103783616181501405210665080128691321323200529),(885,13577884560991651110985),(886,1153060608935772366),(887,20856405592772658254225414),(888,30225949706249592599789572),(889,99139259480959275338375193),(892,8117414157133750182035),(894,14698143901),(895,13134644787616005333065),(896,118208104431762),(897,1062975419631083684),(898,137452846637246),(899,1648378493358686254),(904,1044962122311327951),(906,1153060608667033757),(907,76473745600603882924712098),(909,1135039063399366860),(910,633901773527709959893470904492),(911,1135039063399170220),(912,1135037413527748780),(914,500914421643819640010504582637496452988972),(916,8855446076609772716231),(917,118210990170247),(923,77380144848956864553672879),(926,1153045214430617801),(930,1387177408263856153),(931,1121522214249979928),(934,41376846302947093095458367913738018841),(942,9445818464106941358256),(967,77380587593326033643094178),(977,309519165960709828213360525348),(1017,139104060407996),(1018,7010483411371720622227),(1019,152458630924802334858062705820768063848457),(1020,125908846542981),(1021,62870636653085369849487502),(1022,1751958533056086060),(1023,12101960436988187844616),(1024,1823994134176776196),(1025,138552827412535),(1026,1842008532686258180),(1027,99516138307731),(1028,15906480324),(1029,89464237222577360865640473),(1030,14362771508),(1031,279807093712908628154984661040),(1032,15973441695),(1033,62871189992352237745176712),(1034,12913148744694349021214),(1035,138554573168781),(1036,8412697195593711812805),(1037,1026940575633965204),(1038,4464580457792821952520),(1039,96723215694698587353243673),(1040,3318031),(1041,118209916444825),(1042,1139536612759691426),(1043,3547409),(1044,4464580475937247166496),(1045,19949194611137382822494212),(1046,1121527164602982598),(1047,139104932700348),(1048,3350805),(1049,19647073881740212246355976),(1050,900821092691943571),(1051,136905372786785),(1052,1153054007302045855),(1053,563003284097843229),(1055,77682782190751096599945268),(1057,3514649),(1058,235299515310100),(1060,4612172442925433061408),(1061,1265545583842869270),(1062,140754200436967),(1063,11806353092076257116189),(1064,3514653),(1065,3547421),(1066,6826106039326153900084),(1067,3514655),(1068,3547423),(1070,3252517),(1071,30527332484806378459922440),(1072,7268845915344198598789),(1073,402913099930024543022337191212044221743110),(1074,1139537714083274914),(1075,591805464999363113124680237190),(1077,1711436585461653596),(1078,3481897),(1079,10330613552982870097937),(1080,3547433),(1081,132506655170695),(1082,1387177408263987241),(1083,1783483730447679532),(1084,968362990125498500),(1086,1842030525603495980),(1087,1335420),(1088,14352044320389790793794),(1090,2150098843603716459575852614696964),(1091,963859940253941892),(1092,16712081639),(1093,126456722620471),(1094,279796513545776008663348224020),(1095,1445708812874547232),(1098,89464347903039054343880729),(1099,15168135323),(1100,132506252443855),(1103,3547447),(1104,9150666055327424184510),(1105,114859759342597481028755488),(1106,14942340130748496445506),(1107,139104932954300),(1108,111225787599528250737033264),(1109,9335174022961997086807),(1110,1337586683192983560),(1111,118210788794503),(1112,76171551124778208997146814),(1113,257506036793998641153001570312),(1114,123709018079389),(1120,3547457),(1121,7895918079571503816727),(1122,77380587534781987736199349),(1123,12987070831177568362525),(1124,3252549),(1125,869298644079050780),(1127,3252551),(1130,309519165702320285048851537928),(1131,3481929),(1132,11806479192864883712025),(1134,1860038329325281306),(1135,871608923411475771952847912968),(1136,16912449623),(1138,3285359),(1139,1130504673687797908),(1140,3088665),(1141,3318111),(1142,118207567437959),(1143,16711688376),(1144,16711688373),(1145,16711688345),(1146,30528955906382802373124125),(1147,29319919473846178935914504),(1148,16913186940),(1149,756685010740740136),(1150,1026900988382969956),(1151,15089828501747556081668),(1152,900800198816596040),(1155,864771401797632064),(1156,1134987379439861884),(1161,62870046267194771252543621),(1162,1080944183911415920),(1164,3416421),(1165,3449189),(1166,3481957),(1169,127008022642823),(1171,963850593599782998),(1172,14429528199),(1173,80273342496822),(1174,1035908187637710950),(1175,684627416702812184),(1176,1049456924167676066),(1179,3481969),(1180,1008886589873487968),(1182,810728206269186100),(1185,127008022716551),(1186,1715930838636208164),(1190,657604719426961424),(1191,4612172464368527114300),(1192,14020390286112150356075),(1193,4169450589554852831249),(1198,1387164214124421140),(1201,711647912471830561),(1202,8892375605650516467910),(1203,107598382910851808959569961),(1208,9445818460806795878576),(1209,1387164214594281513),(1214,11806479219254303899693),(1220,9482513769128321556613),(1226,12986944727638752878617),(1227,1134992872366907445),(1234,96718677692073663508422681),(1239,111225787599526599590420497),(1246,1026930674324283433),(1252,1035946125621264518),(1253,111225344864159682288812109),(1257,139104932602009),(1263,139104932602040),(1264,711649014467035166),(1270,12101532538946816909380),(1274,9261130317297867784340),(1276,1441187618040832017),(1278,31435797822528365793714184),(1280,139104328909025),(1282,1035948325248499846),(1283,1085493419378811016),(1285,68915560935102388437680265),(1286,9187550532427432140998),(1288,4612194975767178092576),(1290,74960817064825511073480744),(1292,14942159953224739758086),(1294,5192923328738667914020240177209492),(1296,1387164214124249093),(1298,12101951378661038481481),(1299,80273342496889),(1301,117660629598263),(1303,10330469432297236119560),(1308,11806353092076256960529),(1309,1878056573977665577),(1315,1585388571379499040),(1321,616566985794377865346520776836),(1322,1117012568181407864),(1328,16107880560),(1329,140754468741280),(1334,125907571515539),(1335,1878060425221546020),(1342,13577312602189103489072),(1347,4612194980714644938793),(1354,16980385982),(1358,9335137994716412084412),(1359,140754468700333),(1360,16980582584),(1361,633901773527669425849100738720),(1362,1044961022799741061),(1363,309519165702428384634585186336),(1364,16980385988),(1365,10330568530181138620424),(1366,887310291930628229),(1367,1212485),(1368,702640713217089569),(1369,8412530502474114867225),(1370,89464680084040120937947153),(1371,16644882519),(1372,1387190607235522613),(1373,8892344063958369771673),(1375,1116972980930379896),(1377,1153060605714186398),(1383,106389051208812818512216095),(1391,8194885795656482901271741005561885),(1397,111225344855152482161532945),(1402,8892371098750475092164),(1407,76169742915970285777748092),(1411,4612122903329061986333),(1412,1711436585125814331),(1414,963883583378350217),(1416,869278299288141848),(1420,11806208974138932191261),(1421,9187519006130528878756),(1422,1044961022799282309),(1423,2892057),(1424,828761848849604741),(1425,84628017435285879810891796),(1426,106115691282594),(1427,1013430876397641888),(1428,3023205),(1429,12618009843414641926169),(1430,3383639),(1431,3383607),(1432,869295895300300828),(1433,3416445),(1434,3121505),(1435,194072191795292),(1436,4612172460519766851616),(1437,99515802632220),(1439,137454457315518),(1440,14429708441),(1441,1335417),(1442,13490094213),(1443,13490364549),(1444,3121521),(1445,37783101322573159686963280),(1446,1387177409069359124),(1447,833250051756654632),(1448,136904768397481),(1449,1157562001754161216),(1451,14765432985),(1452,3121473),(1453,871608923411475773052359835680),(1454,68916667739741308687400985),(1455,1585320401457225760),(1456,262472003637517751443241058334),(1457,139102986444981),(1458,132506655170758),(1459,123709823656096),(1460,833250051756556328),(1461,16980582632),(1462,139104932913353),(1463,8264699857353216622664),(1464,3121461),(1465,98966113534004),(1466,141295566651456),(1467,77380587534781987736264889),(1468,3514721),(1469,29319845686888028388589600),(1470,15435751478),(1471,30527775301255134706008105),(1472,37782916774043986845630496),(1473,15827743316089871400992),(1474,15348127970173423058976),(1475,127008023060630),(1476,833231906056503320),(1477,309519165702428384634584989728),(1478,15101173961),(1479,140754468831420),(1480,118210990096519),(1481,127558852591779),(1482,1153058409979388088),(1483,84122639171612),(1484,120960038019220),(1485,500954135271504611083693451522241779335200),(1486,84122639188020),(1487,136902688047273),(1488,9445872508951536042172),(1489,262470492037476332793191841836),(1490,1085471975949099180),(1491,846777897163399315),(1492,103366442524819),(1493,896315842521899142),(1494,7933005284632488460420),(1495,140754468380829),(1496,1044962120633180246),(1497,5866771764703707332743),(1498,16979828884),(1499,1153060608667295932),(1500,1044947826982305928),(1501,3416373),(1502,8560320698774472663204),(1503,112713432014995),(1504,9335097462319832539309),(1505,139104932921528),(1506,725165861937872926),(1507,77379554472069068037054624),(1508,3449209),(1509,4464580475937112850464),(1510,139102986657946),(1511,1153060607928959181),(1512,16980385980),(1513,1153045213624918169),(1514,1085497268072390852),(1515,139104932995304),(1517,1787965337157812228),(1519,990901331576504454),(1520,3449161),(1521,137454926913715),(1522,136904768299161),(1523,209460992057364),(1524,563000534983155732),(1525,563003283292266521),(1526,563003283292323869),(1527,4612100382582011887636),(1528,117659824758836),(1529,19949194611138482535448580),(1530,180758892994059742028757147670),(1531,13154689157),(1532,124259646791858),(1533,136904298733752),(1534,112713432014996),(1535,10330505466592283009046),(1536,1121523316177813670),(1537,176475643224084),(1538,66499000599473590939918484),(1539,7416419867933875028113),(1540,9187523489386103898264),(1541,208922041360444),(1542,136905372786913),(1543,10330415389651463372805),(1544,19647258425745441542086678),(1545,1121498015665127448),(1546,140754468872397),(1547,4612100385331395133472),(1548,2531625),(1549,10331144990933307826196),(1550,1035908187637710903),(1551,6789122481387425824901),(1552,4464440851152645595156),(1553,7674552683927042113669),(1554,11806479192865823432736),(1555,2398346974700163563540),(1556,1044961022799585444),(1557,124259512311986),(1558,756683909819277361),(1559,1067478469435760772),(1560,990860643672752181),(1561,136904768495769),(1562,711652310518341665),(1563,14647012062339038109700),(1564,107764556144805),(1565,9445872513349582594236),(1566,17181941998),(1567,72844459150362295791755409),(1568,76171182117838041390874820),(1569,4612172460519766851664),(1570,3449129),(1571,3023145),(1572,11437274089914821238809),(1573,15973466291),(1574,17614238560735380151456110419145769004),(1575,194072191664188),(1576,76171182117838041390874757),(1577,6789217058628868120709),(1578,229256563884092),(1580,8560226109437798129797),(1581,89464680070542517336350758),(1582,37782916796576829731733536),(1583,126453636186244),(1584,1589806406750928928),(1585,1080989263283986486),(1586,11806208974137992675345),(1587,2398355985748044546068),(1588,12987016787981905764384),(1589,4612122919274463854624),(1590,9445818464106941382829),(1591,89464237222577360865640456),(1592,564563529583925776382690467982),(1593,80273342496871),(1594,61151627840759837748313717404443615249),(1595,9187550532977523704007),(1596,1080983771162443888),(1597,138000387637410),(1598,176480005750844),(1599,4612172442924828983328),(1600,1265580222016356412),(1601,3514697),(1602,34155733401252737667211269),(1603,279803768023161519357078847496),(1604,3547417),(1605,7084252354570109820981),(1606,14610330271413866733609),(1607,1261090910939324424),(1608,1044945627757215877),(1609,8412679136658873753686),(1610,1761303),(1611,1589788262325731348),(1612,252559716987521837668862312452),(1613,9445818460808339390640),(1614,1396146124343336982),(1615,842261101920100502),(1616,10330613552982870114321),(1617,136904567234744),(1618,7932928713543084351635),(1619,1040433780048076967),(1620,279803768023161519357078741012),(1621,99136086609449551411879961),(1622,3547445),(1623,257520848017045989605989679112),(1624,99136086640987943144570948),(1625,16779165759),(1626,262463237744553761983627837444),(1627,14610298737421724516418),(1628,2292179711696774801765023678332960),(1629,851279847053607069),(1630,1445724207111176252),(1632,279807093712985204193264795680),(1633,1157562008733712484),(1634,141303955292272),(1635,1126020867819823261),(1636,1335399),(1637,2531609),(1638,309519165813126856878282293316),(1639,9150292207624044707960),(1640,136904701288617),(1641,32644834507252272699064356),(1642,828761849185280148),(1643,136904701452472),(1644,1265564827779727392),(1645,900799097895395409),(1646,126458870366263),(1647,29319845686869884097691656),(1648,9335097462319832473764),(1649,864776896871931929),(1650,8560226109437932347527),(1651,8560329705973257404550),(1652,8892375589155761168519),(1653,1794211),(1654,129757943210147),(1655,89464348029139843910148101),(1656,3449113),(1657,594281344819589377503037358216),(1658,1153060608331341983),(1659,86867257270295),(1660,154484940767252),(1661,8215069157966257656968425051930630),(1662,126455917502516),(1663,1261083214357930006),(1664,1121527164670107874),(1665,828761849185206425),(1666,1121528264181719203),(1667,1044945627622998097),(1668,1153054010859184288),(1669,229252201357332),(1670,9335137994714801275044),(1671,1044949476249747589),(1672,1711436585461653564),(1674,89464348029142593159110664),(1675,117659018911784),(1676,7896107245602079424593),(1677,828750302635278469),(1678,9933234309),(1679,136904701681848),(1680,1026930674324283446),(1681,279805582297442755326731616278),(1682,1080969466973855761),(1683,139104396026044),(1684,1044962122310688903),(1685,13154820249),(1686,1022420481855627428),(1687,1153058956312453295),(1688,77380587534781987736223876),(1689,12986944727088997072925),(1690,255035295425001063863829135382),(1691,9298023808193663434908),(1692,8560329696077853819015),(1693,117658348609669),(1694,1080943079768596521),(1695,1445724207446794300),(1696,138553901154391),(1697,8523328117690885988497),(1698,1711436585125814325),(1699,1076488417469587590),(1700,16980385940),(1701,279807093712985176152765308945),(1702,1139516821281816738),(1703,1026930679424909444),(1704,13154820243),(1705,8855301925678172479529),(1706,1134992872366907446),(1707,1387177408666705956),(1708,2109625634075198725154377962881032),(1709,8412679160296561352741),(1710,1080973869852729385),(1711,19647258425753687946420244),(1712,1085494517682479270),(1713,8301962684107098177687),(1714,136904298733749),(1715,900806791725064255),(1716,77380587633869428358938844),(1717,37782916796570231319560221),(1718,9298185943824139755625),(1719,23690420328),(1720,1878069771674361916),(1721,7933032301282316247190),(1722,10957874945921974403120),(1723,1391671665465532452),(1724,9150296695275450998807),(1725,132506520723619),(1726,14765162565),(1727,106389641527147772022104089),(1728,1441255788969852960),(1729,37783101282017120587423776),(1730,108312969494662),(1731,99136086640987943144554504),(1732,1035942826683719814),(1733,12986944728737324933137),(1734,17181941950),(1735,1121522216464883876),(1736,869296994543485073),(1737,71335183677961894102401192),(1738,9298059812248247607377),(1739,123314603042287727034376258),(1740,7674777890300112208007),(1741,10330361346456203501573),(1742,12986944727639021322271),(1743,8782540868951955669640180626825224),(1744,1753209),(1745,11806425149670160670752),(1746,139104932864184),(1747,136905170583606),(1748,7932901679850289528979),(1749,9150454357554480742416),(1750,16711950520),(1752,9187496472735068217444),(1753,9445858993752661090438),(1754,309519165813126863475016474677),(1755,14428987415),(1756,1117018059497611305),(1757,1080994217999442092),(1758,14765432965),(1759,981897982156210240),(1760,7932955723595909308551),(1761,4464621025928227135520),(1762,1139516820946182196),(1763,1153060609606656188),(1764,141303285039282),(1765,57430433512784046031290513),(1766,16912449657),(1767,16980123807),(1768,14430101705),(1769,15503909065),(1770,1080995317846433966),(1771,9445872512798282973304),(1772,14765432989),(1773,16980025501),(1774,16980222153),(1775,138553901154425),(1776,34156139369260889183625233),(1777,255044968012293734397047472150),(1778,12885893184),(1779,828749752879423623),(1780,1605653),(1781,16980123838),(1782,12986944727637813633041),(1783,53199119357155448965939336),(1784,279807698175895011507852148768),(1785,12987016787981905797152),(1786,130869688240410236721250326),(1787,9297974246605583335548),(1788,4464580457792821968916),(1789,137454457053343),(1790,16644751480),(1792,828750302635262087),(1793,1802261),(1794,869283249304879120),(1795,2031830),(1796,68916889186249586876088477),(1797,10367538570177045381128),(1798,309519165960682801665646264337),(1799,68915560935102388437680260),(1800,8892375604550803300525),(1801,9187550532977523703905),(1802,1062977070912282788),(1803,633901773084934043534945067157),(1804,257506036793989633953746812936),(1805,9150553421901131186296),(1807,1121526065091354820),(1808,208915598762076),(1809,7464543298107294035887320063410245),(1810,415998331756530938785947517062),(1811,1589839395522650204),(1812,16980517102),(1813,544997683828957251),(1814,1008926177124515936),(1815,16980123805),(1816,1121527164602982497),(1817,8560329699926614810820),(1818,477902286077402023408285507729),(1819,11806479192865621934111),(1820,623994626140793147029368209580),(1821,1337626270712234020),(1822,14020088501504192159789),(1823,1711436584052072507),(1824,137455665160382),(1825,15369732297),(1826,13134590746619634556964),(1827,137454457495730),(1828,120959433875613),(1829,4612194980714980483113),(1830,11806208975237504303121),(1831,1121520017038909600),(1832,1802373),(1833,1761415),(1834,12986944727638283100185),(1835,9187528000683587739782),(1836,7268863942938726662278),(1837,10330613566177009647636),(1838,8117436688327502962822),(1839,734172511369699361),(1840,9335047910078071111704),(1841,9445746396614144237717),(1842,9445818447060484243615),(1843,1153054010859290825),(1844,120959769223301),(1845,569512266319569475458969960583),(1846,9335137998564367016093),(1847,1085494518957596873),(1848,1044962122311262409),(1849,140754267545831),(1850,13909313446075121041416),(1851,140753663287486),(1852,206716307120201),(1853,77380144857966262831538351),(1854,136904701313193),(1855,981897982155882520),(1856,1000352269977598010409617891360),(1857,7121271962204766388372),(1858,7416419872881677353108),(1859,1153060609606557853),(1860,10201538584),(1861,15369576596),(1862,1139548160517439645),(1863,123159664599136),(1864,1080994217999245484),(1865,136902687924377),(1866,16712007873),(1867,1153045213557817489),(1868,2924853),(1869,118211392823431),(1870,16712081609),(1871,1013429776953188487),(1872,9187347846801680384148),(1873,16980222100),(1874,16980582590),(1875,140754200355017),(1876,1679508),(1877,15503909071),(1878,140752589160605),(1879,136904298733721),(1880,16712007905),(1881,140754199945369),(1882,77380587633858430155210914),(1883,136905372737720),(1884,111225344864159681416273961),(1885,140754200355045),(1886,102266997989525),(1887,15100780692),(1888,8560068465856640852101),(1889,11806353092075787255839),(1890,118210788909191),(1891,136905372795105),(1892,1153045214430208153),(1893,34156213174255431426113604),(1894,8449626711987856973988),(1895,71637304344289428509073540),(1896,1153045214430224541),(1897,9335137999112780685444),(1898,10330505461644010897425),(1899,1387144422915022873),(1900,14610298723676822274079),(1901,16979828889),(1902,8560329692229227577479),(1903,1153045214430503065),(1904,139103321989273),(1905,12986944727638283509791),(1906,968373436022988947),(1907,136349642842136),(1908,70126220951326327857029282),(1909,208924121587804),(1910,140751515803838),(1911,1712333),(1912,8744801638765309755528),(1913,8560320698774741164228),(1914,123709018349728),(1915,1135039063399170237),(1916,136905372786914),(1917,131957302001805),(1918,58337533764408135539343493),(1919,42540427933789595410040237834620043424),(1920,77380587372632608599163036),(1921,8560329705974398263431),(1922,119687567288493311217205314),(1923,120959769190533),(1924,120959433875589),(1925,1071984270166999175),(1926,626467786025566774630070681732),(1927,7047219245488460496928),(1928,9187541524128665772196),(1929,126458267287752),(1930,136904567095465),(1931,9445746396615688069265),(1932,9297875169613139968124),(1933,1062977070778040357),(1934,968375085223272584),(1935,16980385925),(1937,2109610781212689651809977171755033),(1938,20771337592410081520240230993746149422),(1939,11806353092076257017881),(1940,89464347903039054343864345),(1941,14429773959),(1943,8782540869556344792471200375939080),(1945,981897982156111924),(1946,99139259521501017833545753),(1947,111225344855152482161532969),(1948,14905446628856175190060),(1949,119860593524790),(1950,1135026966690889852),(1952,17181819107),(1953,1085493419445690537),(1954,1335350),(1955,981897982156013608),(1957,105014904504479),(1958,14020088505352482988085),(1959,11806208965891655467037),(1960,1013429776953188515),(1961,107599010140684363212816420),(1962,53199193144132843315757192),(1963,626464157218677831915835392145),(1964,1013398437112578076),(1965,684615317376630808),(1966,140754267267271),(1967,981897982155915292),(1968,17614238568165740544017971682778382365),(1969,111225344837137533896097839),(1970,9335097462319832473769),(1971,8892375605650314879142),(1972,9335133490567028900000),(1973,614081130122143145027645145104),(1974,8117414157133615865989),(1975,58337681405931764137042065),(1976,9297920205609078169724),(1978,623994323909329235073576566948),(1980,2150175607069896720337864199553028),(1981,3023169),(1982,9335174029560946065580),(1984,137455665160351),(1985,1000352269977598010409147957277),(1986,137452846440607),(1987,7896093773839954288773),(1988,815249950523097250),(1989,596757225156504618829234905250),(1990,10330505457795518857223),(1991,70126184003803232857030790),(1992,1062975419631083653),(1993,1121524411662123080),(1995,12987016787981905371153),(1996,34154847921514998585786385),(1997,9445818456959310471328),(1998,1884247),(1999,66499000473372251483439244),(2001,1044936280432255139),(2002,11806425167262682431505),(2004,9335169517714511872120),(2005,2150098845719631841347876782391300),(2006,125908712800453),(2008,1121502422502916148),(2009,140754200338633),(2010,8301791526421677801502),(2011,9150666049822886010953),(2012,8560329705973257265287),(2013,12987503185538090344480),(2014,12986944719391476154397),(2015,8264843959344669401113),(2016,810742502202318983),(2017,1085497268072390820),(2018,279807698323486957053413761044),(2019,10330568516987066195975),(2020,126455917240372),(2022,7084410015749225414812),(2023,127008962584740),(2024,123709018071197),(2025,1139547610426384585),(2026,1080990367828746281),(2027,1121498023382663192),(2028,10330505479785952739345),(2029,8560226109437932413063),(2030,10330469431197724491796),(2031,8080529676185585819798),(2032,77682819007702244307738788),(2033,702645111263600673),(2034,8486186851289075605528),(2035,4169401060404111065105),(2036,5903647236803349586053),(2037,136904701681871),(2038,139104932995303),(2039,15089945617330784911409),(2040,8560329707622726181017),(2041,124809201172684),(2042,29319661219429147404869652),(2043,30528070408617470642561044),(2044,626472924071003137387808587944),(2045,139104932913321),(2046,15975119076206586167301),(2048,1044962122512277637),(2049,123615100264518088329838596),(2050,68916889267324277317238932),(2051,36573843402994766265679897),(2053,1080989268317118505),(2054,10330505479785952755729),(2055,99136086532888357612363801),(2056,6973414252596089569312),(2057,2031703),(2058,16643981399),(2059,136349643104280),(2060,1139536065151508680),(2061,69823804943402543954854023),(2062,1076480171736342663),(2063,1139543211976958105),(2064,1139536065151467720),(2065,136904701190297),(2066,1121498022309003316),(2067,16980336836),(2068,2213847997219260760072),(2070,16107118704),(2071,9150485859658302169097),(2073,1067478469435760787),(2074,80273342496855),(2075,105565935476894),(2076,5132066196407398493607060273725596),(2077,9445872513899271258312),(2078,140754200436965),(2079,15301640279),(2080,3578961113414436593686),(2081,16712081637),(2082,136905372229734),(2083,1139533865859792992),(2084,140751381471407),(2085,126454038454296),(2086,1139536614907396302),(2087,6641530511650326749316),(2088,8486511133003174191143),(2089,8855473093258928529472),(2090,7342659913237203697799),(2091,815235105437220888),(2092,126456722808896),(2093,4464621008333759127584),(2094,15089733919008555704326),(2095,123615875086324775648419849),(2096,10330415394599735599109),(2097,8523427200731180466312),(2098,435580207154399965940830382033066233430045),(2099,1031438677367398553),(2100,1031448572972048548),(2101,1080973869852729398),(2102,594281345004146902877802709192),(2103,626467786062473783473385840793),(2104,125907571646627),(2105,1044949476249731207),(2106,1085487370991116421),(2107,99135754459968181027012613),(2108,76473044624341177596190873),(2109,1157564208629350464),(2110,277330607474187983474303238160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28b42e288f31315 0x17160a58a031686 0x1e4430c84ed0a79 0x9fc220874d0bb2) (w 0xf6449e87d50f02 0x6c008801711de 0x206c0828fc48883 0x129c391873906c2)) (q (w 0x275423b86fd0f8a 0x9842208a130c4e 0x102c212894d1362 0x24f41458a871a96) (w 0xf8c1ec88fb0dc6 0x1d0c3ea88ef0f02 0x1bdc352859309f6 0x28c447e88f3125e))) (q (q (w 0x440a58a030b8a 0x2afa220c0170036 0x6c22085c58ee6 0x11067a280170022) (w 0x27ec31acb3b0795 0x5946a384628e83 0x1f542ed816f0bb2 0x118e00b801b0e8e)) (q (w 0x4400d89270b8a 0x52c50184fb002e 0x1d0c22081991e8a 0x1e220a5c56906e2) (w 0xf9450f86c50faa 0xdc64c5808d1992 0x1e6a220c28b14dd 0x1dbc49645c58bea)))) (q (q (q (w 0x445138abe8e8f 0x35a3a6c0170036 0x322441381790052 0x1664120874f1276) (w 0x18c0488361129a 0xf8c36e82f71f46 0x9ec00b80110036 0x1d340a58a0f04fa)) (q (w 0x26c421d8ea08053 0x414088810d13f6 0x102c3d040d784fe 0x9fc59883c50bfe) (w 0x1b440cc479984f6 0x287c004892690f7 0x5d44958777029a 0x23f4140840d107a))) (q (q (w 0x283c3a6879710f6 0x4447d87430296 0x366a004c01b002e 0x2cc44ad82371912) (w 0x244fd83d90f32 0xa447d806901ae 0x1d3400b80110036 0x360c1678e188013)) (q (w 0x9fc034828d06ea 0x1e5c43d88fd04f6 0x6c3a1814b141e 0x1d3412180170022) (w 0x3e8c04883a28053 0x1b741ee80d785ee 0x1d0c01482cf93ee 0xc3413e827b0612))))) (q (q (q (q (w 0x241c3a6814b141e 0xa600b80110036 0x106c14886830f39 0x241c014893d0222) (w 0x1e5c43d88fd0012 0x5c008801b0e86 0x263a6814b141e 0x283c140827b1b61)) (q (w 0x2882014c74d0296 0x4440128921195a 0xbde5dd8a20804b 0xbdc41e802502f1) (w 0x6c48382430052 0xa608880170022 0x303c72f84431ef9 0x195417b883d004a))) (q (q (w 0x5bc3a683090e86 0xa408880091462 0x283c140827b1b62 0x363a012c74d0296) (w 0x283c014c28104f6 0x2d421d1c74d0296 0x103600589f70dba 0x19723cccb6b0e99)) (q (w 0x3864434802f1232 0x1a4146837519de 0x52c50786dd11f6 0x6c1d188fd0e9a) (w 0x1e6412180170022 0x3712017c0091462 0xbc501828d87b2 0x24518802513f6)))) (q (q (q (w 0xeb414640098e9a 0x229c45f8d80804b 0xbe0a680231086 0xa36140827b1e21) (w 0x10341ba802f1255 0x283c00486f5051a 0x9448382430296 0x5c008801b0e9a)) (q (w 0xc243a18025059e 0x283c186827d04f6 0x28c2012c74d0296 0xa3447e80250dee) (w 0x283c00b80110036 0x2437a874d0296 0x21ec37b88fc804b 0x4400d87431462))) (q (q (w 0x1d340a58a0f002e 0x9ec18480d6805f 0x287a06bc30d04fa 0x210c32f42cf9762) (w 0x28844488893123a 0x4400d89070486 0xefa1d1c111002e 0xb3a1d1c3a30fc2)) (q (w 0xb540ba82b5029a 0x2244449886d1086 0x1a414881111442 0x5c008801b1256) (w 0x288460c82d4859f 0x1b14496892b056a 0xe8c47d8069059e 0xbc14688fd0522)))))) (q (q (q (q (q (w 0x1bd4012893d0222 0x5c008801b0012 0x263a6814b141e 0x1f543bb8ea7143d) (w 0x24ac3a6814b141e 0x9600b80110036 0x322461b8cff05e9 0x11644ad887706c2)) (q (w 0x1e740a78c7f08ba 0x282413e827b1092 0x35c1ee893d1446 0x246c189f70dba) (w 0x21ec47e802f1462 0x1d0c0a58a0f0e9a 0x9448382431256 0x2600d80170022))) (q (q (w 0x102c20d84210e81 0x9fc5188009005f 0x6c012890704f6 0x1e62004c0170022) (w 0x1d340a58a0f0d8a 0xdc42b48008804b 0x260a58a0f0e9a 0x1a4c50f87791761)) (q (w 0x1a44495907111fa 0x5c0a58a0f0012 0x66206bc01b0022 0x1a9c50f8a1b004a) (w 0x6c06b88fb0d3a 0x1a443a180170022 0x1fb43c040098012 0x35e0048a17004b)))) (q (q (q (w 0x24ac06b86c51839 0x35e00d80170022 0x52e0048bfb142d 0x104c08881091969) (w 0xec44ae88750566 0x21c4656831518de 0x1cc1458a231412 0x26c430985d0829f)) (q (w 0x25742128105051b 0xa32167c28b0762 0x249a146c105021e 0x5d4591813b0bb6) (w 0x5c00d801100e6 0xb3c4498843051a 0x53c49089670972 0x1fb45bb8a310dee))) (q (q (w 0x24ac3528009142e 0xf9449783e311f6 0x24040a583d9127a 0x6c00888fd01ae) (w 0x118c3c040d7802e 0x24ac3bc89270fda 0x35c0148009142e 0x35e00d80170022)) (q (w 0x5946c482590c99 0x3ac20a5c5db0bb2 0x3ac450b414f8d72 0x154432442cf8012) (w 0x83c5e3864c85ab 0x1efc2ed847d0f22 0xc4c18687d30f8a 0x102c2108634861b))))) (q (q (q (q (w 0x6c483827b04fe 0x285a1b8c0170022 0x13b406b8009061a 0x5c16786c51a8e) (w 0x83c30a8f68861b 0x1ce42ef8ac30a7a 0xc4c3ef8195152a 0x9f4140868f029e)) (q (w 0x275412689b08747 0x1224245845f0842 0xdc43d243bf8446 0x24ac1df86490be6) (w 0x27ec37b8009142e 0x24cc59988c11c96 0xdd4391810b1276 0x5c008801b120e))) (q (q (w 0xe8c51887d301ae 0x1b1c47d830d0d1e 0x1d0c0a788fd059e 0x2450b828104fa) (w 0x5c008801b01ae 0x34445a4810a84fb 0x9f4443410b86ea 0x9f600b80110036)) (q (w 0x9ec13f83090ce5 0x2e02167c9fb0626 0x184c00f8421046a 0x3d44322430d8be6) (w 0x3ac467586e3061a 0xf7447d83750fa6 0x2450b8743059e 0x35c483827d011a)))) (q (q (q (w 0x195400b80110036 0xb3e1d68a310dee 0xecc32c84b90519 0x256c4aa8cad1236) (w 0x1a4c0048a171a22 0x23437b827d125a 0x6c06b89070836 0xb3c49e80170022)) (q (w 0x5c008801b1462 0x5c13f802e851b 0x3afc229402f84f6 0x9ec13f83090796) (w 0x2340b783e90626 0x1d0c0cc86d301ae 0x1f4c3c2828d1436 0x225213fc009142e))) (q (q (w 0x24ac45d82b5188a 0x6c00f82350916 0x309a167c0170022 0x24f476889e1045a) (w 0x41416781350c26 0x24b404687d304fe 0x1a4443d890104fa 0x66436988fb06ea)) (q (w 0xbc0048a170e86 0x241c518828d1436 0x5c008801b01ae 0x35241e08c3a805f) (w 0x34120ccc7df118a 0x34c213ec7430da6 0x406409c864f03ae 0xfa213fc6111a92))))))) (q (q (q (q (q (q (w 0x13ec0cc827f04fa 0x2340b780110036 0xbc3ef8da501ae 0x17220ccc009142e) (w 0x9f63088bb70e3a 0xf0422681d71545 0x283c0148d4904fa 0xc243a186110332)) (q (w 0x1f7c6d280d70626 0x260048a17005e 0x2afa014c6030c91 0x6c00880091686) (w 0x184c6ec4009802e 0x35e3ed814a805f 0x2daa0a5c00910f1 0x1bec3cd41998dba))) (q (q (w 0x9f6472890483af 0x9fe2cc83770e9d 0x14e40a5903508cd 0xa36004852d0a66) (w 0x17cc2ff8b3b0b9d 0xc263698c40859f 0x20f4186cb3310d5 0xdc681184368627)) (q (w 0x5e21d1c26916cd 0x1db21dfc1770dde 0x11d4229440d8f22 0x652226c3f7060e) (w 0x3bcc62044638f9a 0x16ec78b45698a2a 0x4b42e645bb8fde 0x31e4009828c8c6b)))) (q (q (q (w 0x16a474f801d0cbb 0x1e845ac8da28cbf 0x1bbe21082350ce7 0x19a675486690b99) (w 0x914632471d879a 0x1d366a78d2a8e83 0x22923ccccfb15bd 0x22b416c48758c4a)) (q (w 0x21ee2fd863e85b3 0x1cc47b458b8b16 0x224e2768964910f 0x22563c386d70e39) (w 0x2296087842517dd 0x229e076857701c5 0x313c63448e384c2 0xec4665817691cb))) (q (q (w 0x106c2aa48f7829a 0xdd435985d48aab 0x165444787409203 0x240e1ba8482911f) (w 0x722482c6271a45 0x2fda312c6250b06 0x183c2fc49278086 0x24b6324864d0c06)) (q (w 0x5da0e0c0730381 0x7ca4a6c067009a 0x3ee4673496580e6 0x1cc4568c6e9363) (w 0x18643058012915b 0x217e11b885e93ab 0xeda4f0c60f1f35 0x22124fbc10f084a))))) (q (q (q (q (w 0x28641b14a098826 0x79422781ec941f 0x14fe29f84c0889f 0x284e21082390915) (w 0x1912511c7e716ed 0x2c6a537c5a30fd2 0x4244004a958ca2 0x2b0e26486349547)) (q (w 0x172a56fc7590a3d 0x1b2c5eb4b1b8c16 0x2cc609185ca9647 0x2cf63288c771059) (w 0x2d2601f80fb0969 0x34044906309f1 0x2a846d68af096a3 0x1734321886096ab))) (q (q (w 0x18bc5aa48619ca2 0x2dde3bb8b0496cf 0x144c07f86691a05 0x62c70081910966) (w 0x21842e58d2b0c86 0x2e060688c2290c3 0x326a5d8c2311c99 0x1a8c3394bc78fae)) (q (w 0x14ac29a861e97af 0x2f765b58a6697b3 0x1a6634887430d32 0x1a6421b8dd314b1) (w 0x1abc5ee469994ae 0x1a66348869917bb 0x4a5eec69117b9 0x409c191c32309c2)))) (q (q (q (w 0x1a4c52e84c70bb2 0x27ec6ee8dd314be 0x297483c869897ef 0x297c34e86931466) (w 0x1a9c7fc8a5c8d33 0x10dc66b902316d2 0x2fc434c8a670d22 0x2f7452b8bf714b2)) (q (w 0x297c3288b1c8d33 0x1a44352869b14ba 0xc1c1648ec097bb 0x18bc34c85c10e3e) (w 0xb2600686910e86 0x3e441648d6314b5 0x374452f869314ba 0x27ec2ed85d91ba6))) (q (q (w 0x1a44045851f0aa2 0x249c5ee8a570992 0x154479942c99ca2 0x17fc5cb85ca8d33) (w 0x164c6218bdd8be6 0x8e42a24bf18dee 0x169422b896b00e2 0x183c3018f331dda)) (q (w 0x2f4c7d9864914ae 0xad412983750d3a 0x3cca11ccebb14be 0x193432485a30c06) (w 0x8e45328bf793c2 0x26d41298797107e 0x298a11cc77b16d2 0x2fda531c2530fbe)))))) (q (q (q (q (q (w 0x8e25fbc7e904a6 0x304c81282531d5a 0x8e65318a6902de 0x3cdc35181531265) (w 0x2f4c32485810c26 0x8e452e86f70d4e 0x40941298a6314d2 0x1e145b48bf714ca)) (q (w 0x1ddc52742398ef6 0x1f4c75d8a6394be 0x26bc7bd8bb097ef 0x306665e8a129763) (w 0x30763088e631a91 0x2764351845f101d 0x1914129825f0b02 0x8a44ec4c278c92))) (q (q (w 0x184c11c89b517ae 0x29a437b8c270be6 0x40943538375183a 0x2fdc52e877b16d2) (w 0x8e63c28a4f14ca 0x3f225b4c1591279 0x8e43c28c13181a 0x57c5b4423982de)) (q (w 0x8e63e9823896d3 0x20fe304860b107d 0x14825ebcb691019 0x244c4b582450b2a) (w 0x148626a857b0ae6 0x244e1228071195d 0x38945fbc7390d19 0x25ac2ca8912983b)))) (q (q (q (w 0x294452d816d183a 0x297452b86ad0be6 0x1ab429085d91466 0x13247998a5d14ae) (w 0x20fc25c84d1007a 0x39442e68ea90be6 0x408c519823914b6 0x29445eb800d001e)) (q (w 0x60c0c287811866 0x154428f45218f0e 0x244e37b8b4a907f 0x204c4ec862717e1) (w 0x206c2de85eb0f8e 0x2f5c01e8037099e 0x28cc37b895312d6 0x22ac53489130e46))) (q (q (w 0x17cc2e684b92046 0x296c3628a570b26 0x297435f8a650472 0x204e29086910d72) (w 0x3894347cf410d1d 0x96c0c8877f02da 0x34007881317b2 0x25ac5eb803d006e)) (q (w 0x1c8c51986f712a6 0x29644558a691226 0x17cc2e684b92046 0x296c3628a570b26) (w 0x297435f8a650472 0x5b629086910d72 0x1ca42bd8c2317b1 0x254c4b5816d09ea))))) (q (q (q (q (w 0x29644558a690dee 0x348118a330472 0x1afc53286b914ba 0x12e429086c514ae) (w 0x5b65eb85cd099e 0x17ac3b68be30755 0x19f4276867f1036 0x2f5c007816d0bb2)) (q (w 0x172c29086c50d72 0x14862bd8c2282db 0x1dec528885511dd 0x204e753849e8cfb) (w 0x19543ba8a5f06e2 0x33f21b8ca690f92 0x1f241b88a5d1d76 0x3a94534437194d2))) (q (q (w 0x122437a81ac90ab 0x3c042c98233171e 0x2d0476d8a5b13b2 0x29441ba83e90472) (w 0x295c42a8457104a 0x1b4c3688a651466 0x1e0434889fb0d96 0x6b653487c90f0a)) (q (w 0x40e45c7875105d9 0x2d0476d90371f9a 0x6b453487c90f02 0x176c0b083aa8d97) (w 0x1db481c83ff206e 0x1b1c81d86530c36 0x1e2c1f481990db2 0x29a43e487850f02)))) (q (q (q (w 0x1b8a0ccc6cb035a 0x3ccc6e885d909da 0x123454f882f0c12 0x6641f1808f164a) (w 0x1f243c2878113f6 0x29a475281ad14d2 0x23c1b88a58811f 0x165466c8fd8811f)) (q (w 0x58c0b088788333 0x135429841ad8bb6 0xdc62ed85d90276 0x6821ffc00d0271) (w 0x30bc38a448da09e 0x186c298c5c91ca2 0x362432646cb8fc2 0xfa23a8ce530bb2))) (q (q (w 0x298a11cc2390596 0x1e0411c8a330d8e 0x215636c8ec68473 0x193472785730d31) (w 0x1e442ec87850926 0x1a663f687c50f7e 0x22ae7298d470bb1 0x3ac24b5c4930c99)) (q (w 0x3f2234cc6991156 0x1fb434c88ab9d4e 0x1a4c32c4699949e 0x19f254fc6f714d3) (w 0x23bc533467d88fe 0x2d2c0ec8fb09697 0x20dc52d41d994ce 0x7645c7cfc90d32)))))))) (q (q (q (q (q (q (q (w 0x3ec44774bd794ce 0x2f5e5338bd717c7 0x2fc651983e311dd 0x1f1233ec67d14cd) (w 0x176260eca670faa 0x30741a987811baa 0x299c0ec8bd70faa 0xdc21a9ca670922)) (q (w 0x1246359837180e6 0x124452b87d51155 0x299433e898f045e 0x76434c8a5b17ae) (w 0x22ac52b467d94ce 0x29943ea867d0b26 0x76434c8a5b17ae 0x19f65338be314ce))) (q (q (w 0x8740e681d30b95 0x1f14253842f06ba 0x19f44ec84770496 0xd4c53387d513f6) (w 0x5ca0e6ca6717e2 0x176c52e813b0626 0x23c6348a570da2 0x4ec5b943138f02)) (q (w 0xc4e64b831286a7 0x1e44729850d1b65 0x1e5c2e680bb0bb2 0xc4a1aec781011e) (w 0x1f541a9835d020a 0x8dc04785ff0ba6 0x26d45a583e5131e 0x299c34c8a5b039a)))) (q (q (q (w 0x7345c78a64839b 0x7645338b4b1f62 0x7663f5903c839b 0x2aba189c5930921) (w 0xdb43a74353820a 0x6dc5cb435d8d66 0x19f607b85da8923 0x17ac2ed80ff0ed9)) (q (w 0x1a66328867d0b96 0x3eb4455c70b17a9 0x276664b863e936b 0x2f6a557c773149d) (w 0x2dce0358b4b80ce 0x13d25c7cd6f0c7d 0x17625b2cb6510e6 0x1f647394b978e52))) (q (q (w 0x2f8e2b985d897af 0x14225f8c0c10431 0xefe0398fc7077e 0x2e5a60ec6f71e6d) (w 0x14d47894b978aa2 0x1f3c4128d8c9847 0x2abe5578a66984f 0x38a20d7c5b7035d)) (q (w 0x1adc4494c438e66 0x30563e58c149127 0x315e32886bd1e05 0x34723c7c7e50f1d) (w 0x5b45314c65825a 0x5b65b4812d14ce 0x5b2531c6231745 0x5b62ed8a4f0ee6))))) (q (q (q (q (w 0x394c2ed80f70969 0x6ac6d44b698bb2 0x31de3f789e08357 0xffa64bc60b198d) (w 0x3e42f843ff802a 0x182c7cf40f98b92 0x2d2e5a58cb6996b 0x7a265ec2411da9)) (q (w 0x7a61c28d91085e 0x3c921c2c7910771 0x38dc793848b08c2 0xd6c61e4cbf8486) (w 0x331e3c587c31d6a 0x33667288b690b95 0x27ee4fd8ceb8be6 0x331a677c58306dd))) (q (q (w 0x1f4c11c4cfd8f96 0x2cd463442399b5a 0x1b6452e8a6510d6 0x90c52b83e90da6) (w 0x2cd6528808f131e 0x38c432880ff1b91 0xb2452e8a5f127a 0x12e427f86a50d36)) (q (w 0x2f840b981050b9a 0x245c4878a331912 0x299463485930626 0x5b44c787810d2e) (w 0x13fa164c13b13f6 0x32245f0817306a6 0x31a42c98917121e 0x2cd43c287d114ca)))) (q (q (q (w 0x296c12182c90d22 0x294426a813b0472 0x7342ec8e530bb6 0x27ec0b6898f14ce) (w 0x3154499416d94ae 0x73637b86a50e92 0x8e652683e71355 0xbac345850f1529)) (q (w 0xb2632886d105ca 0xd4e1fb832708d9 0x27021fbc6b50ef9 0x11b652c899b021e) (w 0x13d249ed0171335 0x50c5ed47058e0a 0x48c1e5498f827a 0x19c458e84b293f7))) (q (q (w 0x245614689149467 0xfda519ca33054e 0x294603986b51cea 0x368a004c0091451) (w 0x1dc458941e183c2 0x296633483ca9453 0x3b3252dc7711589 0x8b44d64a5d854a)) (q (w 0x1ce4206801894bf 0x299669e8d52881b 0x169606385a501cd 0x299e4bc823113cd) (w 0x1c6459acfad0cd9 0x3416073827299ff 0x17342e4860b07fd 0x2cd47678a949a27)))))) (q (q (q (q (q (w 0x347635c86511f5a 0x13ac26285191c3d 0x146632886b91a52 0x348e08e812d0a65) (w 0x34c6301860f1e8d 0x284a4a7c41b129d 0x2d441544d4f86e6 0x2454360851a96a3)) (q (w 0x2e8a6a9c4b50966 0x12143d2833d0a86 0x150e4518e3f0916 0x1e963b387931dd1) (w 0xa32451c6b91679 0xf3415383c7074e 0x2d0e5a18b24967b 0x18e431e85f51899))) (q (q (w 0x162c5d14b5f96be 0x180c3078a54989b 0x36060d2821c9adf 0x226c7d0450011) (w 0x35ec00444298852 0x36a630890469af7 0x41226d7c6bd2001 0x9ec5a44db18fb6)) (q (w 0x6ae1d481aa84f7 0x30ea5a4c30b1df9 0x1b547f84c3b8fbe 0x37561348ef49b8b) (w 0x15c26e2cdc520dd 0x4bc3a6453d8a7a 0x189626b86248ae3 0x7a20e0c6a10381)))) (q (q (q (w 0x8bc7fa41e984c2 0x30662108c188e9b 0x33320ccc2410331 0x9144474ccd8d5e) (w 0x276113809c911f 0x149a113c6ad0cad 0x38842a145279c42 0x195e16586e68a87)) (q (w 0xec227832d03d9 0x205c19a844e8077 0xcd63748950865b 0x39ca227c4c51155) (w 0x3a2373c7d70f22 0x1aac52640e9883e 0xd3434446ab95f6 0x19721a6c76718f6))) (q (q (w 0x2932374c1a70346 0x34da40bcad50d6a 0x1f5c5e94951860e 0x34de3b88b1697a7) (w 0x19826ffc5e50f3d 0x4dc2e646618dee 0x181c7644e1989a2 0x38761ef8dac8c0f)) (q (w 0x1f8c5db4a5794ae 0x389609085ca9c43 0x13da16ac2d50c99 0x191472985d90b52) (w 0xfbc6bf45a98a56 0x14fc28243ef8486 0x91c7ef45058a0e 0x3936759808e8a7f))))) (q (q (q (q (w 0x3cf42b985d91005 0x200a727c5510c06 0x19240c18e5f8bb6 0x2d9e5b38a831c9e) (w 0x3b1a727c2e50a39 0x1b741f446d78dae 0x5bc23f8eb11b5a 0x134c2e64e63875a)) (q (w 0x83c0b2800f01ee 0x395c3e2852b0ea2 0x176c2ec8e531a8e 0x1b1c369816f0fa6) (w 0xeb46d683e91d62 0x193272bc47f02de 0x176c3c2818316ce 0x395a5b3c9ab0fa6))) (q (q (w 0x2f8c3264e579cc6 0x1f145f1896a9cc7 0x180c1918d471e7a 0x394c3c087850c1e) (w 0x395c54d8cd90bb2 0x114a4b5c7d31462 0xf2c1078e57a06e 0x2f8c3b487930c9a)) (q (w 0x3cf43df87c50cd2 0x183c3018d471756 0x176c7298931005e 0x1f4c5188cd90bb2) (w 0x25ac758808f1aca 0x3452047c80316ce 0x2a9468e49318d5a 0x2dfa4b5c6b90ca2)))) (q (q (q (w 0x1f4c0d74b6786ea 0x23e0478a82835f 0xb6a68ac6031c85 0x13d46734e758e0a) (w 0x2260448afe9d43 0x63a2a2c3730a89 0x260c1278c531e32 0x3314643806300e2)) (q (w 0x63e1ef83ad1c9a 0x2f9257fc7910f85 0x17cc6f84ec18db2 0x1f1c1bc872316ae) (w 0x27cc127820f1306 0x6444fa813b120a 0x164c34d8f71031a 0x2c545cf8ad5106a))) (q (q (w 0x2a6c582823d1d82 0x23c57881f91cfa 0x419241ac3db13a2 0x34da482c5fd1182) (w 0x2dd47594ec1906a 0x3b1e3b8847f162e 0x391a64dc7d91935 0x26c45c34ec9874e)) (q (w 0x238457284e70ca2 0x1aac40b869f160a 0x37e234fca4d0d22 0x56448446ab845e) (w 0x1a7c3be481782be 0x2c642058895162e 0x2cbc58a88b7127e 0x117c22a83d306ea))))))) (q (q (q (q (q (q (w 0x6dc7608a4d0452 0x335c68f8570912b 0xad45828d370ae3 0x3c644f9813b112a) (w 0x205c5728ec1149a 0x34da44aca83036e 0x205c572889507be 0x23863b98b16912b)) (q (w 0x2d5a49fca8307be 0x23c4704d378c06 0x23e2766caf11506 0x62c0c8855f102e) (w 0x2a0a2afc93f025e 0x22247ccb050eee 0x4bc0c68e850402 0x8062ed8ae48113))) (q (q (w 0x1ca249fce5f1505 0x3c4c2ec80e70132 0x2f6422980d1064e 0x76c1d2827312a2) (w 0x10c01e8e590792 0x57c40b84c90aae 0x18bc0978b571a56 0x24fc0c081831d9a)) (q (w 0xdcc22a40998abe 0x2c1412d82b51306 0x34ec44a857113a2 0x117c3b98b170132) (w 0x27cc111812f1536 0x157c49f81830276 0x2c5a0c0ca4d1506 0x3acc57d86ad171e)))) (q (q (q (w 0x26242688ad51b2a 0x34ac40b85f30992 0x9947638ae516ae 0x88c7668a4d0302) (w 0x40420c0c55f127e 0x132472c84d11ada 0x4bc695815f102e 0x24fc0c182231006)) (q (w 0x7e454d845f0abe 0x27cc766862f0302 0x36546f143279506 0x20d412d8b9f15aa) (w 0x2645828ae50c4e 0x7e41938b171cfa 0x24fc09d81830302 0x3b34317812f13e6))) (q (q (w 0x2fa04cc55f0446 0x28e41b180d51042 0x136c48b88c1104e 0x18941b981c90c7a) (w 0x241449d40bf80e2 0x1acc3918eb91be2 0x188466289f50f8e 0x2b546ca8625017e)) (q (w 0xdcc4e88ac1161e 0x3acc5a289831536 0x93c0f782231d9a 0x83c78c81830276) (w 0x2b947608a4d1506 0x944123812f02ba 0x2a0c470855f0132 0xad426c818e817f))))) (q (q (q (q (w 0x2c5c6328571160a 0x6340448ad50ee2 0x94454d80bf1d9a 0x91c0978ec1149a) (w 0x21d2044c55f0132 0x2e3c31e85e50bfa 0x3563be894916f2 0x16442c48d331745)) (q (w 0x28e41b1845d01aa 0x252c4a488c116f2 0x2f2c3be841d081e 0x2241ef8b170d3e) (w 0x88c7668ac1161e 0x3b04526837313a2 0x94454d8247025e 0x157c04c824f1306))) (q (q (w 0x22605f82011506 0x392204cc1590bb5 0xa0c3d140bf8c36 0x1bdc1e383c90816) (w 0x5cc82f817881ab 0x60e6cb887a8303 0x284a0c7c5b517a5 0x99460341c986f2)) (q (w 0x8062758ce483f3 0x365a193c6c51c65 0x17421bcc6f70b8a 0x1ffc54a44d9899e) (w 0x3ca415782831802 0x1cc5f08c4505ae 0x157e3638eb089b7 0x3f221c4c3950711)))) (q (q (q (w 0x22244e443959ba6 0x1dfc6d945898a6a 0xe561ca8a4e8b23 0x5b2312cb690341) (w 0x3920b6c77b072a 0x5b440643958ab6 0x8f421080b882db 0x10842ff8b7a8173)) (q (w 0x34a4673469f847a 0x154c5a84729961a 0x387c62085690662 0x3fac5b24331952a) (w 0x1c163828ce68ad3 0x1c8c75c84db1269 0x1acc1ba85931c62 0x39e4474900c89b7))) (q (q (w 0x1ffe2ff8e548f47 0x1c8c089480d8b26 0x20860928fe8902f 0x1ff2413c5430c7d) (w 0x5247c647fd88ba 0xe1629a8384906b 0x19e20b6c16d155d 0x69471a46798af6)) (q (w 0x16d436d487583c6 0x10f621e816c8db7 0x312a43dc1231bed 0x1adc70848958aea) (w 0x189c44348e18ca2 0x1f8c5e74887845e 0x3f4437e85b08fc7 0x10bc0f48f548b63)))))) (q (q (q (q (q (w 0x23f41fc810283d3 0x85c06280c1062e 0xff418b42179436 0x58c0b088fc87f3) (w 0x92410b903f15b2 0x73c0ee80a50152 0x7760548a1b1e96 0x12fa06ec0dd0afd)) (q (w 0x74630581d10d2a 0x1cfc1af80e10afd 0x64109805d00b6 0x3140e886f911fa) (w 0x2ac05281dd0492 0x15c06e40e1834e 0x1842b980ea81bb 0xd541ad834f01ba))) (q (q (w 0x69c00c80e1043e 0x74437c81e711fa 0x77405280ab0492 0x182c60240dd818a) (w 0x6947a5821c81c3 0x2a450d80dd062e 0x77407084bf018e 0x2b6206ec0ab0492)) (q (w 0x92410e40e1a07e 0x48447e80c10396 0x286c7a580a501ba 0x372c21740dd8152) (w 0x12fa0d3c249039e 0x4840f286190dfa 0x68c06e8249018e 0x3760d182490432)))) (q (q (q (w 0x72e1218c611afd 0x2b620e7c473085d 0x58407041d18ef2 0x11bc6c040dd81ba) (w 0x2452070cd910722 0x7766a48f1f023a 0x248a0f3c60f09b1 0x27d40b6421382be)) (q (w 0xd6e759816c842f 0x46e707811b1229 0x2c021fec77714fd 0x2b443ea83fd1d4e) (w 0x4cc090891488e7 0x23a60998b448d2b 0x228a341c6830f35 0x18cc538479b8e5a))) (q (q (w 0x11cc3f5884d0c67 0x3f623987eb01fa 0x2eb2239c1610bb5 0x3ab20d4c7910352) (w 0x1dcc58948fd84c6 0x183c5cc490581fa 0x14524c1c12f127f 0x39642e649c989ca)) (q (w 0x286e4828a7e93eb 0xfc251cc55d0e41 0x138c57a43f18ee2 0x173c81981b4949f) (w 0x101e0f585ef080e 0x31722f7c0891355 0x3af42c985cb0be6 0x90c8348e4714e2))))) (q (q (q (q (w 0x3ac468087bb14ea 0x2a0c53f86f50836 0xa6c7b28f430cde 0x3aec35c86510616) (w 0x29ac1ee816d1fae 0x2a52557cd1f07c6 0x2b0635c86511eea 0xffc02c81d512d9)) (q (w 0x29c408284f51f32 0x157428f85d119b2 0x27fc335871f0aa6 0x5b4541841b14fe) (w 0x23942f985f083ab 0x2cd42638a71112e 0xb9c60081d50cda 0x106c56082dd05d6))) (q (q (w 0x3ba453a8a830486 0x3ac45b58feb0f4a 0xf9c4ff86b90ca2 0x29ac1ee816d1fae) (w 0x29fc5578d1f07c6 0x2b020eacebb0fa2 0x15744b542e78552 0x364c38f852b0a5e)) (q (w 0x1e9667f8f3a89eb 0x131c1d580150e09 0x1e942978c411b92 0x1ef43dd86510616) (w 0x75475d8feb09ea 0x29d435c86511c26 0x19ba27acebb0fa2 0x184c094832d0076)))) (q (q (q (w 0xfa4535800304be 0x13d431787e90fda 0x347c75d86b90ca2 0x131c61c403b83aa) (w 0x12a196cd1f1f9e 0xeb46098ebb09b6 0x28d468f83d914d6 0x29fc1968a7103aa)) (q (w 0xee75d87d10076 0x12e27989b11245 0x3cec7d68d511a39 0x12c388892b0d32) (w 0x75632886b903aa 0x19440ea89271639 0x2d646a241d58d72 0x75401d44f58906))) (q (q (w 0x361a01dc6b916d6 0x1c8c2c986b31c46 0x75635c86511c26 0x387a382cc2b0039) (w 0x2a9462884d10aba 0x2b523d2c6b90ca2 0x7523deca4d09b6 0x2b5a0eac8d7126e)) (q (w 0x2bc221bc4370fbe 0x2dc46a24897811e 0x1e563ca8e4692d7 0x26c67b686f90519) (w 0x27fe20d8243154d 0x361a20bc7d5082d 0x12f408882f711a6 0x18c217bc6a500d6))))))))) (q (q (q (q (q (q (q (q (w 0x276c4b68b0d00b2 0x1d347cc87230d1a 0x734295854f057e 0x134c2ad828d020a) (w 0x13ec2e48e510b96 0x2e44db8e250b26 0x17cc66c8a7314ee 0x24541841b13fe)) (q (w 0xf740b6841714d6 0x1b1c5f289911cfa 0x29d453f803b14ee 0x26da0e6c6c716d6) (w 0x12f6082810f176a 0x166428e809112d9 0x1d344ed455b8b02 0x172c80e81050dfa))) (q (q (w 0x1fc346851d0a36 0x39a4712828d057e 0x31742f985ff136e 0x341c62e455b8ab6) (w 0x1e4407c85f30b8e 0xedc14888fe8b8f 0x43c6448cad02e6 0x31744db895b1b2e)) (q (w 0x172c2f9860b1e9a 0x29ec00285e30b8e 0x106c53b86f70486 0x130c41f85c88523) (w 0x3832148c2911e76 0x2442e4896d0be6 0x1bdc12182910a1e 0x13ac271841b14ee)))) (q (q (q (w 0x106c6e98a730ab6 0x29c47fd8a830dee 0xf74121816d039a 0x29d45f28e7d1322) (w 0xec53b86c70012 0x157c20b8a6b14fe 0x3894728828c839b 0x1446558a750c26)) (q (w 0x355c4db8863008e 0x32b46418c6f13ee 0x196c490891f10e2 0x1a9c53d816d0516) (w 0x14651a80730dee 0x102c25c859b1a21 0x93409a8e090ba2 0x236455589b713b6))) (q (q (w 0x1bdc35388c11912 0xdd403984fb14ee 0x12544db424d946a 0x174408281351aaa) (w 0x93449086590972 0x29dc37b87970d4e 0x29ca126ca3506ea 0x26da126c24d19b2)) (q (w 0x9342f986130dde 0x93653b86f7146a 0x210449a8be1077d 0x164c05c82271e6e) (w 0x1bdc353800b0486 0x29d2148c3ad00e6 0xf645358291049a 0x28d453b800500a2))))) (q (q (q (q (w 0x34445ac88d880a3 0x2ad21dbcd55136e 0x1421dfc3771aea 0x29fc0e680090cee) (w 0x389414640518076 0x2514435450f9cd2 0x28d4353850f0be6 0x156e01d8a770dee)) (q (w 0x2f6c656810912b9 0x1d3c4b38c8d1242 0x146c2c080690972 0x13ac03c820110c6) (w 0x21a4499855b008e 0x104c220896d136e 0xa2c5438d4b084a 0x1a9c53d80050cee))) (q (q (w 0xec53b86f7146a 0x2ca40a844418d8a 0x146c2c084b91e6e 0x352c4b680790402) (w 0x3cea0a8c4eb0d4e 0x1dac73885cb0c16 0x5442ad459b97fa 0x4d42cd83cb0506)) (q (w 0x90c6c1840b1aaa 0x11040b68fb114d6 0x1bdc3cb81cd146a 0x1b1401d8a7714fe) (w 0xeda0a8c05114e2 0x29ac1f48375005e 0x3a9c0a88a750fda 0x29dc3cb805114e2)))) (q (q (q (w 0x73451a8a7f0076 0x2db4541405182de 0x1f7c462415180a2 0x26da1dbc00b14ea) (w 0x12f43658a7510be 0xedc0b683e91446 0x544538849f00e6 0xec53b81cd146a)) (q (w 0x1460288a8302de 0x392c5418b6d093d 0x73451a8a7f14d6 0xa320a8c03b14ee) (w 0x57c0c2851b0992 0x1b145c384e70146 0x6165b58a828147 0x248c0ee88f514e9))) (q (q (w 0x2a0c76d89b706ea 0x29dc53f8a6b1c96 0x18247558818876f 0x172c75185cd0883) (w 0x29cc05183b702fe 0x29ac7258a8302a2 0x1444c88c1307ca 0x28d453f803b14ee)) (q (w 0x188459c4051839a 0x54675589d48147 0x23bc5418c1d14d5 0x24aa1dbc6a71542) (w 0x18d22adc1a1023a 0xec491855b155a 0x10840a9459b99ae 0x26dc53589330dee)))))) (q (q (q (q (q (w 0x54447783b71b4e 0x39442ec85f30cfe 0x29dc2cd815f0ab6 0x164c0e68a350076) (w 0x335c5388a7f14ea 0x25b20a8c0510f0e 0x3e1c4a98191049e 0x17340d084b918ca)) (q (w 0x23bc535415394e2 0x1bdc0a98b9d1c96 0x544539849f1506 0x73451a803b14ee) (w 0x5460288cd714fe 0x29ac725829102d9 0x23bc51a8a77000a 0x29c424f8a8302a7))) (q (q (w 0x156e79a85d8876f 0x166e435895517c2 0x5444c8815314e1 0x29fc0288cd714ea) (w 0x5e20a9c03b039a 0x89c0b68841097a 0x1f8453582430016 0x1e141db81531506)) (q (w 0x1cc53f803b14ee 0x5444c881cd146a 0x29d40288cd714e2 0x10541b28ba282a3) (w 0x330425d84d7084e 0x32bc1688c5d0146 0x164c35385ff046e 0x932051c6f700e6)))) (q (q (q (w 0x5b466b8a710012 0x1e143f68a6b1c96 0x2a0c0e68a3514fe 0x29dc02881511b4a) (w 0x2e7443041538076 0x392c0b681531322 0x1e1c54187ed14d6 0x1440a88da50f0a)) (q (w 0xec53b8a7f146a 0x218201dc1cd0012 0x107c43e4051825e 0x54e3628eb082a3) (w 0x7364e28e4b1371 0x177a126c3750929 0x2e44d943b789da 0x109e2c98370882b))) (q (q (w 0x221a24ac00b02d9 0x33e40ba4147828e 0x12f603984bb8516 0x1c5450e8efb080d) (w 0x1f84221861b1d0e 0x4145458ae508da 0x91e12389c088db 0x135e5458e4b15c9)) (q (w 0x27141ba85930d3d 0x1bba2e3ca8f1592 0x26ec14845e38bfe 0xa4637b85e3137e) (w 0x2664318c0b91309 0x28c4dc46358522 0x264c5428a891526 0x3162051c5c70c6a))))) (q (q (q (q (w 0x171e10089390992 0xea31ac08305e9 0x27547284659909a 0x1cbc276868c8d97) (w 0xec3e886588e2b 0x19661d389fa8077 0x3c1c2e8813707d1 0x1d3608a816c8e5f)) (q (w 0xea41fc06d1165 0x1fac426485f8ef2 0x257474c8f5290c3 0x3aac40d48638516) (w 0x23165f387a0910f 0x2fa247ac98902d9 0x1cc0f048ff8836 0x6820f0c2350842))) (q (q (w 0x275426c49458d96 0x8340f544d98026 0x2ce30c80b303da 0x8362ff84210395) (w 0x146c346901d0a39 0x259e42f899a92bb 0x4145998c0b0b95 0x8cc2428c671172)) (q (w 0x6b44c3845f0836 0x3aac01d89850d96 0x257c1b086349313 0x256c46081c90916) (w 0x1a044cf86f71e9a 0x6b42ec8daf124e 0x17fc11e8b07130e 0x23401d899b1312)))) (q (q (q (w 0xf8c5b582390836 0x1b1c1f38889134e 0x1dec5c483dd02da 0x267211cc85f0596) (w 0x1b1c1f382391d62 0x57c48a42399cfa 0x94619899c8c6b 0x269c7578aec804b)) (q (w 0x1bdc6bb89728d03 0x23f44c249278516 0x8e44c68927084a 0x1fb43c283d902da) (w 0x262621289fc924f 0x1a447578927133d 0x23cc4ce49278d72 0x9435f8681124e))) (q (q (w 0x1ae45118da48d03 0x274c4ce8fd3004a 0xfa2012c681112e 0x35246d28ebb1c2e) (w 0x368a340c7df1fa6 0x269c37b822318fa 0x26ee22f8986924f 0x261421089270c91)) (q (w 0x267c725816d026a 0x8e44c68c0d134e 0x88c74b49278b96 0x108460c867312be) (w 0x184c30789851cfe 0xdd449385f30c06 0x267c37b8239131a 0x53c3e98c0d134e))))))) (q (q (q (q (q (q (w 0x8e44c986811356 0x1f14391810a924f 0x94493899c8217 0x1f4c16a8dbe924f) (w 0x27ee39c87c493a7 0x2a2481280711311 0x3a9444b8ea70f0a 0x1f4c75d8a8f0d4e)) (q (w 0x25bc4448a9706ee 0x28dc4e982671eb2 0x26263e989fb15fe 0x274e0e48f7b135d) (w 0x27a44eb810b13dd 0x3d1c72584be8217 0x42c12982d518f2 0x5b475288970836))) (q (q (w 0x27ec4c4845f1d66 0x1f4c57f88891d76 0x225a085c4570076 0x2b9c0b68e4b1b1a) (w 0x222475d8eb315da 0x2a3422b82539482 0x8e401289270216 0x3a840948bb2897f)) (q (w 0x208406747298e52 0x5740d6821f001a 0x1ca408c8e8a819f 0x38b208cc6510d72) (w 0x46428c815b0a7e 0xc5e280cf0e52 0x1ae468f8feb1146 0x106c5438ae70ca2)))) (q (q (q (w 0x225c4f38a41151a 0xe3e88aed0f92 0x33e49c83a70235 0xd2412789d312f1) (w 0xe9473a411993ce 0xabc59087690ed6 0xb5c067815d1416 0x21c4700818b0322)) (q (w 0x26bc4e1893b024e 0x2bb41ba807113a6 0x46e5638ae71482 0x33e6298de7019d) (w 0x46408dc11b12f2 0x335c3488ae7158e 0x5b41ef86851a3e 0x1f4444b8aed0006))) (q (q (w 0x117c4f384bf0f92 0xec22b810b151a 0x249c012808d0472 0x2e9c70089388007) (w 0x270c20581271642 0x25e42cb89d3101e 0xdd408d8f4b019e 0x392c0b686a70dee)) (q (w 0x2b1c5208aed15ce 0x25e46298570819f 0x2b1c06789e71762 0x2b9c725816d19ae) (w 0x2bb455088971a3e 0x3152067ca411112 0x25e412d89c30842 0x4642448bb11172))))) (q (q (q (q (w 0x335c56380cf0446 0x2a8457388970dee 0x222457683751a3e 0x40dc6c640cf9482) (w 0x7bc5b3840b1efa 0x2b9c72588970f92 0x38b2085ca8d15da 0x270c30682ed0e72)) (q (w 0x2dfc2058419105e 0x279c1298cf51d6a 0x225c3c587c90216 0x2bb41ba8ae71c96) (w 0xf7c0b68a411112 0x1d2a085ca8d019e 0x19bc56386f50d66 0xec456b82830142))) (q (q (w 0x22f45dd89370ef2 0x225c241841b1172 0x1ae44518b6b0e46 0xf7c0b6810b0ca2) (w 0x22245768375019e 0x23401d8a41151a 0x8e40128003124e 0x1b1435c849e819f)) (q (w 0x99c69e84808217 0x61c6a441198446 0x184480c864e8237 0x3aec6d28fd30236) (w 0x1a3a0adc7df0237 0x31e20c5c7390ae6 0x193416a8be30052 0x4643e9877915c2)))) (q (q (q (w 0x2bdc4b98bbb1172 0x56c44b88890836 0x249c067803b0006 0x46606787d31d76) (w 0x33c08c8c0d1491 0x18d42ed41198472 0x1a140288eb2849f 0x4640b683df00a3)) (q (w 0x940468927019e 0x3a5c69886488233 0x13d44248c2d0446 0x3aec52186f70836) (w 0x94e3e98eb302da 0x17cc3bc8cd915b1 0x2a1c45c8b330f3e 0x5b420d82531206))) (q (q (w 0x4643e98ebb1d66 0x23401d815b112e 0x33c11c8003004a 0x2f8c0094003924e) (w 0x3d64303864d05aa 0x32b44b984251372 0x1a9c145865b1242 0x2a5c1278a8f0dee)) (q (w 0x1f4c44480991d76 0x28dc01d87791516 0x249c06782390006 0x40940284119804a) (w 0x33c046811902da 0x1460128003124e 0x14454d8b530235 0x9449380cf0006)))))) (q (q (q (q (q (w 0x185c7558dbe8007 0x248c25940258c12 0x1724728817f023a 0x42c54580250b96) (w 0x23411c87810f0a 0x84c25940259536 0x172c2e48e51023a 0x1dec5ba802480a3)) (q (w 0x33e4fa816c804b 0x194436286850661 0x142118a088217 0x3fac263810a8233) (w 0x46e515803a8217 0x3f020adc30b0755 0x310475086850e32 0x1ae47f58e1f152a))) (q (q (w 0x4a42e6417f8ca2 0x28dc54384251372 0x202462042538472 0x2a3c32886b91c3e) (w 0x943cb902504a6 0x94c0b64267952e 0x99c68f8a8f1a56 0x221a129c025152e)) (q (w 0x109402889b90c16 0x13ec4318a87020a 0x99e5478a370d66 0x3442de8d050321) (w 0x25441d0800d007a 0x155c755894518ca 0x4bc38e85711682 0xc317823900a2)))) (q (q (q (w 0xbb63428d1f011a 0x8e468f826702da 0x2a5c0128797011a 0x13ec12984b90236) (w 0x93e04c824e8663 0x409413383498f4a 0x1e5c04682390662 0x12e408d8a97004a)) (q (w 0x374c544402584a6 0x96444811b004a 0x46e3cf85f300a1 0x172a012c8f30049) (w 0x94e2f985ff20ae 0x99e01288f11325 0x3aac4a286cb16d1 0x217c4cd84fb1316))) (q (q (w 0x2a1c2128985004a 0x26344d3826702da 0x99e32a8239004a 0x21944178eab1cc1) (w 0x217c4cd898b013e 0x99c01289931356 0x1ae474a8992813f 0x27e012809f133e)) (q (w 0x27a0dac1b503d9 0x27e012899310c2 0x9404f8ea71331 0x9601289930faa) (w 0xabc1e5828319a5 0x39c439c868d0ed6 0x138c6a1409f89c6 0x37606e891484cf))))) (q (q (q (q (w 0x1032198c80702d9 0x1d4c173815b82b6 0x8e433786850f02 0xc71886b90ca2) (w 0x3e246e443a1802a 0x2ef454a440d8e76 0x120e6948d388903 0x259a25fc8671a01)) (q (w 0x217c56c86b90d0a 0xe8483683948a33 0xa0c39c80c1152a 0x1d041d8822312ee) (w 0x24ec4608cad1b46 0x219c089800d1a52 0x259c3cb862f158a 0x38c439186b90ca2))) (q (q (w 0x5b420d800315b2 0x9457083750a32 0x42c11c885f147e 0x2b6411c89670f2e) (w 0x13d2060c85f13ca 0x1554141866f0dea 0x3041ba845f0466 0x14640b68ef915c2)) (q (w 0x28fc56c86510d72 0xc11c803b10be 0x34643a740c1804a 0x22f41ef893719ae) (w 0x1a9c37b848902da 0x3044b383751c96 0xec22f8239147e 0xe5600180250466)))) (q (q (q (w 0x15521d0c6bf0d09 0xe840b684f58516 0x117c119839515c2 0x28fc06089670006) (w 0xe5601d80250472 0x5b21d0c8370005 0x108412345198d0a 0x24cc6328d710322)) (q (w 0x164c79b8571025e 0x5b41ef8cd7158a 0x2b8472586a70dee 0x28fc1ca89e50742) (w 0x259c01280030472 0x4bc0b640c18182 0xec3bc80c0848f 0x314c700814a8183))) (q (q (w 0x49e1ef8ca5024e 0x41b4127800d1701 0x38c40508feb0e76 0x392c4f486510d72) (w 0x26b44b1812702da 0x8e44c389ef13ae 0x8f411180c10c5e 0x6b2093c003004a)) (q (w 0x304012847f011a 0xfc54a81cc872b 0x20840c489b30082 0x88c23f82390102) (w 0x1060018025047a 0x62401b80351529 0x2ac4725812512f6 0x5741ca804112d2)))))))) (q (q (q (q (q (q (w 0x91411180c10472 0x267a01ac0250006 0xfa472580419a3e 0x11fc0b68035131a) (w 0x6b201ac0250472 0x9423f808d0f4a 0x302092c0c10f2e 0xc3449941cd9ba6)) (q (w 0x164c1cacf3704a6 0x14fe37b86a71332 0x8e44c68125133e 0xd40e680250006) (w 0xf7c68d81ac8aaf 0x23401a855702ba 0x88c060802508fe 0x57441081ac806b))) (q (q (w 0xd44d389cd12fe 0x88c11e8245024e 0x9423f808d0006 0x2d0406040358182) (w 0x1c8c08989e2824f 0x22f471880a1126e 0x106c7258da313d2 0x275c1ba80c10006)) (q (w 0x34aa050c0250472 0x44e1ef8cd705da 0x49c4f780a102da 0x3043cb802508fe) (w 0x1bdc1ca40a1806a 0x267a093c6b30b26 0xc0128127024a 0x269c4c381cd1332)))) (q (q (q (w 0x49611c80a1131a 0x22f47188937102d 0x106c7258da3133e 0x7344cc812502da) (w 0x2844c689a706ea 0x940018239006a 0xdd45bf8040806b 0x11fc11c898d07d2)) (q (w 0x46c012816d0836 0x106c24288b91666 0x30423f808d02da 0xd4119803b08be) (w 0x94a020c003004a 0x11fc04685f300a2 0x28600180250182 0x9423f81130181))) (q (q (w 0x46e02081138f2e 0x1bdc35383791e6d 0x37241d3814a824b 0x38c475d87a50096) (w 0x4944cf86510d72 0x24dc71f8a1110fa 0x22e445e82b11666 0x26341ba848908aa)) (q (w 0x8e4002811b1346 0xec22f80c10f2e 0x28400180250466 0x2632050c0350082) (w 0xc01281130a7e 0x28409d8b870082 0x2402020c2390182 0x267c4cc8e310e46))))) (q (q (q (q (w 0x2e1c020811b131a 0x30411c80a10276 0xd4119803b08be 0xd22020c003004a) (w 0x30402089a70f2e 0x13d4089816c8143 0x269c52480a115ee 0xd422f82330082)) (q (w 0x94001803b0472 0x394c2c840359112 0x1e2c75380418bb2 0x2bec6618aa116d6) (w 0x2dac1a440a1806a 0x28644480a10d72 0xb9c266801502b5 0x42c3d2817f097e))) (q (q (w 0x194411c868516d6 0x1e6c0018e310d72 0x2b6466188128183 0x8e405080c115f6) (w 0x1e5473f40a1806a 0x10d418b882f074a 0x2f0c39d83e91782 0x194435c8e311fd6)) (q (w 0x8e4050899f1356 0x9423f808d0006 0xd440140a1806a 0x3aac4a240c18076) (w 0x274409486550217 0x5b44448b15022a 0xd40508a4d0112 0x3040018239004a)))) (q (q (q (w 0x14475184408183 0x9423f808d0b9a 0x14606080a10caa 0x4b408e82131229) (w 0x1460608fed00a2 0x28fc570874d1381 0x195424f8129025e 0x28401280030472)) (q (w 0x23602880c11fda 0x172c08a861b1381 0xd401280031c9a 0x2b8411c8a3f0142) (w 0x23424f87c91fda 0x195411c80c100a2 0x1e2c02040518142 0x127c4cd8aa116d6))) (q (q (w 0xd411c80511356 0x2db4020c0a10caa 0x12e471d8c5a80a3 0x1ce434685cd055e) (w 0x2c6c5fe8f3d09c6 0x1a9c08a89d10252 0x5b414583a1162a 0x1444d58a4d0112)) (q (w 0xd401280030472 0xe02086c50142 0x96062847b0439 0x940f180a90811) (w 0x1060a688c2806b 0x1462e684291755 0x2d72046c4290969 0x2860018cd110be)))))) (q (q (q (q (w 0x2bb4060c6f70ddd 0x2b9c089c9c31112 0x28444b8a8d1482 0x23400e86090c16) (w 0x13ac02884c3098e 0x334400184e309ce 0x17cc362878707b2 0x44c44b4051968e)) (q (w 0x17cc00186090c16 0x2f643cb8b6e8143 0x7427d86770ef6 0x29042638ae70142) (w 0x1e1c1ec8a8d19a2 0x44e6a884c30d8a 0x1a9c04f840b0ce5 0x222457683750dee))) (q (q (w 0x1e1c1ec8a8d0246 0x225c6688a410d8a 0x27e6a884c715ce 0x8fc4f3826712f1) (w 0x44c30d809f045a 0x28400e85f30006 0x334452084c715ce 0x1b143c383d9151a)) (q (w 0x2b5a04fcd510986 0x44e09d814d170e 0x46e0058dd3147d 0x35442638cd10006) (w 0x27e01d809f0ef2 0x3344001832d0235 0x4960b6811b90be 0x18642e385a11c59)))) (q (q (w 0x270c4bc81351636 0x1152093c235047e 0xabc0a6812f9966 0x1a1c3468ad70ece) (w 0x167c2ba8dd31a7a 0xec2a880190b42 0x56e52086c50006 0x130c02a8bf70031)) (q (w 0x1b140ad85150a3a 0xcb4573415b951a 0x24e4093815b0142 0x27c0928a8d1482) (w 0x33440018b4700a2 0x5b4362878707b2 0x5182a6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16711999512),(2,67),(3,19647332235236435579551764),(4,1966243),(5,8412530502476195242009),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,1261025489527685125),(18,788217906391629969),(20,140752589643936),(21,10773348923201055662093),(23,15100977309),(24,7674638256168252850309),(26,3813541188748134716016328107524241),(28,66800826099900788803485832),(29,16711999542),(32,963857185367072791),(36,636377351706632984446465417281),(37,8560329705974398255239),(39,12986944728737795022865),(40,1121523315640967220),(68,138550613057660),(70,8560329691126360490116),(71,138555177050236),(76,14429659283),(78,386578382959305066761281567924922548912145),(81,310370753226461326924477604392693203132457),(87,65894057934701073666195510),(88,1121523314164293729),(89,61964495758257750625460372),(90,108313439240333),(92,37783101282034713646080029),(93,1135030266030686356),(94,139104395993295),(95,139101375733917),(96,309519165702405851790893621273),(100,6862963503626974257287),(103,846777894948618292),(106,3732411555168788437774706762621020),(107,569520428081629027078329483398),(110,594280133495472326119259144292),(112,477898356109140476696028389518),(116,11806479192864682352657),(122,9335137974922920763554),(124,75565981279704486295806086),(126,136902150586440),(128,12081062043),(133,8523422700979776364692),(137,69823731129366162069200919),(138,34155881083301065054822429),(140,2535563662182935433296210846433284),(141,1121523314298626145),(143,968373436358566035),(151,619041953127281661838033682454),(163,29319661219451688064376857),(165,968354193227153521),(167,136904701681889),(168,123617277219031559224901678),(169,136904701649097),(170,9298244508218461790415),(171,9150301217023463555192),(179,117658348617879),(181,106113812078644),(182,1474612),(192,1012719580152844817852717539348),(193,67797767502730360792979213779187810336),(194,136904767930422),(197,1153048512227303590),(199,1085491218744598681),(202,140754468741339),(203,2150128559605231334346751075393563),(204,29319845655362828647956497),(205,1139547059999326328),(206,15973769406),(208,125357748551812),(211,3914975527847423274356054047203469),(212,544759813907196506535418372228),(213,968376734893375635),(214,118208372924548),(215,1121520015763562641),(217,539798078636114462374444023950),(218,4462669912998103529001676059066508),(220,117660630065216),(222,11806335077677747380245),(224,89464311009554755215458329),(226,9150670547930928717944),(228,11806479219254303629329),(229,279803768724151304958333386777),(231,7121303503895436451997),(232,125358687682615),(234,8620640645515439250045164480438280),(235,1711436585461579853),(236,136905372770497),(238,1139542662220816518),(239,77380587629366377950445736),(240,309519164669266573278274854934),(243,123708816654469),(244,36557684857128993526488914619855372424),(248,10330604557878645956628),(249,933471773221264109028178599944),(250,2150158270771006118226982751887364),(252,7416460413524660895889),(253,1261090910469521416),(256,8560329696077853892743),(257,1085494516742758562),(258,9445872508950931841197),(262,309519165554746330809706455065),(264,15436791894),(265,127008022667399),(267,9261130317296189997108),(275,1052283189273656539128162230280),(291,10268876852),(294,279796514173050877211459133460),(295,131955824992388),(307,1040445326866243729),(312,139104932995273),(314,76473081297118850762317849),(315,9335137996365679403184),(316,132506251894929),(317,896314743211597958),(318,3006815),(319,111225344855152483302187025),(322,18135842793220184280825864),(324,9335065917328144490648),(326,80273342496881),(328,310370753003292914911730904569213736001561),(329,10773132750418941878276),(330,10773348923201055662084),(340,810742502202318980),(341,1026915284316102788),(342,4888516330822665503396764843049092),(347,262474118076930293647676858374),(348,4612194980714175078429),(352,1040455772629491847),(353,95668787273862),(354,126455515512999),(355,126455112851590),(356,75264155698207547941265545),(358,72845418376549429549342860),(359,7231938902102366756957),(360,279805884528888644087987830792),(361,9335137989765656494239),(362,140752589529248),(364,257506036793989633953746829320),(365,69823804902881143901438114),(368,1080973868241920017),(379,34155881083305463101202437),(380,12101532537847171063878),(382,1139543210634780829),(383,6247229765882245932743214602797062),(384,10330424401798990340103),(385,99135754568056224505602065),(386,32038858770779428822024222),(388,623997044287571273169042440361),(390,1878069771674361948),(392,1135012671898681500),(393,64983932205336275280199705),(394,732891939054826197901163962393),(395,102266259734690),(397,96725429056282854917668884),(398,517249969057446105599272303691146228449284),(400,1878069770264682541),(401,8043748802220925706402),(402,8892402627796626940069),(403,9187518998432739565764),(407,132506655170726),(408,84672462872628),(410,1711473423597674603),(415,86440004095051986280595478),(416,1085473623941308573),(421,257515709381282286892631638024),(422,75868876875959185482023074),(425,105016045478050),(427,123159664394295),(429,140754199715892),(430,111225344855139287552073769),(433,1000352269719158940293994381341),(437,2535558721303479567159450793091080),(439,12986944721041146249247),(440,64983600087381754842972185),(446,18740379517029239962648584),(450,140753596367067),(452,1085469776657268881),(465,123709823656089),(469,102266662445202),(475,127008023109782),(476,1153058959668330702),(479,279807093712908614959100010513),(487,13023694080253842677785),(503,279803768724151304956923813910),(504,15436791929),(506,14430052487),(507,206716306792489),(508,1130507421997170850),(510,16107044967),(511,810733705035423879),(512,981889732597473426),(514,13429788191944442781740),(515,341682879392931489153241575835746788606092),(516,6678505075586893078685),(518,77682302494362928525181090),(522,3407831088488838951903620388888616),(523,136904701386921),(531,532348372884477288111176679449),(532,15571148963),(533,1000352269719158943043914375200),(535,869298643609600157),(538,1139514621721690274),(539,636377653938295084474554318944),(542,139101174472756),(547,139104395632813),(549,1139514621251829917),(550,1135012122142826652),(551,1085494519158907081),(552,15034138720),(561,16980386011),(563,981902380337037398),(564,132504104566946),(565,106115690315806),(566,338961118918047545508035715844792694341653),(567,869299742987010207),(569,14429708435),(576,75264192600718290529656996),(577,8560329705973928763527),(579,2535581005434108737882547497992209),(582,68916151226397051814338692),(584,86321931657268),(586,8412152194057900466201),(590,77380144848943670346965168),(591,1139536063473451095),(594,8892199939423304171680),(596,1013416031379800223),(598,126035128889807458126962729),(599,72845344589573134576918664),(600,1085493418707771593),(601,887298196832829572),(602,896305396087570564),(603,124804368744580),(605,30527332484802529967898632),(606,30528070408617470172774420),(608,1459221259950268420),(613,1040457421494231173),(617,1026932878649892996),(619,623986464415239727803475075113),(620,981897979001733253),(621,5050891988822588355237347967967257),(622,12027736546106405347334),(623,12027736550504854511622),(634,37782658398028115235643424),(635,1035941177416278150),(636,1035945575865442438),(640,9150634525732254580777),(642,812186592599971412728172576772),(644,99135754491495030840434713),(647,990902429477290097),(652,136904768167988),(656,62871780468309880617443461),(657,13134644792564009181220),(658,168797668150216573936684183442075429158916),(659,980563370873363775201135149088),(660,15053020595190753755202),(662,923326993851793540),(664,77380587534779238957195421),(665,932334193106534532),(667,279803768724151286813908172808),(668,986377388634980484),(669,1117016415599321208),(670,557138912068617926376648736870),(672,1044962121505898659),(673,517282369375186869726752533728843304239136),(674,257511175503508768520681955336),(675,36573843402994766265679903),(677,136905372795064),(678,129661463572743782413180940),(682,4611978786491584512032),(685,99139849817311376539197465),(687,136904701649065),(688,1139536062198317213),(690,13577312604388730724423),(692,9187564043226515685576),(694,59847953106111429574983815),(708,9187564036628506280070),(709,12987070831176427577376),(710,1026935627428962436),(717,4361027583950811569533293611524121),(722,68009715098090362155139208),(724,9445768917363409477837),(726,139104060186812),(728,1013397337870049413),(729,8560329695528098078856),(733,1085491220019945617),(737,1080987069898621072),(738,1711436585126076507),(739,574474001959577396643122782304),(746,2292184663456931848695686485114912),(747,154489773064252),(753,309519165960682786820964196377),(755,136354877866039),(756,125357748822163),(759,138550612819992),(764,8486484173537817460935),(768,1085495069048881318),(782,9298167939323382669445),(786,1026938925963559044),(789,711652314142883973),(792,3164432269724704623774054180462616),(793,15436677192),(795,18777455051249496808386898365258080264),(809,15436906723),(811,500950148459655933253254766961217501470737),(812,103366241058963),(814,8855419053362740609158),(815,8855450585157538005193),(816,13134644792563807584292),(820,128106527760532),(825,309519165960660268824102510624),(828,126457260597391),(829,5030552625516973389041000359534712),(830,14429626515),(832,76473745609629224523858072),(833,4612172457768235859988),(842,131951932645510),(843,16712081640),(844,1040457422702567571),(847,4612122911576070422557),(849,810733703222796349),(852,1080989268317249641),(853,36573843402976072084668436),(869,13825712261),(875,136905372737737),(877,5192893615155299808378178881724585),(880,5030607103040759198264794079887496),(883,132506655138011),(884,72543150154257864512987270),(885,13577884560991651110985),(886,1153060608935772366),(887,309519165960660268822827343897),(888,30225949706249592599789572),(889,99139259480959275338375193),(892,8117414157133750182035),(894,14698143901),(895,13134644787616005333065),(896,118208104431762),(897,1062975419631083684),(898,8338856175002692501651),(899,1648378493358686254),(904,1044962122311327951),(906,8892375605649576943782),(907,76473745600603882924712098),(909,1135039063399366860),(910,8597083561640567677076),(911,1135039063399170220),(912,1135037413527748780),(914,500914421643819640010504582637496452988972),(917,118210990170247),(919,66498336552733328345989253),(923,77380144848956864553672879),(926,1153045214430617801),(930,1387177408263856153),(931,1035908187637710969),(936,9445768917363073810592),(942,9445818464106941358256),(967,9335137989766461898914),(972,239478005799084820490659234402112782990398207102697478),(977,36574175336301699497377809),(978,9298280541413728624773),(990,343046002763478432111643952632400284491801),(1009,1139543211977081037),(1017,139104060407996),(1018,7010483411371720622227),(1019,152458630924802334858062705820768063848457),(1020,125908846542981),(1021,62870636653085369849487502),(1022,117571946960034927953240108),(1023,12987070831176628543513),(1024,1823994134176776196),(1026,1842008532686258180),(1028,15906480324),(1029,89464237222577360865640473),(1030,106390084321065883868045337),(1032,15973441695),(1034,12913148744694349021214),(1036,8412697195593711812805),(1037,1026940575633965204),(1038,4464580457792821952520),(1039,96723215694698587353243673),(1040,5903665252851260727429),(1041,118209916444825),(1042,1139536612759691426),(1043,4237620758465098451033610514185888561751359520),(1044,4464580475937247166496),(1045,19949194611137382822494212),(1046,1121527164602982598),(1047,139104932700348),(1048,3350805),(1049,19647073881740212246355976),(1050,10330505474288394600455),(1051,136905372786785),(1052,1153054007302045855),(1053,563003284097843229),(1055,257506036793998641153001570321),(1057,3514649),(1058,235299515310100),(1060,4612172442925433061408),(1061,1265545583842869270),(1062,140754200436967),(1063,11806353092076257116189),(1064,3514653),(1065,3547421),(1066,136905372737705),(1067,3514655),(1068,3547423),(1070,3252517),(1071,16711999575),(1072,136905372786881),(1073,309519165813126850279870111764),(1074,1139537714083274914),(1075,591805464999363113124680237190),(1077,1711436585461653596),(1078,3481897),(1079,10330613552982870097937),(1080,3547433),(1081,132506655170695),(1082,262729560241413001934077090652983817019532),(1083,1783483730447679532),(1084,968362990125498500),(1085,1135006621899997308),(1087,1335420),(1088,14352044320389790793794),(1090,2150098843603716459575852614696964),(1091,8523422702630050791572),(1092,16712081639),(1093,126456722620471),(1094,279796513545776008663348224020),(1095,29319845655362830996938769),(1097,1085494519158989007),(1098,114912858194099),(1099,138555176222816),(1100,132506252443855),(1103,3547447),(1104,9150666055327424184510),(1106,4612100378732580282393),(1107,7637744768020833730696),(1108,111225787599528250737033264),(1109,1085494519158907076),(1110,250085952787394322802864758806),(1111,118210788794503),(1112,76171551124778208997146814),(1113,257506036793998641153001570312),(1114,123709018079389),(1120,3547457),(1122,4612172457768705761300),(1123,12987070831177568362525),(1124,3252549),(1125,869298644079050780),(1127,3252551),(1130,309519165702320285048851537928),(1131,3481929),(1132,11806479192864883712025),(1134,1860038329325281306),(1135,871608923411475771952847912968),(1136,1085494519158710445),(1137,62569032400989367489888392),(1138,37783101264017566357487648),(1139,1130504673687797908),(1140,13490167941),(1141,3318111),(1142,118207567437959),(1143,16711688376),(1144,16711688373),(1145,16711688345),(1146,9482513769126442344500),(1147,215419702752330945951726510088),(1148,16913318012),(1149,756685010740740136),(1150,140752589430941),(1151,563000535318700052),(1154,1080970020957782071),(1155,864771401797632064),(1156,1134987379439861884),(1161,37783101322570960462381136),(1162,131951194325124),(1164,3416421),(1165,3449189),(1166,3481957),(1169,127008022642823),(1172,14429528199),(1173,80273342496822),(1174,9445768917362067169440),(1175,684627416702812184),(1176,89464237222577361335427080),(1179,3481969),(1180,1008886589873487968),(1182,136353804386328),(1183,123708817088660),(1185,127008022716551),(1186,1026933978161193108),(1190,10330505465492771381255),(1191,37782916828106974120386613),(1192,1135012671898640540),(1193,4169450589554852831249),(1198,574474001738184940913291231367),(1201,711647912471830561),(1202,933471773221264109028782637081),(1205,1391681011582509109),(1208,9445818460806795878576),(1214,11806479219254303899693),(1217,1013422629590573209),(1223,14647012049144898576388),(1226,12986944727638752878617),(1227,1134992872366907445),(1234,96718677692073663508422681),(1240,544750442702763470776028938353),(1242,8892371100950639263949),(1245,5829855710173934837784),(1246,1026930674324283433),(1252,8560226112736668975239),(1253,111225344864159682288812109),(1258,121509860581509),(1260,29319845686869884097708052),(1263,139104932602040),(1264,1153054010859167904),(1270,12101532538946816909380),(1275,11363757328497979400217),(1276,1441187618040832017),(1277,140752992198846),(1278,31435797822528365793714184),(1279,2535581005434293326926522182180889),(1280,139104328909025),(1282,1035948325248499846),(1283,1085493419378811016),(1286,9187550532427432140998),(1287,435579043268545366038795617218795504050182),(1288,4612194975767178092576),(1289,11806479192864883712017),(1290,74960817064825511073480744),(1292,14942159953224739758086),(1293,131954348261448),(1296,1387164214124249093),(1297,9335079445720555069625),(1298,12101951378661038481481),(1299,80273342496889),(1300,136355548889175),(1303,10330469432297236119560),(1305,594281345004146879235148103814),(1308,1135037413527888044),(1309,1878056573977665577),(1315,1585388571379499040),(1319,8892371098750877769924),(1320,4464440867097980248089),(1321,616566985794377865346520776836),(1322,1117012568181407864),(1323,9187491968584946090036),(1324,8597083561640366325908),(1325,117661166936136),(1326,8449626711987857039533),(1327,5829873724570430832665),(1328,16107880560),(1329,17614238573113873849913672600012554271),(1330,1080969473349263401),(1331,8264852992934283845665),(1332,13134590746619634556996),(1334,125907571515539),(1335,1121528813467697359),(1342,13577312602189103489072),(1347,4612194980714644938793),(1354,1121523316177797284),(1358,9335137994716412084412),(1359,13134644792563942072388),(1360,16980582584),(1361,122406174444903459155132420),(1363,309519165702428384634585186336),(1364,16980385988),(1369,8412530502474114867225),(1371,16644882519),(1372,1387190607235522613),(1373,8892344063958369771673),(1375,1116972980930379896),(1377,13490135173),(1383,106389051208812818512216095),(1391,77682376308364121004867720),(1397,111225344855152482161532945),(1407,17181663422),(1411,4612122903329061986333),(1412,1711436585125814331),(1416,869278299288141848),(1420,11806208974138932191261),(1421,14698127508),(1422,1044961022799282309),(1423,2892057),(1424,828761848849604741),(1425,139104932995301),(1426,106115691282594),(1427,1013430876397641888),(1429,12618009843414641926169),(1430,3383639),(1431,3383607),(1432,14765432979),(1433,3416445),(1434,8707908163813708087502),(1435,194072191795292),(1437,99515802632220),(1438,69217939977471082215030897),(1439,137454457315518),(1440,14429708441),(1441,106115691282553),(1443,13490364549),(1444,7121222419309793493125),(1445,17614096554156082378927485722017472516),(1446,1387177409069359124),(1447,833250051756654632),(1450,136901546704992),(1451,14765432985),(1452,3121473),(1453,871608923411475773052359835680),(1454,68916667739741308687400985),(1455,479138343962291102634094280808997119688736),(1456,262472003637517751443241058334),(1457,139102986444981),(1460,118208372842628),(1461,16980582632),(1463,8264699857353216622664),(1464,3121461),(1465,14647043593583743614985),(1466,141295566651456),(1467,138553901154359),(1468,3514721),(1470,15435751478),(1471,30527775301255134706008105),(1473,15827743316089871400992),(1474,15348127970173423058976),(1475,127008023060630),(1477,309519165702428384634584989728),(1478,15101173961),(1479,4464580493531446640672),(1480,118210990096519),(1481,127558852591779),(1482,1153058409979388088),(1483,8855446083207580754120),(1485,500954135271504611083693451522241779335200),(1488,9445872508951536042172),(1489,262470492037476332793191841836),(1490,1085471975949099180),(1492,103366442524819),(1493,896315842521899142),(1494,7933005284632488460420),(1495,140754468380829),(1499,1153060608667295932),(1500,1044947826982305928),(1501,3416373),(1503,112713432014995),(1507,8892375605650248040624),(1508,3449209),(1509,4464580475937112850464),(1510,139102986657946),(1512,16980385980),(1514,1085497268072390852),(1515,137455128600769),(1516,1135030266232430748),(1517,1787965337157812228),(1518,689119468974743604),(1519,990901331576504454),(1520,3449161),(1521,14430118095),(1523,209460992057364),(1524,563000534983155732),(1525,563003283292266521),(1526,563003283292323869),(1527,4612100382582011887636),(1528,5903674260600271282311),(1529,19949194611138482535448580),(1530,180758892994059742028757147670),(1531,1044962121036120230),(1532,124259646791858),(1533,136904298733752),(1534,112713432014996),(1535,10330505466592283009046),(1537,176475643224084),(1540,9187523489386103898264),(1542,136905372786913),(1543,10330415389651463372805),(1544,19647258425745441542086678),(1545,1121498015665127448),(1546,16980517069),(1547,4612100385331395133472),(1549,10331144990933307826196),(1551,6789122481387425824901),(1552,4464440851152645595156),(1553,126458535796936),(1554,11806479192865823432736),(1555,139103590424738),(1556,1044961022799585444),(1557,124259512311986),(1558,756683909819277361),(1559,1067478469435760772),(1560,990860643672752181),(1562,711652310518341665),(1563,14647012062339038109700),(1565,1139547610292166844),(1566,17181941998),(1567,72844459150362295791755409),(1568,76171182117838041390874820),(1569,16980517071),(1571,3023145),(1572,11437274089914821238809),(1574,3925101313739088702876491449669232917922283552),(1575,194072191664188),(1577,6789217058628868120709),(1579,1040457422433755271),(1582,37782916796576829731733536),(1583,126453636186244),(1585,1080989263283986486),(1586,10268778629),(1587,2398355985748044546068),(1588,12987016787981905764384),(1589,4612122919274463854624),(1590,9445818464106941382829),(1592,564563529583925776382690467982),(1593,80273342496871),(1594,61151627840759837748313717404443615249),(1595,1085491219013312672),(1597,138000387637410),(1599,4612172442924828983328),(1600,1265580222016356412),(1601,3514697),(1602,34155733401252737667211269),(1603,279803768023161519357078847496),(1604,3547417),(1605,7084252354570109820981),(1606,14610330271413866733609),(1607,1261090910939324424),(1608,1044945627757215877),(1609,8412679136658873753686),(1610,1761303),(1611,137453651615901),(1612,252559716987521837668862312452),(1613,8892375605649107067056),(1614,1396146124343336982),(1615,842261101920100502),(1616,10330613552982870114321),(1617,136904567234744),(1619,1040433780048076967),(1620,279803768023161519357078741012),(1621,99136086609449551411879961),(1622,3547445),(1623,257520848017045989605989679112),(1624,99136086640987943144570948),(1626,8080394567646874599564),(1627,14610298737421724516418),(1628,2292179711696774801765023678332960),(1629,851279847053607069),(1630,10330613570575056158737),(1631,3568289390562598732611920067987327424508715033),(1634,141303955292272),(1635,140754468700322),(1636,1335399),(1637,2531609),(1638,309521583996807479463403634756),(1639,9150292207624044707960),(1640,136904701288617),(1641,32644834507252272699064356),(1642,828761849185280148),(1644,14765711522),(1645,900799097895395409),(1646,126458870366263),(1647,29319845686869884097691656),(1648,9335097462319832473764),(1649,864776896871931929),(1651,8560329705973257404550),(1652,8892375589155761168519),(1653,14429732957),(1654,129757943210147),(1655,12986944720490987782175),(1656,3449113),(1657,594281344819589377503037358216),(1659,86867257270295),(1661,8215069157966257656968425051930630),(1662,139104395952290),(1664,1121527164670107874),(1665,828761849185206425),(1668,1153054010859184288),(1669,229252201357332),(1670,9335137994714801275044),(1671,1044949476249747589),(1672,1711436585461653564),(1673,986396082614501511),(1674,125909182669001),(1675,117659018911784),(1678,5050891988826462662457761843183748),(1679,136904701681848),(1680,1026930674324283446),(1681,932334193576419462),(1682,1080969466973855761),(1683,139104396026044),(1684,1044962122310688903),(1685,13154820249),(1686,1022420481855627428),(1687,1153058956312453295),(1690,255035295425001063863829135382),(1691,123709756448921),(1694,1080943079768596521),(1695,1445724207446794300),(1696,138553901154391),(1698,1711436585125814325),(1699,1076488417469587590),(1700,16980385940),(1702,1139516821281816738),(1703,11806479192864413949969),(1704,13154820243),(1705,69822882403525879189782660),(1706,1134992872366907446),(1707,1387177408666705956),(1708,2109625634075198725154377962881032),(1709,8412679160296561352741),(1710,1080973869852729385),(1711,19647258425753687946420244),(1712,1085494517682479270),(1713,8301962684107098177687),(1714,136904298733749),(1715,900806791725064255),(1716,77380587633869428358938844),(1717,37782916796570231319560221),(1719,1117016417478754424),(1720,1878069771674361916),(1721,7933032301282316247190),(1724,9150296695275450998807),(1725,15369576611),(1726,14765162565),(1727,106389641527147772022104089),(1729,37783101282017120587423776),(1730,108312969494662),(1731,99136086640987943144554504),(1732,1035942826683719814),(1733,12986944728737324933137),(1734,17181941950),(1735,16711442534),(1740,7674777890300112208007),(1741,10330361346456203501573),(1742,12986944727639021322271),(1743,8782540868951955669640180626825224),(1744,1753209),(1745,11806425149670160670752),(1746,139104932864184),(1748,139103053660256),(1749,9150454357554480742416),(1750,16711950520),(1751,127008962322565),(1752,123708951240879),(1754,309519165813126863475016474677),(1755,14428987415),(1756,1117018059497611305),(1757,1080994217999442092),(1758,14765432965),(1759,981897982156210240),(1760,7932955723595909308551),(1761,4464621025928227135520),(1762,76473118411317472434397337),(1763,1153060609606656188),(1764,141303285039282),(1766,16912449657),(1767,16980123807),(1768,14430101705),(1769,15503909065),(1770,123709018349721),(1771,9445872512798282973304),(1772,14765432989),(1773,16980025501),(1774,16980222153),(1775,138553901154425),(1776,34156139369260889183625233),(1778,12885893184),(1780,1605653),(1781,16980123838),(1782,12986944727637813633041),(1783,53199119357155448965939336),(1785,12987016787981905797152),(1786,130869688240410236721250326),(1788,4464580457792821968916),(1789,137454457053343),(1790,16644751480),(1791,1711436584253612092),(1792,828750302635262087),(1793,1802261),(1794,869283249304879120),(1795,2031830),(1797,10367538570177045381128),(1802,1062977070912282788),(1804,15369412741),(1805,9150553421901131186296),(1806,136904298635417),(1807,1121526065091354820),(1808,1139543212715417788),(1810,14765236371),(1811,1589839395522650204),(1812,16980517102),(1813,544997683828957251),(1815,16980123805),(1816,1121527164602982497),(1819,11806479192865621934111),(1820,623994626140793147029368209580),(1822,14020088501504192159789),(1824,137455665160382),(1825,15369732297),(1826,13134590746619634556964),(1827,137454457495730),(1828,120959433875613),(1829,4612194980714980483113),(1831,70125372288515544475574439),(1832,1802373),(1833,1761415),(1835,76169411045737387634442396),(1836,7268863942938726662278),(1837,10330613566177009647636),(1838,8117436688327502962822),(1841,1153045214095073440),(1842,9445818447060484243615),(1843,1153054010859290825),(1844,120959769223301),(1845,569512266319569475458969960583),(1846,9335137998564367016093),(1847,1085494518957596873),(1848,1044962122311262409),(1849,140754267545831),(1851,140753663287486),(1852,206716307120201),(1853,77380144857966262831538351),(1856,1000352269977598010409617891360),(1857,7121271962204766388372),(1859,1153060609606557853),(1860,10201538584),(1861,15369576596),(1862,1139548160517439645),(1863,123159664599136),(1864,1080994217999245484),(1865,136902687924377),(1866,16712007873),(1869,118211392823431),(1870,16712081609),(1871,1013429776953188487),(1874,16980582590),(1875,140754200355017),(1876,1679508),(1877,15503909071),(1880,16712007905),(1881,140754199945369),(1883,136905372737720),(1884,111225344864159681416273961),(1885,140754200355045),(1887,15100780692),(1889,11806353092075787255839),(1890,118210788909191),(1892,1126026915805044883),(1893,34156213174255431426113604),(1897,9335137999112780685444),(1899,1387144422915022873),(1900,14610298723676822274079),(1901,16979828889),(1902,8560329692229227577479),(1903,1153045214430503065),(1904,139103321989273),(1905,12986944727638283509791),(1906,968373436022988947),(1907,136349642842136),(1909,208924121587804),(1911,1712333),(1912,8744801638765309755528),(1914,123709018349728),(1915,1135039063399170237),(1917,131957302001805),(1919,42540427933789595410040237834620043424),(1921,8560329705974398263431),(1922,119687567288493311217205314),(1923,120959769190533),(1924,120959433875589),(1925,1071984270166999175),(1926,626467786025566774630070681732),(1927,7047219245488460496928),(1929,126458267287752),(1930,136904567095465),(1933,1062977070778040357),(1934,968375085223272584),(1935,16980385925),(1937,2109610781212689651809977171755033),(1939,11806353092076257017881),(1940,89464347903039054343864345),(1941,14429773959),(1943,8782540869556344792471200375939080),(1947,111225344855152482161532969),(1948,14905446628856175190060),(1953,1085493419445690537),(1957,105014904504479),(1958,14020088505352482988085),(1959,11806208965891655467037),(1963,626464157218677831915835392145),(1965,684615317376630808),(1966,140754267267271),(1967,981897982155915292),(1968,17614238568165740544017971682778382365),(1969,111225344837137533896097839),(1971,8892375605650314879142),(1973,614081130122143145027645145104),(1974,8117414157133615865989),(1975,58337681405931764137042065),(1980,2150175607069896720337864199553028),(1984,137455665160351),(1985,1000352269977598010409147957277),(1986,137452846440607),(1989,596757225156504618829234905250),(1991,70126184003803232857030790),(1993,1121524411662123080),(1995,12987016787981905371153),(1998,1884247),(2002,11806425167262682431505),(2004,9335169517714511872120),(2005,2150098845719631841347876782391300),(2006,125908712800453),(2009,140754200338633),(2010,8301791526421677801502),(2011,9150666049822886010953),(2013,12987503185538090344480),(2014,12986944719391476154397),(2015,8264843959344669401113),(2017,1085497268072390820),(2019,10330568516987066195975),(2023,127008962584740),(2024,123709018071197),(2026,1080990367828746281),(2028,10330505479785952739345),(2029,8560226109437932413063),(2030,10330469431197724491796),(2032,77682819007702244307738788),(2033,702645111263600673),(2034,8486186851289075605528),(2035,4169401060404111065105),(2037,136904701681871),(2038,139104932995303),(2039,15089945617330784911409),(2041,124809201172684),(2043,30528070408617470642561044),(2046,15975119076206586167301),(2049,123615100264518088329838596),(2050,68916889267324277317238932),(2051,36573843402994766265679897),(2053,1080989268317118505),(2054,10330505479785952755729),(2055,99136086532888357612363801),(2057,2031703),(2058,16643981399),(2059,136349643104280),(2060,1139536065151508680),(2061,69823804943402543954854023),(2062,1076480171736342663),(2063,1139543211976958105),(2064,1139536065151467720),(2067,16980336836),(2068,2213847997219260760072),(2070,16107118704),(2071,9150485859658302169097),(2075,105565935476894),(2080,3578961113414436593686),(2081,16712081637),(2085,126454038454296),(2086,1139536614907396302),(2087,6641530511650326749316),(2088,8486511133003174191143),(2089,8855473093258928529472),(2090,7342659913237203697799),(2092,126456722808896),(2093,4464621008333759127584),(2094,15089733919008555704326),(2096,10330415394599735599109),(2098,435580207154399965940830382033066233430045),(2099,1031438677367398553),(2101,1080973869852729398),(2105,1044949476249731207),(2106,1085487370991116421),(2107,99135754459968181027012613),(2109,1157564208629350464),(2110,277330607474187983474303238160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b5c678814d02e1 0x14c6a78b871176 0x80428e897900c6 0x290436280030076) (w 0x1f442e0409f89d6 0x33a46c18aec8143 0x1b14210809f0142 0x270c5b784eb1482)) (q (w 0x12cc082813515ce 0x17245a385cb098e 0x19dc3bd85350a5e 0x285c5988ea709f6) (w 0x1b143c383d9151a 0x44c01d409f99a2 0x16c4ae40a18006 0x1ce400c411380a6))) (q (q (w 0x27c34685c90986 0x1d9c09741258d8a 0x167c2d986871a7a 0x2ee428d8019203a) (w 0x49415780550a3a 0x1e1c1ec8a8d0076 0x33440508a410d8a 0x2d1c49c409f813e)) (q (w 0x1cba04fcb31013e 0x2c6c00c40a18992 0x4d45fe85c70b42 0x8d411f89c312f2) (w 0x2a3449c84eb013e 0xf640508b310006 0x46c66886c50f0e 0x1460b6815300a2)))) (q (q (q (w 0x174c3a98ced0015 0x1afc42685410d12 0x12dc48a84b50162 0x3344001893911f6) (w 0x345a04fcb311b7a 0x1afc67340a19566 0x27c6de84b7122a 0x78204fcb3119a2)) (q (w 0x2bb444b89c3029a 0x2a345208ac715ae 0x2a5c0518a9a8163 0x2922051ca371516) (w 0x2acc51e8a43082a 0x164c039834a8237 0x46c5268b1515aa 0x46e0b780a319c6))) (q (q (w 0x2c408d814d16b9 0x12e4269882f0bb2 0x6842e483c1026a 0x3466880030076) (w 0x1ae435f8691013e 0x2932058c78507b2 0x290c52489b30172 0x28c559811b947a)) (q (w 0x127c5ae412582de 0xc01d88ef024a 0x1dfc35c86bf19a2 0x68409a803b06ae) (w 0x27c00680b10bb2 0x46c51b40b18d72 0x4961ab803a8237 0x286001803b0142))))) (q (q (q (q (w 0x49e04f8e5319a2 0x1e042e583bd1b91 0x20b4097c6510f0e 0x1a22058c0b1024e) (w 0x49c32886b9025e 0x17e04f80b100be 0x1894545409f829e 0x2401d8dbd0ef2)) (q (w 0x2c602f809f181a 0x4d446088d91381 0x16343a785d11276 0x324c31286450b02) (w 0x2400183750c4a 0x3ac434887d3013e 0x28fc570805f181a 0x2404f862519a2))) (q (q (w 0xec3bc805f181a 0xc0b78681112e 0x2c402f862f19a2 0x5b40288dbd07b2) (w 0x1440b6805f1b5a 0x25bc37b895280bf 0x27e5478a89152e 0x15fc06180cb04d9)) (q (w 0xca405b40b18c9a 0x11f205bc0eb01ca 0x15dc160805b0432 0x10043b386410316) (w 0x27ec3df80b10806 0x1ce4001816f09e2 0x305c04f8a368197 0x16940c5864d0446)))) (q (q (q (w 0x25441a990370586 0xf41e584530816 0x100c3b484b9006e 0x1efc2e6866908ae) (w 0x18bc44b800913f6 0x4dc66887390f02 0x303475d85e9122a 0x184c30185f30196)) (q (w 0x1f4c75d85e90c22 0x32e00c865c813f 0x1f4c75d85e9013e 0x35943078603181a) (w 0x49e5ae8ad6813f 0x270c54680c116a9 0xfbc051412f95ce 0x4bc00585d3029a))) (q (q (w 0xec668800302de 0x2a843c386bf1a3e 0x28c5598aec8147 0x27c2f980030076) (w 0x347c028805f11e2 0x28e0b687870d7e 0x28c08dc11b1481 0x23c404f8cd11542)) (q (w 0x1afc68f805100be 0x2b52051c16d0f0e 0x2b440058291093e 0x2b1c5448ac9147a) (w 0x347c3c386bf0146 0x23c404f8cd10006 0x2e0b6805100be 0x270c54680c1112d)))))) (q (q (q (q (q (w 0xec5598aed15ce 0x32a051c11b0006 0x182430b81271d56 0x17cc2f480a3093e) (w 0x334400188f1013e 0xe9c6e48d008147 0x306668804b1272 0xb6444b82831fc1)) (q (w 0x30456b814d03c2 0x1cc359823506ea 0x2bb44e18a8d1c32 0xc478809f158e) (w 0x3aec35c86510076 0xeec72340c18146 0x19443d387ab0cde 0xa94206411b8d72))) (q (q (w 0x178c4df41278ca2 0x4be00184db0f7a 0x10840a68c8102ed 0x2c544e68ae100e6) (w 0xc01d812f15a2 0x1acc2c98cae825f 0x4bc5448a9700e6 0x19bc54a86f50972)) (q (w 0x194400485f3024e 0x338c718811b0d72 0x3b2448a41278006 0x38c43dd81271ca6) (w 0x1e944788cd10182 0x3060518ebb0236 0x117c4eb81ad1a2d 0x293452489b3041a)))) (q (q (q (w 0x3045208a37147a 0x28c75d811b0f4a 0xc478809f0012 0x2c444803b19a2) (w 0x2e0b6805100be 0x1ae46208feb1f59 0x1da452c40a38ca2 0x3aac05040c18f7e)) (q (w 0x222405185e90196 0x2c30d860b0c32 0x5b4668805f013e 0x74065400b80a2) (w 0x16142b284fe80a3 0x290a02fc93311a6 0x27e8058a490d4a 0x1202050c145145d))) (q (q (w 0x30f2051c6b90ca2 0xa1c79440cb8e72 0xb844bf411b86da 0x46c623835c824f) (w 0x4d40b6411b8d66 0xcec1a385d4825f 0x303c6658a20826b 0x22b20adc11100d6)) (q (w 0xfa20bfc1490566 0x5bc3c087850d8e 0x62e00583ad0006 0x3a9c29841cd8f92) (w 0x7340f0c61b0fc2 0x373c4d641e38caa 0xc117823719c6 0x182430b80508403))))) (q (q (q (q (w 0x247558865041b 0x28fa11fcfed0473 0x8fc562846d1fee 0x11fc20b87e11d4e) (w 0x2c1d682750f2e 0x19547f6800302de 0x78e0e681e30402 0x3a9c511823915ad)) (q (w 0xeb413a89df0fc2 0x3fb4001816f0016 0x78e0f181cd0caa 0x172449c86991f59) (w 0xfa41068c571b5e 0x194435c8d1f0e22 0x62c3ef843715ce 0x2c1d6800302de))) (q (q (w 0x288c573418b9fda 0x277c3f08ebb1d4e 0x8dc1b8418b8316 0x290c3488593138a) (w 0x2b645648af703c2 0x1f8475d8ea70f02 0x2c1d68275082e 0x62c7f6800302de)) (q (w 0x290c04f83708317 0x78657b8ac90b26 0x62e0f1818b0399 0xc220e6c25905a9) (w 0xfa4328818b098e 0x2c1d68ebb0faa 0x78e001816f1a3e 0x78c2628ef11c3d)))) (q (q (q (w 0x5bc3ea83e90592 0x1b1400583ad0006 0x387a0f1cebb1a3e 0xb2475d86c515be) (w 0x2c1d6886107d2 0x80668f800302de 0x8fe28587571059 0x3e2c122c3a90e09)) (q (w 0x120c28e808d0036 0x132c7a18201047e 0x113c73783e90592 0x347c75d81e310c2) (w 0x2c1d6816f0ca2 0x30420f1c6c50006 0x2a2c4f289c10d46 0x864020885f15ca))) (q (q (w 0xc4419b80df01b2 0x40407d80ff1636 0x37242ec851d19e6 0xb941718ca70faa) (w 0x1a2c67382af05ba 0xec00583ad141a 0x1b143c3818b0006 0x36644480151d4e)) (q (w 0x1bdc3a28b710f41 0x2a2c56c89c10d46 0x217c1d68ae515c2 0x17c458d85f301bf) (w 0x1eec6e4810101f6 0xc00583ad1a02 0x48458d41018316 0x139c3ea81008403))))))) (q (q (q (q (q (q (w 0x62c444871b01b2 0x91475386c503c6 0x1f5475340d9803a 0x2c3ab80de8203) (w 0x17cc680818b0006 0x132428f85c911d2 0x139c275808d0116 0xfa406c8ea703c6)) (q (w 0x1e1c00583ad0202 0x236001816f0d8a 0xafc1728c911aa5 0xfa40468b930d16) (w 0xc0b780d90202 0x1b143c3800b075a 0x37a046c6c51ce2 0xc00585f30c16))) (q (q (w 0x198457040d98316 0x247442f823f95b2 0x172c08283b51122 0x36c17a828301b2) (w 0x1fc28e806119e6 0x22243ea83e9057e 0x374c75386c50f0e 0x344c25c84eb03c6)) (q (w 0xeb47f9800302de 0x37a03fc08d0016 0x1d5c2e585f30faa 0x325c28e868d0272) (w 0x1fc0b3805300b6 0x5bc00a800d09d6 0x62c001800b075a 0x374c75386c50ece)))) (q (q (q (w 0x560468ff303c6 0x62c00180df0015 0x217c2ff89c080b7 0x80403fc12500b6) (w 0x3642e48e510966 0x3fcc00a88890faa 0x2341408ea71ba6 0x356c11f401583c6)) (q (w 0x3664aa87791236 0x105c06c886b03a1 0x78c6e9803b0016 0x12e428785f30e86) (w 0x23a429981210b9a 0x36604680150502 0x25dc121841b090d 0xc42f8ad91516))) (q (q (w 0x1f1c22b83570016 0x1ce434682e50b66 0x143c2f980d907d2 0xec00583ad02de) (w 0x1b143c387670006 0x5427181e31ba6 0xafc5fb408d811a 0x5bc0468e9507d2)) (q (w 0x1e1c00583ad0006 0x23600a84e30d8a 0x138c6b0859f1c9d 0x36442f8ae081b3) (w 0xc0b780fd07d2 0x1e1c27d800b075a 0x5600a8dd30d8a 0x1d0c0f18dd300fd))))) (q (q (q (q (w 0x1b1474a8015011a 0x5442f8ae4802b 0xc9a00ac18b1ba6 0x1fe26185c90aa2) (w 0x17cc30c888900b5 0x78c261807f0b92 0x302200ac417002a 0xeb40b780150202)) (q (w 0x54c36280030016 0x44403484ba802b 0xc5f5800a80b7 0x183c7d6881880d3) (w 0x176c66c8d630c06 0x303400480150bb2 0x148c56c407f9d56 0x1a4436386b91ab6))) (q (q (w 0x303403f8ae11d62 0x2c3a28891123a 0x1094688408d8006 0x225c3a28cad12b6) (w 0x366001800b0316 0x1f544f38b191519 0x2b9c3d28ebb035a 0x10944448aed01b2)) (q (w 0x225c3a28bbb1172 0xc01d800b0316 0x225c0468ad7142e 0x1a4572408d8316) (w 0x52a06cc08d0316 0x372472985db01fe 0x19443d28e311d76 0x410206dc7430316)))) (q (q (q (w 0x293420b8a9b192a 0x43c06d8afb1fee 0x1a456a82370016 0x37e001818b002a) (w 0x1a406f88891629 0x1a60c5808d01b2 0x24243a986991669 0x36bc718889318ae)) (q (w 0xfa4426818b0ca2 0x1e1c00583ad10c2 0x236001816f0d7e 0x189206cceab0d95) (w 0x3640c580151462 0x23406d8b1481bf 0x62c4e8818b01be 0x3645018624811b))) (q (q (w 0x18646df40db802a 0x315c48386991c4a 0x1ae468f871107d2 0x26e406c80db0ca2) (w 0x2c1d6800302de 0x389430c801c81b7 0x1cb448a40df8d32 0x202459a410181be)) (q (w 0x7c34c8fad1ebe 0x19446d787110202 0x38c400fcc570d72 0xeb40b786b91812) (w 0x49603480030016 0x5fc084836b1f55 0x1ab47fb828b09ea 0x90c0ad800500e6)))))) (q (q (q (q (q (w 0x54e4b583b08297 0x4245b9415b8836 0x3640d641d182ee 0x363c4e689ef03c7) (w 0x27fa100c8890cee 0x19dc6c7800b19d6 0x78c4e2423f8006 0x91633b8d8f13d2)) (q (w 0x8fc4df81e31acd 0x117c6c78201048a 0x23400a803b0cee 0x1bdc2c489cc83c7) (w 0x3643d089c50176 0x172c0d085f3001a 0x319c45c81051666 0x106c09281e3134a))) (q (q (w 0x62c00180db0486 0x1a4046862f002a 0x4ec49140db8016 0x41409084bb122a) (w 0x292406c80730342 0x2c4e6890515ee 0x218400a80030076 0x543124125882e)) (q (w 0x166c4d941e38012 0x394406c85f3137e 0x23400a800303c6 0x25ec4a180dc811b) (w 0x8bc12080d913d2 0x49404681e1138a 0x105c43080150006 0x2343ea8eba811b)))) (q (q (q (w 0x22b40848118811b 0x28ec0a2822f097a 0x2c7c7cb40dd907a 0x3745ff411990de) (w 0x16e0a2822f00b6 0x236034808d01b5 0x24e206dc7ed1d75 0x105c025871101be)) (q (w 0x1ae406d89c301b2 0x3aac02840db8ca2 0x12e468985c90c32 0x41409088631272) (w 0x6845208aed013e 0x2b9c06c841710c2 0xeb40b78ac71386 0x225c00a80030016))) (q (q (w 0x27e03f80db0316 0x4144f3822d1abd 0x106c06c81a1035a 0x1fc50b89c3151a) (w 0x225c00a80030076 0x1fe04f800b0316 0x36400f804b0201 0x3fac68086b90ca2)) (q (w 0x270c03f86b90ca2 0x1a4046807f029e 0x7c47e89c0803f 0x28fa025c7ed00d2) (w 0x2b8400584d70abe 0x7c025818b181a 0x12c0a78ad88097 0x1bd478d404b803e))))) (q (q (q (q (w 0x1fe20d88490aaa 0x28c37a828302a5 0x279437e8467166a 0x1a44e0807f08be) (w 0x106c12186b90ca2 0x2b940258ad71fd6 0xc005818b003e 0x75442040698076)) (q (w 0x2b8451f807317fe 0xec0208569082e 0x2b14001804b15ae 0x7c0348a8b002a) (w 0x3468e8466811b 0x105c23b886715fe 0x2c1d68feb0faa 0x38c435c8651002a))) (q (q (w 0x1a4545804b15ae 0x2360468069803e 0xc117806913c9 0x23400f804b15ae) (w 0x12c41b8ad680d3 0x2f9c3ce408d803e 0x21c41b08930813f 0x196c2058921094e)) (q (w 0x28fc6ad8073150e 0x27943ea8477082e 0x88c121822f1516 0x2b8437b86a50016) (w 0x2b640c58ae5011a 0xc0258ad700d2 0x28e00f8015158a 0x2f6c4428c8d19a5)))) (q (q (q (w 0x46c0bf81090826 0x141458ff7150e 0x5da06cc6f70d4a 0x322443b80db96e6) (w 0x117422c83d10212 0x212404f828f12b6 0x2a2c20d815b1a8a 0x28c06c8a3f082e)) (q (w 0x2b842c986f705ee 0x2b5c0348ad9011a 0x2b145728add0096 0xec0058005003e) (w 0xe00a818b0006 0xa005c94d1931 0x109404f400390be 0x3d741dc4015821e))) (q (q (w 0xee3bb8a70803f 0x12e75886dd1f26 0x36d2034c3dd02d9 0x58c483408d8d26) (w 0x12e4534409f82c2 0x36622c87fc8147 0x1e3430480f90b95 0x37e21d816c81bb)) (q (w 0x288a07cc3d902d9 0x13ec3f5861103be 0x1722080c74301fa 0xc3a8411b9f5a) (w 0x53e0018384824b 0xc52287771469 0x46e106811a82a7 0x56e2ec85791879)))))))) (q (q (q (q (q (q (q (w 0x3a0a0bfc7910175 0x5843fa415d82ba 0x5b20c5c24b08ee 0x1dcc52541d5859e) (w 0x5d20a9ca3502a6 0x36220efc06b0222 0x2a43fd80e300ae 0x32d480241e18cf2)) (q (w 0x2942e787f9099e 0x150a0f1c24913aa 0xbc0b642019bfe 0x8fe2d787e2805f) (w 0x91639a8e7b0f81 0x303a06ac0d502d9 0x1bec62e425396e6 0x1f4475942818b1e))) (q (q (w 0xe9c0b6428782da 0xa462fa8c6a851f 0x8120f3c12d03cd 0xf5c0b642058fca) (w 0xace5f18dd4854b 0x5b2160c44502d9 0xa5c0b642a38546 0xb261d683aa852f)) (q (w 0x5b2167c3df02d9 0xf240b642dd878a 0xb8e590816c85c3 0x5b2172c3c702d9) (w 0x10e40b642e7885a 0xbde1e5816c85db 0x4e2184c3cd02d9 0x4c40b64139875a)))) (q (q (q (w 0x48e091816c8263 0x5b2095c12b02d9 0x4dc0b643118782 0xc9e1e1816c826f) (w 0x5b2194c3d502d9 0xa740b6432d87b6 0xd1e1d2816c853b 0x5b21a4c43302d9)) (q (w 0xa9c0b6429f853e 0xd4e1d683ea854f 0xaa21aec3ad07d1 0x11240b642a9875a) (w 0xdb65ab816c86d7 0x5b21bcccbb02d9 0x33540b643959a56 0xe9621a816c8743))) (q (q (w 0x5b21d3cd2d02d9 0x111c0b6411f823e 0xeae724816c8753 0x5b21dac5e902d9) (w 0x2d8c0b643b9968e 0xef6465816c8777 0x5b21e0cb3b02d9 0x3d40b643c3894a)) (q (w 0xf166ec816c81eb 0x5b21e3ce5902d9 0x39740b643c99dca 0xf36681816c8797) (w 0x5b21eacc3f02d9 0x314c0b643d797be 0xf6e5d7816c87b3 0x5b21eecbab02d9))))) (q (q (q (q (w 0x2e940b643df9e12 0xb4e169816c87d3 0x5b2156c3ad0559 0x376c0b643eb8812) (w 0x100638b816c87df 0x9d2201c3ad1e19 0x15840b64275875a 0x10361d68a528813)) (q (w 0x413a144c3ad0511 0x2cc40b64415875a 0x10b638e816c882f 0x5b2219cd5102d9) (w 0xeb424644359752 0xcd61d68334886f 0x5b221cca3302d9 0xeb41ff443b94ba))) (q (q (w 0xffe59e816c875b 0x5b2220cd3702d9 0x239c0b640898112 0x2fe05f816c888b) (w 0x5b2223c5ef02d9 0x21ec0b644498cb2 0x11b64c1816c88ab 0x5b2240c8e102d9)) (q (w 0x3040b64035806a 0x5b670e816c8183 0x142108c0030421 0x14da241c60b0c32) (w 0x153c33a448780e6 0x16ca246c70b0eca 0x19ca24fc0910d92 0x1ddc4c844a58842)))) (q (q (q (w 0x12ee00184a79342 0x352404744bd9352 0x12fc6a48b16897f 0x71c08783b8897f) (w 0x26e07280b70136 0x145a05bcda31495 0x127c2bd8b030146 0x273c57c8b130136)) (q (w 0x26c0e489808137 0x2304429891b016e 0x35bc3d0895b12aa 0x1bdc49f86470be6) (w 0x8d42108b1315f2 0x72204dca99139e 0x273c2108d711172 0x207a051c9811532))) (q (q (w 0x2b8a24fcd711172 0x108424f44c5956e 0x28c12b89f11532 0x2be458984bd0136) (w 0x26e25f89cf1d16 0x2be40488d3f016d 0x8d42108af90146 0x28a048ca99139e)) (q (w 0x12f4048809b0b6e 0x12fc5898e8b15f2 0x17646fe40919d7e 0x1744322850b0137) (w 0x37f2051c7db1ade 0x24604880a31ba2 0x144c08180611229 0x15e42be81b10992)))))) (q (q (q (q (q (w 0x1f143b487930b9a 0x36c424982c51c82 0x1e1427d804b0006 0x184c2ce864d0f02) (w 0x24fc0a780510e7a 0xd1c3b640a38fa6 0x1cfc73540b78f26 0xcc448a80b10186)) (q (w 0x143428980b70362 0x1cf4309826d0992 0xd742e6859d0c9a 0x12c00181670146) (w 0x37443c0878509f6 0x1f4c49f814f00a2 0x2c637b84a48147 0x30e4bd896f12d2))) (q (q (w 0x40e63186ef14d5 0x20fa12bc3fd1601 0x25fc0a68d25056a 0x2b845248b0114fe) (w 0x2a3c0e4897a8663 0x246445e8a9f138a 0xad416b886910da 0x271c0588a9085af)) (q (w 0x30c4b0449f95e6 0xb5c08189b68187 0x1b624f8a6500da 0xc3461688b91425) (w 0x1b47da8a431366 0x173425c83310186 0x28c0f78259035e 0x13ec02580030ca6)))) (q (q (q (w 0x17cc6e887810d22 0x1934111873d0c26 0x1f4c0a780510b3a 0x300c6d1406d927e) (w 0x3a2c03680908147 0x197a036c4bf097a 0x117c24440918b3a 0xd1c1a482f68187)) (q (w 0x6be2f681b08207 0x1aec28a84eb0871 0x3a2a0d8c4330ca2 0x145428f805707ba) (w 0x113424d835e80af 0x3daa16bc30f08a6 0x21e2198c5810b32 0x3c7c6a480f71ca6))) (q (q (w 0x10440a843498bb6 0xd4012837882a3 0x14e02985dc806b 0x14b2226ce69199d) (w 0x142229ce690242 0x336224fc53d0e86 0x29e225fcdd3143e 0x332425a44c98ee6)) (q (w 0x31ca265cf07023a 0x135e39584bf0772 0x1c0426b8e510271 0x5f437044d78cfa) (w 0x12cc2ee8abb0dae 0x390c72984cb122a 0x332408e8f070cee 0x16d47e8411d897e))))) (q (q (q (q (w 0x4847298701122a 0x172c08e84d71cd2 0x5f650d8a96823b 0x183c3018dd100a1) (w 0x1dbc24f44bf823a 0x12fc36b8dd11ade 0x47608e86030c1e 0x125e3df84970f8d)) (q (w 0x2aa224fc7910f7d 0x4747108f1f1da6 0xc6f28a98897f 0x26046d58dee8997) (w 0x15441d144d78616 0x2f9c7a643a39baa 0x1f641c384a289b7 0x1b3483a851e89d7))) (q (q (w 0x142e1088ae289e3 0xb6a287c7dd06b5 0x368428542db868e 0x14760948e8a8a27) (w 0x148e4db84251505 0x28a298c5ff1189 0x154430f4537847a 0x189c5c188448a7b)) (q (w 0x10940ab89f10456 0x109429b453f8bfe 0xd961b28f628a6f 0x3d822a0c4251a15) (w 0x1ddc54045438bee 0x1422aacb030a9f 0x34543078e9f1b32 0x245403e8e43098e)))) (q (q (q (w 0xe22abcac314da 0x3b7201cc51700b2 0x57c5c8455f8d76 0x7e22b2c3f10ac3) (w 0x157c2b2456987c2 0x29b448a856580fa 0xe122b8c4c71586 0x15a474985758fe2)) (q (w 0x154429e805d0b82 0x3714833851b17b2 0x158403e855f0daa 0x2b0c53689150aae) (w 0x14f6263851d1c86 0x150411586271709 0x2bbc4e78b1713e2 0x1244458a6a8ad3))) (q (q (w 0x8641c2856907ca 0x1262858105030e 0x12465181f90ae9 0x8342e080510bda) (w 0xe542b9805d00b2 0x1f42af85f31d16 0x29b448a85570ac2 0x15c4263851d1586)) (q (w 0x12672185510b02 0x2a641328bf10ad1 0x2c5c2f685370a7e 0x17cc10685c100a2) (w 0x2c4c57785510b02 0x6ca02cca4b139e 0x2a620c3c2c5061e 0x27420584190b5a))))))) (q (q (q (q (q (q (w 0x1bd4429893706ca 0x18ec65c89171222 0x8ec1bb8b0b0c4e 0x55c0c38060813b) (w 0x15dc4c0809d13e2 0x14d42b185a117b2 0x2c0c4e78a4b00b2 0x1a443688aef1626)) (q (w 0x142c080490a36 0x17cc7458105072a 0x15c4285807d0abe 0x29b448a85570ac2) (w 0x131c28e8e431586 0x8ec31f40498a7a 0x15044c0890d0b32 0x17cc08282510072))) (q (q (w 0x99401c405980fa 0x1642b485991302 0x83458b85371532 0x2bbc58989cf1496) (w 0x147c28b86d109ca 0x15c4285853d0092 0x245403e85570ac2 0x1474263839514da)) (q (w 0x17cc74581051586 0x1f425a40399c86 0x1032024c51f0a2a 0x2afc25b851b0126) (w 0xe545368d7b096a 0xe43668ac3098e 0x131474e803880b3 0x1f42af851b09d2)))) (q (q (q (w 0xe426386cd00b2 0x100a02cc4c70aca 0x12dc28d861f0126 0x16d402c84b50a72) (w 0xe436680490aa2 0xe5428e8e431586 0xe62638d7b14da 0x187c7f987091669)) (q (w 0x2b945f5899a8093 0x1d643df40599382 0x109447b40618eaa 0x2c5c4e78a81046e) (w 0xa0c1758ca31352 0x18c01c80610e06 0x18474e8aee80c3 0x19441f885b50a16))) (q (q (w 0x105407d85df0eda 0x3a2c0198139012a 0x167c02486090bd6 0x14542a885b50b72) (w 0x1b3401c84c70a36 0x3a2c13d8e4680c3 0x113c30f807d8bd6 0x2765ec84f91f9e)) (q (w 0x268207dc76f138d 0x55e01c8beb0ede 0x131c6ee90270091 0x377c0c3c4b10d9a) (w 0x18bc27380fb02ae 0x1c245ea83f081f7 0x131c3b880fb00b2 0x3a3a02cc0610072))))) (q (q (q (q (w 0x27403040fb8c22 0x1b6a04ec05901f6 0x293c1f840fb8fde 0x55e68a84c708ce) (w 0x9ac74580330129 0xe426380fb0c9a 0x3ee3f78a070b6a 0x274307877102ad)) (q (w 0x55e0198e8a813b 0x2ba20d9c2e90551 0x27408e84e70ede 0x273a02cc06100b2) (w 0x1e044d48b17002a 0x147c33a86f50eb2 0xe42638033007e 0x35ec5b48e8b0d9a))) (q (q (w 0x16408e81871d16 0x14ac22784f8802b 0x256c37a8f4c813b 0x27dc1748cad0ebe) (w 0x3ec1928a990552 0x14440ab8bd90af2 0x1b342638f8f09f2 0x26a400a80610be6)) (q (w 0x2c5c14189cf0072 0x1f4024418780b2 0x1b340c384e31ade 0x5402c8061013a) (w 0xc940d9875e80fb 0x71401f85791f1e 0x3a2c384819b04ea 0x1b34263807d204e)))) (q (q (q (w 0x2b8c01c89a900c2 0x31fa01fc01500b2 0x1f5c3b186f506c2 0x15e407d8a99046a) (w 0x13e458b851117b2 0x3f3c68686751f1e 0x131c4d489cf007e 0x16403086cd0072)) (q (w 0x1f743ad403f802a 0x15e436b8bd90e12 0xc7c784f90a22 0x131c0308015007e) (w 0xeb474540158d9a 0x131c2e48039002a 0x642cf89c8802b 0x1a343a38abe807f))) (q (q (w 0x25417582df172a 0x19b42dc87550eb2 0x12dc28d85151852 0x35ec7458121096a) (w 0x1864305803f0072 0x131c36680151c86 0x1640ab84f080b3 0x131c00a8e430c16)) (q (w 0x540978e8a802b 0x17242da804880b3 0x12d429685330a2a 0x5421986cd1af6) (w 0x41ca024c059098e 0x131c024803f0b56 0xfe36680150772 0xee429c8e531c0d)))))) (q (q (q (q (q (w 0x131c00a84331af6 0x1dbc53c4049807e 0x33dc0208a7280b3 0x1d6419386748083) (w 0x41cc02487810f0e 0x10cc6bd83b90a72 0x1b3400a803f1d16 0x1dc45394015898e)) (q (w 0x1eb439b83a4807f 0x34540488fd08093 0x8b457789cf13e2 0x5454c8243046a) (w 0x2c9a030c0391352 0x345404882230c26 0x1f6030801515de 0x27c4030853b15dd))) (q (q (w 0x26a403e89cf044a 0x484745407d8072 0x31c070867a812b 0x120c2e4409d8b42) (w 0x131c6bd8095013a 0x26040308223002a 0x273c11789f10482 0xe44d4807d046e)) (q (w 0x1e404a891480c3 0x285203ec015010a 0x3a2c08281330232 0x17cc3098aef012a) (w 0xe44d480151626 0x1f603e8e431302 0x2c5a042c275156d 0x13840cd809597d6)))) (q (q (q (w 0x10cc07b8ae30bbe 0x273c01c89a9098e 0x404c7458e4300fa 0x2744948914813b) (w 0x404c5718e8b0066 0x382c0b8409d802a 0xddc540814d056a 0x1e458186911302)) (q (w 0x285448a81b100ae 0x35ec08280330272 0xe44d48b13098e 0x24403e806300c2) (w 0x47457180151a2a 0xe4036809d15de 0xce04e8aef002a 0x43c03180612051))) (q (q (w 0x2c5c21280391352 0x10cc03e89cf1552 0x27457784c70066 0x15e02e809a8067) (w 0x3a2c1dc81231229 0x15e02b805d802a 0x40545718b9100b9 0x474703405780ae)) (q (w 0x2b8c35d8ab680f3 0x345408e80910a3e 0xcc00a84c715de 0xe404a89a880fb) (w 0x2ada04ac07d00ae 0x26e36a8c410ca2 0x3f1a04ec015098e 0x4440848bdb0bae))))) (q (q (q (q (w 0x2114421818081ef 0x1884782852901ee 0x2af458582810ac6 0x2b8c04e8a4b18d6) (w 0x273c24186191ba2 0x18401c89a9012a 0x2c5c03e80151626 0x417204ac5f300ae)) (q (w 0xcc204ec1811f8e 0x260470280c701c2 0x26547cb863f13e2 0x31c650898081ef) (w 0x11dc10d821d0276 0x1dd426e40fb8496 0x64c07d89f11656 0x2344294862111ba))) (q (q (w 0x2c2c55e8fc7013a 0x292a04ecb2d0ac6 0x131c27d809d0136 0x242c48b8c8900ae) (w 0x1f46e88ae301ee 0xe44d480610066 0x75c6bd80151626 0x2b8c07b890d1666)) (q (w 0x273c24186191ba2 0x25420d84251532 0x18401c89a91af6 0x1f400a8b130066) (w 0x390c2f98057162e 0x390c6e8819a802b 0x2145714033802a 0x26a402b80150066)))) (q (q (q (w 0x1f5c73b40158072 0xb0415182f68067 0x13e2ca804e80c3 0x1f61ea80a50599) (w 0x106c245831f1a89 0x25609d85e0810b 0x17e204dc15b0235 0x2762ec86450b52)) (q (w 0x80207bc0031845 0x2c9a07dc5670836 0x2443088bd10932 0x3f46d6874308c6) (w 0x2e3452a411989f6 0x2f446a684631b62 0x4663b98119145a 0x381a007c00f0c55))) (q (q (w 0x3694703411b9876 0x177a08dc11b0932 0x15cc08d8f1f082a 0x19241318edf0c8a) (w 0x46481087e70c22 0x46e30885cb0a56 0x142a0abc3e102a5 0x351c2ee41718ef2)) (q (w 0x3bbc38782770ec2 0xe1c52a83ad082a 0x1e3c0ca8d490886 0x28b47d48f1f097e) (w 0x3b8408d81190fce 0x2154080418182e2 0x592080c1811b4a 0x17746a6801b002e))))))))) (q (q (q (q (q (q (q (q (w 0x1d84372867f0e62 0x734327849b04ee 0x1f9c38787b90b5e 0x7409c41818c2a) (w 0xa46a48c770886 0x407c3f38f1f097e 0x1d841ac82ac8273 0x16346178317012e)) (q (w 0xeb414490210302 0x10c422184990936 0x35240ca904d0b76 0x2aa478f84bf0272) (w 0x1844102901f1b42 0x4643f381010ef6 0x1dcc0b840978236 0x6548268a008203))) (q (q (w 0x25e04b811b0fce 0x4643878a9d2041 0x25c308843d176e 0x394c25941198fce) (w 0x4045548f1f082e 0x25c30881190012 0x46609f8cfa812f 0x2b8c3ef90190c89)) (q (w 0x1dcc27d86110ef2 0x4e678181528237 0x5c63d98dbb0f69 0x54c0418077157d) (w 0x61e09981e28303 0x64e5af8cef14c5 0x216a0d8c0710a89 0x1cec23e41b381b2)))) (q (q (q (w 0x7362cb8aea838b 0x2ccc4a588c1104d 0x75e4a48b791282 0x78e53a877315dd) (w 0x37c17381af0791 0xdb40b583c70966 0x91c152815d072a 0x57c476818c82bb)) (q (w 0x63612382a502d7 0xc220fcc2fb02a5 0x15742d6420181be 0xb92102c43d0776) (w 0xa7c0a942198ed6 0x634632815c8477 0x11143e142518a26 0x57402188f5091e))) (q (q (w 0xe54152818d019e 0x49a021c2a50322 0x91c021412799b6 0x2afa021c51304a2) (w 0xb920aec15902be 0x34bc251418d8ed2 0x29d2128cb25062e 0x3c540a9426b99ba)) (q (w 0x174c1ad8e0684eb 0x1dcc53a42778086 0x174c3ea8e0684f7 0x54a021c2770086) (w 0x15dc068407b80f6 0xc1c1c88b4901da 0x1ec2040c08104ca 0x2a1c0a940d19ad2))))) (q (q (q (q (w 0x17fc3d0404b8096 0x1645404277884a 0x3c74495821311e6 0xa063b985e680b3) (w 0x166109805911e6 0xa26388876717ad 0x13a46ee80dd0645 0xa7e1218bf481bb)) (q (w 0xa8e11a8229130d 0xa8e1518a5f1309 0x30d44f3822d1339 0x8f411989ac854b) (w 0x3f8c7df899c8553 0xb164b18a66855b 0xb7e4f8822d1351 0xb9e4e782351351))) (q (q (w 0x1912174c78b1b8d 0x37fc14842eb8fae 0x2462da80908523 0x53a17dc0431621) (w 0xc789414f8fa6 0xc7e12d8820861f 0x26d2192c13309b1 0x11d427543278a56)) (q (w 0xd6608e8a048663 0x49218ac6ad0629 0x8b40614125823a 0x20600680808187) (w 0x10e21b2c0031161 0x9244d843778012 0x38612580e0870b 0x22820d3c1cf034d)))) (q (q (q (w 0x106c68541cf8006 0xe465928afe870f 0x4d20f4c25503d1 0x92401a41358686) (w 0x1f6008807c806b 0x122036c77b00d9 0xc1c16b40498f5e 0xb5e124887484ab)) (q (w 0x7b21a1c11d0c49 0xfe40c641ed880e 0x54a1d0c7690742 0x1b640a943ad87ce) (w 0xe2e1c581528777 0x54a1c6c38d02a5 0xa640a9438f871e 0xa5e14b81528533))) (q (q (w 0x54a1bfc37f02a5 0xe640a94397872e 0xf8636981528733 0x54a1f2c6dd02a5) (w 0x1af40a943e78d9e 0xfe6361815287e3 0x54a201c6c902a5 0xca40a943e387c6)) (q (w 0xe6e1cd81528653 0x54a1c1c38302a5 0x24c0a943818702 0x21e04381528127) (w 0x54a041c08302a5 0xa740a9407780ee 0xbbe1778152853b 0x54a15dc2bb02a5)))))) (q (q (q (q (q (w 0xafc0a942bd857a 0xa6e14d8152857f 0x54a150c2a102a5 0xcb40a9408b8116) (w 0x1a60348152865b 0x54a179c2f302a5 0xbd40a942f185e2 0xb1e16582c682a7)) (q (w 0xaaa161c2cb0585 0xb2c1cf42ab8596 0xe7e16583ec85eb 0xd4a1f6c2cb0dc5) (w 0xb2c1ae43538596 0xd763a186568597 0x19c2203c5f51b39 0xeb43c3440d8476))) (q (q (w 0xd561aa82c2882f 0x317a218c3e70819 0x289c55f84338006 0x10a425a86868873) (w 0x10a625b89150e5a 0xc72227c3bb0d2d 0xc544988d57009a 0x136039828b1016)) (q (w 0xc5648a83f90851 0x75a06bc11d01ad 0x159c4a08b331bfe 0x75e4a48b790c7e) (w 0x3f0a18ec2431795 0x20c07644298e1a 0x182231c0a7071a 0x73a030c7690262)))) (q (q (q (w 0xfaa233c47b0e76 0x4c417184451f0a 0x111619484a28263 0xe0e1c78383062d) (w 0x2b3a1c7d07b1741 0x13342e444758b0e 0x4bc100448f8c1e 0xb601682948403)) (q (w 0x16214ac60300a1 0x2754734405980f6 0x176430581a88937 0x25020d4cdd10936) (w 0xfb41d644a3895a 0x12c600187850f02 0x9aa20bc3e1082d 0xf8c47744b38006))) (q (q (w 0x12de0998b68896b 0x1a6c03983751ab1 0x9d60348274897f 0x23ba262c4b315dd) (w 0xc66e44cd81f2 0x8a40cb81c289b3 0x13761cd81f8832f 0xfc432882a11639)) (q (w 0x139c3298bf889c3 0x1746d4828f0176 0x13a41eb8bad07ba 0x374450b83b90bb2) (w 0x14e274805289cb 0x8d621082351b05 0x1762275c4d10b99 0x55c02c44f189aa))))) (q (q (q (q (w 0x13441ca4059801a 0x4ac14e830889f3 0x14461ba8d348257 0xb8228bc3e50f0d) (w 0xcb41da828f0476 0x147e04381908a3b 0x68c0d280c90871 0x202064c21b043e)) (q (w 0x23242604081814e 0x86e1dd854a834b 0xeca260c08309b9 0x15cc24e44dd8212) (w 0xe942a88244893b 0x1e2c38782e90f62 0xc5c14b81f8848b 0x173a02ac2bb00aa))) (q (q (w 0x1d8a15dcfad0c32 0xb72174c73317c6 0x11a43b482ed052e 0xca41e18733092e) (w 0x7b601e81ec85bb 0x14b61fc82bd1ecd 0x4c00c801d0871 0x331c30a86050027)) (q (w 0x1e5c43f80cb0033 0x134451c849c803b 0x40dc23e85cd069e 0x394c04c817b0872) (w 0x176c019820f1132 0x15e43df87931cc6 0xd4417a40cb8bb2 0x2f1c636834c82f7)))) (q (q (q (w 0x11dc04042f58e5a 0x1442df8aff0722 0xacc6ea83a3049e 0xe8424b40818012) (w 0x15e41ee892d1b62 0xd362ec8f131ca6 0x3c4a1a7c4930f89 0xd462ec87c50af2)) (q (w 0xe460ab82690955 0xf742e58ea90529 0x242ec8eab1ca6 0xacc6118012852b) (w 0x15417942b38746 0xbce301864a80ab 0x326c3ae85a30025 0x1cb437383f90732))) (q (q (w 0xa468480128743 0x96612c802985aa 0x10e214dc29b0851 0xbe203dc07b010e) (w 0x1bac56643a389aa 0x11f67f785288853 0x7847a54535997e 0x14de19a8b0e83c3)) (q (w 0x3b8a29cc2431321 0x8fc009453b8b06 0x14f60638012847f 0x123400985a312e1) (w 0x12363eb83e70476 0x6c00880170871 0xe2c1bf83ea8023 0x5e23b824b0942))))))) (q (q (q (q (q (q (w 0x12a200dc47706a1 0x97460f437f8022 0xdbe2c3836e84bb 0x81c0ff8623033d) (w 0x7fe441837a833f 0x1322103c3971edd 0xca400b437b8ede 0x154c2de401781be)) (q (w 0x2a407688a7066e 0x1f3400e40ed871a 0x12a61198d5e803b 0x1c44264c5af0025) (w 0x1f5c739876705ea 0xa2400942f58dce 0xa2639687d9093e 0x1f6c1d08dd30101))) (q (q (w 0xe8639d8f0a8103 0x1f2c122849f0025 0x1d9c6fd42459886 0x1d74144453f8a5a) (w 0x1f6439683f90513 0x1f3400c45458732 0x1dc0b1856c8033 0x11f22a5c4f3057e)) (q (w 0x116c2f286290bf6 0x151c6e18b8f1796 0x154e11985930d5e 0xec41d98d110059) (w 0x2144148ed910ba 0x2304357841b045a 0x2504599894b195a 0x9f440a402d9cf2)))) (q (q (q (w 0xd7a116c56f0e0e 0xaf423d80c50702 0x156477b427d8e76 0x3ae4202874a86bf) (w 0x3643e38723124a 0xdd42448f4f08ae 0xe0605b831681b3 0xd1c1b281c50f7d)) (q (w 0x398c00941c58ed2 0xd1c61542d585aa 0x64e2c581928763 0x2f6c4028183196d) (w 0x5dc6fc80650212 0xdbc4a58c8920c2 0x1df44a48b79080e 0x17ec6f940658d62))) (q (q (w 0x101c0fa80648307 0x252c644906106de 0x1df44a48b790306 0x2642032c22f0d62) (w 0x26da1d9ca6b0086 0x101653589db0682 0xd56197887306a9 0x1f5c05e8195047d)) (q (w 0x1f0c3c88012817b 0x1e7a0cac7d70066 0x1cd41d2423f8826 0x4a122cd27048a) (w 0x7d2244c7911156 0x32245ff8cef0b16 0x2de411784071296 0x252c0398ffd1292))))) (q (q (q (q (w 0x5ac06741f5845e 0x33e1b682470f5a 0x5ae00480dd0bb1 0x1f1c29287231395) (w 0x1e2c3cb845703e2 0xe8c65b41f18bca 0xe8e09d898f0bc2 0x19941bb8ec502a5)) (q (w 0x199c33580ef09aa 0x173c41582f91d22 0x5cc08281bd0a4a 0x1c8c3e390370746) (w 0xd843f986f50e92 0x7c48038f270816 0x1e5c00289db19de 0x17942f98a7b0f16))) (q (q (w 0x320c4a58c891182 0x251c49b894916f2 0x7cc035806700c6 0x164c5358e791b86) (w 0x17820deca7514fe 0x135427e82f9991e 0xdde03787f686c3 0x13f65ad84b90755)) (q (w 0x149603b80831229 0x17fc5b084fd1359 0x320c2e989f30b16 0x13f62f285f316f2) (w 0x3d2c1bc829701d9 0x5ca004c00908f6 0x7c41d18e811546 0x17940f9806700d6)))) (q (q (q (w 0x38ac6e18c690b26 0x320c4a58c891182 0x90c1b78947126e 0x3b63be894916f2) (w 0x4a0b9ce370a69 0x310c67e81f18c12 0x68c21c447b982a 0x2ac03b808303ca)) (q (w 0x2ae1cd84af0c32 0x108446385ff03ad 0xdda0ebc94916f2 0x252c65681f309ba) (w 0xd8483b43778b06 0x5dc40e81f317e6 0x2524641894b1912 0x155e3e786ec8a6b))) (q (q (w 0xd322aec0a5114d 0x1aaa1a6c0110fb6 0x101c1d185292006 0x141c0138c690306) (w 0x164c658822f06de 0x320c53d8a7513b6 0x143be894916f2 0x29d45f589b6804f)) (q (w 0x60c0848b4a8abf 0x1aac203836f02ee 0x77c4a48b79045e 0x77e3be894b1912) (w 0xe1429280af03d1 0x276c0b081630dfa 0x29d465e896d03be 0x1df44a58c8914f6)))))) (q (q (q (q (q (w 0x44241813b000a 0x26dc1158fba815f 0x38bc3e789db198e 0x4453a8a831b9e) (w 0x178407f82c88457 0x194c23885790eda 0x309c3e78deb187a 0x157207fc0110f16)) (q (w 0xe8a164c3970a4a 0x101c63481f300d6 0x2de4641822f03be 0x77e2c9877d1292) (w 0x4ec65e82c912d9 0x92c0c58d73122a 0x77c4ed846b1d36 0x322453d8a750abe))) (q (q (w 0x158c002877d1296 0xb265a187c683bf 0x13541ee8d7d1961 0x83472843a38022) (w 0x29aa238c24f1d56 0x1dcc076c9db01da 0x15863b98a708abb 0x13cc2f081630aba)) (q (w 0x112c1c2455d9ba6 0x3b463a8dfb12da 0x25245bc878b14d6 0x443be8947126e) (w 0x26dc76b8a6a81db 0x252c65687730897 0x157407645658efa 0x186c3b98a7f14e2)))) (q (q (q (w 0x251c49b84290aca 0x374c2388e890efa 0x154a076c27b06f6 0x2a0c53589db0836) (w 0x40b43b9800514f6 0x374c5a0827b0ac2 0x75a2a9c0ed06f6 0x344417f41d7847a)) (q (w 0xda4033830509ba 0x90c18e808503e6 0x164c01689a50836 0x29fc5388a8314d6) (w 0x252c65688c1000a 0x14dc1bd8dd31d12 0x154c3be89411666 0x3b613d877301da))) (q (q (w 0x3b40f9c77320d5 0x35aa076c37b1ba6 0x2a0c63189b70a46 0x8e46e981270ee6) (w 0x994111825d09c2 0x4b40ab80870322 0x3b413d837b049e 0x9f42178384824f)) (q (w 0x1bc033896d004e 0x178426a84f30a0e 0x77c2af80af0906 0x29c44c88a830b26) (w 0x3b411c8dd314fe 0x1df44a48c8306f6 0x9ec3b98011024e 0x9e1bd8dd303e6))))) (q (q (q (q (w 0x29ac631894f14ed 0x174425c87731506 0x4b427080510c06 0x2040ee824f03ce) (w 0x9c1bd8eab1ca6 0x660088018815f 0x276c0d685b10895 0x132c3d1802d12da)) (q (w 0x2a0c53d85db0276 0xb60088eab0032 0x1f6c47e8745136d 0x39e44a58cad005a) (w 0x29fc53889911506 0xdec75580191ba6 0x663b980af004e 0x144016c6990871))) (q (q (w 0x64354848f09c2 0x374c0138e531d56 0x2140c9401986f6 0x71414e83cc804f) (w 0x1fc45a0832d049e 0xdec3bd8e8908e2 0x1dcc1d940858032 0x21600c808508fe)) (q (w 0x646bf87730379 0xa943be894916f2 0x9ec2b0808502de 0x2be816837b1ba6) (w 0x1d3c3a483690459 0x90c6bf8dc30b26 0x112414b831681db 0x49e00881230356)))) (q (q (q (w 0x55e231820b01cd 0x2de463a80ed12e9 0x1df44a389371292 0x2b1c0e689788357) (w 0x1df44a389370356 0x2bb41818ad08357 0x17c40ab81ab12fe 0x3a4402885bd0656)) (q (w 0x133c01e80370972 0x49c18a84e107be 0x250c1d287f30dea 0x174c05781ef08ce) (w 0x641bd8dd30cee 0x2143be89491906 0x3794008820d0f16 0x2a0c0c18172824f))) (q (q (w 0x179427e877306de 0x23040028d7f1b86 0x1df44a48b791296 0x9ec2148561205a) (w 0x251c49b816f054a 0xf7c18a41738efa 0x17844f681610972 0x17942a483a316c2)) (q (w 0x35fc6e180ed0be6 0x320c00c86770ba6 0x250c0f7894916f2 0x1df44a389370852) (w 0x3b6121837b1ba6 0xeac18a84cf00a1 0x14608f86fd0906 0x3b456a81d7137d)))))))) (q (q (q (q (q (q (w 0x9ec3be837b1ba6 0x374c00c8173000a 0x2c52076c08506f6 0x3b44e68aed03ae) (w 0x374c0b9894300a2 0x1df4002801906f6 0x1460938de5010a 0x20c053838d01c5)) (q (w 0x5842bf83150b86 0x3a6c10782151e96 0x4427685e10e72 0x64057817281c7) (w 0x1ce40e780e3010a 0x37941bd8dd300a2 0x12e46668a7680a3 0x8041d584df0476))) (q (q (w 0x17fc65b89b7119e 0xdbc63481830be6 0x29ec1948005080e 0x2be11785930ba6) (w 0xa5c172821905b5 0xca410080df025e 0x8ec70a40e38022 0x2cdc53b86f507e2)) (q (w 0x26dc2ff80ed9c4e 0xafc27980af01c6 0x18fa023c677008e 0xf2c4db40af81da) (w 0x11c05785f30bfe 0x2a0c4ed8593045e 0x11e1948a7114ea 0x86415f84f305b5)))) (q (q (q (w 0x120c1e5829705ca 0xca410080df025e 0x1ce416440e38022 0x4bc0718297031a) (w 0xca41bd820101be 0x1dcc02340e38032 0x8e400c80851ba6 0x11e816805106f6)) (q (w 0x3b62e78a2516c1 0x17942f985fd1906 0x1df46e18b8f1292 0x2c3c4e88455046e) (w 0x49e2c980050ba6 0x26dc2ff8237015d 0x642c981270ee6 0x250c0f780e30472))) (q (q (w 0xdec6e9856106f6 0x144023808504f6 0x4e418a4047a05a 0x3eb43c88e47051e) (w 0x8ec32887110ce2 0x11c34886a909c2 0xdec6e98019052a 0x2eb45df83228033)) (q (w 0x446e8849b0352 0x1462af8990808f 0x23045998b79004d 0x25044a4845b08c2) (w 0x8cc3be85471296 0x29c453589db0836 0x9e3b9800514f6 0x642a2847b1b9a))))) (q (q (q (q (w 0xdec13d80111ba6 0x2be23d8dcc810b 0x13c0ff40e38022 0xcf41bb8b611102) (w 0x269418e82910b16 0x29ac4c8841b0486 0x143a185d314e2 0x25245bc894b1182)) (q (w 0x1df44a08b330a6e 0x1dcc008801908f6 0x7bc6e9854501c6 0x204418b83191682) (w 0x64042853f0e5a 0x13e13d801106f6 0x642042cbf90175 0x2c6c04384c104e6))) (q (q (w 0x147400984391b0a 0x91c1968eab1d52 0x15141fc8213072a 0x6742968c7a810f) (w 0x38e008872d06ca 0x40c723829d0341 0xce463d8317068e 0x38c22b848502a2)) (q (w 0x4bc6e9854508f6 0x1da41b240e38022 0xa5c81b82c105ee 0x162c097852901c6) (w 0x2de44db8cef080e 0x252c4a481d71182 0x29ac4ed85390efa 0x37340028a7b14e2)))) (q (q (q (w 0x13c043847b0a8a 0x441bd8dd30032 0x4a043c27b0ee6 0x1dac1b287110166) (w 0xde421c82f700c2 0x26dc1e0811f0dfa 0x14535877d03ae 0x37343b980111286)) (q (w 0x1cb44088317052e 0xfe42a280870a7e 0x6423d804f06f6 0x62027c27b0022) (w 0x3482030c011015e 0x10e427080878ee6 0x374c10985db02b2 0x1e447d684888167))) (q (q (w 0x224c03f845706ca 0x1a4423d8d210ca2 0x374c00c8545009e 0xa943b9801106f6) (w 0x13c1bd80610166 0xdec00c85451bca 0xc5c14d808680c3 0x18429f872d1022)) (q (w 0xdec6e9804f0032 0xaf41c040618022 0x4419786510902 0xdec6e98061010e) (w 0x1fe2027c019009e 0xebc0bc40618266 0x21e007843680ff 0x28e419990370722)))))) (q (q (q (q (q (w 0xe0c174849d07ce 0x83c3df86130f26 0x3c4c1a887331132 0x17642ed811d08f6) (w 0x2ce00887d70052 0x38e00883f905e9 0xf407340b38166 0x123417482ef09a6)) (q (w 0xe0c10b85cd04da 0x83c3c983dd0196 0x1efc30980b305ba 0x362429587331132) (w 0x3c4c1ac83510cf2 0x394c2ec802901c6 0x13c3eb811d0bb6 0x66008801908f6))) (q (q (w 0x368a027c0ff0aad 0x29fc535841b0486 0x29dc25183f68197 0x1dcc6ae8a7f14e2) (w 0x4b427584711b9a 0xdec6e98019049e 0x29ac121896481cf 0x264411580ff8b26)) (q (w 0x25245bc8a7f14e2 0x39c3be87730207 0xdec00c8dd31aba 0x74c2e7412784f6) (w 0x29416b842f004a 0x90448a896d0266 0x250c125818b0972 0x276c235900f12ca)))) (q (q (q (w 0x14403285930196 0x1453f8a711322 0x2304093877b06a6 0x10a44a48c831296) (w 0x39c3be8947126e 0xdec6e980191aba 0x9613d87730022 0x9c028c011015e)) (q (w 0x9e5a080190d6a 0x19627b850105d1 0x1cb4755849f1035 0x1f64234839300ca) (w 0x10e409684eb004e 0x17642ed8e5302b2 0x4401280190ef6 0x692013c5611d12))) (q (q (w 0x160c5288cb7009a 0xd842c582910212 0x2ffc610906112ca 0x322435a841b0486) (w 0x2ccc4a58cad10e2 0xfdc4a48b791282 0x2ccc19a8de50032 0x1400c83f71282)) (q (w 0x1dcc202404d8ac2 0xfdc5f5800503ea 0x1dcc53d40658022 0x158423f801900ca) (w 0x940288027009a 0x946e9837a804b 0x102c82d402584f6 0xdd41f782ad1736))))) (w 0x11c44d38f5b0b26 0x1ad401284470f16 0x251c49b894916f2 0x13c01907ee)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2040039),(2,67),(3,19647332235236435579551764),(4,326708294684937764757521586132118898376744),(5,381133200089176659812239535760146604113924),(7,86871620378757),(8,163),(9,14631420108),(10,136354811420792),(11,7121172883013231869992),(12,14429397032),(13,9445768911864508981407),(14,16980435169),(15,1153058959668330695),(17,1261025489527685125),(18,123159731707957),(19,4868350300882329304318153352355864),(20,140753663434912),(21,10773348923201055662093),(22,8523427206779433435268),(23,15100780596),(24,7674638256168252850309),(25,132506252337342),(26,48967362466157735038820404),(28,15369576601),(29,13422616648),(31,14362288182),(32,117658347577367),(33,12953264180),(35,118210990497949),(36,5132046386948660105942762339450932),(37,616562146253667680506291388469),(39,9335133491665869217845),(41,118210989990023),(42,4705979597358883394684320961953832),(43,1117018615159128116),(44,968380033025499176),(45,20771337619650504671431755893536186393),(46,125907571359796),(47,125732454690528032190963780),(48,125908846616709),(52,136901613223976),(54,9187559536326473875604),(59,79723788034088),(60,16644841673),(61,84122438541352),(62,596749666750392611810372001844),(63,84627058114512158158168072),(64,8523409190180424458280),(65,79723788017704),(66,76170665572970779236335764),(67,68916151127317860012187701),(68,138548733771828),(69,110510113595432),(70,309519165776233375327597371445),(71,138555177050236),(72,123709689569481),(73,110511187370024),(74,14430027799),(75,139103321989175),(76,14429659283),(77,9445872508401780211927),(78,77379738971041050643849416),(79,7932964730244871258176),(80,10330469445491778330632),(81,34154552751087973879250964),(85,596749062287482804495986073640),(88,309519165702405851790893645853),(89,1085491219683254312),(90,108313439240333),(91,15168135220),(92,37783101282034713646080029),(93,1135030266030686356),(94,16980517089),(95,139101375537204),(96,77380034154964029885546548),(97,11806208971389683359769),(100,470469204716153676760165302404),(103,9482765982802283536436),(104,9445872513900076630236),(106,3732404118460760474107254697328692),(107,69521536631054379802312838),(108,33618106118145504265435286463530959714763525062685),(109,983009018693486852242999001106),(110,1139528916715233442),(111,106115556941876),(112,58337201673478512206553230),(113,1085494518890553384),(116,11806479192864682352657),(118,3657621685634780736018879772530469510761168926),(122,9335137974922920607796),(123,136903896260808),(124,136902151184436),(125,63144820480370397701593152072028954656),(126,136902150586440),(127,62644230494832076697082851841427185689),(128,1753143),(129,513185690700440876265722260134707132284969),(133,8523422700979776364692),(137,70126220915305778919956615),(138,34155881083301065054822429),(140,67297846542059583574449078414430363654),(141,9335079445721493610551),(142,15101255881),(143,968361341596360756),(145,10000425012),(146,1153058408905760928),(149,6936804518167793008680),(151,10537312308),(152,512562792903111433488352452660),(154,279805884528803071295477833760),(155,10000310324),(163,29319661219451688064376857),(165,20771337619650504671476792990126907417),(167,136905305628891),(169,8560081975006121230376),(170,9298244508218461790415),(171,34563498022873369502708616679178412072),(173,140754468659407),(174,9150553418602596302968),(179,117658348617879),(181,139104328802505),(182,136904298405940),(184,77380587633869427754631340),(189,7084346956006177234985),(190,131948912115776),(191,1135045109840314516),(192,9150242665829321605160),(194,136904767930422),(195,7600959365715521052805),(197,968380033428332691),(199,1085491218744598681),(201,479138343962291096286975437379767795712031),(202,132506252312766),(203,25942836127355921462632722268036149248402267545620),(204,29319845655362828647956497),(205,1139547059999326328),(207,389329885011952274136308944037612114558990),(208,125357748551812),(211,477901982886594815883943747725),(212,986406529384333469),(215,995397782834741403),(216,257513593465923039463133675537),(217,10810269444492654731308),(218,4462669912998103529001676059066508),(220,117660630065216),(224,89464311009554755215458329),(228,11806479219254303629329),(229,279803768724151304958333386777),(232,8052809881137044388154088483897365),(234,7231727227970198937652),(235,13909408034861166895133),(236,136905372770497),(238,1139542662220816518),(240,38219361853494930017520775443258777745),(241,16644833376),(244,4462608014786254088084278891085960),(246,341682879392931489153389172321178008846469),(248,139103053660364),(252,8560118009300698333224),(253,1261090910469521416),(256,869295894159401012),(257,1085494516742758562),(258,139101979811892),(259,58337681405931762861875240),(262,139104328851662),(264,16711860310),(265,127008022667399),(267,9261130317296189997108),(269,136905372401704),(275,1052283189273656539128162230280),(282,37783101282017119312257049),(284,1139542662623977665),(285,125905154768936),(287,1711436584052023349),(290,1139543212245139508),(291,10268876852),(294,279796514173050877211459133460),(295,131955824992388),(296,633900865099130606520534139042),(297,8052809881137044388154088483864581),(298,623993717859756210052324884622),(299,16108011632),(300,1153054010859069599),(307,1040445326866243729),(309,15436873824),(312,139104932995273),(314,136904566013992),(315,14020088505352818434077),(316,132506251894929),(317,15033376864),(318,1040427731861512232),(319,111225344855152483302187025),(320,16644882487),(322,18135842793220184280825864),(323,136905372147764),(324,633898146676441623363447169200),(326,80273342496881),(327,12013690932),(328,14020088499305101885472),(329,10773132750418941878276),(330,1080990919263182900),(331,95118829191208),(332,95118829854760),(334,90718635196456),(335,240182432915918712263783161878),(336,125905155432488),(337,711654513232584737),(338,1008893188150665249),(339,125905155432500),(340,711654509541597217),(341,1026915284114505769),(342,1008892088639037473),(345,8486515702033475444889),(347,262474118076930293647676858374),(348,4612194980714175078429),(349,8449590683741197672596),(351,127004801294376),(353,95668719894569),(354,1008893187613794337),(355,126455045472297),(357,864792843481686057),(358,72845418376549429549342860),(359,136901614051380),(360,279805884528888644087987830792),(361,9335137989764381401140),(362,1153045214296465568),(364,257506036793989633953746829320),(367,9150296712871999447073),(368,828760198978109492),(369,828757449729155124),(370,846777896961998900),(371,9150287705672744706081),(373,132506252443856),(374,106115557072948),(376,6789194543930004275240),(377,1153045214363517088),(378,8892375605650248097954),(379,846774597487591476),(380,10331145064051032399880),(381,106111194005528),(382,1139543210634780829),(384,10330424401798990340103),(386,32038858770779428822024222),(388,846777896022474804),(390,1878069771674361948),(391,136903627751624),(392,103916265185332),(393,64983932205336275280199705),(395,102266259734690),(397,96725429056282854917668884),(399,707149264204210309),(400,1878069770264682541),(402,119860593139845),(403,1085494519159013581),(404,106115287646248),(406,101715093651496),(408,1085473625686343855),(415,86440004095051986280595478),(416,1085473623941308573),(417,1026944424528330884),(419,12550823988),(420,139103322169506),(421,257515709381282286892631638024),(422,69521536631058230844784692),(423,1153052359444078753),(424,1153047962874085566),(425,1116994422614433833),(426,1085494519158792233),(427,123159664394295),(429,140754199715892),(430,61151141169391593008353158916802420753),(431,1135039063399112893),(432,84632739837807444093042713),(433,1000352269719158940293994381341),(434,9298285040065083605182),(437,139100905775156),(438,14765203508),(439,12987016787981033013279),(440,64983600087381754842972185),(444,851275997957562420),(445,1884281),(446,18740379517029239962648584),(447,123708011643039),(448,1017909184841400372),(449,1085469776657268776),(450,66497856770734981546819697),(451,1878069768452743188),(452,1085469776657268881),(453,106114751766568),(454,97318390079528),(455,76473450452714096868393024),(458,13154590772),(459,106114751537192),(460,132504104607784),(461,132503030603816),(463,1116998273120534569),(464,1044962122311000199),(466,1139514621251829812),(467,1022420481855488052),(468,139104395567156),(469,120959433678900),(470,136901614051368),(472,124259512311860),(473,35187996393496),(474,125357748543540),(475,127008023109782),(476,13489971252),(477,136905372803112),(478,869298640253255708),(479,279807093712908614959100010513),(481,8892199939422029086772),(482,14765236276),(483,7268863942936511954996),(484,968358592548855860),(487,13023694080253842677785),(490,72844311508854062303027252),(491,990901330301206580),(492,6789122479187865673780),(493,140754468184116),(494,896305396288897076),(496,136904835899432),(497,136902151184424),(498,136904835670056),(500,1085471975814823988),(501,6420241645857945133108),(502,8855486620552901754921),(503,16979828788),(504,128108608659496),(506,14430052487),(507,206716306792489),(508,132506789404712),(510,16107044967),(511,69217939977452939333476404),(512,76473745600603882924556340),(513,128108608430120),(515,12987070831177366765599),(516,1139536060789006388),(518,8560320698773867495464),(522,5756068781163868618805),(523,136904566841384),(531,532348372884477288111176679449),(532,13577884612119143186529),(533,1000352269719158943043914375200),(534,8597083561640567406644),(536,8892362092100639424552),(537,136898996650116),(538,103366442246196),(539,68916151118308461666926645),(540,9798992004),(541,8449626711987856973876),(542,139101174472756),(544,123709756219444),(546,77378373754336014173110312),(547,138546787024920),(548,103365100068916),(550,74961518288809287799062648),(551,16712081448),(552,15034138720),(553,66498484149187421605634182),(561,7674624745369370665000),(563,8855477610052696006815),(564,132504104566946),(565,106115690315806),(566,1013422629590343732),(567,869299742987010207),(568,1139542662623977625),(569,14429708435),(570,106389641527147772424486943),(573,16980517026),(574,2292174755704676234238833057022001),(576,1085494519158644788),(577,131956228079773),(579,279803768724151291762180300820),(584,86321931657268),(586,8412152194057900466201),(587,137454926962849),(594,309519165960660268822827368477),(595,15436283928),(596,29318849472630557497352212),(598,126035128889807458126962729),(599,72845344589573134576918664),(600,9445854494003203473561),(601,16711942240),(602,16711688232),(603,118208372908181),(605,16711352344),(606,10201530392),(607,2292167322926026110192649513467929),(610,15033368672),(612,1085491219885859022),(614,16711688244),(617,1026932878649892996),(619,5030515478852723785504544193970192),(620,136904230830135),(621,37782916774043986845671444),(624,127008962027560),(626,8265109729453152141364),(629,15369142405),(632,1761351),(634,37782658398028115235643424),(636,125904350126132),(640,9150634525732254580777),(642,812186592599971412728172576772),(644,99135754491495030840434713),(645,14362280022),(647,1139547611096883252),(648,279805581116707001826910928918),(649,1753174),(651,136902688047144),(652,136904768167988),(655,6789122479188067000360),(656,62871780468309880617443461),(657,1134992872098414645),(658,1080944184649654312),(659,980563370873363775201135149088),(662,1085494518957334568),(664,37782916796559235733495828),(665,932334193106534532),(666,4203983132865257456862888678245455530777706502),(667,1711506409751666741),(668,684600474036781089),(669,12986944727638216351775),(670,981896879624298639),(671,1085494515534651432),(672,1878069767647240212),(673,2150175606465101724096830399414301),(674,1085494518219284520),(677,8523364123394603802664),(678,129661463572743782413180940),(679,16643981415),(682,16644882552),(685,99139849817311376539197465),(688,13422764104),(709,12987070831176427577376),(738,1711436585126076507),(755,136354877866039),(768,1085495069048881318),(782,9298167939323382669445),(792,3164432269724704623774054180462616),(793,15436677192),(795,18777455051249496808386898365258080264),(809,15436906723),(820,128106527760532),(825,309519165960660268824102510624),(828,126457260597391),(833,4612172457768235859988),(842,131951932645510),(843,16712081640),(847,4612122911576070422557),(869,13825712261),(883,132506655138011),(884,72543150154257864512987270),(885,13577884560991651110985),(888,30225949706249592599789572),(889,99139259480959275338375193),(892,8117414157133750182035),(894,14698143901),(895,13134644787616005333065),(896,118208104431762),(904,1044962122311327951),(906,8892375605649576943782),(911,1135039063399170220),(912,1135037413527748780),(914,500914421643819640010504582637496452988972),(972,239478005799084820490659234402112782990398207102697478),(1020,125908846542981),(1023,12987070831176628543513),(1024,1823994134176776196),(1030,106390084321065883868045337),(1032,15973441695),(1037,1026940575633965204),(1038,4464580457792821952520),(1041,118209916444825),(1042,1139536612759691426),(1045,19949194611137382822494212),(1048,3350805),(1049,19647073881740212246355976),(1050,10330505474288394600455),(1052,1153054007302045855),(1053,563003284097843229),(1057,3514649),(1058,235299515310100),(1061,1265545583842869270),(1063,11806353092076257116189),(1064,3514653),(1067,3514655),(1068,3547423),(1070,3252517),(1078,3481897),(1080,3547433),(1083,1783483730447679532),(1090,2150098843603716459575852614696964),(1091,8523422702630050791572),(1093,126456722620471),(1094,279796513545776008663348224020),(1095,29319845655362830996938769),(1097,1085494519158989007),(1098,114912858194099),(1099,138555176222816),(1100,132506252443855),(1103,3547447),(1106,4612100378732580282393),(1107,7637744768020833730696),(1108,111225787599528250737033264),(1111,118210788794503),(1113,257506036793998641153001570312),(1114,123709018079389),(1120,3547457),(1123,12987070831177568362525),(1130,309519165702320285048851537928),(1131,3481929),(1132,11806479192864883712025),(1135,871608923411475771952847912968),(1137,62569032400989367489888392),(1138,37783101264017566357487648),(1141,3318111),(1145,16711688345),(1148,16913318012),(1150,140752589430941),(1151,563000535318700052),(1161,37783101322570960462381136),(1164,3416421),(1166,3481957),(1175,684627416702812184),(1179,3481969),(1182,136353804386328),(1185,127008022716551),(1186,1026933978161193108),(1190,10330505465492771381255),(1202,933471773221264109028782637081),(1214,11806479219254303899693),(1223,14647012049144898576388),(1227,1134992872366907445),(1234,96718677692073663508422681),(1245,5829855710173934837784),(1246,1026930674324283433),(1260,29319845686869884097708052),(1264,1153054010859167904),(1276,1441187618040832017),(1278,31435797822528365793714184),(1287,435579043268545366038795617218795504050182),(1288,4612194975767178092576),(1292,14942159953224739758086),(1300,136355548889175),(1309,1878056573977665577),(1315,1585388571379499040),(1320,4464440867097980248089),(1322,1117012568181407864),(1323,9187491968584946090036),(1325,117661166936136),(1328,16107880560),(1335,1121528813467697359),(1342,13577312602189103489072),(1347,4612194980714644938793),(1359,13134644792563942072388),(1360,16980582584),(1363,309519165702428384634585186336),(1372,1387190607235522613),(1375,1116972980930379896),(1377,13490135173),(1407,17181663422),(1411,4612122903329061986333),(1412,1711436585125814331),(1420,11806208974138932191261),(1421,14698127508),(1423,2892057),(1425,139104932995301),(1426,106115691282594),(1431,3383607),(1433,3416445),(1439,137454457315518),(1440,14429708441),(1446,1387177409069359124),(1447,833250051756654632),(1452,3121473),(1456,262472003637517751443241058334),(1460,118208372842628),(1461,16980582632),(1465,14647043593583743614985),(1466,141295566651456),(1467,138553901154359),(1468,3514721),(1470,15435751478),(1471,30527775301255134706008105),(1475,127008023060630),(1477,309519165702428384634584989728),(1479,4464580493531446640672),(1483,8855446083207580754120),(1489,262470492037476332793191841836),(1494,7933005284632488460420),(1508,3449209),(1510,139102986657946),(1512,16980385980),(1516,1135030266232430748),(1518,689119468974743604),(1520,3449161),(1524,563000534983155732),(1526,563003283292323869),(1527,4612100382582011887636),(1532,124259646791858),(1533,136904298733752),(1534,112713432014996),(1535,10330505466592283009046),(1545,1121498015665127448),(1546,16980517069),(1549,10331144990933307826196),(1552,4464440851152645595156),(1553,126458535796936),(1554,11806479192865823432736),(1555,139103590424738),(1559,1067478469435760772),(1560,990860643672752181),(1562,711652310518341665),(1563,14647012062339038109700),(1565,1139547610292166844),(1569,16980517071),(1572,11437274089914821238809),(1574,3925101313739088702876491449669232917922283552),(1575,194072191664188),(1585,1080989263283986486),(1586,10268778629),(1588,12987016787981905764384),(1592,564563529583925776382690467982),(1597,138000387637410),(1601,3514697),(1602,34155733401252737667211269),(1603,279803768023161519357078847496),(1604,3547417),(1605,7084252354570109820981),(1612,252559716987521837668862312452),(1614,1396146124343336982),(1615,842261101920100502),(1617,136904567234744),(1620,279803768023161519357078741012),(1621,99136086609449551411879961),(1622,3547445),(1623,257520848017045989605989679112),(1624,99136086640987943144570948),(1627,14610298737421724516418),(1630,10330613570575056158737),(1634,141303955292272),(1644,14765711522),(1646,126458870366263),(1647,29319845686869884097691656),(1648,9335097462319832473764),(1649,864776896871931929),(1655,12986944720490987782175),(1656,3449113),(1662,139104395952290),(1668,1153054010859184288),(1669,229252201357332),(1671,1044949476249747589),(1681,932334193576419462),(1684,1044962122310688903),(1690,255035295425001063863829135382),(1695,1445724207446794300),(1696,138553901154391),(1700,16980385940),(1706,1134992872366907446),(1710,1080973869852729385),(1711,19647258425753687946420244),(1712,1085494517682479270),(1715,900806791725064255),(1719,1117016417478754424),(1720,1878069771674361916),(1721,7933032301282316247190),(1724,9150296695275450998807),(1727,106389641527147772022104089),(1730,108312969494662),(1731,99136086640987943144554504),(1732,1035942826683719814),(1733,12986944728737324933137),(1734,17181941950),(1741,10330361346456203501573),(1743,8782540868951955669640180626825224),(1744,1753209),(1745,11806425149670160670752),(1746,139104932864184),(1750,16711950520),(1755,14428987415),(1756,1117018059497611305),(1760,7932955723595909308551),(1761,4464621025928227135520),(1766,16912449657),(1768,14430101705),(1769,15503909065),(1771,9445872512798282973304),(1776,34156139369260889183625233),(1780,1605653),(1782,12986944727637813633041),(1786,130869688240410236721250326),(1790,16644751480),(1792,828750302635262087),(1793,1802261),(1795,2031830),(1805,9150553421901131186296),(1811,1589839395522650204),(1812,16980517102),(1815,16980123805),(1819,11806479192865621934111),(1820,623994626140793147029368209580),(1822,14020088501504192159789),(1826,13134590746619634556964),(1827,137454457495730),(1829,4612194980714980483113),(1832,1802373),(1833,1761415),(1835,76169411045737387634442396),(1837,10330613566177009647636),(1841,1153045214095073440),(1842,9445818447060484243615),(1843,1153054010859290825),(1846,9335137998564367016093),(1847,1085494518957596873),(1852,206716307120201),(1856,1000352269977598010409617891360),(1859,1153060609606557853),(1860,10201538584),(1861,15369576596),(1862,1139548160517439645),(1864,1080994217999245484),(1869,118211392823431),(1870,16712081609),(1874,16980582590),(1876,1679508),(1877,15503909071),(1880,16712007905),(1883,136905372737720),(1889,11806353092075787255839),(1893,34156213174255431426113604),(1901,16979828889),(1904,139103321989273),(1907,136349642842136),(1909,208924121587804),(1914,123709018349728),(1915,1135039063399170237),(1917,131957302001805),(1919,42540427933789595410040237834620043424),(1927,7047219245488460496928),(1929,126458267287752),(1934,968375085223272584),(1935,16980385925),(1937,2109610781212689651809977171755033),(1941,14429773959),(1943,8782540869556344792471200375939080),(1947,111225344855152482161532969),(1948,14905446628856175190060),(1957,105014904504479),(1958,14020088505352482988085),(1963,626464157218677831915835392145),(1974,8117414157133615865989),(1980,2150175607069896720337864199553028),(1984,137455665160351),(1985,1000352269977598010409147957277),(1995,12987016787981905371153),(1998,1884247),(2002,11806425167262682431505),(2006,125908712800453),(2009,140754200338633),(2011,9150666049822886010953),(2014,12986944719391476154397),(2019,10330568516987066195975),(2026,1080990367828746281),(2028,10330505479785952739345),(2029,8560226109437932413063),(2030,10330469431197724491796),(2034,8486186851289075605528),(2035,4169401060404111065105),(2043,30528070408617470642561044),(2054,10330505479785952755729),(2057,2031703),(2058,16643981399),(2059,136349643104280),(2061,69823804943402543954854023),(2070,16107118704),(2071,9150485859658302169097),(2075,105565935476894),(2081,16712081637),(2085,126454038454296),(2088,8486511133003174191143),(2089,8855473093258928529472),(2090,7342659913237203697799),(2092,126456722808896),(2098,435580207154399965940830382033066233430045),(2109,1157564208629350464),(2110,277330607474187983474303238160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743024 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30841808a0f0a69 0x322446086b50486 0x6403983f71296 0xfbc6718964809b) (w 0x13454b8a9b0b26 0xdec013816f0206 0x1ad400280250dd6 0x641fb8947126e)) (q (w 0x2a6c0268a82804f 0x9c23d8447161e 0x9e0088005004a 0x176c565813b1a69) (w 0x11c476d8d670552 0x2b441ba8a711682 0x362028c01108f6 0x26fc32a88c1126e))) (q (q (w 0x1254121894b128e 0x1444cc877d07de 0x1e2c23d8d5d15a2 0x2b345388ad51512) (w 0x9400c85d3004e 0x225401840278022 0x309c6e6403185ee 0x6417d85d3092a)) (q (w 0x9e0088025004e 0x17406e8495088d 0x174c0138e530bb2 0x9e00880250032) (w 0x135425c8cb12059 0x252464185d9072a 0x94744801907ee 0x1462b080191aba)))) (q (q (q (w 0xffa032c0ff14fd 0x27740b1803503a6 0x8bc2f083ab025e 0x13544b784b919c6) (w 0x32ac1ae8d8712ca 0x1940268a970b26 0x174c24a800500e6 0x252c438816f073e)) (q (w 0x251c49b89491906 0x443bd80190efa 0x251c49b84290ac2 0x357401280510efa) (w 0x38401840358032 0x120c14680c7054e 0x37c097816302c2 0x17841d589db08d6))) (q (q (w 0x12e4111822f136e 0x25943ff84d512da 0x164c655835d1b0e 0x174c24a877b14fe) (w 0x320c4a5887100e6 0x251c49b894916f2 0xc600880190efa 0x14d45288d9b0de1)) (q (w 0x237c1808361027e 0x1954039896517fe 0x252c64485d3092a 0x1df44a48b791906) (w 0x1dcc018404d8032 0x646ae802700a2 0xe02018c025006a 0x3eb400986510876))))) (q (q (q (q (w 0x87c6b98679018a 0x158201ac0110bc2 0x160429040318062 0x10e427f896d0d96) (w 0x12e46f689b702b2 0x75c2ed8e5309aa 0xecc2ec839517ba 0x2de464180051322)) (q (w 0x1f40c340519292 0x1dcc02840658492 0x1ad401380250efa 0x20c446640518032) (w 0xd840008505022e 0x25945ff853501e2 0x29ac29c81d71842 0x1954039816f000a))) (q (q (w 0x252c64485d3092a 0x1ad43be89491906 0x250c0f040018032 0x27c21c80350bc2) (w 0xf54032811f0dfa 0x338c117896f13ba 0x13411182430482 0x125435a80050002)) (q (w 0x600880190ba6 0x1254234848106f5 0x400880190ba6 0xc4013802500a2) (w 0x17840f080348003 0x19421c894302c6 0x1bf408f83d50492 0x42b040318022)))) (q (q (q (w 0xa3c32980848003 0x17402383dd07ae 0xee472985d9175a 0x1e5c00080111ba6) (w 0x613d8025004e 0x2a0c4c8847b03b9 0x43b980111ca6 0x1f5c47e8a6a804b)) (q (w 0x28ec53f85230836 0x4b42758a77095a 0x394c4c880990872 0x250401287730f2e) (w 0x6400083f70d6a 0x32246f48174804b 0x1cc25c83f71296 0x4ec00c802514a2))) (q (q (w 0x662ec84d50bb6 0x3aa40098eab06f5 0x641ee85cb0c06 0x4400085d91ca6) (w 0x9600883488033 0x1582013c7db11f9 0x6000811d0032 0x65a00cc2471d51)) (q (w 0x1184486885108ea 0x106c41d8d0b108a 0xa2c5f640358bfe 0x14620d8c8a809b) (w 0x15442e584530829 0x146c28a81130116 0x4426184e7170e 0x14f407540658806)))))) (q (q (q (q (q (w 0x4a03ec249095e 0xe6c257807d0b4e 0x2a47a580c8810b 0xc6a045c011014a) (w 0x21204fc8c1195a 0x5e44c080630492 0x212c72d40859fb2 0x2be0088cfc8153)) (q (w 0x9f44a186951ead 0x4466c40c58022 0x176a065c5f30193 0x37672880d982ba) (w 0x1a073c4150bb5 0x94c4c7400783a2 0x33bc65b8007027a 0x22ec45f8cf116f2))) (q (q (w 0x1e121841b134a 0x6a42268bfd14a9 0x3ae00883f51ba2 0x1e0a07fc3f10cdd) (w 0xc9c52a410387c2 0x3cbc48b41139126 0x1fa473380f6822f 0x24404e40f78992)) (q (w 0xc3e9814f0c8a 0x191453780f6813b 0x308a04ec7d3013a 0x16d42d780130dce) (w 0x2be207bc2eb1132 0x362407241279a7e 0xf943c440e58cf2 0x250c27084388267)))) (q (q (q (w 0x2dcc61b81768273 0x29404181e8827b 0x53e008824b1eda 0x68c37c81a703c9) (w 0x486008824b0242 0x386c21c90550bc1 0x54623b818b0496 0x26020b1c5450aa9)) (q (w 0x2a1c1df840b070a 0x18457c86f70516 0x1762030c151001a 0x5ce5698047808e) (w 0x2be204bc0971501 0xa20bac425150e 0x1ddc53541838fde 0x65e4728ad2831b))) (q (q (w 0x14c2027c239009d 0x65c00a8af90dee 0x43c11b80cb032f 0x8dc0cb419d884a) (w 0x2c5a0cbc425021e 0x26a44e7804f033a 0x238a027cb1315de 0x87c70d80a50106)) (q (w 0x2961cb824b018e 0x10e20cece2f009d 0x4860a78e1b0242 0x11bc70d808309ad) (w 0x13b406380a50bc2 0x26042a581210906 0x120a090c0110496 0x11dc0a8814f014a))))) (q (q (q (q (w 0x8bc12089f11302 0x53e2e28724814b 0x2a9c5c58c8900fd 0x1bc7cb8af9122e) (w 0x374c090813915a6 0x2c4c4d480cb0316 0xf4c1a2819e80df 0x2dcc423887708ca)) (q (w 0x2ccc1908177047e 0x42444f8c8910b2 0x31a44ec8917121a 0x2b4a03fc1450b26) (w 0x27c403f81219ba6 0x2af458580cb00de 0x2944d481b71626 0x2c5c02789a90bce))) (q (q (w 0x58c5408aef033a 0x18643058012809f 0x40bc2ca8cde80df 0x4a03fcad31302) (w 0x3ac6e881a90c32 0x32243cc40a58022 0x11740a4813f1182 0x35fc0e589d9122e)) (q (w 0x2c5a075c2430b26 0x2b4c0cb813982d6 0x32c20c810f01d6 0x2c4c4d48abd1616) (w 0x200479c8e8081d7 0x5e441a813f00d6 0x164c12189d9013e 0x35fc48b8c891182)))) (q (q (q (w 0x3f9c1e8900c813f 0x35fc48b8c891302 0x4fe54c8b1315a6 0x31630d80c50aa9) (w 0x31243bb83690015 0x31409f400b8186 0x444084800b13e2 0x245c460889f1912)) (q (w 0x2b4c04f82431afe 0x2af45778a991626 0x2392005c0cb1616 0x2c58b80c58836) (w 0x2c4c12180cb15a6 0x2c0a005caef1532 0x6a4009877700ca 0x273c00580111ba2))) (q (q (w 0x13c54c89a901d6 0x2c5a005ca8115de 0x1064065847b17d2 0x26a44e7810f1532) (w 0x66c05740658022 0x11ec58b40eb9886 0x4fe008883d0a82 0x196005804f00c9)) (q (w 0x212057c61b015d 0x357c41e89f10dfa 0x18fa042c41b1a16 0x22fc48b863901f6) (w 0x20f44218c891666 0x386c04582cc81f7 0x1f405580830026 0x1f61cd86fd0492))))))) (q (q (q (q (q (q (w 0x27c422f8623000d 0x162c4c0858100fa 0x32c6f686390c7e 0x2c5c1218abd1616) (w 0x2140828c4f015e 0x32c0578b170836 0x2b4c5778a990486 0x32dc0fe80da80fb)) (q (w 0x162c29d8407000e 0x1e12180fb0c72 0x2c032807d1501 0x306a032c9a9009e) (w 0x1f60878a99027e 0x19403e80a5139d 0x2e02789a90016 0x4e2027c48715a5))) (q (q (w 0x13c00a8af90572 0x32c4e78237021e 0x2c4c0058aef1352 0x1f61898ad280cb) (w 0x3841a981d30941 0x18424180c7043a 0x9044f8898108ee 0x2c5c03e8223045e)) (q (w 0x2b4c2c986b31c5e 0x2c4c0058aef1352 0x194023801100ca 0x392c58b40619532) (w 0x2c4c00a816b15f2 0x35fc359811680cb 0x90c569804f00e6 0x2c4c030806506ea)))) (q (q (q (w 0x32c4d48aef0016 0x1cc09f8178809f 0x8dc027800b15a6 0x1864d4810f15de) (w 0x2c5a032c0eb009d 0x2be41458065114a 0x32c4e78061002a 0x2fa2030c00b1352)) (q (w 0xd0403040658196 0x12aa03ec011009e 0x11a43ec843f06a6 0x8bc03f839d04c2) (w 0x26a4065807d13e2 0x184027800b15de 0x18454c80a50022 0x3ec0578b1680fb))) (q (q (w 0x32c569807302f2 0x1f40528243157a 0x13c0058aef1352 0xd0454c407d80c2) (w 0x7b4269407f8022 0xe3c73685cf1d0e 0xbf430d907b0886 0x2214232837c8107)) (q (w 0xc8448b823f0326 0x2ffc41e8c891666 0x1cc0848111028a 0x20c58b8a81045e) (w 0x32c569807f13e2 0x2a640828abd1616 0x4a03fcaef014a 0x52c1668af90576))))) (q (q (q (q (w 0x22c64f8a810712 0x4ec4c082490dfa 0x3ec20d8bff111e 0x2c2c06580af162e) (w 0x445698243157a 0x200471b842a8107 0x2ffc48b81431182 0x2c5c07d841b000e)) (q (w 0x2b4c04189f1015e 0x90c55e8b0b0196 0x444084807f014a 0x26a4030807d020a) (w 0x1e027800b15de 0x10944d4810f00c9 0x273c0038097162e 0x109408782848017))) (q (q (w 0x2c0138006809f 0x44592400b9532 0x1860088316804f 0xde2032c01118f5) (w 0x441d2407d8022 0x20e008853280ff 0xf0a042c01108d1 0x4407a408b8022)) (q (w 0x2960088202812f 0xb4a055c01107b9 0x441f540c78022 0x386008840081b7) (w 0x2da207ac0111049 0x447a540fb8022 0x4460088d228213 0x20e208bc0110685)))) (q (q (q (w 0x4402441398022 0x4fe0088bac8093 0x39920a1c01104a1 0x44613414b8022) (w 0x5e008801682c7 0xe0a0c5c011096d 0x4402a41978022 0x67600882f480ab)) (q (w 0x912098c0110261 0x2cc00340118022 0x352478f80e68167 0xac5f740e7800e) (w 0xda41f9887710ba 0x70c0e388d9090a 0x342c50888511172 0x19540738b17108a))) (q (q (w 0xb9c5898b0b0196 0x273c20c89a9021e 0x10dc2ed402b8016 0x136a073c0071e3e) (w 0x2be40738b170dee 0x273c08784190056 0x2c4c4d4800b0196 0x39e01280068057)) (q (w 0x2c20d80cb1861 0x2c5c0cfc0070c26 0xae059802b01ce 0x2c5c2ed813b009d) (w 0x2c4e782e701ce 0x26a4569802b00e6 0x2e0738b17033e 0x2a015c4b90119)))))) (q (q (q (q (q (w 0x832003c007023a 0x58c005c0d102b6 0x2a643cb8b750f16 0x308c30e815c809f) (w 0x138406c40b38bb6 0x5fc24b40b38166 0x57403d812d0322 0x1d2439185db02b2)) (q (w 0x1bdc13b8957126e 0x1c0598af91f6e 0x2c5c5698593139e 0x1c5a78b1315de) (w 0x13aa068c04f1532 0x1c06c80e7825a 0x34458b89cf02ea 0x5ac027cb13009e))) (q (q (w 0x3c74561843881a3 0x2a645a7809300b2 0xe457c4059800e 0x1c4e780590572) (w 0x13c0688b171626 0x1665a089f0809f 0x1c06e8eab0419 0x3460938b188127)) (q (w 0x2d0458b89f10166 0x273c20c80070126 0x2a042aa8b13009e 0x39c08a8af88127) (w 0x2c4c0038093049e 0x24e577804f139e 0x1bdc58c8b591e99 0x5ac5a08b1713e2)))) (q (q (q (w 0x2c4c065801515f2 0x24c54080070832 0x1a00ac9cf009e 0x204003404f8566) (w 0x93a027ca99009e 0x20657c800701ce 0x2c5c212804f150e 0x1c5898a991dc2)) (q (w 0x138406889f0809f 0x741278b171682 0x2a0420c80071626 0x273c00a8555009e) (w 0x117c5bf8080803b 0x1c5408b4113e2 0x13c00e83750832 0x47458989cf002a))) (q (q (w 0x2a642a28015802a 0x13e0758014803b 0x84c08980e70059 0xb40268af8805b) (w 0x2bbc00a89cf000e 0x155400e804f162e 0x741348182803b 0x7600a80071532)) (q (w 0x1c5a08b0713e1 0x13c4e78aef162e 0x1552026ca81003a 0x13e00a804d01c6) (w 0x1c41b989fd15f1 0x6744c086910d6e 0x134027855504f2 0x1c569801d0832))))) (q (q (q (q (w 0x155200ac015139e 0x406a00ac0151ba6 0x120c2e5401d857e 0x5400381291d56) (w 0x1cb4144404d8aaa 0x42a027c0a50fb2 0x540038129005a 0x1a0a003c04d0aaa)) (q (w 0x374c00340158516 0x12e465740078aaa 0xf8c3ea8102805b 0x2061f08780809b) (w 0x204005c78b0015 0x312049c0070f92 0x2965488b050486 0x2a0a059c003031a))) (q (q (w 0x2434002809f070e 0x13c4658409f9afe 0x27c08285cd0972 0x243c5998be10a6e) (w 0x2cc04fcd7f121a 0xc02680a50d36 0x13604980070196 0x53a052c4b5000d)) (q (w 0x246459989370dfe 0x243448884130846 0x1bdc2c98c69154e 0x19e463885cc8167) (w 0x17640c58619172e 0x904671896f0192 0x414c54780b30446 0xc5428a911536)))) (q (q (q (w 0x1a9457940b38c5e 0x27c05940c58d36 0x1340528003018a 0x13604980070196) (w 0x134049c00304ad 0x13ac497404d800e 0x30d42398e530316 0x1a04fc62f055a)) (q (w 0x2ae2026c04d0976 0x235c2ad40a5995a 0x3a6c04140b39082 0x26e3e4809a818b) (w 0x2daa068c0031846 0x7ec2ed40dd87da 0x276a059c0730166 0x2ffc11789eb0eee))) (q (q (w 0x236c09d81611912 0x17642ed84ef0106 0x173425c8fad0a12 0x308c059810509d6) (w 0x20e2c980031faa 0x176407287d512dd 0x68401b803d001a 0x88c12082430b9a)) (q (w 0x1e040598371020a 0x3f542c9808307da 0x1f5400d40838006 0x12ec04180928037) (w 0x6e001801a8107 0x13600380830099 0x1c041c0030c65 0x26c005404d809a)))))))) (q (q (q (q (q (q (q (w 0x1c0018c230f92 0x2ce26c80068017 0xf84107800f022d 0x3ac43e98e6306a2) (w 0xc05985db1e26 0x88c78740b3800e 0xf840288c6314d6 0x1f4c3098e6306a2)) (q (w 0x131404e8f131d62 0x12d444b80030166 0x2e003804d0016 0xb52026c04d0989) (w 0xd443c282cb0926 0x1340018c230fa6 0x2e8a005c0070016 0x171471e80d30a9a))) (q (q (w 0x255c28188a9047e 0x247439388d31266 0xc344b784d5123e 0x158c2ec8a9f1226) (w 0x6444a284b904b6 0xa3409685cd0176 0x2a6c37b85db02be 0x23cc5478a911526)) (q (w 0x26403d8417000a 0x1a4455080031846 0x1362c983ad0f0e 0x230453c845f1849) (w 0x1bdc11987a112b6 0x2c1457989eb0836 0x105c3bb80518006 0x1734096828c813b)))) (q (q (q (w 0x2342ed84b902be 0x27420b8a8314ee 0x26420b804d00a2 0x95c5a083ad1542) (w 0x2942e6404d8006 0x2347a684b912b6 0x2a3457388970dee 0x2a840268ae915da)) (q (w 0x105c47980030196 0x1360058007075a 0x394c18781110321 0xeb43c280c90c86) (w 0x1c026809900f6 0x414254404d8016 0x2d042e689e314e2 0x12e456388f31512))) (q (q (w 0x2b5420d808d0096 0x2b445448ac91542 0x105c1d6804d1596 0x1c47980030196) (w 0x26c258404b8016 0x1360018c230f92 0x23cc028c0031115 0x10ca03dc8f314d6)) (q (w 0x2bcc046c0e71ca6 0x1ddc0018b051c96 0x26e03d8099009a 0x2a0c725808d14ed) (w 0x1ec04d804d0132 0x12c003800b0126 0x1c25a80508017 0xf8c3ea81328097))))) (q (q (q (q (w 0x2dac0018b76809b 0xa8407d408d87ca 0x256c7a686f50cea 0x4140468b4d195a) (w 0x24e1f28e8b098e 0x17344e2802b138d 0x2345f48105021e 0x11c4cb80030126)) (q (w 0x267a046c3e516d6 0x41474585cd0056 0x2344d089ab11fe 0x12c1f28b6b0006) (w 0xae003800b0196 0x612025c04d14d5 0x163c31d404d87ca 0xfcc182803503ee))) (q (q (w 0x214424581c306d2 0x150442288b9121a 0x144db810f1076 0x284420d8a7b008e) (w 0x3ac453a804d0486 0xac025899107ca 0x95c003800b0196 0xb2a015c0070006)) (q (w 0xd67d98ca30faa 0x29da025c00311f1 0x1360018af30eee 0x271c00a84831c05) (w 0x1ddc0238522802b 0x1bdc54382b9002a 0xc6e8804b009a 0xd40b584fb02fa)))) (q (q (q (w 0xd60b589aa802b 0x328a026c11d0965 0x23600a847f0596 0x43c2e584831389) (w 0x106c72580a3020a 0xc6e8804b04ae 0x90c23f82cb1542 0x24e026808d002a)) (q (w 0x2344cf8e4b0069 0xac00a8093134e 0x56003800b0196 0x52015c3ad0a2d) (w 0x2c1201ac00b0072 0x2c045798e4b02d6 0x2363bb80398006 0x29dc725816b1505))) (q (q (w 0xff4015807b011a 0xac03d80350072 0x2e003800b002a 0x56005844f000d) (w 0xa413180870bb5 0x4a015c7eb04b2 0x27aa01acc43182a 0x2bf45798a7900b6)) (q (w 0x68400785da8073 0x276c1178ff680b7 0x12c01c877714ee 0x16c08284a70006) (w 0x764611801b006a 0x1d0c07e80150006 0x9aa00dc0070016 0x6c82180030056)))))) (q (q (q (q (q (w 0x1e1200dc00b000e 0x543e8801b0596 0x1c74e800b000e 0x208c75b40158016) (w 0x29aa00dc7e90052 0x8cc27a402b80a2 0x2c144f58af308be 0x115c1a8403994f2)) (q (w 0x8cc51d88b9090a 0x2a0c4ed8a770836 0xeec03d80390eee 0x1f445a08697006a) (w 0xd60018c232086 0xd4001801b04d5 0x1c00580151d3a 0x3fa005ce07000f))) (q (q (w 0x2c7c6c540158ca2 0x133c2de401b997a 0x29c14c88a7008a 0x1c7a01ac38d08c6) (w 0xe60fc866f0716 0xc0038f9d0421 0x1dd458040078016 0x1160018f9c8017)) (q (w 0x4162005c0030015 0x1dd428540518006 0x21e3ba821080f7 0x23610880031a81) (w 0x412a049c3e116d5 0xc53c409b8006 0x3a74565409d8eea 0x46d040a38006)))) (q (q (q (w 0x381a003c007014b 0x250c21c40a78002 0x32e0008a728167 0x32a069c00115c9) (w 0x456b40e78ee6 0x3fe30b81f081fb 0x2b82081c00115b1 0x1dc456e410b8002)) (q (w 0x1d603a8438821f 0x34244f082f30025 0xb3c06741118fae 0x406c800706b6) (w 0x33e003808909f2 0x456003836b1d19 0x23ac2f28a7d0c59 0x8f41b18dc3171e))) (q (q (w 0x1bd43c581151382 0x230449b8ec31e6e 0x164c3be894b128e 0x2b841ba8a5b0d6a) (w 0x2b4a08bc1b90ee2 0x143a093c0070a1e 0xb3c5504129800e 0x22406780071c0e)) (q (w 0x1c1d84089800e 0x14b42188fad00c2 0x1c32884811126 0x10d46948438819f) (w 0x10342ac8ef70072 0x19441f8801509c2 0xe600383290476 0xa3c22487a91c8d))))) (q (q (q (q (w 0x1344059412d800e 0x3d607a8d8c8167 0x146a099c00704e9 0x17427486d100a6) (w 0x2c52029c007098e 0x2a6c1219043084e 0x1a8444b80891356 0xc582805315aa)) (q (w 0x1760528b170266 0x27441de812f0859 0x1e1c58a8427046e 0x2244d580f903b2) (w 0x14c56a86a1112e 0x2c5c0998003160a 0x17602e8007014a 0x15520a7c13709d5))) (q (q (w 0x2afa0aec0a50266 0x338409680610742 0xfc400a84e1016e 0x174052815d0ca2) (w 0x4b600381330476 0x3c7c0918e53157d 0x3420aecaef1a92 0x26a4068cb2300a6)) (q (w 0x58602e80a50112 0x46003801100b9 0x22ca0bac00707dd 0x1cc15a8c871b6e) (w 0x5f635983750486 0x15c5698b031502 0x25416c417f800e 0xc241ff828309e6)))) (q (q (q (w 0xac42a14095800e 0x337c207841d0ad6 0x90c1268ca9111a 0x164c039863706ea) (w 0x119c6bc41838d66 0x102c03f8185853e 0xe7c0c18105012a 0x5d44e7817f1502)) (q (w 0x4458983750d66 0x174044862f0486 0x1cc54c8abd1616 0x4b4052805715a6) (w 0x2940ae800702c2 0x174068800700ba 0x440b1805c8023 0x23202ece070023))) (q (q (w 0x21a046c05d0022 0xc4461d40878022 0x3460038d491b4a 0x84400180892095) (w 0x2daa044c05d0022 0x115c752412d8da2 0x3d4544415d8a22 0xf6c4df823702ba)) (q (w 0x5340968ad10f92 0x24e00380931646 0x2b1a07ac12d14e1 0x2b2a0aec0d1025a) (w 0x3d40ae8093025a 0x21c02e40938006 0x3e0423c80e0810f 0x2040a389eb1d4a))))))) (q (q (q (q (q (q (w 0x2c043e4878b0b26 0x2c8c049808715d2 0x84404680d10112 0x1c008805d0006) (w 0x541af86708023 0x8ec008879707e2 0x13e406c405d800e 0x1dcc3bc80070a16)) (q (w 0x48c17040819dce 0xca41004087851e 0x1c0a74089800e 0x1dcc06785e6811b) (w 0x33e3b980939626 0x1c7c059903715fd 0x10342ac84491f5a 0xfc400a871100ba))) (q (q (w 0x8ec00887970ca2 0x11fc3f88281000e 0x33c00887430f2e 0x2a6401c85e6802b) (w 0x1e5c0678743002a 0x2b8a00ac7730022 0x179a01cc7730126 0x1dcc5718015052a)) (q (w 0x5600380390e86 0x5201cc007010d 0x1bcc2f040158ef2 0x3c8c6cf813b11b6) (w 0x26042ca83731166 0x1a8441989f10062 0x545698073056a 0xbc577824300ae)))) (q (q (q (w 0xc600387730102 0xc45818b1b0225 0xc6003812f0ee6 0x1ddc58186b7009d) (w 0x1dcc4e780311532 0x102c0c2807c8063 0xe7c0be8b03012a 0x5bc23f824306ea)) (q (w 0x1acc040812f00e6 0x2b4c0188b13002a 0x273c0178aef00ae 0xeaa027c0070ee6) (w 0x322425c8917148e 0x51411781770696 0x1da459f405d800e 0xa9c3fc82f700de))) (q (q (w 0x1744f8847702a2 0x2a6406f87771606 0x2c4c3598593009e 0x4bc0178aef0062) (w 0x15c5698073139e 0x1c04080150ee6 0xd543c887c68063 0xbe2027c1130e5a)) (q (w 0xb4448b84d51912 0x13c58986b318d2 0x8dc2ff87771606 0x15c56980730022) (w 0x2b8c0188081002a 0xe7a027c0070ee6 0xa0c01c84490932 0xf4c44d886d0382))))) (q (q (q (q (w 0x5bc088803308ae 0x12fa01cc007056a 0xd3c77a408788be 0x21c54c834d0fb6) (w 0x27c411280391626 0x386c0b28d890af2 0x394c78985d90276 0x2040b786770bb6)) (q (w 0xc402b8ad3002a 0x2b8c0278aef011a 0x176200ac0070ee6 0x35bc2e58e530156) (w 0x2bbc00a8b031d56 0x1c3b98ae3009e 0x1dc406580158ef2 0x10e200ac0151502))) (q (q (w 0x26ea018c0991ca6 0x4ec21c8511023e 0x269c09985db1ca6 0x1c00a808d0062) (w 0x13e07d80ba8073 0xc44c940578f2e 0x540468007099a 0x27c01c80568103)) (q (w 0xc44c889a1133a 0x23400180111846 0x54821808100a6 0xa8c22f85108063) (w 0x26444d089a7130e 0x394c21c809908e6 0xc401785db0276 0x23409980812086)))) (q (q (q (w 0x543bd80030a16 0x3140374031800e 0xe600383c5023e 0x144202bd0430029) (w 0x2066b389e3028a 0x20401cc039009d 0x2b1c5688c230486 0x27ba027c0030f2e)) (q (w 0x5f44198c230072 0x1cc15a80030486 0x1dec3cb804f098a 0x2ba412184268073) (w 0x13e7ea8acb1602 0x29d453f8539084d 0x5bc027803914e2 0x19201cc0031faa))) (q (q (w 0x7c81b80c104aa 0x1f4c1a88781024a 0x15e40018679005e 0x11cc003830f0bb2) (w 0x394c07d82c70872 0x4cc04680570072 0xc008879700a6 0xc4108847f002a)) (q (w 0xbc2624011802a 0x1334548401f800e 0x5400880030eee 0x13345354031800e) (w 0x1c00880150062 0x4600a80031f3a 0x5621c813f115d 0x96c70083d90871)))))) (q (q (q (q (q (w 0xb82018c0070922 0x1c1714039800e 0x14e00382e4809f 0xbb202bc00701f1) (w 0x1c17b4065800e 0x21e00383088103 0x48a046c007025d 0x1c1884093800e)) (q (w 0x2660038136812b 0xa4a04fc007051d 0x1c1a340ab800e 0x306003843c8167) (w 0xdb2062c00706d5 0x1c60940cf800e 0x1f6003807c81a3 0xe5206cc0070a31))) (q (q (w 0x1c03f40e1800e 0x3d600383a680ff 0x85a07cc007023d 0x1c1d44111800e) (w 0x47e00383aa8227 0x20aa091c0070769 0x1c24a4125800e 0x22e003808a825b)) (q (w 0xf1a04bc007012d 0x1c1e4412f800e 0x4de003835a8267 0xfa209fc0070771) (w 0x1c0634147800e 0x36e00380da818f 0xba0a7c0070811 0x1c5ee402f800e)))) (q (q (q (w 0x57600381d482a3 0x295a0b0c0070869 0x1c06a4163800e 0x2fe00380be81ab) (w 0x11220b2c007088d 0x1c2364175800e 0x5fe003844082fb 0x5b20c1c007048d)) (q (w 0x1c248416d800e 0x37e00380de830b 0x12205bc007016d 0x1c0344049800e) (w 0x10e003804280d3 0x8120c5c0070659 0x1c194418d800e 0x676003829c8323))) (q (q (w 0x13320cfc007052d 0x1c14341a3800e 0x4ae003812a834b 0x5a0d3c0070889) (w 0x1c02a4017800e 0x4c6003813080ab 0x13920d4c0070529 0x1c00441ab800e)) (q (w 0x1e00380188013 0x6140c4831f00e9 0x1d611881b08033 0x5bc4f382a51065) (w 0x27c416f8832830b 0x37c029418982de 0x26640b18ad2835b 0x6c607e8aee82c7))))) (q (q (q (q (w 0xc2c1fd82ab02e9 0x440678133035e 0x24c04c84388267 0x2640ce80388127) (w 0x10e40ed851e8073 0x176c0af8159025e 0x62c07080cf0306 0xe2c0cf82f0825f)) (q (w 0x1f940d341598322 0x21a0bac0c10732 0x6be21c8099033a 0x6ba0d6c08d0359) (w 0x2f64187416182c2 0x5444c240c98192 0xc1c15541af8bfe 0x3f6c02482c30102))) (q (q (w 0x39bc2cf876b1a1e 0x33c07f8d6109c6 0x4a44cc40498022 0xfc540412995a2) (w 0x2340ce81a08373 0x221a0dec0110112 0x4408e818302fe 0x4409187008383)) (q (w 0x2a6402189a88387 0x4408d8ac4838b 0x1a40c589a8838f 0x3ae0758b128397) (w 0x6820e6c67706f5 0x4ae008818b0256 0x44c0a580ff018d 0x7342a740c78f96)))) (q (q (q (w 0x33c611861e81ff 0x2fe2003c007025e 0x10e42e580bb013e 0x116424241138126) (w 0x1cfc06d414b8822 0x1f1421c8187006a 0x149412480091b82 0x395a004c0f9011a)) (q (w 0xe40cd83650166 0x4ac0d08eab0222 0x2d0409780cf0306 0x444d481cb15c6) (w 0x2c0c6e9847f0c5e 0xd60538ae301fe 0x26a401a81c10361 0x29c57180ff1606))) (q (q (w 0x52c0748c4c806b 0x322445f891713f2 0x403431186291086 0x6e0a282430036) (w 0x19c19f80f30249 0x624054885700d6 0x41f464e833b113a 0x12140a580c3083e)) (q (w 0x6c22f81450486 0x29c5858a8113e2 0x3bc6c24039800a 0x49403785cf09e6) (w 0x18c38a860102a6 0x28401182af129a 0x2cbc67883d31cb6 0xe6c01c88b71176))))))))) (q (q (q (q (q (q (q (w 0x51422f801b1302 0x2a04585800513e2 0x2c5c12183f90e86 0x2340db872d1c52) (w 0x38c0d8804715a6 0x3fc0538b0315c6 0x1c44009401b806a 0x20419b876b0e26)) (q (w 0x1f40cb819d015a 0x14fc408843901b6 0x6c37e80f91286 0x2c0c39683f9011a) (w 0x6e0538ae301fe 0x3224599813d0a4d 0x245c48683671182 0x37b434f810d020e))) (q (q (w 0x17fc12185950332 0x122c22e907c8073 0x18e210884f0296 0x3ef431f858316c1) (w 0x2ccc5bc8291118e 0xe403188b9117e 0x14fc40880610632 0x374c5698b0713e2)) (q (w 0x6c4e785ff0842 0x1d0c5408b0b000a 0x38a458b80350486 0x2b8c07181b10e5a) (w 0x6e07f80a71606 0x40dc3e387231d95 0x443c58af908fe 0x8241db86e88073)))) (q (q (q (w 0x15640f5800d0072 0x1bd477d8e91185e 0x2fc08a80c50972 0x2c0c3c5814f0c36) (w 0x6c42c9808d01fe 0x2b4c7db8b13005e 0x29c00d8ae3008e 0xadc1e740398022)) (q (w 0x30c4be83690326 0x18e22f82430296 0x22a42c58cef08f9 0x24dc5bc8b090b8a) (w 0x22e445e88bf1666 0x90c02e806700c6 0x57202ec6f70b26 0x40bc6f088d50972))) (q (q (w 0x27c44a180091302 0x2c5c3f886f700ba 0x6c45698fb70072 0x1423f802f008e) (w 0x2c0c5408af91616 0x2c4c01a8ae301fe 0x2600880a70036 0xdbc3148df5122d)) (q (w 0x6c0b58ae28073 0x6ec01c405d814e 0x322409e40398a86 0x276448b810d020e) (w 0xda443b803918d2 0x2c64061841d081e 0xe622f81450b26 0x253409a81071931))))) (q (q (q (q (w 0x33c46248fdd0046 0xe445b88bb165e 0x6cc7d24023828a 0x55c33189810156) (w 0x4c2de8919179a 0xc641958021006e 0x30bc2ac856300be 0x1bd477d84b91d22)) (q (w 0x17dc3db85cf20ca 0x1e2c57c85f30bfa 0x24c23f846700fe 0x6c401189f11286) (w 0x1745698fb7004a 0x273c0b782e7162e 0xd400d8b130012 0x2c0c0028b0b1502))) (q (q (w 0x440538ae301fe 0x5dc0338a18806f 0x52408c403993b2 0x31a448b8c890072) (w 0x2c2c0028f83006e 0x2417389cf1502 0x6c42c9803502de 0x1745698ae3004a)) (q (w 0x29c00d8b13162e 0x17cc2fb80ec806f 0x2de47de8d7f0c7a 0xdc45d88bf17c2) (w 0x8c4f889430126 0x1401281b10b26 0x3fc5818a811616 0x2417389cf1626)))) (q (q (q (w 0x2b4c00d8fb702de 0x2b8c01a8b1700ba 0x482011c011014e 0x1e844ac8b791afe) (w 0x108457c86f70bfe 0x6c201bc011139e 0x2401180370352 0x2b8c01a801b1626)) (q (w 0x405407f80a71606 0x1c2854009814e 0x145c6d6877b0006 0x2402280691542) (w 0x240348aa0800f 0x2ec098881a8037 0x308c02d86690342 0xc28580238f0e))) (q (q (w 0x26843ba80110ef6 0x1c28b801b0006 0x18c201ac00900d2 0x26644ce8035011a) (w 0x269c00d81650a2e 0x267c00480690436 0x1a46d68011000e 0xc01140078012)) (q (w 0x12c004401b8022 0x8e00480691542 0x2403485170105 0x6c04c80fa806b) (w 0x18bc27d879702de 0x2403480070046 0x29ca01bc101006a 0x26dc046801b0eea)))))) (q (q (q (q (q (w 0x29dc53c8a7f0172 0x5bc001862f006e 0x24034821b000e 0xd427d80230f2e) (w 0x36b466e40078022 0x1c6d68a750006 0x179a003c00900d2 0x2a045698e071ba6)) (q (w 0x67c0a14009814e 0x6b406f80890ed2 0x1940d3401b8322 0xe643ec84770272) (w 0x18479581588047 0x6440b0833100ee 0x2a642a28653016e 0x21201ac011000e))) (q (q (w 0x8c137803500ca 0x151432980b70036 0x22c3ec81c502de 0x440038a990322) (w 0x8e04b81748037 0x1940cf805502c1 0x2c0c1fc8e390616 0x6c57180230eea)) (q (w 0x2a6458981910732 0x443178007014e 0x2d429781b48037 0x17cc103811f09a6) (w 0x6741178b8b004e 0x27c0598283033e 0x2240468b1713e2 0x38bc00b81ad01be)))) (q (q (q (w 0x6440e28af909f6 0x5e00880071532 0x2c5c060815b1bad 0x389a011ca9916ea) (w 0x8c013c80d0bfe 0x71457c8017139e 0x7200bc011000e 0x59c13786df0302)) (q (w 0x67c23b80f500aa 0x3bfc6c6830b0716 0x6346eb816102e2 0x2dd458b80c10f16) (w 0x48c54c81bd0322 0x4400381c502de 0x5c0de89cf004e 0x29c57c81c51532))) (q (q (w 0x2427d801b0e86 0x2600880070c5e 0x39142058283010d 0x5e37b89191ae2) (w 0x24577807915a5 0xdfc0e1401b814e 0x64400d84fb1c0e 0x71454c8aef02de)) (q (w 0x260038009014e 0x22003c0070056 0x3aa003c007096a 0x1b0402440098002) (w 0x2b6c562801b8306 0x760038ae11336 0x405c093801b1605 0x1ddc00e87711452))))) (q (q (q (q (w 0x6e00381650012 0x4a41388137134d 0x6e200ec165198a 0x59400e80090036) (w 0x381c00081728013 0x4fc32981128037 0x2b4c5718dd307ea 0x1de400887970ee6)) (q (w 0x32a004c0090036 0x260048a810ee2 0x6e4cc81a515a1 0x4fc5a081330029) (w 0x95a00ac007008e 0x24001801b1d3a 0x5fc04888b48013 0x5ec2bf401b84be))) (q (q (w 0x384390850d0ec2 0xcc3998155206e 0x10c3eb8279031e 0x5fc0be80130122) (w 0x60c6a48011000e 0x2940b1816d1626 0x3a7449e401d8012 0x744cc89a7023a)) (q (w 0x1de409640098012 0x8e0088007003b 0x44003801d0011 0xae3b8812c804f) (w 0xce00380110259 0x298474e80271501 0x29400480330ba6 0x2bbc74e8aec804f)))) (q (q (q (w 0x22013c0a5004e 0x9ec00880070056 0x243ba812c806b 0xd456980a3158e) (w 0x44003802715a2 0x2474e80788013 0x29fc08e8100804f 0x28a004c009004e)) (q (w 0x2b440528ad30076 0x158456940098012 0x3840a8802c804f 0xb14003859500e2) (w 0x2bc0b281e31302 0x1c0d28af90d5a 0xc7f2402d8022 0x257c356845f00ea))) (q (q (w 0x267c4c889871352 0xb60088007005a 0x57c2ec8eab01c9 0x6844a28c65007a) (w 0x142c07081230032 0x69412d8a810ef2 0x44016808d09f6 0x264402d81008033)) (q (w 0x4427d808d0032 0x3ac41d81648033 0x2a044f889cf08be 0x12f400c81a503c6) (w 0x6945a08dfc8033 0x240528019097a 0x1041528bfe8033 0xfdc4a58c8902de))))))) (q (q (q (q (q (q (w 0x440d0402d800e 0x3340e98220806b 0x4240a380db00a6 0x3944192804f02d2) (w 0x23458d8035001a 0x3de2006c0110246 0x237c77586391f8e 0x320c4a08b33025a)) (q (w 0x2074078894916f2 0x32240bb84fb137a 0x1c03983f71296 0x53407e40378022) (w 0x39442f9803714ea 0x5dc08280350042 0x3406382ad103a 0xe7c4a58c89005a))) (q (q (w 0x1dec00089bd07ee 0x1cc0b7847f09f6 0x160088007000a 0x1c010d0150259) (w 0x8c5be402d8022 0x44096802d0006 0xc8284023800e 0x8c53a8aef030a)) (q (w 0x8e003800900e6 0x114003839f0019 0x11fc27d812d0ba6 0x1314008800702de) (w 0x2400c80050046 0x240028022801b 0x404c09640238032 0x4b40228011000e)))) (q (q (q (w 0xd5a016c0070022 0xb453a8aef0192 0x140068023018e 0x1600c800909f6) (w 0x2940e281a50975 0x11480a4005800a 0x29401684c4801b 0xc1f64005800a)) (q (w 0x42c589801981b2 0x8e0038011134e 0x1dd458080031451 0xac011c4fb0046) (w 0x1c004800515da 0x2c589402b8022 0x2bb4011812d0056 0x440038009000a))) (q (q (w 0x3c09b8500800b 0x4c1078eab02aa 0x180c04981a1032a 0x3dc0148e530c1e) (w 0x39c28585db017a 0x2e00880070fae 0x13ec00585d31b41 0x174c0b68e06801f)) (q (w 0x8c04d89a88047 0x2427d800b001e 0x83c0ca400b800a 0x3dc01481c30c1e) (w 0x5bc28587d70bb6 0x274540400f89f6 0x294006800e8047 0x2e002800b0012))))) (q (q (q (q (w 0xc3e983ed0f01 0x42a006c0070022 0x13ec0068b131452 0x1600280090016) (w 0x267c4c281af0161 0x540d582ad02ca 0x1c3a1804702d6 0x6456940098022)) (q (w 0x2e00380111332 0x19ca004c7430012 0x380401882231aaa 0x2b0c13f843912da) (w 0x35400b809f1266 0x29e40b285f30dee 0x60c0018aa10b96 0x264454080d10d4e))) (q (q (w 0x24228810114ee 0x2940058011000e 0x74004c0050e86 0x2bca005c011000e) (w 0x36e4353869d0006 0x405a007c011000e 0x35240c180951b4a 0x1ea00bc16517a2)) (q (w 0x240528163023a 0x260413389f08033 0x22e46d181c90452 0x2c0c00984211ae2) (w 0x5f400d8af9139e 0x44003817f02da 0x26a400189a08027 0x142c00b80190026)))) (q (q (q (w 0x140528163023a 0x4b407e40098012 0x4e3b880070022 0x2c01140178012) (w 0x1c00b8009025a 0x2e00b84c50022 0x36946a4809517a1 0x71a00bc079011e)) (q (w 0x29c456980250ee2 0x1d0c00b800d15aa 0x2a00bc00b000a 0x2344e0401980f2) (w 0x1d0c56c806d046a 0x44003811d02de 0x2400c80031f3a 0x2600280170016))) (q (q (w 0x2c004800d004d 0x2be2004c0050e86 0x45a005c0110206 0x5e0038001021e) (w 0x117c581813b0a21 0x8344f88eab0bb6 0x3b6c0678b410552 0x11fc00b89a915c6)) (q (w 0x5e003874302ca 0x404c00b80cb1501 0x2427d800503c6 0x5c00180dc802f) (w 0x13ec002874302ca 0x5e00380110012 0x1c052802115dd 0x2dac57840198022)))))) (q (q (q (q (w 0x3e740038011025a 0x5c00c800307da 0x2427d80050e86 0x6c200bc011000e) (w 0x6e0038011025a 0x32140df8abd0249 0x5e46bf87710282 0x24446d18fc702ee)) (q (w 0xdd411388bd1082 0x1c0048073000a 0x2b8c7618058803b 0x2f2473c89a91502) (w 0x22a449d89351182 0x164c1ba800f0016 0x5c809800703c6 0x129a007c009000a))) (q (q (w 0x3c00183ed01b2 0x1400484fb0e86 0x72007c011000e 0x6c5778af90486) (w 0x4e00780130022 0x440038f9d0259 0x8d400f89c28037 0x1dec001801b15ce)) (q (w 0x3c0098011000e 0x6e2007c005002e 0x59401280110236 0x27c411484a48027) (w 0x33c5a089cf0be6 0x2944d48ae3005e 0x3c009800b0dee 0x404c00380050012)))) (q (q (q (w 0xfc08d80d28027 0x2b8a000c0110002 0x404c0008b17004a 0xbc11a89ce8003) (w 0x1c000800b014a 0x2400280132026 0x1d0c0064001801e 0x3c00484fb000a)) (q (w 0x2940e240018002 0x2e00c80098002 0x6a40918e5301ad 0x2a647038011023a) (w 0x240b7800b0002 0x2605280050e86 0x264c06c801507d9 0x143a185130346))) (q (q (w 0x4400480030002 0x1340064003800e 0x1d0c5458033151a 0xc0048001000a) (w 0x2409684b2800b 0x2fec00880070006 0xe004800500ae 0xc004800100a1)) (w 0x90346 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h28 h44 h59 h64 h91 h105 h106 h108 h111 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z746,Z3987,Z746,Z746⟩,(R u85 Z1487 85),(R Z2354 u42 42)⟩,⟨⟨Z178,Z3540,Z178,Z178⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4062 u91 91),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1627 u28 28),Z2630⟩,⟨⟨(R u65 Z449 65),Z3750,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u21 Z1049 21),Z4150,(R u21 Z1049 21),(R u21 Z1049 21)⟩,(R Z1840 u44 44),Z2771⟩,⟨⟨Z596,Z3915,Z596,Z596⟩,Z1214,Z2011,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨Z35,Z3388,Z35,Z35⟩,⟨(R Z776 u111 111),Z4006,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1516,Z2383⟩,⟨⟨(R Z270 u5 5),Z3589,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z925,Z4083,Z925,Z925⟩,Z1653,Z2657⟩,⟨⟨(R u106 Z492 106),Z3783,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u21 Z1083 21),(R u37 Z1874 37),Z2804⟩,⟨⟨(R Z644 u5 5),Z3933,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1230,Z2044,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3436,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z795,Z4025,Z795,Z795⟩,Z1541,Z2476⟩,⟨⟨Z331,Z3619,Z331,Z331⟩,⟨Z981,Z4099,Z981,Z981⟩,(R Z1737 u42 42),Z2679⟩,⟨⟨Z516,Z3859,Z516,Z516⟩,(R u21 Z1133 21),(R u37 Z1907 37),Z2855⟩,⟨⟨Z693,Z3951,Z693,Z693⟩,Z1326,Z2061,(R u127 (R Z3259 u123 123) 127)⟩⟩,⟨⟨⟨Z139,Z3500,Z139,Z139⟩,⟨Z817,Z4044,Z817,Z817⟩,Z1561,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z395,Z3665,Z395,Z395⟩,⟨Z1019,Z4129,Z1019,Z1019⟩,Z1796,Z2695⟩,⟨⟨Z551,Z3896,Z551,Z551⟩,Z1182,(R u101 Z1941 101),Z2909⟩,⟨⟨Z717,Z3968,Z717,Z717⟩,Z1437,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3331,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z751,Z3991,Z751,Z751⟩,Z1496,(R u106 Z2361 106)⟩,⟨⟨Z182,Z3550,Z182,Z182⟩,⟨Z897,Z4067,Z897,Z897⟩,(R (R Z1631 u28 28) u64 64),(R Z2642 u123 123)⟩,⟨⟨Z462,Z3756,Z462,Z462⟩,⟨(R u85 Z1061 85),Z4155,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R Z1844 u44 44),Z2790⟩,⟨⟨(R Z613 u108 108),Z3920,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1218,Z2020,(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3412,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z780,Z4010,Z780,Z780⟩,Z1521,Z2391⟩,⟨⟨Z287,Z3599,Z287,Z287⟩,⟨Z930,Z4087,Z930,Z930⟩,Z1657,Z2661⟩,⟨⟨(R u106 Z498 106),Z3816,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u85 Z1105 85),(R u37 (R Z1888 u5 5) 37),(R Z2827 u63 63)⟩,⟨⟨Z651,Z3937,Z651,Z651⟩,(R u121 Z1280 121),Z2048,Z3193⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3446,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z805,Z4030,Z805,Z805⟩,Z1545,(R (R Z2484 u108 108) u111 111)⟩,⟨⟨Z343,Z3635,Z343,Z343⟩,⟨(R Z988 u91 91),Z4106,(R Z988 u91 91),(R Z988 u91 91)⟩,(R u106 Z1753 106),Z2683⟩,⟨⟨Z520,Z3863,Z520,Z520⟩,(R u21 Z1143 21),(R u37 Z1913 37),(R Z2880 u64 64)⟩,⟨⟨Z698,Z3955,Z698,Z698⟩,(R Z1338 u122 122),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),(R u127 Z3291 127)⟩⟩,⟨⟨⟨Z155,Z3509,Z155,Z155⟩,⟨Z822,Z4048,Z822,Z822⟩,(R Z1576 u63 63),Z2583⟩,⟨⟨Z403,Z3677,Z403,Z403⟩,⟨Z1027,Z4134,Z1027,Z1027⟩,Z1800,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z562 u91 91),Z3900,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1191,(R u37 Z1962 37),(R u121 Z2941 121)⟩,⟨⟨Z721,Z3973,Z721,Z721⟩,(R Z1441 u91 91),(R (R Z2299 u41 41) u61 61),Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z761,Z3997,Z761,Z761⟩,Z1504,(R u106 Z2367 106)⟩,⟨⟨Z186,Z3568,Z186,Z186⟩,⟨Z903,Z4072,Z903,Z903⟩,Z1637,Z2647⟩,⟨⟨Z473,Z3761,Z473,Z473⟩,⟨(R u85 Z1068 85),Z4159,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1851,Z2794⟩,⟨⟨(R Z617 u108 108),(R Z3924 u91 91),(R Z617 u108 108),(R Z617 u108 108)⟩,Z1222,Z2026,(R u127 (R u121 Z3143 121) 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3420,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z785,Z4014,Z785,Z785⟩,Z1530,Z2437⟩,⟨⟨Z292,Z3609,Z292,Z292⟩,⟨Z941,Z4091,Z941,Z941⟩,(R u37 (R u1 Z1672 1) 37),Z2665⟩,⟨⟨Z502,Z3825,Z502,Z502⟩,(R u85 Z1109 85),(R u101 Z1892 101),Z2839⟩,⟨⟨(R Z668 u69 69),Z3942,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2052,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3456,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z809,Z4035,Z809,Z809⟩,Z1549,(R u121 Z2516 121)⟩,⟨⟨(R Z352 u69 69),Z3651,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1010 u28 28),Z4110,(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R u106 Z1758 106),Z2687⟩,⟨⟨Z529,Z3874,Z529,Z529⟩,(R u85 Z1158 85),(R u101 Z1933 101),Z2886⟩,⟨⟨Z706,Z3959,Z706,Z706⟩,(R u59 Z1360 59),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u127 Z3295 127)⟩⟩,⟨⟨⟨Z160,Z3515,Z160,Z160⟩,⟨Z826,(R Z4053 u91 91),Z826,Z826⟩,(R u127 Z1583 127),(R Z2591 u122 122)⟩,⟨⟨(R u1 Z408 1),Z3691,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1036,Z4139,Z1036,Z1036⟩,Z1810,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z586 u28 28),Z3904,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1197,Z1983,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z734,Z3978,Z734,Z734⟩,(R u21 Z1449 21),(R (R Z2325 u105 105) u111 111),Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z772 u111 111),Z4001,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1512,(R u106 Z2373 106)⟩,⟨⟨Z191,Z3574,Z191,Z191⟩,⟨Z921,Z4076,Z921,Z921⟩,Z1644,Z2652⟩,⟨⟨Z486,Z3776,Z486,Z486⟩,Z1076,Z1867,Z2798⟩,⟨⟨Z634,Z3928,Z634,Z634⟩,Z1226,Z2031,Z3178⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3428,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z791,Z4020,Z791,Z791⟩,Z1537,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z320,Z3615,Z320,Z320⟩,⟨Z962,Z4095,Z962,Z962⟩,Z1712,Z2675⟩,⟨⟨Z506,Z3830,Z506,Z506⟩,Z1129,(R u101 Z1898 101),(R u127 Z2849 127)⟩,⟨⟨Z678,Z3946,Z678,Z678⟩,Z1315,Z2056,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z813,Z4040,Z813,Z813⟩,Z1554,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z383,Z3658,Z383,Z383⟩,⟨(R Z1015 u28 28),Z4125,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1773,Z2691⟩,⟨⟨Z542,Z3878,Z542,Z542⟩,(R u85 Z1168 85),(R u101 Z1937 101),Z2899⟩,⟨⟨Z712,Z3964,Z712,Z712⟩,Z1433,(R (R (R (R Z2217 u105 105) u108 108) u111 111) u123 123),(R u127 Z3299 127)⟩⟩,⟨⟨⟨Z174,Z3522,Z174,Z174⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4058 u91 91),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u127 Z1595 127),Z2613⟩,⟨⟨(R u65 Z437 65),Z3716,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1040,Z4145,Z1040,Z1040⟩,Z1817,Z2765⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3909,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1202,(R u101 Z1996 101),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z741,Z3983,Z741,Z741⟩,(R u85 Z1478 85),Z2339,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3326,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z747,Z3988,Z747,Z747⟩,(R u85 Z1488 85),(R u106 Z2356 106)⟩,⟨⟨Z179,Z3545,Z179,Z179⟩,⟨Z883,(R Z4063 u91 91),Z883,Z883⟩,(R (R Z1628 u28 28) u64 64),Z2636⟩,⟨⟨(R Z455 u105 105),Z3752,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u21 Z1050 21),Z4151,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1841,Z2776⟩,⟨⟨Z597,Z3916,Z597,Z597⟩,Z1215,Z2016,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z777,Z4007,Z777,Z777⟩,Z1518,Z2386⟩,⟨⟨(R Z272 u5 5),Z3591,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z926,Z4084,Z926,Z926⟩,Z1654,Z2658⟩,⟨⟨(R u106 Z495 106),Z3784,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u21 Z1085 21),(R u37 Z1875 37),Z2806⟩,⟨⟨Z645,Z3934,Z645,Z645⟩,Z1232,Z2045,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3437,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z796,Z4026,Z796,Z796⟩,Z1542,Z2477⟩,⟨⟨Z333,Z3620,Z333,Z333⟩,⟨(R Z983 u91 91),Z4100,(R Z983 u91 91),(R Z983 u91 91)⟩,(R u106 Z1749 106),Z2680⟩,⟨⟨Z517,Z3860,Z517,Z517⟩,(R u21 Z1140 21),(R u37 Z1908 37),Z2859⟩,⟨⟨Z694,Z3952,Z694,Z694⟩,Z1328,Z2062,(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,⟨Z819,Z4045,Z819,Z819⟩,Z1565,(R Z2567 u58 58)⟩,⟨⟨Z400,Z3666,Z400,Z400⟩,⟨Z1020,Z4130,Z1020,Z1020⟩,Z1797,Z2696⟩,⟨⟨Z556,Z3897,Z556,Z556⟩,Z1187,Z1958,Z2910⟩,⟨⟨Z718,Z3969,Z718,Z718⟩,Z1438,Z2276,Z3304⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3333,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z752,Z3992,Z752,Z752⟩,Z1500,(R u106 Z2362 106)⟩,⟨⟨Z183,Z3551,Z183,Z183⟩,⟨Z898,Z4069,Z898,Z898⟩,(R (R Z1632 u28 28) u64 64),(R Z2644 u123 123)⟩,⟨⟨Z465,Z3758,Z465,Z465⟩,⟨(R u85 Z1062 85),Z4156,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1845,Z2791⟩,⟨⟨(R Z614 u108 108),Z3921,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1219,Z2022,(R u127 (R u121 Z3132 121) 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3413,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z781,Z4011,Z781,Z781⟩,Z1525,(R Z2405 u63 63)⟩,⟨⟨Z288,Z3602,Z288,Z288⟩,⟨Z932,Z4088,Z932,Z932⟩,Z1658,Z2662⟩,⟨⟨Z499,Z3818,Z499,Z499⟩,(R u85 Z1106 85),(R u101 Z1889 101),(R Z2832 u63 63)⟩,⟨⟨Z656,Z3938,Z656,Z656⟩,(R Z1282 u91 91),Z2049,Z3198⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3447,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z806,Z4031,Z806,Z806⟩,Z1546,(R Z2485 u111 111)⟩,⟨⟨Z344,Z3639,Z344,Z344⟩,⟨Z989,Z4107,Z989,Z989⟩,Z1754,Z2684⟩,⟨⟨Z521,Z3864,Z521,Z521⟩,Z1154,(R u37 Z1915 37),(R Z2881 u64 64)⟩,⟨⟨Z702,Z3956,Z702,Z702⟩,(R Z1339 u122 122),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R u127 Z3292 127)⟩⟩,⟨⟨⟨Z156,Z3510,Z156,Z156⟩,⟨Z823,(R Z4050 u91 91),Z823,Z823⟩,(R Z1578 u63 63),Z2586⟩,⟨⟨Z404,Z3680,Z404,Z404⟩,⟨Z1029,Z4136,Z1029,Z1029⟩,Z1801,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z563 u91 91),Z3901,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1193,(R u37 Z1969 37),(R u121 Z2943 121)⟩,⟨⟨Z722,Z3974,Z722,Z722⟩,(R Z1444 u91 91),(R u101 Z2310 101),Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z762,Z3998,Z762,Z762⟩,Z1507,(R u106 Z2368 106)⟩,⟨⟨Z187,Z3569,Z187,Z187⟩,⟨Z904,Z4073,Z904,Z904⟩,Z1638,Z2648⟩,⟨⟨Z476,Z3762,Z476,Z476⟩,⟨(R u85 Z1069 85),Z4162,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1860,Z2795⟩,⟨⟨Z618,Z3925,Z618,Z618⟩,Z1223,Z2028,(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3422,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z787,Z4017,Z787,Z787⟩,Z1532,Z2450⟩,⟨⟨Z293,Z3610,Z293,Z293⟩,⟨Z944,Z4092,Z944,Z944⟩,(R u101 (R u65 Z1692 65) 101),Z2666⟩,⟨⟨(R u106 Z503 106),Z3827,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u85 Z1111 85),(R u101 Z1894 101),(R u127 Z2840 127)⟩,⟨⟨(R Z669 u69 69),Z3943,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2053,(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3458,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z810,Z4036,Z810,Z810⟩,Z1550,Z2537⟩,⟨⟨Z365,Z3653,Z365,Z365⟩,⟨(R Z1011 u28 28),Z4111,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1761,Z2688⟩,⟨⟨Z534,Z3875,Z534,Z534⟩,(R u85 Z1159 85),(R u101 Z1934 101),Z2887⟩,⟨⟨Z707,Z3961,Z707,Z707⟩,(R (R Z1362 u25 25) u28 28),Z2170,(R u127 Z3296 127)⟩⟩,⟨⟨⟨Z161,Z3517,Z161,Z161⟩,⟨Z827,(R Z4055 u91 91),Z827,Z827⟩,Z1587,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z411 1),Z3692,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1037,Z4141,Z1037,Z1037⟩,Z1811,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3905,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1199,(R u101 Z1985 101),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z735,Z3979,Z735,Z735⟩,(R u21 Z1461 21),Z2329,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z773 u111 111),Z4002,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1513,(R u106 Z2374 106)⟩,⟨⟨Z247,Z3577,Z247,Z247⟩,⟨Z922,Z4077,Z922,Z922⟩,Z1646,Z2653⟩,⟨⟨Z488,Z3778,Z488,Z488⟩,(R u21 Z1077 21),(R Z1868 u108 108),Z2800⟩,⟨⟨(R Z639 u5 5),Z3930,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1227,Z2034,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z792,Z4021,Z792,Z792⟩,Z1538,(R Z2459 u64 64)⟩,⟨⟨(R Z322 u5 5),Z3616,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z968,Z4096,Z968,Z968⟩,Z1724,Z2676⟩,⟨⟨Z512,Z3832,Z512,Z512⟩,(R u21 Z1130 21),(R u101 Z1901 101),(R u127 Z2850 127)⟩,⟨⟨Z681,Z3947,Z681,Z681⟩,Z1316,Z2057,(R u127 Z3239 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z814,Z4041,Z814,Z814⟩,Z1556,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z389,Z3660,Z389,Z389⟩,⟨Z1016,Z4126,Z1016,Z1016⟩,Z1774,Z2692⟩,⟨⟨Z543,Z3879,Z543,Z543⟩,(R u85 Z1170 85),(R u101 Z1938 101),Z2906⟩,⟨⟨Z713,(R Z3965 u91 91),Z713,Z713⟩,Z1434,(R (R (R (R Z2219 u105 105) u108 108) u111 111) u123 123),(R u127 Z3300 127)⟩⟩,⟨⟨⟨Z175,Z3524,Z175,Z175⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4059 u91 91),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u127 Z1599 127),(R Z2617 u49 49)⟩,⟨⟨(R u65 Z440 65),Z3733,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1041,Z4146,Z1041,Z1041⟩,Z1818,Z2767⟩,⟨⟨Z592,Z3910,Z592,Z592⟩,Z1205,(R u101 Z1997 101),Z3052⟩,⟨⟨Z742,Z3984,Z742,Z742⟩,(R u85 Z1481 85),Z2343,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3327,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z748,Z3989,Z748,Z748⟩,(R u85 Z1490 85),Z2358⟩,⟨⟨Z180,Z3546,Z180,Z180⟩,⟨Z894,Z4065,Z894,Z894⟩,(R (R Z1629 u28 28) u64 64),Z2639⟩,⟨⟨Z459,Z3754,Z459,Z459⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4152,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R Z1842 u44 44),Z2777⟩,⟨⟨Z599,Z3918,Z599,Z599⟩,Z1216,Z2017,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3397,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z778,Z4008,Z778,Z778⟩,Z1519,Z2387⟩,⟨⟨Z284,Z3596,Z284,Z284⟩,⟨Z927,Z4085,Z927,Z927⟩,Z1655,Z2659⟩,⟨⟨Z496,Z3810,Z496,Z496⟩,(R u85 Z1103 85),(R u37 Z1879 37),Z2812⟩,⟨⟨Z647,Z3935,Z647,Z647⟩,(R u121 Z1268 121),Z2046,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z87,Z3439,Z87,Z87⟩,⟨Z797,Z4027,Z797,Z797⟩,Z1543,(R (R Z2482 u108 108) u111 111)⟩,⟨⟨Z334,Z3632,Z334,Z334⟩,⟨(R Z984 u91 91),Z4104,(R Z984 u91 91),(R Z984 u91 91)⟩,Z1750,Z2681⟩,⟨⟨Z518,Z3861,Z518,Z518⟩,(R u21 Z1141 21),(R u37 Z1909 37),Z2860⟩,⟨⟨Z695,Z3953,Z695,Z695⟩,(R Z1336 u122 122),Z2063,(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩⟩,⟨⟨⟨Z149,Z3505,Z149,Z149⟩,⟨Z820,Z4046,Z820,Z820⟩,Z1570,Z2573⟩,⟨⟨Z401,Z3668,Z401,Z401⟩,⟨Z1023,Z4131,Z1023,Z1023⟩,Z1798,Z2697⟩,⟨⟨(R Z559 u91 91),Z3898,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1189,(R u37 Z1959 37),Z2911⟩,⟨⟨Z719,Z3971,Z719,Z719⟩,Z1439,(R u37 Z2278 37),Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z753,Z3993,Z753,Z753⟩,Z1501,Z2365⟩,⟨⟨Z184,Z3564,Z184,Z184⟩,⟨Z899,Z4070,Z899,Z899⟩,Z1633,(R Z2645 u123 123)⟩,⟨⟨Z470,Z3759,Z470,Z470⟩,⟨(R u85 Z1065 85),Z4157,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1847,Z2792⟩,⟨⟨(R Z615 u108 108),Z3922,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1220,Z2023,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z783,Z4012,Z783,Z783⟩,Z1527,(R Z2408 u63 63)⟩,⟨⟨Z290,Z3606,Z290,Z290⟩,⟨Z934,Z4089,Z934,Z934⟩,Z1659,Z2663⟩,⟨⟨(R u106 Z500 106),Z3822,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u85 Z1107 85),(R u101 Z1890 101),(R u127 Z2837 127)⟩,⟨⟨(R Z665 u69 69),Z3940,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1288,Z2050,Z3200⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3449,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z807,Z4032,Z807,Z807⟩,Z1547,(R (R Z2486 u108 108) u111 111)⟩,⟨⟨Z346,Z3641,Z346,Z346⟩,⟨Z992,Z4108,Z992,Z992⟩,(R u106 Z1755 106),Z2685⟩,⟨⟨Z522,Z3866,Z522,Z522⟩,(R u85 Z1156 85),Z1931,(R Z2884 u64 64)⟩,⟨⟨Z703,Z3957,Z703,Z703⟩,(R Z1340 u122 122),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R u127 Z3293 127)⟩⟩,⟨⟨⟨Z158,Z3512,Z158,Z158⟩,⟨Z824,(R Z4051 u91 91),Z824,Z824⟩,(R Z1579 u63 63),(R Z2588 u122 122)⟩,⟨⟨Z405,Z3689,Z405,Z405⟩,⟨Z1031,Z4137,Z1031,Z1031⟩,Z1808,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z564 u91 91),(R Z3902 u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,Z1195,(R u37 Z1970 37),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩,⟨⟨Z723,Z3976,Z723,Z723⟩,(R Z1445 u91 91),(R u101 Z2311 101),Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z767,Z3999,Z767,Z767⟩,Z1510,Z2369⟩,⟨⟨Z188,Z3570,Z188,Z188⟩,⟨Z906,Z4074,Z906,Z906⟩,Z1641,Z2649⟩,⟨⟨(R Z481 u42 42),Z3763,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u85 Z1073 85),Z4163,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R Z1865 u108 108),Z2796⟩,⟨⟨Z621,Z3926,Z621,Z621⟩,Z1224,Z2029,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3424,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z789,(R Z4018 u91 91),Z789,Z789⟩,Z1533,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z296 u69 69),Z3613,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z945,Z4093,Z945,Z945⟩,(R u101 (R u65 Z1698 65) 101),Z2667⟩,⟨⟨(R u106 Z504 106),Z3828,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u85 Z1112 85),(R u101 Z1895 101),(R u127 Z2841 127)⟩,⟨⟨(R Z670 u69 69),Z3944,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2054,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z811,Z4037,Z811,Z811⟩,Z1552,Z2541⟩,⟨⟨Z378,Z3654,Z378,Z378⟩,⟨(R Z1013 u28 28),Z4112,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1765,Z2689⟩,⟨⟨Z538,Z3876,Z538,Z538⟩,(R u85 Z1166 85),(R u101 Z1935 101),Z2888⟩,⟨⟨Z708,Z3962,Z708,Z708⟩,Z1431,Z2188,(R u127 Z3297 127)⟩⟩,⟨⟨⟨Z172,Z3519,Z172,Z172⟩,⟨Z830,(R Z4056 u91 91),Z830,Z830⟩,(R u127 Z1588 127),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z417 1),Z3694,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1038,Z4143,Z1038,Z1038⟩,Z1813,Z2753⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3906,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1200,(R u101 Z1987 101),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z737,Z3981,Z737,Z737⟩,(R (R Z1470 u25 25) u61 61),Z2332,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3385,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z774 u111 111),Z4003,(R Z774 u111 111),(R Z774 u111 111)⟩,Z1514,Z2375⟩,⟨⟨Z261,Z3578,Z261,Z261⟩,⟨Z923,Z4079,Z923,Z923⟩,Z1647,Z2654⟩,⟨⟨(R u106 Z489 106),Z3780,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u21 Z1078 21),(R Z1869 u108 108),Z2802⟩,⟨⟨(R Z640 u5 5),Z3931,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1228,Z2042,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z793,Z4022,Z793,Z793⟩,Z1539,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z323 u5 5),Z3617,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z969,Z4097,Z969,Z969⟩,Z1728,Z2677⟩,⟨⟨Z513,Z3854,Z513,Z513⟩,(R u21 Z1131 21),(R u101 (R Z1904 u69 69) 101),Z2851⟩,⟨⟨Z684,Z3948,Z684,Z684⟩,Z1317,Z2058,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z815,Z4042,Z815,Z815⟩,Z1558,(R Z2564 u49 49)⟩,⟨⟨Z392,Z3661,Z392,Z392⟩,⟨Z1017,Z4127,Z1017,Z1017⟩,Z1788,Z2693⟩,⟨⟨Z545,Z3881,Z545,Z545⟩,(R u85 Z1171 85),(R u101 Z1939 101),Z2907⟩,⟨⟨Z714,Z3966,Z714,Z714⟩,Z1435,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3301⟩⟩,⟨⟨⟨Z176,Z3525,Z176,Z176⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4060 u91 91),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1600 u91 91),Z2623⟩,⟨⟨(R u65 Z443 65),Z3735,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1045 21),Z4148,(R u21 Z1045 21),(R u21 Z1045 21)⟩,Z1825,Z2768⟩,⟨⟨Z593,Z3913,Z593,Z593⟩,Z1206,(R u101 Z2000 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z743,(R Z3985 u91 91),Z743,Z743⟩,(R u85 Z1482 85),Z2344,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3328,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z749,Z3990,Z749,Z749⟩,(R u85 Z1493 85),Z2359⟩,⟨⟨Z181,Z3547,Z181,Z181⟩,⟨Z896,Z4066,Z896,Z896⟩,(R Z1630 u64 64),(R Z2641 u123 123)⟩,⟨⟨Z460,Z3755,Z460,Z460⟩,⟨(R u85 Z1060 85),Z4154,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R Z1843 u44 44),Z2778⟩,⟨⟨Z603,Z3919,Z603,Z603⟩,Z1217,Z2019,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3399,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z779,Z4009,Z779,Z779⟩,Z1520,Z2389⟩,⟨⟨Z285,Z3598,Z285,Z285⟩,⟨Z929,Z4086,Z929,Z929⟩,Z1656,Z2660⟩,⟨⟨Z497,Z3811,Z497,Z497⟩,(R u85 Z1104 85),(R u37 Z1882 37),Z2813⟩,⟨⟨Z648,Z3936,Z648,Z648⟩,(R u121 Z1271 121),Z2047,Z3187⟩⟩,⟨⟨⟨Z88,Z3445,Z88,Z88⟩,⟨Z804,Z4029,Z804,Z804⟩,Z1544,(R (R Z2483 u108 108) u111 111)⟩,⟨⟨Z335,Z3633,Z335,Z335⟩,⟨(R Z986 u91 91),Z4105,(R Z986 u91 91),(R Z986 u91 91)⟩,(R u106 Z1752 106),Z2682⟩,⟨⟨Z519,Z3862,Z519,Z519⟩,(R u21 Z1142 21),(R u37 Z1910 37),Z2871⟩,⟨⟨Z697,Z3954,Z697,Z697⟩,(R Z1337 u122 122),(R u106 Z2161 106),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩⟩,⟨⟨⟨Z150,Z3508,Z150,Z150⟩,⟨Z821,Z4047,Z821,Z821⟩,(R Z1575 u63 63),Z2579⟩,⟨⟨Z402,Z3670,Z402,Z402⟩,⟨Z1026,Z4133,Z1026,Z1026⟩,Z1799,Z2698⟩,⟨⟨(R Z561 u91 91),Z3899,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1190,(R u37 Z1960 37),(R u121 Z2939 121)⟩,⟨⟨Z720,Z3972,Z720,Z720⟩,Z1440,(R u37 Z2291 37),Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z756,Z3994,Z756,Z756⟩,Z1503,(R u106 Z2366 106)⟩,⟨⟨Z185,Z3566,Z185,Z185⟩,⟨Z901,Z4071,Z901,Z901⟩,Z1635,(R Z2646 u123 123)⟩,⟨⟨Z471,Z3760,Z471,Z471⟩,⟨(R u85 Z1066 85),Z4158,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1848,Z2793⟩,⟨⟨(R Z616 u108 108),Z3923,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1221,Z2025,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3418,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z784,Z4013,Z784,Z784⟩,Z1529,Z2435⟩,⟨⟨Z291,Z3608,Z291,Z291⟩,⟨Z936,Z4090,Z936,Z936⟩,(R u37 (R u1 Z1666 1) 37),Z2664⟩,⟨⟨(R u106 Z501 106),Z3823,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u85 Z1108 85),(R u101 Z1891 101),Z2838⟩,⟨⟨(R Z666 u69 69),Z3941,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1305,Z2051,Z3204⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3454,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z808,(R Z4034 u91 91),Z808,Z808⟩,Z1548,(R Z2487 u108 108)⟩,⟨⟨(R Z349 u69 69),Z3645,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1001,Z4109,Z1001,Z1001⟩,(R u106 Z1756 106),Z2686⟩,⟨⟨Z524,Z3868,Z524,Z524⟩,(R u85 Z1157 85),(R u101 Z1932 101),(R Z2885 u64 64)⟩,⟨⟨Z705,Z3958,Z705,Z705⟩,Z1358,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u127 Z3294 127)⟩⟩,⟨⟨⟨Z159,Z3514,Z159,Z159⟩,⟨Z825,(R Z4052 u91 91),Z825,Z825⟩,Z1582,(R Z2589 u122 122)⟩,⟨⟨Z406,Z3690,Z406,Z406⟩,⟨Z1035,Z4138,Z1035,Z1035⟩,Z1809,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z565,Z3903,Z565,Z565⟩,Z1196,(R u37 Z1972 37),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z724,Z3977,Z724,Z724⟩,Z1447,(R u101 Z2322 101),Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3376,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z771,Z4000,Z771,Z771⟩,Z1511,(R u106 Z2372 106)⟩,⟨⟨Z189,Z3572,Z189,Z189⟩,⟨Z920,Z4075,Z920,Z920⟩,Z1642,Z2651⟩,⟨⟨(R Z484 u42 42),Z3764,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4165,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R Z1866 u108 108),Z2797⟩,⟨⟨Z622,Z3927,Z622,Z622⟩,Z1225,Z2030,Z3158⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3427,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z790,Z4019,Z790,Z790⟩,Z1536,(R Z2457 u44 44)⟩,⟨⟨(R Z298 u69 69),Z3614,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z959,Z4094,Z959,Z959⟩,(R u101 (R u65 Z1704 65) 101),Z2674⟩,⟨⟨(R u106 Z505 106),Z3829,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1128,(R u101 Z1896 101),Z2842⟩,⟨⟨Z671,(R Z3945 u91 91),Z671,Z671⟩,(R (R Z1314 u28 28) u58 58),Z2055,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z812,Z4038,Z812,Z812⟩,Z1553,Z2560⟩,⟨⟨Z379,Z3656,Z379,Z379⟩,⟨(R Z1014 u28 28),Z4124,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1770,Z2690⟩,⟨⟨Z539,Z3877,Z539,Z539⟩,(R u85 Z1167 85),(R u101 Z1936 101),Z2893⟩,⟨⟨Z709,Z3963,Z709,Z709⟩,Z1432,(R (R Z2192 u41 41) u44 44),(R u127 Z3298 127)⟩⟩,⟨⟨⟨Z173,Z3521,Z173,Z173⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4057 u91 91),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u127 Z1589 127),Z2594⟩,⟨⟨(R u65 Z434 65),Z3696,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1039,Z4144,Z1039,Z1039⟩,Z1814,Z2764⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3908,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1201,(R u101 Z1988 101),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z740,Z3982,Z740,Z740⟩,(R u85 Z1475 85),Z2333,Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3386,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z775 u111 111),Z4004,(R Z775 u111 111),(R Z775 u111 111)⟩,Z1515,Z2379⟩,⟨⟨Z262,Z3579,Z262,Z262⟩,⟨Z924,Z4080,Z924,Z924⟩,Z1648,Z2656⟩,⟨⟨Z491,Z3782,Z491,Z491⟩,(R u21 Z1080 21),(R Z1870 u108 108),Z2803⟩,⟨⟨(R Z643 u5 5),Z3932,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1229,Z2043,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z794,Z4024,Z794,Z794⟩,Z1540,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z326 u5 5),Z3618,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z972,Z4098,Z972,Z972⟩,(R Z1734 u42 42),Z2678⟩,⟨⟨Z515,Z3858,Z515,Z515⟩,(R u21 Z1132 21),(R u37 Z1906 37),(R u127 Z2852 127)⟩,⟨⟨Z690,Z3949,Z690,Z690⟩,Z1325,Z2060,(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z816,Z4043,Z816,Z816⟩,Z1559,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z394,Z3663,Z394,Z394⟩,⟨Z1018,Z4128,Z1018,Z1018⟩,Z1791,Z2694⟩,⟨⟨Z547,Z3895,Z547,Z547⟩,Z1180,(R u101 Z1940 101),Z2908⟩,⟨⟨Z715,Z3967,Z715,Z715⟩,Z1436,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3302⟩⟩,⟨⟨⟨Z177,Z3539,Z177,Z177⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z4061 u91 91),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1606,Z2626⟩,⟨⟨(R u65 Z446 65),Z3746,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u21 Z1046 21),Z4149,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R Z1839 u44 44),Z2770⟩,⟨⟨Z594,Z3914,Z594,Z594⟩,Z1213,(R Z2009 u111 111),Z3096⟩,⟨⟨Z745,(R Z3986 u91 91),Z745,Z745⟩,(R u85 Z1484 85),Z2345,Z3324⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
