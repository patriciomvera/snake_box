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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (lf 29140078370853) (lf 13758963909) (lf 9150634525732254580904)) (node (node (lf 110510650499205) (lf 126454307012636) (lf 110510650499205) (lf 110510650499205)) (lf 1532067) (lf 15906513101) (lf 16779067570)) (node (node (lf 99516339626117) (lf 131952670539816) (lf 99516339626117) (lf 99516339626117)) (lf 837768498751226002) (lf 16846135515) (lf 3162371)) (node (node (lf 121508719730829) (lf 126457259802696) (lf 121508719730829) (lf 121508719730829)) (lf 139100906021045) (lf 1603340847750348836) (lf 3522871))) (node (node (node (lf 2483101701) (lf 9663963152) (lf 2483101701) (lf 2483101701)) (lf 8412490009117514285188) (lf 127007486189767) (lf 139104396091621)) (node (node (lf 112711552868493) (lf 125354929586206) (lf 112711552868493) (lf 112711552868493)) (lf 15906218125) (lf 1712335) (lf 16980599003)) (node (node (lf 30238650327047) (lf 138550545711156) (lf 30238650327047) (lf 30238650327047)) (lf 828761849185206420) (lf 14832853149) (lf 3260685)) (node (node (lf 1318945) (lf 15772418144) (lf 1318945) (lf 1318945)) (lf 9298023808193998979228) (lf 1071984270166999206) (lf 3195205))) (node (node (node (lf 1543626759) (lf 86871619387416) (lf 1543626759) (lf 1543626759)) (lf 26940786647049) (lf 114912455614661) (lf 13503516619794991923246)) (node (node (lf 7674638256168252850316) (lf 1597475) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 62128917192721) (lf 141304224653533)) (node (node (lf 10330320810210796666888) (lf 109964048269376) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 864792845361676440) (lf 1843407) (lf 3522841)) (node (node (lf 53330676293657) (lf 16643981419) (lf 53330676293657) (lf 53330676293657)) (lf 864796144299262110) (lf 62129454227529) (lf 3211601))) (node (node (node (lf 22541666164743) (lf 131951596797976) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034123428) (lf 1679555) (lf 13577312605488242360368)) (node (node (lf 29138736029701) (lf 16107462768) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607919) (lf 8855446076609906966728) (lf 17249050817)) (node (node (lf 50029859676187) (lf 15301640259) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311931) (lf 193520556703776) (lf 3162411)) (node (lf 123708011454621) (lf 7121298999747529801888) (lf 136904835915977) (lf 3506533)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528088969221) (lf 125907571875973) (lf 1958123)) (node (node (lf 92919001391241) (lf 136349911810076) (lf 92919001391241) (lf 92919001391241)) (lf 4094042157) (lf 13758931085) (lf 843863)) (node (node (lf 6641530511650192507012) (lf 105565196386356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 169328817643540) (lf 16846119067) (lf 3252619)) (node (node (lf 8117414155484147122316) (lf 136352864600136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472885) (lf 1062977070778040516) (lf 3211583))) (node (node (node (lf 4630683653) (lf 9664225296) (lf 4630683653) (lf 4630683653)) (lf 30239724216359) (lf 127007083520135) (lf 139104396091565)) (node (node (lf 1171471) (lf 131951999451166) (lf 1171471) (lf 1171471)) (lf 3288719375) (lf 1958095) (lf 16846119099)) (node (node (lf 118207768879251) (lf 13422362678) (lf 118207768879251) (lf 118207768879251)) (lf 4228309015) (lf 15101304989) (lf 3490065)) (node (node (lf 35736342749209) (lf 126459138850916) (lf 35736342749209) (lf 35736342749209)) (lf 35738356211759) (lf 1908841) (lf 3342663))) (node (node (node (lf 4765048839) (lf 98966247473176) (lf 4765048839) (lf 4765048839)) (lf 10920940892388331929608) (lf 128107132035269) (lf 16175194287)) (node (node (lf 1812111379) (lf 13423108168) (lf 1812111379) (lf 1812111379)) (lf 35737416605737) (lf 114912858284177) (lf 1153060609606910140)) (node (node (lf 1261025489527668744) (lf 126456722931776) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4228341787) (lf 1794207) (lf 3522847)) (node (node (lf 106113677910173) (lf 136355548954736) (lf 106113677910173) (lf 106113677910173)) (lf 1441187619047702560) (lf 57731139051561) (lf 3293533))) (node (node (node (lf 22541666230281) (lf 10469269532) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034107016) (lf 1794255) (lf 132507192074417)) (node (node (lf 10182836931262867980292) (lf 16912769148) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132504104607917) (lf 14832672917) (lf 17248952513)) (node (node (lf 981886983952629915) (lf 876611) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723839311925) (lf 15101304993) (lf 3309867)) (node (lf 123708011454609) (lf 9445602264933327044768) (lf 132506789388489) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 8412634141899923931268) (lf 68727060930661)) (node (node (lf 6198790635083801870468) (lf 92369580261406) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686309) (lf 8707854109071898083468) (lf 25233924200)) (node (node (lf 47830433718291) (lf 117659824472116) (lf 47830433718291) (lf 47830433718291)) (lf 101716973740197) (lf 68725718605853) (lf 3326211)) (node (node (lf 86440483642843358226989070) (lf 126458199326806) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 103915996946589) (lf 1062977070777794724) (lf 3375425))) (node (node (node (lf 10000375941) (lf 123154966773776) (lf 10000375941) (lf 10000375941)) (lf 88859811120685952352403462) (lf 7896134315035445444742) (lf 130307497500845)) (node (node (lf 96217938927759) (lf 11275624488) (lf 96217938927759) (lf 96217938927759)) (lf 7449468967) (lf 62128917192783) (lf 208915598770236)) (node (node (lf 118208171532435) (lf 15435874358) (lf 118208171532435) (lf 118208171532435)) (lf 136902151184565) (lf 16980353181) (lf 3277077)) (node (node (lf 53330676293663) (lf 138553766936676) (lf 53330676293663) (lf 53330676293663)) (lf 34638307647519) (lf 57731273498665) (lf 3490121))) (node (node (node (lf 13355786375) (lf 13087473688) (lf 13355786375) (lf 13355786375)) (lf 92919941079177) (lf 1044945627757707400) (lf 131407143362735)) (node (node (lf 12013756563) (lf 15033720928) (lf 12013756563) (lf 12013756563)) (lf 62126769446953) (lf 132505178579145) (lf 17249034479)) (node (node (lf 101715094462601) (lf 136352327729216) (lf 101715094462601) (lf 101715094462601)) (lf 12685107355) (lf 1695903) (lf 3309863)) (node (lf 123705863954585) (lf 106115691421881) (lf 66527500509225) (lf 3440993))) (node (node (node (lf 84122371432583) (lf 10469425180) (lf 84122371432583) (lf 84122371432583)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 9445818464107210014896)) (node (node (lf 10537312403) (lf 11274838056) (lf 10537312403) (lf 10537312403)) (lf 132503030800529) (lf 14765555860) (lf 141304224751809)) (node (node (lf 51131384569883) (lf 16107724912) (lf 51131384569883) (lf 51131384569883)) (lf 33538661785629) (lf 15504023779) (lf 3244337)) (node (lf 1335331) (lf 581699) (lf 128108474212521) (lf 3408241)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 99517413499013) (lf 56629748359175) (lf 68726792429613)) (node (node (lf 86321394720901) (lf 13087522846) (lf 86321394720901) (lf 86321394720901)) (lf 12684992677) (lf 7449731143) (lf 17181909176)) (node (node (lf 30238247673863) (lf 12080472116) (lf 30238247673863) (lf 30238247673863)) (lf 103916265447573) (lf 12839492372788972978204) (lf 3514795)) (node (node (lf 10551816850933027094542) (lf 136353804124246) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 7084401006900703232156) (lf 131407277777095) (lf 3506497))) (node (node (node (lf 13221666949) (lf 131951059927056) (lf 13221666949) (lf 13221666949)) (lf 783718705347707014) (lf 12101532530700077023300) (lf 9298226494919463764140)) (node (node (lf 82209907429036952849055752) (lf 1335350) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879702671) (lf 53331750395921) (lf 1711436585126035516)) (node (node (lf 963857191877664902) (lf 16643981366) (lf 963857191877664902) (lf 963857191877664902)) (lf 106115288604825) (lf 1843419) (lf 3408153)) (node (node (lf 53328528777233) (lf 136354877866086) (lf 53328528777233) (lf 53328528777233)) (lf 12953575599) (lf 66527500755017) (lf 3260747))) (node (node (node (lf 11208417415) (lf 125354526933016) (lf 11208417415) (lf 11208417415)) (lf 97318121808009) (lf 745551) (lf 62129722695761)) (node (node (lf 29138736029715) (lf 15436374118) (lf 29138736029715) (lf 29138736029715)) (lf 91882494649641645491191824) (lf 132505178579089) (lf 140754267521214)) (node (node (lf 828746454143238280) (lf 14362001475) (lf 828746454143238280) (lf 828746454143238280)) (lf 9224227824150620029082) (lf 193520556802128) (lf 3424553)) (node (lf 106113677893785) (lf 106115557171361) (lf 128108608659625) (lf 3539297))) (node (node (node (lf 110511187370119) (lf 109961632350236) (lf 110511187370119) (lf 110511187370119)) (lf 1925293) (lf 7315628109) (lf 9445818463007429755056)) (node (node (lf 10537345173) (lf 123156577386536) (lf 10537345173) (lf 10537345173)) (lf 8855301943827497320592) (lf 14430036119) (lf 141303956250849)) (node (node (lf 103914654638229) (lf 16913031292) (lf 103914654638229) (lf 103914654638229)) (lf 106115557187765) (lf 1603340847951945796) (lf 3506485)) (node (lf 1368227) (lf 1613893) (lf 136904835670185) (lf 3539313))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (lf 55528357437477) (lf 125907840344261) (lf 893035)) (node (node (lf 92919001325701) (lf 10469859356) (lf 92919001325701) (lf 92919001325701)) (lf 1925307) (lf 14027432077) (lf 991335)) (node (node (lf 10537312389) (lf 136350717116456) (lf 10537312389) (lf 10537312389)) (lf 1482805) (lf 14832853147) (lf 3187075)) (node (node (lf 6936696433977169445004) (lf 13422649416) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021021) (lf 13134568226422339960868) (lf 3359035))) (node (node (node (lf 4630585349) (lf 10939924496) (lf 4630585349) (lf 4630585349)) (lf 8412526037914533249156) (lf 113812943986823) (lf 132507057823949)) (node (node (lf 112711552966797) (lf 126454441230366) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488437388) (lf 16040730831) (lf 16980598971)) (node (node (lf 84023517438318590189256710) (lf 12885426230) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 846776247694688404) (lf 139103053766813) (lf 3162383)) (node (node (lf 18144022470681) (lf 131956428636256) (lf 18144022470681) (lf 18144022470681)) (lf 1564735) (lf 1044962122311188646) (lf 3227973))) (node (node (node (lf 2617368583) (lf 10200834072) (lf 2617368583) (lf 2617368583)) (lf 10920688686960707141640) (lf 128106595147973) (lf 16175194343)) (node (node (lf 7674638256168252850312) (lf 1335363) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622121) (lf 101553901283135817486237712) (lf 141304224522429)) (node (node (lf 1261025489527685140) (lf 117660629778496) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1116998273120665752) (lf 1843359) (lf 3277083)) (node (node (lf 53330676293649) (lf 16644923512) (lf 53330676293649) (lf 53330676293649)) (lf 1581121) (lf 62129454227497) (lf 3359063))) (node (node (node (lf 40133852209159) (lf 136349643374616) (lf 40133852209159) (lf 40133852209159)) (lf 8560081976655523119240) (lf 1794253) (lf 13577312604388730732592)) (node (node (lf 29139004465157) (lf 16643981347) (lf 29139004465157) (lf 29139004465157)) (lf 106114751766697) (lf 8265082710607389065360) (lf 17249018097)) (node (node (lf 10404369013426366930962) (lf 15302418532) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723570860085) (lf 1585320401323032608) (lf 3195179)) (node (lf 106113677861009) (lf 9445602264933595545776) (lf 136904835915945) (lf 3539301)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (lf 55528894341157) (lf 15369609413) (lf 1925347)) (node (node (lf 110511187435657) (lf 138548935098396) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 15906611405) (lf 843831)) (node (node (lf 1237015) (lf 12080144436) (lf 1237015) (lf 1237015)) (lf 169328347742228) (lf 1810525) (lf 3260675)) (node (node (lf 8117414157133615890572) (lf 138551887888456) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557073053) (lf 1062977070778040484) (lf 3244351))) (node (node (node (lf 10000343173) (lf 13087408144) (lf 10000343173) (lf 10000343173)) (lf 30239321546759) (lf 127008023109831) (lf 132507057627309)) (node (node (lf 43433863667727) (lf 136350046027806) (lf 43433863667727) (lf 43433863667727)) (lf 7449485359) (lf 16040714383) (lf 2072701)) (node (node (lf 87421443301511) (lf 14362001462) (lf 87421443301511) (lf 87421443301511)) (lf 1396149973036613654) (lf 139103322218701) (lf 3522833)) (node (node (lf 53328528793625) (lf 15772450916) (lf 53328528793625) (lf 53328528793625)) (lf 35738356211743) (lf 62129454243941) (lf 3408201))) (node (node (node (lf 9597689991) (lf 10200989720) (lf 9597689991) (lf 9597689991)) (lf 10920940892388331913224) (lf 128106595131529) (lf 132507191861423)) (node (node (lf 10134659219) (lf 14362001443) (lf 10134659219) (lf 10134659219)) (lf 62125695672361) (lf 123709085573265) (lf 1153060609606779068)) (node (node (lf 84122774184073) (lf 12885778496) (lf 84122774184073) (lf 84122774184073)) (lf 1414164371881811994) (lf 1761487) (lf 3211559)) (node (node (lf 123705863954589) (lf 138554572243056) (lf 123705863954589) (lf 123705863954589)) (lf 11806208975238779502624) (lf 66528037642313) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 10940022812) (lf 40133852274697) (lf 40133852274697)) (lf 368675) (lf 1925327) (lf 141303419363537)) (node (node (lf 99516071190675) (lf 98967321215016) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833297) (lf 1802436) (lf 17248821441)) (node (node (lf 981886983952621714) (lf 1925187) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738221912093) (lf 17248821409) (lf 3326251)) (node (lf 8264866511433774596240) (lf 9445602263833815416992) (lf 132506789388457) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 99517145063557) (lf 1630279) (lf 68727060930637)) (node (node (lf 7379382255801213173892) (lf 98966650126366) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12685025453) (lf 1695823) (lf 141303956185273)) (node (node (lf 17044108140551) (lf 123157382692916) (lf 17044108140551) (lf 17044108140551)) (lf 101716973740181) (lf 68725987057741) (lf 3350935)) (node (node (lf 10551681742394114621454) (lf 14362173526) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 139100905971885) (lf 1892455) (lf 3408193))) (node (node (node (lf 11074117765) (lf 125353990062096) (lf 11074117765) (lf 11074117765)) (lf 96218610196615) (lf 8486430125394151096454) (lf 139104127393965)) (node (node (lf 113810124972175) (lf 12080021539) (lf 113810124972175) (lf 113810124972175)) (lf 91277957943850287122137102) (lf 53331750412305) (lf 208915598639164)) (node (node (lf 118208171532423) (lf 876598) (lf 118208171532423) (lf 118208171532423)) (lf 101716973658265) (lf 139103053652125) (lf 3211543)) (node (node (lf 35736342732825) (lf 15435915366) (lf 35736342732825) (lf 35736342732825)) (lf 11732417495893935570990) (lf 66528037642343) (lf 3539273))) (node (node (node (lf 10134610055) (lf 109961363914776) (lf 10134610055) (lf 10134610055)) (lf 128104447402149) (lf 1044949476249747592) (lf 8855513644349823500462)) (node (node (lf 801725406134829203) (lf 15301640227) (lf 801725406134829203) (lf 801725406134829203)) (lf 62125695639569) (lf 114912724066449) (lf 2105595)) (node (node (lf 101715631349909) (lf 138551351017536) (lf 101715631349909) (lf 101715631349909)) (lf 12819325107) (lf 1008926177661403294) (lf 3326247)) (node (lf 106113677910161) (lf 106115691389105) (lf 132506789404901) (lf 3473761))) (node (node (node (lf 92918464454791) (lf 105563585773596) (lf 92918464454791) (lf 92918464454791)) (lf 1433773) (lf 1679437) (lf 8892402629997261095088)) (node (node (lf 12147925139) (lf 13087604776) (lf 12147925139) (lf 12147925139)) (lf 132504104607889) (lf 14765555860) (lf 141304224686305)) (node (node (lf 51131384569877) (lf 16643981379) (lf 51131384569877) (lf 51131384569877)) (lf 68723570810925) (lf 8634112179769926238370) (lf 3391797)) (node (lf 303139) (lf 1614019) (lf 136905372803273) (lf 3441009)))) (node (node (node (node (lf 1597587) (lf 83572547584016) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 98531217785703672605851654) (lf 110016382146554406048989228)) (node (node (lf 112709673787525) (lf 109961766567966) (lf 112709673787525) (lf 112709673787525)) (lf 11611185293) (lf 7449731087) (lf 16712007864)) (node (node (lf 47830433718279) (lf 15772057652) (lf 47830433718279) (lf 47830433718279)) (lf 101716973625493) (lf 15101305051) (lf 3547567)) (node (node (lf 10805829783) (lf 138552827412566) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401697964) (lf 128108608413863) (lf 3522881))) (node (node (node (lf 13221798021) (lf 136349106503696) (lf 13221798021) (lf 13221798021)) (lf 1035923583015338118) (lf 12101532526851584983048) (lf 1957999)) (node (node (lf 6493974569610265067656) (lf 12885426211) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040468655) (lf 62128917192777) (lf 141304224768221)) (node (node (lf 963857191810515078) (lf 16912449590) (lf 963857191810515078) (lf 963857191810515078)) (lf 136902151184553) (lf 15101255887) (lf 3424537)) (node (node (lf 53330676293661) (lf 138553901154406) (lf 53330676293661) (lf 53330676293661)) (lf 12953575583) (lf 66527500754985) (lf 3293515))) (node (node (node (lf 13356032135) (lf 126454038577176) (lf 13356032135) (lf 13356032135)) (lf 101716168319113) (lf 876623) (lf 62129722499121)) (node (node (lf 29139004465171) (lf 1335403) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783081) (lf 132506252353737) (lf 17249050873)) (node (node (lf 828750302635278472) (lf 14362894422) (lf 828750302635278472) (lf 828750302635278472)) (lf 1548349) (lf 1585320401323032608) (lf 3457321)) (node (lf 123705863938201) (lf 106115557105825) (lf 136905372803303) (lf 3391845))) (node (node (node (lf 110512261111943) (lf 117658213859356) (lf 110512261111943) (lf 110512261111943)) (lf 1433763) (lf 7315496973) (lf 2056419)) (node (node (lf 99516071190661) (lf 125355600674856) (lf 99516071190661) (lf 99516071190661)) (lf 12550840499) (lf 14430027926) (lf 141303956250817)) (node (node (lf 121508719763613) (lf 117661166649416) (lf 121508719763613) (lf 121508719763613)) (lf 106115557187741) (lf 1603340847951945764) (lf 3522869)) (node (lf 1466531) (lf 55530505183301) (lf 9150666052579048063176) (lf 3252619))))) (node (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (lf 29139809902597) (lf 15369576645) (lf 909419)) (node (node (lf 110511187370117) (lf 15771861020) (lf 110511187370117) (lf 110511187370117)) (lf 1053944579064430754) (lf 14832738501) (lf 991319)) (node (node (lf 12147990677) (lf 138549740404776) (lf 12147990677) (lf 12147990677)) (lf 33538661720085) (lf 2056411) (lf 3195139)) (node (node (lf 8117288054694580748428) (lf 15772221512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557138605) (lf 130307766132933) (lf 3391803))) (node (node (node (lf 1409392645) (lf 9664118800) (lf 1409392645) (lf 1409392645)) (lf 8412526040113556504708) (lf 127008023060679) (lf 132507057823917)) (node (node (lf 918828891648401540) (lf 10604077086) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719399) (lf 1695943) (lf 2056411)) (node (node (lf 84023517546408279781031942) (lf 548918) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 846777897163456660) (lf 15101305037) (lf 3244303)) (node (node (lf 35736342749213) (lf 136354475212896) (lf 35736342749213) (lf 35736342749213)) (lf 35738356244535) (lf 1071984270166769830) (lf 3342661))) (node (node (node (lf 2617434119) (lf 10939990040) (lf 2617434119) (lf 2617434119)) (lf 10920940892388331929636) (lf 110514274869385) (lf 132507192058063)) (node (node (lf 7674638256168252833928) (lf 1597603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688745) (lf 123709085573321) (lf 139104127525053)) (node (node (lf 1261021641035644936) (lf 123158187999296) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228358203) (lf 1794263) (lf 3490077)) (node (node (lf 88521357631641) (lf 16912449643) (lf 88521357631641) (lf 88521357631641)) (lf 11806208975238779502624) (lf 66527500738633) (lf 3244381))) (node (node (node (lf 22541666164741) (lf 138548666662936) (lf 22541666164741) (lf 22541666164741)) (lf 8560118005452542083208) (lf 1925325) (lf 141303419363565)) (node (node (lf 83417800140907063963435012) (lf 16644333688) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030833321) (lf 8855378520966094717072) (lf 17249018081)) (node (node (lf 87421711769747) (lf 15435874371) (lf 87421711769747) (lf 87421711769747)) (lf 35738221977645) (lf 15101305041) (lf 3244331)) (node (lf 123705863905425) (lf 9445602264933595545760) (lf 128108608430249) (lf 3178861)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 13758931077) (lf 2056427)) (node (node (lf 110512261177481) (lf 10603487262) (lf 110512261177481) (lf 110512261177481)) (lf 7315234853) (lf 14832738445) (lf 712759)) (node (node (lf 17044108140563) (lf 13087703092) (lf 17044108140563) (lf 17044108140563)) (lf 1387141674136010772) (lf 68725987057755) (lf 3285391)) (node (node (lf 1302559) (lf 123159664394326) (lf 1302559) (lf 1302559)) (lf 139101174472877) (lf 1044961022799544484) (lf 3277119))) (node (node (node (lf 11074084997) (lf 109960827043856) (lf 11074084997) (lf 11074084997)) (lf 56628540153895) (lf 127007486173319) (lf 139104127590605)) (node (node (lf 9961593105863934074886) (lf 138549069316126) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228243495) (lf 1712209) (lf 68726792364093)) (node (node (lf 118208171548823) (lf 15033172022) (lf 118208171548823) (lf 118208171548823)) (lf 106115288703145) (lf 16980353229) (lf 3178773)) (node (node (lf 35736342749201) (lf 131956697071716) (lf 35736342749201) (lf 35736342749201)) (lf 35738356146207) (lf 66527500755045) (lf 3424585))) (node (node (node (lf 10134560903) (lf 105563317338136) (lf 10134560903) (lf 10134560903)) (lf 97318121824421) (lf 1044949476249747652) (lf 16040911055)) (node (node (lf 12013707411) (lf 14362632278) (lf 12013707411) (lf 12013707411)) (lf 62126769446957) (lf 132505178595473) (lf 1139548160517701820)) (node (node (lf 101715094462613) (lf 15772155968) (lf 101715094462613) (lf 101715094462613)) (lf 12819341499) (lf 14430101663) (lf 3227943)) (node (node (lf 88521357598865) (lf 138555109113976) (lf 88521357598865) (lf 88521357598865)) (lf 1441187619047604256) (lf 66528037642281) (lf 3375457))) (node (node (node (lf 40134926016521) (lf 92369446043676) (lf 40134926016521) (lf 40134926016521)) (lf 483373) (lf 1794243) (lf 141303419347153)) (node (node (lf 10268876947) (lf 11274731560) (lf 10268876947) (lf 10268876947)) (lf 106114751733905) (lf 1802388) (lf 141304224751857)) (node (node (lf 1286173) (lf 1925315) (lf 1286173) (lf 1286173)) (lf 68723839311917) (lf 141302345474209) (lf 3457327)) (node (lf 8265006124671624773784) (lf 1597507) (lf 136904835899593) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (lf 125906229469349) (lf 56630151028807) (lf 68727060930605)) (node (node (lf 7379454317793297612932) (lf 10603642910) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879686285) (lf 5436465223) (lf 17181909224)) (node (node (lf 30238650343447) (lf 125356405981236) (lf 30238650343447) (lf 30238650343447)) (lf 99517816152213) (lf 53332555702301) (lf 3416479)) (node (node (lf 10551816850933027127318) (lf 15772336214) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 139100905971869) (lf 61029808136231) (lf 3440961))) (node (node (node (lf 13221601413) (lf 126453501706256) (lf 13221601413) (lf 13221601413)) (lf 127005338443943) (lf 8486466157489704943750) (lf 8855504637150434525356)) (node (node (lf 927837191354310790) (lf 12080930868) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702695) (lf 53331750395977) (lf 1711436585126035516)) (node (node (lf 711652314142883974) (lf 1925174) (lf 711652314142883974) (lf 711652314142883974)) (lf 136901614280873) (lf 9298167940976811278492) (lf 3277079)) (node (node (lf 53328528777241) (lf 15772467302) (lf 53328528777241) (lf 53328528777241)) (lf 11732412989545260630046) (lf 62129454243913) (lf 3162443))) (node (node (node (lf 11208351879) (lf 117657945423896) (lf 11208351879) (lf 11208351879)) (lf 101716705222823) (lf 1044949476249731208) (lf 1974385)) (node (node (lf 1220629) (lf 15302156388) (lf 1220629) (lf 1220629)) (lf 62126769446929) (lf 132506252353741) (lf 2105583)) (node (node (lf 720660063086346376) (lf 13422362691) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550824091) (lf 1843297) (lf 3375401)) (node (lf 123708011454623) (lf 106115691389089) (lf 136904835916005) (lf 3490145))) (node (node (node (lf 110510650499207) (lf 10469531676) (lf 110510650499207) (lf 110510650499207)) (lf 1417379) (lf 6241787981) (lf 9445818464107209818288)) (node (node (lf 86321931657349) (lf 109962437656616) (lf 86321931657349) (lf 86321931657349)) (lf 8855301943827497320616) (lf 1761367) (lf 141304224686273)) (node (node (lf 85837127663781805736280084) (lf 16644595832) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810909) (lf 1876069) (lf 3424565)) (node (lf 319523) (lf 1630403) (lf 136905372803241) (lf 3457393)))) (node (node (node (node (lf 873787397950718084) (lf 85771570872336) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436549) (lf 98531217821735768159698950) (lf 110016824881924623630434348)) (node (node (lf 95118293082253) (lf 117658348077086) (lf 95118293082253) (lf 95118293082253)) (lf 15906218149) (lf 12322920481182758518798) (lf 140754200363192)) (node (node (lf 47832447000599) (lf 131953475846196) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163571364) (lf 139103322218715) (lf 3383707)) (node (node (lf 12819095695) (lf 125359358771296) (lf 12819095695) (lf 12819095695)) (lf 9298023808194401697948) (lf 127008828350631) (lf 3547567))) (node (node (node (lf 1105927) (lf 138548129792016) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 12101532530700077023240) (lf 62129856897103)) (node (node (lf 7674566190327676371080) (lf 12886237248) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226791) (lf 53331750363153) (lf 141304224768189)) (node (node (lf 1253401) (lf 12885450816) (lf 1253401) (lf 1253401)) (lf 136902151184537) (lf 1843415) (lf 3473689)) (node (node (lf 35736342700049) (lf 16107044971) (lf 35736342700049) (lf 35736342700049)) (lf 12819325087) (lf 57731273269289) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 10201423896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128104447385737) (lf 12175328519692063703106) (lf 13577312605488510992464)) (node (node (lf 15944596496389) (lf 1925283) (lf 15944596496389) (lf 15944596496389)) (lf 132503030849705) (lf 132505178546321) (lf 17249050865)) (node (node (lf 828750302635262088) (lf 15033172035) (lf 828750302635262088) (lf 828750302635262088)) (lf 35738222026805) (lf 193520556802080) (lf 3506473)) (node (lf 106113677893777) (lf 141300197728433) (lf 132506789404873) (lf 3424613))) (node (node (node (lf 84122371432581) (lf 123155772080156) (lf 84122371432581) (lf 84122371432581)) (lf 1532079) (lf 14027432133) (lf 2056371)) (node (node (lf 10268876933) (lf 126455112319016) (lf 10268876933) (lf 10268876933)) (lf 12148170899) (lf 1794139) (lf 141303956119745)) (node (node (lf 103914386137229) (lf 123158724870216) (lf 103914386137229) (lf 103914386137229)) (lf 139101174472891) (lf 13134568226422339960868) (lf 3359031)) (node (lf 1859747) (lf 55530236715013) (lf 9150666052579048063144) (lf 3375481))))) (node (node (node (node (node (lf 548883) (lf 3506553) (lf 548883) (lf 548883)) (lf 55528894308389) (lf 13490495621) (lf 1941739)) (node (node (lf 110512261111941) (lf 131951865233436) (lf 110512261111941) (lf 110512261111941)) (lf 3288703013) (lf 15906480325) (lf 991287)) (node (node (lf 12147925125) (lf 12080037940) (lf 12147925125) (lf 12147925125)) (lf 169328817643556) (lf 1794203) (lf 3227907)) (node (node (lf 8117414157133615939724) (lf 131954818023496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557138589) (lf 128108474179749) (lf 3178813))) (node (node (node (lf 2483200005) (lf 105562780467216) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 118210990497927) (lf 139104396091597)) (node (node (lf 918828892453707908) (lf 15771877406) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 16040714439) (lf 2056379)) (node (node (lf 87421443301523) (lf 1597494) (lf 87421443301523) (lf 87421443301523)) (lf 34638307581975) (lf 16980386013) (lf 3260687)) (node (node (lf 53328528793629) (lf 138553498501216) (lf 53328528793629) (lf 53328528793629)) (lf 35738356244511) (lf 1071983720075411622) (lf 3227975))) (node (node (node (lf 4764917767) (lf 92369177608216) (lf 4764917767) (lf 4764917767)) (lf 10920940888539839889416) (lf 114912455614601) (lf 132507192058031)) (node (node (lf 1543675923) (lf 13422362659) (lf 1543675923) (lf 1543675923)) (lf 62126769446959) (lf 132505178595529) (lf 1153060609606910172)) (node (node (lf 1261025489527685128) (lf 125357211287616) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4094124059) (lf 14698602655) (lf 3359007)) (node (node (lf 88521357631633) (lf 16913358972) (lf 88521357631633) (lf 88521357631633)) (lf 1441187619047702576) (lf 66527500738601) (lf 3277149))) (node (node (node (lf 40133852209157) (lf 86871887822876) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034123400) (lf 1695939) (lf 132507192107217)) (node (node (lf 10182728842672787832836) (lf 16912449571) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106114751766673) (lf 8855446076609906966672) (lf 17249018049)) (node (node (lf 102815008792731) (lf 15436636262) (lf 102815008792731) (lf 102815008792731)) (lf 35738221977629) (lf 17248821469) (lf 3260715)) (node (lf 123708011454617) (lf 9445602264933595480224) (lf 136905372803301) (lf 3195245)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (lf 99517413531813) (lf 15369543813) (lf 1941613)) (node (node (lf 110512261243017) (lf 10940039198) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 15906480269) (lf 2039929)) (node (node (lf 30238247673875) (lf 109963242962996) (lf 30238247673875) (lf 30238247673875)) (lf 103916265447603) (lf 53332555816989) (lf 3293443)) (node (node (lf 17044242358287) (lf 125358687682646) (lf 17044242358287) (lf 17044242358287)) (lf 139101174472861) (lf 1062975421309026468) (lf 3350935))) (node (node (node (lf 13221568645) (lf 117657408552976) (lf 13221568645) (lf 13221568645)) (lf 88859811084653856798556166) (lf 127008023044231) (lf 139104127590573)) (node (node (lf 87420906365063) (lf 11274616867) (lf 87420906365063) (lf 87420906365063)) (lf 3154436111) (lf 53331750412361) (lf 208915598770268)) (node (node (lf 118207768879239) (lf 15301640246) (lf 118207768879239) (lf 118207768879239)) (lf 106115288703129) (lf 14832738461) (lf 3227925)) (node (node (lf 53328528793617) (lf 136354743648356) (lf 53328528793617) (lf 53328528793617)) (lf 34638576148511) (lf 57731273498697) (lf 3457353))) (node (node (node (lf 11208302727) (lf 10201096216) (lf 11208302727) (lf 11208302727)) (lf 101716168335525) (lf 936859236700815496) (lf 16040911023)) (node (node (lf 12013723795) (lf 15033172003) (lf 12013723795) (lf 12013723795)) (lf 35737416572945) (lf 123709085556937) (lf 1153060608667254972)) (node (node (lf 101715631349911) (lf 131954281152576) (lf 101715631349911) (lf 101715631349911)) (lf 12685107379) (lf 1761439) (lf 3260711)) (node (lf 106113677910169) (lf 1441187618913386528) (lf 62129453998121) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 98966515908636) (lf 40134926082057) (lf 40134926082057)) (lf 483375) (lf 1925339) (lf 9445818464107210014928)) (node (node (lf 99516339626131) (lf 105564391079976) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607913) (lf 1605780) (lf 141304224751841)) (node (node (lf 51129237069845) (lf 16107044931) (lf 51129237069845) (lf 51129237069845)) (lf 68723839311901) (lf 1153045214430625952) (lf 3178801)) (node (lf 8265006124671624773776) (lf 565315) (lf 136904835899561) (lf 3342703)))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (lf 125905424130181) (lf 56630687899719) (lf 68726792429645)) (node (node (lf 9887797121271134789636) (lf 105563719991326) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906250925) (lf 5436465167) (lf 140754200363192)) (node (node (lf 47830836387863) (lf 126455917625396) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447589) (lf 68725987057693) (lf 3449251)) (node (node (lf 10551816850933027127310) (lf 131955757547606) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 139100905906333) (lf 131407277777123) (lf 3473729))) (node (node (node (lf 11074183301) (lf 15771762704) (lf 11074183301) (lf 11074183301)) (lf 127004935774343) (lf 1646665) (lf 9298240007368015970476)) (node (node (lf 1187857) (lf 442403) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 62128917192781) (lf 1711436585126035516)) (node (node (lf 963857191877664914) (lf 16107044918) (lf 963857191877664914) (lf 963857191877664914)) (lf 136901614280857) (lf 15101288663) (lf 3375385)) (node (node (lf 35736342732817) (lf 131956831289446) (lf 35736342732817) (lf 35736342732817)) (lf 12953575611) (lf 62129454243881) (lf 3244363))) (node (node (node (lf 13355835527) (lf 123155503644696) (lf 13355835527) (lf 13355835527)) (lf 101716168335497) (lf 630851) (lf 62129856946281)) (node (node (lf 15944596496403) (lf 15435874339) (lf 15944596496403) (lf 15944596496403)) (lf 91880723694654925561987088) (lf 123709085556881) (lf 2056431)) (node (node (lf 828750302635278484) (lf 13423370312) (lf 828750302635278484) (lf 828750302635278484)) (lf 16845856923) (lf 53332555735073) (lf 3408169)) (node (lf 88521223381137) (lf 141300197744817) (lf 128108608659657) (lf 3514795))) (node (node (node (lf 92919001325703) (lf 13087506460) (lf 92919001325703) (lf 92919001325703)) (lf 1532077) (lf 6241755205) (lf 9445818464106941382832)) (node (node (lf 99516339658901) (lf 117659019165736) (lf 99516339658901) (lf 99516339658901)) (lf 8855234388183685070992) (lf 188022327394326) (lf 141304224555201)) (node (node (lf 86322065875085) (lf 16912449603) (lf 86322065875085) (lf 86322065875085)) (lf 95509714816837451367415836) (lf 59930162274341) (lf 3473717)) (node (lf 1351843) (lf 1859779) (lf 132506789159081) (lf 3482023)))) (node (node (node (node (lf 1409359877) (lf 86871082516496) (lf 1409359877) (lf 1409359877)) (lf 6641602578041397330052) (lf 118211393167559) (lf 110016824868412175078228012)) (node (node (lf 112710479126669) (lf 123155906297886) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 14027448519) (lf 2072827)) (node (node (lf 30238650327059) (lf 136351522422836) (lf 30238650327059) (lf 30238650327059)) (lf 846777897163571348) (lf 16980353243) (lf 3244301)) (node (node (lf 7010483411371519295630) (lf 126458870415456) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9298023808194401632412) (lf 1071984270166999238) (lf 3178821))) (node (node (node (lf 1543577607) (lf 85772107743256) (lf 1543577607) (lf 1543577607)) (lf 26940786663433) (lf 12101532530700077006856) (lf 62129856897071)) (node (node (lf 7674638247921714299016) (lf 548899) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 62127843385361) (lf 139105067180221)) (node (node (lf 18143619751945) (lf 13087801408) (lf 18143619751945) (lf 18143619751945)) (lf 136901614182553) (lf 15101255839) (lf 3490073)) (node (node (lf 53328528744465) (lf 16108052592) (lf 53328528744465) (lf 53328528744465)) (lf 12819226783) (lf 66528037642341) (lf 3359055))) (node (node (node (lf 1122313) (lf 15771828248) (lf 1122313) (lf 1122313)) (lf 6789194545579406164104) (lf 1695949) (lf 13577312605488510992432)) (node (node (lf 29139004497941) (lf 16107044899) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783057) (lf 132506252353681) (lf 17249050849)) (node (node (lf 32437673631771) (lf 15033983072) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026781) (lf 1585320401323032608) (lf 3522857)) (node (lf 123705863938193) (lf 141300197728417) (lf 132506789404841) (lf 3457381))) (node (node (node (lf 92918464454789) (lf 125354795368476) (lf 92918464454789) (lf 92918464454789)) (lf 1925295) (lf 14832771277) (lf 1859763)) (node (node (lf 12147957909) (lf 15771959336) (lf 12147957909) (lf 12147957909)) (lf 12550824083) (lf 1810651) (lf 141303419248833)) (node (node (lf 121506572181645) (lf 125357748158536) (lf 121506572181645) (lf 121506572181645)) (lf 103916399665309) (lf 1603338648727093284) (lf 3408183)) (node (lf 1351717) (lf 11953832472922519257092) (lf 8855486620552901755048) (lf 3408249))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x273e0d283ab0791 0x1b344e8c5311111 0x1f424e9c35b06ce 0x15744eac73b1006) (w 0x8641c8832493af 0x84c19241018202 0xedc1dc82848433 0x1bae375856e93b3)) (q (w 0x1fc43edc8110fb5 0x277624480a493b7 0x1df24efc8190f85 0x278e39b89e19032) (w 0x1f3c4f2c811101d 0x15744f4c6af13cf 0x1224242818893d7 0x184032800893db))) (q (q (w 0x188401c841093df 0x1a8436384eb09da 0x62c1a8816a93e3 0x3c400e49f3830a) (w 0x27d627584ed0072 0x724fbc69f0d8d 0x13ba4fcc1270256 0x27f608389fb880e)) (q (w 0x13da4ffc0df0611 0x1fb43a74a01822e 0x254419f88ee8e9f 0x281636d89f69407) (w 0x2512503c3350d35 0x254a504c6f10dde 0x282650489a70dfa 0x282e34f86e10d95)))) (q (q (q (w 0x1e4a506c0ff09d9 0xcf45014a0f9022 0x1b9c36d89529423 0x2856508869c9427) (w 0x280c50883391205 0x284634f86ca9407 0x1f3250bc3891415 0x1b6c34a4a199032)) (q (w 0x269450ec5e11437 0x287e4cf897d134e 0x224a3bac8030ee9 0x288e4888a218a9e) (w 0x284c4e686e112a1 0x289e2fc869c944b 0x212c491833911d9 0x1f0e50c87c29453))) (q (q (w 0x1e6450cc7d70fa9 0xf2c516c5611457 0x28be50787728797 0x153c4cc43c5878a) (w 0x28ce3e7855e9463 0x218a51ac42509f5 0x280c423884d0676 0x28e640887ce946f)) (q (w 0x1b2251dc40109d5 0x1c343934a3d8d3e 0x1c9e36f8a108e1b 0x1a7251fc9e10f21) (w 0x3fc4374a418be6 0x48e39981229487 0x13ca399c2e30509 0x136c2b74a458802))))) (q (q (q (q (w 0x142c30786cc948f 0x292e07f89069493 0x1b3a526c5f90d35 0x1c643a24a4f8c42) (w 0x1da43e587ba8e8b 0xc7a528c27108ba 0x72529c0f305fa 0x109c00e4a5581e6)) (q (w 0x9c4389876a94af 0x29661ca86ca8ed7 0x290a52dc3a30799 0x14c42764a4381f2) (w 0x1484297847094bb 0x158451583cc94bf 0x114423e845294c3 0x2996408877294c7))) (q (q (w 0x25d647289750039 0x14cc533c6270d9d 0x29ae3eb877894d3 0x13ca536c42709f5) (w 0x29be200852f01e2 0x2966298869f14b1 0x1a5a538ca2f079d 0xfd452b4a738db6)) (q (w 0x76c0e2889e94af 0x7dc0fc826494eb 0x2006401880094ef 0x1da41384a798f2a) (w 0x29ee29387268ed3 0x29f647c833f1349 0x29fe27f848508e1 0x2a06171820f04d1)))) (q (q (q (w 0xa1402c82db04cd 0x29dc06782fb0276 0x3dc0ae4a819502 0x72542c1d91507) (w 0x4a444cc88f1132 0x2272543c12d025e 0x2a1c466895b13f2 0x17dc177826693f3)) (q (w 0x8e413e8300950f 0x2a260fc833b0662 0xc243bac7751025 0xdd4546c6b31517) (w 0x27d2547c0df0a2e 0x200c40949f594be 0x2a463ba86b294bf 0x41c52a4a93861a))) (q (q (w 0x13bc547890f14ab 0x11c429684851316 0x26144fa887909fe 0x29c41864a9583f2) (w 0xa1254bc20705a2 0x8d412a824f0546 0x261c1b38a9711ea 0x1bb435186bd1282)) (q (w 0x25fc547898b0de2 0x11c420584870912 0x33448786810a0a 0x35401c801d01e6) (w 0x6d454a84ed09d6 0x1a6c34a89f510f2 0x16c0fc83f5130a 0x1aca35ec59d0b36)))))) (q (q (q (q (q (w 0x14043404a958a2e 0x7423882fd1533 0x13bc27684070802 0x14bc5224a9b94aa) (w 0x100427f8470953b 0x2a7e1fa84ef09da 0x2a8607e80ed0039 0xc2254fc3f5153e)) (q (w 0x142c3594aa3945e 0x13bc53f84ec954b 0xcaa550caa114ff 0xcdc4834a3f947e) (w 0x162c42c4aa79096 0x28ca554c60f0c22 0x2aae35c880f0e2a 0x218428b84bb1552))) (q (q (w 0xd9c36d86e310ca 0x93c41f88490376 0x214c42389f5066a 0x1a6c51b81f910be) (w 0x283c4074aad8d1e 0x1d5a557c3c9141f 0x914558c7731022 0x81c16885c3060e)) (q (w 0x2ad63ba83069567 0x1e5207ac0f502b9 0x2a7a55bc7591006 0x2a7e02d81f90842) (w 0x9c4396880b0ec1 0x10142c64ab981ce 0x2af635486809577 0xdd428b8a91060d)))) (q (q (q (w 0x2a6e0fc8a9a9523 0x215455fc68d1095 0x33453f4ac1884a 0x141434083411512) (w 0x10ac5568471047a 0x16c1fa8abf10aa 0x1a6c560885f0b3a 0xd02282c59b0d2a)) (q (w 0x2ab411e8a898dce 0x16c1fa850508be 0x1a6c34a8ac10b3a 0x7fc55445058b36) (w 0xb442e782450cc6 0x6c44204aad8976 0x7e41fa89f49587 0x142c2754ac580b6))) (q (q (w 0x1eb421c83f90d5e 0x1c5438b8aa9101e 0x9143f887f303fe 0x173c16884bb155a) (w 0x2b1e18d84ee955b 0x198c21c8aa907f2 0x1c5c38c87f30f62 0x104c55687590eba)) (q (w 0x173c16884bb10ca 0x89c36d86e310c2 0xcc4426869510a6 0x141434d8335108e) (w 0x1416560859d0b36 0x1f4438bc8030f59 0x2aa62b0843d0e33 0x18da556c06d1035))))) (q (q (q (q (w 0x2b062c4858d053a 0x1d62564c3930509 0x2b2e3f987599006 0x2b22566c50b09e1) (w 0x183c35843818702 0x2b3e4f485589593 0x2b4638a880f0d65 0x2b024f3c9e70d65)) (q (w 0xda41834ad3881e 0x1c5440786b095ab 0xe0c1cb828495af 0x2b66103857e872f) (w 0x34a388c7130e21 0x20422a471385fa 0x2b76103824495b7 0x28e43b94adf8b86))) (q (q (w 0x15fa51cc3090ac6 0xf22570c2070b92 0x184449b4ae39456 0x2abc3594ae5925e) (w 0x2b9e51783c8955f 0x12ec2b14ae98612 0x2bb64f3855c95d7 0x2bbe33b82970cdd)) (q (w 0x248a578c68d120d 0x166c34a4af38d1a 0x19bc577863895eb 0xad412a823895df) (w 0x2bde353828484ab 0xf3c57cca0f0d61 0x1f5c3d84afb86d2 0x10f457fc75d15fb)))) (q (q (q (w 0xb442e784bb0492 0x1d0638d87409603 0x184457d4b038292 0x1c1c0044b0585a2) (w 0xad41f34b078e12 0x275c0a442bd857a 0x19dc24086389613 0x172421d4b0b8ce2)) (q (w 0x25fc3088986961b 0x2c4601d821e961f 0x1fba586c06f1619 0xdb41b08b138ed6) (w 0x2c5e0858142962b 0x1e023afc71b0ebd 0x8d414247818e36 0x12ec2e7843c9633))) (q (q (w 0x61a58ec06f1637 0x1c6c3bd4b1f82ce 0x2c8e38c85629643 0x26b23b2c76504e1) (w 0x1edc22e4b258b92 0x2c9e1bc82848f6f 0xdfe1c8837f0509 0x1fd21c8ca0f0d71)) (q (w 0x2ca63e987f58fee 0x10e2595c5630cc6 0x1b6c4d84b2d8e32 0x1b6c37189ca965f) (w 0x1dcc40887389663 0x2cd63ed87aa9667 0x1d5a56fc2d115bd 0x1c6c3fc4b378fb6))))))) (q (q (q (q (q (q (w 0xc7a38dc79b0cc6 0x1fdc3d74b398532 0xc0259dc73d0f5f 0x2cec0a440d181a2) (w 0x12ec260882c967b 0x1bc59e8b1a967f 0x1c2438389ee9637 0x1c26317858a8e0f)) (q (w 0x27be0e081b510e5 0x224f1c9e3028d 0x912380c7030e02 0x1fdc3ad47038eae) (w 0x157259ec73d0eb7 0x183457b4b41836a 0x2d0e568879295ef 0x200c39d4b45879e))) (q (q (w 0x50a5a3c7950e77 0x1a7c36c4b4981aa 0x9560fc82549697 0xc2a5a6c1171129) (w 0x17c0a34b4f9666 0x35428584ec96a3 0x1c543b9830896a7 0x12ec2b087cf0e2b)) (q (w 0x2d5606f83670382 0x2a6a5abc6db15e9 0x167402d83f50842 0x2d662cd8a069537) (w 0x23da5adc68d11d9 0x10ac53f4b5d8d1a 0x2d7e252843094ff 0x103c2c64b6187ea)))) (q (q (q (w 0x16c52a8a7e96c7 0x2d7c13f83f503f2 0x16c13f8a9b07ea 0x2d7e5a3814694ff) (w 0x8e25b2c06f028d 0x16c0fc8b5914fe 0x2d66070814894ff 0x2d9e10385c9048d)) (q (w 0x27d64a689f510e5 0x2b12544c33b1511 0x2b144384b69932a 0x24ec49a84a5151e) (w 0x13ba5b5cb570a0a 0x162c00680f10822 0x1a6c340824f0602 0x2da2127c1f907ea))) (q (q (w 0x8e412784250d1a 0xa0c23286070c1a 0x16c0fc8ac504fe 0x29fc252859d0b36) (w 0x1f342b0424f96d6 0x2db62a7886696d3 0x122c2754b6f822a 0xcac1d58b6c96e3)) (q (w 0x2da438e877d16de 0x21ec21288790976 0x89c37188870d1a 0x93c28281c116d6) (w 0xc22127c505151e 0x50c38ec73f14d6 0x2b145aa888a8efb 0x1414212842b1316))))) (q (q (q (q (w 0x266a535cb57138e 0x2cc45358b558d1a 0x93e5b58b57049e 0x37c28b83751471) (w 0x2b144fa84bb13de 0x250c212842b1282 0x2534371894f0d1a 0x7e41fa824f12a6)) (q (w 0x2dac5ab850500b6 0x1f0c2b0424f8dce 0xbac06044f789ee 0x1f0e20784f285d7) (w 0x24424fac06f16cd 0x29fc1278a6b95e2 0x24ea5b5c42b16d3 0x2dd64cd8b738d1a))) (q (q (w 0x1f625b5cb6b15e9 0x157406a8b039606 0x1e644e78a2296ef 0x12ec2b187d50fae) (w 0x13d41b786e3123a 0x1f564908517036a 0x241c3ea8a891211 0x93c48d8ac510de)) (q (w 0xfd4218869b0d7a 0x1a5453f8b570a0a 0x93e02d859b16d6 0x1a52282c68d1221) (w 0x166c127842516d2 0x24741688b44849f 0x1de418446bd8dc6 0x2ec24184e08fab)))) (q (q (q (w 0xcfc34d4a238186 0x2d5e19e869a9513 0xc1a550c42b1541 0x18443574ae795ce) (w 0x2a861fa8aa096d3 0x2dae1ab83550d01 0x2de630a83730d61 0x5721cdc3510735)) (q (w 0xb3c1e74b7b811e 0x2dfe1ba887296fb 0xcfc11c827f153d 0xfd4252843103f2) (w 0x2aca54fc24f00b6 0x2a7c34d4ab386d2 0x9fc5504a9f8b36 0x7e434d833f0472))) (q (q (w 0x2a7c127859b00b6 0x2a7e19b869a849f 0xe82550c385164d 0x26321cec39d04ee) (w 0x2c9e49683a18d1a 0x1ac251fca3f0799 0x121c2c54b819026 0x162a5c2c58d1707)) (q (w 0x2c4631b8ac11622 0x87c240808508a9 0x2e1e201858d0b12 0x7fc358860f0b15) (w 0x20443b9880f060e 0x227c1d583c70f26 0x117c5c384310a9e 0xda4559899d1622)))))) (q (q (q (q (q (w 0xfd40fc82271226 0x8f44d389a100b6 0x9cc54f89a305a2 0x16c0fc892d0472) (w 0x8f436d859d0b36 0x93c37389450dc6 0x24b22cecaf50dca 0x10ac593480f8d1a)) (q (w 0x2ace1278af50dca 0x268406f8ac510f9 0x2a6c2184b11849e 0x2e1e1a0869a9537) (w 0x1b9c2ce859b0606 0x2a6a5c4c23d15ea 0x2acc4d0805b07ea 0x2bd43728b891226))) (q (q (w 0x29542774a9b849e 0x1f5c3d8843b07f2 0x1bc2e782490eba 0x104c54d842512fa) (w 0x167442b82d107ea 0x1b8c4d186e7128a 0x244c02d81f9044e 0x93c57a86e51712)) (q (w 0xdbc0d983ce8877 0x2bd43728b268b3b 0x153c44f47b1849e 0x2b1443e89cf1537) (w 0x24b437389451342 0x1dcc40887930dca 0x244c1b48b110612 0x251436d89a714fe)))) (q (q (q (w 0x1b943d8842b0dce 0x1a6a3b9c24f15ea 0x1a3c3b9885714fa 0x2bd4372824f0b36) (w 0x1dec185443b8876 0x19c22cdc8170f3a 0x522338c6770902 0x1bc2e78249167a)) (q (w 0x173c03782488ee7 0x57c0b08a508ef7 0x114426d85fc82c3 0x1bf434c45fd889e) (w 0x17542b885a28f63 0x29fe327828494fb 0x20b252fca5f0fb9 0xa12416c06f00d2))) (q (q (w 0x1e821c5c37b0716 0x17b434d47a1901a 0xbec110831c9567 0xfd452a4ac584ee) (w 0x2bd62f0869a94ab 0xfa2588c8030fe5 0x3fc19043e985c2 0x14ac267856e9713)) (q (w 0x1f7640187dc9717 0x3d2401ca5f0af5 0x18443584b8d810a 0x2e4620985a6971f) (w 0x1f7a35bca5f0d6d 0xbc27747df8fee 0x2e562ea869a9727 0x10fc3318b110f59))))) (q (q (q (q (w 0x2c4603684bf0f5b 0x1b3a0b3c16706b1 0x16ec4c04b978a4e 0x1442d14b998ba2) (w 0x2e7607f84ee9737 0xc725cfc67b0db1 0xfe421f4ba18cfe 0xaee15d86d89747)) (q (w 0x225d2c4810add 0x171c4d647118e22 0x2bc0614ba78b9a 0x2eae13e839e9753) (w 0xc825d6c42908a5 0x2c09d4b399672 0x184457c413b801a 0x1e6e3ce879a975f))) (q (q (w 0x21825d8c4bf0cc5 0x1b625d9c81b05a6 0x10141104bb595ee 0x4da5dbc32109de) (w 0x2e2209bc1390026 0x13b209cc1f703f6 0xdf41424bb98a4e 0x15c42cf4bbb871a)) (q (w 0x2efe169894e977b 0xf323a4c79d0e91 0xdbc4384bc194f2 0x1e6c1e64bc39276) (w 0x17442e68986978b 0xe1417483ea978f 0xcc14d82209793 0x277601a89dc9797)))) (q (q (q (w 0xc025e5c1f71795 0xfd421a430183f6 0x194e3048652886b 0x15ca219c3f50865) (w 0xfd4218457387ee 0x10461f984108863 0x8ea11cc1f90471 0x181c31a423b83f2)) (q (w 0x18de30386368c6b 0x88231cc6070c71 0x7dc10f422183ee 0x88e0fb8222843f) (w 0x342112c1f70449 0x180c30f40d186aa 0x1876301861c86ab 0x8c230dc6030c35))) (q (q (w 0x7d4117423183ea 0x10761f8841c845f 0xffa20dc3f10835 0x181432043ff87de) (w 0x19061978a848c3f 0x2b1250ac68f1429 0x11b44f84a858502 0x2b161698b1093e3)) (q (w 0x22540c32d1501 0x1c14004470f8e1e 0x2638580088e0b 0x9c2385c76104e1) (w 0x1d9c13847618ec6 0xace3b682b284e3 0xd2a3b1c7830695 0x1ed422e434b8f0a)))))))) (q (q (q (q (q (q (q (w 0x1db63dc845c8ecf 0x11723c1c7bb08b9 0x1efc24e445d8f7a 0x1d1e40c8746893b) (w 0x12723b1c8190ec5 0x20441a5449d9032 0xace3fb82b28697 0x1cfa394c7d70e51)) (q (w 0x1e74395473f8fae 0x1c8e40587228e57 0x1d9a385c80b0e15 0x20343f347679016) (w 0x1c1640687048f0b 0x1cba3b0c80d0ec1 0x1fec3a6472f8ff6 0x1e763fd87a28e9b))) (q (q (w 0x1c823d1c7fb0f4d 0x1fb400447218fda 0x9c63f682708013 0x1f223b6c7ed0ed9) (w 0x1f2c38747a78f96 0x1e0e3e587828e1f 0x723a9c78f0ea5 0x119c00e478f92da)) (q (w 0xfce1f9801c88cf 0x723dac8c10039 0xfd400e43ed87da 0xfde1fb801c87eb) (w 0x72230c4610039 0x23cc00e446d88da 0x1eee4b1801c8f73 0x723dec9570039)))) (q (q (q (w 0x25e400e47bf927e 0x1f2e4b8801c8f93 0x723ebc95b0039 0x259c00e47e7924e) (w 0x1fde428801c8fdb 0x723fdc95f0039 0x20ac00e480b921a 0x7643b801c901b)) (q (w 0x11c200dc01b08e1 0x442384811918a 0x5e00b84708023 0x1e3a238c8dd1021) (w 0x7f42b9478f91ba 0x3460fd80d08ae7 0xfb20f8c1f10f69 0x7f41fb43ed9186))) (q (q (w 0x1ed645887b887ef 0x1ef23dcc8d50f75 0x22f43df47bb9192 0x1efe47487c88f7b) (w 0x1f5a3e4c8e10f95 0x22e43f347cb919a 0x1f9e46c87ec8faf 0x1fea3f6c8450fed)) (q (w 0x22d440547f791a2 0x202e411880c8ff7 0x27c200ec86b0039 0x173c562480d88c6) (w 0x2066103830a9023 0xc1a411c2070b05 0xda4445482b840e 0x171c4bf485186ce))))) (q (q (q (q (w 0xb411048778ba2 0x20aa016c3211672 0x6c4ba48c194ca 0x23164e18011002e) (w 0x1ac246ec7db0af5 0x23ce1038611156a 0x243629c8541002d 0x18d4493c29f0d95)) (q (w 0x85417e8320927f 0x256e1fc84ee92af 0x2ec24afca790791 0x114a4b1c2d50c22) (w 0x24a24b3c4db0bee 0x26da4b6c92f0b8a 0x21ba4b8c5ad0b7e 0x1b1a4bcc36906de))) (q (q (w 0xeac494493f927e 0x121c49f49f19136 0x27dc34f8ac589d6 0x17144c54b118a4e) (w 0xfe42bc4bb19362 0x2f3e4f28b8e979b 0x198a5e8c367139d 0x1a4260824b1596)) (q (w 0x1f7c2bd4bd385a6 0x29c41834bd58eee 0x2f661fc84f097af 0x2baa5edc1c11609) (w 0x42c27d4bdd8382 0x2f861ad83ce97bf 0x2a1417d80370639 0xb445d783ce950b)))) (q (q (q (w 0xc945e5818a97c7 0x2f9e25d843e97cb 0x92a591cb23087d 0x2cac3ec85770ebe) (w 0xb440e08bdd1646 0x2f8a591c4bb00de 0xa741104be98382 0x19f418e831f006e)) (q (w 0xc7a5f5c6cf0d96 0xa12542c2fb150a 0x312173c2e705be 0x7fc5e5824b00be) (w 0x43c5834bed847a 0x12c425b845c97df 0x18d433e86cc97e3 0x2f2c04e809f0646))) (q (q (w 0x3740a44bf38316 0x158c524866297eb 0x2fde287855c9493 0x9220b3c2fb02cd) (w 0x1572193c147064e 0x1a7c3658bf98a16 0x2ff616883ce97f7 0x2ffe30186050cbd)) (q (w 0x30060fa81f30489 0x59417e813101a5 0x1d0419340d381de 0x2439a40ef8ebe) (w 0x1fa41aa4125824a 0x170c4d743278f06 0x153c45043558b9a 0x300e08681428e6b)))))) (q (q (q (q (q (w 0x22aa602c48b0c69 0x15144624c078776 0x302e5a584a91813 0x13c45f982a113b9) (w 0x14c408286cd0316 0x303e05783f2981b 0x4140c58bcb0645 0x4145f94bcb8a62)) (q (w 0x219c40f8bf38a62 0x20945f988709823 0x20bc5f9887a9827 0x6ac2a78c1097e7) (w 0x19540d081b5037e 0x6d40df8bf3047a 0x2fce32a823d0342 0x2f2e5e5867d1819))) (q (q (w 0x882606c0090e61 0x13b2148cbed0522 0x2fb64038a1917f2 0x50c3eb810b14d9) (w 0x2fb406a80f3020e 0xffa608c8090e82 0x30562bc857b0412 0x2fcc5fdc6e117f5)) (q (w 0xd5434888071432 0x306608284ec982f 0x3545f64c1b8a62 0x20243a08b6f0286) (w 0x1a7c52484c11826 0x20143fa88071432 0x8f432a8bcb0d22 0x43c06b814296df)))) (q (q (q (w 0x3bc383876497db 0xdac1e683a50752 0x1d7c600879b079e 0xa42383c74117da) (w 0x3542778325080e 0x153c44b81150286 0xd0c38388271282 0x1d7c3a0823d027a)) (q (w 0x304449442919012 0x20143fa8bff0522 0x12b460b8b6f06aa 0x1a7c52484c10976) (w 0x20143fa88071432 0xa461aa8bf30d22 0x4f42a78c1b03d9 0xa4660b82910aaa))) (q (q (w 0xa4614886871249 0x24aa5b7c423089d 0xa461488bed8d0e 0x6840da8bcb1111) (w 0x2fce24586ca9797 0x302e34f8a3d1816 0x1b2c245851f1189 0x28ea608c69f147a)) (q (w 0x152c6048c178a5a 0x183c1fc87ac9837 0x14c408286cd09e2 0x4546038c0a8f5b) (w 0x1c1c0a38951144a 0x25cc4e086ab0e82 0x1f643fc8a488e0f 0x12ec3d688890e0e))))) (q (q (q (q (w 0x1a7c60d898900de 0x8f432a8bcb06aa 0x1eb608384ec8e0f 0xa444cc87071271) (w 0x5c00d87bc8523 0x15dc33147078022 0x1bc25d843f0496 0x2f2e34389229493)) (q (w 0x1a44404879b079e 0xe544f7835b06aa 0x2622603c2910712 0x26bc1aa8a491836) (w 0x1e5c3ac87170fea 0x26644a883cf0f2a 0xe241ca89ef180e 0x312148c29106b6))) (q (q (w 0x2ea2603c0990102 0xeec1f34ba980ea 0x307e0da8870983b 0x51a25bc4b70ac5) (w 0x2092610c0610226 0x15ec4694c2383a6 0x4645f74c2583e6 0x6d43438c1297df)) (q (w 0xb4c32a823d0342 0x28645fd4c138522 0x2fee1aa8691100e 0xfe4566c0d51599) (w 0x12ec21f81490ac6 0x10944404c2780de 0xb444914c2990f2 0xa445fd8c2b8d0e)))) (q (q (q (w 0x72440f4bfb9826 0x1e7460a4c1383ba 0xe246154c2d8f6e 0x6525fdc29117f6) (w 0x152c6084c2b8e92 0x25441c48a25185f 0xa441688bfb1332 0x18442bc42918d56)) (q (w 0x2fee1f7896112ee 0x30c630186b11389 0x26ea619c6871275 0x3542764c358d06) (w 0x4145e684f0986f 0x30e63088c1f179b 0x13c424480350821 0x30e261dc1050316))) (q (q (w 0x2794357850b0d0e 0x1ffc3ed8c330c22 0x158261cc3550d22 0x1a4461ec8071432) (w 0x12c43088c2c987f 0x30b460c8882985b 0x30644394c2d97f6 0x144c6168c3e9883)) (q (w 0x1abc28585170a1a 0x27943ed8c330c22 0x2bf461c8c270ffe 0x201c50c88090e82) (w 0x24ba613c3550d22 0xa446138c2d8d0e 0x160c03283fe984f 0x2ea44ba4c398496))))))) (q (q (q (q (q (q (w 0x14844624c43980e 0x26bc3088ace988b 0x311e1488c27139a 0x12b425d8c431311) (w 0x30642858c469893 0x222445580d31892 0x26640d081b50356 0x309c169883b0582)) (q (w 0x14bc2a588c4988f 0x2224624cc190a42 0x31364f286ae9897 0x26bc627c61113d5) (w 0x311c6138291139a 0x145c60c8888988f 0x28c44554c518a16 0x3cc4ad85789463))) (q (q (w 0x256e4fe842712ea 0x113c06a805f0281 0x42c462840109de 0x314e2a584fb0a8a) (w 0x309c4e68c51188d 0x6ac5184c478522 0x12ec5954a31984e 0x4c4099897498ab)) (q (w 0x198c2568c5298af 0x1d043ee87f512b6 0x2da440b8813102a 0xd545188c551312) (w 0x27344d786111332 0x31446238291184e 0xa461488c27139a 0x91a40ac6e11479)))) (q (q (q (w 0x1d040308147008a 0x194123495b8ebe 0x309e3438c1e9463 0x187260ec6e91839) (w 0x1c443d24c478516 0x31461f7802907fe 0x2252629c0290291 0x31561c38937183a)) (q (w 0x7040d08c1f1246 0x316e3438c598356 0xd843594c5d8582 0x3a660680e898bf) (w 0x225a606c1c91839 0x316c2ae4c1d8a9e 0xa4434888071432 0x1946294c5b8582))) (q (q (w 0x51c063871098a7 0x318612082090292 0x318e1c483871115 0x22b2632c7411011) (w 0x58c0cb4c678a9e 0x31ae037824698d3 0x1fac3808c611461 0x125c0564a318fca)) (q (w 0xb6413683b30332 0x1c963c587250ee2 0x1e3416c826d0765 0x2b4391870d0ede) (w 0x3240ca8193092e 0x50c0328725160e 0x1f5a056cc21028e 0x152c00880170036))))) (q (q (q (q (w 0x282c51e84ff0916 0x24ec49189350712 0x11dc23c85828767 0x1c3606b851888ef) (w 0xe24191867d0d95 0x1c963b587ea8e47 0x1dc636e86e1129d 0x1dc44e586e912a5)) (q (w 0x319434843b38766 0x1e2e34383b28ee3 0x35c3ce87c50a31 0x50a3cecc5107fe) (w 0xa443c547c5986e 0x1fae2a788948f17 0xe9c1e48347032d 0xd1e6108b070eca))) (q (q (w 0x9040a48b5318b5 0x70434888090e82 0x311c2c14c518f16 0x1f043d0878507fe) (w 0x28642b084c38986 0x1ffc3ed8477100e 0x1d040a3806500de 0x1c323c2c6911012)) (q (w 0x311c3f48a310f4e 0x1e1422c879d0b06 0x50c0378065047e 0x256c3af8741028e) (w 0x1ffc3ed84771012 0x11dc261423f8d22 0x1c3634182308987 0x52406387050e96)))) (q (q (q (w 0x130c2b04785848e 0x1e761a381248987 0x125c3ce810d0fd5 0x1bc261845b0ac2) (w 0x1d043cd82c90f0a 0x201c50c87490ebe 0x1ffc3ed880912b6 0xb3c161823f0d22)) (q (w 0x314c2bf423f8382 0xa44628823f08b7 0x20243a081c118b6 0x1e2c34887ff0fb6) (w 0x183c363423f8d0e 0x3094261c6dd0d3e 0x15e23c2c8e711be 0xfbc4bb896f0986))) (q (q (w 0x1ffc3ed8785047e 0x316c28582910d22 0x10f6037843c847f 0xb641ff86190b05) (w 0x15ea16cc76f0f3e 0xa2435843ff8c06 0x306443a42898c32 0x18660828bd88987)) (q (w 0x1e160f988690afe 0x3a408c81130fd5 0x31740a38149018e 0x1e1440487410606) (w 0x1a4426187ff0fb6 0x824120850b0a2e 0x1e2e06380e88483 0x11741a384970ac1)))))) (q (q (q (q (q (w 0x4960e08711024a 0x219a1a3c03b07e5 0x1e862a7879d9832 0x14342898125021a) (w 0x28643a487410f36 0x145c3c288070986 0x1ffc3ed83ff0a16 0x1a4440481c112b6)) (q (w 0x1ffc3ed874108b6 0x49634888090382 0xffe1b083a70791 0x142c3a081250f89) (w 0x1a1c34888090382 0x8fc12082c30592 0x21c2092c29118b6 0x1f063ce8c2318aa))) (q (q (w 0x9bc15382a918d1 0x24380874305b2 0x1bc62087c1021a 0xb04181878b0292) (w 0x3a2137c45b0f0a 0x1a40a480c708b6 0x9be3c2830304de 0x51c03480ad0ac1)) (q (w 0xa9c1548190815b 0x3a43e080c9015a 0x50c03280691882 0x31644ad826f028e) (w 0x1d243a082c10606 0x90409286870f0a 0x201c3ed8a190986 0x145c34888090ffe)))) (q (q (q (w 0x142c11f85130a1a 0x1ee2056c29118b6 0x27f4276842701e6 0x354191412589f6) (w 0x2b60568c2c8323 0x4400d80170f71 0x15842578c14847f 0x1f6c528870b0f3e)) (q (w 0x30044038a190ffe 0xf3c1e683450ebe 0x90634888090f36 0xf3412083ad0f41) (w 0xdb434888090f36 0x1a44404879b079e 0x9045e688828483 0x144c28685170d5a))) (q (q (w 0xf3c3ff87db0a16 0x90634888090f36 0x80c122895b0e19 0x1e243c687610e9e) (w 0xd141da875f1802 0x20243cd83cd079e 0x1d4c3d2426f8d22 0x92a153cc390462)) (q (w 0x902154c20900ca 0x90628585170986 0x1c3c1bb80d71805 0xb6638587690f0e) (w 0x11dc341806f054d 0x80c14782450496 0x1d041378c2105b2 0xd1460087ff0fb6))))) (q (q (q (q (w 0xaa43cd83cf079a 0x91634888090ebe 0x180c2bc83f909d5 0xf341d687ea84df) (w 0xa3e34888090f36 0x15e41b587250c39 0x9141f784570986 0xc0c120826f051e)) (q (w 0x30043ff87db0a16 0xf3c1e683450ebe 0x1a1c34888090f36 0x1e2a056c0ad0522) (w 0x9240a38149008a 0x306443842419802 0x9be2858517048b 0x922147c7710285))) (q (q (w 0x92a153c73d0eb6 0xeca16cc149167a 0x2b6056829104de 0x2b2137c6430b49) (w 0x1f6c2bf40ad8d0e 0x7240b543458eae 0xece30c843e86ef 0x115e0e081b51881)) (q (w 0x13ac06180f3181d 0x137417989fd09da 0x221c43c886b103a 0x1bc3ce845b9832) (w 0x3cc00e447780be 0x2074040807509da 0x1e7422d8c1910f2 0x130e08284f088b7)))) (q (q (q (w 0x201c57e83b308b5 0x115c23b8c270d22 0x6d40d581bf0aae 0x2b4148850b0342) (w 0xd1e0fb8346815b 0xece1e78a790d21 0x1d043af82a90481 0x115e4a687068483)) (q (w 0x315449b82f31049 0x6ac0d08687183e 0x28642ae445b837e 0x2b43488477900e) (w 0x155e2a58456815b 0x186627784850a69 0xe4e1c986291479 0x187600b801b1131))) (q (q (w 0x1c1e290852f0aad 0xa12386c1c11795 0x1c340564725950a 0x2b4148845a8e1b) (w 0x153400b40ad8e1a 0x1c3603a844e88b7 0x1d3e3e2810b0249 0xfd23a9c6dd1421)) (q (w 0x2ea43dc47618036 0x30b23c2c4dd180e 0x12b422940ad815a 0xfcc3e8804d0ac2) (w 0x1cec4fe84ed0196 0x23543a7812509d6 0x16ec4d484250b52 0x49605685c710ee))))))))) (q (q (q (q (q (q (q (q (w 0x15743a7c9d5028d 0x20ca3c3c4fb0216 0x17c034845309ba 0x16a4092850b0f0e) (w 0x16ec4d48425174e 0x49605688770b8e 0x20cc06982f30f09 0x6fc43f89471142)) (q (w 0x6840da81c10356 0x2e9c43b85c7024a 0x1a0c4c840ad815a 0x1e1632185a0824b) (w 0xb0e16182c90ed1 0x1f2a056c0ad17d9 0x265400d8011002e 0x1e2638c843e8f0f))) (q (q (w 0xdbc359479f8ac2 0x279462488890f43 0x1e341da47a58f9e 0xf3455b8248876b) (w 0x1f0628b8c4a8f1b 0x26643e087a50ab9 0x2eda3d2c0ad12a2 0x27f417e80f31672)) (q (w 0x1344200844e8f83 0x13ec2a2804d118a 0x1c923e2c4270a96 0x11fc36347258702) (w 0xadc46286270cea 0x192436c85450a96 0x1a7c36e83930e4a 0x1c964e689c311ca)))) (q (q (q (w 0x1fa639d87950791 0x522392c3430e49 0x1e94392495b968e 0x8f44cc82911392) (w 0x26e2392c0ad027a 0x28c632187a58d16 0x29e639e87af087d 0x45441d8147097a)) (q (w 0x30ec1fc88ab03ba 0x22241c384c3181a 0x2a164c4850b0a2e 0xe1c0ee852f1875) (w 0x2ea62a788aa968f 0xba417089d91769 0x121c5b84bb58dd2 0x19d42a2854b118a))) (q (q (w 0x1cec3e8855b095a 0x270c5188bb50dd2 0x4545d4455b91ca 0x2ed4542855b028e) (w 0x17244e188e51462 0x24e44c4806f135e 0x2764605455b9392 0x156c4e683890726)) (q (w 0x26644e188e50dd2 0x1c9414880ad1392 0x28c629688c48ab7 0x15e24f1c9e30655) (w 0x190c3384a8594be 0x1ba43218bb50bba 0x152c46287a5176f 0x270c47289390a8a))))) (q (q (q (q (w 0xa4405689c91332 0x2d22adc55b0e4a 0x134446247258026 0x2d1c6224bcb898e) (w 0x3025e6c3871876 0x2cc26684670132 0x2f345a3852108b6 0xe1c4e188e51876)) (q (w 0x310a22dc2f301a6 0x34c179845b09ba 0x22244a888ab1076 0x6d40e081ab037e) (w 0x26644e4855b0342 0x1a6a056c291015a 0x1b8c34c40d38bb6 0x13bc24284108523))) (q (q (w 0x34079845b89da 0x2d1e34589808ab7 0x1b8c34a4bcd8bb6 0x24a40378bcd1807) (w 0x2dda5e6c0ad00de 0x2dde27584ef0a16 0xc8c4f68017068d 0x145c57649ed820a)) (q (w 0x27b4603c8711786 0x24d434086a702d6 0x4420849ed8d56 0x27b451e893a9817) (w 0x121427683130632 0x15cc5bb8c0b090e 0x152c34c86950bb6 0x156c49a86e30a8a)))) (q (q (q (w 0x4145e18aec93db 0x24ec27584ef0a16 0x301e603893a981b 0x13b24f6c9ed1245) (w 0x301c6058105090a 0x302a603c935181a 0x303627684ef090a 0x1f5c00b852d14cd)) (q (w 0x1a6460681070632 0x151c2a68c070dda 0x24d4491855b13da 0x299e00b87d693db) (w 0x27b65e689ed0159 0x2abe28b836f155d 0x278a603caf90791 0x153c4f84c0f822a))) (q (q (w 0x279428b87a0982b 0x219c3a9873918ce 0x35408284e90292 0x1a644538c0d0632) (w 0x1b8c2a785450a96 0x1e861d5875396ee 0x1e844f181150ea5 0x104c5ef4c1f815a)) (q (w 0x30862a7889a97bf 0x1a52611c3ab0e69 0x30b63718c278bb6 0xf242ae81711101) (w 0x1e543e88105032a 0x1cdc39d8c0d0e8e 0x4542ed8147136a 0x15142a587530d2a)))))) (q (q (q (q (q (w 0x307c11687a10dc6 0x1a2c4a44753815a 0x1b8c34a85db0f43 0x27b45e680ad0ea6) (w 0x27b61d58c0e8ea7 0x2f362a3854d08ad 0x24a2607c6db1479 0x173c5924c1f80de)) (q (w 0x2cf659e8146964b 0x12ec5bb83f90f3d 0x24a4592893716ef 0x308260fc753183e) (w 0x3240744c3980de 0x6540a1855d02de 0x1e643a3873b1432 0x4541e687910f2a))) (q (q (w 0x1941818c390756 0xb444aa88c700c2 0x30e60378941130e 0x30841e6811516bd) (w 0x25044c382d1182a 0x18443314c439872 0x1c5c3fa8a48988b 0x29263ca87970eb2)) (q (w 0x1572623c0ef0799 0x1f440ca83c902e2 0x1cdc39d87470f2a 0x4540828147110e) (w 0x152c4548c0d0756 0x253c4df854f0a8a 0x31263a98c1f1872 0x15843ec879b188d)))) (q (q (q (w 0x2ddc6244c4785a2 0x307c61c8c43164a 0x127c27047538ea6 0x307e28b855c96ef) (w 0x30e60fd81f70639 0x1a621c9c39313b1 0x31261988c438dce 0x15823a9c0ad0ea6)) (q (w 0x31460a48c4b93aa 0x10bc27d4c5381aa 0x2f3262cc13318ab 0x41427784ed090a) (w 0x1e263c48558979b 0x2f364f78bcd112d 0x7262dc1ab0382 0x207262ec105020e))) (q (q (w 0xf7401a802f018a 0xc942088b77070e 0x13bc2768347090a 0x1bec198842f18ba) (w 0x4cc43343dd8ab6 0xc92099c10518ba 0x104429a803b070e 0x13bc276848509fe)) (q (w 0x17fc1ee84fb0266 0x1bec198869b0ab6 0x8f42aa8c5b0de2 0x6ac0da81a1015a) (w 0x2f32099c753037e 0x6ac0e086990662 0x2dde3ed857887bb 0x2f3643583871871))))) (q (q (q (q (w 0x2b43a9813307b9 0x107c21387608267 0x1214290861c87bb 0x4143ce854b09de) (w 0x187643388a713fa 0x22b23a9c36f17d1 0x1b8c45487530db6 0x1d8644b88a10c3a)) (q (w 0xfca3cec6e30159 0x319600d8c61802e 0x414290852f09de 0x21c449a82451172) (w 0x6c00b87c8848b 0x31343c94c69937e 0x31a41688611079a 0x13b4200850b0a42))) (q (q (w 0x31b64fe810509de 0x8a42588b130c3d 0xcac331865f045a 0x1e443cb89e10fea) (w 0x18441b0836d079a 0x221c5f485c305a2 0xeac636888310d2 0x1c1c6204883822a)) (q (w 0x1484632470790e6 0x41427784ed0802 0x27f4474888b138e 0x1004290823e9627) (w 0x21fc08284ef09da 0x1c1c58988831356 0x27f436d854b048a 0x12c458a861e9627)))) (q (q (q (w 0x197c116822917c6 0xcac6128bff0cc6 0x1e5c4f087db0fea 0x18441e687910f26) (w 0x2c4a58ac5c305a2 0x2b409987610f3a 0x24ec3a989368f3b 0x2cc25f4c923125e)) (q (w 0x1b542d24bff955e 0x26a2632c4251883 0x8b463289bb0ea6 0x1e444f0832b044e) (w 0xeac5ff82d1079a 0xfd2636c1150db6 0x1134277807501e6 0x13f422b840108aa))) (q (q (w 0x24f44fe84ad17e2 0x157a637c8bd1296 0xb2c3b58c6f13d2 0x251c308894b1176) (w 0x2522638c3b1075e 0x31ce113822d18ca 0x80c381c8dd0e05 0x31c45958c6f0ed6)) (q (w 0x252c45d83af0762 0xebe4a386110b86 0xebc1958c4d0efd 0x253c28b861118e6) (w 0x31b44a3882712a6 0x1b6c2a58be9022a 0x1e743b086e30d26 0xf3a1d7c0ad0266))))))) (q (q (q (q (q (q (w 0xdb430a83918722 0x145c1b783908ec3 0x153c1d743918c22 0x1e7603a8452875f) (w 0x8e2626c0f318b9 0x31762d1859f057e 0x31be03a84dd08a5 0x1b8c36d8be91625)) (q (w 0x242638c133015a 0x31c444a4c73809a 0x1b8c589861c98e3 0x114c53184e69627) (w 0x31b434588a298eb 0x31b621287a1084a 0x31b427d8c7318e9 0x4f4371854b1626))) (q (q (w 0x27f405b823d0aaa 0x31ce250845298db 0x182c2b94c7798ea 0x31b63498c6c8ae7) (w 0x31e6229802f0899 0x2b40998c6d18e1 0xb3c5df43af875e 0xebe2a783ae977f)) (q (w 0x31c2636c7530f91 0xeac5ff4c718a9e 0x8b451f4bff9152 0x26ec63ec3ab18f7) (w 0x27841954c7f915a 0x26a46118791045a 0x31fc1b78391079e 0x2ffe36d8bff05a2)))) (q (q (q (w 0x134c200870d08c1 0x22f441384570f82 0x13ec2a2810b17fe 0x1a6c2f085f3047a) (w 0x1efa386c54b13fa 0x3cc3de87b918da 0x1c34213844309de 0x1a6c2f986db1626)) (q (w 0x13ba386c54f13fa 0x13045954c6d81e6 0x253c30885171903 0x42c5ff894712a6) (w 0x2ffe36d8bbf09f6 0x1ee43df83910f91 0x110c27780f30f7a 0x1b6c5898bff084e))) (q (q (w 0x153c4fe85e10b52 0x31c438685f3177e 0x4cc05683af0d36 0x147c17e8a66875f) (w 0x1a7c60b893f0d02 0x27f449a824517d2 0x1a2c4db42458a96 0xe44441861c8e1b)) (q (w 0x31fa30ec2d10a96 0x3182441c8ad022a 0xc4c60784ef0c0e 0x147c0fd82fd061e) (w 0x1a7c60b893f0d02 0x17842b985f30d32 0x45463e430f8d2a 0x220c30e88a11352))))) (q (q (q (q (w 0x17842f9870d05a2 0x3cc03a87bc8c3b 0x100426984ef089e 0x152c4fe854508ae) (w 0x110c63683f49107 0x3202533c9fd084e 0x299c4418827177e 0x253c38386110a2e)) (q (w 0x18744a388bd12a6 0xc3c2f9854f0b52 0x17cc4fe854b048a 0x91634a85e10ae6) (w 0x912187cbf3181d 0x4ce09980ad075e 0x91608a83ab1629 0x4ce0568c490265))) (q (q (w 0x2b40998c4918b5 0x187604f818a8267 0x24aa383c6490db1 0x14b44fb48838d16) (w 0x3bc3fc4a678c4e 0x292430883cd0cc6 0x266c49584bb05a2 0x3be37186db132e)) (q (w 0x1bc4a181c10d2a 0x4cc4c7897b0b92 0x7040774b13815a 0x2642077c5c900de) (w 0x220c4c84b158d16 0x2c4c05685db1107 0x9043fc4b138266 0x70430887530cc6)))) (q (q (q (w 0x172416884bb00de 0x904508899a8483 0x292428583cf06b6 0x2c4c4cb82d11646) (w 0x2564056830301de 0x25ec2e489430382 0x24aa077c133131e 0x300c05642418266)) (q (w 0x9160e082449493 0x14bc29085510f0d 0x265c3a9887b1832 0x4cc4a1898f1492) (w 0x29244cb8245113a 0x263c4cd89430482 0x178458a42458266 0x3bc05682450ea7))) (q (q (w 0x2b2122c1330482 0x9043a982451436 0x3be09980ad01de 0x1a62120c1151139) (w 0x1bc434c42458662 0x2b437380ee8ea7 0x2b407783310d32 0x6461ad8190815b)) (q (w 0xfee1fd86170af1 0x66230bc4870821 0x2552524c1150756 0x2c4e1f883ef0872) (w 0xcaa58ac6430ce5 0x1682591c1150756 0x2efe2cf843b8876 0x10ca5f4c3690d61)))))) (q (q (q (q (q (w 0x201a5ffc599094e 0x10141104c5b9432 0x6fc25e856098c3 0x31f6377869898e3) (w 0x29a63fc6e50d31 0xa54018848d02fe 0x10d2018c0bd0186 0x188436340a7894a)) (q (w 0xa560178b9c82ff 0x2ed2246c7dd0af1 0x13c5cd4c818c86 0x320e20b8aa89737) (w 0xda43088a850d71 0x145c1ba8aec990b 0x32263708b4a990f 0x13da645c07d02b9))) (q (q (w 0x12942194c8d882e 0x4ac0ad443389f6 0xf92647c071039a 0x56a1f2cbc913b2) (w 0x1340ae4c91825e 0xf7c1924c9382ae 0x3256017803b02ba 0x2aaa630c40718c1)) (q (w 0x2ce41104c978982 0x86c2c54c998642 0x93c2d04c9b8c4a 0x15c42c54c9d8b3e) (w 0x32862f38696993f 0x328e2ea85710b11 0x31842794ca58c1e 0x32863768ca098c3)))) (q (q (q (w 0x282a653c61113d1 0x3272654c38f0a62 0x1132655c5d50ae2 0x10142754cad884a) (w 0x32c62d5857a995f 0x23ca659c5710d01 0xe42764cb586d2 0x20c07a4cb789d6)) (q (w 0x32e60da856281eb 0xc9418f82fd068d 0x32ee0e08142868f 0x4141c3834709e1) (w 0x32fe3468958997b 0x3306081840709e5 0x167a661c68712e5 0x331e3268cc58842))) (q (q (w 0xfb600d801107d9 0x1b3a664c29d043d 0x73c0ab4ccb871e 0x333e0478158999b) (w 0xc92668c38f0d95 0x13ba669c215065a 0x14c43664cd5880a 0x1a7c1c686c899af)) (q (w 0xcfc5264cd98c5e 0x337659087e299b7 0x300a66fc4a509f5 0xcd44784ce18be6) (w 0x3396198831e99c7 0x1a62673c52d09d9 0x178434a4ce9867a 0x33b63ab824a99d7))))) (q (q (q (q (w 0x13b2677c48509dd 0x33bc27646198c32 0x33c666e830699df 0x1572679c2e50ce1) (w 0xb3c1e64cf58362 0x10942f08a6299ef 0x33ee19e87b099f3 0x32fa67ec6e50d29)) (q (w 0x1a2c4b24cbf8a7a 0x1a62680c5d519ff 0x175434a4d038df2 0x341e34589249a0b) (w 0x6c41e64d0992ca 0x16427d4d0b8756 0x343e37c86949a1b 0x310627d80591881))) (q (q (w 0x2a7c4788cb51215 0x18c410f4d11867e 0xc5e18b858a9a27 0x345631086270821) (w 0x99a68bc06b028d 0xc2268cc0770672 0x28d44b24d1b86ce 0x347e07c8a5c9a3b)) (q (w 0xf22690c42908a1 0x1c4a691c3ab0352 0xfb2692c12901d6 0x19d21f6c96b002e) (w 0x15c42c6496b856e 0x34a623e84ea9a4f 0x2492695c085089d 0x14942b74cbf997e)))) (q (q (q (w 0x34be2ed8cfe9a5b 0x34c647885e319fd 0x12fe16a84bf0cc1 0x2c4a699c5e30d35) (w 0x11fc6944d3595fa 0x33fe2f08cfe9a53 0x213c69bc68d0159 0x32fc4ae8925066e)) (q (w 0x34ee67f89249a73 0x1a6269ccd390d31 0x340469c4d3d866e 0x34d43f04d39924a) (w 0x25942ea896115c2 0xfbc69c890b1a0e 0x34ec4aa84bb0b52 0x1a62570ccbf12ba))) (q (q (w 0x2b846984d07867e 0x1a344924ae1924a 0x34d616886609a63 0x2fea570cae10d29) (w 0x2c4c3d587db1a02 0x1b546554bfb8b52 0x17044b289611a03 0x1f4438b84390b6a)) (q (w 0xfbc1f881c10ac2 0x32fc4ae895515c2 0xea41008ab887df 0xc1c18481bb074a) (w 0x1e6c59083cf078e 0xb442e78b130f66 0xda434d833f11e2 0xfbc4278a9f1216)))))))) (q (q (q (q (q (q (q (w 0x1c0018969117e 0x2fec4aa8cbf12ba 0x24f2001c9250d56 0xe57080030dce) (w 0x3472003c6e715c1 0xd0466a814d0d16 0x24941818d3112b2 0x28e21f7c003000e)) (q (w 0x335427580d50a16 0x336c42781c1080a 0x32fc4ae836907de 0xfbe0018007127a) (w 0x122c1f6c54507d9 0x3354275831b0b22 0x242a18dc4050a96 0x256434d831b07de))) (q (q (w 0xfb218dc0031a62 0x2aac28584eb0802 0x70430883690a96 0xc6c4b08d11109e) (w 0x1c49e8cbf12ba 0xc69889590d36 0x242c1d78ce287db 0x344442781c107da)) (q (w 0x1c49e831b12c2 0x2b8465f895d0d36 0xc67f8d3112b2 0x15c40994003924a) (w 0x23c4427834118ba 0x114c046808b00ea 0x1a6c0038d09084a 0x12ec414895519fe)))) (q (q (q (w 0x249400184ad0982 0x34c44ac8cbf12ba 0x317468685a28007 0x25da003c5e1084a) (w 0xe57080030db6 0x1a52099c571000d 0xebe376831b8be6 0x3121f6c0f909d9)) (q (w 0x300c4b743ef813e 0x25bc4928d2f0006 0xe4928cc30006 0x131c2f484050899) (w 0x8f430043f1883e 0x1e4250844e9053 0x33bc27f8534909f 0x23c607e8158917f))) (q (q (w 0x24962c68cc90b11 0x293a4acc0ed19a9 0x1b6c34c495d8de6 0x25a6376869692cb) (w 0x56255cc52709d5 0x2f12570c02f0072 0x3541844b138746 0x176c4b44bc586d2)) (q (w 0x854075832092d3 0x32fe1b483c897f7 0x59a661c081089d 0xb6c3994167877a) (w 0xa6401d821e8e67 0x1b1c33d858b0b12 0xa663768621149e 0x33260e181b1103d))))) (q (q (q (q (w 0x1b3a561c1c11585 0x1a42671c38f0dea 0x6c3f64cff8b96 0x342642f8011002e) (w 0x344626284cf002d 0x1b1c14f834d0509 0x44634429f8d96 0xc4c1804c69937e)) (q (w 0xdd454a4d1d819a 0x12f40d785609a5f 0x34e62928a3a9a63 0xdcc183828d0d71) (w 0x2b52146c9e514ca 0x90c4574ad583e6 0x34fe57f843e9a77 0xb444108089115d))) (q (q (w 0x1dc2194d4185aa 0x34ea6a1c08f0bc6 0x234c3ca85ef0eb2 0x7d41b78391079e) (w 0x11ec04b439183e6 0x1ca43fc80b90cc6 0x9ac000875d0ebe 0x231c64188d6812f)) (q (w 0x90c457808f0bc6 0x208439084c1012e 0x21a407381d70e62 0x40fa85a90722) (w 0x239c09e81f3000a 0x9ae0d08d4100be 0x22cc1b48a7115a9 0x392390ca9f08f7)))) (q (q (q (w 0x1c7c1e7872f06d2 0x90c3ad80970f2e 0x350c41088af0982 0x9ac43488cb03ae) (w 0x68439085a90722 0x1400081f502ae 0x239c09e80d503e6 0x2b52000cd4100be)) (q (w 0x22cc45782431562 0x7cc0fa8337067e 0x22ec02f8d410002 0x239c37188df0dce) (w 0xcdc23d40018db6 0x22ec0aa81590342 0xcfc0ac40058dce 0x400282d1115e))) (q (q (w 0x1b8c36d88df11ce 0x606a86e71176 0x600086e5119d 0x1645b868d1195) (w 0x1a3445b4097825a 0x20c3c688ae81cb 0x4a445b81f10756 0x1c842d480e51196)) (q (w 0x7d437288cf0362 0x25c446804d00be 0x9ae36d88e68487 0x1b8c46f42438486) (w 0x1b9c45d82431a82 0x299456a826a8487 0x22dc1d5832b0efe 0x42c04b888d03ea)))))) (q (q (q (q (q (w 0x22ba135c6e71176 0xf34168835b0432 0x278446f87910792 0x7c41d5832b0dc6) (w 0x7d40978129116e 0x223408586e71176 0x9ac4598337012e 0xcdc0ae81a1000a)) (q (w 0x4121826b1166 0x1fa40a1400181aa 0x25e308857a800b 0x18446008b371849) (w 0x175445788d305a2 0x1aba0f8c5a90bc6 0x234c3088c2514be 0x7cc0fa8c6a8433))) (q (q (w 0x9ae0d283c88487 0x30021c8c0690291 0x149c506447b85a2 0x1c8634388b68e3f) (w 0x238c36f85a90d29 0x1b7c34a47298e42 0x1cc639088e30e5f 0x17843aec68b11ad)) (q (w 0x22dc398872111c6 0x2c8c2a1888c8eff 0x1bc123875513c2 0x7d4394877f118e) (w 0x22dc38f884303e6 0x1ca412288ba8e53 0x1ca639088e30dbe 0x1ca445785e30eb9)))) (q (q (q (w 0x22dc39088e30e62 0x1a5c2f188d68e53 0x1cc645b83350d16 0x1c223aac75d116d) (w 0x12ec623421b8436 0x179c46388df00de 0x22ec07781c10bda 0x1a6419b83311086)) (q (w 0x22bc34a85a901ca 0x1ca446788b70e62 0x1cc63218b4a8e53 0x1ca43aec68711c5) (w 0x11ec4574729916e 0x1a1c36d88e288f7 0x34ca394c8b70e52 0x1a2c46b877f866a))) (q (q (w 0x2b2c33047e9916e 0x231c2e784bb0ef6 0x3bc65581330c76 0x235c34688cb03ea) (w 0xb4437288cf0d16 0x1fa445786e311be 0x3be45b86e71176 0x16a410c850b1419)) (q (w 0x210c19b869b172a 0x239c37188df01de 0x22dc34588d70e52 0x22ec0f888de81df) (w 0x1a6434a83310bb6 0x22dc34588d701de 0x327a077c72911ce 0x1b8c34b41f18c1e))))) (q (q (q (q (w 0x79c07f8b7a8e53 0x234c3088c248fd3 0x1ba43218b0a9043 0x2a844ec83e894bf) (w 0x1d721f2c3e51792 0x10c2077c8b701de 0x1d762d083e9894e 0x234c612861111bd)) (q (w 0x29c62d485ef0bea 0x2b560778ad51165 0x2b5259bc6e70d29 0x120422a4bc994ca) (w 0x31ae2408588984b 0x18d2641c643177d 0x15ba150c48f0542 0x12b42b0448f8942))) (q (q (w 0xa5e14b86349a77 0x1d52641c5db1905 0x350637186950bb6 0x90a6a1c5f51805) (w 0x34fe25d806f1a7e 0x34fc46385ed0431 0x14c429488e7119e 0x13b443483f90a16)) (q (w 0x22cc06a80df09de 0x16a46a088df01de 0x22cc0f986950616 0x233e373821981de) (w 0x2b5447386db0431 0x1d5210cc8cf1176 0x22ec37886950bc2 0x233e6a088df05a2)))) (q (q (q (w 0x239c41085ed166d 0xb4446388bb119e 0x350446f8c010486 0x8643bb87df0eb6) (w 0x231c09988d68433 0x90e2e785b711a6 0x232c11e82190b86 0x8666a088df01ca)) (q (w 0x2232410c6d5177d 0x2f243c98d230a9e 0x22ec36d88e706d2 0x1a5434d833b116e) (w 0x39446580ef1166 0x1d52446c219115e 0x864457888d0bc6 0x210c36d8d068433))) (q (q (w 0xcf43a947558432 0x1d6c3bb8306911b 0xb441b38c01116f 0x1d54457888d1176) (w 0x22cc0f98d1f10d2 0x210c6a088df01de 0x239a3aac5a90432 0x11ea463c75515aa)) (q (w 0x231c3bb87df14e2 0x350446f8bc90eae 0x11ee3aa88e70b52 0x22ec3aac33d1885) (w 0x11ee10c884308f6 0x239c1b38d1f10d1 0x22cc0f98ad5061a 0x2b7c12141f381de))))))) (q (q (q (q (q (q (w 0x7cc3bb875b1802 0x22ec00088af05a2 0x1a5434d8b57067e 0x7d410c884308f6) (w 0x39446580ef1166 0x28d2000cd4111be 0x1c8447140e58252 0x14b436340018002)) (q (w 0x189c26a867881df 0x7d61c78a6883e7 0x336210cc0fd0c31 0x1b7439842438dc2) (w 0x7d637a81f488f7 0x203233cc33317f5 0x17044b147218a3e 0x1f0600c87c08e63))) (q (q (w 0x10ca406c1a91491 0x1a7c18748438026 0x21a636f8b10861f 0x2aba193c603064d) (w 0xe464a48af8376 0xf9637483e48073 0x1d821c9c6e90725 0xbf433c4761859a)) (q (w 0xc3e36d830e8cf3 0xe2459c465176d 0x179c14c4039865e 0x22ee0e08c468533) (w 0x231e2dd85c71351 0x232e481807b12e9 0x214a467c0cb09f5 0x62a416c82d155a)))) (q (q (q (w 0xc2a469c6cf0542 0x121c36748d7841a 0x238e346894291bf 0xc2c473ccdd0afd) (w 0xec2c3841092c7 0x3fc5ce8cef0077 0x12ec3088aaa8b0f 0x1a1434489b89493)) (q (w 0x29c608e814494d3 0x1f3a11fc9ab047d 0x2ab63088aeb11ba 0x322a557ca5509d9) (w 0x3ac0ab40fb81f6 0x1a2c4cf4ad58252 0x2ede0f3815c9623 0xe1c1c488bf196d))) (q (q (w 0xcbc07f8213064a 0x2fee34389349793 0x13c2600c6891375 0x118423683f30a6a) (w 0x265434489b4988f 0x7dc07f8c469917 0x1b463688680992b 0x26625f6c68517d9)) (q (w 0x2fb466cc9390d1a 0x34fe119825e9a0f 0x156a6a0c6851319 0x324c5bd87f70cf2) (w 0xe2445f467981fe 0x3fc17e8a0d063e 0xcbc5e4867903b2 0x5640978b268cf3))))) (q (q (q (q (w 0x1fdc19780ff00ee 0x1a6233ccbc90cf2 0x28926a2c32f07be 0x1f3c3ed857d0c22) (w 0x351e0d083c30abe 0x13046a389d907c5 0x20ec54385a91392 0x4bc02c8a810e66)) (q (w 0x270c4d781e3039e 0x23c66d8b7b02b2 0x10441fc83f30a16 0x83c67784ef141a) (w 0xc9417e82fb03fe 0x3fc669831f1872 0x1adc6584a81865e 0x27244dc86110d6f))) (q (q (w 0x145c2c385f70bca 0x35144d789cd1112 0xcbc07f825d02ba 0x7fc1c3838906b6) (w 0x8545e486791502 0x2f2468c8c948b0f 0x572543c3870712 0x156a12cc3db04b2)) (q (w 0x8541338a87011e 0x2a1e07f832f04b2 0x11a45bdc43518e9 0xafc11a86191616) (w 0x25d4142855b0252 0xf7c02c8a151386 0x9440ae815903c6 0x8542c38259150e)))) (q (q (q (w 0xcbc1e180ff03ee 0xde41c48385047a 0x2f2433c8a81070e 0x1ccc69f828484b3) (w 0x1864623846f00ee 0xc842c3c1fb05fa 0xe241bc838704b2 0xcbc07f8a81070a)) (q (w 0x161a12cc6791792 0xe141c48379070e 0xcbc07f83250642 0x2c2c5bd45879792) (w 0x11a414282bf046a 0x156c094861908de 0xe241bc83df188e 0x83c10a81f71792))) (q (q (w 0x78c3208253049a 0x9440ac805902ba 0x93619780ff0b0e 0x16412683471739) (w 0xcbc07f825102b2 0x4bc683424d8b0e 0xfcc03b815904a7 0x3fc18f82fd09de)) (q (w 0x9643478bc9065e 0x94a1efc58703ee 0x9740ac82590d1e 0x161c12683df150e) (w 0x2fb2129c32f01fe 0x5641298c470252 0xe241c38a8704ba 0x161c0fb824d07be)))))) (q (q (q (q (q (w 0xcbc07f8bc904b2 0x207c0dc8866849b 0x69c0d7881c84a7 0x182453f425384a6) (w 0x12f44c342598b4e 0x255c2ad425d8982 0x101c66143df81e6 0x135c26580108b0f)) (q (w 0x45c0d481468997 0x158423a855c8cf3 0x1cce376869488eb 0x1c020b0c00102c1) (w 0x400447018002 0x1c1600087048013 0x2c1a388c0010e21 0x4387481d8002))) (q (q (w 0x1da600087688e1f 0x1d923b5c0010ed5 0x438547658002 0x9c600082708e17) (w 0xb0a4abc00114a1 0x407442c38002 0x1e2e000878a81d3 0x255a000c00117dd)) (q (w 0x1d441174a15895e 0x1db43e3422f8e1e 0x1f1e38787688edb 0x294606380c90329) (w 0x23da53fc4bb12f5 0x97a540c98f040e 0x12f441e4a878112 0x5ac0c44b079316)))) (q (q (q (w 0x2dee00680370066 0x1fda5e4c4bb0cc1 0x268400d8011002e 0x311e388845c97df) (w 0x342260fc1bb183d 0x32a441f4c758a3e 0x1a1c4254c95834e 0x334e34388629987)) (q (w 0x15ba46fc48511bd 0x7e458c4cdb83ce 0x9cc13e83989633 0x8dc21785a29a33) (w 0x101c07e84f29a7f 0x2e461138b909a8b 0xf4e1eb83d30d31 0x182421e8b910ef5))) (q (q (w 0x2fec4e143d78c16 0x16821e9c3d3087b 0x81c125477b8ba6 0x168402d859e9723) (w 0x351e305860917f7 0x154a6a4c0f710bd 0x352e237846b0776 0x35360ad80cb02b9)) (q (w 0xcaa6a7c68b1269 0x1b226a8c22d022a 0x26d26a9c6070c1a 0x17b42c549b59a9e) (w 0x355630a89569a9f 0x354a6abc6e70db1 0x17bc34d4d538de2 0x1fa63f4824c9ab3))))) (q (q (q (q (w 0x1fcc3af871707ad 0x15ba1ebc6630ff2 0x22dc1254d5b83d2 0x2b448d48b7840e) (w 0x357e0ff858a9abb 0xf4c304860d1aad 0x3b40ac43d3887a 0x351c11c4d578252)) (q (w 0x9fc30586090b42 0x2f065e086909a8f 0xbd46a385db0879 0xf4e1e9827f04f2) (w 0x246c1928d491109 0x2efa6a3c1bb0382 0x182434389c30bc6 0x32da1e9c3d30c16))) (q (q (w 0xf4c49a49c38a4e 0x28be51783c687a7 0xc7419080f7073d 0x358604584529a93) (w 0x48a6b1c20717ad 0x70453041238e0a 0x359e0e083cc9acb 0x1b6c4d58611138d)) (q (w 0x3d43c74d698bde 0x229c4428d4d191e 0x7040d881bb10be 0x138207ac94d0342) (w 0x112623584650892 0x92a1e9c3d31369 0x16c6864d6b80de 0x1fbe3b587ee9a1b)))) (q (q (q (w 0xf3a31fc63f12ad 0x32744da4305860a 0x26826b6c60b0c12 0x35b634a8d6d0dca) (w 0x1d424cac68d1329 0xfb444247518e1e 0x3d26b7c50b0a2e 0x25340e188370112)) (q (w 0x15e459a843881eb 0x13ac2858ace8873 0x1f3c3ed857907f2 0x12ec6b685a90ac2) (w 0x14d259ac9850382 0xfe427584ef01f2 0x15843e787db0af2 0x35b42d4846f08ca))) (q (w 0x26144d084bb1342 0x271c59a885f01ea 0x1b944b28d691342 0x17bc4d58c43129a) (w 0x1a642fa89bf0bf2 0x7acd6d11fe 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012062339038109700),(1,67),(2,19647332235236435579551764),(3,9187519004480523280552),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(22,68915560935102388437680265),(24,66800826099900788803485832),(28,9482513769128321556613),(29,1049450876786745509),(75,13134644792564009181220),(83,126458200121478),(86,8412530502476195242009),(104,12081062043),(105,136905372786872),(114,1040449724912705683),(116,19949194611137382822494212),(119,1153060609606910157),(122,136904969748520),(125,6789217058628868120709),(128,828761848849604741),(145,212945635140021792123253735428),(146,126458199482454),(153,9187519006129790722216),(155,117658348617879),(156,101167217795225),(157,117658348609669),(176,2150128559605231334346751075393563),(179,9224218816401206665373),(191,9445872513900143747292),(200,815249400095285269),(248,1044962122512236653),(249,77380587593332632860598448),(250,1139543210634780829),(268,9298167939323382669445),(269,9335097462319832539309),(271,810742502202318980),(272,1026915284316102788),(273,1026919682362613892),(274,1026919682631049348),(279,252559716987521837668862312452),(280,10847144912193109417990),(284,95668787273862),(285,126455515504774),(287,1026940575633997924),(288,7895918079571503816727),(289,139103590424749),(290,140754200043701),(294,1008912431551160473),(295,1121523314164293729),(297,711654512695975969),(298,101716705206406),(300,69823804902881143901438114),(302,1080973868241920017),(309,11806208975238779363357),(311,1085495069048881318),(312,1806001728584532012),(324,1711436584655921197),(326,1878069770264682541),(327,4464580457792821968916),(328,16712081592),(330,99516071092357),(331,1080994217999302833),(332,76473745654667421699965096),(335,633901773896631326170330546338),(336,131957302001805),(339,10367538570177045381128),(340,89464348029139843910148101),(345,128452426897000134244352014),(349,1153058956312453295),(350,9445602263833211363488),(353,14905446628855839596585),(364,257506036793989633953746812936),(371,8633945523490613641361),(373,72845455256526777146785932),(384,102266662445202),(386,96716463884617087231197205),(391,139104932700348),(395,71335183677961894706487477),(397,140754200436937),(403,307042076661112988414421516332),(418,1337626270712234020),(419,7268863942938726662278),(421,1878035133500973082),(426,1117018059497611305),(443,65893578449967793822720146),(447,8633927506343123763357),(448,9335106447525834768546),(453,8633945525139679756445),(456,10330361346455935025169),(457,76473450475217251800096930),(459,9335106447525364908189),(461,9298023808193998979227),(462,1135012671898681500),(464,123159664394295),(471,139104932995273),(473,4464580475937112850464),(474,14757679017633627095070),(482,11400380605617169367072),(485,29319402897474615681351712),(489,1925297),(491,39050757892607441015325896762873683993),(494,579421832775745762476176982148),(495,900821092691943571),(498,72846414577303799146496160),(500,1076477972109123718),(502,14765236377),(503,62871706577752443885592712),(504,1085493418707771593),(505,887298196832829572),(506,896305396087570564),(507,124804368744580),(509,13134644787616005333065),(511,11806479192865621934111),(520,1026932878649892996),(525,12027736546106405347334),(526,12027736550504854511622),(536,963883583378350214),(537,1035946125218201734),(538,1035945575865442438),(540,32644834507269867032854596),(541,9187550532977523704007),(542,2031851),(548,8855495629401155576005),(555,981897982156210240),(557,125357748551812),(558,15053020595190753755202),(560,923326993851793540),(563,932334193106534532),(566,986377388634980484),(568,119860593524899),(570,193520556679200),(571,207264452149280),(573,139104396042430),(582,1896074823731028036),(583,1153045214430617760),(590,15237506044828867674126),(603,12987016787981905797152),(607,111225344864159680946511889),(609,120959433875613),(613,8634089656273022886021),(635,3579060207452397240342),(642,117659824218164),(683,981902929958535232),(685,125357748822163),(697,15436906723),(707,936859236700397701),(717,209460522156052),(718,11806479192864883712025),(766,5030607103040759198264794079887496),(779,1067478469435760772),(780,1135030266030686356),(781,13429734148748914294828),(782,66498484090639526938181777),(783,1648378493358686254),(794,1080994217999302828),(795,1135039063399170220),(796,1135037413527748780),(799,18777597050402363529304283675741339692),(800,869294244422164616),(809,1080995317645164718),(824,9445818464106941358256),(828,10330568530181138620424),(859,309519165960709828213360525348),(862,42706500130277928152063897329645985824),(872,141303285039282),(885,1013430876397641888),(896,1751936540138848260),(897,32644834507252272699064356),(898,1769950938648330244),(899,1153058959735111855),(900,9335097462319832473764),(901,1751958533056086060),(902,131956831289399),(903,1823994134176776196),(904,1842008532686258180),(905,815236205016940691),(906,229252201357332),(907,3449161),(908,2892105),(909,11843318661460032880688),(910,154485410668564),(911,139103321890969),(912,1153060609002791112),(913,77380587498735597255950484),(914,927837191354343567),(915,139103322210492),(916,136905372795064),(917,3547409),(919,139104932921569),(920,111225787599526599590420497),(921,139104932995304),(922,125358754791454),(925,3449113),(927,3514649),(928,3547417),(930,3514653),(931,3383583),(932,3547423),(934,3252519),(935,1589788262325731336),(936,1328598175166021636),(937,139104932602040),(938,16711688345),(940,3449129),(941,3481897),(942,574474002033391393989526339718),(943,3547433),(944,4612194975767178092576),(945,1860020734991491098),(946,1783483730447679532),(947,14352044320389790793794),(948,1819512527466643500),(949,1842030525603495980),(950,12876304794493026664514),(952,18858582120),(953,279796513545776008663348224020),(954,3121461),(957,8892402627248280846502),(958,2213847997219260776468),(959,136904701288617),(960,3547447),(961,14942340130748496445506),(962,1085495069049110694),(963,981902380337037398),(964,31435650392705809278074888),(965,19949194611138482535448580),(966,257511175503540295367743766536),(967,129202415255684),(973,3547457),(974,8560226109437932347527),(975,31435650338658765123092488),(976,126456722620471),(977,3252551),(978,136354877866039),(979,3318109),(982,14765432965),(983,3481929),(984,136904298733752),(986,756685010740740136),(987,14610298737421724516418),(988,1026900988382969956),(989,900800198816596040),(990,864771401797632064),(991,1134987379439861884),(992,905324692319305875),(993,125908846542981),(994,9150670546281123864696),(995,262463237744553761983627837444),(996,1080944183911415920),(997,963850593599782998),(1002,235299515310100),(1003,80273342496822),(1005,3416421),(1006,3449189),(1007,3481957),(1011,1035908187637710950),(1012,7416460413526540099737),(1013,14428848158),(1014,684627416702812184),(1015,1652879341253935148),(1018,3481969),(1019,1008886589873487968),(1021,810728206269186100),(1024,3449209),(1025,1715930838636208164),(1029,657604719426961424),(1030,10551830374376292950030),(1031,15033172055),(1032,4169450589554852831249),(1034,139104060186812),(1036,1387164214124421140),(1038,1787965337157812228),(1040,1157562009003024610),(1041,107598382910851808959569961),(1044,9150634525732254580777),(1045,1387164214594281513),(1046,900803498021822473),(1057,1035946125218201747),(1063,7637857378905661579399),(1064,1134992872366907445),(1076,139104328909025),(1083,1026930674324283433),(1089,15436791894),(1094,139104932602009),(1100,711649014467035166),(1111,563003284097843229),(1113,8892371087755358773410),(1115,31435797822528365793714184),(1117,2292169806060213014473984528556040),(1119,1135030266232012948),(1120,1878056573977665577),(1122,1117012568181407864),(1123,1035953266741813289),(1125,74960817064825511073480744),(1127,118210788761747),(1129,5192923328738667914020240177209492),(1131,1387164214124249093),(1134,1878060425221546020),(1135,1153060606586691772),(1137,117660629598263),(1139,1391669466240679972),(1144,828746454143139973),(1145,4612194980714644938793),(1158,128657961615495),(1170,70126147164355531113824388),(1171,9445872513899875238061),(1183,77380587633869427754893516),(1195,262470492037476332793191841836),(1196,125907571515539),(1197,1445673074249859080),(1198,9335137994716412084412),(1199,1697892797807820832),(1201,3837377668280903565332),(1202,16980582584),(1203,8892344063958369771656),(1204,1139547611097522360),(1205,77380144857966262831538351),(1206,1026930674324283446),(1208,1080990362527146085),(1210,1116972980930379896),(1212,810733703222796349),(1226,15772336183),(1242,1925350),(1249,16980385925),(1255,11806208974138932191261),(1256,1139547059998621724),(1257,626473226892776309469433274421),(1258,2892057),(1259,154487894016032),(1260,1053948428495978658),(1261,3023205),(1262,108313439240333),(1263,3383639),(1264,3383607),(1265,18740379517029239962648584),(1266,3416445),(1267,194072191664188),(1268,194072191795292),(1269,563009333559525408),(1270,19647073881740212246355976),(1271,864776896871931929),(1272,900806791725064255),(1273,544759509646406076895413289100),(1274,89464237222577360865640473),(1275,140754468831452),(1276,689133764974657566),(1277,13490094213),(1278,13490364549),(1279,1387141674135953433),(1280,1540278906014392345),(1281,833250051756654632),(1282,139104932954332),(1283,136904768397481),(1284,1157562001754161216),(1285,139102986444988),(1286,14765432985),(1287,3121473),(1288,140754468700348),(1289,141303955292224),(1290,17614238560735380151456110419145769004),(1291,139102986444981),(1292,3514721),(1293,16980582632),(1294,139104932913353),(1295,8264699857353216622664),(1296,118209580007454),(1297,4868332964281059952614886513688712),(1298,141295566651456),(1299,1153058407294894249),(1300,833201119059836952),(1301,2892097),(1302,176478126473248),(1303,1391648023146627120),(1304,9335169515515287289976),(1305,1873550777474744352),(1306,127008023060630),(1307,833231906056503320),(1308,29319845686885279139627028),(1309,14765629641),(1310,140754468831420),(1311,19647332212727234408218646),(1312,1153058409979388088),(1313,84122639171612),(1314,120960038019220),(1315,9445818456959310438560),(1316,309519165702428384634585186336),(1317,84122639188020),(1318,136902688047273),(1319,9445872508951536042172),(1320,10551816850933027086355),(1321,103366442524819),(1322,896315842521899142),(1323,7933005284632488460420),(1324,140754468380829),(1325,1441256888481480736),(1326,16979828884),(1327,5111763977949877277290087855816876),(1328,3579028674008131698720),(1329,1044947826982305928),(1330,3416373),(1331,140754468872397),(1332,16644882519),(1333,14362771508),(1334,118210990096519),(1335,112713432014995),(1336,10330568524683177787400),(1337,139104932921528),(1338,725165861937872926),(1339,1044936279962443912),(1340,10367538587771379154952),(1341,16980385980),(1342,1121523316177813670),(1343,7896107245602079424593),(1344,8412679160296561352741),(1345,6789217058629136621704),(1346,1715930838636208196),(1347,55617081717386495296479377),(1348,136904768299161),(1349,209460992057364),(1350,563000534983155732),(1351,563003283292266521),(1352,563003283292323869),(1353,4612100382582011887636),(1354,1711436584387575837),(1355,279804976653788186213557207060),(1356,124259646791858),(1357,123159731503134),(1358,112713432014996),(1359,136904768397465),(1360,8633945525140149616802),(1361,176475643224084),(1362,208922041360444),(1363,1121498015665127448),(1364,31435650338658765257310216),(1365,37782916796576829731733536),(1366,2535581006341135288118527773671456),(1367,990901331576504454),(1368,2531625),(1369,136904567234744),(1370,209460992057380),(1371,2629929),(1372,16980385988),(1373,1044961022799585444),(1374,124259512311986),(1375,10201260056),(1376,623994323983129723818510745796),(1377,711652310518341665),(1378,77380587633869428358938844),(1379,107764556144805),(1380,208923115102268),(1381,3023145),(1382,13154099221),(1383,563009333559525456),(1384,229256563753020),(1385,623994323983129723818510745733),(1386,7932928713543084351635),(1387,229256563884092),(1388,13134550210372348321833),(1389,8560226109437798129797),(1390,89464348029142593159110694),(1391,89464680070542517336350758),(1392,887310291930628229),(1393,1589806406750928928),(1394,1080989263283986486),(1395,2398355985748044578848),(1396,2398355985748044546068),(1397,12987016787981905764384),(1398,563003285909766176),(1399,5192920853161189796119410466488524),(1400,12080308276),(1401,12885614656),(1402,136904701452472),(1403,138000387637410),(1404,176480005750844),(1405,4612172442924828983328),(1406,3514697),(1407,2695465),(1408,279803768023161519357078847496),(1409,1589788262325714952),(1410,37783101282017120117661728),(1411,9298059812248247607377),(1412,3579082699059235029000),(1413,5192920853161189796119410466226348),(1414,99135643779503741924089881),(1415,8855464086055177527368),(1416,126458870366263),(1417,1950163646374346784),(1418,8892393620598915989680),(1419,1261090910939324436),(1420,8634116660276118233255),(1421,279803768023161506162335227924),(1422,99136086609449551411879961),(1423,66497856896837421320347788),(1424,3547445),(1425,11437274089914821238809),(1426,1080989261941514281),(1427,15034138720),(1428,3023201),(1429,279807093712985204193264795680),(1430,13023869734385554604100),(1431,1157562008733712484),(1432,141303955292272),(1433,2531609),(1435,16712007873),(1436,828761849185280148),(1437,2695449),(1438,1337586683192983560),(1439,900799097895395409),(1440,1585320401322614809),(1441,176480005619772),(1442,4612100385331260817440),(1443,126457259556919),(1444,1261089811427696662),(1445,140754468847806),(1446,711616573504430103),(1447,154484940767252),(1448,1261083214357930006),(1449,761877),(1450,138552827412535),(1451,136904768495769),(1452,10330415389651463372805),(1453,11275001896),(1454,117659018911784),(1455,1445673074249875464),(1456,117661167575174),(1457,1044961022799282309),(1458,10330505466592283009046),(1459,89464237222577360865640456),(1460,1711436585461653596),(1461,15168135323),(1462,118207969214492),(1463,7674777890300112208007),(1464,15906480324),(1465,16912449623),(1466,16913186940),(1467,1878060425221546052),(1468,1711436585461260333),(1469,544759510679549850211432243333),(1470,11806208974137992675345),(1471,7084252354570109820981),(1472,230905831325756),(1473,8560320698774472663204),(1474,1044961022799618212),(1475,9187523489386103898264),(1476,828761849185206425),(1477,9445872500153832251552),(1478,7416419867934143488133),(1479,1711436585461653564),(1480,89464348029142593159110664),(1481,9933234309),(1482,136904701681848),(1483,1153060608667295932),(1484,1035937873579024425),(1485,1044962122310688903),(1486,13154820249),(1487,140753462124734),(1488,1022420481855627428),(1489,12101951378660031799304),(1490,9445800442560800989344),(1491,1080989263015518249),(1492,136353871233054),(1493,9298023808193663434908),(1494,8560329696077853819015),(1495,1445724207446794300),(1496,9298185943824139755625),(1497,8855121781692070961176),(1498,8892402628895131967650),(1499,8301904129062719357064),(1500,16980385940),(1501,9335106449725394895010),(1502,1071984270167023814),(1503,1121527164670107874),(1504,4464580475937247068192),(1505,1134992872366907446),(1506,1387190607235522613),(1507,1080973869852729385),(1508,111225344864159682557190192),(1509,9150670547930928717944),(1510,869295895300300828),(1511,1878069771674361916),(1512,11806208971390018904093),(1513,279807093712985176152765308945),(1514,1391671665465532452),(1515,2398346974700163596320),(1516,14765162565),(1517,309519165702428369789835878425),(1518,106389641527147772022104089),(1519,14428987415),(1520,1441255788969852960),(1521,37783101282017120587423776),(1522,4624934140076169162931527503552660),(1523,99136086640987943144554504),(1524,1711436585125814325),(1525,633901773084911518939671339176),(1526,1753209),(1527,1008926177124515936),(1528,123314603042287727034376258),(1529,9445872513899875115196),(1530,10330320812410021150725),(1531,1585320401255530525),(1532,193528878342176),(1533,1071984270166999175),(1534,11806425149670160670752),(1535,1076488417469587590),(1536,138553901154391),(1537,16712081640),(1538,1080994217999442092),(1539,4612172442925433061408),(1540,1117010918913966200),(1541,70730573144651400432124101),(1542,8634103167071704121492),(1543,139104932954300),(1544,9445872512798282973304),(1545,869283249304879120),(1546,968383875879804991),(1547,16980222153),(1548,14765432989),(1549,1139547059596632184),(1550,118210385412126),(1551,1585335794821242909),(1552,118210922348574),(1553,8412683626511384174647),(1554,8744801638765309755528),(1555,140754200436967),(1556,7932996253789706584092),(1557,15975159608603635302422),(1558,16712081639),(1559,9445872512798886953080),(1560,208924121587772),(1561,16912449657),(1562,138553901154425),(1563,1802261),(1564,103366442524835),(1565,68916889186249586876088477),(1566,207264452050976),(1567,544992736026689568),(1568,9482671416008282521735),(1569,16711688376),(1570,111225787599528250737033264),(1571,262470492037476332790507159556),(1572,16711688373),(1573,154487893917728),(1574,99515802632220),(1575,4612194980717128286240),(1576,3579028655863706583048),(1577,5497566627111914119176),(1578,127008022642823),(1579,9150553421901131186296),(1580,127008022716551),(1581,3088737),(1582,8560329705973257404550),(1583,1711436584052072507),(1584,8117472710526579810452),(1585,869298644079050780),(1586,9482671416008282546342),(1587,138552894521374),(1588,1080983771162443888),(1589,8560320698774741164228),(1590,13154820243),(1591,8892375589155761168519),(1592,1585320400047513617),(1593,1044948926493933704),(1594,9335047910078071111704),(1595,72544109475044782452637832),(1596,1044949476249747589),(1597,255035295425001063863829135382),(1598,139104932864184),(1599,16711950520),(1600,8892384612847355044002),(1601,136905372786914),(1602,309519165813126863475016474677),(1603,563003283292291101),(1604,139104194404542),(1605,15772467414),(1606,31133418915284153847250966),(1607,828749752879423623),(1608,7932928701997742358663),(1609,828750302635262087),(1610,76471679218438219076198424),(1611,309519165960682801665646264337),(1612,68915560935102388437680260),(1613,8892375604550803300525),(1614,9187550532977523703905),(1615,1062977070912282788),(1616,1139547611097505976),(1617,1121526065091354820),(1618,1121523316177797229),(1619,1589839395522650204),(1620,16980123805),(1621,1121527164602982497),(1622,8560329699926614810820),(1623,15369732297),(1624,13134590746619634556964),(1625,137454457495730),(1626,4612194980714980483113),(1627,1802373),(1628,12986944727638283100185),(1629,10330613566177009647636),(1630,8117436688327502962822),(1631,11806479192865823432736),(1632,120959769223301),(1633,10201538584),(1634,8781695141208057831625),(1635,1044962122311262409),(1636,711647912471830561),(1637,9445872506202152771741),(1638,7121271962204766388372),(1639,7416419872881677353108),(1640,9445872513898734166173),(1641,136349642842136),(1642,15369576596),(1643,1139548160517439645),(1644,16644751480),(1645,9445746396615688069273),(1646,2924853),(1647,14430101654),(1648,16712081609),(1649,9335137998564367016093),(1650,9187347846801680384148),(1651,16980222100),(1652,140754200043673),(1653,140754200355017),(1654,15348159470078624301064),(1655,1679508),(1656,196266852524068),(1657,77380144857964063606808745),(1658,1585320401322909727),(1659,11806208975237504303121),(1660,9187518998432538239112),(1661,136904298733721),(1662,16712007905),(1663,206716307120201),(1664,1157562008935899233),(1665,136905372737720),(1666,140754200355045),(1667,2031830),(1668,981897982155882520),(1669,11806353092075787255839),(1670,14429773959),(1671,136905372795105),(1672,8634089656273023344775),(1673,71637304344289428509073540),(1674,9335137999112780685444),(1675,10330505461644010897425),(1676,864795044384989340),(1677,1387144422915022868),(1678,102266997989525),(1679,16979828889),(1680,8560329692229227577479),(1681,11806208974138932191257),(1682,968373436022988947),(1683,1044962122512498852),(1684,1712333),(1685,7674750867053080682629),(1686,1153045213625295008),(1687,1711436584387518493),(1688,1585320400047562769),(1689,136904701313193),(1690,111225344864159681416273961),(1691,8412530502474114867225),(1692,15101173961),(1693,193528073035808),(1694,140754199945369),(1695,8560329705974398263431),(1696,123159664599136),(1697,16712081577),(1698,120959769190533),(1699,581888644766791079568479780897),(1700,5111642645317146362009050959610009),(1701,1058469072097255615),(1702,828750302635253896),(1703,9187541524128665772196),(1704,93695551328666361425813529),(1705,1139547610694557884),(1706,20771479616327491572077834781940203566),(1707,968375085223272584),(1708,136904567095465),(1709,9445746396615688069265),(1710,71032804054553521914454041),(1711,1062977070778040357),(1712,8560226109437932413073),(1713,30527775292244086824968224),(1714,3579028674008131698713),(1715,11806353092076257017881),(1717,89464347903039054343864345),(1718,16712032488),(1719,1058430033460994141)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26fa47fc0f902ad 0x35343c74b358522 0x22140458c8f171a 0x6c40dd8837114e) (w 0x322a3c7c1a10386 0x35725c6cd6d0bc2 0x313a5edc9ab17b6 0x2f6c42f878f1ade)) (q (w 0x26ac07a86db138e 0x1a6427a8d6d0bda 0x2cd4621894d171a 0x2d2c1d18d648f1f) (w 0x18441eb4b8d8db6 0x8f42d485750bfe 0x92a1ebc9850caa 0x1f642c7875f03fe))) (q (q (w 0x181c3cf856107f2 0xf5c4d58bdb8c16 0x16a43048b8d138e 0x2cd425d82d11ada) (w 0x25340e080f500de 0xf5e3c789851886 0x1b6c5a583a314c1 0x7145bd822094c3)) (q (w 0x22145218be5064a 0x246c1ad836f0a16 0x18445828be31656 0x182413c8a61138e) (w 0x35b42d4846f0506 0x253407a82d1047a 0x1e3c4c284bb1886 0x15d41eb885f166a)))) (q (q (q (w 0x6740c080c094c3 0x1b6c5a58a3d0d8e 0xf4c30386090c1a 0x57403e84108303) (w 0x119428580f909e6 0x6761eb885f0f1e 0xd6c1b481ff1a8d 0x27940ce86b911ba)) (q (w 0x271c30886630fe2 0x20dc45388850302 0x6840e181b10376 0x3d41688d6d0b52) (w 0x11942708c43129a 0x12ec23585550caa 0x15d459a878f130a 0xd6c1e5418194c2))) (q (q (w 0x1b6c5a58a3d0746 0x3d416886070c12 0x261425d8c43129a 0x2a0a0cecb350f1e) (w 0x20dc48d888503ae 0x17c036836906de 0x35b42d48bdb079e 0xf5c42f80f505a2)) (q (w 0x6744e381811356 0x12ec2b087d90f36 0x310c4a6878f130a 0x153c4ca40f5966a) (w 0x3d40d888a70303 0x3d649a8c43129a 0x3d607a8c7f1341 0x26d20cec95b079d))))) (q (q (q (q (w 0xf2e6b689bf0bb6 0x112406184430129 0x13bc05a84fb014a 0x4c06786190306) (w 0x3441808d1d001a 0x9fc13c8d4b0d02 0x11bc23584650506 0xf2c32a83d30c16)) (q (w 0xeec19883d50676 0x1b641e88d53067a 0x18346b680f50d26 0x184446e40a58c12) (w 0x14f44ca40c3840e 0xf02052c935014a 0x1b6405289350302 0xa0c13f86090c1a))) (q (q (w 0x2966b680f50d26 0x3461e78ab70495 0x10f207acb0315d5 0x36462340a5814a) (w 0x9e6014878a8303 0xf3a13fc2890f8d 0xb2412542838586 0x1bc21f43cb8406)) (q (w 0x1d94115881c87a7 0x44408d871087ab 0x10f61b186b087af 0xb341e3443f92ae) (w 0x32fa221c36d059b 0x145c5a044498382 0xbe017815c88cb 0x39e380872d01cd)))) (q (q (q (w 0x1562235c95f0d21 0x76447f446f8976 0x18260e18cf68c0f 0x512305c50b0ac5) (w 0x8c2306c0610236 0x8c6123824b054a 0x1cb61c486f717d5 0x11323c5c65d1379)) (q (w 0x11323c7c5dd09b6 0x1e43df48378bba 0x7c013824a90bf 0x9be2ee826e910b) (w 0x19723a5c74b0461 0x2ef224ac4950932 0x248a24cc5d30c86 0x1d92453c871071e))) (q (q (w 0xc1a47fc2cb058a 0xeb43b2491b86c6 0x7444334935874e 0x8041b8830c83a3) (w 0x15c4321877a86e3 0x25362e985888ef7 0x25324adc62f043d 0x2944ec494d8ae2)) (q (w 0xa16052828492bf 0x2c2a4c2c0a515a5 0x2941cb4995814a 0xdfe052837e872f) (w 0x2a824d0c0a51581 0x2941c549ab814a 0x26d60528aee8717 0xe024dfc0a51775)))))) (q (q (q (q (q (w 0x2940084381814a 0xb9e05282e68023 0x6a00bc0a5002d 0x294486401b814a) (w 0x271e0528bb4921b 0x302a4ecc0a51819 0x2941f24a61814a 0xe4e052839287cb)) (q (w 0xf72541c0a51901 0x29414f43dd814a 0x2a860528d10853f 0x297a265c0a50995) (w 0x29458c4a5f814a 0x49e09387be814b 0x198a55bc0110ff5 0xea43b44ac185a2))) (q (q (w 0x4400d87d695a7 0x2c0e00d87be95df 0x4400d80170fcd 0x6c00b8ab6960b) (w 0x844312858a956f 0x543eb42118bd6 0x1ed2312c019001e 0xa12585c0110036)) (q (w 0xda435c4b19877e 0x2cd62ec8d269657 0x2c0e00880171605 0x2d061ae83650ed1) (w 0x21f24b3c08f12cd 0x160a0e8ca7503a2 0x2c405d4a758c22 0x79c0ed88728163)))) (q (q (q (w 0x6c00b801c8177 0x5c58541db8022 0x2bbe00b8aee9617 0x97c13385eb0449) (w 0x99e3ae85a2844b 0x1a2448b475d8bc6 0x1986594866096f7 0x28425c6cbcd1179)) (q (w 0x178c34b4a118db6 0x2eee32385a0976b 0x59e1428af702cd 0x5825edc5491189) (w 0x18bc142449b8936 0x2f960ee83e08c5f 0x302e04180770f7d 0x30362c584870c6d))) (q (q (w 0x1e6c3fc4c478b1a 0xc3c31a8c0e989f 0x10e630884389903 0xf32645c6131aa9) (w 0x29e40a34d11989e 0x347609d8ae094f3 0x349e31184030b21 0x2eea5edc55117b5)) (q (w 0x5126a3c285014a 0x4ac0934d4b80c6 0x115424f8434824f 0x17e44c0412b88a2) (w 0x28ac1e74d4d8bc6 0xad411d4d538ac6 0x329211dc26904ca 0x158a15ac65d07f2))))) (q (q (q (q (w 0x24d2652c1bf0982 0x13542b74d55903a 0x1a2434689309abb 0x35a62f786969acb) (w 0x35b60fb81f904c1 0xf3a38dc71b078d 0x14ac4624d6f8386 0xea43e3451d8a3a)) (q (w 0xe945694d71874a 0x193c1df8b4a95a7 0x15242a88aee877f 0x35d61cb86ca9ae7) (w 0x2ca632e8b290ac1 0x271a121c24312bd 0x12a436c46698cd2 0xfa462e44a98d3e))) (q (q (w 0x271e3fa8bc887d3 0x29f21c8c1bf0721 0x23fa6bbc413044e 0x1d36118824b0e9a) (w 0x241a15ec2bd1775 0x17b434a4d798662 0x35f632285a49af7 0x11ec51e862912bd)) (q (w 0x16244ad858c9aff 0x26bc2e089c892b7 0x360e02c85a29b03 0x29da644c64f1911) (w 0x85c59a4a77811e 0x257c6444b358812 0x1eea644c9bf071a 0x361600d8011002e)))) (q (q (q (w 0x26a26c3cb330619 0x35f26c4c9ad0b66 0x18a41424d7d8842 0x33163228cc49b17) (w 0x21f2325c64b0cdd 0x2c10f4d8d8366 0xef61de8b189b1f 0x24fa329c6531695)) (q (w 0x18ba58cc6c7174a 0x14cc363462f8d46 0x15446c245338c5a 0x1840a34b4b8a92) (w 0x36463458916974b 0x364e0e0806f18a1 0x24fa58dc1c11635 0x18bc3674d958902))) (q (q (w 0x194a317c3970d96 0xd341cc46538952 0x36566ca86c68733 0x67603781b30339) (w 0x2f9a5a0c2c71681 0x221600f888515fe 0xf3a31fc63d0c7d 0x141c0b54a2d945a)) (q (w 0x141e2f48d2682d7 0x2b6257fc5dd1af9 0x1bcc0f94ad98b62 0x1fa619787e883e7) (w 0x59a662c5dd1989 0x180c645416786fe 0x18fe302863e86ff 0x33aa556c5c11559))))))) (q (q (q (q (q (q (w 0x1bc5384c8b8dde 0x2c4e58987d894e3 0x349e2e785bd136d 0x1b2c36786a31b15) (w 0xfaa1cbc3970d47 0x114a14bc6c9052e 0x2fcc51e43eb80f2 0x35f60d9814297e7)) (q (w 0x162a30fc7ef0c3d 0x70441f47ef8d82 0x19345df4d8b8376 0xf026cbc5710baa) (w 0x366668c8653069a 0xfd26cdc6ed184d 0x16b443f4d9d8852 0x7e40fe87849b3f))) (q (q (w 0x6c00883f68f0b 0x25c46c44da1802e 0x362633d86ca92e3 0x1ce46d1ca651031) (w 0x369e0378da58292 0xf0c49c834112d1 0x36a6350893e92d3 0x1bc53985e11251)) (q (w 0x31f449681c105b2 0xd042e1820705a2 0x24bc48389371096 0xf0c4b4893911da) (w 0x1b0401b8c6092d3 0x1a542c4895b053a 0x15c4630c4051576 0x35dc3b94dab8baa)))) (q (q (q (w 0x24a416881c11636 0x35de6d58d9b126e 0x17546bb872f1259 0x2c2a4b4c93912d2) (w 0x23b2585c51f0a5a 0x15824b4c84b12d2 0x1aac50946618cc2 0x25a42f086951427)) (q (w 0x24bc6d389289aef 0xe5c6c482bc9b57 0x22e443888a70a62 0x6d449186f1126e) (w 0x1d4215ecdab0342 0x2f9c118811107fa 0x1d5c3d5860d028a 0x4466d1806f0e72))) (q (q (w 0x170c0884231840e 0xc4978929040e 0x4464838593057a 0xc49782311251) (w 0x176c48385a9126e 0x25a42c98d770222 0x1aac50486948223 0x34a46d48aee8463)) (q (w 0x24b4293856f091e 0x1aac5048dab0342 0x33ac11885db120e 0x25a435581111412) (w 0xaf64ea81428223 0x45e08b83978ac2 0x1944350862d15dd 0x14c431786cb0d9e))))) (q (q (q (q (w 0x31440da8871114e 0x22e4494806f0976 0x366c49186f1126e 0x17541188c611956) (w 0x25a447681110ae2 0x8c62988cca8223 0x212a306cc891415 0x12ec62841118222)) (q (w 0x44449c462f80de 0x2d8c01b84f28223 0x1dc40a44651881e 0x1d4603785d10d43) (w 0x1dc634f892713ed 0xf32453c35d0585 0x62a45cc3c91682 0x2aea493c0990206))) (q (q (w 0x4424b4c5710bae 0x9c41da41118d0a 0xed628f8a3084e3 0x1a5215bc2b70509) (w 0x24e4504c6db0bc6 0x1d045ac41118222 0x147c29681da9463 0x2d8a630c5311683)) (q (w 0x1042665c571042e 0x8c2bf4d7788fa 0x1a3434281108aff 0x362607889748223) (w 0xd941868287079d 0x2ed619d8bb4850f 0xfca6bac5311ae9 0x102c23880170036)))) (q (q (q (w 0x7042354da9881e 0x1c16382874a9b57 0x1d2e67f84bb1879 0x92a61ec11b1749) (w 0x170c4bf4305860a 0x11aa6d6cb25130e 0xefc6ba4daf86b6 0x4745a64db18d3e)) (q (w 0x36ce27a8d06969b 0xc126dac68d1271 0x1582182c79b0ebe 0xb446dbc3050fb2) (w 0x173c03784bb0382 0x312e62581469b73 0x36ee43e88d11b61 0x37c6dec68d10e1))) (q (q (w 0x1d746dc88b09b7f 0x7f445e88e11192 0x32a46d8801503f2 0x36ec67584f51b7e) (w 0x37c06a8bb90db6 0xa7c6d88b409b77 0x36ec2ed847b0f0a 0x1a7c06f83bf0aa2)) (q (w 0x118c2a9429f8db6 0x543ae43bf88be 0x193c1a08d75014a 0x15c42ea8cab0d2e) (w 0xe0c3b88ca919d6 0x1a7c36d85310d96 0x2946cd893e814b 0x36f4298880f077e)))))) (q (q (q (q (q (w 0x2ee434f86db053e 0x44406f80d509ea 0x44657880a59b66 0x2212073c00301cd) (w 0x255a14fc5cf0052 0x1a1443143838a2a 0x12ec1688a2c88f7 0x4460888abe8aa7)) (q (w 0x10b42d384ab00b9 0x11f4251801680bb 0x11c41f98ab8885b 0x5c00884a38036) (w 0x123c39084d50957 0x1bcc2938a470ade 0x22162088ab88e43 0x20aa49fc33f1a65))) (q (q (w 0x27443654a2d945e 0x24224e8c35b06ce 0x13aa517c33d066e 0x32246bf4a478a3e) (w 0x169c2ee8b60957f 0x540fc81fd0f0a 0x35d638e814895e3 0x20d641a84bd1301)) (q (w 0x2afe55f864315e1 0x1ae41d806b1311 0x1a02578ca6717b5 0x185a6bfc1fb03fa) (w 0x1a343eb4db1801a 0x35a619d8d689b77 0xf0613982770781 0x13aa6dec3991901)))) (q (q (q (w 0x36fe3638cb70c2e 0x5226e0c5e70d29 0x14c46684d879b0e 0x37c38e8cba99a3) (w 0x179c6014dc386ce 0x7f464188d89b8b 0x37260f387209b8f 0x183c27883f91045)) (q (w 0x354460835b172e 0x372e3ed85271b46 0x19e26e6ccdd0619 0x1a8a6e7c98900de) (w 0x14b45f746a3937e 0x1a2442d4dd18a3e 0x149c65b88849ba7 0x37560f386ea910b))) (q (q (w 0x14e46ebcda91571 0x376e0f3848e9bb3 0x149c6ea8dd91b29 0x32c0844d958d3e) (w 0xdde1bb81889bab 0xf026ecc22d133d 0x12a469e8dbd0aa2 0xa6433d83169bbb)) (q (w 0x18840bf8ca1149e 0x12a45f7417f8bce 0xc5e19d8a268533 0x149c0a9869f1631) (w 0x15ba513cbb918fa 0x13ac69488df07b2 0x2ae258cc527110a 0xc640838b970c2e))))) (q (q (q (q (w 0x377e69488849943 0x1cbc5cb85851571 0x261c2db89808b0b 0x16d44a4472f9a4e) (w 0x33b2693c94f1282 0x216a034c2d300d2 0x21aa6f0c881036a 0x20fa6f1c845036a)) (q (w 0x1a244a44de5820a 0xbd614982f49bcf 0x22d26f4c08b089d 0x17341d94c399872) (w 0x1db428c4deb85a2 0x37b603283d68edb 0x2d625fac06517e9 0xb241e74def80ca))) (q (q (w 0x175c22a4df186d6 0x23c2f884549be7 0x2a1c4054df5880a 0x3c00a81f703f2) (w 0x18143c54a878032 0x316c348478b8c06 0x37de654886698b7 0x37e607080d90e21)) (q (w 0x15fe5ac820d0afd 0x160a6fdc5f11575 0x1142010c0210046 0x23c4ac84051b3a) (w 0x172c49440239996 0x11f42c44d9d926e 0x8a6fec4e10902 0x5a011c96903ee)))) (q (q (q (w 0x114424f8435182e 0x10140478df5148e 0x22042d988869bff 0x216c2dc88529c03) (w 0x7dc0fe8dfa9c07 0x21b45e888909bf7 0x1442264bd191d6 0x376c6ca4e0588aa)) (q (w 0x9aa6cac5270dee 0x41c3f6426b86ce 0x131c26880109c0f 0x382e0d181469c13) (w 0xa7431a88df09e1 0x1bdc1c487230d9e 0x1a3449446358a4e 0x1bb437a89508e47))) (q (q (w 0xd9c0dd8ae69c1b 0x384634489309c1f 0x372c167806d19d9 0x1bcc4d7883b040e) (w 0x1b6431d866099db 0x366c6d946618d3e 0x15dc1254dcb9aca 0x12ec1688be71582)) (q (w 0x15de3fa87af0eb6 0x15dc330879714b5 0x24dc49784bb05a2 0x7040378b250d1a) (w 0x1584589866094b7 0x20fc25d82d10376 0x29645928a5b10c2 0x372c3918b5b0222)))))))) (q (q (q (q (q (q (q (w 0x36fa330c80f1aca 0xd9c2a947238d3e 0x2d046c28c690376 0x14b46ee8b0b156e) (w 0x34f41e185310a3e 0x36cc6e5880f0e46 0x6ec1b38d628e47 0x1b6c3918660901f)) (q (w 0x284c6d946619b66 0x91457947238cc2 0x36cc39186610222 0x223457947239aca) (w 0x19863308db30e46 0x309c6508a270221 0x35943778c7d1772 0x32845dc47238cc2))) (q (q (w 0x149c18c87269427 0x18d41a147278222 0x359408886610e4e 0x47449c43438e46) (w 0xf3c3ca873b028e 0x25441ad82d10366 0x22241a1872d17d6 0x4444318a5900de)) (q (w 0x262433085271aca 0x1c8c34289c91206 0x27440d08a968687 0x1a7c48f80d50ade) (w 0x1c7c5dc8ddf12a2 0x149c4e483431b2a 0x1c8c48189af0cc2 0x33b448f43438d0a)))) (q (q (q (w 0x1c844a881e50e3e 0x240c4d785c91b92 0x348c49c46358d0a 0x1cfc3cc8a7b06b6) (w 0x1a14578471f9b9e 0x240c4a8871f1156 0x1c8c4c4863510c6 0x2afc1a186610d0a)) (q (w 0x1b7c6b284f50686 0x17942d143438cc2 0x12ec3c54635884a 0x2144784661937a) (w 0x24645f4894a8dbf 0x1c9e3228bbc8e3f 0x23b2396cc7907e5 0xf241e783ab05a2))) (q (q (w 0x1a344cb478b8362 0xeac45748f1926e 0x6ec28b86bc9297 0x242419f88eb06de) (w 0x244a35ec337067a 0x21bc49086bd0dca 0x8a41ea46bd866e 0x195c32c849c87ab)) (q (w 0xfc02080470492 0x11e3b2837f103a 0x10412486570565 0x1a340238123007e) (w 0x5bc3b183d50656 0xc5f486b30a22 0x27943c889e10f2e 0x81410087950eb2))))) (q (q (q (q (w 0x299418480db060e 0xfe16883c70f26 0x15c42c5860f17d1 0x7fc01f887f1102) (w 0x28b434983071862 0x1a2c3c989e514ca 0xfe42882d1078e 0xfc020c6e5134d)) (q (w 0x39a01fc6bd027a 0xc40e87b70a22 0x63c3b18768808f 0x1b9443e40ab8156) (w 0x2ac0b781968247 0x2fa43598613008e 0xc090811f0e1e 0xc244f287910e8e))) (q (q (w 0x299418382050402 0x69416883c70f26 0xf540af834a808f 0x48c02380db0656) (w 0xc246188201040a 0x279401f8041060e 0x1e443c989e114ca 0x4f400182d1078e)) (q (w 0xcaa01fc6bd10a2 0x1f941ea87010242 0x11e40b7861b0ec6 0x36c0718be90d66) (w 0x81c135879113c2 0x30c40d28ae70402 0x1e4c4f281a515d2 0x1b8c4d1404184d6)))) (q (q (q (w 0x23e201fc03f0dca 0xfe19f803f0dca 0x227c023c54f0741 0x1a4c01f8cfd0756) (w 0xfc372892c807f 0x24dc5a1878a807f 0x24ec44a85170dc6 0x2d12055c85110e2)) (q (w 0x220206dc8510376 0x279434586b903e2 0x1e2c573879303fe 0x36c43383ab0362) (w 0x2ba206dc851067e 0x219c1d581b1186e 0x2242071c50b0a2e 0x36c168886d1296))) (q (q (w 0x36e428833f01c6 0x22a444383ab0081 0xc06d80419202 0x2f2206dc851067e) (w 0x18ec4c5811f8b9e 0x1a2c4dd8cab0266 0xb444e787970fea 0x222c59888ad16ea)) (q (w 0x2ac42880db120a 0xfc19f86930d7a 0x486168880e81b7 0x24144d8888b1662) (w 0x32d44a588a08247 0x18444f286b882bf 0x5be5e888fb0f26 0x5bc65a815f10fd)))))) (q (q (q (q (q (w 0x36c091804101c6 0xcfc0558851066e 0x1b8c01f86bd0006 0x10628b8a48807f) (w 0x2ae30885c30cbd 0xdcc5bc820b1569 0x38e2e1858281b7 0x2b02091c6851285)) (q (w 0x44c388415f989e 0x5120b7c45d021a 0xe34367418f8216 0x4245dc41978c52) (w 0x123c23841f19386 0x149c1c781e111be 0x1bdc00c8ab903e2 0x2d9c152824a83e3))) (q (q (w 0x2062102c20700de 0xf743c742b397aa 0x446348b0507e6 0x128a1a5c0170036) (w 0xdfe26b84cb002e 0xdfc3908d2909c9 0x149c66d848f0a6e 0x12aa1bfc1e70dee)) (q (w 0xdfc29d85371716 0x4d21bfc6f703ce 0x1bc3a7438d8016 0x1934215859e893b) (w 0x12ae1ba89fe8947 0x7e0a3801f0285 0x704164836d01a1 0x132e34f86cc81a3)))) (q (q (q (w 0x13962b885d50b3d 0xbda288ca2f123d 0x1dea13ec27704fa 0x1eca17bc49900b6) (w 0x12345c045839642 0x167e34387d6891b 0x2aa2309c5d50b19 0x18fc32e4629897a)) (q (w 0x195e1b483088c7f 0x168a32cc0ad11ed 0x233421281f903fa 0x152c2a28ab68d73) (w 0x1134686872c8d7b 0x309a366c42501ca 0x179c49247018df2 0x1cb634587e68e43))) (q (q (w 0xcfc003874f8fae 0x54007801903fa 0x7ec13a8d488ec7 0x8ea3b4c28103ee) (w 0x22c42fc808f0c6a 0x17843a7477b996a 0x5400780191436 0x1ece3718a408f17)) (q (w 0x1fec3d9877b11c1 0x1d8c55987690f72 0x7e40fb878b11d2 0x3c00c87bd03fa) (w 0x22417c4763802a 0x5413a82610476 0x8ee13d81f903ee 0x1fe4468879b1add))))) (q (q (q (q (w 0xda416a84bf0a7a 0x27e40ad44bf8b82 0xf1c1e783ab0342 0xb0432f87f90f36) (w 0x12fc4058a870112 0x1f5c27a85c10c22 0xda400c8015001e 0x12fc6ac88d4897f)) (q (w 0x23545ca872c897f 0x12fc3da877b996a 0x6400a800f0fae 0x371a25fc96511d2) (w 0x1f5c25f87c90d16 0x12fe00c8015001e 0x5400780190ef5 0xeac2a7888e8ef7))) (q (q (w 0x234425d871b0f17 0x18442da83690a7a 0xb0416a8a868f67 0x8ec2f788d490df) (w 0x22c443785930f66 0x23a414888e10ef6 0x25943b487fb0fae 0x643de87630f76)) (q (w 0x168211dc015001e 0x22c411d88d90bc6 0x18ec14888e10ef6 0x1f5c47487fb097e) (w 0x7f40fc89650ed2 0x3c3b187bb0f7a 0x311a11dc019002a 0x1aac65a88d50baa)))) (q (q (q (w 0x23840fe81f704ea 0x12fe34f8d7e8523 0x371c148876391d2 0xcfc3da87bd11b2) (w 0x5411d83370ff6 0x1f5c3458019001e 0x8ee00a800f0032 0x7dc0fd83371711)) (q (w 0x5434587d68ed3 0x371c3bdc019001e 0x1a2446647b391ca 0xf1a3ddc8e50476) (w 0x1eec42243c786d2 0x21be16887b48f77 0x13de20b84bb09ed 0x1d7419f85e314ed))) (q (q (w 0x223e0fe81f9002a 0x287439185d51435 0x223c3da829111d2 0x1fec3d987bb11b2) (w 0x239411d88cd0ed2 0x3c00c87bd108a 0x3c2cf423b802a 0x99a391c019002a)) (q (w 0x99e0fe81f9002a 0x162a3b4c1b108d5 0x8ea3d9c1fd03ee 0x33bc208423b8e46) (w 0x223e1d58ae88f77 0x7f40fb85e91575 0x26f63ba8d2e924b 0x23544e8c5ed1575))))))) (q (q (q (q (q (q (w 0x22d4197813893ff 0x22d41c48c388273 0x7f40fb8b84944f 0x29de6888bc894b7) (w 0x18de2c58a5b0c6d 0xf0c11d81c10e95 0x64007897514b7 0x21bc6b34a87802a)) (q (w 0x540078019066a 0xe7a437c3c30476 0x21bc61c8321020a 0x1f643cd8449116a) (w 0xa040fb81fb04ea 0x296c47283c30476 0x1582140c4bf11d2 0x8ec0e082810976))) (q (q (w 0x1b4434a42818786 0xe7e0fe81fb193a 0x1ed414880ad1169 0x3c00c85e30baa) (w 0x1d8c1e1823b002a 0x13d446c8655073e 0x46c0744291950e 0x5cc6dc829f018e)) (q (w 0xf3c0a4814715d6 0x15dc3cb873d0fa6 0x1ed43dc806f05a2 0x99c3ae85a90baa) (w 0x6446c8291119a 0x7f40fc8015001e 0x8ec0e084371186 0x31e3448a870786)))) (q (q (q (w 0x31c3e5878b0fad 0xa0400a8019001e 0x7dc13a8636818f 0xdd447940e983fa) (w 0x4fc5d184f08237 0x1dec3f3413f81aa 0x184446a80e90baa 0x15643e789e50d6a)) (q (w 0x30e4474835b0a2e 0x22d41988a27171a 0x5400780190caa 0x239406388bd0976) (w 0x175439641738e46 0x3c00c865501d2 0x29f43964281802a 0x3c00c8b1d0826))) (q (q (w 0x22c2148c1f9002a 0xa0437882911ad2 0x12ec2ac87d10e2e 0x239431280c7117a) (w 0x282c14042918e46 0x239431280c7117a 0x2f9a140c50b0e46 0x3541fc83090b06)) (q (w 0x1ed4276806f09d6 0x3c32a80e90bde 0x1c8c47280150032 0x13b214fc50b02e6) (w 0xd6c14f838f0212 0x31c45e850b0502 0x5cc1818019001e 0x2362140c291027a))))) (q (q (q (q (w 0x21143bd833d172a 0x16d41cf88d88523 0x22f414882810b52 0xa0639188e5018e) (w 0x1ed440c858307a5 0xfe406a8c430676 0x643dc84eb09da 0x13ba148c015001e)) (q (w 0x14b429884110212 0x1f3c4f28b6911d2 0x4f4148850b0ab2 0x31c45e84bb086e) (w 0x5cc181872311ca 0x6414087b90b82 0x21120b9c015001e 0x1c8c47281730eaa))) (q (q (w 0xc8a063c0c7117a 0x1a720b9c8b5189a 0xcf446c85e10dce 0xa06422823b0ef6) (w 0x1aba148c20711b9 0x2b242c7429f8a1a 0x160e34187e6873f 0x64007859f12e9)) (q (w 0x9405c4625802a 0x1fe43a0872b0292 0x202c26081bf0cc6 0x35b402f808d0582) (w 0x6419d85f904ca 0x7e40fb8015001e 0x9631280c71192 0x22d4435838719c9)))) (q (q (q (w 0x7ec06a80e101ba 0x145c1ad86b48173 0x7dc0fd8bcd063a 0x18de2f680e8863b) (w 0x47446c80070f95 0x1ce40a287d70d16 0x18dc3dc81fd1b46 0x31c46486250d56)) (q (w 0x5400787b50caa 0x1d045fa40078032 0xc745e68817036a 0x2e400388b50662) (w 0x6401287b500ca 0x1e3128015001e 0xb445f1819105b1 0x7dc0fd80650412))) (q (q (w 0x232435586370f72 0x3c00c8655018e 0x9631281c1002a 0x9946b6808d05f1) (w 0x22c42fc83350173 0x9d432a80250323 0x232413d81f903ee 0x643de8625018e)) (q (w 0x1ac2012c015001e 0x3841b4820d0b36 0x1c3de80250ff6 0x195435586370f72) (w 0x232400a800f0032 0x27fa003c625018e 0x31c46481fd03ee 0x2c8446b40258c4a)))))) (q (q (q (q (q (w 0x8607080210fc6 0x522132ca6511ad 0x9413287390042 0x3c00c87bd0382) (w 0x3202012c0e1002a 0x845ac8de3071e 0x19542ba82650e72 0x23a409e862504ea)) (q (w 0x27fc01280e1000e 0x31c46481fd03ee 0x7dc4e840218c4a 0x189406388c903fa) (w 0x22c42fc8a06804b 0x286c31242f9815a 0xa43ed857c863b 0xb4415482d90eae))) (q (q (w 0x17e43da80650412 0x1ee431280c71192 0x540078019004a 0x1c474831d0382) (w 0xa61988a26804b 0x8445a8025117a 0x1e312800711d2 0x2f82010c3030051)) (q (w 0x7c39f8c0f0f32 0x7dc6a74025823a 0x943eb402983fa 0x183c01482f905a2) (w 0x70406388c9000e 0x6431280210f7a 0x840c88015001e 0x7e40fb82750caa)))) (q (q (q (w 0x189406388c904f6 0x8430888e88043 0x3c00c80290f72 0x189406388c9002a) (w 0x1ee2010c0070c1e 0x195447486370c22 0x232400a800f0032 0x2e2012c625018e)) (q (w 0x9ec0fc81f704ea 0x64635c88d88173 0x1de43ef873f0afd 0x1ef40e088d70eee) (w 0x38400a800f0032 0x82437883168413 0x8b408e81908413 0x1d6c39f8247028a))) (q (q (w 0x38446b87770ef2 0x643eb8065041a 0x91a0c8c015001e 0x1f5c11688d71562) (w 0x1940c885e10fce 0x1ee410682090f6a 0x1fec07080250052 0x64003860f0042)) (q (w 0x31c4648015001e 0x33ac46c40078c4a 0x31c46486e70d16 0x3c00c87d70c4a) (w 0x2d441314021802a 0x1d9416087410002 0x2bec1d483a5102e 0x7dc60386b101b6))))) (q (q (q (q (w 0x1fec46d88c303f2 0x22c42fc80b9066a 0x94474800717c6 0x232431286370f72) (w 0x7043eb8655018e 0x5400780210f7a 0xdbc0b940078032 0x23a4003835b06d2)) (q (w 0x843de81f703f6 0x1e00a800f0032 0x31c46485e10639 0x12fc00340218c4a) (w 0x31c46486250502 0x236434686b8800f 0x1f5c6fd87b90b56 0x31c46480070b52))) (q (q (w 0x9600c800f002a 0x236446a802101d1 0x943da85b70b86 0x195400a800f0032) (w 0x1a52003c0070b52 0x14a427940218dfa 0x1a3429e87ca804b 0x3c00388d10fae)) (q (w 0x33f2003c019002a 0x14a460c40298baa 0x1c1fa84fa8173 0x6c468489f9018f) (w 0x11b429e8bef0382 0x13d4003846108ce 0x3a609a84fa81b7 0x113a0b9c5f91435)))) (q (q (q (w 0xd9c3fd41919a76 0x7ee68f8b9d003a 0xfcc0fd854f01d1 0x1c06d83c907ea) (w 0x18d4128845081d3 0x1ed43f3823f1576 0x17342d985bf1b0a 0xfdc3488cff0b52)) (q (w 0x119c1fa83f308da 0x4d20fdc00708c2 0x13bc0a682098a9e 0x231436d869909f6) (w 0x3a43ca880103f6 0x119c1fa83f308da 0x39a074c00708c2 0x10c0138a51115e))) (q (q (w 0xcac183813d15d2 0x29944f087d7026a 0x1e443a381990f26 0x42c44c83690792) (w 0x153c5ce8134804f 0x1c1fa83f309f6 0x13ec2a780268087 0x36c1fa80430ff6)) (q (w 0x3a43df853d17de 0x1c230846d08ce 0xeac2a78898804f 0x822013c7d7004e) (w 0x1c1fa84fb027a 0x10c6748d088087 0x119c01384570dce 0x10e003846108da))))))))) (q (q (q (q (q (q (q (q (w 0x13046c28de91015 0xfcc23684ad0976 0x1c230846707ea 0x13cc07c81da81b7) (w 0x15642b0850b034e 0xfcc0fd88071432 0x10c4ba854f1132 0x119c29e8bef01b6)) (q (w 0x36e003846d08c2 0x28640a3805f0321 0x2024403810b0e82 0xfd41f981fb018e) (w 0x22640d5874b1b0a 0x25d406d87ed0a9e 0x11b429e8bef0086 0x10e003846108ce))) (q (q (w 0x31e26082d30cc5 0x11b40218dbb0f0d 0x10e003846108ce 0x2da206dc5ef1341) (w 0x24fc08840e793ca 0x51c13c814881d3 0x7ee35286808323 0x8262268c6b1341)) (q (w 0x91e37f84df1ab5 0x10a131c0fd09dd 0x6c13acc690022 0x2ff213cc4cf1542) (w 0x6cc13dc6b5141e 0xec277428186de 0xaa6192803b99de 0x2e720e1c1c316f9)))) (q (q (q (w 0x2cf412542d98f76 0xbe628985628497 0x1bc6254317896a 0x10ae2158726863b) (w 0x12d634d85f30551 0x12fe06f83751525 0x137e0e083691b0d 0x2b9a2bec9e715d5)) (q (w 0x173c53b457f86d2 0x33c465845bf85a2 0x12946d446258c22 0x51a31ac4fb09fe) (w 0x317231bc063008a 0x2cf45b346a59b06 0x148400846b980de 0x6d46d247278a5e))) (q (q (w 0x1cb62928d5c8e57 0x1cfe06f83750619 0x62a3adc36307a9 0xf3a1cdc1850736) (w 0x258a0dbc36f036e 0x1bdc58c475d840e 0x184e2b886128ec7 0x98a3bcc5471b51)) (q (w 0x19b422a478b880e 0x1eee29084ec8f73 0x92399c5e70e65 0x3cc276402581f2) (w 0x15c421d84e48fa3 0xdc06683f48877 0x2146f98434806f 0x31fc4d347e78016))))) (q (q (q (q (w 0x15b401747ed92ca 0x26ea017ccb709de 0xec5c4480b8d16 0x5741f9844b019e) (w 0x2e742b681571926 0x33da017c02f09da 0x11a429a403b835a 0x107c00841ad88be)) (q (w 0x11fc55b43dd87ba 0x13b2225c4ff0942 0x15b628585171486 0x4f463f868d154d) (w 0x1a2c483486b9222 0x313c01d486f922e 0x14f4435403b8e62 0x4bc09487fa90d7))) (q (q (w 0x22c632685a49133 0x276245ec47f08a9 0x144462148c38a96 0xd0a288c68f1212) (w 0x245c07488c999d6 0x248436d85750d12 0x24546828b7a81d3 0x3a649086db01d2)) (q (w 0x36a455b852d09d5 0x248436d84a90a8a 0xf34307815e91b3 0x366425d81b1147a) (w 0x153c68f89131126 0x2424168834110d6 0x243c46c83a30486 0x17bc2f6891d11d6)))) (q (q (q (w 0x16a445a85e70baa 0x248436d86990d2a 0x147c2a58ab682bf 0xe6418786cb11b3) (w 0x1a7c2a78d1f0782 0xc0246dc9210db6 0xd4c1e08cdf0262 0x147c3408dbd156e)) (q (w 0x36fc2b985310a5a 0xd040b985f50bc6 0x1b6c34c86950d3e 0x4c646d815f1242) (w 0xf443b8830f11b1 0x1a6445a813112be 0x36fa098c9210db6 0x151455b8c170a5a))) (q (q (w 0x1a7c0af81310952 0x2442098c9210db6 0x4d2074c13101d2 0x2f7c55441318a9a) (w 0x2c084415f863a 0x32dc30b823082e7 0x1bc4298835389d6 0x21ac11e834087a3)) (q (w 0x23ac2f1886e8ee3 0x343a3b8c6950ee2 0x33ac6c8486b8bea 0x236e2f38cfc91b3) (w 0x247a288c3c30a21 0x14146bc48dd9886 0x3272282c91f11ba 0x19c435e48dd973e)))))) (q (q (q (q (q (w 0x22d43218a830bb6 0x247c2828d910dce 0x24566bc8c42916b 0x310a45ac91f116a) (w 0x247a490c8eb0676 0x1b9c46c45118a22 0x6ac08a831d121e 0x14f448985111092)) (q (w 0x243a288c91f0a0a 0x1b9c28884bb11b2 0x14f448988b5123a 0x247c48a891f0a0a) (w 0x247c49085051442 0x144637d8dc08a0b 0x22d62e782cb0cc5 0x7ea46cc16d1485))) (q (q (w 0x33c34040cd819a 0x13b427785010c6a 0x2532067c571019a 0x24566d486358c46) (w 0x112e212844b0899 0x241a15ec2bd0ac5 0x226427d49218d0e 0x1fee3fd8109085e)) (q (w 0x226603380631039 0x10c249fcc5b0ac5 0xf4a17bc49905ee 0x6460378c3d0322) (w 0x12a21e9c6111581 0x113a24cc6e10486 0x248448f496380f2 0x10ae2e9842a93a3)))) (q (q (q (w 0x34fa4fcc6dd14cd 0x1a8a4ffc5710bb2 0x4bc27d46a38dea 0x282e07e8b92940f) (w 0x21ba510c05109f5 0x3b407c80fd0ff6 0x1cb23fdc6bd19de 0x4c0b9486f8dfe)) (q (w 0x289e0df8d1682e7 0xb7c173838b163d 0xb9e490850485bf 0x255a490c00d13e5) (w 0x2c8c2b082af092e 0x1d1c4f087d9101a 0xdb41b087370e82 0x143406a80051976))) (q (q (w 0x1a1c48f80e909da 0x11cc28589191216 0x14f448981c10d7a 0xeac3fd8849022a) (w 0x24242a78893120e 0x12bc2b042e785ce 0x31fc3728770892f 0x241419f88648e6f)) (q (w 0x168c22286128ee3 0x15c42f6825704b6 0xd3414982b68b47 0xade2e886908527) (w 0x244442a80df10f5 0x244623d8854869b 0x247e08681131aa9 0x1d041e781470592))))) (q (q (q (q (w 0xadc23588090f36 0x207251ec5d10352 0xc8a521c10d0226 0x2d8c1f94a5181e6) (w 0x10c3e44a5b8b1a 0x87652d821d0f93 0x2ff2003c00711c1 0x1a144e448e196be)) (q (w 0x1b5e36b85a694b7 0x5a533c68512f5 0x16220fdc64d03f6 0x2fc0f74a7d9b52) (w 0x13ac2908172950f 0x344c3094a9389de 0x17542b88da914fa 0x12361b4848c9563))) (q (q (w 0x6da55ac0f31c0d 0x1f9c10f4ab7859e 0x100426884548fcf 0x10ee2ea843a957f) (w 0x2852391c72312bd 0x11d42ae85610a1a 0x146c29288c488eb 0x1e163c28006942b)) (q (w 0x3742492c925000d 0x17646654ac98a4e 0xde0fb803695cf 0x16120fbc0ff1569) (w 0x17c401145858dde 0x11c41a540239bfe 0x7e60fc86cc8697 0x1d7216cc0ff05b1)))) (q (q (q (w 0x77416f46cd8b62 0x45e0d5811685bf 0xe7221cc5cb0871 0x17242bb439d9b32) (w 0x28f60378a3c8aef 0x31405e82b90169 0x262c2dc89ba8573 0x26ec2d689b0956b)) (q (w 0x24a42dc89308b5b 0x272c2d989ba8b73 0x180e301871e8b67 0x241231ac4030c69) (w 0x24122e3c9b10b8e 0x2eaa38fc98b0ba2 0x1a144e64af184e6 0x28c315849095e7))) (q (q (w 0x160630885808147 0x18ae094812f0fed 0x2bee207810709dd 0x2c16487833718fd) (w 0x13b2379c6f3172d 0x12745ee4b0b81e2 0x34f4074449d8382 0x2c6612b84529627)) (q (w 0x2d522f9c5f31a1d 0x17245c84b1f8a7a 0x2cf61688a2c964b 0x32ba58fcb1f1275) (w 0x2d8412c4b418a36 0x10c62188c5c9687 0x56a042c08510bd 0x20f40e680fb024e))))))) (q (q (q (q (q (q (w 0x2cc4580805f00da 0x217e19b83031626 0x2376371864311b9 0x13da580c5f51511) (w 0xf7c60581590216 0x2c044e58a4d1316 0x34cc4a989bb0376 0x222c58f89a7049a)) (q (w 0x2c0657984f78666 0x2ce41a88af10509 0x1c4e17e871314a6 0xf0c4e68a251a79) (w 0x1c43df4b398d0a 0x1a9451a407180fa 0x2dcc4cd84250ae2 0x171c38f85bb1376))) (q (q (w 0x1efa03ec9050b52 0x1a422ddc12f0252 0xd6c25a89cd00fa 0x272c3c887fd139e) (w 0x28fc19582d113c2 0x2c0448281a50756 0x2e5416c44b582da 0x26ec57982d995ea)) (q (w 0x22b408584b5045a 0x266c5808905024e 0x49e49d816d0b76 0x266c093833715e5) (w 0x1a1c4e641278b76 0x283225ac93b066e 0x2c7c4d345c78a36 0xa542dd8b748ffb)))) (q (q (q (w 0xa5607f815702ba 0xa52579c3ab0ed1 0x1a2c49d4295896a 0x2d1651a84b59376) (w 0x56466787c10109 0x2d144cd408581fe 0x2fe25a2c93b0d1a 0xadc4038a0d1432)) (q (w 0x6843fe8337139a 0x24145a2898b052a 0x1c4304883c96a3 0xd6c4048a530f36) (w 0x1ff438f8af30d22 0x1c4a38fc3ab120a 0x1c4e3e88a5302f6 0x283434d817b0551))) (q (q (w 0x2734389807103de 0x155447483c30e3e 0x22b45a282950ffa 0x1c607f8b5102b2) (w 0x15540ec88bf1419 0x76607f82950ffa 0x1c60ec807112a5 0xccc1ef8c0b02b1)) (q (w 0x1c449d41d981fe 0x22fa038cb4503b2 0x2e74097834702f6 0x1ff42aa80ff141a) (w 0x76614a8071029e 0x8b441e82cf147d 0xb6444589bb03ae 0x27340ec813b024e))))) (q (q (q (q (w 0x3fc4a983ab0d0e 0x53c08588ad0342 0x241449d829500e2 0x172449f89cc824f) (w 0x262c5838d3d1362 0x142c2038039081e 0x266c5068b9d0b76 0x241409381e31672)) (q (w 0xa5403881a10ffa 0x103c5d88dae824f 0x4bc2dd8407068e 0x6845aa80ff173a) (w 0xeac14a8071029e 0x1554093824d12a6 0x4ee49d88ad0ffa 0x29344c58b071919))) (q (q (w 0x26ec4cd84f703ae 0x4ec4e68d3303b2 0x1c4085814f024e 0xa540d087fd01fe) (w 0x49e14a819b00e3 0x26ec116841710bd 0x1a144e68a0b05b2 0x1ff40ac80851316)) (q (w 0x24140e78953024e 0x1c40e280ff1602 0x2fdc4ab4085852a 0xea461f84b90966) (w 0x201c3cd8a190c12 0x1a441b5835f1012 0xcdc4e6807d0766 0x1ff44bb89c5010a)))) (q (q (q (w 0x2414167888b0342 0x254c0e280ff1602 0x1c40e6883d039e 0x186203ec93b052a) (w 0x71403e899b0a8e 0x155407f829500e2 0x7fc35b40718ffa 0x184418f832106b6)) (q (w 0x2160378b0880fb 0x49e0a18ded0291 0x6da09dcbf105f1 0x1fec424419b85aa) (w 0x766214879c836f 0x2fc20f7c5e11959 0x13ca126c611053e 0x1b942b74295881a))) (q (q (w 0x178c67e42cf89ae 0x1a3c282873685ab 0x13ac2258d9085f3 0x241c35e85f90802) (w 0x241c6998d9087bf 0xabc06487c6881b 0x110c65d801f0c6e 0x2c8c1ff880d032a)) (q (w 0x247444983ab022a 0x1d043a48d430a9e 0x15743ec879b0f02 0x103419f88490382) (w 0x2424074890b1232 0x243c173868f0a0a 0x241c17c891307be 0x245c6a881b68193)))))) (q (q (q (q (q (w 0xf34168891d185a 0x33d43ec879b0f02 0x6c406488eb05ce 0x24241d582f91226) (w 0x153c449868f0a0a 0x122405e40c9920e 0x3260648a6a81d3 0x1060dd836f0081)) (q (w 0x6ec1b785171aa5 0xa7424087e6836f 0x184c65189a10412 0xbde6cb82f685cf) (w 0x32e2175c09d05d5 0x22d217cc4bb0a2e 0x4646a543df8c2a 0x32606489d0881b))) (q (q (w 0x32220bc47107b9 0xe2406444439356 0x14dc29d80168713 0x15c42e98c9a8897) (w 0xe2c16f80b088e3 0xb7e2a8823e8163 0x8fa259c09f0a92 0x3c40c2852f0a92)) (q (w 0x59425981c70166 0x11fc250823e8973 0x61414984ff0182 0x12e407888d50306) (w 0x60e0b284b3038e 0xa4e0e08ae317b9 0xb7a25cc68d131d 0x32c0c2852f09fe)))) (q (q (q (w 0x32e0b284b3038e 0x2cc27f852f047d 0x2ce0e38165033e 0x32c05980f10309) (w 0x60c0b284b3038e 0x32e2a58c088167 0x2ee44e180ed0f91 0x60e0978c5482cb)) (q (w 0x1f220cfcd3d0191 0x24da075cc9901d6 0x33ac4db41c78d16 0xb7e4c386e7038e) (w 0x1aba259c10313f5 0x190c21d44f78b36 0x151e5a389288a0b 0xc6c16f86fb184e))) (q (q (w 0x1cfa16fc2df0df6 0xd8c184459b937a 0xb7c34389c88b77 0x10944b187c88c13) (w 0x1494522461581ca 0x113235bc0ff0d5f 0xd1c27746bd8846 0x1c8c57b83588e27)) (q (w 0x151430c4359850a 0x1c8e30489368e3f 0x49239bc48b0c71 0x10843c741258d0a) (w 0x18e613986388f1f 0xdda3cec6831301 0x14241ab84f11b62 0x1c443241898312))))) (q (q (q (q (w 0x15c4606861286af 0x15c441045098baa 0x1f9e68287c78baa 0x2b1a284c21f0a11) (w 0x1fee5ca8969080a 0x1a9621786a518a9 0x21261e38a0f17d1 0x2f9a0c0c0e10301)) (q (w 0x18ec25d85cf056a 0xad62ea8571193a 0x328a42fcabd0035 0x19444c2840f0916) (w 0x822328c5d50ae2 0x8262b884250812 0xad63d787f50569 0x44608886ef1319))) (q (q (w 0x32ca204c77517d1 0x70452446a98d52 0x1b9c5da47af86d2 0x9943d58be69127) (w 0x170403383fd01c2 0xfe45bb87ce84cb 0x1ebc28584eb0ac2 0x70449d83fd8c22)) (q (w 0xcd406488931246 0x178c544884b1a66 0x12ec3f3892f0b82 0x2c5a3d7c92d126e) (w 0x286c3d748d58e82 0x297443847af8bc6 0x2092474c0d501be 0x12b42608453011a)))) (q (q (q (w 0x151467c8aee91d7 0x34cc632854b04ae 0x2252483c5e30d2a 0x10b406a8549022e) (w 0x1694229845109da 0x2c2c021823700f6 0x142c28b88711982 0x1df203dc8eb1556)) (q (w 0x118c06a8d73169a 0xc3410683d6822f 0x37c3a08b210286 0x2aac438881717e2) (w 0x13b428585211656 0x24cc00184fd022e 0xda449786110382 0x100445e84ea822f))) (q (q (w 0x325a08bc11715de 0x23427588250a16 0x18440e08117088a 0x1ec2108369125e) (w 0x18441b489071256 0x1ebc4948a091276 0x212c19a81c10192 0x178c4968a891a66)) (q (w 0x248c49b87e7125e 0x10a03dc2d51126 0x24b42948b0b196e 0x1d3401e8049163a) (w 0x2d9c39f891b10e2 0x1f843af8b2115fa 0x324103857b0fc6 0x1bc30885c31266)))))))) (q (q (q (q (q (q (q (w 0x2a145c7404991da 0x30ec279835b07f2 0x21c444a81cb020a 0x1e6c3a0859d0cf2) (w 0x10dc49786110b86 0x23647682d100de 0x4145e1819d10e1 0x15e41fc84f301aa)) (q (w 0x1aac2e1808d0fc6 0x23b4168892f0c22 0x23429e892a811b 0x14a41408870811b) (w 0x1844476808d0a16 0x1c5c0c8408d925e 0x15dc560873d0fe6 0x2b40e084bb0082))) (q (q (w 0xc0c03786110b86 0x45c046892c822f 0xc02483311246 0x1672024c8ed125e) (w 0x2f0c4388b8f141e 0x1ec2c980488323 0x10a024c7e7126e 0x2da20ceccc11616)) (q (w 0x170c0ce850b1006 0x1f9c497861111da 0x2c8406c88188397 0x208c47f87e3103a) (w 0x12b403283f90cc6 0x1d40ec874d08a2 0x1fc40e5803d0852 0xa4441288710eae)))) (q (q (q (w 0x23cc5e9837506c6 0x24cc0018593040e 0x24bc30888ed0b86 0x38a106c5e10fce) (w 0x12b41fc8ac113b6 0x209403a81d908a2 0x38e21485c317a6 0x331c276852115dd)) (q (w 0x72a1ebca9d0cfe 0xf5c19181ff01c6 0x2f8c1ad8bc3020a 0x3246bc89230382) (w 0x1aac03d88ed041a 0x1f9c49789370c22 0x38e02489290bc2 0xd0416880b90321))) (q (q (w 0x38c49686fd1246 0x1aac024892919d6 0x23b449b87e7125e 0x24ea024c13d00f6) (w 0x284a071c049143a 0x646056892d0dde 0xf44496872b10e1 0x3241a0876311d2)) (q (w 0x24a41a1806f0322 0x24bc03d88ed01c6 0x12449d813d0fce 0x24ec50e83428093) (w 0x23b449b8923196a 0x38e3f3892f00f6 0x54422884070085 0x28d421280e5025e))))) (q (q (q (q (w 0x286c49d41918bc2 0x594407892c8397 0x347c43882d118aa 0x24dc4918cb51276) (w 0x152c5304165925e 0x339c277820d8a3e 0x6440b2814d09da 0x32d449d80e31256)) (q (w 0x212c553833d1246 0x24dc3f3892f0092 0x15ba024c07b11da 0x54463b40e389ae) (w 0x248a0a8c42509f6 0x2594621893b07a6 0x157c3e987f50b86 0x32dc0ae850b0342))) (q (q (w 0x4a43eb8a0b01fa 0x23b43f3892f025e 0x24dc49684bb00f6 0x5960248af51252) (w 0x64622d80ed0fad 0x31540c88ae104c5 0x1240b28af50fce 0x5740e6882482cb)) (q (w 0xfe45058d1d1022 0x64649484ef08b6 0x292c65a8c431245 0xd0c49d86110322) (w 0x1f9c49781651256 0x2bd449b807b11da 0x45c06441658092 0x24bc0018923196a)))) (q (q (q (w 0x24ec0c8cc4311da 0x2b3a131c9290686 0x24a219ec6110976 0x24b40b2884b0322) (w 0x1ec49b804915ea 0x23a40a441918fce 0x2b42bb80c90e7a 0x24ec37889230382)) (q (w 0x24bc34c82630322 0x23b403789370fce 0x24a40b2884b00f6 0x596496804915ea) (w 0x184428b81b513d5 0x2bd404689288323 0x1bf44918cb50192 0x1ec47689370d32))) (q (q (w 0x1240b28c7d1276 0xba046c7e7125e 0x324046884b1496 0x24ec37e8923196a) (w 0x59463e86990d36 0x24bc49b88ed0092 0xbe03d80070fce 0x33f2024c36d0ed5)) (q (w 0x104436407b8bc2 0x57e037815e811b 0x2b406441658976 0x81c5a7814484c7) (w 0x6221b6c06f028b 0x334411888d30542 0xd34378838f0a62 0x8c606a89431336)))))) (q (q (q (q (q (w 0x266a0e2c1c510f5 0x6da150c943196a 0x25fc43f82d10976 0x145c14041b7928e) (w 0x21e443a8116869b 0x20fa08bc611069a 0x45c429834d8082 0x21340c8887287a3)) (q (w 0x2b6a0c8c1b707a2 0x6de0ec87f7080e 0x95411c86390ce5 0xf46613802e84ab) (w 0xf421e9c727196d 0x2aa017c02f0dc6 0xbf452843d185a2 0x13cc083834087af))) (q (q (w 0x48406444459a8a 0x15e6346802e8aef 0x29d22cec6fb184d 0x18e6103881919ba) (w 0x322339ca8b0d69 0xda454640398072 0xdbc03788e08cf3 0xf044ca47178366)) (q (w 0xf4c22d472b85e2 0x4439382948e7f 0x145c1b782928e9b 0x169421684528527) (w 0x15e442a442d88a2 0x279455284ec8eaf 0xf24574879301aa 0x21041d583690362)))) (q (q (q (w 0x1dc442a802f0a9e 0x3242f1833f1436 0x8f43478a37066a 0x33f442b47718af2) (w 0x34cc2f1833f0ee2 0x10fe5bc843e8ee3 0x860108b5710ad 0x1ebe4308cfb1345)) (q (w 0x9f43f0c16b030d 0x15bc68482cf0906 0x14a45858543091e 0xd6c1ba83e7107e) (w 0x2f54415427d8dfa 0x1f823f3c2070c22 0x342413e8483076e 0x150c247856f0a72))) (q (q (w 0xdd441f85291616 0x1dc442387e706b6 0x1bf434c83310192 0x120e1ba88b684fb) (w 0x7844168bb3107e 0xcc4064827d03d2 0x33ec42388590d32 0x176c2d487710dfa)) (q (w 0x215a0f4c5e10baa 0x176c3d781e90eaa 0x1d8c63e41e98042 0x215c64580210baa) (w 0x860f487fd111a 0x31f46828ca10681 0x7a63778c8b1772 0x18440d08af917f9))))) (q (q (q (q (w 0xeac420427d90c2 0x15bc25685430e36 0x41441f836f04fa 0x170c30882d1005e) (w 0x218442c8cb50192 0x13b43b888470e02 0x14942a08d0884fb 0xa4372827d0a36)) (q (w 0x1dc442681e910ca 0x21ca13ec02110ae 0x34f401280c90906 0x2814169806d0ffa) (w 0x135c2408941104e 0x1b942b284cf08fa 0x34b447789470b86 0x253c3728d0508ae))) (q (q (w 0x120c3fe4025985a 0x1b469e83430192 0xb4c4a385c31282 0x14f44a18ceb11de) (w 0x940f280bb104e 0x34146168539129e 0x1cc2012c6e50a82 0xd0a05dc19b189e)) (q (w 0x227465a87fd1916 0x150c45088911152 0xeac69e80c90a7a 0x1b946168d05004a) (w 0xd0c4c64025805e 0x32d43fe854f19d6 0x34f44d1899d0192 0x227c47c8c2d1a0a)))) (q (q (q (w 0xbc4a283ab0337 0x1dc4010827d004a 0x23cc3e3899c83cb 0x1ff447c894506d2) (w 0x120637189a30db6 0x3ae3fb82fd01d5 0x7440e680bb1061 0xbec5a141cd913e)) (q (w 0xb411381010cfe 0x57412480eb025a 0x3dc3af8c9302ae 0x2ec398887d0ff2) (w 0x23e44d182d100da 0x3aa016c97d133a 0xb441880fb191e 0x26744be81cd005b))) (q (q (w 0x2a7c5ca8af50b52 0x268c24080c9066e 0x79436d86e30ffa 0x944a283ab113e) (w 0x8411d8771005e 0x170c016402584fa 0x268c4ce8cb50192 0x3ec16c402d91f2)) (q (w 0xb444f803b1062 0x32d40648af512fa 0x25943fe8b95133a 0xb647c8c2d1346) (w 0x75c43e836f15ad 0xf3401d87931062 0x25f401681a1039a 0x26743fe861115ea))))))) (q (q (q (q (q (w 0x268c1688b9512ca 0x20aa016c8f9185a 0x1b60d28367078a 0x320429183c10531) (w 0x2cf41ad86cb061e 0xb440c6806d10fa 0x32d43fe86db0d3e 0x66c4a289a3133a)) (q (w 0x267465a87fd0db6 0x32447c8c2d1346 0x1b64a2802d066e 0x25f430785cf0cbd) (w 0x26340ff81330b16 0x29943fa868d060e 0xf1c1b487930f2e 0x10ec50d863b0ffa))) (q (q (w 0x32403685710baa 0x268c168802d066e 0xbc47c8945185a 0x84012827d0476) (w 0x17541a140258ee2 0x54c5dc402d8bc2 0x149c6ef856e80db 0x31f4645806d0177)) (q (w 0x265a036c6ef1a0a 0xbc616868d0a7a 0x14f447b40eb804a 0x263a080c02f0d1a) (w 0x404479868d0a7a 0x341469e80c906d2 0x1b43fe80eb0dca 0x9f40128771005e)))) (q (q (q (w 0x1a3429e894280db 0x9403680eb805e 0x14b42ab40218042 0x31541f940258a3e) (w 0x13ac65b814d01da 0xb44a1802509da 0x8ec3b886950d32 0x60c1f9402592a6)) (q (w 0x13b42758cb701da 0x1a3c5128024805b 0x1b638980c8804b 0x15c42f08a9f05cd) (w 0xc1b9875a8203 0x365c2028100829b 0x55e471802e8203 0x363a0c6c2770601))) (q (q (w 0x26842188a9f0c62 0x17546cb8ca30c26 0x3e4277419b8ae2 0x23bc479837510e6) (w 0x2dc44d041cd8ee2 0x251c2b885d51946 0x943558a2f039a 0x73406441d1929e)) (q (w 0x7445ca8947173a 0x230a0e6c025129e 0xdd401688730a42 0x10dc31c88f301aa) (w 0x7464a388ef0b9e 0x2d42708a8702b9 0x2bc417a800b006a 0x12142a5873f1416))))) (q (w 0x3fc15482d90a9e 0x842aa8771005a 0x2d654f8b950476 0x1dc45ca81d10192) (w 0x253c01286ab0476 0x10dc0e683f902ae 0x3cb 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012062339038109700),(1,67),(2,19647332235236435579551764),(3,1966243),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,1261025489527685125),(16,136904700592152),(17,76473118411317472434397337),(18,75264155531547969354989592),(19,7932757550916841644097),(20,136904701681889),(22,1040452474631372953),(23,16711999542),(24,66800826099900788803485832),(27,896314743211597958),(28,9482513769126442344500),(29,2535581005433407761607745259954193),(31,636377351706632984446465417281),(32,37783101282034713646080029),(33,80273342496881),(35,123155973406775),(36,123617277219031559224901678),(46,69823804943402543954854023),(52,125732454672478996179132433),(53,9150485859658302169097),(54,846777894948618292),(56,138550613057660),(61,136904701649097),(62,3732411555168788437774706762621020),(66,29319845655349634978226196),(70,3407831088488838951903620388888616),(75,13134644792564009181220),(81,72845898136035275568423069),(82,76473081297118850762317849),(83,126458200121478),(85,111225787599531549271654441),(86,8412530502476195242009),(88,36557684857128993526488914619855372424),(89,8412431456273836417124),(90,2810232856133837413083700199021046216944459800),(92,15100977309),(93,9445872501804441862304),(97,126035128889807458126962729),(99,111225344855152483302187025),(100,1474612),(101,136353871921272),(102,124259512000659),(103,1040457422702567571),(104,2535558721303479567159450793091080),(105,136905372786872),(109,623997044287571273169042440361),(113,9445746396615486472337),(114,1040449724912705683),(115,1878069771674361948),(116,62871706672328035255042184),(117,1121523315909328960),(119,1153060609606910157),(122,279803768724151286813908172808),(125,6789217058628868120709),(128,5111783786803857670293387285430425),(136,636377653938295084474554318944),(139,310370753003292914911730904569213736001561),(141,4612194980714175078429),(143,111225344864155832655675433),(144,34155881083301065054822429),(145,117660630065216),(146,15436791929),(147,1012719580152844817852717539348),(149,70126184003803232857030790),(152,7933032280390991233158),(153,9187519006129790722216),(155,117658348617879),(156,106113812078644),(157,67797767502730360792979213779187810336),(159,812155160528571360374599917589),(162,30527332484802529967898632),(166,2535563662182935433296210846433284),(168,4868352778878360510669183440330896),(171,1121523315171131456),(175,532345652543052176969934569497),(176,2150128559605231334346751075393563),(178,532348372884477288111176679449),(179,6678505075586893078685),(181,102265185853586),(183,2150158270771006118226982751887364),(185,810733705035423879),(191,77380587629366377950445736),(192,2150158270771006118239077379776518),(193,127008022667399),(196,341682879392931489153241575835746788606092),(198,98968060403858),(199,1261090910469521416),(200,37887054837214517446835645067467431977),(203,9445872508950931841197),(205,41875732781497202035043428094369398937),(206,990902429477290097),(207,140754199715892),(214,1135030266232430748),(219,574474001959577396643122782304),(225,11806353092076122742801),(226,7895931630509137510428),(227,16107044967),(229,136904767930422),(230,616566683636574827794408144920),(232,21102972466592283804355703635910161427355081900085),(236,8560329696077853892743),(237,981897982155915292),(242,5050914272350673379310405432115224),(244,76473745609629224523858072),(247,9187518998432739565764),(248,76472860107349298318172312),(249,9335137996365679403184),(250,1139543210634780829),(251,99515802632216),(252,70126220901798828530000025),(253,8818584123005593862279),(258,732891939054826197901163962393),(260,623994323909338243923306946693),(262,76472970801336635696414917),(264,1085493419445690537),(268,9298167939323382669445),(269,9335097462319832539309),(270,594281345004146879235148103814),(271,810742502202318980),(272,1026915284316102788),(273,1026919682362613892),(274,4888516330822665503396764843049092),(279,252559716987521837668862312452),(280,338961118918047545508035715844792694341653),(284,95668787273862),(285,12886237208),(287,1026940575633997924),(288,7895918079571503816727),(289,1139536612759691426),(290,140754200043701),(291,1085491220019945617),(293,257506036793989633953746829320),(294,8276163990502839726534314276036674),(295,1121523314164293729),(297,711654512695975969),(298,343044673677466950525525291230478518771846),(300,69823804902881143901438114),(302,1080973868241920017),(305,8412152194057900466201),(306,34155881083305463101202437),(307,1044962121505898659),(309,11806208975238309601309),(311,1085494517279801510),(312,32038858770779428822024222),(314,8855419053362740609158),(316,8855450585157538005193),(317,309519165960660268824102510624),(319,517249969057446105599272303691146228449284),(320,309519165960660268822827343897),(321,1000352269719158943043914375200),(322,102266259734690),(323,96725429056282854917668884),(324,1711436584655921197),(326,1878069770264682541),(327,4464580457792821968916),(328,15385071003414905135145),(329,309519165554746330809706455065),(330,120960037585029),(331,42540427933789595410040237834620043424),(335,1711436585126076507),(336,623986464415239727803475075113),(339,10367538570177045381128),(340,8597083561640567677076),(345,32644834507255021478117396),(346,8620640645515439250045164480438280),(347,206716306792489),(348,515045321926098099812703469702),(349,1153058956312453295),(350,29319845686869884097708052),(353,14905446628855839596585),(358,11806425149670295044141),(359,9187491979583552749713),(362,136904701649065),(364,9187518981388497002628),(367,136902150586440),(373,72845455256526777952116878),(379,9187564043226515685576),(380,106390084321065883868045337),(384,102266662445202),(386,8782540869556344792471200375939080),(391,139104932700348),(395,12987070831176427577376),(397,140754200436937),(398,29319402933491865948987414),(403,307042076661112988414421516332),(414,4612194980717128286281),(417,1139536063473451095),(418,1337626270712234020),(419,7268863942938726662278),(421,557138912068617926376648736870),(422,3164432269724704623774054180462616),(425,77380587534779238957195421),(426,1117018059497611305),(427,138550612819992),(428,477901681245503284826908868729),(438,30528070408617470172774420),(440,11363433064927097757716),(443,36558191927280464109599749622318907532),(447,1139534415212847257),(448,1139514621721690274),(449,17614238568165740544017971682778382365),(452,139101174472756),(453,869298643609600157),(454,711652314142883973),(456,10330613552982870097937),(457,9335137974922920763554),(459,3579028655863706599444),(460,7084410015749225414812),(461,5111711971772587458231506138464396),(462,633897844149658647449612566684),(463,114856402490096809503858748),(464,123159664394295),(471,139104932995273),(473,4464580475937112850464),(474,1139547059999326328),(478,105014904504479),(479,123159665287326),(485,89464348029149190027550728),(488,111225787599531549271793705),(489,13825712261),(490,2150098843603716459575852614696964),(491,103366241058963),(494,8043748802220925706402),(495,111225787599515054718165033),(498,8892199939423304171680),(500,591805464999363113124680237190),(501,8560226109437932413063),(502,14765236377),(503,62871706577752443885592712),(504,1085493418707771593),(505,887298196832829572),(506,896305396087570564),(507,124804368744580),(509,13134644787616005333065),(510,170159960915530385655504374401715820298265),(511,11806479192865621934111),(516,1391681011582509109),(518,10330505474288394600455),(520,1026932878649892996),(523,8043748803320638677191),(525,12027736546106405347334),(526,12027736550504854511622),(533,1085494519158989007),(534,574474001738184940913291231367),(537,1035946125218201734),(538,1035945575865442438),(540,309521583996807479463403634756),(542,1711436585125765173),(543,517249969199440316075822910370519823327278),(545,869298643609600052),(546,66498336552733328345989253),(548,96718677692073663508422681),(549,123709488201863),(555,981897982156210240),(557,125357748551812),(558,15053020595190753755202),(560,923326993851793540),(562,1585335794820947993),(563,932334193106534532),(565,4464580475937247166496),(566,986377388634980484),(567,1585329197751697481),(568,1085494519158710445),(570,58488567378209362339718681320772436000),(571,207264452149280),(573,136349643104280),(582,37782916828106974120386613),(583,1153045214430617760),(586,13577312604388730724423),(587,1585320400450560032),(588,1139536613699231906),(589,18445188565120529758305334745335291919),(590,279803768724151304956923813910),(593,1044962122311327951),(596,140754468593854),(597,1387177408263856153),(601,13490167941),(602,16913318012),(603,12987016787981905797152),(604,125358687682615),(607,4612100378732580282393),(609,120959433875613),(613,139104060407996),(623,309514328670786163637647212552),(626,1121527164602982598),(635,4612172457768235859988),(642,136905372786917),(643,1085493418036633764),(644,5111783786803857670274693641601156),(648,136905372770497),(654,9335169517714511872120),(665,9445872513899338244253),(675,15436677192),(681,34155733401262084791279648),(685,125357748822163),(694,689119468974743604),(697,15436906723),(699,54405831301735864261222429),(700,16711999575),(702,37783101264017566357487648),(703,4611978786491584512032),(704,13134644792563807584292),(705,1035908187637710969),(706,1139547610292166844),(707,936859236700397701),(717,4612122896730717134873),(718,136905372786881),(719,80273342496889),(721,75264155698207547941265545),(726,9298194966416557285481),(729,9298240003512342618217),(732,1035937873579024438),(733,1387177408666705940),(735,279807697917532493240246542368),(739,123709756448921),(761,136905372737737),(766,5030607103040759198264794079887496),(769,1711473423597674603),(771,869295893689606294),(772,1080970020957782071),(773,1585388571379499040),(774,1139537714083274914),(777,1121523316177797284),(778,594281042256102087718092349572),(779,1067478469435760772),(780,1135030266030686356),(781,13429734148748914294828),(782,66498484090639526938181777),(783,33551602663459632861003820),(786,37783101291044111051563044),(788,31435650307131916048015368),(789,8265109703064537825376),(791,34155733401248888772567060),(794,1085494519158907081),(795,10330505465492771381255),(796,309519165813126850279870111764),(799,500914421643819640010504582637496452988972),(800,869294244422164616),(805,77380144848956864553672879),(808,9298280541413728624773),(809,9445872508401847091374),(811,1387177409069359124),(812,68916667739741308687400985),(816,13577884560991651110985),(820,1085495616254386338),(824,9445818464106941358256),(825,4612172457768705761300),(828,563000535318700052),(848,4464580457792821952520),(849,9335137989766461898914),(850,8560329705974398255239),(852,1040457422702338226),(855,123708817088660),(859,1013422629590573209),(860,250085952787394322802864758806),(862,8560226112736668975239),(870,3800484180133484503060),(872,141303285039282),(875,1130530515231228070),(879,905324690440110213),(885,1013430876397641888),(889,1139543212715417788),(896,136905372786913),(897,32644834507252272699064356),(898,402911604467305548626650698080924291088388),(899,1153058959735111855),(900,9335097462319832473764),(901,1751958533056086060),(902,131956831289399),(903,1823994134176776196),(904,1842008532686258180),(906,229252201357332),(907,309519164669266573278274854934),(908,2892105),(909,279807093712908628154984661040),(910,154485410668564),(911,1135030265829359764),(912,616566985794377865346520776836),(913,131954348261448),(914,927837191354343567),(915,121509860581509),(916,136905372795064),(917,348491019297558255501354598856915869221009),(918,1153054010859167904),(919,1080990367828746281),(921,139104932995301),(922,125358754791454),(923,1135037413527888044),(925,3449113),(927,1026933978161193108),(928,3547417),(930,3514653),(931,3383583),(932,3547423),(933,544997683828957216),(934,981897979001733253),(935,126453636186244),(936,4464440851152645595156),(937,139104932602040),(938,16711688345),(939,1121523315170803736),(940,3449129),(942,3837377668280903606292),(943,3547433),(944,4612194975767178092576),(945,9335079445720555069625),(946,1783483730447679532),(947,14352044320389790793794),(948,36573843402994766265679903),(949,1842030525603495980),(950,307041169708493860410606764060),(952,136904701190168),(953,279796513545776008663348224020),(954,3121461),(956,1031442525993869471),(957,1335399),(958,2213847997219260776468),(959,136904701288617),(960,3547447),(961,14942340130748496445506),(962,15571148963),(963,981902380337037398),(964,31435650392705809278074888),(965,13490135173),(966,257511175503540295367743766536),(967,8892371098750877769924),(973,3547457),(974,126457259958344),(975,31435650338658765123092488),(976,126456722620471),(977,3252551),(978,136354877866039),(979,3318109),(982,14765432965),(984,136904298733752),(985,129757943210147),(986,756685010740740136),(987,14610298737421724516418),(988,77682376308364121004867720),(989,14698127508),(990,864771401797632064),(991,1134987379439861884),(992,905324692319305875),(993,125908846542981),(994,9150670546281123864696),(996,131951194325124),(997,963850593599782998),(1000,14765432979),(1002,235299515310100),(1003,80273342496822),(1005,3416421),(1006,3449189),(1007,3481957),(1012,905329640121639065),(1013,14428848158),(1014,136901546704992),(1015,77682819007702244307738788),(1018,3481969),(1019,1008886589873487968),(1021,1121523316177838261),(1022,16912449632),(1024,3449209),(1029,138553901154359),(1030,10551830374376292950030),(1034,139104060186812),(1038,1787965337157812228),(1040,1157562009003024610),(1044,9150634525732254580777),(1045,1387164214594281513),(1050,8486403073003550941265),(1051,8892371089404626256068),(1057,1035946125218201747),(1060,4612172442925433004080),(1063,7637857378905661579399),(1064,1134992872366907445),(1071,8338856175002692501651),(1076,139104328909025),(1077,136905372737705),(1079,1085491219013312672),(1083,1026930674324283433),(1089,15436791894),(1090,1139536065151467720),(1095,19647258425753687946420244),(1097,136904701386921),(1100,14647043593583743614985),(1107,122105418783588687511167017),(1111,563003284097843229),(1112,1044962121036120230),(1113,8892371087755358773410),(1114,111225344855139287552073769),(1116,1000352269977598010409617891360),(1117,2292169806060213014473984528556040),(1119,1135030266232012948),(1120,1878056573977665577),(1121,1026940576237944980),(1122,1117012568181407864),(1123,1035953266741813289),(1124,77380587629360880324771927),(1125,74960817064825511073480744),(1127,118210788761747),(1130,1950141653927010324),(1131,1387164214124249093),(1132,86321931657268),(1133,136905372770529),(1134,9187564043776405520481),(1135,1153060606586691772),(1139,1391669466240679972),(1144,16107880560),(1145,4612194980714644938793),(1151,14610330271413866733609),(1158,15101165703),(1160,136353804386328),(1162,8892371100950639263949),(1165,1387177408666705956),(1167,2150098845719631791801134525636612),(1168,544759509646406076895413239941),(1170,15369576611),(1171,8117414157133615865989),(1178,14610298723676822274079),(1189,4612122903329061986333),(1190,1085497268072390852),(1195,262470492037476332793191841836),(1196,125907571515539),(1197,626467786025566774630070681732),(1198,9335137994716412084412),(1199,106115691282594),(1202,16980582584),(1203,8892344063958369771673),(1204,127008962584740),(1205,77380144857966262831538351),(1206,1026930674324283446),(1208,1080990369707925609),(1210,1116972980930379896),(1212,810733703222796349),(1232,76171182117838041390874820),(1242,633901471333153050184327495884),(1247,1139516821281816738),(1249,16980385925),(1251,128452537793668148296753200),(1255,11806208974138932191261),(1257,626473226892776309469433274421),(1258,2892057),(1259,154487894016032),(1260,1026940575633965204),(1262,108313439240333),(1263,3383639),(1264,3383607),(1265,18740379517029239962648584),(1266,3416445),(1267,194072191664188),(1268,194072191795292),(1270,19647073881740212246355976),(1271,864776896871931929),(1272,900806791725064255),(1273,544759509646406076895413289100),(1274,89464237222577360865640473),(1275,140754468831452),(1276,16980517069),(1278,13490364549),(1279,1040457422433755271),(1280,1540278906014392345),(1281,833250051756654632),(1282,139104932954332),(1283,118210788794503),(1285,10268778629),(1286,14765432985),(1287,3121473),(1288,139104932823228),(1290,1117016417478754424),(1291,139102986444981),(1292,3514721),(1293,16980582632),(1294,139104932913353),(1295,8264699857353216622664),(1296,118207567437959),(1297,4868332964281059952614886513688712),(1298,141295566651456),(1299,10330613570575056158737),(1300,833201119059836952),(1301,2892097),(1302,30527775301255134706008105),(1303,1121498022309003316),(1304,15975119076206586167301),(1305,1873550777474744352),(1306,127008023060630),(1308,29319845686885279139627028),(1309,14765629641),(1310,20106723552424035064771149813984206852),(1311,19647332212727234408218646),(1312,1153058409979388088),(1313,14647012049144898576388),(1315,16980336836),(1316,309519165702428384634585186336),(1319,9445872508951536042172),(1321,103366442524819),(1322,896315842521899142),(1323,7933005284632488460420),(1324,140754468380829),(1325,136355548889175),(1327,623994626140793147029368209580),(1329,1044947826982305928),(1330,3416373),(1331,117661166936136),(1332,16644882519),(1334,118210990096519),(1335,112713432014995),(1336,84628017435285879810891796),(1337,139104932921528),(1339,2292184663456931848695686485114912),(1340,257515709381282286892631638024),(1341,16980385980),(1342,8707908163813708087502),(1343,7896107245602079424593),(1344,8412679160296561352741),(1345,1085494516742758562),(1349,209460992057364),(1350,563000534983155732),(1351,563003283292266521),(1352,563003283292323869),(1353,986396082614501511),(1354,1711436584387575837),(1355,279804976653788186213557207060),(1356,124259646791858),(1357,123159731503134),(1358,112713432014996),(1359,136904768397465),(1360,1013429776953188487),(1361,176475643224084),(1363,1121498015665127448),(1364,31435650338658765257310216),(1365,37782916796576829731733536),(1366,309519165702428384634584989728),(1367,990901331576504454),(1368,5050891988826462662457761843183748),(1369,136904567234744),(1370,9298194951023394496617),(1371,11806479192864413949969),(1372,16980385988),(1373,1044961022799585444),(1374,124259512311986),(1375,1085495067304075400),(1376,111225344855152482161532969),(1377,711652310518341665),(1378,77380587633869428358938844),(1380,139103053660256),(1381,3023145),(1382,13154099221),(1384,229256563753020),(1385,14905446628856175190060),(1386,7932928713543084351635),(1388,13134545706772720951337),(1390,89464348029142593159110694),(1391,89464680070542517336350758),(1394,1080989263283986486),(1395,127008962322565),(1396,2398355985748044546068),(1397,12987016787981905764384),(1398,563003285909766176),(1402,136904701452472),(1405,15369412741),(1406,3514697),(1407,1085494517682479270),(1409,1135026966690889852),(1410,9187491968584946090036),(1413,14765236371),(1414,99135643779503741924089881),(1415,8855464086055177527368),(1416,126458870366263),(1417,1153058404073177140),(1418,8892393620598915989680),(1420,70125372288515544475574439),(1421,279803768023161519357078741012),(1422,99136086609449551411879961),(1423,16913277052),(1424,3547445),(1425,11437274089914821238809),(1426,89464237222577361335427080),(1427,15034138720),(1428,34156213174255431157678112),(1429,14020088505352482988085),(1430,13023869734385554604100),(1431,1157562008733712484),(1432,141303955292272),(1433,2531609),(1434,1040457421494231173),(1435,16712007873),(1437,2695449),(1439,900799097895395409),(1440,125909182669001),(1444,1261089811427696662),(1445,112163609108552),(1446,86867257270295),(1449,761877),(1450,138552827412535),(1452,10330415389651463372805),(1454,117659018911784),(1457,1044961022799282309),(1458,10330505466592283009046),(1460,1711436585461653596),(1461,15168135323),(1462,118207969214492),(1463,7674777890300112208007),(1464,15906480324),(1467,1878060425221546052),(1468,1711436585461260333),(1471,7084252354570109820981),(1473,8560320698774472663204),(1475,9187523489386103898264),(1479,1711436585461653564),(1482,136904701681848),(1483,1153060608667295932),(1484,1035937873579024425),(1485,1044962122310688903),(1486,13154820249),(1488,1022420481855627428),(1490,10330361346455935041543),(1491,1080989263015518249),(1492,136353871233054),(1494,8560329696077853819015),(1495,1445724207446794300),(1497,8855121781692070961176),(1499,8301904129062719357064),(1500,16980385940),(1501,8892375605650314879142),(1503,1121527164670107874),(1504,4464580475937247068192),(1505,1134992872366907446),(1506,1387190607235522613),(1507,1080973869852729385),(1509,9150670547930928717944),(1511,1878069771674361916),(1513,279807093712985176152765308945),(1515,2398346974700163596320),(1516,14765162565),(1517,136353133355128),(1518,106389641527147772022104089),(1521,37783101282017120587423776),(1522,58337681405931764137042065),(1523,99136086640987943144554504),(1524,1711436585125814325),(1526,1753209),(1527,1008926177124515936),(1529,1153060609606656188),(1533,1071984270166999175),(1534,11806425149670160670752),(1535,1076488417469587590),(1536,138553901154391),(1537,16712081640),(1538,1080994217999442092),(1539,4612172442925433061408),(1544,9445872512798282973304),(1545,869283249304879120),(1546,968383875879804991),(1547,16980222153),(1548,14765432989),(1549,1139547059596632184),(1550,118210385412126),(1551,1585335794821242909),(1552,118210922348574),(1553,8412683626511384174647),(1554,8744801638765309755528),(1555,140754200436967),(1556,7932996253789706584092),(1557,15975159608603635302422),(1558,16712081639),(1559,9445872512798886953080),(1561,16912449657),(1562,138553901154425),(1563,1802261),(1566,10330568516987066195975),(1568,9482671416008282521735),(1569,16711688376),(1570,111225787599528250737033264),(1572,16711688373),(1576,3579028655863706583048),(1577,5497566627111914119176),(1578,127008022642823),(1579,9150553421901131186296),(1580,127008022716551),(1582,8560329705973257404550),(1583,1711436584052072507),(1584,139103053660188),(1585,869298644079050780),(1586,9482671416008282546342),(1587,138552894521374),(1590,13154820243),(1591,8892375589155761168519),(1592,1585320400047513617),(1593,1044948926493933704),(1594,9335047910078071111704),(1596,1044949476249747589),(1597,255035295425001063863829135382),(1598,139104932864184),(1599,16711950520),(1601,136905372786914),(1602,309519165813126863475016474677),(1603,563003283292291101),(1604,1139537712271302818),(1608,7932928701997742358663),(1609,828750302635262087),(1610,76471679218438219076198424),(1614,9187550532977523703905),(1615,1062977070912282788),(1617,1121526065091354820),(1618,12987016787981905371153),(1619,1589839395522650204),(1620,16980123805),(1621,1121527164602982497),(1623,15369732297),(1624,13134590746619634556964),(1625,137454457495730),(1626,4612194980714980483113),(1627,1802373),(1629,10330613566177009647636),(1630,8117436688327502962822),(1631,11806479192865823432736),(1632,120959769223301),(1633,10201538584),(1634,1085494518957596873),(1635,1044962122311262409),(1636,711647912471830561),(1638,7121271962204766388372),(1640,1153060609606557853),(1641,136349642842136),(1642,15369576596),(1643,1139548160517439645),(1644,16644751480),(1647,14430101654),(1648,16712081609),(1649,9335137998564367016093),(1651,16980222100),(1653,140754200355017),(1655,1679508),(1657,77380144857964063606808745),(1662,16712007905),(1663,206716307120201),(1664,1157562008935899233),(1665,136905372737720),(1666,140754200355045),(1667,2031830),(1668,981897982155882520),(1669,11806353092075787255839),(1670,14429773959),(1674,9335137999112780685444),(1676,864795044384989340),(1677,1387144422915022868),(1679,16979828889),(1680,8560329692229227577479),(1682,968373436022988947),(1683,8855473093258928529472),(1684,1712333),(1685,7674750867053080682629),(1688,1585320400047562769),(1690,111225344864159681416273961),(1691,8412530502474114867225),(1692,15101173961),(1694,140754199945369),(1696,123159664599136),(1698,120959769190533),(1699,596757225156504618829234905250),(1702,1121524411662123080),(1705,29319845686888028388589600),(1707,968375085223272584),(1708,136904567095465),(1711,1062977070778040357),(1712,8560226109437932413073),(1714,1884247),(1715,11806353092076257017881),(1717,89464347903039054343864345),(1720,2150098845719631841347876782391300),(1722,2213847997219260760072),(1723,1026935627428962436),(1725,140754200338633),(1726,10330469431197724491796),(1728,9150666049822886010953),(1732,9150292207624044707960),(1733,702645111263600673),(1734,8264843959344669401113),(1737,29319402933505060692500500),(1739,136904701681871),(1741,139104932995303),(1742,1080973869852729398),(1743,8412417925680926089244),(1744,124809201172684),(1745,1878056573507805204),(1747,30528070408617470642561044),(1748,125908712800453),(1749,36573843402994766265679897),(1750,1080989268317118505),(1753,2031703),(1754,16643981399),(1755,17281931537025513845581263512430354440),(1761,3578961113414436593686),(1762,16712081637),(1764,1139543211976958105),(1766,1607818055877165076),(1769,126454038454296),(1770,6641530511650326749316),(1771,1139536614907396302),(1772,8486511133003174191143),(1773,9445746396615620960409),(1776,8486204919017993150497),(1778,815235105437220888),(1779,126456722808896),(1781,4464621008333759127584),(1783,10330415394599735599109),(1784,11806208965891655467037),(1786,1031438677367398553),(1787,1139516819200262172),(1788,15089733919008555704326),(1790,594281345004146902877802709192),(1792,8855473069064907989020),(1793,8486403077402872586264),(1794,1044949476249731207),(1796,1085487370991116421),(1797,10330316308810393894920),(1798,1157564208629350464),(1799,3578961118363849621533),(1800,15435751478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92665586d51a09 0x1dc40f28a2f03a2 0x844a780250476 0x960e683f902ae) (w 0x15146b084d308ad 0x2bd421281510a96 0x55c01289410bc2 0x952012c0210aaa)) (q (w 0x131c2108aff07d6 0x30b401241518c8a 0x1acc285802c804b 0x963aa802482af) (w 0x142c28b8de509d9 0x94624884c839b 0x61c2458d0883a3 0x2740b585450546))) (q (q (w 0xedc1dd80f10446 0xf9c39f83d312be 0x21143b886e70a96 0x7742bc8855086e) (w 0xb045d98025109a 0xa4441f87f10cc6 0x324479835b06ea 0x8425d861103a2)) (q (w 0x9442388610b9e 0x31d204ec5750ee2 0x3224306830f0a96 0x21942bc8855108a) (w 0x27604e8025109a 0x21642ea8b371099 0x62a04ec025013a 0x167404e41d186ee)))) (q (q (q (w 0x214a04ec025109a 0x1b9c012809d19d6 0x1c0a012c025109a 0x19fc113832303fe) (w 0x1084663864d0b4a 0x2ce05987c8813b 0x14240c6c18d03f5 0x162c54f86950cca)) (q (w 0x32ac2ea85710ee2 0x184a0f2c0130042 0x2e6c5d641fb9706 0x9f61f48bbe84ab) (w 0x263c2ea8a9f0ead 0x37f407442998af2 0x1934057861303ca 0xc1c0d0882f03fe))) (q (q (w 0x1e6c5908bfd0386 0x47c0058b9b0ff2 0x1aac2aa897b07d2 0x18ec2ea85710eae) (w 0xda4010898f1956 0x265c16882990192 0x1dc42bc88f7004a 0x1dc43ab86ab0202)) (q (w 0x2be2bc889d131e 0x7fc2c5860f1091 0xb441d581b10afe 0x3246418997015e) (w 0x263c2b885d50532 0x1dc4017857911ee 0x198a057c0250042 0xcdc3fa8af514fe))))) (q (q (q (q (w 0x18441e680c90f2e 0x1d5c1688cb50b86 0xeac3b888f7015e 0x8401281b1005e) (w 0x70e2ed8a9e81d3 0x3240f2c2070afd 0x6c407489970386 0x2bc3ab80210756)) (q (w 0xbc012877111ee 0x19dc250878681d3 0x1b8c2a486430ce2 0x23dc0578a2d0582) (w 0x176c074889d0ee2 0x23720e1c02506d2 0xa662ed80210746 0x70c173ca9f0191))) (q (q (w 0x70e3ab85db0532 0x2f3c0ae836f0389 0xb6407f87f11416 0x2bd44bd84bb1582) (w 0x170c30880c9066e 0x22740e18997196a 0x843b888f701d2 0x2be0578757004a)) (q (w 0x2ba074c0ff0191 0x9a057c02f0d1a 0x2b5407b80fb1926 0x92445040f7866e) (w 0x332407b80c9196a 0x2104454889110ce 0x6ec0d080af0ee2 0x2ba07bc021004a)))) (q (q (q (w 0x2e5442c41c38a9e 0x73407387f0838b 0x170c42984bb1582 0x153c07b40e78c22) (w 0x47c44d40f7815e 0x32ac09987f50c76 0x32d45fe88a10f2e 0xb44057802106d2)) (q (w 0x47e01287711122 0xcdc57a80b51739 0x22a408f80c9016b 0x1aac01283c30386) (w 0x210207bc0f7015e 0x71207bc0f70386 0x211c1a082d1145a 0x3241b483c30ee2))) (q (q (w 0x1e4c4f28157004a 0x8ec06483690792 0xbc1d580af0786 0x8401280f70362) (w 0x142c01681cc823f 0x9405783c30476 0x2d405741338042 0x2d635580250786)) (q (w 0x9345604157823e 0x9a0e1c6110b86 0x194435286d105fa 0x15c42ea8cab1a0a) (w 0x1d843b581c310b2 0x8a44f287f518be 0xf3451f87930f2e 0x55c42e884705a2)))))) (q (q (q (q (q (w 0x2bc35587710006 0x940d8802f0756 0x3dc08f81330042 0x2d40738846804f) (w 0x28d408f8021004a 0x1dc405780270216 0x32ac31d85be81cf 0x55c423885910a6)) (q (w 0x9c0858a3501ce 0xbc1d580af0ee2 0x8401280f70362 0x2be1248020804f) (w 0x26b40f280b50191 0x9c4308901015e 0x1dc407b83ab0362 0x30b40128021005e))) (q (q (w 0x1c6c30780ee804f 0xb4434f830f06b6 0x15142a5823f1846 0x33ac2d4897f0976) (w 0x26b447d8b2f1436 0x1dc401280211362 0x9246168027005e 0x4c0c640af8042)) (q (w 0x66c13e85090816 0x2a7c50d81010ca2 0x32ac2ea85710ee2 0x2322009c5050042) (w 0x4c4d8898f165e 0x4e0138771015e 0xc3c17d86a91a11 0xd0410d8381050a)))) (q (q (q (w 0x32ac6cb8a730c9e 0x216443285710baa 0x8ec01087710026 0x4e01380250786) (w 0x2d52057c62d14f9 0x1cfa05ac02f004e 0x3e42ba80e78a96 0x30b44e581211116)) (q (w 0x4c48280710192 0x843b88025004e 0x339c10640b5816a 0xf0c11d84ef005a) (w 0x2d40098575004a 0x3b40c187c8805b 0x2d46cd802d01fa 0x265c2bb887a805b))) (q (q (w 0xd0c07c80ff11ee 0x9401087710aea 0xb405a8d9b0026 0x484298887a81df) (w 0x940108b1309da 0x1dc447b8013004e 0xd0c36d8d9b132e 0x1dc405a802d01de)) (q (w 0x337a016c0130aea 0x2c00880b58262 0x339c276845b0a3e 0x1a641a083190ab6) (w 0xd0c42a80250786 0x4c2ba802710ca 0x219436d802d0ee2 0x3422077c02d004e))))) (q (q (q (q (w 0x3bc187854b0a8a 0xb4432834310aa 0x4c2ba80270ee2 0x2c0a077ca1d005b) (w 0x3e43dd8a9d02a2 0x8414c8e0f1116 0x178434d8575004a 0x1c40648207005a)) (q (w 0x3bc482801310ca 0x2b7a07bc0270ee2 0x13bc11383f9068a 0x2c0c210864d0b4a) (w 0x222c07c87bb153a 0x3dc4e585c30242 0x241403880c9040e 0x843b880ef10ca))) (q (q (w 0x17840098027004a 0x4741204013805a 0x13bc3c28a548043 0x9e3c283f4804b) (w 0x4c3bf85790cb1 0x3be3088280805b 0x3de43e8c2d1346 0x1ff44a288f9133a)) (q (w 0x6c28f8521005a 0x942008405004e 0x4c21084250852 0x178434d83310efe) (w 0x1ff2012c9fd0a16 0x4c28f852101ee 0x1aac50f402d8a16 0x10dc2c9868f035a)))) (q (q (q (w 0x10144ce802d0036 0xcc44a2877f11f2 0x31b420085e10d36 0x2741ad827a81ef) (w 0x268c16886110b86 0xcc44a280f3185a 0x1dfc47c85e10d36 0x31b4202899d0ffa)) (q (w 0x6a42a8889e813b 0x4c07b8531013a 0x2674016801b0a16 0x25143bf88f9080a) (w 0x10042f0869b0662 0x152c00d409d98da 0x4c05688f709fe 0x31b420284010efe))) (q (q (w 0x276017809d0d1a 0x2b447b8d0d18c9 0x4c61687c90ff6 0x27f42f08ceb0efe) (w 0x1ec04e80f78af2 0x128400b40ff8192 0x5a08fc47f0203 0x114c200804f1162)) (q (w 0x47e2f0811f089a 0x47c01687fb1339 0x3fc4a288f90fee 0x1dfc4fe8025013a) (w 0x3242f0869b0662 0x4740a0402580f6 0x28d43ca898d0e76 0x20c402f804d156e))))))) (q (q (q (q (q (q (w 0x4c01781d908a6 0xb621488f90bc2 0x268a04ec6e309cd 0xb404e8c6f17c6) (w 0x10a447c85e106de 0x4144ce887d143e 0x13b420283f301aa 0x11a423184eb13fa)) (q (w 0x33ac21b85930d1e 0xcc44a288d10fa2 0xb63bf85e10d36 0x16602680590859) (w 0x13ac200864d002d 0x2762f0802d0b4a 0x13c2298a630201 0xb601685e1013a))) (q (q (w 0x1f4401689fd0fed 0x2762038444805b 0x6dc26487bb002d 0x21f44188105153a) (w 0x10a401681b3037a 0x1f4400989450fee 0x178434d8331013a 0x1f4407b402d8efe)) (q (w 0x32403d8025005a 0x19943d980ac804b 0x309c13385a109ea 0x1f241fa824f0bb6) (w 0x4c3fb87b507ee 0xb63e887ad0efe 0x317204ecd3716b9 0x1eb41fb87c90bb6)))) (q (q (q (w 0xb63e8877f005a 0x1ff443e811d0e2d 0x23e44be898d1346 0x6444a940f7928a) (w 0x240207fc8ef129e 0x34dc47a88fb011a 0x12ec0378a78811b 0x23448289cb1316)) (q (w 0x23609e80ff13de 0x236046811d0cb1 0x3da080cd0d0dad 0xc3c080808d811a) (w 0x4141fc84110d02 0x116c27583130632 0x2c3bf8013005e 0x17542ed85a9005a))) (q (q (w 0x241207bc6990662 0x23ec480886d0082 0x3fc69b810191ea 0xd0c32c411f827a) (w 0x1b542d3411f823e 0x310c08f41219a1a 0x176c3bf8013005e 0xbc1d086930baa)) (q (w 0x48422d81050263 0x1754016800b01ee 0x20c41d5803a81ef 0x268c44f87ed128a) (w 0x48647c897d133a 0x2b4080c10111dd 0x7b405e81210267 0x13402986e712ca))))) (q (q (q (q (w 0x4c427a84fb18b2 0x4c09e802f0d26 0x116c08285db0efe 0x13ac208848908fa) (w 0x4862ea802d0016 0x25143fe803b1061 0x25f44ce89a3113e 0x2f41d1813311f2)) (q (w 0x13402981ed0db2 0x4f427a84fb18b2 0x116c082877f0026 0x23434c83310016) (w 0x48434c86c70662 0x104423e84870912 0x116c275810507f2 0x175407b867b0b2e))) (q (q (w 0x4c01785a90bb6 0x14e016800b0efe 0x47a046c3a1005d 0xcc43bf802f185a) (w 0x23205ec0130d36 0x276009802f013a 0x1a540168c410efe 0xc4c36840f780a6)) (q (w 0x15c434d869509da 0x14c07b84e50243 0x29c459d8b0c80a7 0x23e44be898d133a) (w 0x4c4122811e81ef 0xbc07b80bd0bb6 0x10bc209877f0026 0x13ac1fc802d00a6)))) (q (q (q (w 0x2f6276810501aa 0x15c42ea81210b41 0xb4029805b017a 0x1692029c029005b) (w 0x3ac016405b885e 0xf4424d887a817b 0x77c40681950796 0xb3c3a387590fea)) (q (w 0x8a43c887950f2e 0xec3c683cd105e 0x227403783ab0352 0x11cc4bd89930042) (w 0xc486853d0a86 0x263c1688013005e 0x33f42d480530a7a 0xb438087d10f92))) (q (q (w 0x14f43bf88f7132e 0xbc346802d0e02 0x4c09e81e90ffa 0x2f401685550efe) (w 0x32401287ad0662 0x94064802d18fe 0xee00b8274805b 0x1b94682855b0a82)) (q (w 0x14e292851b0e02 0x1fb205ec6591319 0x267443e894501de 0x47424e80fe81d7) (w 0x4c09e80eb015a 0x176c5ca802f0efe 0x268a075c9650d36 0x4c01780eb1a6e)))))) (q (q (q (q (q (w 0xb462480530a16 0x1a6c2ed8b95004a 0x40447c40eb8192 0x1dfc4b280eb01ef) (w 0x940168c4900a6 0x32434d85db172a 0x45c1a1898a81d7 0x25fc47a8987015a)) (q (w 0x176c075897d1282 0x1dfc0098b950d36 0x940168c4900a6 0x3bc3fe40ad8192) (w 0x268c4ce887d128a 0x3dc009802f1a6e 0x2f42a5803a81d7 0x3ac1a1851f0a5a))) (q (q (w 0x3124029850b0ab6 0x2efa05ec77f0026 0x1a943fb82fd0da2 0x7fc3f740eb8efe) (w 0x47438b824b0ffa 0x6cc16880eb131a 0x251457d806f0b9e 0x14c4be89a310fa)) (q (w 0x15c401780131892 0x3ae05e8d050baa 0x1b042c583111965 0x3be2ea85710d76) (w 0x2f46828d0101d5 0x22442a78b5c81d7 0x240443682930756 0x23e447788f5120a)))) (q (q (q (w 0x2f468280ef01d6 0x1dfc0098c4900a6 0xb40568c2d005e 0x36a2056c0c9004a) (w 0x15c42ea89a11b2e 0x116c2a6838c817b 0x156c01d809d19be 0x14842978c2d017a)) (q (w 0x14c0568531020a 0x1dfc009813d005a 0xea012c0250192 0x77c071402d8036) (w 0x24042e088fa8077 0x15c40fd40539b5a 0x80c6b5409d8baa 0x97441c40ad8596))) (q (q (w 0x2b456588b4817b 0x8dc02d40ad8b9e 0x16e2f18c9d07ee 0x29da071c1050191) (w 0x235a075c2a50562 0x3840338b591666 0x46411586b881df 0x1a642f1834081ef)) (q (w 0xc0c009813d0d2a 0x40636d80ff804a 0x14c43788ceb06a5 0x45e2ba8101020b) (w 0x6ac0da8b6d10f5 0x4f40128303014a 0x14b401641198026 0x152c306811f8a3e))))) (q (q (q (q (w 0x4c66cd8121800e 0x25ec1188da711ed 0x224c3788ceb0262 0xc0c05286ab0786) (w 0x366c009813d004a 0x40408b81190aea 0x1d8c090898c822f 0x2943a986f119d6)) (q (w 0x4c09e80250606 0x45c08085751b36 0x1fdc0678da8822f 0x47c4ff8ae709d6) (w 0x17545ca84a30682 0x1bbc088899d0ae2 0xc0c009813d01fe 0x267207fcd9b004a))) (q (q (w 0x1bc46828ceb0ec6 0x57a07fc0ff0ea6 0x16a425d887f036a 0x25fc4d6810511f6) (w 0x34146758695131e 0xc0c05288930de2 0x366c009813d004a 0x14c0af40ff81fe)) (q (w 0x26b44bf84bb11f6 0x45c07f8100820b 0x3fc20280da81ff 0x341437383410ae2) (w 0x4f45ca80250606 0x309465140db8026 0xd042d180db0806 0xc0c009813d0dce)))) (q (q (q (w 0x34145ca85e1004a 0x17843dc8ca281b7 0x16741a085a31a0a 0x4c09e80250606) (w 0x19ac2724101972a 0xbfc42f41118882 0x114c01380191a8e 0x844080811104aa)) (q (w 0x33141a085a3166a 0x341406d859d0c6a 0xc0c09e8571172a 0x9e2f08013004a) (w 0x184425587750d69 0x250c4c7887b12f2 0x15e4181899b132e 0x40607887ba81b7))) (q (q (w 0x44667585e11041 0x368208bc6e719d5 0x169208cc54b0a8a 0x1b9c36a8341046e) (w 0x941818013027a 0x10a42f0869b19d6 0x142c29080da8263 0x4ce07f8013004a)) (q (w 0x5464c78581132d 0x3fc00980db0049 0x15e428b887a81b7 0x404046c08d01b6) (w 0x4cc2758cb707e6 0x36840988c2d0dce 0x4440fe8ceb0232 0x2a040a84101804e)))))))) (q (q (q (q (q (q (q (w 0x4c6409868d0fba 0x224c0988b690971 0x9c08c802f004a 0xfe40ce850b0caa) (w 0x12cc23380f109de 0x4c6088810103fa 0x19342d2825718e5 0xc0c09e81310682)) (q (w 0x178434d8013004a 0x22c2098c1010842 0x4c459b8341046e 0x941818013027a) (w 0x40421085e10d36 0x2bfc2638b188263 0x15e44cb41338842 0x4f416f83410266))) (q (q (w 0x10dc01283030026 0x44408c85e10d36 0x46404641018202 0x4040988655004e) (w 0x2362f08b370222 0x46404685791335 0x7ba046c0ff0222 0x40620084eb08fe)) (q (w 0x142c2978c2d01b5 0x9c200810109d6 0x2e1a013c893011a 0xc0c09e8027022e) (w 0x1ec2f08013004a 0x3840328144804f 0x4c547802480f7 0x2a0404b898e811b)))) (q (q (q (w 0x33f42d485e30baa 0x1f7c380853d132e 0x4c01284ab0eee 0x205c1ba8b8e812f) (w 0x3fc3fe84ab1642 0x251206dc013004a 0x153c373889f139e 0x268c06d899d1a0a)) (q (w 0x29943c98375185a 0x9407f87fd0956 0x25c4c68013005e 0x266a04bc0ff0ffa) (w 0x36e04b80ff011a 0x254c6e1811518cd 0x26c46d389051126 0x9406f802f0492))) (q (q (w 0x9c046898b036a 0x25c06d801301fe 0x116c078805a811b 0x2d41e9405b804e) (w 0x4c09e800d0016 0x16c36a8694812f 0x369c482805b8bc6 0x1efc62c88ad0356)) (q (w 0x26c422d80d501e2 0x3fc013898b004a 0x222c12480970026 0x16c47740b581fe) (w 0x316444b81ab1b4e 0x116c06a80f10f7a 0x250404b8025128e 0x115a02dc013004e))))) (q (q (q (q (w 0x1ef40678b0b0a5e 0x2e54251834113fe 0x25c02d85710baa 0xc0c009813d10e6) (w 0x14bc00d405b804a 0x1f2206dc0cf1616 0x29f2080c0db0c86 0x33c6d481db16e2)) (q (w 0x2b9c2518101003a 0x764ff85d50ae2 0x4f42ea8b871956 0x23400980250606) (w 0x3640688d708223 0x369c10381e501ee 0x3bc001806f0b92 0x102418340d18382))) (q (q (w 0x226208cc369022f 0x22a2098c14701b2 0x54661681338a9e 0x940e085c107f9) (w 0x1cd460a84bb0026 0x9c01783ab02a2 0x25c38f4151816a 0x54457480d508b6)) (q (w 0x16c0e083690222 0x155401380ff0026 0x16e012808d016a 0x5143e4810b18a9) (w 0x1bc22d80d501e2 0x18244d68901012e 0x4c0178025110e 0x446449859d004e)))) (q (q (q (w 0xdb444881ab072d 0x170c15941458976 0x42c0a288f5040e 0x2c720a2cc5918aa) (w 0x21b42098da30f56 0x1f2407888cf10f2 0x4c22d80d5028a 0x2d43088025004e)) (q (w 0x142c19e8878828b 0x9c0a28cb7012e 0x316405940b5816a 0x6fc04b88a11066) (w 0x2d4082887f0356 0x167401380130222 0x1b9c68240b39126 0x3640a640b38166))) (q (q (w 0x4540d5836d0d72 0x329205ac7391182 0x2d92082c39113aa 0x4540d5807b016a) (w 0x234059805a80f7 0x2ce37e8d0480b7 0x1a9425180db0fed 0x2cc43e80971126)) (q (w 0xb2059c5710baa 0x13ac29780b58a96 0x18e43fb83f91526 0x268c02980d501e2) (w 0x224c2ce845b11f2 0x25f443e899d012e 0x4c0128303027a 0x2cc07f87fd004e)))))) (q (q (q (q (q (w 0x6a444740538a7a 0x116c2a780d5113e 0x21f44a28369012e 0x9c009802f0a7a) (w 0x14c01280ff0ffa 0x74352810080a7 0x2efc2ea8571012e 0x14c2ea85711b2e)) (q (w 0x16c029802910fa 0x368c034401d811a 0x13cc01d80d5105e 0x1f2c6bb8a93002e) (w 0x14a45858303027a 0x2a044cb8cb7131e 0x15bc24785a911ee 0x1a5444987011a0a))) (q (q (w 0x9c00980250a52 0x23400e887b03c2 0xb5447b403b8dfa 0x1c044cb80250542) (w 0xee00e803b01fe 0x7401d8029131d 0x15fc3078d5e8053 0x45a01dc369180e)) (q (w 0x29f404e860f03fe 0xeac44e85490f0e 0x7042ea85710076 0xa44c68d9706d2) (w 0x9407f801d1336 0x1cf201dc02f0026 0x23dc0378b65056a 0x8417b8893132e)))) (q (q (q (w 0x4c014898d005e 0xec4a1802712f6 0x2ac43c34053803a 0x224c1f485490016) (w 0x9c01283031b2e 0x263465585d50ae2 0x7401d89430052 0x2272029c0530077)) (q (w 0x263400981ab0076 0xee029801d0052 0x1284271833b0e55 0xefc03d89b511ee) (w 0x266c012802f113a 0x25ec009899301fe 0x34c01d898f004e 0xa44c688dd0c86))) (q (q (w 0x14e37185db003a 0xef41a08cf31b41 0x14c2a483bb0aa2 0x34c32188dd0dc6) (w 0xc0c009813d1906 0xa44c688cd004a 0x1ac2029c5db003a 0xb04592405b9516)) (q (w 0xd6c3f183e70ebe 0x2a0403788f30af6 0x1b9c1dd889311ee 0x7040d58943113a) (w 0x18442e080250342 0x3fc4cd8053132e 0xa44c6803b131e 0x74013897b0026))))) (q (q (q (q (w 0xf5447f870280d3 0x3dc06c8363103a 0x81c6d388f3015a 0x23630885c10006) (w 0x1d043b28899028d 0xea41d2832901b2 0x301c02d820b102e 0x250c1b4811917d2)) (q (w 0x1a404688f71126 0x265c25d861104ca 0x263401d898f00a6 0x25ec4cd89930052) (w 0xbc0128003003a 0x4e01380ff0026 0x4a00ec637045d 0x1a2c49440138af2))) (q (q (w 0x33f42fc8d4d004b 0xa619a80c8804f 0x322017c5ab1909 0xcc4064403b870e) (w 0x149c0bf876280a7 0x195416f84370df6 0x1a66d484ea80b7 0x4c47e868b11d9)) (q (w 0x25e08f8068811b 0x333204ec47f1a89 0x3e454e40ad825a 0x77417983ee8167) (w 0x234343890281a7 0x107c427408d91da 0x2e605c80c881b7 0x3de324896b0db1)))) (q (q (q (w 0x2d6203ec07d0191 0xda438e40ff9132 0x44625d8b2c8203 0x45e06486e31a79) (w 0x65a08cc2fd0191 0xcbc064412d8dea 0x53610780c8828b 0x3220a8c3030601)) (q (w 0xc840644157866e 0x63618f80c882ff 0x3220c8c3790191 0xc8c0644195870a) (w 0x66e19280c8832f 0x322084c3030211 0xc6406440f381e6 0x41e08380c8833b))) (q (q (w 0x3220dbc32d0191 0x84c06441bd8666 0x71618a80c88387 0x3220e6c2fb0191) (w 0xc0c1a041d9842a 0x77e181821e83b7 0x3220f4c3030445 0x283406441ed872a)) (q (w 0x7ee32080c883df 0x3220fecb9d0191 0x2e8406442038702 0x83e26180c8841b) (w 0x322108c55b0191 0x27f406442138f82 0x86e50b80c8842b 0x32210fcc630191))))))) (q (q (q (q (q (q (w 0xe4c064422387ca 0x8a660c80c8844f 0x322115c3470191 0x32f406442319a4a) (w 0x8fe55780c88477 0x32207dc0fb0191 0x2954064424194b2 0x9263f480c8848b)) (q (w 0x892125c3031a31 0x59c06442258606 0x936181895a82cf 0x292127c3030739) (w 0xc0c1cc40a58606 0x95e181872084ab 0x37520f8c30303e1 0x1f44064425d8606))) (q (q (w 0x99e181839a84cb 0x32213ac2a90191 0x294c064427d98da 0xa4e18186028503) (w 0x32210ec21d0191 0xc0c0b941f783ee 0xa662e380c882e7 0x322038c0710191)) (q (w 0xf5c06442a186ae 0xaa635b80c8854b 0x220a064c4710191 0x14bc01642b38026) (w 0x1bc07a42b58a42 0xb2e1b7827a81eb 0xb3e42d868b1095 0xb6643182d58026)))) (q (q (q (w 0xbd603a858712e9 0x1a0217bca691331 0xb2a17dc6a7039a 0x71c4db42fd8c22) (w 0x14e42a0802c85ff 0x2a8c5fe43018d5e 0x9e626282788607 0x5a2183c3ab0799)) (q (w 0x10a410e41698a06 0x9f42b885d7089a 0x1441228cd4843b 0x122028c44d08aa) (w 0x34ac30a404986c2 0x82c312430f884a 0x13427d420b86e6 0x109c189c44f0623))) (q (q (w 0x2a3c079821512ea 0x262460b847f139a 0x266406584e91332 0xc5467780ca862b) (w 0x231218cc8891332 0x362218fc4ff08fe 0x3c423043219982 0x195401643239982)) (q (w 0x1a1c49843258696 0x14ec29b83248653 0x1dec1fa432d9476 0x13ea197cd4501da) (w 0x112c09a8537082e 0x6a198ca3b0a76 0xcce51d853b0a6e 0xcc6199853f0661))))) (q (q (q (q (w 0x259c2f9814b0bf9 0xcbc3e483f309f6 0x28ec2c98caf0896 0xcb43bd80ed1a8a) (w 0x253a0a5c4ed0662 0x14ec016432d8e46 0xcbe0a585250a36 0x14ec50a86830649)) (q (w 0x146c292832f0be6 0x345455c414b8296 0xc960a586f31386 0x186a197c75f0e09) (w 0xb841f1433188f2 0x382422a43338dd2 0xacc4cc43358bd2 0xcf6376819e866f))) (q (q (w 0xcda12cc1cd04b1 0x81c198434197da 0x2c84136891b087a 0x9b63ff89e51012) (w 0x24ea198c0f919a9 0x19ca1a2c87106ea 0x6ec18143478a2e 0xd4e23f85348697)) (q (w 0x1c521a5c3750695 0x143c1c1435786ea 0xdb6345893886c3 0x2dbc01643779372) (w 0x10145a085251542 0x25643e48079195e 0x15c01843798f16 0x175c6904031889e)))) (q (q (q (w 0xe0627f835280af 0x109c06d844f023e 0x15c09280db80f2 0x25643e4837900f2) (w 0x10141988caf0f16 0x8c1c08df48707 0x1f241bc80db0be2 0xcc4657878b12b2)) (q (w 0x69c5194023880a 0x22244e688ab06ae 0x13fc01640db934a 0xe06657847f093e) (w 0x11442f684a1063d 0x1f241c180790702 0x1014657878b12b2 0x13040dc8562863f))) (q (q (w 0xc41ab883b0f9e 0x1e428580d5039e 0x20ec0f180308373 0x25440dc80db0982) (w 0x240c08f89cd0696 0x108c4d289c91112 0xc7c22a844f0bda 0x1e41bc83830046)) (q (w 0x10140fe89590f92 0x335406a878b0662 0xfd2011ccaf0a16 0xc622a844d00f2) (w 0xfdc228808f04ad 0x256449283f512ea 0x17a43c5840503fa 0x338401140db8046)))))) (q (q (q (q (q (w 0x15c228842705ee 0x10142f480db00f2 0x109c09240db8046 0x17a403c805708a2) (w 0x15e20280db0046 0x114429a808f0499 0x15c1fa846d07ee 0x17a4018847f09b6)) (q (w 0xcc4657878b0046 0x1014492895903fa 0x36843108a7c8047 0x2a3c42a40318a6a) (w 0xc202bc87b1336 0x11fc26d84c709fe 0x1e62f48405089a 0x140466a80371965))) (q (q (w 0x25a431a8535006f 0x220206dc1ad086a 0x1a0c42d41b98d06 0x8c0f1ca8f039f) (w 0x305c5238030849b 0x95e1f885e9080a 0x10940dc824d186a 0x2534092424d8aaa)) (q (w 0x1a1412680570c42 0x15e03c8023080a 0x1e2126c5271a81 0x36e02b824d01b6) (w 0x10143c3878f0249 0x36c29286851682 0x4960158cd481b7 0x52c2128683133d)))) (q (q (q (w 0x15e03c805701b6 0x14d428381ff0b35 0x26940a5825709fe 0x338443189cd1112) (w 0x15c011814b04ae 0x117c31a843481b7 0x36c0538078849b 0x285401b803084af)) (q (w 0x9342f482570842 0xde06d805700f2 0x1e401b8969014d 0x1bb4337403781b6) (w 0x129c2f981ad0c42 0x4c0958435088e 0x101403c80db006e 0x5cc66a40378bd2))) (q (q (w 0x10142758023006e 0x5c26386bc806f 0x16942c1897480af 0x24412d82511482) (w 0x162426e86670cda 0xfdc228844d1576 0x249466a80f107ea 0x14bc29080570046)) (q (w 0x10142f48037195e 0x1e4092833480f3 0x101401b8caf0a42 0xdc0718cd4806f) (w 0x13ac26d803080f3 0xfd42308467089a 0xdc13e85e9124a 0x3812018c079080a))))) (q (q (q (q (w 0x1014018805709a2 0xc62f48037042a 0xc420284ff09d5 0xde34189308063) (w 0x865a680211255 0x1c1a02bc6851255 0x192c10140798dd2 0x150c45540918d86)) (q (w 0x7040d480a7934a 0x36e011886312a2 0x9e40d085290dd5 0x36c01889a51682) (w 0x22240d180a681b7 0x29e011886301b6 0x113a06dc0f119a9 0x49626484a505ea))) (q (q (w 0x36c09282b509d5 0x6fc41d8031080a 0x218c05381b51112 0x36c3e440a78046) (w 0x206018808100ea 0x35408181051195 0x14a44d280db19aa 0x218c01889c90a16)) (q (w 0x204657883b0046 0x2960528a688103 0x8c43184370629 0x335465780811112) (w 0xa9c0a040db9b66 0xb4c49c811d045a 0x1d44dc85a91076 0x232c3e4821d00a2)))) (q (q (q (w 0x249406a802b0212 0x8c43189c9080a 0x9e4040805f014e 0x52c4cc80311682) (w 0xc418080db134a 0x35d2028c0db134a 0x218c06f805f014e 0x2ae44e683750046)) (q (w 0x14413e80811112 0x14606d89a5080a 0x335465780e30631 0x8c43184371b6a) (w 0x85407987c880eb 0x341a040c03119aa 0x1d44d280db8296 0x26642eb8a6880eb))) (q (q (w 0x2d040a5827908aa 0x1440188405134a 0x26842b88a6880a3 0x29c57641058be2) (w 0x49628589cd00a2 0x49e0938c3d1bf1 0x22ac50086890835 0x30f409387a917b6)) (q (w 0x49e4ef849312e6 0x10dc09381051205 0x1f643a08075080a 0x152c4cc855d0f9a) (w 0x8c43180a700a2 0x222415a852f0062 0x2734018812506ea 0x146657850b00ea))))))))) (q (q (q (q (q (q (q (q (w 0x144657854b0769 0x29c0528998814f 0x8c431807500a2 0xf3c1458be8814b) (w 0x14bc30e40a786d2 0x25e2a58096820b 0x149c53d83d90dd5 0x31fc32a853904f2)) (q (w 0x2312092c43705be 0x49429c85411a72 0x341c641258d0e 0x6841ad877c824f) (w 0x341a095c1d50042 0x123c29d812b0b0a 0x221406a86f70a4e 0x149c276845f024a))) (q (q (w 0x123c1ec85848257 0x149c37b8c7d0ec6 0x1a1429d88548283 0x376c095814110c6) (w 0x4ae09286f70a4e 0xcda0a0c3390119 0x2ffc27d41a38d1a 0x34a431381f30cea)) (q (w 0xb84462817304ba 0x1a8c29b8bb9071e 0x239428e89c3064a 0xdfc09581250dee) (w 0x21ac02d41ad8346 0x4d202dc1ad18fa 0x13ec4df8019002a 0x19d430085990c8e)))) (q (q (q (w 0x14fc2b783db03e6 0x1bdc31386cf09aa 0x6c08441ad8a56 0x14dc5dc886f071e) (w 0x7566e489c3064a 0x24c33a82bf0449 0x6b46bb8617050a 0xf6c0b981f1110a)) (q (w 0x91c1be838f07b2 0x7545dc85371bae 0x2fb455c89c3064a 0x1a3c293812d1b92) (w 0x4ac09286f700b6 0x24e34381a280b7 0x24c29b8dd710d1 0x1ce202dc05b0256))) (q (q (w 0x2574442412b96ee 0xe245cb81250c4e 0x49637b805b0a4e 0x237c132844b07e5) (w 0x1c0498ab91386 0xe2437b8527024a 0x18b4016400780b6 0x341c0148c7c80b7)) (q (w 0x150c0bc824e824b 0x17d45dc80bb14f6 0x266400986ef0d2a 0x1c09284370d1a) (w 0xd0c19b40078d0e 0x1e3438007086e 0x1a7c329824b0d95 0x1b2460286ca8177))))) (q (q (q (q (w 0x1fc0398974824b 0xda45fe412d811a 0x5e6426886110ca 0x68e42c85c510a5) (w 0x5242ca89c70e79 0x16dc0378b1b0ee6 0x2ca20d6c1c105a2 0x18ac53641d58c1e)) (q (w 0x84c10a814b07e6 0x7f409c81450492 0x24b434389a483e3 0xe45db869903e7) (w 0x3a40a2845b1416 0xe61a081f103fa 0xec0c881690461 0x7bc09c822b07e6))) (q (q (w 0x3a40a280ad03fa 0x4bc5108158815b 0x64607481450273 0x644056840f0071) (w 0x23201cc34103fa 0xec0cd41f184d2 0x86c24588148427 0x19fc0c6421d8712)) (q (w 0x7660ec808c844b 0xd040c88a0b0159 0x7bc0fd88be815b 0x2f20fdc6ab0aaa) (w 0x3a40fd40bd967e 0x1b201cc039015a 0xe240a280e90322 0xe61a0803900e2)))) (q (q (q (w 0x2b6094812f12e9 0x257c14282bb07c5 0x646588892c828b 0x341a0fdcd590119) (w 0x91e01c84f5033e 0x26ba124c6871259 0x1b9c683424b814a 0xe6123803909ea)) (q (w 0x232123c9e51529 0x4a4421407780ee 0x2b14363424d8026 0x9c479808c849f) (w 0xdd428b86b4804f 0x1d5401b893884a3 0x95e6ab87d70306 0x1d5412dc6870f49))) (q (q (w 0xa8a132c18304ae 0x257c1f3426985d2 0x172c4dc42798dd2 0x6a442b428b8b6a) (w 0x219a151cac3113e 0x215a153c1bb0362 0x218a15dcd8b1b1a 0x2fca15fc8890366)) (q (w 0x151405a42d38d3e 0x37c63084f0816b 0x17dc04642e181aa 0xbd6081874c85d3) (w 0x34a17bc45f1229 0xee419940d389b2 0x1e61dc8078862b 0x187a102c5c90409)))))) (q (q (q (q (q (w 0x6a418343198c0a 0xc1e1b487148353 0x822058c1d30161 0xab407541d38bae) (w 0x246362809081d7 0x2320c4c1890315 0x17d4046418b867e 0xab6171808c8413)) (q (w 0x232171c2e50119 0xb6c046414d829a 0xb96176808c85b7 0x232176c2ef0119) (w 0x17e404642ef8bde 0xc962f5808c863f 0x232198c5d90119 0x179404643338bbe))) (q (q (w 0xce619d808c866b 0x2320dbc1b70119 0xb7404642f185e2 0x226044808c85bb) (w 0x232047c08f0119 0x1fc04640838106 0x1ce039808c80ff 0x2320e1c1c30119)) (q (w 0x8d404642338466 0x8de11b808c846b 0x23210bc2170119 0x6f40464087810e) (w 0xa6014808c837b 0x232130c2610119 0x8f411c408d84be 0x88611e82208473)))) (q (q (q (w 0x7a20efc23d03bd 0x8f42ff41e9847a 0x25611e809484bf 0x15720edc23d03b5) (w 0x7642c6423d8a1a 0x163414e81de8677 0x62c34d429d8b12 0x2b44566830c867f)) (q (w 0xc340ff839e861b 0xc9419d430d93ca 0xd2e009874e8687 0x300a1bcc59f12ea) (w 0x11413f437d8412 0x27d41028b251236 0xeca022c06f040e 0x6dc1f142058382))) (q (q (w 0x216c3aa894884ff 0xb74142437f8026 0x383452742dd85c6 0xe06258855e85c7) (w 0x316062804b0181 0x124414d803303bd 0x38c10940338b1e 0xae015809483bf)) (q (w 0xb32109c07704c9 0x3b41bc426586ca 0xb362a28bee8537 0xe0e10a827d0fed) (w 0x1ffa1c2c7271981 0x97c0c543878186 0xe3600986990d2a 0x64219fc2ef067d))))) (q (q (q (q (w 0xce462143918026 0x7ee01481fa8727 0x310a1cac3911349 0x102c279439780a6) (w 0x5840ba43998a5e 0x85c5b1439b834a 0x113a10bc3310ae2 0x1004275839d86a6)) (q (w 0x152c2a28bef182e 0x10942b98a98873f 0x20456481190c32 0x109c11f8a57048a) (w 0x152c4688215073e 0x152c20082cc847f 0xb362138310848b 0x8fe11f82450706))) (q (q (w 0x6ce1b781b317c5 0x84a122c40f09dd 0x7f2005c00b0282 0xb4463d4213881e) (w 0xe0e18f869a8623 0x5721cfc04d1441 0xac456e415d8106 0x1ca2055c2c50156)) (q (w 0x11fc07b42b18412 0x189c16986c70406 0x5340f840f78d3e 0x13e119804f050a) (w 0x7c66d4852f09e1 0x80e2d680311569 0x2eea01ac0350311 0x27da0c4c333046a)))) (q (q (q (w 0x126408f854500b6 0x5c00d837880b7 0x20a416e40118022 0x164200bc66f0cea) (w 0x36a4311832503b2 0x8ce2a280108037 0x42027c04f04c1 0x8d629d85370e5a)) (q (w 0xde2130c5410021 0x260a03bc0770106 0xa4c4e240838cc2 0xb160e0884a8527) (w 0xde2169c6270021 0x3e00c800f002a 0xf8415682db02cd 0x18fa00ac3bb0392))) (q (q (w 0x6628685130d5a 0xde20b3c4b10ac1 0x6ac43242db8252 0xb945f242dd915a) (w 0xca63418328864b 0x5601d81b70029 0x15142a58a630059 0xe862128335011e)) (q (w 0x421d2c1b1111d 0x2fea1d4c5450a96 0x3dc11943b58c9e 0xea207bc54b0dba) (w 0x190c19982338ce2 0x11aa1dbc2ed0dd2 0x18721dccbc1114e 0x24d41dc43bd83ae))))))) (q (q (q (q (q (q (w 0x2c8440e870f050e 0x43408980650f36 0x1a4414786a11012 0x6ac42640658356) (w 0x25415c43b9983a 0xf060e68abc877f 0x36418280611039 0x1e6c6b38065126a)) (q (w 0x20243a081c11bde 0xd9610283650d22 0x2074388813b0f6d 0x51c147806101b2) (w 0x59c40487411bde 0x1a444038a19047a 0x144c25b40618b9a 0x8f40b780608277))) (q (q (w 0x20243a08def02ce 0x1a444038a190276 0x10fa030c1ab0b9a 0x2ae0558611092a) (w 0xf1649180391095 0x11d21e3c3630d65 0xc5c0b743cb874e 0x20243a08b65092e)) (q (w 0x201c50c81ab047a 0x6ac404806f1462 0x1b0c09c806c82df 0x2282036c1ef01d2) (w 0x305c05a41398732 0xf4e3fa801887a3 0x38021ebc6831851 0x25c45478caf056a)))) (q (q (q (w 0x147c00843d98b66 0x201c50c8c1e87b7 0xf8e0ee8a2287c3 0xb21f2c6871251) (w 0x33c1bc402d815e 0x29e0538474815f 0x33e1e186870789 0x7641fc8439125d)) (q (w 0x1e8c0ef820f083a 0x142c28b87b710e2 0x8f40b38aeb0276 0x13d449981b70006) (w 0x96209dc1ab0976 0x38c0a6818d044a 0x3c0db81df0076 0xcc40ec8c9e844b))) (q (q (w 0x329c4f4892f0c1e 0x894438851704b3 0xf411b842f0276 0x9642b1403d8b26) (w 0x145c11d88708277 0x6ac01e813b0a16 0x24b449d88950976 0xf7201ec1b71252)) (q (w 0xe142a28a5714de 0x29a09dc00f0a96 0xeb43cd89e51432 0x20243ff8807074e) (w 0x6c4053c6910ed2 0x24a4491889506d2 0x2202112c0031266 0x8ee09d8a8f1b3e))))) (q (q (q (q (w 0x1f0a12cc68712d9 0xe1c15b43858206 0x2f1c49b8929125e 0x2e9440e43878d0e) (w 0x38406c87411486 0x19440482c9126a 0x70434882051b56 0x78e0f183d680cb)) (q (w 0xecc1e683ad0091 0x125c22e87830586 0x1e6c2e8823d07fe 0x201c50c83171012) (w 0x4547054049856e 0x8f602d824e840b 0x6c418bc74b126d 0x24ec3f5892313f2))) (q (q (w 0x1514008853d125a 0x3e41de43c58a96 0xf1634383c4877b 0x27e429686e10479) (w 0x30cc1ebc00f0d3e 0x151400883c507bb 0x6ac18b43c58a96 0x21840d8874a862f)) (q (w 0xf9e42b8841109a 0x8921f4cda909e1 0xfbe343892d1b3a 0x14f42a78437078a) (w 0x25b417b85b887e3 0x896343892d044a 0x442a7853d07e2 0xf1421b854b0a8a)))) (q (q (q (w 0x181c17a82da87e3 0x152c643887105b7 0xfce29e892d0a8a 0x21c404482f504ad) (w 0xfcc0d781a7104a 0x1fac4258a290016 0x15142a5853d125a 0x1a1c1f883c3078a)) (q (w 0x24b418b87ea8113 0x22412bc6870a7a 0xc5e1db83288113 0x29a044c3f10112) (w 0xbdc0d140a786d2 0x321c43941a39c06 0x3a467740a7814e 0x14f412b83e687e3))) (q (q (w 0x4404483f10a9e 0x2c5212bc54b0a8a 0x121c0e783f38666 0x206c25684f105e2) (w 0x34c42b080e30a5e 0x201c1f08a19107e 0x21040d181b10d22 0xf1421b854f109a)) (q (w 0x44044825707e2 0xda0d1c54b0a8a 0xbc4107848707e6 0x44343882510e2) (w 0x12b4232854b0a8a 0x28642ae850b0ac2 0x31c40d58691100e 0xf1434888071432)))))) (q (q (q (q (q (w 0xde0d1808904ae 0x1514008801b04b1 0x1a1c3f5401b8a96 0x10dc00d80370347) (w 0x14f4124808904ae 0x6c04480ce8037 0x24dc01e8328806f 0x1aac21b854f0a7a)) (q (w 0xdc00d8089078a 0x6e00d83170d0e 0x13b444380d51a35 0x272c4a7850b1a3e) (w 0x2024590874b0aba 0x174434888071432 0x347c43940378036 0xf60d881a712a6))) (q (q (w 0x30746338d1f054d 0xde2a78037007a 0x1d2c4548049129d 0x20143fa80830006) (w 0xf62e884370d22 0x30c07c8399128d 0x6c40d3894f10e6 0x32d407c81388113)) (q (w 0x22460e88a9054e 0x442a78037007a 0x1a443ff854b0a8a 0x335a01bc01b0ba2) (w 0x1a7c170835b090e 0x22a44a78a3d110e 0x1d2c6f780df1396 0x20243a080030ea2)))) (q (q (q (w 0x1a4440287f50106 0xee2044c5d1086e 0xf404440cf8382 0x14f401b83e7019e) (w 0x152c2a280110a9e 0x14b41f440378036 0x1d2c01e80d51396 0xf9c13180cf0ea2)) (q (w 0x14f427a803707e2 0x152c2a280110a9e 0xf5c4e540378036 0x152c2a280110e96) (w 0x23044d8403d806e 0x3e41de83e906b6 0x69c41e888b056a 0x441eb8c671a62))) (q (q (w 0x2102044c54b0a8a 0xf40448865192a 0x28643ff80370a9e 0x6c2e88691100e) (w 0xd6c46089ac807b 0x221c07c83bd07d2 0x321c43080bd0a16 0x443a585610aba)) (q (w 0x1ffc21b854b0a8a 0x174434888071432 0xe1a044c03d0036 0x152c15a80f907d2) (w 0xf400d84370a8a 0x21fc2858068817b 0x221c25d80c30ab2 0x145c23788a88273))))) (q (q (q (q (w 0x2f409c4257834e 0x95c3ff85450a96 0x201c50c803d0112 0x153c00d85d10d22) (w 0xf7c00c8308817b 0x1a200cc5bb0976 0x95c41f82b50a8a 0x152c2a7803d0112)) (q (w 0x1a444038a19017a 0x41209cc01b0ba2 0x23cc185835b01aa 0x206c09c8859040e) (w 0x2184420883f1a62 0x2240d08257017a 0x1514008854f007a 0x28644048b210a96))) (q (q (w 0x6c2e88691100e 0x272c6548886807b 0x2263a8874b01be 0x6d40d58df705b9) (w 0x5aa044c13d0112 0xc341ad818716d6 0x3c400c88a30ae2 0x6625d83e9027e)) (q (w 0x143400c80ab1141 0xad4609855907f2 0x2c743a58be7013e 0x22a440f88670976) (w 0x31c4044816f151e 0x1fd4041803d00de 0x2c844f28afd1432 0x1ffc40388050ebe)))) (q (q (q (w 0x153c34880031012 0x152c2a2801108e6 0xdc00d85d1086e 0xf61f88cc28033) (w 0x152c2a280110032 0x272c16e874a8107 0x35428583e88113 0x15142a587510aba)) (q (w 0x286400c84f504c6 0x17440418691100e 0xad410740ab8036 0x119405581ab10ce) (w 0x36a44038a190112 0x87404182630d22 0x13d401b801907e2 0x152c2a280110a9e))) (q (q (w 0x30ca00cc01b0ba2 0x152c2a2801113f2 0x251a041c019006f 0xef41f4835b1182) (w 0x124053882701f2 0x15742858561097a 0x279414988071432 0x6c2e886910ffe)) (q (w 0x1514008801913f2 0xb0c1d940498a96 0x124426408986d2 0x1f941368089112e) (w 0x153c14987670f06 0x644fc865508e6 0xc2a585450022 0x158425787ff13ca)))))))) (q (q (q (q (q (q (w 0x201c50c855d0a1a 0x20c00d85d10d22 0x22607c8cee8093 0x44044868710e1) (w 0x29e643854b0a8a 0x31404a802b0529 0x34c0ee809f0157 0x29c41f881b05e6)) (q (w 0x12b425e850b0092 0x442b0855d190e 0x6421b854b0a8a 0x174434888071432) (w 0xbaa024c0830036 0x99c4f982730e4a 0x136404f852f01f2 0x69c0d8882710e6))) (q (q (w 0x29e0d080111a62 0x14bc07c83e91141 0x30741b482a71182 0x2132053c011014e) (w 0xa42053c0a70546 0xbdc33a887f0c1e 0x21c434588810c86 0x174434887ff034e)) (q (w 0x94c26c82f30346 0x1514008854f0112 0x64374801b0a96 0x27c29780aa817b) (w 0x20fc26c82f301a6 0x210469881a71036 0x1240d080a7017a 0x1ffc4038a190106)))) (q (q (q (w 0x10dc2a7853d0d22 0x644fc801b0ba2 0xf42a585450022 0xf62a585450022) (w 0x24ca024c0451141 0x122041c16f022a 0xfa401b8083114a 0x157406a80d90a16)) (q (w 0x152c3a88b651bde 0xc00c854f0a8a 0x2024590875f0e82 0x201c50c87ff13ca) (w 0x6c2e8803d0d22 0xefc01589208093 0x34c04f852f018a 0x207c43384d905e6))) (q (q (w 0x6840da81ab019e 0x98a015c13d0022 0x12406a850b07d2 0x31c401587510aba) (w 0xf434888071432 0x15142a584f50032 0x6c2e884370a9e 0x214a00cc53d0492)) (q (w 0x262a00dc865182e 0xf92015cd1f0166 0xfe4246403d8032 0x13cc4a0897f161e) (w 0x6407c80b307d2 0x152c2a280110a5e 0xe041cd40499986 0x1f541d687cf0e8a))))) (q (q (q (q (w 0x145c1b488af0e2a 0x6c1d0803c8107 0x642a585450022 0x29c2a783ee814f) (w 0x330a053c53d0652 0x29e19480a70742 0x2ae174808f157d 0x89205ec01b1316)) (q (w 0x44055854f0a7a 0x73a055c54b0a8a 0x1004268844d084a 0x2f4055885305d2) (w 0x151400880a713f2 0xe72053c0190a96 0x2ae36f8d4509f2 0x152c2a283dd0021))) (q (q (w 0x3166438878817b 0x1514005814105b6 0xde2078c0190a96 0x10040478d570156) (w 0x2c0a082db01e2 0x152c2a280110a7a 0x29c05e8cc30d56 0x2a5c205897e814f)) (q (w 0x33bc4c384eb01aa 0x21e44fc852d06ce 0x30ca055c9411316 0x4401580ab182e) (w 0xae00c854b0a8a 0x25041b48deb130d 0x20aa055c02b0032 0x25fc1fc820711ce)))) (q (q (q (w 0x14bc07c839909e6 0x81c54840bd86d2 0x4405e80c481e3 0x2f600c854b0a8a) (w 0x4165cc82f710ed 0x444a080ab017a 0xac00c854b0a8a 0xc3c04e83788057)) (q (w 0x276200818301ca 0x1514008802b0652 0xda45bf40ab8a96 0x3962128836817b) (w 0x100405584d10652 0x152c2a280110056 0x20fc12387928057 0x214c60b804902f2))) (q (q (w 0xac00d884d06d2 0x15140088019014e 0x3940e7401b8a96 0x64429840109a2) (w 0x1262a585450022 0x12443085cd0035 0x30d200dc0a70056 0xf5c00c898b013a)) (q (w 0x152c2a280110036 0xac45984b48057 0x6c1eb80191316 0x3c2a585450022) (w 0x23cc643887e8057 0x152c2a280110166 0xdd40dc40498046 0xf4059809d0092)))))) (q (q (q (q (w 0x151400880190e46 0x22406240498a96 0x642a585450022 0x2744598328813b) (w 0x6c053802b0092 0x3c2a585450022 0x69c44b401b9986 0x21e2015c2a710e6)) (q (w 0x6461081a70112 0x1262a585450022 0xae40aa809b0535 0x134c227842709f2) (w 0x100405982530116 0x1514008854f0092 0xde2024c1a10a96 0x13627d844f009a))) (q (q (w 0x134c09d8a6f05ea 0x69c200881b107e 0x1244208853035e 0x1514008854f0036) (w 0xc4a00dc0190a96 0x38c0fb8a5706a6 0x1004677827d09d6 0xfc44298215182e)) (q (w 0x1514008853d0036 0x6e00780190a96 0xa3c0858a350651 0x157428584f301aa) (w 0x6c34888071432 0x152c2a280110802 0x13b4191825c8093 0x113402c808708fe)))) (q (q (q (w 0x10042128a3508a2 0x8ec2264087801e 0xf6426880310406 0x100402485a9010e) (w 0x1514008803d182e 0x12600d813d0a96 0xb444c589f9130d 0x2554032836506d2)) (q (w 0x4145e340659306 0x30844a080650113 0x642a585450022 0x78c61940658036) (w 0x42c51a84fb0276 0x142c27980d5051e 0x1a444038a190aba 0x305c00d813d0032))) (w 0x124032808b8802 0x26e2a585450022 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012062339038109700),(1,67),(2,19647332235236435579551764),(3,9335079445721493610551),(4,1805979735667294212),(5,968380033025499176),(7,163),(8,14631420108),(9,2040039),(10,7121172883013231869992),(11,348490354683560364252417915683244256739490),(12,14429397065),(13,118205620953112),(14,381133200089176659812239535760146604113924),(15,1261025489527685125),(16,117658347577367),(17,15369576601),(18,13422616648),(19,616562146253667680506291388469),(20,136901613223976),(21,864778000343506977),(22,76473413572741698684666062),(23,309519165776233375327597371445),(24,16175112393),(25,4787215711312213236697871264686121),(26,341682879392931489153389172321178008846469),(27,132505580568697),(28,12953264180),(29,106115556941876),(30,14430044281),(31,636377351706632984446465417281),(32,37783101282034713646080029),(33,80273342496881),(34,284377895766299539827196684444626906325016880376594436),(35,123155973406775),(36,7932644940579890069536),(38,64987437555153371221082244),(39,4705979597358883394684320961953832),(40,1135043460908785784),(41,136902151184436),(43,14362288182),(44,70126220915305778919956615),(45,77380587588827383294599330),(46,69823804943402543954854023),(48,20771641885507841357924629749487099929),(50,64987142366673457379713065),(52,125908847116494),(53,9150485859658302169097),(54,9482765982802283536436),(56,138548733771828),(57,79723788034088),(58,1117018615159128116),(59,84122438541352),(60,137455128289455),(61,20771337619650504671431755893536186393),(62,3732404118460760474107254697328692),(63,79723788017704),(64,125907571359796),(65,11419241678047238034227142746820902136955636260884),(66,29319845655349634978226196),(67,4706091022239727576340185552953384),(68,8043703764020259266601),(69,532376181757104878319093325856),(70,6789194543930004275240),(71,110511187370024),(72,5132046386948660105942762339450932),(73,1753143),(74,7379382251952721133609),(75,1139542662489784535),(77,64986846899003358634745888),(81,72845898136035275568423069),(82,136354811420792),(86,9150553418602596302968),(87,8523427206779433435268),(88,4462608014786254088084278891085960),(90,16107888844),(92,15100780596),(93,5192923328738741700998736051929141),(94,864776898751209525),(97,126035128889807458126962729),(99,111225344855152483302187025),(100,1085494519158644788),(101,136353871921272),(102,124259512000659),(103,7932964726392955871257),(104,20771337619650504671476792990126907417),(105,8892253987565024190600),(109,16644841673),(113,10537312308),(114,8892371093253386739908),(115,1026938925963518100),(116,10268876852),(117,279805884528803071295477833760),(119,3726571094801333297157),(120,4612140935319623376925),(121,10000425012),(122,279803768724151291762180300820),(123,1139543211305615412),(125,6789122479187865673780),(127,8052809881137044388154088483864581),(128,1265580219130355732),(131,10000310324),(132,5756068780064155664437),(136,106691873013579375486484548),(139,136905372147764),(140,12013690932),(141,4612194980714175078429),(143,139104328851662),(144,1139542662623977665),(145,117660630065216),(146,77380587633869427754631340),(147,86871620378757),(149,1265570875899158596),(150,9150242665829321605160),(152,8052809881137044388154088483897365),(153,131955824656414),(155,117658348617879),(157,118210990497949),(162,633900865099130606520534139042),(165,15101255881),(166,95118829191208),(168,102266595065909),(171,136901614051380),(174,6789122479188067000360),(175,532345652543052176969934569497),(176,2150128559605231334346751075393563),(178,532348372884477288111176679449),(179,1585329197751590944),(180,995397782834741403),(181,102265185853586),(185,702645114753835061),(191,828760198978109492),(192,2150158270771006118239077379776518),(193,127008022667399),(196,1085494518957334568),(197,136901614051368),(198,846777896961998900),(199,1261090910469521416),(200,15436873824),(202,106115557072948),(203,846774597487591476),(205,846777896022474804),(206,103916265185332),(207,140754199715892),(212,11806208971389683359769),(214,279805582297348167637781389332),(217,37783101282017119312257049),(219,106115287646248),(222,101715093651496),(225,90718635196456),(226,98417364869172),(227,16107044967),(229,136904767930422),(230,12550823988),(232,4462669912998103529001676059066508),(233,76171182113334441025282181),(234,71633024271780577085620256),(236,125905154768936),(237,864792843481686057),(239,869295894159401012),(242,37782658398028115235643424),(244,1026911433608568873),(246,139100905775156),(247,14765203508),(248,8449590683741197672596),(249,16644833376),(250,1139543210634780829),(252,70126220901798828530000025),(253,136904566013992),(254,13154590772),(258,10330424396301230874632),(260,136905372803112),(261,4612194981816908029997),(262,1022420481855488052),(263,120959433678900),(264,125357748543540),(265,125904350126132),(266,13489971252),(267,127008962027560),(268,9298167939323382669445),(269,139102986444852),(270,139101979811892),(271,869298640253255708),(272,1026915284114505769),(273,8892199939422029086772),(275,9335137974922920607796),(276,14765236276),(277,7268863942936511954996),(279,252559716987521837668862312452),(280,968358592548855860),(281,9445818464106941440176),(282,1153054010859249824),(283,127004801294376),(284,95668719894569),(286,633901773896658347769705537698),(287,8265109729453152141364),(288,140754468184116),(289,1139536612759691426),(290,15369142405),(292,15033376864),(293,136352931709028),(294,1121514518138265747),(295,9445872513900076630236),(296,14020088505352818434077),(298,7084410015748688412725),(301,16644882487),(302,5756068781163868618805),(303,8855486620552901754921),(304,15101280460),(305,8412152194057900466201),(306,11806425149670294986797),(308,72846488364282292471103628),(309,11806208975238309601309),(311,1085494517279801510),(312,32038858770779428822024222),(314,8597083561640567406644),(316,72844901921767358175920288),(317,309519165960660268824102510624),(318,13154541620),(319,77378373754336014173110312),(320,103366442246196),(321,1000352269719158943043914375200),(322,102266259734690),(323,96725429056282854917668884),(324,1711436584655921197),(325,1117019159009239113),(326,1878069770264682541),(329,1711506409751666741),(331,42540427933789595410040237834620043424),(332,123709756219444),(334,70126147164355527891656745),(335,1711436585126076507),(336,138546787024920),(337,1008893188150665249),(338,103365100068916),(340,1013422629590343732),(342,106114751766568),(344,136905372401704),(345,16711860310),(346,131956228079773),(347,206716306792489),(349,1008892088639037473),(350,29319845686869884097708052),(351,9150287705672744706081),(354,684600474036781089),(357,309519165960660268822827368477),(358,118210989990023),(359,15436283928),(361,1139543212782469326),(362,16711352344),(364,10201530392),(367,136902150586440),(369,76473450452714096868393024),(370,106114751537192),(371,136904768167988),(374,132504104607784),(375,136904835899432),(378,119860593139845),(379,1085494519159013581),(380,106390084321065883868045337),(381,15168135220),(382,309519165702405851790893645853),(383,16108011632),(384,131956496474260),(385,34154552751087973879250964),(386,8782540869556344792471200375939080),(387,1878069768452743188),(392,279805581116707001826910928918),(393,7933036810931808010375),(394,1085473625686343855),(396,4095636594410358423596),(397,140754200436937),(398,29319402933491865948987414),(399,136904835670056),(400,74961518288809287799062648),(401,66498484149187421605634182),(402,58337681405931762861875240),(403,307042076661112988414421516332),(404,1884281),(406,131948912115776),(407,589386341539979826604579982953533270966276),(408,128108608659496),(409,132506789404712),(410,128108608430120),(411,14362280022),(412,136902151184424),(413,8560320698773867495464),(414,1139547611096883252),(415,136904566841384),(416,1753174),(417,8892362092100639424552),(418,1134992872098414645),(419,37782916796559235733495828),(421,136898996650116),(422,3164432269724704623774054180462616),(425,9298167940976811319452),(426,1117018059497611305),(427,1878069767647240212),(428,477901681245503284826908868729),(432,2150175606465101724096830399414301),(438,16643981415),(440,11363433064927097757716),(443,16644882552),(444,9798992004),(446,16712081448),(447,136896043286552),(449,136902688047144),(450,125908846616709),(452,139101174472756),(453,869298643609600157),(454,9445854494003203473561),(456,16711942240),(457,16711688232),(458,15033368672),(459,16711688244),(460,125907839983764),(463,14429528199),(466,29318849472630557497352212),(468,1761484),(471,139104932995273),(474,1044962122311000199),(475,1085494518219284520),(480,124259512311860),(483,1711436584052023349),(485,3925101313739088660782903041346037108388921375),(488,139104328802505),(489,4739078514648672952913756274100571299570466860),(490,2150098843603716459575852614696964),(492,41875550215044411564492860512256040985),(493,139103053660364),(497,39881383643390443759082513017571754120),(498,13422764104),(500,1031445275578318996),(501,8560226109437932413063),(502,14765236377),(504,13758570548),(509,13134644787616005333065),(511,11806479192865621934111),(518,10330505474288394600455),(520,1026932878649892996),(533,1085494519158989007),(537,1035946125218201734),(542,1711436585125765173),(545,869298643609600052),(548,96718677692073663508422681),(549,123709488201863),(557,125357748551812),(558,15053020595190753755202),(570,58488567378209362339718681320772436000),(571,207264452149280),(573,136349643104280),(586,13577312604388730724423),(587,1585320400450560032),(593,1044962122311327951),(596,140754468593854),(602,16913318012),(603,12987016787981905797152),(607,4612100378732580282393),(613,139104060407996),(623,309514328670786163637647212552),(635,4612172457768235859988),(648,136905372770497),(665,9445872513899338244253),(675,15436677192),(681,34155733401262084791279648),(694,689119468974743604),(697,15436906723),(702,37783101264017566357487648),(706,1139547610292166844),(773,1585388571379499040),(779,1067478469435760772),(780,1135030266030686356),(788,31435650307131916048015368),(791,34155733401248888772567060),(795,10330505465492771381255),(799,500914421643819640010504582637496452988972),(811,1387177409069359124),(820,1085495616254386338),(824,9445818464106941358256),(828,563000535318700052),(848,4464580457792821952520),(870,3800484180133484503060),(900,9335097462319832473764),(901,1751958533056086060),(902,131956831289399),(903,1823994134176776196),(906,229252201357332),(908,2892105),(911,1135030265829359764),(913,131954348261448),(919,1080990367828746281),(921,139104932995301),(923,1135037413527888044),(925,3449113),(928,3547417),(930,3514653),(932,3547423),(933,544997683828957216),(938,16711688345),(942,3837377668280903606292),(943,3547433),(944,4612194975767178092576),(946,1783483730447679532),(950,307041169708493860410606764060),(956,1031442525993869471),(958,2213847997219260776468),(960,3547447),(964,31435650392705809278074888),(965,13490135173),(973,3547457),(974,126457259958344),(975,31435650338658765123092488),(976,126456722620471),(978,136354877866039),(979,3318109),(984,136904298733752),(987,14610298737421724516418),(989,14698127508),(994,9150670546281123864696),(1002,235299515310100),(1005,3416421),(1018,3481969),(1022,16912449632),(1024,3449209),(1029,138553901154359),(1050,8486403073003550941265),(1064,1134992872366907445),(1083,1026930674324283433),(1095,19647258425753687946420244),(1100,14647043593583743614985),(1111,563003284097843229),(1113,8892371087755358773410),(1116,1000352269977598010409617891360),(1117,2292169806060213014473984528556040),(1121,1026940576237944980),(1122,1117012568181407864),(1123,1035953266741813289),(1125,74960817064825511073480744),(1130,1950141653927010324),(1132,86321931657268),(1133,136905372770529),(1144,16107880560),(1145,4612194980714644938793),(1160,136353804386328),(1167,2150098845719631791801134525636612),(1171,8117414157133615865989),(1189,4612122903329061986333),(1195,262470492037476332793191841836),(1199,106115691282594),(1202,16980582584),(1210,1116972980930379896),(1249,16980385925),(1255,11806208974138932191261),(1257,626473226892776309469433274421),(1259,154487894016032),(1260,1026940575633965204),(1262,108313439240333),(1264,3383607),(1265,18740379517029239962648584),(1266,3416445),(1267,194072191664188),(1270,19647073881740212246355976),(1272,900806791725064255),(1276,16980517069),(1281,833250051756654632),(1282,139104932954332),(1283,118210788794503),(1287,3121473),(1288,139104932823228),(1292,3514721),(1293,16980582632),(1298,141295566651456),(1299,10330613570575056158737),(1301,2892097),(1306,127008023060630),(1308,29319845686885279139627028),(1313,14647012049144898576388),(1316,309519165702428384634585186336),(1323,7933005284632488460420),(1325,136355548889175),(1327,623994626140793147029368209580),(1330,3416373),(1331,117661166936136),(1335,112713432014995),(1340,257515709381282286892631638024),(1341,16980385980),(1345,1085494516742758562),(1350,563000534983155732),(1351,563003283292266521),(1355,279804976653788186213557207060),(1356,124259646791858),(1357,123159731503134),(1358,112713432014996),(1363,1121498015665127448),(1364,31435650338658765257310216),(1365,37782916796576829731733536),(1366,309519165702428384634584989728),(1369,136904567234744),(1372,16980385988),(1376,111225344855152482161532969),(1377,711652310518341665),(1385,14905446628856175190060),(1388,13134545706772720951337),(1394,1080989263283986486),(1397,12987016787981905764384),(1407,1085494517682479270),(1410,9187491968584946090036),(1413,14765236371),(1416,126458870366263),(1422,99136086609449551411879961),(1423,16913277052),(1424,3547445),(1425,11437274089914821238809),(1427,15034138720),(1428,34156213174255431157678112),(1429,14020088505352482988085),(1432,141303955292272),(1444,1261089811427696662),(1445,112163609108552),(1449,761877),(1458,10330505466592283009046),(1468,1711436585461260333),(1491,1080989263015518249),(1492,136353871233054),(1495,1445724207446794300),(1500,16980385940),(1505,1134992872366907446),(1506,1387190607235522613),(1509,9150670547930928717944),(1511,1878069771674361916),(1513,279807093712985176152765308945),(1515,2398346974700163596320),(1516,14765162565),(1518,106389641527147772022104089),(1526,1753209),(1534,11806425149670160670752),(1536,138553901154391),(1537,16712081640),(1544,9445872512798282973304),(1547,16980222153),(1549,1139547059596632184),(1550,118210385412126),(1552,118210922348574),(1557,15975159608603635302422),(1559,9445872512798886953080),(1563,1802261),(1570,111225787599528250737033264),(1576,3579028655863706583048),(1577,5497566627111914119176),(1579,9150553421901131186296),(1587,138552894521374),(1596,1044949476249747589),(1598,139104932864184),(1599,16711950520),(1608,7932928701997742358663),(1609,828750302635262087),(1619,1589839395522650204),(1620,16980123805),(1623,15369732297),(1624,13134590746619634556964),(1625,137454457495730),(1626,4612194980714980483113),(1627,1802373),(1629,10330613566177009647636),(1631,11806479192865823432736),(1632,120959769223301),(1634,1085494518957596873),(1640,1153060609606557853),(1641,136349642842136),(1642,15369576596),(1643,1139548160517439645),(1644,16644751480),(1647,14430101654),(1648,16712081609),(1649,9335137998564367016093),(1655,1679508),(1662,16712007905),(1663,206716307120201),(1665,136905372737720),(1667,2031830),(1669,11806353092075787255839),(1670,14429773959),(1679,16979828889),(1683,8855473093258928529472),(1690,111225344864159681416273961),(1705,29319845686888028388589600),(1707,968375085223272584),(1714,1884247),(1723,1026935627428962436),(1725,140754200338633),(1726,10330469431197724491796),(1728,9150666049822886010953),(1737,29319402933505060692500500),(1747,30528070408617470642561044),(1748,125908712800453),(1753,2031703),(1754,16643981399),(1755,17281931537025513845581263512430354440),(1762,16712081637),(1766,1607818055877165076),(1769,126454038454296),(1772,8486511133003174191143),(1776,8486204919017993150497),(1779,126456722808896),(1783,10330415394599735599109),(1784,11806208965891655467037),(1788,15089733919008555704326),(1798,1157564208629350464),(1800,15435751478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf642b881d30539 0x100460b801b174e 0x16a42a585450022 0xc407288c6813b) (w 0x100404d809d09a2 0x1514008804900ca 0x22c01e40658a96 0x22e2a585450022)) (q (w 0x1844c581210f39 0x308402480650e46 0x6c00c898312aa 0x5dc03c835880c3) (w 0x124433d867f02fa 0x188c1f480a30066 0x152c2a280111b52 0x121c2784033801e))) (q (q (w 0x26043218a830cea 0x81c185868301aa 0x2a3c43c803312fe 0x12b403086e9006e) (w 0x28642ae85610a16 0x1a4440488071642 0x642a585450022 0x3c02480650036)) (q (w 0x152c2a280110112 0xc446340338092 0xcc045809d1166 0x151400880650092) (w 0xc4a019c00f0a96 0x4ec54e832309a6 0x219c40f84010a5e 0x6d40df81ab1842)))) (q (q (q (w 0x152c2a280110a9e 0x295c0264037801e 0x13ac13e80e306a6 0x85460b840119de) (w 0x6c01b8033007a 0x152c2a280110a7a 0x21a00cc00f0032 0x64124401b866a)) (q (w 0x2c8414340198a7a 0x27e406540338f36 0x59c51588b8807b 0x7044e08ba90756) (w 0x1e9c68f88631392 0x1aac3b685191272 0xf44b989c102da 0x12423980ca8093))) (q (q (w 0xb1c18c81d48093 0xf34132835d13a6 0x1f643cd869f0792 0xeac49c404d8ac2) (w 0x1342a788ab00c3 0x218c0e083770b26 0xf444c484bb1a3e 0x128c016404d9392)) (q (w 0x16a46c0828b0ae2 0x12422c84fd009a 0xf44e483d11312 0x1bb41048694805b) (w 0x121c5024049805a 0x1582026c4eb016a 0x13ea032c4bb0222 0x158420987d911aa))))) (q (q (q (q (w 0x132032c4bb00ca 0xb6285802d0092 0xcc135891f0285 0x1f64033879b0e82) (w 0x153c2b08c511156 0x37c0dd89731382 0x37c1b3888e8093 0x1a041a78150809b)) (q (w 0x60c24385730996 0x337c1bc88c51b52 0x1a7c05680ed0a8a 0x22627584ed196e) (w 0x12ec044804910c5 0x272444483d11312 0x92c4c44049807a 0x22e4dc828b0b56))) (q (q (w 0x26e076818306f1 0x126016850b0091 0x152c502854505a5 0x2ec3198254813b) (w 0x281450886db016a 0x332051c09d0026 0x32bc053c0110ae6 0x4242198cdf182e)) (q (w 0x122055c25d02e6 0xf0c285802d0146 0x1261f68862805b 0x290a002c1310009) (w 0x1edc002810d01fe 0x1e6439d8a19092e 0x7041b484490f2a 0xc8454e88c4800b)))) (q (q (q (w 0x2ce3e2854b0a8a 0x25cc4e080610009 0x162a030c9890092 0x1845d440bb8662) (w 0x354447893880c3 0x152c2a288c5153a 0x1845d480c58362 0xda4289850d1112)) (q (w 0xb428589cd0a2e 0x24bc2d5806480c3 0x36a449b89311252 0xfe400985450a96) (w 0x212c27680d509d6 0x192066c4ed01f2 0x22a4451889b0b6a 0xda4009888f1082))) (q (q (w 0xa8c06685550546 0x35427583f90aaa 0x3362a784ed01f2 0xac433888f10e1) (w 0x354066854f0786 0x2d2015c36909da 0x145c01540cd8802 0xae28584eb019a)) (q (w 0x24ea032c1c100c9 0x21440dd8c67111e 0x19443280f91116 0x262c4dd89cb0b6a) (w 0xfe406a80cd0056 0x4c28584eb09da 0x19617786968057 0xdf4030802d0055)))))) (q (q (q (q (q (w 0xda42a9402b80c2 0x37bc48f402d8382 0x1f642578741063a 0xeb40e083cb12ae) (w 0x2f5a002c005074e 0xda400282c90402 0x1860e089731382 0x39621582f71189)) (q (w 0x24e406889af0f4a 0x272403088ab0a92 0x1244c489c1005a 0x315c51a8376805b) (w 0xb466080c51156 0x2582016c3691112 0x81c002896f1b8a 0x1bc31784df0402))) (q (q (w 0x373456c40058382 0x36a44bf8049840e 0x144c085450a96 0x4c1b4888f1266) (w 0x522002c3f90382 0x1444d806f0202 0x70427584ed01aa 0x144c286802d0a9e)) (q (w 0x16285802b0a2e 0x1862008ce10169 0x1434016800509d6 0x142c01585170a26) (w 0x220407c885a800b 0x216407c887e818b 0x3fe6e280b481a3 0x3fa080c54d0ef1)))) (q (q (q (w 0x12406881058816 0x13b41fc80d5018a 0x14009836909d6 0x145c289850d005a) (w 0x1f62002c02b0a16 0x36dc317402d860a 0x173c16884bb00de 0xf41e889c91312)) (q (w 0x144e6802b0382 0x34601e89c8818b 0x198c69a863d064d 0x1e5c53287f506e2) (w 0xb4425d8bfd0f26 0x4362de81bb06ce 0x2944c4897301a2 0xd9c1fc8049135e))) (q (q (w 0x26e44e68d1f1112 0x35404d85150a1e 0x13b465b888909d6 0x2734015850b1a3e) (w 0x1260628863000a 0x364c42d8d1f0145 0x4c1e184ed01aa 0x14cc05a40c58976)) (q (w 0x2602088c69f0db6 0x26ec015850b018a 0x12400989b7000a 0x4c00289bb07a2) (w 0x142c4dd809d0092 0x3160248013000a 0x21940d680611315 0x272c27584ed01f2))))) (q (q (q (q (w 0x1b6c088824e80c3 0x142c03081118d3e 0x434202898a80c3 0x143c0dd8a971362) (w 0x222c42884eb0a2a 0x18428589771396 0x4861e180a2821b 0x2d4c030810d0a16)) (q (w 0x31402480050056 0x1a6407c81da80c3 0x18432a8b3109da 0xf0c01580050092) (w 0x32dc055410d8a16 0x10ca055c01309da 0x32dc018817304ba 0x4c05589b109da))) (q (q (w 0x1a6c01f86948063 0x26c427585e70202 0x1d72018c0310242 0x13ac27683f901aa) (w 0x142c08680310b62 0x31402480050056 0x14f41ca400580c2 0x29a002c0050057)) (q (w 0x10cc66f8caf0802 0x32dc0b9825d0212 0xc600984eb09da 0xde42b580771921) (w 0x13b465b869901da 0x102c225403f8316 0x1865d789ae8093 0x216441984bd02bd)))) (q (q (q (w 0xdfc41a815e814f 0x10dc00980a70d9a 0x31608880a2814f 0x2740628ca90155) (w 0x1ab4095409d8a16 0x248c08a877d0286 0x251c20089410b5e 0xfe406a8da90022)) (q (w 0x33c60e85450a96 0x254c4a484eb09da 0x29a055c0130a16 0xe2c13482790342) (w 0x34c33486750c92 0x185c2088d770912 0x7a434a831b0b52 0x195428886fb05be))) (q (q (w 0xd2c1cf84eb07f2 0x3540188b0b196e 0x29e007850b09da 0x97a062c10509d5) (w 0x1b9c05a86950802 0x142c27580a7018a 0x10640c040a78026 0xf4c39e40c5882a)) (q (w 0x3b63be814306c6 0xe4a080c31f0d39 0x2162053c0ab014e 0x1a546d485a90eba) (w 0x15142a583f901aa 0x13ac27683930dce 0x142c04e80a7109a 0x8f204ec391000a))))))) (q (q (q (q (q (q (w 0x142c512869f007a 0x1aac04e800512a2 0x40a340a7801e 0x1fc05840019132) (w 0x3c0e489270132 0x20ec035862880ff 0x5ac0c240ab9312 0x774493809906f6)) (q (w 0x1e7a006c103001a 0x20ec03581bf17b2 0x272425d810300fe 0xe1466089891b02) (w 0xb5c05b80aa80d7 0x1c2c4ab876f092a 0x10f462282ab0512 0x1f3c3e989e50fea))) (q (q (w 0x22ac0d58b290ac2 0x2704002895100d6 0x1434289886312e6 0x272425d89af0c22) (w 0xe1466089891b02 0x29c4e685171112 0x1ae285809d134a 0x354278840b0195)) (q (w 0x15843ec87410286 0x12ec45581150356 0x11d203fc9a51392 0x10f4622865d0556) (w 0x27943fa87d916f2 0x12ec39c873d0e82 0x10f40b140998c22 0x2a43a489e50326)))) (q (q (q (w 0x59c1f187d90f9e 0x2422e87430926 0x18c06c82e51bf2 0x51c0a1883b00be) (w 0x18440778099144e 0x10dc03f89af1b02 0x272444489731382 0x4544d281ab139a)) (q (w 0x12b407640099156 0x232c06a820b089e 0x2a7420089b90116 0x26bc462801b14de) (w 0x14409d854b0a8a 0x25cc28580091312 0x6ac4e4850d0a26 0x22ac4318939022a))) (q (q (w 0x145c444806b0a9e 0x25444d280a7139a 0xdda004c09d000a 0x2544004805f876e) (w 0xc72004c09d000a 0x22ac49c81ab022a 0x18e4e484bb0a9e 0xdc0858b491539)) (q (w 0x30c27d88c50e72 0x152c2a289af06aa 0x18c4c480510276 0x145c44489cd1392) (w 0x314c1f44037939a 0x142c059898900de 0x22242a788ab0356 0x31419740518a2e))))) (q (q (q (q (w 0xc7455487d90226 0x3840d5806f0ac2 0x81c03d8c5101b2 0x25cc4e08051135e) (w 0x2624037850d0a26 0x22ac0d5850b0166 0x14628b88890a9e 0x27c060804b0129)) (q (w 0x774179800d01a6 0x14425684bd1076 0x153c06585450a96 0x2cc4c4800512a2) (w 0x22244318009006e 0x269405389cd0a2e 0x19c2006c09d0a16 0x26e432183a91506))) (q (q (w 0x262400685a90b7a 0x2401b80b30dd2 0x29c4e685171112 0x2744d2895110c6) (w 0x2600780050a16 0x3629b853b00d1 0x337a004c53d0011 0x26c1bb4037815a)) (q (w 0x8d2025c00901fa 0x12c27640518dfe 0x28c4a9404b8a16 0x251428588730a2e) (w 0x240258755000a 0x16004850b07da 0x12004c68b1245 0x32bc4d740058a7a)))) (q (q (q (w 0x2bac12889890c22 0xd5c59087cf102e 0x289434f823c8097 0x18e00786ab0786) (w 0x6d4002804b0611 0x2622025c37501be 0x12c4e440698afa 0x22244d28063139a)) (q (w 0x152c08f404b90c6 0xd1a025c04b00c7 0x1a405289af0c22 0xdd406f81b5000a) (w 0x218c444804b139a 0x12e65489c9134a 0x18fa034c1ab1751 0xabc0cc406b853e))) (q (q (w 0x22643b283b10656 0x27941468147078e 0x3643c087410e92 0x2bac15e87d90f9e) (w 0x32a03fc1150976 0x262419a8545010e 0x142a788ab00fe 0x218c4e489731382)) (q (w 0x273443187a500d2 0x17c49c89a50096 0x14bc29080108097 0x1514297801080bf) (w 0x273203fc0b30a96 0x2b4c45c408787a2 0x103408780670e1e 0x70415e80330292)))))) (q (q (q (q (q (w 0x1f643a0879b0976 0xb1c00e403397ba 0x2ea40d48b230d16 0x1e043a080e101b2) (w 0x7045ee87d90f36 0x25444e489890066 0x144e08973134a 0x19e1b4857c803b)) (q (w 0x44345801b1371 0x218c00e854b0a8a 0x275a00dc9390096 0x142ae401d800a) (w 0x27341b489e70382 0x26944a88005007a 0x2560e0855c8117 0x218c025808b0035))) (q (q (w 0x12e07a89888037 0x2944d7811b010d 0x22240da80df0096 0x6c4d28863000a) (w 0x152c0f840879392 0x1142a289af0196 0x1d7c59089e516ca 0x3643ec87cf0e82)) (q (w 0x12c57580d501c2 0x26244b989c1000a 0x218c65489cd00d2 0x21c4e4801b134a) (w 0x134c1898134808b 0x442a78a6f0802 0x4ec2a2854b09f6 0x27343088bd31076)))) (q (q (q (w 0x26bc1aa820707a2 0x218c0438045014a 0x25444e4801b134a 0x26bc65a89cc808b) (w 0x1a64e480a507a2 0x1bc5ee85cf0059 0xb440e089890096 0x6c4e4804500d2)) (q (w 0xb60028863134a 0x2624037801d0291 0x37c4d281b50036 0xf4016401d90c6) (w 0x11425f89cc808b 0x7405289af040e 0x6c43180051112 0x22ac0d58084803b))) (q (q (w 0x218c00289890a9e 0xb403f801b134a 0xd42084045803a 0xb8c67184f119a2) (w 0x7d42988e0d071e 0xf541d889e2806b 0xa343ec83c708ea 0x2d9439c874113ca)) (q (w 0x1bc06c80e1022a 0xd44e689390356 0x144c4854f1156 0x254406a89731382) (w 0xa0a01ac9a500fe 0x44c3cd870f07fe 0xda404a8b650fb2 0x22ac01e89cd13ae))))) (q (q (q (q (w 0x270400289890a9e 0xd403f81c112e6 0x7402280e101b2 0xb400d89a510c6) (w 0x3c4af401b8a7a 0xb60078284803b 0x88a01ac00f0885 0x3c1134045801e)) (q (w 0x1a60078a828097 0x24203fc00f0485 0x3c52b4085801e 0x22e0078144810f) (w 0x5202dc00f00b5 0x3c0274015801e 0x5e0078016809f 0xba007c00f01ed))) (q (q (w 0x18c127409187f2 0x289434f805b012b 0x2b204cc9510d56 0x27621985450432) (w 0x27410b809b0e3d 0x186406a8a388137 0x27341ba80050a8a 0x26942a788ab034e)) (q (w 0x3f4122409d9112 0x269425d809c813f 0x2664e480991312 0x1e2c1bc409d87a2) (w 0x280c047800b1aae 0x26ba005c01b12a2 0x2224005811b0046 0x2744e689c90036)))) (q (q (q (w 0x18c044400b8132 0x1844e740898036 0x27340c188ab0136 0xd9c00d80890a9e) (w 0xddc4e4800b1112 0xb446a940619272 0x262425d80610113 0xd9c0dd89c9000a)) (q (w 0x1864d2800b1112 0x18444e78a0f1655 0xf442a789cd1156 0x272400280a5135e) (w 0x2c030893906ce 0xedc005c53d1112 0xf4005406192a2 0x39404f80ae811f))) (q (q (w 0x3c44d740998306 0x2c444801b0132 0x18404789cd134a 0x79c028406186ee) (w 0x2c00d895100c2 0x37c425781608017 0x1e4c1d681750abe 0xd5c45787451432)) (q (w 0x1460dd83670faa 0x1862a7894b1155 0x23c44489a5139a 0x2e29e89390016) (w 0x9bc2a28bcb03f1 0x172047c5dd084a 0xad4276405d846e 0x2c00d80f90a96)))))))) (q (q (q (q (q (q (q (w 0x1ba432182328137 0x264073406980d2 0xddc005801b01f2 0x81c27b400b8136) (w 0x2c047809a8133 0x192005c01b06ee 0x1a5200dc3390dce 0x1a7c04a406585de)) (q (w 0x25600586db00ca 0x25244dd81c100cd 0x24ea004c0130012 0x1f3c0018033060e) (w 0x152c6d4403397ba 0xa4c01980d509de 0x245ee87cf13ca 0x2c2a280050036))) (q (q (w 0xe4c0054009812a 0x1fd41fd806a8037 0xd8c1b987db13ca 0x2bac52487cf0fa6) (w 0x251c06786110976 0x24f44a489531a4e 0x17044d440678026 0x354461406b8b6a)) (q (w 0x1f3c4f282930066 0x6c2a2806717ba 0x25400580050012 0x6e00982fe8013) (w 0x2b0a004c00b0012 0xb5400540338a9e 0x2c845e240098012 0x1d043ec855880cf)))) (q (q (q (w 0x151404b40958976 0x27612f8a1a8137 0x104c58e87190ab1 0x2540c784bb09f6) (w 0xfe43c4409580de 0x12ec04a80d509de 0x6c03780130e5e 0x2c002800905aa)) (q (w 0x25600985468013 0x2601580090016 0x14ec00685250021 0x3e405e8aaa801b) (w 0x1d540ad81590342 0x3f407386188057 0x1844015812f0086 0xcfc3aa894712a6))) (q (q (w 0x25942a2824d00ee 0x32fa04fc4bb0316 0x205c3cd89310756 0xda430881b10d6a) (w 0x4c4dd89a91146 0x29619f868b0147 0x4bc27780fd0085 0x2b94017802b07f2)) (q (w 0x62c19f893b125e 0x27c05180a500ee 0x2594126833f0976 0x4c17f854f0316) (w 0x205c03384ee8057 0x18440178b2b07f2 0x268c4a2899d0ffa 0x144b2802b133e))))) (q (q (q (q (w 0x62c19f87550026 0xfa015c0090016 0xac0c586990ace 0xe92015c0090016) (w 0x13bc44d892901aa 0x25f43aa89410a9e 0xda4017802707f2 0x25044bf89651316)) (q (w 0x62c0158981130e 0x1d540098005067e 0xe32013c0090016 0xae2a286db012e) (w 0x1d54017c0130f41 0x3fa01fc7551246 0x223c021c0d519de 0x32d41b481b11352))) (q (q (w 0x4c4cf89bb1146 0xfc015868b0a9e 0xc0c021892e80cf 0x24ec0d88cb506d2) (w 0xac2a78895125a 0xae29e803f00ce 0x6a021c0130e19 0x9c00580090056)) (q (w 0xad406684ea8013 0x2c1c9802e8037 0xce43738100804f 0x286c009880a8057) (w 0x196c2af4067863e 0x1f3c40b83cf1656 0x195c38a8b210f26 0x35415a885100ce)))) (q (q (q (w 0x152c50d8cd5195e 0x6a03bc1c1063e 0x24444040978a96 0x35406f84ef10fe) (w 0x4c03b8067151a 0xc7c50d809710a2 0x13bc048885880cf 0x219433c80d519aa)) (q (w 0x286c009806710b6 0x13454d4067863e 0x19c43e82bb10ae 0x9c18f8cfd012e) (w 0x9e0058009000a 0x72a015c02b1245 0x12dc041404d863e 0x5d4163834904e2))) (q (q (w 0x1e4c3e78745079e 0x37c45783570faa 0x24cc04b800310e2 0x1340e0876106d2) (w 0x212c18f8cfd125a 0x2400280270056 0x2c00982ff0016 0x2acc37381da804f)) (q (w 0x4c25a402b9af6 0x26a4345892e809b 0xad461b40678026 0xd1203bc8810132) (w 0x46c03b868b0036 0x134033861111e6 0x10dc19680130a96 0x219200dc02b07a2)))))) (q (q (q (q (q (w 0x52c1c8402b87a2 0xf0c0ed8ab280cf 0xad443f40778036 0xc0c06a80df09da) (w 0x13417f8369196a 0x76c4b280130a96 0x1dc00d81c10786 0x32d4015408380ce)) (q (w 0x20c430807710b2 0x2400280270036 0x62c1c1401b8016 0x24011801a804f) (w 0x32d41e889ba8047 0xae00989b71352 0xf4449d40778d16 0xfc03b892f196a))) (q (q (w 0x8c01581c7004e 0x2400d8027007e 0xdf400540098016 0x15a4018401b8012) (w 0x8e37d823503c2 0x9e2a589f90021 0x26a4498807b1145 0x49c66f402b9366)) (q (w 0xc62a2845b13b2 0x24bc44a81ab1b4d 0x4c026802b0d16 0x9c01880d5059e) (w 0x4c28885450a9e 0x2432a82df0036 0x8c0c8402b8016 0x24005802b0026)))) (q (q (q (w 0x8c0ed86988047 0x24005801b0dc6 0x8e66f89d88037 0x240058ce10035) (w 0x53c0a980228037 0x236c37c82351a06 0xbc49140238a6e 0xeac0d881e48057)) (q (w 0x24c44dd88a31352 0x3e40288870805f 0x444ec847301aa 0x24ec49488950a96) (w 0xfc017868b1266 0x153c60180270412 0x4c2a28dc50006 0x4c0118190804f))) (q (q (w 0x2400d8ce1004e 0x341c002c0050016 0x2e2b880ba8013 0x4c0028d650565) (w 0x1a244db40058012 0x6e0098d648013 0x379a004c0130011 0x1a2419b40238026)) (q (w 0xbe34482b2804f 0xfe15980131801 0x24c2028c2ef1435 0x4203bc6890026) (w 0x33844c0401189b2 0x645f6407b8026 0x341a002c0050107 0x6442a40918032))))) (q (q (q (q (w 0x26600c892a812f 0x263204fc0191335 0x14b41ed40a38032 0x29e00c898e814b) (w 0x1b2054c019132d 0xdc002819f02ae 0x7bc10980a50032 0x335a01bc00500e2)) (q (w 0x1d2a036c00503da 0x1a7c036887b0376 0x20143fa8ac10c1e 0x299c2e884bb0d22) (w 0x1b60918685132e 0x2ae002833d1311 0x2592056c0050679 0xdc0028d0702ae))) (q (q (w 0xf0201bc00500e2 0xd0c6d4802d000a 0x15c4064842b0312 0x1afc6594071800a) (w 0x2be0028119054a 0x86c03f84a90149 0x2c600281fa80ff 0x109c2f682cd08a1)) (q (w 0x20600284050102 0x7046e281651395 0x1ff401b886512a6 0x26ec040898b0b7a) (w 0x20c4e680b10026 0x87c07182748167 0x272c0b281b51116 0x219402985110d36)))) (q (q (q (w 0x262c2de87fd006e 0x2c400989bb0102 0x2cc0028083139a 0x20c05883768167) (w 0xb41da8974816f 0x85c17d8709015e 0x2dc2b883310016 0x2c40ec80b30106)) (q (w 0x1244ba40af800a 0x2ee44e18ab901e6 0x1ccc04d4049934a 0x20c01b88630137) (w 0x3c05940b78166 0x1bc45d40bb800a 0x24e405ec4bb0b9e 0x272400280751312))) (q (q (w 0x2bc04189510176 0x2cc0418049016e 0x126059809b000a 0x16a007c005001d) (w 0x2cc041800f144a 0x341c024c0490786 0x16c024803e80b7 0xbe024802e807f)) (q (w 0x2ee463e819d0b09 0xdc6e9409b800a 0x16c02482b30026 0x2ce2f68a1a815f) (w 0x2d2c052862d1409 0xc441d189f10952 0x1fc4a040b78db6 0x90443c81b5016e))))))) (q (q (q (q (q (q (w 0x47405989870db6 0x14600280510e66 0x25f203fc0b31251 0x260205bc09b0166) (w 0x1fc05b80510166 0xbc02d40518026 0x47418e8064805f 0x12ec12089311bc2)) (q (w 0xbc4cf89b70db6 0x26c057873300a2 0x16c00982b3007e 0xbe00280370092) (w 0x1419b83f10195 0x334c343868d006f 0x140db81de807f 0x1a1c03887a48093))) (q (q (w 0x2d2028c6871392 0xcc4005833b090e 0x96c00281d90ae2 0x1a1c4cc80510caa) (w 0x14dc006400b8d1a 0x8b44f68ba8801b 0x1d4005898900de 0xfc05c89a50382)) (q (w 0x392028c0050d0e 0x1a1c02889b90f76 0x1a2028c00501c6 0x254434589b90ba6) (w 0x146343888900a2 0xfe43ec860b041d 0x6ac0a38a790e82 0x12ec5d48005022a)))) (q (q (q (w 0x269402889c90b9e 0x262403788890172 0xfc005868700ea 0x15140724051800a) (w 0x1d041028ba880b7 0x16c4e48aeb0fb2 0x6d428b868b1372 0x1d44c4806f005e)) (q (w 0x2664028803f0016 0x2692005c0050d0e 0x1a1c4cc800b0a7a 0x1a1404c800b8d1a) (w 0x3fa005c00b1272 0x2c040885307e2 0xfc405a403f800a 0xe6405a4051800a))) (q (q (w 0x22202dc00501c6 0x19641f836f0a2e 0x179c28882e71099 0x1444264069800a) (w 0x2c0348005072e 0x12ec02d806480d3 0x14442b88610066 0x1a401f80b1005e)) (q (w 0xcdc006800b1b8a 0x2a017c00b0d1e 0x45418840339b8a 0x7042a789f11136) (w 0x4ca01fc97d130e 0x8b40e080bd13da 0x1a3c01f839500de 0x267c0e08164807f))))) (q (q (q (q (w 0x1463978981136e 0x24b449b82c502c9 0x4f4028803f1252 0xcc00680130e5e) (w 0xacc00580810162 0xe52006c00b005e 0x2522017c0050172 0x34009868b072e)) (q (w 0x248a019c0050016 0x340058033072e 0x2c0098d65000a 0xde40438a068017) (w 0x324c07d8378801b 0xce00288d903ae 0x63201fc00502fd 0x140294051800a))) (q (q (w 0x16e002819480a7 0x66a032c005032d 0x140714069800a 0x1d600280f280e3) (w 0x41a03fc0050339 0x1408c4081800a 0x22600281c4810f 0xe2204dc0050399)) (q (w 0x140f740af800a 0x2ce0028aa68163 0xb9a01ac0050069 0x140fe40b5800a) (w 0x2ee002820c816f 0x84205ec005041d 0x1413140c1800a 0x11600280448187)))) (q (q (q (w 0x8a2025c0050095 0x1411540c5800a 0x33600282308193 0x852067c005033d) (w 0x1405c40d3800a 0x366002856c8173 0x2c1206fc0050501 0x1403e40e1800a)) (q (w 0x38e00282a080fb 0xaa2072c0050549 0x1414c40ed800a 0x3a600280e881df) (w 0xbea01dc0050075 0x1404240f1800a 0xa60028028810b 0x6f201cc0050071))) (q (q (w 0x1410e40f3800a 0x3de00281b681eb 0x53207cc0050385 0x141cb40fb800a) (w 0x3fe002811681fb 0x52080c00504fd 0x140274015800a 0x40e002823e809f)) (q (w 0x27b2002c00507e1 0x41609e889f0546 0x2622028c03b00a1 0x2692070c85301c2) (w 0x133400841078146 0x8840724011817e 0x3340b4827706a2 0xde205fc00b0162)))))) (q (q (q (q (q (w 0xfa03ac0750102 0x57201fc08101f2 0x4a4064837902f6 0x3a402f8cdf025e) (w 0x2de07980b70162 0x3dc15680fb0119 0xbb437a81008193 0x3e403440cd815e)) (q (w 0x142040c3790102 0x37c040405180e2 0x145c06c883e8103 0x194139822081b3) (w 0x31e41f580850472 0x108466284c70cfe 0x2c05880a515fe 0x261c056885280cb))) (q (q (w 0x29602b8938810b 0x12403880f908b5 0xe443140ad8016 0x1c4bd403992a2) (w 0x34419b40df8016 0xdb42c9832881a3 0x2c42a2853481cb 0x312002c005016e)) (q (w 0x21c54c405f80be 0x1d41bc84ed0c32 0x24401b8862816f 0x17e2a5805e806f) (w 0x2222062c0911332 0x24e4062806180c2 0x14f4083800f139a 0x1f62007c0911332)))) (q (q (q (w 0x2662079c1671856 0x406048800f07a2 0x3ce1b0817101e5 0x37406b87410001) (w 0x3cc57582bd0fb2 0xdac1af82c70eca 0x45425d89cf0352 0x35c11740018756)) (q (w 0x35f400f863701d6 0x1e544f0873b1646 0x2ea408a80010f22 0x2704001853d020e) (w 0x22244e480e51272 0x360409e80c5057e 0x27340808989001e 0x2c0488999006e))) (q (q (w 0x18429e81068003 0x24e44cc80c50002 0x60488db50122 0x31fc3478005066d) (w 0x400d802912ca 0x401489648007 0xc42a889d8800b 0x1a3c19b800f8a8a)) (q (w 0x4c42d86890016 0x401480030706 0x7c038834c803f 0x38c1c1885310ae) (w 0xa41588861000a 0x2c00188590002 0xe000802918fe 0x2002c00b001d))))) (q (q (q (q (w 0x40148965009a 0xa41c18094801f 0x3114450401f8002 0x23465d82c1022a) (w 0x1f4c04487410fea 0x1b4c2b086810fb2 0x1d4686839f0a9e 0x15cc34c800501aa)) (q (w 0x1ac0e08437027a 0x3c02184bb0026 0x401480030562 0xde049800b003e) (w 0x1c400286891255 0x24c449b804110e2 0x4f40098037125e 0x401482b10006))) (q (q (w 0x2c00f8437001e 0x4c63f8b108007 0xa40018c7f125a 0x16403a40018002) (w 0x28d421285450c32 0x306c3d2805f066a 0x24e44c48d070aaa 0x3ec04540038122)) (q (w 0x14401d80490cfa 0x284065400581ee 0x32402a85450022 0x20418a8073005a) (w 0x15cc07882ed01ee 0x2c0008951076e 0x185c39b84ea801f 0x32c01f84d9002e)))) (q (q (q (w 0x16c32480790cfa 0x153c0f5800f006a 0xedc2b980f1000a 0x1ba401c813d007a) (w 0x44a880f7008a 0x12c06640058016 0x3ec0278080801f 0xccc52f827700b6)) (q (w 0x266400786891372 0x272407b82ed000a 0x1554000809112a2 0x742002c00b086e) (w 0x2f420889dd08c6 0x2ab400e850b064a 0x7fc07d80f90356 0x273445580870136))) (q (q (w 0x14401d804900e2 0x26bc21b8ca9002a 0x44a880f70072 0x2bc617400f8016) (w 0x464a88a25139a 0x5617c8517194d 0x26bc00788890022 0x3e00580010072)) (q (w 0x7ac2fd812d00b9 0xeec05d804f026e 0x12a413b82ad01f6 0x30440408125052e) (w 0x2734057869f01ea 0x254405680f7144a 0x401c813d0182 0x2b444480150016))))))))) (q (q (q (q (q (q (w 0x26bc01c8951001e 0x10dc00286550122 0x2c00085550006 0xd6c0ff80688007) (w 0x18443ed8bcf1962 0x3e29e8d06800b 0xe0018091134a 0xa000c0010056)) (q (w 0x342000c0010726 0x192001c4f50032 0x25ec008c0e90bba 0x44cb88551322) (w 0x2ac00889b8802b 0x543428a5b08f6 0x407180030d16 0xebc06788608023))) (q (q (w 0x560718b31010a 0x5400180110149 0x17c683400381c6 0x34c2b980b68023) (w 0x26244cc808f0f8a 0x2c35586871392 0x5404b8862802b 0xe00180110d1a)) (q (w 0xc49c86850131 0x214c07f89868007 0x153c05f800c8023 0x36000805f01a6) (w 0x4c0088ce105fd 0x3b413040038006 0x20c070801181de 0x338448840158006)))) (q (q (q (w 0x5442988610296 0x1a3406140038006 0x5e0058001002b 0x2c00080150005) (w 0x7e34280c2803b 0xa6000800b0185 0x23c4670801d1271 0x20c001802909ea)) (q (w 0x269467089a2803b 0xa00ec083003a 0x9240058001003e 0xc34480c28057) (w 0xac4c4807b12fa 0x2c000801d130e 0xc67080da8007 0x24dc0a58092803b))) (q (q (w 0x1ea001c003003a 0x261c0418989004a 0xf944c440038006 0x1a340738336803b) (w 0x1c421b80ff1272 0xc404940258016 0x10dc03880251096 0x22bc07140258016)) (q (w 0x22241d5868d01a2 0x3fc0f989391156 0x3362012c2d9004a 0x9416c80ff0a9e) (w 0x2d92012c0030106 0x1d0409e80210546 0x8600082b71012 0xbd2015c00b08b5))))) (q (q (q (q (w 0x1c43dd802b0aa2 0x423b82b6805b 0x24b408e80a28063 0xac65b850b0062) (w 0xaec350814701aa 0x20243a08021005a 0x10dc00c8877056e 0x2c000806f027a)) (q (w 0xae6da80c28043 0x3842016c00b0002 0x30c0168013002e 0x376200bc0010016) (w 0x24b44d281050026 0x4001806f002e 0x5e01280030042 0x2c0008db30185))) (q (q (w 0x400580c30036 0x84023892c8043 0xb5200bc025002e 0x5c041803901fe) (w 0x6e00d8db4802f 0x5c04180210729 0x2d4009825e802f 0x218405489c90043)) (q (w 0x296a012c0010016 0x9434489b70026 0x268c00f8025886e 0x2c0008003002e) (w 0x7c00489c8803f 0x5c4d180250186 0xe00580010006 0x24e2004c53d066d)))) (q (q (q (w 0x6c004401780ee 0x1a52001c0030106 0x2c00986e504be 0x36417e40098002) (w 0xaec0718859107e 0x17c1e8800d0206 0x6e00580010caa 0x2c42980211311)) (q (w 0x195400d801f8002 0x6845e1827a8037 0xde44128c930066 0x21c3f8878b018e) (w 0x142c308807d000a 0x2594276893101c6 0x2cc2e180e90026 0x24c497884b1272))) (q (q (w 0x2c000801b164e 0xc32a8083003e 0x2c0008015000b 0x16dc00989a8802b) (w 0x2c00083550b86 0x3840a580268037 0x216a00fc0050106 0x7c00888630026)) (q (w 0x16002808301c2 0x400580c30145 0x5a008c0050d0a 0x4400280c3002a) (w 0x441ca800b0002 0x2ee403f8a7a8023 0x5606d8b1f18fa 0x262429e868501bd)))))) (q (q (q (q (q (w 0x54004898b1252 0x5600880030caa 0x21ea00bc0db0021 0x263c18081b300e2) (w 0x2c000814b0caa 0x1400b80131aca 0x1600180150022 0x4400280090039)) (q (w 0x26ba002c0030caa 0x1b2008c00b014e 0x2c200ac0010032 0x54431899900c6) (w 0x36cc32a80e30786 0x1421b800303e6 0x54009809c802b 0x10dc001865501c6))) (q (q (w 0x56000800b000a 0x4041802b1349 0x286c4d340178016 0x3594000800b0186) (w 0x5400b801304be 0x1421b80030caa 0x2ea200ac00b0002 0x33fc49c89991a16)) (q (w 0x1fe43f9879b1002 0xb4400d8011188a 0x36cc00081f30976 0x6e0028003002a) (w 0x4c12f80b5059d 0x1421b86550036 0x7600580010006 0x2c0008d650185)))) (q (q (q (w 0x6cc017887c803f 0x1a3c009801f133a 0x7400d800b0002 0x29200ac003002a) (w 0x38c29e800b000e 0x22ac0d282ca8037 0x2c42a788890a16 0x20c43189990172)) (q (w 0x5400d80110c22 0x36cc0008003000a 0x15c003809e8037 0x2662003c00b0032) (w 0x1e6d980070a7a 0x20c05c81b31111 0x36cc00080070022 0x5400280030036))) (q (q (w 0xc32a8008800f 0x1c00a8005086e 0x140418038800b 0x97a003c00f002e) (w 0x3f442680b5001a 0x1400186550682 0x400580070026 0x25140338008801b)) (q (w 0xc32a89430052 0xe0068007000a 0x3400380c30721 0x14c3d8800b0002) (w 0x8a000c0070006 0x3f40008007000a 0xe 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u47 := (R u111 Z2382 111)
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
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,Z894,(R u106 Z1749 106),Z2697⟩,⟨⟨Z180,Z3954,Z180,Z180⟩,(R u85 Z1069 85),(R u101 Z1934 101),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩,⟨⟨Z502,Z4030,Z502,Z502⟩,(R Z1282 u91 91),(R u101 Z2310 101),Z3317⟩,⟨⟨Z717,Z4107,Z717,Z717⟩,Z1533,(R (R Z2566 u49 49) u58 58),Z3579⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3898,(R u1 Z38 1),(R u1 Z38 1)⟩,Z932,Z1797,Z2790⟩,⟨⟨Z289,Z3973,Z289,Z289⟩,(R u85 Z1112 85),(R u111 (R u101 Z1986 101) 111),(R u121 Z3137 121)⟩,⟨⟨Z529,Z4048,Z529,Z529⟩,(R Z1338 u122 122),(R u106 Z2362 106),Z3376⟩,⟨⟨Z777,Z4136,Z777,Z777⟩,Z1552,(R Z2642 u123 123),Z3633⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3919,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1001,Z1845,(R Z2832 u63 63)⟩,⟨⟨Z403,Z3990,Z403,Z403⟩,Z1182,Z2031,Z3198⟩,⟨⟨(R Z586 u28 28),Z4067,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1441 u91 91),(R u127 (R u111 Z2416 111) 127),Z3439⟩,⟨⟨Z796,Z4156,Z796,Z796⟩,(R Z1600 u91 91),Z2659,Z3690⟩⟩,⟨⟨⟨Z149,Z3936,Z149,Z149⟩,Z1037,(R u101 Z1890 101),(R Z2884 u64 64)⟩,⟨⟨Z473,Z4010,Z473,Z473⟩,Z1217,Z2058,(R u127 Z3294 127)⟩,⟨⟨Z622,Z4087,Z622,Z622⟩,Z1504,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3517⟩,⟨Z819,Z1653,Z2681,Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3864,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z899,Z1754,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z184,Z3958,Z184,Z184⟩,(R u21 Z1078 21),(R u101 Z1938 101),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z506,Z4035,Z506,Z506⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u101 Z2322 101),Z3322⟩,⟨⟨Z722,Z4111,Z722,Z722⟩,Z1539,(R Z2588 u122 122),Z3608⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3904,(R u1 Z44 1),(R u1 Z44 1)⟩,Z941,Z1801,Z2794⟩,⟨⟨Z300,Z3977,Z300,Z300⟩,(R u21 Z1132 21),(R u111 (R u101 Z1998 101) 111),(R u121 Z3150 121)⟩,⟨⟨Z542,(R Z4053 u91 91),Z542,Z542⟩,(R u59 Z1360 59),(R u106 Z2368 106),Z3397⟩,⟨⟨Z783,Z4141,Z783,Z783⟩,Z1558,Z2647,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3923,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1014 u28 28),Z1856,(R u127 Z2841 127)⟩,⟨⟨(R u1 Z411 1),Z3994,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1193,Z2044,(R Z3206 u122 122)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4072,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u21 Z1461 21),(R u127 (R u111 Z2424 111) 127),Z3467⟩,⟨⟨Z806,Z4162,Z806,Z806⟩,(R (R Z1629 u28 28) u64 64),Z2663,Z3747⟩⟩,⟨⟨⟨Z158,Z3941,Z158,Z158⟩,Z1041,(R u101 Z1895 101),Z2892⟩,⟨⟨(R Z484 u42 42),Z4014,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1223,(R u106 Z2161 106),(R u127 Z3299 127)⟩,⟨⟨(R Z668 u69 69),Z4091,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1513,(R u111 Z2465 111),Z3524⟩,⟨Z823,Z1657,Z2685,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,Z1761,Z2764⟩,⟨⟨Z188,Z3963,Z188,Z188⟩,(R u85 Z1103 85),Z1957,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z516,Z4040,Z516,Z516⟩,Z1316,Z2339,Z3327⟩,⟨⟨Z745,Z4126,Z745,Z745⟩,Z1543,(R Z2593 u122 122),Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3909,(R u65 Z66 65),(R u65 Z66 65)⟩,Z962,Z1813,Z2798⟩,⟨⟨Z334,Z3982,Z334,Z334⟩,(R u21 Z1142 21),Z2019,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z551,(R Z4058 u91 91),Z551,Z551⟩,Z1433,(R u106 Z2374 106),Z3417⟩,⟨⟨Z787,Z4146,Z787,Z787⟩,Z1570,Z2651,Z3658⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3927,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1018,(R Z1868 u108 108),Z2851⟩,⟨⟨(R u65 Z449 65),Z4000,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1200,Z2049,(R u127 Z3239 127)⟩,⟨⟨Z599,Z4076,Z599,Z599⟩,(R u85 Z1481 85),(R u127 (R u111 Z2428 111) 127),Z3505⟩,⟨Z810,Z1633,Z2667,Z3760⟩⟩,⟨⟨⟨Z172,(R Z3945 u91 91),Z172,Z172⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),Z2907⟩,⟨⟨(R u106 Z492 106),Z4020,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1227,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3303⟩,⟨⟨Z681,Z4096,Z681,Z681⟩,Z1517,(R u121 Z2516 121),Z3547⟩,⟨Z830,(R u37 (R u1 Z1672 1) 37),Z2689,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,Z1775,Z2771⟩,⟨⟨Z284,Z3968,Z284,Z284⟩,(R u85 Z1107 85),(R u37 Z1970 37),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z520,Z4044,Z520,Z520⟩,Z1326,(R Z2354 u42 42),Z3337⟩,⟨⟨(R Z749 u47 47),Z4130,(R Z749 u47 47),(R Z749 u47 47)⟩,Z1547,Z2626,Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3914,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z983 u91 91),(R Z1839 u44 44),Z2804⟩,⟨⟨Z379,(R Z3986 u91 91),Z379,Z379⟩,(R u85 Z1158 85),Z2026,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z563 u91 91),(R Z4062 u91 91),(R Z563 u91 91),(R Z563 u91 91)⟩,Z1437,(R u127 (R u111 Z2411 111) 127),Z3433⟩,⟨⟨Z792,Z4151,Z792,Z792⟩,(R u127 Z1588 127),Z2655,Z3666⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3932,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1027,(R u37 Z1879 37),Z2871⟩,⟨⟨Z462,Z4004,Z462,Z462⟩,Z1206,Z2053,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R Z615 u108 108),Z4083,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1496,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3510⟩,⟨Z815,Z1644,Z2677,Z3764⟩⟩,⟨⟨⟨Z176,Z3949,Z176,Z176⟩,(R u85 Z1064 85),(R u37 Z1913 37),Z2911⟩,⟨⟨(R u106 Z498 106),Z4025,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1232,(R u111 Z2214 111),Z3307⟩,⟨⟨Z709,Z4100,Z709,Z709⟩,Z1527,(R (R Z2562 u49 49) u58 58),Z3569⟩,⟨(R u85 (R u65 Z868 65) 85),Z1712,Z2693,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,Z896,Z1750,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z181,Z3955,Z181,Z181⟩,(R u85 Z1073 85),(R u101 Z1935 101),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u106 Z503 106),Z4031,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1288,(R u101 Z2311 101),Z3318⟩,⟨⟨Z718,Z4108,Z718,Z718⟩,Z1536,(R Z2567 u58 58),Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3899,(R u1 Z39 1),(R u1 Z39 1)⟩,Z933,Z1798,Z2791⟩,⟨⟨Z293,Z3974,Z293,Z293⟩,Z1128,(R u101 Z1987 101),(R u121 Z3138 121)⟩,⟨⟨Z534,(R Z4050 u91 91),Z534,Z534⟩,(R Z1339 u122 122),Z2365,Z3382⟩,⟨⟨Z778,Z4137,Z778,Z778⟩,Z1553,(R Z2644 u123 123),Z3635⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3920,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1010 u28 28),Z1847,(R u127 Z2837 127)⟩,⟨⟨Z404,Z3991,Z404,Z404⟩,Z1187,Z2034,Z3200⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4069,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R Z1445 u91 91),(R u127 (R u111 Z2418 111) 127),Z3446⟩,⟨⟨Z797,Z4157,Z797,Z797⟩,Z1606,Z2660,Z3716⟩⟩,⟨⟨⟨Z150,Z3937,Z150,Z150⟩,Z1038,(R u101 Z1891 101),(R Z2885 u64 64)⟩,⟨⟨Z476,Z4011,Z476,Z476⟩,Z1219,Z2059,(R u127 Z3295 127)⟩,⟨⟨(R Z643 u5 5),Z4088,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1507,(R (R Z2461 u44 44) u64 64),Z3519⟩,⟨Z820,Z1654,Z2682,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,Z901,(R u106 Z1755 106),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z185,Z3959,Z185,Z185⟩,(R u21 Z1080 21),(R u101 Z1939 101),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2329,Z3323⟩,⟨⟨Z723,Z4112,Z723,Z723⟩,Z1540,(R Z2589 u122 122),Z3609⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3905,(R u65 Z63 65),(R u65 Z63 65)⟩,Z944,Z1808,Z2795⟩,⟨⟨Z320,Z3978,Z320,Z320⟩,(R u21 Z1133 21),(R u101 Z2000 101),Z3158⟩,⟨⟨Z543,(R Z4055 u91 91),Z543,Z543⟩,(R (R Z1362 u25 25) u28 28),Z2369,Z3399⟩,⟨⟨Z784,Z4143,Z784,Z784⟩,Z1559,Z2648,Z3653⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3924 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1015 u28 28),Z1860,Z2842⟩,⟨⟨(R u65 Z434 65),Z3997,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1195,Z2046,(R Z3207 u122 122)⟩,⟨⟨Z593,Z4073,Z593,Z593⟩,(R (R Z1470 u25 25) u61 61),(R u127 (R u111 Z2425 111) 127),Z3500⟩,⟨⟨Z807,Z4163,Z807,Z807⟩,(R Z1630 u64 64),Z2664,Z3756⟩⟩,⟨⟨⟨Z159,Z3942,Z159,Z159⟩,(R u21 Z1045 21),(R u101 Z1896 101),Z2893⟩,⟨⟨Z488,Z4017,Z488,Z488⟩,Z1224,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),(R u127 Z3300 127)⟩,⟨⟨(R Z670 u69 69),Z4092,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1514,(R u111 Z2471 111),Z3525⟩,⟨Z825,Z1658,Z2686,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,Z923,Z1765,Z2767⟩,⟨⟨Z189,Z3964,Z189,Z189⟩,(R u85 Z1104 85),Z1958,Z3096⟩,⟨⟨Z517,Z4041,Z517,Z517⟩,Z1317,Z2343,Z3328⟩,⟨⟨(R Z746 u47 47),Z4127,(R Z746 u47 47),(R Z746 u47 47)⟩,Z1544,Z2594,Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3910,(R u65 Z67 65),(R u65 Z67 65)⟩,Z968,Z1814,Z2799⟩,⟨⟨Z335,Z3983,Z335,Z335⟩,Z1154,Z2020,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z556,(R Z4059 u91 91),Z556,Z556⟩,Z1434,Z2375,Z3424⟩,⟨⟨Z789,Z4148,Z789,Z789⟩,(R Z1575 u63 63),Z2652,Z3660⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3928,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1019,(R Z1869 u108 108),Z2855⟩,⟨⟨(R Z455 u105 105),Z4001,(R Z455 u105 105),(R Z455 u105 105)⟩,Z1201,Z2050,(R u127 (R u111 Z3240 111) 127)⟩,⟨⟨Z603,Z4077,Z603,Z603⟩,(R u85 Z1484 85),(R u111 Z2430 111),Z3506⟩,⟨Z811,Z1637,Z2674,Z3761⟩⟩,⟨⟨⟨Z173,Z3946,Z173,Z173⟩,(R u85 Z1060 85),Z1905,Z2908⟩,⟨⟨(R u106 Z495 106),Z4021,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1228,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3304⟩,⟨⟨Z690,Z4097,Z690,Z690⟩,Z1518,Z2537,Z3564⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),Z2690,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,Z927,Z1788,Z2776⟩,⟨⟨Z286,Z3969,Z286,Z286⟩,(R u85 Z1108 85),(R u37 Z1974 37),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z521,Z4045,Z521,Z521⟩,Z1328,(R u106 Z2356 106),Z3339⟩,⟨⟨(R u111 Z757 111),Z4131,(R u111 Z757 111),(R u111 Z757 111)⟩,Z1548,Z2630,Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3915,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z988 u91 91),(R Z1842 u44 44),Z2806⟩,⟨⟨Z400,Z3987,Z400,Z400⟩,(R u85 Z1159 85),Z2028,Z3187⟩,⟨⟨(R Z564 u91 91),(R Z4063 u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,Z1438,(R u111 Z2413 111),Z3434⟩,⟨⟨Z793,Z4152,Z793,Z793⟩,(R u127 Z1589 127),Z2656,Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3933,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1029,(R u37 Z1880 37),Z2875⟩,⟨⟨Z465,Z4007,Z465,Z465⟩,Z1213,Z2054,(R u127 Z3291 127)⟩,⟨⟨(R Z616 u108 108),Z4084,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1500,(R (R Z2457 u44 44) u47 47),Z3512⟩,⟨Z816,Z1646,Z2678,Z3776⟩⟩,⟨⟨⟨Z177,Z3951,Z177,Z177⟩,(R u85 Z1065 85),(R u37 Z1915 37),(R u121 Z2939 121)⟩,⟨⟨Z499,Z4026,Z499,Z499⟩,(R u121 Z1268 121),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3308⟩,⟨⟨Z713,Z4104,Z713,Z713⟩,Z1529,(R (R Z2563 u49 49) u58 58),Z3570⟩,⟨(R u85 (R u65 Z873 65) 85),Z1724,Z2694,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,Z897,(R u106 Z1752 106),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z182,Z3956,Z182,Z182⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u106 Z504 106),Z4032,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1305,(R u111 (R u101 Z2316 101) 111),Z3319⟩,⟨⟨Z719,Z4109,Z719,Z719⟩,Z1537,Z2579,Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3902 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,Z934,Z1799,Z2792⟩,⟨⟨(R Z296 u69 69),Z3975,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1130 21),(R u111 (R u101 Z1995 101) 111),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z538,(R Z4051 u91 91),Z538,Z538⟩,(R Z1340 u122 122),(R u106 Z2366 106),Z3385⟩,⟨⟨Z780,Z4138,Z780,Z780⟩,Z1554,(R Z2645 u123 123),Z3641⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3921,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1011 u28 28),Z1848,Z2838⟩,⟨⟨Z405,Z3992,Z405,Z405⟩,Z1189,Z2042,Z3204⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4070,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u21 Z1449 21),(R u127 (R u111 Z2420 111) 127),Z3456⟩,⟨⟨Z804,Z4158,Z804,Z804⟩,(R Z1627 u28 28),Z2661,Z3745⟩⟩,⟨⟨⟨Z155,Z3938,Z155,Z155⟩,Z1039,(R u101 Z1892 101),Z2887⟩,⟨⟨Z480,Z4012,Z480,Z480⟩,Z1221,Z2060,(R u127 Z3296 127)⟩,⟨⟨Z645,Z4089,Z645,Z645⟩,Z1511,(R u111 Z2463 111),Z3521⟩,⟨Z821,Z1655,Z2683,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,(R u106 Z1756 106),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z186,Z3961,Z186,Z186⟩,(R u21 Z1083 21),(R u101 Z1940 101),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z513,Z4037,Z513,Z513⟩,(R (R Z1314 u28 28) u58 58),Z2332,Z3324⟩,⟨⟨Z724,Z4124,Z724,Z724⟩,Z1541,(R Z2591 u122 122),Z3610⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3906,(R u65 Z64 65),(R u65 Z64 65)⟩,Z945,Z1810,Z2796⟩,⟨⟨(R Z323 u5 5),Z3979,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1140 21),Z2011,Z3178⟩,⟨⟨Z545,(R Z4056 u91 91),Z545,Z545⟩,Z1431,(R u106 Z2372 106),Z3412⟩,⟨⟨Z785,Z4144,Z785,Z785⟩,Z1561,Z2649,Z3654⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3925,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1016,(R Z1865 u108 108),(R u127 Z2849 127)⟩,⟨⟨(R u65 Z440 65),Z3998,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1197,Z2047,(R Z3209 u122 122)⟩,⟨⟨Z594,Z4074,Z594,Z594⟩,(R u85 Z1475 85),(R u111 Z2426 111),Z3501⟩,⟨⟨Z808,Z4165,Z808,Z808⟩,(R (R Z1631 u28 28) u64 64),Z2665,Z3758⟩⟩,⟨⟨⟨Z160,Z3943,Z160,Z160⟩,(R u21 Z1046 21),(R u101 Z1898 101),Z2899⟩,⟨⟨(R u106 Z489 106),(R Z4018 u91 91),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1225,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3301⟩,⟨⟨Z671,Z4094,Z671,Z671⟩,Z1515,Z2477,Z3540⟩,⟨Z826,Z1659,Z2687,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,Z1771,Z2768⟩,⟨⟨Z191,(R Z3965 u91 91),Z191,Z191⟩,(R u85 Z1105 85),(R u37 Z1959 37),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z518,Z4042,Z518,Z518⟩,Z1322,Z2344,Z3331⟩,⟨⟨(R Z747 u47 47),Z4128,(R Z747 u47 47),(R Z747 u47 47)⟩,Z1545,Z2613,Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3911,(R u65 Z68 65),(R u65 Z68 65)⟩,Z969,Z1817,Z2802⟩,⟨⟨(R Z352 u69 69),Z3984,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1156 85),Z2022,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z559 u91 91),(R Z4060 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,Z1435,Z2379,Z3427⟩,⟨⟨Z790,Z4149,Z790,Z790⟩,(R Z1579 u63 63),Z2653,Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3930,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1020,(R Z1870 u108 108),Z2859⟩,⟨⟨Z459,Z4002,Z459,Z459⟩,Z1202,Z2051,(R u127 (R u111 Z3245 111) 127)⟩,⟨⟨(R Z613 u108 108),Z4079,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u85 Z1490 85),Z2435,Z3508⟩,⟨Z813,Z1638,Z2675,Z3762⟩⟩,⟨⟨⟨Z174,Z3947,Z174,Z174⟩,(R u85 Z1061 85),(R u37 Z1907 37),Z2909⟩,⟨⟨Z496,Z4022,Z496,Z496⟩,Z1230,Z2170,Z3305⟩,⟨⟨Z694,Z4098,Z694,Z694⟩,Z1519,Z2541,Z3566⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),Z2691,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z929,Z1791,Z2777⟩,⟨⟨Z287,Z3971,Z287,Z287⟩,(R u85 Z1109 85),(R Z1983 u47 47),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z522,Z4046,Z522,Z522⟩,(R Z1336 u122 122),Z2358,Z3341⟩,⟨⟨(R u111 Z770 111),Z4133,(R u111 Z770 111),(R u111 Z770 111)⟩,Z1549,Z2636,Z3620⟩⟩,⟨⟨⟨Z88,Z3916,Z88,Z88⟩,Z989,(R Z1843 u44 44),Z2812⟩,⟨⟨Z401,Z3988,Z401,Z401⟩,(R u85 Z1166 85),Z2029,Z3188⟩,⟨⟨Z565,Z4065,Z565,Z565⟩,Z1439,(R u127 (R u111 Z2414 111) 127),Z3436⟩,⟨⟨Z794,Z4154,Z794,Z794⟩,(R u127 Z1595 127),Z2657,Z3670⟩⟩,⟨⟨⟨Z139,Z3934,Z139,Z139⟩,Z1031,(R u37 (R Z1888 u5 5) 37),(R Z2880 u64 64)⟩,⟨⟨Z470,Z4008,Z470,Z470⟩,Z1215,Z2056,(R u127 Z3292 127)⟩,⟨⟨(R Z617 u108 108),Z4085,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1501,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3514⟩,⟨Z817,Z1647,Z2679,Z3778⟩⟩,⟨⟨⟨Z178,Z3952,Z178,Z178⟩,(R u85 Z1066 85),(R u101 Z1932 101),(R u121 Z2941 121)⟩,⟨⟨(R u106 Z500 106),Z4027,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u121 Z1271 121),Z2276,Z3309⟩,⟨⟨Z714,Z4105,Z714,Z714⟩,Z1530,(R Z2564 u49 49),Z3572⟩,⟨(R u85 (R u65 Z875 65) 85),Z1728,Z2695,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R u1 Z16 1),(R u1 Z16 1)⟩,Z898,(R u106 Z1753 106),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z183,Z3957,Z183,Z183⟩,(R u21 Z1077 21),(R u101 Z1937 101),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R u106 Z505 106),(R Z4034 u91 91),(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u111 (R u101 Z2317 101) 111),Z3321⟩,⟨⟨Z721,Z4110,Z721,Z721⟩,Z1538,Z2583,Z3598⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3903,(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,Z1800,Z2793⟩,⟨⟨(R Z298 u69 69),Z3976,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z539,(R Z4052 u91 91),Z539,Z539⟩,Z1358,(R u106 Z2367 106),Z3386⟩,⟨⟨Z781,Z4139,Z781,Z781⟩,Z1556,(R Z2646 u123 123),Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3922,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1013 u28 28),Z1851,Z2839⟩,⟨⟨(R u1 Z408 1),Z3993,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1191,Z2043,(R Z3205 u122 122)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4071,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u21 Z1455 21),(R u111 Z2421 111),Z3460⟩,⟨⟨Z805,Z4159,Z805,Z805⟩,(R (R Z1628 u28 28) u64 64),Z2662,Z3746⟩⟩,⟨⟨⟨Z156,Z3940,Z156,Z156⟩,Z1040,(R u101 Z1894 101),Z2888⟩,⟨⟨(R Z481 u42 42),Z4013,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1222,Z2061,(R u127 Z3297 127)⟩,⟨⟨Z647,Z4090,Z647,Z647⟩,Z1512,(R u111 Z2464 111),Z3522⟩,⟨Z822,Z1656,Z2684,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,Z920,(R u106 Z1758 106),Z2753⟩,⟨⟨Z187,Z3962,Z187,Z187⟩,(R u21 Z1085 21),(R u101 Z1941 101),Z3052⟩,⟨⟨Z515,Z4038,Z515,Z515⟩,Z1315,Z2333,Z3325⟩,⟨⟨Z735,Z4125,Z735,Z735⟩,Z1542,(R Z2592 u122 122),Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3908,(R u65 Z65 65),(R u65 Z65 65)⟩,Z959,Z1811,Z2797⟩,⟨⟨Z331,Z3981,Z331,Z331⟩,(R u21 Z1141 21),Z2016,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z547,(R Z4057 u91 91),Z547,Z547⟩,Z1432,(R u106 Z2373 106),Z3415⟩,⟨⟨Z786,Z4145,Z786,Z786⟩,Z1565,Z2650,Z3656⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3926,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1017,(R Z1866 u108 108),(R u127 Z2850 127)⟩,⟨⟨(R u65 Z446 65),Z3999,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1199,Z2048,(R Z3210 u122 122)⟩,⟨⟨Z597,Z4075,Z597,Z597⟩,(R u85 Z1478 85),(R u127 (R u111 Z2427 111) 127),Z3503⟩,⟨Z809,(R (R Z1632 u28 28) u64 64),Z2666,Z3759⟩⟩,⟨⟨⟨Z161,Z3944,Z161,Z161⟩,(R u21 Z1050 21),(R u101 Z1901 101),Z2906⟩,⟨⟨Z491,Z4019,Z491,Z491⟩,Z1226,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3302⟩,⟨⟨Z678,Z4095,Z678,Z678⟩,Z1516,(R Z2487 u108 108),Z3545⟩,⟨Z827,(R u37 (R u1 Z1666 1) 37),Z2688,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,Z925,Z1773,Z2770⟩,⟨⟨(R Z272 u5 5),Z3966,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1106 85),(R u37 Z1962 37),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z519,Z4043,Z519,Z519⟩,Z1325,Z2345,Z3333⟩,⟨⟨(R Z748 u47 47),Z4129,(R Z748 u47 47),(R Z748 u47 47)⟩,Z1546,Z2621,Z3617⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3913,(R u65 Z69 65),(R u65 Z69 65)⟩,Z972,Z1818,Z2803⟩,⟨⟨Z353,(R Z3985 u91 91),Z353,Z353⟩,(R u85 Z1157 85),Z2025,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z561 u91 91),(R Z4061 u91 91),(R Z561 u91 91),(R Z561 u91 91)⟩,Z1436,(R u111 Z2409 111),Z3432⟩,⟨⟨Z791,Z4150,Z791,Z791⟩,(R u127 Z1583 127),Z2654,Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3931,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,(R u37 Z1874 37),Z2860⟩,⟨⟨Z460,Z4003,Z460,Z460⟩,Z1203,Z2052,(R u127 (R u111 Z3251 111) 127)⟩,⟨⟨(R Z614 u108 108),Z4080,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u85 Z1493 85),Z2450,Z3509⟩,⟨Z814,Z1641,Z2676,Z3763⟩⟩,⟨⟨⟨Z175,Z3948,Z175,Z175⟩,(R u85 Z1062 85),(R u37 Z1910 37),Z2910⟩,⟨⟨Z497,Z4024,Z497,Z497⟩,Z1231,(R (R (R Z2192 u41 41) u44 44) u47 47),Z3306⟩,⟨⟨Z702,Z4099,Z702,Z702⟩,Z1525,Z2560,Z3568⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1704 65) 101),Z2692,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3897,(R u1 Z37 1),(R u1 Z37 1)⟩,Z930,Z1796,Z2778⟩,⟨⟨Z288,Z3972,Z288,Z288⟩,(R u85 Z1111 85),(R u101 Z1985 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z524,Z4047,Z524,Z524⟩,(R Z1337 u122 122),(R u106 Z2361 106),Z3375⟩,⟨⟨Z771,Z4134,Z771,Z771⟩,Z1550,(R Z2641 u123 123),Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3918,(R u1 Z90 1),(R u1 Z90 1)⟩,Z995,(R Z1844 u44 44),Z2813⟩,⟨⟨Z402,Z3989,Z402,Z402⟩,(R u85 Z1168 85),Z2030,Z3193⟩,⟨⟨Z576,Z4066,Z576,Z576⟩,Z1440,(R u111 Z2415 111),Z3437⟩,⟨⟨Z795,Z4155,Z795,Z795⟩,(R u127 Z1599 127),Z2658,Z3680⟩⟩,⟨⟨⟨Z141,Z3935,Z141,Z141⟩,Z1036,(R u101 Z1889 101),(R Z2881 u64 64)⟩,⟨⟨Z471,Z4009,Z471,Z471⟩,Z1216,Z2057,(R u127 Z3293 127)⟩,⟨⟨Z621,Z4086,Z621,Z621⟩,Z1503,(R (R Z2459 u47 47) u64 64),Z3515⟩,⟨Z818,Z1648,Z2680,Z3780⟩⟩,⟨⟨⟨Z179,Z3953,Z179,Z179⟩,(R u85 Z1068 85),(R u101 Z1933 101),(R u121 Z2943 121)⟩,⟨⟨(R u106 Z501 106),Z4029,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u121 Z1280 121),(R u111 (R u101 Z2304 101) 111),Z3310⟩,⟨⟨Z715,Z4106,Z715,Z715⟩,Z1532,(R (R Z2565 u49 49) u58 58),Z3574⟩,⟨Z883,(R Z1734 u42 42),Z2696,Z3859⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
