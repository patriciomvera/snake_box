import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2677564 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (lf 29140078338053) (lf 1859779) (lf 16712016103)) (node (node (lf 84122371432581) (lf 15771877406) (lf 84122371432581) (lf 84122371432581)) (lf 1532077) (lf 1925327) (lf 679987)) (node (node (lf 29138736029701) (lf 13422362691) (lf 29138736029701) (lf 29138736029701)) (lf 1466419) (lf 1720516) (lf 7449862207)) (node (lf 10268885128) (lf 94905178124558541550665754) (lf 1008928926708973726) (lf 3506485))) (node (node (node (lf 9463472261) (lf 83572547584016) (lf 9463472261) (lf 9463472261)) (lf 30239724216359) (lf 47834058006599) (lf 9150634525732254580904)) (node (node (lf 86321394720901) (lf 98967321215016) (lf 86321394720901) (lf 86321394720901)) (lf 12684992677) (lf 1695823) (lf 8389566565)) (node (node (lf 6641530511650192507012) (lf 117661166649416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 93091568025196665124454420) (lf 1108007568553951430) (lf 3293443)) (node (lf 981886983952621714) (lf 106115557187741) (lf 1843408) (lf 3375433))) (node (node (node (lf 2617434119) (lf 105563317338136) (lf 2617434119) (lf 2617434119)) (lf 100617059360903) (lf 127008023044231) (lf 139104127590573)) (node (node (lf 96217938911367) (lf 12080144436) (lf 96217938911367) (lf 96217938911367)) (lf 7449468943) (lf 1712209) (lf 16712130743)) (node (node (lf 118207768879251) (lf 15033262176) (lf 118207768879251) (lf 118207768879251)) (lf 93696104730989123407757334) (lf 1794139) (lf 3424537)) (node (lf 86441664369572064459407374) (lf 4362592311) (lf 1062977070778040484) (lf 3490135))) (node (node (node (lf 40133852209159) (lf 117658213859356) (lf 40133852209159) (lf 40133852209159)) (lf 89464347826474012186542088) (lf 110514274869385) (lf 130857723298000)) (node (node (lf 1812111379) (lf 125356540198966) (lf 1812111379) (lf 1812111379)) (lf 106114751783081) (lf 15101206729) (lf 16980598971)) (node (lf 7896026202252887867526) (lf 35737953558553) (lf 53332690001999) (lf 3375401)) (node (lf 53328528777241) (lf 1581121) (lf 9076870068535266164902) (lf 3408231)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (lf 99517413531813) (lf 11953832472922519257092) (lf 136904835915945)) (node (node (lf 110511187370117) (lf 12080021539) (lf 110511187370117) (lf 110511187370117)) (lf 1925307) (lf 1679437) (lf 2023635)) (node (node (lf 99516339626131) (lf 15033172035) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 1605780) (lf 1024065)) (node (lf 32437673631771) (lf 16845889723) (lf 1843297) (lf 3424567))) (node (node (node (lf 11074117765) (lf 13087408144) (lf 11074117765) (lf 11074117765)) (lf 56627600613383) (lf 56630687883271) (lf 1958123)) (node (node (lf 112711552868493) (lf 13087604776) (lf 112711552868493) (lf 112711552868493)) (lf 15906349229) (lf 7449731143) (lf 991351)) (node (node (lf 30238650343447) (lf 15772221512) (lf 30238650343447) (lf 30238650343447)) (lf 103366241173652) (lf 1108007568553853078) (lf 3482023)) (node (lf 51129505521685) (lf 139100906021021) (lf 1053968771944571074) (lf 3539273))) (node (node (node (lf 10134560903) (lf 117657945423896) (lf 10134560903) (lf 10134560903)) (lf 819750800968704134) (lf 8486466154191170060422) (lf 7449927759)) (node (node (lf 927837190414786694) (lf 123157382692916) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702671) (lf 53331750363153) (lf 2039929)) (node (node (lf 100615582834823) (lf 126459138850916) (lf 100615582834823) (lf 100615582834823)) (lf 135801968320663) (lf 16846151899) (lf 3244315)) (node (lf 855771350710796430) (lf 4228309039) (lf 1892455) (lf 3375457))) (node (node (node (lf 40134925950981) (lf 10469859356) (lf 40134925950981) (lf 40134925950981)) (lf 97318121808009) (lf 936859236700815496) (lf 129757943038128)) (node (node (lf 12013707411) (lf 138550679928886) (lf 12013707411) (lf 12013707411)) (lf 12953460911) (lf 8265082710607389065360) (lf 8389501021)) (node (lf 48932092846089) (lf 66524279136281) (lf 6510338079) (lf 3522857)) (node (lf 87046201075363972919820304) (lf 12953567420) (lf 57731273498697) (lf 3539303)))) (node (node (node (node (lf 106662426886276) (lf 3219847) (lf 106662426886276) (lf 106662426886276)) (lf 125905424130181) (lf 15369576645) (lf 15638241449)) (node (node (lf 7379382255801213173892) (lf 13422362659) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315267629) (lf 100344827939109294114897932) (lf 2056371)) (node (node (lf 10537345173) (lf 15435874371) (lf 10537345173) (lf 10537345173)) (lf 12148170899) (lf 103367511432038939215151174) (lf 8389599329)) (node (lf 102815008792731) (lf 1548349) (lf 6510321745) (lf 3440955))) (node (node (node (lf 13221798021) (lf 15771762704) (lf 13221798021) (lf 13221798021)) (lf 88859811084653856798556166) (lf 118211393167559) (lf 68726792429645)) (node (node (lf 1171471) (lf 125355600674856) (lf 1171471) (lf 1171471)) (lf 3288719399) (lf 14966989007) (lf 974951)) (node (node (lf 47832447000599) (lf 125358687682646) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 53332287348761) (lf 3178761)) (node (lf 86321998758028) (lf 106115557073053) (lf 107598382910851810972958756) (lf 3342667))) (node (node (node (lf 11208351879) (lf 15771828248) (lf 11208351879) (lf 11208351879)) (lf 31338833174565) (lf 57729259986953) (lf 16040911023)) (node (node (lf 82209907429036952849072136) (lf 136351522422836) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819226767) (lf 15101206735) (lf 2040054)) (node (node (lf 118208171532435) (lf 15772467302) (lf 118208171532435) (lf 118208171532435)) (lf 1107986125593821334) (lf 1126021967331868826) (lf 3359007)) (node (lf 999903581552427150) (lf 106115691405471) (lf 108203214755541699262988326) (lf 3539297))) (node (node (node (lf 40134926082057) (lf 92369580261406) (lf 40134926082057) (lf 40134926082057)) (lf 1044931881915957412) (lf 1044949476249731208) (lf 958515)) (node (node (lf 14161240211) (lf 117660629778496) (lf 14161240211) (lf 14161240211)) (lf 11879686313) (lf 6107586579) (lf 139105000063164)) (node (lf 84628054252196339615170568) (lf 66524279119913) (lf 6376054815) (lf 3309867)) (node (lf 811043) (lf 1597507) (lf 57731273269289) (lf 3244399)))) (node (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (lf 810742502202318980) (lf 13758931077) (lf 16712016073)) (node (node (lf 24740957921293) (lf 15435874339) (lf 24740957921293) (lf 24740957921293)) (lf 90673421238059478307602444) (lf 15906480325) (lf 1126035161941164210)) (node (node (lf 99516339626117) (lf 16643981379) (lf 99516339626117) (lf 99516339626117)) (lf 93089501971846011145191444) (lf 103367511432038939215052822) (lf 3195139)) (node (lf 120409073901723) (lf 33538661785629) (lf 15101313232) (lf 3293509))) (node (node (node (lf 2617319431) (lf 10200834072) (lf 2617319431) (lf 2617319431)) (lf 127005338443943) (lf 118210990497927) (lf 15906676941)) (node (node (lf 87420906365063) (lf 136350717116456) (lf 87420906365063) (lf 87420906365063)) (lf 4228243495) (lf 13893165199) (lf 7986798647)) (node (node (lf 47832447049751) (lf 136353804124246) (lf 47832447049751) (lf 47832447049751)) (lf 93694038668630720082395158) (lf 66526963769417) (lf 3408145)) (node (lf 17044242358287) (lf 139100905971869) (lf 130307766132933) (lf 3359063))) (node (node (node (lf 13356032135) (lf 92369446043676) (lf 13356032135) (lf 13356032135)) (lf 31339370061833) (lf 99135754527523827993837576) (lf 16040960177)) (node (node (lf 936845489248256140) (lf 13087719478) (lf 936845489248256140) (lf 936845489248256140)) (lf 1450033) (lf 14027432137) (lf 1024123)) (node (node (lf 118209782210711) (lf 16644923512) (lf 118209782210711) (lf 118209782210711)) (lf 31339772813353) (lf 68725987057693) (lf 3326241)) (node (lf 18144022437905) (lf 105015911309471) (lf 9076870068535266394310) (lf 3457381))) (node (node (node (lf 110510650499207) (lf 109961766567966) (lf 110510650499207) (lf 110510650499207)) (lf 1044931881915941000) (lf 1794253) (lf 1007699)) (node (node (lf 29138736029715) (lf 12885778496) (lf 29138736029715) (lf 29138736029715)) (lf 106114751733905) (lf 1728659) (lf 1007679)) (node (lf 84122707067016) (lf 66524816023577) (lf 123710025162911) (lf 3178801)) (node (lf 55528357437477) (lf 811075) (lf 66527500509225) (lf 3359091))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375481) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894341157) (lf 1613893) (lf 15638257865)) (node (node (lf 92918464454789) (lf 136350046027806) (lf 92918464454789) (lf 92918464454789)) (lf 1925293) (lf 1794243) (lf 111830139851395718072385586)) (node (node (lf 29139004465157) (lf 13423370312) (lf 29139004465157) (lf 29139004465157)) (lf 3691421747) (lf 1720468) (lf 14093861976347205419070)) (node (lf 10268868744) (lf 12819341499) (lf 1008928926708908190) (lf 3522869))) (node (node (node (lf 10000343173) (lf 92368640737296) (lf 10000343173) (lf 10000343173)) (lf 56628003282983) (lf 56630687899719) (lf 893035)) (node (node (lf 95117487743109) (lf 100066832859176) (lf 95117487743109) (lf 95117487743109)) (lf 11611185293) (lf 5436465223) (lf 8389566517)) (node (node (lf 1237015) (lf 123158724870216) (lf 1237015) (lf 1237015)) (lf 93091568025198314593222676) (lf 999917328870719638) (lf 3326211)) (node (lf 33537051025429) (lf 139101174472891) (lf 1859683) (lf 3424585))) (node (node (node (lf 4764917767) (lf 10201096216) (lf 4764917767) (lf 4764917767)) (lf 127005875364007) (lf 8486466157489772093634) (lf 130307497500845)) (node (node (lf 113810124955783) (lf 13087703092) (lf 113810124955783) (lf 113810124955783)) (lf 91277957943850287122137102) (lf 53331750412361) (lf 16577781975)) (node (node (lf 87421443301511) (lf 15772418144) (lf 87421443301511) (lf 87421443301511)) (lf 93696104730988573316399126) (lf 6241869851) (lf 3473689)) (node (lf 122606218076311) (lf 4228341815) (lf 1044961022799544484) (lf 3539287))) (node (node (node (lf 40134925950983) (lf 123155772080156) (lf 40134925950983) (lf 40134925950983)) (lf 89464347826477860678582280) (lf 128106595147913) (lf 130857723297968)) (node (node (lf 5570256915) (lf 126456051843126) (lf 5570256915) (lf 5570256915)) (lf 97318524493969) (lf 123709085524113) (lf 16846119099)) (node (lf 7896026205551422750854) (lf 66524816023607) (lf 6510338135) (lf 3408169)) (node (lf 53328528777233) (lf 106115691421873) (lf 9076870067985174806694) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 11953940561512599404548) (lf 128108608430249)) (node (node (lf 110512261111941) (lf 12214255651) (lf 110512261111941) (lf 110512261111941)) (lf 128655344124076) (lf 5436448837) (lf 2023603)) (node (node (lf 10537312403) (lf 15033983072) (lf 10537312403) (lf 10537312403)) (lf 3691405331) (lf 1761367) (lf 991329)) (node (lf 50029859676187) (lf 12550824091) (lf 6510338137) (lf 3473719))) (node (node (node (lf 13221601413) (lf 109960827043856) (lf 13221601413) (lf 13221601413)) (lf 56628540203047) (lf 98530627489893313900199942) (lf 1925347)) (node (node (lf 112710479093893) (lf 109962437656616) (lf 112710479093893) (lf 112710479093893)) (lf 15906218125) (lf 5302181903) (lf 8121147495)) (node (node (lf 47830836387863) (lf 136352864600136) (lf 47830836387863) (lf 47830836387863)) (lf 99517749035156) (lf 9076798001593970114710) (lf 3514795)) (node (lf 85835946946058649289785356) (lf 106115557138605) (lf 1876069) (lf 3162443))) (node (node (node (lf 11208302727) (lf 123155503644696) (lf 11208302727) (lf 11208302727)) (lf 1035927981531660455) (lf 8486466157489704943750) (lf 7449927727)) (node (node (lf 927837191354310790) (lf 125356405981236) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226791) (lf 12396644407632502292496) (lf 113643491687329514818043960)) (node (node (lf 118207768879239) (lf 15772450916) (lf 118207768879239) (lf 118207768879239)) (lf 855784546461073558) (lf 14967070875) (lf 3375389)) (node (lf 999886538786652302) (lf 4228309023) (lf 57731273252903) (lf 3440993))) (node (node (node (lf 22541666230281) (lf 136349911810076) (lf 22541666230281) (lf 22541666230281)) (lf 128104984289445) (lf 8560226109437932765320) (lf 974965)) (node (node (lf 14161191059) (lf 12885450816) (lf 14161191059) (lf 14161191059)) (lf 11879702673) (lf 1728595) (lf 8389500989)) (node (lf 84626873552489231146975240) (lf 35737953542185) (lf 6376087639) (lf 3162411)) (node (lf 303139) (lf 106115624304816) (lf 57731273498665) (lf 3244397)))) (node (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (lf 99517413499013) (lf 13490495621) (lf 136904835899593)) (node (node (lf 7379454313395251101828) (lf 14362001443) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094009381) (lf 14027432133) (lf 1859795)) (node (node (lf 99516071190661) (lf 15436636262) (lf 99516071190661) (lf 99516071190661)) (lf 12550856883) (lf 103366625961301253300994070) (lf 8120967233)) (node (lf 120407194837147) (lf 33539064504349) (lf 6510288929) (lf 3350935))) (node (node (node (lf 1105927) (lf 136349106503696) (lf 1105927) (lf 1105927)) (lf 88859811120685952352403462) (lf 127007486189767) (lf 68726792429613)) (node (node (lf 17043571204103) (lf 126455112319016) (lf 17043571204103) (lf 17043571204103)) (lf 4228259887) (lf 16040730831) (lf 974935)) (node (node (lf 47830836371475) (lf 126458199326806) (lf 47830836371475) (lf 47830836371475)) (lf 31339772796967) (lf 66526426882121) (lf 3178765)) (node (lf 103364630364308) (lf 139101174472877) (lf 107598678058756990325784612) (lf 3391821))) (node (node (node (lf 13355835527) (lf 136349643374616) (lf 13355835527) (lf 13355835527)) (lf 22542605918217) (lf 99135754527527676485877828) (lf 16040714415)) (node (node (lf 82209907429036952849055752) (lf 138550545711156) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040583343) (lf 123709085573265) (lf 16712122600)) (node (node (lf 118209782145171) (lf 136354877866086) (lf 118209782145171) (lf 118209782145171)) (lf 1107989974220062870) (lf 53332555816989) (lf 3440927)) (node (lf 18144022470681) (lf 106115691372719) (lf 108203214782563847118569510) (lf 3375461))) (node (node (node (lf 79791760605864921497911300) (lf 100066161770526) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 974931)) (node (node (lf 7748434236364146507923) (lf 123158187999296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 12470404365078690807826) (lf 16980590780)) (node (lf 84628054252200188107210760) (lf 66524279119897) (lf 123710025195735) (lf 3326251)) (node (lf 1351717) (lf 565315) (lf 66527500738633) (lf 3285391)))) (node (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (lf 1026915284316102788) (lf 15369543813) (lf 16712016041)) (node (node (lf 42333143965709) (lf 1925155) (lf 42333143965709) (lf 42333143965709)) (lf 11879686309) (lf 13758931085) (lf 8389599349)) (node (node (lf 10537312389) (lf 16644595832) (lf 10537312389) (lf 10537312389)) (lf 93091568025198314593337380) (lf 103367511432038389123694614) (lf 3227907)) (node (lf 837756402579759250) (lf 68723570810925) (lf 1843422) (lf 3342661))) (node (node (node (lf 4764803079) (lf 92369177608216) (lf 4764803079) (lf 4764803079)) (lf 100616656707719) (lf 127007083520135) (lf 15906676909)) (node (node (lf 113809185431687) (lf 138549740404776) (lf 113809185431687) (lf 113809185431687)) (lf 3154436111) (lf 16040845519) (lf 7986667575)) (node (node (lf 47832446984199) (lf 138552827412566) (lf 47832446984199) (lf 47832446984199)) (lf 93696104730989123407855654) (lf 53332287234073) (lf 3440913)) (node (lf 34636696870927) (lf 139100905906333) (lf 128108474179749) (lf 3408215))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (lf 57728186064937) (lf 99135754527527676485877768) (lf 15906709713)) (node (node (lf 936845489248256136) (lf 109963377180726) (lf 936845489248256136) (lf 936845489248256136)) (lf 26941055115281) (lf 15101206733) (lf 8389615707)) (node (node (lf 118209782145159) (lf 16912449643) (lf 118209782145159) (lf 118209782145159)) (lf 31339772813337) (lf 68725718491165) (lf 3211559)) (node (lf 53328528793625) (lf 105015642808479) (lf 9076870068535266394278) (lf 3506533))) (node (node (node (lf 92919001325703) (lf 117658348077086) (lf 92919001325703) (lf 92919001325703)) (lf 483375) (lf 1925325) (lf 1007667)) (node (node (lf 29139004465171) (lf 15772155968) (lf 29139004465171) (lf 29139004465171)) (lf 12953460905) (lf 14698602707) (lf 909407)) (node (lf 84122707067016) (lf 66524279021593) (lf 123710025097375) (lf 3375413)) (node (lf 29139809902597) (lf 1614019) (lf 15638257893) (lf 3391859))))) (node (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (lf 55528357404677) (lf 55530505183301) (lf 15638257833)) (node (node (lf 110510650499205) (lf 138549069316126) (lf 110510650499205) (lf 110510650499205)) (lf 1532079) (lf 1925339) (lf 2056439)) (node (node (lf 99516071190675) (lf 14362001475) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 14094467220) (lf 1024121)) (node (lf 1269787) (lf 12685107355) (lf 1008928926440472734) (lf 3359031))) (node (node (node (lf 11074084997) (lf 100065222246416) (lf 11074084997) (lf 11074084997)) (lf 30239321546759) (lf 47833655336967) (lf 909419)) (node (node (lf 112709673787525) (lf 105564391079976) (lf 112709673787525) (lf 112709673787525)) (lf 15906218149) (lf 6376005711) (lf 7852564533)) (node (node (lf 30238247673875) (lf 125357748158536) (lf 30238247673875) (lf 30238247673875)) (lf 103915996881045) (lf 1108007568553951382) (lf 3350935)) (node (lf 51131384569883) (lf 103916399665309) (lf 6913040483) (lf 3457353))) (node (node (node (lf 4765048839) (lf 13087473688) (lf 4765048839) (lf 4765048839)) (lf 127005338427527) (lf 7896134315035445444742) (lf 9298226494919463764140)) (node (node (lf 113811198697607) (lf 109963242962996) (lf 113811198697607) (lf 113811198697607)) (lf 11879702695) (lf 53331750395977) (lf 16577781943)) (node (node (lf 100615985504407) (lf 136354475212896) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 104576584825608357357961242) (lf 3490073)) (node (lf 122606218076303) (lf 4228341791) (lf 1062975421309026468) (lf 3391835))) (node (node (node (lf 22541666164741) (lf 125354795368476) (lf 22541666164741) (lf 22541666164741)) (lf 89464347826477860678565896) (lf 128107132035269) (lf 130857723101360)) (node (node (lf 10134659219) (lf 15772074038) (lf 10134659219) (lf 10134659219)) (lf 11879702697) (lf 14027399313) (lf 1135045110511911098)) (node (lf 1253401) (lf 31339772715033) (lf 53332690001951) (lf 3457321)) (node (lf 53328528744465) (lf 106115624304816) (lf 1908841) (lf 3457383)))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (lf 99517145063557) (lf 13758963909) (lf 16712016101)) (node (node (lf 110512261177481) (lf 12885426211) (lf 110512261177481) (lf 110512261177481)) (lf 1417261) (lf 6241755205) (lf 2056419)) (node (node (lf 12147925139) (lf 15301640259) (lf 12147925139) (lf 12147925139)) (lf 12282405043) (lf 48934106488855) (lf 991297)) (node (lf 10404369013426366930962) (lf 16845856923) (lf 6510338129) (lf 3506487))) (node (node (node (lf 11074183301) (lf 117657408552976) (lf 11074183301) (lf 11074183301)) (lf 56628540137479) (lf 98531217785703672605851654) (lf 2056427)) (node (node (lf 918828891648401540) (lf 117659019165736) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 7449731087) (lf 8121147479)) (node (node (lf 30238247673863) (lf 138551887888456) (lf 30238247673863) (lf 30238247673863)) (lf 846776247694688404) (lf 53332287348809) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 106115557138589) (lf 107598678076773038304280644) (lf 3244363))) (node (node (node (lf 13355786375) (lf 125354526933016) (lf 13355786375) (lf 13355786375)) (lf 1035923583082487942) (lf 1646665) (lf 13503516619794991923246)) (node (node (lf 44533509529617) (lf 126455917625396) (lf 44533509529617) (lf 44533509529617)) (lf 11745419407) (lf 123709085573321) (lf 16712122600)) (node (node (lf 118209782161559) (lf 136354743648356) (lf 118209782161559) (lf 118209782161559)) (lf 1107989974220161190) (lf 14698569883) (lf 3391773)) (node (lf 999903581552459926) (lf 4228243487) (lf 108203214782563847118798918) (lf 3490145))) (node (node (node (lf 40133852274697) (lf 138548935098396) (lf 40133852274697) (lf 40133852274697)) (lf 128104984289417) (lf 1044945627757707400) (lf 958563)) (node (node (lf 10403111059) (lf 13087801408) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 6107619411) (lf 114852565098911132447113276)) (node (lf 84628054144109948558278664) (lf 66524816023605) (lf 52232909938719) (lf 3195179)) (node (lf 319523) (lf 12953567408) (lf 66527500755017) (lf 3342701)))) (node (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (lf 125906229502117) (lf 125907571875973) (lf 136904835899561)) (node (node (lf 7379454317793297612932) (lf 15033172003) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3020201997) (lf 15906513101) (lf 1859763)) (node (node (lf 10268876933) (lf 1925187) (lf 10268876933) (lf 10268876933)) (lf 12282388627) (lf 103367511432038939215151126) (lf 3162371)) (node (lf 102815008776339) (lf 68723570860085) (lf 6510223393) (lf 3547567))) (node (node (node (lf 1006706695) (lf 138548129792016) (lf 1006706695) (lf 1006706695)) (lf 100617059377319) (lf 113812943986823) (lf 13429788191944845393964)) (node (node (lf 25840603766799) (lf 11275165736) (lf 25840603766799) (lf 25840603766799)) (lf 3288719375) (lf 14966972615) (lf 974903)) (node (node (lf 47832446984211) (lf 14362173526) (lf 47832446984211) (lf 47832446984211)) (lf 31339772698647) (lf 48934106505241) (lf 3211535)) (node (lf 103364630315148) (lf 139101174472861) (lf 107598678076771388835266596) (lf 3178833))) (node (node (node (lf 11208417415) (lf 138548666662936) (lf 11208417415) (lf 11208417415)) (lf 31339370061863) (lf 99135164195684672269221896) (lf 1076488969238724782)) (node (node (lf 792713258540826760) (lf 105565330604086) (lf 792713258540826760) (lf 792713258540826760)) (lf 16040452239) (lf 14027448465) (lf 2040040)) (node (node (lf 100615985488007) (lf 138553901154406) (lf 100615985488007) (lf 100615985488007)) (lf 9076653868811560468630) (lf 68725718605853) (lf 3490079)) (node (lf 18144022470673) (lf 106115691372703) (lf 108203214782563297027211302) (lf 3391845))) (node (node (node (lf 84122371432583) (lf 105563719991326) (lf 84122371432583) (lf 84122371432583)) (lf 1044928033423917192) (lf 1695949) (lf 974899)) (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (lf 12953460909) (lf 1761491) (lf 16980476092)) (node (lf 84628054252200188107194376) (lf 35737953443865) (lf 123710025195679) (lf 3391789)) (node (lf 29140078370853) (lf 581699) (lf 66527500738601) (lf 3309935)))) (node (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (lf 1026919682631049348) (lf 8412634141899923931268) (lf 15638012073)) (node (node (lf 24740957888517) (lf 16643981347) (lf 24740957888517) (lf 24740957888517)) (lf 12685025453) (lf 15906480269) (lf 8121131109)) (node (node (lf 12147990677) (lf 16912449603) (lf 12147990677) (lf 12147990677)) (lf 93091568025198314593337364) (lf 118211661586583) (lf 3252619)) (node (lf 981871590655615122) (lf 68723570810909) (lf 15101313232) (lf 3211591))) (node (node (node (lf 2617368583) (lf 98966247473176) (lf 2617368583) (lf 2617368583)) (lf 127005875314855) (lf 127008023109831) (lf 16980484301)) (node (node (lf 96217938927759) (lf 100067638165556) (lf 96217938927759) (lf 96217938927759)) (lf 4228243471) (lf 16040714383) (lf 16712130791)) (node (node (lf 87421443301523) (lf 125359358771296) (lf 87421443301523) (lf 87421443301523)) (lf 93696104730989123407855638) (lf 66526963769369) (lf 3375385)) (node (lf 86441664369572614550798358) (lf 9298010295745849426076) (lf 130307497435301) (lf 3424599))) (node (node (node (lf 22541129293831) (lf 105563585773596) (lf 22541129293831) (lf 22541129293831)) (lf 89464347826477860678582308) (lf 99135754527527676485861384) (lf 15906709681)) (node (node (lf 936845489248239752) (lf 117659958689846) (lf 936845489248239752) (lf 936845489248239752)) (lf 35737416572945) (lf 123709085556881) (lf 8255135803)) (node (node (lf 6715326495144419672198) (lf 16913358972) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279136309) (lf 1826911) (lf 3227943)) (node (lf 18143888220177) (lf 864796144299262110) (lf 8781695141208057757862) (lf 3539301))) (node (node (node (lf 110511187370119) (lf 123155906297886) (lf 110511187370119) (lf 110511187370119)) (lf 10994736881380318609442) (lf 1695939) (lf 811091)) (node (node (lf 15944596496389) (lf 136352327729216) (lf 15944596496389) (lf 15944596496389)) (lf 11879653521) (lf 14430134419) (lf 909375)) (node (lf 10268885140) (lf 4228358203) (lf 122610245099679) (lf 3391797)) (node (lf 55528894308389) (lf 1630403) (lf 128108608659657) (lf 3506547))))) (node (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 55530236715013) (lf 136904835915977)) (node (node (lf 92919001325701) (lf 11274616867) (lf 92919001325701) (lf 92919001325701)) (lf 1925295) (lf 1053962173398220994) (lf 2023651)) (node (node (lf 10268876947) (lf 14362894422) (lf 10268876947) (lf 10268876947)) (lf 3557187603) (lf 14094467220) (lf 1024097)) (node (lf 17044376608787) (lf 12819325083) (lf 1004422578034032798) (lf 3408183))) (node (node (node (lf 13221568645) (lf 9664225296) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 56630687948871) (lf 1941739)) (node (node (lf 112710479126669) (lf 11274838056) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 7449747535) (lf 2023543)) (node (node (lf 47830433718291) (lf 126457259802696) (lf 47830433718291) (lf 47830433718291)) (lf 103366241173668) (lf 1108003719927611542) (lf 3391749)) (node (lf 33537319477269) (lf 139100906021045) (lf 15504023779) (lf 3490121))) (node (node (node (lf 9597689991) (lf 109961363914776) (lf 9597689991) (lf 9597689991)) (lf 127005875298439) (lf 8486430125394151096454) (lf 1957999)) (node (node (lf 113811198828687) (lf 117659824472116) (lf 113811198828687) (lf 113811198828687)) (lf 12819243183) (lf 44535388905489) (lf 16577650871)) (node (node (lf 118208171548823) (lf 138553498501216) (lf 118208171548823) (lf 118208171548823)) (lf 135802505322647) (lf 14967070931) (lf 3522841)) (node (lf 122608365592727) (lf 34638307647519) (lf 1062977070777794724) (lf 3318163))) (node (node (node (lf 40133852209157) (lf 126454307012636) (lf 40133852209157) (lf 40133852209157)) (lf 128104984289447) (lf 1044949476249747652) (lf 130857454665904)) (node (node (lf 10403094675) (lf 136351656640566) (lf 10403094675) (lf 10403094675)) (lf 106114751783057) (lf 15101206673) (lf 2072701)) (node (lf 48929945346057) (lf 66524279136297) (lf 6510338127) (lf 3506473)) (node (lf 53330676293657) (lf 106115624304816) (lf 66527500755045) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 125906229469349) (lf 125907840344261) (lf 15638241481)) (node (node (lf 110512261243017) (lf 1597475) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 7315497029) (lf 2056403)) (node (node (lf 99516339658901) (lf 15302418532) (lf 99516339658901) (lf 99516339658901)) (lf 12550840499) (lf 52232641470535) (lf 794689)) (node (lf 87421711769747) (lf 9224227824150620029082) (lf 6510321753) (lf 3522871))) (node (node (node (lf 13221666949) (lf 123154966773776) (lf 13221666949) (lf 13221666949)) (lf 88858040197222780681601030) (lf 98531217821735768159698950) (lf 1941613)) (node (node (lf 918828892453707908) (lf 123156577386536) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 14027448519) (lf 8121147447)) (node (node (lf 47830433718279) (lf 123159664394326) (lf 47830433718279) (lf 47830433718279)) (lf 103366241058964) (lf 66526963769431) (lf 3383707)) (node (lf 85837127663781805736230924) (lf 139101174472885) (lf 107598678076773038304280612) (lf 3293515))) (node (node (node (lf 10134610055) (lf 126454038577176) (lf 10134610055) (lf 10134610055)) (lf 1384489) (lf 40136939708425) (lf 16040911055)) (node (node (lf 82208726765350394861289480) (lf 15772057652) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 16040452263) (lf 14027448521) (lf 16712122600)) (node (node (lf 100615985488019) (lf 138553766936676) (lf 100615985488019) (lf 100615985488019)) (lf 1107989974220161174) (lf 16846119067) (lf 3440925)) (node (lf 999903581552459918) (lf 106115691405495) (lf 108203214782563847118798886) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 10603487262) (lf 40134926016521) (lf 40134926016521)) (lf 792726454291169416) (lf 1044949476249747592) (lf 958547)) (node (node (lf 14161207443) (lf 109964048269376) (lf 14161207443) (lf 14161207443)) (lf 97318390276241) (lf 5839151123) (lf 16980590828)) (node (lf 84628054252200188107210772) (lf 31339638497305) (lf 6376054863) (lf 3244331)) (node (lf 417827) (lf 12953551024) (lf 66527500754985) (lf 3211631)))) (node (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (lf 125906229436549) (lf 15369609413) (lf 128108474212521)) (node (node (lf 1155085) (lf 15301640227) (lf 1155085) (lf 1155085)) (lf 7315365933) (lf 14027432077) (lf 1728691)) (node (node (lf 12147957909) (lf 1925315) (lf 12147957909) (lf 12147957909)) (lf 1482805) (lf 103367511405016791359471638) (lf 3187075)) (node (lf 120407194820755) (lf 68723839311925) (lf 106389051217826615441096736) (lf 3227973))) (node (node (node (lf 1543577607) (lf 86871619387416) (lf 1543577607) (lf 1543577607)) (lf 96218610196615) (lf 127008023060679) (lf 16980484325)) (node (node (lf 9961593105863934074886) (lf 15771959336) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449485359) (lf 16040714439) (lf 7986798679)) (node (node (lf 47830836371463) (lf 15772336214) (lf 47830836371463) (lf 47830836371463)) (lf 34638307581975) (lf 66526426882073) (lf 3293455)) (node (lf 1302559) (lf 139100905971885) (lf 125909316706469) (lf 3277139))) (node (node (node (lf 13355901063) (lf 10469269532) (lf 13355901063) (lf 13355901063)) (lf 31339370061861) (lf 99135754491495030974873608) (lf 16040960209)) (node (node (lf 7674638247921714299016) (lf 12214362166) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8781505959783715618958) (lf 123709085556937) (lf 2056315)) (node (node (lf 118208171532423) (lf 16643981419) (lf 118208171532423) (lf 118208171532423)) (lf 35737953558581) (lf 53332555702301) (lf 3522847)) (node (lf 53328528793629) (lf 106115691307167) (lf 128108608413863) (lf 3424613))) (node (node (node (lf 92918464454791) (lf 10603749406) (lf 92918464454791) (lf 92918464454791)) (lf 1044931881915957384) (lf 1679555) (lf 1007715)) (node (node (lf 15944596496403) (lf 126456722931776) (lf 15944596496403) (lf 15944596496403)) (lf 11879686289) (lf 1794259) (lf 1007727)) (node (lf 84122774184073) (lf 66524816023593) (lf 123710025162959) (lf 3457327)) (node (lf 24741763391493) (lf 680003) (lf 57731139051561) (lf 3482023)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3539327) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1368103) (lf 1630279) (lf 136904835670185)) (node (node (lf 9887797121270329483268) (lf 16912449571) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906250925) (lf 1062963875027648652) (lf 8121131061)) (node (node (lf 12147925125) (lf 16913031292) (lf 12147925125) (lf 12147925125)) (lf 93091568007182266614972436) (lf 122609976533143) (lf 3260675)) (node (lf 981886983818403986) (lf 106115557187765) (lf 15101313232) (lf 3342663))) (node (node (node (lf 4764852231) (lf 100065759117336) (lf 4764852231) (lf 4764852231)) (lf 127004935774343) (lf 118211393151111) (lf 16980484269)) (node (node (lf 113810124972175) (lf 105565196386356) (lf 113810124972175) (lf 113810124972175)) (lf 7449600047) (lf 8781650092566125265038) (lf 16712130775)) (node (node (lf 100615582834835) (lf 126458870415456) (lf 100615582834835) (lf 100615582834835)) (lf 93696104703966975552176150) (lf 66526426767385) (lf 3408153)) (node (lf 86441664369572614550765582) (lf 1564735) (lf 1062977070778040516) (lf 3473751))) (node (node (node (lf 22541666164743) (lf 109961632350236) (lf 22541666164743) (lf 22541666164743)) (lf 89464347790445215167578120) (lf 114912455614661) (lf 15638077617)) (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (lf 11215908654132681342992) (lf 14027432081) (lf 16980599003)) (node (node (lf 7895918115861830975622) (lf 138555109113976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953558569) (lf 6510338139) (lf 3309863)) (node (lf 35736342732825) (lf 860289795624386718) (lf 9076843046387410583718) (lf 3359079))) (node (node (node (lf 110512261111943) (lf 126454441230366) (lf 110512261111943) (lf 110512261111943)) (lf 1433773) (lf 1794255) (lf 811059)) (node (node (lf 29139004497941) (lf 138551351017536) (lf 29139004497941) (lf 29139004497941)) (lf 12953460881) (lf 14161584277) (lf 778303)) (node (lf 84122707067016) (lf 4094124083) (lf 122609976598687) (lf 3473717)) (node (lf 55528088969221) (lf 1728707) (lf 128108608659625) (lf 3539315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2586211852d0a21 0x20603a80810021 0xd2e1a5868b06a5 0x421a9c30d069d) (w 0x1f524b1c07d0112 0x19cc2894965902a 0x1cbc3dc85138a32 0x19ce0b9873d0a33)) (q (w 0x1ee24b3c3ad0651 0x144c3d089699032 0x25ae21185f108b2 0x1e342e8867f067d) (w 0x1f04394872b0fca 0x17c411385130f7e 0x1e12394c6bb0846 0x25b639e872b9032))) (q (q (w 0x25be181816f067a 0x121c05780bb01ad 0x25c6017841c8177 0x1bbc28085030c6e) (w 0x66a4b9c4f70dbe 0x25a439e497581ce 0x5cc4bcc51512ef 0x14524bdc06d0a6a)) (q (w 0x140a4bec6750d02 0x2606377897f8d1e 0x4e44c1c3030679 0x4140898010930b) (w 0x262640c8816930f 0x262e09e81430021 0x148e29186890a51 0x14124c6c5770862)))) (q (q (q (w 0x1a3c4c7c11f0826 0x264e07f831c9323 0x1b444cac6850ddd 0xf441eb828a932f) (w 0x26662d285cc87a3 0x140a3a6c8150e99 0x13842cc499b822e 0x1cbc3fc8682933b)) (q (w 0x1af430386cc8ff3 0x267e408876c8c0f 0x26863f287f70f7d 0xcec4d1c72b0ef5) (w 0x269e31b85be934b 0xc7a4d4c6170b7d 0x1f3c3e649ab86ba 0x26b621b85268f9b))) (q (q (w 0x14024d7c5790a49 0x10e429149b1881a 0x26d62f3893c9367 0xca24dbc6190da9) (w 0xbb414549b98d16 0xaf415d833a9377 0xaf617d83ee8577 0x16824dec7850675)) (q (w 0xc0c4d549bf89c2 0xc8c33883189357 0xc8e08b88a08633 0x22f24e0c1171189) (w 0x45c46849c3822e 0x271e31b86f4938b 0x1eba4e4c11711a5 0x11cc4e5c7710f8e))))) (q (q (q (q (w 0x1afc36849cd84fa 0x27464958921139f 0xca24e9c6c10da1 0x424eac10d0622) (w 0xbec1f349d7821a 0x276e1d786f293b3 0x1dce13e87250ee5 0x26961ae89a51355)) (q (w 0x27763be88151009 0x26924efc4f50a05 0x16ca4d2c3030d5e 0xee437949e18cfe) (w 0x278e370828a8773 0x2796236849308dd 0x1df24f3c29b0515 0x246c00849e9902a))) (q (q (w 0x27b631e86f493d7 0xd2a4f7c7cf0f01 0x18bc37a49f1846a 0x27d62b989b293e7) (w 0x1f4c4fbc8190fbd 0x1a2434b835093f3 0x27f64fc85d093f7 0x9f24ffc6df0aa1)) (q (w 0x8fc13b47718ee2 0x12643304a018c16 0x281617d86669407 0x1bca503c2fb07d9) (w 0x43c0c14a098d0a 0x52409f80109417 0x187417d8276941b 0x28461da83ee941f)))) (q (q (q (w 0x14924ebc11f13ad 0xf0419d4a1389ea 0xb2c16283e4942b 0x175c35e86cc942f) (w 0x146c39687c28baf 0x10442e14a198f1e 0x287640387a29437 0x1e2640d88070f11)) (q (w 0xf161e283cd04f9 0x1c6a1e6c06f1041 0xc3b788219002 0x1b963728698943f) (w 0xe9e1d383b70515 0x11cc00188210f59 0x2886181831a9043 0x1442511c30d0655))) (q (q (w 0xcea512c6b30ac6 0x1ad41ab8a278606 0xea41dd828a9453 0x1c8e39287228753) (w 0x1eaa392c31101e5 0x1cce2398733101e 0xca41ec82a10515 0x28ae18683530656)) (q (w 0x1e343e0c7cf0f81 0x3b60768160945b 0xa2a0b0c1fd04b9 0xf045144a2f8626) (w 0x28c61e783e89453 0x1982519c39107d5 0x144a51ac667053e 0x1aec4c24a37945a)))))) (q (q (q (q (q (w 0x198451a8644930b 0x28e6516833e946b 0x1d1a51dc7cf0f4d 0xec41e847478e5a) (w 0xa51ec3ef07da 0x26f238dc71d0e36 0x1cfc0ba471d8e5e 0x28fe2748660937b)) (q (w 0x198c33384950c89 0x290e03581729483 0x28be1218a2f069d 0x1da2522c30d064d) (w 0x1cb43c747698e5a 0x291e18880108f1f 0x1e0a524c2390515 0x287c13e472d8e5a))) (q (q (w 0x287e3b7827c8f07 0x1162525c67f0675 0x1eb42394a4d80e2 0x293e1cf828a8f5b) (w 0x1cfa528c1930aa1 0x5d43bec77d102a 0x29564b2876294a7 0xca252bc02d0651)) (q (w 0x1fdc3d24a598542 0x170252dc7430f4b 0x4a41a046418c82 0x78442e4a5d8d6a) (w 0x1c54001485d83ce 0xf2c52e47158e2e 0x1d963fb87648e2f 0x28e428b4a5f8e86)))) (q (q (q (w 0x23541ba88a294c3 0xd841b288a494c7 0x19d419c4a6394c6 0x4ac43943398682) (w 0x299601380108683 0x145a533c41b0b85 0xc40084a698d02 0x29b6080817494d7)) (q (w 0x29be0fe85f704c1 0x1cbe3978785067d 0x27be3a289ef0639 0xbcc06c4a718cd6) (w 0x296e52d817294e7 0x141a53ac41b0a11 0x1c45374a7781ea 0x29ee2b188ac94f3))) (q (q (w 0x29f6085818f01e5 0x3b60e780ed03a1 0x1e140e7c8190ec1 0x29fe0c981b28f0b) (w 0x5f2530c6bb14c1 0xe2c34c4a8181ea 0xb34064438b871a 0x2a1604781829507)) (q (w 0xc72527c3ab149d 0x13d42824a879346 0xc7c33f85ae9513 0x199c24a86629517) (w 0x2a3e16680ca951b 0xfba548c29b0435 0xca4016821b0536 0x173433b87029527))))) (q (q (q (q (w 0x108c2b885128cef 0x19f42e64a958a6a 0x15742cd4a978a2e 0x2a6621185350a26) (w 0xfb41f482e7149d 0x2a7630686d49537 0x100c36886890a01 0x20643d08459153f)) (q (w 0x14d40918a990f72 0xc9a54cc8db0846 0xa7c37886910536 0x2a544bb816c9543) (w 0x2a4c10a83d092ef 0x140a551c32707d2 0x15d40cf8aa5821a 0xfb416481d10392))) (q (q (w 0x3d40b642c987ae 0x100c40c85050e7a 0x15c454a896b0f72 0x14d4038812b03a6) (w 0x25ac164887292d7 0xeb4527839f10b6 0x2a8c43942c991ca 0xca408e885b12d6)) (q (w 0x1b44344868b0592 0x1c44e788dd1532 0x239447188db0be2 0x26dc4e988bd14c6) (w 0xb261b2836f049e 0x2a6619580310a09 0x36a553c01113ae 0x1a245534aa9817a)))) (q (q (q (w 0xd2c1a6814f02aa 0x2a9e186891b07aa 0x24ac41984e301ad 0x16c038806b0162) (w 0x1cf43a9816d037e 0x1ee43de8819100e 0x191c27086648f73 0x2aae33c87030f7b)) (q (w 0x100c41984e308d1 0x5b42d9805b00d6 0x205c40c873d0fa6 0x1454495866f1556) (w 0x4ac35b87b9152a 0x2aae2f585a50ae2 0x2ab60c4818b1399 0x256432a84bb0b31))) (q (q (w 0x14d449584e10cca 0x854151894d1556 0xf4c14582a50536 0x254c4ac83bf079e) (w 0x74c07a8a4503e6 0xc34194811d10d6 0xdbc468836511ce 0x10442804aaf86f6)) (q (w 0x1c429a89769563 0xa6c10d8ab11256 0x2abc1a6868907ce 0x47408f886b03a6) (w 0x93c522832901ea 0x220c095830d12a6 0x23441b288e7154e 0x11a24bbc37b06de))))))) (q (q (q (q (q (q (w 0x272c1e24ab389c2 0x272e04d809908e6 0x272c0d581bb019d 0x205440387390e9e) (w 0x9442d987d50fae 0x17342e78703084e 0x15c435b87df102e 0x1c6a067c5eb0b4a)) (q (w 0xf140d6876f030e 0x201c40d87030dd2 0x7e40ff85cf0fc6 0x1f4c2d985ad04a2) (w 0x150406788190e96 0x194c419848700d6 0xba433287bd01ae 0x100c2068645015e))) (q (q (w 0xcc024804f1566 0x255c07a89d7023e 0x227448c891b12b2 0x21ac0e9836f11a2) (w 0x138435085a50db2 0x257c2b8894d0bd6 0x33e1bd89530d6e 0xcac28284130435)) (q (w 0x25ac4958ab1019e 0xf4c1a5834d0d12 0xeb452783ab10d6 0x220c4bb8391075e) (w 0x23f44ac824f154e 0xdbc468830d12a6 0xd941bd82c911ce 0x35e1098a44819f)))) (q (q (q (w 0xf4c4f58a4f0516 0xd340ad8153079e 0x33c49c86c706a2 0x23f446888e7061a) (w 0xdec1b782c912b2 0x35c4f540cf86ca 0x293c1a8815b02a6 0xf3c4ac83d30516)) (q (w 0x35e18686c5069a 0x11ba0d5c8071035 0x1240ddc60309c2 0xf540b280e502be) (w 0x1b141a6835101ae 0x1d6a109c8fd061a 0xb04119827d133e 0x6f4381825f0312))) (q (q (w 0x1d4c40d8767037e 0x145440387cf0cf2 0x5b43dc87410e8a 0x1acc44e895703a6) (w 0x47443542518ae2 0x1c429a85f704a2 0x25340af892b0066 0x85407a80e50426)) (q (w 0x7cc14d82a30652 0xa3406b8939148a 0xf4c4418a4f0516 0x48c1df83d5079e) (w 0xc343628351069a 0x256447e88d111ce 0x1b3a06bc5c902ca 0x57a109c6bd0c02))))) (q (q (q (q (w 0x23720afc007000a 0x84c06b4251939e 0xd941bd836f019e 0x35e4e788c6819f) (w 0xb261868a571489 0x54c4f580311511 0x293c12082cb069e 0xc344ac832b0652)) (q (w 0x15cc29043c58d8e 0x47c1e246e989f6 0x13f429343c591a2 0x149a39cc6c702a6) (w 0x1dbe363874f89ea 0x1543eac15313d5 0xf161e2876f0faf 0x1dbe1f7829b065d))) (q (q (w 0x274c47e83c51271 0xf16067837b06de 0x246c557824713ad 0xc341ea88830652) (w 0xdbc46882cb149e 0x27aa40bc37b12b2 0x13dc0cf497789f2 0x272e16283ec933f)) (q (w 0x275c1948a57949e 0x246c4ac834f00aa 0x140a557c30d11fa 0xfa255ac91b13ae) (w 0x256455a8241149e 0x234440b8aaf0d12 0x33c1bd836f11fa 0x1ac41543c5878a)))) (q (q (q (w 0x2574527481780e2 0xec41454ab7875e 0x100c2e24ab98742 0xf164e983c49577) (w 0x25aa55ec6130da5 0xb2c1f64abf8d12 0x298c12582c51583 0x86c193424b849e)) (q (w 0x2b16140830f1587 0xdec47382130495 0x33e06783c506ca 0x238a125ca93064d) (w 0x167a1e2c6bd157e 0x113422184b5095e 0x110e35e850b07fa 0x110c549c61911b5))) (q (q (w 0x239c12886d10daa 0xca2221c36506f6 0x15c55fca4f13ae 0xff41a6835107a6) (w 0x90c55f4ac7861a 0xff45638059157f 0x2b264e98959061a 0x2b2e02b805906a1)) (q (w 0x85c1e987d706a5 0x2564563832b049a 0x1b923ebc30d1596 0x285c1a983af0a3a) (w 0x2b2c126828507a6 0x1f5c2d48ac7061a 0x11fc4eb895907fa 0x93c56484470892)))))) (q (q (q (q (q (w 0xc3456589d307fa 0xb44f5451d889a 0xc341948a4501ca 0x110c1bd851c8faf) (w 0x192432589cc8a3b 0xf4c52787d6958f 0x2b2c4ac834d06a2 0xdec22189d3061a)) (q (w 0x13d428b89389593 0x97c282816909d6 0xcac0f9821b0062 0x1efc1bd824f13ae) (w 0x48c40c87f70ec2 0x17441a987df0fca 0x16942f5827f07a6 0x93c4a9824d0d62))) (q (q (w 0x87c1bd89d3061a 0xff455f41698b56 0x97e1868acb12b2 0xcac282821712ed) (w 0x17424bbc9d70822 0x25dc4a64abf8cfa 0xff420f825f02d2 0x1474495830d1596)) (q (w 0x2b241bd844313a6 0x206c3814169819e 0x1f8c4af88070db2 0x16942f585cd0de2) (w 0xa9414d894d0f7a 0xa2c5278a45042a 0xefc1e783d30ae2 0x2564553834b1106)))) (q (q (q (w 0xff44eb425f93a6 0x2b26018821a8a3b 0x25de19589770a0a 0x164126827f0a3a) (w 0xff420f824f04be 0x97e4e98953061a 0xa6c43581d30f71 0x291407a811d0546)) (q (w 0x2a541458a4f0652 0xf3c1e9812b0ae2 0x2a9c1a58883077e 0x24ac224853500b2) (w 0x256418683fd04be 0x97e4e9893912a6 0x112428e83ab12ed 0x1b1c12f80570fae))) (q (q (w 0x1a1434486a70d8a 0x93c18689d302d2 0x33c22183fd06f6 0x33c4e9844282d3) (w 0xdec1b7816911a2 0x23f44e98a62819f 0x33e127837b019e 0x6020b4c67d0a35)) (q (w 0x94195425f8096 0x262c221c1130306 0xd0c340851a8893 0x1fdc4bbc78b0f7e) (w 0x108c2d285d10fca 0x186430688ef11ea 0x19ec1a1498b8bca 0x1fdc40d878b0e06))))) (q (q (q (q (w 0xd0e3f187e5100e 0x21d41e585711315 0x262e47681230892 0x262c566c11702f9) (w 0x23541138359117e 0x1a9c35f86c111e2 0x210447b86d10d16 0xfb2567c6d5019e)) (q (w 0x293c568c3d105d2 0x2ae2551caa30756 0x2b4e1f683ef07a6 0xba41458ab91461) (w 0x2132518cad305ea 0x17942e885a50c1a 0x4e42b8897695a7 0x2a8c41b49778796))) (q (q (w 0x2b4c3f287f712ee 0x20fc1138851049e 0x108c30c88469547 0x20fc1ac883d1546) (w 0x1a9c35f86c11092 0x2a8e36a86d10d16 0x86c569c1170655 0x2b5e26b85a095ab)) (q (w 0xcaa1a1c3430b9d 0x92c1d5821b1382 0x1a2c221824f0c1a 0x186449449c18c32) (w 0x270430c88c495b3 0x92c1d58ad49383 0x1a2c221824f0c1a 0x2b6e3e787da95ab)))) (q (q (q (w 0x25c256ec62f0de1 0x1684280850309b6 0x6ac3f149718d12 0x18644b841ab8e06) (w 0x16ac36088d90fc7 0x18344704adf8daa 0x2b7e36086d515be 0xfa41f782f507a1)) (q (w 0x1f963fb87e495c3 0x25c2571c4d10b3d 0x230c4e0844d0c1a 0x1b5456f835915aa) (w 0x270656780cf1546 0x2a8e26885770b3d 0x1f7a567c5730b35 0x12ec32a41cf839e))) (q (q (w 0x1e0a32ac59f0cca 0x6240c380b3016a 0x2ce0ea81bd037e 0x233205ac9c10da1) (w 0x1b0447183591336 0x2d442786d10d12 0x15c444240b5819e 0x8c04947df9276)) (q (w 0x6040be83510096 0x1f663fb87d8919b 0x27060c0802302f9 0x4540c180270a09) (w 0x2b7e013850895ab 0xca205ac2130169 0xf444e54ae5822e 0xf42573c3ab149e)))))))) (q (q (q (q (q (q (q (w 0x2ba61f483ef05e6 0xb9c575c0bd05ad 0xeac5278ae707a2 0xbd41454ae795d2) (w 0xfa41f783cf07a6 0x2bbe121834c95db 0x29aa578c70510a9 0x29ae281850901de)) (q (w 0xdc441e83af15e1 0x1bcc42a4af390a6 0xd3457ac6850e0a 0x20fc18683d3142e) (w 0x2bde1b8883d06ce 0x215257cc3cf0515 0xa943828afb8dea 0x20fc1b8883d148a))) (q (q (w 0x2bdc428828b06ce 0xc3457a834d079e 0xdc441e8367107e 0x2bfe17980da95fb) (w 0x14a40758acb0021 0x1c1442945298a4a 0xa2c52282a515f6 0xd9c41f83cf10a2)) (q (w 0x2bcc57b8371107a 0x941974afb90a6 0x6440d94b018046 0x1b1407283529607) (w 0xd4a582c24d0022 0xb4582805515ea 0x2bf457d8a450652 0x20fc1868af315ee)))) (q (q (q (w 0x214c1b88367107a 0x33c12788451082 0xc3457240cf816a 0x92402a825e95e7) (w 0x97e1278a1715e6 0xffc20084830dc9 0x2bd62218a0c8dcb 0xd2418682870dca)) (q (w 0x293c48b8af495ef 0xc341cf83af15ee 0x29942824af582fa 0x295a532c6970622) (w 0x2bd61b38af511ca 0x45c57a895914ad 0x12c124425f84be 0x5e61948179061a))) (q (q (w 0xd1452bc0550491 0x18dc37843458596 0x189c378895c95eb 0xfbc14d828b0c5a) (w 0x5e257bcab7148a 0x12c4c34179822e 0x293c48b817d0302 0x97c165834502f2)) (q (w 0xd9c4724179849e 0xb1c4f3425f92b2 0x279e02685de868b 0xd123b7c3ab0edd) (w 0xfbc194832f061e 0x2bf61d788e895f7 0xf4c1e786e715ed 0xd1c48b86e495ef))))) (q (q (q (q (w 0xf3c57b8acd141a 0x1412372c30d0886 0x1a241fd8af7822e 0x1b941a5834d141a) (w 0x276a372c30d0886 0xb1c550828b0712 0xe261d783e907de 0xe244af4b0591d2)) (q (w 0x2d412f8b0506ce 0x2c04523438987c2 0x16ec57b4a478652 0x282c0248a46960b) (w 0x5f2505c3ad021e 0x1a5419349c5938a 0x2c2608b8182960f 0xcaa548ca91065d))) (q (q (w 0x13d457b4b0b8d2a 0x2c345688162961b 0xeac0248007004e 0xc441954ad1949e) (w 0x2b44008821b161b 0x5dc48d824f0756 0x2c045484ad18092 0x5dc1278ad107de)) (q (w 0x2b4653284429523 0x2c0630784e10ccd 0x364332849d015d 0xb4c580809309ce) (w 0x2c0617483ed05a2 0x2c02391c7230005 0x291c3b78a4f15a2 0x5dc0248a911416)))) (q (q (q (w 0x2d448d825f049e 0x148a0bbcb0907c2 0x5dc566476f8ae6 0x282e037845c82ef) (w 0x5da523c2e9149d 0x1b920bbc3890e0a 0x5dc1f080b502f2 0x5e64e9895882ef)) (q (w 0xfbc1f683d3149d 0xffc1fd85048713 0x110c5668a0d022e 0x29ac19546e5861a) (w 0x12448d8a6514d7 0x16ec10d4a658306 0x1414221832b1523 0x1b5436886890d16))) (q (q (w 0xfbc1d5824f14ca 0x2b3408b817705b2 0x2b4605c80da94cb 0xb641f7870515f9) (w 0x5dc3728a6506ce 0xf761c183dc82ef 0xcaa372c70911f9 0xb2c1a84a65842e)) (q (w 0x1bba57ec30d06a6 0x28344e24b018c6e 0xc3448d83170886 0x5dc47e835f11ce) (w 0xc344768a6a938b 0x2c262d285ce94d7 0x29aa577c6c515dd 0x23544768149130e)))))) (q (q (q (q (q (w 0x27141bb817706ce 0xd4c57e83dc930f 0x2716344899a87bb 0x2b3252cca590655) (w 0x9544c54987930e 0x2d447888f711aa 0x1c0028162816b 0x2964582821a9317)) (q (w 0x28243684a6b8656 0x262c4e18a6a9413 0x2d41af88d90892 0x1b540bb8317049e) (w 0x1a9c3458689139e 0x261c36886c10d7a 0x23b430687e2816b 0x261c36886d502ee))) (q (q (w 0x1126306821a82ef 0x5fc1958a59004a 0x2d40bb835f1386 0x1b54368868b0d82) (w 0x2d618b824f130e 0x6d20bbc2c50695 0x16942e847e38052 0xf724c5c423130f)) (q (w 0xc341948afd1456 0x262e35b898a87bb 0xf4c14582a50de9 0xebc1f38327079e) (w 0x214457889c3861a 0xb641f34a6b85b2 0x2104535883e959b 0x2d4067837b06ce)))) (q (q (q (w 0x29ac4e988fc94d7 0x2c3e4e98852960b 0xd261e98349155d 0x1414557c4110435) (w 0x27e42d94b118656 0x100c58486a10b4a 0x2ac45598647129a 0x13c02b804905ae)) (q (w 0x25ac4958b1113ae 0x1b14441815f12a6 0xd241a68aa70d12 0x257c4358a4f07a6) (w 0xebc18689591236 0x93c58783ab075a 0x2a62027c6b30a16 0xc3408f815f89ea))) (q (q (w 0x24e40ad81530022 0x95c4e9891b009e 0x9545358b0504b6 0x13e05a80cf05b2) (w 0x6ae3de81ab1611 0xb640d581bb12a5 0xad43188aac8693 0x1f6c0df81bd0b5e)) (q (w 0x1f3c210867d0ea6 0x1d142898515100e 0x14d40b687b90e82 0x253435083491256) (w 0xa3415182a5042a 0xf3c1e985710516 0xd3444181d3077e 0x55402b804910d6))))) (q (q (q (q (w 0x1f5c07a811d00aa 0xc343598329064e 0x24644ab88530246 0x270c4af86d9113a) (w 0x1d1215ac2d912b2 0x56c3eb474195b6 0xd1c15a89390f7b 0x96402789d3159a)) (q (w 0x33c12a825b04ae 0x13e5828a6b016a 0xd2c34482411569 0x256452783d315fa) (w 0x13fc36b86988483 0x9664a68ab30692 0x2aac15ac5351255 0x254c2d481d304b2))) (q (q (w 0x12c565824710d6 0x8544a689d7023a 0xc9c07a82a3054a 0xb6435985710652) (w 0x220c1df891b061a 0xf4c1e7828b07aa 0x275a12cc959159a 0x13d419485271596)) (q (w 0xc341a882591272 0x2a5212cc91b10a6 0x6ac49585350f72 0x21ac4af81d30db2) (w 0x15c44a6811d0de6 0xa8c15282150256 0xc9c4a9893901ea 0x1a9c36286c70652)))) (q (q (q (w 0x220c14582590d0a 0xefc1ea83cf07a6 0xc3416c8241159a 0x2c144e9895910a6) (w 0x95412d8257009e 0x13e53580b5019e 0x239a0d5ca631081 0xfb2120c85306ca)) (q (w 0x1f944bb425987a2 0x211c42684231316 0x1b5435d86190c1a 0x20dc36886bd109e) (w 0x214416c83ab04b2 0x20fc1f789cf1092 0xf14549434985b2 0xeac42d825910e6))) (q (q (w 0xf1636a88e5075a 0x1b541e2860d0495 0xd9412886d10d16 0x13c0d582410692) (w 0xb6412d825514d6 0x13e05a824f019e 0xd7c41f8377161d 0x13e0278375016a)) (q (w 0x2b5205ac0550699 0x2b52067c34d0d2e 0x2834067824b8d12 0xf4c1f682c50696) (w 0x22fc1d983a30516 0xdc446788c306ee 0x12c00840cf809e 0x96e38288d284a3))))))) (q (q (q (q (q (q (w 0x33e1b8804f019e 0xd261d983a30515 0xc54293804d0021 0x60a1bac6c70d2e) (w 0x96a1e2c11515be 0x258c46686910de2 0x28340be8181020e 0xa2c179829f078a)) (q (w 0xfbc1f483cf07a6 0x230c1bb88bf049e 0x33c0278371119e 0x6044e0825089ff) (w 0x234c14f86f084a3 0xf3c1e987050516 0x1a1446783ef07d2 0xdc41bb88bf09fe))) (q (q (w 0x29ca067c0cf009e 0x10dc04980a909ba 0x1ce41268487151e 0x12c2b985770516) (w 0xf541e783d304a2 0xdd41a783510a52 0x5340be81811382 0xa141de40a98d8e)) (q (w 0xaa4145437584fe 0xdde1f68665079e 0x283227fc5a70bb1 0xf16067891b078a) (w 0x5de1e9817707d9 0x1e0405981fb0641 0x1e9c40387cf0ea6 0x17ec4a945298f46)))) (q (q (q (w 0x107422b85c10846 0x140426084db0806 0x1ce6495891b0b42 0x13442cf84bb06ed) (w 0x6e41c08ac686ef 0x95c06980d10136 0x206c3c087030642 0x201c3e7873b0f22)) (q (w 0x254c3d187a70a52 0x17042f285fb0e72 0x130426d8541083a 0x166c2d085010b0e) (w 0x246448d895706ee 0xe44359850b113a 0xd244af86d90d46 0x21ac44181d50ae2))) (q (q (w 0xdac47e89591572 0xaa4068c04f11a2 0x1a54145828d0542 0xf541e783e30602) (w 0xd444fd8833077e 0x94404089630696 0x270407a805b020e 0x5dc48d817d0302)) (q (w 0xdac47e8959078a 0x6e6067804f11a2 0x6e412bc95915d9 0x13c468836b11fa) (w 0x92c50641b9819e 0xe0606781b91236 0x2b1c12a809b01a5 0x206c3f387030ba2))))) (q (q (q (q (w 0x1e9c40387cf0e76 0xc1439c85410f46 0x130426d84870cfe 0x255c32a837701a2) (w 0x1b6444e89191236 0x108c2f8834912be 0x7542b889531256 0x256455c886b1106)) (q (w 0x13c468836b11fa 0xa2c14682a10552 0xefc1ea83cf07c6 0x2044b1834b1066) (w 0x5dc12b810704a2 0x1a24343891b12b2 0x27040dc86c50d4e 0x60402d817d01ea))) (q (q (w 0x23441b588fd0702 0x1442040c0cf009e 0xf541a540d18846 0x204054893881a7) (w 0x246c468836b11fa 0x33c027824f12b2 0x1e543ab408193a6 0x23441b388bc8153)) (q (w 0xdc41ac88e6819f 0x1b42067c0cf0373 0x186430681d592e2 0x33c128c6d51186) (w 0x75212ac081009e 0x1b54306861911b2 0x20402780cf06b2 0xdec468408184aa)))) (q (q (q (w 0xdbc42941d5907a 0x7560ea825586e2 0x20f41b289d31179 0x95e027808103aa) (w 0xd641bbc9d3107d 0x2040ea825706de 0x10ec0dd404f809e 0x18dc564832a8103)) (q (w 0x14244c086970c7e 0x23a212bc1171336 0x2bb21c0c8850272 0xfba1c4c389148e) (w 0x17121e2c3ab05ea 0x1bc2294c6ef0d1a 0xca457d86910c4e 0x1bca2a0c3af07d2))) (q (q (w 0x58a32acaa113c6 0x86a39cc30d0622 0x2a0a39dc0290546 0xff4225475380a2) (w 0x111e1fe84468897 0x11122d4c4010b51 0xfec20e444587fa 0x19163138644883b)) (q (w 0x1b323abc6c106a5 0x43c4b347918d7e 0x18d63118634821f 0x8ca117c1ed045d) (w 0x7b4118423383da 0x13ce1fb84f28463 0x10aa205c3f30815 0xfd4217442b87ea)))))) (q (q (q (q (q (w 0x10b61fa842c885f 0x1932204c3f30811 0x1a7c4d5464d8c4a 0x1e8e03f8a008f2b) (w 0x25823d3c5e91315 0x1a7c4d247b98d6e 0x1f6e35a8a148faf 0x2a82403c12b1529)) (q (w 0x1ad44bb481b876e 0x22f63628a2e907b 0x19da466c48312e5 0x189456346778d62) (w 0x258657e8a2a9237 0x2ea1a1c6b90685 0x1c8400140bb801a 0x1c6638c80028e43))) (q (q (w 0x7a001c71f0005 0x1dac13e401f8e4e 0x9f63b6827c8e3f 0xb0a14cc7750531) (w 0x1eac23942c38eee 0x1dae3d784728e4f 0x1242239c7b108e5 0x1edc27944918f66)) (q (w 0x15163e2854489e7 0x1a0a3b6c7fb0d05 0x1ff434147758ffe 0x1d4640c87508d07) (w 0xa6200fc815003d 0x20542484299902a 0x151640a85448923 0xb0a3b6c8150ed9)))) (q (q (q (w 0x1f3c3a242c38fee 0x1d563e787548e8b 0x1c9a38fc80f0e3d 0x204438c4727901e) (w 0x9f6408827c8e33 0x1e5a3aec8010eb9 0x1fcc00147779002 0x1cde3e387368007)) (q (w 0x1c823cbc7c70f31 0x1f1c3b547218f8e 0x1d663c987588ed7 0x423c9c9170021) (w 0xffc008447d88fa 0xfee1fd801087ff 0x423ccc88f0021 0xff400843f187e2))) (q (q (w 0x1006200801087fb 0x4223bc4770021 0x22a400844838906 0x1ebe48780108f57) (w 0x423d8c9030021 0x247c00847b391da 0x1f1648380108f6f 0x423e3c8d90021)) (q (w 0x211400847cf9226 0x1fde48580108fe7 0x423fdc8c30021 0x3c24340119052) (w 0x260048486801f 0xd2a006c00d090d 0x11e44664487917a 0x2ee00280ba8ffb))))) (q (q (q (q (w 0xc6a3ffc1fd1515 0x202400c1fd13c2 0x104c1ff480f80fa 0x2046281850909f2) (w 0x7ec18383050f05 0x11c240ac319063a 0x138440cc60f0822 0x2964012821a9053)) (q (w 0x259440048458656 0x27aa400c6a513d2 0x2564004800d001e 0x52409f89ea911f) (w 0x22f636285de9153 0x230e1e5835d1309 0x2c32466c9dd0639 0x4543d548d9841e))) (q (q (w 0x187423748ed820e 0x109438d490389c2 0x241e28a851309de 0x101404d84c70921) (w 0xcaa04dc6310ab6 0x1a744a7420d841a 0x13e41fd44918d36 0x156e284899b098f)) (q (w 0x232e34e869f1195 0x242e4a785f31259 0x243e1818a871309 0x244e0a4813f0f55) (w 0xfa417382f315f1 0xf4c1f6491787de 0xb1c16880d4923f 0x259e016832692c7)))) (q (q (q (w 0x6d24b5cac5061e 0x278a4b8c32f0e76 0xa7e37a86f3053e 0x88e11182290f05) (w 0xca401682a50435 0x1bd43798691064e 0xc3c4b5832892e7 0xbcc173828a92d7)) (q (w 0x25de092871a85e7 0x2c224c5c68f0a4d 0x7ac12e49a5844e 0x54407949ab83da) (w 0x63c18889c389fa 0x4b439141098212 0x19402f8722831f 0xc24092833c93af))) (q (q (w 0x89411087730e46 0x99413181ff03f2 0x278e185833c93bb 0x275c4ee49f9824a) (w 0xf541a749d793f2 0x220c363830d02b2 0x1d9440449dd91ce 0x2836340833c9403)) (q (w 0x2ba50ac6e10de5 0x4742814a2b8936 0x5ba523c4f5145f 0x1742535c12501ee) (w 0x47c1f84a73844e 0x47c2814a83821a 0x15fc2be888e9517 0x1b1c0ac8525151f))))))))) (q (q (q (q (q (q (q (q (w 0xff2549c4f51362 0x149421c81511516 0x13d44d88a8f0a42 0x28404280dc952b) (w 0x2a6603c8ad08143 0x225a550c3d507c9 0x2a9e0f581f10b5e 0x5ca4bbc12d12ed)) (q (w 0x4a419e4aab80e2 0x26ce0ab89b29567 0x140c209810d13d6 0x63a55ac4f50a02) (w 0x5d4535817301fa 0x29ae2018a76831f 0x24ac038845d02ea 0x140a53bc4f5152a))) (q (q (w 0xac20e4a9581ea 0x4740da85070936 0x28454c89ea8937 0x5440ab89ea8143) (w 0x1f560ad87d49533 0x1de221fc43f0019 0x1ed216fc2df0e3e 0x10dc290471f8e4e)) (q (w 0xa4431a47278d86 0x1024391879a8ef3 0x2b161f9801d0f6b 0x2baa563c30d0651) (w 0x1c8c3cf4acd87b6 0x2b5633f85d095a3 0x2b6e0ad81530f6d 0x982575c2b30675)))) (q (q (q (w 0x174257cc1ed03d6 0xac458440438086 0x1f644044afb856e 0x1aac2d286cb0b5e) (w 0xeb44364afd8d3a 0xebc5634b05875e 0x10e0208042961b 0x5cc587c7471019)) (q (w 0x16942d64b138d96 0x2c5e0388260962b 0x116a58cc3af1489 0x1fb2217c409085e) (w 0x1de631187790ee6 0x1c8c3cd879f085d 0x1fb607a89de885f 0x261a58dc4370bb1))) (q (q (w 0x1c422d49878d56 0x2c7e01883fa963b 0x1eba00dc01b04c1 0x2c86004800f001a) (w 0x23fa591c11f0f6d 0x126a592c7130e22 0x4a419f4b2789ea 0x1b2c3f288089653)) (q (w 0x2cb600783fc9657 0x2cbe32882430bb5 0x3c004800d0f89 0xf4c1f34b31926e) (w 0x43452c8b109667 0x149a588c98f0622 0x2cd6363843902b6 0x263c59a8aa513d5))))) (q (q (q (q (w 0x1cd405b4b3789ea 0x2cde59b88e68e6b 0x2ce654c8a8f0a45 0x1c2c59dc70f11f9) (w 0x2cfe35c89a4967b 0x11725a0c1cf04c5 0x178a5a1c7430f4a 0x101c22c4b45887a)) (q (w 0x16cc52a8260968f 0x2b1a52ac5a5044e 0xfaa5a4c3ad023a 0xf441458b4b85d2) (w 0x1bd4379863f0dc2 0x1b7c3794b4d92b2 0x254c21e888f169f 0x1e8424489f7134a))) (q (q (w 0x107c0c7845b08e6 0x13d4523852b10d6 0x17dc48c8957113a 0x63e4958071129a) (w 0x89c4d281cf04c1 0x1b0c196895303e6 0x5d407a818f0d16 0x24ac038894d0bee)) (q (w 0x101c2028820831f 0x63c3a187a508ba 0x22740918125025a 0x25342fb891912ae) (w 0x1bd20c7c92b00e2 0xfac1e888218c7e 0xebc4ac82d916a3 0x220c59e870712be)))) (q (q (q (w 0x11ca5a9c70b0ad2 0x1e944eb845d080a 0x1cf43a1872b0eca 0x1bfc37d818f02e6) (w 0x14ec48c8957113a 0x24ac038894d0bee 0x1ad42af85670aba 0x15a44ee8b530b1a)) (q (w 0x1c1c4af83af1272 0xd420c7c70b167a 0x1d94130821f0f7a 0x3d40f981750e86) (w 0x1b1c1868b0d1632 0x101c217455f875e 0x116c01f8227091a 0x6fc38b89f908ba))) (q (q (w 0x1d0c3a8872b0f4a 0xf2c09481730e7a 0x1ad403885f70a76 0x12845a688830b22) (w 0x1bcc31e86df111e 0x10be48c889d0dea 0x7cc246c22704c1 0x1a2c361832d12a6)) (q (w 0x3d4094888314ee 0x1da450e817502e6 0x165c3e887cb0e8e 0x159e03885f70a76) (w 0x1c0c39b87f50c99 0x89c110867b016e 0x6fc38b833d007a 0x1cf43a8872b1312)))))) (q (q (q (q (q (w 0x1ad41e5812902e6 0xf45a88882807b 0x1324261883305fe 0x157c473842f0ace) (w 0x1c1c4af83af031e 0x24ac29d85f700e2 0x1c2c49c894d12b2 0xbfc1f2403d967a)) (q (w 0x15a455a8882816f 0xf438589390aba 0x269425485d0831f 0x89c35c85a50bd6) (w 0xc2c1e38782885f 0x4a459483390612 0x97414885ae878f 0x2ca41e3867103f2))) (q (q (w 0x1f843c7876912ca 0x13d439343c78fd2 0x1b7c05d89ea8953 0x140c379863f021a) (w 0x26c451789590dea 0x263c383895f075e 0x139417f805b09ea 0x2cf449c806b1066)) (q (w 0x254a05dc03d0e16 0x1c5a2afc5eb0952 0xa2a2b3c17312da 0x1b842ef85d9059e) (w 0x1bd4379863f0d1a 0x1646327888e8b1b 0x10aa2b3c1290acd 0x7fc01f80e115a2)))) (q (q (q (w 0x17440b581bf037a 0x1f943a2875504c2 0x1e2c3c686490eca 0x169411387170686) (w 0x12a41e5812912a6 0x246444e8ab51106 0x157c35a844d1272 0x24e44a68b370176)) (q (w 0x3860c7803d0e16 0x157e301843708dd 0x178433d86470e05 0x1cac4c4821f067a) (w 0x220c39e83cb0ace 0x149c0918a9902e6 0x1b0c35a84f5131e 0x1364447467b886e))) (q (q (w 0x180c33d46fb899e 0x1cde383895e8cf7 0x2a3c3a8c4f51361 0x89c2b388830f7b) (w 0x2cdc05d867b12a6 0x24e401e818f01c2 0x61c38c40bb8e16 0x28bc0de879d10d6)) (q (w 0x10bc2e887550856 0xf2c38b83c70f1a 0x169411387bd1106 0x13942af89530bd6) (w 0x17c03581671066 0x255c44e805b00ca 0x13d435a844d1232 0xebc2c641679272))))) (q (q (q (q (w 0x180c21b870712be 0x1e0a1e3c9590d86 0x7e407b8189007e 0x5ac0de81bf03fe) (w 0x1d143aa82610ba2 0x1e3432587650fca 0x4a438b83430f16 0x2a3c43588830796)) (q (w 0x169411389b1145e 0x59c1e389530bd6 0x2cdc35a80bb09ea 0x2cf401e818f01c2) (w 0x253448c8957113a 0x2c9a01ec70b1272 0x139405040bb875a 0x20cc08482ff0176))) (q (q (w 0x79443588fd1106 0xf40f081e703b6 0x1bc201ec70b1272 0x1c3c47740a18dc2) (w 0x2914164821a8177 0x4260068b1e81c3 0xf20b3c0090839 0x1e3c3f4418f939e)) (q (w 0x5cc4b6833883cf 0xf1e38e87608593 0x1ae41138b410ba1 0x5ca215c5eb0b4a) (w 0xb4c527458d94be 0x19ee5748ae71536 0xbd617a82e90515 0x1c7621884391659)))) (q (q (q (w 0x263a3cec6b914e5 0xb3c12447bd89ea 0x16a23e5c5df0bb2 0x9c23345a98c56) (w 0x43428247f588de 0x259e4b3832892db 0x2b724d2c1230671 0x13f41ff49d78722)) (q (w 0xbac05e80d893bb 0x63c38788f093f3 0x28be094887a943b 0x24ec504c3af1411) (w 0xf40c78a1d0e0e 0x101431885ac807b 0x14ec495418f8d42 0x126420e4a1d8a7a))) (q (q (w 0x129c25185cc94bf 0xfcc2298900894f 0x175c2ed4a7787ea 0x147c22245d78bb2) (w 0x2ba28fc057096a 0x8606c80db0042 0x5f40c0807d11d9 0x2b4608a8182956b)) (q (w 0x13342cf4add8112 0x2ba64e988a295cf 0x1eaa593c10702f9 0x5f40c0810500fa) (w 0x2ad456e8912965b 0x60a55ac35d1146 0x2cb459bc0890226 0x1eac0778b10965b))))))) (q (q (q (q (q (q (w 0x2cb4191818300fa 0x22e455a88a1166e 0xd241f440ef936e 0x5de0a283d502ee) (w 0x604293804d11d9 0x1b1c0a684f502fa 0xc8c3fe85868647 0xc8e2d0859b0962)) (q (w 0xe8c1a482f5123d 0x5dc191491f95da 0x274c45c836d114a 0x3bc45b82571142) (w 0x1b5432d899682ef 0x95c450835d1172 0x5de0bb88a30b42 0x110c013869715ed))) (q (q (w 0x196e38488ba8647 0x279a4cbc147135d 0x1c1445c49af8096 0x22ea0bbc1771176) (w 0x183420e49e78e0a 0x1b4412585a10926 0x1b5436886890a02 0x1742077c0ef02ee)) (q (w 0x1444289867d066a 0x208a0bbc96913ee 0x16c03a845b0992 0xa54262891a80eb) (w 0x6bc2cb81890316 0x1c8a14ac1d7035a 0x61c2398aad0402 0x6f425685570aa6)))) (q (q (q (w 0x6fc33b82c1052a 0x75c05487e5103a 0x1f0c3df87c10796 0x48c0a1851310e2) (w 0x1f2419080750302 0x5dc3a5877b0f42 0x229c443852d0846 0xcc07788af116a)) (q (w 0x22c203ac6b50606 0x1bc20bbc6a50c1a 0x1d41c883ef0cba 0x22cc30c88ab02ee) (w 0x22b453d86850d7a 0x1c1c45d89cf0da2 0xd5c1ae88a51172 0x23b407a80ef115e))) (q (q (w 0x1d62f2811110b2 0xd44360870b1171 0x45448981810096 0x1a24368417791da) (w 0x1c2c36888b88403 0x5de45181770d16 0x1d607788af00ea 0x1d41ae86d51171)) (q (w 0x1d607788af02ee 0xd744518adf1225 0x5de03a817d0306 0x140a14ac24b0da1) (w 0xa543d5833589f2 0x5f402481771172 0x149a03ac0750306 0x27a0bbc14d13f6))))) (q (q (q (q (w 0x1f41ff409f8e66 0xd5e25a8446852b 0x22e233bc5270a4a 0x86c2dd86d50e26) (w 0x29641d78031114a 0x1a2c57b83290656 0x45c07788af0d12 0x2292399c0751142)) (q (w 0x3bc45783af0e26 0x228439986d11172 0x16f4564471380ea 0x1a5c3788af7054a) (w 0x1c4c194832f0d22 0x1c4e03a88a1022e 0x60a399c0311521 0x22e23a5c17d0092))) (q (q (w 0x1ccc36a87ab8e22 0x1a2c57b832b14b2 0x45c07788af0d12 0x1c4c45d80751142) (w 0x1f262098aae80eb 0x22ec03a86d10f55 0x1d607788af0e26 0x86a077cb0b0b85)) (q (w 0x1702389c32b14b2 0x17023d5c63b042a 0x1834367481d8b4e 0x23b63e485089047) (w 0xc3436080b50ead 0x1d5e2118512816b 0x1732489c0550499 0x1bba48dc5131342)))) (q (q (q (w 0x26842e849fb8d22 0x2a4627a850094f7 0x279a399ca590e65 0x23b41954aad875e) (w 0x25a44fb8a9691db 0x101c07e801e952f 0x1c8c102809d00ce 0x12b4239822d139a)) (q (w 0x1e9c0c3818b0312 0x6f40df818f0b9a 0x1efc05489650fca 0x15c41e587c30f76) (w 0x169443881d3100e 0x183417488b104b2 0x4c44db88ab0846 0x1af42f288a31166))) (q (q (w 0x1b4436a89d30d4e 0x20ec45a88a7110e 0xeb442c83ab00ea 0x22ec45b8a4f055e) (w 0x22e44e788ad075e 0xf3c1a2401f955a 0xc9c14d8448813b 0x1b4436a868b12ce)) (q (w 0x29121a2c01f07de 0xd1445c409d813a 0xfbc04e88a306d2 0x1d441d88b707d2) (w 0x2ba445c401f803e 0x7c450837306b6 0x22e200fc0751076 0x298c452837913a6)))))) (q (q (q (q (q (w 0x7e03a883b003e 0x2b9a03ac1c30361 0x7bc19d409d8aee 0x4c428b41c383da) (w 0x11540368826868b 0xfcc1fa84c109ce 0x12b639588028893 0x140a41dc5a70d31)) (q (w 0xfc442cc501005e 0xca41888b1e90e3 0x3fc0b748a1865e 0x140c07383f09147) (w 0x229a458c54d10b2 0x180430d891114e6 0x1f941fc83f50bca 0x46c20985089167))) (q (q (w 0x166427087fc916b 0x1672556c54b14c7 0x13844804aaf89ce 0x2b2621985d8956b) (w 0x2c6a0b3c41b02cd 0x1c344754ae78d86 0x3c00483f095d3 0x2422596c4d11637)) (q (w 0x1b0c2934b418e16 0x2d46382891c969b 0x1bd25a9c2a50431 0x1b0c4d64b55876a) (w 0xfe41fa8a72935b 0x2d5e1da86f294e7 0x1412596c4db1659 0x10f43e54b598822)))) (q (q (q (w 0x2d764bf86f296b7 0xfc25afc3b30de1 0x2ad25b0c0e70236 0x12540b344498892) (w 0x168440885090af6 0x6840cf8b610b36 0x1a3c37986ef070a 0x59e1f8891510b2)) (q (w 0x59e0b3870f1211 0x1fe2408c9650b69 0xfe41fb86d70d6a 0x23ac4588166956b) (w 0x6d4015850682cf 0xfc4379868f16c2 0x1f720b3c167076a 0x16d418f83f18e5a))) (q (q (w 0x2d861fc83f303fa 0x1bca5b1c6890a09 0x59c0cf8385071a 0x12d429341679162) (w 0x3c4281438d8a4a 0xd6c19e44b581ce 0x59a5b2c3030252 0x1c1c4844167896a)) (q (w 0x29ca0b3c167123a 0x2cb225ac6b90be2 0x22c42d08b2d922a 0xf2c5b2416782ce) (w 0x2d9e2f286d49163 0x2da629080570a49 0x325b5c7550f19 0x1542934b6d8962))))) (q (q (q (q (w 0x12c426d800c96df 0x2dc62cd85a10a96 0x2dc25b9c06d02e5 0x2dc60b38909122a) (w 0x28925bac4110b7d 0xfd425a87e70f82 0x28925bbc52d07ee 0x289629683f707ea)) (q (w 0x191c41382fd0ccd 0x114c2e684c10992 0x114e1fc83f307ea 0x191c2ea821f04ed) (w 0x209c17e80770cce 0xfe41fa84c10992 0x28943df87e51166 0x1c3c47540778d76))) (q (q (w 0xf9c47542fd85f6 0x23041c283871452 0x8dc107820b0516 0x245413b8279043e) (w 0x16c17e85e9121a 0x22cc229807708aa 0x1efc3c787a50fca 0x2ddc4538a250f86)) (q (w 0xfd44db89010a5a 0x241435d816707e6 0x84c48888d7139e 0x1ec13b407796e2) (w 0x1b842a7819e85fb 0x1156088850288a7 0x133c23845d589ea 0x1dc3858918904f)))) (q (q (q (w 0x15362a685029167 0x67a512c5f90d95 0x114c3798385155a 0x22cc48481670016) (w 0x166c24c8b6c870b 0x1a3c37784538b42 0x4442a685030a12 0x24241c28167122a)) (q (w 0x28144534a299166 0x342f285f50976 0x24342a5869d0b5a 0x11244e389ed0b3a) (w 0x18bc1fc83f3122a 0x1c3447583b50dea 0x1eec3df89650f4a 0x28a44218537068a))) (q (q (w 0x59c1fb83f5070a 0x235c03b89190d5e 0x10fa1c2c8b31212 0x55c2ce852b092a) (w 0x1b842a781a10af2 0x1bcc00586850d1e 0x68648a83b50dea 0x166c2a585790339)) (q (w 0x241457481a10016 0x24644598909070a 0xcf20b3c16700ee 0x26ca0cec1bd16d6) (w 0xc0c18e41a18af2 0x24640b38b50837b 0xeb40d9407780ee 0xe1627a8ab082cf)))))))) (q (q (q (q (q (q (q (w 0x1b7c1f9c00d1659 0x1c1448e86370dde 0x24542d084db09a2 0xfcc2a3899a87f3) (w 0x16842cd84db09a2 0x13d44cd443f922a 0x153e29989050893 0x45c459c4110a11)) (q (w 0x29dc26085a0940b 0x153c4df89009453 0x26344fa800c8a9f 0x1fa43c7871693eb) (w 0x24444538a73044e 0x11bc0dd89030bca 0x68443b89f50092 0x1404541840d0872))) (q (q (w 0x241427084f50a06 0xda429f85371202 0x1abc48a854f1086 0x17d436541bb91ae) (w 0x13d44d6454f86ce 0xda421f88429207 0x28a221fc6af0d96 0x17cc21f880b1476)) (q (w 0x1a740dd89bf1202 0x6ee46b83f9121a 0x9c21fcc00d1635 0x18dc050443f9582) (w 0x134448a83f28143 0x153e357854e87e7 0x2d621fcc91507f1 0x15dc1fc49f589f2)))) (q (q (q (w 0x26fc3fe4a298ae6 0x229a539c705123a 0x194c5b086670c3a 0x10741f983f905d2) (w 0x18dc24c8349121a 0x245437786f30c5e 0x166425d8666921b 0x1bd424c83f307f2)) (q (w 0xc7436583910bca 0x2ad417a877b1006 0x140407a890d0dc2 0x1abc48a850310b2) (w 0x243634f835d0606 0x1bbc31e83f30b41 0x2474475890d0d1e 0x230453987050e1a))) (q (q (w 0x119a1f9c8d70376 0x1db43c348eb8866 0x52c0a08870921b 0x210c48284f50a46) (w 0x12bc480853f0a66 0x210e2cc84b1099a 0x21c609c8a191185 0x15ec2bb8877120a)) (q (w 0xfdc1fa88430aba 0x21c2421c8c10d5e 0x21c635783f707ea 0x210c2ba8ad707f1) (w 0x14cc48088d70376 0x21c443b491587e6 0x235c0dd88c1122a 0x124c2d048718aba))))) (q (q (q (q (w 0x13d42b983f90a02 0xfcc4218871120a 0x1bba438c8d70376 0x124c24a85010d1e) (w 0xfe427b89fe9183 0x21c42cc8b511182 0x6ec1f980771086 0x10dc2f0407791ae)) (q (w 0x12d448841bb8d86 0xfce30c86011202 0x1b3225ac6190d99 0x89c48886bd07e6) (w 0x1efc3c787e50672 0x4e41e5851b0f86 0xfe435d857510ee 0x157451484b1120a))) (q (q (w 0xfdc1fa804f0b36 0x168403b891911ae 0x210e30d86d487f3 0x1dc48c83f9114e) (w 0x26b203bc5a109b6 0x158c3dc43f989fa 0x1f9c3e089cf120a 0x1804453891107e6)) (q (w 0x235c1fb86d50c36 0x26dc48080771212 0x29e05380dc87e7 0xfcc48c80771681) (w 0xfce329866280ef 0x98a310c24f0c41 0x13ec2924871843e 0x229e08a817e90ef)))) (q (q (q (w 0x235e363814d1425 0x1a4c2e18b530b7d 0x241608389f49203 0x24460a4807d0301) (w 0x5da48ac8050d95 0x5de363804b009a 0x24524fac69506a1 0x288a48ac37112ca)) (q (w 0x25f419f49ff841e 0x149422089dc9433 0xc9a4eec6c30a46 0x28a61078a23861e) (w 0x9da4ddc2e11375 0xd32539c23905ca 0x1342254a778d8a 0x112e2338471096e))) (q (q (w 0x176c2ee86c30889 0xf0c1e489cc9507 0x2ad60188218955b 0x1704560c5bf0542) (w 0x9e4162827495d3 0xcf213ac3a7064a 0x1fca162c6710cd6 0x2144004800d001e)) (q (w 0x13e40868724864b 0xe1e1c3819e8e4b 0x2c6e26684d70019 0x2cb61b9869f0d95) (w 0x1aec5a0c97d0679 0x2d464b4872b0262 0x72a451c1d31145 0x41c28241cb870e)))))) (q (q (q (q (q (w 0x190c2e243878d12 0x2d86107889696a7 0x2dae0b78b0f0d95 0x144a5b6c9cf1125) (w 0x2dc621187a71342 0x7b435b84230ba1 0x100c57b4b7783e2 0x25943b685b309d6)) (q (w 0x2de60f881eb03de 0x8325bdc14d0a4d 0x1c1444e420d823e 0x22725bfc9d316fb) (w 0x226c48f4b818e16 0x2dfe5bf889f1707 0x274c5c2c70d1139 0x22525bfcb7f111a))) (q (q (w 0x44c3cc4b878e16 0x2c3c0ba4113820a 0x2e261e989f0961f 0x227a106c30d0419) (w 0x16cc44b4b8b8e0a 0x23b652c88ec971b 0x22325c7c06b02e9 0x2e4e3868b919706)) (q (w 0x15025cac1770301 0x1b5444e4541822e 0x83c31b881c972f 0x17cc2f688971132) (w 0x7b43ed4b998bca 0x1f942e747db83de 0x18644484b9b8f16 0x95a5cec5e516ee)))) (q (q (q (w 0xcaa5cfc6d50c36 0x48c0c04ba18d2e 0x1b2c256833e9747 0x26ea5d2c1ef03da) (w 0xebc1f7826b1446 0x2cac5bb426b9136 0x226429983630d3a 0x1814448888d112e)) (q (w 0x1aec30e826b0c22 0x9ae2f28b7f1116 0x95a511c05b15f1 0x2274224889304d6) (w 0x44c0be426b973e 0x2cae0918ba300f6 0x18bc56985b116c1 0x14244c086970806))) (q (q (w 0x1e1c4b281170a06 0x7ac0f781ed067e 0x2dfc44586bb03e2 0x112444982571656) (w 0xfbc17086549657 0x2cac1b1888d075e 0x2dfc445889b04ae 0x228232acb9f113a)) (q (w 0x203c23883a70226 0x2264270808f14e6 0x226c2f985e71122 0x19541358b9f113a) (w 0x2c1c04782749657 0x2e642e088911616 0x225c107889b0c6e 0x9ac5cf889d1656))))) (q (q (q (q (w 0xe9c45042758caa 0x198408985bf0ca2 0x13842d3880f0c6e 0x17d44488899112e) (w 0x9d444385f90bde 0x227444d826b0caa 0x3c3cc4113973e 0x202135c009001a)) (q (w 0x221c44c879900fe 0x140c2fa85e7021a 0xe1427a87bd112e 0x1956275850284eb) (w 0x221a407c51501ea 0x21ba450cb990bf2 0x16642bd878f1652 0x16c458d800d0fba))) (q (q (w 0x43420188970f32 0x140c2808ab11362 0x18bc34786df1322 0x7bc0f686f513b6) (w 0x1abc0f881eb1136 0x222c089883906d2 0x1c3444683af16fe 0x70c1df83e88b63)) (q (w 0x1abc365880d0f1e 0x14fc5bf888b06d2 0x1a744e388969323 0x20e42d888911322) (w 0x1c3444683af0226 0x1e1c34e88108b63 0x140419f88970806 0x224c34781311562)))) (q (q (q (w 0x1bd413a89db0c5e 0x7c40f581ef03da 0x44c41c83690d5e 0x22341d78b7f1116) (w 0x16c445088910e1a 0x9d45b3889c84eb 0x204613a8b968b63 0x204413a86191139)) (q (w 0x2646098833e9143 0x1cac4e788930d76 0x224403882610ec2 0x7bc0f683651142) (w 0x20e45bf888b03d6 0x16c413a889d0226 0x19bc54f85b29143 0x1f9c4b287c1068a))) (q (q (w 0x1e9c21185350fc2 0x225c44c88930d72 0x185430489cf1122 0x204445088870c3e) (w 0x20e413a889d0b62 0x7c40f581ed0226 0x2242089cb7f1116 0x180430c889916ee)) (q (w 0x1b542f2878b0fca 0x22341d783e884eb 0x9d40e183bf0fb6 0x9d65bf888b0d76) (w 0x9d41af8a091119 0x210c4438b7f1116 0x13d45ac427596da 0x16c6337851486bf))))))) (q (q (q (q (q (w 0x9d444e8113170d 0x222c35d8b6c8227 0x186c367427596fe 0x1b545ce88989023) (w 0x4c45d188389143 0x7bc0f68275067e 0x273c4498b7f1116 0x1fa43c787691446)) (q (w 0x224c300889916ee 0x186444885e5139e 0x1f8436c8b789447 0x226444b8b770d42) (w 0x44c44f86010c1a 0x17944e7889304ea 0xd9441c86191122 0x9d65bf888b1446))) (q (q (w 0x9d4511c61b110d 0x1b4c3458ad284eb 0x9d613a86d4953f 0x9d444e81131715) (w 0x9d625d800c8227 0x2c42583c1230a55 0x12bc5414b1189f2 0xe7c5144a838bba)) (q (w 0x2cae0ee81749453 0x444190839d10ad 0x1a8c0f581ef01ea 0x27a428181131112) (w 0x2224351876d09d6 0xc860f781f10226 0x3d40f886550ed9 0x27a43518373063e)))) (q (q (q (w 0x44c44481eb03de 0xc8441c89d3113a 0xd6c29b8ba48cab 0x2d8609881131112) (w 0x14145ac84031719 0x2c5a5bcc1f103d6 0x221a58bc1eb03da 0x226435e8b171022)) (q (w 0x22745bc889116ee 0x1f943b286a316c2 0xd6c098833f0f16 0x7bc0f681131112) (w 0x2c5c5b38b7c962f 0x222c1ad831f01ea 0x13ac19088390caa 0x7c40f581ef0eda))) (q (q (w 0x27a408988890d46 0x2282190c6d912ca 0x227419087e10426 0xd6c4c843218e0a) (w 0x44c44481ef03da 0x22861ae86ca8cab 0x141a4c8c39113e5 0x264418d49f38d1e)) (q (w 0xd645114b178b5e 0x1b42511c1131112 0x16cc07a840316c6 0x1f843968965063e) (w 0x226435287a70fd2 0x18543048891112e 0x7ac0f781ed0c3e 0x1794089888903e2))))) (q (q (q (w 0x1b544e9888b1446 0x16c07a817a8c13 0xcfc57c831f0246 0x7b43c787690e5a) (w 0x44c44481eb03de 0x274c4458a230bca 0x185630488870daa 0xb643ed83ed1119)) (q (w 0x1d940e189ab077e 0xc7c3bd877f0e56 0x100c100850501ea 0x7bc30a87dd0b66) (w 0x221c51181f103d6 0x17944e9888b0c12 0x44c44486a50daa 0x27a44b28b168387))) (q (q (w 0x70c41c86550f0e 0x7c40f581ef0d4a 0x222c51181131112 0x1794190889f13a6) (w 0x183444b41c38daa 0x9aa0e1c6d50386 0x166c460857b0aea 0x21bc5c3889b0b42)) (w 0x7bc0f6833f0272 0x70c44e8321113e 0x403 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,657604719426961424),(13,732891937394475107831146151941),(15,11274756136),(16,62871669684270893469147278),(30,68915449876284992429301785),(33,108203214755541699262603271),(39,15099961385),(58,8227964015537009361036),(59,1491011),(64,1040455222470705287),(77,126035128835749417312296977),(78,123709488226505),(79,2150158270771006118234128973406212),(80,139103590383803),(83,7674768869354344947848),(84,3547423),(89,3189150858733221330172583010611119795462086660),(90,1121500773102297223),(91,106115624304785),(93,109964048474184),(103,1116992775226073129),(104,846786653983331405525146026057),(105,869295344537821334),(107,136901277958196),(112,8412562074958963245224),(118,549710061984640715279245099142),(119,8560320682280187363476),(132,70730204155725630730969234),(135,869294245831483545),(137,1482787),(175,968373437633560709),(176,732891939054749636707565772838),(179,869294244422172820),(180,103367511454560235886788630),(187,968374535467376775),(188,15772082296),(199,107599010100150317097787465),(206,19608019637851744244579809760379093014),(208,1013428127148531847),(213,7084369471805827055673),(220,1116992766971650089),(221,8781695141207319584934),(222,93091568025198314727579668),(225,136897117216803),(229,549711270947250233615007760526),(231,2941225),(234,1116991673835397161),(243,2941239),(256,11437512798288466075683),(262,100617462030469),(265,2040039),(273,17614360195764927671581866039235985412),(279,10846928735012546469894),(280,10847144907794660253702),(281,10847144912193109417990),(288,9150404799263056273449),(293,16577142917),(296,136904298627124),(298,1116976274297233449),(299,139100368994457),(300,1053948427489345695),(301,138550545686580),(303,1117021912418426921),(309,1053962173398220835),(314,8818597632156148269191),(318,14499618255385133416482),(330,7785431306752970793092),(332,126034501461787381667758092),(335,1139539361203101870),(346,9150485846462082768921),(349,93696104703966975552249871),(350,12953551017),(353,128452426897000134244352014),(354,11437508280944943357974),(356,1785005566613209172068741805162504),(367,262462633281657466569179283472),(377,1053948428160475281),(378,128655813984433),(382,8560081976655523029127),(396,11363464596172608667668),(400,68727396294691),(401,99516071092357),(402,981897982155882520),(410,1212563),(412,11437260579666835849238),(416,6715326459403781218327),(417,2231322579063310946018978504687638),(418,846786653429897554816791928857),(420,1139539361538744494),(421,104465886920854),(425,1107989974220185750),(427,1035950523265114246),(431,125908511432852),(442,1135011022027219100),(443,136899398647832),(448,9297978755151536250903),(450,15369691337),(451,135802840621203),(452,128655813959861),(453,1108009767241474203),(454,1108003719927685270),(467,1139539361270243502),(468,1139539361270186141),(476,139104999612573),(482,12953493677),(483,89767095817241578590060582),(486,5608458756888971116553),(488,1053948428495978655),(494,74357571847317936231596180),(504,2924853),(505,1062977069301235887),(508,1040449724912681107),(509,108311694327940),(510,109411205955716),(511,116008275722372),(512,124804368744580),(516,1459208065542299652),(517,1459221259950268420),(526,1026932878649892996),(533,255046176052530008154142220296),(534,12027736546106405347334),(535,13208332683068297371689),(543,8560158541698083135652),(545,99517748945029),(546,963883583378350214),(547,1035941177416278150),(548,14429888665),(549,72241878047169870420320452),(553,8744810656960821633159),(554,14094147737),(569,15053020595190753755202),(571,112709740839044),(574,113809252466820),(577,120406322233476),(579,8634116662475879710870),(582,732891939128536614101445804040),(584,138553766912117),(589,8412661163497084067997),(595,108203214755541699263078479),(596,127008492937417),(598,3088695),(602,16712122569),(611,116011698274436),(633,1801489334743490578),(639,9076870068535266418886),(649,12617996333166656798742),(652,15237433991633413128214),(654,109413554888838),(655,122608969900183),(657,122060220711062),(660,1139540463466348708),(672,139101174407321),(674,126035018123768025208995866),(678,14698111124),(679,113643491678314068152082473),(685,815235655126794372),(687,1040449725382860936),(691,217894373905014535678849130504),(710,89765988985562362099712008),(712,9150661547879103561848),(724,15436906723),(728,103367511535625029246705686),(746,14429692057),(747,9187586565073144701154),(771,16711999689),(784,9150634525732254580777),(794,1639378441399271468),(800,9335097462319832473764),(802,1135037413527748780),(806,1648378493358686254),(813,138549739921448),(825,1906764406486890619787100750528520),(827,74357424376962982666748038),(829,1053948427824783505),(833,129359564235807841105625138),(882,136352327770232),(884,1108009218089869510),(893,1117012568382709880),(905,8412530547011919970436),(906,14351864145614343290884),(907,11437233557518174904345),(908,14499438098204019703812),(909,14647012050793696116740),(910,70730204196258027646017668),(911,12433582936723997425730),(912,14942159955973048942596),(913,15089733908562725355524),(914,99516138307731),(915,1040453574143393993),(916,2089320948503085798942478038278166),(917,3383607),(918,3547445),(919,124825944559043676800860182),(921,70427197824966591354544276),(922,14462598659849064669190),(923,138555109081185),(924,7896021713497137275014),(925,125355601207437),(928,2924825),(930,3514649),(931,3547417),(933,10268868743),(934,3416349),(935,135254360244374),(936,14430085321),(937,113260906021007),(938,3514655),(939,103366958029716727928528918),(940,3350817),(942,3252519),(946,3481897),(948,3547433),(949,14942340130748496445506),(950,126035018231867610875183154),(951,1013430327111630998),(952,14905446625006743552034),(953,15089914065743839068194),(954,130568490055422470280331314),(955,3252549),(956,307042075775525141743355133986),(958,2531609),(961,2150098843603384418178676142686212),(962,2548009),(964,3137847),(967,3547447),(968,16712007895),(969,129202415255684),(970,11363739315200122454036),(971,3318085),(972,80273342496803),(974,108202698242201285109932073),(977,1040442026653720711),(978,3481929),(979,13208332683068834390054),(981,1044961022799421613),(982,14610298737421724516418),(983,1026900988382969956),(984,900800198816596040),(985,864771401797632064),(986,188188649182078803550041849860),(987,1134987379439861884),(988,103366958043230825345597513),(990,118210990350469),(992,3514711),(994,963850593599782998),(995,819735405523927094),(996,905331838540906661),(997,609136625549358428175966994566),(998,3514721),(999,1035908187637710950),(1002,9150553435095270719608),(1003,36572293687334791633207316),(1004,3481957),(1007,1135024764445753439),(1009,846767450192248965),(1010,3481959),(1014,1761301),(1017,684627416702812184),(1018,1044949476249747589),(1019,1008886589873487968),(1020,124826092412252981700476978),(1021,810728206269186100),(1022,16980336840),(1023,59156893081821415007425470384019152916),(1024,1032473428561865710277509947433),(1027,12618036865012607475737),(1031,103367511432038939214659605),(1032,16712122537),(1034,28135200106132086874089517689335148249828580032518),(1035,900799093062967305),(1036,125908041670792),(1037,139100369068205),(1038,1062977070912282788),(1040,16980082861),(1041,16712122597),(1043,1044948926493917320),(1044,125909182521480),(1053,9224480049372071608498),(1054,15643230826159879274527),(1057,2039977),(1058,8412530547011919970441),(1068,1720453),(1070,864776896871931929),(1080,89466672332408328712167432),(1083,1108007568822427798),(1095,1117012568181407864),(1104,930967483902603385389416112181),(1105,693273020434118519865450110998),(1107,84122706968709),(1108,9150409303414520447096),(1112,11437512780696078508057),(1113,15369576596),(1114,13490167941),(1118,8560329705973257527462),(1120,16980254925),(1121,11437526309087281061919),(1125,125356406153333),(1126,113945538413550667857018900),(1131,122060220588185),(1132,1031423831812767891),(1141,8560329696078257004740),(1142,905323042850537620),(1152,70126147096801536703266948),(1153,127008023060630),(1154,125907571515539),(1155,540425225560827177691266369660657860788228),(1157,9298185943824139755625),(1158,93998484012079937745469490),(1159,2352974934330993490893130210467860),(1160,110513200767111),(1161,1035923583082487959),(1162,883925762409758934943249375273),(1163,1053948428294742161),(1165,19608344260406572436277187413438677014),(1167,139103925969079),(1200,74357571806784438597238932),(1201,860283745827127432),(1202,3416421),(1203,103366241173637),(1204,3383639),(1205,1026924081684324520),(1206,115461875736723),(1207,19607897943394122334570776875350802452),(1208,8412562073858579079316),(1209,1139536062668251304),(1210,837756402579759253),(1211,119988322814686348131360772),(1212,84931392682915844300881942),(1213,19608019699756604890786126845876289553),(1214,12617996333166656643094),(1215,2056340),(1216,16980476052),(1217,93696104730989123407880214),(1218,93694961032856553415680031),(1219,108203325436006141721624614),(1220,3383679),(1221,1130538760830238870),(1222,1013428127551529110),(1223,115462211281029),(1224,16979435581),(1225,762606125262424593148619759641),(1226,16980566252),(1227,9076811512392851906713),(1228,108203214782563847118823494),(1229,14094344345),(1230,15101313225),(1231,950361786426810514),(1232,2941271),(1233,2548021),(1234,11437661403332273954854),(1235,1139538264443338948),(1236,8707894651363880632489),(1238,1040449725517078678),(1239,9076843046387410083975),(1240,14094541001),(1241,999917328266420359),(1242,8412724170455587283040),(1243,2040009),(1244,135802303979668),(1245,1053948428160475305),(1246,125731532119097580047204360),(1247,1843401),(1248,10268885125),(1249,7932901679850289528979),(1250,16577372313),(1251,16980418748),(1252,1134991228737126452),(1253,106115624198311),(1254,2150158270771006118241827568320546),(1255,2040023),(1256,109959216545864),(1257,2039991),(1258,12617949331),(1259,139104999022653),(1260,106115624304809),(1261,139104999710901),(1262,1040453574142902404),(1263,1761428),(1264,107598678058756988312379428),(1265,93696104730989123407626259),(1266,1044947826982305928),(1267,138549740380200),(1268,3416373),(1269,1116972980930379896),(1270,16980222140),(1271,84931318742799567664070676),(1272,855784546259771542),(1273,16845930644),(1274,1108010315185176726),(1275,3383655),(1276,936844940431990924),(1277,16980476083),(1278,107900983300638041969311782),(1279,1031424932129874068),(1280,3088681),(1281,1071984268623323333),(1282,125907571744921),(1283,12953567401),(1284,139104932602037),(1285,812120101089506725772176728081),(1286,93696104825568014184669206),(1287,905329639316308104),(1288,139101174366365),(1289,135254830145686),(1290,16980082875),(1291,106115489980583),(1292,56830784658964547859598665067161501718),(1293,1044961022799585444),(1294,1117002665260949529),(1295,14610298719827390726178),(1296,93091568025198314727579684),(1298,930967483902603376592316465193),(1299,93696104730989123407880230),(1300,1031430430090764457),(1301,887303695062114436),(1302,2810167),(1303,7895918079571503816727),(1304,128655813959837),(1305,106115624206397),(1306,76171108339870595209101516),(1307,11474298200596664598550),(1308,103669742715787666243502102),(1309,3514697),(1310,1053948427489239197),(1311,589330793883496443754443243664),(1312,76171108339870595208839340),(1313,693273020434064477219409018897),(1314,103366375415972),(1315,14429888669),(1316,8634116660276118233255),(1317,93696104897625608222597158),(1318,812120101089475198925517692953),(1319,1053948428361834670),(1320,9224371956382669463709),(1321,93392766444406249623814152),(1322,19275915564526235909572324747032952840),(1323,819750800968704151),(1324,99517749108884),(1325,99437395542479395497361416),(1326,93694038668630719277031449),(1327,1067478469435760772),(1328,1785067471473744751977227037753366),(1329,139103322226907),(1330,1031423832416747653),(1331,1044961022799282309),(1332,103367511405016790554009622),(1333,14093426709),(1334,693273020434118520414937350149),(1335,732891031327367257607480066056),(1336,84931429423264009921380372),(1337,1044962118888398984),(1338,15369142405),(1339,1040435979809603750),(1340,732891031327367257607480066073),(1341,103669742931986839857840166),(1342,7748434239113395355795),(1343,986391683158745236),(1344,10268885013),(1345,589329584920792349826102902918),(1346,110512261243028),(1347,93998262389909286474366996),(1348,14430011540),(1349,14094344325),(1350,130857454641328),(1351,9150589481488032718968),(1352,1761476),(1353,9150553444993023074424),(1354,1720341),(1355,8376927353406708660923870835425302),(1356,9150553421901131186296),(1357,1053948428428943505),(1358,2040037),(1359,1121523862712123545),(1360,869298094457880735),(1361,15101255887),(1362,14094344339),(1363,13135108664975164244003),(1364,7674638264415529607304),(1365,693273021061321334668216442902),(1366,2150158270771006118244576951369762),(1367,15101313169),(1368,15369650377),(1369,767558489956262898957153460249),(1370,887308094182588581),(1371,869298644079460476),(1372,1053948428361777309),(1373,1062975421308764229),(1374,136905708314825),(1375,108203214755541698256355366),(1376,584377824689863841435209760933),(1377,68915708509054978382692484),(1378,22972247214591635890520070),(1379,103366375415956),(1380,74357719601440902302261449),(1381,1107994922022486151),(1382,71937838568131166416920721),(1383,15101288663),(1384,10268770437),(1385,99517749035161),(1386,108203214755541697383784486),(1387,15101173961),(1388,136904970149960),(1389,9298127387684947132540),(1390,13490135173),(1391,9933234309),(1392,128655814000799),(1393,15101313231),(1394,103366241173657),(1395,8781695141208057897161),(1396,71335183677961894706446504),(1397,767558489734897463724165423142),(1398,128655814000823),(1399,1040435979809603759),(1400,138548666638360),(1401,103366375415961),(1402,139105000005820),(1403,115461875736729),(1404,10920940896786378416136),(1405,108203214755541699464142895),(1406,299614134341578315137754267684),(1407,7674714824508743729288),(1408,16980590821),(1409,846779544954445972),(1410,869298644079050780),(1411,9076798001593970114583),(1412,108203214782563847118823462),(1413,124806717800596),(1414,1139516820879220884),(1415,113944505377854945593819144),(1416,110513066672275),(1417,20106967047813607907177487843408920584),(1418,107598678076773038438522948),(1420,1139516820879220900),(1421,8634089656273023344775),(1422,812120101089506725772310945817),(1423,108312969494662),(1424,8634103167071704154212),(1425,9297974246605583335548),(1426,138551350992993),(1427,10268885139),(1428,767558489734897463723427094553),(1429,693273020434010430175254290440),(1430,113643491687322916674248729),(1431,9076843046387410460847),(1432,981902380337037398),(1433,869298094457880751),(1434,968389382095954055),(1435,110513066549381),(1436,74961333834901890245099640),(1437,136352327729249),(1438,16644571233),(1439,108202919607636520111366185),(1440,56830784658964547859598668365763633174),(1441,84930876147055783683063816),(1442,74357719596934553157623974),(1443,812120101569158100485777981445),(1444,106115154485405),(1445,106115624304815),(1446,1040449725517054102),(1447,16980336828),(1448,1022566885453503855081363529753),(1449,8449626711987856973988),(1450,139104060186781),(1451,139104999710877),(1452,125908175888532),(1453,4990047236500344320192460119933062),(1454,16980082836),(1455,1139548160517480621),(1458,93696104730988573517668377),(1460,1108007568553951367),(1461,20106967047813607907177487843408920596),(1462,16710811683),(1463,9076766473646993891463),(1464,255046176938117856474140295190),(1465,693273021061321329719944331281),(1466,1062977070778040521),(1469,9076766473646994022553),(1470,16644022307),(1472,16643792931),(1473,139101174423587),(1474,16643530787),(1475,15033376803),(1476,869295345141883030),(1479,693273020434064477219409002513),(1480,139100502360099),(1481,139100502827043),(1482,968374535467483271),(1485,93998336402091954316001318),(1488,116010624778388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2677564,get4 s2677564 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2677564 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d72171c2e31551 0x1e5418d80f50722 0x7bc100878713d2 0x1a7c190889f03d6) (w 0x44c44481c3113a 0x18bc2da88968403 0x12c42d045b58806 0x114c28046098b36)) (q (w 0x41c34786df0f32 0x2d7437a86f3022a 0x227a229c89b0722 0x70c44e83211726) (w 0x222a100c2011116 0xdb61ae836d1722 0x227c0e1889d0402 0x1acc08988890642))) (q (q (w 0x9aa100cb6d0387 0x224236426b9136 0x5041fc4321882a 0x279427d827487f3) (w 0x52c4d789ad0a46 0x176419083f90f32 0x226c36185a7086e 0xcfa13ac1c31126)) (q (w 0x48c0a6888b0d5e 0x70c44981ef03da 0x2252190c201113a 0x114c18d461588a6) (w 0x80444e869f03d6 0x114e0f781131112 0x2274089836d1111 0x9d4448436d8402)))) (q (q (q (w 0x22742fa85f9112e 0x114c5c342758402 0x19563c3845393d2 0x16c57c84530ec5) (w 0x114e100889d02f6 0x1fe443784eb132d 0x1c2c37c83cb112a 0x3d418f87d70ef6)) (q (w 0x7bc0f6827508a6 0x222434f81f103d6 0x222c357836d0226 0x1b0c100889d1706) (w 0xfb213ac1c31126 0x1fb43eb4453877e 0x9d444382fb08a6 0x44c44481eb03da))) (q (q (w 0x80444e81c31126 0x1f5a13acb831116 0x7b417d8a8108a6 0x2274089888903d6) (w 0x114e5c1888b0402 0x27dc37cc6fd0b9d 0xc7c3eb877b0f33 0x7c40f581ef03da)) (q (w 0x1abc08988890d3e 0x1d823edc201113a 0x5ec02d8af90f32 0x17bc35781f103da) (w 0x1f6c07a8201113a 0x1e66100889d0bde 0x221c3cc8655144d 0x1abc13a889908a6))))) (q (q (q (q (w 0x22740f68b831116 0xdb408988890402 0x22341008b8483db 0x8045c041ed83da) (w 0x27a418d861504eb 0xdb40f683210f0e 0x227434f81eb03de 0x7b608988890402)) (q (w 0x19a4329849304d5 0xc410c82e50cc6 0xeec1d485c10b7e 0x2c044e3868d0dbe) (w 0xc86089889b0c6e 0x7bc18d83910de5 0x22741b9869f03d6 0xdb608988890402))) (q (q (w 0xeee2f989bf1121 0xc843178897154e 0x1c3444a888d16aa 0x80444e869f0e16) (w 0x25fa190c1131112 0x1cb418f836d01ea 0x7ac0f783210fba 0x7b441c83730d3e)) (q (w 0x44c4448201113a 0x18f426d86688643 0x18fc329828a86db 0x9ac26886690cce) (w 0x1c3444682f506da 0x1b84100889d1136 0x16d4377436d8dbe 0x224427a85011562)))) (q (q (q (w 0x70c44981f10a7e 0xdcc18f877f0fb2 0x7bc100889d0d3e 0x9d444a836d03d6) (w 0x2224190885701fe 0x7c60f688390226 0xdb458083bb112d 0x20145968275112a)) (q (w 0x7ac0f7831f13d2 0x215c07f86a903e2 0x20e41b9869f0642 0x2274089888903da) (w 0x1ff413541138402 0x166423288c109a2 0x70c44984f50a02 0x44e13a88950226))) (q (q (w 0x16820f5c3b513d9 0x15cc13581ed89b6 0x44c13a88950aee 0x44e0e18893113e) (w 0x44e089820116f9 0xb640e1c39107dd 0x7c62f3898683df 0x153a100c6bd0bad)) (q (w 0x1814539426b8d3a 0xc862f38afc84eb 0x156a1a2c6bb0689 0xb8421f436d822e) (w 0x10fe35b8a968777 0x2952229c6a50ffd 0x1aec50c44658bd6 0x160423f85848a9f)))))) (q (q (q (q (q (w 0x177434385e08ab7 0x16162f58b3e8b03 0x16ca2dac4f91549 0x175e2d281fd0d4a) (w 0xee2084c00f0211 0x211a1dcc11d12fe 0x175a1e6c817079a 0x177635585e7122a)) (q (w 0x1a7c59683731199 0x37c02187828bc3 0xc7c18d82b306fa 0x1cb4513833f04ba) (w 0x1ae4181878f0ed2 0xc6a30ac113044e 0x1cb430a825d051e 0x185611383030ed2))) (q (q (w 0x2bec15f83c704b9 0x161411386b90bd6 0x10c06f8720857f 0xc7c2d9833f003a) (w 0x1d844f489650e56 0x1dc18186a50ec6 0x7f435c85a50662 0x10e08982270bd6)) (q (w 0x1cb430a8015063d 0xf1e19880770606 0x64227848f0811 0xf1c3ee85b30b5e) (w 0x1dc43cb804304c2 0x89c2f585d10d4a 0xc0c15f85a50d72 0x44c2c2862503fa)))) (q (q (q (w 0x1b7427887748087 0x1eb43bb8408857f 0xafc3da44f1891e 0x123c148804309e2) (w 0x1f742d985af089e 0xcc403b86a5078e 0x9742c28625085e 0x17ac2e882610076)) (q (w 0x44c2d286b9044e 0xf1e103831e857f 0x10be114805f04c1 0xbde31f82f70cd1) (w 0x116a227c9cf11e1 0x157451d85990982 0x4c43d387290fce 0x13c60388423044e))) (q (q (w 0x13c430ac9d311a9 0x19cc098861489e3 0x13c4479885d0ac6 0x108c47a85e50772) (w 0x180447b860d089e 0x229430c88ef00e2 0x274c0d544f18c36 0x6ae30d884109e2)) (q (w 0x1a2c57b873315a5 0x13c608b86d10d12 0x13c442085350355 0x186c30c88ef089e) (w 0x25a42a741ab8daa 0xfc42d9444f8e56 0xcea1f8c6a5063e 0x173a312c37d06fe))))) (q (q (q (q (w 0xace15b82b31496 0xade35686b712a5 0x16942e6c4230b99 0x1b7609881708cab) (w 0x252c590473386d2 0x18fc1db86f48eeb 0xe601c822e876f 0x5d40b980df1589)) (q (w 0x49c28a40df8226 0xca434b899a8f07 0x1adc21185168f2f 0x1e9c0f3833e8f33) (w 0xc2c19f47b58d76 0x4140be47d9826a 0x113c40141058282 0xd9c29b813104d6))) (q (q (w 0x1fe6383893a8fb7 0x23723ffc70512b1 0x24e240bc6ad0d5e 0x205e40b88e70d76) (w 0x251a3cbc1170f2d 0x1e5c1d788398e0a 0x21764e286d090af 0x1cda42bc857128a)) (q (w 0x215c3cb83af10ba 0x221e34b850290df 0x215e437870b10ad 0x34004800f0021) (w 0x136c2ce40119062 0x22264b2845290df 0x222e1e581390671 0x2236095856d0a29)))) (q (q (q (w 0x2732216c79f0859 0x1e7e089856b0ade 0x2ca448c6930a0d 0x44c40a40b38226) (w 0x88e0898222902b 0xa38ac1130e29 0x44c38c40038226 0x1c8e08987228e33)) (q (w 0x1c8238dc1130e35 0x44c3b847218226 0x1dce08987728ee3 0x9f2449c113143d) (w 0x44c483427d8226 0xb7e08982de912b 0x1de244bc1131589 0x44c4bb47798226))) (q (q (w 0x44e0898aac9133 0x8c244dc41308d9 0xff23afc7210ebe 0x7f4456489d822a) (w 0x1c54398489f9262 0x343fb407380e6 0x1c564a1800f0012 0x1cc631e84d90cc1)) (q (w 0xfba460c72308e5 0xdc451248cd9572 0xcfc33f85ce920f 0x200c3c785cf93ee) (w 0x7f418f4915901a 0x228635788a092ef 0x25fe13b802504e1 0x17820eac1d5003d))))))) (q (q (q (q (q (q (w 0xaa40da49878d52 0x29242c049978556 0x3c6078899e9357 0xcf24cfc11f0a0d) (w 0xc0c35d835b0262 0x15c40958514938b 0xbec45b49cd8d66 0x18a4270866093db)) (q (w 0x18b43784a198c4e 0x17e44f64a1f8c4e 0x257410987fe9447 0x25723ffc3e3143e) (w 0x7f41324a258e0a 0x97c57988509497 0x176252ac95906f6 0x18ac31485db00b2))) (q (q (w 0x289650f8a2494e7 0x22da54bc68b12cd 0x28041314aa5809e 0xf8c3cb4a018d96) (w 0x2a9e1f18a248f2f 0x2ab60c080e50305 0x289c3c2c78504c5 0x9b445b8359044e)) (q (w 0x1ae42f282d900b6 0x89c3c2833c958b 0x1e1635c830306b2 0x2ab43c9814307bd) (w 0xa1c1988ac50302 0x1ffc4a883bf0512 0x256436a8797119e 0x5243c94289954e)))) (q (q (q (w 0x274c4724ad3827e 0x2a9c4ac828915e7 0x1b4451289588513 0x2be60438ad0944b) (w 0x27041f183471449 0x2be414443478512 0x2b165628ad0944b 0x60c4a5802f0b8d)) (q (w 0x97402d81f303fa 0x1b544ac85ef0f0a 0xcf43c58765158a 0x289445b8359044e) (w 0xd1c47283030d72 0xb6414489c10246 0x1ffc4a883bf0c4e 0x289a144c797119e))) (q (q (w 0xbfc51f4347844e 0x189c240847b0c52 0x1e5e2f789ec8f0b 0x2dd2512c22714b9) (w 0x2b0a51fc62b0c4e 0xd1c18088cf12ce 0x98c3b0872b0676 0x22dc1418365044e)) (q (w 0x2b0e4e78b3094bb 0x9943b08969100e 0x233c56c836f03fa 0x1b0407088810d9e) (w 0xa0c52e88e507aa 0xefc242848108f6 0x22dc03585ab0d62 0xb6417f82fb0022))))) (q (q (q (q (w 0x12042428289064a 0x25643ff895108f6 0x27b2070c3e3154e 0x1ffc4a880e10bd6) (w 0x38454e894a81c3 0x2c7a070caa712b2 0x2cc408b81050e96 0x117429f853310a2)) (q (w 0x13c13287671476 0xb64494878500de 0x121424082ff0022 0x7cc2df840308f6) (w 0x1984260862b0b82 0x2ad451f86290c4e 0x189c14185bf0b82 0x2a744ac88b70c56))) (q (q (w 0x11740f98aba820b 0x202c3b48a3b04ca 0xdc44838289901a 0xf8e31586270d3e) (w 0x18ac31382890d95 0x29543888ab68513 0xf8c46782870512 0x256403784c90a72)) (q (w 0x257455b86f08513 0xf8c46782890d36 0x18b438a84c90a72 0x1214240847b050e) (w 0x1bc4ac86ab0c4e 0x233c1d786f08513 0x18b434d869f12ba 0x7640b943e38c4e)))) (q (q (q (w 0x24a42d082888d37 0xb64082865f0c1e 0x120417f8011116e 0x25643cb847b090a) (w 0x52c3c94105953a 0x1b52144caad0302 0x4144a546138c26 0x18b431386ee820b)) (q (w 0x1c4611387da8d9f 0xa223b3c24d0699 0x98a144c183022a 0x20c23c2c367044e) (w 0x1e5e45b806b05fe 0x18b438286ef12b9 0x1c2c38a462d8c4e 0xf0c14b80428fb7))) (q (q (w 0x1ac418183470636 0x1d844fb872b13d2 0x7f43b189650b5e 0xd3a3b1c5eb0b4a) (w 0x2b0a3ffc34d1226 0x27b623d8481090a 0x1d9a51fc62d12b2 0x2d636080b5061a)) (q (w 0x2144278c4f10da9 0x287a3b3c8b706ca 0x287e143895d156e 0x2b6421180710855) (w 0x11ec36a84f1064a 0x28fc3b384850902 0x3842e480b511ca 0x41416c88b7050e)))))) (q (q (q (q (q (w 0xce43808b08816b 0x1d8439589f7089e 0x17ac098806b04c6 0x2ada3b3c2270d62) (w 0xd3252aca970e0a 0xd4e18683531226 0x244e3828b1912b9 0x1e4a52ec7010671)) (q (w 0x6045568b370286 0x222c3c2888100b6 0x2034428878f0ed2 0x89c2f5826b0ece) (w 0x2cdc3a587928ecf 0x14dc42881171622 0x24a417f80110ece 0x120423d82d90f4e))) (q (q (w 0x256451f8105090a 0x239411380b504be 0x95c4284767916e 0x1b2c382853712ba) (w 0x97c3b389f71006 0x28fc35888b70bd6 0x41405a89590d3a 0x97e1438a5484af)) (q (w 0xd4c12f821b1225 0xa0c05a895904ae 0x16ac2e480e1050e 0x13bc44b40b5820a) (w 0x25f428a8423063e 0x51444085710a26 0xd2c091879710a2 0x974132821f0452)))) (q (q (q (w 0x200c3b4872d12d2 0x1b2c190848f101a 0x17ac07082d90bba 0x7f43528a3f0d62) (w 0x233c45b8371020a 0x2b745694145816a 0x24a4488824d0696 0x51429b853310a2)) (q (w 0x28fc2e480e1050e 0x8a63a288a2828b 0x9720a2c14502f1 0x89c1ac81798ec6) (w 0x1a940fe814511ca 0x17ac16c80b5119e 0x2d617d88b7020a 0x24a4598860315cd))) (q (q (w 0x11ec314853f0a6e 0x41631584850902 0x51605a860712a1 0x51449485351585) (w 0x120423d810512b2 0x41605a8951090a 0x51605a821312a1 0x92417c80c901d9)) (q (w 0x3b60708481050e 0x3b4028805503a1 0x1602076c55d1102 0x1f6a12bc21f083e) (w 0x12140a289591432 0x113a12fc47b0902 0xbe441842838262 0x2c7422d88b700da))))) (q (q (q (q (w 0x5144ac8a23020a 0x113c38b80ec86a7 0x1b2c40688030f1e 0x239449b83690262) (w 0x176410f86c50d86 0xf8c082862b0b02 0x38405a89510d52 0x25644948a230c52)) (q (w 0x12042428325028a 0x130433040e188f6 0x1b2c4058a3b06a6 0xf8c082862706d2) (w 0x24a451186290d52 0x3b620f814512b2 0x22dc1bd80711401 0x1b142ed821f047a))) (q (q (w 0x288c07080ed11ca 0x18ac16c825f1252 0x254435483e3020a 0x5144ac8629016a) (w 0x11ec2408485064a 0x3b6391842c81c3 0x1f6c070865f0b41 0x1204242814512b2)) (q (w 0xbec55240e188f6 0xf8c365870b1286 0x1c2c50c8942820b 0x4142f28a231252) (w 0x84c4ac41458d5a 0x2d44a8814504bf 0x288c5738928828b 0x18ac35481050bca)))) (q (q (q (w 0x120424281451662 0x18a405a895108f6 0x4143688958820b 0x11ec0a28b310d86) (w 0x2d44a884850902 0x1dd40378a4a820b 0x179430185fb1252 0x516242848108f6)) (q (w 0x1bc131825708b5 0x286426089291446 0x287c46781450cc2 0xbec00888b7009e) (w 0x1c14385894305fe 0x18a416c821312b2 0x189c242848108f6 0x20343b480b512a2))) (q (q (w 0x46082880b1476 0x4162e08ab50b7d 0x7a0a2c1350a29 0x2ab444e4257809e) (w 0x120422284630306 0x38424084451432 0x14bc3038958864b 0x2d44a883251286)) (q (w 0x442408445126e 0x92432f8a82864b 0xff44a180870b3e 0x147c0a681410a72) (w 0x1b440c1817d12b2 0x38431582870c52 0xc9421b89290d86 0xd4e00880b512a2)))))))) (q (q (q (q (q (q (q (w 0xa24011810707f9 0xa2619280e106a6 0x4412fc53304bd 0x110421d89371252) (w 0xa2605a89510512 0x2d44a8860314e5 0x14bc0408942864b 0x1f419286bd12b2)) (q (w 0x254412f892901c2 0x180c2c04081816a 0x1e4c556808f0492 0xa1c31486c515ba) (w 0x97c494828901c2 0x20604080b512a2 0x24a404086030bb1 0x2544315862904be))) (q (q (w 0x295a040c289016a 0x17642938267029a 0x24dc36184f50bc6 0x18ac14386290102) (w 0xa2405a895101c2 0x1c3447d40118022 0x41c0bf40818022 0x2044ac40b58282)) (q (w 0x384300820081c3 0xff2070c62b0c52 0xd12017c02f01ce 0x1e3c09880e7941a) (w 0x5fe4018969101a 0x2562100c70d12b1 0x2daa040c0810daa 0xa5c2d7425f8246)))) (q (q (q (w 0x1a940bc42678526 0x5e62f5822703fa 0xa1e18283070445 0x602144cad50675) (w 0x1fa4428878f134a 0x10ac3d3805b00e2 0x274c47282270782 0x22dc47d82d904ae)) (q (w 0x2b64211860d1296 0x3844a880810022 0xa4e38788fa81c3 0x27b407089430022) (w 0x992040c0810c36 0x20410040e180e2 0x2dba008c01111f6 0x25a43cc408180b2))) (q (q (w 0xc960f983188403 0x25721a9c41d0a01 0x21421f1c6cf0e0e 0x233c29a840315ee) (w 0x28ec537845b08ae 0x1bc3f487e70ed2 0x139c11388310ba2 0x199421188b70982)) (q (w 0x189c3148ad90c36 0x169436a85e50022 0x239449b83e31286 0x1af436086bf12a2) (w 0xf8e36886890d4e 0x1b541f1860d1295 0x233c1ac8af287c7 0x1b5430d88b7143e))))) (q (q (q (q (w 0x1c1c4a1442d87c6 0x1b541f1861b04ae 0x210c45b43e3885a 0xa4e1f18292885b) (w 0x1bc16e842b15e5 0x250c12b84e71062 0x23ec49b84230526 0x2b64216824f07c6)) (q (w 0x18344a5860112a2 0x189c31486650daa 0xc6a008c9cf0022 0x1a9418d42939346) (w 0x14c22342dd83fa 0x7f4352829287c7 0x10ae44c88928527 0x174210cc02d0431))) (q (q (w 0x1c7c265442d8446 0xc540a78a7c88c7 0x1c422e447b89f2 0x224c112871a8903) (w 0x132e277871a890b 0x49e093812f0e45 0x29d228fc5791425 0x18b44ac45398236)) (q (w 0x139c33240118022 0x99415882328bbb 0x114130460784c2 0x18a61d789728c4f) (w 0x34e47480d31109 0x1eda315c3090ee1 0xebc1f7462d80fa 0xf3c1e9828a8cbf)))) (q (q (q (w 0x6a353c011069e 0x1d6c303401b802a 0x1c5e32885e28d9f 0x1c7e386870511fd) (w 0x271c1c883250a51 0xec31343258c6e 0x10401b82608a53 0xc6201bc5290a2e)) (q (w 0x174a294c1f50732 0x1a342df4627844e 0x1dd62fd85be8ecf 0x1dd23c2c13513c5) (w 0x4414547758b4e 0xf4600883d08517 0x2582243c011090d 0x4451e47938022))) (q (q (w 0x1f6e0088a408f2f 0x293a1d4c0110751 0x4455c48318022 0x22060088a3490a3) (w 0xe2244cc01115c1 0x4457643898022 0x9660088258913b 0xe9a1a4c0110691)) (q (w 0x441ee43a78022 0x228e0088a9a87bb 0x245a004c0110011 0x4414f48b78022) (w 0xbce00882f2853f 0x3a006c0110019 0x4433d400f8022 0xbd600882f48cf7)))))) (q (q (q (q (q (w 0x28c2467c011123d 0x4438e48e58022 0x23ee00889ba8e3b 0x422488c0111635) (w 0x4446641098022 0x244e00889aa919b 0x1eda008c0111491 0x243fd4917827a)) (q (w 0x247e00787b68ff7 0x135c26689110012 0x3c00687ce899b 0xf1412c44d78012) (w 0x343fd491185f6 0xb8414f47fb801e 0x197e1d7865f1253 0x74249bc5a50b5d))) (q (q (w 0x30e0a180c30396 0x247a077c61701dd 0x16ca0e5c009001a 0x2f406a491f8b4a) (w 0xb94178828a81ab 0x4ac0e98b6a9287 0x254635683731297 0x25661ed83d90515)) (q (w 0x1512077c20f01dd 0xf3c14545458db6 0x8c615c82308db7 0x9e24aec23d14ed) (w 0x83c514861711f6 0xfbc17683d092c3 0x23ec12c42ed87d2 0x1b6a4b9c3b30746)))) (q (q (q (w 0x1ec13746db87a6 0x184410e49a5846e 0x1d9a4d5c26f04ee 0x1d9e58086110c6e) (w 0x26ee4bf821d04e1 0x278e596870b1095 0x27aa4f6c2f507d5 0xf72500c155029e)) (q (w 0xf761868a590d4e 0x27aa320c20b0c81 0x176a09ec13d0286 0x29ec1a24a0d8ca2) (w 0x284e098816e868b 0x223a50cc4e70b41 0x15ec5714a1f8af6 0x1b7c31e888e9447))) (q (q (w 0x194c3324a318dea 0x28f602589ea946b 0x1eda51fc4790b0d 0x1952520c08700f6) (w 0x82414546559342 0x2686194832f061e 0x3be07788d907f5 0x292612c82a107dd)) (q (w 0x254a527c193111d 0x1e3c1624a558b02 0x1cac1624a578f86 0x29d65a1817294e7) (w 0x246a48bc143122d 0x29ee359856f084e 0x5ba53ec4251181 0x19543dc4a978efa))))) (q (q (q (q (w 0x53c0aa87b68cab 0xf6e1ed83548f73 0x2a6e35b86bb11c5 0x23020c9c1930361) (w 0x36a213c429084e 0x293c0e648c1817e 0x178e22285e2949f 0x24a2176c97305d9)) (q (w 0x28ca494ca11076a 0x1b6c1f34973877e 0x702519c2fb0c7e 0x27dc15f418d831a) (w 0x28e651c85148383 0x282a552c2c7053d 0x18344a44a0b8992 0x1da40e04aa78c02))) (q (q (w 0x7f42d787dd0fa6 0x290a0e0c3030b4a 0x7945c74a4383ca 0xfb41d182f283cb) (w 0x1ffa55cc3d5116e 0x20523ffc34d142e 0x26442294a178a52 0x1adc2e644538632)) (q (w 0x2aee32785808b9b 0x5c2171c08d05c5 0x18fc1e84ac38efa 0x2b4e37883e7158b) (w 0x17041d983af1569 0x6ac45f4ad58b7e 0x2b663278666917f 0x1b8444786fb05ea)))) (q (q (q (w 0x103c55a8b5f0dbe 0x169c31b85bf0b82 0x85c2e14ab58bfa 0x1542ef45c3882a) (w 0x42426786688bbf 0x16fc36f82f5081e 0xdc400f41098b82 0x2b8647d827686e3)) (q (w 0x2bd4050868d0211 0xbcc05641098c6e 0x426307810895c7 0x19c43368b9b067d) (w 0x2bb6084893c95cf 0x1ec24f6c3d113d9 0x2bce0078009001a 0xc624ddc2351375))) (q (q (w 0x28417a4af98efa 0x2aee2198aba8143 0x2b620dec35d0379 0x18fc1454ad9899e) (w 0x1804301892a95f7 0xbae1758aa895fb 0x24da554c64f1591 0x2ba457a49378bd6)) (q (w 0x183431b86850d0e 0x41414d85c09593 0xc1c182842c8b83 0x2ba610f8580885b) (w 0x41240ec5fb1039 0x1452082c6ef0d1a 0x17c0b94a2d945a 0x34635b80d09613))))))) (q (q (q (q (q (q (w 0x1cf21edc24307b5 0x7d418d4b1796a2 0xf6e36283da9637 0x178a031c06304c5) (w 0x178e06380c105aa 0x2aea515c02b1455 0x17ac2eb4abb8c06 0x1f6635d87d88baf)) (q (w 0x1e12450c69f1141 0x1a7c0de47858d76 0x2c7e3628b2e837b 0x1de2554c6031551) (w 0x13b444647798522 0xf1e35283c6911b 0x241a399c5370e65 0xd9451249078d3e))) (q (q (w 0xd1e35c8346944b 0x3b20bcc35902f1 0x1ae431340ed87ea 0x10e1ac80428c4f) (w 0x5fa3b1c3590ec5 0x2c061417f8d76 0x109e1fa84268187 0x178a573c6b915cd)) (q (w 0x1adc48d45e3859a 0xace11582b29237 0x7024a8c0ff12a1 0x1aec51c41c18bd6) (w 0xafe0fe82be9473 0x16e442c89b70839 0x1a2428084990daa 0x16e636886850dde)))) (q (q (q (w 0x1d8a1a3c359068d 0x11fc06147638d4a 0xace35c82b28187 0x278a4a8c53712a1) (w 0x1a940e049e38d52 0xafe1ac82be8383 0x2bea36ec0710db9 0x2bee37986f50dc2)) (q (w 0x194c33343a98752 0x268c1a34b21899e 0x27dc3b282be965f 0xcfc28686269663) (w 0x189e11387870fc2 0x174259bc3cb1309 0x1e1c3f083390a1a 0x15d450f450d8d6e))) (q (q (w 0x269e30789a68fc3 0x1cf22e8c1e70ba1 0x10a428d472f8e5e 0xd1433f8a608853) (w 0x16121a2c1310d76 0x28b44454a1f8c8e 0x28b635d85710272 0x16842cd84db0fc1)) (q (w 0x2d0e3f0859c967f 0x1efc3c787e50511 0x139417142898f86 0x22bc2f7893e85c7) (w 0x2d762ba859a8f7f 0x2b062d38ac11039 0xa2a4dac9b5127d 0x1bca1d3c3a7142a))))) (q (q (q (q (w 0x1ec1fd4a158d1a 0x27a44b2845296bf 0x25e40b7445383fa 0x22264f4888892f3) (w 0xcd25b0c02d0a11 0x114c4de4b638216 0x20bc55c887c88a7 0x16424dec1dd03a6)) (q (w 0x170433187fd082e 0x2ad42fd86370b7e 0x2d8453345918b4e 0x2d2c1d445c18836) (w 0x7ec3034ab9876a 0x169c2fe8a1a8c0f 0xfa455283ee9697 0x25fc152821c954b))) (q (q (w 0xb1c145497f84e2 0x1b7c4d8888e858f 0xac4f94b678d1e 0xe4c1cc877096db) (w 0xf1c20389e096df 0x124c20e4207840e 0x2d545628ab893c3 0x2b16277875e9573)) (q (w 0x2b125bac10b13d5 0x2d4422785150792 0xcc403b86bb12d2 0x1a944bb4ac58262) (w 0x28fe23a8a3e92ef 0xfea15ac5370569 0x106c20b800d001e 0x2de612183a896ef)))) (q (q (q (w 0x117422d840514f9 0xee01d80ec88bb 0x2c22076c7190d9d 0x13dc528412f825e) (w 0x29f61da8aa48d9f 0x113c56280450a25 0x962562c9690262 0x2c261d983a305ea)) (q (w 0x145428b85610075 0xd0609883408077 0x15862b584ed0a29 0x2df638d81371129) (w 0x289a0a2c4ef0289 0x1fda5bfc3c90442 0x325c0c107022a 0x1402259c4930966))) (q (q (w 0x2e161ff8b8387f6 0x3e0068009001e 0x168430487fd09b6 0x1b6c2434b87937e) (w 0x1b8431f89ec890f 0x1c824f6c6f30dea 0x2e2e5b780fb0206 0x25da5c6c30305b9)) (q (w 0x6743c381a313d2 0xc0c18b80cf130a 0xa4c4c241a38272 0x93c55a894d019e) (w 0xa4e4738303062e 0x9d45b383490de5 0x22e417d808f15b2 0xa4a5c7c8fd10a6)))))) (q (q (q (q (q (w 0x6ca149c8e70796 0x67443581850222 0x1acc1e581390346 0x239c1818317019e) (w 0x27b444141858722 0x6164678391030a 0x117c1fd82450b01 0x13dc2818501020e)) (q (w 0x2c843988667111e 0xe8c1a482f50ca2 0x614149888313da 0x2ad44a688cf15ba) (w 0x23f457e8b8f049e 0x1c3c10988531256 0x164c296852f0a62 0x140a0d1c3170b16))) (q (q (w 0xb2c1a441b389ee 0x187413b83ed07de 0x214c45c82fb011e 0xecc082429391fa) (w 0x143222fc6370212 0xb744f486270dfa 0x89c18185eb0b4a 0x117e307845e8a1b)) (q (w 0x239c06781850a19 0x117c4a688cf062e 0x1c3c47e8293049e 0x214c18b858b0b26) (w 0x254c296892b0a62 0x6160d182b70a5e 0x1fa41df878f068d 0xb641c8804307ce)))) (q (q (q (w 0x5e428683990726 0xa4e4db81848087 0x24941ac804310bd 0x1a2456488ab08aa) (w 0x1adc18b86d11086 0x211c05d89d311b6 0x68c0c28293124e 0x2cea021c52d0a62)) (q (w 0x162442988d110ae 0x2ee021852f0a62 0x26dc0c2c85d1189 0xa4e4db88468347) (w 0x14b402180bb0346 0x40c1e340438a62 0x68e27b85008177 0xafa286c227089d))) (q (q (w 0x1d943f289770206 0xc0c3c3878b13d2 0x12c4332452f86b2 0x5bc3be81bc8b17) (w 0x3d40de459386ba 0x1f04407816e8c4f 0x27145a8878d0e7a 0x1cc609c835b03b6)) (q (w 0x19bc2758a95121d 0x26143c687c10a2a 0x23c507480f8272 0x15444ba850290bb) (w 0xfb2462c6df09ee 0x21aa4bac3a305ea 0x117c22a894d0a5e 0x1ca4516892b09d6))))) (q (q (q (q (w 0x22e41ac8227068e 0x117e09c83cb062e 0x140c4d5810716bd 0x1a0a4d5c50110b2) (w 0x16942f486550dee 0x13ac580894d0d4a 0x144c3e089ab0d1e 0xb2c42e892b0846)) (q (w 0xc5c1d9834912ea 0x117c17d81390606 0xf2c398885312a6 0x220c02186b30ac6) (w 0x1cc4429845f057a 0x1acc02188830796 0xc7222fc9530ac6 0x1cf44f489690b62))) (q (q (w 0x78407f816f0e7e 0x16c6181813106b6 0x7440e4854b033d 0x140c08383fb0182) (w 0x22620cfc50110b2 0x117e22f86559612 0x14544be866f0639 0x1cfc39e89e912d2)) (q (w 0x10d437d84be8d07 0xfec52f8653018a 0x1b7c2808859111e 0xea437989c70d1e) (w 0x3160f58b5516c6 0x1b6a14fc2e9053d 0x5ba37bc3e71042 0x233c47346838d06)))) (q (q (q (w 0x223a22fc45f0e63 0x244c54684af118a 0x203a410c6050cce 0xe442b183cb06b2) (w 0x220c41088b90e62 0x1acc2c4850b0ab6 0xe8c17a83b50766 0x792398c3490ca2)) (q (w 0x2b343c088330e8a 0x239c0fe82430632 0x7542d880ff129a 0x194418b88530b22) (w 0x67a0eac2ed1172 0x199c09e86fb09ee 0x796328860315ba 0x164631b85fb1581))) (q (q (w 0x101c210855308b9 0x1324505845b0b2e 0x72222ec5f700de 0xcfc091819f01e2) (w 0x1172078c2d7043e 0x3c405e883303c6 0x25a43d287cd028a 0x1dec3bf87810e56)) (q (w 0x24ac2c8894d05ba 0x239c067830303ca 0xbb445c81d5119e 0xbd4328873107a2) (w 0xecc1d1834910d6 0x1acc18b8391076a 0x33e2b189571232 0x40c29440f1857a))))))))) (q (q (q (q (q (q (q (q (w 0x19343f7871904fa 0xfc33c87030582 0x6fc28985150956 0x27a43aa87c1103e) (w 0x1e343c781870312 0xd644c2819d0f0e 0xfe18183cb0272 0xfc0c4c6f711cd)) (q (w 0x255c2b185c903ae 0x3c445c829f1232 0x156c44180c510d6 0x33c35985890a16) (w 0x10c22f80cf13da 0x4ac07f8682807f 0x4e428640c586e6 0x198c31b897e819f))) (q (q (w 0xfa008c6050022 0x1e3201fcb3d0e16 0x4e44e2835b0452 0x33c21188aa81e3) (w 0x33e4b481390a26 0xf2c09c8a371309 0xe9c3428716833f 0xebc4ed83b7142a)) (q (w 0x1e3c4b48b4083ab 0x1ab4365880d1006 0x2b9c48a86ca83c7 0x8a6104832683cb) (w 0x276456983d10d22 0x86a13ec3af05f6 0x24aa14fc81b0142 0x1cd21dbc83300da)))) (q (q (q (w 0x1c640df864b0c92 0x1ac3aa881f0e06 0x19e4277806500be 0x28b42b3878d0f1e) (w 0xf2c1b28227144a 0xe24473405f8256 0x22e4441891900be 0x19441d3405f90a6)) (q (w 0x2bf4272866705ee 0x20cc03882ff1256 0x2d4439e8a4302e6 0x75c2b283cb06ca) (w 0xbde09583b910d6 0x27ac1238acb03a9 0xc34362810d023e 0x254c17b88e7161a))) (q (q (w 0x22e42a0885300be 0x21ac44181d70aca 0x28c44ed405f8772 0xa041ef41d7875e) (w 0xaf402f42f784fe 0x10c3598b3d075e 0x17e01f870b11a2 0x20cc02d82ff1181)) (q (w 0x1cf437d8a4302e6 0x89c394844f1256 0xaf623f813106ca 0xc345508967053d) (w 0xa7e1d7827d1632 0x1cf4227821f03a9 0x135425783cd02e6 0x11720eac131099e))))) (q (q (q (q (w 0x25ec3d287d109de 0x5cc41987430e8e 0x25341e88071016e 0x199c31b863f15fa) (w 0x7844ab89190cca 0x107c574844e874f 0x1bc4339873d0cba 0x20cc370806b1486)) (q (w 0x7541d382ff05ea 0x4c415e89530c9e 0x78414f88e70482 0x158c45c854110a6) (w 0x2cf413e83af03ae 0xee4435805f0d66 0x10c01f870b11a2 0x7e1ac801e807f))) (q (q (w 0x10e09c8131106d 0x1a0c0b7867514e1 0x75635d85b080bf 0x1bbc42c8a5f0a01) (w 0x26dc36886850d12 0x3c61e580f083af 0x1da4396801b12ed 0x7f40e089370fba)) (q (w 0x89c18186a50bd6 0x183456486cc8383 0x78454b89768483 0x26dc46d427d81fe) (w 0x9040eb803e853f 0x1c3c45241d7807e 0x7044eb82dc8483 0x73c53742bd8606)))) (q (q (q (w 0x2be40ba41cf8f4e 0x116e52d845a874f 0x75e01f884303ad 0x2c043b386df16ed) (w 0xcfc33e85d088bb 0xd14340845f94c2 0x1c3c50481aa868b 0x230a01fc1d7007e)) (q (w 0xc0c43e831b1346 0x233c1f688df07a2 0xe8c17a83b30722 0xdc4457893d03fa) (w 0x2514465803f154a 0x3120d5c03f1192 0x6aa062c57103a6 0x48c35341ab970e))) (q (q (w 0x15c4067851311be 0x33e4b489230846 0x200c067825910f9 0x183c49185330d96) (w 0x2c044fd81050d0a 0x1a7c1b886370d66 0xe8c17a83b31192 0x33e2c887bf127e)) (q (w 0x251406780a107dd 0x171410c8506819f 0xd2417a8a34820b 0x2ddc26881d78746) (w 0x1a3434786df020a 0x33c37a86ef0766 0x33e01f81ab0c6e 0x2514082c70d11e5)))))) (q (q (q (q (q (w 0x33e5c380cf007e 0x23ca0d5c2270f4d 0xfc4a2870d0c52 0xf4405b4219819e) (w 0x74c0ee887d105e 0x4141d789c686e3 0x33c01f89450432 0x15c41e581e2819f)) (q (w 0x14dc4a542198272 0x15c40e9897888ff 0x33e5c380ce8957 0x48c11a86db06a9) (w 0x25a4461851511be 0x16b43ee87d30f1e 0x4449f89b50b4a 0x18f420187150ca6))) (q (q (w 0x1a2434b84eb0c5e 0x140c4c08509118a 0xbec49e869d0d5a 0xa1413f89291192) (w 0x21f42b8850b0ab6 0x1874590401185da 0x2314491863d0e2a 0x156c00885331302)) (q (w 0xbb417d850b050a 0xd2457d40119252 0x45410e89a485db 0x9fc17d80111702) (w 0x1ab4062401185da 0xc0c46f40c58a6e 0x8e411a89b5130e 0x21f41e880c705ae)))) (q (q (q (w 0x3fc38a8653018a 0x1bbc43183910c7a 0x1a3c27b8b570de6 0xbb413f82fb0a06) (w 0x4442585371192 0xb8c417421d928a 0x164c2f981dd1246 0x248a171c3030bc2)) (q (w 0x1c542f285f31642 0xdc431e86df16d6 0xb8c1c886f50de6 0x1ab409880f110fa) (w 0xbb413f82fb0d3a 0x97a078c3730a6e 0x1b6c4de89f10bca 0x1a7407888df1376))) (q (q (w 0xbb413f82fb127a 0x1ab4464853706e6 0x179450689b481e3 0x1fdc46f8219046e) (w 0x2854519887d0d0a 0x27b45ab811b0216 0x3c443183b516aa 0x14dc1b9821d01ea)) (q (w 0x1a7446480111096 0x197c1768945127a 0x3c637e89c48023 0x4601f8011019d) (w 0x41210ec4cf08dd 0x4601f89450022 0x19044a183f30515 0x184431b868d0dc2))))) (q (q (q (q (w 0xbec1f9834884bf 0x117412f8af5020a 0x251400886370c22 0x2dca008c0cf007e) (w 0x2e1c008403f83ba 0x14dc29988468023 0x67e2b8819e819f 0x201a12fc6570b39)) (q (w 0x19f42e6427f92d2 0x4c41a242e381a2 0xd121b8c227068b 0x4821a2c2270846) (w 0x2a1c4e243f381ca 0x13564e988de88bb 0xdc635b836506e1 0x42286c7e51079))) (q (q (w 0x1aec1a240118b72 0x107c07343458a6a 0x1cf42c0872b12d2 0x1aec1648173043e) (w 0x17c41a240e78262 0x156e1748348868b 0x24da15ecb2f0579 0x180c56c45658c5e)) (q (w 0x164e20687148b23 0x8606c82a70041 0x2c044e3868d15a9 0x78450945ad8c6e) (w 0xfd41fb85108b63 0x22540998b7c87eb 0x49e03281268267 0x1c8a1fbcb6f0639)))) (q (q (q (w 0x16fa07cc10101f2 0x144a249c4950926 0x172e4b4844f0b96 0x29322e6c00907fd) (w 0x45448045d18846 0x11c402684668c53 0x5560aa83548c83 0x14dc098836902dd)) (q (w 0x133c26c80088cbb 0x19d60338b468cbf 0x174a341c4ef0f05 0xcde4fb843f066e) (w 0x4ac2e9c1d302e5 0x1bde17c83e48d4f 0x29920aac24702a9 0x22445346fb823e))) (q (q (w 0x1ca658786ca8e2f 0x121227fc64f09fd 0x18a428044858442 0x20a449646298a12) (w 0x1442398c947129e 0x129625384a50cfa 0xbd2253c6b51161 0x226412c8511873e)) (q (w 0x4a45b54735878a 0x16602c83548ecf 0x1e0e31f83b30de9 0x12aa3d2c57314c5) (w 0x2542255c6b30256 0xac413247bf8d3e 0xac60fe807114de 0x1a6a3e6c4b70cc9))))))) (q (q (q (q (q (q (w 0x1b1c5bd469b80d6 0x11960fe84648fdf 0x572407c6851315 0x4439b481b800a) (w 0x149c2a385829043 0x54c1fd48a78a46 0x8142d748b182b6 0xece1d983d0840b)) (q (w 0x2c6a460cb770a01 0x2c2c533439b8736 0x27d44d748c3842e 0x232e18982f4918b) (w 0x346276856b01a1 0x268222ec30308b9 0x4446349139062 0x235c1ab8526918f))) (q (q (w 0xd5e27a86c7029a 0x1f1a46bc9cf0f89 0xd744c1491593a6 0x1dec598877e9253) (w 0xf541aa49438606 0xf20acc6c702b2 0x15ec061494b86f6 0x25462bb8b688187)) (q (w 0x257a4bac57316d1 0x25fe38489798022 0x1412137c23b04dd 0x21c3e24983822a) (w 0x1634132498780f6 0x13fe21e84fe84cb 0x208a2c6c03116c1 0x15f443b498b8d82)))) (q (q (q (w 0x89c211845e90ef 0x1cbc0b9445f8d76 0x16c2397c061045a 0x15cc46045b18a62) (w 0x148a4d0c4f50aee 0x12324d2c4b70976 0x177c3e5448d80e2 0x1f2e29f8b2c8bbf)) (q (w 0xc6245ec5a71179 0x25b24d5c0ff073a 0x2a0c333496d89f2 0x141627c8504935f) (w 0x28aa4ddc5f901c1 0xcd40b149bd8546 0x102e245840a866b 0x2dda4ebc53b1555))) (q (q (w 0xbec13849ed8afa 0x260e209898293e3 0x16942eb822713f9 0x101c4a149f58bd6) (w 0x1ae418182dd13ea 0x27d63068790880f 0x15424fdc1110a11 0x2afc28d49fd8d0a)) (q (w 0x17c441e82890fca 0x1acc12b88bb044e 0x146e21181390ae2 0x23a241ec21312a9) (w 0x2a744a74a0b93a6 0x1af44aa8227039e 0x95c45d892d0da2 0x27243db8a4100fa))))) (q (q (q (q (w 0x5f44e0805b020e 0x253a4e0c5b90302 0xcf4496852f0c26 0x1ad412b88bb0a36) (w 0x221442183cb0606 0x27044aa81230286 0x273c368893b0d7a 0x45408387b71392)) (q (w 0x50e2dc811110da 0x60c2818027098d 0x140a263c9fb0e96 0x1b4447486890286) (w 0x17420a1c5b913a6 0x504293451b8a6a 0x1c7421880088a4f 0x1af620b85088ba3))) (q (q (w 0x32a38ec01111a5 0xe0c1ef40cb85aa 0x1f64277890c85ab 0xb4c14544ef8616) (w 0x1f66002812085a7 0x1fea06bc71d01ad 0x159a38ec4d109b6 0x15cc38e47fb83a6)) (q (w 0xb4a38ec59b0b42 0xe0c33486670552 0x96e463825a85a7 0x1212463c85107d5) (w 0x232c1f343098612 0x234438380d69197 0x2264174885081af 0x94446447978f2e)))) (q (q (q (w 0x28206bc8d101ae 0x2322050c2e90692 0x152434c42518e3a 0x3a607280e90a4a) (w 0x1dd227fc6c309fd 0x15265bb85258c72 0x1c6a065c4bd0195 0x1dd2030c06700c2)) (q (w 0x2f401044bd8c76 0x22414a402185ce 0xb9e2fd84fe852b 0x2d3227fc2a7015d) (w 0x54c1a844418882 0x177234cc6c7062a 0x132c3d645dd85fe 0x1c7608a8ade8997))) (q (q (w 0x94606b870b04a1 0x1f6206bc6c901ad 0xbc2a847758016 0x22c4481402f8a02) (w 0x128c25244138826 0xe0c14e82c68947 0xb1e17980da853b 0x6441aa87530391)) (q (w 0x3fc43041918626 0x6420441c99092 0x12962ba81ca8813 0x29620c80a5093d) (w 0x24e4067853f1241 0x1b140aa40cf856a 0x106610a8b5282ab 0x1b6c41882151489)))))) (q (q (q (q (q (w 0x41c08a847c8ea7 0x12f620884bc8fb3 0x232620684d908e1 0x922486c0ff1655) (w 0x12fc3628051059a 0x33a028c5d90b02 0xd640e040cf82ca 0x8a61d582288383)) (q (w 0xd120a2c6bb0289 0x47c461424986ca 0xd1627d8974859b 0x1d4a25fc4fd0a4d) (w 0xd645bf452787a6 0xe6e351839a8ea7 0xb4a28dc5f10a35 0xdec4dd42d3853a))) (q (q (w 0x25d60a48b949187 0x29ea15fc303057d 0x1ae414446498c92 0x1b761b286dc8513) (w 0xac222ec35b08b9 0x1adc25142b186de 0x101e1ac84068947 0x13ba246c5f10919)) (q (w 0xfd444a44ef8d76 0x9f61b7827c912b 0x79223fc6ad08fd 0x1a9410341e58d72) (w 0x4ce1fa8132840f 0x117a19bc6b9066d 0xd6415e43f58be2 0x4b6096872e857b)))) (q (q (q (w 0x117e49685ed12a9 0x1cbe4aa85e7129d 0x14924aec6db12b9 0x17bc4aa4525881e) (w 0x253c2fa88ba9377 0x272650188809383 0x280e49685f91175 0xff41ff87ef0f8d)) (q (w 0xd6c351831c87fb 0x2c04a47c78606 0x2bac12e400b800e 0x1a8c1ce899284bb) (w 0x5040a587f68fdf 0xdfc1be833c9327 0x134c26e8af286fb 0x6400a83f086ff))) (q (q (w 0x1d8c51082611286 0x7f42d28303044e 0x661d683e8802b 0x21b2269c5790b35) (w 0x210c45d44dd8022 0x283e2fb8a4a9287 0x21544a182491079 0x273c49d483d8286)) (q (w 0x20f64db892d107a 0xafa4a1c7e5057d 0x1e1c4f489770202 0x284e3c587e50eca) (w 0x20f45054a2b867e 0x14fc4c7892c907b 0xd7e1af84909417 0x2e82459c0f51165))))) (q (q (q (q (w 0x1edc28e898f042e 0x2ac2516c41112da 0x1bfc4944a3189ee 0x25a4516851311a6) (w 0x134399873d0e56 0x1adc459882900b6 0x20f44af85370262 0x144a459c41f1276)) (q (w 0x5fc4b4843f0e02 0x1cbc0bfc6cb1006 0x172420f88b30922 0xda429b81310d6e) (w 0x1c0649d883d12be 0x15d45a883cb1109 0x13342cd88b38aba 0x172439786cb1006))) (q (q (w 0xda435b84910a6e 0x22ca516c83d12be 0x20f44af83690a6e 0x1cbc36588030b32) (w 0x1adc24885370b92 0x28b441e895f06d2 0x166651685989167 0x10344e484bb0395)) (q (w 0x1c4445d861d08ce 0x28b445985990aba 0x166641e895f129e 0x28c4266860f08cd) (w 0x24ec38085990822 0x19c42b18a388b33 0x27c459247018cde 0x22ce47d82708e23)))) (q (q (q (w 0x22ec10786170e21 0x234c380821f044e 0x1c064a3869f0922 0x1c461078a291165) (w 0x1a7c248820f11a5 0x272638589469167 0x234c4f8c6110e21 0xfb2469c69f0922)) (q (w 0x1c3447f42f985f2 0x1b044af82f9145b 0x84413c42f9869a 0x18b6044862c946b) (w 0x1b2a51bc70f11fd 0x25a440585150cde 0x160402982d69473 0xdb2029c5fb048a))) (q (q (w 0x142c0db87390886 0x245a122c74b02fa 0x60c12288850646 0x2e2c3ca424582fa) (w 0xdb61ae869f1442 0x1edc27b802d16b1 0x11b4267843b0396 0x2d2c482862d08e2)) (q (w 0x2722016c5250822 0x20ea21dca0309c2 0x72c18986e309ee 0x1b1458f8aa90516) (w 0x110e29284bd0b4e 0x10ec51888eb0395 0x27042f284110a4a 0x22ec2f789551406)))))))) (q (q (q (q (q (q (q (w 0x240c22185de8877 0x11c636184370b4e 0x16c227876104c1 0x14410f846b0aba) (w 0x14655d84cf0c9e 0x144227ca310395 0x7cc42a85370262 0x2d2c208802d0a4a)) (q (w 0x23a41b384711276 0x169c21d88bb0886 0x10cc292844e805b 0x2adc522402d805a) (w 0x24ec08b824480a3 0x12413742458892 0x1452137cb890f6e 0x19bc33583678ac6))) (q (q (w 0x106620b84188867 0x5d2221c8b31435 0x1912093c16f024e 0x32a155c2ab093a) (w 0x113e06c80dd008e 0x37c093879b0811 0xcf206fc12f112e 0x1aec395896914d2)) (q (w 0x11c62fc8b1c88d7 0x144a24ec08b1469 0x94412d44bd8256 0xa0a06bc0d711a2) (w 0x20343c7880314ba 0x51c0bd42518262 0x96e25c83e282f7 0x2ba1f1c6e3071d)))) (q (q (q (w 0xb444b180db092e 0x2be41883ab053a 0xa761f4851107d9 0xebc050896b05e9) (w 0x16d44c3449785f6 0x24ba25cc1170306 0x1da412e45118e0e 0x1bc212ec2210f1e)) (q (w 0x2e1c497452583ae 0x281c12b45df9276 0x19ae41880d68c5b 0x1aee38587050bbd) (w 0x1f743968a950379 0xb6c04c82988e73 0x2594319826703f2 0xa661d780d68133))) (q (q (w 0x834028810d04dd 0x9be51488fb13fe 0x87c14186ff0671 0x20343c788030262) (w 0x21541b4853713e2 0x1ab41b486cb048a 0x4412288550a6e 0x1edc08688d88f2b)) (q (w 0xb3438882790096 0x28a447d87950bca 0x2c8a3cac011041e 0x20ee418891313aa) (w 0x1edc28e84610a09 0x8e4328808b0b02 0xbec3d1883b04ea 0x9d62f2872f1216))))) (q (q (q (q (w 0x23458981dd1069 0x14163058ae100b6 0x215428585991391 0x281a3d1c011048a) (w 0x23a418682290db6 0x1e8e00889550f46 0x23a2459c01111a5 0x44107879504de)) (q (w 0x2adc05882d684df 0x2a44ec82fb037e 0x246c3e186470dfa 0x22143ef81dd100e) (w 0xbe409187b9106a 0x8a426e86db0696 0x142c186820d1692 0x117c12288550a6e))) (q (q (w 0x16943d1892d0846 0x2554459826f129e 0xda40bf40a98022 0x22cc05488e90262) (w 0x1e8c496845f0846 0x215429b86ad12aa 0x1c42054c011048a 0x24443ef40b18bfe)) (q (w 0x1b2a0bfc0110a16 0x2a2106c49104ea 0x8e441d40b18162 0x108c4aa823f847e) (w 0x19bc058821f14c2 0x4c429b826f0ce2 0x44122885506d2 0x200c0bf828285f3)))) (q (q (q (w 0x14dc3568369041a 0x1376008824510aa 0x8a6186822912b9 0x1bdc0bf83bf03c5) (w 0x21b45b581dd106a 0x20c448980f5023a 0x9d424885370d5a 0xda4098823f0162)) (q (w 0x91442a822911d2 0x19c39945ff8022 0x2c1428280fd125a 0xefc022875f07ca) (w 0x78c2898283028a 0x93c29b891d0d5a 0x21541b481310b92 0xb840bf8969048a))) (q (q (w 0x1d1c2ff8285055e 0xda4106880d1006 0x124413a822911d2 0x14dc356823f0162) (w 0x2c6008824510aa 0x9d4106825103c9 0x87c4aa85370d5a 0x91442a83690262)) (q (w 0x5fe05880a90022 0x1274077810d0801 0xbe449686170886 0xb8411b817f04de) (w 0x3be05880a90022 0x12c17c89611259 0x44077883b09ba 0x3be05880a9043e)))))) (q (q (q (q (q (w 0x23a411a823b1075 0x4405880a901de 0x28c426684688153 0x20c429383e88163) (w 0xa6c550888481df 0x3bc248821b08fe 0xdec21d8b4910da 0x14412288551176)) (q (w 0xc344b38ac701ea 0x1ee406940519062 0x11fa069c8e9110a 0x23a2077c4ab0cde) (w 0x14dc077405180a2 0x77433d883481df 0x34c37d849116d6 0x2d2443680ef110a))) (q (q (w 0x91442a85370d5a 0x1e62077c8e9061a 0x123c239889709da 0x25a4217891f0e46) (w 0x2014401876912ca 0xc843658649101a 0x256c4a784910b4a 0x14dc1bd86ad123a)) (q (w 0x1c4385873082ff 0x1ab4589820d80b6 0x8a62d5853706f6 0x1f0c3a3820d0d4d) (w 0x74c114866f0a2a 0x16ac37d80d30ae2 0x3f419581f302fe 0x48c07780f501ee)))) (q (q (q (w 0x2d24436830d0696 0x14dc1bd86ad11d2 0x25544e5824510aa 0x23a41e9830d15de) (w 0x14602888bb0876 0x257a069c10d1645 0x146474805113a6 0x56c56d80d302bd)) (q (w 0x34a077c93b061a 0x3bc1a883dd0102 0x14449d84f50d8e 0x2daa028c8e9061a) (w 0x16c40f0873d14e6 0x1b2a040c1310d5e 0x1d14395880b058a 0xf42077c6af0e7a))) (q (q (w 0x221405c84e315fe 0x74c02d892d106a 0x197439986dd03ba 0x14dc040894701de) (w 0x2061df83650262 0x24b44a381a11109 0x5bc03881e103a6 0x1234496415f82e2)) (q (w 0x251c40681a10ed2 0x8544a7803d04d6 0xf44418832703e6 0x91442a836507ae) (w 0x3bc0b7417f9276 0x5fc442812903a6 0x215404083bf06ca 0x1dbc0e5417f848a))))) (q (q (q (q (w 0x24b421c898d1362 0x5fc29e853f128e 0x24ec27a844112aa 0x474069886d0102) (w 0x5fe122885501ea 0x2a2449684110e25 0x91442a853f1416 0xa4057420d89ea)) (q (w 0x5cc41a805b12c6 0xefc1b280ef0d36 0x74c0948ab7075a 0xa61228855160a) (w 0x2be29b820d1275 0x29641e888850052 0x215445d83290656 0xa621d8051048a))) (q (q (w 0x2c610d87c90161 0x72c374857313f9 0xc9c1cf819b013a 0x24b44d882f70162) (w 0xcc429e853f128e 0x12402b811f021a 0x20449d815709ea 0x215407a811d10da)) (q (w 0xa40bf80d3048a 0x27645d80510876 0x274058c0ef02bd 0x21b404081231276) (w 0x3d408e80d302fe 0x22ec02883650052 0xefc21d824510aa 0x2761b280b08053)))) (q (q (q (w 0x251c00684191295 0x22141e8857910ee 0x2740918129071a 0x91442a80f516d2) (w 0x251a058c50b077e 0xcbc10a803d0a3e 0x21541eb83d11062 0x24b201ec50b048a)) (q (w 0x200c03886cb06be 0x2acc077872b02e6 0x1abc1b2812903a6 0x22140ab803c82bf) (w 0x21541b280b102be 0x21b2058c3bf048a 0xcba058c0b1148e 0xf5c1e88831042a))) (q (q (w 0x21b20cdc7df02ff 0x66c07a811d0102 0x1b2c33784910a2a 0x1e3439587c11006) (w 0x2c449d8131067a 0x1abc122885506ca 0x26c40064081877e 0x24b449d834512a2)) (q (w 0x14f429f8537128e 0x20612288550102 0x2c61228a0b10a9 0x4c4442803d1275) (w 0xd9419e8ab30246 0xf61df824510aa 0x57c35d819b0a29 0xcbc4428b050252))))))) (q (q (q (q (q (w 0x19bc248821702fe 0x1cac3e088030d96 0x1edc058803d0f1a 0x1a5c188808101a6) (w 0xa434583010d2a 0x215445d8365077e 0x144357843b048a 0xc4442c87b68053)) (q (w 0x123c06f403d8d2e 0xd9a040c5b30b5e 0xb2058c1310d5e 0x143c058402d8bfa) (w 0xcea058c9690506 0x1b2c338866d0df2 0x1d9439589f71012 0xd94113848d0ec2))) (q (q (w 0x3ba06fc53f0d5e 0x1304334415f8dfe 0x5fe1328a7505b2 0x20d444282f301a9) (w 0x2dda06ac1dd03a6 0x22140cb86c316b6 0x4c409487251276 0x255406a817f0246)) (q (w 0x16ec2db89bd01be 0x24b400584030b7a 0x1edc27c8b110a0e 0x21541b283310df6) (w 0xeb41cf8b05048a 0xca455b832b03e6 0x22ec028843b007a 0x4c449d400b81a6)))) (q (q (q (w 0xc406a8a891626 0x124442287130e76 0x91442a83650016 0xe7c582832b0d5e) (w 0x10ec01e8329156e 0x2e06988bb00a2 0x2c03888ed1259 0x22ec01e824510aa)) (q (w 0x34c01e80af01a6 0x32005c24510aa 0x277c49d403192a2 0xf612288550a6e) (w 0x20d2018c3450061 0x5ac057c06b1146 0x2554512878d0e8a 0xf407a80310d86))) (q (q (w 0x26c409481d30796 0x68427a886d110a 0x251c496893b148e 0xd9429e853f0a6e) (w 0x91442a88bb00a2 0x1c4a018c00b0052 0x27402d80f51052 0x4a40e983cb0ace)) (q (w 0x21541b281a1110a 0x21b4002843b048a 0x2554113868b148e 0x27201ec8bb0d86) (w 0x89c1b281e50dfa 0x3042bc81d081ab 0x3540918129110a 0xc9c1958ab701ea))))) (q (q (q (w 0xf449680df03e6 0x22ec34586c312aa 0x10ec028824510aa 0x291c43680310052) (w 0xf2c04e403d8016 0x140c44280f50252 0x21b401e8b690af2 0x91442a88bb148e)) (q (w 0xc4005843b00a2 0x10ca01ec9c909ea 0x275c589873d12d2 0x4c4357836500e2) (w 0x1b2c0588802813b 0xd9411383710e02 0x27449681310d5e 0x202058c94703c2))) (q (q (w 0xc0433e833f04a6 0x25944b487130076 0x3d407b878f0e8e 0x2034402880300ca) (w 0x12441358b1316d6 0x2c44aa802d129e 0x251c0f0809d125a 0x10ec45d8365123a)) (w 0x91442a81310d5e 0x77 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(5,76169447894177990417809529),(6,119860593524871),(7,14631420108),(8,2072663),(10,2353017036685331495901418404356137),(12,106115624247453),(13,89464347826474012186419205),(15,92362802389045),(16,515044718680813029445344657553),(20,76169447939221135798796409),(22,76170850062918518681075833),(23,75566055066686830930993286),(24,76169447894177989746696281),(27,465555461777269711263840507267469782843399),(28,10846928735012546469897),(29,343041847911720074828802530192710791782429),(30,76170259604967578273808505),(31,693273021061321328070676889617),(33,711652309847171095),(39,15099961385),(40,9298028307394774138934),(41,71939609694261269792940167),(44,74356280566225577106915463),(47,15620214017937585642841472216059789332),(48,14647043593583743614985),(49,732891938021731965830582026247),(57,178283314408939000453610389508),(58,8227964015537009361036),(59,1491011),(76,69288544868722721246115820953237954577),(77,126035128835749417312296977),(79,2150158270771006118234128973406212),(80,139103590424753),(82,1062963875027230853),(83,7674768869354344947848),(84,7121258456901496021079),(87,623980117481206032121494446089),(89,389300641935207681905832873525591345864708),(90,118207768846472),(91,106115624304785),(93,93091014604860055328366597),(97,8301967165713808564359),(98,36573216047056474777821209),(101,131402243891334),(103,1117010368754556953),(104,12618036867212637823049),(105,1135006621899997308),(107,1474612),(112,732891938021731965830582009881),(115,323987365606065701964321156655131144691720),(116,74357276821027540949966995),(118,3300651863796167059305211869282711465090924548),(119,695758875921746175213257023510),(120,11437481273091007356953),(124,15089733919008555704326),(130,123158188204128),(132,1139536613296578748),(135,869294245831483545),(137,262470492037476332793527459884),(147,67962460577096589955951829604918042644),(150,19608202243916197124102777795615334407),(151,693273021577830168732083888135),(153,8052963399303364421297108674666500),(158,9150301217023463555192),(161,136904298406012),(162,12617996333166656675859),(170,8523251546600273862791),(172,7932969247040450379935),(175,695758875921777714704299778070),(176,732891939054749636707565772838),(179,869294244422172820),(180,103367511454560235886788630),(187,968374535467376775),(188,3800484172986658979881),(189,968361341327933576),(194,1121506268646277172),(196,76473708544983949225426998),(198,389329884951174371177438964367626783047694),(199,107599010100150317097787465),(200,4989982851225372839188888946917520),(201,986375740105851020),(206,19608019637851744244579809760379093014),(207,26599578080273431238451231),(209,1794244),(213,108202661339699891323461673),(217,1794196),(220,1116992766971650089),(221,8781695141207319584934),(222,11363739317949035880468),(224,3984960646211910934569),(225,12953452605),(228,7895909108658213396501),(229,1135026966690889852),(231,2089338279360887753965761592606728),(234,1967626490881175717851449484615705),(235,9335115465172194959549),(241,20106926453280817346578104861594148886),(243,2941239),(245,139101979811997),(246,1843405),(247,12952510513),(248,13208413748962578186278),(256,124825391300854247923982358),(258,881448370804924729788666847237),(259,7221300421399992346251369870688261),(265,2040039),(268,299616552193149982702964236319),(270,1044948926493933704),(273,2150190453584585897409895756611588),(279,10846928735012546469894),(280,10847144917140509089798),(281,10847144912193109417990),(288,105564391350312),(290,138550613057660),(292,3800421132487614603289),(293,16577142917),(298,1116976274297233449),(299,15100870713),(300,106114684649631),(301,126457260597391),(302,8782575543664582236356120462827556),(303,131407546163422),(307,107598678058756990325727277),(309,13872496534515737878569),(318,2048763556934763688188181169250326),(319,15237474523479363805209),(321,1022566885453503851782761398297),(323,2150190453584401461496005454520324),(324,849258302821425414186044153894),(325,12483674284),(329,136899398795288),(330,950370032562618505),(332,139101174472756),(334,12953567413),(335,136901412061238),(341,138554371768461),(344,732891939054826197901163962393),(345,886458763716739079472035536943),(346,1117002664724062233),(347,136354877857879),(349,93696104703966975552249871),(350,626473221542612510257459929129),(351,886454532439467932373360123908),(353,128452426897000134244352014),(355,7674714831655569309832),(356,1785005566613209172068741805162504),(358,127558718234757),(361,127557309030589),(362,860291444891828382),(366,93091014622876103306788905),(367,32038895664264827462058000),(369,7261949422343466637973225424478281),(371,127008962699471),(373,936844940431990920),(374,16980123822),(377,106115355779217),(378,12953534641),(379,105015575683230),(382,8560081976655523029127),(388,2150098842696874520912291057254404),(396,11363464596172608667668),(401,99516071092357),(402,93096623194259814051389460),(410,7896026205551422767238),(411,8376907544552654404374835960995895),(412,11437260579666835849238),(416,819741999438700567),(417,2231322579063310946018978504687638),(419,11437445230550093045801),(420,139101174472878),(421,104465886920854),(425,1026936177453236356),(427,8486470657789723353222),(438,51177732271744540592822693277680771078),(442,1135011022027219100),(443,136899398647832),(446,93696104726487173115076630),(447,8302016732800453058632),(448,9297978755151536250903),(450,15369691337),(451,135802840621203),(452,12953510069),(453,1108009767241474203),(454,1108003719927685270),(461,93091900048575593386975273),(467,1785000614852978234564148115701768),(468,16979968157),(473,1139516821416157343),(475,9150485859658302169097),(476,16980025501),(477,1044941228167471268),(482,12953493677),(483,93091014604860055328292869),(486,900803498021822473),(488,106115691282591),(493,8523220018653901873302),(497,8080529691580627828890),(504,2109620692288900960889202582781972),(505,6641530511650326749316),(506,2089306092919866334079714331009046),(507,67132261056530304010834898273878384660),(508,1040449724912705683),(509,108311694327940),(510,7932789082711437377590),(511,116008275722372),(515,255046176163273525740431646761),(516,1459208065542299657),(517,1459221260285812740),(521,1040449724913066167),(526,1026932878649892996),(531,262474421489161483201370275844),(532,846786653983331404975054176263),(533,2150098843603716468584700197396484),(534,32702415023542671729326757736682542253991788879876),(541,1134999473396588649),(543,1022571721747150195846537592854),(544,1040449725516660871),(546,963883583378350214),(547,1035941177416278150),(548,14429888665),(549,72241878047169870420320452),(551,8818480512723286368396),(553,344383037336676193273932806101587944701960),(554,14094147737),(557,17281748995341499459411999600389832712),(558,287228385538451353318900047892),(559,9298194951023394496617),(561,262472305868950137102397882384),(562,2353014560199572512209740788736008),(565,1022565072027804383796517068822),(568,812125239024240087946303447065),(569,15053020595190753755202),(571,112709740839044),(573,100615985537171),(574,113809252466820),(576,812120101089506725772176728089),(577,120406322233476),(578,2150098843603716459575852614696964),(579,1040437629076996246),(582,732891635790277066021579030553),(584,138553766912117),(585,1044961022799651021),(587,139101174407345),(589,8412661163497084067997),(593,886468435123296014099766976591),(594,76170628674970787597508732),(595,1396146124611641369),(596,127008492937417),(598,3088695),(601,1076480171736342663),(602,16712122569),(604,963869837402251350),(606,103366625961301252495368217),(607,1108003719121936531),(611,10537345172),(613,2150158273491347520844867620093956),(617,15101255839),(618,136904230830134),(619,1035947774888738918),(631,302092432050355293726123016211),(632,136901345738905),(633,1801489334743490578),(639,918838238302544004),(646,13245154096577637564447),(648,123159664631894),(649,12617996333166656798742),(652,15237433991633413128214),(653,99135717629532080812924953),(654,109413554888838),(657,122060220711062),(658,9335178530960208158913),(660,93089354384378223936118804),(663,93997782959210404992327709),(668,15369216133),(672,139101174407321),(674,126035128804232467466305562),(676,1040457422635385037),(678,14698111124),(679,6937351635686232000505113481625622),(685,139101174472881),(687,1040449725382860936),(688,12618104421207048380438),(690,107603142224867123278454820),(704,1071984270166769830),(706,13208364209366676987945),(709,1071986468653228208),(710,1351813),(712,127007486189744),(713,8265123243003834048608),(716,623989789773296736689658978329),(724,15436906723),(726,1139538264443068584),(730,1482899),(732,2072825),(736,127558718603397),(737,8560320698774204096645),(741,8376895164849698054275101964558358),(742,8043730788922128744582),(743,68627683121560512525266279196591964182),(744,981902929958609095),(745,693273020434019439573867872264),(746,14429692057),(747,13134545706772720951337),(750,1071986468787331217),(751,117656066457686),(752,2454463747326441678224943078383636),(753,609136323133382041685091147919),(771,402943173672859391873706653453362273501189),(772,1843407),(777,16711983305),(778,136902083084342),(784,9150634525732254580777),(786,93696104726487173115076646),(787,11363865452274042462261),(788,8560320682280120287385),(789,14905446623357811671084),(790,123708011692089),(794,1639378441399271468),(800,1044949476249731207),(802,1135037413527748780),(804,31435871780660690543042582),(806,1648378493358686254),(810,16980123807),(813,138549739921448),(815,119860794826885),(821,106115557081140),(825,1906764406486890619787100750528520),(826,812120101569158100485778120709),(827,74357424376962982666748038),(829,106115020087441),(833,103367511432038939214684179),(844,118209782268051),(851,693273021577830163234324422664),(861,14362288214),(862,15369609364),(871,1126021967331451037),(877,106115691372716),(878,693273021577906737622934560788),(882,136352327770232),(905,8412530547011919970436),(906,1008926177124515936),(907,110511187476613),(908,1769950938648330244),(909,1787965337157812228),(910,10268778629),(911,16913006713),(912,1823994134176776196),(913,1842008532686258180),(914,99516138307731),(915,1040453574143393993),(916,20106967047813607907177487843408904200),(917,3383607),(918,3547445),(919,9298194966416557285481),(921,84629271876933285769805832),(922,12953493663),(923,138555109081185),(924,13171921091074848120885),(928,2924825),(930,3514649),(931,3547417),(933,10268868743),(934,3416349),(935,135254360244374),(936,14430085321),(937,11437512780696078639145),(938,3514655),(939,103366958029716727928528918),(940,3350817),(942,3252519),(943,252559716987521837668862312452),(945,10957829906074121445417),(946,3481897),(947,164716274055689075975598083999846201761812),(948,3547433),(949,14942340130748496445506),(950,126035018231867610875183154),(952,1819512527466643500),(953,1842030525603495980),(954,810733705035423879),(955,3252549),(956,4575283464424686755886),(958,2531609),(961,16980123821),(962,11437373172956122243091),(964,3137847),(967,3547447),(968,16712007895),(969,9076622342513382047892),(971,12953313437),(974,108202698242201285109932073),(975,262472003526792244406432153644),(978,139103322202327),(979,13208332683068834390054),(981,1044961022799421613),(982,14610298737421724516418),(983,1026900988382969956),(984,900800198816596040),(985,864771401797632064),(986,2089338279360887753966861708214294),(987,1134987379439861884),(988,9297983259302731743356),(990,118210990350469),(991,36573843357952170841579545),(992,3514711),(994,963850593599782998),(995,93091900066591091609247764),(997,113643491687322915667615769),(998,1062963875161890992),(999,1035908187637710950),(1002,9150553435095270719608),(1003,36572293687334791633207316),(1004,113809722351750),(1005,9298230997419579277484),(1008,9150598493085333971064),(1009,846767450192248965),(1010,3481959),(1014,1761301),(1015,93091900048575593386844185),(1017,684627416702812184),(1018,1044949476249747589),(1019,1008886589873487968),(1020,138552827191382),(1021,217894373905014535128959098888),(1022,16980336840),(1023,609136019684333936175377432744),(1024,1032473428561865710277509947433),(1031,138003139313814),(1032,16712122537),(1034,3434472669205577010997255577311419464090288134),(1035,136353804632183),(1036,125908041670792),(1037,6715326495144419672197),(1038,129757876101284),(1040,136347495702615),(1041,16712122597),(1043,1044948926493917320),(1052,138553498476640),(1054,138555177050236),(1057,2039977),(1064,106115557081245),(1067,123158255804569),(1068,1720453),(1070,905329639316308121),(1079,15101313229),(1080,89466672332408328712167432),(1083,1108005919286091926),(1088,9298230997419579539660),(1091,1466516),(1092,1032474637598514405937420509204),(1093,11437373169657520111647),(1094,103367511418528140332621849),(1095,1117012568181407864),(1096,15235317908),(1097,1783483730447679532),(1098,8052963399303364421297108674592772),(1100,12953551007),(1101,1044945627757215877),(1102,12953551031),(1103,8412679160296561352741),(1104,13872496536165005320245),(1107,74357203016031898994720918),(1108,9150409303414520447096),(1112,968382234062151812),(1114,13490167941),(1115,106115490046097),(1118,8560329707622524969126),(1119,1139547607807819828),(1120,125908712833230),(1121,89464975092337560468619289),(1122,609136625549164755797656281223),(1123,869299193499730077),(1124,127557107785864),(1125,869299194305110195),(1126,106114684666013),(1127,16980123831),(1131,1121476580557750358),(1138,12953510045),(1152,70126147096801536703266948),(1153,127008023060630),(1154,125907571515539),(1155,113643491687314119574593577),(1157,9298185943824139755625),(1158,693273020434118518765669982216),(1159,2352974934330993490893130210467860),(1162,1121476580557750326),(1165,2231322579063310946033274303594518),(1167,107598678058758090038738980),(1172,93696215663658443332821014),(1179,107598678076772488547999780),(1185,1052338497703708889209842769924),(1196,105015642783903),(1202,3416421),(1203,103366241173637),(1204,3383639),(1206,13154820243),(1207,19607897943394122334570776875350802452),(1208,8412562073858579079316),(1209,106114683756605),(1210,118209782161543),(1211,93091014604860055328464916),(1212,136347764326487),(1213,19608019699756604890786126845876289553),(1214,12617996333166656643094),(1215,136347495620673),(1216,16980476052),(1217,115462211051653),(1218,93694961032856553415680031),(1220,3383679),(1221,16711983287),(1223,115462211281029),(1224,16979435581),(1225,8265109703064537825376),(1226,16980566252),(1227,130303739011220),(1228,108203214782563847118823494),(1229,14094344345),(1230,15101313225),(1231,115461875736709),(1232,125909182701783),(1233,2548021),(1234,131406069620886),(1235,1139536614974365892),(1236,8707894651363880632489),(1237,93091900048575592447320089),(1238,1040449725517078678),(1239,589329584920792344876689965190),(1240,14094541001),(1241,999917328266420359),(1242,8486529217774857560160),(1243,2040009),(1244,135802303979668),(1245,9298194909241751183401),(1247,1843401),(1249,7932901679850289528979),(1250,11437373172956055117849),(1251,16980418748),(1254,12617969311018800898073),(1255,2040023),(1256,109959216545864),(1257,2039991),(1259,693275741144415467583859531798),(1261,139104999710901),(1262,1040453574142902404),(1263,1761428),(1264,1026935627428962436),(1265,113647291869733835095343157),(1266,1044947826982305928),(1267,138549740380200),(1268,3416373),(1269,1116972980930379896),(1270,8449613206687204286623),(1271,84931318742799567664070676),(1273,16845930644),(1274,16711983319),(1275,3383655),(1276,936844940431990924),(1277,13154623641),(1280,9150409306713055330424),(1282,125907571744921),(1284,139104932602037),(1286,9076843046387410395302),(1287,732891031327367257607949852680),(1288,139101174366365),(1289,6308084432911205518516986419945497),(1290,16980402364),(1291,3434472669205577010997255577311417814017540102),(1292,1843345),(1294,1117002665260949529),(1295,13208945173718607781929),(1297,15101190303),(1298,93695551328666361425813529),(1299,93696104730989123407880230),(1301,160630393045790721424480726408645058961430),(1302,138551351017593),(1303,7895918079571503816727),(1305,9335119960524209971369),(1307,138551351017569),(1308,71122074709276463996325580106931568662),(1309,3514697),(1310,9150337241971252297848),(1311,122609909473438),(1315,14429888669),(1316,106114684592287),(1319,5030587289350263811487800436637816),(1320,9224371956382669463709),(1321,93392766444406249623814152),(1322,74962182511230070920511590),(1323,12654993389809773764630),(1327,1067478469435760772),(1331,1044961022799282309),(1333,14093426709),(1334,693273020434118520414937350149),(1339,1040435979809603750),(1340,732891031327367257607480066073),(1342,16980123805),(1343,986391683158745236),(1344,10268885013),(1345,589329584920792349826102902918),(1346,110512261243028),(1348,14430011540),(1349,14094344325),(1350,130857454641328),(1351,9150589481488032718968),(1352,1761476),(1353,9150553444993023074424),(1354,1720341),(1356,9150553421901131186296),(1357,126456051982423),(1358,2040037),(1359,1121523862712123545),(1361,15101255887),(1363,136904834859108),(1364,1108012517094449353),(1366,10268860552),(1367,15101313169),(1368,15369650377),(1372,139101174227101),(1374,136905708314825),(1377,93392766444402401131790344),(1378,68623464320935181372710996273331904516),(1380,9335174033409303806120),(1383,15101288663),(1384,10268770437),(1387,15101173961),(1389,9298127387684947132540),(1390,13490135173),(1393,61662338081325388810788996),(1394,103366241173657),(1398,76472823137299957770125408),(1399,1040435979809603759),(1400,138548666638360),(1403,115461875736729),(1408,16980590821),(1409,846779544954445972),(1410,869298644079050780),(1411,9076798001593970114583),(1416,110513066672275),(1417,20106967047813607907177487843408920584),(1418,107598678076773038438522948),(1419,695750715082163462507994734617),(1424,1044948926493753519),(1427,10268885139),(1428,767558489734897463723427094553),(1430,113643491687322916674248729),(1433,869298094457880751),(1434,968389382095954055),(1435,11437373169657520234527),(1436,74961333834901890245099640),(1438,16644571233),(1439,136354542641272),(1441,9150598484838996762744),(1442,74357719596934553157623974),(1447,16980336828),(1448,1022566885453503855081363529753),(1450,139104060186781),(1451,139104999710877),(1452,125908175888532),(1454,15101288607),(1457,1286291),(1458,93696104730988573517668377),(1459,9335183041156771029112),(1460,1108007568553951367),(1462,137998642552965),(1464,255046176938117856474140295190),(1466,9150292207624044707960),(1467,125908712800453),(1468,1139537711600033949),(1472,1008890439170834528),(1473,115458519908484),(1474,9798992004),(1475,2072801),(1478,93091014622876103441031209),(1488,116010624778388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2677564 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19612280af10a9 0x138c03c830f058d 0x221441a87130172 0x1ccc35381dd01ea) (w 0x20343a3806502e6 0x2554016894f04d6 0xa445d83650b32 0xec12288550262)) (q (w 0x14018803d1276 0x2212016c0510016 0xf2c077403b8e6a 0x24b4038803b0d4e) (w 0x10ec45d8365005a 0xf449d81310062 0xb6122885500a2 0xf9420b82a315c5))) (q (q (w 0xcbc28381b512e2 0x474194830f0d2e 0x140168b0510da 0x1eaa005c0290016) (w 0x1102014c5a70bf6 0xc2c184402d8296 0xb640e180148063 0x22ac0bc86a5003e)) (q (w 0xf627880d68077 0x179410989270076 0x1b5430689250c36 0xee4db89d311b6) (w 0x5ac0f980f50655 0x20ac1e681d904c2 0x191c0f686450bba 0xd0c3b287451246)))) (q (q (q (w 0x16943c5878d0e0e 0xd945128227125a 0x15c44558a09124a 0x1a2c2f2861b0c1a) (w 0x4a436886d513a2 0x211c46d892710f2 0xf441df82130d92 0xfba028c3c5053a)) (q (w 0x142032c3af092e 0xec06b89d3136e 0x1e603582de80a3 0x1e2040c2271455) (w 0x188c14887530c4a 0x1d8c509801504c2 0x7f42f581c102f2 0x1e611383030d62))) (q (q (w 0x2761818a13068d 0x2be46787071259 0x2c63f7877d1219 0x248442f856303a9) (w 0xfbc35f8391076a 0x1e206ac2fb1022 0x183449389250d4a 0x1e4406fc35b0c02)) (q (w 0x35445580111242 0x2bc46d8707125a 0x2be02883e1136e 0x186c46d80df1155) (w 0xf84490879113a6 0x14c44db80d580a2 0x2be01d8293015e 0x5ac2ba81d910f1))))) (q (q (q (q (w 0x20ac1e688c101ea 0x166c50c86090a06 0x1e43c689250e8a 0x24b411386a3067e) (w 0x84c0088689124e 0xc0c1ad81310d9a 0x210c45580df0d6a 0x2bc14989b71246)) (q (w 0x3541f080510076 0x1464db803b0526 0x26dc02889d311b5 0x17ac375801480a3) (w 0x1ae404040af8382 0x2942040c30306b6 0xacc16140d58aea 0xf2415d864b0456))) (q (q (w 0x3de21a846681bf 0x1fd20bfc8cb0ffd 0x22220cdc603086e 0xe2406b41a181fe) (w 0x12c024834a8387 0x36e17f80da83ab 0x233c0f2c7051259 0x284334420d937e)) (q (w 0x2c0a10ac5fb0c6e 0x85e17482f510a2 0x2e49d80a90015 0x20e2054c24510a9) (w 0x83610682298e16 0x24ba115c0110d75 0x4449842378022 0x94641e8946847f)))) (q (q (q (w 0x2bba132c70911e5 0x294c4bb426b87a6 0x9d6008894684df 0x251c00889cf125d) (w 0x21bc0558074850b 0x1602004c0d50012 0xfc203ac64f087a 0x1b72055c30303fa)) (q (w 0x109428942918a6a 0x12cc237413b8276 0xce214dc46d0b02 0xcc403b833d0062) (w 0x442ea892e8063 0xace39280d6853b 0x253a08bc11701ad 0x4c4517423f847e))) (q (q (w 0x12402a829a8577 0xa6e384825080ab 0x2a2c08f858d1741 0xb0e1c583e2823f) (w 0x35a162c3b901ad 0x342e6411d823a 0x29b43be83c6858f 0x1d140b842f980ce)) (q (w 0x1c413743098f1a 0xbe608082f884df 0x23ca185c35b12dd 0x23ba190c7090e0e) (w 0x1df43e3432780a2 0x1fba197c35b02de 0xcba1a1c0ff1586 0x1c2441e432f83a6)))))) (q (q (q (q (q (w 0x1b7c0178502868b 0xd7e1d680d6805f 0x22b21b3c707115d 0xd9c45d8011139e) (w 0xdc64f0850086cf 0x11341bdc5a110b2 0x2a74368868900a2 0xbfc053436786ce)) (q (w 0xe264b380d6814f 0xe2e033810102e1 0x6ea1cfc6af0ecd 0x156c1f441bb8c06) (w 0xec405643ad87da 0xebe23c8a7f0326 0x35a1d8c4110c51 0x4432d43b9948e))) (q (q (w 0x273c1b388a5115a 0x22e45c389e6878f 0x1c2c45743c7878e 0xd9c12043cd878e) (w 0xf1c45783cd1172 0xc4618880d68483 0x240a1b3c13907e9 0x82406b43c78296)) (q (w 0x43e08780d68413 0x35a195c32b01ad 0xeac06b43298652 0xcb619680d68757) (w 0x35a090c3170241 0x43406b41198232 0xc3618680d6821b 0x35a1dec3170779)))) (q (q (q (w 0xe9406b430f861e 0x83e10780d6874b 0x35a1e6c99b01ad 0xf1406b43d38f26) (w 0xf5e57b80d6878b 0x35a1bac31706e9 0x16d406b43dd8936 0xf9658880d687c7)) (q (w 0x35a1f8c98f01ad 0x281406b44018cf6 0x59e0b380d68833 0x35a212c9db01ad) (w 0xc5c480442f8892 0x10ee3de80d68867 0x35a21eca9f01ad 0x147406b444190ae))) (q (q (w 0x11264cf80d68887 0x2b2223cc9b901ad 0x170c06b447f862e 0x126e57280d6892f) (w 0x35a166c2cd01ad 0xc5c1f9449d8e6a 0x12ae4b680d687e7 0x35a259c3170ee9)) (q (w 0x91406b40198032 0xc8e19180d6848b 0x35a054c0a901ad 0x150406b406580ca) (w 0x12e625c80d6899b 0x35a005c00b01ad 0xa406b40d381a6 0x35e08f80d68053))))) (q (q (q (q (w 0x24e208fc3170761 0x1b448643178d76 0xcfc3a9842a8763 0xc2419f442b8606) (w 0x289c1e1842a8613 0x10ae0fd81f506b6 0x13761278a9d113d 0x11fe498847f1045)) (q (w 0x7243f789771276 0x2ca443d879710c2 0x14424687610e56 0xd6c18186b902ca) (w 0x84c4998227049e 0x16e449d41c989ba 0x1aec4e9893889bb 0xc3c1d2832c89e3))) (q (q (w 0x86010866a874b 0x18e24280630e41 0xe6401a80b300e5 0x2ec18e816b037e) (w 0x141645a8b7480e7 0x42e45a810b08ed 0x23a2287c70912bd 0x21641f9451d8e0a)) (q (w 0xc0c1ae833e8a3f 0x248c57689468a4f 0x1a2c195453191e6 0x1506044889a8a7b) (w 0x16fa2adc9ef02dd 0x103e20786390c1e 0x23721d9c3b31131 0x1c240a1456393a6)))) (q (q (q (w 0x12e401e41439272 0x540f78178807b 0x210c35288ad04ae 0x24c41098933007a) (w 0x1b542f284f111ba 0x2a7449c814311e2 0x1a24281403d9272 0x7be42189388287)) (q (w 0x13341a3852f08fd 0x7bc45682131266 0x1c3c49742579272 0x7415f447f807a) (w 0xafe18189770bae 0xeb225cc03d0a21 0x274c46e8257077e 0x11fc47884b91276))) (q (q (w 0xbd41f742579272 0x43e087835f061e 0xefc3b0872b068d 0xe8403783e904c6) (w 0xb6417f82f5105a 0x1fe21d0c2270be2 0x43c00f83a11422 0x24cc02888e511ba)) (q (w 0x22b401e892f0426 0x24e423f88f103de 0x1aec01ec25710c2 0x7be0088938821f) (w 0x95e48282951031 0xe8642d839d11d1 0xb1a08fc60f023d 0x26a42368495095e))))))) (q (q (q (q (q (q (w 0x13dc34984110c2e 0x95e12b8905052a 0x47a1d6c0110079 0x251208fc41904ae) (w 0x47c55842578e6e 0x13e42e08120823f 0x104428085090d26 0x321f4c60f023e)) (q (w 0xffc207807f104e 0x2d8c34984f70866 0x183c20885010a72 0x133c07b43e987d2) (w 0xffc280400d801a 0x3de20883e90956 0x3600684d90c81 0x106624b869307e1))) (q (q (w 0x1064208800d01ed 0x2372006c60f07d2 0x3207bc3410576 0xb1a006c4110346) (w 0x8a215dc4f909ee 0x15c02c42c7846e 0x87c1138a5480af 0x49c09780f880b3)) (q (w 0x49e003881a81f3 0x24e2097c22b03dd 0x7ba115c92b0eae 0x16e409743e98b72) (w 0x1dc0318770825f 0xaec28340638662 0x4a41e5830a8823 0x1bd220cc6b503b6)))) (q (q (q (w 0x1b241f444338692 0x11fe4db892087d3 0x6ba179c2f307d9 0x10bc0874097812e) (w 0x9e613c8240821f 0x90224ac2990651 0xba41f7420f841e 0x12e6188832a892f)) (q (w 0x27aa266c1e70f39 0x127a0a0c1410296 0x4408744f18c5e 0x221c24d4245848a) (w 0x142c1f281628937 0x1d2c0be849d021e 0x142c19a43e5950a 0xcd60be874b021e))) (q (q (w 0x2abc17f81c707d9 0x24a0e3c17d066a 0x71c0c183230e96 0xf8c0b141c787ca) (w 0x142c134825902c7 0xeec33542598756 0x43c285816284d3 0x9a413683ed07a2)) (q (w 0x1d2c0c1817d04b2 0x126c0e383ab021e 0x58e08f893c821f 0x248a087c10f0881) (w 0x70c0874183801a 0x1ee03d8240821f 0xfd2087c117021d 0x71e1818241003e))))) (q (q (q (q (w 0x226212cc44d0075 0x253c20383810722 0x210c3068241038e 0x96449684230a5a) (w 0x9444e986d511d2 0xf4109810f12aa 0xeb20e3c6c9139e 0x71e0e386c9139e)) (q (w 0x1da412e82df00c5 0x4d4034806f072a 0x1ed40e784070fd2 0x1ae418184230356) (w 0x18cc0fe82270bd2 0x71a00fc01f0382 0x1cac59b40638e0e 0x25dc061877b10fe))) (q (q (w 0xe1c07a84d70f9e 0x107428189fb0346 0xec22681ed0496 0xf4421824106b2) (w 0x1b4434486c9139e 0xc0c36a8aa70c1a 0x43c10989d311c6 0x30c383893e8187)) (q (w 0x1152061c1c70426 0xd5a09ac6d10d12 0x101c49e41ab92ea 0x92c1a941cf91be) (w 0x18c08781cf03da 0x210c120844d13a6 0x1b5430686d10d12 0x1b244e7803d0846)))) (q (q (q (w 0x7a031c03b0186 0xe741d0886510d2 0x90401e860d00c6 0x210c09a89cf0daa) (w 0x1b2408783e113a6 0x30c01d81c70dce 0xee08884c6803f 0x602031c50d0f4d)) (q (w 0x2d41fe80c38296 0x2d40618b82826b 0x1bc437082f4816b 0x266449e41c78cd2) (w 0x1dec29f89f70306 0x1aa407f81bd0bc2 0x24f212cc8df0606 0x217412080150306))) (q (q (w 0x237c1ae869f1246 0x73a134c2591096 0x111c17e82410b5a 0x9644258269089a) (w 0xe8c17a82990722 0xb3c32383b510c6 0xd24328893f0ca6 0x60c4da41cf883e)) (q (w 0x194449f81cf0bda 0x56c1a541838692 0x2aa44f2871482b7 0x180c3498547052a) (w 0x15fc2be8714839f 0x1a74006893c84b3 0x1d4401785d084d3 0x1bca017c43909ea)))))) (q (q (q (q (q (w 0x9ac0bf426d96ce 0x1e0c1768a330db6 0x9ae109893282ff 0x160a14ac4e306fd) (w 0x12b43e542cf969e 0x139c33342fd96ca 0xcd65ae82f68647 0x1fda1a9c0110f89)) (q (w 0xd5e3db8b870e16 0xd5c44789cf06a5 0x1edc23b848308fa 0xd5e30e824086a7) (w 0x20821bfc8110481 0x15e412c43818e16 0xe1e35a875284b3 0x36a1cac6af1251))) (q (q (w 0x11d42a440db89ce 0xe8e1ac8b8c8743 0x149a053c4df014d 0x17dc15843ad8d5e) (w 0xeee1b2848c8563 0x14a1f2c53f08e1 0xdbc53c40538ca2 0x3a607580e887fb)) (q (w 0x82055c3590155 0x108c031402186be 0x3ae35c812c80c7 0x52096c3d90321) (w 0x1a8404c40158bd6 0x6461b4839e8133 0xafa137c36f04dd 0xdbc07c42bf86b2)))) (q (q (q (w 0x1e61ac807881f3 0x90206fc6b101bd 0xbbc120439f8c36 0xbc6178824085df) (w 0x902104c2090481 0xbec12042e185c2 0xf6630f824085f7 0x902203c6110481)) (q (w 0x182c12044398c0a 0xb9617282408883 0x902046c08d0481 0x21c120408f811e) (w 0x20e0418240810f 0x90203fc07f0481 0x8e41204235846a 0x8f611e82408473))) (q (q (w 0x902105c20b0481 0x22c12042118422 0x8ee11d82408117 0x902138c2710481) (w 0x9cc120427784ee 0x936127824c8483 0x24a10dc24f0435 0x93c04a4093849e)) (q (w 0x93e3828352812b 0x9ce47a811f11dd 0x1b52223c3cb0729 0x93c4f58455873e) (w 0x93c36a89ea88e3 0xffc1fd83d688ef 0x1f3c00a891487af 0x18343d786a10426))))) (q (q (q (q (w 0xdac1a9839708ee 0x7c3d9847107ae 0xfb2127c24f13d6 0x283c17d436b85f6) (w 0xa94138439785b2 0x191c10f86630fb6 0x1ec41248454854b 0x1f3c12787f3136e)) (q (w 0x235c4f589150426 0xaac33243d793d6 0xfee1ea862c8557 0x295a1ffc57b0949) (w 0x19bc09889cd0796 0x12042ca81e888e3 0x230c07e801d05b6 0x1d1c3b48a3b02e2))) (q (q (w 0x2c4c365880d1016 0x44c11881f70bf2 0x18421183c10796 0x144c5a888950cde) (w 0x14540a2813b0a9e 0x1d643d6875d06d2 0x1584198807708e6 0x1cac29f86ad0262)) (q (w 0x1a0437f833c803b 0x1cac356813106d2 0x2db40c9401d803a 0x21b407a80d5075e) (w 0x20d4036803f02e2 0x136c27382bb0396 0x23fc4a3859d09a2 0x1861b4853f110a)))) (q (q (q (w 0xdcc1bc800b11fd 0x15c40af806081ab 0x257c06a85370aba 0x51649d813104a2) (w 0x1ab439e87451471 0x15d41d081ca82bf 0x1c2c44280610af6 0x1244238870d0452)) (q (w 0x35429b86ad0d96 0x7a649d824912aa 0x22144a383ff00c1 0x74244838100c3) (w 0x14541e583c10842 0x200c4b48b510a26 0x1ab4364895b03d2 0x24ec29b80d502be))) (q (q (w 0xe2c5628802803b 0x14dc0af86ad0f96 0x200c211851883d3 0x1c7c00587cb03d2) (w 0x24ec29b86ad003a 0xe2c3af401d81aa 0xc7a022c0450846 0x5e0808171002e)) (q (w 0x1c844ad83c30ee1 0x2034396869f002e 0x14dc06a86ad165a 0x24b2080c91d1276) (w 0x1144a781e9801a 0x24ec48e81f50406 0x11408081e2808b 0x144c341869f12fa)))))))) (q (q (q (q (q (q (q (w 0x1ab4596880312d2 0x24ec29b80d502be 0x253c5ac892c8203 0x8bc11981fd0846) (w 0x145427585130202 0x1a0c48e87190eb6 0x200c4b4897d002e 0x2cb4406872d0d3e)) (q (w 0x14dc06a815f0d5a 0x16ba080c0f51276 0x344a7891f091e 0x256c2118427125a) (w 0x3840f441f79276 0x224c133828f129e 0x7dc3af823306fa 0x1da43c7895b0636))) (q (q (w 0x19f4289880512ca 0x1d6c38d851509da 0x5c341891d0e32 0x1a7c401896912fa) (w 0x1ab4596880d0e5a 0x24ec29b80d502be 0xdf4129803881c3 0x4043b881710bc2)) (q (w 0x1e3c4ad80e1008a 0x1c643ad87210a26 0x25f400b8683123a 0x1cb434f880312d2) (w 0x57c3568b2d101a 0xe649d853701aa 0x11648588bd08bd 0x9dc070c2fb1459)))) (q (q (q (w 0x1cbc2fa807f047a 0x91c4dd4101929e 0x34080415f8476 0xbc410582408203) (w 0x15c36d8a2c83d3 0x28340f4828b0626 0x17e436285a7009a 0x24b4485845f008a)) (q (w 0xd4202bc15f0202 0x28340f4828b0626 0x902080c6c50b4e 0x40456d821101c2) (w 0x171c32c827081c3 0x40656d8025004e 0xbec243820b04e1 0x7a631d881c82bf))) (q (q (w 0x384080815f0e3d 0x169c2ed84b7088a 0x117c02285f90d8a 0x1c7a022c92d1216) (w 0x116022844d041a 0x28c177808301b9 0xa5404680dc8147 0xf5438f40e1925a)) (q (w 0x77c17988fe8203 0x14fc34f80ff0e52 0x257c49d86ad01aa 0x14f41e9415f907a) (w 0x4040af80d30412 0x1ee41a9847b10da 0xa0406c80a30172 0x28e41e895f01c2))))) (q (q (q (q (w 0x3860cb85750399 0x1ca40ef83ed11fd 0x3cc15980f50d3e 0x384051828b032a) (w 0x13e423d810110da 0x20c3dc87b7062a 0x257c29b86ad01aa 0x2e405e893b107a)) (q (w 0x20e06e805b01b2 0x127c402862f1111 0x103407a8b2d129e 0x25407982b31562) (w 0x1c0a784f9032a 0xc4c41e895f02ca 0x222431c894e800f 0x1ab407f87cb100a))) (q (q (w 0x19ac51640a38c5e 0x6c41c7886d0146 0x1672051c83d12be 0x24b44f980a3038a) (w 0x2140138023014a 0x1ab406a800706a6 0x24ec41e895f0a6e 0xa2c18989590172)) (q (w 0x1b8c2a84007817a 0xaec0e585750332 0x2fc05e828b000e 0xaec15480a4800f) (w 0x28e1868449065a 0xc14111803701d9 0xff40fe8681060e 0x17141c8894f05ba)))) (q (q (q (w 0x24ec48e895b055a 0x190c2084037851a 0x265c43681a1129e 0x1cb44b480370c5e) (w 0x203440288030ed2 0x24b444880a30f96 0x21401280270046 0x14dc35683310026)) (q (w 0x4e06e805b1276 0x103440284f10341 0x21b40e58b2d129e 0x40407083e31562) (w 0x2543db84f908f6 0x13c0b280130f72 0x1ab406e8083000e 0x24ec41e895f0a6e))) (q (q (w 0x1e06c80bf0172 0x23e2009c0570089 0x1492013c95700a2 0x240c40789530aca) (w 0xd4a01bc00d129a 0x11a407280230092 0xdc2eb84031512 0x2d5a011c1fd12be)) (q (w 0x7c47b40378dbe 0xa2a022c213109e 0x11ba02bc2f105ca 0x12f2041c08f06ae) (w 0x24ac49c80cf0846 0x140c59a8504810b 0x105c2e3409589ea 0x101c33440a38c72)))))) (q (q (q (q (q (w 0x29626d863905f6 0x11e06e804701b1 0x2b4205cc11b1401 0x5245c24087810e) (w 0x2c9a05fcaad0302 0x7545c240d5827e 0x1ec5c240dd817e 0x1a430340e1817e)) (q (w 0x63ae81330002 0x1a642a81ab11d1 0x56a072c07b0185 0x5dc5c040f38476) (w 0x237c42c8503026a 0x2e12080c4f5170e 0x111c46f4135820e 0x8e209fc123029a))) (q (q (w 0x285417683910746 0x191c0a4c1bb0bb2 0x1c34381822911e6 0x180c21b86c30d52) (w 0x10dc3618148829f 0x195c21941498c06 0x1c3447981490ca2 0x53c36c89470293)) (q (w 0x15741e589e9103e 0x24f446f87870f1e 0x10540a6813f0a42 0x197c23688a709f6) (w 0x6dc0cd8089099e 0x22630184370d86 0x264c4d681cf13b9 0x1b0c21b83f90112)))) (q (q (q (w 0x1f603e80c28113 0x8a438688cf11e5 0xdcc3f689768187 0x218a09fc78713d2) (w 0x7640b580ff16c6 0x1fc046815d105e 0x4fc1ab846f00b6 0x21f4253878d0e8a)) (q (w 0xc0c091884b06e6 0x2041ab415b91be 0x2e140cd87f5127e 0x237c0ad815102ae) (w 0x212c49e81230186 0x1e41e0809c8187 0x55e061874e813b 0x96438a84fb0e4d))) (q (q (w 0x21f40ab84d9099e 0x1b0c181813f094e 0x212c1b9809d127e 0x24fc21b893d0d3a) (w 0x24f41b9869d013a 0x104076409d9096 0x81c0b88307050e 0x1cb43a381fd12ee)) (q (w 0xff4038880512ca 0x1fda020c80d0ed2 0x1c52076c43b0956 0xfa4128413f899e) (w 0x56e126834c82af 0x5764e78535125d 0xd5a0afc8f300a2 0x5de3348665143e))))) (q (q (q (q (w 0x251447980650451 0x5443fb415f82be 0x164a0a8c9b30a46 0x110c18889c30a9a) (w 0x5443fb80ed0862 0x277a076c43b1366 0x1b644a3803707e6 0x1e3c4f4881f029e)) (q (w 0x49c1e584a70f0e 0x3449e816511be 0x23cc2268051128a 0x21f4254855d1206) (w 0x49c4678838824f 0x136426782590e2a 0x240c21b84a90186 0x1444a2800d02ca))) (q (q (w 0x30e0af88f3089a 0x1444a288cf0451 0x1d040b54127889a 0x3fc0ee8123162a) (w 0x19a443189a50c5e 0x1fdc4178b630cce 0x100c02d807f011a 0x133c233846f0fea)) (q (w 0x24f435287150ba2 0x27417d835706e6 0x49c46f875102ca 0x30c49f800d136a) (w 0x23cc2268051128a 0x1ce458a407f82be 0x1bbc379862f0722 0x1a940d186df0806)))) (q (q (q (w 0x237c03f8229011b 0x30c49f89b5024e 0x34028893d128a 0x13d4226815f11e6) (w 0x2041ec86d480ff 0x184c49e409d8262 0x57c36088df013a 0x14dc4a28213127e)) (q (w 0x2512061c07f125e 0x1352093c537157a 0x30c093893d013a 0x14dc4a28213127e) (w 0x1fe0af807f125e 0x248c29f815d1289 0x15fc460407f80fe 0x60204ec4f50afa))) (q (q (w 0x23c0c0407b80f6 0x25d45c085028187 0x49e03f884b09ea 0x1fc4258b8113bd) (w 0xa5c03782de829f 0x5e40e0876304c2 0x54611381fd002a 0x274291825b03a1)) (q (w 0xefc1e18151127a 0x1a7c4a08387068e 0x43c09388df06ba 0xb449f85ed0296) (w 0x251449184f5029e 0x212c479887d003e 0x26545b4415180fe 0x8a404e863702bb))))))) (q (q (q (q (q (q (w 0x1d943f282bf127a 0x1e1c3c589e912ca 0x237c43e807b02a2 0x24fc0a5810f024e) (w 0x251427a814f005a 0x23cc03f884b003e 0x52e27a815c813b 0x52c2c184bb0b15)) (q (w 0x1ff40a5c6370142 0x1f9415f893d0452 0x1e2c4f489650eca 0xf2c07283470f0e) (w 0xb449f809d036e 0x49c46f84f5029e 0x212c00f8945021e 0x1f404ec8f300fe))) (q (q (w 0x197a03ec07f1096 0x2e143fa814710ee 0x10dc361860310fa 0x2514087808907f2) (w 0x23cc03f884b003e 0x21f2044c07d013a 0x1504425414f82f6 0x2d20a8c09d00fe)) (q (w 0x1c144a382bd011e 0x237c1e5811f127a 0x7c4a2810f024e 0x22449f809d11e6) (w 0x1fdc4c984fd101e 0x1fc425807d02a2 0x24f42018464823f 0x2794207846700b6)))) (q (q (q (w 0x21f4061825909b2 0x148c25f8687023e 0x1a7c0a889930fee 0x43c09388df06ba) (w 0x1fc425801f128a 0x24fc03e809d11e6 0x6c4a1411f8112 0xf2c1a387d70f16)) (q (w 0x98402d8b81029e 0x89c49e81fd0ec6 0xd742f283570c1e 0x2514087812711be) (w 0x23cc03f884b003e 0x22449f807d013a 0x54626683468037 0x87c19d81e703e1))) (q (q (w 0x16940a882fb04ee 0x43c181835d0bce 0x49c46f86a902c6 0x1fc425801f128a) (w 0x22449f809d11e6 0x57600d811f083e 0x169411489a71279 0x11842f781510b46)) (q (w 0x49c46f815d011e 0x212c00f8945021e 0x24fc04e88f300fe 0x6c08f841f0112) (w 0x2840c1866282bb 0x47c11481090c6e 0x251404e81270036 0x23cc03f884b003e))))) (q (q (q (q (w 0x98402d814e8037 0x24f40fe87631702 0x30c2f782270036 0x5741e5887d028e) (w 0x27403e8089127e 0x43c09388df06ba 0x1fc425801f128a 0x7c4a282c711e6)) (q (w 0x6e479807f1096 0x1f638a85d10439 0x2fa03fc70d0035 0x45c0a1408995a2) (w 0xa144a2409d8da2 0x6c1f0832100fe 0x1fe27a86768037 0x1a641a782cb0499))) (q (q (w 0x99205fc31502a6 0x23ca061c275003e 0x4261b1835d021e 0x30c4a2850b058d) (w 0x8f421c82768187 0x49e0088228823f 0xd242548259059d 0x26d42c886510452)) (q (w 0x23cc09386bb001a 0x179433484990cce 0x1c3447982fb0e1a 0x24f410a8228824f) (w 0x23cc2f785f5127e 0x10dc23341438e1a 0x8a411b8637136a 0x50c17d8669024e)))) (q (q (q (w 0x49e2f2870d11e6 0x195c32883490de1 0x5244d183948287 0x2c0421283cb127a) (w 0x1c9c091825910fa 0x8dc27d86df135a 0x237c26784d90e2a 0x26d20a3c229119e)) (q (w 0x8a436f81471602 0x49c26784d90e2a 0x50a093c70d11e6 0x124c33187150dbe) (w 0x8dc10a863705ce 0x24fc49e85a70452 0x17e42f685f305f6 0x23cc2f281271246))) (q (q (w 0x271c49e41278e1a 0x3d424a41438d3a 0xb1443181d30322 0x20343c7833d0602) (w 0x1abc1b4801b0d96 0xa641e581430252 0xbd40bb893e828f 0x1bc40e386e10c06)) (q (w 0x1b9c1f0844d0a62 0x136409f41498532 0xa6437881490dbe 0x18f412c80ec827f) (w 0x1b2c40189f7027e 0x1abc11b801b04d2 0x3b60a3887d06d2 0x3d424a86910849)))))) (q (q (q (q (q (w 0x20bc03681dd0e52 0xa6431f83d1016e 0x6c35782c510c6 0x12bc3e6413f86d2) (w 0xa6409f86f48293 0x51c43e82990286 0x1f2076c0ed1246 0xd5c254893f011a)) (q (w 0xec4486892300b6 0x9644bb80b7105e 0x18fc31e893d07a2 0x6f41c886f50c6e) (w 0x13d455c886301fe 0x1d1c39684a710fa 0x278c181880d0f1e 0x49c00d836901da))) (q (q (w 0x237a03ec165046e 0x40203ec07d119e 0x212a046c2370662 0xb7a076c07d053a) (w 0x12140b0826100ba 0xe641c9836d01f6 0xe8c0fe897704ba 0xc0c39680bb0ed2)) (q (w 0x17417d83ee80bb 0x271c49e80ed10c6 0x237c08488a1101a 0x250448486a9011a) (w 0x43c1f081270036 0x6f202ec07d1096 0x2284406872d0fda 0xe4408782370036)))) (q (q (q (w 0x212c02e82370202 0x414114812700fa 0x23c4c180b480bb 0xac0da407d89ea) (w 0x2d6258852a811b 0x283205dc1230ab5 0x172076c4390472 0x188402b405d8e16)) (q (w 0xdea02bc6610cca 0x26fc27a8aa316ee 0x4435d87a51522 0x40638f80fb80ba) (w 0x23a444286ab05f9 0x23a2082c95510aa 0xe2084c9550492 0xae440189690276))) (q (q (w 0x1e3c09883ad138a 0xe629988a1101a 0x49e07d870508bd 0x17209dc0fb03c9) (w 0x3ec578413f8b36 0x51e0f6800e8287 0x4020a7c5770ae6 0x1c14082415386d6)) (q (w 0x416093813b01f6 0x134c35d89c50a39 0x2cb4406878f020a 0x3ec02e81430a7e) (w 0xefc09386a90276 0x1cb4313817c820b 0x22840f1880d0246 0x14720aec69f06ba))))) (q (q (q (q (w 0x1bf4171415f81f6 0x27dc3828955068e 0x2034401878f12d2 0x4ec07d85331142) (w 0x53c35d4161824e 0x57c02e815302c2 0x5720b1c13f0aba 0x58417d83ef0722)) (q (w 0x4140a786bb0a66 0x4fc2ae8163077e 0x49c09d810100ba 0x1fec442410582be) (w 0x1aec1dc84d310da 0x1744aa8109044e 0x57c1b4853f01f6 0x43c0a1813b00e2))) (q (q (w 0x4fe3828101020a 0x74c0778a9502dd 0xee4442886d0252 0x3ec005849d09ea) (w 0x50c1b4813b0a7e 0x54c1df8101021e 0x57c082813f0e0a 0xc4c0ad40ef824e)) (q (w 0xbec17a80050496 0x1606a83ed01ba 0x38606a808701c1 0x48c09b8a811029) (w 0x27dc17185130c96 0x2034401872d12d2 0x2214070804f120e 0x1436d83d5051a)))) (q (q (q (w 0xe441ba85330846 0x1a444e855d0d76 0x17442a88e50b36 0x49c354813b0202) (w 0x247434f80ef0662 0x1a607d895512b6 0xaa4153844f00ad 0xf3c36d83d5080e)) (q (w 0x139c45b83ed05a6 0x239443683b1106a 0x2b3c0a3405785f6 0x7ec20541059546) (w 0x1ddc06688c3141e 0x11cc3d6846301f2 0x146c1f2848b0946 0x41435d842301a2))) (q (q (w 0x27dc51d805700e2 0x202c3a3876912d2 0xdcc596880d1006 0x256c4aa80690a7e) (w 0x1742c486c9123a 0x1aa409d810101f6 0x15e38280ef024e 0x40402b81c301dd)) (q (w 0xcd401d83bc80af 0xe0c16984d1001e 0xbec1f780e107da 0x3ec0f680570872) (w 0x3a034c05d0202 0x29da066cb5d0af6 0x2b44189805b10e2 0xfb406e82d905ea))))))))) (q (q (q (q (q (q (q (q (w 0x16ba068c0d5009e 0xb74202867f0c6a 0x20744a781fd1002 0x1b6c14682a90542) (w 0x1fac44e839101a2 0x221410c800111d2 0x1cb44b28969019a 0x203440288030ed2)) (q (w 0x1a402785f9120e 0x7b42ae86bb0a66 0x3ec354859b020a 0x1a7c02b85c90276) (w 0x1c1402e81010286 0x16240a280388003 0x4ec08083e100ba 0xe600086bb01f6))) (q (q (w 0x231c32882390b01 0x3140cf886d083e 0x41b9813b0a7e 0xbec02b843901f6) (w 0x14c4d740698202 0x169c21c86510472 0x1e043a28060818b 0x231c43680ff037a)) (q (w 0xfac1c88069018a 0x4ec02b83e10b12 0x435d813105f6 0x41401c890b014a) (w 0x186080805d01f6 0x76432383231069 0x114433c81730e06 0x4c40cf8571139a)))) (q (q (q (w 0x207c3c687c10e8a 0x7a2034c9c50f1e 0x1a444283d10416 0xe44858061077e) (w 0x14fc02e81050d76 0x1aa400083730276 0xbec02b843901f6 0x74c39440618202)) (q (w 0x21b452480ff110a 0x2394138801300b6 0x184474823d023e 0x15c080843905f6) (w 0xdcc09d853f0d3e 0x4e07d86a90002 0x4043df88e510d9 0x41401c88e90d76))) (q (q (w 0x4c2fc805d0002 0x22030c0fb0276 0x1a4c5c283550236 0x31c060868d0d2a) (w 0x194412182d70bc6 0xf54362847b118e 0x28c53384fe8013 0x139c00385fb0b4e)) (q (w 0xc6441a894f03e6 0x3fc1d885290082 0xfac1c8800910da 0x1d1c082895b123a) (w 0x23a41ea880d0e5a 0x207432c85da800f 0x7cc10f85fb0b4e 0xe5c4618263129e))))) (q (q (q (q (w 0x184442800705b2 0xe43b488e90d8a 0x1c44838105101a 0x17435480130bf2) (w 0x14fc02b810101f6 0x1c1400083730276 0x3b42d387da8003 0xf141f7866b0ca2)) (q (w 0x1b0c003c2fb0872 0x40402b80fb0016 0x13413b40138002 0x194411c8a830b02) (w 0x1c33582d30d0e 0xbec21c83ed07de 0x4e3828012800f 0x1aec09881450039))) (q (q (w 0x17e402e83e10b12 0x43c0a1813b0026 0x41407d81010002 0x402e81c302be) (w 0x4741d240018202 0x638280008027 0x600089bf00b9 0x7642580c3125d)) (q (w 0xe608c87e30659 0x10646a810f107d 0x174a026c3030735 0x45412740578252) (w 0x1a6442c8b8480bb 0x23c464406189ea 0x42c1f9406986ae 0x11b402a808b0a06)))) (q (q (q (w 0x103427a84371206 0x194c249800e80ab 0x22e33486630d1a 0x2ce2047c3e11679) (w 0x1d4442c8a8f005e 0x41c01683d68183 0x16a4074402d89ea 0xe343a88385001e)) (q (w 0xfcc259812100fe 0x15fc4f6407f89ea 0x31608289448187 0x3a063c9cf0e1e) (w 0x34643787a51546 0x22a06ac51f0a05 0xeea045cb010c6e 0x1dfc39587650856))) (q (q (w 0x37611386b10ef6 0x1a940e089910029 0x23f41da89c681d3 0x12bc58389d681df) (w 0x1f7433387470962 0x3e62e489370c42 0x3e44a98b791689 0x220c44781db0ca6)) (q (w 0xbb455c81eb05ea 0x285401b86c709ea 0x1b845aa862f076a 0x253404a892b16ae) (w 0x3bc4a686a503fa 0xde06388fd128a 0x22c40a480b503ad 0xc9436f841b16ee)))))) (q (q (q (q (q (w 0x271c31b80a11602 0x1cfc4f486c709ea 0x24ac50e807102ea 0x2d606388fd001a) (w 0x287403885f708a5 0x104c03f40f99256 0x1fe4ef850110b2 0x3fc05a894d01f2)) (q (w 0x1b1c01b886b03c2 0x95427a8853128a 0x5242954037939e 0x106c5bb80c31532) (w 0x2c0419289950dbe 0x27a427a86370142 0x5d444180a18e7e 0x24ac50e80710832))) (q (q (w 0x2d607f81e1001a 0x3a44a980d51205 0x3fc05a894d01f2 0x239c53e886b03c2) (w 0x31c47e8945006e 0x273c12a84f510a6 0x1b1c27a807e806f 0x2d61708b3280ff)) (q (w 0x1a145aa83b502fd 0xa061cb570d22 0x6fc0b984f3006a 0x150c2c780e3002e) (w 0x1db44f487450eaa 0x16943c3878d033a 0x76c25381290796 0x3b444189530ad2)))) (q (q (q (w 0x285448c82ed1572 0x2d5c36b8685076a 0x239c35a83030d4a 0x142c077894d0186) (w 0x239a001c0c711fa 0x1a44001835b02fe 0xed45aa8b570d0a 0xe4a280c711fa)) (q (w 0x2c0420386df0115 0x23f400bc2ed05f6 0x13d40604035818e 0x27a40d2831c8117) (w 0x4a41e58787033a 0x3fc18186b5094e 0x1dac4f483f68183 0x223c48684a10e7e))) (q (q (w 0x1b7c31e8833076e 0x255c37986f5016e 0xbb415780ff1232 0x2a3a061c78307a2) (w 0x2f417581d109be 0x5d4419805b01ab 0x1e0409187450762 0x30c1c8831d0ab6)) (q (w 0x22c1e8892b143a 0xbb43c180ff03c2 0x220c2b480c08187 0x155c47e83030186) (w 0x30606381e10aa6 0xd341a583010175 0x2d411a8a1d0722 0x239c363807f0db6))))) (q (q (q (q (w 0x3fc4a281e10182 0x2534352800310d6 0x1e0c4298037006a 0x31c4e788fd05da) (w 0x8d407980608007 0xc1ad88e70db6 0x23f401b878305da 0x1cdc4e78853018e)) (q (w 0xeda001c9cf128a 0xa01ac05b014e 0x39409a4003820a 0xde27a850310b2) (w 0x5041c640618006 0x1b7c42c850116ee 0x18dc58089950d1e 0x17ac05588e6814f))) (q (q (w 0x100c4a989750b4a 0x3d4083802d07ae 0x13d428188590a02 0xdc053894d0006) (w 0x21aa053c00312be 0x29c2ac80ab8baa 0x166a053c003128a 0x239c00a894d1342)) (q (w 0x45401689530356 0xe74030804f0d46 0xc5c3895f137e 0x2ac27a8503014e) (w 0x152001c9cf0006 0x12a42208a8f0afa 0xd2404b89f880ab 0x132441980b70722)))) (q (q (q (w 0x1d343e885970982 0xc2c39f87470dfe 0x220c1ad81e102de 0xfda030c0ff0832) (w 0x27a439589f701be 0xc0c39f873d0e86 0x2dc06a8348812f 0xec40ba883300b6)) (q (w 0x48c0928721012e 0x24644ab800300c2 0x3fc20c88830d72 0xc0c0f0835b01d6) (w 0xc0c49582f90bd2 0x5c4a686a506b6 0x3fc20c88830766 0x220c045886b03c2))) (q (q (w 0x1cdc43580ff0832 0x1d540c38072802f 0x1e340ce89e90e8a 0x129c2b483cb0f0e) (w 0xd6c18180ff03c2 0x22c44181290d4a 0x344a6891912ae 0x287429d873700c3)) (q (w 0x5e43586b9002e 0x5c47388cf0e6d 0x5e429894512a6 0x199c16b80bd09d1) (w 0x8e43288075151a 0xbec1d982ed0872 0x18200bc01700aa 0x1ad420c8a1d0a76))))))) (q (q (q (q (q (q (w 0x5c44188cf11ce 0x214c43580ff128a 0x2ae400bc9450e6e 0x9b459083a880ab) (w 0x220a030ca1d06ae 0x1843f680550832 0x251417d8017076a 0xbec1da818910a6)) (q (w 0x251459e8257002e 0x2a3c0178522802f 0x106413e88830246 0x344a680ff0606) (w 0x1e44a9402f8ea2 0x2a4c54788e70952 0x1d44006894d0d4a 0x18603f88e680ab))) (q (q (w 0x182039c8530252 0x13942af89530102 0x5ac02d806b1066 0xba42c8895280d7) (w 0x239c1d480e904da 0x253447e8095076a 0x23420e4075801a 0x7ac1da89c71512)) (q (w 0x1c4050817480f3 0x87c0ac88e680ff 0x9bc1fe83010606 0x1d0c3b2807f129a) (w 0x27a03fc07102ea 0x6b40d781fb0316 0x27a4294874d074e 0x22e07f81750e7e)))) (q (q (q (w 0x6841588779141d 0xe4c4e3894d0bee 0x130c264808b0722 0x220c2b48597098a) (w 0x24644ab800300fe 0x1f443a187650e7e 0x78403881750e8e 0x24ac39b86e701fe)) (q (w 0x214c01780608007 0xc4358017128a 0x5c12a886b11fa 0x251439b8853128a) (w 0x254a001c945011e 0xe3401187d50336 0x9b43638431099e 0xc64253839111ce))) (q (q (w 0x1cf44f489650e56 0x7f435284f50e7e 0x1ac373800d129a 0x95402a888300e6) (w 0x21ac07f81e1002e 0xc50e800d129a 0x1cdc47e8853128a 0xe4a2808f128a)) (q (w 0x3d44a681db01f1 0x2ae403c89c71106 0x9544a28853076a 0x1cdc47e8003002e) (w 0x8e4a2808f128a 0x9544a280750e6d 0x23c0118003002e 0x1772001c105128a))))) (q (q (q (q (w 0xaa402380d90196 0xfb41ea86db054e 0x34200bc4e7116e 0x216401640239342) (w 0xdc001402d8a06 0x140420b894c805f 0x1f644c0403781d2 0x14bc4a6814b0c6e)) (q (w 0x195444183cb068e 0xbc0dc8037111e 0x239c47e886b0ffa 0x1cdc00184f512a6) (w 0x13d4016402f928a 0xa016c02f0006 0x1e0c12b402f8356 0xc0a6802f090e))) (q (q (w 0x23c08288fd005a 0xc03e802d818a 0x34074894c805f 0x254c0dc88e7005a) (w 0x344a64037805e 0x257c1ce86a3002a 0x21ac47381b9006e 0x560178953005a)) (q (w 0x25d438b80bf13d5 0xb400a86c7029a 0x27aa00ac02f0006 0xfe41e384f51306) (w 0x56001802d002a 0x273c00a85d50005 0xc41089388007 0xedc0ee816c802b)))) (q (q (q (w 0x25e449c402d9066 0xcba01bc003005f 0x1a04100404781fe 0xc0f740558e7a) (w 0x11ac4b987c680c3 0x5c439f873d13d2 0x13445a1406b86b6 0x1541a1407388ea)) (q (w 0x24ac49c83b7005a 0x15607f8003019e 0x15403ac2ff002d 0x2394435405590a6) (w 0x15647383fb00aa 0x1bf437f85cb066d 0xe743f7845d0ef6 0xd6c18186a301fe))) (q (q (w 0xd43f08aae80f3 0x3c448d4035876e 0x1f0c2d285e90f1e 0x1574052822b129a) (w 0x108c067859d1686 0x214c1248381128a 0x1f600189391256 0x27cc273802b075d)) (q (w 0x1f8444781930d9e 0x1ac07a807d09b6 0x1e44358073006a 0x214c067824905f6) (w 0xe044a2892b0846 0x251402a80031272 0x1844af88fd0702 0xae001893912a6)))))) (q (q (q (q (q (w 0x1dec03386ff1589 0xe743f7834308ba 0x1561ad83030d46 0x19444e283bf118d) (w 0x87c39e85810e56 0x1ac1848171083e 0x10e402a886b006a 0x1724067892b05f6)) (q (w 0x205c49c801112be 0x239c1ad83030006 0x1e5c435403590a6 0x24ac038834300ab) (w 0xd6c1818003019e 0x152030c85311ce 0x18401a885301fe 0xc49c801112be))) (q (q (w 0x207412f85d8806b 0x253420f85fb0b4e 0x7cc0fe85170aba 0x1fbc4d5868112fa) (w 0x24e4008895f10a6 0x25a439f89e90006 0x2e409640558e7a 0xbfc17a821700e6)) (q (w 0x2636280030012 0x21ac07f805502e1 0x1acc1b580710012 0xd41ea86c507f6) (w 0x24e40158015128a 0xc067892b11fa 0x27dc216402b90a6 0x1cf433f81fb03ea)))) (q (q (q (w 0x7741d880b1074e 0xe7407f85f100e2 0x15650c8832806b 0x255c48c886b006a) (w 0x2e1c4af8853019e 0x24e44a98423056e 0x293a01ac92b0006 0x7b43f0406190de)) (q (w 0xd601a807300c2 0x17ec0e880a30fc1 0x5541ed894d0192 0xe9c18081f303fa) (w 0x3fc41981dd0162 0x288c50c839d10a6 0x1c401a800910d6 0x2e1c1fd895f06d6))) (q (q (w 0x33c4958015128a 0x4c447383d50246 0xc49c88530056 0x26fc4a2400991fa) (w 0x26004802b802a 0x67a01ac39d008d 0x24e41ad892b0846 0x214c00488830006)) (q (w 0xb413f873c808f 0x239400b886b01fe 0x4ac4a9804711ce 0xc49c80091106) (w 0x24ac00a894510a6 0x632016c8fd05f6 0x1fc4326827b0582 0x1a0c38181330e92))))) (q (q (q (q (w 0x1f0440f838b111a 0x1e343c7873d0eaa 0xf2c253842116a2 0x4ac1ad819f006a) (w 0x231201ac5710db2 0x9c401280910092 0x1b1411e811f002e 0x10e4359803511ce)) (q (w 0x24e417d802d0b92 0x2444188530006 0x544a28b8712be 0xd200bc92b11fa) (w 0x220c47388170492 0x214c00189390012 0x544a28b8712be 0x17a012c0171256))) (q (q (w 0x3fc0e9839d0ae2 0x24e400488830256 0x25145c3895f0006 0x214c00b8255002a) (w 0x9447288fc8013 0x26015800910d6 0x24e4004802b0569 0xda004c8530006)) (q (w 0x2600480178e12 0x1ec0be810700b9 0x1512012c087027a 0xbda016c56d0316) (w 0xfb41c183bd004a 0x2417d83ef170e 0xec47e8015128a 0x2200bc0170012)))) (q (q (q (w 0x15200bc01701c2 0x27a43aa804d0166 0x243c3c3878d0206 0x220c09c83cb130a) (w 0x1a8c1ce855d0fc2 0x2e1c0f6895f0b36 0xc49c89571232 0x544a28017009e)) (q (w 0x2e1c287402590d6 0x6cc447403791fa 0x9408881ed0c12 0x2400a894511ce) (w 0xee4bf88fc804b 0x262450b864b0e05 0x115c3d487a10e5a 0x3d401985010806))) (q (q (w 0x1c7428183bf0126 0x15742a38089000a 0x16842cd85870982 0x255c48c8b3f0c12) (w 0x1acc00a8945009e 0x17c400189390846 0x2400b883300de 0xdd44958953004a)) (q (w 0x1b6438488fd113a 0x444af86a3073a 0x21ac01280031272 0x1403a803a800b) (w 0x544a280031272 0x20741b84005804a 0x22a424382a10552 0x18242d0871d0576)))))))) (q (q (q (q (q (q (w 0x9444e808903da 0x1b9400a89450012 0xc49c801112be 0x239401b4005800a) (w 0x9400a8945000a 0xc1f440058056 0x7c47f4009800a 0xc0ab401590aa)) (q (w 0x16e41284017800a 0xae01e8848804b 0xce181835906cd 0x248447880dd0391) (w 0x84c00189351266 0xde1988077000a 0xcc021801f10e9 0x20da019c30307ea))) (q (q (w 0xdda01ec875003e 0x11540024043803e 0x12638484dc808f 0xc4db80370ac5) (w 0x140248047000a 0x1e2438140378006 0x136004829a8093 0x84c00183e90211)) (q (w 0x1c1c01b8047000a 0x20400688f480ab 0x23bc47b88d50262 0x14109805500a2) (w 0x166a02ac047006e 0x21fc02ec1ed019a 0x2a6c49f88e3006a 0x15400481090a6a)))) (q (q (q (w 0x11c0028213006e 0x1574260859e8013 0x14d41b7867308b6 0x237c21185f100e2) (w 0x17407b40358492 0x92446f8003006a 0x209201ac037008e 0x17443981d91432)) (q (w 0x92446f803500bf 0x15401b80470012 0x1444db88ee8013 0x92004c0050012) (w 0x14004870f0e12 0x962b886728013 0x2600289d30011 0x5201ac04d0009))) (q (q (w 0x24002870707d2 0xde38780158006 0xac022805d0065 0x13c00280030012) (w 0x1c2430a40338e12 0x1400b80330086 0x2401b801d008e 0x2414940338006)) (q (w 0x2bc139404d800a 0x13c0028051008a 0xdc00e804d0d46 0x5c38480030012) (w 0x5e0198037008e 0xcc00b89d3053d 0x17401e4017800a 0x54414481688067))))) (q (q (q (q (w 0x89c35b85710796 0x10c019804d8272 0x108c2f8801d009e 0x210402884550a5a) (w 0x11400b80030056 0x13200bc009000a 0xafc13984230be2 0x27a44b287650fca)) (q (w 0xf444587870f16 0xac30a805d044e 0x1400b801f008a 0x2400a801d009e) (w 0xdc01a80470006 0x161d0800e8007 0x332004c0110bbd 0xa00ac59b15ae))) (q (q (w 0x5e21780038002 0x27200fc0030489 0x12e45c240358006 0x9c413c804b01a6) (w 0x83c20382fb059a 0x1c3c12840378006 0x44e7895e807b 0x2cf401189448087)) (q (w 0x8e4fa80430002 0x8c0018299138d 0x401740238086 0xdc47f402f8046) (w 0x23fa01bc02f007a 0x14201ec02f007a 0xf4109898b0212 0x137400f8855006e)))) (q (q (q (w 0xbc1f48023005e 0x8e384801f8046 0x23f2017c00110a5 0x1201bc0230002) (w 0xba002c57b0aea 0xbe0018037021e 0xce419e82210c55 0x13b42aa802c806f)) (q (w 0xc44086832a805b 0x28f4138403d8006 0x101c17d82cd04f2 0x23f4001820f007a) (w 0x10e0008023007b 0x314023c707003d 0x3a025c0011272 0x2abc333854b0c9e))) (q (q (w 0x6d405682ff09ce 0x8c47e835f02ce 0x169c01485fb0b82 0xbc025824912a6) (w 0x1af4006892b0086 0x4740008047128a 0xbd4029400f8006 0x65c0cc89eb0516)) (q (w 0x17ec2e0888f0aa2 0xa41e880050b4e 0x1600186890d0a 0x20cc2738021016d) (w 0x15c458b80568043 0x107c02c40478796 0x39c37f86730506 0xc3c161404d8262)))))) (q (q (q (w 0xa2c15d888f000a 0x169c328864f0cd6 0x16001802907a2 0x77401f804d0e79) (w 0x9244a9813100e2 0x1c1c4a280050042 0xa4023888307a2 0x21ac2fd870911fa)) (q (w 0xad41248953001e 0x3449580710096 0x400f802f0086 0x1c1c4a281ed0006) (w 0xda002c001003e 0xcc403b876b0226 0xd941b0803c801b 0x16017800506d2))) (w 0x23f4007c0030385 0x1400088e70046 0x1cac2e74005953a 0x3f)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121),(1,53),(2,229),(3,9298199454627651813416),(4,139102583226464),(5,9298122889581065871412),(6,421969743245059792974715917573713610219542),(7,1581239),(8,2072663),(9,102815344336948),(10,15101141151),(11,1761433),(12,106115624050740),(13,15033172057),(14,123159664394264),(15,8376927353406708660906276501635094),(18,1785067467846450676199688771911688),(19,65977878904896),(21,117655797940248),(22,15385147557460805148701),(24,51509978423460749717120252819319996420),(25,1121520006568591384),(26,2039961),(28,846774597017706548),(29,136352327729239),(31,693273021061321328070676889617),(32,819690320177823768),(34,136896043286552),(35,217903743117086597846147473416),(36,11474424317880449089598),(39,15099961385),(40,16711688264),(46,1843359),(47,1013409975340638233),(49,31133566489232894025056287),(50,16980123700),(52,112713431982120),(59,1491011),(65,936859236700463144),(66,6937198167393267421107041014636569),(76,8458074321168365905515481684746257),(77,126035128835749417312296977),(84,138546787024920),(91,106115624304785),(107,1089588),(109,1013416028762390664),(123,963870386418819095),(130,1843415),(132,623991299749632836744430034969),(135,12953264180),(137,262470492037476332793527459884),(139,10268876852),(142,10537312308),(151,2072790),(194,1121506268646277172),(199,107599010100150317097787465),(258,881448370804924729788666847237),(265,2040039),(269,1026915284114505769),(287,125358687879268),(292,3800421132487614603289),(296,138555176222816),(299,138555109933176),(309,136903559790678),(314,123153624596567),(319,15237474523479363805209),(328,84628017435285879810891796),(338,76170886951889318751567911),(341,9298230995219213844621),(346,1117002664724062233),(349,14161658060),(356,1785005566613209172068741805162504),(362,860291444891828382),(379,105015575683230),(381,12953460776),(391,12550823988),(395,16644751446),(400,15033958525),(403,136902620020800),(404,103366039601204),(405,97867541938228),(406,846774597487591476),(412,11437260579666835849238),(416,819741999438700567),(418,138555177050177),(427,15638011944),(431,106115556941876),(447,16712122408),(448,16643792983),(452,103366039478324),(463,16712015912),(469,106115557072948),(475,9150485859658302169097),(482,12953428020),(486,14094114868),(494,8412661163497083871284),(497,1204276),(500,16980582614),(504,115462210887732),(512,106113543577652),(516,1459208065542299657),(532,846786653983331404975054176263),(542,1121523861571182644),(543,1022571721747150195846537592854),(549,72241878047169870420320452),(554,2039848),(569,15053020595190753755202),(572,135802303709236),(575,136903559659592),(587,12953551023),(590,12953313332),(602,16712122569),(613,2150158273491347520844867620093956),(622,136903559970902),(631,302092432050355293726123016211),(648,123159664631894),(706,13208364209366676987945),(750,1071986468787331217),(802,1135037413527748780),(804,31435871780660690543042582),(821,106115557081140),(825,1906764406486890619787100750528520),(826,812120101569158100485778120709),(882,136352327770232),(912,1823994134176776196),(913,1842008532686258180),(917,3383607),(930,3514649),(946,3481897),(950,126035018231867610875183154),(952,1819512527466643500),(953,1842030525603495980),(962,11437373172956122243091),(967,3547447),(975,262472003526792244406432153644),(979,13208332683068834390054),(992,3514711),(1054,138555177050236),(1088,9298230997419579539660),(1119,1139547607807819828),(1126,106114684666013),(1165,2231322579063310946033274303594518),(1167,107598678058758090038738980),(1202,3416421),(1213,19608019699756604890786126845876289553),(1215,136347495620673),(1216,16980476052),(1230,15101313225),(1240,14094541001),(1247,1843401),(1255,2040023),(1257,2039991),(1275,3383655),(1276,936844940431990924),(1298,93695551328666361425813529),(1307,138551351017569),(1311,122609909473438),(1327,1067478469435760772),(1333,14093426709),(1367,15101313169),(1390,13490135173),(1418,107598678076773038438522948),(1438,16644571233),(1448,1022566885453503855081363529753),(1464,255046176938117856474140295190),(1474,9798992004),(1475,2072801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2677564 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xcaa009c0030025 0xc19440218006 0xa600183aa8047 0x472017c0030659) (w 0xc18740378006 0x10e00183cc807b 0xf12025c0030cd5 0xc1ee404d8006)) (q (w 0x15600183e280a7 0xe2202bc00307e1 0xc21e40598006 0x19e00188be80c3) (w 0x62035c00308f1 0xc0c240198006 0x1ce00180a880df 0x2a032c00300c9))) (q (q (w 0xc08b400b8006 0x1e6001840080eb 0xd7a03dc00301ad 0xc24e407d8006) (w 0x206001810e80ff 0x102003c003000d 0xc01c40418006 0x24e4124892a8007)) (q (w 0x8e03e80228073 0x1be423806f1255 0x214a043c25112bd 0x9ac49c4089939e) (w 0x2cf400089448117 0x4c02c821a811b 0x8a009c005007a 0x412b4023806e)))) (q (q (q (w 0xf4032808c807b 0x137202cc9cf007b 0x16601e80590a22 0x2e12032c70900e5) (w 0x10c02a82bb086a 0x10e0348add0106 0x16202ac38100b1 0x1a63838a370022)) (q (w 0x1b4a041c01111fd 0x15c10d406b80d6 0x18403586890542 0x186400280750da6) (w 0x2e005895e80af 0x186008870700e5 0x17a45b882a51235 0x1ae00284230b4a))) (q (q (w 0x142c1f4800f0211 0x18402884550426 0x1c1c02c806900aa 0x186002823e80ab) (w 0x1a602a827500b1 0xa943d3408d8642 0x17a421189f7087e 0x29ac22c408f800a)) (q (w 0x23c39e87a102da 0x1e441781dd00da 0x8c2b8886310fa 0xe7c344868b00d6) (w 0x4c4124837f05f6 0x1b9c00d850b003a 0x17a402c842300d2 0x15449e8213127e))))) (q (q (q (q (w 0x14046803d00a2 0x6c00788de8037 0x253200dc055011a 0x144988001139e) (w 0x742858060803b 0x26fc00d40238e12 0x1401a884c807b 0x115412488e0806b)) (q (w 0x14109894913a6 0xd401188f500a2 0x14000894d003a 0xac00b8088803b) (w 0xbdc1f340178002 0x125c46640238052 0x23f2014c2fb00fa 0x41400d402b80ce))) (q (q (w 0x45c38086806b 0x1c2402ac01b0b12 0x13400983de80b3 0x1f40148019092e) (w 0x17401a805911e2 0xd4000893913a6 0x3d401040138036 0x1d14130816b03e6)) (q (w 0x1a2c3c5878d0eca 0x1b441138a2500e2 0x1c24478805108aa 0x21ec07b81d30796) (w 0x274c46e808b00aa 0x218400b80011272 0x23c2009c0350026 0x154009870900fe)))) (q (q (q (w 0x17a423f4013806a 0xd449c808b0026 0xc5a009c001003a 0x4c0278455006a) (w 0x138402140138036 0x14244c0807b14be 0x6c032800500ea 0x4429808111fa)) (q (w 0x240058082802f 0x21a004c50b0b12 0x2e00d85890022 0x19a43228a3f1339) (w 0x1400d84e106ae 0xfbc16882d48033 0x16c1db80db07da 0x8c00c82b5008e))) (q (q (w 0x2c373850b0662 0x21ac03f888305f6 0x239a005c01b0052 0x16447e800b001e) (w 0x2e00980170002 0x7fc1308409123d 0x1dcc3b8879b0e42 0xbc151821a802f)) (q (w 0x1401b81b50006 0x1cc04086e48007 0x442980130022 0x4c000897e8023) (w 0x14c34b80028043 0xe002807d137e 0xad44958071008d 0x6c001886b007a)))))) (q (q (q (q (q (w 0x239c008800b0026 0x4441802111fa 0xc43238048805f 0x1bb431786330bba) (w 0x20cc07e81a70352 0x1cf401f829102e6 0x255c3598b511026 0x1a8436c88e70262)) (q (w 0xad400e8b8712be 0x1c4001886b0026 0x23f401780151256 0x44000801b0042) (w 0x18cc10240318016 0xcf400687230cfe 0x26c39584730f0a 0x1cfc39e822512ca))) (q (q (w 0x4c40ee803f0592 0x3603885f70d42 0x15ac0068aaf1065 0x74018855d0ade) (w 0x257c48c89570d66 0x21ac49582b5170e 0x23f401780150006 0x2c473801b0042)) (q (w 0x3600080130022 0x108404d80990225 0x19cc39f867d09da 0x1acc0ee803f12f6) (w 0x742fb80130262 0xaac4fc403180e2 0xbfc05b804b0ca2 0xc201ac00509ce)))) (q (q (q (w 0xefc01a88330dfe 0xe44358953001a 0x5400182b51256 0x24644ab800b0a16) (w 0x257c009801111ce 0x8447e802f170e 0xea005c01b0002 0x360008013001e)) (q (w 0x3e22a800b8016 0x4c285812f0689 0x2102008c01b0016 0x56226805700a2) (w 0x5403780630065 0x6c3648013003a 0x3c0058045044e 0x5a00ac0110082))) (q (q (w 0xf0c340879f0852 0xcfc0fc86310792 0x1f0448f8b150672 0x1f9c3b087d30f1e) (w 0x161400f84030fd2 0x1a8427786470896 0x89c09888810db2 0x26c441e85a50bd6)) (q (w 0x1a2401588f711aa 0x186425a8051004e 0x142c00e844d09c2 0x1b2410980130d66) (w 0x4400a8077001e 0x16002801b0016 0x1fc433804710fd 0x6c12488f70006))))) (q (q (q (w 0xe03885350426 0x1fc1a0802510e5 0x235402f88e30846 0xc9c29a80710006) (w 0x2c1098013000a 0x4400a800f0036 0x62001c00b13a6 0x1603f82fb0046)) (q (w 0x2e47e808110a5 0x6c00587050011 0x63c265876c8017 0xccc116802d0cea) (w 0x19243dd87a10fa6 0x108c042827f16e2 0x1acc28585a50bd2 0x255c00e86a10db2))) (q (q (w 0x15c449582b50262 0x1c4a9400f8026 0x144358883001e 0x239c47e802900fe) (w 0x142c00486e70002 0x2c03b801b009e 0x34009800300b2 0x6c001804f08aa)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h63 h64 h80 h81 h92 h106 h108 h110 h120 h122 h127
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2677564 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,Z900,(R u101 (R u65 Z1704 65) 101),(R u120 Z2678 120)⟩,⟨⟨Z178,Z3976,Z178,Z178⟩,(R u85 Z1062 85),(R u101 Z1896 101),(R u57 Z2928 57)⟩,⟨⟨Z473,Z4079,Z473,Z473⟩,Z1235,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R u63 Z3231 63)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z1470,(R Z2431 u127 127),Z3569⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3895,(R u65 Z62 65),(R u65 Z62 65)⟩,Z941,Z1770,Z2697⟩,⟨⟨Z284,Z4017,Z284,Z284⟩,(R u85 Z1107 85),Z1958,(R u57 Z2951 57)⟩,⟨⟨Z506,Z4104,Z506,Z506⟩,Z1313,(R Z2217 u108 108),Z3325⟩,⟨(R Z670 u69 69),Z1529,(R (R (R (R Z2487 u80 80) u108 108) u110 110) u128 128),Z3652⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3925,(R u1 Z102 1),(R u1 Z102 1)⟩,Z979,Z1811,Z2797⟩,⟨⟨Z343,Z4036,Z343,Z343⟩,(R u21 Z1145 21),Z2011,(R u121 Z3029 121)⟩,⟨⟨Z542,Z4135,Z542,Z542⟩,Z1366,Z2276,Z3434⟩,⟨Z750,(R u63 Z1560 63),(R Z2589 u122 122),Z3722⟩⟩,⟨⟨⟨Z150,Z3951,Z150,Z150⟩,Z1013,Z1848,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4057,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1213,(R u120 Z2054 120),(R u121 Z3138 121)⟩,⟨Z562,Z1400,Z2387,Z3508⟩,⟨Z790,Z1606,Z2645,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,Z920,(R Z1734 u42 42),Z2682⟩,⟨⟨Z182,Z3983,Z182,Z182⟩,(R u85 Z1073 85),Z1905,(R u121 Z2937 121)⟩,⟨⟨Z491,Z4085,Z491,Z491⟩,(R u57 Z1248 57),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R u64 (R u63 Z3268 63) 64)⟩,⟨Z621,(R u85 Z1488 85),Z2435,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3905,(R u65 Z67 65),(R u65 Z67 65)⟩,Z946,Z1785,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z289,Z4021,Z289,Z289⟩,(R u85 Z1111 85),(R u37 Z1970 37),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z518,Z4109,Z518,Z518⟩,(R (R Z1337 u92 92) u122 122),(R Z2221 u108 108),Z3335⟩,⟨Z684,Z1536,(R Z2537 u81 81),Z3660⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3930,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z983 u81 81),Z1815,(R u63 Z2823 63)⟩,⟨⟨(R Z349 u69 69),Z4041,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1158 85),Z2029,Z3052⟩,⟨⟨Z546,Z4141,Z546,Z546⟩,Z1387,(R u101 Z2316 101),Z3445⟩,⟨(R Z771 u80 80),(R u63 Z1571 63),Z2594,Z3758⟩⟩,⟨⟨⟨Z157,Z3955,Z157,Z157⟩,Z1027,(R Z1866 u108 108),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4063,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1217 120),Z2059,(R u64 Z3172 64)⟩,⟨Z585,Z1404,(R u63 Z2392 63),Z3515⟩,⟨Z801,(R (R (R Z1655 u80 80) u92 92) u128 128),Z2650,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3868,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z925,(R u106 Z1752 106),(R u120 Z2686 120)⟩,⟨⟨Z189,Z3993,Z189,Z189⟩,(R u21 Z1080 21),Z1931,(R u121 Z2941 121)⟩,⟨⟨(R u106 Z498 106),Z4089,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u121 Z1271 121),Z2191,(R u64 Z3276 64)⟩,⟨Z647,Z1500,(R u64 Z2449 64),Z3593⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3913,(R u65 Z71 65),(R u65 Z71 65)⟩,Z959,Z1796,Z2770⟩,⟨⟨Z300,Z4026,Z300,Z300⟩,(R u21 Z1130 21),(R u101 Z1986 101),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z522,Z4125,Z522,Z522⟩,Z1341,Z2230,Z3351⟩,⟨(R (R Z719 u80 80) u110 110),Z1540,Z2564,Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3935,(R u65 Z126 65),(R u65 Z126 65)⟩,Z991,Z1828,(R u120 Z2839 120)⟩,⟨⟨Z378,Z4047,Z378,Z378⟩,(R u85 Z1169 85),(R u120 Z2045 120),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z551,Z4149,Z551,Z551⟩,(R Z1391 u92 92),(R Z2325 u110 110),Z3460⟩,⟨(R Z775 u80 80),Z1582,Z2618,Z3764⟩⟩,⟨⟨⟨Z161,Z3963,Z161,Z161⟩,(R Z1037 u92 92),(R Z1870 u108 108),(R u57 Z2918 57)⟩,⟨⟨(R u65 Z450 65),Z4069,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1221 120),(R u57 Z2083 57),(R (R Z3206 u122 122) u128 128)⟩,⟨Z589,Z1409,(R u63 Z2401 63),Z3524⟩,⟨(R u21 (R u1 Z849 1) 21),Z1659,Z2657,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z930 u81 81),(R u106 Z1756 106),(R u120 Z2690 120)⟩,⟨⟨Z261,Z4003,Z261,Z261⟩,Z1102,(R u101 Z1937 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z502,Z4097,Z502,Z502⟩,Z1309,Z2195,Z3319⟩,⟨Z660,Z1517,(R (R (R Z2482 u108 108) u110 110) u128 128),Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3920,(R u1 Z91 1),(R u1 Z91 1)⟩,Z969,Z1800,(R u120 Z2791 120)⟩,⟨⟨Z331,Z4031,Z331,Z331⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R u57 Z3014 57)⟩,⟨⟨Z531,Z4130,Z531,Z531⟩,Z1362,Z2240,Z3393⟩,⟨Z735,Z1545,Z2579,Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3943,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1006,Z1842,(R u120 Z2889 120)⟩,⟨⟨(R Z403 u80 80),Z4052,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1182,(R u120 Z2049 120),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z557,Z4157,Z557,Z557⟩,Z1396,Z2345,Z3475⟩,⟨Z782,Z1591,Z2641,Z3780⟩⟩,⟨⟨⟨Z174,Z3969,Z174,Z174⟩,(R Z1041 u92 92),(R u101 Z1891 101),(R u57 Z2924 57)⟩,⟨⟨Z462,Z4073,Z462,Z462⟩,Z1225,(R u121 (R u106 Z2100 106) 121),(R u64 (R u63 Z3215 63) 64)⟩,⟨(R (R Z612 u80 80) u92 92),Z1413,Z2415,Z3545⟩,⟨Z896,(R u37 (R u1 Z1678 1) 37),Z2667,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3858,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z901,Z1712,(R u120 Z2679 120)⟩,⟨⟨Z179,Z3978,Z179,Z179⟩,(R u85 Z1064 85),(R u101 Z1898 101),(R u57 Z2929 57)⟩,⟨⟨Z476,Z4080,Z476,Z476⟩,(R u57 Z1239 57),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),(R u63 Z3237 63)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R u85 Z1475 85),(R Z2432 u127 127),Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3900,(R u65 Z63 65),(R u65 Z63 65)⟩,Z943,Z1773,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z285,Z4018,Z285,Z285⟩,(R u85 Z1108 85),(R u37 Z1959 37),(R u57 Z2953 57)⟩,⟨⟨Z512,Z4105,Z512,Z512⟩,Z1314,(R Z2218 u108 108),Z3327⟩,⟨Z677,Z1530,Z2488,Z3654⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3926,(R u1 Z103 1),(R u1 Z103 1)⟩,Z980,Z1812,Z2798⟩,⟨⟨Z344,Z4037,Z344,Z344⟩,Z1154,Z2016,(R u121 Z3039 121)⟩,⟨⟨Z543,Z4136,Z543,Z543⟩,Z1367,(R u37 Z2285 37),Z3436⟩,⟨Z763,(R u63 Z1566 63),(R Z2591 u122 122),Z3724⟩⟩,⟨⟨⟨Z151,Z3952,Z151,Z151⟩,Z1014,Z1854,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4058,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1214,Z2055,(R u121 Z3150 121)⟩,⟨Z564,Z1401,(R u63 Z2388 63),Z3509⟩,⟨Z792,Z1634,Z2646,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,(R Z1737 u42 42),Z2683⟩,⟨⟨Z183,Z3985,Z183,Z183⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1906 37),(R u121 Z2938 121)⟩,⟨⟨(R u106 Z492 106),Z4086,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u57 Z1251 57),Z2170,(R u64 (R u63 Z3270 63) 64)⟩,⟨Z622,(R u85 Z1490 85),(R u64 Z2441 64),Z3577⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3906,(R u65 Z68 65),(R u65 Z68 65)⟩,Z954,Z1787,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z291,Z4022,Z291,Z291⟩,(R u85 Z1112 85),(R u37 Z1971 37),(R u57 Z3001 57)⟩,⟨⟨Z519,Z4111,Z519,Z519⟩,(R (R Z1338 u92 92) u122 122),Z2222,Z3337⟩,⟨Z692,Z1537,Z2541,Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3931,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z984 u81 81),Z1817,(R u63 Z2824 63)⟩,⟨⟨(R Z352 u69 69),Z4042,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1166 85),(R Z2035 u56 56),Z3076⟩,⟨⟨Z547,Z4143,Z547,Z547⟩,(R Z1388 u92 92),(R u101 Z2317 101),Z3451⟩,⟨(R Z772 u80 80),(R u63 Z1572 63),Z2604,Z3760⟩⟩,⟨⟨⟨Z158,Z3958,Z158,Z158⟩,Z1028,Z1867,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z441 65),Z4065,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1218 120),Z2064,(R u64 Z3173 64)⟩,⟨Z586,Z1405,(R u63 Z2394 63),Z3517⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1656 u80 80) u128 128),Z2651,Z3813⟩⟩⟩,⟨⟨⟨⟨Z35,Z3873,Z35,Z35⟩,Z926,(R u106 Z1753 106),Z2687⟩,⟨⟨Z190,Z3997,Z190,Z190⟩,(R u21 Z1081 21),(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨⟨Z499,Z4090,Z499,Z499⟩,(R u121 Z1274 121),Z2192,(R u64 Z3283 64)⟩,⟨Z648,Z1506,(R u64 Z2454 64),Z3613⟩⟩,⟨⟨⟨Z88,Z3915,Z88,Z88⟩,Z962,Z1797,Z2771⟩,⟨⟨Z305,Z4027,Z305,Z305⟩,(R u21 Z1131 21),(R u101 Z1987 101),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z525,Z4126,Z525,Z525⟩,Z1343,Z2231,Z3372⟩,⟨(R (R Z720 u80 80) u110 110),Z1541,Z2565,Z3672⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3937,(R u65 Z127 65),(R u65 Z127 65)⟩,Z992,Z1839,(R u120 Z2842 120)⟩,⟨⟨Z379,Z4048,Z379,Z379⟩,(R u85 Z1170 85),Z2046,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z554,Z4151,Z554,Z554⟩,(R Z1392 u92 92),Z2333,Z3463⟩,⟨Z778,Z1584,Z2619,Z3775⟩⟩,⟨⟨⟨Z164,Z3965,Z164,Z164⟩,Z1038,(R u37 (R Z1888 u5 5) 37),(R u57 Z2921 57)⟩,⟨⟨Z455,Z4070,Z455,Z455⟩,Z1222,(R Z2086 u42 42),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨Z590,Z1410,Z2409,Z3525⟩,⟨Z883,(R u37 (R u1 Z1666 1) 37),Z2661,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z932 u81 81),(R u106 Z1758 106),(R u120 Z2691 120)⟩,⟨⟨Z262,Z4006,Z262,Z262⟩,(R u85 Z1103 85),(R u101 Z1938 101),(R u57 Z2947 57)⟩,⟨⟨(R u106 Z503 106),Z4098,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1310,Z2196,Z3321⟩,⟨(R Z665 u69 69),Z1518,(R (R (R (R Z2484 u80 80) u108 108) u110 110) u128 128),Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3922,(R u1 Z92 1),(R u1 Z92 1)⟩,Z970,Z1801,(R u120 Z2792 120)⟩,⟨⟨Z333,Z4032,Z333,Z333⟩,(R u21 Z1141 21),(R u101 Z1998 101),(R u57 Z3015 57)⟩,⟨⟨Z532,Z4131,Z532,Z532⟩,Z1363,Z2241,Z3394⟩,⟨Z738,Z1546,Z2583,Z3718⟩⟩,⟨⟨⟨Z141,Z3945,Z141,Z141⟩,Z1007,Z1843,(R u120 Z2897 120)⟩,⟨⟨(R Z404 u80 80),Z4053,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1194,(R u120 Z2051 120),(R u57 Z3111 57)⟩,⟨⟨Z558,Z4158,Z558,Z558⟩,Z1397,Z2349,Z3500⟩,⟨Z784,Z1596,Z2642,Z3782⟩⟩,⟨⟨⟨Z175,Z3971,Z175,Z175⟩,(R u21 Z1050 21),(R u101 Z1892 101),(R u57 Z2925 57)⟩,⟨⟨Z465,Z4074,Z465,Z465⟩,(R u120 Z1226 120),(R u121 Z2102 121),(R u64 (R u63 Z3219 63) 64)⟩,⟨(R (R Z613 u80 80) u108 108),Z1414,Z2417,Z3563⟩,⟨Z897,(R u101 (R u65 Z1692 65) 101),(R u120 Z2674 120),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,Z902,Z1724,(R u120 Z2680 120)⟩,⟨⟨Z180,Z3979,Z180,Z180⟩,(R u85 Z1066 85),(R u101 Z1901 101),(R u121 Z2935 121)⟩,⟨⟨Z488,Z4083,Z488,Z488⟩,(R u57 Z1242 57),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u64 (R u63 Z3265 63) 64)⟩,⟨Z618,(R u85 Z1481 85),(R Z2433 u127 127),Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3902,(R u65 Z64 65),(R u65 Z64 65)⟩,Z944,Z1774,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z286,Z4019,Z286,Z286⟩,(R u85 Z1109 85),(R u37 Z1960 37),(R u57 Z2955 57)⟩,⟨⟨Z515,Z4106,Z515,Z515⟩,Z1331,(R Z2219 u108 108),Z3328⟩,⟨Z681,Z1532,(R u57 Z2490 57),Z3656⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3927,(R u1 Z104 1),(R u1 Z104 1)⟩,Z981,Z1813,Z2804⟩,⟨⟨Z345,Z4038,Z345,Z345⟩,(R u85 Z1156 85),Z2022,(R u121 Z3040 121)⟩,⟨⟨Z544,Z4138,Z544,Z544⟩,Z1384,Z2299,Z3437⟩,⟨Z765,(R u63 Z1569 63),(R Z2592 u122 122),Z3735⟩⟩,⟨⟨⟨Z155,Z3953,Z155,Z155⟩,Z1015,Z1856,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4060,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1215 120),(R u120 Z2056 120),(R Z3155 u127 127)⟩,⟨Z565,Z1402,Z2389,Z3512⟩,⟨Z795,(R (R Z1653 u80 80) u92 92),Z2647,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,Z923,(R u106 Z1749 106),(R u120 Z2684 120)⟩,⟨⟨Z186,Z3987,Z186,Z186⟩,Z1076,(R u37 Z1910 37),(R u121 Z2939 121)⟩,⟨⟨(R u106 Z495 106),Z4087,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u121 Z1265 121),Z2179,(R u64 (R u63 Z3271 63) 64)⟩,⟨(R Z643 u5 5),(R u85 Z1493 85),(R u64 Z2443 64),Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3908,(R u65 Z69 65),(R u65 Z69 65)⟩,Z956,Z1788,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z296 u69 69),Z4024,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,(R u37 Z1974 37),(R u57 Z3002 57)⟩,⟨⟨Z520,Z4112,Z520,Z520⟩,(R Z1339 u122 122),Z2228,Z3339⟩,⟨Z694,Z1538,Z2562,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3932,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z985 u81 81),Z1818,(R Z2829 u56 56)⟩,⟨⟨Z373,Z4043,Z373,Z373⟩,(R u85 Z1167 85),Z2042,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z548,Z4145,Z548,Z548⟩,(R Z1389 u92 92),(R u101 Z2320 101),Z3452⟩,⟨(R Z773 u80 80),(R u63 Z1573 63),Z2615,Z3762⟩⟩,⟨⟨⟨Z159,Z3959,Z159,Z159⟩,Z1034,(R Z1868 u108 108),(R u57 Z2916 57)⟩,⟨⟨(R u65 Z443 65),Z4066,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1219,(R u57 Z2076 57),Z3183⟩,⟨Z587,Z1407,Z2395,Z3519⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1657 u80 80) u92 92) u128 128),Z2655,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,Z927,Z1754,Z2688⟩,⟨⟨Z191,Z3999,Z191,Z191⟩,(R u21 Z1082 21),(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨(R u106 Z500 106),Z4092,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u121 Z1277 121),Z2193,Z3317⟩,⟨Z656,Z1507,(R u64 Z2455 64),Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3916,(R u1 Z89 1),(R u1 Z89 1)⟩,Z967,Z1798,(R Z2777 u56 56)⟩,⟨⟨Z308,Z4028,Z308,Z308⟩,(R u21 Z1132 21),(R u101 Z1995 101),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z528,Z4127,Z528,Z528⟩,Z1349,Z2232,Z3384⟩,⟨(R (R Z723 u80 80) u110 110),Z1542,Z2566,Z3689⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3938,(R u65 Z128 65),(R u65 Z128 65)⟩,Z994,Z1840,(R Z2858 u127 127)⟩,⟨⟨(R Z400 u80 80),Z4050,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1171 85),(R u120 Z2047 120),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z555,Z4152,Z555,Z555⟩,Z1393,Z2339,Z3465⟩,⟨Z779,Z1585,Z2620,Z3776⟩⟩,⟨⟨⟨Z172,Z3966,Z172,Z172⟩,(R Z1039 u92 92),(R u101 Z1889 101),(R u57 Z2922 57)⟩,⟨⟨Z459,Z4071,Z459,Z459⟩,(R u120 Z1223 120),(R u121 (R u106 Z2093 106) 121),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨Z591,Z1411,Z2412,Z3528⟩,⟨Z894,(R u37 (R u1 Z1672 1) 37),Z2662,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z934 u81 81),Z1761,(R u120 Z2692 120)⟩,⟨⟨Z264,Z4011,Z264,Z264⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u57 Z2948 57)⟩,⟨⟨(R u106 Z504 106),Z4099,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1311,Z2211,Z3322⟩,⟨(R Z666 u69 69),Z1519,(R (R (R Z2485 u80 80) u110 110) u128 128),Z3644⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3923,(R u1 Z100 1),(R u1 Z100 1)⟩,Z971,Z1808,(R u120 Z2793 120)⟩,⟨⟨Z334,Z4034,Z334,Z334⟩,(R u21 Z1143 21),(R u101 Z2000 101),(R u121 Z3027 121)⟩,⟨⟨Z539,Z4133,Z539,Z539⟩,Z1364,Z2242,Z3432⟩,⟨Z747,Z1551,Z2586,Z3719⟩⟩,⟨⟨⟨Z147,Z3946,Z147,Z147⟩,Z1011,Z1844,(R u120 Z2898 120)⟩,⟨⟨(R Z405 u80 80),Z4055,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1199,Z2052,(R u57 Z3124 57)⟩,⟨⟨Z559,Z4159,Z559,Z559⟩,Z1398,Z2382,Z3501⟩,⟨Z788,(R Z1603 u127 127),Z2643,Z3783⟩⟩,⟨⟨⟨Z176,Z3972,Z176,Z176⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1894 101),(R u57 Z2926 57)⟩,⟨⟨Z470,Z4076,Z470,Z470⟩,(R u120 Z1227 120),(R u121 Z2106 121),(R u64 (R u63 Z3220 63) 64)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R u21 Z1449 21),Z2421,Z3564⟩,⟨Z898,(R u101 (R u65 Z1698 65) 101),Z2676,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,Z1728,Z2681⟩,⟨⟨Z181,Z3981,Z181,Z181⟩,(R u85 Z1068 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121)⟩,⟨⟨(R u106 Z489 106),Z4084,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u57 Z1245 57),(R (R (R u106 Z2168 106) u110 110) u122 122),(R u64 (R u63 Z3267 63) 64)⟩,⟨Z619,(R u85 Z1487 85),(R Z2434 u127 127),Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3904,(R u65 Z65 65),(R u65 Z65 65)⟩,Z945,Z1782,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z288,Z4020,Z288,Z288⟩,(R u85 Z1110 85),(R u37 Z1961 37),Z2999⟩,⟨⟨Z516,Z4107,Z516,Z516⟩,(R (R Z1336 u92 92) u122 122),(R Z2220 u108 108),Z3330⟩,⟨Z683,Z1533,(R u121 Z2516 121),Z3658⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3928,(R u65 Z115 65),(R u65 Z115 65)⟩,Z982,Z1814,Z2806⟩,⟨⟨Z346,Z4040,Z346,Z346⟩,(R u85 Z1157 85),Z2024,(R u121 Z3041 121)⟩,⟨⟨Z545,Z4139,Z545,Z545⟩,Z1386,(R u101 Z2313 101),Z3439⟩,⟨Z769,Z1570,(R Z2593 u122 122),Z3756⟩⟩,⟨⟨⟨Z156,Z3954,Z156,Z156⟩,Z1022,(R Z1865 u108 108),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4062,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1216,(R u120 Z2057 120),Z3158⟩,⟨Z574,Z1403,(R u63 Z2390 63),Z3514⟩,⟨Z796,(R (R Z1654 u92 92) u128 128),Z2649,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,Z924,Z1750,(R u120 Z2685 120)⟩,⟨⟨Z187,Z3990,Z187,Z187⟩,(R u21 Z1078 21),(R u37 Z1911 37),(R u121 Z2940 121)⟩,⟨⟨Z497,Z4088,Z497,Z497⟩,(R u121 Z1268 121),Z2181,(R u64 (R u63 Z3274 63) 64)⟩,⟨Z645,Z1496,(R u64 Z2447 64),Z3579⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3909,(R u65 Z70 65),(R u65 Z70 65)⟩,Z957,Z1791,Z2753⟩,⟨⟨(R Z298 u69 69),Z4025,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,(R u101 Z1985 101),(R u57 Z3003 57)⟩,⟨⟨Z521,Z4124,Z521,Z521⟩,(R (R Z1340 u92 92) u122 122),Z2229,Z3341⟩,⟨Z697,Z1539,Z2563,Z3668⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3933,(R u65 Z125 65),(R u65 Z125 65)⟩,Z989,Z1822,(R u120 Z2838 120)⟩,⟨⟨Z374,Z4045,Z374,Z374⟩,(R u85 Z1168 85),(R u120 Z2043 120),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z550,Z4146,Z550,Z550⟩,(R Z1390 u92 92),(R u101 Z2322 101),Z3454⟩,⟨(R Z774 u80 80),Z1580,Z2616,Z3763⟩⟩,⟨⟨⟨Z160,Z3961,Z160,Z160⟩,(R Z1036 u92 92),(R Z1869 u108 108),(R u57 Z2917 57)⟩,⟨⟨(R u65 Z447 65),Z4067,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1220,(R u57 Z2080 57),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨Z588,Z1408,(R u63 Z2399 63),Z3521⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z1658 u80 80) u92 92) u128 128),Z2656,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,Z929,(R u106 Z1755 106),Z2689⟩,⟨⟨Z247,Z4001,Z247,Z247⟩,(R u21 Z1085 21),(R u101 Z1935 101),(R u121 Z2944 121)⟩,⟨⟨(R u106 Z501 106),Z4094,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1288,Z2194,Z3318⟩,⟨Z657,Z1513,Z2457,Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3919,(R u1 Z90 1),(R u1 Z90 1)⟩,Z968,Z1799,(R u120 Z2790 120)⟩,⟨⟨(R Z323 u5 5),Z4029,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R u57 Z3013 57)⟩,⟨⟨Z530,Z4128,Z530,Z530⟩,Z1358,Z2233,Z3388⟩,⟨Z724,Z1544,Z2577,Z3703⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3941,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1000,Z1841,(R u120 Z2888 120)⟩,⟨⟨Z402,Z4051,Z402,Z402⟩,Z1180,Z2048,Z3105⟩,⟨⟨Z556,Z4156,Z556,Z556⟩,Z1395,Z2344,Z3467⟩,⟨Z781,Z1587,Z2630,Z3778⟩⟩,⟨⟨⟨Z173,Z3967,Z173,Z173⟩,(R Z1040 u92 92),(R u101 Z1890 101),(R u57 Z2923 57)⟩,⟨⟨Z460,Z4072,Z460,Z460⟩,(R u120 Z1224 120),(R u121 (R u106 Z2096 106) 121),(R u64 (R u63 Z3213 63) 64)⟩,⟨Z593,Z1412,Z2413,Z3540⟩,⟨Z895,(R u37 (R u1 Z1677 1) 37),Z2663,Z3830⟩⟩⟩,⟨⟨⟨⟨Z61,Z3886,Z61,Z61⟩,Z936,Z1765,Z2693⟩,⟨⟨(R Z270 u5 5),Z4013,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1106 85),(R Z1957 u110 110),(R u57 Z2950 57)⟩,⟨⟨(R u106 Z505 106),Z4100,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1312,Z2214,Z3323⟩,⟨(R Z669 u69 69),Z1527,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3651⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3924,(R u1 Z101 1),(R u1 Z101 1)⟩,Z972,Z1809,(R u120 Z2794 120)⟩,⟨⟨Z335,Z4035,Z335,Z335⟩,(R u21 Z1144 21),Z2009,(R u121 Z3028 121)⟩,⟨⟨Z541,Z4134,Z541,Z541⟩,Z1365,Z2243,Z3433⟩,⟨Z749,Z1553,(R Z2588 u122 122),Z3721⟩⟩,⟨⟨⟨Z149,Z3949,Z149,Z149⟩,Z1012,Z1845,(R u120 Z2904 120)⟩,⟨⟨(R u1 Z408 1),Z4056,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1206 u56 56),(R u120 Z2053 120),(R u121 Z3137 121)⟩,⟨⟨Z560,Z4165,Z560,Z560⟩,Z1399,(R u63 Z2385 63),Z3505⟩,⟨Z789,(R Z1605 u127 127),Z2644,Z3784⟩⟩,⟨⟨⟨Z177,Z3974,Z177,Z177⟩,(R u85 Z1060 85),(R u101 Z1895 101),(R u57 Z2927 57)⟩,⟨⟨Z471,Z4077,Z471,Z471⟩,(R u120 Z1228 120),(R u106 Z2152 106),(R u64 (R u63 Z3221 63) 64)⟩,⟨(R (R Z615 u92 92) u108 108),(R u21 Z1452 21),Z2426,Z3568⟩,⟨Z899,(R u101 (R u65 Z1703 65) 101),Z2677,Z3841⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
