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
private def s2677564 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277139) (lf 57349) (lf 57349)) (lf 88255274378863047984037892) (lf 106115624304816) (lf 57731273498697)) (node (node (lf 92918464454791) (lf 13087408144) (lf 92918464454791) (lf 92918464454791)) (lf 1433773) (lf 1044949476249747592) (lf 130857723101360)) (node (node (lf 29139004465157) (lf 16643981347) (lf 29139004465157) (lf 29139004465157)) (lf 3691421747) (lf 12470404365078690807826) (lf 16980599003)) (node (node (lf 32437673631771) (lf 16912449603) (lf 32437673631771) (lf 32437673631771)) (lf 94300641436780481776877608) (lf 6376054863) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3506533) (lf 4630814725) (lf 4630814725)) (lf 56628003282983) (lf 112713432342661) (lf 136904835915945)) (node (node (lf 42333143965709) (lf 117657945423896) (lf 42333143965709) (lf 42333143965709)) (lf 15906250925) (lf 6241755205) (lf 2023651)) (node (node (lf 47830433718291) (lf 100067638165556) (lf 47830433718291) (lf 47830433718291)) (lf 93091568007182266614972436) (lf 103366625961301253300994070) (lf 909375)) (node (node (lf 12684861595) (lf 138552827412566) (lf 12684861595) (lf 12684861595)) (lf 68723570860061) (lf 6510338129) (lf 3162411))) (node (node (node (lf 2617368583) (lf 3359091) (lf 2617368583) (lf 2617368583)) (lf 127005875364007) (lf 98530627489893313900199942) (lf 1941739)) (node (node (lf 113811198828687) (lf 123155772080156) (lf 113811198828687) (lf 113811198828687)) (lf 7449468943) (lf 16040730831) (lf 2023543)) (node (node (lf 118208171548823) (lf 117659958689846) (lf 118208171548823) (lf 118208171548823)) (lf 93696104730989123407757334) (lf 53332287348761) (lf 3195139)) (node (node (lf 12953313437) (lf 16912449643) (lf 12953313437) (lf 12953313437)) (lf 139100905971885) (lf 107598678058756990325784612) (lf 3408183))) (node (node (node (lf 22541129293831) (lf 3441021) (lf 22541129293831) (lf 22541129293831)) (lf 89464347790445215167578120) (lf 48933166964805) (lf 139104127590573)) (node (node (lf 10134659219) (lf 125354929586206) (lf 10134659219) (lf 10134659219)) (lf 35737416572945) (lf 14027448521) (lf 16577650871)) (node (node (lf 1253401) (lf 136352327729216) (lf 1253401) (lf 1253401)) (lf 35737953558569) (lf 1126021967331868826) (lf 3178765)) (node (lf 864778000343957648) (lf 106115691405495) (lf 108203214782563847118798886) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 680003) (lf 57731273269289)) (node (node (lf 110512261111943) (lf 15771762704) (lf 110512261111943) (lf 110512261111943)) (lf 1925295) (lf 12175328519692063703106) (lf 958563)) (node (node (lf 12147925139) (lf 105564391079976) (lf 12147925139) (lf 12147925139)) (lf 3691405331) (lf 14698602707) (lf 2072701)) (node (node (lf 120407194820755) (lf 125357748158536) (lf 120407194820755) (lf 120407194820755)) (lf 94905178124558541550665754) (lf 123710025195679) (lf 3522847))) (node (node (node (lf 13221568645) (lf 3424615) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 15369609413) (lf 15638241449)) (node (node (lf 918828892453707908) (lf 15771828248) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906349229) (lf 15906513101) (lf 2056403)) (node (node (lf 30238247673863) (lf 109963242962996) (lf 30238247673863) (lf 30238247673863)) (lf 103366241173668) (lf 103367511432038389123694614) (lf 1024121)) (node (node (lf 1302559) (lf 15772418144) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 15101321425) (lf 3326251))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (lf 1035927981531652230) (lf 127007486189767) (lf 1941613)) (node (node (lf 927837191354310790) (lf 136349911810076) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040468655) (lf 16040845519) (lf 8121147447)) (node (node (lf 100615985488019) (lf 15772074038) (lf 100615985488019) (lf 100615985488019)) (lf 135802505322647) (lf 66526963769417) (lf 3293443)) (node (lf 12953313425) (lf 9298023808194401632412) (lf 125909316706469) (lf 3211577))) (node (node (node (lf 13745036271621) (lf 3441023) (lf 13745036271621) (lf 13745036271621)) (lf 128104447402149) (lf 99135164195684672269221896) (lf 7449927727)) (node (node (lf 10403111059) (lf 138549069316126) (lf 10403111059) (lf 10403111059)) (lf 12953460911) (lf 14027432137) (lf 113643491687329514818043960)) (node (node (lf 10330428896601853558792) (lf 14362001475) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524279136297) (lf 68725987057693) (lf 3457297)) (node (lf 417827) (lf 106115691307167) (lf 131407277777095) (lf 3457353)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (lf 99517413499013) (lf 1728707) (lf 66527500509225)) (node (node (lf 110512261111941) (lf 10200834072) (lf 110512261111941) (lf 110512261111941)) (lf 4094042157) (lf 1925325) (lf 974899)) (node (node (lf 12147957909) (lf 117659019165736) (lf 12147957909) (lf 12147957909)) (lf 12148170899) (lf 1720468) (lf 114852565098911132447113276)) (node (node (lf 981886983818403986) (lf 136352864600136) (lf 981886983818403986) (lf 981886983818403986)) (lf 16845873339) (lf 122610245099679) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3178861) (lf 11074183301) (lf 11074183301)) (lf 88859811120685952352403462) (lf 1630279) (lf 16712016073)) (node (node (lf 43432789811215) (lf 10469269532) (lf 43432789811215) (lf 43432789811215)) (lf 4228259887) (lf 1062963875027648652) (lf 1728691)) (node (node (lf 47830836371475) (lf 126455917625396) (lf 47830836371475) (lf 47830836371475)) (lf 103366241058964) (lf 1108007568553951430) (lf 991297)) (node (node (lf 10551960982613777399822) (lf 15772450916) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 139101174472891) (lf 15504023779) (lf 3178801))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (lf 22542605918217) (lf 127007083520135) (lf 13429788191944845393964)) (node (node (lf 10035389073414974177288) (lf 98966650126366) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12819226767) (lf 53331750412361) (lf 7986798679)) (node (node (lf 118208171532423) (lf 13087801408) (lf 118208171532423) (lf 118208171532423)) (lf 1107989974220161174) (lf 1794139) (lf 3416479)) (node (lf 15100780697) (lf 4362592311) (lf 130307497435301) (lf 3408193))) (node (node (node (lf 40133852209157) (lf 85771570872336) (lf 40133852209157) (lf 40133852209157)) (lf 792726454291169416) (lf 99135754527527676485861384) (lf 16040714415)) (node (node (lf 7748434236364146507923) (lf 12885426211) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460909) (lf 123709085524113) (lf 16712122600)) (node (node (lf 10330573028832560988168) (lf 15301640259) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 66524816023605) (lf 53332690001999) (lf 3473689)) (node (lf 55528357437477) (lf 860289795624386718) (lf 9076870068535266394310) (lf 3195211)))) (node (node (node (node (lf 2483101701) (lf 3375461) (lf 2483101701) (lf 2483101701)) (lf 1026915284316102788) (lf 55530236715013) (lf 16712016103)) (node (node (lf 6198790635083801870468) (lf 105563317338136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315365933) (lf 1794243) (lf 811059)) (node (node (lf 6641530511650192507012) (lf 11275165736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482805) (lf 1761367) (lf 16980590780)) (node (node (lf 51131384569883) (lf 126458199326806) (lf 51131384569883) (lf 51131384569883)) (lf 9224227824150620029082) (lf 1008928926440472734) (lf 3408169))) (node (node (node (lf 1105927) (lf 3244399) (lf 1105927) (lf 1105927)) (lf 100616656707719) (lf 47833655336967) (lf 9150634525732254580904)) (node (node (lf 113809185431687) (lf 105563585773596) (lf 113809185431687) (lf 113809185431687)) (lf 3154436111) (lf 7449731087) (lf 8121131061)) (node (node (lf 47832446984199) (lf 105565330604086) (lf 47832446984199) (lf 47832446984199)) (lf 93694038668630720082395158) (lf 1108007568553853078) (lf 8389402689)) (node (node (lf 12819095707) (lf 136354877866086) (lf 12819095707) (lf 12819095707)) (lf 106115557138589) (lf 59930162274341) (lf 3473717))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (lf 26940786647049) (lf 8486430125394151096454) (lf 16980484301)) (node (node (lf 7674638247921714299016) (lf 13087522846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 53331750395921) (lf 16712130775)) (node (node (lf 7895918115861830975622) (lf 125357211287616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953558581) (lf 16846151899) (lf 3547567)) (node (lf 12953264273) (lf 34638307647519) (lf 1062975421309026468) (lf 3227973))) (node (node (node (lf 40134926016521) (lf 98965710602256) (lf 40134926016521) (lf 40134926016521)) (lf 1044931881915957384) (lf 1044949476249747652) (lf 16040960177)) (node (node (lf 29139004465171) (lf 15033172003) (lf 29139004465171) (lf 29139004465171)) (lf 11879653521) (lf 1728595) (lf 8389615707)) (node (node (lf 10268876937) (lf 1925187) (lf 10268876937) (lf 10268876937)) (lf 35737953443865) (lf 6510338079) (lf 3375389)) (node (lf 55528894341157) (lf 106115691421873) (lf 9076870068535266164902) (lf 3391821))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 548869) (lf 548869)) (lf 88255274414894044026257412) (lf 1597507) (lf 57731273498665)) (node (node (lf 110510650499207) (lf 109960827043856) (lf 110510650499207) (lf 110510650499207)) (lf 1532077) (lf 1044949476249731208) (lf 130857454665904)) (node (node (lf 99516071190675) (lf 16912449571) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 1761491) (lf 16980598971)) (node (node (lf 50029859676187) (lf 16913031292) (lf 50029859676187) (lf 50029859676187)) (lf 1531963) (lf 6376054815) (lf 3408159))) (node (node (node (lf 78582687194285503361908741) (lf 3539301) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 30239321546759) (lf 15369576645) (lf 128108608430249)) (node (node (lf 24740957888517) (lf 123155503644696) (lf 24740957888517) (lf 24740957888517)) (lf 12684992677) (lf 7315497029) (lf 2023635)) (node (node (lf 17044108140551) (lf 105565196386356) (lf 17044108140551) (lf 17044108140551)) (lf 93091568025196665124454420) (lf 103367511432038939215151126) (lf 778303)) (node (node (lf 103914386186389) (lf 125359358771296) (lf 103914386186389) (lf 103914386186389)) (lf 35738221977629) (lf 6510321753) (lf 3195179))) (node (node (node (lf 4764852231) (lf 3391859) (lf 4764852231) (lf 4764852231)) (lf 127005875298439) (lf 98531217785703672605851654) (lf 1958123)) (node (node (lf 783713206245908614) (lf 125354795368476) (lf 783713206245908614) (lf 783713206245908614)) (lf 91277957943850287122137102) (lf 14966972615) (lf 991351)) (node (node (lf 100615582834823) (lf 123157516910646) (lf 100615582834823) (lf 100615582834823)) (lf 93696104730988573316399126) (lf 66526426882121) (lf 3227907)) (node (node (lf 15100797085) (lf 16913358972) (lf 15100797085) (lf 15100797085)) (lf 139100905971869) (lf 107598678076771388835266596) (lf 3473719))) (node (node (node (lf 22541666164743) (lf 3359103) (lf 22541666164743) (lf 22541666164743)) (lf 89464347826474012186542088) (lf 40136939708425) (lf 9298226494919463764140)) (node (node (lf 10403094675) (lf 126454441230366) (lf 10403094675) (lf 10403094675)) (lf 11215908654132681342992) (lf 15101206735) (lf 1117028512710705334)) (node (node (lf 13745439023113) (lf 138551351017536) (lf 13745439023113) (lf 13745439023113)) (lf 35737953558553) (lf 53332555816989) (lf 3211535)) (node (lf 1008893188419813520) (lf 106115691405471) (lf 108203214755541699262988326) (lf 3375433)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (lf 99517145063557) (lf 811075) (lf 66527500738633)) (node (node (lf 92918464454789) (lf 136349106503696) (lf 92918464454789) (lf 92918464454789)) (lf 128655344124076) (lf 1695949) (lf 958547)) (node (node (lf 10537345173) (lf 11274838056) (lf 10537345173) (lf 10537345173)) (lf 92484965266054652776169490) (lf 14430134419) (lf 8389615725)) (node (node (lf 837756402579759250) (lf 126457259802696) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819341499) (lf 123710025162959) (lf 3178789))) (node (node (node (lf 10000375941) (lf 3457383) (lf 10000375941) (lf 10000375941)) (lf 56628540137479) (lf 13758931077) (lf 136904835899593)) (node (node (lf 1171471) (lf 136349643374616) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 15906480325) (lf 2056371)) (node (node (lf 47830433718279) (lf 117659824472116) (lf 47830433718279) (lf 47830433718279)) (lf 103366241173652) (lf 118211661586583) (lf 1024097)) (node (node (lf 17044242358287) (lf 136354475212896) (lf 17044242358287) (lf 17044242358287)) (lf 68723570810909) (lf 15101313232) (lf 3391789))) (node (node (node (lf 79187223900077411688054791) (lf 3375481) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1384489) (lf 113812943986823) (lf 68726792429645)) (node (node (lf 1187857) (lf 138548935098396) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 14966972559) (lf 974951)) (node (node (lf 118208171532435) (lf 136351656640566) (lf 118208171532435) (lf 118208171532435)) (lf 135801968320663) (lf 53332287234073) (lf 3326211)) (node (lf 15100797073) (lf 9298010295745849426076) (lf 130307766132933) (lf 3391803))) (node (node (node (lf 22541129293829) (lf 3473791) (lf 22541129293829) (lf 22541129293829)) (lf 128104984289447) (lf 99135754491495030974873608) (lf 13503516619794991923246)) (node (node (lf 14161207443) (lf 11274616867) (lf 14161207443) (lf 14161207443)) (lf 11879702673) (lf 15101206733) (lf 16712122600)) (node (node (lf 10330573011789929414664) (lf 14362894422) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 66524279136281) (lf 68725718491165) (lf 3375385)) (node (lf 811043) (lf 105015911309471) (lf 128108608413863) (lf 3490121)))) (node (node (node (node (lf 106662426886276) (lf 3440993) (lf 106662426886276) (lf 106662426886276)) (lf 125906229502117) (lf 1859779) (lf 15638257893)) (node (node (lf 110511187435657) (lf 92369177608216) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 1695939) (lf 1007699)) (node (node (lf 10537312389) (lf 123156577386536) (lf 10537312389) (lf 10537312389)) (lf 12550856883) (lf 14094467220) (lf 139105067180221)) (node (node (lf 981886983952621714) (lf 138551887888456) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819325083) (lf 122609976598687) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (lf 100617059377319) (lf 47834058006599) (lf 16712016041)) (node (node (lf 9961593105863934074886) (lf 92369446043676) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288719375) (lf 1695823) (lf 1126035161941164210)) (node (node (lf 47832446984211) (lf 15772057652) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 999917328870719638) (lf 794689)) (node (node (lf 10551960982613777367054) (lf 136354743648356) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 139100906021045) (lf 1053968771944571074) (lf 3227955))) (node (node (node (lf 10134610055) (lf 3506553) (lf 10134610055) (lf 10134610055)) (lf 31339370061863) (lf 127008023109831) (lf 16980484325)) (node (node (lf 10035389090457605750792) (lf 100066161770526) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 16040583343) (lf 44535523123217) (lf 7986798647)) (node (node (lf 118209782210711) (lf 109964048269376) (lf 118209782210711) (lf 118209782210711)) (lf 1107986125593821334) (lf 6241869851) (lf 3457285)) (node (lf 12953297041) (lf 4362592287) (lf 1062977070778040516) (lf 3506497))) (node (node (node (lf 40134925950981) (lf 86871082516496) (lf 40134925950981) (lf 40134925950981)) (lf 1044931881915957412) (lf 110514274869385) (lf 1076488969238724782)) (node (node (lf 1220629) (lf 1597475) (lf 1220629) (lf 1220629)) (lf 11879686289) (lf 14027399313) (lf 2040040)) (node (node (lf 10330573028832560971784) (lf 15302418532) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 31339638497305) (lf 6510338135) (lf 3490073)) (node (lf 29139809902597) (lf 1581121) (lf 9076870068535266394278) (lf 3244363)))) (node (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (lf 1026919682631049348) (lf 11953832472922519257092) (lf 15638257865)) (node (node (lf 7379382255801213173892) (lf 10201096216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 90673421238059478307602444) (lf 1925339) (lf 679987)) (node (node (lf 1237015) (lf 15771959336) (lf 1237015) (lf 1237015)) (lf 93089501971846011145191444) (lf 48934106488855) (lf 16980476092)) (node (node (lf 10478020865789331144716) (lf 14362173526) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1548349) (lf 1004422578034032798) (lf 3457321))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (lf 127005875314855) (lf 56629748359175) (lf 893035)) (node (node (lf 96217938927759) (lf 10469531676) (lf 96217938927759) (lf 96217938927759)) (lf 7449468967) (lf 100949364644900102929432590) (lf 8389566565)) (node (node (lf 100615582834835) (lf 12214362166) (lf 100615582834835) (lf 100615582834835)) (lf 93696104730989123407855654) (lf 9076798001593970114710) (lf 8120967233)) (node (node (lf 10671546511) (lf 138553901154406) (lf 10671546511) (lf 10671546511)) (lf 139101174472885) (lf 107598678076773038304280644) (lf 3506485))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (lf 31339370061833) (lf 8486466154191170060422) (lf 16980484269)) (node (node (lf 1543675923) (lf 109961766567966) (lf 1543675923) (lf 1543675923)) (lf 26941189333009) (lf 53331750363153) (lf 16712130743)) (node (node (lf 7896026205551489900690) (lf 126456722931776) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 31339772813353) (lf 14967070875) (lf 3383707)) (node (lf 15100747921) (lf 4228309039) (lf 1062977070777794724) (lf 3293509))) (node (node (node (lf 40134926082057) (lf 100065222246416) (lf 40134926082057) (lf 40134926082057)) (lf 1044931881915941000) (lf 936859236700815496) (lf 15906709681)) (node (node (lf 15944596496389) (lf 15301640227) (lf 15944596496389) (lf 15944596496389)) (lf 12953460881) (lf 6107619411) (lf 8389615675)) (node (node (lf 84122707067016) (lf 1597547) (lf 84122707067016) (lf 84122707067016)) (lf 66524816023593) (lf 6376087639) (lf 3391773)) (node (lf 55528357404677) (lf 12953575613) (lf 9076870067985174806694) (lf 3440975))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408215) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413531813) (lf 565315) (lf 66527500755017)) (node (node (lf 92919001325703) (lf 117657408552976) (lf 92919001325703) (lf 92919001325703)) (lf 1925293) (lf 630851) (lf 129757943038128)) (node (node (lf 10268876947) (lf 98967321215016) (lf 10268876947) (lf 10268876947)) (lf 3557187603) (lf 1794259) (lf 16846119099)) (node (node (lf 10404369013426366930962) (lf 117661166649416) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228358203) (lf 6375989279) (lf 3440927))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 13490495621) (lf 16712016101)) (node (node (lf 9887797121270329483268) (lf 125354526933016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11611185293) (lf 100344827939109294114897932) (lf 2023603)) (node (node (lf 30238650343447) (lf 12080144436) (lf 30238650343447) (lf 30238650343447)) (lf 93091568025198314593222676) (lf 103367511405016791359471638) (lf 7449862207)) (node (node (lf 12684861589) (lf 126458870415456) (lf 12684861589) (lf 12684861589)) (lf 68723839311925) (lf 6510321745) (lf 3244331))) (node (node (node (lf 2617434119) (lf 3506547) (lf 2617434119) (lf 2617434119)) (lf 819750800968704134) (lf 98531217821735768159698950) (lf 1925347)) (node (node (lf 927828394321764486) (lf 126454307012636) (lf 927828394321764486) (lf 927828394321764486)) (lf 11879702695) (lf 16040714439) (lf 8121147495)) (node (node (lf 118207768879239) (lf 125356540198966) (lf 118207768879239) (lf 118207768879239)) (lf 105015642742935) (lf 48934106505241) (lf 3252619)) (node (node (lf 12953313433) (lf 138555109113976) (lf 12953313433) (lf 12953313433)) (lf 139100905906333) (lf 107598678076773038304034852) (lf 3506487))) (node (node (node (lf 40133852209159) (lf 3383707) (lf 40133852209159) (lf 40133852209159)) (lf 89464347826477860678582280) (lf 48933703852101) (lf 1957999)) (node (node (lf 12013707411) (lf 15771877406) (lf 12013707411) (lf 12013707411)) (lf 106114751783081) (lf 14027448465) (lf 2039929)) (node (node (lf 48929945346057) (lf 13422362691) (lf 48929945346057) (lf 48929945346057)) (lf 66524816023607) (lf 68725718605853) (lf 3293455)) (node (lf 303139) (lf 106115691372719) (lf 108203214782563847118569510) (lf 3408201)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (lf 125906229469349) (lf 1614019) (lf 66527500738601)) (node (node (lf 110510650499205) (lf 138548129792016) (lf 110510650499205) (lf 110510650499205)) (lf 1417261) (lf 1679555) (lf 958515)) (node (node (lf 99516071190661) (lf 13087604776) (lf 99516071190661) (lf 99516071190661)) (lf 12282405043) (lf 14161584277) (lf 8389501021)) (node (node (lf 981871590655615122) (lf 13422649416) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685107379) (lf 123710025162911) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3506535) (lf 11074117765) (lf 11074117765)) (lf 88858040197222780681601030) (lf 15369543813) (lf 136904835899561)) (node (node (lf 17043571204103) (lf 138548666662936) (lf 17043571204103) (lf 17043571204103)) (lf 1433647) (lf 13758931085) (lf 1859795)) (node (node (lf 47832447000599) (lf 123157382692916) (lf 47832447000599) (lf 47832447000599)) (lf 99517749035156) (lf 122609976533143) (lf 1024065)) (node (node (lf 34636696870927) (lf 138553498501216) (lf 34636696870927) (lf 34636696870927)) (lf 68723570745373) (lf 1859683) (lf 3522861))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (lf 26940786663461) (lf 127008023060679) (lf 68726792429613)) (node (node (lf 44533509398541) (lf 10603487262) (lf 44533509398541) (lf 44533509398541)) (lf 11745419407) (lf 8781650092566125265038) (lf 974935)) (node (node (lf 118209782145171) (lf 138550679928886) (lf 118209782145171) (lf 118209782145171)) (lf 855784546461073558) (lf 66526963769369) (lf 3350935)) (node (lf 15101075615) (lf 1564735) (lf 130307766132901) (lf 3350935))) (node (node (node (lf 40133315338245) (lf 3539327) (lf 40133315338245) (lf 40133315338245)) (lf 128104984289445) (lf 99135754527523827993837576) (lf 16040911055)) (node (node (lf 12013756563) (lf 12080021539) (lf 12013756563) (lf 12013756563)) (lf 106114751766697) (lf 14027432081) (lf 16712122600)) (node (node (lf 10330573028832560988180) (lf 15033172035) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 35737953542185) (lf 1826911) (lf 3408153)) (node (lf 1351717) (lf 105015642808479) (lf 131407143526599) (lf 3539273)))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 1613893) (lf 128108608659657)) (node (node (lf 110512261177481) (lf 98966247473176) (lf 110512261177481) (lf 110512261177481)) (lf 4094009381) (lf 1794255) (lf 1007667)) (node (node (lf 12147990677) (lf 125355600674856) (lf 12147990677) (lf 12147990677)) (lf 12282388627) (lf 14094467220) (lf 16980590828)) (node (node (lf 1286173) (lf 123159664394326) (lf 1286173) (lf 1286173)) (lf 16845889723) (lf 1008928926708973726) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (lf 96218610196615) (lf 43435608825863) (lf 15638012073)) (node (node (lf 9961593105864873598982) (lf 98966515908636) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7449485359) (lf 7449731143) (lf 8389599349)) (node (node (lf 47830836371463) (lf 136351522422836) (lf 47830836371463) (lf 47830836371463)) (lf 31339772796967) (lf 1108007568553951382) (lf 8389599329)) (node (node (lf 86441664369572064459407374) (lf 138553766936676) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 139100906021021) (lf 1876069) (lf 3375413))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (lf 57727649128487) (lf 127008023044231) (lf 15906676941)) (node (node (lf 11879456905) (lf 105563719991326) (lf 11879456905) (lf 11879456905)) (lf 16040452239) (lf 53331750395977) (lf 7986667575)) (node (node (lf 118209782145159) (lf 117660629778496) (lf 118209782145159) (lf 118209782145159)) (lf 1107989974220062870) (lf 104576584825608357357961242) (lf 3482023)) (node (lf 15100780689) (lf 4228341815) (lf 1062977070778040484) (lf 3522881))) (node (node (node (lf 22541666230281) (lf 9663963152) (lf 22541666230281) (lf 22541666230281)) (lf 8560081976655523119240) (lf 128106595147913) (lf 16040960233)) (node (node (lf 15944596496403) (lf 13422362659) (lf 15944596496403) (lf 15944596496403)) (lf 106114751733905) (lf 15101206673) (lf 2056315)) (node (node (lf 10268893333) (lf 15435874371) (lf 10268893333) (lf 10268893333)) (lf 66524279119913) (lf 53332690001951) (lf 3522841)) (node (lf 55528894308389) (lf 35738356260913) (lf 8781695141208057757862) (lf 3293515)))) (node (node (node (node (lf 2483200005) (lf 3424613) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 13758963909) (lf 15638257833)) (node (node (lf 15944059559941) (lf 13087473688) (lf 15944059559941) (lf 15944059559941)) (lf 11879686309) (lf 1053962173398220994) (lf 111830139851395718072385586)) (node (node (lf 17044108140563) (lf 136350717116456) (lf 17044108140563) (lf 17044108140563)) (lf 93091568025198314593337380) (lf 52232641470535) (lf 1007727)) (node (node (lf 10478164998020038606868) (lf 15772336214) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 33539064504349) (lf 1843297) (lf 3506473))) (node (node (node (lf 2617319431) (lf 3309935) (lf 2617319431) (lf 2617319431)) (lf 127004935774343) (lf 56630687948871) (lf 909419)) (node (node (lf 113811198713999) (lf 109961632350236) (lf 113811198713999) (lf 113811198713999)) (lf 4228243471) (lf 14027448519) (lf 8389566517)) (node (node (lf 118207768879251) (lf 13087719478) (lf 118207768879251) (lf 118207768879251)) (lf 93696104730989123407855638) (lf 53332287348809) (lf 3162371)) (node (node (lf 122606218076311) (lf 16643981419) (lf 122606218076311) (lf 122606218076311)) (lf 139101174472877) (lf 107598678076773038304280612) (lf 3522869))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 57728186064937) (lf 8486466157489704943750) (lf 15906480301)) (node (node (lf 1812111379) (lf 117658348077086) (lf 1812111379) (lf 1812111379)) (lf 35737416605737) (lf 12396644407632502292496) (lf 16577781975)) (node (node (lf 7896026205551489900678) (lf 12885778496) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 31339772813337) (lf 14698569883) (lf 3490055)) (node (lf 15101075609) (lf 4228309023) (lf 1892455) (lf 3342661))) (node (node (node (lf 79791760533807327459983364) (lf 105562780467216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 483375) (lf 8560226109437932765320) (lf 130857723298000)) (node (node (lf 29139004497941) (lf 15435874339) (lf 29139004497941) (lf 29139004497941)) (lf 7084346957107568115856) (lf 5839151123) (lf 1007675)) (node (node (lf 1269787) (lf 16643981379) (lf 1269787) (lf 1269787)) (lf 66524816023577) (lf 52232909938719) (lf 3440925)) (node (lf 55528894275589) (lf 12953575601) (lf 1908841) (lf 3539279))))) (node (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (lf 95119098552453) (lf 581699) (lf 66527500754985)) (node (node (lf 110511187370119) (lf 123154966773776) (lf 110511187370119) (lf 110511187370119)) (lf 1532079) (lf 647235) (lf 974965)) (node (node (lf 10537312403) (lf 100066832859176) (lf 10537312403) (lf 10537312403)) (lf 3959873587) (lf 1728659) (lf 1135045110511911098)) (node (node (lf 120407194837147) (lf 123158724870216) (lf 120407194837147) (lf 120407194837147)) (lf 4094124083) (lf 123710025195735) (lf 3490079))) (node (node (node (lf 11074084997) (lf 3408231) (lf 11074084997) (lf 11074084997)) (lf 56627600613383) (lf 125907571875973) (lf 15638241481)) (node (node (lf 774704907479523460) (lf 126454038577176) (lf 774704907479523460) (lf 774704907479523460)) (lf 15906218149) (lf 14027432133) (lf 2056419)) (node (node (lf 47830836387863) (lf 13087703092) (lf 47830836387863) (lf 47830836387863)) (lf 103915996881045) (lf 103367511432038939215052822) (lf 14093861976347205419070)) (node (node (lf 846763051944411276) (lf 15033262176) (lf 846763051944411276) (lf 846763051944411276)) (lf 33538661785629) (lf 12986944728738600517712) (lf 3309867))) (node (node (node (lf 4764917767) (lf 3539315) (lf 4764917767) (lf 4764917767)) (lf 1035923583082487942) (lf 118211393167559) (lf 2056427)) (node (node (lf 927837190414786694) (lf 10469859356) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819243183) (lf 13893165199) (lf 8121147479)) (node (node (lf 118209782161559) (lf 126456051843126) (lf 118209782161559) (lf 118209782161559)) (lf 135802505322663) (lf 66526426882073) (lf 3260675)) (node (lf 15100797081) (lf 7084401006900703232156) (lf 130307497681093) (lf 3522871))) (node (node (node (lf 40134925950983) (lf 3408255) (lf 40134925950983) (lf 40134925950983)) (lf 89464347826477860678565896) (lf 99135754527527676485877828) (lf 7449927759)) (node (node (lf 14161191059) (lf 136350046027806) (lf 14161191059) (lf 14161191059)) (lf 11879702697) (lf 123709085556937) (lf 8121032793)) (node (node (lf 48932092846089) (lf 13423370312) (lf 48932092846089) (lf 48932092846089)) (lf 31339772715033) (lf 53332555702301) (lf 3408145)) (node (lf 319523) (lf 106115691372703) (lf 108203214782563297027211302) (lf 3424585)))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (lf 125905424130181) (lf 1630403) (lf 57731139051561)) (node (node (lf 110511187370117) (lf 86871619387416) (lf 110511187370117) (lf 110511187370117)) (lf 3288703013) (lf 1794253) (lf 974931)) (node (node (lf 10268876933) (lf 109962437656616) (lf 10268876933) (lf 10268876933)) (lf 12550840499) (lf 1720516) (lf 8389500989)) (node (node (lf 981886983952629915) (lf 15772221512) (lf 981886983952629915) (lf 981886983952629915)) (lf 12685107355) (lf 123710025097375) (lf 3326245))) (node (node (node (lf 13221601413) (lf 3539303) (lf 13221601413) (lf 13221601413)) (lf 88859811084653856798556166) (lf 8412634141899923931268) (lf 128108474212521)) (node (node (lf 25840603766799) (lf 86871887822876) (lf 25840603766799) (lf 25840603766799)) (lf 3288719399) (lf 15906480269) (lf 1859763)) (node (node (lf 30238650327059) (lf 125356405981236) (lf 30238650327059) (lf 30238650327059)) (lf 846776247694688404) (lf 135804653068439) (lf 991329)) (node (node (lf 10551960982613777399830) (lf 126459138850916) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 106115557187765) (lf 6913040483) (lf 3457327))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (lf 31338833174565) (lf 118210990497927) (lf 13429720636300764741676)) (node (node (lf 10035244958226898321416) (lf 92369580261406) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 16040452263) (lf 1712209) (lf 974903)) (node (node (lf 100615985488007) (lf 12885450816) (lf 100615985488007) (lf 100615985488007)) (lf 1107989974220161190) (lf 66526426767385) (lf 3391749)) (node (lf 12953297049) (lf 35738356211743) (lf 128108474179749) (lf 3375425))) (node (node (node (lf 22541666164741) (lf 83572547584016) (lf 22541666164741) (lf 22541666164741)) (lf 128104447385737) (lf 99135754527527676485877768) (lf 16040911023)) (node (node (lf 14161240211) (lf 12214255651) (lf 14161240211) (lf 14161240211)) (lf 11879686313) (lf 15101206729) (lf 2040054)) (node (node (lf 84628054252196339615170568) (lf 15033983072) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953542169) (lf 6510338139) (lf 3424537)) (node (lf 29140078370853) (lf 864796144299262110) (lf 131407143297191) (lf 3162443)))) (node (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (lf 810742502202318980) (lf 55530505183301) (lf 128108608659625)) (node (node (lf 110512261243017) (lf 100065759117336) (lf 110512261243017) (lf 110512261243017)) (lf 7315234853) (lf 1925327) (lf 811091)) (node (node (lf 12147925125) (lf 126455112319016) (lf 12147925125) (lf 12147925125)) (lf 837769598330101906) (lf 1605780) (lf 139105000063164)) (node (node (lf 33537051025429) (lf 125358687682646) (lf 33537051025429) (lf 33537051025429)) (lf 16845856923) (lf 1008928926708908190) (lf 3375401))) (node (node (node (lf 7231862348606289805445) (lf 3211631) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338443943) (lf 56630687899719) (lf 136904835670185)) (node (node (lf 96216999387271) (lf 100066027552796) (lf 96216999387271) (lf 96216999387271)) (lf 4228243495) (lf 5302181903) (lf 8121131109)) (node (node (lf 47832447049751) (lf 138550545711156) (lf 47832447049751) (lf 47832447049751)) (lf 31339772698647) (lf 1108003719927611542) (lf 8389599297)) (node (node (lf 10671579279) (lf 15772467302) (lf 10671579279) (lf 10671579279)) (lf 106115557138605) (lf 59930430971941) (lf 3391797))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (lf 31339370061861) (lf 7896134315035445444742) (lf 15906676909)) (node (node (lf 14026940553) (lf 10603749406) (lf 14026940553) (lf 14026940553)) (lf 8781505959783715618958) (lf 44535388905489) (lf 16712130791)) (node (node (lf 6715326495144419672198) (lf 123158187999296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9076653868811560468630) (lf 14967070931) (lf 3514795)) (node (lf 15101075613) (lf 4228341791) (lf 1044961022799544484) (lf 3547567))) (node (node (node (lf 40133852274697) (lf 92368640737296) (lf 40133852274697) (lf 40133852274697)) (lf 1044928033423917192) (lf 128107132035269) (lf 16040960209)) (node (node (lf 29138736029715) (lf 14362001443) (lf 29138736029715) (lf 29138736029715)) (lf 12953460905) (lf 8265082710607389065360) (lf 1024123)) (node (node (lf 10268893321) (lf 15436636262) (lf 10268893321) (lf 10268893321)) (lf 66524279119897) (lf 6510338127) (lf 3244315)) (node (lf 55528088969221) (lf 11806208975238779568176) (lf 9076843046387410583718) (lf 3342667)))) (node (node (node (node (lf 4630683653) (lf 3457381) (lf 4630683653) (lf 4630683653)) (lf 30239724216359) (lf 125907840344261) (lf 136904835915977)) (node (node (lf 24740957921293) (lf 109961363914776) (lf 24740957921293) (lf 24740957921293)) (lf 12685025453) (lf 1679437) (lf 2056439)) (node (node (lf 30238247673875) (lf 138549740404776) (lf 30238247673875) (lf 30238247673875)) (lf 93091568025198314593337364) (lf 103367511432038939215151174) (lf 909407)) (node (node (lf 10478164998020038557708) (lf 136353804124246) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 68723570860085) (lf 6510338137) (lf 3522857))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (lf 100617059360903) (lf 56630687883271) (lf 876643)) (node (node (lf 113811198697607) (lf 117658213859356) (lf 113811198697607) (lf 113811198697607)) (lf 7449600047) (lf 14966989007) (lf 7852564533)) (node (node (lf 100615985504407) (lf 109963377180726) (lf 100615985504407) (lf 100615985504407)) (lf 93696104703966975552176150) (lf 66526963769431) (lf 3187075)) (node (node (lf 8191210140077751713934) (lf 16644923512) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139101174472861) (lf 107598382910851810972958756) (lf 3359031))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 89464347826477860678582308) (lf 1646665) (lf 139104127590605)) (node (node (lf 5570256915) (lf 123155906297886) (lf 5570256915) (lf 5570256915)) (lf 26941055115281) (lf 123709085573321) (lf 16577781943)) (node (node (lf 7896026205551422750854) (lf 15772155968) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279136309) (lf 16846119067) (lf 3178761)) (node (lf 15101075601) (lf 4228243487) (lf 108203214782563847118798918) (lf 3211591))) (node (node (node (lf 79791760605864921497911300) (lf 9664225296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736881380318609442) (lf 1044945627757707400) (lf 130857723297968)) (node (node (lf 29138736029701) (lf 1925155) (lf 29138736029701) (lf 29138736029701)) (lf 1466419) (lf 6107586579) (lf 8255135803)) (node (node (lf 17044376608787) (lf 16644595832) (lf 17044376608787) (lf 17044376608787)) (lf 66524279021593) (lf 6376087583) (lf 3490077)) (node (lf 88253503491431971867082756) (lf 12953559217) (lf 66527500755045) (lf 3293521))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x271e21b853d0a3d 0xd361a686a506a9 0x206a1aac30d06a1 0x1a3c29049c990be) (w 0x1d6c40185218a4e 0x1a3e0b885278ed6 0x1f8c4e5c8651005 0x18242368521139b)) (q (w 0x1a6419f49cf886e 0x1d5c41587c50bc6 0x1484404880b0eaa 0x1b5421b8609044a) (w 0x274643287be8eab 0x5b419e89d38ed6 0x217c42e49d58602 0xf6c10f833a90bb))) (q (q (w 0x1e2c3d2820104fe 0x1cf43a1873f0e8a 0x17ca100c6cf000a 0x3624ebc6a50d5e) (w 0x2e624e80a90172 0x14443298033085d 0x141438087150a1e 0x276e071818a93b3)) (q (w 0x148c4eec9cb0ed5 0x1dc2a2817113bf 0x1a4434d852293c3 0x2796354851093c7) (w 0xc0419e49e78e2a 0x4a4f5c13713d3 0x218a4f6c103021a 0x4dc29249ef90ca)))) (q (q (q (w 0x14cc351853893e3 0x14e62c584470a67 0x27ce08b84250a25 0x3f418f49f58d52) (w 0x1a2c1b783a313ef 0x1a7c38a49f98d36 0x27f60e688e893f7 0xa2a4ffc9ad12c6)) (q (w 0x177a1f1c3e307d2 0x217c3bd4a018b5e 0x280e08885108ef7 0x26ac47381cd12c1) (w 0x281e42c87f0940b 0x28260ee81c511bd 0x1a72505c4ef0b55 0x1baa420c75b1082))) (q (q (w 0x1e8a30fc6d70c3e 0x28244ab4a0d90b2 0x28460e388d4941f 0x2022509ca0f03ba) (w 0x1ed250ac82b107e 0x286619d8a1793a2 0x174a50dc6530ba5 0xd7c1904a1d8c5e)) (q (w 0x28862268536943f 0x14ca511c41d0a1d 0x17fc4d14a25889e 0x28a64e887ce944f) (w 0xcaa515c6310de5 0xbb41454a2d8d4a 0xaf415c833a85db 0x28c63df833a945f))))) (q (q (q (q (w 0xc6a50fc301143d 0x248218dc3250d1a 0x44449a43258222 0x28d6329871a9467) (w 0x5ea51bc6ab0e2d 0x1d5c3bf4a398222 0x1e9c40887f48eaf 0x28ee13f84890eff)) (q (w 0x261451ec6d90ddd 0x290636d86ee947f 0x290e08483110655 0x1002522c1090025) (w 0x113c0094a4785ee 0x292e1dd87189493 0x1ea613f874d0f51 0x28661af8a19143d))) (q (q (w 0x29363db885f1099 0x2862527c5030a21 0x9da50cc3010d92 0x8e41a64a5180b6) (w 0x1a642e04a5387ce 0xf0e1e1871894ab 0x120252bc7030515 0xa2a52cc47f094e)) (q (w 0x217c3db4a5b853a 0x297e4bf801294bb 0x1eea530c6590e35 0x113c29b4a63902a) (w 0x299e119834c94cb 0x24b4534c1dd1245 0x29262078a4894d7 0x29b64ca81dd12a9)))) (q (q (q (w 0x2892537c6490e35 0x21944124a718b0e 0xd4a53ac81914e7 0x178a53bc6a30d62) (w 0x1c042b04a7994ea 0x1e9e3d3827e94f7 0x29f6311823d04f1 0x19f253fc4c50ce5)) (q (w 0xbbc3424a818956 0x1a7c38c4a838cb6 0xcf43a887c0950b 0x287c1af83010f6e) (w 0x4a3a8c6c90d72 0x1b841a948d991b2 0x18d417b8278950f 0x291608b8a449513))) (q (q (w 0xcea545c5030a69 0x1b5c3754a8d87a2 0x217c3cc45eb8bd6 0x1d644064a8f8f6e) (w 0x175a548c7c70a52 0x281c41b4a938846 0x1f9a503c66b0912 0xf7c13f47e7909e)) (q (w 0x1e44374a9587ae 0x2a5e424874290df 0x1aca54cc0050f4a 0xf041454a9b8e0e) (w 0x2a5c3f94a9d8766 0xc7254bc489000a 0xc341964a9f8602 0x1b342b9851e9543)))))) (q (q (q (q (q (w 0x2a96180833a9547 0xa2a553c6cf06b2 0x1d2a1dac3b5078a 0xc44078474b8e9a) (w 0x1d8442b87ee8e9b 0xa8c14547618912 0xd54196832b07d6 0xc4c35947ef861a)) (q (w 0x202e40a880a9553 0x7d412f4aab8f8a 0x2abe189828a955b 0x19f2553c3d1154d) (w 0x1482558c6830542 0x1b544f54ab39556 0x19f4558866293d7 0x2ad6555833e9563))) (q (q (w 0x1dd23f5c8150fd5 0x1d0c00247758eb2 0x1d6c51847438e8a 0x28c63b681728e8b) (w 0x2ade16582c50801 0x198a55cc4f70cf9 0x2aee33f86830952 0x5c255ec60f08d9)) (q (w 0x1ec55e4abf80ea 0x9045578350957b 0x2b061868328955f 0x1e7a561c30d1265) (w 0x1d643e3479f8eb2 0x2b1611b828a8f8f 0x9fa3acc7590f79 0x1e9413f47bd9532)))) (q (q (q (w 0x2b1e34c833a9533 0xa2a3f9c7f30911 0x61c2b04ac9875e 0x1edc42f876c830f) (w 0x1e62565c1730f6f 0xa8c1954acd9392 0x1fa641f87e8959f 0x2b4603d807710ed)) (q (w 0xd02569c6610ba9 0x1256ac6cf024a 0x2b5239ec73f0e7a 0x272c3da473f87ba) (w 0x1e6e41f879a95af 0x2ad42924ad98ee2 0x24e41bc890695b7 0xd8c1b3890895bb))) (q (q (w 0x213c3b74add95ba 0xe66189839895bf 0xce61a086910671 0xc821a0c12711a5) (w 0x10b42eb4ae18f6e 0x2b9601a801295c7 0x98a573c0ff02e5 0xcfa574c1f50c1e)) (q (w 0xc7a3adc75b0f7e 0x1a1c3dfc77314c6 0x2bae216851694c7 0x2ba2576c0f30a29) (w 0x15cc4884aef80f6 0x141c18a86b295e3 0x2bd6432879695e7 0x31a56dc6d515b5))))) (q (q (q (q (w 0x2aac29240c7859a 0x2b2257bc6d50686 0x285c18f4ac9876e 0x2bee20a851695f3) (w 0x206257ec5030a25 0x1a642de4aff90ca 0x2bda581c3211603 0x19fa57bc3dd026e)) (q (w 0x1482582c6830952 0x2c1e2a284370b06 0x2c2629286970bbd 0x1bca585c1cd11a5) (w 0x1a8c2874b0d8c4a 0x2c4620a8b0f8dde 0x1c5c355829d0651 0x27740b54b138542))) (q (q (w 0x144258acb0713bb 0x3cc0b54b178212 0x105443285130ed6 0x160c58389cf1006) (w 0x273e2a2807b024e 0x1bbc58cc6a31616 0x24fc51e89411637 0x28ac5208add128e)) (q (w 0x144a58ec3670496 0x291458fc32d006a 0x5240a786a30026 0x25fc1f3834d069e) (w 0x13c406c4b21861a 0x1d405589911116 0x5ac0d9805f00f6 0x2194427876b0f0a)))) (q (q (q (w 0x1a02403c803100e 0x1c9c591c66509de 0x13c423d4b258d26 0x17c03a84151116) (w 0x1dac40c816b0b82 0x1a2c592886310ca 0x201c58385231322 0x16bc2c181270da2)) (q (w 0x60c51d4b258c06 0x13242d54b278302 0x1a044df86731653 0x2c942a2899109de) (w 0xa7410982a51366 0xf841f2828b054e 0x7b44dc89bf079a 0xc3419580f31582))) (q (q (w 0xdcc49a83671296 0x108c2874b2b86fe 0x1ec2a28b14965b 0xa7410c8b2d1322) (w 0x2cac1a786a30802 0x2b0419580f3022e 0x49c18689b90496 0xd9c4a58b2111ce)) (q (w 0x2cbe1bf8373126a 0x2a52598c4ef08f5 0x28404f84890efe 0x66c0d680ce8eff) (w 0x213c3b3877d0efe 0x170440d881d10be 0x1784393843d049e 0x1b4441288630bbe))))))) (q (q (q (q (q (q (w 0x33e30185af0b06 0x6743d2817f0e85 0x21a4393870d152a 0x7dc2f08829109e) (w 0x17042dd824f03e2 0x33c43287791032 0x222c24e80750aa2 0x1a0459180d90ce2)) (q (w 0x107433180a905d2 0x1340298b31082a 0x3cc52281170072 0x25f44bf89bf137a) (w 0x23241b989351202 0x13bc35d85af0dee 0x27142c189b30c06 0x33e1bf89b90da2))) (q (q (w 0xcb428984250431 0x273c4c88b2d019e 0xf941a6834f0d46 0xeec1dc8ac9076e) (w 0x2c844738b2f0736 0x26e44b089bf0496 0x252c1b98935061a 0x33e1b3837f163a)) (q (w 0xa2c0cdc2111581 0xf841f28a5f1592 0xd4c1a78155029a 0xc34067899f0dc2) (w 0x26fc4b089351296 0xd9c1bf8373163a 0x5340cd8a5e819f 0xa2c564835302aa)))) (q (q (q (w 0xd3c1f089bf07ca 0x21a20cdc30d0dbe 0x13bc2404211909e 0x564026824f8c36) (w 0x66c1f3816101c2 0xc3436f834f06a6 0x28343c8455192c2 0x604160823104fe)) (q (w 0x6cc0d7872704c2 0x1a4c3c288690f3a 0x1dcc291884f102a 0x26f40b588070ede) (w 0x1d9e2c186cd1202 0x183c3b381151191 0x264401c807b0a8a 0x3842a889b302b2))) (q (q (w 0xa94195821301e6 0x267c56081ed053a 0x2b24145828d0336 0xf9c1f083e511ce) (w 0xd4c1a7811b079a 0x24d44a5830d0dbe 0x17740b089bf12c2 0x1b5c30c86ec8337)) (q (w 0xa0414183ee8aa3 0x2400381588ecf 0x1dfe51e89408ef3 0x66a3d2c58b0a61) (w 0xdfc1b980cf0aa2 0x28f449540cf86ce 0x297c01a8afc8337 0x8fc1658351029a))))) (q (q (q (q (w 0x26fc196832b1592 0x14c240dc6e1061a 0x206a431c5090b0e 0x14da40dc935022e) (w 0x2836370814d0a16 0x1b8454ac5030a6d 0x2cbe0a68a5e963b 0x206c58e8b3380ae)) (q (w 0xdcc5208961133e 0x291240dc0cf06fe 0xcac4bf8b2b0486 0x2b2418683e711ce) (w 0x26fc1b989350596 0x273c4c84b1d86fe 0x56410c8507165a 0x16740e68a050ef2))) (q (q (w 0x258428c81610496 0x141c52f4b2b8546 0x2cde2828190966b 0x2b241208b2b1371) (w 0x15c522832d0656 0x25844bf89bf06a2 0x29142884b2b861a 0x2bd44014b3992fe)) (q (w 0x1ec3048b0704c2 0xa7410c8b2d1322 0x73447381270802 0x8fc5648ac103da) (w 0x8741258b39000e 0x1a8c36f89b9137e 0x258449a8b1d1656 0x206c067837f06e6)))) (q (q (q (w 0x1ec03a8882819f 0xeec4e18ac89037 0x2cee20a85d8963b 0x1bc2067ca41019d) (w 0x2c6c49f4b3d8c56 0x2b743bf89471456 0xd9c1bf894b0496 0xc3c10c83289637)) (q (w 0x154458d4b3f8506 0x33c1b3837f1296 0x1b5c58c8946819f 0x2c64318893e9633) (w 0x1dfe3bf86ef0de6 0x2c661b3837f1296 0x2c6e5648a450655 0xd3c1a983e500b2))) (q (q (w 0x2c6a5a0c30d081e 0x2d0402d8b1b8482 0x29044df830d081e 0x16402d83529687) (w 0xf945998354968b 0x2d041968247042a 0x2cce1868b45137e 0xd541dd852b1535)) (q (w 0x91c14383e5156e 0x16cc5a0830d168a 0x29144df840f1666 0x2d0c22c845b092a) (w 0x2d14520840f0496 0x297a295c45f061a 0xcac56080e10062 0xdfc2954a9b861a)))))) (q (q (q (q (q (w 0x19a451d452b9632 0x2b2454d4b338cce 0x26fc1a7835307ca 0x2c64520830d168a) (w 0x14944cf4b4186fe 0x144c0b384f90a06 0x7b410c803504c2 0xdfc1258a45065a)) (q (w 0x219441f87971012 0xd54412882b0236 0x180c14083e50bc6 0x26e412386cb0b5e) (w 0xdfc520830d0496 0x2c6a0b3c5b5043a 0xc345a289bf081e 0x144c10a8b3484c3))) (q (q (w 0x2c6e5228423065a 0x26ca59ac6970bc5 0x10c413081671636 0x26441868b45081e) (w 0xdfc58c8a410a56 0x1c9a0b3c0cf1682 0x271442786f710d2 0x180c2ef87171052)) (q (w 0xa744d98b230b5e 0x2b245608213054e 0xf841f285830516 0x2c841a688e7079a) (w 0x2912130ca41137e 0xd410c452b881e 0xcb458d85131683 0x91c140852b1637)))) (q (q (q (w 0x10c4125826100b6 0x29044dc830d081e 0xa9414e880684c3 0x2b241958ac101e6) (w 0x49c2c18b070516 0x239c1e683e107ca 0x151402d8b21069a 0x103c130899108b6)) (q (w 0x267c4dc89bf061a 0xedc58d42619482 0x16454d845b0a56 0x1b0436f86e104c2) (w 0x29040b3869f0d46 0x103c1bf824b061a 0x2c62067c0cf1632 0xdcc06789351482))) (q (q (w 0x273423640cf86fe 0x9862d885f282cf 0x33c4b08a4115b9 0x91a067c24b06fe) (w 0x1ac453b83510596 0x2c6634b8528939b 0x20241a1869b0a51 0x20ac41f8b1b8f86)) (q (w 0x256421b85af0bc6 0x17f4318862512a6 0x1c9c34a83429687 0x213c41f88690f86) (w 0x2d0a434c8291056 0x23541ee8b438b06 0x2d0a5a3c11b038e 0x284650883dd026e))))) (q (q (q (q (w 0x1b6c4aa8939044a 0x256c37786c10db2 0x2d0e37980cf1132 0x178c2d786251149) (w 0x160c58d4b498bfa 0x223a58dc3dd026e 0x20fc58d8b4b839a 0x225c1128b491056)) (q (w 0x10dc318889e9693 0x1b6436d88a11692 0x2d2637986ef0d82 0x17825a6c1110659) (w 0x213c40e486990d2 0x2d3e318898e903b 0x1c5a5a8c8151041 0x8444144b538c92))) (q (q (w 0x20fc41542118e4e 0x33c0ee8b489057 0x2bd44124b439686 0x2bd60578b26904b) (w 0x5fc05680af0f79 0x2d260d781b30302 0x251c1ad8a031261 0x229c37786a30db6)) (q (w 0x23a25a1c0cf1686 0x207a5aac9a10b06 0x15445a1481f907e 0x2d5e088832a9687) (w 0xcaa5acc0bb05ad 0x9041a74b5b8d56 0x2d7e39488ac96bb 0x144428b80eb15c9)))) (q (q (q (w 0x22541dd8b5e95cb 0x22b25b0c8ab06ea 0x2d8e34f87290e32 0xc341f28ab7069e) (w 0xdd444a8369112e 0x2d9e1f0828a96cb 0x1ca45b4c71b1159 0xdd444a8ac1054e)) (q (w 0x22a41458369112e 0x2d8c1a783e116ca 0x22541b48897061a 0x1ca44554b6b86ea) (w 0xa2c56082a716d2 0xda444b83e11152 0x2d845b28375112a 0x9c1984b699156))) (q (q (w 0x3841aa4b6d804a 0x2dbe12380130dbe 0x2dbc02b8b6306a9 0x2da4560832b0062) (w 0xc345b08b6516d6 0xdd41b48895112e 0x92c44e88991156 0x2d5a067cb43019e)) (q (w 0x181c4c54b57861a 0x15c1224b618c22 0x2d96329871696c7 0x2522401caff1005) (w 0x296a57fc9bf06d2 0x1442fb4a5b858e 0x2dae088851296d3 0x1abc1944b6f8b9e)))))))) (q (q (q (q (q (q (q (w 0x2dce357832c96e3 0x1a0a5bac3110659 0x2a25bbc62709de 0x1d2c0024b79895e) (w 0x67c04f8b268e97 0x8944dc4b7b833a 0x2dfe2c3853296fb 0x2bc59383ad16f5)) (q (w 0x1e140d981af0162 0x1e4238477d8efa 0x2e0e12183529703 0xcb25c2ca41137d) (w 0x173c10c4ae595ca 0xfbe1c583ee970f 0x7745c4c72d12c1 0x2e3610a832c9717))) (q (q (w 0x2b925c7c2cf069d 0xc344bf81750286 0xd5416583529723 0x194c38a4b93861a) (w 0xcb40138219172b 0x1a7c5198b9782f6 0xecc1458b911726 0x26fc18c824b0782)) (q (w 0x25841b0894b061a 0x28ce5c589c503ba 0x196c1aa869f0e2d 0x2e4c1454b918ece) (w 0x194c38b869f0e06 0xc341948b910432 0x4340ba89bf0496 0xc340e38a330656)))) (q (q (q (w 0x7744b083611296 0x2b92519cb8b138a 0x1782572c30d12a2 0x1b7c5ae4b8b8b5e) (w 0x50c4f68ae49723 0x7741b4893912a2 0xfba4f6ca3306f6 0x280a572c3551726)) (q (w 0xa2c5c98b998d46 0xcb4151895f0766 0x3c21d9c30d0656 0xe2c1c783550d46) (w 0xa8c0e883b30792 0xece186832b065a 0xe2c34f8b970791 0x4c027834d06a6))) (q (q (w 0xcac15180270766 0xc34125817b065a 0x24e408881d112a2 0x7741bd89ed06d2) (w 0x2b3c19643b39466 0x24e41298b4693db 0x28ce5a1895512b6 0x57e004800702bd)) (q (w 0x862567c80b0a51 0x2d1e19689ed16de 0x2d1a5b7ca850ddd 0xd840e3815f064a) (w 0x77418c824b1466 0x1a943518a3d0de6 0x1bbc36d86d70d82 0x94c5084a338766))))) (q (q (q (q (w 0x2d0c4aa895b1272 0x1b043798a3d03ba 0xecc37786db0dae 0x2d0e31282189423) (w 0x5ec19689ed004e 0x28cc5088361064a 0x1bcc37786a50db6 0xece18c824b0766)) (q (w 0x178a3eac7d70fa9 0x28ce21b8a118b5e 0xcac5c987ef15c9 0x1b4451947ef861a) (w 0xa2c153871a9467 0x100419483e107ca 0x2d7c572c30d0776 0x10025a3c2d91152))) (q (q (w 0x2d1c44b4b9785b2 0x33c1bf83691132 0x29044b04b478766 0x29044554b9b968e) (w 0xf941a58b2a973b 0x2e7e21182189657 0x17025d0c32d0a26 0x1aec2d78a7594ea)) (q (w 0x19944d984151716 0x13416b8b2d1662 0x2e84522805300b2 0x1de44dc89cf1322) (w 0x2c8435186df11ce 0x2b241f28b2b069e 0xc344df897f138a 0x92c5ce83b70776)))) (q (q (q (w 0x2c7a4e7c6cd0a32 0xc3408b8b1f8a06 0x267c0aa814d0026 0x95c520897f139e) (w 0x94c5a38b9b04ba 0x273e1d980cf05b2 0x84659182111715 0xb64108824f1371)) (q (w 0xacc3258b269643 0x20840d981af0b7a 0x205421986970f0a 0x1dcc2908523109e) (w 0x15140b588070ede 0x26cc35d8b211322 0xa3415282a70426 0xf841f285830516))) (q (q (w 0x23241a788e7079a 0x15c0a78059009a 0xca454d80f3022a 0x46c18686cd0656) (w 0x24044be89bd1156 0x26fc57289c50dee 0x2d443b9428d85b2 0x1dbe0aa8a9a8567)) (q (w 0x2e5c1a4828d133e 0x95c12d89cf1482 0xecc067825304ba 0x2ce212dcb9b168e) (w 0x2e4c1a686a3047e 0xa364df8ac907ca 0x2c8428686f50d65 0x26421a4c9b31662)))))) (q (q (q (q (q (w 0xd24592850d8a8a 0x2d1412189b90b66 0x84c4d98a45009e 0xca407982a5054e) (w 0xb6436685830656 0x239c1e6897f061a 0xf941f0828b07ce 0x29121a4c9bf172e)) (q (w 0x140c1958537168a 0xc341a98349133e 0x2c1a1a4c97f1156 0x8444c88545100e) (w 0x26cc38c89c50dee 0xa9c10981270b06 0x26e44cf80f3054a 0x1b7c370832b0652))) (q (q (w 0xa2c1a4869f0d82 0xf9c1f083e511ce 0xb641468b97079a 0x29044df88ab061a) (w 0x97412b825b1736 0x2d1c1d980cf04a6 0x95e56e88988423 0x96e45583671295)) (q (w 0x56e0ae800d02b5 0x10dc519882b1635 0x18c4312889f114a 0x1b5c45386f30daa) (w 0x225c0e6888f0dde 0x1dfa0aeca3d1142 0x95c12d815d06ce 0x9741298b470422)))) (q (q (q (w 0x33e1d9824b019e 0xd8444b837b1739 0x33e06783790766 0x20a20aec057069d) (w 0xdec5344211909e 0x24da129c0cf06ea 0xec4145425d8e52 0xa1c1e5428d877a)) (q (w 0x16c42f843498502 0xece1f3834c86f3 0x24d41b681dd12c1 0x94e5208253019e) (w 0x24823bfc7d70f11 0x252a3c2c93506d2 0x1e143c4c37506b6 0x24841b08a688f0b))) (q (q (w 0x24e2403c0cf04a6 0x94c1b6835b03ba 0xdfc49a4253900e 0xdcc4554807912a) (w 0x201e403882186ea 0xd9c414ca411241 0x33c1298807112a 0x25fe5208896909f)) (q (w 0x201c427837306b6 0x93a067c0cf04a6 0x2d04196425388a2 0x279c358865b0ca6) (w 0x213e0888a030a2e 0x273e47481371299 0x291638a86a70bb1 0x1c1a063c055018d))))) (q (q (q (q (w 0x190c33947078c8e 0x1176207845c8ce7 0x16ca22cc40f08b1 0x103c22b45b38826) (w 0x10be206842e88af 0x198a22dc40f08b5 0x190c53f46638c82 0x29fe36d835494d3)) (q (w 0x1bb254dc6d90dd5 0x18ec3284ae58db6 0x193e31d864e8ca3 0x8c2116c1e70459) (w 0x79c117423183ce 0xc2e0f4830a845f 0x1102280c4090a01 0x101c2224441880e))) (q (q (w 0x110e2038442888b 0x106a0ffc1e503fd 0x18f4335441b880a 0x80e0f282028cd7) (w 0x294a50fc6b9143d 0x22453e4a53829e 0x28ce3008a3294fb 0x28624e3c6d1138d)) (q (w 0x1b3c5464a198d72 0x2c1e0938b06951b 0x2c6a589c3c11625 0x1b7c5574b1b8d9e) (w 0x273635189cc955f 0x2cca4ecc49913b1 0x1b4c4344b218c7a 0x2e600780b890d3)))) (q (q (q (w 0x12100c1e50401 0x1d0400247498e92 0x163a380048e83 0x8a3a3c74f0045) (w 0x1d7402540238ea6 0x1d3e3d0827e8097 0xa6a13fc7a304fd 0x1eb414d47538f56)) (q (w 0xb0e3d782c28537 0xe22185c7b30615 0x1fc424443898f96 0x1e863fa84888ebb) (w 0x1292244c7f70911 0x1ff425d44a58ff2 0x12ee3fd84ba8f47 0x1552280c8010a01))) (q (q (w 0x210c34e4555901e 0x1eb6423869c8f57 0x1e0234ec8450d39 0x217c3a3478190ca) (w 0x1d4e42f87528e8f 0x12921c4c85f0711 0x217c2aa44a590be 0x1eae42f87aa8aab)) (q (w 0x8a3b4c83f0ed1 0x20fc1614023907e 0x1dce40a87728587 0x12a3c3c8150f0d) (w 0x1f5c14d404b902a 0x1d3e42b874e8537 0x9fa3a0c8590e81 0x21643ae427f90b2))))))) (q (q (q (q (q (q (w 0x1e4e42487928ebb 0xc2a3d7c8490fb1 0x20ec002430b9092 0x1d964088764800b) (w 0x1ffa3d9c8110fb5 0x20443a447cb9022 0x1e8640887a08e93 0x4a3c7c7cd0f1d)) (q (w 0x104400944938926 0x103620680128823 0x4a3e6c8f30025 0x100c00947d792f6) (w 0x103e20780128807 0x4a209c4130025 0x1264009448d891a 0x1f6648680128933))) (q (q (w 0x4a3edc9730025 0x254400947f192ce 0x1fde4c180128feb 0x4a3fcc96b0025) (w 0x25dc00947fb927a 0x1ffe44e80128ffb 0x4a400c96f0025 0x2204009480f924e)) (q (w 0x46008849c8027 0x1272005c00b0939 0x2abc1a6400f801e 0x204624789d8893b) (w 0x2c0a05cc0070171 0x28a41fb481583ea 0x171241dc3cf13d6 0x295418e45c583ea)))) (q (q (q (w 0x21c129483f83ea 0x141c21284109087 0x2622422c5110a2e 0x1ef2423c6110c1a) (w 0x7cc424c3050606 0x120a42bc31b063e 0x13bc42cc6270846 0x29744e4883e90bf)) (q (w 0x4452f483f8d7e 0x21964df800b001e 0x22060a1813b14bd 0x22761e781370679) (w 0x8ec479c6df0bed 0xc3c32b83c8921b 0x2dcc198832d0baa 0x27aa1e4c629041a))) (q (q (w 0xc7a493c3dd06be 0x8345ba493d949a 0x13bc31a848092a3 0xa4c2518a3a92cf) (w 0x25ae2de85c10c76 0x148427e84390e85 0x135c252496f8a46 0x192c2b584170142)) (q (w 0x135e105832c894b 0x25ce4a2860b127d 0x25de35a86b71369 0x24ba4bdc4e30b55) (w 0x24ba4c1c6b70d72 0x264a4ecc9290c16 0x6ca52ac9b50c16 0x6cc05881af15ea))))) (q (q (q (q (w 0xe8c1ac883a955f 0xc0457c89ea9077 0x2c0e1e7835915eb 0xc3c591c0310651) (w 0x2c0419e4b25967e 0x1c641508a569657 0x89c3de4a578e36 0xa9c10c4b318442)) (q (w 0x1aac194832b0062 0xcaa599c71b0e32 0x1d0a59cc30f164a 0xc1c4b54b3f823e) (w 0x1aa429b4b478d32 0x2dd61128b8a96a3 0x2e5e0f381e504bd 0x2e6e285814b01e1))) (q (q (w 0x1d2a5cec1290e95 0xcf25d1c06f00c6 0x1ea43a58307023e 0x7dc0f88223043e) (w 0xcf25d2c26704ca 0x2e925d3c11f0612 0xd425d1cba71746 0xc340a98ba587ce)) (q (w 0x2ea64a588e70dc2 0xcf25d5c79b10a1 0x1c0c38c4bad8d36 0x2ec625680a8975f) (w 0x14425d9c035085d 0x2ede2818bb5822a 0x2ee608f80f502d9 0x100a5ddc2250bc5)))) (q (q (q (w 0x14425dec109022e 0x16444324bbf822e 0x54c29a8bc18b26 0x2f0e2818a230dc2) (w 0x113c0a58bbf081d 0x288c5e085310a6a 0x443fa4bc58a06 0x2cfa5e3c00b001e)) (q (w 0x1ec0b84b3f8252 0x28960a88a249793 0x1444212810914be 0x2e725e5c5030a1e) (w 0x5cc5dc817101f6 0x2bb620a8aec973b 0x264403d847102e6 0x1daa5dcc503178a))) (q (q (w 0x1dfc0d74bc593de 0x2f3e0798510979b 0x297a532c15114c9 0x2cba5e8c14b02a2) (w 0x1d3c3d84b2f82aa 0x113429842e385c6 0xa4c32847b18dba 0x106c3a587dc97a7)) (q (w 0x2f5e202801f17ab 0x2d625ecc30d0655 0x54c5454b5987da 0x1d2c3f04bdb8dc2) (w 0x2f7e34c85e297bb 0x2f860aa814d0fed 0x2f8e15882af0671 0x98a5f2c2b10675)))))) (q (q (q (q (q (w 0x178a5f3c1e703ca 0xabc5c54047808e 0x207c4284be9856a 0x1b142d786e90b7a) (w 0xeec5ec4beb8d6e 0x11e022804697db 0x5c45f7c77510a9 0x16bc2dd4bf18dd2)) (q (w 0x2fd603d826297e7 0x11ba5fbc3bb1581 0x20d2222c41b088a 0x2f4e31d8bd30f52) (w 0x1d2c3ee87e10889 0x2fe60798a4e888b 0x11a5fdc44d0be1 0x28425fec6c50b5e))) (q (q (w 0x1ec2374a118d8a 0x300601a840c97ff 0x862601c07b02e5 0x741314c058cb6) (w 0x4400787da980f 0x1bc1334c098016 0x1b841aa4c0b83ee 0x303e08b87f6981b)) (q (w 0x64a608c7eb10a5 0x257c5e34c138382 0x1cec39a8962978f 0x18ec31f85ba982b) (w 0x305e092833e8c7f 0x3066374882b10a1 0x193a60dc011081d 0x17ca419c7a11066)))) (q (q (q (w 0x1fe260ec66f0482 0x2674008800b001e 0x30861f28400983f 0x362611c3e70801) (w 0x2cbc29a40c98192 0x27b45d04c258dc2 0x2e864f983110212 0x1b8422781550a6d)) (q (w 0x309c58b8a5e984f 0x2ca614c50313e6 0x30a44a547638ec6 0x2f445e085329853) (w 0x30b639989609857 0x17ec5be4c2f8e5e 0x30c63698b7496fb 0x11c2619c82504c9))) (q (q (w 0x17ea61ac7710fd2 0x1aa42874c3788a6 0x30ee20c846c9873 0x4a429d87430862) (w 0x2f6261ec11b023e 0x28ea61fc3b9022a 0x30f416f833f060e 0x27443cd87e904ca)) (q (w 0x12245ce876b0ee2 0x232444585670fe6 0xb5c0e081c9043a 0xab417480c10ce2) (w 0x1c041f1828b10ca 0x196c34f86a90e06 0x240438d87190cb2 0x152c4be89bf137a))))) (q (q (q (q (w 0x1c6261ec07b0c1e 0x114c4328c418e02 0x127c5398b751372 0x2e7423784890fc6) (w 0x2edc29d88c90862 0x25f44de89010a06 0x264403d89b30c1e 0x2dd44128262973b)) (q (w 0xcbc4dc81ed044a 0x3cc5ce86a50dba 0x1ec4d9860f02e6 0x105c54b4b9d9322) (w 0x1dc43f484710832 0x46c08f8129173a 0x183c4be89bd1202 0x2a5e4c8807b1366))) (q (q (w 0x2f8c126868d168d 0x27244e88339067a 0x2a5c0b8876d0ed6 0x25f448087230e3e) (w 0x1b3c03d860f0a96 0x15dc2b785791752 0x1cac4e283bb0ada 0x26cc4cf8c2f1322)) (q (w 0x196c38d4b478e5e 0x2f8e0e4888a973b 0x26445a38c4389b6 0x1cbc2bc88e7185e) (w 0x11c420b8488968f 0x27443cd87e91746 0x2a5c0b8876b0ee2 0x26f448087230e3e)))) (q (q (q (w 0x26cc307854b12fa 0x15dc2b6899100f6 0x2d1c2d086cf0ade 0xeec4cf85791752) (w 0x1cbc617872b138a 0x8743b783528adf 0x5cc3b8879b04c6 0x2fb45fb80f303da)) (q (w 0x15de1dd86e1061a 0x89425084190889 0x2e9c238846f0086 0x27443f481b30e7e) (w 0x5c43b587710f02 0x183c2a583dd024a 0x2322222c6cf00f6 0x2f0461e85630382))) (q (q (w 0x1c0432c88650966 0x1112250c7190e36 0x12cc25088e70b4a 0x1c6432c870110ca) (w 0x267c4be89010e36 0x89413144458d9e 0xcbc4dc81ed0943 0x239c5dc86a50dba)) (q (w 0x5cc0b880f3024a 0x204c3ba879f0fce 0x183c2a585a7102e 0x20f433545a180f6) (w 0x1a5405987270eca 0xcf40208225043e 0x27444f781b30e7e 0x4940b8876b0f02))))))))) (q (q (q (q (q (q (q (q (w 0x239a2d2c6cf07ba 0x134444585a50392 0x252c22285a109b6 0x27141dd856f0aee) (w 0x152c307807b0e56 0x1cbc4cf89b31322 0x2f2c4734445985e 0x1cbc4cf856d0af2)) (q (w 0x12d42f1456f888a 0x1b4c2d7860316ea 0xf643de44b5844a 0x305c19c83070612) (w 0xa4c2de4309824a 0xc2434681f104be 0x1f1c3cf89c9182e 0x1ec2184c82f104e))) (q (q (w 0x2e452f43d98a06 0x1c6432d81090e02 0x2ed44df871b0a22 0x1cac4e283bb1446) (w 0xbec02f850313e6 0x267c03a888b09e6 0x15de222872f185e 0x168630183d91371)) (q (w 0x16960b889d30e7d 0x17dc2f882cf0515 0x1c6432d86a70e06 0x19b4432476f8e36) (w 0x169609285a48fcf 0x10c06e8bdd0881 0x5a40d981af03ee 0x1dcc3c382630bc6)))) (q (q (q (w 0x1f14333879b1056 0x89439f88690f86 0xf7409289b90b5e 0x24045e588e707b2) (w 0x1b3c22f899f12fa 0x26cc61485770b42 0x15bc222872f133e 0x186c226848081bb)) (q (w 0x1a5433287268b43 0x27bc10e833d0bf2 0x1dac1ee85a513a2 0x46c5e8817111ce) (w 0x1b3c28189f30a6e 0x219234ac44d0dba 0x1a52409c4e109d2 0x1cac4e246958c36))) (q (q (w 0x2a5e2818a22907b 0x16944738b479782 0x15dc34a89b9044a 0x11142b780dd1852) (w 0x1d022bbc72f133e 0x6bc3ef88c902fe 0x178c3c38441176a 0x1cfc18487c5096a)) (q (w 0x8945a388e707ba 0x16844dc86030b5e 0x1d40b2888b09e6 0x240402f806f00c6) (w 0x1b3c22f897d137a 0x1dba0b2c99f0a06 0x113439589c50776 0xc264df86dd0c36))))) (q (q (q (q (w 0x3d40c080430f79 0x6bc0d981f703e2 0x1e1c13185e302d2 0x19a43cd882b0ee6) (w 0x1cfc43487c30f8a 0x232447383dd024a 0x8945118bb51782 0xc244dc86030b5e)) (q (w 0x1b3c2bb850302ca 0x11142b780dd1852 0x25f44de8901185e 0x376397899f1366) (w 0x254a0b2c7030e2d 0x19bc2fc43098e66 0x14c402c81568883 0x3c60044458a6a))) (q (q (w 0x15de005842e8adf 0x20ba34aca3d01b9 0x274c19c47df8f8e 0x1d143cb486982e2) (w 0x2f9c56685c08e8b 0x178a4e9c1e503d6 0x16bc36982251866 0x1dcc0b44acd8c06)) (q (w 0x2b6656c8170968f 0x2dd617882e90515 0x2e8e46d81c91105 0x2e9e223844f1835) (w 0x27ca5d4c6d31775 0x10842414bb58a06 0x17c416782449773 0x19142d94bcb8bee)))) (q (q (q (w 0x120401484788b67 0x306e084851297bb 0x2d4a591cb230655 0x5542994b538736) (w 0x142c2084c29889e 0x2d761f68b5c9867 0x1a5461ec73312a9 0x311e09288dc988b)) (q (w 0x1c5c5918c050651 0x2dba602c69f0d4a 0x1cac4d08b6f8776 0x37606e8695188a) (w 0x1aec20b864b0b75 0x15342a589908d2b 0x4941e7833c988b 0x312e255842e9893))) (q (q (w 0xcfa626c1ed04e9 0x2a643a48b3f0456 0x119c4b24c4f8f4e 0x313a628c407080a) (w 0x17ac2f94c4f8da6 0x131422c45eb8be2 0x2d9460245e98bd2 0x87408d834c980b)) (q (w 0x3156520890698a7 0x242262bc44d1419 0x166a62cc1dd0e5a 0x7744844c5b9022) (w 0x2414520891d06e2 0x213c4824c5d909e 0x241c0ee890906b2 0x316448f4c5d98ba)))))) (q (q (q (q (q (w 0x1b7c5c14c5998ba 0x3176396891e9707 0x247a5b4c04f16d1 0xcdc2f14c5f8e52) (w 0x29cc28f85210d2e 0x1cbc48e43379396 0x318e35186ee98c3 0x319639786ef1239)) (q (w 0x233a633c5070a21 0x1b6429a81410af2 0x15b462c89130a06 0x2bc662c891315e2) (w 0x1f8c23384150a1d 0x14f421b84db066e 0x7643188877121e 0x241c48b83591212))) (q (q (w 0x1b0436d86d70bfa 0x1bbc37989110d46 0x31644898af1147a 0x31a611f834c95e3) (w 0x31644898af118c1 0x51c53b853695e3 0x2963b080a494ef 0x11623b0c0870821)) (q (w 0x14dc29a8c6b8986 0x243c302891698db 0x1bcc39d891c98df 0xd448482190b9e) (w 0xcac19689ed0776 0x244c35186a516d6 0x2bc4482811118b2 0xeec39d890898e3)))) (q (q (q (w 0x1bbc48e8c591226 0x1cee578890518e2 0x2dac15385d11681 0xcc435586b10e2e) (w 0x2414088873b0656 0xd45c3473b95e2 0x2e1e39a891c9683 0xcb44f68b410de6)) (q (w 0x244c35186a516d6 0x2bc4482811118b2 0x2e7a578c73b123e 0x1bbc5c34b9f884a) (w 0x244c39d891f15e2 0x2dcc2eb473b98b2 0x2e1e4f6821895e3 0x275c1a74c59865a))) (q (q (w 0x31ce59a89c698e3 0x31d632b82130ba9 0x1bb263bc5b10ba9 0xb4c5c74c798c4a) (w 0x31ee5cf8516971f 0xc3436d815d14fd 0x29fe02b824682bb 0xd3c07080570fb1)) (q (w 0x4ac3a54c7d86a2 0x1fcc244896f0242 0x148450a85de98ff 0x320e35587149903) (w 0x3012642ca150bc5 0x241c1ae89050776 0x247c632869f0db6 0x242439d88930e56))))) (q (q (q (q (w 0x11ba602cc610e66 0x140c2874c61886e 0x321e4f68b4098cb 0xc345918c7d17b1) (w 0x3226070851098fb 0xcb2645c3bb18bd 0x29cc5844c7b98f6 0x3ec3a34b099396)) (q (w 0x7ec05180710832 0x12241158a3b0e96 0x5fc0c181810972 0x6cc34a85df1466) (w 0x1dfc4e4882b035e 0xf7440688051012 0x16bc4678b070b06 0x10dc3128915039a))) (q (q (w 0x245c0968a2b121e 0x1b0436b85fd120e 0x23ac37786f31482 0x1cec44989191216) (w 0x2b2415683b91166 0x24441dd891f1236 0x244c645891d147a 0xf8452d40a3980a)) (q (w 0xd34162824683f7 0xca414e8b428773 0x1bbc37986a51646 0x7ee0fd8ac08973) (w 0x2c9410c828107e1 0x2c8c19583290c4a 0x247437786f30d4a 0x1cec449890706d6)))) (q (q (q (w 0x2c96277868494b7 0x290448e871b18bd 0xf941f0828b054e 0x28c48d8a5b1582) (w 0x296e6028913039a 0x28c52d84b90801 0x247c5428c7c8973 0x24741b58729120e)) (q (w 0x1cec4498a5b0972 0x315448e40a38146 0x28c482837706ba 0x2472051c73b1126) (w 0x2b74484837d1482 0x28e39d88930146 0x16aa25cc1551529 0x296e2c5873b89be))) (q (q (w 0x2b760f381e90675 0x21fa5a1c12d0a49 0x133c27a846900ee 0x2d9a602c405080e) (w 0x212a5b3c4011842 0x16c43594c5593a2 0x143c019851098fb 0x5b2646c4031917)) (q (w 0xc446004c8f8eea 0x5b2648c3310656 0x38c2014c9381fa 0x32562ae8c8b0a22) (w 0x18cc4ba8bbb1215 0x102c20385fd0c32 0x2d0c4b44c979056 0x44c21285169933))))))) (q (q (q (q (q (q (w 0xc7c07e88ba9937 0x260438c839b077e 0x1adc30585ba993b 0x1014324865312e2) (w 0x13bc4084c9f8816 0x328e2ad8ca18b56 0x27c2652c4ef12c9 0x17c24f8c409080e)) (q (w 0x2f344064ca78892 0x2fee36e8bfa979b 0x10242038bcd0a51 0x32a6398894e979b) (w 0x32ae008800b0805 0x1cbc4b64cad89c6 0x32c665481dd195f 0x1014203861108d9))) (q (q (w 0x32d636e85369967 0x85a65bc7291301 0xefc38d4cb9854e 0x288636e8a209977) (w 0x2eee20584071775 0x32b265ec3bf0e31 0xf0c0c84cad89d6 0xcbc355830f0622)) (q (w 0x145a65fc3bb192a 0x3b41954cc19802 0x144a076c3bb1982 0x114c5e54cc18846) (w 0x32dc0768cbe9987 0x1c644c040ed977a 0x6441c783970e52 0x38c20180e30226)))) (q (q (q (w 0x6f40ab4cbf992a 0x25d41ec8a2101d2 0x32c430585ff12ca 0xefc65b40e98a06) (w 0x33164f28718837b 0x6f60de87291302 0x1aa441187591939 0x279c2888965193e)) (q (w 0x1ae4180836b108a 0x3a464c4c9d8e12 0x207c38585bb0dce 0x1ed43dc89cb1082) (w 0x32744c083ab063e 0x101c0de88bb01fa 0x1b2420584050812 0xc04658889b06d6))) (q (q (w 0x3b449286b91276 0x1c5a074ccbf12e2 0x7340c740ed877a 0x260451a838f077e) (w 0x3a4397896d0e52 0x1cdc4a740e9992a 0x6f66028ca4831f 0x642074c0e91951)) (q (w 0x1c641c781930386 0x64e2018c8b0d52 0x64e0c9873312d9 0x2102385c9c90b85) (w 0x102c20486f50d9e 0x253c64a81929177 0x1c643818c128327 0x64e0c98c95077e))))) (q (q (q (q (w 0xc84602c7591045 0x102c20281f50b86 0x327635185129933 0x6441c783970e31) (w 0x14da0c9cc950326 0x144264ac5350986 0xc7a64fc0e301de 0xcf2420c8410f6a)) (q (w 0x3296180812506ba 0x25b20c9cc9f0325 0x327e0c989810e56 0x2eea65fc72d129d) (w 0x32b2663c6d30c12 0x1fa42364cad92f2 0x64c39689809993 0x64c0ee894e8327))) (q (q (w 0x15144b44193993e 0x20b43f5846d147a 0x25d44858bbb00f6 0x259437985510c66) (w 0x1b3c20284071456 0x332e2268968993f 0x25f40c98c9f1135 0x32920c9c93b01d2)) (q (w 0x17f43794c9f87ba 0x3a44be8193194b 0x64e281853081d3 0x333629880590a69) (w 0x14da667c7870f89 0xf3c4a74cd180ae 0x4dc36a81d7179a 0x2f362b685aa879f)))) (q (q (q (w 0x1a7c21784ab0e29 0x117c3778b0f19a7 0x194c32c842e961f 0x335e4f3851719ab) (w 0x28d41c781a30321 0x344088cd7161e 0x5c20d1c45f000e 0x21fc1b18b0f80ee)) (q (w 0x1dd40e681cb129e 0x4b42a28b43101a 0x335e36a8409080e 0x335c66cc1c71135) (w 0x32fe0ee8cbe99af 0x15b42ad83cf0319 0x16aa0bec8d702fa 0x20243f4817d037a))) (q (q (w 0x32fc44d85451686 0x101c0d1898119ae 0x25b436a800d0812 0x28ac4b2417d92d2) (w 0x24ec0748a3d02fa 0x63621185d282fb 0x331c416880b1545 0x68e29e8409080e)) (q (w 0x14f420484071545 0x21fc17c8682837b 0x177c26784db0cca 0x102c202840708ce) (w 0x179c10e8278879f 0xbe404086830cca 0x101c26784db10fe 0x20244158c970816)))))) (q (q (q (q (q (w 0x253a233c6d5037a 0x253a2f3c2f70e66 0xe3c1c98aa70802 0x834104828b124a) (w 0x9e413d821d046a 0x179c300897112f2 0xf3c233846900be 0x1f1c3f4882b192e)) (q (w 0x242c0de880d1012 0x28ac4b2853d0346 0x1b540748405080e 0x25d449d8a3d12d2) (w 0x6420bec17d0aa2 0x14420d1c7030abe 0xf3e28181bd8216 0x25f2233c4e10905))) (q (q (w 0x1442234c17d0e5e 0x1844374455d8aba 0xe3c65181908bcf 0x3a400681a30e32) (w 0x253a074c46912da 0x25f4074873103ae 0x3a6234896d02fa 0x64634f86a91999)) (q (w 0x68e0d78ccf0679 0xc7a234c58d1449 0x30446594aa78602 0x32da608c6110dd2) (w 0x3a60be897d01d2 0xf220bec2f70d09 0x8342ea86530222 0x59a1e4c1dd03a2)))) (q (q (q (w 0x150c4f8861100f2 0x140c211896912ca 0x242c0888a030a2e 0x76c46b887f0792) (w 0x1b242028407038e 0x3cc4f341679276 0x26043ba865302e6 0x304423686b50fda)) (q (w 0x101c2a7861100f6 0x14420843c9880a 0x2a4c01384790a0e 0x13bc42f8423165a) (w 0xdac36483c912ca 0x1fb60e6818e8793 0x9ec139804f0135 0x1cdc4a782f703be))) (q (q (w 0x194c4c08a9315c6 0xf24485820d0baa 0x59e49d81671136 0x25a41e4c5031659) (w 0x30462a7854712ca 0x280a64bc00f1959 0x150c4b48ca38a06 0x32fe2118516995b)) (q (w 0x1ab45014ccf8222 0x4946474cd782ce 0x1fb437488d710aa 0x181438a89810d6a) (w 0x143c4b280f30b8e 0xdac6088b2d0a22 0x16c44ba8cd71136 0x1b240b386a70d5a))))) (q (q (q (q (w 0x76c43f41679276 0x32cc03d80791136 0x32b444d45c792ca 0x20b43f585c70a9e) (w 0x25d44b2890b198e 0x59c30986270c52 0x77465441679276 0x21fe28384108fdb)) (q (w 0x40c188850b01e1 0x29c400740f1827a 0x1f1c39f4a718a72 0x242c5dd8225105e) (w 0x93c4b385fd12ea 0x235c538804d0902 0x2ef420e844f08d2 0x13bc28185110a1e))) (q (q (w 0x153c2a3896512d2 0x25e43f6889b06d6 0x2eea127c93b0d92 0x29c636483691832) (w 0x27c444d81c711ad 0x27c620484071686 0x27242e081ed04ed 0x16c4b489f1100a)) (q (w 0x242c31a8967089e 0x94c4ba85ff14e2 0x1adc364840b080a 0x117426185aa9777) (w 0x323e17b8ca89823 0x19242f78c4d0b85 0x102c2028b250d06 0x323c608863509de)))) (q (q (q (w 0x272428c8bbb12ce 0x1b2427789f1100a 0x18343744c118d6e 0x30444858c4d86d2) (w 0x1b244f889cb1096 0x446004c118d6e 0x2c942c3827b0956 0x18d44bc8c8f0b56)) (q (w 0x29c44858967088e 0x17fc27785a112ea 0x30444b485a112ea 0x2eee27786b71776) (w 0x2ef62018bbd18cd 0x93c5dd80290112 0x304649d816712e2 0x25a4647c5031441))) (q (q (w 0x272c0b88b430236 0x2154425889b0eea 0x29c437487ed12ea 0x304448583690c1a) (w 0x10242038bbb00be 0x59c4b886b70d92 0x332a5ddc93b049e 0x272c23c889b1686)) (q (w 0x25d4425861b0fda 0xda43068a710dd2 0x1b2420484071216 0x2ef2538c4ef0d6e) (w 0x18d424180890122 0x24ec2778bbb14e2 0x29c6127816712e2 0xdac4a781dd1135)))))))) (q (q (q (q (q (q (q (w 0x2eee36486e906ca 0x1dc44d81dd031d 0x1f2c41a84dd0ca2 0x1214243878d0f1e) (w 0x171c0ff418f8b3a 0x31442368297031e 0x27243f585c10b76 0x182c5dd884d10a6)) (q (w 0x1adc1278a7112ca 0xc203816712e2 0xc6449d840b080a 0x59e0078caa8007) (w 0x325a0b2c65302c9 0x31320c7c4e312f2 0x25e40b341ff8d92 0x93e2838cc082cf))) (q (q (w 0xc7a14bc58714f5 0xe6c07989f115ae 0xa5c38c851112d2 0x141439489810e02) (w 0xd7c18086c901d2 0xc49286b91276 0x1a0c31a890a852f 0x59c17486711932)) (q (w 0xa344b8842f031e 0x1c6432486530956 0x1a0a202c9790e2a 0x63c0b385ab0992) (w 0xe6c2fe871b0956 0x1ed4425831f0dd2 0x101438188bb16ea 0x1444645850f01e6)))) (q (q (q (w 0xd7c18086c912f2 0x87457b44058d72 0x132c1fd88d705ae 0xba433885ab0b1e) (w 0x1964146818f02ce 0x140c38a871912d2 0x26044a784050d52 0x25e420387290e62)) (q (w 0x249414b83010812 0x103a0c7c93b0006 0x112423c4297999a 0x51409e8c8c880b) (w 0x226c4b485030a66 0x12f44b2854f0a86 0x102e2d584bf09be 0x121609b8a91124d))) (q (q (w 0x163c2c588d712d2 0x1024203840b0ada 0x1212205c9250d92 0x12163648409080e) (w 0x121e0c7854719b1 0x2494243848511ad 0x12162b6893b0006 0x25942a787ed1135)) (q (w 0x25a42c38167152e 0xc0c7840b090a 0x1aa438a44859276 0x12a426ec50f090f) (w 0x141453d45c7894e 0x16ac65b85c702ce 0x63c074840b090a 0x17e2001c93b0006))))) (q (q (q (q (w 0x25d2074c6dd089a 0x18c430c8965198e 0x63e1e8833c82cf 0x27c40e385451135) (w 0x28f44b48b1b11ae 0x894416882b1016 0x18cc4b2890b198e 0x25d436986f31456)) (q (w 0x25f449d84070aa2 0x18c437540038006 0x121631086f08817 0x2882328c6330de5) (w 0x15cc4e3478d8a16 0x20b44058a3d12d2 0x1864485897502ce 0x24ec20486f30c66))) (q (q (w 0x28ac4b2800312da 0x25f40018cae82cf 0x19c433f400382ce 0x1e3e125863882cf) (w 0x5ea3e5c5090a69 0x51c54547ed821e 0x1ab42e948358dc2 0x175c65c85d29177)) (q (w 0x13bc24148d78d5a 0x93e082824e924b 0xa49dc84d0dd1 0x32c44be49719482) (w 0x8ec1a9497192e2 0x13c0288a7692eb 0x123c2cb49798dc2 0x29c6357835293e3)))) (q (q (q (w 0x24ea53bc2e107ed 0x2a8249dc3751392 0x278c19f4a7b841a 0x14d422a8c3295af) (w 0xca257bc6dd0a66 0xbb25ddc20d061e 0xb9c13c42ed85ca 0x1b7c1a74bbd846e)) (q (w 0x1314028845c9823 0x2aa2619c4790906 0xd410b4aa98dbe 0x31462e982a3189b) (w 0xb1413b4c8d8baa 0x325e54e832704f6 0x177c2f182bb0459 0x1a34343833c8577))) (q (q (w 0x3c00887fe9933 0x1d32654c8a90016 0x3a3a6c5070212 0x1ba2655c4df09ce) (w 0xcf2656c3770d72 0x4b436a8caf93c6 0xa2a658c9cb13a2 0x1c6438a82a90716)) (q (w 0x14c09f80c49967 0x9c2062c0c7069a 0xc7a063c031004a 0x12429248499092) (w 0x212c3e389cb067e 0x23ea09cc13910aa 0x2fbc3744cb7841a 0x28f447b4cb982da)))))) (q (q (q (q (q (w 0x28cc50a8520998f 0x4243e64ccb886e 0x336608b87cc99af 0x79c36884370bc5) (w 0x10545b54cdb83d6 0x27243d585c109f2 0x33760f581e503d2 0x135a66fc1470a6d)) (q (w 0x1ca448044d7822e 0x2d9a671ca4119c3 0xeec5fb820504da 0x9b6671890311fe) (w 0x2904672c72f1201 0x23ec2e6871a99cf 0x7744484ce98d6e 0x79c131807519d7))) (q (q (w 0x33c0ef887503ca 0x23d43138b3299db 0x1ba40ee88910a9e 0x33a4676879b10a2) (w 0x1b0c13688eb019e 0x290448083bb17ee 0x23e467189030bfa 0x1cc4480426d99ce)) (q (w 0x23c4674ca4119c7 0x444448426d84da 0x50c09d87cc99df 0x50e39788f88277) (w 0x33c6081810d0f99 0x1f325f7cbef02e5 0x8e40848cf389ae 0x9da67ac30d06a6)))) (q (q (q (w 0x23c267bc20b004a 0xc9c0fd8cf98e62 0x1f34026827704f2 0x240447f834519ee) (w 0x7ee070826d1482 0x33ca13bc7371205 0x3840fd834f00ae 0x23c20fdc30d19ea)) (q (w 0x13413c873105ee 0x3841a58cf70f9a 0x290448081fb04da 0x81417b8b6683f7) (w 0x299a1a5c8ff064e 0xca45648b6787ca 0x7ec18688ff0696 0x7ee520890119f2))) (q (q (w 0x240a1a5c30d09ad 0x23c45f68cf38e52 0x24040fd8ce999d2 0x33a448041fb9482) (w 0xf9467c4ce99482 0x5345da87cc99eb 0x151c47a88f702aa 0x33de52089010a9e)) (q (w 0xd3a130c24104c1 0xc3436f824119ea 0x336267dca411202 0x240467a834f047e) (w 0x2e4c070830d1482 0x1c7c2f04cd999d2 0x1dac4e58a730a46 0x79c65c816d0d16))))) (q (q (q (q (w 0x46c2a386c503d6 0x23f43038ce901e6 0x23dc0fd88eb19f6 0x29044808cd90dc2) (w 0x336467a834c99b3 0x33a46778a411202 0xf9409d834c99b3 0xdec44888f1021a)) (q (w 0x29044808cd906fe 0x4ee67481fb11d6 0x4ec11f811719ad 0x84c145413b99d2) (w 0x2a7432981650baa 0x16c409d826d11fe 0x181c47e860d11f6 0x7ec4758a411202))) (q (q (w 0xdee520890119e6 0x2e9a66bc5c111f5 0x284447e4cd98b0e 0x33a60f38431089a) (w 0x120c240841514ea 0x29d635b81eb03ca 0x224451cc1471471 0x29d427888f90a9a)) (q (w 0xdec1368a411202 0x33a44128be699df 0x1f344488a0d06fe 0x17c041808d0126) (w 0x23ac520890119de 0x262046c37b03f6 0x7ec5da8503184e 0x1f3462b82468127)))) (q (q (q (w 0x51c047808706a6 0x4ec0fd830d0126 0x336423f40938dc2 0x10542738bb51516) (w 0x33dc03a89d311f2 0x28e4448837f0a9a 0x23443a809314ea 0x240447f88fb0d6e)) (q (w 0x7ec475826d1482 0x2361e486e106f6 0x23d42a78ca31121 0x2365208901011a) (w 0x444049c9ed18f5 0x151c2a1889111ea 0x2404186808d11ee 0x23c2046c1fb1482))) (q (q (w 0x23fc5648a9d04ee 0x4ee09d8a411202 0x1d40b9426d96ae 0x21d44e9c77304ef) (w 0x23c467681df0f3a 0x3cc67388f90e62 0x2341bd830d0656 0x23ac448837f0276)) (q (w 0x9b4520890103f6 0x4ee3798900811b 0x23f4106865318ed 0x17f4305860511f6) (w 0x7a40f38a8c83f7 0x1f0c41585e084db 0x21d631888f486f7 0x213a51cc5fd19b6))))))) (q (q (q (q (q (w 0xcb253ac6f30c66 0x71c4664a8d8d62 0x315419f4c57826e 0x31ee0f481e70dd2) (w 0xd9435b8c1919b5 0x23c447d88fd0a86 0x774314861d11ea 0x23447786d50c6a)) (q (w 0x328c47b884f0bfa 0x23ba60cca751202 0x32da62bc08d18ae 0x10543248b4d0b7e) (w 0x144428b89e70d62 0xcfc3e089c90222 0x7ac0f281e903ce 0x315c04688ef0daa))) (q (q (w 0x213e65188f7109e 0x213c1b281dd11e1 0x29d4480808d11de 0x2a746788c90909f) (w 0x25c5de88430906 0x17fc47a88fd09de 0x29d448088ff0c16 0x325a62bc84f1832)) (q (w 0x23d45b98b71012e 0x23fc32981fb0baa 0x240462b88fb041a 0x2dc64278c1914ea) (w 0x174c3378a9d1921 0x210c329867d19e2 0x23f447d84ef0b62 0x1844303860d11ea)))) (q (q (q (w 0x30644278b7111d6 0x213e53a890111fe 0x2c00780110f99 0x1f34044825294eb) (w 0x17fc08488eb11fa 0x2ed447d85110c1a 0x1442129c3c90a06 0x148c0798b7189f2)) (q (w 0x7ec30888ea9833 0x1f1c60b88cc83f7 0x3c41185ab0b1e 0x23ec3e685bf1956) (w 0x2cb45118109082a 0x1c044fa85110a1e 0x1c6c52586490d52 0x79447f81e903ce))) (q (q (w 0x22441b586c903d6 0xeec04688ef109e 0x23322dfc73111e2 0x1b2463d8125039a) (w 0x153c04688ef06d6 0x1adc51a88fa8f9b 0x22442df88f50f9a 0x1cc447883bb109e)) (q (w 0x1f0435b870a8b7f 0x143c19f88fb082a 0x23dc354812d165a 0x1c6c1298a4b0c92) (w 0x7ac0f281e903ce 0x213c448836b0d92 0x23c41dd808d11de 0x16fc0fd88f50e62))))) (q (q (q (q (w 0x7ec652890083f7 0x4ee0fd813a84a7 0x4ec0fd86311201 0x1c2e096833e8b7f) (w 0x274451e88f70daa 0x23d403d82630f2e 0x7a40f383670b7e 0x224404688ef03ca)) (q (w 0x94c0fd8901109e 0x1a2c58885c08b7f 0x20b44e4880b1686 0x28cc21b8545104e) (w 0x23ec47e88f70da6 0x18b43108a3d11ea 0x4ec2df88eb0c6e 0x22440fd890104a6))) (q (q (w 0x7ac0f281e7109e 0x21d209dc08d11de 0x1f0c3cd826300f6 0x79c1b3812d067e) (w 0x194447581e503d2 0x23bc36a86f30bfa 0x336c47a41fb811a 0x20ac30c863111fa)) (q (w 0x94e37985fd0f86 0x9b42dfc1c511e1 0x9b619f8137119a 0x1b540f481e704a6) (w 0x7ec448808d11de 0xd845b788f083f7 0x23ac04688ef03f6 0x148a0fdccc70ca2)))) (w 0x4ec0a142538d16 0x9dc1fb1202 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,14794586003383372529668),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,657604719426961424),(17,128450877253388956818538501),(35,108203214755541699262603271),(37,129659876868988179732037639),(70,12282404899),(73,905323042850537620),(81,11274756136),(82,2150158270771006118234128973406212),(92,38884340957047103400135936313234882695),(98,7600914342913118437519),(99,792726454291046533),(100,4219251282054889266484086431613062),(103,15099961385),(110,68915449876284992429301785),(116,8781695141207319584934),(118,1139548160517480621),(120,968373436022988947),(156,7646760601025529233889616695017479),(157,16980025379),(161,15033376803),(173,963870386419859607),(174,1121500773102297223),(175,963870386419851397),(178,139103590383803),(179,1062977069301235887),(190,1062977069368484009),(195,9224371956382669463709),(198,1062977070778040521),(199,93696104744499922289967126),(200,138003609215111),(201,135254830145734),(205,136901277958196),(209,2393557084698699248605933741490198),(222,14094147737),(255,113643491678314068152082473),(256,28317776298905680239081928889019472716925268705284),(257,10773348927599370608644),(264,3449191),(278,10846928735012546469894),(279,10847144907794660253702),(280,10847144912193109417990),(295,125907571515539),(297,103367511535625029246705686),(299,7084369471805827055673),(301,9150404799263056273449),(302,138550545686580),(304,74357719601440902503391407),(310,6287925822450560822119972204757027),(315,84628054252205135909519377),(319,14499618255385133416482),(326,1139539361538744494),(331,74357129229057803246780548),(333,130870204740245898366582796),(345,2924825),(349,59488916131983744046680402108340305926),(353,128452426897000134244352014),(369,262462633281657466569179283472),(374,1053948428160475305),(388,109964048474184),(389,14646976032994075500562),(397,11363464596172608667668),(402,819739254820618292),(411,68623788864252174315367489600949264439),(412,11437260579666835849238),(416,6715326459403781218327),(420,1135011022027219100),(421,100617462030469),(422,104465886920854),(426,1107989974220185750),(444,9076870068535266418886),(445,93998336402091954316001318),(452,126035017979635242799349786),(460,9224227824150620070042),(473,869295344537821334),(474,1139539361270186141),(476,69520245214845237038596230),(481,139104999612573),(484,15369691337),(487,14429692057),(492,127008492937417),(497,1053948428495978655),(503,864796144500588702),(513,80273342496835),(514,8560329696078257004740),(517,16712122569),(518,108311694327940),(519,109411205955716),(520,116008275722372),(521,124804368744580),(525,1459208065542299652),(535,1026932878649892996),(544,9076843046385531347110),(545,12027736546106405347334),(546,609133602644441514852582883474),(555,963883583378350214),(556,1035941177416278150),(557,1035945575462789254),(558,1035945575865442438),(563,1044948926493917320),(564,1013428127148531847),(578,136905708331177),(579,16980476115),(580,15053020595190753755202),(582,112709740839044),(585,113809252466820),(588,120406322233476),(590,8634116662475879710870),(592,732891939128536614101445804040),(594,126035128835749417312296977),(602,13208332683068297371689),(604,1108003719122182279),(605,126941269766614630185615374),(619,99517749076101),(622,16980476100),(640,1801489334743490578),(646,9150485846462082768921),(656,12617996333166656798742),(659,10367493556174091501590),(661,109413554888838),(665,122060220711062),(668,1013428127551529110),(680,2040039),(682,126035018123768025208995866),(686,14698111124),(695,70730204155725630730969234),(699,70730573144651400432124101),(720,1040449725382860936),(722,26598434314576969620201480),(729,15436906723),(735,87421442588707),(738,881448370804924729786653646889),(739,16980254925),(755,930967483902603376592316465193),(756,1076488417469587590),(757,9187586565073144701154),(783,16711999689),(799,13134604256868827963460),(807,1639370194458083372),(808,2039977),(817,1135037413527748780),(821,1648378493358686254),(825,131407076245678),(839,232759326963731765110260285448),(842,107599010100150317097787465),(846,129359564235807841105625138),(899,138555311210682),(901,767558490878600102642631098393),(925,123709957988553),(926,14351864145614343290884),(927,11437233557518174904345),(928,14499438098204019703812),(929,14647012050793696116740),(930,89767095817241578590060582),(931,126033025614159698469126149),(932,14942159955973048942596),(933,15089733908562725355524),(934,99516138307731),(935,14352044302795457003554),(936,36572293687334791498874900),(937,126034501461787381667758092),(938,2089320948503085798942478038278166),(939,3514653),(940,3547445),(941,124825944559043676800860182),(942,14499618272979467206722),(944,7785431306752970793092),(945,14462598659849064669190),(946,3318031),(947,105565935476894),(948,3481873),(951,76473634942679432056848572),(953,3514649),(954,3547417),(956,963857191877664901),(957,3416349),(958,314292731255246468189317730161955249549109068986220561),(959,3547423),(960,3383583),(962,1116992775226073129),(963,3514655),(964,1116992766971650089),(966,1040449724912681107),(967,9150634525732254580777),(969,3252519),(973,3481897),(975,3547433),(976,14942340130748496445506),(977,130568047225458517709733902),(978,9076811512392852299974),(979,14905446625006743552034),(980,15089914065743839068194),(981,126035018231867610875183154),(982,130568490055422470280331314),(983,3252549),(984,1040453574143393993),(985,3318085),(987,2531609),(990,2150098843603384418178676142686212),(991,84931318742799567664070676),(995,3547447),(997,1108007568822427798),(1002,3547457),(1003,80273342496875),(1004,756685010740740136),(1005,1026900988382969956),(1007,2941239),(1011,9150661547879103561848),(1012,3481929),(1013,3514697),(1014,84122706968709),(1015,74357571847317936231596180),(1016,900800198816596040),(1017,14610298737421724516418),(1018,864771401797632064),(1019,1134987379439861884),(1020,963850593599782998),(1021,819735405523927094),(1022,1035908187637710950),(1023,684627416702812184),(1024,1008886589873487968),(1025,2924887),(1027,1116991673835397161),(1029,3514711),(1031,810728206269186100),(1032,16980336840),(1033,1117012568382709880),(1034,59156893081821415007425470384019152916),(1037,900799093062967305),(1038,3449189),(1039,3481957),(1040,1116976274297233449),(1042,2941225),(1044,136901277696052),(1045,3481959),(1049,269902968788186869195566759980),(1050,122060220588185),(1053,26296534901074886576562205),(1054,138555109081185),(1055,1032473428561865710277509947433),(1056,20273120547284908781218140492195577876),(1057,1040455222470844551),(1058,13490094214),(1059,1026930674324283433),(1060,28135200106132086874089517689335148245979349696516),(1067,28135200106132086874089517689335148249828580032518),(1068,125908041670792),(1070,3416445),(1071,125909182521480),(1073,1108009218089869510),(1074,1117012568181407864),(1076,217896187330714010261827797000),(1079,5608458756888971116553),(1087,14161068164),(1088,9150409303414520447096),(1102,767558490878640635589368889375),(1117,1062977070777917636),(1131,70126147096801536703266948),(1132,711649014467035166),(1145,8560329705973257527462),(1158,8560329705973257527465),(1170,1044958822098567304),(1171,11437526309087281061919),(1181,883925762409758934943249375273),(1182,113945538413550667857018900),(1192,1031423831812767891),(1203,1013420430365892744),(1205,32519705015408352836630375904680141983094006906914),(1207,540425225560827177691266369660657860788228),(1208,1253443),(1209,8412616117600708796470),(1210,9076838516396282683542),(1211,138553766912117),(1212,968374535467376775),(1213,15101313231),(1215,136899398647832),(1217,125356406153333),(1251,103366958043230825345597513),(1252,3416421),(1253,3383639),(1254,8486452634044358377606),(1255,9297978755151536250903),(1256,3383607),(1257,129660541032850072667324433),(1258,2393542229418227824044283816755220),(1259,1071984270166614182),(1260,8412616116501197168692),(1261,837756402579759253),(1262,12654862765077332918280),(1263,84931392682915844300881942),(1264,2393557092255444932957290404954129),(1265,12617996333166656643094),(1266,2056340),(1267,16980476052),(1268,93696104730989123407880214),(1269,93694961032856553415680031),(1270,99517749108884),(1271,3383679),(1272,1008928925903593630),(1273,115462211281029),(1275,762606125262424593148619759641),(1276,11363568183911840456729),(1277,16980566252),(1278,1135030814108516382),(1279,1134975282261262366),(1280,108203214782563847118823494),(1281,14094344345),(1282,1116958684728524830),(1283,274854729019115366590001463342),(1284,106113140523038),(1285,15101313225),(1286,118210789040275),(1287,1008890435613491230),(1288,108203325436006141721624614),(1289,84119082500126),(1290,2941271),(1291,2548021),(1292,36572293687334791633207316),(1293,1139538264443338948),(1294,8707894651363880632489),(1295,11363739315200122454036),(1296,1040449725517078678),(1297,14094541001),(1298,999917328266420359),(1299,8412724170455587283040),(1300,2629943),(1301,2040009),(1302,135802303979668),(1303,93696104703966975552249871),(1304,15348087416881559011336),(1305,13208332683068834390054),(1306,16980418748),(1307,139104060145843),(1308,13208990281183271772195),(1309,2150158270771006118241827568320546),(1310,2040023),(1311,136902620135496),(1312,2039991),(1313,12617949331),(1314,1139540463466348708),(1315,106115624304809),(1316,968384434159108228),(1317,139104999710901),(1318,3088693),(1319,1761428),(1320,8560185559446818193543),(1321,869295344739147911),(1322,9298185943824139755625),(1323,1139539361203101870),(1324,1044947826982305928),(1325,123709488226505),(1326,3416373),(1327,1116972980930379896),(1328,16980222140),(1329,84931429423264009921380372),(1330,9076766473647195152519),(1331,855784546259771542),(1332,131407076188334),(1333,810732052009189428),(1334,963854439339966528),(1335,16980082797),(1336,1108010315185176726),(1337,3383655),(1338,1053962173398220835),(1339,96716463925156082222440465),(1340,107900983300638041969311782),(1341,1031424932129874068),(1342,1040442026653720711),(1343,1035923583082487959),(1344,1071984268623323333),(1345,1139538263033618601),(1346,16980566204),(1347,968374537145335958),(1348,905329639316308104),(1349,135254830145686),(1350,116010624778388),(1351,2531625),(1352,93998336330025013019721750),(1353,1044961022799585444),(1354,135254360244374),(1355,14430085321),(1356,14610298719827390726178),(1357,16712007895),(1358,1139539361270243502),(1359,93091568025198314727579684),(1360,100617461989524),(1361,12618009843965539008582),(1362,93696104730989123407880230),(1363,93091568025198314727579668),(1364,9224412492627606724791),(1365,2810167),(1366,732891939054749636707565772838),(1367,3189150858733424164177580376735060671508693009),(1368,76171108339870595209101516),(1369,11474298200596664598550),(1370,103669742715787666243502102),(1371,106115489980583),(1372,589330793883496443754443243664),(1373,76171108339870595208839340),(1374,812119194395110487953636663321),(1375,84628054252205135909535761),(1376,103366375415972),(1377,129204898652212),(1378,8634116660276118233255),(1379,93696104897625608222597158),(1380,1053948428361834670),(1381,11400484185107714965512),(1382,255046176052530008154142220296),(1383,129661648008656573673553942),(1384,756683907134595081),(1385,9335097462319832473764),(1386,93694038668630719277031449),(1387,56830784658964547859598665067161501718),(1388,10957762327338685743112),(1389,1785067471473744751977227037753366),(1390,11437512784544570728483),(1391,3449113),(1392,84931318724783519685705748),(1393,1044961022799282309),(1394,16712007863),(1395,84628054252211732979187717),(1396,732891031327367257607480066056),(1397,15369142405),(1398,14093426709),(1399,732891031327367257607480066073),(1400,8560320682280187363476),(1401,1126035161940942995),(1402,2352974934330993490893130210467860),(1403,1040453574142902404),(1404,93998262389909286474366996),(1405,1212485),(1406,14430011540),(1407,1117021912418426921),(1408,107598678076773038303895588),(1409,287228385649131817761157406740),(1410,130857454641328),(1411,12618036865012607475737),(1412,8376927353406708660923870835425302),(1413,1013416031244697630),(1414,2040037),(1415,84628054328774575912042513),(1417,139100369068205),(1418,2089306092919866221473229093109768),(1419,14094344339),(1420,103367511454560235886788630),(1421,15643230826159879274527),(1422,869298644079460476),(1423,968373437633560709),(1424,274853821881965740856030101538),(1425,103366241173637),(1426,1062977070509400240),(1427,17613853160286055090968586459025743899),(1428,131406740717775),(1429,3969954615081898847656069439618632353927430166),(1430,15369650377),(1431,9150553435095270719608),(1432,17614360195764927671581866039235985412),(1433,1139536062668251304),(1434,108203214755541698256355366),(1435,950361786426810514),(1436,1026924081684324520),(1437,1062975421308764229),(1438,136905708314825),(1439,119988322814686348131360772),(1440,1049447026616762533),(1441,846786653429897554816791928857),(1442,1107994922022486151),(1443,15827558630567299940360),(1444,3189150858733221330172583010611119795462086660),(1445,1013416029231235096),(1446,99517749035161),(1447,136904970149960),(1448,1130538760830238870),(1449,139104999022653),(1450,1135024764445753439),(1451,103366375415961),(1452,71937838568131166416920721),(1453,138001327235220),(1454,9076838516396282732703),(1455,138548666638360),(1456,1035937873579024425),(1457,819750800968704151),(1458,139105000005820),(1459,869295345141883030),(1460,9076843046387410083975),(1461,115461875736729),(1462,103366240837765),(1463,139104932602037),(1464,1212499),(1465,124806717800596),(1466,128655813984433),(1467,1071982620496699568),(1468,1067447680156934276),(1469,25942836127355921462632720756362311845709443399697),(1470,41211057931422660685249863994376003623),(1471,1013430327111630998),(1472,812120101089506725772176728081),(1473,1040432131183132807),(1474,15772082296),(1475,68915450241121649538793604),(1476,136352327770232),(1477,108203214782563847118823462),(1478,1031423832416747653),(1479,1108016912255041711),(1480,1040435979809603759),(1481,1107986125795221654),(1482,16980590821),(1483,10920940896786848227363),(1484,16577372313),(1485,7932901679850289528979),(1486,16980082861),(1487,905331838540906661),(1488,945866434814476435),(1489,900826033178263568),(1490,9076667379610442522774),(1491,70730204196258027646017668),(1492,108202698242201285109932073),(1493,3088681),(1494,93696104825568014184669206),(1495,16980082875),(1496,887303695062114436),(1497,1026932878649893029),(1498,118210990350469),(1499,14429888669),(1500,8560226111637156855941),(1501,1031427681311695017),(1502,1044962118888398984),(1503,14094344325),(1504,9150589481488032718968),(1505,9150553444993023074424),(1506,3137817),(1507,981897982156210240),(1508,84628054328774576985808918),(1509,609136625549358428175966994566),(1510,15101198431),(1511,1720341),(1512,9150553421901131186296),(1513,307042075775525141743355133986),(1514,188188649182078803550041849860),(1515,22972247214591635890520070),(1516,103366375415956),(1517,122060220588191),(1518,1044949476249747589),(1519,108203214755541697383784486),(1520,9298127387684947132540),(1521,1116998821131255824),(1522,767558489734897463724165423142),(1523,10920940896786378416136),(1524,108203214755541699464142895),(1525,299614134341578315137754267684),(1526,1139516820879220884),(1527,13909241379132213985288),(1528,2454463750953809558981626464223240),(1529,107598678076773038438522948),(1530,732891938021731961982089986073),(1531,1139516820879220900),(1532,1761301),(1533,8781695141208057897161),(1534,108203325436006141721239559),(1535,812120101089506725772310945817),(1536,108312969494662),(1537,84628054328774576985808916),(1538,2924853),(1539,732891937394475107831146151941),(1540,8634103167071704154212),(1541,732891939054749633958316810245),(1542,968378385771700374),(1543,9297974246605583335548),(1544,1040435979809603750),(1545,8043649713130565755026),(1546,138551350992993),(1547,767558489734897463723427094553),(1548,103367511432038939214659605),(1549,115461875736723),(1550,9076843046387410460847),(1551,981902380337037398),(1552,869298094457880751),(1553,869298094457880735),(1554,74961592138865116760277112),(1555,968389382095954055),(1556,999917328266616967),(1557,74961333834901890245099640),(1558,136352327729249),(1559,16644571233),(1560,108202919607636520111366185),(1561,72241878047169870420320452),(1562,84930876147055783683063816),(1563,74357719596934553157623974),(1564,2056388),(1565,812120101569158100485777981445),(1566,117660629868630),(1567,106115154485405),(1568,16980336828),(1569,74960521975457778678505545),(1570,1117002665260949529),(1571,7895918079571503816727),(1572,767558490066943363399410769945),(1573,1067478469435760772),(1574,887308094182588581),(1575,231979223474086450316355096171151171724534633090662404),(1576,584377824689863841435209760933),(1577,104465885880343),(1578,3088695),(1580,8412530547011919970436),(1581,9335056921675506974878),(1582,138549739921448),(1583,138549740380200),(1584,812120101642945084477869203464),(1585,2040019),(1586,1761476),(1587,1212563),(1588,855784546259615879),(1589,1035950523265114246),(1590,74357424376962982666748038),(1591,8486403086198965608488),(1592,74357719601440899886145702),(1593,487341176321185540725606491530273262977062),(1594,1044961022799421613),(1595,1062977070912282788),(1596,16712122597),(1597,2454463750953809558981628477595670),(1598,9224480049372071608498),(1599,255925562459833196645845100537817212301548029609189380),(1600,19608344260406572436277187413438677014),(1601,16980476083),(1602,103669742931986839857840166),(1603,70427197824966591354544276),(1604,14094098579),(1605,1720453),(1606,71335183677961894706446504),(1607,127008023060630),(1608,887312492832915590),(1609,84628054252211733247762454),(1610,1108003719927685270),(1612,11437508280944943357974),(1613,13490167941),(1614,16577495188),(1615,11437512780696078508057),(1616,139103322226907),(1617,14429888665),(1618,2039913),(1619,74357719601440902302261449),(1620,981897982155882520),(1621,8634089656273023344775),(1622,113643491687322916674248729),(1623,56830784658964547859598668365763633174),(1624,1022566885453503855081363529753),(1625,1139548160383246510),(1626,1040449725517054102),(1628,2454463750953809558981626464223252),(1629,139104060186781),(1630,139104999710877),(1631,15369576596),(1632,125908175888532),(1633,4990047236500344320192460119933062),(1634,16980082836),(1635,16710811683),(1636,128452205653178585480462344),(1637,255046176938117856474140295190),(1638,1108007568553951367),(1639,125907571744921),(1640,9076766473646993891463),(1641,9335165015762742583428),(1642,1139541011276013700),(1643,881482221023021842933630664739),(1645,13208337187767973388323),(1646,8458212985262882011747603016622115),(1647,9076766473646994022553),(1648,16644022307),(1649,16643530787),(1650,16643792931),(1653,123708010422296),(1657,16912424995),(1660,12885893155)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2677564,get4 s2677564 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2677564 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x331a0fdc20504e5 0xd8604688ef0daa 0x23f2376c6330dd9 0x33aa3e6c6f31472) (w 0x33c3cf8be700f6 0x18cc66d88eb105e 0x23d447e86f30bfa 0x28f447b8a2b0aa2)) (q (w 0x213c39688f0909f 0x2242427c13b1206 0x4dc466812d038a 0x7a40f38361067e) (w 0x28f447b808d11de 0x23f466d882f0f8e 0x17f451e88f70c32 0x337243ac63111ea))) (q (q (w 0x336c35d88270dee 0x186431288fd11f6 0x23dc1b0813b1206 0x18c447a85fd147a) (w 0x23bc43a83671122 0x1ccc478408d811a 0x23642788f9011a 0x2341b0c63311d5)) (q (w 0x1bc43528b4c811b 0x23604686f2909f 0x234480813b19e5 0x4ee11b8440811b) (w 0x2e82220c11b0a75 0xebc5dd48758a0e 0xc8c1d588b093eb 0x7940f480f30216)))) (q (q (q (w 0x144404688ed0d7a 0x1af43d584f914ba 0x7a40f5808d11da 0x7ac5b887aa8217) (w 0x1af41bb832101e6 0x23b40f281e914ba 0x22445208901011a 0x151c63d43238216)) (q (w 0x4b404688ed06ba 0x330420a8cd69473 0x2c460f581e50a26 0x2e860f281e717e9) (w 0x1b5c5d086ed11d5 0x2c4447a8cdb11fa 0x1e6c35e8a391202 0x4b419f87c31056))) (q (q (w 0x79c04688ed06ba 0x32946704a3983d2 0xd7419080f31472 0x42c448832311de) (w 0x7940f487ab09f2 0x23447686bd03d6 0x9ea085c9c914ba 0x1bdc0854323840e)) (q (w 0x209c2a887cc8217 0x42e39489010216 0x7a40f3835d0e15 0x1ba2385c08d11da) (w 0xe6c53747cd86be 0x29be0798afa9473 0x2bee2de8a390639 0x234476835b06c1))))) (q (q (q (q (w 0x105464e86ee86c3 0x272419085c101e6 0x28cc41788270eb2 0x23d447d88fd0d7e) (w 0x79c31b862d0c42 0x23b40f581e503d2 0x23bc1b085fd011a 0x2332310c6f31482)) (q (w 0xc7409b83f50b7e 0x1d6456e833f172e 0x7a40f387c70f3e 0x17f404688ed03ca) (w 0x1bcc52088ef06c2 0x9b21fac62111d6 0x3cc19087b513a2 0x170420a8c630a26))) (q (q (w 0x7a40f383f51046 0x23bc1b081eb03ca 0x1afc37985fd1482 0x2bea0f3c08d11da) (w 0x1c2c3e08a5d1392 0x7a435f81e71122 0x23447681eb03ca 0x240c52088ef06c2)) (q (w 0x42e37985fd0216 0x1bcc085862511f5 0x23ea0f3cce50217 0x9b620a86490b86) (w 0xd8647c81dd19f1 0x2244085890103ce 0xfd60858ce283cf 0x22c407e8ae11925)))) (q (q (q (w 0x734466812703ae 0x23b435c81e503d2 0x24040f38547011a 0xfd447881430216) (w 0x9820f3c10b1202 0x7740a142618dbe 0xddc47888910287 0x42c48081e706e2)) (q (w 0x42e366808d11da 0xf941a641e7998e 0xfd647f8a7486e3 0x24022dfc13d0f19) (w 0x17820a1c1e70286 0x79c67145c38e42 0x33920a1c14311e2 0x75c478462183ce))) (q (q (w 0x2404397873111f2 0x13ac342462d83ce 0x19c4145470b8cb2 0x138c34286830cb6) (w 0x23c45ba870b07ea 0x79c48088ff0e62 0x1c523c6c7010e06 0x140c2878b2d04da)) (q (w 0x23dc0f5854f11ea 0xc843dc881f0216 0x79c48086b906ee 0x23e43c681e503d2) (w 0x18b445880fd0c42 0x50c448808d11da 0x168402f817283d7 0x17fc47a88fd09de)))))) (q (q (q (q (q (w 0x23dc5ca88fb0c16 0x1e343dd87730216 0x2134656862111f2 0x7940f4832114ba) (w 0x22c407e86c303d6 0x22441bb86b90c5a 0x240404688ed0286 0x188447c414383ce)) (q (w 0x7a45fc832083d7 0x1ae408588f703ca 0x23b40f3890106ee 0x20441fa41e5811a) (w 0x16ac23b85c709c6 0x42c47b85030a1e 0x7a631088f90286 0x1ba42a78a9711e9))) (q (q (w 0x7941fa8a5d109a 0x42c47b858b0b0e 0x79c48083770d72 0x17f40f5808d11da) (w 0x240436181e90286 0xefc530408d83ce 0x224431083608217 0x79c4808903011a)) (q (w 0x2340f38ce0811b 0x50e4b8889a811b 0x2ff20f2c5ff1421 0x1b5c2f541e78bfe) (w 0x7ae36f8b5c83d3 0x12e20ffc6b703fd 0x18745de426d8dc2 0x4ee30e813a86c3)))) (q (q (q (w 0x17121fac6d51139 0x17fc5f544778d7e 0x17161b18c488973 0x2c222f5c6d51685) (w 0x1b5409c46218da2 0x18b635f88148273 0x2b5a19bc6d3066d 0x12542cc478d8daa)) (q (w 0x1a842fc45958b2a 0x180c61845998bea 0x17e62838b168beb 0x2056303860d135d) (w 0x1702448c20517ed 0x226e2d781f50d7e 0xf0a2b7c0110add 0x31ba08ac11513ca))) (q (q (w 0x21bc44f43c396c2 0x24ec44d481b9036 0x24f2437c6c50bfe 0x227635c8cad06ee) (w 0xe1406d80470f79 0x97c190831d0562 0x1e7c3ac8aa5067e 0x89436983010f8e)) (q (w 0xa4418e47bd811a 0x1e7c3ac87bd04be 0x97a148c2250602 0x180c5f482bf0e8a) (w 0xafe2fa82250da6 0x7c02380db0e91 0x274419085c1067e 0x1e643cb8a5d1392))))) (q (q (q (q (w 0xccc00183010d7e 0x180c0fa86d30b5e 0xc82023c08d044a 0xc043ac8291002e) (w 0x106a148c3330006 0x16f400d84630946 0x98c14888230b82 0x1afc3d387b3008e)) (q (w 0x1b4c11286030bc6 0x7d418082bf0b5e 0x11e04685f50c7a 0xafe37f84ff0f59) (w 0x128c3f987af0835 0x13fc15f8bd489ff 0x118c2518293008e 0xa4441185c10b7a))) (q (q (w 0x12d419980030d7e 0xfc12f85f50c7a 0x89430185e304c6 0xa4604685af0da6) (w 0x98a15fc1fd0641 0x1a12231c22700c6 0x1c6a179c65b05e6 0x28f44aa44b58956)) (q (w 0x16ac267846e89ff 0x1d54416856d0fd6 0x10dc112812d1466 0x290449c46ff80f6) (w 0x1d1237fc6ff0e8b 0x255c2b9868f025a 0x10dc4ac85fd0dfe 0x18644ad862509fe)))) (q (q (q (w 0x2424318895300f6 0x290412b46ff8c66 0x95e31988990dfe 0x1a945b58c871699) (w 0x1bfe08886ef0d46 0x1bfc44c854504ad 0x18cc318895309fe 0x272c3c642578de6)) (q (w 0x48429244ff93a2 0x30142e0478d89fa 0xcea3d6c6bf0642 0x17821c2c385070e) (w 0xac615a82b1158e 0xad636386d11371 0x16bc1c3c4370bbd 0x1ebe096816e8bbf))) (q (q (w 0x1cbc4d147b386d6 0x22c62c188e08f7b 0x1c6a466c9b11811 0x2f5a475c65b0782) (w 0x2340b9817101b6 0x23b6090852281b7 0x23be19586b11405 0x23c636884370a49)) (q (w 0x1b5451987df067d 0x23de295851091eb 0x212a101c28f0405 0x151c09681ff09fe) (w 0x2e1c5a6428f86d2 0x10bc28a48f98222 0x1b1c364894091f7 0x23be08888ee91fb))))))) (q (q (q (q (q (q (w 0xeec47fc7291359 0x2e64377490191de 0x240648089ab1207 0x23bc1dd89031079) (w 0x1ac428848ef9202 0x23bc39789009277 0x2c008801291df 0x18b2009c889001e)) (q (w 0x16c29949019392 0x144299493d80ae 0x11344314971809a 0x4dc19c49e58dba) (w 0x15f42914a1187ba 0x1f842214a75824e 0x1f8609381708887 0x2c9a563c08d1691))) (q (q (w 0x2343be4ad7811a 0x2b760468b7a8efb 0x215a570c08d1641 0x2345984857811a) (w 0x25ae046896a95f7 0x1239ec08d0e79 0x2343a04005811a 0x1d2e046874a8e83)) (q (w 0x1d223a1c08d0e85 0x2343d34749811a 0x2abe0468aae8f4f 0x2a623d4c08d0f51) (w 0x2343a74a99811a 0x9fe046827e8e9f 0x28ea4b7c08d12dd 0x2341714a3b811a)))) (q (q (q (w 0x2c260468bd685c7 0x2cfa588c08d17a5 0x2346274b17811a 0x2c9e0468c7e9643) (w 0x11fa046c08d1091 0x1e541174849884a 0x17fc4a34b318e92 0x1e541164b3f928a)) (q (w 0x185c2f94b438e92 0x24425a4c5b10476 0x1d7a5aec99703ea 0x1fe03f875f8e7a) (w 0x8b654c87930459 0x44005800f1001 0x1d2c24447939352 0x179e1ba85e696c3))) (q (q (w 0x1782551c53f1545 0x1f1c539833f0d32 0x14d25bdc8551096 0x2e1e28586e1029a) (w 0x1f325cbc1f50641 0x9c13947cd8d92 0x150c28f4b9984f2 0x201e40380a29743)) (q (w 0x16625ddc6c31139 0x3bc59b4bbd958a 0x1a8c0a3835081df 0x11642994b378d62) (w 0xa1c1e34bd395ee 0x11542fb4bd58502 0x25d25ebc6dd047a 0x43c28b49758dbe))))) (q (q (q (q (w 0x9423d4be7884a 0x14525f4c4250a2e 0xd9c06e4beb822e 0xd74096833c81bb) (w 0x246a5fac3010daa 0x13bc33e4bfd85ee 0x1c5a604c6410c86 0x2ff2618c6410c8e)) (q (w 0x1b7c5a44c498c22 0x313e02884569693 0x22a262bc1f504cd 0x26fc1bf8aff16ae) (w 0x318e135824496af 0x246a637c6a51645 0x2eac1324c7b819e 0x29044a44c7f8dd2))) (q (q (w 0x325e1128aa4990f 0x124432182fb1571 0x2ff255cc641092e 0x89456a4bfd8c0e) (w 0x1914320818c95ab 0x327651e8c1e831b 0x153c652c1dd1151 0x1e743f58471196f)) (q (w 0x2ae403c80cf04ce 0xbec00982d9131e 0x1054248849b092e 0x19142ea81ed0ba6) (w 0x190c320867d099e 0x2c344df891b031a 0x11c40f68b3a831b 0x214c3cf87eb04ce)))) (q (q (q (w 0xdd42f38ab990aa 0x2cee32286410d72 0x19143208ab90dd1 0x2d5c39a8b1c9573) (w 0x2cec49982891572 0x26fc03c84db0a92 0x270c58e87169573 0x2cec4998ab90d6a)) (q (w 0x191c3c984db0a92 0x126c24b84910512 0x1e44df86c50c82 0x24cc1dd87169573) (w 0x191c35a86b91386 0x5c465446b58c82 0x46c21b8c1f028e 0x252420a834d08da))) (q (q (w 0x7b410e82250bb2 0x1e7c3f5826704ca 0x1ba442a88530eea 0x190424d84970922) (w 0x32dc03c86c50c8a 0x263c55c80cf0d6a 0xff416c818d0c4e 0x125c17d80131236)) (q (w 0x26fc5fe84910936 0x18ac379418d961a 0x6360c689b08c57 0x2ae632386410e29) (w 0xd3a147c225051d 0xbec4444b3b848e 0x270a5abc91b00ea 0x190432387290e2a)))))) (q (q (q (q (q (w 0x2ff639787928c8f 0xc741ea8299008d 0x29743658301192e 0x16f43cb8a7313a2) (w 0x16bc0fa87991392 0x29fc1a84cb78c06 0x126c64e4cc7869e 0x26fc66bc491092e)) (q (w 0xc3459d4cd98c8e 0x1bca0aec6db02ba 0xd9c45486ff8dfe 0x2c746184b3b9236) (w 0x2b32618c2891386 0x32a45a7843700f6 0x125c24886f30dfe 0x252466c8b3b0936))) (q (q (w 0xa241fe85dd02ba 0x5760c682d91236 0x13fc19c87251715 0x9943cb89d114e6) (w 0x1b2c301812d00ea 0x1ca458e4b3b844a 0x29fc1a74c6f98de 0x270a53fc30d06aa)) (q (w 0xce266dc72917ee 0x7144724cdd8e4a 0x215445487c71422 0x2cee11281ff1676) (w 0x14fc2a38ca51351 0xbec0098b3b194b 0x126c24b849105b2 0x2bfc4df8cd9031a)))) (q (q (q (w 0x2bfe48d894902ba 0x336a59dc28918dd 0x2bfc53f8b3b0432 0xa24142815d137e) (w 0x6342da85dd07fa 0xc8427e8b0882bb 0x14844f18523086e 0x22a409f88e50b06)) (q (w 0x89c1a6811b16ae 0x272c12f8267043a 0x2154425879f0eb2 0x21bc37484b90946) (w 0x1b2c30183fd05b2 0x6340fa86bf19b2 0x574499891b06ea 0x324a09fccd9194a))) (q (q (w 0x4fc5c2486f8ee6 0x29fe65b825e827f 0x4fc4a4822506b6 0x57449986bf03ea) (w 0x246c0c6860305b2 0x186c5fd413f85ee 0x153c2a3898f183e 0x126c24b84910c86)) (q (w 0x187c4db415d8c8a 0x151464e418d827e 0x5744df818d131e 0x26dc24d84970922) (w 0x15444db415d827e 0x2b0c608418d827e 0x99c10e81f51587 0x7344724aff84ca))))) (q (q (q (q (w 0x87421885989677 0x26fc6048bfc96af 0x124424b849b031a 0x31be09684fe970b) (w 0x246c03b82f51111 0x31240ae8bff08de 0x2ff264ec18d137e 0x26fc24d84970922)) (q (w 0x1cfc59d4ca5831a 0xdac37488550f8e 0x17c410e86df1292 0x1ad40ae86450b32) (w 0x190c09f89b70d86 0x6344df898f1892 0x125c24d8ca9194a 0x4b42904b3b8922))) (q (q (w 0x3274267867c994b 0xdac37488530fd6 0x1b0c35a815d0c82 0x26fc4c78c490c86) (w 0x31fa66cc431031a 0x8ec48d837f00f6 0x252436f85f3043a 0x263c6248b3b19b2)) (q (w 0x57432282d9170a 0x4fc4db86c30d6a 0x32a40c689bf0c86 0x2cee24884970936) (w 0x2672221c74b0885 0x13e4281856d1742 0x2af420a850f0b56 0xbdc309891b119a)))) (q (q (q (w 0x272c4c78c9d099e 0x1ba442987eb1096 0x1b0c35a894906d6 0x17f40ae813f136e) (w 0x32a40c689bf1676 0x186c24884970936 0x2cec09f89b70862 0x239410e873e957b)) (q (w 0x190c36e858d0bf6 0x186c4db48e58c8a 0x1dc0094b85827e 0x125c24881df02e2) (w 0x21543ba812d0936 0xdac36186b50dd2 0x6344df85fd02ba 0x2e164a48b85131e))) (q (q (w 0x23942fd893d18c5 0x2af45c28c1f0dba 0x21543e386450512 0x1ad44a4836b0dd2) (w 0x190c09f89b70d86 0x26fc59d85fd02ba 0x125c24d8ca9031a 0x6344df8bfd0922)) (q (w 0x239624884970936 0x99403d861b131d 0xdfc37488550f3e 0xb6410e826b1236) (w 0x26dc36186b502ba 0x17f40c689bf027e 0x233440d8afe957b 0x246c17d86130c36)))))))) (q (q (q (q (q (q (q (w 0x4fc4db83fd05b2 0x17f424884970936 0x2bfe17b88e51676 0x2bfa561c3771585) (w 0x2af456186e91756 0x1b0c59d85fd11ca 0x4fc4db83fd0d6a 0x32a40c689bf02ba)) (q (w 0x57624884970936 0x63619f869b0bd5 0x1cbc4d482f718f5 0x26a235ac6b50dd2) (w 0x31244c7872f1812 0x239636386b50bfa 0x239455ec551137d 0x263a472c13f136e))) (q (q (w 0x1ad42fe8c4917f6 0x239460f86450d86 0x26dc24884970936 0x26fa35ac643027e) (w 0x307c36e86b50dde 0x126c24b849111ca 0x315a35ac13f136e 0x184c4c788cd00f2)) (q (w 0x125c24885fd0c36 0x2d5c23748e58936 0x263c624807904ca 0x239433e8c09099e) (w 0x246c0678c311266 0x26a417d82f70026 0x15444df87290e5e 0x125c248864305b2)))) (q (q (q (w 0x4fc4db86410936 0x214c3f588550f3e 0x31342e940138d6a 0x4cc29144918baa) (w 0x1ad606780a28937 0x26fa472c1dd02b9 0x23944d4853f0c3e 0x115c4ce813f136e)) (q (w 0x26fa24bc013092e 0x7744d486ef0a92 0x11344c786dd02ba 0x4c09f89b7092e) (w 0x15262a18abc892f 0x11444ce898f0026 0x4fc4db849708aa 0x14fc0ee89a8892f))) (q (q (w 0x26dc0ae86d7137e 0x186c2f8461f827e 0x190c2a4898f0c3e 0x125c09f89b70c8a) (w 0x9ac0a38b628a93 0x140c2fd85f10a6e 0x190c2a4899d0dba 0x26dc0ae86450512)) (q (w 0x4e0098497027e 0x4fe009873112bd 0x57609e810502f5 0x7a2135c13f137d) (w 0x1914321826b0c32 0xcc071840e83d3 0x9ae18688f881c7 0x1f1c0968bad0bd5))))) (q (q (q (q (w 0x125e42589cb10aa 0x26fa2a4c5031915 0x1bcc4df461f8e62 0x46c65c413f827e) (w 0x2396186834e8c8b 0xa6614a82990b79 0x8940fa86bf14fd 0xc1457d48f98c06)) (q (w 0x10dc639498f8606 0x1f63af807c94ff 0x22a23afcbdf0675 0x2524566807b03b6) (w 0x246c16c86b51482 0x10dc31289b105fa 0xa240098285169e 0x7a60f489b7027e))) (q (q (w 0x4c142c73312bd 0x18cc66b81e91352 0x1a94194413f827e 0x257c09f861e83d3) (w 0x16c66840138026 0x272c5398a7e827f 0x187e0f6831a8513 0x270a53fc42f0a1d)) (q (w 0x22a24e1cab90e56 0x24cc2a2841516d6 0x1fac574846f08d6 0x1e4417882d0f3e) (w 0x13d411288890bc6 0x1a0421b891b099e 0x19043218b4f0c66 0x16bc37985fd0026)))) (q (q (q (w 0x25244ce89c31352 0x1b5c36d86d9136e 0x1b0637786a30d82 0x1bcc36086251361) (w 0x24cc1ad8c868d83 0x1bcc319891b1862 0x1cac4d446d78d82 0x1bcc36086330d6a)) (q (w 0x194448d46c18dae 0xa1636082848daf 0x1e41708acd190d 0x26a435a84f51112) (w 0x257c4ce8437050a 0x2d3c36b824b0d82 0x18944d88619136e 0x190432186810de6))) (q (q (w 0xc72009ca3d0026 0x1afc18e4285942e 0x1afc14244f583ea 0x2c5c54c428583ea) (w 0x190e01882168c83 0x20c2360c5731949 0xb7413346d78e9e 0x10fc0f2474f83e2)) (q (w 0x88c3a14227844e 0x13f43a1443f9532 0x484095874a9063 0xfc01e818c9113) (w 0x9fc3c8418d825a 0x44c575422f845e 0x4c32389be8227 0x99c15782308027)))))) (q (q (q (q (q (w 0xeec599423184c6 0x25341d988e88c8f 0x7040eb88de9153 0x98c10182649237) (w 0x186c27784788407 0x252604387f69267 0x88621e82211475 0xa2a4afc2430bed)) (q (w 0x4c1a883e107ca 0x26a600b8c06933b 0x2a62118c7910461 0x19bc2fd42db85b6) (w 0xc040f782008f23 0x1ca44b1420183ea 0xefc49c49b18e62 0xb7c16d49b7916e))) (q (q (w 0xabc03e826285b7 0x50c3a18a9905b6 0xadc15c81b080fb 0x2bec03e825e8363) (w 0xaf405a407d8286 0xe6c30f8a44816b 0xc6a15bc653146a 0x179215cc1ef074e)) (q (w 0x1a9c2e942bd844a 0x187e30985d28bcb 0x187a330c661042d 0x4c145461f8b62) (w 0x2e600980b88517 0x12721f1c01307c5 0x4c55d449d8026 0xed600983b4937f)))) (q (q (q (w 0x2ac24e1c0131591 0x4c1464ab18026 0x2a760098a9c851b 0x2a3f7c0130fdd) (w 0x4c52b400b8026 0x3e009800e94af 0x1dba008c0130021 0x4c2bb476f8026)) (q (w 0x2ae60098b748aef 0x32ca55dc013174d 0x4c1764abd8026 0x2b0e0098caa85db) (w 0x2ef22b7c0130add 0x4c5624ac98026 0x28245a588a28027 0x2b36005880e958b))) (q (q (w 0x1fea575c14f0699 0x1fda57fc00b0022 0x2b0c0058b178022 0x4e2561c4e709be) (w 0x22ba09cc30106be 0x22be48d88c1039a 0x246e008800f1599 0x18a410486570ba9)) (q (w 0x2c00887d8959b 0x2cee2d785bc8fb3 0x2c5a578c62f15e1 0x259a58bc00b001e) (w 0x16bc2e04967812e 0x2d3e31a8b249697 0x2d5e1be8365112d 0x2d8e17c863504f1))))) (q (q (q (q (w 0xa2a5bac4cf0b55 0x324a5c2c2e705de 0x75c46a4ba1824e 0x49c65c4ba78386) (w 0x2eb636383771757 0x2ef60ee81d11171 0xfae1f683eb0515 0x1552578c20d15e1)) (q (w 0x18d434145558df2 0x3c3ec46f989de 0x2bfe0078afe8fb3 0x24325efc3e10515) (w 0x16f25fdc9750d5e 0x8ec6084bfd8c92 0x2c2e5858942980f 0x30264a18bed1359))) (q (q (w 0xbdc31a8c330df1 0x2bae11c8aea9863 0x2d6e1dd8b5b1495 0xf0454e83eb14cd) (w 0x18bc176827a8783 0x2f7a624c20d13ea 0x2141384bdf87ca 0x18a410d4c63846a)) (q (w 0x2fea639c27104f2 0x194c2f24bfb8c3a 0x9ca2f2cb950c52 0x228a63dcb990436) (w 0x321e6568c7f8e5e 0x297a64ecbfb12b5 0x11ea652c14f0292 0x1fba210c4e70842)))) (q (q (q (w 0x32ae18689ed133a 0x1212659cc4f04f1 0x82456944858db6 0x2d8e04a8b6295a7) (w 0x17aa668c66f0be5 0x163c43245eb990a 0x1c0432c8864990b 0x19c43404cd78e36)) (q (w 0x336e0278a5e99b3 0x25c4b3863514a1 0x3386247859a94a3 0x177a124c05b0491) (w 0x8141454a15942a 0x338e1958331061e 0x2bc657889510819 0xa2c43286710df1))) (q (q (w 0x1c0c3808659170a 0x13bc54187190e36 0x30d40b84ce58c6a 0x49c1e088e6986b) (w 0x4c6684ce78236 0x2e146594ce98516 0x2fec18989d7098a 0x32024bac23b12ea)) (q (w 0x275e3668581087a 0x2fee26f84e710c9 0x26e2659c43916c1 0x33ae10e823b1466) (w 0x271a676c7b702d9 0x2d142074a15942a 0x5240a787f699df 0x193e36b864e99e3))))))) (q (q (q (q (q (q (w 0x251a36bc4371991 0x63a664c6d10daa 0x10020c7c30106b2 0x33ce17b865b17be) (w 0x5b20c2c1850369 0x29cc14841b5824e 0x8060f9820099eb 0x2e0255acab50a45)) (q (w 0x1e7c67a4b8189b6 0x7d42de88231032 0x28a67ac3010b5e 0x2adc6634cf786e6) (w 0xae442b4cf9869e 0x33ee3ac831a90af 0x18b618d8a390c59 0xe1a401c8030b79))) (q (q (w 0x19b42cc43878da2 0x806100832099fb 0xf8a67fc7b702dd 0x340638b84010cb6) (w 0x17541de83bb1899 0x7344674d038ba6 0x341e51589289a0b 0x1a0a684c2571245)) (q (w 0x204c55c8d0b8cda 0x3b4380870310ca 0x174c2ea841f189a 0x3b630a85b10ca6) (w 0x19862e986610bad 0x313621382150bad 0x1a12686c0570bed 0x2ae420f856f09c2)))) (q (q (q (w 0x15be2ea85d30e02 0x343e489860d1345 0x25d21bac3750145 0x8ec13c809702ee) (w 0x594353856e92eb 0x24122b7c65316ca 0x2b72688c92f0c1a 0x15ba56ec19f0142)) (q (w 0xdec19f456f8c4e 0x2f7a1bdc68d0d12 0x15bc4d148919122 0x26a68ac9871a27) (w 0x49c5854d17809a 0x19bc37c4d19825a 0x25cc4a189471a37 0x31ee1198c7a9a3b))) (q (q (w 0xa3268fc7b70635 0x59455c4d218cde 0x1c043368bc682cb 0xa7425a8b650cfe) (w 0x175424885d30546 0x25644ad86530b62 0x17f4125860d0c0e 0x33f62248cfc9a47)) (q (w 0x2e141c6838b1821 0x349e1af8aa69a4b 0x1dba685c4e11a15 0x1a7c38088650892) (w 0x34a632d828a8edf 0x1a9c3818c1d0e36 0x186c4c84d2b8e32 0x19b46534d2d8c32))))) (q (q (q (q (w 0x2cee3018b3a994f 0x32345b24d2f903e 0x1894329869f0d42 0x124414e85d48d43) (w 0x323610e8598853b 0x1a9c3818c1d0515 0x31de3098c769a63 0x34ce26f858f0b55)) (q (w 0x1c5269ac76d04ed 0x1a9c2484d378cbe 0x2aac29144918e2a 0x34e603181709557) (w 0x17621c5c38b078d 0x32c43b54d3b8546 0x19e03382649a7b 0x33f2132c02f1761))) (q (q (w 0x180c44d4bb18c36 0x1f3635c87cc9137 0x349a0c7c6cf031d 0x1b7c60e4cfd8d72) (w 0x329e30d8ca6983b 0x29d2588c2931621 0x1afc15f4a7589f6 0x177e36885de857f)) (q (w 0x179a3d9c5470f65 0xd9c56a45e78d72 0x325e3698c9695ab 0x110a47cc35b11f1) (w 0x1b4c15e4443880e 0x1b062a086c0857b 0xa22023c35b008d 0xd6c65b42898da2)))) (q (q (q (w 0x125e36a8496996f 0x32021bdc6d306f5 0x8a41584c818da2 0x63636a818c8563) (w 0x33d25d6c0fd1759 0x1b5455a4cf58c06 0xa460fa8290956b 0x2c9a110c4070441)) (q (w 0x28ac2174b278a8a 0x12ac37985cb1916 0x1a7c38a86a30a1e 0x18042ef45cb8dde) (w 0x325e1ad8c968bbf 0xac265bc6bf196d 0x151c5d642b18da6 0x321e3618c86975b))) (q (q (w 0xa4267ac6bf19e9 0x1ec3d7429186b6 0x349e2c485aa8f5f 0x1c6438d87031a51) (w 0x1a0a69fc3b51a53 0x2bfa6a0c4e10ce2 0x350e38c8a610e02 0x1ee26a2c07702e5)) (q (w 0x285c64b4d2f9a5e 0x29cc3cd82909a8f 0xcfc28d82bc9a93 0xaf611287c1104e) (w 0x209c19c851b0bc5 0xd5a28dc6d10f82 0x32126a5c69f0d56 0x189c50d4c858b12)))))) (q (q (q (q (q (w 0xb9c5cc8ca49437 0xf0654e83c10466 0x300e48e86b51805 0x353627384df0015) (w 0x1daa6a7c7df0bc5 0xb14122475b8eb6 0x210c30d8bb11a16 0x35461d188c89087)) (q (w 0x1b542f5869915b5 0x19942fa45eb825a 0x354e59d89b88beb 0x160c09b8aab1421) (w 0x20ac3af4aab8daa 0x1d7e40688090f8e 0x243a6aac775161d 0x17fc48b4d57908e))) (q (q (w 0x269240ac815122a 0x24526acc9130c0e 0x211e4238d570c16 0x245630586111229) (w 0x31462d88c5118ed 0x355e49785ff1261 0x229a513ca271349 0xa2a6adc8a50bfe)) (q (w 0x262a6aeca9d175e 0x26ba6afc60b0bfe 0x357e6af89890c0a 0x19bc1b08c4f1591) (w 0x1a9c38c4c4f850e 0x358e042840c9ac3 0x6d60da812713bd 0x7d452e89c90c59)))) (q (q (q (w 0x277e4ef816c8c5b 0x5b2090c4fd0242 0x297448045278a4e 0x359601885169203) (w 0x18542118a930cc2 0x314451a46618b62 0x319a6b3c6130ca6 0x18b45184c67820e)) (q (w 0x1e563b287949463 0x1f9a6b4c66f0d05 0xa7433f88110852 0x3b430986530ba6) (w 0x3594571429d8b62 0xffc6b447e7885a 0x13bc30d8d2b051a 0x77c4454d698dbe))) (q (q (w 0x49c6b5c16900ea 0x25844d5891d140a 0x1b7c30d8d2a9adb 0x35c617f83569adf) (w 0x35ce2d886151525 0x35d632f84290bb1 0x322c6bbc1190a21 0x35e6380850515e6)) (q (w 0x49c467807510e5 0x2e64153821a90e7 0x288c4324d7b84e6 0x2fea6bec6a90e02) (w 0x24464584830a0a 0x30041384bfb884a 0xbb406385130052 0x52465286b10626))))) (q (q (q (q (w 0x294c1f383b3069e 0x1a120a4c23b0dbe 0x2b8a1d9c2f719e6 0x2432529c5b1041e) (w 0x1e9a486c413081e 0x2326bfc39d074e 0x10ba6c0c31b03f2 0x6c2e04d83894e)) (q (w 0x19642438a229b0b 0x361e181831e890f 0x4626c4c4fd1661 0x145c3548507197a) (w 0x297a6c5c423165a 0xf6c6c44d8d820e 0x272c65884ff0a46 0x4b419980030daa))) (q (q (w 0x2e5e35f8b969b13 0x19864c886611366 0x1f1452e87730f5e 0x24741808cf70f82) (w 0x29742a286608f5f 0x4b40c787c10f5e 0x198648e830119ee 0x148c34584fd0401)) (q (w 0xccc001857307aa 0xc0436a833f0446 0x29744e889cb17ea 0x26f4096876d0ed6) (w 0x167456242018a82 0x1ebe5d388b88447 0x14325d3c48b19c1 0x44206450d8a8e)))) (q (q (q (w 0x33862168429001e 0x15dc00884110a29 0x34fa2bbc00f0016 0x105c6594cf78482) (w 0x1a3a238c47108de 0x110a21cc0650872 0x1d041184443807e 0x32ce0958d388463)) (q (w 0x61e3808505030d 0x92c5988b710271 0xcfc2a383330006 0xc04096835d0d9a) (w 0x21543e38bf507b6 0x362402486c08273 0x15cc09689cb09fe 0x14942b884428d83))) (q (q (w 0x4b41a044438a46 0x1d0c09a896e8683 0x126e27e849a826b 0x15c61ed821f1549) (w 0x2dc60ee858311a9 0x34e6082810f1001 0x362625384c1001d 0x8ec6958d2512e9)) (q (w 0x143a692c6df0c3a 0x363e2088d2b881a 0x3646007800b0022 0x19240fa8b0109e9) (w 0x2c065ca87151346 0x364e3168aed107d 0x194c4d181f50b79 0x29bc18d4d958c92))))))))) (q (q (q (q (q (q (q (q (w 0x343c0fa8a6f907e 0x25d26cbc9131346 0x12724bac61d05ee 0x4043a44d9997be) (w 0x2a3c18d4d9b81f2 0x366e6cd8d7e951f 0x2e5a6cec30109e9 0x68c3e0819714ba)) (q (w 0xc0418c878513d6 0x35f455e4d9f826e 0x25c2008d0b06c2 0xf746cf891d05ee) (w 0x15bc4d98d6f1296 0x73c46486cd0736 0x22ac4b081c511ce 0x90406282d69b3f))) (q (q (w 0xffc1468d0b0cde 0x36860ec8d6f07f6 0x26cc3c2828513d5 0xc0418c824b01da) (w 0xa3438c40ed9296 0x25c68583611afa 0x2584455891d05ee 0x252c1ee80ec850b)) (q (w 0x7146cf8da111ce 0x34b414289611156 0x150439985511322 0x3b62cf853d0a7e) (w 0x5ec288805710fd 0x86a0afc17b02be 0x15bc20083f10506 0x2b7452f839b046a)))) (q (q (q (w 0x57c0798105021e 0x1e1c0d980af0162 0xd0c3e087c50ef6 0x252c18083dd026e) (w 0xad44de83190a32 0x8740e288e704f6 0x76444581cf1192 0xbdc04b863504f2)) (q (w 0x1c5c380881282bf 0x8cc1468cf30766 0xbdc04b827902be 0x22ac0a1891d0c6a) (w 0xef4248414392c2 0x146a0afc6530ade 0x13d452e82bd0e42 0x89418086030b5e))) (q (q (w 0x57e313815e850b 0x1924445806b19e9 0x180c131871b03b2 0xe6c65b822503ea) (w 0xc644a58785050a 0x2734082851080d7 0x31a215ec88114be 0x26722b7c28d07f6)) (q (w 0x1c6432d869f0d56 0x220415e856f0e36 0x26cc03582bd97ce 0x25840a1824b02be) (w 0xc642cf85a30e66 0x14f44c885411156 0x3b415a853f1372 0x50e04f829a80d7))))) (q (q (q (q (w 0x20bc1e687c7192d 0xb641cd80470802 0x23e414283a7073a 0xa16515806a808f) (w 0x26241ad80471179 0x1a8c350890f037a 0x1b4418c86ef0ca2 0x227c1848a41127e)) (q (w 0x3b403582851316 0x3302023c53d0a82 0x194c21186271176 0x24d44778c2c80d7) (w 0x14fc2a0859d1156 0x240c49440ed808e 0x227a14dca2b050b 0x3b414d83099456))) (q (q (w 0x11e2a0853d008e 0x143a076c101057d 0x89427f429b8a0a 0x2e5c08082908a7f) (w 0x1f0c52e879b1056 0x167e1ad83010f82 0x6d43b68a5d13f1 0x1a020dac0fd1742)) (q (w 0x1edc67e4785897e 0x5b243fc35f02da 0x1f143b5880b1832 0x4dc1ae8bf51962) (w 0x13e45e78af49177 0x1f1440585230d16 0x2a22481c13713d6 0x276c28849cd812e)))) (q (q (q (w 0x276e38085050ac2 0x5e452f823518e5 0x27e66458511020a 0x874055867105ad) (w 0x1f1c3bf83430366 0x148c32c880d10ca 0x27e435484f90e2a 0x4dc180831913b6)) (q (w 0x15cc1ee88bb1156 0xec455c828d077a 0x26ca544c8e7077e 0x1d542cf899102be) (w 0x2a2448e835b192e 0x15cc18c83bf1192 0x239c09b83dd1372 0x26cc2cf88c89513))) (q (q (w 0x264427c815f037a 0x89464b87551556 0xf7418c891d06b6 0x4146b14755826e) (w 0x143c645851118e6 0x285438e869c985b 0x26cc35f85af0c02 0x30b435484f9172a)) (q (w 0x264421b85211016 0xa3454482cb139a 0x16541808319077a 0xbdc09b859d0a32) (w 0x22ec45589b90eaa 0x11c366857307ba 0x1aa44fc469d91ce 0x1c7617b82810e32)))))) (q (q (q (q (q (w 0x291c38e8baf07e1 0x22ec45587550d3a 0xc6402388e707ba 0xccc4dc85730d9a) (w 0x272c129831e8d3b 0x5b43b6876b14ba 0xc04096835d01fa 0x136405a80d084a7)) (q (w 0x28ec3b28069013a 0x10f427d8d7f1642 0x148429183db0456 0x272c65884ff0ed2) (w 0x5b43b5877113a2 0x3f41d3839d0242 0x724464888b04a6 0x15cc4de897d0382))) (q (q (w 0xd7409681a90602 0x11c34e81c51156 0x2c5205ac9b90d9a 0x2d8c639899100be) (w 0x22ac0f1877901fa 0x232447383190a32 0xd428b40d18236 0x5dc0ba888104e2)) (q (w 0x16741198a6701a2 0xef45ef828d1372 0x3461df83b11572 0x148c4f1868b063d) (w 0x1db43b58a5d1396 0x49c07e8c9302ef 0xc644558807087b 0xa24629852089b3)))) (q (q (q (w 0x11bc3f487e31012 0x10dc304807909b6 0x76444582bd1322 0x2f7c068891d09b2) (w 0xe6c1df83bd1192 0x34647389b90ae6 0x1332144ccf30e35 0x19c405f844b1026)) (q (w 0x322c432840d1896 0x28d435487010a1e 0x32ec6338d3f0e32 0xba452b42bd8216) (w 0x10045ce8bde8d3b 0x3443aac69d0e3b 0x19d44f340d18d9a 0x329416b80c71732))) (q (q (w 0xf9c1198a670376 0x31e1d88ab9051a 0x271a0bbc17702d9 0x29744e588570d16) (w 0x1ec0b9876d0ed6 0x34d444541bb81fa 0x26cc0e486030c5a 0x4ac0dd899102be)) (q (w 0x22ac40380fd02ee 0xe6c4de897d0632 0xa3415683bf1192 0x31e0e280c7123a) (w 0x180c079862d1a69 0x28d435489b30a22 0x201c0e4888b0e32 0x22ac0638289123a))))) (q (q (q (q (w 0x2d44a580d1038a 0x1b3418c80471372 0x276c43240b58ae6 0x1a0c5648b05097a) (w 0xd6c48140c78c3a 0x3461cd857307ba 0x1abc06284c70bf5 0x90460882d703b2)) (q (w 0x3444a586df17be 0x239c063891d09b2 0x1b342ce85190b2a 0x23241de839b0ae6) (w 0x19bc1d88ab9077e 0x94c4a540c5851a 0x31e0e281491156 0x2d643dd89d31115))) (q (q (w 0x252c0fa82410636 0x201c12980fd1366 0x19bc18c88ab053a 0x3142068c0c7123a) (w 0x11c20afc6530c26 0x169c20c84330ac6 0x1e426d8b8108de 0x71406841bb8c1e)) (q (w 0xa344648ab9018a 0x1b341cd83bf0762 0xf7445d40c58ae6 0x35c13c40d18ae6) (w 0x252c11d83b303c6 0x239c2ce88ab01a2 0xfc2068c61d05ee 0x1aa4381865b13f2)))) (q (q (q (w 0x291c4ba87190e36 0x1b3418c82f701a2 0x167428c8595057a 0x40415c40d1818a) (w 0x19ac41b874104fe 0x10c34987270582 0x6cc2908523096e 0x29743c3880b10da)) (q (w 0x1f143e3817f0302 0xd6c4f581a30f82 0x35e18083dd026e 0x35c129c71d1295) (w 0x25f44de85730bba 0x2324068891d0d3a 0x14642ca88e7057a 0x34606286cd0b3a))) (q (q (w 0x13fc00083db045d 0x5b43b586c11962 0x31c07e83a7073a 0x92c2ee8573137a) (w 0x5244a5835d025a 0x5b2000c1c51156 0x2642063c12d0402 0x1fa440b81bb1ade)) (q (w 0x222c13b87710eea 0x484063894b0392 0xa7440380fd1366 0x26f44be83191156) (w 0x71448e81c11192 0x3440e088c90002 0x11c2b980b5018a 0xddc21e40018d9a))))))) (q (q (q (q (q (q (w 0x1a8c358834e816b 0x31e09b853e818b 0x4c33f86531af5 0x3cc31640138c3a) (w 0x28d435487bd0a22 0x4ac42b40d18e32 0x1d6407e8cb901fa 0x35e35c86e910aa)) (q (w 0x6617872f0001 0xd74095c86f0f89 0x243a0a4c13717ea 0x4dc29080c7086e) (w 0x2acc4f540c79396 0xfd2100c3dd026e 0xc041ac81371566 0x9fe0798cb8845f))) (q (q (w 0x35846ae869f0f21 0xa261dd8a4b11d6 0x32ba14ec6b71971 0x215442587c71396) (w 0x1ba215ec6c70dd2 0x2afa1acc37b16f6 0x814194437b825a 0x34041f186ab0767)) (q (w 0xfd61dd82f7148e 0x10f658981650431 0x11be44580771321 0x1d8a238c11116b5) (w 0x1d040d986690cce 0x1d43c3886d0e4e 0x1a4c27e806f00c6 0x2aac2d287c50f8e)))) (q (q (q (w 0xf741b3822515aa 0x23ac5ef4063824e 0x252c0f182fb0802 0x239c08a897d00c6) (w 0x18e455891d0776 0x1a0c179866f1ab9 0xbec4c88d2d09e6 0x2afc0b8888b00f6)) (q (w 0xf741b38cb10ed6 0xa22179c1270aea 0x45c52f8243168a 0x2fb418686df0212) (w 0x18c4dc82f31296 0x167448e84711156 0x292a031c8e70aea 0x2e2179c3bb19ae))) (q (q (w 0x45c52f84b78102 0x4544758b5b0212 0x139424a848b05ee 0x14405c44c785e6) (w 0x82c2668a5f09b3 0xa0416982d10622 0x122c671832b0662 0xa0c1f8453f892a)) (q (w 0x20405c83f18502 0x14fc084811714be 0xbcc245849509ca 0xbdc52381e31122) (w 0x16541dd806311de 0x167428c86cd185e 0x1cbc49a8115008e 0x2afc5f140638002))))) (q (q (q (q (w 0xd9c11284ff0ed6 0x2c8c21e453f825a 0xfd45fb830d1846 0x874144443d8776) (w 0x206c0b8876b09fe 0x4b427084e5097a 0x205c27e81ba8513 0x1dc43ba89e10fd2)) (q (w 0x1ec0e481711116 0x1a0c3298d2d1366 0x6ee4de897d0d02 0x19ec2188c8d09fd) (w 0x2afc38b868f0ed6 0x2ae4445870300ea 0x19b414481bb05f6 0x96c096853f1372))) (q (q (w 0x714455843d1296 0xeec1798573123a 0x18c3668c2f07ea 0x1cbc49a81151192) (w 0x312a000c0470002 0xa7c34040478012 0xd6c05140638cb6 0x4dc096888e8377)) (q (w 0x5b43488a6284b7 0x46428a417782ee 0x44005800f0822 0x143a144c65f19c2) (w 0x1a8c38a8c8b1896 0x28ac377829f8d3e 0x10f62cf8c9685f7 0x2e5a29fc3dd0291)))) (q (q (q (w 0x208c3cf87591352 0x180c0fa8cf51676 0x15d611283010d7e 0x233c459853f1125) (w 0x87408d8cca8bf7 0x1baa33dc34f06a2 0x2e5a349c6250d42 0x24fa34ec0fd19da)) (q (w 0xbec00046af9456 0x242217dc0010d26 0x2d4c27a46938e66 0x2ba2360c3010aea) (w 0x5ca3a0ca33104a 0x194417d47639a3e 0x1c0467042fb8002 0x353a2f2cb950bca))) (q (q (w 0x1d9656d833f0d2e 0x149c03880f71685 0x1d9221cc4390d1e 0x95a2f5c5eb0d36) (w 0xbec000873316de 0x364c3548b008003 0x21344e488550eb2 0x145420a847684af)) (q (w 0x1c6438d86a90c92 0x3cc12b82fb8736 0x95e42689c90c5a 0x1aa434c8bfd0e29) (w 0x7d44e48d9309ea 0x272431680f305f6 0xc7450b892685f7 0xb6c0a1469b8602)))))) (q (q (q (q (q (w 0x279c3a1807d0c92 0x40407c8303044e 0xc6c27a882701e6 0x25b43cf87591b2e) (w 0x7d41ba8d0f134e 0x13723c8c9131346 0x208c44d8d95082a 0x268c48985af0f22)) (q (w 0x186c63847919a1e 0x269436f866f0482 0x221c34d89430f22 0x230450481d907f6) (w 0x7d41cd83bf051a 0x150c4c385471146 0x244c4d182570dd2 0x1e461ba86cd1a1e))) (q (q (w 0x250c5a280bf00b9 0x34e40ba8179156e 0x144414589270f26 0x1f0432c865b1412) (w 0x1aa435587030e02 0x1c64068871b0d3e 0x1ba42a388a30f22 0x268c48986cd04ae)) (q (w 0x260c1ba80011a1e 0x346000892d1356 0x233c12bc5830169 0x151c366839b039a) (w 0x10045ef89068f23 0x1c0c0e68ab90bf6 0x1e4438d87190cb6 0x224c0eb85471166)))) (q (q (q (w 0xbea2fdc1dd123a 0x1e4642a884d0eb2 0x11dc403cc050635 0x144420a864901e6) (w 0x1c04282829b0e2a 0x3cc67d447783ea 0x8fc59d88451046 0x132c34082d70c92)) (q (w 0x229c23b859b0ce2 0x282c44b83fb1ad2 0x88c44f869b09de 0x1e4437485470a86) (w 0x1b3428c860d03ea 0x2ae4146839b03ba 0x2d4461469b8762 0x229447085470b06))) (q (q (w 0x77436681cd0d36 0x1d4205ac3bf0736 0x88c44b80f3026e 0x1e4437485470a22) (w 0x1a6e0ee860d03ea 0x23844a285470291 0x2f7c34d88a51186 0x73455c8401079a)) (q (w 0x1c6432d86a90e06 0x260c0eb80b50e36 0x2d60ee86b50d9a 0xc6c3dd87731ad9) (w 0x3f435a83f30736 0x27444f5894a8293 0x10043b583cd17be 0x1c0c5028ab91ada))))) (q (q (q (q (w 0x52438d87190cb6 0x75c0fa88c901fa 0x17ec05a89b31156 0x2d60ee86b507e6) (w 0x160c0938c191971 0x1ba442589cb11a2 0x1b340ee88950a8e 0x24d46888983039a)) (q (w 0x406886b5016a 0x250c08d899c816b 0x10dc2c180c70a42 0x2b12063c9cb130e) (w 0x1ba442580c701ae 0x1a7c31389870a86 0x1b345ca8c830922 0x244c4d3896d0ca6))) (q (q (w 0xe6c49686b906ea 0x57c6ac89a5077a 0x32ec460828d055a 0x31844d240c78ca6) (w 0x221c267861300f2 0x19940ec86810cfe 0x160c5d687271146 0x18442a186b90d9a)) (q (w 0xf9c5fa894281a3 0x1fac06888df158a 0x212c42987c713de 0x100437483cd10aa) (w 0x5942a186110dea 0x1ae40638d1516ca 0x26ac48988c106ea 0x32ec2da86cd125a)))) (q (q (q (w 0x3cc15b40c78ca6 0x190c28a40d18a2a 0x2ae466c40d78bb2 0x138c0a4c3b1051a) (w 0x1aa438080d719c2 0x1c6c38a83bd0d4e 0x405a8653018e 0x31e3988956816b)) (q (w 0x57e05a80011356 0x50a248c4c900c5 0xc14080807d05be 0x29cc27a831b044e) (w 0x208c40c879f0eb2 0x192430d895b1676 0xbf41c186810d06 0x21f42648063078e))) (q (q (w 0x76c5de8bd50b36 0x13bc0e88a0b038e 0x151c2a1889912a6 0x11dc0fa87910dd2) (w 0x24244ae89591a46 0x1ad405a85190e62 0x260c363839b02be 0x50e398892280fb)) (q (w 0x104a03ec0b500fa 0x3044554805701c2 0xe2c4a5838d093a 0x6944738b03078e) (w 0x14446458d2701e6 0x180c4c889b909de 0x1ad428284770c1e 0x258448e839b02be)))))))) (q (q (q (q (q (q (w 0x1c4c49a86bf016a 0x297417d42278cb6 0xf4c53b42fb8d7e 0x71c0ed88e71116) (w 0x329c286816c88ef 0x252c24e86df0236 0x16f44dc85ad0cc2 0xc6c3dc881f1676)) (q (w 0x1ad41c588c901fa 0x7d435f89610736 0x222a24ec91d126a 0xf4c1fb82e103aa) (w 0x22ac24e81c311ce 0xbec3e8876d08ee 0x24d448e839b0d6a 0x35417e42e192c2))) (q (q (w 0x11246858481058a 0x180c4c889b91762 0x138c17085fd0c1e 0x196432d822710ca) (w 0x24740af80b50c92 0xf1c0d289e681ab 0x300a113c7150e06 0x35f2170c9910a1a)) (q (w 0xb842778a0b0922 0x89c1e288c901fa 0x1f443b684771156 0x24741cd86b505f6) (w 0x1c544b089b3126a 0x26e46538d7c844f 0x89c30786031322 0x35438a869f0d4e)))) (q (q (q (w 0x2d403e891d1366 0x8fc49c407d82be 0x2354249892700ba 0x130c082817502f2) (w 0x322c44c858f0996 0x1f042a385ab0a22 0x138c3c882fb0dd2 0x25645e38d230516)) (q (w 0x260c39889231212 0x354423b40d58d6a 0x207c6a94175837a 0xc6c17087b9194e) (w 0x1afc35a83a301fa 0x1f820bcc91d03ea 0x89e4c8850d00f6 0x222c17ec07502d1))) (q (q (w 0x49c28881d501e6 0x5e446481c311ce 0x1f443b681751156 0x26420bac91d0d6a) (w 0x17f430789b90ede 0x5d44e482fb1676 0x258443286bf03ea 0x35448e89351366)) (q (w 0x1a7c35487030e02 0x1b3432486590cb6 0x1f438d87191ac2 0x1f60af86b5016a) (w 0x1e444c81db10f9 0x34420a846d00f6 0x215442987590fd6 0x1ae421b85430dd2))))) (q (q (q (q (w 0x248c484895b12a6 0x359c35a83c30e62 0x3465ca86a9165a 0x252c1fb8a29192d) (w 0xb1c473834f07a6 0x1a040e182d9058a 0xa2c670867109c6 0xe6c35a83c701ae)) (q (w 0x3564b08935123a 0x21942718b2900c5 0x26e406a82a31aea 0x1aa4381870101a2) (w 0x320c366869f0d4e 0x194c5ca8a351ace 0x1f605a815f00fa 0x255a05ac2251465))) (q (q (w 0x44d587310c8e 0xeec51a40d180fa 0x44d580d1018e 0xf7415e40d180fa) (w 0x236206ac1370b06 0x3c0058011039a 0x5d613f851082bf 0x277a0bcc5471755)) (q (w 0x191c03e42bd8b06 0xbee1f98a04858f 0x8942dd89c90a35 0x254c421895b0b5e) (w 0x2f1c1ee80d50a86 0x1054255864911aa 0x145c4f381c70a0a 0x1adc30681111406)))) (q (q (q (w 0x1cc448489591132 0x34435a807d0666 0xd45a643c5858e 0x145a24ec26b0923) (w 0x444186826b0922 0xf1439888991272 0x6fa135c2c700fa 0x2caa0dfc0c10b1e)) (q (w 0x148c32481ed0e46 0x1ac427c8715065a 0x21543e381750d52 0x212c4e5884d1392) (w 0x151c09686c70dd2 0x4b413f86b70c1a 0x2424306807d1272 0x151c06886b50e62))) (q (q (w 0x23521e2c6b70d8e 0x160c21884cd0182 0x124629185250ada 0x49c46a83eb037d) (w 0x138c33884910236 0x3bc38a8659178e 0xa1c35484f90a0a 0x53c1f5834c8923)) (q (w 0x5e43fa88d5047e 0x14440798109022e 0x212c4e583c50922 0x18346ae86b70dd2) (w 0x151c398890912b2 0x1ad408a86c704d6 0xb1c03e80d111d6 0xce410e8b7c84d7)))))) (q (q (q (q (q (w 0x12744a543c5826e 0x27442d584c3078a 0x21943e784e30ce2 0xe6c32c83d308ee) (w 0x1a8c35886ad0a0a 0x33144f3851711ce 0x1ad408881c71406 0xf164758d5d123a)) (q (w 0xcb2126c24d12d5 0x1ac432c80931766 0x11de28889e70a2e 0x1a6418382550499) (w 0x32642c0857b07ee 0x32c43e9833d0672 0x1dac3b989c913a2 0xf44096816d0eda))) (q (q (w 0x20c05b80d8849b 0x288c64281e105d6 0x956277850f04ca 0xc1e175808301b1) (w 0x321443281e1017e 0x141438a86590152 0x13bc50582550d52 0x45c52f824d0a1a)) (q (w 0xe6c23b80f30212 0x25f435a894b1666 0x357415689b3123a 0x1b3408a88ab11d6) (w 0x2a6205fc961078a 0x6bc4b7874f0302 0x1dc43c089cb0f36 0xf4c09382270ed6)))) (q (q (q (w 0x183c4de897d0b06 0x362113c99100f6 0x132c16c805f04ca 0xfdc3f0851703c2) (w 0x89c3ea87751416 0xaf429180fb101a 0x239c2c183d3024e 0x138c46489611156)) (q (w 0x53c0f5845a849b 0x30450581bf099a 0x14641268c8507d6 0xab44d9891d0d6a) (w 0xc344b083c50d9a 0x3bc27c82c7017e 0x1c641cd8287022a 0x1964432867109c6))) (q (q (w 0x144428286a90e2a 0x344475826b1aba 0x132c18340ef80fa 0x2114699826503c2) (w 0x3bc28685170b56 0x1c5432c886509c6 0x45428886a90a0a 0xf1445588eb1aba)) (q (w 0x1f406882c712c2 0x10642e040ef84d6 0x89c0a7c60f03ee 0x95450541eb9322) (w 0x1a2c34b81ea844f 0xd320f5c127057a 0x7aa126c3eb194a 0xb843b689c90a1a))))) (q (q (q (q (w 0x2e20f5c91d0d6a 0xbac04187150cb2 0x89c0f086a90a0a 0x93447381eb09de) (w 0x42408b8a5f047e 0x1b3405f80ef01e6 0x357415683c51156 0x9ac4d989611192)) (q (w 0x3444758115058e 0x2d04196408380fa 0x338427186710cfa 0x78205fc6a90a2a) (w 0x16ac340858f05d6 0x35d45e384e30ce2 0x1cc46ae80bf064e 0x194c64188eb022a))) (q (q (w 0x28d41dd87010d4e 0x20c5ca86a91406 0x1b5a077c0d100fa 0x1dc44dc84150bfa) (w 0xb8463b8a450baa 0x1ec05f80f3064e 0x22ac4c88d5d0a1a 0x280c59680ef123a)) (q (w 0x320c35386a90e02 0x20c3298b95146a 0x1f603e80d111d6 0x46c1198bdf06ad) (w 0x272c49385231286 0x16ec41188190f8e 0x4c4d28a270b5e 0x196420a87930ce2)))) (q (q (w 0x1a8c35884f90c92 0x14444f3851713b6 0xbdc4d186b70d8e 0xa1c14081cf125a) (w 0x237c2c185190b2a 0x18d46a04013838a 0x276c4c386590f26 0x1654009854313ce)) (w 0x71417b8519050e 0x13839e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979337303),(1,1491011),(2,1805979735667294212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,2821354642355054556025407055864083029338882135),(17,128450877253388956818538501),(35,1067478469435760787),(37,129659876868988179732037639),(49,1139541561568633005),(51,732891938021731965830582026247),(53,139103590490260),(62,139104865288279),(63,178283314408939000453610389508),(70,3434472669205577010997255577311419462680887300),(73,905323042850537620),(81,11274756136),(82,2150158270771006118234128973406212),(90,108202661339699891323461673),(92,4422080338314117699579800034803847),(98,116011228913830),(99,123158188204128),(100,4219251282054889266484086431613062),(103,15099961385),(106,299616552193149982702964236319),(107,584376917884746612275324223656),(109,5679292589441629160237343392727046),(110,68915449876284992362192921),(113,896324638145159302),(116,8781695141207319584934),(118,93091014604860055328366597),(120,968373436022988947),(133,139101979811997),(137,15369216133),(138,16980025501),(144,292182262275129489590264692755),(149,93997229354225109351735318),(154,540425225560827177691266369660657659428868),(156,513173892260282392911356667070961321918468),(157,1108012515215138985),(159,1108003719927357575),(161,105565196853300),(164,9335115465172194959549),(167,107598678045244540498288645),(173,963870386419859607),(174,118207768846472),(175,8302016731151454445598),(178,1139536612759666865),(179,1062977069301235887),(186,4259605633923949642734853144387606),(187,1906764406486521684917171431587860),(188,2454463750953809554478027239530516),(190,1062977069368484009),(194,389329884951174371177438964367626783047694),(195,1139532766213562525),(198,6937351633872806237982882082660359),(199,1396151622304178198),(200,138003609215111),(201,135254830145734),(205,136901277958196),(209,2393557084698699248605933741490198),(216,10551960974367977103386),(218,19608019702233995831483512048064897049),(221,92362802389045),(222,14094147737),(223,68009715161149553970987158),(242,13208413748962578186278),(243,13208413748962577801223),(244,135802303979684),(253,8560104498502420471974),(255,13872496534515737878569),(256,232759326963731765112273805343),(257,49187358565167906968323662714765377540),(264,3449191),(272,17614360255194815450199064448174727207),(273,123708010381336),(275,337597496782756133212133018678223413764216),(278,262460819745340580137078677510),(279,232759326963731770060076130335),(280,3300651863796167059305211869282711465090924548),(292,1035937327917416615),(295,125907571515539),(297,76473708544983949225426998),(299,2454463742490701506278277685420057),(301,711652309847171095),(302,138550545686580),(304,8781695141208258961583),(310,118210789040263),(315,84628054252205135909519377),(319,3022378648101197746874070815940630),(322,1121506268646277172),(324,626469297182805269617078141080),(325,12483674284),(326,139101174472878),(327,299612623073582792313586130969),(328,7261835529744121302002566739337220),(331,74357129229057803246780548),(332,107598678058756990325727277),(333,1794244),(334,2454463747326921419673296682795028),(335,139104798671048),(344,886458763716739079472035536943),(345,2924825),(346,136354877857879),(347,93096623194259814051389460),(348,93089354384378223936118804),(349,59488916131983744046680402108340305926),(350,2393542236974973431819054054817812),(351,93091014604860055328292869),(353,128452426897000134244352014),(365,14610298719827592028177),(369,32038895664264827462058000),(374,106115355779241),(377,9335169507267272155256),(381,1116998818513813534),(382,84626873593021627793309713),(388,136899398795288),(389,14646976032994075500562),(397,11363464596172608667668),(401,8560081978854747472005),(402,819739254820618292),(411,8376892688969619483514553105850423),(412,11437260579666835849238),(416,819741999438700567),(420,1135011022027219100),(421,100617462030469),(422,104465886920854),(426,1107989974220185750),(428,20106967032958327989299375140134764566),(432,127005338443912),(440,869295345141858454),(442,92367097372725),(444,9076870068535266418886),(445,693273021577830176429269262353),(450,93696104726487173115076646),(451,108202919607636519910301769),(452,126035017979635242799349786),(453,7084410015749225414812),(460,9224227824150620070042),(473,846776247694762153),(474,139100905914525),(476,69520245214845237038596230),(480,5132063718108029397041607838261368),(481,1035937876733272169),(484,15369691337),(487,14429692057),(492,127008492937417),(497,106115691282591),(501,105015642783903),(503,864796144500588702),(504,105015575683230),(506,1139516820744904863),(513,80273342496835),(514,8560329696078257004740),(517,16712122569),(518,108311694327940),(519,109411205955716),(520,116008275722372),(521,124804368744580),(525,1459208065542299652),(528,8301958181607116439685),(535,1026932878649892996),(540,70347190030648805832663825401146011217922598405087254),(542,31133566376633007601950749),(543,17613609726801645310645872814238875652),(544,9076798001593970114583),(545,3813588059175547798050338205386086438236397572),(546,609133602644441514852582883474),(555,963883583378350214),(556,1035941177416278150),(557,1035945575462789254),(558,1035945575865442438),(561,732891939128536606404528775175),(563,1044948926493917320),(564,1013428127148531847),(567,9150485859658302169097),(568,139101174407321),(578,136904701305001),(579,16980222153),(580,15053020595190753755202),(582,112709740839044),(585,113809252466820),(587,933433389199257004003780124697),(588,120406322233476),(589,103367511432038939214929939),(592,732891939128536614101445804040),(594,126035128835749417312296977),(602,139101979844796),(603,4422080338314117699586947598655623),(604,36573991003988746660413476),(605,126941269766614630185615374),(611,76473708544980100465172600),(619,99517749076101),(620,4422080338314966267830386014953607),(622,16980476100),(634,93091014622876103306788905),(639,1022566885453503851782761398294),(640,1801489334743490578),(646,1117002664724062233),(653,69121965406459675224003245069211983910),(656,12617996333166656798742),(659,232759326963731765110260285460),(661,109413554888838),(665,122060220711062),(668,1013428127551529110),(671,26599578012717785949642777),(676,1761413),(680,2040039),(682,126035128804232467466305562),(686,14698111124),(695,9334921799941246599303),(696,93696104703966975753576489),(698,32644797613768524266119209),(699,8412697195593711812756),(716,1071984270166769830),(719,93997782959210404992327709),(720,1040449725382860936),(722,26598434314576969620201480),(729,15436906723),(735,1040449724912705683),(737,108203214755541699262930982),(738,93696104744499372198453273),(739,16980254925),(741,2072825),(751,13208364209366677250121),(754,139103590531241),(755,113643491687314119574593577),(756,1076488417469587590),(757,160630559239934251580816217814849508548630),(762,13208945173718607781929),(764,1482899),(783,129757876101316),(784,1022571721747150195846537592854),(789,16711983305),(790,1032518461159475436245003608084),(799,13134604256868827963460),(800,2150098843603716468584700197396484),(802,3062943467308501087721965318512660),(803,1139536063003795624),(807,32947139744644019507281964),(808,2039977),(817,1135037413527748780),(821,1648378493358686254),(825,131407076245678),(829,40877614981350712287078843122203680841),(839,232759326963731765110260285448),(841,105564391350312),(842,107599010100150317097787465),(846,2048741264342649994426199587364886),(848,9335174033409303806120),(855,136901412061238),(858,15100870713),(864,6247608631146257103082712321138729),(886,16712122537),(892,1071980419862626473),(895,136901345738905),(899,138555311210682),(901,1139538264174731440),(910,1139516821214781616),(925,123709957988553),(926,1751936540138848260),(927,11437233557518174904345),(928,2089338279360887753965761592606728),(929,1787965337157812228),(930,136902083084342),(931,126033025614159698469126149),(932,1823994134176776196),(933,1842008532686258180),(934,99516138307731),(936,36572293687334791498874900),(937,126034501461787381667758092),(938,139101174464695),(939,3514653),(940,3547445),(941,84931392511760914035556374),(942,14499618272979467206722),(943,6957158679337665959704388629356582),(944,7785431306752970793092),(945,217895582867795194648474058760),(946,160630559239934251580816217814850313961494),(947,105565935476894),(948,3481873),(953,3514649),(954,3547417),(956,963857191877664901),(957,3416349),(958,38365811920806453636391324482660539411576364630033),(959,3547423),(960,3383583),(962,1071986468653228208),(963,3514655),(964,1116992766971650089),(966,103367511405016790553796627),(967,9150634525732254580777),(969,1008926177124515936),(970,2416911),(973,3481897),(975,3547433),(976,14942340130748496445506),(977,130568047225458517709733902),(978,9076811512392852299974),(979,1819512527466643500),(980,1842030525603495980),(981,126035018231867610875183154),(982,2109620692288900960889202582781972),(983,1013415473569841180),(984,1040453574143393993),(985,84629271876933285769805832),(987,2531609),(990,125359358943332),(991,84931318742799567664070676),(995,3547447),(997,1108007568822427798),(998,13872496536165005320245),(1003,80273342496875),(1004,981897982156013608),(1005,1026900988382969956),(1007,2941239),(1008,84628054391824971097907208),(1011,127558718603397),(1012,3481929),(1013,3514697),(1014,84122706968709),(1015,9076662876011016405140),(1016,900800198816596040),(1017,14610298737421724516418),(1018,864771401797632064),(1019,1134987379439861884),(1020,963850593599782998),(1021,819735405523927094),(1022,1035908187637710950),(1023,684627416702812184),(1024,1008886589873487968),(1025,103669669163025493486485540),(1027,13171245515396144726036),(1029,3514711),(1031,810728206269186100),(1032,16980336840),(1034,1035953269896061033),(1037,900803498021822473),(1038,3449189),(1039,3481957),(1040,1116976274297233449),(1044,136901277696052),(1045,3481959),(1048,14647106653327127003140),(1049,269902968788186869195566759980),(1050,122060220588185),(1053,26296534901074886576562205),(1054,138555109081185),(1055,1032473428561865710277509947433),(1056,20273120547284908781218140492195577876),(1059,1026930677478531177),(1060,1044945627757215877),(1063,1121523862712123545),(1068,125908041670792),(1070,3416445),(1071,125909182521480),(1073,1108009218089869510),(1074,1117012568181407864),(1076,217896187330714010261827797000),(1081,50780714243507894331039753),(1082,110513066672275),(1087,299608088088950564330819207188),(1092,15089828501747556081668),(1096,9334921801040758481065),(1101,13134545706772720951337),(1102,2454463747326441678224943078383636),(1108,76169447826614099730939934),(1111,106109314777116),(1112,1026907583170732119),(1126,1026940575633997924),(1131,70126147096801536703266948),(1138,1107989974220185766),(1141,16980025517),(1142,846786653651262990050518048787),(1143,123158255804569),(1144,103366958002694580072947734),(1145,8560329705973257527462),(1146,2089338279360887753966861708214294),(1147,115462077063302),(1148,3800484172986658979881),(1149,8412661165696912359556),(1150,117659958976631),(1151,138553498476640),(1152,1032474637598514405937420509204),(1158,70126220757662196286144644),(1162,1026913082138239049),(1165,981897982156111924),(1170,1044958822098567304),(1177,1040455222471213252),(1181,1466516),(1182,122060220457095),(1188,76169742915970285777748092),(1192,1031423831812767891),(1199,74357498236005667501957255),(1203,1013420430365892761),(1205,3969690553638714945877731433676775144420655140),(1207,65969876167093161339265914265216925700),(1208,122060220211335),(1209,8412616117600708796470),(1211,138553766912117),(1212,968374535467376775),(1213,15101313231),(1215,136899398647832),(1217,125356406153333),(1223,2150190453584401461496005454520324),(1230,9076667379610442629270),(1236,89464347826474012186419205),(1240,16913006713),(1243,9334903781686459678748),(1247,9298230997419579277484),(1249,106115557138606),(1252,3416421),(1253,3383639),(1254,905329639316308121),(1255,9297978755151536250903),(1256,3383607),(1258,2393542229418227824044283816755220),(1259,272378244514564321168350371862),(1260,8412616116501197168692),(1262,12654862765077332918280),(1264,2393557092255444932957290404954129),(1266,1040455223679312073),(1267,16980476052),(1268,93696104730989123407880214),(1270,99517749108884),(1271,3383679),(1272,1008928925903593630),(1273,115462211281029),(1274,1031430430090764457),(1275,762606125262424593148619759641),(1277,16980566252),(1278,1135030814108516382),(1279,1134975282261262366),(1280,108203214782563847118823494),(1281,14094344345),(1282,1116958684728524830),(1283,274854729019115366590001463342),(1284,106113140523038),(1285,15101313225),(1286,118210789040275),(1287,1008890435613491230),(1288,11437373169657520111647),(1289,84119082500126),(1291,2548021),(1292,36572293687334791633207316),(1293,1139536614974365892),(1294,8707894651363880632489),(1295,11363739315200122454036),(1296,1040449725517078678),(1297,14094541001),(1298,999917328266420359),(1299,8486529217774857560160),(1301,2040009),(1302,135802303979668),(1303,93696104703966975552249871),(1304,42038944987387230624259375744352944136),(1305,13208332683068834390054),(1306,16980418748),(1307,139104060145843),(1308,16979435581),(1309,262470492037476332793191841836),(1310,2040023),(1311,136902620135496),(1312,2039991),(1313,12617949331),(1315,106115624304809),(1316,968384434159108228),(1317,139104999710901),(1318,3088693),(1319,1761428),(1320,8301940149614139351175),(1321,1044962122512277637),(1322,9298185943824139755625),(1323,139100838830254),(1324,1044947826982305928),(1325,123709488226505),(1326,3416373),(1327,1116972980930379896),(1328,16980222140),(1330,9076766473647195152519),(1331,855784546259771542),(1332,131407076188334),(1333,810732052009189428),(1334,963854439339966528),(1335,8458527407222744183565357043490852),(1336,1108010315185176726),(1337,3383655),(1338,103367511418528140332621849),(1340,107900983300638041969311782),(1341,1031424932129874068),(1342,1040442026653720711),(1343,1026936177453236356),(1344,1071984268623323333),(1345,1139538263033618601),(1346,16980566204),(1347,968374537145335958),(1349,135254830145686),(1350,116010624778388),(1351,10957636226550998532116),(1352,93998336330025013019721750),(1353,1044961022799585444),(1354,135254360244374),(1355,14430085321),(1356,1783483730447679532),(1357,16712007895),(1358,139100905971886),(1359,93091568025198314727579684),(1360,100617461989524),(1361,12618117935304398225478),(1362,93696104730989123407880230),(1363,93091568025198314727579668),(1364,9224412492627606724791),(1366,732891939054749636707565772838),(1367,389300641935232441916208542080267184160785),(1368,9298230997419579539660),(1370,1906764406487333341657515841339414),(1371,106115489980583),(1372,12953534641),(1373,8043748802220925706372),(1374,139104999694510),(1375,84628054252205135909535761),(1376,103366375415972),(1377,9298172442926567202940),(1378,106109314777112),(1379,389300641935207681905832873525591345864708),(1381,11400484185107714965512),(1382,125909249401001),(1383,129661648008656573673553942),(1384,756683907134595081),(1385,9335097462319832473769),(1386,93695551328666361425813529),(1387,2150128559605231334346751075393563),(1388,10957762327338685743112),(1389,1785067471473744751977227037753366),(1390,386578382959305066761281567924922548912145),(1391,3449113),(1392,33551491928950896100589612),(1393,1044961022799282309),(1394,16712007863),(1395,84628054252211732979187717),(1396,732891031327367257607480066056),(1397,855784545857036423),(1398,14093426709),(1399,732891031327367257607480066073),(1400,69218419579299602711494788),(1401,1126035161940942995),(1402,2352974934330993490893130210467860),(1403,1040453574142902404),(1404,93998262389909286474366996),(1405,2150190453584585897409895756611588),(1406,14430011540),(1407,981897982156128310),(1410,130857454641328),(1411,12618036865012607475737),(1412,2804229396311583113222),(1413,869294790083526686),(1414,2040037),(1415,84628054328774575912042513),(1416,4575283464424686755886),(1418,2089306092919866221473229093109768),(1419,1135026966690889852),(1420,103367511454560235886788630),(1421,15643230826159879274527),(1422,869298644079460476),(1423,968373437633560709),(1424,28317776302989068642133190450579977017154502541316),(1425,103366241173637),(1426,1062977070509400240),(1427,3813588059840100953665745196412329075820142596),(1430,15369650377),(1431,9150553435095270719608),(1432,252559716987521837668862312452),(1433,1139536062668251304),(1434,108203214755541698256355366),(1435,968389931113570457),(1436,1026924081684324520),(1437,107598678076772488547999780),(1438,136905708314825),(1439,8486529194685113376822),(1442,1107994922022486151),(1443,15827558630567299940360),(1444,1071983720276615337),(1445,107598678058758090038738980),(1447,1062973220607885481),(1448,1130538760830238870),(1450,1135024764445753439),(1451,819738703185846329),(1453,139101174407316),(1454,8412679160296561352741),(1455,138548666638360),(1456,262470492037476332790507159556),(1457,110512261349521),(1458,139105000005820),(1459,869295345141883030),(1460,9076843046387410083975),(1461,115461875736729),(1462,103366240837765),(1463,139104932602037),(1464,8301746486029438345280),(1465,124806717800596),(1466,15101313105),(1467,1071982620496699568),(1468,1067447680156934276),(1471,1013430327111630998),(1473,1040432131183132807),(1474,12483698857),(1475,122060220588179),(1476,136352327770232),(1477,108203214782563847118823462),(1478,1031423832416747653),(1479,1108016912255041711),(1480,1040435979809603759),(1481,1107986125795221654),(1482,16980590821),(1483,93091014604860055328464916),(1484,1044931881915957381),(1485,7932901679850289528979),(1487,905331838540906661),(1488,693273021577830175329086578713),(1489,900826033178263568),(1490,9076667379610442522774),(1491,122609909473438),(1492,108202698242201285109932073),(1494,299616552193145460409961259033),(1496,127007486189734),(1498,118210990350469),(1499,14429888669),(1500,8560226111637156855941),(1501,299612924825269208975067521044),(1503,14094344325),(1504,9150589481488032718968),(1505,9150553444993023074424),(1506,3137817),(1507,981897982156210240),(1508,84628054328774576985808918),(1509,609136625549358428175966994566),(1510,15101198431),(1511,1720341),(1512,9150553421901131186296),(1513,67103316016415098771914884),(1514,864795044384989340),(1515,8560329705974398263431),(1516,103366375415956),(1517,122060220588191),(1518,1044949476249747589),(1519,106115691372716),(1520,9298127387684947132540),(1521,1116998821131255824),(1522,767558489734897463724165423142),(1523,13490135173),(1524,114362699792517),(1525,115461875736709),(1527,13909241379132213985288),(1528,2454463750953809558981626464223240),(1529,107598678076773038438522948),(1530,11437373172956055117849),(1531,1139516820879220900),(1532,1761301),(1533,74961961118777638483173496),(1534,107603142224867673034735652),(1535,812120101089506725772310945817),(1536,108312969494662),(1539,1040435979809603753),(1540,67706967156864590407270454),(1541,732891939054749633958316810245),(1542,968378385771700374),(1543,9297974246605583335548),(1544,1040435979809603750),(1545,8043649713130565755026),(1546,138551350992993),(1547,767558489734897463723427094553),(1549,115461875736723),(1550,1044962122311065775),(1551,981902380337037398),(1552,869298094457880751),(1554,74961592138865116760277112),(1555,968389382095954055),(1556,999917328266616967),(1557,74961333834901890245099640),(1558,63475247150362670870610073),(1559,16644571233),(1560,569520428044771572128929030313),(1561,72241878047169870420320452),(1562,2109588500407897874221804132941832),(1563,74357719596934553157623974),(1564,2056388),(1565,812120101569158100485777981445),(1566,117660629868630),(1567,106115154485405),(1568,16980336828),(1569,74960521975457778678505545),(1570,1117002665260949529),(1571,7895918079571503816727),(1572,8449514115399096279176),(1573,1067478469435760772),(1574,8560320698774204096645),(1575,574474001590633507421867573417),(1578,3088695),(1579,732891939054749636707565772808),(1580,8412530547011919970436),(1581,9335056921675506974878),(1582,138549739921448),(1583,138549740380200),(1585,6494042136800291659911),(1586,1761476),(1587,1286291),(1589,1035950523265114246),(1590,74357424376962982666748038),(1591,1022566885453503851782761398297),(1593,54408155911284314405404804),(1594,1044961022799421613),(1596,16712122597),(1597,574473093752453557095543177385),(1598,9224480049372071608498),(1599,123155503849496),(1600,2231322579063310946033274303594518),(1601,16980476083),(1602,9150598493085333971064),(1603,113647291869733835095343157),(1604,14094098579),(1605,1720453),(1607,127008023060630),(1608,887312492832915590),(1609,84628054252211733247762454),(1610,1108003719927685270),(1611,11437445230550093045801),(1612,11437508280944943357974),(1613,13490167941),(1614,59848912444900099224289344),(1615,11437512780696078508057),(1616,139103322226907),(1617,14429888665),(1619,1108012517094449353),(1620,981897982155882520),(1621,1107986125795016852),(1622,113643491687322916674248729),(1624,1022566885453503855081363529753),(1625,84628054391824971768995847),(1626,1040449725517054102),(1627,10957829906074121445417),(1628,2454463750953809558981626464223252),(1629,139104060186781),(1630,139104999710877),(1631,15369576596),(1632,125908175888532),(1633,4990047236500344320192460119933062),(1635,74357424264358147099312296),(1636,126456051982423),(1637,255046176938117856474140295190),(1638,1108007568553951367),(1639,125907571744921),(1640,9076843046387410395302),(1641,9335165015762742583428),(1642,1139541011276013700),(1645,9150337241971252297848),(1646,93695846625190879177261078),(1647,9076766473646994022553),(1648,125908712800453),(1649,846776247426293908),(1650,76473708689106284932571256),(1651,42041865872276319979451679392716234775),(1652,74357498236005666696560809),(1653,7261716711681375559422779744510025),(1655,9076694401208206639236),(1656,9297983259302731743356),(1657,9335119960524209971369),(1659,1139537711600033949),(1660,609136019684333936175377432744),(1662,11363739317949035880468),(1663,93392766444402401131790344),(1665,626468995062080380993931813032),(1666,1013416030305058846),(1667,136901277843508),(1668,136902083084340),(1669,1044962121036144816),(1670,74357498236005667501695111),(1673,76472823137299957770125408),(1675,7379382259649973657732),(1676,7121262920366465163287),(1677,8523409182482702393513),(1678,37886689714225757550382146608555622454),(1680,1139542112867983549),(1682,9335092950470982181017),(1683,123709756670111),(1684,16980082862),(1685,115458519908484),(1686,128108607766600),(1687,93393799696300595745202212),(1688,76473819464163364680687788),(1689,123708951306399),(1691,139105000005837),(1692,1008890439170834528),(1693,8707894651363545030829),(1694,695750715082163462507994734617),(1695,16979968157),(1696,1044948926493753519),(1697,1139523968040353846),(1698,84628054328774575912026129),(1699,11400551742402673942569),(1700,8621046651157975999391358970568708),(1701,1130507972356915350),(1702,1013429776953188485),(1706,130869466929034141844553745),(1707,8486529193585601749044),(1709,8486529178192438960152),(1710,139100369043628),(1711,1035953272043544681),(1712,16980402364),(1714,13154689157),(1717,46528010447185113942586717401507872788),(1720,9076653868810755031091),(1721,127008962584740),(1723,7748443244663047078020),(1724,626472017155223429045707571352),(1725,71637415128336662732808358),(1726,9335183041156771029112),(1727,14905446626656480772125),(1728,3434472669206286910189872893732426283600625668),(1729,1026935627428962436),(1730,881448370657337264746679836677),(1731,93091568025199964062130196),(1732,1076480171736342663),(1733,76473007604740694329196676),(1734,9150292207624044707960),(1735,9798992004),(1736,14631420108),(1740,1040437629076996246),(1741,262463237855265752723526688774),(1742,93091014622876103441031209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2677564 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x318a041c28d1a51 0x4c69c810f0436 0x4e041828105ee 0x2fe2a386c704ad) (w 0x289c5dd83011285 0x30416b82370466 0x19c405f88df07c6 0xe6c32c80fd0f26)) (q (w 0x32f438c87151182 0xbdc28886a90a0a 0x151c49680830502 0x3464d580131146) (w 0x17f43058d41130d 0x19643808cb90f26 0x21fc1cd871b0e32 0xbdc35b86c7025a))) (q (q (w 0x3be1bb85470106 0x2f7c53385fd0c89 0x1adc077894318f6 0x20c14082f71346) (w 0x1b1c496854706ee 0x4c45180d101e6 0x12dc40040139356 0x42408b879309ca)) (q (w 0x2d6c38081e30cb2 0x23bc1fa8a4b0e36 0xa0400981150776 0x352009c2f70106) (w 0xdac06a40d186be 0x4009807c81df 0x7ae27084808027 0x44d58013018d)))) (q (q (q (w 0x2e140b3828a8027 0x194c353870315a6 0x59c146424d8c52 0x9345b280c705ee) (w 0x4c32986290bca 0x4e03e80011356 0x1b8c30e82370b31 0x16b418b84570d66)) (q (w 0x10bc2dd8009000e 0xc7c0798515082a 0x1c5438c86490736 0xa1c24787010a0a) (w 0x1964275868082cf 0xbdc37c816702be 0x1c5433a8d7a82cf 0x177c44f42558e02))) (q (q (w 0x2c8409c4257914e 0x95c5fa80f707aa 0x7e428a84150c7e 0xc7c18e80f303fa) (w 0x1c5431a839b0d52 0x57c32c870b0e36 0x199433782cf04aa 0x1d644e48a7302ce)) (q (w 0x2154426884b0f8e 0x3441af83010f9a 0xab40ee82f70a32 0xccc00189830106) (w 0x3540e688d081ef 0x4e60ee889506d6 0x34407b81cd11c1 0x95207bc9830272))))) (q (q (q (q (w 0x282c37c859b059e 0x150c111889f0352 0xbdc28c80f70a8e 0x350a07bc08303ba) (w 0x2eb45854167936e 0x7741f9889702ce 0x1de468b8c7282cf 0x31ec1198a670c6a)) (q (w 0xbdc0e681df17be 0x59c49042238502 0x20c111898301ee 0x227a07bc51903ba) (w 0x357a0b3cd5b1a36 0x9562fe8281189e 0x19bc471853f1189 0x9540eb86f9039a))) (q (q (w 0x146430585ff02ce 0x21fa0b3c2f703ba 0x1c64461839b01fa 0x23340968701197a) (w 0x1c2c0ee8167114a 0x355a0b3c2f70bfa 0x347212ac9d91a36 0x9540b38b3f0bba)) (q (w 0x146411180f70dce 0x20c0ee82f70002 0x357a07bc07d0026 0x151c1b580d50276) (w 0x57c37c840f0d6e 0x23346548aff001e 0x19641698109022e 0x30845ad869f0e02)))) (q (q (q (w 0xeec525871b148e 0x20c0ee82f701ee 0x238a07bc07d0026 0x30434b88db070e) (w 0x1c8410e82d70a46 0x2fd419f83cd0e46 0x4b43e389cb14e6 0xc0456288551096)) (q (w 0x4e4068835f0f9a 0x17f437c86c70002 0xbdc27186830c3a 0x227a09cc0830ce2) (w 0x2c2a0afc5470a86 0x32b442589cb160e 0x248444b893f128e 0x14644c182230272))) (q (q (w 0x18742fe86c70002 0x1be40af84e30d06 0x77417b80830ce2 0xcdc40c85bc8273) (w 0x1adc06a85830b5e 0x3564528ac5114e 0x32e429386b71161 0x1b1c06a836b025a)) (q (w 0x16bc4018b0681ab 0x24fc4a388d30d6e 0x10c406a8897128a 0x124c0f6826f00ba) (w 0x3cc08481170652 0x2adc0ad86ab05a2 0x292c5238c2116b6 0x57c09c83bb07ea)))))) (q (q (q (q (q (w 0x1be432485fd0c3a 0x138c33886810d06 0x428c808301ee 0x4c0ee807d05ee) (w 0x3562c1820080bb 0x75c502853f1191 0x252c49a88ab07e6 0x14640ee80830446)) (q (w 0xe6c07e8af481ef 0x75c67283dd1192 0xd741f9850d140a 0x252c07b81dd1156) (w 0x14640ee80830446 0x3de4d989350d7e 0x26e409cc9cb160d 0x1a0c0b5861d0ed6))) (q (q (w 0x264428680f300ee 0xd0444584e30ce2 0x339417d8c2116b6 0xeec1fa84c705e6) (w 0x174455808301ee 0x1f400082f703ba 0x19642bb40018026 0x16aa02ec81113ce)) (q (w 0x56e2cd80f789d6 0x59e1bb837d1245 0xe6c079812702ed 0x2408488fa8403) (w 0x44402e418b8316 0x16bc598833e80bb 0x145420a85bb0d32 0x3cc07d80f5031a)))) (q (q (q (w 0x1f1c0968cb902e2 0x21344e488550eea 0x1b1c374884b1396 0x56c5e3418d8d6e) (w 0x22e20adc1c71022 0x235407e8589030e 0x21543ac80d119fa 0x4ea0c3c6c7195a)) (q (w 0x10c469f813b8dbe 0x95629088b912b6 0x235409380bf160e 0xe6c2a1856d0b12) (w 0xf1a05fc7010e32 0x2fc2b0838f0342 0x196c1cd81871272 0x1c0428287150e32))) (q (q (w 0x32b442589cb0d6e 0x254c30589230a86 0x256a05fc6c712b2 0x1a0430e86650bbe) (w 0x1c543818b850e16 0x2fc5e3865909d6 0x2264656884b14e6 0x254c2a1860b02b6)) (q (w 0x248c4ac86c70a32 0x414528840e817f 0x166c10d85050a22 0x56e0e3896717ce) (w 0x1c64288820111a9 0x61e38085051a4e 0x59c0c38487178d 0x15b40ad88990a8e))))) (q (q (q (q (w 0x13bc31a8a0b1506 0x2fe28c8923017e 0x17c0268b151939 0xc9c3fa827100a2) (w 0x10bc28a80f30212 0x3bc49c834b0466 0x254c30586b7024e 0xdac0c640ef92b2)) (q (w 0xfac57587f4830f 0x6240c389390696 0x3bc46a85890ac2 0x141438a87190c92) (w 0x253c125848f0e02 0xb9c15681151172 0x254c30588eb1aba 0x2e3c49c40ef92b2))) (q (q (w 0x29cc42586e906d6 0x1a7c332895b0bbe 0x1c5464186810c3a 0x2f1c32c84eb0e16) (w 0x22640af860b01de 0x1adc363805d12a6 0x23ac6ae82e712b2 0x2d8c0f0405d817e)) (q (w 0x2f1c2828d271406 0x18d437c870b059e 0x3574173805d09de 0x1cc405f811511d6) (w 0x1ac426b842e80bb 0x2fe50181110a2e 0x3be26684d908b5 0x295c0c3c3b503c1)))) (q (q (q (w 0x1be44b382e705f2 0x282c69984c90986 0x1c643548c2c831b 0xa041738bd50466) (w 0x8066458a7e8343 0x1aa43588abd0cf5 0x256c0d082010d46 0x2dc406889391a4a)) (q (w 0x14640e381d111aa 0x254c30585430d6e 0x24e20d0c92312b2 0x2c1c5d6812704aa) (w 0x212c4e5858301a2 0x3463638543195a 0x72c07e8d4510f9 0x1dd406888d50f5e))) (q (q (w 0x22640b38cad10aa 0x122c36389230342 0x254c30585430d6e 0x5fc5b040d192b2) (w 0x106420b80410306 0x1c842dd81b3035e 0x332c640877f1392 0x2c1c093880d100a)) (q (w 0x68621b85af0b06 0x24e41b584970dd1 0x8d416b83cd07d6 0x163c06084cd08b6) (w 0x256c21b81a111aa 0x1a0434186490c3a 0x22e444c82e70ce2 0x45447580bf1aba))))))) (q (q (q (q (q (q (w 0x254c2a1860b01a2 0x12cc24586c70a32 0x1adc4a7895d09c6 0x63402e873112b2) (w 0x3dc432405d80ba 0x3460e388110b36 0x252a0c6c51918b5 0x320408d812d1a96)) (q (w 0x16bc21b82d3059e 0x17f430e89b90ce6 0x2e1434086850cca 0x196427587150e06) (w 0x26cc2b6818d190a 0x344455850d1322 0x4ec4a542558a32 0x10c421b8cb11372))) (q (q (w 0x1dc3f0868f0ed6 0x232469f81d51116 0x160c1e98127036a 0x196c1e3413b86de) (w 0x158438a8719071e 0x19ca12bc7010a0a 0xa2c54180630c3a 0x1c6c38a8bd50e06)) (q (w 0x95c432865909d6 0x95409d88e70386 0x1b344c88961126a 0x146406888ab0a1a) (w 0x4ee21b8c8080c7 0x32040968ce71295 0x19944dc85af086e 0x1c6c34085fd0c3a)))) (q (q (q (w 0x321432c84eb0e16 0x26444d9856d031a 0x146406888ab0a1a 0x18c4758d5d05ce) (w 0x1f4009800100ba 0x14140c58560831b 0x4ea0c5c8650e02 0x187433289b90b5e)) (q (w 0x13ac38586810bfa 0x160c093818b0cb2 0x14344c889b311ce 0x35741738287022a) (w 0xf44434413b91d6 0x8cc4a58363025a 0x222c16b8077043a 0x62e0e581b70372))) (q (q (w 0x3574173850d1322 0x355441741b791d6 0xe1c4458363025a 0x72c4a585af0c02) (w 0x19d433783c11372 0x1c5438c81b70cca 0x264438085050ac2 0x6de4758d5d0a1a)) (q (w 0x10542588beb014d 0x1dc41687eb08da 0x222c2d78437070e 0x1aa433281cb1372) (w 0x1c5434085fd0c3a 0x219432c84eb0e16 0xb9c0c6813b036e 0x18c08a88eb1aba))))) (q (q (q (q (w 0x264406888ab0a1a 0x1744b089b30a32 0x18e000807d0026 0x3417c80950191) (w 0x56c5ea811903c2 0x297a04ac1a509de 0x35745018109044e 0x14440d280a9012a)) (q (w 0x19644328c850a0a 0x35f45fd8a830e2a 0x13bc67286351416 0x402e851900c6) (w 0x20b2031c07d0026 0xd44675811b159e 0x10dc04ac94b069e 0x17c416c89b91076))) (q (q (w 0x2a440c740a98d06 0x26e421b8095026e 0x196c1c580a90c3a 0x13e435687150e32) (w 0x232435186a90d62 0x25844d981d10402 0x10e204ac9351322 0x26e421b8ccb045e)) (q (w 0xab417386830c3a 0xdbc0da88c91a7e 0x254455850d024e 0x163c26484c311ce) (w 0x26cc4be824b0ada 0x2644271848b12c2 0x138c2d586cd126a 0x4c000805d00c6)))) (q (q (q (w 0x1e5415d409580fa 0x17140d980410166 0x1f1c3bf882b0196 0x1a34406880903c2) (w 0x49c0d08b071996 0x15b42c788e707a6 0x12cc4de897d0496 0x17f445589611192)) (q (w 0x26e421b85af056a 0x2f407740418c3a 0x1882054c4950916 0x5c4347876b0e3e) (w 0xfac4a58363025a 0x133422d8059037e 0x78403b80c10316 0x10dc02080a91116))) (q (q (w 0x17f430e86491372 0x19c428686830d02 0x357445582ad05ce 0x25408a88eb017e) (w 0x25844d985191322 0x122c000807d00ba 0x106009806309c6 0x259c17382f9030d)) (q (w 0x34cc26484c30df2 0x18c0208ce51416 0x4c03e800100ba 0x2e5412685e48003) (w 0x603e80010027 0x894020c12d0bd5 0x89421b804080bb 0x18e07081188083)))))) (q (q (q (q (q (w 0x2fd203ec4e70b55 0x304c0d3409595f2 0x2ce52089428153 0x176368836700b9) (w 0x2c6a05ec6a90401 0xa2426e40bf9056 0x3c20840c199c2 0x319c08986a91a6e)) (q (w 0x30667080c10a1e 0x102000c5cb0001 0x3572020c5450daa 0x182402040c991d6) (w 0x32e6a386c08083 0x342a068c6491675 0x10743c940ef8c36 0x28d43538d028277))) (q (q (w 0x147a0adc653172a 0x30420c3c4070812 0x30e438c418b8486 0x25bc0988134831b) (w 0x4d603788888263 0x36120c7cd7f063d 0x291a0d0cae703fa 0x174a0dac3bb1122)) (q (w 0x10420dbc4a9094e 0x181449441b98016 0x34ec06b41bf9262 0x72e682890881af) (w 0x11e2113c10f11ad 0x32e2117c48300a2 0x2a126c37701fa 0x30ea12ac4e109d2)))) (q (q (q (w 0x13f4476425780e2 0x9ae1f0839884cb 0x2392064c2870191 0x1d1a137c23b0dbe) (w 0x1064080809d00da 0x45c5c6406d83fa 0x7f604787ec8203 0xde2143cbef0dd1)) (q (w 0x87c21f42898cda 0xb1e0c083888577 0x89e28b82270a1d 0x26b44da885f1325) (w 0xbce3678c9e85c3 0x225a17dc1251971 0xa1a183c37706be 0x44aa43178d86))) (q (q (w 0x182c5ca8996863b 0xde65cc86b4866f 0x1c6a1c3c05b06ad 0x32821c4c65b077a) (w 0x173410d438f8b0e 0x88a1ccc27904e2 0x292c38c828d172a 0xed60ee838f0e02)) (q (w 0xc541cc808902b1 0x8cc533834f0ef2 0xef41fd83ff051a 0x56652587190e2a) (w 0x1efa1ccc3b50d69 0x46c1a7816905fe 0x35e21e0cd990482 0x32842ab8b2d0b66))))) (q (q (q (q (w 0x3f435c80750782 0x2214450899f1222 0x77c525892b117e 0x7740ac8a410732) (w 0xef41cd838f039a 0x1c0438c828d07f6 0x201c5f941598002 0x2cb420a899716ba)) (q (w 0x1ae407e86070a1e 0x22844cf89111332 0x1924000892b117e 0xed438c87150736) (w 0x29040ac86a30dbe 0x7741c787011496 0xcdc18b41598732 0x267a18bc6b90a9e))) (q (q (w 0x1dc18b83378b96 0x2214450898501fa 0xe3c525892b117e 0xe640ee81df0e02) (w 0xe66520850c862f 0xaf636681270579 0xc5a1dac6b91759 0x1c0465e81590002)) (q (w 0x6d4111808282b3 0x2f7c0b284008447 0x191c5fb83bb0426 0x1c6c6478c4a862f) (w 0xa041de824718ca 0x1b840a6899d06a6 0xef618a800d0012 0x46c10e83710105)))) (q (q (q (w 0x1db43cc816904c6 0xdc630680fd0c5a 0x1d40eb899f117e 0x22144cb8b5d0b96) (w 0xef449588a11222 0x77c18b86b50002 0xf062238530877b 0xf1628185491aed)) (q (w 0x22fc5ae807506e1 0x24444428997133e 0x75c1e2892b1142 0x40ef83bd0b96) (w 0x22fa1b8c3170d6a 0x99a1dec0fd03ae 0x7d403d8ae9055e 0x30942c580c0855f))) (q (q (w 0xf1e4cf85030a92 0x162c0c98b87052d 0x1b8428185490182 0x184403d8286852f) (w 0x1ad439d89850a9e 0x2fa46c543f59222 0x1b0c143854f130a 0xef42e583c70d72)) (q (w 0x130c25f892b1142 0x56a203c159052e 0x77c44244098bfa 0x101c1fa441780ea) (w 0xef435c86c30d6a 0x172c1e384091256 0xa5c4508911082e 0x1aa406b43bd82b2)))))))) (q (q (q (q (q (q (q (w 0x197c38a871b0d4e 0xa5c1de8ce1183e 0x40ac831706e2 0x35a14bc01301af) (w 0x42111c2970446 0xd442c583fb096a 0xf1418a814d170e 0x1b8463281b503ae)) (q (w 0x35e06b81590446 0x5661fd8a670519 0x9ca111c4c50d01 0x1a440f6824d0bfa) (w 0x1db452e831f0636 0xf0214bc37702da 0x2f7420843178b16 0x111c18b8c29170e))) (q (q (w 0xdc62c586e109be 0x24444cf860d132d 0xf063708cde877b 0x2a921e2c1dd01ad) (w 0x103463243c798aa 0x101e34f8b5087eb 0x1c0ab44098e2a 0x10e6000883c882f)) (q (w 0x14cc29b85570b2d 0x5540a6840c887f 0x5c400b816c88b7 0x1246670850e88ef) (w 0x127610a8b7315c5 0x5c401e803f0bc5 0x1044298403d83ce 0x29c45b4403f881e)))) (q (q (q (w 0x129e1898ab883cf 0x338a04ac3010129 0x449544b79386 0x132e3ef80b4898f) (w 0x51c41a8c6b0a6d 0x1ba226bc5030dc2 0x12f422c44d98c0e 0x137651e87f888b3)) (q (w 0x27a226fca410ff5 0x35243dc44e786be 0x64a27ec3010f6a 0xf9c1ab451f8b16) (w 0x2f6a292c6e102a6 0x270c19545278b1a 0x162c6664543861a 0x15ee2c38ccc8aef))) (q (q (w 0x1cb42c0c0011389 0x165611c82708b1f 0x99a2e2c10f0a25 0x114c144426795b2) (w 0x173601a8d648513 0x174a2efc6db18f1 0x16443e545eb8caa 0x89421b87648bf7)) (q (w 0x1d6c0b8462d8daa 0x144a032c0650456 0x18fe28180350062 0x190e4ce83130515) (w 0x1242322c3e50105 0x191e281858b0b0e 0x197e26284c90a65 0x2f2a250c07b0941))))) (q (q (q (q (w 0x114c3d246619a1a 0x153c14346758dba 0x198c5a7469180f6 0x1b0619385108d37) (w 0xc6a36bc5b111e5 0x306a371c0fd0756 0x141c289473b8a0e 0x1d3e2c387ca8e8f)) (q (w 0x33823adc54b1791 0xbdc13947658b22 0x1e4622689328edf 0x29e22e2c4250b89) (w 0x180c2d7889b044a 0x1e5420c84fc8f2b 0x1e56369830109ea 0x14a23d2c6251535))) (q (q (w 0x2c6c3af882b166a 0x1ad448f82250c12 0x10dc09b85830d9a 0x26ea294c3d30ca2) (w 0x264c29487af8aa2 0x29044a645298b96 0x28ac2e585290fa3 0x7740e3896311d2)) (q (w 0x172c51e89a10b96 0x2aec223800a8a53 0x1f5621485168fa7 0x341a3f6c001126d) (w 0x33c1128a110996 0x28f44958a411242 0x2c3449785511262 0x71c4688651120a)))) (q (q (q (w 0x200e3e985368997 0x66a403c0070231 0x18c288419b8fda 0x138c275891a8fdb) (w 0x24a402088289013 0x18cc31889050d6a 0x24ac49884cb112a 0x972265c6f3147a)) (q (w 0xba43394813898e 0x296c48d48258cfa 0x20b622a826c9053 0x1a12253c4a70801) (w 0x1cac0cd4825904a 0x15442654835926a 0x132e49a8835125a 0x596174828d02c9))) (q (q (w 0x1e444f2841d1235 0x355a3c8c5030cea 0x1d3a3c8c7910792 0x294c40784911912) (w 0x16c433a890517ae 0x6fc4ec86110dba 0x17f428187911252 0x14d42ac86b2837f)) (q (w 0xa22072c0e101ca 0x195430f42898dba 0x24b2407cce10f23 0x187a0dfc72f037e) (w 0x1cbc49648358cae 0x131c1c7892c906f 0x1d8604787609077 0x27c2421ca97098d)))))) (q (q (q (q (q (w 0x1cbc49a48458916 0x20ec421882890af 0x215a263c4c7125a 0x66e26387090336) (w 0x16aa144c6130511 0x185c5eb44c79012 0x115465a48098b62 0xc540a683529053)) (q (w 0x20c43f9483b8dc2 0x24dc39484ca8fe7 0x1b7429a419b8336 0x1cbc3988a6a9063) (w 0x1b9426548438996 0x24d242bc8570997 0x248241bc4cb106e 0x5cc218836b141a))) (q (q (w 0x153c3f5877308da 0x1dc0ef887890d3 0xcc08c88690286 0x22540ca80f3082a) (w 0x24d40df884318ca 0xce41b8a4f0996 0xdac49b80d71241 0x214c374872902ce)) (q (w 0x66c494854f0066 0x1b0c0df8843112a 0x122c41b84911306 0x132c49a848f0a06) (w 0x12ac65d81428067 0x22d4265893518ca 0x132c49a825d0066 0x35e00688068067)))) (q (q (q (w 0x38e28780e30ac1 0x50e2c3858b1235 0x1ca42638ca1126d 0xcc42b892d0286) (w 0x2bf2019c4cb126a 0x116c6474143885a 0x3f445f4195884a 0x6c20d419b9142)) (q (w 0x4740918742837f 0x1b7c228895e84bb 0x98416983568837 0x2f62130c6df0482) (w 0x141c35983910212 0xe4618685b10dbe 0x17541548109065d 0x16c4120828b0426))) (q (q (w 0xd4a263c391061a 0x1b7c263830d01c2 0x1754154832e8ac3 0x3ac47b432f8426) (w 0x1584197828b04c2 0x341c884c711e6 0x3a075c30d0b62 0x1acc2828ce10bd6)) (q (w 0x115c02c8357072a 0x31d4145830d0bde 0x19b436f85b1183a 0xcbe3948a5e84c3) (w 0xe4612182150fee 0xe562eb8ae30819 0xe543298ae50721 0x3ac13085f70486))))) (q (q (q (q (w 0x30042e986df0b62 0x9842fb8243072a 0x98636f80eb0b62 0x90c20782150729) (w 0x3ac2d885f30be2 0x19dc23c43918dbe 0x3134211840f0ba6 0x16c41c882610836)) (q (w 0x2b94197426181d6 0x8541098d310fee 0x140c35980eb072a 0x1b7c2d8830d04c2) (w 0x1b7c22a895e81d7 0x16c413080eb065f 0x57c2a7898481d7 0x2b020afc50d133e))) (q (q (w 0x9865ef89c30426 0x2e0a075c61301d5 0x43c249439182aa 0x108c41a4395820a) (w 0x107427484828837 0x131e07e817288ab 0x9121bdc36706f5 0x133436f8055059a)) (q (w 0x294a02ac5f10b32 0x5840af42458c2e 0xb361ad857482bf 0x126a1d9c3b70765) (w 0xd9c020449b8daa 0x127608b849c8083 0x15ea2b0c6db1749 0xf9413045758a12)))) (q (q (q (w 0x15c61ad857084c3 0xdea26cc6c509b1 0xc04148437b8a82 0x15ee33389d68523) (w 0x31ea2eac6d30ebd 0xd7404a45d78502 0xabe1b982ae812b 0x12822f5c35b0f29)) (q (w 0xdcc34e44a18c12 0x5e636381788bdf 0x4c21acc6d306b1 0x1ae41264131830e) (w 0x936304862c830f 0x192065c35b0195 0x1afc0d040658252 0x6861bb8cb88253))) (q (q (w 0xa5a01ec5ff0079 0x18144dd429781fa 0x17fc4da45f79326 0xbb40fd462d9376) (w 0x8ec13783e117be 0x9be5ef8c0683f7 0x26ea1f0c41f0f21 0x183448f469d8c0e)) (q (w 0x2a0455846d5936a 0x242430889528ebf 0x264c308891e8f23 0x10441e087fa8f2b) (w 0x226c4d243c1881e 0x29044a248079346 0xd7435e831e906b 0x2f7c1a748378602))))))) (q (q (q (q (q (q (w 0x97e5f2825e9087 0x215e35e83ab13ed 0x21a609e81451001 0x13f400d80170f59) (w 0x89465b8a9f04c6 0x5e0fa85af0602 0x5f433f84c10bc9 0xbdc6af85fd0ca6)) (q (w 0x448f401b8786 0x13065a387ba82fb 0x315a27ec651123d 0x1043d745e58c1e) (w 0x13f629488ad09fa 0x264c27e8a3d1341 0x20ac14844fd9456 0x2e5c07f82908f5f))) (q (q (w 0x20ac3cd87c114ba 0x21e619f886f8f86 0x264a27ec4fd0fa1 0x32fa3e8c54f13e6) (w 0x854546488181e6 0x1cec3fb852b13e6 0x141459642158846 0x24dc39184e69113)) (q (w 0x27444e582150a42 0x17c02887b30ed6 0x4b4368888110be 0x268427e89c50a8e) (w 0x1c9429042158862 0x212c24b89cb0c42 0x25dc31684978dd2 0x1b442ee8431042a)))) (q (q (q (w 0x27141b58547025a 0x5d210ac9a109fa 0x13f44e2836b0a0a 0x32c41ee88e882eb) (w 0x2b0a2c4c56d0b12 0x1774316812d02ea 0x271436889770a8e 0x151c2c4417589fa)) (q (w 0x16ac27e89c506d6 0x177431686e91096 0xdac36889770a8e 0x16260ba84fd138a) (w 0x2c5a392c1750b55 0x11e420e875f0992 0x15b4147891f0c6a 0x26d40ba85890e4a))) (q (q (w 0x11e20bac4fd138a 0x108c4448ac30c4e 0x5d64d0821502ea 0x1a2c34685731569) (w 0xa3e3b78c14842b 0xa3a2c4c2ed04e5 0x89448f820d0c5e 0x25dc49b8215043a)) (q (w 0x162210ac9ad0d72 0x24da147c20d13ea 0x162635c8977041a 0xa3a392c72f1359) (w 0x25dc49b875f8c52 0xa5c46547b38d72 0x1ae420081d30736 0x1cc44b1429785ea))))) (q (q (q (q (w 0x22c07087f69103 0x2246138832d009a 0xd3444886c10801 0xbd61a786a305ea) (w 0x220417a8297126d 0x27141a6811b0a8e 0xd3c37089a10db6 0xbd60488322852f)) (q (w 0x2ada191c20f04f5 0x23c4a446c18692 0x225639989629123 0x22c627e89ad11de) (w 0x22c645888811389 0x22c645881dd11dd 0x1ae454f8d9b143d 0xc466048b586be))) (q (q (w 0x114458b87f70a0a 0x2244241847f09c2 0xf842118d73049e 0x1e5427787248063) (w 0x1c142828c7c8907 0x329c1458b170626 0x106c2d886df183a 0x101458b441b87c2)) (q (w 0x108c1f084831112 0x26ec3ca86d50bfa 0x1982202c91f0c0e 0x11342d88c8f0836) (w 0x1e5c13144838dba 0x11f42b6805f09fe 0x13843368055043a 0x222458b40559762)))) (q (q (q (w 0x151c096805508fb 0xc41f081ed115a 0x120c4d08d730846 0x247c20d894d06d2) (w 0x11f2018c5b1080a 0xc6018844907c2 0x2a1a02acb1d1581 0x1342ca4369861a)) (q (w 0x148a1f0cb670fee 0x1a2c343841b8ae6 0x120e2c48a9288fb 0x1be41ee8ad51221) (w 0x2ae433888dd1282 0xc7469983c50106 0x1f1c3978731132a 0x26642ff8bf31046))) (q (q (w 0x192438c8703194e 0x4d40b9431d8d6e 0x12bc331413582da 0x1f740df44af8556) (w 0x32cc58480db026a 0x4d6215851681b7 0x2ee20dfcb8f198d 0x9457e45898122)) (q (w 0xc8e04883228b2b 0x2de2330c1270a41 0xcc40942ab8556 0x2fc2019c4cb126a) (w 0x337463744cb80ee 0x4b442a87c71096 0x59459c8ab88d0f 0x2cca36ac2f70776)))))) (q (q (q (q (q (w 0x17fc4cc4795946a 0x204e39589948fbb 0x87c3e3879f04bd 0x22460a4871684bf) (w 0x1f3245dc9c30065 0x33a43ee43c7878e 0x32434f8997077a 0x292c51a8d6111d6)) (q (w 0x3262fe86e50776 0x324019812b05e5 0xdac0eb88bf0dce 0x22840e688dd024a) (w 0x3261e2894103ba 0x15b414a8069158d 0x1e1c5058cfd02d2 0x1f140af8a5d0ee6))) (q (q (w 0xbcc3a881870f82 0x4941b586e501fa 0x105418e406987ba 0x3584372815f031a) (w 0x1be4488412b8e36 0x132c5f8898500ea 0x307c35b86710256 0x1a7c38089970cb2)) (q (w 0xeec5258a350e36 0x25a44cd80690066 0x77c44281d7117e 0x2374092836b11fa) (w 0x25040ee88a1039a 0x32404182e9078a 0x1d645e78cfc80d3 0x1cbc4ca40c99046)))) (q (q (q (w 0x13bc618406980d2 0xb7c04f87528257 0x2724326829903e2 0xa5639489a0830f) (w 0x1cc44aa429980d2 0xeec01942df8532 0x15408483e0863b 0x27d41768a7b0696)) (q (w 0x31bc3918338877b 0x1f1c425812d043a 0xdac2a3875f10aa 0xdac37488b1115a) (w 0x22c445685470d8e 0x4244a843398002 0xa3c13d804f0fee 0xbb419c85fd093a))) (q (q (w 0xbb6000820d13ea 0x270c25b8a43181d 0x14ac23987468673 0x19bc04885990fee) (w 0x29f419c8361046e 0x17f43168a5505ee 0x14640ba872486c3 0xf8600088b1115a)) (q (w 0xa3c0f18a230d35 0xa5c61f863505ee 0x210c35188b1115a 0xecc5ef834d19e2) (w 0xf844a6834b061a 0x1eca14bc0011376 0xef44a643e18002 0xbb6000820d05da))))) (q (q (q (q (w 0x6cc58e80ab05ad 0x1c843bf8a4705ee 0x2c1c640880d0cca 0x46c67888e916aa) (w 0xd2c1d98bdf069a 0x22b42a38519061a 0x264c21b85f71162 0xbb44da85af052e)) (q (w 0xd2e00089bb07c2 0x2534096836b092d 0x17dc21b83e10696 0x1b1c4dd82971326) (w 0x445888ad0a8e 0xa3e30b828e852f 0x15cc1a5c1cd1359 0xef6000851916aa))) (q (q (w 0xf864bb83610dd1 0xce2147c28f052d 0x26ec24bc23d046e 0xa3c10e8adb086e) (w 0x151c176868d0d16 0x22c4456836b025a 0xef4637469b8002 0x1b1c1b583e11096)) (q (w 0x445888ad0a8e 0xc341d9826e8dcf 0x1b1c13f84b684df 0xa3c1b089770a8e) (w 0x25341b5812d092e 0x445888ad04de 0x12423b8b3084ff 0x26042908c6f0936)))) (q (q (q (w 0x4b42ee824b0a8e 0x272c45888ad06d6 0x1dd413f82ad077a 0xdac1f088551096) (w 0x125c147826f129a 0x22c445685470d8e 0x1a1c1ac426f8002 0x151c363836107c2)) (q (w 0xdac096821d1376 0xa5c00088b1115a 0x424209427f84de 0x18bc241832315e2) (w 0x9fc176869b1326 0xa5c00082e5046a 0x31244c9427f84de 0xce4373804f0d36))) (q (q (w 0xa5c10e800104fe 0x8e419c427f84de 0xa5c13f894d0466 0x27fa137c00104de) (w 0x1e5c4e5872f160e 0xdfc1f9807b04c6 0x1a5c55182e084ff 0x29cc4e586c70bc6)) (q (w 0x2224561847a851f 0x264c5cf82978e4a 0x247c202821304fe 0x1540f688b1115a) (w 0x26ec027805b043a 0xc3459187f70486 0x223202ac9c31486 0x23a43ba81c904ee))))))))) (q (q (q (q (q (q (q (q (w 0x25dc26c817910aa 0x101412189bb00aa 0x22b42a3891f06fe 0x1fdc5ec80f31162) (w 0x270c521830d1646 0x23a467888a880ab 0x1a2c0bc405b929a 0x15402d8179857a)) (q (w 0x270c5ec8b2301e6 0xdfc202894d061a 0x22c44568547123e 0x5e62a3817880ab) (w 0x16c08089771971 0x22b42a386c702f2 0x9de4a6830d1162 0x122458484fb11e1))) (q (q (w 0x118c5a5874b0946 0x212c3cf89c91396 0x1ba42bd8855109a 0x26d44bb85af0972) (w 0xdfc36389811382 0x1cbc170427f8a8e 0x2fc4170c05f00f6 0x16d42a3837f0d8e)) (q (w 0x1dd417087e085db 0xbb43458523101a 0x16d4080805b0b06 0x3ec19681ed04fe) (w 0x46c13b80f301ea 0x30fc465830d069a 0x151c1bf86c7129a 0x264a02dc8b1115a)))) (q (q (q (w 0x2ddc2c1888d13c2 0x1cbc4d689ff03be 0x25dc34586c707e6 0x1cbc1a5427786fe) (w 0x22b413b812711d2 0x10c414b42779162 0x2e7c13f85b5051e 0x17c03d81631326)) (q (w 0x2154425879f04c6 0xcb40f682770dd2 0x232c07980f501f6 0x151c1bf86c7187e) (w 0xb3c10e88b1115a 0x2e444dd805b058a 0xa044a683e5061a 0x58e02a891f080a))) (q (q (w 0x98c3ce877302e5 0x223213bc21d06fe 0x9dc03a827f8392 0x22c4456891f03da) (w 0x4246074277880a 0xa3c13b832c851f 0x23a213bc30d047e 0x16c0b1827702f2)) (q (w 0x1541f28b911376 0x247c202837f0a8e 0x253418688b1115a 0x15452089c480ab) (w 0xa3c58f4055929a 0x2684186815517c2 0x32ac09f828e80b7 0x140c370805b06a6))))) (q (q (q (q (w 0x253418680551342 0x214c64c86e880ab 0x1b243b5877313a2 0x31620b1c16d00b7) (w 0x1f4457e89930846 0x140c45888ad0a9e 0x58a0bcc5471342 0x322c3fb416386ce)) (q (w 0x36a13bc6b10622 0x36e2e085bd0946 0xa5e09686c90835 0xa5a018c6150061) (w 0xa5e4e58c6f0a3a 0x1a3434485c30675 0x274453988510dd2 0x89425087970f36))) (q (q (w 0xb162a786c906ce 0x30d416c84cf0d09 0x330c670426784ce 0x268447481890dba) (w 0x46c09681250e9a 0x172416289bb04ce 0x264c20a85d10b9e 0x1fdc28388750a2a)) (q (w 0x22b41b383330202 0x9dc19681ed1162 0xa3c48f8055080a 0x2fc409689a08313) (w 0x25dc62c803515fa 0x22c445683670312 0x101413b832d0d92 0xd6147891f00aa)))) (q (q (q (w 0xd403d80931325 0x247c13b88b1115a 0xa3c13b8179051e 0x3a01ac8b1115a) (w 0x293c4d040938aee 0x5e645888ad0a8e 0x2232049c5750125 0x99e03a818983be)) (q (w 0x2b543e2877302d2 0x3cc04986dd1376 0x288c09283dd02f2 0x2684234850311d2) (w 0x153c2a389ad1326 0x247c02a83670a9a 0x5e601a88b1115a 0x17c079885f18b1))) (q (q (w 0x4941ee85a502c6 0x22b41b3846911d2 0x1a9400384051162 0x247c36e89bb044a) (w 0xd64390816284ef 0x27fa170c22506ce 0xcb407982e1024a 0x9dc4c982c503da)) (q (w 0xfcc35286dd1376 0x15445888ad123e 0xd42ce8179080a 0x4941ee816284ef) (w 0x163428888e901e6 0x22b448f8277199a 0xd420280551162 0x58e392850302f2)))))) (q (q (q (q (q (w 0x2fc43b589cb08f9 0x1b241b3807b0eb6 0xa5c4254277825a 0x89402e82150dd2) (w 0x264c09686c906ce 0x36a02ec9ad04ee 0xbfc34b833f04a2 0x27244e58c590886)) (q (w 0x3cc07a87c70eea 0x2154426884b00de 0x25dc0ff8bf11972 0x1744dd8031136a) (w 0x26044d682771326 0x1b24202891f06ce 0x17645888ad025a 0x5c445882671159))) (q (q (w 0x26d40ff88550eea 0xd9c0ba89bb0062 0x22c4456812d123e 0x5e40b189a100ba) (w 0xc602a8035000e 0x27f43f083dd00b5 0x174018899300f6 0x1c202891f06ce)) (q (w 0x26840968179006a 0x22c4456805502c6 0x232c0eb87248063 0x7dc56340318062) (w 0xc540a68356806b 0x185c36f8809121a 0x1be2d88acc80bb 0x2aa206dc80f178d)))) (q (q (q (w 0xa2c06d85050e0a 0x2582037c06f0b62 0x255424280011362 0x131403782d300ba) (w 0x20a202ec2451692 0x322c3fa406f828a 0x167c45e41638bf2 0x10041e681cf154a)) (q (w 0x6ec16c80170736 0x89436988f90d7e 0x1bfc0194175921e 0x17f42a8898b02ea) (w 0x1bcc31289890c66 0x5d65158a41127e 0x21e20bcc07505c5 0xe140bc41ff844a))) (q (q (w 0x98c31d82930ae2 0x23e465b886f002e 0x1b2c0fa8603059a 0x325a0bcc2250602) (w 0xdea10ac30110de 0x15cc09684ff0ed6 0x215c3db84c6848b 0x262435f817884a3)) (q (w 0xd7430c86251316 0x9de0fa86e284cf 0xfcc5208267127d 0x99e3798651121e) (w 0x1b8a04ac3dd0129 0x99a149c6491a5e 0x1c3c00b42679456 0xc2214bc2cd0c06))))) (q (q (q (q (w 0x261a133c17504ce 0x236c5d181cd048a 0x77c40d424586ce 0x91439585a5130e) (w 0x740b4424586ce 0x1dcc3c38ac704c6 0x1f0c3e281870f36 0x160c1ee8a110a36)) (q (w 0x22f446d88831036 0x261c0eb81cd03be 0x16bc35d82450a82 0x26241b382251326) (w 0x1894096890f16de 0x1bcc49f85fd0c66 0x26344b283091482 0xcc51585511316))) (q (q (w 0x19ca00ec17504ce 0x28ac51f424585a6 0x1b4c0ff401d803a 0xb0a0ffc30106ba) (w 0x28bc33482290562 0x112c23c422987b6 0xac66488afc84cf 0xc8c2c482f50cc5)) (q (w 0xb0e17b8635164a 0xb0a162c4ef0d6a 0x190a161c4ef078a 0x1b84606834d0d82) (w 0xe3466342d397be 0x33e216cc3490796 0x9409a42e1894e 0x161c296800b0842)))) (q (q (q (w 0xf140eb82d30b16 0x6fc18682d885db 0xffc59286810c36 0x2f720dfc4ef078a) (w 0x147a16cc61b089a 0x133217ac67314d2 0x16aa191c4470b16 0x1974191800b0b0e)) (q (w 0xf9406182f50d02 0xb840ef83fd17be 0xb640e686e1000e 0x1a02061c2c309de) (w 0xf941fc82a905ea 0xc8e37084ef17be 0x1a040df828105e9 0x282a0dfc6e109de))) (q (q (w 0x6fa176c2a905da 0xbb40eb832307fe 0x13bc16c86e105c2 0xc8c06141bf8586) (w 0x30e27782d9037e 0x166a0dfc0fd1201 0x123c03ec07d039a 0x2492176c0c30916)) (q (w 0x145c22e80250c36 0x109400384ef17d2 0xc8e224893285eb 0x23a219cc3fd0771) (w 0x68409383498e52 0xa545af89770a8e 0xdc07981170066 0x11d42578663054e))))))) (q (q (q (q (q (q (w 0x1a0c3408b770bfa 0x7740e687790672 0x1b0c00384ef098a 0xbd419182c3078a) (w 0x1f841a44037884a 0x151c37488550eea 0xb7c3618b5f00be 0x23c0e683c512ee)) (q (w 0x2f7423d85fd0c4e 0xf1421282c5006e 0xde06182ed09de 0x30e1e28729162d) (w 0x1dd40b68873050d 0x1b1c2a386e910aa 0xa561868c588343 0x21c40938abf1165))) (q (q (w 0xa5401980fd115e 0x21543ba81a101e6 0x17f431a86270dd2 0x18b20d0c5470d8e) (w 0xcc61983b50846 0x18d413786f901de 0x75c46584ef05ee 0x10141da8032852b)) (q (w 0x27fc465829500aa 0x167419983f30e52 0x15606181d7078a 0xf1402a81dd16bd) (w 0x19cc11d876e80ab 0x2d3c3318281054e 0xf1417b86350df2 0x345608d768187)))) (q (q (q (w 0x126204cc4810132 0x26422885ed15e6 0x75c33182a70552 0x1b7c50585590a0a) (w 0x222406183c51562 0x13bc0ee81df092a 0xffc1358ab88133 0x156c2ac8099164a)) (q (w 0xa0433140999416 0x2ac404c8673104a 0x222424a84ef078a 0x2640d08b5e8133) (w 0x22240e681df12ee 0xf142ce805503ba 0x15601b82df03ae 0x7ec33184230255))) (q (q (w 0x18d41e2830d0766 0x2d7a04cc2f7169e 0xf1404c803306ee 0x15602a86b503ba) (w 0x53422d840f08f1 0x1d3c3e9409982aa 0x30e370814d141a 0x5542ba8539001d)) (q (w 0x1ca43fb412b8dc2 0x15409583c50186 0x2a5c03e4037806e 0xde01b848b091e) (w 0xf1402ac7291325 0x1cbc4c34037806e 0x594342407d806e 0x1e52095c6130ca6))))) (q (q (q (q (w 0x2a20d0c1b50776 0x157c1cb8515008e 0xc2023c1a70d52 0x22b2018c9a104de) (w 0x1cbc47f40a99162 0x6840dac037034f 0x403441a18066 0x7ee000899480d3)) (q (w 0x231425184631611 0x1a6418280fd0b7a 0x7d427a883f0636 0x272442a87590f3e) (w 0x4a46c0426b909a 0x22cc2d780fd007a 0x9ac48c890b122e 0x1dd43ac89c914e6))) (q (q (w 0x1ba442a884d1096 0xf61ba86b90a9a 0xa6c3c984e10291 0x201c59d84150c92) (w 0xc6c3dc8a97103e 0x265446081f501fa 0xf40008913134a 0x1ae436188150f7a)) (q (w 0xa3415683bf0736 0x1134034403d86ea 0x186c33782410b32 0xf6146803d0253) (w 0x1cbc3de81e51349 0x3cc18f87b514e6 0x1f4c24c808f02f6 0x1c4c35982ff062a)))) (q (q (q (w 0xdd41cd86b90cb2 0x51c29b84310b66 0x320c1a8417b8dc2 0xd342b7821d02f6) (w 0x1a43708b37028e 0x4a6146812918fe 0x4a20bdc001132d 0x191403e8037007a)) (q (w 0x56a01ec1a10eaa 0xf603e803d0c4e 0x27345cc806300d5 0x18d40ac82330bae) (w 0xefc14682e9007a 0x68418c807d0eaa 0x1ae27e89ac807b 0x29ba03ec72d12ad))) (q (q (w 0x2e42094c1f514ba 0x2b2c5cb415987ca 0x90607e88ca82b7 0x2652135c0011359) (w 0x9be4d68001147a 0xa5633684530b31 0x198a04cc0991441 0x7d43d642a98552)) (q (w 0x362424042c38602 0x2652162c47f0b32 0xca176c001079e 0x44401942b18562) (w 0x5ee0bd89b48223 0x311a17acd4d17b9 0x15c1624305825a 0x1cb40354057809a)))))) (q (q (q (q (q (w 0x45c2e68a8c858b 0x4540194323977e 0x6e600781b8822b 0x1c457387b7057d) (w 0x56e03d815a857f 0x275215fc0ff057d 0x1cac4ab433986ba 0x744a943498e5a)) (q (w 0x5b43db88368697 0x33fc42b435986ba 0x4c14f436181fa 0x1674375872d00d6) (w 0x7451589530c66 0xa7e39684fc8027 0xdd6285814b0a69 0x14421bdc5870fb1))) (q (q (w 0x244a1c2c70101c6 0x28f4488438d8e56 0xe361c6891f0002 0x224c2a28ad10d1d) (w 0x160c09b81dd03be 0x241c6828911086e 0x245c0518a41147a 0xe361c6801d0aa2)) (q (w 0x84e10983b70651 0x5ba1cbcb230065 0xbea038c07101fe 0x1ca40be42fb8d92) (w 0x5f61c6891d1222 0xe3448e848718bd 0xecc1bd8a0a8767 0x5f60be8a5b02fa)))) (q (q (q (w 0xbd2074c61b01d1 0xa2442342f593ca 0x108c113437b8786 0xece5db8032844f) (w 0x25ea1dac6bd154d 0x462e43b98b16 0x28f41c689091222 0xeec398891c8777)) (q (w 0x194c670861e877b 0x16c48a83c306f6 0x21dc09283dd161e 0x243c0ef81cb0a9e) (w 0xf141c7817d120e 0x7743948893123e 0x247405183bd1212 0x247c00089110776))) (q (q (w 0x28e1dd891d0e52 0x5f6051872f1225 0x5f448e838d0d25 0xca051c0a31226) (w 0x43c09a417d8622 0x72e09b824c821f 0xca188c145191d 0xca40194205840a)) (q (w 0xcb619680328653 0xca1aac3550065 0xebc019432b8656 0xe361db803286f7) (w 0x462198c3310065 0x40c01941198632 0x42608480328207 0xca086c10d0065))))) (q (q (q (q (w 0x82c0194117822e 0xc3618680328417 0xca1d7c3190795 0x834019430f861e) (w 0x85e18c8216841b 0xca10dc3190435 0x280c0194327864e 0xeee5608032876f)) (q (w 0xca1decaa10065 0x2dac01943c396da 0xf6e4f680328797 0xca1f0ca9d0065) (w 0x2f6401943f997ee 0x104e2fc8032880b 0xca20dc9f30065 0x292c0194421999e))) (q (q (w 0x3c60788032884b 0x235a221cca30065 0x2ed401944498632 0x114e427803288a3) (w 0xca22ec8ef0065 0x7a401944638a56 0x11a65c9803283d3 0xca23ac31917a9)) (q (w 0xc6463944779812 0x120e516803288fb 0xca242c3190d41 0xc640b34487989a) (w 0xe2e18c838a82cf 0xca060c3190181 0xc640314497893a 0x126e2a1803280c7)))) (q (q (q (w 0xca24ec73b0065 0xc643f644a39486 0x3ae0758032894f 0xca130c2610065) (w 0xc6406b44af8fde 0x406080803281af 0xca1b4c3690065 0x37401944b79162)) (q (w 0x2a6054803281bb 0xca0b1c1630065 0xc4019447188e2 0xa3e14780328063) (w 0xca25cc6d50065 0x84c01943238646 0x84e18c82268067 0xc6a113c2df133d))) (q (q (w 0x1dc263431983de 0xcfc2b88640899b 0xd7455283d50602 0x2d720f7c1f303de) (w 0x31e219fc24b161a 0x26841eac997090a 0x22fc0cd8857172e 0x274460b88dd0382)) (q (w 0x58400e84a10f2e 0x92c1ae83010da6 0xcfc2a88999044a 0x1e6c0f784a0867f) (w 0xcfc3da87b913a2 0x1b4c4b4899b044a 0x12161ae85511332 0x7424286511221)))))))) (q (q (q (q (q (q (w 0x13d62e589a089b3 0x19e15d80670e91 0xe9c01d8ac700fd 0x3b418f81690366) (w 0x13f664d8d8c80ff 0x1232090c0f50241 0x297a27fcc9b020e 0xdc52085031916)) (q (w 0x14562818c2708be 0x1454061ca970185 0x147639689c48a2b 0x161c2d584f103c1) (w 0x149c64d8be70016 0x145428186e1062e 0x140c61383f5152e 0x1ca44a6400b8186))) (q (q (w 0xc5e64580628187 0x14e429980e30021 0x1a7c64580630232 0x2262071ca970a06) (w 0x200a278c36b16ae 0x145604981570e9e 0x113c29c8b7f001d 0x147c2978a0a8a3f)) (q (w 0x322c287840d0a43 0x2a5c00585030a2a 0x161c07187ca8a57 0x104c07085390022) (w 0x282a006ca97001a 0x36006852b0b1a 0x143c20681450a3d 0x2a5c2818be7020a)))) (q (q (q (w 0x38e54b85208023 0x297c0eb87310fe9 0x41c64d86d901c6 0x1452071c011001a) (w 0x3408380e30386 0x2a5c00585030022 0x3192005c5030a22 0x2c38d854919aa)) (q (w 0x261c68989ac801b 0x322401f401192ae 0x1b742818ccd1516 0x105463240e38a92) (w 0x214c3f5846d020f 0x24243c8807b0bce 0x1b0c00589530a9e 0x14dc218855112c2))) (q (q (w 0x70e36e85030236 0x1ca41c5871b12c5 0x21f41ab876703aa 0x11b42078077062a) (w 0x319420a842b1896 0x182c65688530fd6 0x70c11d805d12b2 0x14dc41489390862)) (q (w 0x153c36e811b024a 0x163446a800b12a6 0x140c33a8587178e 0x1762a889610d86) (w 0x1dd464981d51171 0x32b4265885510fa 0x1b0c00589530a9e 0x15444b081670d72))))) (q (q (q (q (w 0x36c4ac405d80ba 0x36e2a889610c16 0x2c4a9858700ba 0xa7202ec5030cea) (w 0x24e4278895901e6 0x20b467085110236 0x1740b1850f1052 0x5842c386c301b6)) (q (w 0x254c2a785030cea 0x38c2a889610016 0x36e047884880bb 0x174a071c7bf02d9) (w 0x58e20f86550c4e 0x14a20b3ca411281 0x1674536899f0e5a 0x75635185108387))) (q (q (w 0xf5214ec651133d 0x26642388c970b3e 0x267c14e89110aa2 0x265461e81cf117e) (w 0x267c0b383dd0386 0x70c4ca872b1342 0x70c3998994853b 0xa7446e81c512aa)) (q (w 0x226c00f8290853b 0xa7200fc301172e 0xa644cf429185be 0xd5e4a08911090a) (w 0xd5e1ab801d044d 0x267a1eac00105bd 0x1d8442c440f8002 0xeac4a6441f849e)))) (q (q (q (w 0x189c1094471916e 0x12a425e81b88427 0x108c3178a1d08fe 0x93c3b085050d5a) (w 0x414e424f883e 0x10841278212883f 0x93e41e89aa8427 0x2cb2210c72b1355)) (q (w 0x1f9c08c42138426 0x143c28b86ad0a0e 0x121631382130846 0x58c0448467001d) (w 0x1ab428284490822 0x108c287811318ce 0x99a089c4850c4e 0x143a007c00f09c2))) (q (q (w 0x108c089849d0822 0x3c274822e82c7 0x121c356841a801f 0x108c0078162845f) (w 0x3e3138113045e 0x44e1a083051281 0x3e211829b001d 0x58e28385050371)) (q (w 0xe1a0dcc1fb034d 0x7142cb405980b2 0x8be0a28ccd192a 0x1222024c0490459) (w 0x139a116c57f0b0a 0x287a022caa5008a 0x2282133c7cd149a 0xc1600581dd0002)))))) (q (q (q (q (q (w 0x103a004c009082d 0x109434f86ef0016 0x103a1c3c00b00d2 0x2c009806980d2) (w 0x41ab401388be 0xe1c00583050666 0x5dc4cf40138026 0xe6c2e5815f10fe)) (q (w 0xccc089835d0026 0x162c51a8305839a 0x18c29943578ada 0x3cc1ab897a870f) (w 0xc142718bcc86af 0x80435485030e32 0x122c00980f306ae 0x267c15e8a04860b))) (q (q (w 0x66a15ec35d10fe 0x172c0af82bd0002 0x140c38c81130736 0xc1428886a909f2) (w 0x167419981d7039a 0x66e0ee801307e6 0x16ac28884bd070d 0x162c2a4850303ae)) (q (w 0x7740cd80011142 0xaf62e5840e8337 0x267c0e184d91141 0x161c43241c38002) (w 0x1a042f48408860b 0x18c2e386590e16 0xefc174886501ae 0x34041838f0a22)))) (q (q (q (w 0x66c00985490a06 0x70c51e81c303ba 0x1a0469086388387 0x1c6c27583ff0e16) (w 0xb3c23e43578cb2 0x312c145809b0d02 0x35c10083571b06 0x77c1d883bf07fe)) (q (w 0x34288838f0182 0xa6463285490a06 0x1b94000838903ba 0x4e0cd80130386) (w 0x1032034c5cb00d1 0x152425a84130126 0x1a7c354806918ca 0x4e009831d084a))) (q (q (w 0xccc00180670f4d 0x1c6425a80bc80cf 0xf5415e4069831a 0x4941ee83388127) (w 0x1cc444c40bd8d9e 0x636146871a8183 0x26120cdc6e50579 0xf144a041c39456)) (q (w 0x110c14842998026 0x9ee13d80a28523 0x28a15ec31d0655 0x5f4196420d841a) (w 0xd5e3ef8ba8859f 0x297a1c3c14708d1 0x318a09ec13d028a 0x414843b185ca))))) (q (q (q (w 0x84c4d14291896e 0x10260ee845c87ab 0x932042c0850145 0x103e18080a30376) (w 0x273a20bc45f02e9 0x14f4328840f038a 0x29044a684171326 0x154420489bb00d6)) (q (w 0x103e3728a3d053a 0x103c3728a3d083d 0x97c1718066881f 0x1cc03c839f0f3e) (w 0x1d042f5882f0266 0xc0421b80b511ea 0x7d411286010da6 0x19e0dd82cd0c9a))) (q (q (w 0x2692039c72b081d 0x103c2a881dd0e56 0x1bbc35181bc80f3 0x250c2f589a2816b) (w 0x7d454785e48267 0x10240ee81328377 0x19440518a4100e6 0xa7421b86f30c4a)) (q (w 0x5d403c86e5147a 0x230c463806680e7 0x189403983ab08e2 0x28f437980a3053a) (w 0xfcc5208651016a 0x103c38486e50812 0x33c07902ea 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,1491011),(2,1805979735667294212),(4,819742003801809029),(5,15101255881),(6,139103322169532),(7,1876169),(8,67706782432692284393324608),(9,139103321989175),(11,2353017036685331495901418404356137),(13,9335088439175444111465),(14,16711688264),(15,59490174111854413818046196602341072937),(17,128450877253388956818538501),(24,9298122889581065871412),(25,1031430429486719028),(26,26125523844275107789719531484160421034704033202193),(27,1013416031312355400),(30,1139516820878729288),(31,9076798001589674623108),(32,3800421132487614603289),(34,767559398716689968332360032263),(35,5091471663011341831622501749391500),(36,262464748901864310168371920935),(37,129659876868988179732037639),(42,138551887863880),(43,70126220915305778919956615),(44,9076694405056833142919),(45,695758875921746175213257023510),(46,8523409190180356620313),(49,5756068781163868618805),(50,2393579375478051406750827367571463),(51,16711688345),(52,139103523373244),(53,138555176222816),(54,126034243265919892595023877),(55,1040449725516685447),(56,693273021061321341264816422917),(62,123158188236896),(63,69664075223289610520500923970706688307283363656981594454299872644293015535634),(65,16980123822),(66,84121834545192),(70,3434472669205577010997255577311419462680887300),(73,2072790),(74,287228385464641857924936966164),(76,574474001627545014367587590276),(81,1376296),(82,2150158270771006118234128973406212),(84,138546787024920),(89,136904230830134),(92,4422080338314117699579800034803847),(94,3246874684091525177364),(95,13245154096577637564447),(96,105563317805080),(97,138550679904310),(98,116011228913830),(99,123158188204128),(100,13171921091074848120885),(101,626473221542612510257459929129),(103,15099961385),(104,107603142224867123278454820),(106,26599578080273431238451231),(107,702645114753835061),(109,1044945627757355141),(110,68912350773723970624888857),(113,2352977409606461564380226204647444),(114,74357276821027540949966995),(116,1071983719337238694),(117,127008962437172),(118,93091014604860055328366597),(119,127007486189744),(120,968358592548855860),(123,15101313229),(128,125906027847732),(129,84122639949876),(131,1761349),(132,10000425012),(133,139101979811997),(134,84122639835188),(135,13758570629),(136,10268876852),(137,963870386418819095),(138,16979828788),(139,10000310324),(140,5756068780064155664437),(144,292182262275129489590533169171),(148,126034354072488974521638953),(149,1139537714687377601),(152,8052963399303364421297108674666500),(154,13758529669),(156,15237474523479363805209),(157,8265123243003834048608),(158,9150553418602596302968),(159,1108003719927357575),(161,125908510998661),(164,9335115465172194959549),(167,107598678045244540498288645),(172,1040437629077045423),(173,2048741269480695421768563326918676),(174,118207768846472),(175,1117010368754556953),(177,14161658060),(178,139103590424753),(179,136903559659574),(187,1906764406486521684917171431587860),(188,2353014560199424938257151112323097),(189,125358687879268),(190,12013690932),(194,389329884951174371177438964367626783047694),(195,69288544868722721246115820953237954577),(196,1135030814108516368),(197,1040435979809603719),(198,139104060186798),(199,67132261056530304010834898273878384660),(200,138003609215111),(201,135254830145734),(202,1040449724913066167),(205,16980582614),(208,869295341517209652),(209,2393557084698699248605933741490198),(211,16913268857),(216,10551960974367977103386),(218,1135013221251358792),(219,1044961022799651021),(220,123159664599136),(221,2048704127350507946611672023728136),(223,8458032231207030013439348811472921),(225,136903559659592),(229,2089306092919866334079714331009055),(234,2023572),(242,13208413748962578186278),(243,609136625549164755797656281223),(244,135802303840308),(245,1044948926493933704),(247,51509978423461958606037370452352213017),(253,139103255052384),(254,110511187476613),(255,31133566345106709893292054),(256,125358420099272),(257,49187358565167906968323662714765377540),(258,95119098552372),(261,92919806599220),(262,125905154768936),(264,3449191),(265,15369576601),(266,255046175757382102975124938777),(267,774711505958502453),(269,1026915284114505781),(272,17614360255194815450199064448174727207),(273,1062963875161890992),(275,16644751446),(276,70622499146270254552027594074687422511),(278,15053020597939398524959),(279,609134207218054320003076006023),(280,3300651863796167059305211869282711465090924548),(288,9297861642864761708565),(290,131407076245695),(292,1035937327917416615),(294,2089306092919866334079714331009046),(295,138555109933176),(296,309511608255650645092082065416),(297,76473708544983949225426998),(298,119860794826885),(299,812120101569158100485778120709),(301,711652309847171095),(302,14647012049144898576388),(303,8782575543664582236356120462827556),(304,1031430430359216180),(306,103367511432038939214684179),(307,36573843362456871457030164),(309,123153624596567),(310,118210789040263),(311,136904231059552),(315,762608846858151740107842101273),(317,1044931881580167208),(319,1135013219640770576),(322,1121506268646277172),(323,2454463750953809558981626464206856),(324,127008962699471),(325,12483674284),(326,139101174472878),(327,1134989028707237940),(328,10268672052),(329,322608455381498362872923026664108299886617),(330,1044962121573064870),(331,309520072470598066507396587561),(332,1139534415145738326),(333,1794244),(334,117658012811350),(335,138555177050177),(340,1135037413527748797),(341,130302598029444),(343,732891939054826197901163962393),(344,968377283910877236),(345,2924825),(346,136354877857879),(347,93096623194259814051389460),(348,93089354384378223936118804),(349,2150098843603716459575852614696964),(350,1139516820543406132),(351,250090486997155202852607696901),(353,2109620692288900960890302295777300),(354,138555175993409),(355,1032478867289171909012273487901),(358,3984960646211910934569),(359,90169886793780),(361,76170259604968678054133910),(364,1040449725382860933),(365,14610298719827592028177),(367,14362288214),(368,74357424277872794943283368),(369,32038895664264827462058000),(374,1139533861564391520),(377,1396146124611641369),(378,70126220946838673094656133),(381,2454458795566284518690543208964116),(382,84626873593021627793309713),(386,74961702855361106359713912),(387,819738703185780789),(388,136899398795288),(389,14646976032994075500562),(390,12282388532),(391,12550823988),(392,1040449724912705671),(395,7748335156072899846197),(396,93089501971846010809688084),(397,11363464596172608667668),(398,139101174472756),(401,1089588),(402,819739254820618292),(403,103914923008052),(404,103366039732276),(405,103366039601204),(406,97867541938228),(407,8560329705974398378119),(408,103365100077108),(411,139102583193686),(412,292180447927025258976262668308),(415,6247598716748930789887573974392857),(416,819741999438700567),(420,15033958525),(421,136902620020800),(422,104465886920854),(426,1107989974219931700),(427,93997819861729392307134505),(428,309511608403233606530012200980),(432,2535519094830290084594336280002568),(436,968374536339898420),(440,8560302678328783478967),(442,1108007568553533587),(444,8560302656885554716729),(445,106115557187636),(450,9335052420824927101062),(451,9076766458802043297844),(452,16980123821),(453,7084410015748688412725),(454,106115557072948),(455,139103322202327),(456,1040449723704950919),(458,113809722351750),(459,103366039478324),(460,900820536761442329),(471,9298010295745312423989),(472,7121231435306416414855),(473,14429691956),(474,93091900066591641499508756),(475,14094114868),(476,15101255887),(477,103366375276596),(478,100616321007668),(480,7932789082711437377590),(481,103363288014900),(482,139103321989303),(483,2454463747326441687233791936340006),(484,15369691337),(485,115461875507252),(487,14429692057),(490,1008916827718058080),(492,127008492937417),(493,97868145918004),(496,139100905914420),(497,106115691282591),(501,105015642783903),(503,864796144500588702),(504,105015575683230),(506,118207298977924),(508,1139516820879081524),(513,80273342496835),(514,103366375145524),(515,138003139313814),(516,12953264180),(517,16712122569),(518,108311694327940),(520,116008275722372),(521,1204276),(525,115462210887732),(528,136354475253880),(530,139104999710772),(535,1026932878649892996),(540,136347495702615),(542,31133566376633007601950749),(543,74357203016031898994720918),(544,9076798001593970114583),(545,14429659188),(546,609133602644441514852582883474),(552,118210989957172),(553,1121523861571182644),(554,127557107785864),(555,963883583378350214),(556,1035942826683719814),(557,968382234062151812),(561,109411407282228),(567,9150485859658302169097),(570,864795044049289269),(571,67706967008232606685118516),(577,135802303709236),(580,15053020595190753755202),(582,112709740839044),(584,125908712833230),(585,113809252466820),(587,127558717841460),(588,120406322233476),(589,869295345074602036),(590,13154541620),(592,732891635790277066021579030553),(593,12617670708),(594,126035128835749417312296977),(595,7748335156072899706933),(599,9076662876008936013876),(604,139101174374452),(605,126941269766614630185615374),(608,11400340052877007552520),(611,84628054252211733247762440),(613,20106967047813607907254062231213752337),(614,693273021061321341265084882961),(619,8486470657789723353222),(622,1121476580557750358),(623,1121476580557750326),(627,93696215663658443332821014),(634,136903559970902),(638,9150490370406702170232),(639,923348435066855558),(640,1801489334743490578),(646,1117002664724062233),(653,69121965406459675224003245069211983910),(654,138555109081153),(658,7932969247040450379935),(659,123709488029855),(665,122060220711062),(671,26599578012717785949642777),(676,1761413),(680,2040039),(682,126035128804232467466305562),(686,14698111124),(688,9187347844052699832470),(698,1108009218089869447),(701,31435871780660690543042582),(704,136347764326487),(711,136347495620673),(714,118210654445701),(719,93997782959210404992327709),(720,1040449725382860936),(722,26598434314576969620201480),(729,15436906723),(735,1040449724912705683),(738,115462211051653),(741,2072825),(742,1351813),(746,849258302821425414186044153894),(751,16711983287),(754,732891031327367257607949852680),(759,250090486259258411707982356502),(762,13208945173718607781929),(763,9298194951023394496617),(765,1108005919286091926),(784,1022571721747150195846537592854),(789,16711983305),(790,9298194966416557285481),(799,14429757573),(802,139101174489271),(803,125909182701783),(807,32947139744644019507281964),(815,131406069620886),(816,103366625961301252495368217),(817,1135037413527748780),(821,1648378493358686254),(825,131407076245678),(826,1040455223410835663),(829,40877614981350712287078843122203680841),(839,232759326963731765110260285448),(840,2454463750953809491427633127432212),(842,107599010100150317097787465),(846,9298194909241751183401),(855,136901412061238),(875,8560329707622524969126),(881,93091900048575592447320089),(886,16712122537),(899,138555311210682),(901,1139538264174731440),(910,1139516821214781616),(926,1751936540138848260),(927,11437233557518174904345),(928,2089338279360887753965761592606728),(929,1787965337157812228),(930,136902083084342),(932,1823994134176776196),(933,1842008532686258180),(939,3514653),(940,3547445),(941,84628386370167903757738006),(942,14499618272979467206722),(944,950370032562618505),(945,217895582867795194648474058760),(946,8449613206687204286623),(947,105565935476894),(948,3481873),(953,3514649),(954,3547417),(957,3416349),(958,38365811920806453636391324482660539411576364630033),(959,3547423),(960,3383583),(962,1071986468653228208),(963,3514655),(964,1116992766971650089),(966,103367511405016790553796627),(967,9150634525732254580777),(969,1008926177124515936),(973,3481897),(975,3547433),(976,14942340130748496445506),(977,130568047225458517709733902),(978,16711983319),(979,1819512527466643500),(980,1842030525603495980),(981,126035018231867610875183154),(983,1052338497703708889209842769924),(984,1040453574143393993),(995,3547447),(998,13872496536165005320245),(1001,981902929958609095),(1002,15369609364),(1003,80273342496875),(1005,1026900988382969956),(1007,2941239),(1012,3481929),(1016,900800198816596040),(1017,2150158273491347520844867620093956),(1018,864771401797632064),(1019,1134987379439861884),(1020,963850593599782998),(1021,819735405523927094),(1022,1035908187637710950),(1023,684627416702812184),(1024,1008886589873487968),(1029,3514711),(1031,1040457422635385037),(1032,16980336840),(1033,123159664631894),(1038,3449189),(1040,1116976274297233449),(1042,8707908164362255843521),(1045,3481959),(1046,127008022913159),(1048,1040453574143393942),(1049,269902968788186869195566759980),(1050,136904499298358),(1053,118209782268051),(1054,138555109081185),(1056,20273120547284908781218140492195577876),(1057,9076667379610442629286),(1058,123160269267102),(1067,93091900048575593386844185),(1070,3416445),(1073,1108009218089869510),(1074,1117012568181407864),(1076,8265109703064537825376),(1088,138551351017593),(1096,9335178530960208158913),(1098,138551351017569),(1101,13134545706772720951337),(1102,2454463747326441678224943078383636),(1111,106109314777116),(1114,51177732271744540592822693277680771078),(1117,106115557081140),(1151,138553498476640),(1170,1044958822098567304),(1181,1466516),(1182,122060220457095),(1205,3969690553638714945877731433676775144420655140),(1208,122060220211335),(1209,8412616117600708796470),(1211,138553766912117),(1212,968374535467376775),(1215,136899398647832),(1223,2150190453584401461496005454520324),(1230,9076667379610442629270),(1236,89464347826474012186419205),(1240,16913006713),(1247,9298230997419579277484),(1252,3416421),(1253,3383639),(1256,3383607),(1262,12654862765077332918280),(1267,16980476052),(1271,3383679),(1277,16980566252),(1279,1134975282261262366),(1280,108203214782563847118823494),(1282,1116958684728524830),(1283,274854729019115366590001463342),(1284,106113140523038),(1285,15101313225),(1286,118210789040275),(1287,1008890435613491230),(1288,11437373169657520111647),(1289,84119082500126),(1291,2548021),(1292,36572293687334791633207316),(1293,1139536614974365892),(1296,1040449725517078678),(1297,14094541001),(1298,999917328266420359),(1299,8486529217774857560160),(1301,2040009),(1304,42038944987387230624259375744352944136),(1305,13208332683068834390054),(1306,16980418748),(1307,139104060145843),(1308,16979435581),(1309,262470492037476332793191841836),(1310,2040023),(1312,2039991),(1316,968384434159108228),(1319,1761428),(1322,9298185943824139755625),(1324,1044947826982305928),(1326,3416373),(1327,1116972980930379896),(1328,16980222140),(1330,9076766473647195152519),(1332,131407076188334),(1337,3383655),(1338,103367511418528140332621849),(1346,16980566204),(1349,135254830145686),(1354,135254360244374),(1355,14430085321),(1356,1783483730447679532),(1357,16712007895),(1359,93091568025198314727579684),(1366,732891939054749636707565772838),(1367,389300641935232441916208542080267184160785),(1368,9298230997419579539660),(1372,12953534641),(1374,139104999694510),(1375,84628054252205135909535761),(1378,106109314777112),(1379,389300641935207681905832873525591345864708),(1386,93695551328666361425813529),(1387,2150128559605231334346751075393563),(1390,386578382959305066761281567924922548912145),(1391,3449113),(1392,33551491928950896100589612),(1398,14093426709),(1399,732891031327367257607480066073),(1401,1126035161940942995),(1403,1040453574142902404),(1405,2150190453584585897409895756611588),(1406,14430011540),(1410,130857454641328),(1411,12618036865012607475737),(1413,869294790083526686),(1414,2040037),(1415,84628054328774575912042513),(1416,4575283464424686755886),(1420,103367511454560235886788630),(1426,1062977070509400240),(1427,3813588059840100953665745196412329075820142596),(1431,9150553435095270719608),(1437,107598678076772488547999780),(1438,136905708314825),(1442,1107994922022486151),(1455,138548666638360),(1466,15101313105),(1476,136352327770232),(1477,108203214782563847118823462),(1479,1108016912255041711),(1482,16980590821),(1483,93091014604860055328464916),(1485,7932901679850289528979),(1488,693273021577830175329086578713),(1491,122609909473438),(1504,9150589481488032718968),(1505,9150553444993023074424),(1506,3137817),(1511,1720341),(1512,9150553421901131186296),(1513,67103316016415098771914884),(1518,1044949476249747589),(1519,106115691372716),(1520,9298127387684947132540),(1521,1116998821131255824),(1523,13490135173),(1529,107598678076773038438522948),(1532,1761301),(1534,107603142224867673034735652),(1535,812120101089506725772310945817),(1536,108312969494662),(1541,732891939054749633958316810245),(1552,869298094457880751),(1554,74961592138865116760277112),(1555,968389382095954055),(1557,74961333834901890245099640),(1559,16644571233),(1561,72241878047169870420320452),(1563,74357719596934553157623974),(1568,16980336828),(1569,74960521975457778678505545),(1570,1117002665260949529),(1573,1067478469435760772),(1586,1761476),(1587,1286291),(1590,74357424376962982666748038),(1600,2231322579063310946033274303594518),(1601,16980476083),(1603,113647291869733835095343157),(1605,1720453),(1607,127008023060630),(1609,84628054252211733247762454),(1610,1108003719927685270),(1611,11437445230550093045801),(1619,1108012517094449353),(1622,113643491687322916674248729),(1624,1022566885453503855081363529753),(1627,10957829906074121445417),(1629,139104060186781),(1630,139104999710877),(1636,126456051982423),(1637,255046176938117856474140295190),(1638,1108007568553951367),(1640,9076843046387410395302),(1641,9335165015762742583428),(1642,1139541011276013700),(1645,9150337241971252297848),(1648,125908712800453),(1655,9076694401208206639236),(1657,9335119960524209971369),(1659,1139537711600033949),(1662,11363739317949035880468),(1668,136902083084340),(1676,7121262920366465163287),(1685,115458519908484),(1686,128108607766600),(1692,1008890439170834528),(1694,695750715082163462507994734617),(1695,16979968157),(1696,1044948926493753519),(1712,16980402364),(1717,46528010447185113942586717401507872788),(1720,9076653868810755031091),(1726,9335183041156771029112),(1727,14905446626656480772125),(1729,1026935627428962436),(1731,93091568025199964062130196),(1735,9798992004),(1736,14631420108),(1740,1040437629076996246),(1742,93091014622876103441031209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2677564 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2532039c0bf1465 0x1e64a187351022 0xff453486570d01 0x1e41a68bdf07ca) (w 0x2af44e2407983ba 0x26ac1a6872b07ca 0x143c21780791296 0x29242cb84f70ab2)) (q (w 0x4fc54a8c95108a 0x7740ec8067199a 0x7140ae83c1028a 0xa0410d83b080f3) (w 0x1cbc4a140b58812 0x77403c86e11296 0x5741e0806f00ce 0x19c0ee842080f3))) (q (q (w 0x27144088596817f 0x7740e284c3017e 0x2e5421740bf80ce 0x1cac4e281338a1e) (w 0x71405f8407108a 0x51403381dd1356 0x1c542558132817f 0x64439589c50a1e)) (q (w 0x77403389ab017e 0x69c66a8714817f 0x143c05f819103ba 0x2e5434f822e8267) (w 0x21140d3842f1022 0x143c05f81dd038a 0x11845f940bf8266 0x2d404141338bc6)))) (q (q (q (w 0xf7406580a3016b 0x269456289a3034e 0x102410981dd02c2 0x57452484070e5e) (w 0x84c05a4145828a 0x7744d5872b138a 0x10f405140b580ce 0x239c4d983dd016a)) (q (w 0x84c0a288c91372 0x102403781cf017e 0x2d603c81c500ce 0x2b1205fc15d1a56) (w 0x2ae20a2c16107ba 0x57634287170e06 0x1e4a0bac1550699 0x155c3b08ca714b2))) (q (q (w 0x1e4a0c8c61b0d5a 0x268a0dec5930b22 0x1f4a0e7c6b7001e 0x113c2818a97070a) (w 0x8be6be871883b3 0x33cc5ef815905c1 0x2662170c3890106 0x152401f43858aa2)) (q (w 0x165a01fc503199a 0x4c3fd43b19882 0x43fc43c1878a 0xf04397880087fb) (w 0x28f41fe43c18fee 0x126424983c110ca 0xff21e0c7f7091a 0x28a1fec7f707ea))))) (q (q (q (q (w 0x1bb4051440f8c6a 0x107e3978438882f 0x139a0dec58d0379 0x122c40744238d92) (w 0x11261ad8d9c887b 0x1282157c60f055d 0xc34421445d86ce 0x11a61b98aee88cf)) (q (w 0x193a022c6c90089 0x39c07244718c76 0x39e31e8a0681cb 0xf1a23ec63b1065) (w 0xd6c16143c78d92 0x1ce21b80728587 0x5a032c6d300c9 0x1aec0c340178c06))) (q (q (w 0xbee1b582fa830f 0x7a0adc37302b5 0xdfc348401f86b6 0x5e61ad817886ff) (w 0x132a114c6cb0451 0x18cc05144858a9e 0xbbe17780a2890f 0x28a103c2070145)) (q (w 0xb940514205840a 0xbde17b80a285cb 0x28a245c6370145 0x1874051448d8c52) (w 0x126631180a28927 0x28a17cc2f90145 0x25c05142e785ce 0x22e04580a2812f)))) (q (q (q (w 0x28a040c0810145 0x82c05140898112 0x8ce11980a28417 0x28a11ac2350145) (w 0x8f40514237846e 0x8ee11d80a2847b 0x28a104c2090145 0x244051420f841e)) (q (w 0x9a613480a28123 0x28a11cc2390145 0x9c4051427384e6 0x9e613c80a284e3) (w 0x91a051c2750145 0x92c10c42478496 0x85e12582168433 0x297c125c72907f9))) (q (q (w 0x128617b827884eb 0x12a64ac821312a5 0x108a25ac73714bd 0x121c37944b787ba) (w 0x132e1258a5f0987 0x136612586f314bd 0xf2e208840d0795 0x15443fe801709bd)) (q (w 0x136431287db0d76 0xf2c1b683fd074a 0x297c03387f50996 0x104243424b8496) (w 0x1ff435187fb0dd6 0x1544289801d1482 0x9d412587ff081a 0x1fe412581d70232)))))) (q (q (q (q (q (w 0x1bec420427587ea 0x1e3412b898f15f6 0x1d042d787e5100a 0x6ec16e8545086e) (w 0x1fc43ed807b0252 0x102c2fe8625090e 0x1a8c27c86d10dd6 0x100c2a8850f0ffa)) (q (w 0xfd43fc86bd0fae 0x1fd41b783fd074a 0x3cc12587ff04ea 0x1fd425a840d0a2e) (w 0x9ca13ac3fd04ea 0x87433f89bf054e 0x10426142dd8cca 0x92c3ff8a2b0fe2))) (q (q (w 0x297c26f85510ffa 0xc82125ca5f09ba 0x6607f816f0032 0x3fe52a86d70bed) (w 0x9e40b7c2f71101 0x18b430680890476 0x90c34e4321936a 0x3c19042438472)) (q (w 0xbbc10480a28643 0x1645ef888086db 0x33441b6828b0626 0x184436f85b100a2) (w 0x264c52a85f701fe 0xd4a02cc2430642 0x33441b6828b0626 0x28a121c6df0b62)))) (q (q (q (w 0x90c5f0820f02de 0x176c33c827282df 0x90e5f080270052 0xbdc6cc820904e5) (w 0x9c41d8d8e8413 0x90c10489b08643 0x17cc262845702de 0x3fc30886df0b62)) (q (w 0x3fe4c98a550bee 0x3fc22f81b51361 0x344448405980b2 0x26cc64784071372) (w 0x1341e040d1801e 0x2bf423d80e1004a 0x2714068889b082a 0x1c0465e40d183ea))) (q (q (w 0x229c033895a81c3 0xb9c14540ff8aa2 0x103c240416f85de 0x10dc33041b5812e) (w 0x57e4c8899f02be 0x13f2104c58b0609 0x90e2818511184e 0x195417b848d0d09)) (q (w 0xb410b42e789d6 0x19542ec84b1054a 0x4fc636402d89d6 0x81e1038270827f) (w 0x5d2042c0850169 0x25e469c41758472 0x250c645851100f2 0x363a03cc50303ba))))) (q (q (q (q (w 0x1744ad4217820a 0x51c25b894280bb 0x112411b42a58236 0x17c46b080830736) (w 0x255c33280e981d2 0x1b0c3988727034e 0xc1630d844d0dba 0x186c22686dd01d1)) (q (w 0x19bc33b818c81d3 0x3a6398895701d2 0x21b418286f7135a 0x1f1c2b683dd14ba) (w 0x14c44d189430f82 0x14242138147054a 0x138412a847f087e 0x1b740d482d9011e))) (q (q (w 0x2bda047c61b089a 0x23c4348a210322 0x23e36e844d0b7e 0x255a0c6c8691529) (w 0x6343518731016a 0xf44ab4087810e 0x63622f81a70e62 0x29741bb8bf9172d)) (q (w 0x319c46041918f82 0x2240ab816901fa 0x644207848100be 0x237c17987c50ee6) (w 0xc0408d88a306ee 0x7fc20741579286 0x363c16c8bdd134a 0x250c0ab814b02a2)))) (q (q (q (w 0x228c4d1811b031a 0x5e41e8821482a3 0x6360a88a9482af 0x6f43c985090f61) (w 0x237c0c684e909c2 0x1b74180819105e6 0x228c1bb8157134a 0x269422689a30d6e)) (q (w 0x268c1bb86b702ae 0x127440041579146 0x13843c9418d88a2 0x8560cd806a8323) (w 0xdb6227804d1529 0xe9651e85451329 0x721e0c31d1509 0x2e21e5c957074a))) (q (q (w 0x78c1f8849509c2 0xfc1b68a650762 0x128c2008d8f0782 0x45418e84b9152e) (w 0xfe4c384510a06 0x1a1434085f5081d 0x58401f81a68173 0x153c0d08547132a)) (q (w 0xfe1e589ab12ae 0x2894299814b1001 0x2e6c2ae813a8297 0x634223846302fa) (w 0x1144512814b1002 0x3840318a4e8277 0x21b418286f7135a 0xbcc3e087c714ba))))))) (q (q (q (q (q (q (w 0x5844a1800907ba 0x744d5800f1346 0x15b4647895708be 0x23fa004c8df07b2) (w 0x6f43c98009007a 0xf640a884e909c2 0x3c0b08c8f089a 0x255c22f801d1356)) (q (w 0xf40d34009807e 0x52e22f801d1356 0x46c5f982b302d1 0x230432f864901fa) (w 0x200463386830d0a 0x2f7420a805f0112 0x1f4c27084790902 0xddc4d186bf0f26))) (q (q (w 0x5840ab82f7081e 0x289c0a58943152e 0x26ac00489a5001e 0xfc4ab845f003a) (w 0xe6c0648bf282a3 0x105438a87190c92 0x32635f829b0e02 0x52c4a18151034e)) (q (w 0x26ac00489a5144e 0x255c007801d1346 0x26281845f007e 0x4b40ff848b0de5) (w 0x52c31589a28297 0x269401f86db1286 0x26542a389ab0aa2 0x2cf44d541518012)))) (q (q (q (w 0x52c05941578a8e 0x26940a881571346 0x26542a389ab0aa2 0x26aa004c03f0012) (w 0x244c3854f074a 0xfe32e86808013 0x140c00389790169 0x2cc69c85108167)) (q (w 0x255c00488a30a06 0x228c69c8a4e816b 0x283c451414b8012 0x27ec66641518012) (w 0x13243c241578a06 0x194c0b281570b2e 0x1c281808482af 0x69c4088156810b))) (q (q (w 0x1e6c415801f1346 0x1f043e18a5d1392 0x6a41ee8085192e 0x52c03789a502a2) (w 0x102405a89430a06 0x2445180671356 0x21c4d5414b92ae 0x113c003895700ce)) (q (w 0x21e00488a30296 0x2f740a085fb04a9 0x1b7430d88df1b1e 0x102404785bf089a) (w 0x2445180671356 0x23e043814b12ae 0x52c00480db1145 0x32c04b80be81b7))))) (q (q (q (q (w 0x84c4d18729135a 0x102405a894307ba 0x52c4ab80671356 0x142c203808f134a) (w 0x21c06d880110d2 0x228c50980091146 0x26a43d740878012 0xf7464b8a190f86)) (q (w 0x268c0fa8cb71412 0x17f42078627044a 0x102405a894306be 0x2445180671356) (w 0x23c4d2814b12ae 0x36e1ab8c968197 0x87419d87df03c9 0x16bc06d82f704f2))) (q (q (w 0x1024180835f0bfe 0x2d44a186c307aa 0x2445180671356 0x23c4d2814b12ae) (w 0x50606580870862 0x16bc0d38a1b1345 0x11cc30380db0b5a 0x2d44a18141012e)) (q (w 0x228c03389ab0812 0x26940a589570012 0x32c0438431011e 0x21c1ee8a12810f) (w 0x2445180b51286 0x228c03389ab0372 0x7aa004c9570012 0x22043c7930fa6)))) (q (q (q (w 0x4440ea408f8e62 0x9bc4d540b58dde 0x241f98349011e 0x43410583308013) (w 0x33bc136824a811f 0x4362818c6c8197 0x1652028c0511529 0x13402840298052)) (q (w 0xd44165824680a3 0x50618a814d1076 0x1f6135806700f9 0xd941af840912ad) (w 0x26ac28c81b88297 0x124c13c407d80fa 0xe7c6c341518476 0x19340fc85bc831b))) (q (q (w 0x40d341b98d7a 0xf640de83b083ab 0x3bc33781a7051a 0x75416f800f144e) (w 0x1a14255868312ae 0x255c17b87310bfa 0x4ac0d341d58e62 0x181c30689a51346)) (q (w 0x11e20f2c73112ae 0x7ec3298a27089a 0xbdc34281d5034e 0x17f4398895703ca) (w 0x19bc146871683ab 0x285c21141e58cee 0x10941ee89a301d2 0x46c0de88df172a)))))) (q (q (q (q (q (w 0x14243808a210f62 0x1384274879303f6 0x117c0d3803d1286 0x3a45ca8a2681d3) (w 0x13a43c981a70e02 0x1cc44ab81d509c2 0x1e4c38081e481d3 0x194c14481b70cfe)) (q (w 0x16c40d381fb0256 0x182c17b89a51346 0x3a44c386110c0a 0x3a639889570bfa) (w 0x324c44e811b1ae1 0xe6c1df88c101fa 0x32b442a877506ee 0x28d44d1412b8012))) (q (q (w 0x3cc15e41d58d6e 0x1f1c19e82ff05f6 0xdac00486e910aa 0xf740ea81250d92) (w 0x2e44d241e5863a 0x574381861b1572 0xfcc22f80110e2e 0x642008c31d0e12)) (q (w 0x1c5c008870109d2 0x6f409d4011863a 0x212c53980110cb2 0x7ec00481cf0dd2) (w 0x79446f836b0d92 0xaf435584248023 0x221c03b828701e6 0xdac00486c90392)))) (q (q (q (w 0x4ee25e82228173 0x237c18e81d50171 0x46008898703ca 0xf644d280c9010d) (w 0x131c4c3805f081e 0x2e5c0e48887099a 0x194c32c89a3037a 0x3f467e839b0e36)) (q (w 0x237c28181c11182 0x1f1c3ba875905e6 0x44643830110aa 0x7ec074800906d6) (w 0xdfc119401182c2 0xf9436180fd0256 0xefc146803d1182 0x21e35c81fb0dc2))) (q (q (w 0x3f41bf82f70e39 0x2e636180870d72 0x32ec65e86ab05c1 0x7ec37080b91182) (w 0x250c01e8943010e 0xdfa01ec01101d2 0x2f7c4d182050d6e 0x12e420086c304c2)) (q (w 0xc7423b83f901e6 0x444a1803d0342 0x1e2008c70901d2 0x228a01ec1fb0666) (w 0xb8a043c01105da 0xaec556826300c2 0xe9c1ce88b501f2 0x11240fa8b9704be))))) (q (q (q (q (w 0xc043ac80ed0f3e 0x140c2b6883080c3 0x65c11481b1134a 0x25b41338a9f116a) (w 0xc040a586b9134e 0x29cc3ac877f10a2 0x21543e382a51096 0xb1a05cc0090f9a)) (q (w 0x8a46bf8a990dfa 0x7e41398493134a 0x1d0c3a480b903da 0x114211821d025e) (w 0xbdc5628145078e 0x21c46080ed00c2 0x1d645398a351346 0x213442588510f8e))) (q (q (w 0x52c18087cd10aa 0x25b4361803d1286 0xfcc0748009134e 0x44451840903f6) (w 0x1d645fc8cfc807b 0x7ec00487cd10aa 0x7ec03c839b0812 0x3a400888a3007a)) (q (w 0x22ec11984668023 0x440d3403d871a 0x8e42504011818e 0xa1a022c089081e) (w 0x171405f406186ee 0x11a03cc503012e 0x12fc29d402f805e 0x21e08d80e2808f)))) (q (q (q (w 0x226249823719a1 0x2e634084930ce5 0x251a008c72f0021 0x1b14364895b078a) (w 0x1a043c7816e817f 0x14406c40c78cfa 0x110c20981e11b1e 0x19cc16a84750592)) (q (w 0x16340d28703018e 0x3dc25689fb0e2a 0x33841008c4b1b06 0x140c372800d0772) (w 0x31942a4800b149e 0x4400082df071e 0x1bc08282748193 0x1cc402e88990886))) (q (q (w 0x293c28180c90bba 0x4400082df0a92 0xc7435c806080bb 0x3cc00d80bf001a) (w 0x1dc2a783f3149e 0x2c49f81df10f6 0x77400983c5112e 0x4400082df00ba)) (q (w 0xc7435b80608037 0x1b0c0348973128a 0x1dc00d867519c2 0x225c49f887b0a9e) (w 0x4c0ee83c503be 0x3194079838f00ba 0xb7c2818a4f0016 0x1a1200dc0110002)))))))) (q (q (q (q (q (q (q (w 0xb4246865705de 0x12c408886ad014e 0x33843ea86550a1e 0x744275810f03b6) (w 0x1760a78b26805b 0x2532030c01b1361 0x26a034c9bb0082 0x13ac01f40a78786)) (q (w 0xc5408c893a807f 0x6c39485f6817f 0x15600d80548193 0xbcc266827f11d1) (w 0x6c4a688ad1196 0x1dd43e3805500c2 0x32435c86e910aa 0x75c39483070d86))) (q (q (w 0x2d7a071c0610022 0x153c07140e98036 0x15400881dd01d2 0x6c06140e380c2) (w 0x49402d8b0e8187 0x23a444680ed87ba 0xdac02a854f0036 0x1ca4030840901d2)) (q (w 0x18400881cd03be 0x38e06480c301c6 0x18400881dd1159 0x13340c440f98036) (w 0xdfa087c1d71196 0x6c00881d70482 0x43a095c6b900c2 0xddc65688550eea)))) (q (q (q (w 0x6c00880f90a9e 0x324361805500c2 0x8145ef40f98e52 0xbdc01e84010776) (w 0x12140808976821f 0x4be186811b17c2 0x33c097813f06d1 0x77c4468503021e)) (q (w 0x6c00880310dc2 0x38c06486c300aa 0x18407c840901d2 0x77407440c98e52) (w 0xce2071c01100c2 0x232c09283dd01fa 0x442ce81d713fe 0x38c2a7806107e6))) (q (q (w 0x3e600d86c300aa 0x17c46580fd050d 0x8ec0a881d700b2 0x124c17b80f9129a) (w 0x1ae406480610022 0x38c1bb80550a9e 0x4aa02cc01b0d86 0x15436180590c22)) (q (w 0x295202cc72901c6 0x87402d8273041a 0x4941ee85a5161e 0x16e03b854f06d6) (w 0xf40a88391014d 0x223402d894d061a 0x73436e88e903be 0x15400d80110062))))) (q (q (q (q (w 0x324249840901d2 0x1ca402c806105ee 0x22ec14782b080b7 0xc3401881590722) (w 0x6c03080590192 0x29c07680c2814f 0x16740ef89ff111a 0x3a42a783f30036)) (q (w 0x33c03080590812 0x15402d86110022 0x14fc46540558e52 0xb7c2a3872911d2) (w 0x3a401b80c30016 0x440eb81cd03ba 0x15422f80610036 0x6c394803080b3))) (q (q (w 0x154005805900c2 0xa9c13d40118022 0x5541b4401b8542 0x1f44ca40558472) (w 0x16e1be80c080b3 0x225a02cc0591145 0xd52030c9390812 0x4940b8407d828e)) (q (w 0x20ec6458d8e814f 0x25c22a40c38a06 0x13fc0314097881e 0x11fc02b80910a22) (w 0x1074281844d191e 0x326119828c80af 0x1a9c33881b71b21 0x30ba071c6850cfe)))) (q (q (q (w 0x12ac63240e987e6 0x2f040ec8c2a81db 0x92a07cca971916 0x1be281810500de) (w 0xf246c885b301c9 0x4640868c95152e 0x18e281806301ae 0xfac145831306a1)) (q (w 0xa2421e886481cb 0x4ae2c987648233 0x46630781191365 0x4be52781a50019) (w 0x28f439989ab0a3a 0x5163b3838a827f 0x27ec1a88549165d 0x52e10486591906))) (q (q (w 0xc6c0b4825907ed 0x274452e87730f9e 0xbcc09287c10f8a 0xf4c1b7814b1296) (w 0xe8c4738a61028a 0x22ac07e851d0412 0x5161f9858d1192 0x78417c80b90e15)) (q (w 0x19645308475028a 0x1634104851d09d6 0x252a05cc3f30b16 0xee46c841458a4e) (w 0x147407bc0f7071e 0x1ccc4d5813f0172 0xc5c288414b947a 0x1c0c33980c6829f)))))) (q (q (q (q (q (w 0x1524016871500de 0x161c2c5800b149e 0x3dc10486590b52 0x3dc1048a6108ea) (w 0x52c09f802d87e6 0x14743998a3d1356 0x194c071413f947a 0x7bc22e40e3972a)) (q (w 0x1ed43dc89d10f36 0x5a0a5c2250d96 0x56635f82cd1472 0x28d20aec3a90631) (w 0x1d6a0b7c961077e 0x1dd425f84bd0882 0x2cec3c788230d06 0x33dc61b41898bba))) (q (q (w 0x219433881891372 0x140c041810b1572 0xefc6b080e10dc2 0x32f43818cbb0c92) (w 0x7d44d982431322 0x26ac0b789b30d7e 0x522070c13f12c2 0x338422d813b008e)) (q (w 0x2e5415b8701085a 0x140c51a865302ca 0x5cc3b68a5d0dc2 0x3c4c88c4500f6) (w 0x28c2023c13f12c2 0x2644622807b0c1e 0x322c0ca80628293 0x524031ca4f0a1e)))) (q (q (q (w 0x232407e80471366 0x22ac4d586e101c2 0x11e51e88210a06 0x1f143b985a3157d) (w 0x239c44582f3024a 0x14ea070c1c103a6 0x33840958bd10276 0xadc4fd8701085a)) (q (w 0x140c3298165172a 0x239c095c76d14ba 0x311403d80bd02e6 0x4ee07e800f1322) (w 0x5644dc814f191d 0x3f409d89b30292 0x11c4a580e11192 0x22ac09f89611356))) (q (q (w 0x11e51e88210a06 0x18e370850300c5 0xb82070c2e51841 0x1aac34f8cbb077e) (w 0xec002413b997a 0x640d981710a02 0x1e1c2a985a301be 0x68c3d58a5d0ee6)) (q (w 0xf742d787c10f8a 0x26e42bc82f3024a 0x20c0e0808911ce 0x1a7c1df8d6112fa) (w 0xc0435f8cbd0dea 0x26cc09d894b0d9e 0x4fc4b0851902de 0xd74170894a800b))))) (q (q (q (q (w 0x32f434f86ab000a 0x4fc4b083bf1976 0x1c0407140059356 0x20c17b8b95091a) (w 0xee09f89610033 0xc7a044c50301f1 0x1f040d18a5d0332 0x1b3c179812507ba)) (q (w 0x63a06fc0fd0602 0x12cc3b687a114ba 0x19642378865098e 0x1c6438d81c90e02) (w 0xab407e897d137a 0x13345f140e38106 0xc7c3dd877301f3 0x264462280e30736))) (q (q (w 0x37a071c0fd0112 0xc0407188e70af2 0x4fc2b1856712c2 0xd3417f808681c7) (w 0x8cc622839b069e 0x1b840318bdf01c2 0x3f44d580e31296 0x26cc35f80051192)) (q (w 0xe2445580470076 0x4fc51e89610106 0x8cc0ba80c2800b 0x141ae894b17be) (w 0x258402383890106 0x20f451e88ab027e 0x252a002ca3d1356 0x2642009c013078a)))) (q (q (q (w 0x35c5e9403b8016 0x140c6458511029e 0x75c00283b9008f 0x117c09f8961000a) (w 0x1c9c1ef8048810f 0x27bc5708b8b1402 0x7e43b5830314e6 0x1bdc3b1817304a2)) (q (w 0x12636583ab01fa 0x1db457089c90371 0x46c1d781690706 0xfc5ef82d30802) (w 0xfe2d7849f0cca 0x29cc2dd84611401 0x16bc3b6876b1392 0x2fc5a240c38c02))) (q (q (w 0x2fe0868a95000e 0xfc06181690236 0x252c37080490e1a 0x1af44be89bd01be) (w 0x3f424f856d05ee 0x11bc2c688e70aca 0x4c4e288c903be 0x180436588ab08be)) (q (w 0x82417389b31372 0x4fc4b08005010e 0x272408385ba807f 0x2fa024c5af0eda) (w 0x1240b540bf8dc2 0x10c3a540498d7a 0x6bc0d985e302fe 0x2064390877f14e6))))))) (q (q (q (q (q (q (w 0x2b8424481b91046 0x10e2d786cb0cce 0xf7c51d80b10975 0x16ec393846508c2) (w 0x8444e4886b0372 0x10c5c588271056 0x8cc14583830092 0x9c4324865d043a)) (q (w 0x4d401580250962 0x2cbc00a85cd0856 0xd744a580bf0236 0x1b2c2d78601007e) (w 0x1af44be89bd1372 0x127c2b686f705ee 0x82417389b309d6 0x1634473856501fa))) (q (q (w 0x77c237888b010e 0x258400989c51192 0x22ac22f8005027e 0x124c0768684802b) (w 0x4fc4b082f7002a 0x14043820909d6 0x1409f896103ae 0x7d41498824802b)) (q (w 0x191c2d489b30f1e 0x1af445589b9008e 0x23244108013138a 0x1064011403f8772) (w 0x4740918231013a 0x1db43cc87b902d2 0x26cc0fa81290dc6 0x161c32380df0232)))) (q (q (q (w 0xfc2ee80470ada 0x77c1dc88e71116 0x232407e83ab039a 0x4c4e286bd12fa) (w 0x264400a807b1042 0x1409f89610016 0x4fc4b081d71156 0x85a002ca3d000a)) (q (w 0x140c2888c8b010a 0x338409e8c94802b 0x1aa43808c8b0a1e 0x8e3298b9513f6) (w 0x16bc30182c31295 0x92c20a89b90166 0x143c079810500de 0x1428185111916))) (q (q (w 0x8c4d9813f12c2 0x258400289c5002a 0xf3c4644023827e 0x144d580230ad2) (w 0x25840ee80048047 0x1651e8023027e 0x12645e0859100ad 0x310c2d3402387b2)) (q (w 0xce43ba8723102e 0x2f4473835d02da 0x8a40c7403f81fa 0x1dc452e89d114e6) (w 0x3e4180876d0ed6 0x1401f811f0e92 0x239c369897d137a 0xd7403280fd017a))))) (q (q (q (q (w 0xfa4041403f8602 0xafc300803e8087 0x1afc1ae83011322 0x22446480191366) (w 0x232407e80bd11ce 0x5fc03f4019907a 0x68c52e87730f0e 0x15e41ee87c10f8a)) (q (w 0xd7418080fd05e6 0x22447381250d7e 0x3c4d9897d137a 0x31142a5883d007f) (w 0x6646486d30032 0x11e1a680c90801 0x11a024c15307ce 0x9c2023c2f70c8a))) (q (q (w 0xbdc14682330c7e 0x15e0238b2f0116 0x10045ef8345040d 0x11c597808b00ae) (w 0xbdc02481e305ee 0x26e400c894b107a 0x13da00cc8ab1356 0x2c1434182d70176)) (q (w 0x124c11b866f052a 0x8c17b80430106 0x20419040238032 0x8ec0a8827303c6) (w 0xfa021c49305ee 0x1b3c05e8c450a96 0x8c47380431296 0x22ac46480fd1356)))) (q (q (q (w 0x664d5883d0032 0x350469f40238382 0xfe622840f045e 0x2fe401180bd11cd) (w 0xbdc00c83bf007e 0xefc12988ab1356 0x30bc127801905ee 0x76429940199356)) (q (w 0x17bc473811b1782 0x26cc07e8301017a 0x26e2011ca97001e 0x2f044a583d902f2) (w 0x3c4d986bf1786 0x18c4a5403f952e 0x11e45581250087 0x16844dc81ff0085))) (q (q (w 0x17c03a888b09e6 0x3bc4dc404982d2 0x34fc0ac822f05d2 0x258412183bf1296) (w 0x10ba02bc00f1366 0x32ec57e8cbd005e 0xbe08583bf146a 0x18e03d812b02e5)) (q (w 0xc0410e85251295 0x26cc0ad846905fe 0x5cc3b8879b00c6 0x60c052406380f6) (w 0x1d8c0ce819f03e6 0x1db452e82b90ef6 0x1792032c0fd02e6 0x183c0df82af1622)))))) (q (q (q (q (q (w 0xe6c1ce8a351366 0x135426884db00ca 0x18c47385790b4e 0x1db44be89bd000a) (w 0x1dd440b87710f36 0x1c2407e807b02e6 0x10a031c991107a 0x232400c88ab0046)) (q (w 0x2084464896100c6 0x20f445589ab0032 0x8e4d580e91356 0x34459782d91371) (w 0x1b8422384e1192a 0xbcc1cd894b045e 0x29744e489d10636 0x1afc281876d0ed6))) (q (q (w 0x1c2400789b303ea 0xfc47380470092 0x232407e80191042 0x8c622800f1366) (w 0x8e4b088ab1356 0x9740d582db01a5 0x60403a809d02d2 0x26ac011883c807f)) (q (w 0x26ca011c9ab01d2 0xbc51a80f30292 0x20844d588ab077e 0x20f44b080230032) (w 0xbe4d580e91356 0x20844d580571079 0x3a401780230032 0x13041da40199356)))) (q (q (q (w 0x4941d580fd06ba 0x16741798a048047 0xc0442b87b513a2 0x644b08013138a) (w 0x2322017c8ab06ba 0x2584017804383ae 0xa413d402f8032 0xde2014c48d041e)) (q (w 0x1a12023c4930476 0x12605f865d0926 0x16e42db8b7508d5 0x21743f4831b0e22) (w 0x26cc3b6877114ba 0x46c218802902d2 0x145458193184a 0x1b844c882f70d7a))) (q (q (w 0x75c46483ab01fa 0x4c4e2802f1296 0x25840ef846f0a06 0x1e8a014c8ab0032) (w 0x23402bc43509a6 0xf7c0d6809f15ae 0x1df40ce819f0e42 0x2b7c3bd8a5d00da)) (q (w 0x1af40b4876d0eea 0xb4a031c3ab01fa 0x26cc031811b0092 0x8242d48647093e) (w 0x222c23780290ada 0x140e681df11ce 0xbdc455897d137a 0x252c0eb88c91322))))) (q (q (q (q (w 0x4c4e286f7005e 0x16aa014c01912c2 0x3334612804708b2 0x140c17b86e10326) (w 0x2b5c02b87488093 0x6b40bf809f0f4e 0x67c39083d707be 0x1dec036877d033a)) (q (w 0xeac3b6877515be 0x29cc40e813280af 0x874388885b10c2 0x9425882710c92) (w 0x173409a842b0056 0x1b2c2d78601165e 0x1af400289b9017e 0x1bdc46483ab1322))) (q (q (w 0x20b4023809a804b 0x15c0b5402b82a2 0xac05f80250236 0x16a4323849f1366) (w 0x14024856d0412 0x3f44c8897d137a 0x222c2378013138a 0x75c46482f703be)) (q (w 0xa40e688e71156 0x644b0802f1296 0x2492012c0190016 0x363c048827b1802) (w 0x8c4644029881e 0x22ac0e688e703ae 0x644b08013138a 0x22ac012807b1296)))) (q (q (q (w 0xf7c2c28ac68057 0x274050847108fa 0x5740c687110306 0x21743c0819d033e) (w 0x1db43b5877b14ba 0xeac07e86bd02d2 0x191c545402f8dee 0x16d4017811b0093)) (q (w 0x27144be89bd000a 0x9403d88210026 0x239c01586e11156 0x23240ef888b039a) (w 0xae00c896103ae 0x6740cf80cd007d 0x1eec3b487730eae 0x7d40dd86e30f72))) (q (q (w 0xbe1d580fd00f6 0x2324017802b1365 0x77c47381d71116 0x25f44de8005039a) (w 0x258400989c51156 0x264401288210032 0x14d2002c0190016 0x140c2a484a70172)) (q (w 0x3da012c0050032 0xbe00c802b8c8e 0x164e2872d0009 0x334c632402f805e) (w 0xbc00280250a92 0x640978004804b 0x113417a4005804a 0x640058004804b))))))))) (q (q (q (q (q (q (q (q (w 0x1444645806e800b 0x1400a89608033 0xbe0e28004802b 0x56428784291365) (w 0x194c1ca89e6807f 0x325c2cf89b302ae 0x219401788e707ba 0x204400a8789007e)) (q (w 0x26e44a589611192 0x26ac41e80050a06 0x142818018802b 0x2cc26b4015802a) (w 0xe241274019800a 0x140a380191b32 0x25840ee8961002a 0x660748015800a))) (q (q (w 0x5428e802d0009 0x1e400ac0191356 0x26ca00cc961000a 0x252c00a800f02b2) (w 0xb600c89b90f12 0x1af400b800f1365 0x1e2401689c50756 0x26e400a88c91296)) (q (w 0x50452f40178032 0x1b840a380b303fa 0x25840028015002e 0x5e4d580e90032) (w 0xc4428185c514bd 0x1400a80170b7e 0x1200ac0150016 0x1651e8015079e)))) (q (q (q (w 0x560028439133d 0x267a00bc46f02d5 0xb600280198b02 0x2812017c0fd06b1) (w 0x144cf81a9083e 0xbe1d5802e807f 0x3f400b81390ed5 0x26e40eb81df1192)) (q (w 0x267c01f88e7024e 0x544d588ab000a 0x61202bc9611322 0x20e4335827d0582) (w 0x99439381310eee 0x202c436807114ea 0x1f143e3876b0f0e 0xf7417984331962))) (q (q (w 0x49c1ae80d5005e 0x79a031c5830dee 0x9cc013809b009a 0x1b7c11d815103be) (w 0x124c36680631296 0x267c17b80570bba 0xfc47388ab000a 0x544d58013138a)) (q (w 0x5da013c99112c2 0x49c07e83ab0b06 0x144cf803f11ce 0x544d58013138a) (w 0x22ac013882112c2 0x540eb89aa804f 0x9e01388c912c2 0xf340b58bc50e4d))))) (q (q (q (q (w 0xaa400d840100be 0x3c619841d0cc6 0x271409386f70b06 0x144cf82b50026) (w 0x103c3418665164a 0x3f417b802709de 0x26ac4b081d71192 0x22ac01f88e7002a)) (q (w 0x297413b89b28037 0x267c5d0876d001e 0xfc47388ab000a 0x544d58013138a) (w 0x6c410802712c2 0x258400a89ab0086 0x9cc153821a8037 0x5dc11d8047001e))) (q (q (w 0x3f401783ab1296 0x4c4e288ab024e 0x267c01f88e70b06 0x34b417b8b25000a) (w 0x26ac013845f0036 0x25840218961002a 0x5da00dc0151356 0x10c09380fd0756)) (q (w 0x239c2c1801b1042 0x22ac002899f007e 0x544d58013138a 0x924240401b92c2) (w 0x252c011805f0146 0x12543838af28047 0x9cc01483470ce6 0xa9c01180450802)))) (q (q (q (w 0x198c15482810506 0x239c61985b3083a 0x3c00989c5007e 0x1a0c59281d71192) (w 0x544d584ef05ee 0x6c286840f12c2 0x8e4558005133e 0x2544a5823b04e5)) (q (w 0x166c2478663054e 0x2c9401180ef1416 0xfc473840f05ee 0xeac07e800f0d7a) (w 0x6c28681d71192 0x27144558005133e 0x258400a89ab0026 0x1eec3b98d6a8047))) (q (q (w 0x8c41081f50dc6 0x75c4d988c901fa 0x271400d850d001e 0x49c00a89ab0026) (w 0x267c4b0803f11ce 0xb200dc8ab000a 0x6e00d80238e5a 0x9e2be81830aa9)) (q (w 0x544d581dd0035 0x258200ac02312c2 0x4b44a3401b8b1e 0x66a011c55101fe) (w 0x258a016c015000a 0x852017c8ad00ce 0x1aa01fc015000a 0xa7445040438b96)))))) (q (q (q (q (q (w 0xc041ad81ca808f 0x25540a5833e809b 0x144cd8999130a 0xccc00180150aa2) (w 0x96c03388d480af 0x136180824d009a 0x17e46a8067111d 0x52032c06712fd)) (q (w 0x1cb427a406d8986 0x28ac02b816680df 0x1bc0368015000a 0xb1202bc005002a) (w 0x66c034406f805a 0x1b400a8551000a 0x2562038c72b00ae 0x24e409681ff001e))) (q (q (w 0x1c400e895312b6 0x1b402b80150aa2 0x18c1b088ae80e3 0x256c4a380230602) (w 0x1ec2a28cc906e6 0x15c038802d00d2 0x8e03680150aa2 0xdcc34785831615)) (q (w 0x10421b807b0a8a 0x24e402b806d1a32 0x15c03680230082 0x28ac4a9402380e2) (w 0x8e00a8023003a 0x8c399872d0085 0x160c3474023802a 0x8a021c127005b)))) (q (q (q (w 0x3642011c0151482 0x1bc00a405789da 0x1cac0cd802e80c7 0xbe0028023002a) (w 0x73444c406f8e66 0x11c07f804d038e 0x33c00a80050046 0x1cb43a2404d8e5a)) (q (w 0x5401f804d00ca 0x8c037805900da 0x8c184404d800a 0xa5c2544071802a) (w 0x33c00a801d01fe 0x1bc02c80710d7a 0xfc39680050046 0xfe026806f00da))) (q (q (w 0x13401f8a410d5d 0x175458c403f802a 0x1b442c183dd01b6 0x2b14026c137044a) (w 0x182402c80cf00ca 0x74261853d086e 0xfc00280471132 0xfe011801501fe)) (q (w 0x12a421b86090099 0x27243cd882b003e 0x28443e087c314ba 0x1d140e3822500be) (w 0xfc03380ff008e 0xbc02c80cf002a 0x18c03680050046 0xa644aa400580de))))) (q (q (q (q (w 0x163407b40159342 0x8e1978d8e803f 0x1b840a683151339 0x400a8994805f) (w 0x254c01b893e802b 0xfe17b8682806f 0x227a002c0110009 0x14221404d8016)) (q (w 0x18e002829080bf 0x363a032c0050169 0x9ec027828f059e 0x123417b849704e6) (w 0x1aa027c005041a 0x28f44e240678e66 0x45c0a1406d8022 0x30bc01589aa80df))) (q (q (w 0xae3d2806d0022 0xac002831d1469 0x4400c402b80da 0x13c4b140198056) (w 0x258a027c01900ce 0x72033c01900ce 0x19c2a885df00d2 0x13d403188ad009e)) (q (w 0x640cd802b0032 0xae39680198056 0x2582027c0111155 0x13a031c02b0022) (w 0x13e00280630812 0x7a413882e51175 0x146668971127a 0x13ec2b2802680c7)))) (q (q (q (w 0x5f4084832c804f 0x1b6002806e80cf 0x1be4d587390031 0x9ca033c00500cd) (w 0xbdc24b827b19b6 0x141068067091a 0x44015806792c2 0x1e6395801880e3)) (q (w 0x1400883b31191 0x2b421d804a80ff 0x3ec101878b0e7a 0x1e6c3b9816901ea) (w 0x49439f87c30f8a 0x7340ef88e71116 0x89403d83330006 0x1cb44b080050c12))) (q (q (w 0x13c00c85b51322 0x26ac03f800f00e2 0x12e008899f00f2 0x14442ba846310c5) (w 0x26e436e86750922 0x140c03c89ab0096 0x12e0028011133e 0xf742c18d3d014d)) (q (w 0x1cb43958a0500f3 0x12c286807b0032 0x3c4c88071009e 0xd8c033404b8022) (w 0x13c025836b06ce 0x5340aa8d8e8097 0x1bc370804900da 0x44025894b133e))))))) (q (q (q (q (q (q (w 0x26740808b2e8093 0x1b8402489610066 0x444a5830d133e 0x239a019c0050096) (w 0x26ac021c1cd0086 0x1c403d80190e56 0xcc21b804f0a1a 0x3ac4dc800f1322)) (q (w 0x444a5802b12c2 0x1082007c0050096 0x440078071019e 0xca2007cb0d0032) (w 0x141964019800a 0xce002832a8057 0xe32024c00506f5 0x14198404b800a))) (q (q (w 0x19e0028102809f 0x45a036c0050211 0x141c0406f800a 0x1fe002830c80e3) (w 0xc9a042c005061d 0x1418e4087800a 0x22e00283b68113 0xef2046c0050649)) (q (w 0x1445d4091800a 0x27600283c2812b 0xf8204fc00507b5 0x1418540a1800a) (w 0x29600284048147 0x106a053c0050825 0x141cb40ad800a 0x2d600284248167)))) (q (q (q (w 0x114a05cc00501e1 0x1408a40bb800a 0x2fe0028d08817b 0xeca061c0050905) (w 0x1424d40c9800a 0x34600284a2819b 0xa12069c005095d 0x1406e40d5800a)) (q (w 0x2a600280a881af 0x442018c0050061 0x1419140db800a 0x37e002840881bb) (w 0x812071c0050415 0x141c340e9800a 0x23e002808e81d7 0x152076c005021d))) (q (q (w 0x1401e4055800a 0x1860028060807b 0xaa002c00500f9 0x3544c8407d85fe) (w 0x1ac4e240d5913e 0x3be51e88aa80d7 0x267a078ca3d1371 0x444d540f5870a)) (q (w 0x364272805681ef 0x1b0c367894a80af 0x3e661780f681b3 0x3ee06880b31b1d) (w 0x3f6036806f1b1d 0x40603780e30055 0x363c036814d01a5 0x1b8403f80550202))))) (q (q (q (q (w 0xe4c074828a80db 0x363c03380b9009e 0xbdc2004067811e 0x38c027408f8112) (w 0x15401e80fa809f 0x13a05cc07f0dc2 0x363a027cd8f00de 0x15407480e3005e)) (q (w 0x13e068804e805f 0x3a432d8a370031 0x1be044808f07c6 0x34e1d683a10f51) (w 0x2f4071c011049d 0x1c041558056817b 0x20c05a871b05a2 0x22402780070102))) (q (q (w 0x1bc0f1808f05ee 0x5e079801680df 0x3e406f80bd00dd 0x344065406f81c6) (w 0x1fc05986e100fe 0x1bc06b894b0112 0x26ac4cf88ab01c6 0x3c07c80df0022)) (q (w 0x13d2040ca3d00df 0x1be03780811026 0x363a040c72d0151 0x22c05381630896) (w 0x20e04b8be7036a 0xd32044c41f00dd 0x1ba045c23307da 0x23e39588950002)))) (q (q (q (w 0x86204bc00112c5 0x30c378409f813e 0xa8c05682188167 0x1bc405d80b30d46) (w 0x2ce318800f01b6 0x2a2018c0311389 0x320205ac0010e56 0xbdc24380bb85ba)) (q (w 0x10dc2d786011996 0x66c4da89bb00d2 0xccc29e85510a32 0x2d42b9800f025a) (w 0x23c044801d00de 0x180405d8cca817b 0x2ee00784370b5e 0x20d205ec72b0179))) (q (q (w 0x3cc4ee40c3801e 0x23a40528127160e 0x1b6c33d83e707f6 0x66c4dd806900fe) (w 0x15442b985190186 0x74261807b0a7a 0x1bc0478089016a 0x5ea034c72b017a)) (q (w 0x9ac0374089801e 0x13ec4b5408f80d2 0x28c0fb8c0b0f56 0x23a051c9c90e92) (w 0x1a407b40a58692 0x188416e8a32816b 0x3c300843714e6 0x5ac576846c817b)))))) (q (q (q (q (q (w 0x1dc05e876b0fc6 0x160c46f81c9110e 0xbdc24386a30176 0x1640968041082e) (w 0x23c38480090a32 0x2694300806f086e 0x7403489a30aa2 0x1de00780a5016a)) (q (w 0x237c10e83e7069d 0x272c5398b071466 0x146403480591346 0x2ee007807f00de) (w 0x46c093856111bd 0x2f603f851900b2 0x2e3c0f68bfd0d01 0x3cc066809105d2))) (q (q (w 0x2ffc26780bd02d6 0x2ec3b587e31032 0x1fc36d841700f6 0x10dc30080771286) (w 0x154400e89a50b5e 0x146402c80a5016a 0x23c35d800900de 0x2600780691346)) (q (w 0x265c0088a3d1365 0x14640444059801e 0x22034c72d00b2 0x194452406f8016) (w 0x1044a24077801e 0x15444d78a410986 0x1a44ac801d001e 0x444d9805900ee)))) (q (q (q (w 0x17c0774059801e 0xfa023c011008e 0x100201fc4ef081e 0x1112034c04b07e2) (w 0x258203bc503014e 0x8a044c0df147a 0x113404c8a0d0d5a 0x8e277861b004a)) (q (w 0xda012c06d1271 0x86400c40378016 0x2dc17580568033 0x3f40f089fb00a2) (w 0x8040508c4b095a 0x342a48c65149e 0x36007838f0a06 0x3202bc0bf12c1))) (q (q (w 0x2c2ce806b025e 0x7c004816107e6 0x36004859d00d6 0x3402b8a3d0025) (w 0x1674008806b008e 0x167403583370012 0x1cb4006c0110012 0x15b44f78726803f)) (q (w 0x16ac3b5808f8cca 0x312c6c181690d02 0x319428880dd01e6 0x11bc00780090a06) (w 0x1b3c37b809183be 0x239c1ee812505ee 0x39a04cc009039a 0x2fcc39380b1015e))))) (q (q (q (q (w 0x27243c089ef0366 0x16ac3b6876b0ada 0x10540798d8302d2 0x1c3463285111916) (w 0x1aec37b856b0aca 0xccc00186cf00b2 0x2428183dd024a 0x34c56e40a1801e)) (q (w 0x1cfc2c2822d043e 0x1dec25289d10efa 0x5a43b6876b15be 0x49403d83330006) (w 0x222c0508bcf07ba 0x140c06481df1192 0x26403d8009137a 0x2584473899100b2))) (q (q (w 0x11c006806f003e 0x7c4b081cd0022 0x7e51e80110012 0xf401f80e10ce5) (w 0x8c370840f06e2 0x374065403f8012 0x252c03f86e1014e 0x7e51e801f0022)) (q (w 0x1bdc17b806f0121 0x1cb44b083dd024a 0x2447380d91296 0x244307803a8123) (w 0x8c078403b8012 0x2e430786031322 0x2401d872d12c2 0x8c0e68b888047)))) (q (q (q (w 0x3400880470012 0x17f454d801f00b2 0x3cc015401f803e 0x1dcc131816903da) (w 0x1a943e187c50f36 0x1bbc1128ad500f6 0x1cb44aa801d0986 0x3446e811307ba)) (q (w 0x267c520894101ea 0x8e00f80470022 0x8c39681cd12a9 0x3600f8009001a) (w 0x3d400686010385 0x4402c801f133e 0xd940468a4e801b 0x22aa00fc3f30182))) (q (q (w 0x7e00f802380be 0x1407583ef00cd 0x22aa002c0550dc2 0xfcc00f80050182) (w 0x1a02002c009019e 0xee46c18c4b048a 0x3c004800b18ca 0x8f40288278803f)) (q (w 0x22aa01dc6dd0926 0x1600280110112 0xbdc20085dd003d 0x1c4a5836312c2) (w 0x1e00480cf009e 0x13c003803b01e1 0x252c1b1896105ee 0x2aba003c009019e)))))))) (q (q (q (q (q (w 0x23c40c401f8c9a 0x312c5f985ab018e 0x319406e84151b06 0x2c35d86f70e1a) (w 0xee00785dd0012 0x11e3bd8bcf15b9 0x9a41a180fd00f9 0x2ac16b821d046a)) (q (w 0x11c3e087830366 0x199438f8667137e 0xab41ee8009019e 0x21c0314047801e) (w 0x1a9408085111b1e 0x1460538503088a 0x1dfc4e4801f17e5 0x11c393886d10ce))) (q (q (w 0x1aec37b83dd0076 0x124c078401f8a06 0x1054625801f0d0a 0x16a463280dd093e) (w 0xfec028856d0412 0x1c1cd80950092 0x58400581df1116 0x324464897d137a)) (q (w 0x2714473812501b2 0x33c17b80690026 0x252c1b189610012 0x33c0364007801e) (w 0x1c05c800b8012 0x33c02c80050022 0x92002c009001a 0x71c02d80c106d6)))) (q (q (q (w 0x2400681cd019e 0x25841b18144800f 0x71c0e680071156 0x89c004800d000a) (w 0x2400680cf0986 0x2402f804c800b 0xdac01b40078c16 0x164305800706fa)) (q (w 0x1e0028009001a 0x16a46328c4b0d09 0x3c06780770202 0x1b74337828b010a) (w 0x1bc4c8860101e2 0x4c17b8069137e 0x33c4a5836312c2 0x3c0b085fd0012))) (q (q (w 0x9ec04e809a803f 0xbc01e803f03be 0x1b8402a800b05ee 0x17f400480cf003e) (w 0xdd4014400b82c2 0x26e417786011322 0xd4c045823b01ca 0x1fc370805502a6)) (q (w 0x7344b083631296 0x1c011800b0b1a 0x2400680cf00b2 0x2612003ca3d000a) (w 0x154451589990c02 0x1640028007044e 0x312c2778082800b 0x36c28b89e701ba))))) (q (q (q (q (w 0x25840048081001e 0x1e00888ab01be 0x167400a8031012d 0x4035400b8a32) (w 0x1cb4006c0090b3a 0x282a00ac0050022 0x103c3428663174e 0x7e007800909de)) (q (w 0x143403c81df08dd 0x14641998069003e 0x239c17b800d0e12 0x13a011c009039a) (w 0x734022801f0096 0x10a012c2f70012 0x14344c8846f086e 0x3b436f89b9004a))) (q (q (w 0x2584011894b03be 0x440068709002a 0x1428c8009000e 0x2a406f8b88800f) (w 0x4445580050002 0x14008858e801b 0x2cec0108ac68047 0x27240c3878717e6)) (q (w 0x89456a851b0f8a 0x186c32489b90b5e 0x26f434186810bfa 0x8635d812d12fa) (w 0xffc04280dd0031 0x660078ab905e2 0x1dd428880f305f9 0x1c9c2cd886d0a0a)))) (q (q (w 0x6401086650992 0x1b3428c80591416 0x271437b800d025a 0xf7400285830026) (w 0x1c0eb88c91296 0x239c0ef888b09de 0x4401189610012 0x77c445807500f2)) (w 0x239c4a5800d000a 0x24003802312c2 0x218022 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072663),(1,1491011),(2,86),(3,16643457064),(4,224),(5,1117016410968219712),(6,2031640),(7,229),(8,121),(9,1139547060267655288),(10,65),(11,5679688767733742026371327452192790),(12,12953460777),(13,136352327729239),(14,16711688264),(15,76170222747505479363313704),(16,1117003220721582136),(17,2031681),(18,9298122893983743402024),(19,15385147557460805148701),(21,11946721428),(22,217903743633599935509373829128),(25,12617924756),(26,26125523844275107789719531484160421034704033202193),(32,3800421132487614603289),(33,41210631889374339871627440613660762120),(43,12885884992),(44,100),(46,17879282284589851341294028131688178508545904571088041083740185),(48,100059853537304),(50,2039961),(52,869294795453210782),(56,11511308769138242404392),(57,31133566489232894025056287),(60,26599578017222485088608264),(63,1499315),(66,1532083),(73,2072790),(74,12953559214),(79,8412517029064869969961),(81,772656423704182534233626371729950763093601826635554267130224491389594066716082182),(83,147),(86,14094508165),(89,136902687793193),(98,116011228913830),(103,15099961385),(106,109959216431128),(110,133),(111,1581209),(118,135252883726376),(126,1220742),(127,136896043286552),(144,292182262275129489590533169171),(156,15237474523479363805209),(175,6937198167393267421107041014636569),(195,8458074321168365905515481684746257),(197,1040435979809603719),(272,17614360255194815450199064448174727207),(299,812120101569158100485778120709),(325,12483674284),(335,138555177050177),(379,12953460776),(382,84626873593021627793309713),(416,819741999438700567),(421,136902620020800),(422,104465886920854),(460,900820536761442329),(585,15638257704),(594,126035128835749417312296977),(609,2039848),(646,1117002664724062233),(654,138555109081153),(680,2040039),(701,31435871780660690543042582),(842,107599010100150317097787465),(942,14499618272979467206722),(954,3547417),(960,3383583),(973,3481897),(979,1819512527466643500),(981,126035018231867610875183154),(1017,2150158273491347520844867620093956),(1247,9298230997419579277484),(1252,3416421),(1253,3383639),(1271,3383679),(1280,108203214782563847118823494),(1297,14094541001),(1312,2039991),(1337,3383655),(1356,1783483730447679532),(1368,9298230997419579539660),(1375,84628054252205135909535761),(1378,106109314777112),(1437,107598678076772488547999780),(1529,107598678076773038438522948),(1637,255046176938117856474140295190),(1735,9798992004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2677564 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x14344c8807b00f1 0x3400380050042 0x73400888e71296 0x24008802312c2) (w 0x3c04f802a8043 0x2cec0f880348047 0x1a0430d86491372 0x27bc39386650d06)) (q (w 0x1db43b589c90f02 0x6401180f305fa 0x25f44de86cd01ba 0x1aec37b81270b06) (w 0x222c02c8013138a 0x6c0eb88c903be 0x239c010800700fe 0x3428684ef0022))) (q (q (w 0x2802014c009000a 0x199432585e10442 0x14c20a82d717e6 0x27240138a730a1e) (w 0x1dac062834d030e 0x8fc2d786030eda 0x3cc04a89b905fa 0x363c01184010316)) (q (w 0x26f405380dd0032 0xf5c35d812700fe 0x1640148019879a 0x222c00989c50d9a) (w 0x6c0eb88c903be 0x340048021000e 0xa6008800511ce 0x61c54c80a30f4d)))) (q (q (q (w 0x2bc3328ab10bfa 0x6cc39381810162 0xccc4be89bd035e 0x4c4e286bb0dee) (w 0x1e043b6812100b2 0x1a5c3b8879b13de 0x3f401c8a2309de 0x148c27c80ad0046)) (q (w 0x222c55f876b1396 0xa4366858303be 0x6c0eb88c9024e 0x24010800700fe) (w 0x4400288e7001a 0x271402c8019001e 0x222c0eb88c90026 0x8400d800903be))) (q (q (w 0x4447386cd000e 0x17200cc005001a 0x644c88433094a 0x9c4e585230d2e) (w 0x10c3b6876b1392 0x222c03a8029157e 0x271446481df0d76 0x49c00d801303ae)) (q (w 0x16400488e70b06 0x26f400380050d9a 0x1e006801112fa 0x258428e80010009) (w 0x440048007039a 0xa7a003c4c30003 0x400285190126 0x7444c40138012))))) (q (q (q (q (w 0x226200cc45f0166 0x3540328073158a 0x1402c859d0032 0x3fc11280090dca) (w 0x4c03080070002 0x117c00e80568033 0x6e00080130dca 0x256c0e6807911c5)) (q (w 0x15142a880090082 0xb4469401d80f6 0x251c21b81cd0682 0x151403d801d1272) (w 0x1544002801b0696 0x6400380090002 0x60008a410026 0x73417b8069003d))) (q (q (w 0x37c45540078012 0x1ca4005401392c2 0x1eaa009c0090026 0x9c12b86950fe6) (w 0x1f8c40c83350456 0x4e4665857b100a 0x16bc300843702be 0x1aec37b86cd0a32)) (q (w 0x143409689bd00b2 0x6600285831322 0x2143ba80170065 0x1c9c04a828b10da) (w 0x26fc0ef86650cde 0xf7400c89b90926 0x239c034850d0b06 0x73417b80071192)))) (q (q (q (w 0x252c4b0812d03ae 0x2c38486f70022 0x2406786cd0a32 0x400a80130006) (w 0x1d72001c00f000a 0x15ec4028027094a 0x26e42d7860102be 0x26442c181271116)) (q (w 0x232447381df0dbe 0x3b401283990f92 0x258403881d7039a 0x3400889bd12fa) (w 0x146402c800b0e12 0x2400080cf000a 0x130c0018333002a 0x48001019e))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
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
  have u16 := (R u80 Z777 80)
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
  have good : Claims4 f s2677564 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3703,(R u1 Z3 1),(R u1 Z3 1)⟩,Z906,(R (R Z1654 u92 92) u128 128),Z2650⟩,⟨⟨Z173,Z3905,Z173,Z173⟩,(R u85 Z1060 85),(R Z1869 u108 108),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z476,Z4011,Z476,Z476⟩,(R u57 Z1239 57),(R Z2086 u42 42),(R u121 Z3137 121)⟩,⟨⟨Z621,Z4099,Z621,Z621⟩,Z1416,(R u63 Z2399 63),Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3782,(R u1 Z45 1),(R u1 Z45 1)⟩,Z943,Z1751,Z2682⟩,⟨⟨Z262,Z3930,Z262,Z262⟩,(R u85 Z1106 85),(R u37 Z1910 37),(R u121 Z2936 121)⟩,⟨⟨Z516,Z4034,Z516,Z516⟩,Z1312,Z2192,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R u80 Z700 80),Z4131,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1510,(R u64 Z2443 64),Z3517⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3833,(R u1 Z100 1),(R u1 Z100 1)⟩,Z980,Z1787,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z346,Z3952,Z346,Z346⟩,(R u21 Z1145 21),(R u101 Z1987 101),Z2999⟩,⟨⟨Z545,Z4055,Z545,Z545⟩,Z1366,Z2230,Z3319⟩,⟨⟨(R u80 Z806 80),Z4158,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1544,Z2565,Z3574⟩⟩,⟨⟨⟨Z147,Z3876,Z147,Z147⟩,Z1012,Z1820,Z2797⟩,⟨⟨(R u65 Z434 65),Z3973,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1199,(R u120 Z2043 120),(R u121 Z3041 121)⟩,⟨⟨Z565,Z4076,Z565,Z565⟩,Z1399,(R Z2325 u110 110),Z3372⟩,⟨(R u80 Z824 80),Z1580,Z2616,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,(R u37 (R u1 Z1677 1) 37),Z2657⟩,⟨⟨Z177,Z3913,Z177,Z177⟩,(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),(R u57 Z2916 57)⟩,⟨⟨(R u106 Z495 106),Z4019,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u57 Z1251 57),(R u121 Z2102 121),Z3158⟩,⟨⟨Z657,Z4106,Z657,Z657⟩,Z1470,Z2412,Z3467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,(R u65 Z65 65),(R u65 Z65 65)⟩,Z954,(R u106 Z1755 106),(R u120 Z2686 120)⟩,⟨⟨(R Z298 u69 69),Z3935,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1934 101),(R u121 Z2940 121)⟩,⟨⟨Z520,Z4038,Z520,Z520⟩,(R (R Z1336 u92 92) u122 122),Z2196,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z724,Z4136,Z724,Z724⟩,Z1518,(R u80 Z2470 80),Z3525⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z988 u81 81),Z1797,Z2753⟩,⟨⟨(R Z352 u69 69),Z3958,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1159 85),(R u101 Z1998 101),(R u57 Z3003 57)⟩,⟨⟨Z550,Z4060,Z550,Z550⟩,Z1386,Z2240,Z3325⟩,⟨(R u80 Z811 80),Z1550,Z2577,Z3582⟩⟩,⟨⟨⟨Z152,Z3883,Z152,Z152⟩,Z1019,Z1840,(R u63 Z2824 63)⟩,⟨⟨(R u65 Z443 65),Z3979,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1217 120),(R u120 Z2049 120),Z3076⟩,⟨⟨(R Z586 u16 16),Z4083,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1403,Z2345,Z3395⟩,⟨(R u21 (R u1 Z847 1) 21),Z1587,Z2626,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,Z926,(R u101 (R u65 Z1703 65) 101),Z2667⟩,⟨⟨Z183,Z3920,Z183,Z183⟩,(R u21 Z1078 21),(R u101 Z1892 101),(R u57 Z2922 57)⟩,⟨⟨(R u106 Z501 106),Z4024,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u121 Z1271 121),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3183⟩,⟨⟨(R Z669 u69 69),Z4111,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1482 85),Z2421,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R u65 Z69 65),(R u65 Z69 65)⟩,Z962,Z1765,(R u120 Z2690 120)⟩,⟨⟨Z309,Z3941,Z309,Z309⟩,(R u21 Z1131 21),(R Z1957 u110 110),(R u121 Z2944 121)⟩,⟨⟨Z525,Z4043,Z525,Z525⟩,(R (R Z1340 u92 92) u122 122),(R Z2217 u108 108),(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R Z748 u16 16),Z4143,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1530,(R u121 Z2516 121),Z3545⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,Z992,Z1801,(R Z2777 u56 56)⟩,⟨⟨(R Z375 u16 16),Z3964,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1169 85),Z2016,(R u57 Z3013 57)⟩,⟨⟨Z556,Z4066,Z556,Z556⟩,(R Z1390 u92 92),Z2276,Z3331⟩,⟨(R u80 Z816 80),(R u63 Z1560 63),Z2586,Z3615⟩⟩,⟨⟨⟨Z156,Z3896,Z156,Z156⟩,(R Z1036 u92 92),Z1844,(R u120 Z2842 120)⟩,⟨⟨Z455,Z3987,Z455,Z455⟩,(R u120 Z1223 120),Z2055,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨(R Z590 u16 16),Z4087,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1407,Z2387,Z3436⟩,⟨Z896,(R Z1605 u127 127),Z2641,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3775,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z932 u81 81),Z1728,(R u120 Z2678 120)⟩,⟨⟨Z188,Z3925,Z188,Z188⟩,(R u21 Z1085 21),(R u101 Z1898 101),(R u57 Z2927 57)⟩,⟨⟨Z506,Z4028,Z506,Z506⟩,Z1288,Z2170,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z681,Z4126,Z681,Z681⟩,Z1496,(R Z2433 u127 127),Z3509⟩⟩,⟨⟨⟨Z88,Z3821,Z88,Z88⟩,Z970,Z1774,Z2697⟩,⟨⟨Z333,Z3946,Z333,Z333⟩,(R u21 Z1141 21),(R u37 Z1974 37),(R u57 Z2950 57)⟩,⟨⟨Z532,Z4050,Z532,Z532⟩,Z1362,(R Z2221 u108 108),(R u64 Z3280 64)⟩,⟨⟨(R u80 Z753 80),Z4151,(R u80 Z753 80),(R u80 Z753 80)⟩,Z1538,Z2560,Z3568⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1001,Z1814,(R u120 Z2793 120)⟩,⟨⟨Z402,Z3968,Z402,Z402⟩,Z1182,Z2026,(R u121 Z3028 121)⟩,⟨⟨Z560,Z4071,Z560,Z560⟩,Z1395,(R u101 Z2316 101),Z3339⟩,⟨(R u80 Z820 80),Z1570,(R Z2592 u122 122),Z3635⟩⟩,⟨⟨⟨Z160,Z3901,Z160,Z160⟩,(R Z1040 u92 92),(R Z1865 u108 108),(R u120 Z2889 120)⟩,⟨⟨Z465,Z3999,Z465,Z465⟩,(R u120 Z1227 120),Z2064,(R u57 Z3111 57)⟩,⟨⟨(R u80 Z602 80),Z4092,(R u80 Z602 80),(R u80 Z602 80)⟩,Z1411,(R u63 Z2392 63),Z3451⟩,⟨Z901,Z1634,Z2645,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R u1 Z7 1),(R u1 Z7 1)⟩,Z908,Z1659,Z2651⟩,⟨⟨Z174,Z3906,Z174,Z174⟩,(R u85 Z1062 85),(R Z1870 u108 108),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z488,Z4013,Z488,Z488⟩,(R u57 Z1242 57),(R u121 (R u106 Z2093 106) 121),(R u121 Z3138 121)⟩,⟨⟨Z622,Z4100,Z622,Z622⟩,Z1447,(R u63 Z2401 63),Z3462⟩⟩,⟨⟨⟨Z61,Z3783,Z61,Z61⟩,Z944,(R u106 Z1752 106),Z2683⟩,⟨⟨Z264,Z3931,Z264,Z264⟩,(R u85 Z1107 85),(R u37 Z1911 37),(R u121 Z2937 121)⟩,⟨⟨Z517,Z4035,Z517,Z517⟩,Z1313,Z2193,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z703,Z4133,Z703,Z703⟩,Z1512,(R u64 Z2447 64),Z3519⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3835,(R u1 Z101 1),(R u1 Z101 1)⟩,Z982,Z1788,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z347 u69 69),Z3953,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1154,(R u101 Z1995 101),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z546,Z4056,Z546,Z546⟩,Z1367,Z2231,Z3321⟩,⟨⟨(R u80 Z807 80),Z4159,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1545,Z2566,Z3577⟩⟩,⟨⟨⟨Z149,Z3880,Z149,Z149⟩,Z1013,Z1822,Z2804⟩,⟨⟨(R u65 Z437 65),Z3974,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1206 u56 56),(R u120 Z2045 120),(R Z3050 u127 127)⟩,⟨⟨Z567,Z4077,Z567,Z567⟩,Z1400,Z2333,Z3384⟩,⟨(R u80 Z825 80),Z1582,Z2618,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,Z923,(R u37 (R u1 Z1678 1) 37),Z2661⟩,⟨⟨Z179,Z3915,Z179,Z179⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1889 101),(R u57 Z2917 57)⟩,⟨⟨(R u106 Z498 106),Z4020,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1256,(R u121 Z2106 121),(R u64 Z3160 64)⟩,⟨⟨(R Z665 u69 69),Z4107,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1475 85),Z2413,Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,(R u65 Z66 65),(R u65 Z66 65)⟩,Z956,(R u106 Z1756 106),Z2687⟩,⟨⟨Z300,Z3937,Z300,Z300⟩,(R u85 Z1112 85),(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨⟨Z521,Z4040,Z521,Z521⟩,(R (R Z1337 u92 92) u122 122),Z2211,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z735,Z4138,Z735,Z735⟩,Z1519,(R (R (R Z2482 u108 108) u110 110) u128 128),Z3528⟩⟩,⟨⟨⟨Z113,Z3858,Z113,Z113⟩,Z989,Z1798,Z2770⟩,⟨⟨Z353,Z3959,Z353,Z353⟩,(R u85 Z1166 85),(R u101 Z1999 101),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z551,Z4062,Z551,Z551⟩,Z1387,Z2241,Z3327⟩,⟨(R u80 Z812 80),Z1551,Z2579,Z3591⟩⟩,⟨⟨⟨Z153,Z3884,Z153,Z153⟩,Z1022,Z1841,(R Z2829 u56 56)⟩,⟨⟨(R u65 Z447 65),Z3981,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1218 120),(R u120 Z2051 120),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨(R Z587 u16 16),Z4084,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1404,Z2349,Z3432⟩,⟨(R u21 (R u1 Z849 1) 21),Z1591,Z2630,Z3658⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3760,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z927,(R u101 (R u65 Z1704 65) 101),(R u120 Z2674 120)⟩,⟨⟨Z185,Z3922,Z185,Z185⟩,(R u21 Z1080 21),(R u101 Z1894 101),(R u57 Z2924 57)⟩,⟨⟨(R u106 Z503 106),Z4025,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u121 Z1274 121),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3193⟩,⟨⟨(R Z670 u69 69),Z4112,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1487 85),Z2426,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,Z967,Z1770,(R u120 Z2691 120)⟩,⟨⟨(R Z323 u5 5),Z3943,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1132 21),Z1958,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z528,Z4045,Z528,Z528⟩,Z1341,(R Z2218 u108 108),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R Z749 u16 16),Z4145,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1533,(R Z2537 u81 81),Z3557⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3863,(R u65 Z125 65),(R u65 Z125 65)⟩,Z994,Z1808,(R u120 Z2790 120)⟩,⟨⟨(R Z378 u16 16),Z3965,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1170 85),Z2018,(R u57 Z3014 57)⟩,⟨⟨Z557,Z4067,Z557,Z557⟩,(R Z1391 u92 92),(R u37 Z2285 37),Z3334⟩,⟨(R u80 Z817 80),(R u63 Z1563 63),(R Z2588 u122 122),Z3618⟩⟩,⟨⟨⟨Z157,Z3897,Z157,Z157⟩,(R Z1037 u92 92),Z1848,(R Z2858 u127 127)⟩,⟨⟨Z459,Z3990,Z459,Z459⟩,(R u120 Z1224 120),(R u120 Z2056 120),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨(R Z591 u16 16),Z4088,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1408,(R u63 Z2388 63),Z3437⟩,⟨Z897,Z1606,Z2642,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z934 u81 81),(R Z1734 u42 42),(R u120 Z2679 120)⟩,⟨⟨Z189,Z3926,Z189,Z189⟩,Z1102,(R u101 Z1901 101),(R u57 Z2928 57)⟩,⟨⟨Z512,Z4029,Z512,Z512⟩,Z1309,Z2179,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R Z692 u16 16),Z4127,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1500,(R Z2434 u127 127),Z3512⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,Z971,Z1775,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z334,Z3947,Z334,Z334⟩,(R u21 Z1142 21),Z1983,(R u57 Z2951 57)⟩,⟨⟨Z541,Z4051,Z541,Z541⟩,Z1363,Z2222,(R u64 Z3283 64)⟩,⟨⟨(R u80 Z755 80),Z4152,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1539,Z2562,Z3569⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1006,Z1815,(R u120 Z2794 120)⟩,⟨⟨(R u1 Z408 1),Z3969,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1188,Z2029,(R u121 Z3029 121)⟩,⟨⟨Z561,Z4072,Z561,Z561⟩,Z1396,(R u101 Z2317 101),Z3341⟩,⟨(R u80 Z821 80),(R u63 Z1571 63),(R Z2593 u122 122),Z3639⟩⟩,⟨⟨⟨Z161,Z3902,Z161,Z161⟩,(R Z1041 u92 92),(R Z1866 u108 108),(R u120 Z2898 120)⟩,⟨⟨Z470,Z4001,Z470,Z470⟩,(R u120 Z1228 120),(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4093,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1412,(R u63 Z2394 63),Z3452⟩,⟨Z902,(R u80 Z1635 80),Z2646,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3718,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z920,(R u37 (R u1 Z1666 1) 37),Z2655⟩,⟨⟨Z175,Z3908,Z175,Z175⟩,(R u85 Z1064 85),(R u37 Z1874 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u106 Z489 106),Z4017,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u57 Z1245 57),(R u121 (R u106 Z2096 106) 121),(R u121 Z3150 121)⟩,⟨⟨(R Z643 u5 5),Z4104,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1449 21),(R u63 Z2402 63),Z3463⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,Z945,(R u106 Z1753 106),(R u120 Z2684 120)⟩,⟨⟨(R Z270 u5 5),Z3932,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1108 85),Z1931,(R u121 Z2938 121)⟩,⟨⟨Z518,Z4036,Z518,Z518⟩,Z1314,Z2194,(R u63 Z3231 63)⟩,⟨⟨(R u80 Z709 80),Z4134,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1513,(R u64 Z2449 64),Z3521⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3840,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z983 u81 81),Z1791,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z348 u69 69),Z3954,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1156 85),(R u101 Z1996 101),(R u57 Z3001 57)⟩,⟨⟨Z547,Z4057,Z547,Z547⟩,Z1384,Z2232,Z3322⟩,⟨⟨(R u80 Z809 80),Z4165,(R u80 Z809 80),(R u80 Z809 80)⟩,Z1546,Z2567,Z3578⟩⟩,⟨⟨⟨Z150,Z3881,Z150,Z150⟩,Z1014,Z1829,Z2806⟩,⟨⟨(R u65 Z440 65),Z3976,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1213,(R u120 Z2047 120),Z3052⟩,⟨⟨Z574,Z4079,Z574,Z574⟩,Z1401,Z2339,Z3388⟩,⟨(R u21 (R u1 Z836 1) 21),Z1584,Z2619,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,(R u101 (R u65 Z1692 65) 101),Z2662⟩,⟨⟨Z180,Z3916,Z180,Z180⟩,Z1076,(R u101 Z1890 101),(R u57 Z2918 57)⟩,⟨⟨Z499,Z4021,Z499,Z499⟩,(R u121 Z1265 121),(R u106 Z2152 106),(R u64 Z3172 64)⟩,⟨⟨(R Z666 u69 69),Z4108,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1478 85),Z2415,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3791,(R u65 Z67 65),(R u65 Z67 65)⟩,Z957,(R u106 Z1758 106),Z2688⟩,⟨⟨Z305,Z3938,Z305,Z305⟩,Z1129,(R u101 Z1938 101),(R u121 Z2942 121)⟩,⟨⟨Z522,Z4041,Z522,Z522⟩,(R (R Z1338 u92 92) u122 122),Z2214,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z738,Z4139,Z738,Z738⟩,Z1520,Z2488,Z3534⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,Z990,Z1799,Z2771⟩,⟨⟨Z369,Z3961,Z369,Z369⟩,(R u85 Z1167 85),Z2009,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z554,Z4063,Z554,Z554⟩,(R Z1388 u92 92),Z2242,Z3328⟩,⟨(R u80 Z813 80),Z1553,Z2580,Z3613⟩⟩,⟨⟨⟨Z154,Z3886,Z154,Z154⟩,Z1028,Z1842,(R u120 Z2838 120)⟩,⟨⟨(R u65 Z449 65),Z3983,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1219,(R u120 Z2053 120),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z588 u16 16),Z4085,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1405,Z2382,Z3433⟩,⟨Z883,Z1596,Z2632,Z3660⟩⟩⟩,⟨⟨⟨⟨Z35,Z3763,Z35,Z35⟩,Z929,Z1712,Z2676⟩,⟨⟨Z186,Z3923,Z186,Z186⟩,(R u21 Z1081 21),(R u101 Z1895 101),(R u57 Z2925 57)⟩,⟨⟨(R u106 Z504 106),Z4026,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u121 Z1277 121),(R (R (R u106 Z2168 106) u110 110) u122 122),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,(R u85 Z1488 85),(R Z2431 u127 127),Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,Z968,Z1772,(R u120 Z2692 120)⟩,⟨⟨(R Z326 u5 5),Z3944,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1133 21),(R u37 Z1970 37),(R u57 Z2947 57)⟩,⟨⟨Z530,Z4047,Z530,Z530⟩,Z1343,(R Z2219 u108 108),(R u64 Z3276 64)⟩,⟨⟨Z750,Z4146,Z750,Z750⟩,Z1536,Z2541,Z3563⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,Z996,Z1811,(R u120 Z2791 120)⟩,⟨⟨(R u80 Z396 80),Z3966,(R u80 Z396 80),(R u80 Z396 80)⟩,(R u85 Z1171 85),Z2022,(R u57 Z3015 57)⟩,⟨⟨Z558,Z4069,Z558,Z558⟩,(R Z1392 u92 92),Z2299,Z3335⟩,⟨(R u80 Z818 80),(R u63 Z1566 63),(R Z2589 u122 122),Z3619⟩⟩,⟨⟨⟨Z158,Z3898,Z158,Z158⟩,Z1038,Z1854,(R u120 Z2886 120)⟩,⟨⟨Z460,Z3993,Z460,Z460⟩,Z1225,(R u120 Z2057 120),Z3105⟩,⟨⟨(R u80 Z592 80),Z4089,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1409,Z2389,Z3439⟩,⟨Z898,Z1608,Z2643,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3778,(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,(R u106 Z1749 106),(R u120 Z2680 120)⟩,⟨⟨Z258,Z3927,Z258,Z258⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2929 57)⟩,⟨⟨Z513,Z4031,Z513,Z513⟩,Z1310,Z2181,(R u64 (R u63 Z3213 63) 64)⟩,⟨⟨(R Z694 u16 16),Z4128,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1506,Z2435,Z3514⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,(R u1 Z91 1),(R u1 Z91 1)⟩,Z972,Z1782,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z336,Z3949,Z336,Z336⟩,(R u21 Z1143 21),(R u101 Z1985 101),(R u57 Z2953 57)⟩,⟨⟨Z542,Z4052,Z542,Z542⟩,Z1364,Z2228,Z3317⟩,⟨⟨Z763,Z4156,Z763,Z763⟩,Z1541,Z2563,Z3570⟩⟩,⟨⟨⟨Z139,Z3874,Z139,Z139⟩,Z1007,Z1817,(R u120 Z2795 120)⟩,⟨⟨(R u1 Z411 1),Z3971,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1193,(R Z2035 u56 56),(R u121 Z3039 121)⟩,⟨⟨Z563,Z4073,Z563,Z563⟩,Z1397,(R u101 Z2320 101),Z3347⟩,⟨(R u80 Z822 80),(R u63 Z1572 63),Z2594,Z3641⟩⟩,⟨⟨⟨Z163,Z3903,Z163,Z163⟩,(R u21 Z1050 21),Z1867,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z471,Z4003,Z471,Z471⟩,Z1229,(R u57 Z2080 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z618,Z4097,Z618,Z618⟩,Z1413,Z2395,Z3454⟩,⟨Z903,(R u80 Z1640 80),Z2647,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,Z921,(R u37 (R u1 Z1672 1) 37),Z2656⟩,⟨⟨Z176,Z3909,Z176,Z176⟩,(R u85 Z1066 85),(R u37 Z1878 37),(R u57 Z2914 57)⟩,⟨⟨(R u106 Z492 106),Z4018,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u57 Z1248 57),(R u121 (R u106 Z2100 106) 121),(R Z3155 u127 127)⟩,⟨⟨Z648,Z4105,Z648,Z648⟩,(R u21 Z1452 21),Z2409,Z3465⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,(R u65 Z64 65),(R u65 Z64 65)⟩,Z946,Z1754,(R u120 Z2685 120)⟩,⟨⟨(R Z294 u69 69),Z3933,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1109 85),(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨⟨Z519,Z4037,Z519,Z519⟩,Z1331,Z2195,(R u63 Z3237 63)⟩,⟨⟨(R Z722 u110 110),Z4135,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1517,(R Z2457 u16 16),Z3524⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3841,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z985 u81 81),Z1796,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z349 u69 69),Z3955,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1157 85),(R u101 Z1997 101),(R u57 Z3002 57)⟩,⟨⟨Z548,Z4058,Z548,Z548⟩,Z1385,Z2233,Z3323⟩,⟨(R u80 Z810 80),Z1547,Z2573,Z3579⟩⟩,⟨⟨⟨Z151,Z3882,Z151,Z151⟩,Z1015,Z1839,(R u63 Z2823 63)⟩,⟨⟨(R u65 Z441 65),Z3978,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1215 120),Z2048,(R u64 Z3069 64)⟩,⟨⟨Z585,Z4080,Z585,Z585⟩,Z1402,Z2344,Z3393⟩,⟨(R u21 (R u1 Z842 1) 21),Z1585,Z2620,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,Z925,(R u101 (R u65 Z1698 65) 101),Z2663⟩,⟨⟨Z182,Z3919,Z182,Z182⟩,(R u21 Z1077 21),(R u101 Z1891 101),(R u57 Z2921 57)⟩,⟨⟨(R u106 Z500 106),Z4022,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u121 Z1268 121),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R u64 Z3173 64)⟩,⟨⟨(R Z668 u69 69),Z4109,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1481 85),Z2417,Z3496⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3792,(R u65 Z68 65),(R u65 Z68 65)⟩,Z959,Z1761,Z2689⟩,⟨⟨Z308,Z3940,Z308,Z308⟩,(R u21 Z1130 21),(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨⟨Z524,Z4042,Z524,Z524⟩,(R Z1339 u122 122),Z2215,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R Z747 u16 16),Z4141,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1527,(R u57 Z2490 57),Z3540⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,Z991,Z1800,(R Z2776 u56 56)⟩,⟨⟨(R Z374 u16 16),Z3963,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u85 Z1168 85),Z2011,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z555,Z4065,Z555,Z555⟩,(R Z1389 u92 92),Z2243,Z3330⟩,⟨(R u80 Z815 80),Z1559,Z2583,Z3614⟩⟩,⟨⟨⟨Z155,Z3895,Z155,Z155⟩,Z1031,Z1843,(R u120 Z2839 120)⟩,⟨⟨(R u65 Z450 65),Z3985,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1221 120),(R u120 Z2054 120),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z589,Z4086,Z589,Z589⟩,Z1406,(R u63 Z2385 63),Z3434⟩,⟨Z894,(R Z1603 u127 127),Z2639,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z930 u81 81),Z1724,Z2677⟩,⟨⟨Z187,Z3924,Z187,Z187⟩,(R u21 Z1083 21),(R u101 Z1896 101),(R u57 Z2926 57)⟩,⟨⟨(R u106 Z505 106),Z4027,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1282 u81 81),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z677,Z4125,Z677,Z677⟩,(R u85 Z1493 85),(R Z2432 u127 127),Z3508⟩⟩,⟨⟨⟨Z87,Z3820,Z87,Z87⟩,Z969,Z1773,Z2693⟩,⟨⟨Z332,Z3945,Z332,Z332⟩,(R u21 Z1140 21),(R u37 Z1971 37),(R u57 Z2948 57)⟩,⟨⟨Z531,Z4048,Z531,Z531⟩,Z1349,(R Z2220 u108 108),(R u64 Z3277 64)⟩,⟨⟨(R u80 Z752 80),Z4149,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1537,Z2554,Z3564⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1000,Z1813,(R u120 Z2792 120)⟩,⟨⟨(R u80 Z397 80),Z3967,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1180,Z2024,(R u121 Z3027 121)⟩,⟨⟨Z559,Z4070,Z559,Z559⟩,Z1393,(R u101 Z2313 101),Z3337⟩,⟨(R u80 Z819 80),(R u63 Z1569 63),(R Z2591 u122 122),Z3620⟩⟩,⟨⟨⟨Z159,Z3900,Z159,Z159⟩,(R Z1039 u92 92),Z1856,(R u120 Z2888 120)⟩,⟨⟨Z462,Z3997,Z462,Z462⟩,(R u120 Z1226 120),Z2059,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u80 Z596 80),Z4090,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1410,(R u63 Z2390 63),Z3445⟩,⟨Z899,(R Z1627 u16 16),Z2644,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3780,(R u1 Z44 1),(R u1 Z44 1)⟩,Z941,Z1750,Z2681⟩,⟨⟨Z261,Z3928,Z261,Z261⟩,(R u85 Z1104 85),Z1905,(R u121 Z2935 121)⟩,⟨⟨Z515,Z4032,Z515,Z515⟩,Z1311,Z2191,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R Z697 u16 16),Z4130,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1507,(R u64 Z2441 64),Z3515⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,Z979,Z1785,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z345,Z3951,Z345,Z345⟩,(R u21 Z1144 21),(R u101 Z1986 101),(R u57 Z2955 57)⟩,⟨⟨Z544,Z4053,Z544,Z544⟩,Z1365,Z2229,Z3318⟩,⟨⟨Z776,Z4157,Z776,Z776⟩,Z1542,Z2564,Z3572⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,Z1011,Z1818,Z2796⟩,⟨⟨(R u1 Z424 1),Z3972,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1194,Z2042,(R u121 Z3040 121)⟩,⟨⟨Z564,Z4074,Z564,Z564⟩,Z1398,(R u101 Z2322 101),Z3351⟩,⟨(R u80 Z823 80),(R u63 Z1573 63),Z2615,Z3644⟩⟩,⟨⟨⟨Z164,Z3904,Z164,Z164⟩,(R u21 (R Z1059 u5 5) 21),(R Z1868 u108 108),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z473,Z4006,Z473,Z473⟩,Z1235,(R u57 Z2083 57),(R u57 Z3124 57)⟩,⟨⟨Z619,Z4098,Z619,Z619⟩,Z1414,(R u63 Z2398 63),Z3456⟩,⟨Z904,(R u80 Z1646 80),Z2649,Z3694⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
