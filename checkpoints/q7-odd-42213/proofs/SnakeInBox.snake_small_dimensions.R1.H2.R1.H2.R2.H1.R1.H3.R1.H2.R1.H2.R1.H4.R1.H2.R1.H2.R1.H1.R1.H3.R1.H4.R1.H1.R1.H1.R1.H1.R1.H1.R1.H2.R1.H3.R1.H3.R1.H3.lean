import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2745840 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92368640737296) (lf 57349) (lf 57349)) (lf 8117414157133615890572) (lf 1441187619047702560) (lf 1071984270166999238)) (node (node (lf 84122371432583) (lf 10604216350) (lf 84122371432583) (lf 84122371432583)) (lf 810742502202318980) (lf 119310502125765) (lf 1859795)) (node (node (lf 10134659219) (lf 15435874371) (lf 10134659219) (lf 10134659219)) (lf 15906218149) (lf 53331750412361) (lf 3277083)) (node (lf 118208171532423) (lf 104465954128038) (lf 9224371956933029675162) (lf 3342667))) (node (node (node (lf 2483101701) (lf 10200834072) (lf 2483101701) (lf 2483101701)) (lf 35736342749213) (lf 55530236715013) (lf 15638257893)) (node (node (lf 6198790635083801870468) (lf 11274813480) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1035923583082487942) (lf 876623) (lf 1711436585126035516)) (node (node (lf 46731190542357) (lf 15772221512) (lf 46731190542357) (lf 46731190542357)) (lf 12819226767) (lf 14698586323) (lf 3457321)) (node (lf 101715094462601) (lf 16845873339) (lf 121510330736797) (lf 3391835))) (node (node (node (lf 13221798021) (lf 86871887822876) (lf 13221798021) (lf 13221798021)) (lf 53330676293657) (lf 7822338331541218279556) (lf 2056427)) (node (node (lf 43432789794823) (lf 109963242962996) (lf 43432789794823) (lf 43432789794823)) (lf 6789194545579406164104) (lf 5436448781) (lf 3350935)) (node (node (lf 99516339658901) (lf 14362280022) (lf 99516339658901) (lf 99516339658901)) (lf 11879686313) (lf 972894631594852500) (lf 3506485)) (node (lf 17044376608787) (lf 68723839311917) (lf 122609976598687) (lf 3424613))) (node (node (node (lf 11208417415) (lf 10469998620) (lf 11208417415) (lf 11208417415)) (lf 55528088969221) (lf 127008023109831) (lf 1958063)) (node (node (lf 44531361882121) (lf 15301640256) (lf 44531361882121) (lf 44531361882121)) (lf 1532079) (lf 1695823) (lf 3522833)) (node (node (lf 47830836371475) (lf 15436054630) (lf 47830836371475) (lf 47830836371475)) (lf 1387141674136010772) (lf 119311441764505) (lf 3195205)) (node (lf 1286173) (lf 1432179870104240174) (lf 59930430971941) (lf 3424633)))) (node (node (node (node (lf 286727) (lf 13087408144) (lf 286727) (lf 286727)) (lf 52231030431771) (lf 1597507) (lf 1071983720075411622)) (node (node (lf 110511187370119) (lf 548899) (lf 110511187370119) (lf 110511187370119)) (lf 1368103) (lf 114912455614601) (lf 991335)) (node (node (lf 12013723795) (lf 1597547) (lf 12013723795) (lf 12013723795)) (lf 8707709976289488437388) (lf 53331750363153) (lf 3522845)) (node (lf 1253401) (lf 104465551376534) (lf 53332555816989) (lf 3260753))) (node (node (node (lf 2483200005) (lf 10201096216) (lf 2483200005) (lf 2483200005)) (lf 53328528793625) (lf 97926681079912863791333380) (lf 15638257833)) (node (node (lf 9887797121271134789636) (lf 116559507521576) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 57727649128485) (lf 1794253) (lf 1827007)) (node (node (lf 29139004465157) (lf 14227865684) (lf 29139004465157) (lf 29139004465157)) (lf 1450033) (lf 14698569875) (lf 3195179)) (node (lf 119307817394325) (lf 16845856923) (lf 121510263619740) (lf 3162463))) (node (node (node (lf 2617319431) (lf 10469507100) (lf 2617319431) (lf 2617319431)) (lf 88521357598865) (lf 47834058006599) (lf 13429720636300764741676)) (node (node (lf 96216999387271) (lf 125356405981236) (lf 96216999387271) (lf 96216999387271)) (lf 8560118009301034123400) (lf 7315628109) (lf 3514795)) (node (node (lf 117110136316053) (lf 876640) (lf 117110136316053) (lf 117110136316053)) (lf 1482931) (lf 6376054807) (lf 3277117)) (node (lf 10404369013426366930962) (lf 68723570745373) (lf 53332690051153) (lf 3178861))) (node (node (node (lf 1122313) (lf 10603724830) (lf 1122313) (lf 1122313)) (lf 88255274378863047984037892) (lf 8486430125394151096454) (lf 1958125)) (node (node (lf 82209907356971112272592904) (lf 983104) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3288703013) (lf 6375989319) (lf 3293461)) (node (node (lf 87421443301523) (lf 1925244) (lf 87421443301523) (lf 87421443301523)) (lf 101716973625493) (lf 119311374549144) (lf 3162439)) (node (lf 85837127663781805736230924) (lf 12819325087) (lf 1603338648727093284) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 9664462864) (lf 1597573) (lf 1597573)) (lf 86441664369572614550798350) (lf 1630403) (lf 57731273498665)) (node (node (lf 110510650499205) (lf 14362001443) (lf 110510650499205) (lf 110510650499205)) (lf 11745435815) (lf 8560226109437932765320) (lf 25233924200)) (node (node (lf 1220629) (lf 1015875) (lf 1220629) (lf 1220629)) (lf 3288719375) (lf 114912858284177) (lf 3227941)) (node (lf 1261025489527685140) (lf 101716973658265) (lf 53332555767837) (lf 3391829))) (node (node (node (lf 9463472261) (lf 117657945423896) (lf 9463472261) (lf 9463472261)) (lf 18143888220177) (lf 112713432342661) (lf 128108474212521)) (node (node (lf 95118293082253) (lf 126455112319016) (lf 95118293082253) (lf 95118293082253)) (lf 10920940888539839889416) (lf 1925327) (lf 3187075)) (node (node (lf 83418980840616371454885892) (lf 15772319828) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737416605713) (lf 186923151433796) (lf 3326251)) (node (lf 119309428007049) (lf 35738222026781) (lf 53332690001999) (lf 3375457))) (node (node (node (lf 4764917767) (lf 116558702215196) (lf 4764917767) (lf 4764917767)) (lf 88521156264080) (lf 98530627489893313900199942) (lf 15906480301)) (node (node (lf 113811198713999) (lf 12080578612) (lf 113811198713999) (lf 113811198713999)) (lf 876589) (lf 15906513101) (lf 3178765)) (node (node (lf 117110136283269) (lf 126459138850916) (lf 117110136283269) (lf 117110136283269)) (lf 1466515) (lf 119311441649815) (lf 3350935)) (node (lf 120407194837147) (lf 103915996946589) (lf 1585320401457348640) (lf 3342701))) (node (node (node (lf 40134925950983) (lf 116558836432926) (lf 40134925950983) (lf 40134925950983)) (lf 125905692598437) (lf 57729796874309) (lf 1941713)) (node (node (lf 7674638247921714299016) (lf 14227767363) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094009381) (lf 14027448463) (lf 3277079)) (node (lf 118208171548823) (lf 846776247694688404) (lf 6376087579) (lf 3457353)) (node (lf 121506572230805) (lf 1564847) (lf 1044961022799544484) (lf 3416479)))) (node (node (node (node (lf 106662426886276) (lf 9664659472) (lf 106662426886276) (lf 106662426886276)) (lf 8191210140627843072142) (lf 46734412161093) (lf 66527500738633)) (node (node (lf 92919001391241) (lf 1925155) (lf 92919001391241) (lf 92919001391241)) (lf 127004935774343) (lf 647245) (lf 68726792364093)) (node (node (lf 29139004465171) (lf 13422559304) (lf 29139004465171) (lf 29139004465171)) (lf 11879702671) (lf 14027432081) (lf 3260711)) (node (lf 88520954929301) (lf 4094124059) (lf 68725718556749) (lf 3539285))) (node (node (node (lf 11074117765) (lf 10201423896) (lf 11074117765) (lf 11074117765)) (lf 53328528777233) (lf 125908377247941) (lf 909419)) (node (node (lf 112711552966797) (lf 11275305000) (lf 112711552966797) (lf 112711552966797)) (lf 92919941079177) (lf 1679437) (lf 3260675)) (node (node (lf 99516339626131) (lf 125358687682646) (lf 99516339626131) (lf 99516339626131)) (lf 97318524493969) (lf 1531274456545656852) (lf 3309873)) (node (lf 7969822186296669536392) (lf 35738221977645) (lf 14967070935) (lf 3490145))) (node (node (node (lf 11208302727) (lf 126454307012636) (lf 11208302727) (lf 11208302727)) (lf 29140078370853) (lf 113812943986823) (lf 1958119)) (node (node (lf 927837190414786694) (lf 13422362688) (lf 927837190414786694) (lf 927837190414786694)) (lf 10994736881380318609442) (lf 15906611405) (lf 3293453)) (node (node (lf 47830433718291) (lf 15301836900) (lf 47830433718291) (lf 47830433718291)) (lf 169328817643556) (lf 972895731106496662) (lf 3506497)) (node (lf 120407194820755) (lf 103915929829532) (lf 15504023779) (lf 3162487))) (node (node (node (lf 22541666230281) (lf 126454441230366) (lf 22541666230281) (lf 22541666230281)) (lf 99517413499013) (lf 12101424440460528091144) (lf 1071986469257216176)) (node (node (lf 1204243) (lf 786499) (lf 1204243) (lf 1204243)) (lf 12685025453) (lf 16040845519) (lf 3424537)) (node (lf 10671546515) (lf 12819308695) (lf 16846135515) (lf 3195211)) (node (lf 6936696433977169445004) (lf 35738356162593) (lf 13208364209916567142438) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 98965710602256) (lf 155653) (lf 155653)) (lf 1302559) (lf 11806208975238779502624) (lf 1071984270166999206)) (node (node (lf 92918464454791) (lf 11274616867) (lf 92918464454791) (lf 92918464454791)) (lf 1026915284316102788) (lf 128106595147973) (lf 1859763)) (node (node (lf 12013707411) (lf 15436636262) (lf 12013707411) (lf 12013707411)) (lf 12684992653) (lf 53331750412305) (lf 3293467)) (node (lf 14429708439) (lf 104465954128022) (lf 1810525) (lf 3178833))) (node (node (node (lf 4630585349) (lf 92369177608216) (lf 4630585349) (lf 4630585349)) (lf 53328528793629) (lf 55531042086981) (lf 128108608659657)) (node (node (lf 7379382255801213173892) (lf 11274838056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1384489) (lf 12175328519692063703106) (lf 1711436585126035516)) (node (node (lf 29138736029701) (lf 13422755912) (lf 29138736029701) (lf 29138736029701)) (lf 16040583343) (lf 14295916691) (lf 3506473)) (node (lf 119307280507017) (lf 12819325083) (lf 121510666338508) (lf 3244381))) (node (node (node (lf 7231862348606289805445) (lf 10469269532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 53330676293649) (lf 8412634141899923931268) (lf 1941613)) (node (node (lf 43433863667727) (lf 116560312827956) (lf 43433863667727) (lf 43433863667727)) (lf 8560118009301034123428) (lf 6241755205) (lf 3416479)) (node (node (lf 117108525703317) (lf 14362312790) (lf 117108525703317) (lf 117108525703317)) (lf 11879686289) (lf 990909030104334484) (lf 3522869)) (node (lf 32437673631771) (lf 68723839311901) (lf 14967038111) (lf 3457381))) (node (node (node (lf 13355901063) (lf 10603487262) (lf 13355901063) (lf 13355901063)) (lf 55528894341157) (lf 118211393151111) (lf 16040911055)) (node (node (lf 44533509398541) (lf 15435874368) (lf 44533509398541) (lf 44533509398541)) (lf 1925295) (lf 5436465223) (lf 3178773)) (node (node (lf 47830836371463) (lf 983147) (lf 47830836371463) (lf 47830836371463)) (lf 99517816152213) (lf 119311441666201) (lf 3227973)) (node (lf 85837127537679366701088780) (lf 1432179870104240158) (lf 59930162274341) (lf 3449251)))) (node (node (node (node (lf 9518817198302440767492) (lf 109960827043856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 52228882882575) (lf 565315) (lf 1908841)) (node (node (lf 110512261111943) (lf 1597475) (lf 110512261111943) (lf 110512261111943)) (lf 56628003282983) (lf 128106595147913) (lf 991319)) (node (node (lf 14161207443) (lf 1925315) (lf 14161207443) (lf 14161207443)) (lf 1433647) (lf 12396576851988690042896) (lf 3408159)) (node (lf 18143619768341) (lf 12416622761) (lf 68725718605909) (lf 3293521))) (node (node (node (lf 4630683653) (lf 13087473688) (lf 4630683653) (lf 4630683653)) (lf 35736342749201) (lf 97926681115943859833552900) (lf 128108608430249)) (node (node (lf 86321394720901) (lf 117659019165736) (lf 86321394720901) (lf 86321394720901)) (lf 57727649128457) (lf 1925325) (lf 16040845503)) (node (node (lf 46732801187861) (lf 125358553464916) (lf 46732801187861) (lf 46732801187861)) (lf 35737416622121) (lf 8043744303020015894674) (lf 3244331)) (node (lf 119307280490633) (lf 9224227824150620029082) (lf 1826911) (lf 3211615))) (node (node (node (lf 1543626759) (lf 10469531676) (lf 1543626759) (lf 1543626759)) (lf 88521223381137) (lf 56630151028807) (lf 13429788191944845393964)) (node (node (lf 113809185431687) (lf 126455917625396) (lf 113809185431687) (lf 113809185431687)) (lf 8560118009301034107016) (lf 7315496973) (lf 3547567)) (node (node (lf 99516339626117) (lf 1925216) (lf 99516339626117) (lf 99516339626117)) (lf 12550840499) (lf 1540282755446259734) (lf 3162431)) (node (lf 10404369013426501148690) (lf 95507501207548606221221916) (lf 53332689952801) (lf 3195245))) (node (node (node (lf 13745036271623) (lf 10603749406) (lf 13745036271623) (lf 13745036271623)) (lf 88255274414894044026257412) (lf 8486466157489704943750) (lf 1958121)) (node (node (lf 82209907429036952849072136) (lf 1015872) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4094042157) (lf 14027448519) (lf 3326229)) (node (node (lf 10268893331) (lf 1015928) (lf 10268893331) (lf 10268893331)) (lf 846777897163571364) (lf 119311240331416) (lf 3227975)) (node (lf 88521223397525) (lf 1564859) (lf 13134568226422339960868) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 125353990062096) (lf 1204359) (lf 1204359)) (lf 86441664369572614550765582) (lf 1728707) (lf 66527500755017)) (node (node (lf 92919001325701) (lf 786467) (lf 92919001325701) (lf 92919001325701)) (lf 127005338443943) (lf 8560262138234951729288) (lf 2056411)) (node (node (lf 15944596496403) (lf 1597564) (lf 15944596496403) (lf 15944596496403)) (lf 4228243495) (lf 14027448465) (lf 3326245)) (node (lf 1261021641035644936) (lf 101716906541208) (lf 68725987057741) (lf 3424597))) (node (node (node (lf 10000343173) (lf 10201333784) (lf 10000343173) (lf 10000343173)) (lf 35736342732825) (lf 125908377215173) (lf 15638012073)) (node (node (lf 112710479126669) (lf 11275165736) (lf 112710479126669) (lf 112710479126669)) (lf 10920940892388331929608) (lf 1794243) (lf 3195139)) (node (node (lf 86321931657363) (lf 14228062292) (lf 86321931657363) (lf 86321931657363)) (lf 35737416572945) (lf 186923151433748) (lf 3178801)) (node (lf 6789122479188201341064) (lf 68723839311931) (lf 53332690001951) (lf 3408225))) (node (node (node (lf 79187223900077411688054791) (lf 117658213859356) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 303139) (lf 98531217821735768159698950) (lf 130307497500845)) (node (node (lf 96217938911367) (lf 12080611380) (lf 96217938911367) (lf 96217938911367)) (lf 385059) (lf 14832738501) (lf 3195149)) (node (node (lf 6641530511650192507012) (lf 15301697636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12550824083) (lf 122609976533143) (lf 3408193)) (node (lf 120407060603027) (lf 103916332548268) (lf 12986944728738600452128) (lf 3162479))) (node (node (node (lf 13745036271621) (lf 117658348077086) (lf 13745036271621) (lf 13745036271621)) (lf 99517145063557) (lf 44535120437257) (lf 1908945)) (node (node (lf 7674638256168252850316) (lf 14228676692) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315234853) (lf 14966972615) (lf 3293463)) (node (lf 10268893319) (lf 846777897163456660) (lf 1558297154291458074) (lf 3490121)) (node (lf 103914386186381) (lf 1564831) (lf 1062975421309026468) (lf 3441021)))) (node (node (node (node (lf 1089541) (lf 9664692240) (lf 1089541) (lf 1089541)) (lf 8191210140077751713934) (lf 55530505183301) (lf 66527500738601)) (node (node (lf 110511187435657) (lf 983075) (lf 110511187435657) (lf 110511187435657)) (lf 11745419399) (lf 630851) (lf 208915598770268)) (node (node (lf 46732801122323) (lf 125357748158536) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 14027399313) (lf 3326247)) (node (lf 84122774184073) (lf 4228341787) (lf 68725718556701) (lf 3359063))) (node (node (node (lf 13221601413) (lf 15771828248) (lf 13221601413) (lf 13221601413)) (lf 53330676293661) (lf 117111747289221) (lf 1941739)) (node (node (lf 918828891648401540) (lf 12080119860) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104447402149) (lf 5436448837) (lf 3293443)) (node (node (lf 117108525670547) (lf 126458199326806) (lf 117108525670547) (lf 117108525670547)) (lf 11879702697) (lf 119311307530389) (lf 3326257)) (node (lf 7969822190145161576584) (lf 35738221977629) (lf 122610245099679) (lf 3514795))) (node (node (node (lf 13355786375) (lf 10469859356) (lf 13355786375) (lf 13355786375)) (lf 55528357437477) (lf 127008023060679) (lf 16040911055)) (node (node (lf 927837191354310790) (lf 14227767360) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433773) (lf 14832738445) (lf 3326221)) (node (node (lf 17044108140551) (lf 15435915366) (lf 17044108140551) (lf 17044108140551)) (lf 169328817643540) (lf 999917878962077846) (lf 3522881)) (node (lf 120409073901723) (lf 1564735) (lf 1053968771944571074) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 10604077086) (lf 40133852274697) (lf 40133852274697)) (lf 125906229502117) (lf 12101532526851584983048) (lf 2056419)) (node (node (lf 1543675923) (lf 1597536) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 16040714383) (lf 3473689)) (node (lf 118208171532435) (lf 12416508055) (lf 14832853147) (lf 3244363)) (node (lf 8117288054694580748428) (lf 35738221944865) (lf 128108608643239) (lf 83572547584016))))) (node (node (node (node (node (lf 286725) (lf 9664200720) (lf 286725) (lf 286725)) (lf 34636696870935) (lf 1441187619047604256) (lf 1044962122311188646)) (node (node (lf 110510650499207) (lf 12080021539) (lf 110510650499207) (lf 110510650499207)) (lf 1026919682362613892) (lf 110514274869385) (lf 1728691)) (node (node (lf 14161191059) (lf 876611) (lf 14161191059) (lf 14161191059)) (lf 15906349229) (lf 53331750395977) (lf 3440925)) (node (lf 14429642887) (lf 101167016493206) (lf 53332555817045) (lf 3211601))) (node (node (node (lf 1409392645) (lf 98966247473176) (lf 1409392645) (lf 1409392645)) (lf 18144022437905) (lf 55531042021381) (lf 128108608659625)) (node (node (lf 7379454317793297612932) (lf 13087604776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 26940786663433) (lf 1695949) (lf 2056415)) (node (node (lf 46730922074117) (lf 13422788680) (lf 46730922074117) (lf 46730922074117)) (lf 16040452239) (lf 14698602707) (lf 3522857)) (node (lf 88520954912905) (lf 16845889723) (lf 121510666338460) (lf 3277149))) (node (node (node (lf 1105927) (lf 92369446043676) (lf 1105927) (lf 1105927)) (lf 88521357631641) (lf 8412670172895966150788) (lf 68726792429645)) (node (node (lf 9961593105863934074886) (lf 117659824472116) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8560081976655523119240) (lf 7315497029) (lf 3449251)) (node (node (lf 99516071190661) (lf 15301640288) (lf 99516071190661) (lf 99516071190661)) (lf 11879653521) (lf 990910679573102740) (lf 3178813)) (node (lf 50029859676187) (lf 68723570810925) (lf 14966972575) (lf 3539301))) (node (node (node (lf 13356032135) (lf 92369580261406) (lf 13356032135) (lf 13356032135)) (lf 55528894275589) (lf 127008023044231) (lf 16040911023)) (node (node (lf 44532435656713) (lf 876608) (lf 44532435656713) (lf 44532435656713)) (lf 128655344124076) (lf 6376005711) (lf 3195157)) (node (node (lf 10256777027746147745798) (lf 1925240) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 103916265447589) (lf 119311307448473) (lf 3293509)) (node (lf 85837127663781805736280084) (lf 1432179870104141854) (lf 1603340847951945796) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 116557896908816) (lf 1106053) (lf 1106053)) (lf 52231030431767) (lf 581699) (lf 66527500755045)) (node (node (lf 84122371432581) (lf 13422362659) (lf 84122371432581) (lf 84122371432581)) (lf 56627600613383) (lf 8560262142083443769540) (lf 843863)) (node (node (lf 14161240211) (lf 983107) (lf 14161240211) (lf 14161240211)) (lf 3288719399) (lf 12396644407632502292496) (lf 3522847)) (node (lf 18143619751945) (lf 12416622745) (lf 53332555767885) (lf 3342673))) (node (node (node (lf 4630814725) (lf 109961363914776) (lf 4630814725) (lf 4630814725)) (lf 53328528793617) (lf 117111747322053) (lf 15638241481)) (node (node (lf 95117487743109) (lf 11275075624) (lf 95117487743109) (lf 95117487743109)) (lf 10920688686960707141640) (lf 1695939) (lf 137454927200446)) (node (node (lf 46732801122309) (lf 126458065109076) (lf 46732801122309) (lf 46732801122309)) (lf 35737416622097) (lf 1744981) (lf 3260715)) (node (lf 119309428007061) (lf 1548349) (lf 53332690034775) (lf 3293535))) (node (node (node (lf 2617368583) (lf 13087506460) (lf 2617368583) (lf 2617368583)) (lf 88521290514584) (lf 47833655336967) (lf 15906676941)) (node (node (lf 96217938927759) (lf 12080472116) (lf 96217938927759) (lf 96217938927759)) (lf 385069) (lf 14027432133) (lf 3358983)) (node (node (lf 117108525670533) (lf 983136) (lf 117108525670533) (lf 117108525670533)) (lf 12148170899) (lf 122610110881991) (lf 3211583)) (node (lf 87421711769747) (lf 95509714816837451367415836) (lf 53332555735073) (lf 3244397))) (node (node (node (lf 22541666164743) (lf 13087522846) (lf 22541666164743) (lf 22541666164743)) (lf 99517413531813) (lf 1646665) (lf 1958097)) (node (node (lf 6493974569610265067656) (lf 13422362691) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288702989) (lf 14966989007) (lf 3162391)) (node (lf 118207768879251) (lf 846777897163571348) (lf 1794139) (lf 3408201)) (node (lf 103914654638235) (lf 12819325087) (lf 1062977070778040516) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 126453501706256) (lf 1597575) (lf 1597575)) (lf 8191075032088930599054) (lf 1859779) (lf 66527500754985)) (node (node (lf 110511187370117) (lf 15301640227) (lf 110511187370117) (lf 110511187370117)) (lf 11342766215) (lf 8560262142083443769480) (lf 2056379)) (node (node (lf 29138736029715) (lf 116561655005256) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 14027432137) (lf 3211559)) (node (lf 1261025489527685128) (lf 1531963) (lf 53332555702301) (lf 3473749))) (node (node (node (lf 11074084997) (lf 125354526933016) (lf 11074084997) (lf 11074084997)) (lf 53328528777241) (lf 117111478853765) (lf 1049465172316979368)) (node (node (lf 112711552868493) (lf 15771959336) (lf 112711552868493) (lf 112711552868493)) (lf 10920940892388331913224) (lf 1925339) (lf 3227907)) (node (node (lf 99516071190675) (lf 14228095060) (lf 99516071190675) (lf 99516071190675)) (lf 11215841098488869093392) (lf 186922681532436) (lf 3211569)) (node (lf 7969714099905612644488) (lf 68723570860085) (lf 53332689936415) (lf 3440993))) (node (node (node (lf 9597689991) (lf 10469769244) (lf 9597689991) (lf 9597689991)) (lf 319523) (lf 118211393167559) (lf 1067481769849749676)) (node (node (lf 113810124955783) (lf 548928) (lf 113810124955783) (lf 113810124955783)) (lf 483375) (lf 15906480325) (lf 3244301)) (node (node (lf 1237015) (lf 15772450916) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 999917878962176198) (lf 3440961)) (node (lf 120409073885339) (lf 103916332548252) (lf 1585320401457250336) (lf 3285391))) (node (node (node (lf 22541666164741) (lf 10603986974) (lf 22541666164741) (lf 22541666164741)) (lf 125906229469349) (lf 57729796874249) (lf 1908913)) (node (node (lf 7674638256168252850312) (lf 14362001475) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315365933) (lf 16040714439) (lf 3375385)) (node (lf 118207768879239) (lf 12416606359) (lf 14967087323) (lf 3539273)) (node (lf 121506572230797) (lf 12819226783) (lf 1062977070777794724) (lf 3506557)))) (node (node (node (node (lf 872488965) (lf 85772107743256) (lf 872488965) (lf 872488965)) (lf 1318945) (lf 55531042054213) (lf 57731139051561)) (node (node (lf 110512261177481) (lf 1015843) (lf 110512261177481) (lf 110512261177481)) (lf 15503581351) (lf 745549) (lf 208915598770236)) (node (node (lf 15944596496389) (lf 126457259802696) (lf 15944596496389) (lf 15944596496389)) (lf 11745419407) (lf 941365585509941392) (lf 3408169)) (node (lf 119307280507029) (lf 12819341499) (lf 105181121517887267174711324) (lf 3408215))) (node (node (node (lf 11074183301) (lf 10201530392) (lf 11074183301) (lf 11074183301)) (lf 35736342700049) (lf 125907840311429) (lf 1958123)) (node (node (lf 918828892453707908) (lf 12080144436) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716168335497) (lf 6241787981) (lf 3318163)) (node (node (lf 117110136283283) (lf 14362173526) (lf 117110136283283) (lf 117110136283283)) (lf 11879702673) (lf 990910679573217476) (lf 3391797)) (node (lf 7969822190145161560200) (lf 68723839311925) (lf 14967070879) (lf 3539297))) (node (node (node (lf 11208351879) (lf 15771861020) (lf 11208351879) (lf 11208351879)) (lf 29139809902597) (lf 118210990497927) (lf 16040911023)) (node (node (lf 1187857) (lf 14362001472) (lf 1187857) (lf 1187857)) (lf 1532077) (lf 15906480269) (lf 3326223)) (node (node (lf 47830836387863) (lf 15772467302) (lf 47830836387863) (lf 47830836387863)) (lf 169328347742228) (lf 999917328870719638) (lf 3547567)) (node (lf 981886983818403986) (lf 35738356244511) (lf 1876069) (lf 3375481))) (node (node (node (lf 40134926016521) (lf 15771877406) (lf 40134926016521) (lf 40134926016521)) (lf 125905692565637) (lf 12101532530700077023240) (lf 2056403)) (node (node (lf 1812111379) (lf 15301640259) (lf 1812111379) (lf 1812111379)) (lf 12684992677) (lf 8781650092566125265038) (lf 3490073)) (node (lf 14429642899) (lf 12013854871) (lf 16846151899) (lf 3260747)) (node (lf 8117414157133615939732) (lf 11806208975238779502624) (lf 128108608413863) (lf 85771570872336))))) (node (node (node (node (node (lf 548869) (lf 9664225296) (lf 548869) (lf 548869)) (lf 52228882915351) (lf 1441187618913386528) (lf 1071984270166769830)) (node (node (lf 92919001325703) (lf 524323) (lf 92919001325703) (lf 92919001325703)) (lf 1026919682631049348) (lf 119311039013063) (lf 137454121795762)) (node (node (lf 10403111059) (lf 1925187) (lf 10403111059) (lf 10403111059)) (lf 15906218125) (lf 53331750395921) (lf 3490077)) (node (lf 7895918115861830975622) (lf 104465954029718) (lf 68725987057755) (lf 3244369))) (node (node (node (lf 4630618117) (lf 10201071640) (lf 4630618117) (lf 4630618117)) (lf 35736342749209) (lf 97926090784102505085681668) (lf 15638257865)) (node (node (lf 9887797121270329483268) (lf 109962437656616) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26940786647049) (lf 1679555) (lf 1958079)) (node (node (lf 46732801155093) (lf 117661971955796) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715618958) (lf 14430134419) (lf 3162411)) (node (lf 101715631349909) (lf 12550824091) (lf 121510666272924) (lf 3293533))) (node (node (node (lf 1543577607) (lf 98966515908636) (lf 1543577607) (lf 1543577607)) (lf 88521357631633) (lf 1630279) (lf 68726792429613)) (node (node (lf 87420906365063) (lf 12080382004) (lf 87420906365063) (lf 87420906365063)) (lf 8560118005452542083208) (lf 5167947789) (lf 3457285)) (node (node (lf 117108257235077) (lf 15435874400) (lf 117108257235077) (lf 117108257235077)) (lf 797232803100295312) (lf 1761367) (lf 3195197)) (node (lf 10404224882845128286226) (lf 68723570810909) (lf 1004422578034032798) (lf 3359079))) (node (node (node (lf 7305658333200028598407) (lf 98966650126366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88253503491431971867082756) (lf 7896134315035445444742) (lf 16040714415)) (node (node (lf 44533509398537) (lf 1925184) (lf 44533509398537) (lf 44533509398537)) (lf 1417261) (lf 5436465167) (lf 3277077)) (node (node (lf 10256777031044682629126) (lf 1015915) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103916265447573) (lf 119311374647496) (lf 3342661)) (node (lf 85837127663781805736280076) (lf 1432179320012783646) (lf 1603340847951945764) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 117657408552976) (lf 1204357) (lf 1204357)) (lf 86441664234464075638292494) (lf 1614019) (lf 57731273498697)) (node (node (lf 92918464454789) (lf 14227767331) (lf 92918464454789) (lf 92918464454789)) (lf 10847144907794593103878) (lf 7969930299079227113608) (lf 205616728293462)) (node (node (lf 7748434236364146507923) (lf 1597560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 14027448521) (lf 3178789)) (node (lf 10330320810210796666888) (lf 12416524441) (lf 68725987057749) (lf 3375445))) (node (node (node (lf 78582687194285503361908741) (lf 116558433779736) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 53330676293663) (lf 125907840344261) (lf 15638241449)) (node (node (lf 112709673787525) (lf 125355600674856) (lf 112709673787525) (lf 112709673787525)) (lf 10920940892388331929636) (lf 1794255) (lf 3162371)) (node (node (lf 83417800140907063963435012) (lf 14227955796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416605737) (lf 51132995510293) (lf 3309867)) (node (lf 119309428072601) (lf 35738222026805) (lf 53332690034719) (lf 3318163))) (node (node (node (lf 2617434119) (lf 109961632350236) (lf 2617434119) (lf 2617434119)) (lf 88521290514576) (lf 56629748359175) (lf 15906676909)) (node (node (lf 113810124972175) (lf 15772057652) (lf 113810124972175) (lf 113810124972175)) (lf 483373) (lf 14832771277) (lf 3383707)) (node (node (lf 117110136348821) (lf 1015904) (lf 117110136348821) (lf 117110136348821)) (lf 1532083) (lf 122610110881943) (lf 3277119)) (node (lf 102815008792731) (lf 103916399665309) (lf 1585320401457348688) (lf 3309933))) (node (node (node (lf 40133852209159) (lf 109961766567966) (lf 40133852209159) (lf 40133852209159)) (lf 95119098552453) (lf 44535120453641) (lf 1958065)) (node (node (lf 7674566190327676371080) (lf 13423370312) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315267629) (lf 16040730831) (lf 3227927)) (node (lf 10671562903) (lf 828761849185206420) (lf 6376104027) (lf 3424585)) (node (lf 86322065875085) (lf 12819226783) (lf 1062977070778040484) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 15771762704) (lf 1597587) (lf 1597587)) (lf 8191210140627843104918) (lf 1613893) (lf 57731273269289)) (node (node (lf 110512261111941) (lf 15435874339) (lf 110512261111941) (lf 110512261111941)) (lf 15503532199) (lf 8560262142083443753096) (lf 16846119099)) (node (node (lf 46730922074131) (lf 117661166649416) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 114912724066449) (lf 3227943)) (node (lf 1261025489527668744) (lf 4228358203) (lf 68725987057693) (lf 3490133))) (node (node (node (lf 13221568645) (lf 126454038577176) (lf 13221568645) (lf 13221568645)) (lf 35736342732817) (lf 125907571875973) (lf 893035)) (node (node (lf 112711552835717) (lf 11275272232) (lf 112711552835717) (lf 112711552835717)) (lf 101716168335525) (lf 1053962173398220994) (lf 3252619)) (node (node (lf 117108257235091) (lf 14362083414) (lf 117108257235091) (lf 117108257235091)) (lf 11215908654132681342992) (lf 1531274456545656852) (lf 3260721)) (node (lf 7969822190145161576596) (lf 68723570860061) (lf 12913148743045081579550) (lf 3473761))) (node (node (node (lf 10134560903) (lf 125354795368476) (lf 10134560903) (lf 10134560903)) (lf 1351717) (lf 127007486189767) (lf 1648378493627121710)) (node (node (lf 113811198828687) (lf 1597504) (lf 113811198828687) (lf 113811198828687)) (lf 876591) (lf 13758931085) (lf 3260685)) (node (node (lf 17044108140563) (lf 15301804132) (lf 17044108140563) (lf 17044108140563)) (lf 33538661720085) (lf 999917878962176150) (lf 3473729)) (node (lf 102815008776339) (lf 103916332482716) (lf 1585320401323032608) (lf 3482023))) (node (node (node (lf 40133852209157) (lf 125354929586206) (lf 40133852209157) (lf 40133852209157)) (lf 125905424130181) (lf 12101532530700077023300) (lf 1712305)) (node (node (lf 7674638256168252833928) (lf 14362894422) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686309) (lf 13893165199) (lf 3408153)) (node (lf 14429659287) (lf 12819308711) (lf 14832853203) (lf 3162443)) (node (lf 121508719763613) (lf 35738356260913) (lf 1892455) (lf 3539325)))) (node (node (node (node (lf 1409359877) (lf 86871619387416) (lf 1409359877) (lf 1409359877)) (lf 18144022470673) (lf 46734143692805) (lf 66527500509225)) (node (node (lf 110512261243017) (lf 98967321215016) (lf 110512261243017) (lf 110512261243017)) (lf 15503515783) (lf 745551) (lf 208915598639164)) (node (node (lf 29139004497941) (lf 13422649416) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 14430150867) (lf 3424553)) (node (lf 88520954929289) (lf 12685107355) (lf 121510733455517) (lf 3539287))) (node (node (node (lf 13221666949) (lf 10201563160) (lf 13221666949) (lf 13221666949)) (lf 53328528744465) (lf 125908377182341) (lf 1925347)) (node (node (lf 1171471) (lf 13087703092) (lf 1171471) (lf 1171471)) (lf 101716168319113) (lf 7315529805) (lf 3326211)) (node (node (lf 86321931657349) (lf 15772336214) (lf 86321931657349) (lf 86321931657349)) (lf 97318390276241) (lf 990910679573217428) (lf 3424565)) (node (lf 1269787) (lf 35738221912093) (lf 14967038159) (lf 3391845))) (node (node (node (lf 13355835527) (lf 10469965852) (lf 13355835527) (lf 13355835527)) (lf 55528894308389) (lf 127007083520135) (lf 1958095)) (node (node (lf 26939175837705) (lf 786496) (lf 26939175837705) (lf 26939175837705)) (lf 1925293) (lf 8707854109071898083468) (lf 3457297)) (node (node (lf 47830433718279) (lf 15436021862) (lf 47830433718279) (lf 47830433718279)) (lf 1387141674136010772) (lf 119311441764553) (lf 3178821)) (node (lf 981886983952621714) (lf 35738356146207) (lf 59930430971973) (lf 3408249))) (node (node (node (lf 40134926082057) (lf 10604183582) (lf 40134926082057) (lf 40134926082057)) (lf 125906229436549) (lf 12101532530700077006856) (lf 2056371)) (node (node (lf 1812127763) (lf 15302418532) (lf 1812127763) (lf 1812127763)) (lf 11611185293) (lf 1712209) (lf 3522841)) (node (lf 10671546503) (lf 12819161239) (lf 14698569883) (lf 3293515)) (node (lf 8117414155484147122316) (lf 1441187619047702576) (lf 131407143297191) (lf 86871082516496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25b637c87e30f69 0xd241c1496f8ba2 0xbf417f81f892e3 0x1efe3f887be92e7) (w 0x1bd4367879b0a95 0x16cc2a546cf832a 0x25de093835a92eb 0x1e6a4bcc5bf0aa9)) (q (w 0x1fc43f7497b8ff2 0x1a6c4bfc7b312fb 0x260632285930ba2 0x77a4c1c6830c05) (w 0x26160fd8201073e 0x7e24c3c1710aad 0x15024c4c1cd0272 0x25d24c5c151086a))) (q (q (w 0x1f5438c497582ba 0x248c2b289328e33 0x1c124c7c83d131b 0x1d4a382c73f0fc6) (w 0x1fb43bc49918fe2 0x1ec63fc87b09327 0x155a39fc7e30e7d 0x219c461851f0b86)) (q (w 0x11740334995918a 0x26661f98386932f 0x1e424cdc3f30705 0x267e3d9899d8fe2) (w 0x22824d0c6310bd9 0x1e6a4d1c827071e 0xa5c302479b8f62 0x1ee63dd87b88f63)))) (q (q (q (w 0x264439e49a58eb2 0x26a622d8558934f 0x156a4d5c7e30f25 0x26be2e189ad88ba) (w 0x21424d8c60d1289 0x15124d9c8470292 0x91410a49b5885a 0x1af635e86f2936f)) (q (w 0x1dfa364c6c90e0d 0xb64251872f0f5e 0x18f433082e48de7 0x26e614a83848e0f) (w 0xdca4ddc45d0031 0x1b0439849bd84da 0x147c29f473185b2 0x27061a88382937f))) (q (q (w 0x261a4e1c3db0809 0x1f6c37749878b86 0x5040a188c28ddf 0xd241b649b39366) (w 0xe341c7889e938b 0x124c2668494938f 0x272e17b82e49393 0x624e6c7f10e79)) (q (w 0xe3c459490f921e 0x27463dd8740939f 0x274e49185631281 0x10b42d0813b0a89) (w 0x275e1a8801893ab 0xe1a4ecc2970c0d 0xfac17249db8522 0x277e4d3840693bb))))) (q (q (q (q (w 0x26ea3cbc7bb0f2d 0x1f8c3f049bb8822 0x1f7a4f1c75513c3 0x1fe43e349e5933a) (w 0x279e34283848f8f 0xb22397c72f05b1 0xe124f4c62b0532 0x275e14b845f13ae)) (q (w 0x27ae29481d30b01 0x7a2436c86d0031 0x1cfc3f949ed8b2e 0x27be34f835b0e7f) (w 0x27c608f8597078e 0x1a7a4f9c7e30fe5 0x165c34f49f58e7e 0x27e62bc868693ef))) (q (q (w 0x6d24fdc5a11369 0x190c33c49fd8136 0x26464c887ee93ff 0x1cfc1ac4a018802) (w 0x281609f81bc9407 0x1d52503c3331019 0x1c9a504c71f0fc6 0x10cc2f84a0b8fd6)) (q (w 0xb6450586d0941b 0x1a5c3434a0b814e 0x284628a8496941f 0x27d41ac4a13885a) (w 0x285e1e38597142b 0xaba50cc22f103d 0x1f8c3b74a1b84ae 0x11f450ec7b50edf)))) (q (q (q (w 0x1ad2510c5d5143f 0x2c3958a238fb6 0x1c7e3f1871e944b 0x1dea513c5830a85) (w 0x288e251800b1446 0x1a7a514c6430d39 0x1a7a3f7c6c30fde 0x28b62eb8a2b92fe)) (q (w 0xdba517c7db0ef5 0x267c2984a318692 0x1afe36086be933f 0x14c2360c34d021d) (w 0x1a1a519c6c30f22 0x97c1574a35869e 0x28e612b835c946f 0x14c24bfc97f0bad))) (q (q (w 0x1fcc362c6c50f26 0x26942004793883a 0x107446c4a3b8ba2 0x19342f64a3d91c2) (w 0x2806500869e947f 0xd6c4d3c9a70801 0x28ae51585d09483 0x1a541724a43877a)) (q (w 0x291e4c8869c948b 0x1bfa3b9c7bb0ee5 0x5540ca46ff8d96 0x292e20e85309493) (w 0x25da526c9ab0fe5 0x14ca527c3bd13ea 0x294e3fa8a518f2e 0x163c1de8a558d3e)))))) (q (q (q (q (q (w 0x1ad40054a57824e 0xef44f746b58d6e 0x294652887408d6f 0x11ea4b7c96f032d) (w 0x73c10b4a598c3a 0x29761d6869e94b7 0x283a52fc0790329 0x1fc52c4a0f8a4a)) (q (w 0x230420e88c894b3 0x27fe27f89fe94c3 0x1a6a531c58f0a61 0xd241b54a65898a) (w 0x29a6284880294cf 0xb92392c6cb0e49 0x73c17242938526 0x1b2e365874294d7))) (q (q (w 0x299a512ca2505b1 0x28742eb4a6d84f6 0x29c620b85f094df 0x29ce4508a4f113d) (w 0x1a6a395c72b05b1 0x1dec2514a5394a6 0xf441e782e48ef7 0x29de473884914eb)) (q (w 0x1a4c2de81d10b01 0x1cf43f886f694f3 0x29f601a80a494f7 0x1dc253fc2fd06d9) (w 0x2a0637d87718fae 0x2002541c0b10611 0x175a542c07f00f6 0x2a260cb8a8792da)))) (q (q (q (w 0x2a2e12082351091 0x2a546c99d0ded 0x14ca357c6b10d5e 0x1c82358c6c30f22) (w 0x1e4637d87218fae 0x152a547c2350ba1 0x19045224a9182aa 0x2a4e5468532948b)) (q (w 0x2a5634985bd0d59 0x1be254bc7ef0ea5 0x1f8e3aa86f98fc6 0x64254cc34f0755) (w 0x10fc2f84a9b8222 0x101c3f18194953b 0x1fc0ca4a9f80fe 0xc141d083d69543))) (q (q (w 0x2a961f986ac9547 0xac2553c123032d 0x7f2554c25f0c3a 0x2c40794aab839a) (w 0x1b0c39e835a955b 0x1bf44e8835a8d87 0x152c3cd85d48e7b 0x2a06540819493a3)) (q (w 0x3ca557c1150321 0x10fc2a24ab18686 0x2ad612b83589567 0x1a1a55bc07f1551) (w 0x43a55cc52306a2 0x2af609d8abb839a 0x228255fc3ed0d59 0x1d041ad4ac1852e))))) (q (q (q (q (w 0x2b164d285d69587 0x27ba563c08d01dd 0x14ca564c3c70256 0x269c1ac4acb8222) (w 0x2b3628f8556934f 0xe9e1d483a70d0d 0x16dc25189930f55 0x264e18e80ec8753)) (q (w 0xf4a563c0ab158d 0xfac356439f873e 0x1a5455f43d38d2a 0x36618e80d8957f) (w 0xf62567c333080d 0x15021eac3d505ba 0x8cc20343d98a3e 0x166c5644ad18786))) (q (q (w 0x1d743a1835c9593 0x29562cd8a548e87 0xaca569c31d01b5 0x166c2994ad580fe) (w 0x2b6606680f495af 0x2b6e0e181c50de5 0x61a546ca8d031d 0x80256ec00f001a)) (q (w 0x19941724adf8162 0x1f064f987c095c3 0x149c2ac4ae38d3a 0x107429a4ae582fa) (w 0x2ba60be890e95cf 0x1e143b0c7ed0ec1 0x18c032838495d7 0x2bbe2ec860295db)))) (q (q (q (w 0xe0c578c31b0541 0x2bc2579c68513ce 0x15641c2838315da 0xd41b74af182ee) (w 0xd7a57ac145037a 0x1f042f3435f878e 0x2bde323825b0d42 0x29a57cc1c503c9)) (q (w 0x5cc1504027804e 0x2bee1c08383062a 0x1a82502c0951409 0x1f5c3e146a18f82) (w 0x1f0e06683268f83 0x1f8634f89f30fc1 0x24724f9c1cf0755 0x272a57ec61f0c2a))) (q (q (w 0x16c3024317862e 0x2bfe06982189397 0x1a6a580c1490a81 0xdaa526c531149a) (w 0x147c5804b038d06 0x1afe35f800a9603 0x2c162ec86210c09 0x862583c29f0709)) (q (w 0x31c07a4b09819a 0x27761f889dc9617 0xdba170c2e107ad 0xc6c1c24b0d84fe) (w 0x125218dc34912e2 0x29fc1b74b0f88be 0x2c461d0868694ff 0x8623adc75d0eb5))))))) (q (q (q (q (q (q (w 0x27744b84b13863a 0x2a365468538962b 0x2c5e02c805d01d9 0x17b258cc0610701) (w 0x2b5a58dc64d085e 0x17643004ad78256 0x81610281e4963b 0x1c3258fc0370a81)) (q (w 0x278c202470d8eba 0x25841e188589643 0x128c51787629647 0x5bc4cd4a2f8852) (w 0x19ec2f94b258692 0x249420e8958964f 0xe417f82829653 0x2b4e02e8ad29657))) (q (q (w 0x11aa06cc05d01b1 0x1044234446b8822 0x176e20a85da88d3 0x14aa233c41108cd) (w 0x103c222452b8826 0x11062078440888b 0x1952221c40f0885 0xe3459246558c76)) (q (w 0x2c062b08b00964b 0x1922325c6370c95 0x95414746498c6e 0x10ae205842a851f) (w 0x1142214c40b0851 0x10342294451881a 0x99e129826688a7 0x109a31cc6390cad)))) (q (q (q (w 0x94c13444278816 0x9ae129826a84d3 0x27a232bc181135d 0x92c56349af8116) (w 0x275e20889d693d3 0x2a35dc6bb0015 0x1ae400546b38d66 0xbe363802e8017)) (q (w 0xb62029c6cd00a5 0x1ca416c46b98e4e 0xb6639682d88d8f 0x128a366c7770945) (w 0x1df425147278ef2 0x1cb63bf84a28e53 0x15ca251c7810945 0x1f6434745738f42))) (q (q (w 0x14e3fc80528d1f 0x1b7a2b9c7f10ae5 0x1f5c01746df8fae 0x1bf63dd86fc805f) (w 0x1b82384c75d0e11 0x1fac3a546e18eba 0x1bb63f586ec8e97 0x1ea23aec7eb0ed1)) (q (w 0x1fac3e947698fd6 0x1ae63f586b88eef 0x1a3a366c7eb0d99 0x1fb4369468f8fd6) (w 0x1b963f686e48da7 0x1f2a3a3c7ed0e8d 0x1fb435947798fda 0x1b1e3f686c68d67))))) (q (q (q (q (w 0x1c42393c7ed0e4d 0x1f6c38b47118fb6 0x1d8e3ed87628e2f 0x1b5a3b5c7db0ed5) (w 0x1f5439b46d78faa 0x1df63ea87888e6f 0xb62005c7d50015 0x1f5439442d98faa)) (q (w 0x1b663d786d88e53 0x1c0a374c7af0dd1 0x1ebc3b247038f5e 0x1dfe3d7878a8ecb) (w 0x1eb23c0c7af0f4d 0x1ebc35d47898f5e 0x1cb63d7872c8d77 0x1c4a36ec7510db9))) (q (q (w 0x1d4438d47138ea2 0x1bae3a886ea8e37 0x1cea36dc7510db5 0x242c00c473b8ea2) (w 0x12b625680188ea3 0x62209c4130031 0x222c00c440f881e 0x1e8648480188f17)) (q (w 0x62204c4090031 0x105400c44118822 0x129e2538018882b 0x62259c4b30031) (w 0x23fc00c47a7914a 0x1eb647780188f53 0x623d7c8f30031 0x244c00c47bb91ae)))) (q (q (q (w 0x1f4e47b80188f97 0x623eac9030031 0x23ec00c47d79056 0x1f6e45f80188fb3) (w 0x623f5c8090031 0x5c25b4019909a 0x4600884b6802f 0xd7200ac015096d)) (q (w 0x97c1ac44b784be 0xeec1de88608fdb 0x187c30d891a8fe3 0x18b421984968ff3) (w 0x20ae4e687ec9013 0x4400a8017121d 0x1efc2f3484d92ca 0x5cc0b5840e9117))) (q (q (w 0x5cc0b5890e914b 0xb1c17b8286917f 0xa1e14c862b135e 0x1a5453f83d706d9) (w 0x27741c148d78cfe 0x23ce4f1840091df 0x18dc17784c50de5 0xdba47bc5e70bd2)) (q (w 0x21ba47dc34904e6 0x245247fc8770c32 0x211a481c92b0c32 0x2322484c3bd0786) (w 0x2492485c8c10c32 0xc5a489c9590c32 0xb24163838107d6 0xa5c32c86291306)))))) (q (q (q (q (q (w 0x19643148982935f 0x2cb620b85e4958f 0x1964597c2970c05 0x2cce31785d91663) (w 0x150a4efc9df06b1 0x2c5c1c24b35882e 0x2cac1004b37830a 0x14e259dc3731673)) (q (w 0x29bc23f4b3d8242 0x2a4e549819694df 0xa2e145828d1449 0x2cfe12b8289055d) (w 0x2cac15a806901ed 0x65a5a0c2a304ae 0x16bc2e84b43823a 0x27ce1a589f2968b))) (q (q (w 0x2d1e12a8253055d 0x2d26293817b021d 0x2d2e09c81cd069a 0x1bc25a6c0ab0f52) (w 0x2d3e0b386f18016 0x49408b8b51809e 0x1bfc0cb81950566 0x14ca5a9c725168e)) (q (w 0x1afa5aac5910242 0x2d4c092811702b6 0x2d5e37f8197032a 0x2d6634887210fc9) (w 0x14c25adc89b168e 0xb541f24b5d8b0a 0x16145a243e387c6 0x2d7e0ab819087cb)))) (q (q (q (w 0x1ac43d94b61822e 0x16e44264b638ba2 0x2d9e12b837096cb 0x2dae1a48b698222) (w 0x102c47e85350bd2 0xf3416c874896db 0x65c5b482b496df 0x1b9a5b8c71f0df2)) (q (w 0x6042074b738016 0xa0a5bac34d0aae 0x2dd41b88b4105ee 0x160c21a85d10b56) (w 0x147c151853f0a82 0x1f9c3dc87e90e4a 0x135c05e4b418abe 0x117409e840e96eb))) (q (q (w 0x44c08e8b5096ef 0x1bfc0cb81950566 0x9842134b518e4a 0x78a5bcc5e50bce) (w 0xbd45b74b7b8226 0x2dfe22a897896fb 0x1aea5c0c1510a7d 0x5c3dd4b838226)) (q (w 0x3da5c2c011002a 0x107423f4b878156 0x24407b4b8980fe 0x2145854b8b8156) (w 0x21406389969617 0x145c05780f6932f 0x149420980910022 0x156c2ae856b0a4e))))) (q (q (q (q (w 0x33c18e82a10bfe 0xe2410c86ad018e 0x2e360c185c307e6 0x1d40928425005d) (w 0x56c0ca402f84c2 0x179c44a4b8f80da 0x60c4344b9184a6 0x289e0888a269727)) (q (w 0x2e56427845b10b1 0x64420781551359 0x14f4088813d02a2 0x6044d64b978a7e) (w 0x2e6e2c785d69733 0x2e7631b869d12cd 0x80413c84d90611 0x2d3417280110296))) (q (q (w 0x3340e881cf0f52 0x86410b80c7019e 0xc225a6cb4b12aa 0x1a244b04b9f84f2) (w 0x110a5d1c45b1743 0x8042a184d70076 0x157c29f4ba5829e 0x23645d4c14f174f)) (q (w 0x109a5d5c51f1092 0x2eb615a85eb00ea 0x1a7a5d7c5c10ab5 0x2c2c48743b7876e) (w 0x16844264bb19716 0x157c29f8b7f0b3e 0x243a5d9c14f0a3e 0x2ba25dac17b0302)))) (q (q (q (w 0x102c2984ae9830a 0x2e2c58587ca976f 0x220440d8b4b0a36 0xb5c19b4b0b90c2) (w 0x56c5114bb985a2 0x2ef608881969777 0xdc25b3c34916cd 0x13c1584bbf8692)) (q (w 0x1c9437f806d032a 0x8a411f8b0a9783 0x2e32585c21d046a 0x60c123855d0cfa) (w 0xf944408ba30692 0x206c28587850e4e 0x2d5443088eb0666 0x175c2e885ab09ca))) (q (q (w 0x108c4b389691616 0xa8c0c4846d1466 0x14b43f387b90652 0x1a443ef899d176e) (w 0x267459485309617 0x1b343e4864a9653 0x1f7c5858b28971b 0x1d41584b0b8d22)) (q (w 0x2e3631b8b8c9653 0x1ae43994bc385de 0x17aa5e3c337178b 0x9044754bc98056) (w 0x2f3636687829797 0x1d845bc4bcf8a16 0x15525e8c50b0f0a 0xbbc3254bd388b6)))))))) (q (q (q (q (q (q (q (w 0x109c35f876697ab 0x155a5ebc40b0056 0x1f0a5ecc51f0abe 0x197414e887107de) (w 0x2034498892d05ca 0xac0cb47c397b2 0x10342058a5897b7 0xccc28488d897bb)) (q (w 0x1442f18a5897bf 0x16bc37681671782 0xbbc3258b8d0f92 0x3ec3f3877317ba) (w 0x1bfc03f8195032e 0x10843784be18fd2 0x1efc5e085eb02ce 0x1f9c3b98bdd0fbe))) (q (q (w 0x1fc0ca819701f6 0x1f2a378c7e90dfe 0x262c5f1c18502fa 0x2f9628f855f17b2) (w 0x19e25ddcbbb0751 0x17f43568a751546 0x1a244b08659053a 0xfcc12b8389177e)) (q (w 0x2eec2d788810de2 0x15742238a590842 0x2f8408880fb02aa 0x1fc2828197032a) (w 0xca41a48be5124a 0x1f9c3b987e90dfe 0x22744b384e509fe 0x16ac28f89691222)))) (q (q (q (w 0x175c2e889350d22 0x1f9c3dc8b0b1796 0x1cec25146f18d22 0x2e2c06387ba9547) (w 0xfcc5a582190a36 0x236443488050306 0x8a4120821d1516 0xca45c48b0b847e)) (q (w 0x16ac34887e70ee6 0x60c2ae4be18b96 0x21a4223851f17cf 0x2c2c03f847d11b6) (w 0xac25f4c2290482 0x18dc34d4beb84c2 0x172c5f08be897db 0x1a443f387730652))) (q (q (w 0x94c15845cb8b56 0x292c2854be184aa 0x1ce43bf869b0c8a 0x1a8a5f4c4e5066e) (w 0x2fc63238bef85d6 0x1d2420e877d0a15 0x1a7c5aa83cb0a62 0x1ee42eb84e512fa)) (q (w 0x1a443ef899d0fce 0x2fd62118a3297e7 0x26745f482d517e5 0x1ee42eb897d17e2) (w 0x1a443ef8bf50fce 0x2fce20e8a3297d3 0x1cbc20e877f0a15 0x2fb434f83b30a62))))) (q (q (q (q (w 0xecc34f4bf789ca 0x2fde5fb85d697f3 0x225c32c86270cf1 0x1ddc22886390bf2) (w 0x142c44687830eba 0x2e445f0864300fe 0xcac5fb82550012 0x1fa4392832917d2)) (q (w 0x1f743e387bf133a 0x139427f897d17e2 0x2fd43f387b90bae 0x2d3a004c6910fbe) (w 0xf9429885e31782 0xbc08b8bbb0d36 0x38c0cb819517c2 0x2edc5fa800900f2))) (q (q (w 0x1fa439286ff0fca 0x1f7c4be8bed133a 0x1f9c3dc85d709ca 0x40b340098d22) (w 0x3ec09885af005f 0x2f740cb81950e4e 0x1a6c322850b00fe 0xedc37286ed0efe)) (q (w 0x2f1c39a87330e72 0x1dcc3f486ff066e 0x1f7c4be8bf117da 0x1f9c3dc85d709ca) (w 0x2dac15844518d22 0x1fa439286ff032e 0x29c5bd83ca8bf3 0x1e1436987470d66)))) (q (q (q (w 0x1fc03a806d0a16 0x15c41d685f90797 0x1c241aa83a90d3e 0x1f7c4be8bed0fd2) (w 0x17e646a84e50d22 0x55c0ad82610d69 0x142c03f81950562 0x16bc366877b0f06)) (q (w 0x1fa439286ff0bf2 0x13943ef897d17da 0x1f9c3dc85d711aa 0x191434d45f98d22) (w 0xb5418685f88c73 0x18e45f8835508a2 0x1a443ef897d0b96 0x109c3b2873885ab))) (q (q (w 0x2f842f4833700fe 0xb54002825305a6 0x18e45f887e90e4a 0x1a443ef87bf12fa) (w 0xf0c017813085a7 0x1bcc07d85af0d3e 0x1fc5ee8197032a 0x1ba435e877f0a16)) (q (w 0x1dcc3f486ff0e5e 0x175c31c84e517da 0x25f45fc87e70f72 0x142a017c6910fbe) (w 0x1fc21382d595d6 0x141298be10bd2 0xd54169832b005e 0x13945f887e90e4a)))))) (q (q (q (q (q (w 0x1ee42e585d70c72 0x1f7c3df897d0fce 0x2dcc09840058d22 0x236c5ec8bde85a7) (w 0x1e40ca81550666 0x172c2eb8009000a 0x1fa437f83550b56 0x1a4437887e70f72)) (q (w 0xcde2e18868800b 0x114611482411616 0x1f7c4ce83291496 0x29dc5b345cb8d22) (w 0x86414480cd0562 0x170c1a481830712 0x21a4402814f07e6 0x2a2c228807f11b6))) (q (q (w 0x8a41208235043a 0x17442e58451847e 0x1f9c39287b9000a 0x1619486910fd2) (w 0x172e03a8125032d 0x1afa2fcc07517b5 0x9840cb819501f6 0x1bfc3f446bd854e)) (q (w 0x1b962e188808da7 0xac2376c4bb084d 0x9845e446f180fe 0x1abc35e8b288e73) (w 0x1af23a3c7c90fa2 0x127428546bd971e 0x13245c6475d893e 0x1dde47b85e7059e)))) (q (q (q (w 0x1f1e26184c90bd5 0x1f9608b81130b39 0x1dec39486b50f4a 0xd245c9838891ef) (w 0x2bae28f8ba694ef 0x2de4585c52f0bc9 0x2d9e2648bc29653 0x4c25b9c7310fa1)) (q (w 0x16da5bdc5850b12 0x4c40ad86e30ed2 0x12642c6859505a6 0x2eea24cc0fb0ade) (w 0x3ec2b78b670e72 0x2d9e2978bd68e73 0x84a5c6cbab11b5 0x1792109c30f0622))) (q (q (w 0x1b4c34843118992 0x1d8c3d1859c9723 0x14bc5b384270226 0x249457589348f47) (w 0x65c4b3873896cf 0x146c33c4739832a 0x258449286590c4e 0xca43218bab9036)) (q (w 0x2f0e22d86009777 0x2d9a5e3c6590c4e 0x4442c18bbb1616 0x2d9e1f988809617) (w 0x11f4585c6891615 0x142e4873909d2 0x1dcc3ef87bf0666 0x1bfc15381970fce))))) (q (q (q (q (w 0x23ac12086910fd2 0x1de45ea8b288e73 0x1d8628587850ec2 0x24d4594c51f0a85) (w 0x14452c84170a5e 0x1f9c3b98583169e 0x2eee07d81110d22 0x1b9c5bd89670945)) (q (w 0x2eec5c786bd0016 0x65c07d826106aa 0x1fa437f82a7032a 0xccc3b082410d22) (w 0xa9c0cb87df0f7e 0x90434887e90dfe 0x10041cc821096f7 0x2e3c35a872b07ba))) (q (q (w 0x2dec2808b0a8733 0xccc00287390baa 0x1f9c3dc87df0f7e 0x1fa437f82a7032e) (w 0x1ce647582410d22 0x1ce425e84990ba9 0xa9c1308195032e 0x1bfc120800506aa)) (q (w 0x1a443f387b90fd2 0x15bc3bb449991d6 0x1ce43b085d48e73 0x1efc3e387e70f72) (w 0x65403f81910fbe 0x1ce634887e90dfe 0x1f3c3a387810fc9 0x127c3d185eb17aa)))) (q (q (q (w 0x1fc03a82a50e72 0x1c9437f81950322 0x1efc3e387e91782 0xa3a152c6910fbe) (w 0x1acc38a849f8d12 0x1ce6158819701f6 0xca45d586430bcd 0x1bfc39c807f0d12)) (q (w 0x1efc3f48bc10e4a 0xcac15286910fbe 0x17a2152c2410666 0x126415287398bf2) (w 0x1fa437f8241000a 0x23ac34887df0f7e 0x11f2152c89d1222 0x18dc2f3449980fe))) (q (q (w 0x191c175869c8e8f 0x1d8628f8ba885d7 0x2f74478884b11da 0x147c0a78b348eef) (w 0x223c42185e90f03 0xca422847a384a6 0x163c34887e90e4a 0x3a42848b8c8fcb)) (q (w 0x2cd62c18b8c9617 0x1b3459a850108f9 0x1cdc0548b0b1772 0x1b9c028804b0dae) (w 0x3ec09882d30dc6 0xd543f28195032e 0x1b8437f85870b26 0x1f7c3df87a30fd2))))))) (q (q (q (q (q (q (w 0x1a443f387730eee 0xba42c1858f0b2e 0x1752025c261054e 0x29d2054c5b70a16) (w 0x248448e86d7853a 0x2142370c3d10f86 0x2efa39bc84f17b2 0xd241c487370dc2)) (q (w 0x21bc57588708f87 0x10041ed87c30b86 0x128435c83950766 0x1e8c2c385930152) (w 0x95c2c1858f0b2e 0x2ca449740a98ed2 0x296428084170d9a 0x1a243be80a908fa))) (q (q (w 0x1b8c373815b00a2 0x44407d813105a6 0xcac0ca819702aa 0x98402582410666) (w 0xca41aa82e9054e 0x1bfc3ad85870b26 0x1efc3d187b90fd2 0x1f9c3b987770fbe)) (q (w 0x160c2c785970d22 0x2a607d82d28097 0xe64250c4e70ba9 0x1afc5a784a30b6a) (w 0x91c40643998482 0x2cac1008b2910e2 0xd241c486e10f86 0x157c49646e18e6e)))) (q (q (q (w 0x19414f855b123a 0x1f96020840e8dcf 0xe2437387c30dc2 0x52c3d746e18692) (w 0xe2437386e1029e 0xe541d9840107b6 0x17aa370c3490e6e 0xf9c21384010d32)) (q (w 0x1b1c35c874d0ebe 0x1d8442044278e8e 0x1b823e1c86f10e2 0x1a24370c7c30b86) (w 0xe6407c8157084e 0x1d6c2c385930546 0x1ddc3dc870d0dfe 0x165c3d187e70ee6))) (q (q (w 0x1efc3a385830b1e 0x1fa41208bc10fbe 0x65a1ccc1550d22 0x2a41cc8b0b80fe) (w 0x1ddc37f83550e72 0x1efc3d187e70ee6 0x160c2c785970fbe 0x1a443f482411782)) (q (w 0x1f0c0c186e08733 0x165c3d18593084e 0x1002213c5830b1e 0x83a370c3b307ba) (w 0x16d42ea84e789ce 0x109a59ac6e10de6 0x3e407e8b350d12 0x64403f807505a6))))) (q (q (q (q (w 0xa8c1aa8399032a 0x1bfc3ad85870b26 0x1dcc3bb87b90e1a 0x163c2cb87a30fce) (w 0x1f7c3df87470b06 0x1a443f482411782 0xca4199832b065e 0xe6600282a50096)) (q (w 0x65c213c07f1719 0x1ce43d183550152 0x1e8c21381948f47 0x1bfc19484511782) (w 0x142423f44518e4a 0x12c1cc84508f47 0x1f9c3df87730eee 0x165c34887e90fbe))) (q (q (w 0x142c182a50b1e 0xd243538388800b 0x135414486350cf2 0x114c22182b10bee) (w 0x2a43b5801b0052 0x65c3bd815500a2 0x13fc2e68501032a 0x246c03f847f08f6)) (q (w 0x1dcc594855f082e 0x53c29f86ff0e4a 0x215c3f487e70a3e 0x161c2cb86911256) (w 0xa8c1aa858f0b26 0x23f444a89530652 0x1ea2025c583000a 0x262c29f845d027a)))) (q (q (q (w 0xa9628f855f0ab2 0x1fc0888ba71235 0xe6628f81950322 0x1b45e08b69032d) (w 0x12c4ac44518dfe 0x17e4215404b800a 0x111c03f850508f6 0x147c5ec855d1236)) (q (w 0x157c4c54b359256 0x6543d4807f1236 0x147c0aa818502fa 0x9ac5e086be96d3) (w 0x6540cb85f901f6 0x1d9c03f847b0e26 0x157459a891b088e 0x22541aa8b6917b2))) (q (q (w 0x24ac28f86ff11fa 0x2da601482b0966b 0x1fa419782411669 0x2cd634887e70ee6) (w 0x2f025bdc1170a65 0x1cac35d871104d6 0x2fe44ac4ba78e5e 0x254c1aa8b7b174e)) (q (w 0x1bfc2e588fd112a 0x2cd4197832b0482 0x1ee42e885d70b56 0x1f7c3f3899d12fa) (w 0x2cd612086910fd2 0x23825d4c2ef17dd 0x16002804b166a 0x2de2025c20d07cd)))))) (q (q (q (q (q (w 0x1d3402585d50a02 0x1bcc35c86c70ebe 0x1f9c3dc87df0f7e 0x10141cb8725168e) (w 0x1a443f4875b080e 0x53c22d856a8097 0x19f45df85570aba 0x2eae32c86ac966b)) (q (w 0xe2437382a1166a 0x1b9e2e187370692 0x1fc3e187378d12 0xc4c15782b304ae) (w 0x554025830b07be 0xeb439282a30312 0x1d6c20283db080e 0x2de2025c6910fd2))) (q (q (w 0x1f7c3df86b90ebe 0x95c39b4b358d22 0xc4c3e182af0306 0x1fc59a830b07be) (w 0xa8c0c4804b032a 0xeb43928b470dfe 0xf04202839707b6 0x1a443f4875b080e)) (q (w 0x1cde20b8b288097 0x24bc42d87810bc9 0x161c2cb86990096 0x1f7c3df85830b26) (w 0x1a443f4875b080e 0xabc5e0849e8097 0x1d3c363871904b6 0xf9c3928b470e9a)))) (q (q (q (w 0x1d6c2028407072e 0x1d9a24fc6910fd2 0x1c6e5d6828f0e36 0x2cd613080750569) (w 0x160c2cb87770095 0x12e34887e70ee6 0x1aec1e6811316bd 0x44e35c872f0e8a)) (q (w 0x1f1c344807f0e35 0x96c17a82af056a 0x1bfc24f8b8f0226 0xe5c5a387df0f7e) (w 0x2cd43ad8407080a 0x127e34887e90e4a 0x157c0888b0b123d 0x95c20b853d177e))) (q (q (w 0x24bc3a385e50a3e 0x2f94492471b8c6e 0x26a23e3c6e5126a 0x1f1a5afc51f0abe) (w 0xf7c18982b300fe 0x1fa43ad84050e4a 0x2dcc32547c78d22 0x126c3bb85e5077e)) (q (w 0x1c6c3e3849f0816 0x1bfc2c183550096 0x1f9c3b987df0f7e 0xe5c1d68725168e) (w 0x1fa43ad8407080a 0xbd42f3404b8d22 0x1f7c3df8b6f04b6 0x1fa43928397168e))))) (q (q (q (q (w 0x127e2c8858f0d22 0x1abc0c8815707cd 0x1d1429784510e96 0xb441e685e50692) (w 0x1bfc1aa849f0c6e 0xeb45a387df0f7e 0x1fa43928b35072e 0xb462c8858f0d22)) (q (w 0x2e8c28d86270921 0x105c492881b12c2 0x1e435781170a6a 0x1d14034807f00da) (w 0xf7c1e68b530d12 0xd545b682d1059a 0x2d1c3ef87bf133a 0x101c2028397075a))) (q (q (w 0x1fa43928b350eb6 0x12c2c8858f0d22 0x13c054404b800a 0x2d1c1598195032e) (w 0x2cd43bb8427059b 0x1f9c37f87250ee6 0xd542cb86910fd2 0x1bf40c842d18b06)) (q (w 0x14f45bb8558884f 0x147c2af898b0a7e 0x1f2a24fc8db11b2 0x2e440c8464b82a2) (w 0x1bec39082b28e97 0x2db63b987e68f8f 0x23aa5b9c69108fe 0xb46025800505a2)))) (q (q (q (w 0x1eba5bbc6590c0d 0xad25bccb4b018e 0x23aa5b5c19716d6 0x1efc2f44ba38b1e) (w 0x2ee615a8bad8e3a 0x12e168804b1745 0x236c03f878108fd 0x90411a8a8b171a)) (q (w 0x147c0a7854285a3 0x1f9c3b982d08f03 0x12c34885830b9a 0x173659c8bbe85a3) (w 0x12c168858f1795 0x20343b0880a8097 0x24d41e0802e85a3 0xe240c287e50f02))) (q (q (w 0x3e412b82af0512 0xd2408882d3177e 0x1f0c1ef820d0322 0xeb45a382d1048e) (w 0x1d6c20283db080e 0x1e403687b90ba2 0x1f9c3b98777059a 0x1fa43928b350dfe)) (q (w 0x2ce61aa8b8d0d22 0x14f409e8b99081d 0x157c28f898b0a7e 0x2ce44278851049a) (w 0x1ee42e885ab0312 0x86259cc6910fce 0x55410687c316f2 0x4440a7814b0322))))))))) (q (q (q (q (q (q (q (q (w 0x16ac1ed85cd05a2 0x157c28f8b9685a3 0x2ce4168884f10a2 0xeb416685ab00f2) (w 0x101459a87770ba2 0x1c943b987b9080e 0x1fa43f3875b0dfe 0xa8c1aa8b8d0d22)) (q (w 0x1a42168c04b000a 0x1f0e203877793c6 0x1fa437f87250599 0xeb43e188d50d22) (w 0x2ee412b8261177e 0xd540a78781082e 0x2ce659a82cc93c7 0x1a443f486ff0e4a))) (q (q (w 0x2de25c6c8f116f3 0x1fc5c689e31096 0xb46002835505a2 0xd244f1c1830711) (w 0x2efc12b82af0512 0x1d6c20283db0e4a 0xe24032855c96f3 0x10141ed87ad0692)) (q (w 0x5545ec8b8d8eb6 0x4440a8813d0322 0x1ee42e885ab16f2 0x1a443f487e70dfe) (w 0x16ec00a4b798a3e 0x11740c0855b0b82 0x14f409e842d081e 0x23642af898b0a7e)))) (q (q (q (w 0x2de628f8b7911ce 0x21bc5e083df0225 0x2efc2af825711da 0x1bfc28f83550a7e) (w 0x21b42af89ac8227 0x6440aa820d171a 0x44c0888151027a 0x2cd438d85d10b56)) (q (w 0x1efc3dc8405168e 0x1f9c3ad86ff0e4a 0xec41e187e90fbe 0x147c3e18691077e) (w 0x55424f411396f2 0x157c29f81110e96 0x44e28f811311b2 0x5541d8c5ab0ab5))) (q (q (w 0x1bfc3dc81910ba2 0x117434887e90fce 0x14fc088813d0f76 0x1f0c46c855f1316) (w 0x44e28f8113075a 0x236c3e183c31269 0x8345a841138226 0x6545a38bdd0ba2)) (q (w 0x1c943b987b9080a 0x1fa43f3875b0dfe 0x2daa24fc07f0d22 0x1a4238dc6ff0e4a) (w 0x79a4d6c71b0fd2 0x128c36a8571014e 0x140428486b50d7e 0x13c07d825b0a0a))))) (q (q (q (q (w 0xad415985d70ba2 0x1ee40ca8197166a 0x1f9c37f87250e12 0x1b5603f86910fd2) (w 0x1b525a8c8e71709 0x221c47289ad075a 0x44c03f849f11aa 0x44e025800505a2)) (q (w 0x1e1a168c4470ab9 0x14cc28581170d6a 0x1e1e5db806d00f2 0x1e1c4d6ca5d0e35) (w 0x1bfc2e5897d17ea 0x1a443ef899d0fd2 0x12ec5194a5d89ca 0xeb43e188ea96d7))) (q (q (w 0x1bfc2e587870e36 0x17442728a5d16d6 0x1f9c4ce87b90bae 0x1a445ad87e90fbe) (w 0x55422383b094bb 0x15ac0ca847b0ba2 0x107437f87730f72 0x1fa43f3846d00fe)) (q (w 0x140c4869114ba 0x44c1d8c52d0096 0x14c42f1869a8227 0x13942e58787056a) (w 0x1a4451987de96b7 0xeb43f04b79883a 0x23ac0a785cd0d22 0x9041518a8b11b6)))) (q (q (q (w 0x1f860258113043a 0x64c3dd8155132d 0x64e5a581110296 0x265a0c6c18d0a65) (w 0x80405587bb0306 0x178c35149979696 0x64c4cb83ad1466 0x63415a82b30512)) (q (w 0x1bfc392899d12fa 0x2f2c34887e90fbe 0x21a4545821d11b2 0x8fc12088050452) (w 0x1408987e116f2 0x60c37341138096 0x1b9c438418d90de 0x2efa0c6c18d17b2))) (q (q (w 0x6340aa81910222 0xc4c34482af04ae 0xf041ed86c70616 0x1f0c2028bf9075a) (w 0x1bfc3ad82a30312 0x16ac3f48725168e 0x2fb43f387b90ba2 0x63634887df12fa)) (q (w 0x91c0a783ad1681 0x201443488490d3e 0x140c688db11b2 0x18e4285878509fe) (w 0x174427287df12fa 0x1a443f387b90bae 0xf0c3e1418d8096 0xf242b883ca8327)))))) (q (q (q (q (q (w 0x64c46a869f0e4e 0x1c241aa818d076e 0x143f48725168e 0x1e4285878517da) (w 0x13943ef897d0c72 0x1f9c3dc85d70ba2 0x10120c6c04b0d22 0x235401783b787be)) (q (w 0x16bc5e886cd0c8e 0x1e42858783031a 0x1c945a3875b06aa 0x174427280050fd2) (w 0x1ee42eb863917da 0x1f7c3df897d0fce 0x59a0c6c04b0d22 0x2fe4189872b0dde))) (q (q (w 0x2fb45a3875b080a 0x3ec39282b3009e 0x59e37f8195032e 0x1f7c4be89ad0fd1) (w 0x1fc0c643c98d22 0x63602580050792 0xb5637684bb05a9 0x1d1c2f5831316f9)) (q (w 0x2d1c3ef87bf055e 0xf2e1cb87e90e4a 0x1da43be875d0b6d 0x96c1e687450e92) (w 0xf2e1cb84e50796 0x29c28586db0f19 0x126c28543cd8982 0x72c380877d0016)))) (q (q (q (w 0xf340f180ff0ae2 0x95c5df81110322 0xb541e583bf0bd2 0xe5c38d806d00f2) (w 0xd543e18405075a 0x1efc38486ff0eb6 0x1c9459a8b470fbe 0x175c2e884e50fd2)) (q (w 0x23ac34887e70f72 0x2efc12b85e88017 0x64403c811105aa 0x10141d6820d0e36) (w 0x1f7c3df875b0f86 0x1bfc2728725166a 0x2c47586910fd2 0x1ee42e885d7000a))) (q (q (w 0x63402586910fce 0x127c47286d48017 0x2f7438d82cd075a 0x12c1aa800b00fe) (w 0x2d1c3f387730dfe 0x1a443f48725166a 0x134c2d3400b800a 0x2de452e404b8a82)) (q (w 0x2e1d8800a831b 0x1a412b84d30085 0xacc15787bb16a2 0x33c2bd81f103ea) (w 0x86410b828900ba 0x2d2c0c183f314ee 0x8a410e833710d2 0x8fc12088051516))))) (q (q (q (q (w 0x1434887e90e4a 0x3ca005c00b0226 0xa92089c0cf0a26 0x2e9a0e5c39902aa) (w 0x1bfc2e58b6107be 0x2e2c0c087a883c7 0x7c61238b4b169a 0xcf4522866f0d59)) (q (w 0x1e440981f10686 0x16ac0f1887702ce 0x175c2e8885709fe 0xd542c781930782) (w 0xeb447e889512a6 0x1f9c3dc87df12fa 0x1d6c202839707b6 0x9043e186910fd2))) (q (q (w 0x1bfc0e5892b03c7 0x9044ac86910fd2 0x554144838883e3 0xb5600b841083eb) (w 0x262c5bf8555002a 0x147c2af859f0b42 0x64c0f188571256 0x160c2e885ab12aa)) (q (w 0x1f9c3dc824103e2 0x1fc48d89590d22 0x1fa43e183ad0e36 0x238400282410d22) (w 0x12fc34d40058016 0x2e3c5b08a228017 0x19220f1c5cb07ca 0x12520f8c72d0f9e)))) (q (q (q (w 0x16ac02b85d509fe 0x1554080840f0f6a 0x14f437c898b0a7e 0x147c0e5855f054a) (w 0x1ab41bf855c8397 0x2e3c5b08a24854b 0x1d6c37f86e10b96 0x1bca1cbc32f0656)) (q (w 0xf945fc800b09ca 0x1ef43fb85d70ba2 0x163c197832b072e 0x21dc2e182a4872f) (w 0x19ec3408959072e 0x254c5bb86590c02 0xe6649588fd112a 0x254422d88e10396))) (q (q (w 0x186c30587f90c2a 0xf7c1e08a248763 0x1b842e58b8f16c2 0x1d6c37f8405080e) (w 0xf2e2c785d10f7a 0x16ac2e1887712b2 0x180433d8681054a 0x22544a98b770cb2)) (q (w 0x24ac1d8849f91fa 0x254422d860b0396 0x186c47087f90c2a 0x25b40ca41cb800a) (w 0x16ac0aa85d10763 0x147c2af85550ab2 0x182c15583990bd7 0x186c30a895108b6))))))) (q (q (q (q (q (q (w 0x146c40943998ff2 0x17ac0348079092a 0x127c49545eb8abe 0x72c2c183990bd6) (w 0x254422d860b11c2 0x143fc861b0c2a 0x72c12088e08397 0x1a7a002c0050c36)) (q (w 0x128c3e18bd50b12 0x2a435f83ad0fa2 0x17a412b8261177e 0x14427185050bca) (w 0x151420b847b08fe 0x23d444883550a5a 0x1f7c4be87bf127a 0x237434887e70ee6))) (q (q (w 0x72e07d81110c36 0x11ec0f18051169d 0x2e2420e85010a0a 0x1f9c3dc87730b96) (w 0x1fc0ca819701f6 0x186c34887e90dfe 0xe640e589268733 0x15a403f8195032e)) (q (w 0x23d44488189122e 0x1a443f486ff127a 0x72e00289390c36 0xe663408b2d0a85) (w 0x2efa24fc2a70bcd 0x127c15882570dae 0x190c1cc86030512 0x24fc31386590cf2)))) (q (q (q (w 0x146c1948853029e 0x127e46e8333101e 0x127c2f5c6891275 0x1f7c3df87e90e4a) (w 0x180a24fc61b0d22 0x24ec14486270cb2 0xe6412b8689055e 0x1f0c1d68699177e)) (q (w 0x165c429814f093e 0x1f7c3df87e90e4a 0x250c30d88dd0d22 0xcac197802e8733) (w 0x1f9c3dc85d10666 0x2efa24fc61b0d22 0xbc0a783131436 0xeb41e0807910a6))) (q (q (w 0x1f0c20283c90326 0x17444a1802f893e 0x1d6c44883550732 0x1f9c3dc87e90e4a) (w 0x14b430d88dd0d22 0xcac197872e8327 0x197414e86028733 0x140c989388793)) (q (w 0x163c4a141938396 0x2600489428397 0xd540e5818d0ba2 0x186c34887e70f72) (w 0x140c989271272 0x22441aa802e8327 0x17443f487250eb6 0x237434887e70f72))))) (q (q (q (q (w 0x160c4a1852d0c36 0xbe00289390326 0xbc49380090319 0x64c2c185d106aa) (w 0x186c34887e70f72 0x2372004c0051272 0x1600280090482 0x2efc16982570e71)) (q (w 0x1db43df835508a2 0x1bfc0ca819701f6 0x138423440098eea 0xe241d4829b053a) (w 0x29d420083f1041a 0x5542ae8009075a 0x1dd43ad86ff032a 0xd242d585c908fe))) (q (q (w 0x161c2c985970b1e 0x36c078402f80fe 0x91c0ef8013014a 0xbdc25284a91032) (w 0x13fc28482db05ba 0x11fc0ff82830886 0x2efc0048b2b0082 0x226c15181890b9a)) (q (w 0x105c1a48957121a 0x157c491807f0f02 0x217c0a7851f0a7e 0x24cc4a085830b2e) (w 0x11fa004c0050b1e 0xac20c6c5d5143a 0x1c7c0ca86bd03ea 0x64e37087550df2)))) (q (q (q (w 0x170c0c182471611 0x2064379819310fe 0xc2c44d8333065e 0x24344b184a307e2) (w 0x1be438f8b388327 0x6320e5c4070eaa 0x226c01781930a02 0x23a4486896512c6)) (q (w 0x105c2c385930692 0x157c491807f0f02 0x217c0a7851f0a7e 0x24cc4a085830b2e) (w 0xeb453a81cb0b1e 0x157c491807f0012 0x217c28f814f0a7e 0x160c2c785971266))) (q (q (w 0x255c486896506aa 0x2600288e91282 0x2d2c017c2471761 0x2ecc499839710fe) (w 0x24344b1889b0a36 0x64e19988190652 0x65c2fc80fb0261 0x1fc5c48a6f032a)) (q (w 0xd540f081931246 0x1ed43b787bd0dfe 0x25f45fc83990dd2 0x226c4b185d70f66) (w 0x217c1e1869e83eb 0x175c3d9897d03ea 0x2fe44c886e083ff 0x173637983a9093f)))))) (q (q (q (q (q (w 0x2cac07b8b1714f9 0x2c432883088bf3 0x33c2fc82e5109a 0xe2410c81cf019a) (w 0x60c1f98247042e 0x17342b685af10fe 0x6240c989230a0a 0x25944b1889b0546)) (q (w 0x16ac1a48941121a 0x2064197832b0652 0x139427f80050666 0x2f645aa89328bf3) (w 0x21fc3f981831356 0x226c2e685af0d3e 0x16ac4a0890d12c6 0x1e241cc46bd8786))) (q (q (w 0x79c104839b0b6e 0x1fdc3ad87090802 0x127432284c10d46 0x2d3a36ac3c309ca) (w 0x65c07d811d08a2 0x1fc3fb86ff032a 0x1af42d789230d3e 0x217c1e186d50b9a)) (q (w 0xcbc0ff84e50bf2 0x24344b1889b0656 0x141a489571282 0xd0c19e8a6a88a3) (w 0x146c1238bb1042e 0x2d2c0c180791032 0x25044b2887f02ce 0xf6c1e087b312fa)))) (q (q (q (w 0x101c1e1885f080a 0x1bca2fcc7bd0eb6 0x17e42d785b507be 0x226c5d9893317ea) (w 0x16ac4a0890d12c6 0x1ecc4be8bf9080a 0x101c1e1885f0782 0xb3236bc7bd0eb6)) (q (w 0x1b5c491807f1712 0x1dbc2038b350786 0x1ed43ad86ff0e4a 0x24341aa85d70f7a) (w 0xf041ef85cc8db7 0x1be43aa8407080a 0x1b1a0f1c3a903c6 0x26ac3c287f317f2))) (q (q (w 0x1d403c87870a16 0x1bb63a783e68dcf 0x2fe43ab82d9080a 0x2d4c15987f70e42) (w 0xd0c53546e78dce 0x25941238bb1042e 0x157434086008e03 0x1c6e313845b0cb2)) (q (w 0x45c37e8b4f0329 0xacc5498723024a 0xa8440c804500f2 0x243444d82a30e02) (w 0xa244a0887f0306 0x1b9c1e08af68e8b 0xa2438d87450616 0x2d2c0c183f30712))))) (q (q (q (q (w 0x226c0f185af10fe 0x16ac1a4890d12c6 0x1b5c36d84e509fe 0x25044918bb31266) (w 0x1c0418586c68daf 0x16dc5a581830f56 0x25044b1889b10fe 0x16de27284ff0b56)) (q (w 0x2e3c5b083df1449 0xecc1e083db0b6e 0x1bdc20384050b96 0x141c5fa88190ea6) (w 0x2ecc49986d7093a 0x250448689631136 0x2ba22dbc9230db6 0x147c2af8bd91316))) (q (q (w 0x1c7c31c8b5b1266 0x1d544ce897d0df2 0x217c1e184070ea6 0x250444d89230b6e) (w 0x2e7a2dbc6db0b56 0xb9405586510686 0x33c0e7890f109a 0x86410b80c7019a)) (q (w 0x60c1f982470ada 0x258c43f83a91696 0x16ac4a0890d12ca 0x1bcc3aa83b68daf) (w 0x72c1d983c116e2 0x24344b1889b06aa 0x78c5ab87bc8397 0x1b5c2d784a30396)))) (q (q (q (w 0x24344b1889b03c2 0x72e36d84e50692 0xf0c2038b710ea9 0x142440c81cb10be) (w 0x1b6c2db807f0a0a 0x141a4895708a2 0x25040ff86da8397 0x217c36a86bc83c7)) (q (w 0x25044b1889b0326 0x7fe197832b09ca 0x114653a82471625 0x11a436885f70d1d) (w 0x169c0f384a5014e 0x2ca42ae845110be 0x105c20e89330a3e 0x2d3c022805108f6))) (q (q (w 0xa2407d82b104c2 0xe241b38195032e 0x1bfc39287090ede 0x1fcc0c183f31336) (w 0x15c434f887f0fee 0x14142e6856d0b5e 0x20640ff892300fe 0x226c199832b065e)) (q (w 0x2504486896512c6 0x13941d685ab0692 0x2a5c20340a783c6 0x72c1d680a703c7) (w 0x15ca053c00512ae 0x1ce20e3c0fb038e 0x71c1cb813104c2 0x6540cb872d01f6)))))))) (q (q (q (q (q (q (q (w 0x248c31c807f0a02 0xf0c42f819303ea 0xe6437487031456 0x24344b1889b06aa) (w 0x1efc3de86ff1282 0x17443d9897d17f2 0x71e0028957014e 0xf2c43f85c30bf1)) (q (w 0x258c44d8bb31266 0xf0c42f8941121a 0x17443de875b080e 0x59c1e582cc8397) (w 0xf040e5892300fe 0x71c2038b350786 0x1d6c37f872512fa 0x29c2e887bd0f66))) (q (q (w 0x24344b1889b06aa 0xaca053c00512ae 0x29a0b3c4051412 0x2600288e90012) (w 0x165c499876110bd 0x1ab2053c5830b1e 0x18041bf81c78cf6 0x116c32c8b770e36)) (q (w 0x217a0fac5ab0397 0x29c51581930786 0x24cc5d9885e8327 0x64c20383cb0786) (w 0x226c0e585c310fe 0x1ef43ad890d12c6 0x23a40fa80a70ba2 0x248c308895f0c16)))) (q (q (q (w 0x250400489570c3a 0x2ba42ab4009800a 0x11740c28558814f 0x1454216848e8327) (w 0x15642dc8057109a 0x117428f8b7f0aaa 0x7fe28f855c83eb 0x2ca2166ca1f0bad)) (q (w 0x1ef420b86ff177a 0x25aa0c6c5d5031a 0x1002004c0050012 0x65a1b3c6f90eaa) (w 0x1dc423f43978fc6 0xf2e0ca85090df6 0x72a228c42108f5 0x177c29841cb8c4e))) (q (q (w 0x15b64ce897d0d36 0x15ce2af851f17a5 0x21322dbc01301b5 0x23a22e6c50f0a2a) (w 0x1600280090482 0x110a004c99d16a9 0x177e29f854109a6 0x144c2d3824701dd)) (q (w 0x1d4a2fcc4af019e 0x1ad2347c4011466 0x1af65c78b610b96 0x110a368c5971455) (w 0xf0c50046d58022 0x291c20046d78b2e 0x1b9e2e188708db7 0x1742380c5c310dd))))) (q (q (q (q (w 0x170c435471f934a 0x1d160c1899a8e73 0x1d1e15987910329 0x17423a4c4f50d59) (w 0x163c5b147698b1e 0x1e1628385d68efb 0x28aa3c3c5970ba1 0x55416847898b1e)) (q (w 0x1e46232855885a3 0x660a781510031 0xb5622a845d05a9 0x262a3d5c13d0821) (w 0x10c424b47e18a3e 0x11542e085548863 0x2724222849292db 0x6609e8018888b))) (q (q (w 0x12322edc63f0bb5 0x15024c8c495006e 0x120c2088997827a 0x120e3f0851f08ba) (w 0x156a4d6c057091d 0x104a4e4c45d030a 0xd243a24a018a4e 0x287605982009437)) (q (w 0x287e19e80cd01e5 0x288e0a78a7506d9 0xcd2512c0c701d9 0x1ec3d14a479546) (w 0x11dc27485d48f47 0xcb41db44e98a02 0x106c32285e494bb 0x29be3b287ce94d7)))) (q (q (q (w 0x18e253bc6490852 0x2f1419a463992fa 0x3d401880f29527 0x18a432c86789547) (w 0x2c4e198840695ef 0x175258bc6451499 0xa5c5bb4b2d8b6a 0x155259ac63308b6)) (q (w 0x8342e84b398b72 0x99e17982669683 0x2d1e32c86270c01 0x1a42598c6291661) (w 0x1ecc3da89e10ada 0x10940928538969b 0x2d561de869c96a7 0x18c279855308cd))) (q (q (w 0x16a425485a496af 0x16a63dc87e68b4b 0x2d6e11f85090ba9 0x3cc07a80310179) (w 0x2d8e279846a8063 0x2dc604a81450379 0x11ea29bc7970a6d 0x16c2344b7d883a)) (q (w 0x272e02c89ca970b 0x28aa5c6c1770aad 0x2b5a5c7c597078e 0x17fc1504ad7933a) (w 0x15625cbc065063e 0x104a5ccc17713ce 0x13cc2344b9f8112 0x15645d3c5571747)))))) (q (q (q (q (q (w 0x2343d34bb18a4e 0x229c30988b09767 0x2eee32c86009773 0x2ef6357875f0851) (w 0x3da4bfc97f0d45 0x9ec2f74bc18162 0x16cc2ea4bc58c9e 0x17642f74bc9845e)) (q (w 0x4fc04681b29797 0x2f4e28f855897a3 0xa8259ec41d1679 0x147c29e4bd580c2) (w 0x2f6e1e88a6c97af 0xf045d4cba9080d 0x2f7e2ec868697bb 0xd6c213c4270e81))) (q (q (w 0x14f401f853e97c3 0x2fa611a85d697cb 0x2b0a5f7c58f176d 0x1a2c47a45378a6e) (w 0x53421a854497e3 0x101c0718a0a97eb 0xf0c2eb81e717ba 0x241444485970476)) (q (w 0x1802003c49b000e 0x17a224dc66308ae 0x15844c34a0b8c36 0x2db423d4bf78a3e) (w 0x5c008840897f7 0x2ffe095835a97fb 0x102c206861f08f5 0x102c12f8a0a9803)))) (q (q (q (w 0x300e18082809417 0x1a42602c09f0371 0x187c6008c0796da 0x1502604c07f1803) (w 0x1a244804c0b8866 0x24044d488ec981b 0x1f1636587c4981f 0x30462ab84f30ab1)) (q (w 0x792609c24913f9 0x6ca382c35b0e0a 0x150260ac2490132 0x14fa60bc53f09a6) (w 0x1f141ac404b8096 0x306e3fb869e9833 0x25e250ac3bd1429 0x8bc2e8497988c2))) (q (q (w 0x307e1998404983b 0x30862aa80630aad 0x14d2611c0610ab1 0x652612c40b024e) (w 0xeec1ad4c2780f6 0x30ae39983349853 0x124a616c50f092d 0x35410c4c2f88be)) (q (w 0x30c6119840081ab 0x30ce0a484330a89 0x4d41a68527021d 0x148c29f4c3582da) (w 0x241c00a8bfc986f 0x30e62918c0a97fb 0x308261dc45b0c0d 0x4dc2044c3d8a4a))))) (q (q (q (q (w 0x31061de8358987f 0x30fa621c5271351 0x2cc07b4c3f828e 0x22245494c458a32) (w 0x8ec2004889920a 0x21c0498408920b 0x311e2d985d09527 0x26fa619c5651865)) (q (w 0x31260a489bf8ac2 0xe225ebc43317ad 0x14942ab4c4b87b6 0x14942dc8556989b) (w 0x156c2308c0c989f 0x31462df890d02ee 0xe141c3834f062d 0xa5c1c782c70592))) (q (q (w 0x184c30f89011146 0x313c5fe4c53920e 0x176451f817718a2 0x2ff648686891202) (w 0x30061c78c011145 0x1034603cc0708f5 0xd441c2440d8816 0x240445182971526)) (q (w 0x1034549c6130c3e 0x314603481771802 0x1a042f88c030bd9 0x3156345890c9807) (w 0x2ff65fe8c5791ea 0x9dc62cc297058d 0x187c30988a31202 0x30e609b8c3898b7)))) (q (q (q (w 0x303262ec0890375 0x24345fe8c5f8c42 0x31860bb8bf097fb 0x315a62fcc5f1219) (w 0x27945f74c5782ee 0x17d24f2c9110d22 0x2fbc4884c638c9e 0x314c4f24c65933a)) (q (w 0x15844788c5718a2 0x23d447c856311da 0x18844868bfd0d16 0x2ff648686891202) (w 0x3032549ca9318a5 0x1f7c3484c51852e 0x186c50587bf18a7 0x22f448688a318af))) (q (q (w 0xf62633c38d071e 0x31a662a88f50ac2 0x160c46a8a431221 0x16c0dd853d043a) (w 0x22f42d58c69187e 0x147c58085570ab2 0x23d463381770ac2 0x290e5fe88fd18aa)) (q (w 0x279430c860d181d 0x23c2580c8f102ee 0x228a607cc5318ca 0x183430d8901052e) (w 0x2c044f38c0f187f 0x303a4f3cc6702ee 0x158c4768b018c32 0x315447a8a4313ce))))))) (q (q (q (q (w 0x23e44868bfd11fa 0x282c12f8c189487 0xe12505c8a3077a 0x5241b74bfd852e) (w 0x22f4505890c981f 0x282e1c6838f11aa 0x303260ccc571219 0xca41ff4c558c52)) (q (w 0x31441c382c307b6 0x1d6c3df85e904ae 0x102c34887e90fbe 0x1ec4341838498a3) (w 0x23b4480843513ae 0x314430c8c3f0c1a 0x3064451890d18aa 0x2c524ebca0b1486))) (q (q (w 0xd240a48c1994fe 0x241c46a89d7117a 0x15845f849d79416 0x22f44d989c4987f) (w 0xeb429683bd0786 0x282c4eb88d5138b 0x275c62f88fc93af 0x5241ad88bc9417)) (q (w 0x1a436581b90222 0x23b4348840d0fd2 0x2432206ca430866 0x23b4549840d187e) (w 0x27144868a430866 0x235450589d711fa 0x27163058a92881b 0xef4505c11106b5)))) (q (q (q (w 0x1fa4365838d117a 0xe3c451861f0d22 0x275c47e843311da 0x103448688d51486) (w 0x2e3c10480069527 0x212c435830f07ba 0x924200840711f2 0x1d6c1de821d0496)) (q (w 0x1f7c4be87e90e12 0x1e34887e70f72 0x1c0348a930369 0x187c600807d100e) (w 0x10cc476838f1146 0x243452189d711fa 0x103446a838d117a 0x3184488890d187e))) (q (q (w 0x116c5f84007921a 0x133433c440d921a 0x23d42b18c42900f 0x181414f84090d16) (w 0x290c45285d9081a 0x27144f2440d921a 0x1c478840d11da 0x243447c8a43114a)) (q (w 0x23c44f288f8881b 0x10dc4768c5b000e 0x290c2068037121a 0x9d409a836e881b) (w 0x24342068c0c9097 0x2c0447c440d98be 0x243420688fd000e 0x114b))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8412530502476195242009),(3,14295441475),(4,1878054376631935001),(5,1711436584052203597),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,959366236432547868),(19,9887797135016103903245),(23,515043811359123902082040602744),(24,515044718053547161499015979150),(37,8043753310768959029396),(41,124824173590529663033212935),(83,8191327264458146873464),(84,1703885830509216145508482672541700),(106,67103020796430335752716423),(108,113260906021007),(137,7637744768021773295756),(179,257511175503540295367743766536),(198,299484210213223333887750577621363996172296),(201,972895731106521223),(227,130857119236286),(229,127008492937417),(241,4612100385331260817440),(248,269902968788186869195566759980),(250,7969961830873889300600),(255,999917329072046230),(258,5760432127447098322723087904333844),(265,86441664311034065799340054),(307,10773389459995748507652),(308,10773348923201055662084),(309,10773348927599370608644),(323,4685801179856761649532260978843780),(325,17614360195764927671581866039235985412),(327,1324114368627269638),(329,8634116660276118233255),(338,75566645376010738036424871),(358,257520848017045989606123896840),(360,999917328869679127),(361,1703885830509216145507382959587332),(362,70730204196258027646017668),(364,14794766160564486242338),(368,103915594285212),(373,1711436584655921197),(392,13134550210374026240068),(395,1053947328648847525),(397,101167217893526),(411,122609975427102),(431,11363757328497979400212),(435,1265547233580253216),(459,1445673074249859080),(460,122105418783587037975224354),(463,103915929829531),(467,124258908332187),(468,262472003637517751443241058334),(472,1589788262325731336),(475,11806208967541325561887),(484,127558852821167),(485,2109610781212800197153784948989960),(486,24483625863555102978187268),(489,15973728443),(490,12685050012),(492,972895731307806868),(497,174826644299806),(498,12986944727088862855199),(516,80273342496835),(518,125906430664771),(519,108311694327940),(520,109411205955716),(521,116008275722372),(522,124804368744580),(531,1391629878721429524),(532,11953940561512800755716),(533,11953940565911115702276),(536,70125667467949770584162437),(544,954875284611965060),(545,1026932878649892996),(546,574473094970082794893887996036),(552,99135754586070623149162501),(553,12027736550504854511622),(563,963883583378350214),(564,1035941177416278150),(565,1035945575865442438),(577,70427898954383023316459701),(588,99135754491495030974652441),(589,1044962122311262409),(591,4612100385331193577503),(592,12986944728737727643663),(593,15053020595190753755202),(595,112709740839044),(598,113809252466820),(601,120406322233476),(603,1387164214124421140),(627,708130115216726802933680914454),(628,871608923411475773052359835680),(661,981902380739747986),(667,3394583752918306299924),(694,15385147565158326566997),(697,1040453574143418569),(722,14832795804),(724,3088737),(731,927837191354343567),(741,10330559509787811454981),(742,119860794826872),(749,15436906723),(751,68916741670855888258367620),(757,126458199482454),(764,66800789404576522546806920),(796,1878069770868981837),(804,1639370194458083372),(805,7859128208856238309500),(810,130307430383788),(811,972895730502197383),(839,27808430103909514592354336),(848,1607853793696514108),(855,14351864145614343290884),(856,229254349103124),(857,14499438098204019703812),(858,14647012050793696116740),(859,563000535318700052),(860,14352044302795457003554),(861,14942159955973048942596),(862,8052809884763821792955880461033497),(863,15089733908562725355524),(864,7748447747163028619411),(865,229252201357332),(866,231453372358724),(867,14499618255385133416482),(868,3514653),(869,3547445),(870,14352044320389790793794),(871,28412966809682178847457288),(872,4612122919272316141597),(873,3088665),(874,70730573144651400432124101),(875,4612122903329531756573),(876,3318029),(877,4612172442925433061408),(878,3350799),(879,3481873),(880,11806479192865621934111),(882,122609975918622),(883,1004420928631373854),(884,3318037),(885,3350805),(886,1801474489457164318),(887,3252503),(888,89464347903035205851840537),(889,2150158270771006118241827568320546),(892,3449113),(894,3514649),(895,3547417),(896,1004420927825969182),(897,3318043),(898,27807507699133690547486740),(899,16040542380),(900,3547421),(902,3547423),(904,3252517),(905,3350821),(907,3252519),(908,3285287),(909,1040453574143320214),(911,1445708813008863264),(912,3481897),(914,3547433),(915,14499618272979467206722),(916,14794766178158820032578),(917,14610298719827390726178),(918,14942340130748496445506),(919,14905446625006743552034),(920,15089914065743839068194),(923,990910129816895557),(924,122609975451678),(925,3350833),(926,154485410668564),(927,3121461),(929,238047824478228),(930,118209849475231),(931,257506036793998641153001570312),(932,1126021966526472382),(933,4464580457792821968916),(936,129202415255684),(941,3547457),(942,1513259508011958288),(944,8117535783463566090397),(945,3252549),(946,3318085),(948,12987070831177568526368),(949,3252551),(951,3449161),(952,3481929),(953,3514697),(955,21542936680),(956,3219821),(957,14610298737421724516418),(958,4612122919273993863188),(959,3318097),(960,8117535783463230546077),(962,12986944727638081798161),(963,12987070831177568092189),(964,4612122919273994092576),(965,80273342496803),(968,8523368657784918950023),(969,1715926989540073545),(971,3514709),(973,2892119),(976,80273342496875),(977,99135754568056224505602065),(979,756685010740740136),(980,1026900988382969956),(981,7859209291241918349444),(982,900800198816596040),(983,954843394345042004),(984,1044962122311188649),(988,3514721),(989,80273342496832),(991,3416421),(992,3481957),(993,4464580475937112850464),(994,2924853),(995,10367538570177045381128),(997,80273342496892),(1001,963850593599782998),(1002,1035908187637710950),(1003,684627416702812184),(1004,80273342496864),(1005,810728206269186100),(1008,7969961830873889677445),(1009,2629913),(1010,108312969494662),(1013,657604719426961424),(1014,1387164214594281513),(1015,229256563753020),(1016,85766269542453),(1020,1026930674324283433),(1027,8781713156154913759408),(1028,8449581680390435315848),(1045,1878056573977665577),(1061,69217792390006045798506643),(1062,119860593524856),(1078,711649014467035166),(1092,20251647521559262446026768),(1093,1878060425221546020),(1106,101165338009667),(1119,84122774044792),(1131,1130504673687732372),(1143,1053943479821238422),(1145,1697892797807820832),(1147,1382790497486574173689316830798016512346079236),(1149,828761848581095557),(1151,8412616104406569263134),(1153,8412670170691841892436),(1154,11806353092076257116189),(1156,810733703222796349),(1157,8412616116501197168692),(1159,80273342496888),(1161,1026930674525741161),(1206,7969961829225025052831),(1207,29319919527889374464344072),(1208,104465954152598),(1209,6383316631413488566420),(1210,12618009843414641926169),(1211,1387155418501259289),(1212,1040450275608510671),(1213,3383639),(1214,3416445),(1215,37782916796576829731733536),(1216,4612140935322375135264),(1217,1071984270166614182),(1218,544759509646406076895413289100),(1219,972895731106177177),(1220,56826191963905616159858828),(1221,7969952822025367494789),(1222,977365239832674376),(1223,977347095474798616),(1224,8560262142083443769477),(1225,53199193175658590463164552),(1226,65288635762643739615854622),(1227,7969952822025031950483),(1228,101166211129494),(1229,101167016435862),(1230,3416405),(1231,194069977014340),(1232,8707894651363880632489),(1233,101709120864280),(1234,2892097),(1235,2398355985748044578848),(1236,8523368657784919367830),(1237,3449173),(1238,65289669010057028514799751),(1239,1053969318747119752),(1240,1026887242541228128),(1241,689132662241525788),(1242,8117540287063462060180),(1243,67101249760377172994998414),(1244,828760199313670279),(1245,968384434159108228),(1246,6936804533563641110676),(1247,990910129816936596),(1248,104465953898643),(1249,1441256888481480736),(1251,101715093651496),(1252,999917878962102407),(1253,1044962122310688903),(1254,3416373),(1255,101715094102056),(1256,29319919505397767626555414),(1257,977365239832690760),(1258,7969952819276588228755),(1260,1071984270166769833),(1261,855785096015585430),(1262,15705039020),(1263,2398346974700163596320),(1264,3449209),(1265,968378385436033183),(1266,544992736026730563),(1267,534855084556197169597631963203),(1268,7674552683927042113669),(1269,9224371956933029240979),(1270,703187724824897537175839735820),(1271,563000534983155732),(1272,563003283292266521),(1273,75564874335441879479607453),(1274,169882935853116),(1275,1711436584387575837),(1276,1017935026519163058),(1277,7969952819276588228756),(1278,65289410570967669760229521),(1279,1071984266475053137),(1280,118211661054084),(1281,209460992057380),(1282,65289410679057909577621637),(1283,7822068051783042080809),(1284,2629929),(1285,169334790389813),(1286,8560320698775009566884),(1287,1017933926738911410),(1288,8560262140434176311432),(1289,8560262144832491298952),(1290,563000535318700068),(1291,563003283292323869),(1292,5829855727766254919704),(1293,118209849499807),(1294,66498484090639526938181777),(1295,7674633752569565028492),(1296,257520848090832965900962103304),(1297,70730019589193056174588061),(1298,53198639737299335484866695),(1299,959382182504931349),(1300,208923115102268),(1301,4612122919274463854624),(1302,4612122918174146920480),(1303,2150183033198643116711202311913476),(1304,101167217803412),(1305,229254349103172),(1306,137454121795771),(1307,89464348029142593159110694),(1308,169335864074260),(1309,29319919527907518889558048),(1310,1026930671908069440),(1311,1044961022799618244),(1312,2398355985748044546068),(1313,13154590787),(1314,16845750444),(1315,17614096554156082120596519043035627536),(1316,1261090910939324424),(1317,1531279404817883209),(1318,563009333223923780),(1319,4612100396326712680473),(1320,169880721203220),(1321,563009333223923732),(1322,562996686692261908),(1323,4612122914324849532953),(1324,99135643779503741924089881),(1325,67102393593621030745907350),(1326,11806208966990563106833),(1327,10330361346455935041553),(1328,8412616116498780954676),(1329,1531292599292960836),(1330,1711436584052170821),(1331,103366442524836),(1332,6641476438213530296372),(1333,13134644787616005333065),(1334,1031427681110368429),(1335,2990405),(1336,1044961022799282245),(1337,54407860551667615931891737),(1338,1053946228801650845),(1339,32946918275626545650696196),(1340,990912328638914717),(1341,2531609),(1342,7379454324941129851014),(1343,828761849185280148),(1344,1481701871268839432),(1345,71333560125763489279221905),(1346,756683907134595081),(1347,1265564827779727392),(1348,29319845686869884097691656),(1349,85768416796697),(1350,227806659411078104409348145160),(1351,12986944728738600034329),(1352,1540314091997552710),(1354,130856582103199),(1355,176480005619772),(1356,1126004373065261210),(1357,1261089811427696662),(1358,8560320698775009263749),(1359,180758892994059742028757147670),(1360,10330505466592283009046),(1361,7674638256168252850309),(1362,137454927200415),(1363,10330415389651463372805),(1364,89464237222577360865640456),(1365,66497856775239681491239059),(1366,62870636653085369849487502),(1367,10330415389651463487507),(1368,7674624745369370738828),(1369,8449599696438547349637),(1370,169335864131637),(1371,89464237222577360865640473),(1372,137454121820307),(1373,63475173286816934754680979),(1374,64383048328718116948459667),(1375,130856783405215),(1376,127004800712744),(1377,235299515310100),(1378,1445708812874547232),(1379,127005606879398),(1380,68725181423645),(1381,186926976696405),(1382,999917878962200726),(1383,11806208974137992675345),(1384,11806479192864883712025),(1385,113260906135695),(1386,89464347903039054343880729),(1387,1878069769794920477),(1388,62870636662092569238446216),(1389,17613853160286055090968586459025743899),(1390,963857191877664901),(1391,66497856833787026402869393),(1392,1076488969305669804),(1393,196271215050812),(1394,118761685827731),(1395,1531279404348022804),(1396,118207634505848),(1397,990910129817329812),(1398,109413756452999),(1399,1071984270167023782),(1400,569517707998579925212902785177),(1401,8486452634594114191494),(1402,65288783476258500376731781),(1403,1062976519612530857),(1404,703177750965524787600768081940),(1405,69520245219349387025907865),(1406,1035937873579024425),(1407,67102393539577835217404039),(1409,1022420481855627428),(1410,127008962560166),(1411,1040432680938946695),(1412,67102393539577835217404049),(1413,10330505466592283009044),(1414,8449437547608159715461),(1415,70126220906302428157116551),(1416,1017928977191755954),(1417,11806208974138261110801),(1418,1053943480022565014),(1419,4612140932572992086084),(1420,855785096216764551),(1421,1044961022799618249),(1422,1071984270167023814),(1423,7969952822021810364549),(1424,1697892797807722528),(1425,1035913683047817277),(1426,12148007065),(1427,1130533264211607716),(1428,990910129817288852),(1429,125355601207437),(1430,12986944721041146249247),(1431,1071984270166999209),(1432,15503999145),(1433,15504023721),(1434,127008023060649),(1435,532369834048249402894339637383),(1436,986407080080064710),(1437,4624934140076169162931527503552660),(1438,102762421323924269040902169),(1439,10921224683490514436137),(1440,106389051208803469509255191),(1441,10330320812410021150725),(1442,12986944727639021322271),(1443,127008761258182),(1444,7932901679850289528979),(1445,968373436358566035),(1446,13023964332519596982357),(1447,212945635287622766310694371332),(1448,119860593524800),(1449,12544240884268098854917),(1450,1711436585125814325),(1451,122608969900183),(1452,19932323944),(1453,12986944728737324933137),(1454,1531277205727518788),(1455,1040449725718405270),(1456,10330559504839942021139),(1457,1035950524204638342),(1458,1004420928229703800),(1459,12818808862),(1460,89464347758918367367462917),(1461,1878051627853291597),(1462,3088713),(1463,2515281252579394438835855339831324),(1464,65289410679069454651039877),(1465,4464580484184322637832),(1466,887303695062114436),(1467,127558852591782),(1468,4464580495730469937225),(1469,1531274456545304595),(1470,99135754586077220420763656),(1471,972895731106570441),(1472,8117540287063797440645),(1473,1002751380351690879196421210116),(1474,1035941177416278153),(1475,62870636594536924620849285),(1476,812120101569144593535388164121),(1477,62871559003799854209179781),(1478,999917878962176153),(1479,4612122919271846379549),(1480,18858582120),(1481,118207633948702),(1482,7932996253789706584092),(1483,131404995559591),(1484,7969961822626411495577),(1485,12987070831176964505632),(1486,25502244924),(1487,7785431306752970793092),(1488,15436054649),(1489,1035950523265114246),(1490,4624934147632914851794182187778205),(1491,569517707998579934010404946054),(1492,940931148534558564588571697184),(1493,137454457438398),(1494,1337626270712234020),(1495,7969961827575153287318),(1496,69521204589664901186871430),(1497,50780529785106249844572200),(1498,968361341193584760),(1499,186923151433795),(1500,8486403086198965608488),(1501,127558852821190),(1502,2028429149014349121198275170451460),(1503,103366241058964),(1504,62870636653085369849487496),(1505,8781695141208057897161),(1506,1044961022799421613),(1507,127008761372873),(1508,12986944724889504325663),(1509,1062977070912282788),(1510,12433582936723997425730),(1511,262470492148165809933201719312),(1512,55616491367525793297211525),(1513,972895731307823254),(1514,1035923583082487959),(1515,8449599696438682099913),(1516,999917329072070806),(1517,1031425481885720733),(1518,114859759342597481028755488),(1519,1126026915805282482),(1520,2213847997219260776468),(1521,118207634505852),(1522,990910679573217413),(1523,999917328870719647),(1524,12986944727638283100185),(1525,89464348029135995417985029),(1526,208915598762076),(1527,1531292599292960835),(1528,14362288195),(1529,1878056576125411401),(1530,8117540287063193264261),(1531,118211795476633),(1532,1711436584052072507),(1533,13909313446075121041416),(1534,1040432680939102358),(1535,1387155418501259293),(1537,70126147096801536703266948),(1538,65289410679062857111486612),(1539,4464580480335830614024),(1540,544975691582873625),(1541,8449581680390569533588),(1542,15436030019),(1543,7859141737249454194841),(1544,972895731106570390),(1545,65289410566464070132859025),(1546,55616823417926319323906193),(1547,972894631594926228),(1548,8633904988345255248020),(1549,237502900961340),(1550,12986944728738600329247),(1551,11806208975237504303121),(1552,999917878962176135),(1553,7969961829224420794503),(1554,1531270607046877209),(1555,10330505461644010897425),(1556,1387144422915022868),(1557,14314894102872073764880),(1558,8560262141533687939208),(1559,70126220906298579530875015),(1560,11806208975238779346969),(1561,8449599694788474871961),(1562,968373436022988947),(1563,990910679572709523),(1564,8449581680389965160595),(1565,8781695141207319584934),(1566,999919528296767623),(1568,1387177409069359140),(1569,8523368657784314970259),(1570,7563957791726800871560),(1571,12986944727638752886815),(1572,990910129817165977),(1573,97867676172351),(1574,999919528296767638),(1575,120411020517526),(1577,27918278760),(1579,544991084745760809),(1580,8560329682881567031432),(1582,65289410679057909309161607),(1585,1044961020786090148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2745840,get4 s2745840 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2745840 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b42b189e711f1 0x1c34588f5114a 0x103620688fd121a 0x23c447c89e51219) (w 0xbfc1404007800e 0x2b9414f8408914b 0x1854480845b160a 0x23f430f88ed086e)) (q (w 0xe3c45180070c36 0x2716521840d121a 0x275e29481d3021d 0x271648689c517e1) (w 0x23b44e2856317e1 0x243445180070c3e 0x17ba003c40d071e 0xfcc1c4440d8c9e))) (q (q (w 0x27961c5836c938b 0x279e0038c091051 0xb1a521cc5711f9 0x12549c62b012e) (w 0x2f1c47c88a30bb2 0x23d40038829166a 0x181c2a883849603 0x228c14b86290716)) (q (w 0xd2458088ed13ce 0x240432c868b11ea 0xef42004b018d12 0x1d6c488822717e3) (w 0x27143f483db10d6 0x15342a886910d5a 0x23f433d86070c32 0x2b1c5998b310c52)))) (q (q (q (w 0x23d44f388a3052e 0x1c41488d50d16 0x22f434489010cb2 0x1764521486b9602) (w 0x23b459a8bc71146 0x240458088bd10d6 0x21ae345868911ea 0x27ca521c091091d)) (q (w 0x291453a89f387da 0x2c061a1833d05ca 0x156c2ab84651401 0x13242b784a29403) (w 0x302602082809803 0x1ffa61fc5d90f61 0x2862628c243045e 0x163c5194a198482))) (q (q (w 0x315e1ce82e498ab 0x27da59cc5251671 0x8b42ea4c5b878e 0x51453f4c5f8a12) (w 0x9bc19f82c498c3 0x189461f4c65811e 0xd6417986a2987f 0x319e4be89cd078a)) (q (w 0x28aa620c2531881 0xe02634c5970786 0xd9c0c84c6b852e 0x31b64ee838086cf) (w 0x1562637c4170be9 0x9543784c7182ee 0x6144dc46f184a6 0x5f409e8c189373))))) (q (q (q (q (w 0xd2444c89b90f16 0xaec6364c198716 0xd2444c836f14fe 0x1a2c44842bb8716) (w 0x306644d8c1918db 0x218c1e1822106cd 0x5540bf83db110e 0x225a431c3850702)) (q (w 0x31d614f8c738d12 0x53c410884310c6 0x226c1a481110292 0x2c544ee8b189087) (w 0xd2444c884314fe 0x2c540be8c6c9087 0x210c3c5813d14fe 0x210e44d83491132))) (q (q (w 0x120e2af848315c9 0x1e2a378cb590de1 0x22342af84830326 0x1a2c44886f10a3e) (w 0x220c421838d1042 0x223c44d860b1832 0x1f862af87e08907 0x2244421c68b1135)) (q (w 0x218e241888f0fc2 0x291451a851f18d9 0xe042fd829d05ca 0x29fc58689dd0c6a) (w 0xaec44d83491132 0x218c447848302a2 0xe3437888208bf7 0x220c431888d0bf6)))) (q (q (q (w 0x223c24181510576 0x31ca15dc89b0c16 0x17a2241c89b0c4e 0x31ca2fdc253083a) (w 0x1efc2fd88950c42 0x120c44686910fbe 0x227415d889b0c16 0x120e0bb8c6c8577)) (q (w 0x17ee09a81450f15 0xe1431ac29718e5 0x218e44d838b0692 0x223e1398033058d) (w 0x15c163826d13b9 0x22641bf888f0f16 0xaee080838b0576 0x218c15d86350701))) (q (q (w 0xaee1c5889b0692 0xe140be88fb0f15 0xd241c589b90576 0x226c42188910c6a) (w 0x18d611084008577 0xe023c5c29d15dd 0x1e2a431c29d07e2 0x116c582488f8cba)) (q (w 0x1a2c5e388909133 0x225c30d88950bb2 0x220c30f888d0c2a 0x17ea47dc89b0576) (w 0xd241c2889b18ea 0xeb41b645fb871a 0x6cc10e88870802 0xd244b883db0bf6)))))) (q (q (q (q (q (w 0x1c9415880690eb6 0x95444d86910fd2 0xaec44188fb04a6 0x94e44d8483071a) (w 0x31cc12ac5d9178d 0x1444944839136 0x223442188910906 0x226c12988210de2)) (q (w 0x94e47d82bb1106 0xdba15dc079032d 0x17645e144838d0a 0x1bc626a84408bf7) (w 0x2086356867d0ab9 0x14ca449c67d0aad 0x14242eb48fb8b1e 0x5cc04381b295df))) (q (q (w 0x94c6208884960b 0x2216219854284a7 0x27ba58cc229188d 0x5b46214b598b1e) (w 0x223459a88829833 0x210c44886190c36 0x158c4d44c419136 0x220c30f888c9353)) (q (w 0x310444a8b3304aa 0x22443488689112e 0x27343ef889b1086 0x94e44e888704a6) (w 0x3094003c0071051 0x210e2af8bd69053 0x3062441c5651871 0x18dc60048878ac6)))) (q (q (q (w 0x212e1c8884a911b 0x18e2448c38f1609 0x4c5d846398b32 0x225e1158a5c912b) (w 0x2e22143c00d050d 0x8ec36b489b8c3a 0x7d62af81f48daf 0x212a2fcc4a50bf1)) (q (w 0x22c143484b869a 0x227625e8b6a850f 0x1112005c5990015 0x2542222c493007e) (w 0x206252ec6150c36 0x243a04ec8b7013a 0x128a582c8b70116 0x2e0a2c2c5850b1a))) (q (q (w 0x2ee25b5c253023a 0x9941ae4b8395fa 0xa3403682b09713 0x2ee61298bbc9763) (w 0x17a25dec77f0f9d 0x1a344af47c58f8a 0xb1a600c68b17af 0x1eaa60cc087052a)) (q (w 0x120429f47ab82a2 0x30e63d58543184b 0x14c2620c5250ab9 0x29942984c438b16) (w 0x311e4be899d0b32 0x94c35786e3025d 0x1b8e174826a825f 0x31b60b68135036d))))) (q (q (q (q (w 0x25323cdc79b0a95 0x31d649b8c738d16 0x210263bc68b126d 0x1ff211cc7ff0472) (w 0x8e611c8223045a 0x1824570c63d15c1 0x27961a489e498f3 0x2c4a63dc3c10d3d)) (q (w 0xc0c62b4b13847a 0x26dc0fd81fd0642 0x1942ad4c57842e 0x10d45214c7d80c2) (w 0x31fe34085429487 0x32060ae82270329 0x320e2ea84bd0ba1 0xa2a56dc25315b5))) (q (q (w 0x94c357428b84a6 0x1ace12986b28d5f 0x1ad235fc2530d7d 0x94c35d46b584a6) (w 0x1cbe129872e8d77 0x1caa398c2530e61 0x94c35c472b84a6 0x1b1e12986c68d73)) (q (w 0x2d3a16cc25305b1 0x94c3794b4f84a6 0xe6612983988de7 0x1af25b7c25316dd) (w 0x94c47b46bd84a6 0xb4e12982d291ef 0x171a054c2530151 0x140437942538aea)))) (q (q (q (w 0x321634488b08b8f 0x2502643c13b0f4d 0x243a644c83d0ac2 0x1e92645c133027e) (w 0x188c2fd47298e52 0x1e9635d872e8bf7 0xcc65e783310de5 0x206a646c9830709)) (q (w 0x19e2647c9250a12 0x1f62648c30105ee 0x252c00b8011002a 0x325635f84a29927) (w 0x325e280844908ed 0x155a3c3c23b0f0d 0x210264cc52702fa 0xc6a118c2250462))) (q (q (w 0x5dc566431b871a 0x326e13e85f4959b 0x181264ec38b14cd 0x27f264fc29908ca) (w 0x3ec09749fd8ac6 0x16c42d6877a825f 0x5141c68b0c9943 0x32964ee86ac9947)) (q (w 0x32525ffc3bb17fd 0x163c60e4c958832 0x51c2b28544994f 0x5442a14ca9886a) (w 0x1d0e3a187e89957 0x2f0c656c68b127d 0x32be31086029787 0x1802658c25f0569))))))) (q (q (q (q (q (q (w 0x18fc31e860300ca 0x32d60a0883a9967 0x6f265bc1770709 0x1d420dec1bb0202) (w 0x257265cc16b02e6 0x8940ca4cbb8d12 0x32f62d18200844b 0xe0a65fc68912c9)) (q (w 0x1a1a5eac38117aa 0xd2431f86410a3e 0xe242238a909983 0x2f0c4904cc38c12) (w 0x17bc60485ec998b 0x302631f863b05be 0x27063a88cb91381 0x32e609a81450ea1))) (q (q (w 0x6ea663c41d12a9 0x8bc43e4cc982ee 0xf6c1f9875b080a 0x153434886ad0fd2) (w 0x190449084670c3e 0x239c19484b10c7a 0x1ab41f9887c8963 0x18f432085ab0b66)) (q (w 0x32cc5e184b09997 0x259445a863f0c7a 0x18f430044b19296 0x1a2c4b24bc38c7e) (w 0x4fc0998410999b 0x25a2667c24b036a 0x217411d84070786 0x1fc41d8177199e)))) (q (q (q (w 0x1d6c39282b300d2 0x248430f86910fd2 0xa24666893f08b6 0x2f0c25886031966) (w 0x18fc31e89651296 0xd1c45a88e70652 0x1a42171c2e305be 0x19d417143479642)) (q (w 0x18fc31e8b2e85c7 0x2c8665a885c8963 0xb8c597c6290961 0x2f0e1a4838085c7) (w 0xb8e4b282e31975 0x32ce1d783b90e61 0xd6265ac09b0929 0x334e3a98cd1939a))) (q (q (w 0x1bca66ac25f13bd 0x158c65a4cd78782 0x33661208404996b 0x1d42590c23b1641) (w 0x162c34d4cdb8266 0x337e0b8855a99bb 0x2e162ac8b850369 0x308a670c9e10d21)) (q (w 0x1942344c2380ca 0x2c861208b2099c7 0xd6a672c357080d 0x1c7c2034a5194a2) (w 0x101c50482b48e3f 0x339e02f84689413 0x99e2f482670bc9 0x1262674c02b0151))))) (q (q (q (q (w 0x19e430084ff088e 0xb8c31f863b0c7a 0x1fb2675c9650c3e 0x1a443f486cb077a) (w 0xb4a676c9650c3e 0x1e1c3b4828917d6 0xd241f98ccb1986 0x14640815f10fa)) (q (w 0x18844aa8ced119e 0x6540cb80fb19d6 0x1c944bd87730f72 0x1fa43ee87e70dfe) (w 0x22d430f807f0d22 0x90465f895d165e 0x239c483863f0c7a 0x1e9241dc83b12ca))) (q (q (w 0x107462142eb85d6 0x241e35c87c88f4b 0x101a597c6bb0731 0xcbc15a4beb8732) (w 0x2f34286425b84b6 0x20ee41d894a8a1b 0x32fc4ae8bc71959 0x2f3649089650c7e)) (q (w 0x148c1a881791579 0x20ee41d8bcc957b 0x175a5e6ccbf12b9 0x32b6282847f0986) (w 0x175a41dc83b12d1 0xc46282841b0622 0x1dc03786b30e69 0x15bc34d441b866a)))) (q (q (q (w 0x5640af86be997f 0x332e1da869c9987 0x2fc2675c38b12e1 0x165c5474bf18482) (w 0x33b622686b4951f 0x17ca677c58d0bad 0x862678c63f0c76 0xdc2a240d981b2)) (q (w 0x2ace0a68ab299e7 0x121624584850be9 0x25a2245c2e906b1 0x164c3c24cf5877a) (w 0x2345a587508f0b 0x21f442e881700b2 0x8ec1218b210366 0x252c41d821d045e))) (q (q (w 0x23ce47986909643 0x25c41c283db1642 0x5dc4b28349071a 0x33de666893f1076) (w 0x21744988143137d 0x30743c3858f0b06 0x1ab42e1887d12d2 0x24fc41d863d0c82)) (q (w 0x1f9c3dc83db199a 0x239c4b2894b0d22 0x2f343108c08937f 0x1b2c1ac825f12aa) (w 0x33dc46786910fd2 0x2f3647388b512ca 0x21f440b8a0b1829 0x1fa411782430d96)))))) (q (q (q (q (q (w 0x5dc4a5869111e6 0xe3c4b28ccd127e 0x26fc5e68a0b9076 0x26fe4738cf7119e) (w 0x11fa5e6c5631809 0x1d44284884b198e 0x24c04c8087102e 0x212e4a5883b00d2)) (q (w 0x17444b4c58f12d1 0xe3449883851642 0x20ec0bb8cc10692 0x27f440b4c059296) (w 0x252c41d821d0486 0x1f9c3dc8c04982b 0x1a444678ccd127e 0x1a444b24c0592ca))) (q (q (w 0x301467a89be9983 0x28e416049bf91ce 0x21c171838f052a 0x4fc09987511076) (w 0x1bca51cc83b0222 0x14e244bc8970a06 0x6a459b4c05883e 0x50465c80bd18fa)) (q (w 0xb8c25582df028a 0x26fc2d58ccd127e 0x2f641d838d0692 0xdb20d4c58f17e5) (w 0xeb41998817017a 0xf6c59088f3080a 0xd241c68971070a 0x22d4666893f1076)))) (q (q (q (w 0x259434887e90eb6 0x1ab205ec8e7119e 0x26fc31e86410b56 0x19041ed86ac9643) (w 0x19064df85ab0c7a 0x333c60a8c1f102d 0x156c3a88095027e 0x20ec2b18c991392)) (q (w 0x26fc2d58ccd127e 0x20ec09f8cda966f 0x8bc67a88f2982b 0x2aea63ec9651296) (w 0x307a55dc52706a2 0x2ac65e4cb98486 0x12ac60a8abb0ea2 0x914666893f096a))) (q (q (w 0x119465d44b59076 0x7bc0d9837700ce 0x31c590821501da 0x16ac17184b50102) (w 0x21f4122852d137e 0x20ec666893f18fa 0x2f43208cb9102e 0x259434887e90eb6)) (q (w 0x7be4a588b511ce 0x2ac046867301ed 0xb8c60a8abb0ea2 0x21f41228ccd127e) (w 0x110467844b59076 0x302425a800d0502 0x7bc1d6882b12aa 0x2cdc63e8cb9102e))))) (q (q (q (q (w 0x22d425582df0c82 0x1f7c3f4875b0a5a 0x252c4b288e70d22 0x2ffc42e80bd06aa) (w 0x1a443f486cb017a 0x157205ec96511ce 0x15842ab41ef80b6 0x2f425ac9310a3e)) (q (w 0x16ac666893f1076 0x25a42eb40bd937e 0x87412588170a12 0x1ee442581b30c83) (w 0x2f343f389210ee6 0x20ec1c88cc10282 0x252c05e8ccd127e 0x14242c185d68ce7))) (q (q (w 0x2ec40b82010486 0xb7c0d980930132 0x2ee4a5883b0956 0xb7e4a586411075) (w 0x282c1ed88911381 0x6cc05d8093075a 0x28e45e6892105be 0x333449f883b071e)) (q (w 0x1ee43f486cb017a 0x233c4b286910fce 0x255205dc8e70ce6 0x248433c862f1496) (w 0x175c27f8acb179a 0x1f7c3f3899d0f72 0x18ec31e83911982 0x333449f883b05c6)))) (q (q (q (w 0x1644473823b017a 0x2f64a580bb10ba 0x1a443f486cb17fd 0x2ec42e80bd119e) (w 0x20ec25a896511ce 0x26fc2d58ccd127e 0x333449f883b02ee 0x187c662895c8177)) (q (w 0x18fc31e88b50c2a 0x2f64b280bb0c16 0x2ec30584b11975 0x1ad205dc0bd12ca) (w 0xc3414740bd825a 0x219a16fc2b1056a 0x2d5447242e39336 0xeec1b044ab8c6e))) (q (q (w 0x31ec32444b184be 0x18ee5928874896b 0x18f605d838d1629 0x1f621fec39907f9) (w 0x318453f829f026a 0xe341a4863d070a 0x189c246463f928e 0x19ce1e88b3a8c83)) (q (w 0xaba3a8c38d0709 0xecc34e426b84d6 0x20ee14f8604902f 0xad2425c01f16d1) (w 0x20fa42ec01f0052 0xd243a8487d871a 0x22d63138b769123 0x2c72467c71505bd)))))))) (q (q (q (q (q (q (q (w 0x248631088e78cb2 0xd62498c0bb13b9 0xf7c395493f876a 0xe4452494b87ba) (w 0x25562628648914b 0x1964657495d8d46 0x1c423d49658bb2 0x18ec4194969889a)) (q (w 0x209c59288688c77 0x270631085ec937f 0x25924eec9651195 0x17644e04a0b8512) (w 0xb9605d82e49383 0xc5a51cc0bb14e9 0x2ec58a43178176 0x23be05d88ee9497))) (q (q (w 0x424d7c0bb135d 0x2ec00a40118176 0x5e05d8016802b 0x288a36ac0bb0da9) (w 0x2ec16a4a238176 0x29d605d8b0085ab 0x329255dc0bb18ad 0x2ec1494acb8176)) (q (w 0xa4e5f689668177 0x231a17ac2f50c91 0x443ed463b8c76 0x1c0b1812e9603) (w 0x2c5600b87ca825f 0x2dda590c62b0919 0x545804b378c52 0x9c42064b01802e)))) (q (q (q (w 0x318a5e6c62f16d3 0x1e9a604c62f04e2 0x1a8a60ac011002e 0x5458a4c57877a) (w 0xee43974b158022 0xf0c4224c63875e 0x91412487fc98fb 0x210412587fe8ffb)) (q (w 0xfd457f47fd8ffa 0xc8435643f585ca 0x19ce5ed86728643 0xfc44988a391379) (w 0x1d4614a8750937b 0x1bca57fc06b0329 0x4fc3ec4bdb87ba 0xd041724ca58266))) (q (q (w 0xf7c3794caf8676 0x32f613a8c9c9977 0xfa61f783e905c9 0x1f5a55dc1cd1575) (w 0x330640e81390296 0x2ff23a8c3490ea1 0x5460a4cc586a2 0x331e1a48bfc982b)) (q (w 0x32520b4c1691575 0x49435f441f883e 0x296c1724abb822e 0x12f423b4c9587d2) (w 0x1a7c3c98956897b 0x5fc0bc890e8f27 0x217c090883c82f3 0xbe617c8930999b))))) (q (q (q (q (w 0x292a66dc3810582 0xb9c3794cf1917e 0x197632e860299eb 0x27ce1728a4513e5) (w 0xdca577c24315dd 0x328267bc1411472 0xfc3784cf98d6a 0x11aa378c5f10bde)) (q (w 0x33ee249849709d6 0x104260ec5b31839 0x189462c4aed95da 0x33f627b848e98b3) (w 0x296a483c9070c91 0x1ad44a543ed87da 0xfbe1f7838894b7 0x6421cbc3970801))) (q (q (w 0x7440fd4cff844e 0x340e34689469a03 0xe041a78ae11305 0xcfc19c82e495c3) (w 0x341e5638bfc9a0b 0x11f2684c65d05c9 0x57467f4d0b8a12 0x297e11f8a5e99ff)) (q (w 0x107a686c23f0575 0xc7c1c3441f8816 0x344632d86069a1f 0x243a689c0d305c9) (w 0x9fc2f84d158112 0x186c4a24437886e 0x186c41a4d17915a 0x232430d889e9a33)))) (q (q (q (w 0x34760ae887e9a37 0x344268fca7b06c1 0x2ec32e4d1188ae 0xcf456c40bb85ca) (w 0x2b6604a8d148cbb 0xb9268ac23310a9 0xfa410c4d218792 0x34963108bca9a47)) (q (w 0x652693c75307fd 0xa741f74d2980da 0x34b605984de9a57 0x14aa697c25906b1) (w 0x28d41d5810d0afe 0x1c4159410d869e 0x15fe040890e8757 0x31025bac03b16e9))) (q (q (w 0x15845664c418b72 0x328e1a48ca2959b 0x3442663c38b198d 0xe3c60c4d118c4e) (w 0x34c6313849a9833 0x27ca5dcc40b1771 0x57409749f39472 0x102e2058a2e825f)) (q (w 0x5a24dec38b1379 0x1ec0cb41698266 0x2ac0bc4a2f847a 0x34ce33f838882f3) (w 0x2c261f48b091929 0x85a64ac2330321 0x90440e41d183a2 0x29fc6784d358476)))))) (q (q (q (q (q (w 0x33c61c683491946 0x216269bc08d0369 0x229a69cc8370242 0x34644114d3b8ff2) (w 0x34ec30c88ae9a33 0x1a0c1c14d3b8ff2 0x232430688ca9a7b 0x26c64d889469a7f)) (q (w 0x350641a860d106d 0x24726a1c60d10ad 0x25426a2c6190c1a 0x351e6a2891b0c26) (w 0x5400b80110829 0x1a0c1a780ba9a93 0x2ee14b89310702 0xd726a5c46f0ba9))) (q (q (w 0xa3a213c159084e 0xf42a240498092 0x353e21f8a9d1a9b 0x187c5c8cb91032d) (w 0xebc1cc4d5180fe 0x35561cc84049aa7 0x355e055814d0401 0x28326acc0cf0431)) (q (w 0x1bb26adc5d90c46 0x1bfc55346ed85b2 0x176413b8a9c9abb 0x105420887b09abf) (w 0x7ce0f980ec8f63 0x1f6a6b0c0230bd1 0x4ec5554d638276 0x359609d890e9557)))) (q (q (q (w 0xee41b082e9080d 0x359e19982b485d3 0x10e400a8017081d 0x104c2a14d69887e) (w 0x5400886d5002e 0x35ae12088f28dab 0x1136037844d0d9d 0x34a2367c6b3119d)) (q (w 0x57c22648cf82be 0x35b61148866889b 0x309a672cce50569 0x27ac00b4d6f847a) (w 0x35ce21685429ae3 0x33963ad872519c9 0x33126bac68b1079 0x1f62662c38f02d6))) (q (q (w 0x3ba6bbc137028e 0x13bc00a4d79818e 0x97c2f344ef899a 0x35f634488e29af7) (w 0x35fe40c807b1245 0x11f268fcd1f032d 0x1fc6404a819502 0x98421085e89b03)) (q (w 0x4040a944218c3a 0x141428084a29b07 0x361e39683989b0b 0x175a6c4c5010e59) (w 0x359a2cac5050b2a 0xc0c0184d6780fa 0xcf4172403181e6 0x159404d84969b17))))) (q (q (q (q (w 0x10cc2b2853c9b1b 0x36462b28c0a9b1f 0x167216cc2d90e9d 0x1d4661459d8e52) (w 0x2d0e03a8b428e53 0x101a6c9c075154d 0x17421dfc3bf065e 0x10aa6cac5ad0b12)) (q (w 0x8e23e84770046 0x1afa6cbc5a90d21 0x12426ccc123022a 0x35826cdc6310866) (w 0x2832132caa704ca 0x13342f64d618c62 0x18344704d9d89a2 0x186446c4d9f91c6))) (q (q (w 0x184c46c4da191c2 0x184c4604da391c6 0x184c4164da59196 0x51c6014da7906e) (w 0x29e62908a789b53 0x36ae24b805b0919 0x18d20bfc17f0711 0x5443eb46358776)) (q (w 0x143c28a80109b5b 0x114603b84509b5f 0xc9a6d8c02b08f5 0xa7c0bf4db38652) (w 0xa5c1c58bc282ff 0x9fc21f85f29787 0x312e1448c4a9b6b 0x33dc19c89930581)))) (q (q (q (w 0x26412580ab04e6 0x2cd449e43398722 0x186c459895b123e 0x26a26dbc68b0d12) (w 0x282c15849a982ee 0x20e412b807f000a 0x53c4598bbf123e 0x24bc5e187611892)) (q (w 0x160c2c788cd10b6 0xa4c5aa83ad0786 0x24f431b8967173a 0x233242dc8e512b6) (w 0xddc4b38b5514da 0xeb4498863712ca 0xfcc43d822f0802 0x282e1ed87e90eb6))) (q (q (w 0x247a536cb5512cd 0x2ccc2fd88b30c3e 0x18646db4db98cb2 0x29b26dbcdb912a6) (w 0x18dc34887df12fa 0xe2c66d837294db 0x36e61a4829704e6 0x1432c85fb123d)) (q (w 0x1a46dc88b300fe 0x1bfc0c881950222 0x23344a486910fd2 0x1e84472822714da) (w 0x5f40c2887b1072 0x36dc0aa818302ee 0x24ba43dc93d12b6 0x160c2c788391892))))))) (q (q (q (q (q (q (w 0x282c4b38293000a 0x1f7c392897d10b6 0x22cc4a486910fd2 0x24f44ad8cc711ca) (w 0x282c6bd89528527 0x1c943df897d10b6 0x252434887e90fbe 0x216e4ad863711ca)) (q (w 0x22cc14b8ac70711 0x35ac1de896692a7 0x2ff44e788391292 0x22cc14b88e5158e) (w 0x233442d895307b6 0x24f46db887b0526 0x163c529429392b6 0x258a43dc12710b7))) (q (q (w 0x338c1c342938526 0x273e0a88b0c92a7 0x258c149c6890525 0x90c19987c29417) (w 0x29b632d8b1c94a7 0x642563c991081d 0x190c5aa4b0d824e 0x15146d4853c963b)) (q (w 0x31261a4838497fb 0x249a6bdc2430ba9 0x1a2c46e4da98d16 0x654168847c9b6f) (w 0x1fa43f386ff0ee6 0x55c0ad86be9b73 0x36c0764dbb8946 0x36fe03283889b7b)))) (q (q (q (w 0x1fc554830d0569 0x1e4112430d84be 0x37063408554844b 0x370e20884130aa9) (w 0x1ab21d8c07f0761 0x167c53c4dc58cda 0x10cc31885f494f3 0x198c23086009b8f)) (q (w 0x6140be840e9b93 0x65400f81909b97 0xcbc1e08a08803f 0x2fe43954a098482) (w 0x26c4604dcd97ba 0x1944b24dcf9006 0xf146974dd19242 0x374e3428c169a5f))) (q (q (w 0x2f3a6eac5870945 0x5f4087432d865a 0xdb26ebc52706a2 0xd541d683c31366) (w 0x61e08081869bb3 0x1ec26edc23d159d 0xa5c1638c190126 0x2c023d8ccc5071e)) (q (w 0x2b1a60cc5bf0b72 0x221c2b1848d1846 0x1a2c4624ac788b6 0x12f626184bc9847) (w 0x23ca261c22f11e5 0x2e8c2ac4cc58786 0x158428f8177159a 0x13dc27d88209747))))) (q (q (q (q (w 0x46c05e48218432 0x377608d8532817b 0x11a262dc73f18b5 0x16d42e74ddf89d6) (w 0x378e0c189c49bc3 0x2c2215dc23d0575 0x170c2ae4de58306 0x165c00c85429bcf)) (q (w 0xd243434de98b06 0x65467481969bd7 0x37b60a3854099d3 0x1f4a3a8c1730ea1) (w 0xdb26f7c16b02e6 0x4543594df18292 0x1d4c4be86a28d67 0x2b3e1218ace9be7))) (q (q (w 0x37d6199822b080d 0x175a1f3c30f07cd 0x29b26fbc5050b26 0xef43f74a6d88c2) (w 0x35360208d4c9bf3 0x13c607b84f101d9 0x2b162848ac5159d 0x27426fdcdaf092d)) (q (w 0xe226fec5b10a02 0x2ae414b82e5074a 0x37fe0be83c906a2 0x15642ba84f31ad1) (w 0x156a700c51f1402 0x36e227cc4f509f2 0x167c0084e0380fe 0x41c0fc4e058b42)))) (q (q (q (w 0x47c1af41078202 0x77e2bd81de86bf 0xcd24cbc523132d 0x1aec39a815f15fe) (w 0x1004187872f0d8e 0x13942854735880e 0xe6257fc5d70ba2 0x9140b44b6b96d6)) (q (w 0x7ec1cf820082d3 0x12ee25d842a873f 0x381e1e18237080d 0x37b2704c5bb1ad1) (w 0x167c29f4ded886a 0x38366d789909c17 0x2ee2707c1430a7d 0x2dec036807f098e))) (q (q (w 0x2d0c0cb81e90a72 0x48437e86c90f2e 0xf40818410898f 0x2dee1158c1e8f2f) (w 0x1cac4a5832b19b1 0x25f43708bdd0d7a 0x1ef43d9875b0dfe 0x16ac2e1876910ce)) (q (w 0x163c12088cd117a 0x1bcc1cc83b69773 0xf9428285010e5a 0x1ef45fc8bdd0bae) (w 0x1bf437f897d0eb2 0x1a6a1dbc58f0dee 0x14043bd87a5096a 0x26743e6858f0a0a)))))) (q (q (q (q (q (w 0x252c20244b592fa 0x1ef43ad8bdd183f 0x2fe41cc84b50bae 0x361225ac58f12fa) (w 0x12d43d985d707ca 0x2a840ad86bb0d7e 0xedc35e8b610b96 0x267a1dbc58f0482)) (q (w 0x163c00585d714ca 0x299612a88ca896b 0x361625284af0b4d 0xb5616a84550021) (w 0x15d427684cf1601 0xec61d885d489db 0x160c2cb89b30a7d 0xc9406d49b38a5a))) (q (q (w 0x5d40b687da864b 0x144467e89e882db 0x2aec5174511812a 0x6040bd8dc293d3) (w 0x340a94cfd9402 0x6140be87da9b87 0x384e2238c409c23 0x381a70ac6891195)) (q (w 0x385e4238909152e 0x155c2bec57d0d0d 0x1a1a70cc1010206 0x15042bc8e010212) (w 0x176428f8e190a7e 0x380632689c08213 0x29b45808e199ad2 0x327c6af87db0212)))) (q (q (q (w 0x369430f85d9113e 0x123270dc60b1182 0x38542b9845b09da 0x182c70d84331086) (w 0x2c842168c189087 0x3062590c45b0ae6 0x346c2b98b210a2a 0x210e421890b1a7e)) (q (w 0x357c3ed8b691bfd 0x227c30585d9193e 0x242c6d288c10c3e 0x422421c8430abe) (w 0x30f42344109801e 0x13ec1924b219672 0x1dc03786b4864b 0x156c2448dde89f7))) (q (q (w 0x1226009800f1402 0x16942d181d31bad 0x5b424481ab0ac2 0x1f6c468868b118a) (w 0x133c276808d0102 0x74e6cb85d68357 0x122628f85610aa9 0x2094433856319bd)) (q (w 0x35825b4c23f045a 0x121c2b54c3d84ee 0x17b2626cc4d0aba 0x105c34d85d90c86) (w 0x2d344cf897d1192 0x219c11485d70f66 0x232c4628c4d0306 0x13fc41286890d16))))) (q (q (q (q (w 0x234c30584ed0b06 0x168c2bb88c3118e 0x2ccc44f499f899e 0x26a4460890b0c3e) (w 0x1a2434588cb118a 0x327e2b18b8c989b 0x168c2bb8c4d133d 0x3744233499f899e)) (q (w 0x210c6114c4d9242 0x9040e9499f933e 0x2e344128cdf9176 0x2c42328dbc9a7f) (w 0x2a9449883f11882 0x19646e2867702ee 0x34fc2b581ab0496 0x13b42c184ff0a3a))) (q (q (w 0x12bc2d288c7133e 0x133c2d185770af2 0x200c5b481d28357 0x13fc0d5851b08b6) (w 0x231c4cf84ed0b06 0x20942b08b8c8357 0x147c2cf8847046a 0x209411f81d28a3b)) (q (w 0x13ac28984891006 0x267c276858309fe 0x74a244c1ab118e 0x6ac2448b010a3a) (w 0x133c276858309fe 0x385461188c7133e 0x3a401281968357 0x193c4e0402580e6)))) (q (q (q (w 0x6ae0d588d081d3 0x102a244cb3f0bdd 0x5c4609440b8056 0x1a141be855c89db) (w 0x15de16a855a8a3b 0x227a2d2c095173d 0x209411488bd0d7a 0x267e3108a6c8cef)) (q (w 0x3792536c0811af1 0x23c5c34b3f848e 0x1dcc67487a296d3 0x1ec02288bd0dfa) (w 0xd440be8384970f 0x22c22c8d9a973f 0x23042af81929827 0x51c58f4ce98a3e))) (q (q (w 0x5b40cd8cf2963f 0x187c0e9419b8ac2 0x23044688509045a 0x219c2c1889f1006) (w 0x66c049808d012a 0x385a0b6c16d02e2 0xb542d088bb0666 0x160c5668ae50aea)) (q (w 0x234c44f813715d6 0x373c04f80950fb6 0x66e2b088c119d2 0x22ec11789091455) (w 0x15d458088d30b42 0x2b3457284610b56 0x11b42b085831746 0x111c6034aeb8336))))))))) (q (q (q (q (q (q (q (q (w 0x2bac2a284170ab2 0x158428f87db026e 0x2bae0cd884300d2 0x301e28f805b0ab1) (w 0x16ac5104cf38ac2 0x8b42ac8557088e 0x2bac04688030a12 0x158428f819b19e6)) (q (w 0x2654463884300d2 0x23442b0852d0a8e 0x66c0b688c68337 0x66e2d786f282db) (w 0x1744575c59711a5 0x200c66788470446 0x116c23288c118be 0x26540b686891196))) (q (q (w 0x231c2ac852d0a8e 0x147c2b085570b56 0x5b63f387b902ee 0x23440b688430d21) (w 0x232e0a68d6282db 0x227a4cac1d71691 0x4c6e14b49868a 0x18a414b82c499e7)) (q (w 0x34062cf8d009a7f 0x14fa613c23f184d 0x11b42af8ce91196 0x10fc5944d5f8a3e) (w 0x358e2328e149ac3 0x157c21688cb0a89 0x211a674c8c119d2 0x30642c18ce915d6)))) (q (q (q (w 0x2bdc44f4d79918e 0x22ec46683290732 0x101c1ef8cd695ef 0x335e12086e119b2) (w 0x13545bb854d0a79 0x13fc57b82970c52 0x1cb466b8399113e 0x1f9c3dc85d50a02)) (q (w 0x22f425c8d790b56 0x1d6c37088cd0b0e 0x160c60c86910fd2 0x170c43388430a3e) (w 0x234445d88c70482 0x234470a816d104a 0x17c0784af791a6 0xd142ae85190166))) (q (q (w 0x227c0aa80691006 0x35443a58b91145e 0x33a412081111196 0x1fa437f8597108e) (w 0x209428f88c70d22 0x210c45d88d302da 0x35e62c18af711a2 0x17c52c8b4901e1)) (q (w 0x15725a4c44700b6 0x147c5a48d97830a 0x5b441287a31006 0x2d2657b88d11086) (w 0x13ec0ca82d108f5 0x2d243ed80f905a3 0x133427488c90ef6 0x105c21c843b09ae))))) (q (q (q (q (w 0x1dcc3dc8d791652 0x1fa43f38ce90dfe 0x165c2c38691108e 0x233445e88c70482) (w 0x5b441288430a3e 0x160c57b88d10972 0x23425a4c8bb11a6 0x2bdc28f8d971ac6)) (q (w 0x2cb62808b2c99d3 0x13dc06d83250641 0xd145b480f1048e 0x296423b889f09fe) (w 0x34fc70a4321888e 0x554550889f068a 0x200c190855d064b 0x10401d87a3006e))) (q (q (w 0x147c59484170886 0x1fa437f82411692 0x22ec34887e70ee6 0x5b44128d5f1182) (w 0x160c57b88d11086 0x231c67488cb0bba 0x1bfc12083248643 0x1dcc3d188030fd2)) (q (w 0xc9641286910fce 0x29640788d05113d 0xc942ae844709ee 0x1e8c01b88030a26) (w 0x105c22180410076 0x1a4c34a8b291602 0x1dcc5a4851f0642 0x230445d86910fce)))) (q (q (q (w 0x210c0b688251abe 0x17742c18af711a2 0xee4638ce91196 0x3e427482d10ef5) (w 0x358459487db082e 0x147c46688bd1196 0x1dcc3f486ff0482 0x22ec34887e70f72)) (q (w 0x5b44128d5f1182 0x160c57b88d11086 0x7ac39b847685a3 0xc8607880ed09fe) (w 0xc82192c7071595 0x75419280b10686 0x17c58086930b02 0x1574223846300b6))) (q (q (w 0xb445c38803030a 0x164c2c3803b1192 0x90434887e70ee6 0x22ec28f852d118e) (w 0x23040f08b491086 0x5b441288d11abe 0xee2c18af711a6 0xec4238aeb118d)) (q (w 0x75627d877a8077 0x1ad40ad899910cd 0x1ab2168c155117a 0x322429f43218a9a) (w 0x10d46e58b5e88c7 0x1a5609186b28b03 0xe22359c61f0d21 0x260c303870796ae)))))) (q (q (q (q (q (w 0x12ea39bc629052e 0xbcc2f1895514de 0x8ec634402d805a 0x119c279874885e7) (w 0x55c0ad8a5a8e93 0x101c0ca832f1007 0x23cc3f4875b0dfe 0x296630f82270d66)) (q (w 0x296e0ab815b0d69 0x29be1ef83dd0d71 0x27e2575c45f1075 0xdec36049f98a52) (w 0xe22360c34906da 0xc8e14e878b0646 0x2bde00b8b1b08cd 0x4c2ec860509ea))) (q (q (w 0xdb258dc5290a4e 0xe761a4839d06ee 0x11045a4cd31002d 0xd942f885ef09aa) (w 0x3c2ec810d12e2 0x42c29385230cfa 0x2c6c301410b8a52 0x1764082810b073a)) (q (w 0x13d40be8af6820b 0x4c30286030712 0x41434383a50d2e 0x2d22009c5d90692) (w 0x1bc42f885ef09aa 0x4f4080897106d2 0x1a5c1d280130d82 0x41434383a70742)))) (q (q (q (w 0x2142009c3490bb2 0xb92082c8db0786 0x4c2ec829d178a 0xb941b4840c8217) (w 0xd240808323070a 0x4062ec810b0026 0x9ec2f7830506e1 0x42c0808d09021b)) (q (w 0x4e1a485d90026 0xdc4172852b1621 0x119c378864f095e 0x3413f84370bde) (w 0x25ac34589428203 0xc16345890e8217 0x1e2c14f81010821 0xd242ec86030c02))) (q (q (w 0x103a080c6590026 0x17c401f86f115d6 0xd242ec827b021a 0x28fc00a403f8026) (w 0xe9434385211ad2 0x17fc23380630712 0xf245e282e50692 0x43632d81010bb2)) (q (w 0xc8e2f88a9d081d 0x1f941b2c6690bd9 0x434302829f0646 0x43608080130bb2) (w 0xa7c208827f0645 0x4c2ec86030c02 0x10cc1b2439d8202 0x1764080839d021a))))) (q (q (q (q (w 0x4362088bba8203 0x1764009832304fe 0x187c5fd86b28647 0x119441d436580fe) (w 0x445078d20873b 0x104413f85f1087a 0xc8c0098349007e 0x239c23085d9073a)) (q (w 0x3312009c6210202 0xcac376403f8466 0xd2453f88ee8203 0x182435583888647) (w 0x204411588748743 0xe9e6b485ec874b 0x33ca206cc2311a1 0x1a146e9853d0b42))) (q (q (w 0x14f42cf8cf28883 0x1bca233c5210a82 0xd241c94529997e 0x22aa295c389070e) (w 0x1a2c45b46018d16 0xd3c18b46059156 0x196e09e8dac8c13 0x3a234bc3331c0d)) (q (w 0x12fc37940e98866 0x101c20086a3061e 0x171a355cbdd17f2 0x320c2e885d50b0e) (w 0x23fc00988788b8f 0x2192360c86f0c26 0xdc44f2827b000a 0x35ac42083ad029e)))) (q (q (q (w 0x24c41a486c1007e 0xfe43883db0a8e 0x219c01f868b10e5 0x1b060bb8dee807f) (w 0x2652378c14f1195 0x52432d435386a6 0x20ee30c8b7c8cb7 0x2c22410c5c51041)) (q (w 0x11246fe48cb848e 0x109e08a842691cf 0x2e1216bc2d70659 0x90c562432d9822) (w 0xb5e16b8330932b 0x2962198cbed1b99 0x2fb435549e580fe 0x26d609d89b48d57))) (q (q (w 0x3dc077831901b5 0x249430989608633 0x21e43068876941f 0x25843068958947f) (w 0xef429787ee8c1b 0xe7c17e82008a5f 0x2fb420548a5914a 0x3802205c5310a66)) (q (w 0x10444904a59885e 0x275e1a889d6958b 0x102a575c3c11625 0x184c42c440b988e) (w 0x4c4604af7909e 0x187c009889e9613 0xb6c1704b099612 0x2c46345896a85c3))))))) (q (q (q (q (q (q (w 0x2c6e208841318e1 0x33ba5a4c56f0d3d 0x194426f4b698a0a 0xbf402144df8172) (w 0x133c266839f0402 0x2e160bb88ee96fb 0xb925c3c13b186d 0x276e69e89db179a)) (q (w 0x276a5e2c1850711 0x11ea4edc383069e 0x74225dc47d0976 0x32c25e6c5bd048a) (w 0x8f43a34bed8c3a 0x19a4356474780f2 0x13b62b184ec8cd3 0x11aa0b3c33302cd))) (q (q (w 0x1a1457a4bfb8c4e 0x116c65a4b1f963e 0x31a66d7848e986f 0x4d43e58b071741) (w 0x5dc5c2832318c2 0x2e161a48b111286 0xd240a2813515d9 0x31c62da872c98c3)) (q (w 0x31760ba856318b9 0x25aa658c5b50ef5 0x21f60c4887d170a 0x14362c585990a19) (w 0x23022ccc0131275 0x346c30f861514ca 0x2e5c1904a658546 0x16ac28e85570643)))) (q (q (q (w 0x19fc15182410ed2 0xe0c4698b858d0a 0xb8c1f98b84972f 0x163c198867710ce) (w 0x1d6c202832b11a6 0x1f7c4be87e90dfe 0x299434887e70f72 0x90415181890726)) (q (w 0xf6c5cb42e391a2 0x1a443f387b905c6 0xa8c0c4839314ca 0xecc29442e391a2) (w 0xcac01688d30d46 0x2b5465682b1065e 0x111c460836500fe 0x16ac272855d17b2))) (q (q (w 0x147c01d8cdf0ba2 0x233414482e31186 0x25f43f48725117a 0x1f9c3dc87730fbe) (w 0x23441208a650d22 0xfc2d7877a85c7 0xb8c1c3899905a2 0x6241c988bd119a)) (q (w 0x32b466f84e50546 0xd94015877300fe 0x3ec28f855d088e 0x16ac5ec88c11aa2) (w 0x1a443f387b90ba2 0x230c0aa803b1086 0x25ba01fc24111a2 0x1ca40cb42d180fe))))) (q (q (q (q (w 0x37cc20343318322 0x14a619783c10c8e 0xc1e18384dd0ca9 0x16ac2e18d6d0ba1) (w 0x1a7c67087f289bb 0x19de65388668cab 0x307a394c2411735 0x1af44a5496f8d7a)) (q (w 0x2e1621d854494cb 0x1bca5cbc3431b15 0x6fc0874c1f8b6a 0x117404d8cce821f) (w 0x129425785a2837f 0x300c01a8a0c997f 0x167c5804cdf8d02 0x16cc3cd8c1c99c3))) (q (q (w 0x33a63d98b688f37 0x112628084491441 0x2a02510c63919d1 0x1afc27d844d0b92) (w 0x29143564a819986 0x128c3248cdc99d3 0x9bc5494cef8fa2 0x211c4848c309527)) (q (w 0x2c455848479176 0x189413887b09563 0x30c614b8d068f63 0x121405180371935) (w 0xb0c62c833f05f6 0x18c05d82710f62 0x28e14b8c3f0c4a 0xa5c1a086290585)))) (q (q (q (w 0x1f6c0be8c2285f7 0x26bc4688057090b 0xbee61882fb04de 0x31e43328b570d59) (w 0x19fc341834f05ca 0xa5c17d893118d6 0x2a4c24242fb9862 0xbec31582870176)) (q (w 0xa5c4688c310146 0x234459a8c228147 0x17944ff84768177 0x31fc2d08ce0850f) (w 0x105c53088c30de2 0x24c44238341050e 0xa1e46488c107b6 0x1dcc14387370d59))) (q (q (w 0x1f7c3f3875b0f7e 0x118446986910fd2 0x18a433d844708ca 0xa5c5988659166e) (w 0x28c4e388250176 0xa5c4ee88d10546 0x259448540a38bee 0x28c611428791a2)) (q (w 0x234414b80bb050e 0x2ee2cb8be88147 0xa1e1728a451469 0x22ec120803f1541) (w 0x5b4412852d118e 0xfc36986b2807f 0x14544c8403f91a2 0x189c2af845b1832)))))) (q (q (q (q (q (w 0x234c01f88c10396 0x2ee441242fb913e 0x1a0446388bb1352 0x28c44f81cb178e) (w 0x2304242c8d31186 0x15742ff86ac8ccb 0x134c64880428da7 0x2c0405b820116fa)) (q (w 0x6bc0d881ad148a 0xa742fe856b08c2 0x34cc2ab855d0706 0x1a4c33f867d08da) (w 0x25f434f8909075a 0x227c33286b30fbe 0x230c463858f11a2 0x1ab4051840d05f6))) (q (q (w 0x10e46988bb0cb2 0x5dc43383b71049 0x22ec46380430306 0x199444f88bd119a) (w 0x28c20682fb1186 0x16a4359404391a6 0x231c43388bb194e 0x234c02185ab0b86)) (q (w 0x234417d88c30cca 0x10e20680a3113e 0x16ac2e18677118d 0x74c18c8a68816f) (w 0x219c100822f0356 0xeb448481cd0172 0x1f6c34f8b011bae 0x6bc0d881ad148a)))) (q (q (q (w 0xa7414f858f08c2 0x231c2b5855d0706 0x19f433f86931a66 0x1ee405b8a010d5a) (w 0x1acc3ef87e712fa 0x234c46088bb0c3e 0x28c44f8659090a 0x14b420680431c22)) (q (w 0xb8c29540b791a2 0x5b441288c71176 0x10c70880b71186 0x10e051889f081a) (w 0x72c460803f11a5 0x1a443f387b909ba 0x5b4412803b1086 0x308c463889f11a2))) (q (q (w 0x329a01dc8d11186 0xf9437084b5183e 0x101419588d3045e 0x1f9c3ad897d0f72) (w 0x22f446687e90fbe 0x231201fc22f05ce 0x1acc34588c1090a 0xec296889f007e)) (q (w 0x24c445d83f310ce 0x2344051804307b6 0xcac395403b918e 0x6540ad8aba807f) (w 0x128c3bd84fb032e 0x14042ea404396c2 0x234401d8e148147 0x2da459680428077))))) (q (q (q (q (w 0x4fc69b404387ca 0x4fe223879a816f 0x5b60c185c317b1 0xf0c0d5c6ab0bad) (w 0x3f410741ad8b2e 0x2c5e740c5818a 0xb8e33f83208363 0x152a021c2290085)) (q (w 0x193433c42fb82ba 0x10365e082e48643 0x25c2242c4f719cd 0x166226ecca30d82) (w 0x192a27bc9410d12 0x212c169454b827a 0x8a42d983b08b33 0x192e1c683228b53))) (q (q (w 0x2432332c68b122d 0x16fc5b2467790d6 0x1f6e70c8b508f63 0x209601d801311c1) (w 0xea3c8c1750f21 0x67c58f484391ae 0xe34607419f8346 0x49c5ac41a38692)) (q (w 0x14e64aa8538908f 0x26ea433cc5b06bd 0x21ae34985b913d6 0x227e2f184c514ed) (w 0x23ea22cc4590919 0x22ee3ef899d024e 0x216245ec99d11f5 0x1a2441b48c18d12)))) (q (q (q (w 0x17ae34585ea9187 0x1d0a462c68b1061 0x1a2c4294743824e 0x16402b8386918f) (w 0x233634487d49193 0x2472468c68b1275 0x32419348d38d12 0x16bc25148d78536)) (q (w 0x142c5de86489213 0x21f441f44bf897e 0x163c2cb88508a17 0x255609385329217) (w 0x1d624c8c68b1271 0xebc4bb49af898e 0x2776447828692ef 0x2a020e8c5bd03a1))) (q (q (w 0x16f6091811519da 0x1cc2445c25f1115 0x20ac3d949ff8782 0xcbc19585c69403) (w 0x16cc11786e1080e 0x128c2de8330946b 0x320c2c385010ef6 0x2a9c67c85d10baa)) (q (w 0x1db43d988cf195a 0x187403f882b0dee 0x20aa2dec25f084e 0x1401d476d877a) (w 0x16a60ae85a8800b 0x12c2530c1df03f1 0x802258c3bd13ea 0x24fc5974a699472)))))))) (q (q (q (q (q (q (q (w 0x2a4e41586f69503 0x12580ce0517c9 0x2c1c00c4b1f94ae 0x2c42583c3490646) (w 0x2d240d64b3591f6 0x2dc0408412835b 0x1ee456140b7836a 0x2c0658085de96a3)) (q (w 0x2d5e0088e051709 0x1bf44be87591751 0x12525acc3c10dee 0x2d86249860709de) (w 0x382a5b2c171175d 0x9245364b7d8a42 0x2e1633780f694db 0x22a2587c9cb161d))) (q (q (w 0x16725d4c8a7083a 0x124a2b7c5d50ade 0x104a4e5c45f1396 0x31f445c4baf8022) (w 0x15c0308b609773 0x5446a6848280c3 0x2ee445044839702 0x23741e1885296c3)) (q (w 0x108e2118b169703 0x2b4258bc015175d 0x33624d7c3c3135e 0x29ec5c44baf8eb6) (w 0x29ee0918077154e 0x13ea5deca57124d 0x6525f4c195022a 0x5ec2ab4c0f89f6)))) (q (q (q (w 0x10d467d417b8a4e 0x307e5cb8aa29833 0x308e4008a851a15 0xf2e4008a850795) (w 0x14de09583c70a6d 0x26d2618c14313f5 0xea4dac5a10abe 0x296c5574c3f9bd2)) (q (w 0x128c3bd86bf155f 0x313c16a4c598b6a 0x1e9c0be8ae5136a 0x147c2af819317ea) (w 0x167c5bf8c1498b7 0x31ae28f855f0b42 0x31e660b8d730ad1 0x150263ec5c51ab1))) (q (q (w 0x11545b245418cfa 0x30ee3138c3a96cb 0x33865c1899f1a75 0x2a8e07a8aa30149) (w 0x2ab4076805b1bbd 0x23da673c4850162 0x14142988ae70b1e 0x2d7423b806f0a02)) (q (w 0x23de20e84511076 0x2aae6ab8aab0f4d 0x296c0c882130189 0x31603b806f09f6) (w 0xea109c5871171 0x105c037878118b2 0x8c23b847d08a2 0x160c3f486ff0b92))))) (q (q (q (q (w 0x14b43f38773097a 0x6540158a5a8047 0x8c062847b032e 0x1dec66b86dd0ebe) (w 0x9042ce84a30d9a 0x1fa438686ff0eb6 0x14b43f38773097a 0x2cb4109802383c2)) (q (w 0x1ee412088b31146 0x1f9c3b98c2301ba 0x31622388a10d22 0x128c39d848b0669) (w 0x28e445c803b0b0e 0x13fc2808aa3019a 0x11b445988a30baa 0xeb4432824701ba))) (q (q (w 0x3052109c30f0652 0x11f40348a79188a 0x35ac19482130b92 0x91c55583ad0f86) (w 0x9040c480c510ca 0x308c3dc87e90d96 0x1dcc22384bd0b06 0x22dc45086910fce)) (q (w 0x22e2062c46508c2 0x31606288450b2e 0x314454858f1171 0x1b52062c8b70c02) (w 0x84e6b0843b1a02 0x1e9c70280ab1956 0x11842328b4b0a3e 0x22a40a7868b1156)))) (q (q (q (w 0x1dcc611824708da 0x111c45b86910fce 0x28e45df44518076 0x2ac13f814b143e) (w 0x15ac45588af19fa 0x1144296868b11ee 0x62445988a30076 0x13fc3ef899d08da)) (q (w 0x3142e885ab0bae 0x308c12387b90482 0x228434887e70ee6 0x2ca2228c447116e) (w 0x91c70280ab0426 0x19745cb840c8427 0x91c3d380a506a6 0x10365a486aa86a7))) (q (q (w 0x1184232821306a5 0x534643435389fe 0x180423283530917 0x62422889551152) (w 0x308c3ef899d08da 0x3142eb84470ee6 0x1a443f387b90482 0x22e21a9c8b71142)) (q (w 0x1d6c12088a3035a 0x1ee43ef897d0fd2 0x6b645b86910fce 0x6b445083531771) (w 0x21941a988450ba2 0x1ee406285d70a02 0x90445b86910fce 0x2cac07841ad9142)))))) (q (q (q (q (q (w 0x36c5df801314fa 0xef4185803b0de2 0x1bcc19483ad1772 0x2fe45ee8cd70d56) (w 0x22a423084651172 0x2c6402185af1156 0x140428281ad0406 0x3142eb85d109fe)) (q (w 0x25f43b987b91846 0x1f7c3f3875b0dfe 0x228c45b86910fd2 0x90422381891166) (w 0x316642846d1142 0x36e2b2843317f9 0x2a9a0d6c14f0075 0x16c4051435389f6))) (q (q (w 0x11461de873c8147 0xea25ec58f1bf1 0x7ac10c41418282 0x2dc19641eb8436) (w 0x16e459040b7912a 0x170460a459d895e 0xd361a6803a8b93 0x25fa36ac5871455)) (q (w 0x29a2283c6450a0e 0x1c240f4414f829e 0xea36ec59b1836 0x9e401d43d187a2) (w 0x9b6136803a84f3 0xea1b5c36b0075 0x25c401d436f86de 0xdb61b6803a8de3)))) (q (q (q (w 0xea0a4c1490075 0xdcc01d437186e2 0x1cee4c4803a86e7 0xea0a9c35502a5) (w 0x4e401d414b8296 0x4d609a803a8273 0xea09ec13d0075 0x54401d4145828a)) (q (w 0xda61b4803a82a3 0xea1c8c3910075 0xe2c01d427384e6 0xe361c6803a8717) (w 0xea1a4c3490075 0xd2c01d436386c6 0xf3e1e7803a8697 0xea13ac2750075))) (q (q (w 0x9fc01d427b84f6 0xe4e1aa839284ff 0xa12140c3550501 0xd541ea428586aa) (w 0x1cf6533803a87ab 0xea44ac35514e5 0x2c9401d48f79472 0x25c653f803a92ab)) (q (w 0xea4bfca4b0075 0x2c0c01d498995ea 0x292e5a5803a9473 0xea3c0c7810075) (w 0x2e9401d4a67977e 0x262e4c5803a94d3 0xea511ca230075 0x2cec01d40198032))))) (q (q (q (q (w 0x29f65b8803a94e7 0xea50dca1b0075 0x30cc01d47618ec2 0x2a8e61a803a94ff) (w 0xea555c3551805 0x28c401d47e18fc2 0x29d653a803a9463 0xea573cc390075)) (q (w 0x1eac01d4af598da 0x2c0e64e803a8f57 0xea18dc31b0075 0x33ac01d4b199946) (w 0x18fe31f803a9643 0xea31ec63d0075 0x26fc01d48919122 0x2c96660803a937f))) (q (q (w 0xea59dccc70075 0x32f401d49f393e6 0x19ce339803a9697 0xea4dec9bd0075) (w 0x33c401d4b7199ee 0x10de21b803a974b 0xea5dccbc30075 0xce401d4bbf9b6a)) (q (w 0x2f0e6ec803a8673 0xea5fec3551b05 0xd541cf4c039be2 0x308e6f5803a873f) (w 0xea3a8c7510075 0x4c01d4997932e 0x22961aa88a48027 0xea220c3550881)))) (q (q (q (w 0xd5423343238646 0x196e32d803a88cf 0xea619c35519e5 0x312401d49cf939e) (w 0x21f643e803a986b 0xea61cc35519bd 0x137401d4c4998c2 0x68e0d1803a89bb)) (q (w 0xea27bc4f70075 0x2c1c01d450b8a16 0x192e325803a960f 0xea0cfc19f0075) (w 0x120c01d454b8a96 0x36e1aa80da8907 0x6ca01dc14f0075 0x1b0a0a7c38f0d82))) (q (q (w 0x181a1aac7df025a 0x198c33d8681054a 0xa9623085bf1b92 0xdc25dcc9bd1771) (w 0x1aba1a5c34b079e 0x248a1e7c70f0382 0xecc4ff4b0b9616 0x31665fa8d6493ff)) (q (w 0x2dfa2f2c6a10bc9 0x1bc2350c51f0abe 0x4ec2534c61871a 0x26b45e94c6d97ea) (w 0x5141c88372935b 0x1ad4641877a8723 0x120c5c1230316 0x1f6c4704c878026))))))) (q (q (q (q (q (q (w 0x27623edc8e90c32 0x2bc264ec45b0c56 0x217a578c38d0692 0x4c5eb48c7918e) (w 0x298653082009947 0x10bc326862d0bd9 0x132626486489957 0x19261de869f16aa)) (q (w 0x127624e8a7719b9 0x177a53bc62d1bf5 0x134c1cf45df8a46 0x193405983430bea) (w 0x97c2644cbd988a 0x1b2c167893f1996 0x13263ef897d0fd2 0x2022660c1431b21))) (q (q (w 0x202644185a50aca 0x36a663c4cf0b4d 0x143c58b40db8c5a 0x14844048cdf899e) (w 0xf1c3614ceb9106 0x36e67580da99db 0x124c26884eb162d 0x159421986311342)) (q (w 0x220c2d285210d02 0x29fa06dc0db1012 0x148440480db19be 0x188c61740db9106) (w 0x1234044841089a3 0x220c48744eb892e 0x16962b280db1bda 0x1174404cc011281)))) (q (q (q (w 0x169404484d10926 0x169621985650c5a 0x1344249845d0bd5 0x15942d2862d0112) (w 0x12cc2d344d18866 0x18b427584cf09a2 0x36c6608d8f1bda 0x36e21988830aca)) (q (w 0x214c4a189f11061 0xafc15c838489a3 0x2ff408186711b8e 0x302c01981530142) (w 0x133c28d85a70a42 0x36c2198493091a 0x1e5c5ef40a18c5a 0x169c29085791816))) (q (q (w 0x36142358d5b14b2 0xae64f888c28207 0x116c4608ba101b6 0x28406d868b09a2) (w 0x40e08180a089d7 0x25c0198c391815 0x1a244a345a58866 0x13ac081845b1107)) (q (w 0x27c442f40a18142 0x40e41e896b129a 0x11aa050c0a101b6 0x169a275c4a514b2) (w 0x119c60586811956 0x36c21980a11866 0x148c6a781528143 0x28429e85450d02))))) (q (q (q (q (w 0x28631680db0866 0x32ac0458c2d0029 0x1a042908aab0826 0x10cc29e8ab3170e) (w 0x304a0a9c0a10c5a 0x2c5c55584130a1e 0x119e31684330a46 0x116600a850f08b1)) (q (w 0x105424686710bd9 0x119c605813b0822 0x54c2d0859f08b2 0x2306219862d0142) (w 0x167c46085a514ed 0x18b421980a102a6 0x116421b84ac8143 0x302c5be8681162e))) (q (q (w 0x265c31681ad13f6 0x14f20a9c4330142 0x265c25384130b4e 0x129e0a984330142) (w 0x116622c85151b55 0x10de21b86811315 0x10dc2198459094d 0x2bb222cc62d0142)) (q (w 0x302c33885f506d2 0x10dc25986831b56 0x10cc05089970c5a 0x20421b4c4590a42) (w 0x87410a82310472 0x8545438d0c842b 0x2c1441e894d1032 0x124c02b80550bd6)))) (q (q (q (w 0x36c2ec8c2106d2 0x160c605811102a6 0x148429e857b0aea 0x12cc6d5851b09fe) (w 0x2844cb843708b2 0x1a1a0a9c4330c5a 0x15e40a98a0d06c6 0x11642908c0b0a7a)) (q (w 0x28631684330142 0x2484050855f0bd5 0x2c5a0a9c0a1090e 0x31da10ac5230a42) (w 0xe22118c0a10abe 0xd8e248805900ae 0x13f455f80d705c9 0x36fa1b4c65f0b8a))) (q (q (w 0x9ec2fa406380c6 0x17140e344378c9e 0x119e290846688b3 0x15ec19283d51531) (w 0x24c4349859f0aea 0x157c59985ea890f 0x356c2f544a78142 0x17aa256c0a10abe)) (q (w 0x13ac243801108ae 0xa0400680350922 0x54c2af862d0866 0xd625384ad0142) (w 0x115e353839317a9 0x157c01a80e90bd5 0x4c2f540358142 0xd4050855f090f)))))) (q (q (q (q (q (w 0x129e32f81c6806b 0x115c64844ad96c6 0x193c2f685f50d06 0x10cc16d8c0901d2) (w 0x3a60a9862d01b6 0x5343e98dd10bd5 0x36c34584d1157a 0x8c611880a10abe)) (q (w 0x12421b1c06306c5 0xa44045832700be 0xb9414086610676 0xd8c341834f141a) (w 0x24c40a9862d0866 0x1e5c1c4436381d2 0x276c15f82b70922 0x54c31684330502))) (q (q (w 0xd8c0c380e91262 0x36c050855f0462 0xafe256846a856f 0xafc24882bd0725) (w 0x28343418d3d0712 0x10cc1b18187056e 0x2842af862d01b6 0x3a4498823102a6)) (q (w 0x283415f84908463 0x8c4006803d0066 0x2842af862d0866 0xce074893102a6) (w 0x3a401985d913b9 0xce050853b0c5a 0x32ac10a8d310bd5 0x10cc0198c7f110a)))) (q (q (q (w 0x121c01a80a10abe 0x3002019c0a10abe 0x157c01989411ab6 0x4c60040358142) (w 0xcc2af8941007b 0x16ac33440e98142 0x1ee45f885d107b6 0x315c3fb87f50eb6)) (q (w 0x19ec47486430482 0x18b42198a0d0bea 0x2534296846d131e 0x284019896b0b06) (w 0x280c355415381d2 0x1ecc2d885ad0bae 0x9043f78a2b0ea6 0x54c12b88e9077a))) (q (q (w 0x11b44c7858312d6 0x25044a6890d0a5a 0x3a4050855f0066 0x24fc3c282d682a7) (w 0x1fdc01786cb1032 0x175c43f86ab157a 0x16c42d685b3080e 0x1fbc51587530f66)) (q (w 0xef44b1890d08da 0x2fc41f384068463 0x334a15bc3bd0482 0xcc47480e9077a) (w 0x205c39f893e857b 0xaf458982b703e2 0x1d3455e802f1032 0x16c42d9872710fe))))) (q (q (q (w 0xef44b1890d0bba 0x90411885930b0e 0x11b429688e9131e 0x25342af894101d2) (w 0x7c215ec0a10066 0x1fdc2ea88170a06 0x24fc3a086cb0f72 0xb5c20342bf859e)) (q (w 0x27343dc87530baa 0x9041de83590e82 0xd840918734859f 0x1bfc3658ddb1626) (w 0x140c2ea87bd0eb6 0x109c1de82bf059e 0x32ac10a42bf8482 0x54c219888518fe))) (q (q (w 0x2f840178d1c842b 0x2bca167c1110276 0x3461e8add0726 0x32ac698802f08ce) (w 0x221463f82150a46 0xaf415f8819059e 0x177411885870b26 0x258c48680db0866)) (w 0x9040a9855f1282 0x3a41de894d131e 0x284019852d11d2 0x15388da))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8412152194057900466201),(3,548888),(4,1878054376631935001),(5,1711436583582441549),(8,119860593524869),(9,15504023604),(10,119860593524871),(11,119860593524883),(12,959348643239198748),(15,1261025489527685125),(17,155099602448312226412980275747894646302415426690061184212891017232),(18,693328631907169929454030012421),(19,9887797135016103903245),(22,490938544308133925),(23,515043811359123902082040602744),(24,515044718533180521813973803150),(25,125908377215097),(26,125908377215140),(29,66498779175494311507755060),(30,15368642612),(31,119687567144357779625836585),(33,7140101458947501073167453675315225),(36,1324114368627269641),(37,8043753310768959029396),(41,124824173590529663033212935),(48,574474001738252496559116836999),(49,109414159106183),(78,905298849701363728),(80,125908578640073),(81,12986944724889437282336),(83,8191327264458146873464),(84,207993875794555024665588318212),(91,38219686411665389194155528105957163153),(93,12987070831176628543513),(94,14647097636781151133702),(98,492750914984585657365360345113),(106,67103020796430335752716423),(108,549707644132933932576710770832),(109,125908377215129),(116,125908377215028),(128,262462935697620345009482309662),(129,85772108496949),(130,954848891298807869),(131,6936696433976968110220),(132,69823915677937673894011027),(133,1753212),(134,8560329705969767465092),(135,7748434234164989026331),(137,7637744768021773295756),(151,26296055177628833498177540),(154,84122639949876),(156,86321663205428),(158,117107988783156),(159,60147638608557099930869782),(160,86321931657268),(162,84122639835188),(164,117108257234996),(165,86321663090740),(167,51083019525953785663881302),(168,117107988668468),(169,567040920967349499863187300388),(179,257511175503508768520681955336),(180,8191345248066774179987),(182,118211795820703),(188,5866771763603994419320),(189,999917878961758355),(191,1040435979473903751),(195,7895918115861831000198),(197,32154218092820564943392167222132992806042644660230),(198,299484210213223333887750577621363996172296),(201,972895731106521223),(205,17614238573113873849913672600012554271),(207,64382088985431893978685492),(209,117108995465268),(212,15385147562959034818633),(213,4237620758465098451033610514185888561751359520),(214,117108525670452),(216,63140865363454452717487103190998990864),(222,7969822190145161552008),(223,534855084150575985353580265617),(227,130857119236286),(229,127008492937417),(232,8080529676185585819798),(233,4464580493531446640672),(234,2150158270771006149771421596925961),(239,995397782834733202),(241,4612100385331260817440),(245,67102393467518591308046478),(247,8191322758105713942663),(248,269902968788186869195566759980),(249,467994533489602041545992814728),(250,968391031363002488),(255,999917329072046230),(258,5760432127447098322723087904333844),(265,4361245489508903837087314719416453),(266,1031441426482274452),(274,10330361345906179227665),(284,711654512695975969),(297,1004424227301474462),(298,127008962699465),(301,89464348029149190027550728),(306,881497936615941439803562860549),(307,881501563393400291938766487556),(308,10773348923201055662084),(309,49187358565167906820731697376048496644),(310,95119098552372),(313,92919806599220),(314,125905424130100),(316,95118829854772),(317,125905692565556),(319,125905155432500),(320,774711505958502453),(322,1026913085091250229),(323,124258908225708),(325,2150190453584585897409895756611588),(327,1324114368627269638),(329,8121049174),(338,127558852731087),(347,6491158440816030861591282790416409),(348,69518843001056065634082845),(349,10330469437794794242065),(358,257520848017045989606123896840),(360,240188780772654411993527296020),(361,207993875794555023565875363844),(362,981902929958609095),(363,17614096561584327188257083269163991089),(364,1436706559140151340),(367,732949363142068955020605325318),(368,12685009052),(369,65592158710366119300235431),(370,12483674284),(372,96725429056282854917668884),(373,517249969057446105599272303691146228449284),(377,563003286044024861),(378,1639370194458083389),(380,12819341489),(381,12617996332615759814681),(386,80273342496855),(387,15906668685),(390,732891939054826197901163962393),(392,881519697280694527320983674912),(395,105015844151461),(396,515045321926098099812703469702),(397,96217536315444),(400,8781695140107338227888),(401,101165137297460),(402,137453853163692),(406,4665489063924366819391797042790548),(408,1012719580152844817852717539348),(411,122609975427102),(412,6235706646177697013812),(419,4464580475937247068192),(420,1466420),(421,842263300809064500),(422,12013690932),(425,8052809881137044388154088483864581),(426,1697903792789823493),(431,11363757328497979400217),(434,4464440867097980248089),(435,19647332235236435579551764),(436,936862535235502239),(437,846777896962129972),(438,846777896961998900),(439,828760198978109492),(440,846774597487591476),(441,846777896022474804),(453,12416524340),(454,12416393268),(456,6936736970222039244852),(457,101716101103669),(459,19647332235236435579535368),(460,14905446628855839596585),(462,1044962122311327879),(463,66497266479428222669914165),(464,69823805015477732058120342),(466,711647912404721697),(467,71335183677961896652873934),(468,262472003637517751443241058334),(469,89464347903039054343880711),(472,240188780329932554224498057238),(475,20771337609743357579739415999789916185),(479,11806208965891655467037),(484,127558852821167),(485,27916708835987006487536650135212859414),(486,24483625863555102978187268),(487,88556251396616849887117316),(488,103915459944500),(489,15973728443),(490,12684853301),(492,972895731307806868),(497,174826644299806),(498,12986944727088862855199),(500,12819202207),(502,8191196629828961018006),(503,801736952080752790),(506,67102245952114446658879623),(510,8194885793539350070424046468931616),(516,80273342496835),(517,69293717437775136845556782457072238664),(518,517282369375194297971451155817807286337568),(519,108311694327940),(520,109411205955716),(521,116008275722372),(522,124804368744580),(525,12130544221903226470881691335905116169),(527,262470492295739760873408970758),(528,1603336997580382213),(529,563005484933226573),(531,3209972179399069605907),(532,11953940561512800755716),(533,11953940565911115702276),(536,70125667467949770584162437),(539,1044961020786090036),(544,534854479835226631924347887669),(545,1026932878649892996),(546,574473094970082794893888102536),(548,257520848090864494397089906696),(550,3468379739159299039239),(552,1265580219130355732),(553,12027736550504854511622),(556,1071981519777022111),(561,66498779337617298539855896),(564,1035941177416278150),(577,8117540287062052216884),(578,126457260597391),(580,6004177620505584309317721861259305),(581,7859069666459330330664),(588,99135754491495030974652441),(589,1044962122311262409),(590,7707625164623959286801380151754756),(591,4612100385331193577503),(592,12986944728737727643663),(593,15053020595190753755202),(595,124809469616318),(597,208915598762037),(600,309515538592784010789588803604),(601,120406322233476),(602,14020088499304699371552),(603,1387164214124421140),(605,6653432566578965862610439078215684),(606,15385147560759206092853),(607,32946918298147842523758608),(609,36573843402994766265679903),(611,8701401335782853755795872046882841),(612,113954688291365544941494313),(622,8449464570853513150516),(623,8117504253867792375965),(627,708130115216726802933680914454),(628,871608923411475773052359835680),(630,7933005262641651941521),(631,1076480171736342663),(632,7637744768020833730696),(635,125908443381812),(636,1076479072627450006),(637,14647043593583743614985),(643,309515538777373061912037949457),(645,8321925144),(646,2535563672762438451610998977085456),(648,534852666298923245296348700805),(654,999917328065257639),(660,37782658519626953905217568),(661,855776299318444182),(663,126035128763687424691183637),(667,4612100396326914007069),(668,901323111316264702221071253524),(672,1130522268021588116),(677,959348643239788596),(694,15385147565158326566997),(695,3925099952609621026552091478920976908415139868),(697,1040453574143418569),(699,67103426741923787264565398),(702,1017936126030790834),(703,5645361291824506896504),(704,1040449725718405317),(706,123314344747336099095494722),(714,12986944719391476154397),(716,402911604102222175156457729655256865980422),(718,1035948325315731656),(724,29319661219451688064376857),(731,927837191354343567),(734,1393940871415209480194240137420358345258434585),(739,479138343962291102634094280808997119688736),(740,67405658192317795200655400),(741,10330559509787811454981),(742,119860794826872),(749,15436906723),(751,68916741670850387210559620),(754,37782916828106975731023932),(757,15436791929),(764,8154393213123393847432),(765,1071983720276877513),(768,117659019452456),(770,14362673192),(772,105015374389413),(774,1035953266943271017),(794,11806208975238309601309),(796,1878069770868924493),(797,52780048039960),(798,94568268873780),(799,689133213205659700),(800,8523368653936024666308),(804,114861382656080365515874348),(805,84122707066932),(810,563016480854868028),(811,972895730502197383),(813,959348643239198744),(814,7674633752569565028488),(818,117661166936136),(825,544749234256599736110021771316),(827,1777731),(839,27808430103909514592354336),(842,14499438108649850052614),(843,11806479192864413949969),(848,118211795869897),(853,517282369375186869726752533728843304239136),(855,1751936540138848260),(856,229254349103124),(857,206716306792489),(858,1787965337157812228),(859,563000535318700052),(860,1751958533056086060),(861,1823994134176776196),(862,983009019136208714960300400665),(863,1842008532686258180),(864,84122774044758),(865,229252201357332),(866,231453372358724),(867,1769972931565568044),(868,3514653),(869,3547445),(870,14352044320389790793794),(871,49183545467200383874201322732220628996),(872,4612122919272316141597),(873,619039843300095640392799936662),(874,4612122919274396745760),(875,563003284097843229),(876,3318029),(877,4612172442925433061408),(878,37782068079683264107937804),(879,3481873),(880,11806479192865621934111),(881,10773348927599706152964),(882,122609975918622),(883,1004420928631373854),(884,3318037),(885,3350805),(886,3910993502291873857566),(887,3252503),(888,104465953898548),(889,262470492037476332793191841836),(892,3449113),(894,3514649),(895,3547417),(896,1004420927825969182),(897,3318043),(898,27807507699133690547486740),(899,8228148686214093226150),(900,3547421),(902,3547423),(904,3252517),(905,3350821),(907,3252519),(908,3285287),(909,1040453574143320214),(911,29319919527907518755242016),(912,3481897),(914,3547433),(916,106390084249001693230407705),(917,1783483730447679532),(918,14942340130748496445506),(919,1819512527466643500),(920,1842030525603495980),(923,8781690633208638980265),(924,122609975451678),(925,56825417196149820548546612),(926,103366442385460),(929,1697903792319922201),(930,118209849475231),(931,257511174986999934456344789009),(932,9224335917139552092294),(933,4464580457792821968916),(936,92919001309236),(941,3547457),(942,1513259508011958288),(944,8117535783463565893684),(945,3252549),(946,3318085),(948,12987070831177568526368),(949,3252551),(950,15385147562956887072809),(951,3449161),(952,3481929),(953,3514697),(955,21542936680),(956,3219821),(957,14610298737421724516418),(958,4612122919273993863188),(959,3318097),(960,8117535783463230349364),(962,12987070831176427241489),(963,12987070831177568362525),(964,4612122919273994092576),(965,1071984270167023791),(968,8523368657784918974599),(969,68913383944534828870344764),(973,29319845718415974894657558),(976,80273342496875),(977,99135754568056224505602065),(978,12544348975607361216585),(979,756685010740740136),(980,1026900988382969956),(981,959376132037197876),(982,900800198816596040),(983,954843394345042004),(984,122609976574072),(988,3514721),(989,80273342496832),(991,3416421),(992,3481957),(993,4464580475937112850464),(994,1391669466240679972),(995,10367538570177045381128),(997,80273342496892),(1001,963850593599782998),(1002,1035908187637710950),(1003,684627416702812184),(1004,80273342496864),(1005,69823509822540949578391616),(1008,968391031362986036),(1009,2629913),(1010,108312969494662),(1013,657604719426961424),(1014,1387164214594281513),(1015,229256563753020),(1016,85766269542453),(1020,1026930674324283433),(1022,725163654659670032),(1025,2150098845719631791801134525636612),(1027,8781713156154913759408),(1028,15436791928),(1035,1711436585125814331),(1040,7933032301282316247190),(1042,127000304418868),(1044,186922681524277),(1045,1878056573977665577),(1053,99136381775375726545518600),(1057,1130504672009945140),(1059,4612122914324513988633),(1061,10920940888539839766533),(1062,119860593524856),(1069,563009333559468052),(1070,10920940892388331790341),(1073,127005942497455),(1075,4612122896730717134873),(1077,66499000721093323551645828),(1078,711649014467035166),(1085,4612172460519162552345),(1086,10268672052),(1089,15436030048),(1091,1040449724912705683),(1092,20251647521559262446026768),(1093,15385071003414905135145),(1094,15053034108739421585474),(1095,127558852845743),(1096,91269733990452),(1097,1130525566757953686),(1098,50779496524210751244927001),(1099,3568263527607189246879915393821370851401130001),(1100,1040457422434017446),(1101,99135643833552435346219033),(1102,229253879308365),(1103,4021714505177957179396),(1106,66497118927995281001840693),(1114,127007083511974),(1117,13909408034862441865241),(1118,1878069770600488980),(1119,84122774044792),(1121,126454038732824),(1122,117657945710616),(1123,14362574876),(1124,104465953792135),(1125,8191129075284660371601),(1126,1035908187637710969),(1127,10330568516987066195975),(1128,126458199482470),(1129,126457259958344),(1131,8781505959783715446919),(1139,3579060206902842753046),(1143,101167016542358),(1145,4464580475937247166496),(1147,103915527053364),(1149,1531292599292960788),(1151,8412616104406569263134),(1153,8412670170691841892436),(1154,11806353092076257116189),(1155,32947139744644019507281964),(1156,1010191112170186327141122588703),(1157,954848891298914397),(1159,80273342496888),(1161,1026930674525741161),(1168,15504023750),(1176,1564844),(1183,1387177408666705956),(1189,14610298723676822274079),(1193,69520835587228885514125462),(1194,10671562804),(1198,940944446718610369150523506732),(1202,15504023718),(1204,99135754523020228232028167),(1206,7969961829225025052831),(1207,3568500365629846266118971612470086499058311193),(1208,828760199582089268),(1209,6383316631413488566420),(1210,12618009843414641926169),(1211,11363577191111498047513),(1212,1040450275608510671),(1213,3383639),(1214,3416445),(1215,101166613708852),(1216,4612140935322375135264),(1217,1071984270166614182),(1218,544759509646406076895413289100),(1219,972895731106177177),(1220,65288783462737805420044340),(1222,977365239832674376),(1223,977347095474798616),(1224,125358687854692),(1225,53199193175658590463164552),(1226,29319845655362830996938769),(1227,972894630654926900),(1228,101166211129494),(1229,101167016435862),(1230,3416405),(1231,127008962699471),(1233,101709120864280),(1234,2892097),(1235,2398355985748044578848),(1236,1040449725517078681),(1237,3449173),(1238,534855084593338399711531925639),(1239,20771215902906334981634086399901933593),(1240,1035953266741813344),(1241,534854480019500388186961190964),(1242,7933059331129169125523),(1243,67101249760377172994998414),(1244,968375086901174407),(1245,968384434159108228),(1246,860280448097615924),(1247,35187861995544),(1248,129757876101316),(1249,1441256888481480736),(1250,97867676246166),(1251,101715093651496),(1252,999917878962102407),(1253,70126220951342822477824135),(1254,3416373),(1255,8449568153646620778548),(1256,29319919505397767626555414),(1257,977365239832690760),(1258,7969952819276588228755),(1259,986374640124461203),(1260,1071984270166769833),(1263,2398346974700163596320),(1264,3449209),(1265,968378385436033183),(1266,20106723552424035064771149813984206852),(1267,66525352976425),(1268,8296198800007900205067312054804486),(1269,9224371956933029240979),(1270,703187724824897537175839735820),(1271,563000534983155732),(1272,563003283292266521),(1273,783720903834050612),(1274,169882935853116),(1275,1711436584387575837),(1276,1017935026518900883),(1277,7969952819276588228756),(1278,64987179116064012466552977),(1279,15089999660526313381934),(1280,1589826197825953833),(1281,209460992057380),(1282,65289410679057909577621637),(1283,7822068051783042080809),(1284,2535558721303479567159450793091080),(1285,876630),(1287,1035937873780482153),(1288,8560262140434176311432),(1289,8560262144832491298952),(1290,563000535318700068),(1291,563003283292323869),(1292,711652310518341665),(1293,118209849319476),(1294,66498484090639526938181777),(1295,7674633752569565028492),(1296,37782658542155949306093600),(1297,7859141735599918260276),(1298,53198639737299335484866695),(1299,959382182504931349),(1300,208923115102268),(1301,4612122919274463854624),(1302,4612122918174146920480),(1303,10330505479785952739345),(1304,101166076821556),(1305,229254349103172),(1306,3925366737142386083887481578132847604015636511),(1307,89464348029142593159110694),(1308,1022420481855488052),(1309,29319919527907518889558048),(1310,1026930671908069440),(1311,8486529181490973843486),(1312,2398355985748044546068),(1313,65289853509024612403519621),(1314,16845750444),(1315,17614096554156082120596519043035627536),(1316,1261090910939324424),(1317,968361341596360756),(1318,563009333223923780),(1319,4612100396326712680473),(1320,414377898989232148),(1321,36573843402994766131306513),(1322,562996686692261908),(1323,4612122914324849532953),(1325,14647012049144898576388),(1326,1035953266741813289),(1327,10330613552982870114321),(1328,465521675725584822268471689356),(1329,1531292599292960836),(1330,381133864946563473257242248670869387993113),(1331,103365100077108),(1332,4624934147632914851794180778467380),(1333,13134644787616005333065),(1334,7674561691126296838279),(1335,14352044306644888551455),(1336,1044961022799282245),(1337,4624934140076169104380334099824692),(1338,797224555756265524),(1340,120410818732189),(1341,3726571094801333297157),(1342,65289410679057909309022260),(1344,3434484919370786177160433809689903797452718084),(1345,71333560125763489279221905),(1346,756683907134595081),(1348,29319845686869884097691656),(1349,85768416796697),(1350,227806659411078104409348145160),(1351,12987070831177568067609),(1352,1540314091997552710),(1353,1265567024655278121),(1354,130856582103199),(1355,176480005619772),(1357,1261089811427696662),(1358,8560320698775009263749),(1359,180758892994059742028757147670),(1360,10330505466592283009046),(1361,968358592548855860),(1362,137454927200415),(1363,10330415389651463372805),(1364,89464237222577360865640456),(1366,62870636653085369849487502),(1367,8052809879020944493906429049200644),(1368,7674624745370176069774),(1370,169335864131637),(1371,89464237222577360865640473),(1372,137454121820307),(1373,15089819494548301324294),(1374,117108659953811),(1375,130856783405215),(1376,127004800712744),(1377,235299515310100),(1378,1040457417802956932),(1379,574474001627545014367587459225),(1380,68725181423645),(1381,137454927200428),(1382,122060220833945),(1383,11806353092076122742801),(1384,11806479192864883712025),(1385,113260906135695),(1386,89464347903039054343880729),(1387,1878069769794920477),(1388,905307647540011128),(1389,2150128559605231334346751075393563),(1391,66497856833787026402869393),(1392,8560329686181108613286),(1393,196271215050812),(1394,118761685827731),(1395,66498779337646440899985460),(1396,118207634505848),(1397,11806479192864682352657),(1398,896317492863058052),(1399,12986944727637813633041),(1400,69521204589670399953018932),(1402,65289927187891973176582196),(1403,8486403079601895841820),(1404,703177750965524787600768081940),(1405,69520245219349387025907865),(1406,1035937873579024425),(1407,871611341004838065631303827472),(1408,564565947767651439914572292244),(1409,103365435752500),(1411,8523355129939579273244),(1412,69823915592342886385786932),(1413,84632186611108023470596116),(1414,10330559516384881221654),(1415,70126220951342822947627143),(1416,1015895),(1418,119860593524860),(1419,981900731069595794),(1420,125904350126132),(1421,7969961797884849471620),(1422,1711498158917820469),(1423,564538440425052069116923682841),(1424,104464947265588),(1425,1035913683047817277),(1426,5608481308422950846488),(1427,1130533264211607716),(1428,990910129817288852),(1429,125355601207437),(1430,12986944720490987782175),(1431,2150098845719447346883892655210500),(1432,15503999145),(1433,15504023721),(1434,1531277205459083284),(1435,127006881947814),(1436,120411020517574),(1437,127004935634996),(1438,102762421323924269040902169),(1439,8191322737215597158545),(1440,106389051208803469509255191),(1441,10330361346456203501573),(1442,12986944727639021322271),(1443,127008761258182),(1444,1711436584253612092),(1445,125906699231284),(1446,13023964332519596982357),(1447,25994340227052891329839108),(1448,194067829268500),(1449,12544240884268098854917),(1450,1711436585125814325),(1451,65894427121817113412665477),(1452,10367633169960086642720),(1453,12986944728737324933137),(1454,1531277205727518788),(1455,1040449725718405270),(1456,92369446215720),(1458,7969961827575354613913),(1459,12818808862),(1460,12986944723789791436832),(1461,17613609744133712665672854680073576454),(1462,3088713),(1463,307041168527758110209454997532),(1464,6789185535630768283700),(1465,4464580484184322637832),(1466,108313439338637),(1467,127558852591782),(1468,4464580495730469937225),(1469,11806208975237504294929),(1471,972895731106570441),(1472,963856090553565245),(1473,1035937876733272169),(1474,8818480503926320889992),(1475,990910679572783251),(1476,1387164214124249093),(1477,62871559003799854209179781),(1478,999917878962176153),(1479,4612122919271846379549),(1480,4464580457792821952520),(1481,118207633948702),(1482,7932996253789706584092),(1483,12483698833),(1484,7969961822626411495577),(1485,12987070831176964505632),(1486,25502244924),(1487,118209849376915),(1488,15436054649),(1489,8486470664937689784454),(1490,1031408437240463412),(1491,569517707998579934010404946054),(1492,7822320299544079278120),(1493,137454457438398),(1494,1337626270712234020),(1495,15975317252734615683097),(1496,89464348038143194538647559),(1497,50780529785106249844572200),(1498,968361341193584760),(1499,186923151433795),(1500,1040424433192435764),(1501,127558852821190),(1502,529902414494705247877689942041),(1503,8707894651364685422644),(1504,62870636653085369849487496),(1505,455615737301259474853547188276),(1506,968378385436033159),(1507,127008761372873),(1508,12986944724889504325663),(1509,1062977070912282788),(1510,8080529675635695755414),(1511,262470492148165809933201719312),(1512,55616491367525793297211525),(1513,972895731307823254),(1514,8486358059002610696360),(1515,15436021847),(1516,999917329072070806),(1517,17614096554156082120668585983056642079),(1518,114859759342597481028755488),(1520,2213847997219260776468),(1521,118207634505852),(1522,990910679573217413),(1523,999917328870719647),(1524,8052809881137044388154088483897365),(1525,1000352269719158943043914375200),(1526,89464237222577361335427080),(1527,1531292599292960835),(1528,96718677692073663508422681),(1529,1878056576125411401),(1530,8117540287063193264261),(1531,118211795476633),(1532,1711436584052072507),(1533,8597146621932096512134),(1534,5756068781163868618805),(1535,1387155418836803613),(1536,1884247),(1537,7859159753297231028276),(1538,12544200348022356475909),(1539,7969961830870466764935),(1542,15436030019),(1543,983009018693486852242999001106),(1544,972895731106570390),(1546,981897982156013608),(1547,972894631594926228),(1548,4706088545755149238312969694134405),(1549,237502900961340),(1550,12986944727638753157151),(1551,7674683292164526555269),(1552,999917878962176135),(1553,137454121795636),(1554,66498779337646440900501652),(1555,10330613570575056158737),(1556,1387144422915022868),(1557,14314894102872073764880),(1560,7969952819276588228761),(1562,101166211055668),(1563,70126220901798828529885329),(1565,1071983719337238694),(1567,527425932572828993108897931316),(1568,120410953269398),(1569,1531292598890307652),(1570,7563957791726800871560),(1571,229256563695693),(1572,896317491185360948),(1573,97866601717799),(1574,1040457422366949576),(1575,120411020517526),(1576,711647912471830561),(1577,27918278760),(1578,1878069770600489028),(1579,14020088505352482988085),(1580,544758907139044796178082349176),(1581,66498853138133532540117032),(1582,7933005276386017091719),(1583,12986944728737324982289),(1584,104463873523764),(1585,14905446628856040955950),(1586,8560068465856640852101),(1587,1878069770264682541),(1588,65894427067769522454855813),(1589,66801084593037189833793576),(1590,544758907139062834766384636038),(1591,1062977070777532485),(1592,1002763471934474052088797610015),(1593,786519),(1594,1753184),(1595,14362288224),(1596,66498816244650335406325908),(1597,1711436584052072493),(1598,7637807818416556523665),(1599,1022438075987951764),(1600,10330568530181138620424),(1601,1585320401457225760),(1602,126455112474664),(1603,8522832658500157775897),(1604,977398225181523992),(1605,707149264137011320),(1606,8781695141205238923414),(1607,900799098633592913),(1608,1071984268623061157),(1609,119860593524832),(1610,10330469431197724491796),(1611,99135754568063921825587268),(1612,122060287959187),(1613,8707908163811694452869),(1614,1071983719337238697),(1615,999917328870744217),(1616,119687567288493311217205314),(1617,125902135156788),(1618,707149264137011296),(1619,106390084249006641368277023),(1620,990909029500002437),(1622,871608923411475771952847912968),(1623,12483698857),(1624,980480551227337207140613373983),(1625,15089914069593136472110),(1626,70125630574459423940616337),(1627,968375086901149849),(1628,11806353092076256960529),(1629,17614096554156082120668585983861948447),(1630,38552257057166784516012851275624415285),(1631,14832795855),(1633,15089828501747556081668),(1634,37783396443433098956505117),(1635,121510666313884),(1636,7969961814928219381896),(1637,1711436585125765173),(1638,702645112807268373),(1639,534850246823776878918754173062),(1640,229252201357348),(1642,30527775292244086824968224),(1643,3568289390562598732611920067987327424508715033),(1644,11806353092076257017881),(1645,57128534180344007165771912),(1646,1711436585126027349),(1648,7933032306780410945641),(1649,1035941177416278183),(1650,8782540869556344792471200375939080),(1651,569512871704852527901645709457),(1652,1071978769856970924),(1654,1878069767647240212),(1655,67798335410197147198151780023988142124),(1658,428359293447726618612752400430),(1660,2150175607069896720337864199553028),(1663,10330568530181138620436),(1664,66196547657539709675143308),(1665,15435825239),(1670,10330613552982870097937),(1671,1076464776895651990),(1672,127007486189734),(1673,837764099362381959),(1674,702614322790277145),(1675,1026913082138239072),(1676,8412471985919958523928),(1679,18135842811238431282331656),(1681,8191129075834550403214),(1682,129757876101284),(1683,1873533183275270192),(1684,10330361346455935041543),(1685,1040429382202810518),(1686,71334740861516989099909265),(1687,1387177408263987241),(1689,138001461330070),(1690,702645111263600673),(1692,8486204919017993052181),(1693,1026930677478531177),(1694,124807321944214),(1696,8486529178192438960152),(1697,8412417925680926089244),(1698,1035937873579024485),(1699,1035953272043544681),(1700,124809201172684),(1701,106389051217816168939388937),(1704,4464440851152645595156),(1705,122105418783588687511167017),(1706,1000352269719158944143426002976),(1708,67103020796430335752716433),(1710,15975119076206586167301),(1712,8449599695888791535749),(1715,89464347903048400192700433),(1716,1031444175731146949),(1717,36573843402994766265679897),(1719,10330505479785952755729),(1720,75566055071188231870718099),(1722,10201260056),(1723,959350843269759072),(1725,12986944728737795022865),(1726,15436030016),(1727,900799098364567561),(1728,84628017435291377369079833),(1730,14832754844),(1731,2150158270771006118245676664365097),(1732,1002763471934451529142858489922),(1734,70125556787483128968192145),(1737,10330415394599735599109),(1738,12986944727088997072925),(1740,15089733919008555704326),(1742,1044961022799651021),(1743,1035953266741813312),(1744,1026930674324283456),(1745,1035937873579024448),(1747,8486403077402872586264),(1748,117661972242516),(1752,99135754459968181027012613),(1753,8781505959233355628593),(1755,14362288192),(1756,62644372528673860516952405679890702344),(1757,2150158270771006118226982751887364),(1760,1022439175701061830),(1765,118210721669252),(1768,15504023687),(1769,972894631259168916),(1770,1010196854899879905402200621122),(1771,118207835963539),(1773,11806208974137992618001),(1774,1531274456545533971),(1775,1035942826683719814),(1776,12986944727638283509791),(1777,118209446723743),(1779,968389381894430870),(1786,11806208974137992667153),(1787,12987070831176427577376),(1792,127008962617540),(1793,62644372528673860516952405680494739481),(1794,995412629462950021),(1796,69219231389185426411004063),(1798,8560271153680745021573),(1799,8117540287063797244057),(1801,120410952876103),(1804,8523427206229543993549)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2745840 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad42ea87851941 0x1d0403580730f72 0x85408883611a3e 0x13fc28d850f1032) (w 0x109c1de8963121a 0x11b44c788e90482 0xcc4a0894d0a5a 0x85607480a10abe)) (q (w 0x217a118ccd101d1 0x101c194815310ce 0xef410a82310ea6 0x263c474824101d2) (w 0xcc4a6852d08da 0x95c019896b0142 0x233c6cc4033806a 0x4c45840358662))) (q (q (w 0x338470c8c148143 0xdc2074cb831a76 0x8561e8815384f2 0x35ea118c27b06e1) (w 0x2ac08942bd8a12 0x140c19a42bf94ea 0xef44fb88ac859f 0x2cb445343319142)) (q (w 0x164c2c386f318b6 0x2d5434f82ef0b06 0x1b842038401061e 0x22b445188b3045e) (w 0x22841de868b1156 0x1ecc3a98331108a 0x1a440b680e886c7 0x1f7c1b1886514f2)))) (q (q (q (w 0xcc4422868b1156 0x190c5e588ae86c7 0x2d5445882570bc2 0x1a44344860b06b2) (w 0xd8c4e688a1077a 0x16e460b8c1486c7 0x15840a18b8d0b7e 0xf9e34588ab0a3e)) (q (w 0xef420382ef16a9 0xadc596888c85df 0x9041de8b550d3e 0x171c39886c70e9a) (w 0x101c18788a31166 0x9041778bf1077a 0x14aa15bc8a1115a 0x1d145f3855705c6))) (q (q (w 0x1b8443285c30306 0x3212171c3db1142 0x109e34588ab0ae6 0x175464182cf05ad) (w 0x229c21385ab0daa 0xb8c35c82b70e66 0x2fc4203830f05de 0xf9c41183930482)) (q (w 0x1fa43f3875b0f72 0xef4198884506c6 0x22b445188b31142 0xade34588ab0a3e) (w 0x2c1a167c5bb0b91 0x147c578838d02ee 0x1a2c45581e10ac2 0x2d8434f42e3856e))))) (q (q (q (q (w 0xadc2b089b305c6 0x1a2c455851f115a 0x13f4067880085c7 0x3140e984ff0a12) (w 0x22b412080e90cbe 0x22ac35088a7059e 0x352198cc150d16 0xbfc3f283e90302)) (q (w 0xcc42c182010f02 0x2284171882314ce 0xb3c15b8a4b035a 0x35660a868b1156) (w 0xda407485130795 0x1e040aa8551082e 0x229c2c182190a7e 0x147c350833107d2))) (q (q (w 0x6b445688a10482 0x35c34588ab059e 0x3541e888f7182a 0x3561718823056e) (w 0x1dcc07987a31001 0x1f0c06987e70652 0x1e9c01d83ad0d22 0x135c2668a691a76)) (q (w 0x229c20b84390876 0x3542d087610f02 0x208c45082410a3e 0xadc52588ad05c6) (w 0x2dca01dc68b1156 0x10e454285091a76 0x1d843c088a7082e 0x22b434588ab0b42)))) (q (q (q (w 0x2db43d140d39002 0x105c07480d58d22 0x22b43b08781114e 0xcc2100c68b1156) (w 0x200406982010b06 0x228415b803b048e 0xee53c82e31046 0x15740098b830189)) (q (w 0x229c00681850886 0xf444988baa81a7 0x1f946b08a670bb6 0x35c461180d30966) (w 0x12bc25486930b72 0x6b4411851f115a 0x34e34588ab0f02 0x344333837b1b65))) (q (q (w 0x23dc2ae87c31262 0xdbc06283ad07a2 0x10469d8c1514ce 0x90428f8d610876) (w 0x6b445688231142 0x22ac3c088a70692 0x3a445542cf8d16 0x372c2ae40e98d16)) (q (w 0x22ac3c0851f059e 0x22b407480c50d16 0x114a167c8a71046 0x1dac0ca815b0d12) (w 0x161c011877b08de 0x16ac2e88c830baa 0x1bfc3dc8b2d059e 0x3a434887e90fce)))))) (q (q (q (q (q (w 0xadc34588ab01a6 0x228401d88650482 0x228c45682e31046 0x8e06e88a71166) (w 0x299c1bc827919d1 0x3443d388f71446 0x157427e817d030a 0x16fc289865f018a)) (q (w 0x16842cf8c1501d2 0x22ac0d6851f0046 0x208c15b83490d16 0x8e45388ad05c6) (w 0x160c2cf80e903a5 0x34c100403b915a 0x8c40085090076 0x228412082b7114e))) (q (q (w 0x8e45682e31046 0x22ac0118c6b0ec1 0x27da011c2b70d16 0x22b4011884516c2) (w 0x15cc34980e88047 0x22c41ed85ab1756 0x1a2445086d705e6 0x1a2c45588ad0d22)) (q (w 0xee01187f313c2 0x116c7028ae50f4d 0x147c2af8c5b0326 0x122c6b087a6818b) (w 0x167c34985b913d6 0x31469d80e91ba2 0x22c4348860b054a 0x278401d88450d12)))) (q (q (q (w 0x1a2c45580230fe6 0x3da011c8b71172 0x1e9a01dca6d1766 0xec05580b107ea) (w 0x5c40b483ed172e 0x1a2445b403b8b86 0x163c5278012818b 0x2284069c0231152)) (q (w 0x22c441188b9115a 0x12f458440dd818a 0xaf428487b303a6 0x163c45b88a70486) (w 0xea074c0231152 0x92c43288ab09fe 0x211465385cf0d16 0x4c25e8ac90f66))) (q (q (w 0x22b42c780e91002 0x22c445b88a11172 0x37401188a9018a 0x272c2778b0e8077) (w 0x17645728e0d0f4e 0x37622d85fb0c46 0x158c41180d31171 0x181445688a101ba)) (q (w 0x34e06288b10076 0x1a4c620837f1755 0x226422d80d30b72 0x314458803b0c0a) (w 0xdf434986868077 0x17642d585250aba 0x4a069c45b1132 0x208c45c858f112a))))) (q (q (q (q (w 0x22b406980dd0ac6 0x34e01188a90076 0x26ac3278c6f0a61 0xf4c45287f305ca) (w 0x2bbc400824b0d3e 0x208c3d988450222 0x12f456483bd0d6e 0x16ac009878b14ae)) (q (w 0x22e42c788a70076 0x228432c80231152 0x6ca01dc8ad01a6 0xea040c08102ea) (w 0x141423b403b8c42 0xb5c66b40d38832 0xec06288b081bb 0xdc201dc8b70c02))) (q (q (w 0x5f42ae40c584fe 0x182c53840e98a4e 0xd64348853104ae 0x176436589e11356) (w 0x1a7c45887f70fe6 0x8c45483bd0d12 0x228401d8583116e 0xec34480a08077)) (q (w 0x103201dc8b9116e 0x102a050c4e5077a 0x5a6588899d12fa 0x1a046a48515158d) (w 0x2ce445a8bc70b7e 0x189c22d85630396 0x80645b8c8502eb 0x1da42d581cb1909)))) (q (q (q (w 0xec457858f169a 0x22a445088b70482 0x80441188b90046 0x4b45c44201915a) (w 0x1f7c62a88b884f3 0x2ea445b8d3b0d22 0x22a4100803b115e 0x138c41d40238046)) (q (w 0x39c203403b88fe 0x8c45640e581ca 0x187c1d540238c0a 0x8060a6821281cf) (w 0x84e0c2829b07dd 0xa6e41a86191059 0x231215bcb4b0045 0xa5c59b882d08b6))) (q (q (w 0xb3e41a8d190c32 0x8c5e3861f1059 0x1a2c2ec8b331062 0x66a167c8c3059e) (w 0x29ac0cdc5c7165a 0x2c944dc88c485c7 0xd2440e838b137a 0x189c28d8c9085ff)) (q (w 0x101419582e28663 0x1f9c3ad87bf0f72 0xecc34887e90fbe 0x8c41984c3045e) (w 0xf6c41c800705fe 0xb9c1f9881f104e 0x4c41a82cf1262 0x1b5c41942e39186))))))) (q (q (q (q (q (q (w 0x2f1c1bb8a3885ff 0xb8c4168c3b0662 0xf6c17f881d11ee 0x196449883f1104e) (w 0xb8e34588311186 0x59a0e5c6a90395 0xa2414b802300fa 0xbfe3bb8b7a82cf)) (q (w 0x32bc136838b0585 0x59c17f80230c52 0x1fec11581cb105a 0xf6c345883105c6) (w 0xfcc40f83eb104e 0x59e46182cf1262 0x59c1de84c31065 0xf6c1f9881f059e))) (q (q (w 0x2640a74167904e 0x245c30c8690829f 0xb3e1248d588397 0x25f43f4875b0355) (w 0x6ae3f387b90fbe 0xdb2165c2cb0045 0x9d401142e38d06 0x4d41a6836e84eb)) (q (w 0x317457a890e85ff 0x142451643598ac6 0xda60bb831a86c7 0xdf65b483a90ba1) (w 0x27ca1d5ca631621 0xf2e32e8a751782 0x20421b6c67f06d9 0x8e443a8855043e)))) (q (q (q (w 0x21e0438022843f 0x3702163c2c70045 0x1cda1e9cbc708b6 0xf9e32c8c9d0d52) (w 0xeb41de826d1605 0x3294632814e87df 0x8ac41988551022 0x23cc10e82270442)) (q (w 0x71c43a83db07de 0x18641f38aa51596 0x151c64e84651232 0x196431489d9052e) (w 0x2cc433d8b33128a 0x31dc4a688df129e 0x2a4449b414f929a 0xf9e2d585c3138a))) (q (q (w 0x24dc2a986a90711 0x25ec1f3887505f6 0x111c2d586830fba 0x345c34886590c0e) (w 0xbee4a685d9029e 0xeb41b881ad1251 0x215412b82f114ca 0xabc2028407146e)) (q (w 0x89c47c894915a2 0x97c0d6824c87cf 0x13642f380f318fe 0x24a4321830709aa) (w 0x1cac28c86bd0cf2 0xccc195832f1022 0x253c37083e70652 0x1d6c37f87250f7e))))) (q (q (q (q (w 0x89c34887e90fbe 0x16e443a8ad31926 0x23e44a482a50b86 0x1a0c46f80230cb2) (w 0x17644a2814f1a2e 0x20cc17d8289129a 0x246217dc94d18ee 0xcc422384ff0932)) (q (w 0xddc1b886071922 0x1af44948a23035a 0x1014408832b0e56 0x1d6c37f877316f6) (w 0xecc3f487e710aa 0x253c1d683bd0786 0xf6c11388f30d22 0x71c43a82db05ce))) (q (q (w 0x345c17d8aa51596 0x252433d86830bb2 0x53c011865911f2 0x53e41988df129a) (w 0x295217dc1770c79 0x90454f41218242 0xe0414888f6860f 0x21e2198c38b0692)) (q (w 0x21fa1bbc83712aa 0xf9e1bb89550d12 0xfbe41e8a1b1189 0x86416d80c70541) (w 0xfd61f985c3167e 0xfcc1a48389118a 0x60c462440b907a 0x20f41f7838b0816)))) (q (q (q (w 0xf9c50c87fb1a6a 0xf9e10e822f0486 0x41c53043ef9066 0x41e16e83d10162) (w 0x21d2205c8c51079 0x2dc442a840d8442 0x10661c682db04da 0x8841bb868d10e5)) (q (w 0xf9c4aa841905f6 0xce4463442787de 0x25fc0b584270fb2 0x25541f3841905f6) (w 0xce61f78751071a 0x5dc1bf8331118d 0x24c1c881b319b6 0x8741a4814504e6))) (q (q (w 0x8ac4364331871a 0x4d432543918fd6 0x2554198839102d6 0x8843ff43318ea2) (w 0x255419c8331046e 0xf9c206423787de 0x21d2198c3ef12aa 0x264c5ea433992aa)) (q (w 0x2344988afb0702 0x1f640a080ab020e 0x5cc0b588551022 0x8ac1c689550692) (w 0xfbc11b83310672 0x2152083c21d07ce 0xa8402c81b30282 0xcc4083831b1122)))))) (q (q (q (q (q (w 0xf9c1f7838d046e 0xfd463a4107843a 0x21d41f989c51642 0x8741a488551022) (w 0x8cc1138241047a 0x340c49b4237820e 0x89c11b88750306 0x20ca083c1070482)) (q (w 0x8de50c8875044e 0x31d2198c1770306 0xcc420583310482 0x2eac1f581de8673) (w 0x32fc595825303f2 0x288c5b8836d14e6 0x5044318bb911ee 0xce44aa838d02d6))) (q (q (w 0x41c009821d0692 0x8bc42041df8662 0x88442a41f98476 0x2554110c1f90c76) (w 0x20ca129c1df0312 0x94c19ccd351a2a 0x54c3eb41df83be 0x90c3fd80b10e76)) (q (w 0x8740f08833164a 0x94e47b823713e6 0x1cec3ec814b02a5 0x8f412088110162) (w 0x34ac4f988f704a6 0xce411b83f302fe 0x41c0ef821d0692 0x2044115863a82a7)))) (q (q (q (w 0x168c2678aad18a2 0x25cc65f857b15a6 0x288c5b88673062e 0x8741a482210282) (w 0xc6c4aa81891676 0xb741c686f11122 0x41c0ef81530c7a 0x77e62883a482a7)) (q (w 0x88642f82331079 0x7f60e6813903f9 0x4766a8811d13c9 0x1caa115c9e711d9) (w 0x52c062423d8d7a 0x14344f484a2818b 0x1b52129c5311886 0x18cc01143179692))) (q (q (w 0xdb60b88de68637 0x2d921c8c017162d 0x92c5e843a58ac6 0xfd60a68b5687df) (w 0x38620cfc1a1033d 0x1da458841a1894a 0xc3630e830c8817 0x3122206c77d1621)) (q (w 0xe3426e4419871a 0x10ce31b8906884f 0x7c2221c3bd1785 0x158c0df41f18c6e) (w 0x11262d88448837f 0xea229c3bd0d85 0xcfc011403b8c32 0xd061a08022867f))))) (q (q (q (q (w 0x8a137c26f0045 0x18bc011426d84da 0x119e312802288af 0x8a235c6310045) (w 0x18ac011447f8c52 0xd161a28022890f 0x8a19dc33b0045 0x27c01140998132)) (q (w 0x24e0498022813f 0x8a047c08f0045 0x22c01140838106 0x9ce13980228117) (w 0x8a1c7c38f0045 0xa44011438b8716 0xa6614c80228523 0x8a14bc2970045))) (q (q (w 0x9dc011427184e2 0x25e04b802284ef 0x8a14ac2950045 0xb0401142c38586) (w 0xb2616480228583 0xa82011c2c50045 0xa8c14142a18546 0xa0615182808507)) (q (w 0x292142c2a30509 0xa8c1c940a58546 0xb162c38b448547 0x170c0ff43938ef6) (w 0x126656288cc8917 0x17b42f883010501 0xc0624c890e8503 0x12a62c78b4d1735)))) (q (q (q (w 0x6960d281a70595 0x69e3f78a2706c1 0x10543448bbb0fa9 0xd86466847f0822) (w 0x10463458b1b0fa5 0x187c3d480330f59 0x158420844ad8c36 0x28a42f944118fa6)) (q (w 0x69e4be81a704ae 0x2cba208c68b0821 0xe3460144b380e2 0x12643d444d18692) (w 0x1eb42b18b1a8933 0x163c34887df17e6 0x186c34587d30fb2 0x10443d787cb0932))) (q (q (w 0x1a42208c90f06c2 0x243c12f861b0e86 0x1ea224cc4110fae 0xc061b084990602) (w 0x243a086c4150219 0x13c17543018602 0x2adc1868bed127e 0x1f52175c07f04be)) (q (w 0xd5c31082b10516 0x69c14083c5076a 0x2a8408a82eb0f52 0x1e84204807f1aa2) (w 0x1c9428f8415081e 0x364c3ef897d0d96 0x12b434887e90dfe 0x243c3e583010f5e)))))))) (q (q (q (q (q (q (q (w 0x23320d3c4110fae 0x1a642e885ab0ae6 0xcc3d4882b1116 0x1f9c3dc81a70f5a) (w 0x1ebc25686910fbe 0x69e48787cb0602 0xd82086c47f0219 0x243c3dd8241034e)) (q (w 0x69e3ec84110fae 0x69c140c3050fa5 0x25f45a481aa834f 0x1ee42eb84e50fbe) (w 0x321c08641ab8fce 0x243c2a386890faa 0x1f6420887d7034e 0x8d46a842818502))) (q (q (w 0xc3612087c2860b 0xd8614b847f0045 0x10264898965141d 0x102408588991741) (w 0xe3c04f82c6881f 0x42c32c8c3a882b 0x1026204840f0c1a 0x19a207c38f196d)) (q (w 0x1f2c29283910196 0x19e5f180e90aba 0x27141f9882101b1 0xa5414040cb8306) (w 0xaac14b840881b3 0x1f7c0cb84070d22 0x1d044e686fd0ea6 0x8cc3448c2912c2)))) (q (q (q (w 0x2eaa074c11f0776 0x253a119c3f31a66 0x19fc1c182a3190e 0xa5c1f985470da6) (w 0x2eaa155c83f0466 0xaae1f982ab0cfa 0xd0c32885190cf1 0x11840d78b150196)) (q (w 0x2f9c1c185ff0bfa 0x19fc3498a450aae 0xa741558bab0cfa 0x8520d7c3f30466) (w 0x155a10ac67f0296 0x2be2119c55d0902 0x1d4a155c85f199a 0xcec17240098012))) (q (q (w 0x12cc51b433b8682 0x15da1c8c61d1552 0x12942a3892313a6 0x163c62b4461895e) (w 0x117414a8b988903 0x158c0bb81b91916 0x306224cc38f013e 0x1792256c00d0aca)) (q (w 0x150a259c59b083a 0x10ee28f843b029a 0x3ca26ac0c70541 0xa0202ac0f700aa) (w 0x3ce0de81bb02e6 0x6f607980870501 0x13660a6813b0501 0x137614a8185070d))))) (q (q (q (q (w 0x147c5e98c1112a5 0xd7608a835c89d7 0x13be3f089970fb1 0x176c1a8857d05a9) (w 0x160411987d917a6 0x64c21a842d1b96 0x38145fa42338a3e 0x2ce42cf886a89fb)) (q (w 0xa82281c6a109fa 0xd445cf838307e2 0x27c0448281110e 0x2260bb81b9012a) (w 0x1a1434083a10ab5 0x2560bb89a908b6 0x220a065c5c30195 0x24a449b851f12f2))) (q (q (w 0x324c0bb8c4e8743 0xe8641989370742 0xe840a1851f182d 0xe864948833126e) (w 0x14362d084390a89 0x18fa275c17709d5 0x181a287c5f702ee 0x93a14cc45f0532)) (q (w 0x6de0dc81b70132 0xcfc05a851901e1 0x6ec498845f849e 0x35dc04384dd00be) (w 0x16fc5e98c93036e 0xe3c56681770b72 0x2b4c26b80f0836f 0xc6c1a282c9092e)))) (q (q (q (w 0x6ee1278517094a 0x2f4a165c3450595 0x10fc1ec4521974e 0x8ce11984ee87b3) (w 0x103c164834f0675 0x18b450844ef871e 0x13cc671442f885e 0x514139837289e7)) (q (w 0x64c01982328a57 0x147c29042338a3e 0x14ee02b8c068a43 0xb222a1c0331231) (w 0x15d61c383850c12 0xd3c1c3829105c9 0x243a2bbc8ef1262 0x8640e681cf1a26))) (q (q (w 0x9d451841cf842e 0x6ce04c81b28af3 0x15ee14b847f0591 0xd6a2bec61b146d) (w 0x1d8c2154581876a 0x169614b86028b47 0x28922d3c9651289 0x15d416345c78106)) (q (w 0xb0a2e4c2950116 0xb2a2f2c38105f2 0x98c2f342cb811e 0xf143238ae30c8e) (w 0x26c4309854284c7 0x15ac2ad4543928e 0x25422f6c46903fe 0x1428545f38d12)))))) (q (q (q (q (q (w 0xc6c32c82988bf7 0x35a42d08b288533 0x17fe6438ba08bfb 0x283a300c26d0585) (w 0x3262302c60d0066 0x17d2279cae509e6 0x35a4326845704ea 0x9f421e8b268beb)) (q (w 0x44140427d8ca6 0x1352008c017002a 0x24c0d34015819a 0x9bc06c4017810e) (w 0x4d419140938aea 0x26240de426f82d6 0x3620dec349138e 0x9bc1918891028a))) (q (q (w 0x9cc1b740d9938e 0x20dc0218878887b 0x1356480891d125a 0x1a1427a80630bd9) (w 0xfcc2ab8aa50ab6 0x10c49344f58b86 0x30d22bac8f5122e 0x181e1c58295030a)) (q (w 0xef42c781ab1455 0x1c304cba10d22 0x2dc442b46238312 0xbec1b482b704da) (w 0x3ca312c1a9138e 0x159c5c080990496 0x234c5778625101e 0x6ac1d683c30a56)))) (q (q (q (w 0x271c43e858f0ba2 0x1f7c3f387b90c46 0x1a2c0c480070d22 0x19c28e874481e7) (w 0x339c04c8c4507de 0x218440d86e51102 0xe3c0bb85770682 0x9a438887cc80cf)) (q (w 0xfbe2c787ee84d3 0x17ac3ef84bd00cd 0x8ec11783e70d22 0x624079821d0486) (w 0x6740cc81bc80cf 0xe3c2bc80d904de 0x1fcc23886c481b3 0x1a2434f8a2d123a))) (q (q (w 0x364507858f077a 0x5dc0d940f39a8e 0x1a242f58111102a 0x90c507858f0d6e) (w 0xe3c06c80f3043a 0x42033c0671a8e 0x259a079c82103a2 0x20a430441998956)) (q (w 0x67634887df133a 0xcc42e1889309e9 0x15ac2f5819d046e 0xe2c50d419d80ce) (w 0x286c34484d48367 0x282c3f486ff0716 0x1a443f387b90d16 0x74620b8c54837b))))) (q (q (q (q (w 0xeb415b87a51271 0x163c27281ab06fa 0x15d412087690e52 0x245c085893d11ea) (w 0x1ee40ce81bd1062 0x1f7c3f386ff133a 0x19c34586910fd2 0x6f652b88c2833b)) (q (w 0xe6c219437d941e 0x79417684cb061e 0x1c244f68401080e 0x306c42d8af70eb6) (w 0xeb4148811111ee 0xd2415b85e50af2 0x3514305838b02a6 0x283c2c78d4704ea))) (q (q (w 0x19e033819d06fa 0x242c08281ab0ba1 0x4163f387b911e2 0x19c0cec6891259) (w 0xdf62808de080cf 0x19e44180671af9 0x21821cdc38f1991 0xf821f3c83f01d2)) (q (w 0x9a432442d985b2 0xf86067801084d3 0x1ee43f486ff0085 0x1d140dd40438fce) (w 0x11141a8813305aa 0xd040d282710126 0x2242bb8c4f0636 0x27c1c781770736)))) (q (q (q (w 0x42049c0670ac6 0x158c1d28171189e 0x69612388148267 0x2e820ddc68910f1) (w 0x220c6be88c314ae 0x1bb2049c19d0126 0xef408543a5861e 0x2f3463e801088e3)) (q (w 0x8ec08244cb8492 0x17aa082c8db10a2 0xf0c09040938126 0x22420c84448243) (w 0xe2c04f856301b2 0x106627280dc81b3 0x1ee4370876907ca 0x1f7c3f3875b188e))) (q (q (w 0x163c34881d30fd2 0x54c4b0883710f2 0x240418d80d90366 0x19c2368689128e) (w 0x35f43458a0b0126 0xa4447b44458bd6 0x11ac13a82b70bca 0x230a235c38b0692)) (q (w 0x19c222860b01b2 0x108c06e40d98126 0x13942b687530dc2 0x2d3425483e5194e) (w 0x163c344890112a2 0x282c51f89b10c1a 0x11b40d9815308d6 0x19c04984450a8e))))))) (q (q (q (q (q (q (w 0x81464a442381b2 0x1d6c37f8709120a 0x34e443c858f1836 0x1a244a388591646) (w 0x108c19c81b31742 0x81604980d90312 0x13045e780e10329 0x1da45cd85b5040e)) (q (w 0x7940e288bd0f66 0x1b7460d86ff0e12 0x212454583ad0222 0x11ac15b857910d2) (w 0x367c2c781b30716 0x235447288df11d6 0x19c23680d9040a 0x19e2f584450126))) (q (q (w 0xb02049c23b1b29 0x24d206cc37f05f2 0x19c0ce4105820a 0x2204114883e80cf) (w 0x7161ab85328367 0x236447081a911d5 0xbdc4988ae0840b 0x27c1c784150592)) (q (w 0x2592164c297090e 0x103a17bc067052e 0x196419cc2971306 0xdfe41f806708fe) (w 0x260c0e385530711 0xce40b38b770c06 0x11fc32c837f052e 0x10c348433980ce)))) (q (q (q (w 0x244449289131102 0x180c4c1814f1bc6 0x11fc32c8a0b052e 0x1692021c1890a8e) (w 0xbdc0218a57029e 0x11fc32c83390312 0x2b044b2404380ce 0x6a462942f780ce)) (q (w 0xbdc470861911d6 0x10e02188d911be 0x10c32c82971875 0xcec2bd404380ce) (w 0xe040b583eb002e 0xa5c4c1838f191a 0x23140b5c65908fe 0x31d4085806714ae))) (q (q (w 0x10e0218db70086 0x48646f812110a9 0x17c432184171499 0xbde2ec82750bde) (w 0x1cf219ccc550fbd 0x181c08682730bca 0xd241c58297173e 0x10c033837f88fe)) (q (w 0x2c419f80f6882b 0x119c17b433f848e 0xdcc045818685ef 0xfcc13685e5058e) (w 0xb241c283811262 0x121c1a4838b052e 0x61e20a810a8117 0x24e40e5841d0671))))) (q (q (q (q (w 0x163c17b868b122e 0x19c04580670086 0x31d40c384150086 0xc5c65d4043882a) (w 0x37dc5f886e1165a 0x25f43dc83bd05de 0x1f7c3f389350eb6 0x90434888710fd2)) (q (w 0x20bc48a89031bc6 0x5ac4b28c3b1306 0x24a4478892f052e 0x19c46d847f0cb2) (w 0xdfc0218da90086 0xcec300406780ce 0xa5c1c083eb1262 0x22e23f83490716))) (q (q (w 0x10e02180671b51 0xb6c1f88d0f1595 0xd1c6a988f280cf 0x72e14680e6830f) (w 0xa36101823712dd 0x18c35684f90bd9 0x155c2ad867d0d0a 0xe2418f82a08593)) (q (w 0xa8217bc0630d5a 0x1a1417b431f863a 0xce61258a1c85ef 0xc621a3c0bd06b5) (w 0x158c04d8095053e 0x212446c88050166 0x266434286d2812b 0xba44a5818686ff)))) (q (q (q (w 0x1d6c36586b50d76 0x1fa40ab815b00ea 0x8a4348874b1722 0x60c33f837e80eb) (w 0x270c1c1437f8e8a 0xd241c6815302ee 0x27240a2841287d7 0xe345c680891932)) (q (w 0x8a441344138ac6 0x321c4134415866e 0x8c61e882308847 0x20ec01d805104a5) (w 0x1fc20e889b032a 0x14642e8c048077 0x454672806d0d69 0x1d6c66c80751296))) (q (q (w 0x1fa437f82411b26 0x94e18683b90d22 0x5dc64f82f70ab5 0xf466fb819a85ef) (w 0xc7a164c56b0591 0x2cb4396444580ba 0x10a2235c3e516d2 0x2f40018535096e)) (q (w 0x8340278c8302ca 0x1b2c3b186ef000e 0x1ee43ef899d0fd2 0x163421440bd8fce) (w 0x46c6ee8535096e 0x26743f486cb0006 0xf4c4b040038fbe 0x13410785ab02cb)))))) (q (q (q (q (q (w 0x1c3405e86bb0516 0x1f9c3dc846b0fd2 0x1365888a0b000e 0x1cbc0268001051d) (w 0x13638b8b111416 0xd5c64184290a69 0x15f415785ab04ba 0x24942b1804d02ca)) (q (w 0x1f7c4ce87e90e4a 0x1c23580030392 0x1ee41f2894b0ec6 0x1f0c1dd86910fce) (w 0x1cbc3818043045e 0x2c4450583dd07be 0x10c30f8924809b 0x10c30d8958817b))) (q (q (w 0x97612a896082cb 0x42c02680bd02ca 0x142c41f8689129e 0x253c11789de809b) (w 0x142c02183b904b2 0x2674414404d809a 0x253c34882530fbe 0x97408542538086)) (q (w 0x97630a80bd02ca 0x10c5888a0b04a6 0x23e42c88bb684a7 0x1bfc0c4828d16de) (w 0x1d6c20387df133a 0x2f8a145c2270fd2 0x21841a48389018a 0x144a740c58216)))) (q (q (q (w 0xbc41578289018a 0x101c1d6828b077e 0x1a443f4875b0e4a 0x89c0218b111416) (w 0xf7c026825d04a6 0x1361ed804307ba 0x378c330805d0541 0x31633e86850d5a)) (q (w 0x3141b68c9f0909 0x91410c81af018b 0x2204430883f02ee 0x1f0a129c10b0dca) (w 0xa2e1dd894f0476 0x17c212ec25d0085 0x24944ac8d3d0c5a 0x15f429a8257082e))) (q (q (w 0x11c5a7831306ba 0xa8c3768d5102aa 0x172c58681971052 0x25dc093824105d2) (w 0x1c94365899d0312 0x1f7c129875b0dfe 0x253c348828b0fd2 0x2c4450583db04ba)) (q (w 0x17fa026c04d0086 0x142c4a780431622 0x2462026c8eb009a 0x1140e58ca513fa) (w 0xbc61a3894a851f 0x39c5f682890b4d 0x251c4fe891900e2 0xbc4022828f194a))))) (q (q (q (q (w 0x77c42a81771a5e 0x20a410e822f046e 0x1c94365899d080e 0x1a443f487df0eb6) (w 0x1341de80431592 0xa3e2a38a0b0406 0xef4117858f03c5 0x246412a8944868f)) (q (w 0x187c30d894706bb 0x10c1a3828f0c2a 0x1341a38c75009a 0xef42c78654851f) (w 0x327c34280ca868f 0x21642e1824509da 0x185441b887915fa 0xf4e1de81e286db))) (q (q (w 0x8740ef89fd10dd 0x2e5c6ce832083bf 0x71c00887f91016 0x170c54a871b157e) (w 0x1964021861f0c16 0x10a40ef881e8853 0x187c1b682a50662 0x2b241ed83470c16)) (q (w 0x27bc0888a57051e 0x163c1e98243077a 0x280a0efc04d0086 0x132c65e869f04ae) (w 0x245c49c816f0136 0x203c418885310e6 0x1a2c52b858f077a 0xd1c305861f0c36)))) (q (q (q (w 0xf4c10e824303be 0xf6c2c789ef0222 0x1341de80431592 0x9f418041df851e) (w 0x3744310888f148a 0x170c062427d9756 0x25141448a36818b 0x220c5d5827d1a66)) (q (w 0x87410b80f3039a 0x1fa43ad8725080e 0x21541de83db0d22 0x170c02680431592) (w 0x77c14788750306 0x251c38d89188603 0x60c18086150c3e 0x77c43a80430b86))) (q (q (w 0x77e0ef8c75051e 0x12d465382c518e1 0x25f43dc872f17de 0x1f7c3f383c1133a) (w 0xa3e11786910f86 0x185441b842714b9 0x1fe40ba88348603 0x151c18080130663)) (q (w 0x175a180c0430c36 0x12d465382c50832 0x1bfc4be87590f7a 0x252c35e86f70dfa) (w 0x321c48081e30782 0xa3c30a861f0602 0xf6c1ee83df045e 0x151c505858f0086))))))))) (q (q (q (q (q (q (q (q (w 0xc4c389826a868f 0x12d427286ed19de 0x2e6c3b485dd0782 0x2c7c18682410b96) (w 0x1fa439286ff1416 0x26745f787e70f72 0x1a443ef897d17f2 0x11cc44f426b8b1e)) (q (w 0xacc5ae8cdd0042 0x139418983a9055e 0x2f7425a85d10dda 0x2fbc5fc815303a6) (w 0x1c944ce897d0f72 0x1fa43ef87e70eb6 0x282c2c780430d22 0x1340ef83470a8e))) (q (q (w 0x1740f582308043 0x378c18582a113e6 0x2c8c37685c30306 0x2c7c1e083b310f2) (w 0x54c18081e3190e 0xd1c01086150692 0x10c1ed85471416 0x86026858f03be)) (q (w 0x186c49d80131271 0x1a2c505828f0c2a 0x20c20f1c3dd07be 0x1a2c135887312aa) (w 0x20d2135c04303c6 0xddc009887712aa 0x10c30a88d0851f 0xd1c3458c86868f)))) (q (q (q (w 0x9ac30a861b051e 0x10c026802103c6 0xf04146402183be 0x1bfc1f584071066) (w 0x54c4a488f90eb6 0x251c009894483c7 0x1a44135c6890c36 0x91c0588054851f)) (q (w 0x2044150851b172e 0xacc48c80790e36 0xb7414485c315aa 0x60c6f1830b13e6) (w 0x78c43a863b0dda 0x2154135868b126e 0x101c1e183c10766 0xa3c3f4875b0e4a))) (q (q (w 0x844a4834902a6 0x86026804303be 0x23ea0efc3ef0fbd 0xb6418982af06ae) (w 0x1c940ef83c5076a 0x1a443ef899d0fd2 0x238412a88d883c7 0x187c30d88e3051f)) (q (w 0x10c0f182d98c2a 0x32c20f1c5471416 0x1af43b484b5058a 0x31821a3cbef0452) (w 0xd1c413836d82ee 0x1bfc4ce897d0f72 0x1a443f487df0fce 0xdde2a38a0b0086))))) (q (q (q (q (w 0xf6c02181e305b2 0x85c0e6827c83c7 0xcdc424824501e6 0x209c4708b9310d2) (w 0xad4189804881e7 0x238a024c25f146e 0xf1429c40f381e6 0x3cc423887b024e)) (q (w 0x1c944ce86890092 0xf6c34887e90fbe 0x1c643a687790b1e 0x840f183e30e9e) (w 0xb6402680431592 0x35f2024c0210086 0x10c4df80f3990e 0x840f180490a8e))) (q (q (w 0x237c0108db7009a 0x131421940218042 0x25f44ae8c548093 0x95463a404d8b1e) (w 0x94a0f1c919128a 0x101466c823b045e 0x54a13ec043129e 0x9f613e82b5877a)) (q (w 0x1fa43ad840507fe 0x12221e2c0210d22 0x1a6c31089650c86 0x1f7c392897d040a) (w 0x163c02186910fd2 0x238c32c81c7178e 0xf1447588df0d12 0x1afc14480e687a7)))) (q (q (q (w 0xdf41028cef12ca 0x25423681a900a2 0x8b427f868911c6 0x37742e885cf043a) (w 0x26744be87b9104e 0x1f7c3f388bb0e4a 0xddc56486910fd2 0x237c46a83370b1e)) (q (w 0x23ac3458a0b0086 0x12e42e185ab078a 0xf4c2dc85bf0022 0x10141178b6680a3) (w 0x8434887e90eb6 0x2564758051129e 0x1d6c20282b507fd 0xaba073c6910fd2))) (q (q (w 0x25940ef8289038a 0x5dc6be871b040a 0x1c942c788bb02ce 0x1a443ef899d0fd2) (w 0x1c420f41c58086 0x4c51e8c5483bf 0xd1c0b384131afa 0x282c02183f310d2)) (q (w 0x26743f486ff0d16 0x1f9c3dc87df12fa 0x1aa40e282058d22 0x8404a80e711be) (w 0xfcc13e405180a2 0x1014117887307fe 0x1fa43ad893711ba 0x1a2c01080510d22)))))) (q (q (q (q (q (w 0xffc1dc815280a3 0x1a443f4875b080a 0x319a04ac0510042 0x1a443ef88eb0b1e) (w 0xbec2118d7c81cf 0x237446f80e70086 0x14417380950d16 0x256354820480a3)) (q (w 0x39e25e83bd1a4d 0x18544a3802104ba 0xea20e2c04300a2 0x172c2eb84e5093a) (w 0x31ec2e88531068e 0x25f462386f90f72 0x1d543ac858f133a 0x41c66c89610ea6))) (q (q (w 0x186c01081c50602 0x251c2a38a0b0c3e 0x10c02886151202 0x2f412a8164838b) (w 0x39c6438300817b 0x840e280bd06ba 0x14430f861b0a8e 0x39c4b041658086)) (q (w 0x10dc0e88960838b 0x8bc2028753038a 0x8452e894710f2 0x10c02886150c16) (w 0x74612a8924838b 0x39c0098c870661 0x24c40e2835d017a 0x842a3816507e6)))) (q (q (q (w 0x10c028861b0c3e 0x24dc25e810a81cf 0x11c41ff87530d16 0x4c4c840218042) (w 0x186c07385eb0042 0x10a010c04300a2 0x5966db80e785b2 0x1cba010c0510042)) (q (w 0x94a028c3dd08d6 0x71650586ed12ee 0x5dc2b18ccf0929 0x20fc316809b0a36) (w 0x14435e8045124a 0x206c0e2894b05e2 0x282c1fc83f710c2 0x1bfc197832b0666))) (q (q (w 0x2ffc41487e70f72 0x1fa436587df133a 0x49c03f8b9080a3 0x282c0c3846b04a6) (w 0x20a43f387b90d16 0x1b2c3ef899d17fe 0x71602186910fd2 0x816117824104a5)) (q (w 0x6fe0bb81bf1969 0x120462a8bf90091 0x862024c97d0b1e 0x170c0bb824b018a) (w 0x17740248882818b 0x1a443ef832f0656 0x8bc23581868093 0x267441487e70f72))))) (q (q (q (q (w 0x2e820c3c6910fbe 0x12602180210092 0x2ac45c580c70501 0x146c5258247167e) (w 0x16d4250821084bb 0x1f9c3dc87e90e1a 0x2bfc2808cee8423 0x1341fd84b50bae)) (q (w 0x1ae4398877f0f92 0x2fbc2c78bf90e5e 0xb22026c97d133a 0x9f60c185c304ba) (w 0x21d411ec6e10479 0x486419812104fa 0x1d6c3458329084e 0x204447c87e90dfe))) (q (q (w 0x1f7c3f387b9009a 0x1774195832f0d22 0x41c01080430666 0x21541d68a8284fb) (w 0x3314479864f04f6 0x41c13e83db1262 0x1245d0804d1022 0x1a443ef87e70f72)) (q (w 0x10c199832b065e 0x1a2c50580210652 0xed434f40498bba 0x1260248d7c84fb) (w 0x1cb42c2889d0bad 0x1f7c1f281c90422 0x72638187e70f72 0x7241298bb112c1)))) (q (q (q (w 0x8140e280030d76 0x9e44148bff0e4a 0xebc1fb825f133a 0x1fb4659876718c6) (w 0x1a443ef87e90d96 0x282c01080430656 0xc0e442118d16 0xfec129cb67030e)) (q (w 0x32cc63187670422 0x25643f683f7075e 0x1a2c5058bff1052 0x1fa436580210656) (w 0x10c34887df133a 0x1a2c021894f0bf6 0x54c57f42118092 0x18e40d483990efe))) (q (q (w 0x163c0268bf9097a 0xcac199868b1416 0x1ee43ef897d065e 0x2512026c6910fce) (w 0xdb409042798eda 0x1d6c197832b0652 0x23e434887e90dfe 0x8402183331022)) (q (w 0x2041504121820e 0x5041c6824b1122 0x215411e883302ee 0xfcc1f88cc510ea) (w 0x9e4083812107b6 0x84402688f91022 0x1fa43ef875b0dfe 0xccc195832f0d22))))))) (q (q (q (q (q (q (w 0x1a2c50580210086 0xddc4df40498092 0x35f2040c005012a 0x2162024c5eb0092) (w 0x25656481bd037e 0x311c5fc84330d35 0x97443c412192fa 0x216c41b8d39047a)) (q (w 0x13942d584bf0826 0x1bdc3d985d70ba2 0x24044ad83290ea6 0xccc40a832f0656) (w 0x41c2c780210086 0x4862c78120820f 0x4842f58095020d 0xcbc40a851b12c2))) (q (q (w 0x5944a383330656 0x185430f861b15fa 0x8402180490c16 0x1461ed80508093) (w 0x61c5b382050389 0x7440098bff00a2 0x1a2c50580490042 0x10c34887e90d96)) (q (w 0x1b940e340518216 0x24940018bc70392 0xfdc4148659038a 0x1d9465983af07f6) (w 0x2ffc4ac87ed18c6 0x1b2c0288049133a 0x282c34887df0fd2 0x84021832b0d16)))) (q (q (q (w 0x318c659876504a6 0x1fb41fb83fb075e 0x282c5ff882912b2 0x1b2c010832b0d16) (w 0x1a443ef899d0fd2 0x10c2fd80510086 0x253c08580510d16 0x3804008400391d6)) (q (w 0x13fc19040518d26 0x16ac2dc85cf0022 0x443278806812b 0x2eac3498a4500a2) (w 0x1f9c3dc8095111e 0x19642c78621133e 0x14601083290092 0x11f423b85af03bd))) (q (q (w 0x19e41be84ff0b9e 0xa3c1f9864f10d2 0x1ee46ee80511262 0x1f7c3f3899d0ee6) (w 0x163c32c83290d22 0xc02688dd1416 0x177434580430042 0x12449084470c42)) (q (w 0x13402485dd104a 0x14602180210006 0x1d0c46c8175104d 0x1f7c47081a904be) (w 0x13446e80490d22 0x1a2c02180210006 0x2374028808100a2 0x1a2c0108043009a))))) (q (q (q (q (w 0x1c4540404d8006 0x46c297847b054e 0x111c1de835508a6 0x1774490801306ba) (w 0x1f7c46f894911f2 0x1f9c3b987e90d96 0x92c47b8ade80a3 0x2061b482fb0282)) (q (w 0x246443a85c304b9 0x204419803b047a 0xca42c1859b10aa 0xcbc195894911f2) (w 0x1bfc3ad83331022 0x18e43f38773133a 0x1444a2876d02a6 0x1a443ef87e90042))) (q (q (w 0x12446f80430006 0xee345804d126e 0x189c5e3850f029d 0x1db401d8b791232) (w 0xc0108051128a 0x12446f86910fbe 0x10c345804d126e 0x12405e810a8007)) (q (w 0x146c61b403b8006 0x321c3fc8813106a 0x39c1998a150026 0x186c30580490a8e) (w 0x10c01080030552 0x2852026c03b0b1e 0xaa402480130b1e 0xec02180210006)))) (q (q (q (w 0x10c001861b1322 0x78c0018165009a 0x124001861f0c36 0x1b841e840038086) (w 0xee001819c8043 0x73407b808d034d 0x2e428c8b97018e 0xfb410c88cb042e)) (q (w 0x126123816f0996 0x66a026c16f0995 0x124151405187ba 0x164c028887106fe) (w 0x71c5e3869f122a 0x23cc3e183db0656 0x1964478892f05de 0x203408287df12fa))) (q (q (w 0x1ee449a83bd159e 0x1d6c494803b0fce 0xc02186910fd2 0x2e61f98048812b) (w 0x8bc1208871105e 0xef4567880d012a 0x1fa43ad8105126a 0xc02189290d22)) (q (w 0xcac0108914812b 0xfac20982e710e2 0x54c41782fb12aa 0x24bc4938095190e) (w 0x1f9c3dc893511e2 0xec34887e90eb6 0x1a2c00180431252 0x189c58e86788043)))))) (q (q (q (q (q (w 0xf7c19483d1122a 0xbbc47987c30a32 0x16e411786e10022 0x23c449786e70b7e) (w 0x1f7c4be803b0cb2 0x2b3c40687e70f72 0x1fa43ad8929077a 0x36a400180430d22)) (q (w 0x2560018021126a 0x20bc1f58081140d 0x10c0018927190e 0x54c2e885830d16) (w 0x41401085ab012a 0x1fa43f3875b0f72 0xc01d89290d22 0x24ac12a8da88043))) (q (q (w 0x24b430f89150c36 0xc02180210c2a 0x2cb46fb8dba8043 0xb143f486ff1542) (w 0xee3f387b90452 0x8a43f4807f1aba 0x20627086f28087 0xe001802111b5)) (q (w 0x111c2378a4903fd 0x1ee03d841a8043 0x2562b0838f09d5 0x69a00cc0190645) (w 0x20c04781fb039a 0xd1462285a10166 0x1e1c2cb81aa817b 0x39e3f387b90786)))) (q (q (q (w 0x36e405480211b61 0x147c29681951722 0x1dcc3f486ff0006 0x8ec07341058fce) (w 0x1ee42b781d281cf 0xb52083c6910fce 0x13f428189bb13aa 0x12a085c6a10abe)) (q (w 0x42c573834d13f2 0x15542ed89bb0f56 0x157c01987e11842 0x350c42c41218a3e) (w 0x35040b2c10b13e2 0x147c2af80330aaa 0x6ea0bac0030c0a 0x1f0c479830f00a2))) (q (q (w 0x25f43f4875b05de 0x1ee46fb83bd0fbe 0x151c50586910fce 0x2b3411b8c0d11a6) (w 0x220c6be8ba10006 0x216406a81a4830f 0x178c344891d106e 0x1604665802904d2)) (q (w 0x25f417786ed127e 0x1f7c187875b0d96 0x39c3e188f30fd2 0x87410183bd0d22) (w 0x151c5058acd1afa 0x121410c85570cee 0xfcc001851f17ce 0x61c4418ba10306))))) (q (q (q (q (w 0x151454d881c81ab 0x1fa42c185970dfe 0xc566869103a6 0x87c5d0888309fe) (w 0x10d404b84970a36 0x32640aa81a70216 0x2f640b68c210aaa 0x147c06a831b0abe)) (q (w 0xd5c0cb40d58006 0x190c1b085e700d2 0x41c27f86791922 0x1efc3dc8b2d0622) (w 0x1fa43ef87e70dfe 0x23ac26180e90d22 0x249441f81b312b2 0x11fc4a789111102))) (q (q (w 0x2fa43a540e98682 0x994596877b14b6 0x23845358229058a 0x2fc446c88d510d2) (w 0x1d6c37f87bf0f72 0x53c3f487df0fce 0xf6c07481670d22 0x19ec0e38de31596)) (q (w 0xa5c4b286031306 0x35432c847f0ae6 0x282c0018acd0a5a 0x338c1c440d58a8e) (w 0x2b2c192865f069e 0x34cc1488a4481d3 0x197c67140e981d2 0x17bc34181c70712)))) (q (q (q (w 0x1574074864f04e2 0x2a742538e04820f 0x4440d382771ac2 0x5540c2817d17c2) (w 0x9a2083c51f020e 0xb9c3a9802912fa 0x24c45f889a71482 0x90457b810707b6)) (q (w 0x369c6d189f1077a 0x150c0ba8d451a8e 0x182c0018acd0c0a 0x1784134410781aa) (w 0x269c52086db0052 0xb9c5f8875312fa 0x2b2c1ed8237029e 0x19ec0e38de3077a))) (q (q (w 0x260c2048da10536 0x15cc14b89650c06 0x35430581070cb2 0x2f8a06ac003159a) (w 0x152c191836f04e6 0x41e303838b0692 0x1d2c14081110879 0xe2c1a4815502fa)) (q (w 0x1eac2ae414f8c0e 0x10f20b6c51f0646 0x5b40be828102a2 0x3541a4838b0c0e) (w 0x33946a840d58006 0xbac2d1416d80fe 0x45428083650ef6 0x380c0108df7062e)))))))) (q (q (q (q (q (w 0x9045508d511b26 0xc28f852d077a 0x1b2c39286ff0c3e 0x1ee43ef897d0fd2) (w 0x5d606a86b30fce 0x279452d83af0e55 0x6bc022831e82fb 0x2d3c4cc82470432)) (q (w 0xcbc0be888116ce 0x55408a8c8f0656 0x35446c98e0302da 0xa8c1f382411542) (w 0x151c505851f11d6 0x1bfc30f883f0456 0x35449286b30fd2 0xa820b6c003159a))) (q (q (w 0x266433f806500ce 0x21a45c98be70e8a 0x147c46181750086 0x5b411585471416) (w 0x2b3406a86b30546 0x361c3e1417d8006 0x2cb416286e11bee 0xdfc1de881f046e)) (q (w 0x151c5058167104e 0x187c151816d0456 0x1f9c3dc87e90eb6 0xc56680d50d66) (w 0xfcc1bf418782fa 0x61c0ba804310d2 0x151c50586b302fa 0x2b34151816d0456)))) (q (q (q (w 0x2f9a021c0d50006 0x34a435a417599ce 0x48c08a86ff14b6 0x1d43f4832f1296) (w 0x904348830d1ad6 0x1a4c2cf89ea80eb 0x270469283a70fca 0x17646e882870c9e)) (q (w 0x182c3fc82a5111e 0x5f606a80030a3e 0x1d41ed837f10dd 0x213c469817d1ad6) (w 0x20b446c89f1077a 0x151c50582a30086 0x3540018acd0456 0x39c40e404382da))) (q (q (w 0x2e520b6c007104e 0x2e8415c817d8d12 0x15cc2aa81878216 0x2b34021846d0abe) (w 0x2792021c0030a3e 0x21d411b819d9b26 0x1fa437f88f91292 0xa820d2c8330d66)) (q (w 0x19fc032806706fe 0x60c5f387451332 0xa8c0d2806787e6 0x147c46f83bd159a) (w 0xc021894f01aa 0x24642b98882834b 0x10e0018043034a 0x1c4c0e586e31761))))) (q (q (q (w 0x10ac3af87670d5e 0x8407d83650056 0x141437f8725032a 0x25846a88e030fd2) (w 0x321c0a986b30bba 0x2444475800500fe 0x14b42a3861f0a16 0x249406a80030a3e)) (q (w 0x15cc09041a58086 0x10c00181a50243 0xea420b84e8834b 0x17542c185870f02) (w 0x1dcc001854703a6 0x1a443f387b91bee 0x91c15f82008353 0xa040c081ee8357))) (w 0x1fec12383cb0356 0x292c28f84ff0a12 0x303 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1736825),(2,8412152194057900466201),(3,548888),(4,1445708812404367385),(5,1711436583582441549),(8,14631420108),(9,15504023604),(10,8486254462465070981161),(11,689131016530862120),(12,7859141720204070256668),(15,1261025489527685125),(16,5679624399387531909640710737100825),(17,8560081975006121230376),(18,693328631907169929454030012421),(19,9887797135016103903245),(22,490938544308133925),(23,515043811359123902082040602744),(24,515044718533180521813973803150),(25,15369674953),(26,1012719580152844824450391343129),(29,62642404865037224442543069037292888068),(30,15368642612),(31,119687567144357779625836585),(33,122060220080181),(36,67102393467518591509340213),(37,8043753310768959029396),(38,7527127353424409206929),(40,32154429962150614369998101988517061029858499624991),(41,124824173590529663033212935),(42,7674638256168252833927),(48,574474001738252496559116836999),(49,109414159106183),(51,8191322758107995824169),(58,164714279970289145548658743920450169200665),(61,1480779323962796200058800211902473),(64,512539216119123464608542998572),(65,79723788034088),(67,84121834545192),(68,7969961824275678830740),(69,15502573608),(71,79723788017704),(73,12986944727088997343261),(74,69521167687169557197430824),(75,110510113595432),(76,84122371432488),(78,905298849701363728),(79,110511187370024),(80,63144820480370397701593152072028954656),(81,12986944724889437282336),(82,7379382251952721133609),(83,8191327264458146873464),(84,207993875794555024665588318212),(91,38219686411665389194155528105957163153),(92,8191070527389724450869),(93,12987070831176628543513),(94,4320660849356812362560594879356968),(98,569517404844558119444050747433),(101,968371787158249616),(105,99135754568062822179741766),(106,122060220080168),(108,57733181584610906826932264),(109,125908377215129),(110,239463847423908321833486560805025994892155657390383129),(114,11806281034482084618249),(115,13909408034861166895133),(116,569519520833857488647609303080),(121,36573585099037588003823641),(128,262462935697620345009482309662),(129,85772108496949),(130,34439108004989379144337717741389533858156974768134),(131,968391026194939944),(132,69823915677937673894011027),(133,968391031363526813),(134,1040411787265081384),(135,7748434234164989026331),(137,7637744768021773295756),(142,164714279341457695250605259276708781203481),(144,999917329072070708),(151,26296055177628833498177540),(153,968386083560874137),(154,84122639949876),(156,86321663205428),(158,117107988783156),(159,60147638608557099930869782),(160,86321931657268),(162,84122639835188),(164,117108257234996),(165,86321663090740),(167,532359858306984439246913536025),(168,117107988668468),(169,4362502177),(178,2564896071076976594832522553566364879414534169),(179,860271100101074968),(180,1032472219304103796358718799944),(181,127003861098536),(182,13909547676690144829464),(186,313096668005384477856171734203377827160209),(188,5866771763603994419320),(189,999917878961758355),(190,7932996253790981652508),(191,1040435979473903751),(192,2475675395267203439195547119992905597754703896),(195,38219666124304329055621988871867793461),(197,32154218092820564943392167222132992806042644660230),(198,299484210213223333887750577621363996172296),(201,972895731106521223),(204,25502244917),(205,3925101313739088668212658934113614508121653279),(206,3122269042073628697510251163484095463016357913),(207,7859002109165579575348),(208,1040457422635442381),(209,117108995465268),(210,999917323098726497),(211,80273342496821),(212,19640679030293382801377042912425787311874499674142),(214,117108525670452),(216,63140865363454452717487103190998990864),(219,534855084593113194988131057704),(227,130857119236286),(231,4503165401215313196312055503683704),(234,2150158270771006149771421596925961),(245,67102393467518591308046478),(248,32946918338680239438708780),(249,467994533489602041545992814728),(250,968391031363002488),(252,711654509541597217),(254,66497856775239681491230772),(255,999917329072046230),(265,968371788164882567),(266,1130498624762978356),(272,702645112807104545),(274,10330361345906179227665),(277,109959283499049),(280,8449410521610939695156),(281,7969961830873888981044),(283,86871619674145),(284,711654512695975969),(301,89464348029149190027550728),(305,563007134804385837),(307,881501563393400291938766487556),(309,544993285715165225),(310,95118829191208),(311,101165338615860),(313,90718635196456),(314,125905154768936),(317,125905692565556),(318,1711436584052023349),(319,125905155432500),(320,9798992004),(321,1026915284114505769),(322,1026911433608568873),(325,37481164988529441058979869),(326,3568500373273333219525938918252548645913354265),(328,11745419304),(329,8121049174),(330,11208286248),(331,15503515688),(332,127007082995752),(333,8412616101108034379800),(336,1035923583015108649),(337,101715026550825),(341,47190758282632726260626112717646987295),(347,125906698272808),(349,10330469437794794242065),(350,12986944728737325260817),(352,6789194543930004275240),(353,8560118009300832780328),(354,12987070831177366765599),(355,8560118003803140194344),(357,8560118002702353473576),(358,257520848017045989606123896840),(359,67103020796429785594249361),(360,240188780772654411993527296020),(361,207993875794555023565875363844),(362,981902929958609095),(363,17614096561584327188257083269163991089),(367,732949363142068955020605325318),(368,12685009052),(369,1022420481855356980),(370,12483674284),(372,96725429056282854917668884),(373,284377895766299539827196684444626906325016880376594436),(375,114859759342582636816474144),(377,563003286044024861),(378,1639370194458083389),(379,5071171920434341831349461696323625),(380,12819341489),(381,118209043963956),(383,828752501658509364),(386,36573585040478146920652820),(387,240182432915918712263783161878),(390,36573843402994766131363865),(395,14020088499305101885472),(396,515045321926098099812703469702),(397,15638011944),(401,101165137297460),(406,4665489063924366819391797042790548),(411,122609975427102),(412,66498484090637877402304657),(413,12483698728),(415,62870525909568882736169000),(416,11879686184),(418,11879456808),(420,1466420),(421,842263300809064500),(422,12013690932),(425,8052809881137044388154088483864581),(428,532374972204271632509645553716),(431,11363757328497979400217),(433,37782510945678763281874961),(434,4464440867097980248089),(435,19647332235236435579551764),(437,846777896962129972),(438,118210251923508),(439,828760198978109492),(440,846774597487591476),(441,846777896022474804),(446,12986944727638216351775),(453,12415565864),(454,12416393268),(455,12416393256),(456,3300654585889090928969156612836980741860638724),(457,65803925509050871031312208170699718687),(459,19647332235236435579535368),(460,14905446628855839596585),(461,7969961801733609947176),(462,1044962122311327879),(463,66497266479428222669914165),(464,65287787081817457475354648),(466,3910993502292075184158),(467,71335183677961896652873934),(468,262472003637517751443241058334),(469,1531277205459083332),(472,240188780329932554224498057238),(475,20771337609743357579739415999789916185),(479,11806208965891655467037),(484,127558852821167),(485,62870046294222966287826996),(486,24483625863555102978187268),(487,88556251396616849887117316),(488,479138343962291096286975437379767795712031),(490,12684853301),(492,8449581681490282053765),(496,981896879624298639),(498,12986944727088862855199),(499,5756068766318582046773),(500,12819202207),(502,8191196629828961018006),(506,8043753310768690602117),(510,8194885793539350070424046468931616),(517,12986944728738264948768),(518,3579091736499086163988),(519,968371787560853544),(520,84122438516868),(522,8228216214363738472481),(528,1603336997580382213),(535,1031443075682607240),(536,70125667467949770584162437),(537,4021840609816753848364),(541,8117535783463834329221),(544,534854479835226631924347887669),(545,55617155432282650738958397),(546,126455045546025),(548,31435650370187261385113608),(550,3468379739159299039239),(552,1265580219130355732),(553,1878069768452743188),(555,15638241320),(556,1071981519777022111),(559,507607708089267491667484672040),(560,67103316020892859875917896),(561,66498779337617298539855896),(563,128108608659496),(564,1035941177416278150),(565,8215247431306696700396243467370527),(575,15638257704),(577,8117540287062052216884),(578,126457260597391),(581,968391031161872534),(588,7933005261542140084264),(589,1044962122311262409),(591,4612100385331193577503),(593,15053020595190753755202),(597,208915598762037),(598,574473699359210129510244614277),(600,309515538592784010789588803604),(601,309517654655852341340592898077),(605,6653432566578965862610439078215684),(606,15385147560759206092853),(609,36573843402994766265679903),(611,8701401335782853755795872046882841),(612,113954688291365544941494313),(616,117110606078004),(620,117108525670534),(622,968378385838432296),(623,8117504253867792375965),(627,708130115216726802933680914454),(631,8560257615390850482216),(632,7637744768020833730696),(633,8486475169636828897427),(635,125908443381812),(637,14647043593583743614985),(638,7969952819826344042629),(641,8080646800016091455645),(643,309515538777373061912037949457),(645,8321925144),(646,8449581680390233628820),(648,534852666298923245296348700805),(654,999917328065257639),(656,69521204589672051367919750),(660,37782658519626953905217568),(661,6936804518167793008680),(667,4612100396326914007069),(669,972895731307323527),(672,1130522268021588116),(673,1035945020404605024),(699,101166613708840),(700,1031425479670136872),(703,5645361291824506896504),(714,12986944719391476154397),(716,402911604102222175156457729655256865980422),(718,1035948325315731656),(724,29319661219451688064376857),(731,927837191354343567),(734,1393940871415209480194240137420358345258434585),(739,53198639737299335484858408),(740,8560194574891470610472),(742,119860794826872),(749,15436906723),(751,68916741670850387210559620),(754,70124671235668553455927336),(757,15436791929),(758,569519521387291341552503406726),(761,126459139006564),(762,69219046912733641701752872),(764,8154393213123393847432),(766,567042432382932494873013756052),(770,1035945020606062697),(771,118206560108584),(794,11806208975238309601309),(800,8523368653936024666308),(804,114861382656080365515874348),(811,972895730502197383),(813,959348643239198744),(818,117661166936136),(839,27808430103909514592354336),(842,14499438108649850052614),(843,11806479192864413949969),(848,118211795869897),(853,517282369375186869726752533728843304239136),(855,1751936540138848260),(856,229254349103124),(857,206716306792489),(858,1787965337157812228),(859,563000535318700052),(861,1823994134176776196),(862,983009019136208714960300400665),(863,1842008532686258180),(864,84122774044758),(865,229252201357332),(868,3514653),(869,3547445),(870,14352044320389790793794),(871,49183545467200383874201322732220628996),(872,4612122919272316141597),(874,4612122919274396745760),(875,563003284097843229),(876,3318029),(878,37782068079683264107937804),(879,3481873),(880,11806479192865621934111),(882,122609975918622),(884,3318037),(885,3350805),(886,3910993502291873857566),(888,104465953898548),(889,262470492037476332793191841836),(892,3449113),(894,3514649),(895,3547417),(896,1004420927825969182),(898,27807507699133690547486740),(899,8228148686214093226150),(900,3547421),(902,3547423),(904,3252517),(911,29319919527907518755242016),(912,3481897),(914,3547433),(916,106390084249001693230407705),(917,1783483730447679532),(918,14942340130748496445506),(919,1819512527466643500),(924,122609975451678),(925,56825417196149820548546612),(926,103366442385460),(931,257511174986999934456344789009),(932,9224335917139552092294),(933,4464580457792821968916),(941,3547457),(942,1513259508011958288),(948,12987070831177568526368),(951,3449161),(952,3481929),(953,3514697),(957,14610298737421724516418),(959,3318097),(960,8117535783463230349364),(962,12987070831176427241489),(964,4612122919273994092576),(968,8523368657784918974599),(969,68913383944534828870344764),(973,29319845718415974894657558),(981,959376132037197876),(984,122609976574072),(988,3514721),(991,3416421),(992,3481957),(993,4464580475937112850464),(994,1391669466240679972),(995,10367538570177045381128),(1005,69823509822540949578391616),(1008,968391031362986036),(1009,2629913),(1014,1387164214594281513),(1015,229256563753020),(1016,85766269542453),(1020,1026930674324283433),(1022,725163654659670032),(1025,2150098845719631791801134525636612),(1028,15436791928),(1035,1711436585125814331),(1045,1878056573977665577),(1057,1130504672009945140),(1061,10920940888539839766533),(1062,119860593524856),(1073,127005942497455),(1089,15436030048),(1092,20251647521559262446026768),(1093,15385071003414905135145),(1096,91269733990452),(1099,3568263527607189246879915393821370851401130001),(1114,127007083511974),(1118,1878069770600488980),(1119,84122774044792),(1121,126454038732824),(1124,104465953792135),(1125,8191129075284660371601),(1127,10330568516987066195975),(1129,126457259958344),(1131,8781505959783715446919),(1139,3579060206902842753046),(1145,4464580475937247166496),(1147,103915527053364),(1151,8412616104406569263134),(1154,11806353092076257116189),(1156,1010191112170186327141122588703),(1159,80273342496888),(1168,15504023750),(1176,1564844),(1183,1387177408666705956),(1189,14610298723676822274079),(1194,10671562804),(1204,99135754523020228232028167),(1206,7969961829225025052831),(1208,828760199582089268),(1210,12618009843414641926169),(1212,1040450275608510671),(1213,3383639),(1214,3416445),(1215,101166613708852),(1216,4612140935322375135264),(1217,1071984270166614182),(1218,544759509646406076895413289100),(1219,972895731106177177),(1220,65288783462737805420044340),(1222,977365239832674376),(1223,977347095474798616),(1224,125358687854692),(1226,29319845655362830996938769),(1227,972894630654926900),(1228,101166211129494),(1229,101167016435862),(1230,3416405),(1231,127008962699471),(1233,101709120864280),(1234,2892097),(1236,1040449725517078681),(1238,534855084593338399711531925639),(1239,20771215902906334981634086399901933593),(1242,7933059331129169125523),(1243,67101249760377172994998414),(1245,968384434159108228),(1250,97867676246166),(1254,3416373),(1255,8449568153646620778548),(1256,29319919505397767626555414),(1257,977365239832690760),(1259,986374640124461203),(1263,2398346974700163596320),(1265,968378385436033183),(1270,703187724824897537175839735820),(1272,563003283292266521),(1273,783720903834050612),(1274,169882935853116),(1277,7969952819276588228756),(1279,15089999660526313381934),(1280,1589826197825953833),(1282,65289410679057909577621637),(1284,2535558721303479567159450793091080),(1285,876630),(1287,1035937873780482153),(1289,8560262144832491298952),(1290,563000535318700068),(1291,563003283292323869),(1293,118209849319476),(1295,7674633752569565028492),(1296,37782658542155949306093600),(1297,7859141735599918260276),(1301,4612122919274463854624),(1302,4612122918174146920480),(1303,10330505479785952739345),(1305,229254349103172),(1306,3925366737142386083887481578132847604015636511),(1309,29319919527907518889558048),(1312,2398355985748044546068),(1313,65289853509024612403519621),(1314,16845750444),(1315,17614096554156082120596519043035627536),(1317,968361341596360756),(1320,414377898989232148),(1321,36573843402994766131306513),(1323,4612122914324849532953),(1325,14647012049144898576388),(1326,1035953266741813289),(1327,10330613552982870114321),(1330,381133864946563473257242248670869387993113),(1334,7674561691126296838279),(1335,14352044306644888551455),(1340,120410818732189),(1341,3726571094801333297157),(1342,65289410679057909309022260),(1348,29319845686869884097691656),(1350,227806659411078104409348145160),(1351,12987070831177568067609),(1353,1265567024655278121),(1354,130856582103199),(1355,176480005619772),(1360,10330505466592283009046),(1361,968358592548855860),(1362,137454927200415),(1363,10330415389651463372805),(1367,8052809879020944493906429049200644),(1368,7674624745370176069774),(1370,169335864131637),(1372,137454121820307),(1373,15089819494548301324294),(1374,117108659953811),(1377,235299515310100),(1379,574474001627545014367587459225),(1380,68725181423645),(1382,122060220833945),(1383,11806353092076122742801),(1384,11806479192864883712025),(1385,113260906135695),(1386,89464347903039054343880729),(1387,1878069769794920477),(1388,905307647540011128),(1389,2150128559605231334346751075393563),(1396,118207634505848),(1397,11806479192864682352657),(1398,896317492863058052),(1399,12986944727637813633041),(1406,1035937873579024425),(1407,871611341004838065631303827472),(1408,564565947767651439914572292244),(1413,84632186611108023470596116),(1416,1015895),(1420,125904350126132),(1428,990910129817288852),(1430,12986944720490987782175),(1434,1531277205459083284),(1436,120411020517574),(1438,102762421323924269040902169),(1439,8191322737215597158545),(1440,106389051208803469509255191),(1441,10330361346456203501573),(1443,127008761258182),(1447,25994340227052891329839108),(1448,194067829268500),(1449,12544240884268098854917),(1450,1711436585125814325),(1452,10367633169960086642720),(1453,12986944728737324933137),(1455,1040449725718405270),(1461,17613609744133712665672854680073576454),(1466,108313439338637),(1467,127558852591782),(1471,972895731106570441),(1474,8818480503926320889992),(1475,990910679572783251),(1477,62871559003799854209179781),(1479,4612122919271846379549),(1480,4464580457792821952520),(1483,12483698833),(1485,12987070831176964505632),(1486,25502244924),(1487,118209849376915),(1488,15436054649),(1489,8486470664937689784454),(1490,1031408437240463412),(1493,137454457438398),(1494,1337626270712234020),(1495,15975317252734615683097),(1498,968361341193584760),(1502,529902414494705247877689942041),(1503,8707894651364685422644),(1506,968378385436033159),(1508,12986944724889504325663),(1510,8080529675635695755414),(1511,262470492148165809933201719312),(1513,972895731307823254),(1515,15436021847),(1516,999917329072070806),(1517,17614096554156082120668585983056642079),(1518,114859759342597481028755488),(1520,2213847997219260776468),(1522,990910679573217413),(1523,999917328870719647),(1524,8052809881137044388154088483897365),(1525,1000352269719158943043914375200),(1528,96718677692073663508422681),(1531,118211795476633),(1532,1711436584052072507),(1533,8597146621932096512134),(1534,5756068781163868618805),(1536,1884247),(1543,983009018693486852242999001106),(1547,972894631594926228),(1549,237502900961340),(1550,12986944727638753157151),(1551,7674683292164526555269),(1553,137454121795636),(1554,66498779337646440900501652),(1555,10330613570575056158737),(1557,14314894102872073764880),(1560,7969952819276588228761),(1562,101166211055668),(1567,527425932572828993108897931316),(1568,120410953269398),(1570,7563957791726800871560),(1573,97866601717799),(1574,1040457422366949576),(1575,120411020517526),(1580,544758907139044796178082349176),(1583,12986944728737324982289),(1588,65894427067769522454855813),(1590,544758907139062834766384636038),(1593,786519),(1594,1753184),(1596,66498816244650335406325908),(1598,7637807818416556523665),(1599,1022438075987951764),(1600,10330568530181138620424),(1601,1585320401457225760),(1603,8522832658500157775897),(1604,977398225181523992),(1605,707149264137011320),(1608,1071984268623061157),(1610,10330469431197724491796),(1611,99135754568063921825587268),(1613,8707908163811694452869),(1616,119687567288493311217205314),(1617,125902135156788),(1619,106390084249006641368277023),(1620,990909029500002437),(1622,871608923411475771952847912968),(1628,11806353092076256960529),(1630,38552257057166784516012851275624415285),(1633,15089828501747556081668),(1635,121510666313884),(1638,702645112807268373),(1642,30527775292244086824968224),(1643,3568289390562598732611920067987327424508715033),(1644,11806353092076257017881),(1649,1035941177416278183),(1650,8782540869556344792471200375939080),(1651,569512871704852527901645709457),(1654,1878069767647240212),(1658,428359293447726618612752400430),(1660,2150175607069896720337864199553028),(1663,10330568530181138620436),(1664,66196547657539709675143308),(1670,10330613552982870097937),(1672,127007486189734),(1681,8191129075834550403214),(1685,1040429382202810518),(1686,71334740861516989099909265),(1687,1387177408263987241),(1689,138001461330070),(1699,1035953272043544681),(1701,106389051217816168939388937),(1704,4464440851152645595156),(1706,1000352269719158944143426002976),(1712,8449599695888791535749),(1715,89464347903048400192700433),(1716,1031444175731146949),(1717,36573843402994766265679897),(1719,10330505479785952755729),(1722,10201260056),(1727,900799098364567561),(1728,84628017435291377369079833),(1730,14832754844),(1731,2150158270771006118245676664365097),(1732,1002763471934451529142858489922),(1734,70125556787483128968192145),(1737,10330415394599735599109),(1740,15089733919008555704326),(1745,1035937873579024448),(1747,8486403077402872586264),(1755,14362288192),(1768,15504023687),(1769,972894631259168916),(1770,1010196854899879905402200621122),(1771,118207835963539),(1773,11806208974137992618001),(1775,1035942826683719814),(1777,118209446723743),(1786,11806208974137992667153),(1787,12987070831176427577376),(1792,127008962617540),(1793,62644372528673860516952405680494739481),(1796,69219231389185426411004063),(1799,8117540287063797244057),(1801,120410952876103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2745840 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ec09886eb0ecd 0x41407d80210002 0x39c6a88e031542 0x10141ef89fe8357) (w 0x128c39683990f86 0x187c16286e1165a 0x1ee46fb87e90eb6 0x6a20d7c6b30fce)) (q (w 0x20740d7881f0302 0x209c359815301ce 0x35430f85471416 0x10c0908acd000e) (w 0x6aa0c0c1a50006 0xc28f852d02a6 0x142ee807f0c3e 0x1dcc3f486ff0a8e))) (q (q (w 0x6a606a86b30fce 0x8ac0d4854701e5 0x694090818101aa 0x234a079c0430006) (w 0x151c566882d190e 0x484079800301aa 0x205a079c0430006 0xac43748399005a)) (q (w 0x13c098836515aa 0x41407d80210002 0x54c6a88e03032a 0x252428f852d11be) (w 0x1fa439286ff11f2 0x9ac34887df12fa 0x2b34419894f00fe 0x3cc06a80430006)))) (q (q (q (w 0x1a7401682b08003 0x845a78365009e 0x6545a1811d01f6 0x54c1e18d511c06) (w 0x23e44a4851f0a5a 0x25f43f487250dfe 0x1fc13586910fbe 0xc5668833129e)) (q (w 0x3cc2a380d50086 0x607988df0002 0x448c855f0465 0x6001804301e6) (w 0x1042010c1430671 0xa5c1c3402d828e 0x10e1c78177012a 0x103c3f881431ba5))) (q (q (w 0xf6c5078ce30986 0x5dc021816b0ab2 0x44001851f0ac2 0x253c37285bf0b72) (w 0x2ca2027c46d0002 0x2e1c08640959ad2 0x2ddc2a6846507ea 0x16845d0847f052e)) (q (w 0x44001804f07ce 0x23ac00085bf0b72 0x3112027c003020e 0xbbc0cd40d58496) (w 0xf743ad897d0f72 0x1fa43ef87e707be 0x3ce1de86910986 0x13740b385611c1d))))) (q (q (q (q (w 0x16e400885a10a3e 0x41600180010b7e 0x41e305839d1b4d 0x41c086c23701e5) (w 0x268c0b38bc50d06 0x170c14a8105071e 0x16fc2dc80110972 0x282c027846d0002)) (q (w 0x2e8a083c0070a8e 0x68414d412182d6 0x209c08681319b4e 0xc083810d8242) (w 0x16e400884b90b86 0x13c23680010b7e 0x41e00385471416 0x59e0798b8f1091))) (q (q (w 0x182c098808709dd 0x16fc2dc80110006 0xe6a098c2950002 0x5b410e8561010e) (w 0xc098869102ce 0x16e400884b90b56 0x13c23680010b7e 0x41c00385471416)) (q (w 0x12e42e18003021a 0x42df85b90022 0x151c505804f08da 0x7e44794087800e) (w 0x4841ed81050262 0x207c1de838f0086 0x170c0018087066e 0x10e027846d0002)))) (q (q (q (w 0x1b8417783df1111 0xef407984c30f86 0x1f7c4be87e90eb6 0x19341d340878d22) (w 0x44001839d1a8e 0x182c00085bf0b72 0x1a0c3548bc481e7 0x3ce14a800101e6)) (q (w 0x1b541878501148d 0x35ac3e182ef0baa 0x1ce419b83bd046e 0x16e400884b90b86) (w 0x151c505804f0b7e 0x25f43f4875b0312 0x1f9c3dc8b5b0fbe 0x10c00085ab0d22))) (q (q (w 0x4540ad818a820b 0x41e1148197032a 0x41c03b8aaf09f5 0xb1404388d50ef6) (w 0x1bfc3dc8b5b165a 0x8a434887e90fce 0x1d641778648810f 0x1f2437b86fd12fa)) (q (w 0x2cb423a86cd020e 0xef436a86190baa 0xf7c21941078452 0x2fc437082ef16aa) (w 0x1ef43d9875b12fa 0x68447e410d8452 0x43408341219202 0x1f6c6d141078c32)))))) (q (q (q (q (q (w 0x184c30c8121020e 0x11b400884b9010e 0x23fc0d08878810f 0x10c04381050c26) (w 0x442e185ab0006 0x11b400085bf0b72 0x10e2a38a0b009e 0x20cc2b083a1036d)) (q (w 0x170c001852d0a8e 0x48c52d40878002 0x1ccc19a8a2f1ade 0x101c177894b14de) (w 0xf7c3ad86ff12fa 0x1a4447987e90fbe 0x2512082c227077a 0x4142a186190342))) (q (q (w 0x23e443a88df010e 0x442e180030086 0x13c00085bf0b72 0x305a021c5471416) (w 0x13e28f85610292 0x22c2ed86a51845 0x16e4008851f0bea 0xc02180010b7e)) (q (w 0x21e12084148087 0x2541d6882b12b1 0x41e00881430042 0x18d41df832b17b5) (w 0x1a443f4875b0516 0x160c08388610b12 0x23ac11785d1165a 0x1b944b38c5f1036)))) (q (q (q (w 0x4425c85ab107e 0xc00085bf0b72 0x1f9c3dc87df000e 0x41e021861f0d22) (w 0x2541d6882b11c1 0x59c40281430042 0x175428484b9035e 0x1f9c3dc85d10b06)) (q (w 0x1f7c4be81990b56 0x44021861f0d22 0xc00085bf0b72 0xef41cc87c28043) (w 0x21a40108826821b 0x1cb43e484c9021a 0x12e42e181990d9a 0x1c2df85b90022))) (q (q (w 0x175428087df12fa 0x1f9c3dc85d10b0e 0x16ac021861f0d22 0x305a010c1070002) (w 0x16dc558410d8286 0x50c1cf898505b6 0x212428c80b30b42 0x317c111822f100a)) (q (w 0x21da090c21d0022 0x20ac2d08143012a 0x48419b83bd03f2 0x209a090c0110b56) (w 0x840908131846e 0x1f7c3f387b9020e 0x10c30f85c30d22 0xc00085bf0b72))))) (q (q (q (q (w 0x1c0d788268043 0x13c40f80431072 0x44010850b0b86 0xc00085bf0b72) (w 0xc010804f0262 0x16fc2dc80110b86 0x17dc36740218002 0x25645d0815b04be)) (q (w 0x11b4115807f0dca 0x1bfc6c98aa10e4a 0x44404a81150fd2 0x1ee42e885831aa2) (w 0x8434885ab0fce 0x16fc2dc80430c3e 0x21da083c0030002 0x664083803b05d6))) (q (q (w 0x1c94236822b0b86 0x2a843ef897d0d96 0x4543f486ff1b26 0x160c6a88111012a) (w 0x1a443f387b90ba2 0x16ac021861f0042 0xc00085bf0b72 0x21e0c480868077)) (q (w 0x4442c180950009 0x21c6a885d10076 0x8434887e70f72 0x16fc2d580030a8e) (w 0x10c30f80010b72 0x114c0888c168043 0x158428f88df129e 0x4402786910fbe)))) (q (q (q (w 0x187c00185bf0b72 0x20cc00080210086 0x1a2416f403b8042 0x1c5404a894504be) (w 0x56c42a86950b42 0x35440ca8111023e 0x16fc2dc80110006 0x1fc2e1887511f2)) (q (w 0x1a443f487250dfe 0x84021861f0076 0x89c46f40878002 0x170c43a8087020f) (w 0x21e00080210076 0x105c01485e91289 0x16843c082d3012a 0x23e4008852d03c2))) (q (q (w 0xf0c08e40298222 0x237c4a7802910aa 0x35440ca80fb02b6 0x25242dc85bf0006) (w 0x1fc2e1887511f2 0x1f7c3df87e90dfe 0x10c30f803b0d22 0x41c04380010042)) (q (w 0x170c01088750076 0x29bc61540218002 0x225c3e188f307be 0x1d6c1de86e105de) (w 0xb143ef897d0fd2 0xa634887e70f72 0xee18d809f1425 0x158401d816b11a5))))))) (q (q (q (q (q (q (w 0x42df85b90022 0x230a01dc0210006 0x10b428a848d08b6 0xec416831b0abe) (w 0x16fc2dc80110006 0x2e8201dc0210002 0x8428f89251352 0x1f143f640438006)) (q (w 0x151448d841704be 0xef42d081430a1a 0x41e12f8a16810f 0x16ac0438b8f109d) (w 0x42df85b90022 0x21e00185610042 0x47657e81a10ff1 0x4400188d9010e))) (q (q (w 0x8400085bf0b72 0x41c2f940878086 0x147c0bb855902fa 0x21c61880db0042) (w 0x16fc2dc80110ac2 0x10e02180030002 0x10c083c45b0c81 0x1584043842d0a2a)) (q (w 0x42df85b90022 0x41c46140438006 0x20b4216855f0a2a 0x16fc2dc80110042) (w 0xec02180030002 0x88c086884e8077 0x1584010851f0e02 0x42df85b90022)))) (q (q (q (w 0x4dc0d340438006 0x154c18c81b5015e 0x26c28b848f08ba 0x10c2168c310472) (w 0x442e180030ac2 0x87400085bf0b72 0x123c02b81a68087 0x42c4da83f517a6)) (q (w 0x10b43fd881d0a2e 0x20b411682230abe 0xc01d8043103e 0x16fc2dc80110b86) (w 0x26b201dc0210002 0x6b432d89bb198e 0x10b460b89970a7a 0x13c416855f0fc2))) (q (q (w 0x44001851f0076 0x8400085bf0b72 0x175401489248077 0x16ac34887e70f72) (w 0x16fc2dc80110972 0x247c47680010e02 0xa5c5bb40298042 0xa430588d30087)) (q (w 0x13e01080010a9a 0x16841fa8b870501 0x24944f880f3109e 0x4446c804f0052) (w 0x401085bf0b72 0x125a014c03b0006 0x4445c880690636 0x17542c184ff0a8a))))) (q (q (q (q (w 0x1a443f387b90ba2 0x10b42af803b0b56 0x42df85b90022 0x31b45fe404f8006) (w 0x18404b84cf0a7e 0x116c5af8493091a 0x186216855f0a3e 0xcc30281650919)) (q (w 0x13c30580610a2a 0xc014855f085a 0x42df85b90022 0x2492014c03b0312) (w 0x247c4768075077a 0x4438088d9023a 0xec01085bf0b72 0x1562027c0030002))) (q (q (w 0x1d2c0aa8b5f030e 0x17442c185450222 0x147c34887e70f72 0xec0c480210b56) (w 0xa4027842d0abe 0x42df85b90022 0x41c52e40618006 0x10b403085150066)) (q (w 0xc014804f0abe 0x42df85b90022 0x31b428b89ac8053 0x10b42d0810b13f6) (w 0x1c0442087ff0abe 0x170c11a823f0452 0x13e2df85b90022 0x181c0a780e70031)))) (q (q (q (w 0x23b446c86910716 0xec0278029124a 0x6600180010042 0x442fa808b1a8d) (w 0x13c01485bf0b72 0x8400180010076 0x2a3c49240198032 0x17442c18781109e)) (q (w 0x16ac34887e70f72 0x151c00c80051ad2 0x8401d804f0052 0x42df80030b72) (w 0x440018019023a 0x6600085bf0b72 0x331c4dd89ad0501 0x305c29e8997035a))) (q (q (w 0x642af87e1085a 0x147c01d804f0052 0x16fc2dc80110006 0x220a00cc0210002) (w 0x10b42af8515020e 0x4401080191232 0xc00085bf0b72 0x13bc5cf80168003)) (q (w 0x3d200cc47f052e 0x861238c4507c2 0x144c0084029868a 0xee1a28c450042) (w 0x33c55885c11a45 0x13e12381830a26 0x2ac05883e9039d 0x1d6c36582e880c3)))))) (q (q (q (q (q (w 0x21e123803a80eb 0x28bc0cb881900d2 0x2740148818819f 0x14240c640298b9a) (w 0x27649188191afe 0x3ce41e814308c5 0x24cc28f885f0a8e 0x42e3528ab8820f)) (q (w 0x436520880317c1 0x252c59689a517e1 0x43408a86b50ef6 0xd3c1728a7b05ce) (w 0xa5407883890192 0x42c48780450106 0x183c04e83450d52 0x133426b89570bb6))) (q (q (w 0x24344b18b29012a 0x257c120896b077a 0x16e43d885ab1246 0x2cb40ea40838b7e) (w 0x55c37e87b9032e 0x4441ad8be10e82 0x1ec42a7843b0106 0x25ac1de890d12c6)) (q (w 0x20e43f89230482 0x296a04acbe906cd 0x1dec04a815706a6 0x1d6437c87b9165a) (w 0x9041de8bf10eaa 0x3a42708cf4812b 0xb02064c1ff0bda 0x1ab41ba851d0cde)))) (q (q (q (w 0x204426410b8d0e 0x1544085869304c6 0xdc020860f0192 0x10ec59489570bb6) (w 0x258c006814d1ac2 0x248c4af851f121a 0x8c3658ab4801b 0x1ab4028866b0f7a)) (q (w 0x16c69982e70682 0x7fc064806501d2 0xf7c1ee800d15d2 0x21fc041809507b6) (w 0x164c1de890d12c6 0x62442f89330b0e 0x165c08389230482 0x362c1896b0b1e))) (q (q (w 0xea402284e10bd9 0x2a9c5ad8115169e 0x1bfc3db80cf184e 0x105c23c87750ee2) (w 0x20646bf85091652 0x121410c81eb048e 0xfcc0c18be7088e 0x151c1018a790b86)) (q (w 0x62428f890d12c6 0x272011c9230482 0x133407889570c1e 0x110419d84d70872) (w 0x121429d8063069e 0xfd45748bd30a42 0x6242d587b10b7e 0xde2ce892312be))))) (q (q (q (q (w 0xf6c01b8be5014d 0x8c43f800d012a 0x164c48689631246 0x24cc28f885f0b0e) (w 0x163c2cb81070482 0x2132006c58312d6 0x2dfc2818c5913f6 0x8e28f855f03ea)) (q (w 0x180c4c18707038d 0x2541ed829716ee 0x11fc491890d12c6 0x260c4e240378cb2) (w 0xdc43f82970306 0x8c006847f0cb2 0x161c2c98583020e 0x165c42f858f1266))) (q (q (w 0xd3c1c1400d92d6 0x200a01bc3e905ca 0x16d437f83b11b26 0x14437987bd0a02) (w 0x2541ee83df0482 0xcbc12c89de8083 0x24344b183bd0082 0x170c033405b8482)) (q (w 0x267c0d0884c80cb 0x16c032887e80cf 0x248c0c482a30a3e 0x8c28f854701e6) (w 0x65a02dc93310be 0x1704704408188a2 0x164c2c3805a8107 0x342c1858f0b2e)))) (q (q (q (w 0x1f8c6ed400d92d6 0x5d459f405b8576 0x27612385250b76 0x3ba006c00d1299) (w 0x34b2053c4851bbe 0xb52064c64d0a32 0x2ba42bb40cf93ae 0x3600688e881d3)) (q (w 0x3be2d0859f0021 0x20646bf85091511 0x44c42640f39246 0x140c2d08010820f) (w 0x8e2af80230d42 0x10d4257845518d1 0x1c1204bc4fd012e 0x25aa07fcb4f01fe))) (q (q (w 0x3fa085c6f719da 0x3fe486800d0a8e 0x17442ca837d1211 0x1d44018904821b) (w 0x1afc08687bd0eb6 0x11c03b80ff02ae 0x340858c95032e 0xeec120890d12c6)) (q (w 0x25aa023c8e9023e 0x1de499807594ae 0x253441e804710bd 0x2842eb40479246) (w 0x25f43ac87bd0ba2 0x28637b86fd0dfe 0x445da80610225 0x91c01080bd011e)))))))) (q (q (q (q (q (q (q (w 0x2cfa047c34514f2 0x16ac27f887f067e 0x2fc42e885d7041a 0x65c3a987b300d2) (w 0xef407986c30322 0x3448682410142 0x206427f808e817b 0x170c0068aef0bae)) (q (w 0x9f45ee83a4811f 0x1d6c4be8bf1080e 0x80c04787bd0f66 0xef41208963001a) (w 0x834607408f92d6 0xdf416280950ef6 0x90405085d11bee 0x1ec4018194812b))) (q (q (w 0x2fc42038bdd07be 0x1ef43d9875b12fa 0x454047887f012a 0x28405e81110246) (w 0x258c006896b077a 0x25344748241121a 0x253447480771246 0x1ec2023c83d008e)) (q (w 0x5540348bd91426 0x157c0858c95032e 0x1ee08f88e90482 0x3403d8a511265) (w 0xc6c08f88e90776 0x4ec4da80ce80f7 0x64c57482810ab2 0x217c28f855f012e)))) (q (q (q (w 0x11c474807700f6 0x65a023c94d107a 0x11c491807f0216 0x20f408f894d046a) (w 0xf1c4fa835e80ef 0xcc4ab825f12d6 0x20f4006885f00ee 0x13f41404077808e)) (q (w 0x147c55e819312da 0x2844b5407b8abe 0x34491807f032e 0x23a40118241121a) (w 0x1dc023894d107a 0x25e2fe8010811f 0x2faa032c51f00c9 0x1d6c35d80bd8dc2))) (q (q (w 0x25455087bd02b6 0x21fc4b580a1077a 0x258c006892300ca 0xa8c0118241121a) (w 0x23c091811511d2 0x11c4a6883d00ee 0x24cc564896a8047 0x24cc03a88e8808f)) (q (w 0x8e4a6883d0046 0x2f9c34284450711 0xd0c0784065890a 0x1de084890e80eb) (w 0xf62047c0650431 0x16fc2304095828e 0x261c33e82f6819f 0x3ce2b185c307e6))))) (q (q (q (q (w 0x1e44033809500ed 0x147c2a381891912 0x1de564893280cf 0xe3c1cd845f0aed) (w 0x140456d409582ee 0xf7c0f285d3077e 0x1b5c36487b90ea6 0x8ec1dd8ac319da)) (q (w 0x3fc088804a81ff 0x1ec443f84b9012a 0x16ac4b58bf70b3a 0x2b345e9853b00be) (w 0x151c28f8c891746 0x6244868963001a 0x5dc474892310be 0x217c023894d0046))) (q (q (w 0x8c1c78018808f 0xe4202fc0470033 0x10043708dd31896 0x1c7408881190252) (w 0x12e441580ff0ea6 0x21fc2d587b112ae 0x2fdc2b08acd00ce 0x248c4b1890d001a)) (q (w 0x11c42f823b0776 0x25ac011817700be 0x25ac03b894d11d2 0x10c4487404790be) (w 0x195c099817b0a2a 0x27c18d85630b86 0x2b4c04a884c80bf 0x5dc27780cf189e)))) (q (q (q (w 0x11b418d809f00be 0x17e01180470ac6 0x2b342d58a2b12d5 0x8ec1dd8023001a) (w 0x1b64013407790be 0x37d41df872f03d2 0x1d4c1ee83df0d92 0x14dc56b86d71586)) (q (w 0x1dc499812b12d6 0x313c43f884d0972 0x17c0bb80f3019e 0x3447483bb0476) (w 0x158c236885f12c6 0x9e4a68023008e 0x2ce434085cd158d 0x116c02fcb47116a))) (q (q (w 0x11c2b180270c4e 0x12144db40278046 0x5c429381cd0aba 0x1ecc67286b0808f) (w 0xccc1218aef0f7a 0x29a03bc61700fa 0xec0308c410b8e 0xee2e183ed0676)) (q (w 0x206428482431459 0x5c4b583bd0076 0x9140b885c3008e 0x23a44918027001a) (w 0x8bc1b140178046 0x13c4426403b877a 0x339c0588c451882 0xec40c80990496)))))) (q (q (q (q (q (w 0x5dc1c785770682 0x3400b887f12d6 0x8c4748923004e 0x20641f980c4802f) (w 0x257c013800d00ee 0x8c2b089331246 0x2f201dc8e9002e 0xef411787ef0ea6)) (q (w 0xb3418b8d88808f 0x1c44be876f01a6 0x1aec3d987b5089e 0x46c096804708d6) (w 0x8bc4b583bd0d6e 0x5c30b803b10fe 0x243400685611266 0x248c4af802312c6))) (q (q (w 0xccc66a403b91d2 0x92c286881912ae 0x5dc566832d0f62 0x25ac43f83bd045e) (w 0x24cc0a1851f17ee 0xec47480270046 0x92c05b4061802e 0x1dc088881902ee)) (q (w 0x5c030896b0d6e 0x3449188e90076 0x25344af80270046 0x9c24c8022802f) (w 0xec07980228077 0xca406a4061802e 0x1d4c56784071032 0xef421789571056)))) (q (q (q (w 0x206454b8df480e3 0x9c00680710136 0x8bc1de80230ac6 0x33c627884c80e3) (w 0x21fc038817700ef 0x23a401d896b00c2 0x253400b846d0ac6 0x6600c80178046)) (q (w 0x265440c85c30171 0x34474896b077a 0x253449180270046 0x25e4580403b8032) (w 0x50c2b0851f00ce 0x9e00b80270046 0x11c25e87b308d5 0x248c4b1890d12d6))) (q (q (w 0x340138933045e 0xec43f8019129a 0x158c02f400d91d2 0x5c006862708b6) (w 0x60c047400d8046 0x2741a188ca802f 0x5410c40198b76 0x36645f0401586f6)) (q (w 0x8e22688e70946 0x176414b84670c05 0xee0068808804f 0xa5c1f981c70c05) (w 0x11e32c847f0b56 0x260c031867b0e91 0xfcc5bb805f8c06 0x3423f8659052e))))) (q (q (q (q (w 0x164c09f8b7680c3 0x16cc36a8023052e 0xef4030887f02ba 0x243401d847f12d6) (w 0x34491894112c6 0x20f4474894d0482 0x165c05081968047 0x1502030c241023e)) (q (w 0x243c3a4814d087e 0x2af44908dd107e6 0x295c49985bd12ae 0x15a41de89630482) (w 0x18442f803b1282 0x248c011807f12d6 0x20f4474800d129a 0xcbc020403b921a))) (q (q (w 0x16a418386d50a0a 0xec43f815d0b66 0x904011896b077a 0x25044b1890d129a) (w 0x20f4006892311d2 0x3942608bce8047 0x1ee43a989ed0176 0x18456186c30d92)) (q (w 0x47c1dd85ad0b62 0x217c110896b129a 0x344a08963121a 0x8c236883d11d2) (w 0x32845a887848077 0x2e5a020c0730d6a 0x2064123802f07da 0x5540af81590082)))) (q (q (q (w 0x2af422881970322 0xef42d58963121a 0x24cc53c85cd0482 0x20f44b588e914ae) (w 0x25042d9887f0076 0x141a020c023001a 0x3002030c4a30b26 0x25042d9887f008e)) (q (w 0x361c2034047801a 0x27343ac8593127e 0xef437b86fd0142 0x213432f8aa480cf) (w 0x128c4cd84b90cfe 0x19c0ca803502aa 0x243402382a304be 0x16b412085ab12c6))) (q (q (w 0x16cc43f8a790b62 0x24cc01989571282 0xec4b588e914ae 0x11e011883d001a) (w 0x1860358d9900c1 0x128c3a985930fdd 0x1b41948d99080e 0x18440c80290042)) (q (w 0x1734020804700d2 0x24cc0198a7912ae 0x16c42d98a5710fe 0x258c48682410b5a) (w 0x25ac1de883d1282 0x23a400680230076 0x904040403b929a 0x1d4c07285d48083))))))) (q (q (q (q (q (q (w 0xd6c3a089cd0f72 0x29e401180290082 0x21fc0818a571266 0xec1208be102ba) (w 0x2504474896b077a 0xba014c83d001a 0x266c40c834f172e 0x173401482a300b6)) (q (w 0x57443f8abd14f2 0x295c5f0893302aa 0x20f400689410482 0x25ac1de81030046) (w 0x2af4140402991d2 0xa6014894c8083 0x180c426868118f1 0x196414b85831a22))) (q (q (w 0xc6c4a08c011456 0x34120803b0222 0x23a44b583bd0046 0xa4093893314f2) (w 0x297a023c103107a 0xe7a030cddb0fc6 0xcf41a1803702f2 0x4441238abd005e)) (q (w 0xa8c0818a790b9a 0x24cc0238a2b0b06 0xec0118029024e 0x23a4120896b077a) (w 0xccc4ef402f907a 0x11c12f802f1032 0x49c499803312ae 0x9041de80230052)))) (q (q (q (w 0xbe474896b107a 0x180c3408c2518fd 0xc6c32c8297116a 0x111c0218c00806f) (w 0x160c01b8c00808f 0x44418d80470f36 0x8c01481271266 0x20f4017887f02ba)) (q (w 0x11e006894111d2 0x25d2033c82b0f39 0x28042ea806709c6 0x164c54980350946) (w 0xbc43f80471456 0x258c48682410daa 0x255c01d800d1282 0xa409389330066))) (q (q (w 0x25ac1de8023107a 0xb2011c94d11d2 0xb60638029826e 0xbe15e89a5159d) (w 0x3ba01ac08d0afd 0x3114083403b8bf2 0x50c680839f0686 0x6d201dc03b0046)) (q (w 0x263455e814315b2 0x9140b7846d1266 0x3340ed82e4808f 0xb3c10c8217109a) (w 0x1b444b540678492 0x266414b8bd680d7 0x2a92036c16f071e 0x29140578519170a))))) (q (q (q (q (w 0x92410c80cd00ce 0x19e04683f302de 0x3dc038c66d1529 0xb741a180ad03ba) (w 0x85c007808d00ce 0x3e1f9816f0492 0x194462682850611 0x2e5c4268015016a)) (q (w 0x7644cd89c505ca 0x3c140835103ae 0x86410b80cd018e 0x265440c824918fa) (w 0x7844b583d50b2e 0xeec036816f07e6 0x250449188e90046 0x16ac035400f801a))) (q (q (w 0x23a41dd823b001e 0x8c0b58c00801f 0xbca033c00d1282 0x3c43f896b0b66) (w 0x3e006894111d2 0x102a035c099010d 0x2ac01d406d9942 0x206410e8023011a)) (q (w 0x23a4117887f0486 0x3aa039c00f10be 0x1d5c10c86df017e 0xccc0178acf0b56) (w 0xea03ec07d0a12 0x206402680350166 0xfcc0b78abd00fa 0xef44918023048a)))) (q (q (q (w 0x19c007885f12d6 0xcac219403b91d2 0x101c3f68d2f0d3a 0x1d6c365897d0dc2) (w 0x1f61de87bd0f66 0x1f3c3f68d2f0c91 0x1d4c39689cd12fa 0x164c03e8a350146)) (q (w 0xef42d986d51456 0x25ac033803b10fe 0x248c4748963121a 0x1e2201dc00d1282) (w 0x21fa03ecb11077a 0x1f42d585b30172 0xef403389951032 0xec4998b110b1e))) (q (q (w 0x250449188e90046 0xee007885f001a 0x2cc53680730081 0x21fc1f9804d0a32) (w 0x2064007885f045e 0x8c474803b0486 0xa8470087928083 0xd440fd89c509a6)) (q (w 0x163c0da8035039a 0x322c02089330ace 0x25ac5368a1f077a 0x13403580b30a32) (w 0x21fc1f9816f179a 0x874121822f1032 0x248c007885f0076 0x3e00688e90046)))))) (q (q (q (q (q (w 0x22fc0dc85c90051 0x5ac1c7831b095a 0x3c2b2800d013e 0xb407a40298046) (w 0xb60b78249036a 0x290c6c28bfb1b19 0x146c2b28ca9086a 0x1fdc38481e6806b)) (q (w 0x83c06086ab079a 0xec45f810e8077 0xd4140852306a2 0x4a435a804502c6) (w 0x1d7425881110232 0x252c53785d30f06 0x146c016887f0b66 0x101c40c83290136))) (q (q (w 0x1c2c3d98697120a 0x165c29487ef0ea6 0x243442f823b0776 0x11b4006894112c6) (w 0xa447480230aca 0x25ac007803312ae 0xcc4158956805b 0x23a44b583bd0052)) (q (w 0x22fc0da403b801e 0x92c04d851b1716 0x2b3c20388190652 0x21fc117803b0ea6) (w 0xb41de8143008e 0x14b42b2802912d6 0xa600788e90046 0x2b3c3a9882b02d1)))) (q (q (q (w 0x16b42d880491032 0x3c23680230b56 0x2b2442f83bd0b1e 0xa44998b1100ce) (w 0xfcc006894111d2 0x97c65e8956805b 0x8433a8a1504ae 0x90c40c809b009a)) (q (w 0x2f342e6802d00fa 0x8c1f9816f048a 0x163c35b8111001e 0x2c440338ac910be) (w 0x250447480291266 0x16cc03e400f801a 0x24cc007887f045e 0x344a088e90052))) (q (q (w 0x2ef449b400d929a 0x8628c8010801f 0xa02011c5ad0da9 0x47c18240298bbe) (w 0xa441c0402d801a 0x106345800c8077 0x250c023c0010019 0x19e000893a8093)) (q (w 0x122035c0011285 0x21ca039c00d0d16 0x446e407d8002 0x17a043c00d0103) (w 0x432c804307e6 0x19c23f846d052e 0x449b4043801a 0x1864013893880bf))))) (q (q (q (q (w 0x24f447a81050cb2 0x10c03e8001001a 0x31f2013c00d00ce 0x2a84626824702aa) (w 0xb4120893910a6 0x203c1f989371056 0x19c236807d008e 0xef43ad8ddb0dfe)) (q (w 0x9c35987e90fbe 0xb60068073010e 0x12ac01682270339 0x1fa43ef86ff12fa) (w 0xef4013822b0d66 0x1cc006846d010e 0x8a46a58194804f 0xb60ae89750b66))) (q (q (w 0x9e006868b004d 0x9a021c00111e9 0x20c2013c00d0d12 0x34013808d8002) (w 0x24e2013c00d0d16 0x198c22c408f8002 0x136401b40958936 0xa5c688829901de)) (q (w 0x2661f489e2806f 0x214a04ec001122d 0xdc00740a18002 0x27405080870002) (w 0x1cc4f8802700ce 0x29e4008400f801a 0x1a2c0074037812a 0x164c6ea400f801a)))) (q (q (q (w 0x34344800e8147 0x19e3448066801f 0x34007804100bd 0xc341778100801f) (w 0x1d6c1de824117e2 0x1b2c49f87df12fa 0x3430d86910fd2 0x1ec46e404184be)) (q (w 0xa4c019808f0082 0x3403e89f10142 0x106006809d0006 0x1dec5e78a5b14bd) (w 0x19142e885d70b6a 0xb14415888b0d32 0x1f9c37f87b91b26 0x186c34887e90fbe))) (q (q (w 0x10c1498033011e 0x104114800d013a 0x9c02f800d0006 0x1a2c0078073001a) (w 0x3e006808d001a 0x3a013c4350501 0x5ac007c00d0d16 0x34000800d0bd6)) (q (w 0x10e06d89908083 0xef40068a530081 0x6bc48b40738092 0x1040078189000e) (w 0x8bc023893d001a 0x10d428884fc80f7 0x159404d81b50d82 0x32203ec24b0286))))))))) (q (q (q (q (q (q (q (q (w 0x29e402680ef1ad2 0x5bc12583f318fa 0x203c03e807b10e6 0x11c024885300e6) (w 0x20ac49c404d801e 0x10434887df009a 0x1241de8047001a 0x31d446e800d0006)) (q (w 0x39c348404d808e 0x340078189000e 0x11c63a804d0092 0x126006868b010e) (w 0x11c00780430cc9 0x34024861b0c3e 0x3600680030082 0x6404b400f9946))) (q (q (w 0x340c18013009e 0x106345806a8033 0xc545ba80f104a1 0xa0405282a11496) (w 0x5c03280631bbe 0x147c21f808317ce 0xd2404c83e90306 0x1a2c04e4017801a)) (q (w 0x11e0a883d88087 0x13da020c04112d5 0x4f41b74049801a 0x34023404d869a) (w 0x136006804c808f 0x122027c00d0b31 0x8bc0d740498d16 0xb1c17c88c880cb)))) (q (q (q (w 0x3414a838b0586 0x4c033406b88ae 0x2502033c68b001a 0x5245d2400f801e) (w 0x19c41e800d00ce 0x273c035890e80e7 0x9d41c582b7009a 0x1ee00680670692)) (q (w 0x1be436f80250d7d 0x28c07d815b0416 0x16c3aa87570b6a 0x37d4017899500c2) (w 0x34460f40258a12 0x358407781f70a26 0x7ca017c00d035a 0xe246eb831d03da))) (q (q (w 0xbc574890f014a 0x9440c8b9711ae 0xdc417283ad0cc2 0x24344b180410696) (w 0x253403d81891246 0x24c40a9803300e6 0x19c0d683490462 0x361c66b4025801a)) (q (w 0x32b41628b2d0dc2 0x1c843b987b90eae 0xe2414482b10e46 0x9412b827f15d2) (w 0x185c03f890d12c6 0x4c4af892300f6 0x25340a9803300e6 0xd2411889310082))))) (q (q (q (q (w 0x960068067035a 0x18c61f85090599 0x122c00b8819088e 0x9443f81830032) (w 0xd240d682311262 0x1ec30b807f0312 0x147c009895f1246 0x25340a9803300e6)) (q (w 0x66006804100ce 0x16ac1688b6b0e3d 0xf5c031839503fe 0x1140a983491262) (w 0x2132012c00d030a 0x144c28c82cd1c26 0xd0c181805509fe 0x24344b18185004a))) (q (q (w 0x206442f815300fe 0xf42012c00d132a 0x2d64195802f8f7a 0x55455083070dfe) (w 0x24c41eb8389072a 0x11600681530692 0x12146ef84a50061 0x28ec2d5855d0bda)) (q (w 0x54c1a4838907b6 0x19ac0e34031801a 0x10fc64d8bbf0a9e 0xc45748379008e) (w 0xa84022864f0686 0x24344b182e1004a 0x147c009895f0c2e 0xf0c2cb89951032)))) (q (q (q (w 0x1ec491804110be 0x80c1268033129a 0x1cc0c480670032 0xf740174025801a) (w 0xe5c37f8b5907be 0xbe2cb83c3032e 0x4441a4802506e1 0x54c00c885f005e)) (q (w 0x1cc03d807f129a 0x258c48680331246 0x96006804100ce 0x32b41628b2d03e1) (w 0x25f43b987b90d46 0xa24158871d0e46 0x28244988ae90712 0x9412b827b04fe))) (q (q (w 0x1fc1a4890d0bba 0x257c491807b0c2e 0x54c01980730026 0x6442f85970786) (w 0x34033894d0082 0xb6c00b8b28804b 0x11a43d582a11b0a 0xfcc6f1848b00c6)) (q (w 0xd2400980330306 0x5e00680730312 0x4444e78ae90645 0x5c43f802f004a) (w 0x258c020801910be 0x1ec03f8349121a 0x1cc4a0894d1246 0x3403381530066)))))) (q (q (q (q (q (w 0x3401e806711d2 0x158c2368076802f 0x3412383ca8033 0x1a6c17a869e804b) (w 0x2140488280805f 0xce006836a8063 0x1bc201ec00d06dd 0x341b84041801a)) (q (w 0x11e0068372808b 0x6b202ac00d0e75 0x3409a405b801a 0x1ce006813c80c7) (w 0x54203bc00d0289 0x341a4407b801a 0x20e006827a80fb 0x1cf2042c00d04fd))) (q (q (w 0x3447b4087801a 0x2460068954811f 0x262204bc00d12e1 0x345254099801a) (w 0x27600688428137 0x2a2050c00d05a5 0x3400240a3801a 0x2960068a22800b)) (q (w 0x286a053c00d14f9 0x3455140a9801a 0x2b60068b188157 0x27ca057c00d1121) (w 0x3409740b1801a 0x2e60068ba4816f 0x99a05ec00d0645 0x3400940bf801a)))) (q (q (q (w 0x3060068c348027 0x142a062c00d0345 0x340cf40c7801a 0x33600681388193) (w 0x502068c00d0719 0x340a440d3801a 0x36e006848281ab 0x9d2072c00d0295)) (q (w 0x341ac40eb801a 0x3d600682e281e7 0x7f207bc00d04e5 0x340a940ff801a) (w 0x40e006897e8203 0xe2a082c00d05f5 0x341364107801a 0x42e00682fe8213))) (q (q (w 0x15e2086c00d056d 0x34268410f801a 0x456006852a8227 0x181a08cc00d04dd) (w 0x3410a411b801a 0x47e0068230823b 0xdb2045c00d0115 0x394140400d801a)) (q (w 0x128c2c5802e81cb 0xc499402f8fa2 0x48e02f894c8243 0x48a093c0031281) (w 0xc41e412998e6 0x20604088e88257 0xa02096c06712d5 0x41c07580ad0216))))) (q (q (q (q (w 0x42c00b812a8217 0x1ac085412b8236 0x12408680eb107a 0x19c49940498256) (w 0x13ec16b406b802e 0x70c0e08403032a 0x1dec1d48209040e 0x79427284c10ae2)) (q (w 0x1ecc38480bb0ed2 0x1b7460d87530dee 0x253442f858f117a 0x43c08883ad121a) (w 0x4b403580490202 0x23c2a38a0b00ce 0x3ac22b85e50522 0x126086807d020e))) (q (q (w 0x124007c067001d 0x3ae00188e88093 0xaea00bc049002e 0x2c2a024c0790f8e) (w 0xfc202410b9576 0xfe53286bd0dc2 0x8607885130041 0xccc20188bd0ea5)) (q (w 0xbe418180211032 0x16442f80870786 0x34c0418c4100ba 0x2bb405782810222) (w 0x3408c80b9020a 0x1f405680d1117e 0x25340358101002e 0x2bfa010c12d00ce)))) (q (q (q (w 0x25f43de87290016 0x1af402cc6f70dfe 0x163c1cc872b0efe 0xedc199832f0656) (w 0x1002041c58f093e 0x17741e184c70eb2 0x2b600b858f0202 0xfcc6f185c30029)) (q (w 0x206443f82470152 0x4c03e83330106 0x151c5058101002e 0x19c486812d00d6) (w 0x2e635e8392815f 0xc5c18589ff005d 0x2e443f83a90162 0x2c2998111023e))) (q (q (w 0x1ee439485d109ca 0x1d644ce897d0df2 0x2bc66c87530eaa 0x8441e80ad10be) (w 0x40400b807d0bba 0x163c48685471416 0x1ac0968067129a 0x2fe426387f48017)) (q (w 0x2bc1fb86ed10be 0x1774195832f0106 0x24342a38a0b0202 0x5c096894d0b1e) (w 0x2c1ed800d107a 0x225a010c06b00ce 0x1ef439482c50f0a 0xbe575803f0dfe))))))) (q (q (q (q (q (q (w 0x1be43dc8b4114bd 0x163c01787550eb2 0x1e3402c402f87ba 0x101c1e089ff051a) (w 0x6c201fc3b70b1e 0x1ca42e882c509ca 0x1d4c3ac897d0f72 0xedc1ef802f007e)) (q (w 0x7ac08f402f8b1e 0x1f415080b100ba 0x11201fc0170026 0x7ac10d808503da) (w 0xfc109831d0502 0x3406582510136 0x170c03e8de30306 0x91c4d7885e807f))) (q (q (w 0x378c2e1803f002a 0x84017887f0152 0x2c1ed800d107a 0x1f42ee894d0b1e) (w 0x282c08080170026 0x2434035812d0a8e 0x1732005c00f00ce 0x202007c3f300e2)) (q (w 0x2e0098c010016 0x4e039807b0501 0x5603d80f70079 0x6e403180770501) (w 0x41c0bb8563013e 0x42417240178236 0x18c05580470746 0x392010c1150502)))) (q (q (q (w 0x7dc06d403f819a 0x25c1414059940a 0x166c20e8a8c80bb 0x217c0c48933199a) (w 0x2c02e803c80cf 0x7427283cc807b 0x2ec2e882ed01be 0x1bdc3d98ad1032e)) (q (w 0x88445e86dd0012 0x166c1e18189199a 0x2ae2004c12110be 0xea00ec281013a) (w 0xee083807d07e2 0x21a00ec0130039 0x15c498810901b2 0x7414a83850702))) (q (q (w 0x41c03e8015014a 0x1074347401d8076 0x4a449183ad0b1e 0x3400b802107b6) (w 0x4844ab8101107a 0x46c2fb85db003a 0x1a2401d896b020e 0x3dc07440178016)) (q (w 0x11a010c1070212 0x2f3a023c03f011e 0x1ca42da84c101c6 0x1ecc2018ca707ca) (w 0xf0c45e86dd0ea6 0x13ca02ec46d0246 0x1041ed805d0ad6 0x40457482810182))))) (q (q (q (q (w 0x2a443f890d12c6 0x217c00b8189199a 0x41c08d8021008e 0x48401d812712d6) (w 0x17dc2ed8689003a 0x40402e406b8016 0x2a443f890d12c6 0x5c0c48121199a)) (q (w 0x46c010804710be 0x176c00e812712d6 0x1041ed803b0bee 0x1760058689020e) (w 0x112c0ad806f00a5 0x1cac36686af0186 0x7040e1870f0e22 0x1f0415581e5017e))) (q (q (w 0x1e3c3ca86450e12 0x107459e84b30f32 0xb9c02e89230c1e 0x40406081030512) (w 0x21fc4ab890d12c6 0x5c0c48ccd0152 0x11c42f859b0786 0x25ac083811b0042)) (q (w 0x74090803b024e 0x6c2fb85db0d12 0x2e6a029c00b00d6 0x1bdc3d9818f01c2) (w 0x206409188bd0dba 0x3334080831b0596 0xf0c00b81890242 0x46c010804710be)))) (q (q (q (w 0x74093896b020e 0x1a2401d85f70bb6 0x2c029815500d6 0x7941e780be80bb) (w 0x1e5403787090f82 0x107459e80670f32 0x55402e89230c1e 0x166c035801b00a6)) (q (w 0x11c42f8ccd0786 0x25ac00b81890042 0x49c054811b10fe 0xec4868101020e) (w 0x17dc2ed801d0242 0x1a34005868912ae 0x176c00e8002802f 0x36200dc08b0016))) (q (q (w 0x134019828100ae 0x257a010c10700fa 0x5e00b801b0116 0xe1449881090041) (w 0x1f400a82970702 0x176c00e4015820e 0x560058121002a 0x5c00a852d01d5)) (q (w 0x5e046883c802b 0x93a00dc68b0119 0x32a40fb801d806a 0x5dc48b8565014e) (w 0x44c05e803d02e6 0x1f406a80d10122 0x16200bc017002a 0x7604c801d0aca)))))) (q (q (q (q (q (w 0x86090868b002d 0x844c7801d1245 0x44c05e803d02e6 0x1f406a80d10122) (w 0x5409080170a8e 0x146c0188024803b 0x5c00e8d748043 0xccc3a340178242)) (q (w 0x1a2c002401d802a 0x10b428a84de804b 0x25401b80b101de 0xfcc03e86271a56) (w 0x5401280168063 0x1a2c02f40258016 0x9a012c0250067 0x189c45a8491053e))) (q (q (w 0x2f3c38684e6804f 0x25d44e885870f3e 0x260401384470f36 0x146c07c80fd1802) (w 0x7c40c80a100d2 0x233c1128cff1902 0x255c4b1896b0482 0x142d9815d121a)) (q (w 0x7e0058015002e 0xb1464184e301b9 0x1ef44ba86e11792 0x1bf437f897b0eb2) (w 0x9042d9801f0dea 0x258c4b58017000a 0x7e0058015121a 0x257c15686111759)))) (q (q (q (w 0xc4130802b0512 0x34340aa80a3138a 0x255c03e88cf14be 0x206403c81e1121a) (w 0x2c00a8abd0042 0x95c18982ac804f 0xeb41d980450dda 0x1d6465c8acf15d6)) (q (w 0x9c37d86fd0e42 0x8440c80790666 0x16c00f887f157a 0x14120807d03c2) (w 0x544b58963002e 0x16cc515401f8016 0x4425c8bce804f 0x152454a809500c2))) (q (q (w 0x28b432c86270b62 0x8c2cb8c0105e6 0x5412080050786 0x9c43f83f30016) (w 0x7c42f85970786 0x141208963121a 0x2c00a896b002e 0x94474894d004a)) (q (w 0x5c4918043002f 0x1ff407640178242 0x194194831d0ffe 0xe45ce87c30702) (w 0x110c6b389310192 0xbf405e803d014a 0x344048811304ae 0x1fe4080807d018a))))) (q (q (q (q (w 0x25f43f4872508da 0x16c0f086b30fbe 0x31c00d800b002a 0x210200fc129000e) (w 0x2e740738df700a2 0x23cc197832b018e 0x24408983ad0f86 0x11b43fc8101000e)) (q (w 0x1f9c3dc87df12fa 0x6c00a800b0d66 0x217a003c129003e 0x257c2cb8863011e) (w 0x25042d9868d1456 0xeb40948105018e 0x24408982fd10fe 0x40403e80c501a2))) (q (q (w 0x1e00b8007107a 0x233c43b84210141 0x11b41158005005a 0x1f744bd87df0f7e) (w 0x65407d87e70f72 0x1fc35987e90dfe 0x5408080171aa2 0x360443a401b8016)) (q (w 0x1acc3f486ff00be 0x39c00d401f802a 0x7c002802d1102 0x1fa437f846d0456) (w 0x1f9c3dc87dd12f6 0x2c00380170d66 0x24c251401b802a 0x32b44678cc3009e)))) (q (q (q (w 0x1dcc11580050892 0x65407d87e70f72 0x1c94425807f0dfe 0x1fe46a886b30fd2) (w 0xcc005801508da 0x95c02283ad173a 0x6c4e282890562 0x1c944be819502aa)) (q (w 0x1fa43ef81110dfe 0x11b43fc86b31aa2 0x1f4003801700fe 0x6e00580150202) (w 0xb141e8832b19ad 0x1d643de825b0dc2 0x1bf437f85050e42 0x32042d484490df6))) (q (q (w 0x243443f896b0c3a 0x1403f896312ae 0x2534080800b002a 0xa7433a8326803f) (w 0x47452283c901ae 0xfd42e28aa5038e 0x196402d8a790052 0x2c1f9807d02fe)) (q (w 0x2eac2d582f28047 0x4c42f804b0cfa 0x19640bf8023152a 0x11b42b4896b1802) (w 0x7c1f9807d0312 0x2c00a80050a8e 0x5c003801b129a 0x1c0008db6800f)))))))) (q (q (w 0x6090800711d2 0x5400580050245 0x1e2968000800b 0x4e02a84db01fd) (w 0x2cc0098a1f011d 0x2d428b80748027 0x2b4c0798ad9049e 0x33c069807700c6)) (q (w 0x41404480c10032 0x274c068809102ee 0x248c4a08005107a 0x2d1a00bc0070006) (w 0x111c1d68c0101ea 0x2c442c7879b1456 0x42d9840d0222 0x33)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,84),(1,1736825),(2,704537),(3,213),(4,524933729376192710808860893209),(5,229),(6,14429962393),(7,114912455286904),(8,14631420108),(9,62871706505694300091867281),(10,40),(11,704584),(12,497707509959485342654994309142),(14,3837215522199764647953),(16,905310946813165713),(23,13885659495514328074976396549573252339139889848345),(31,10537312390),(32,12752191638),(34,103366039732372),(36,257511174986999934456344772625),(54,8032705744873831675594515201671200),(62,179),(65,170158797699017583177568145998936547778585),(72,1302681),(74,8560329695528098447519),(88,95669055643805),(91,3209873095808616931332),(104,1515673),(128,532513),(133,67962460854405133094910142670249861126),(191,1040435979473903751),(469,1531277205459083332),(510,8194885793539350070424046468931616),(517,12986944728738264948768),(518,3579091736499086163988),(565,8215247431306696700396243467370527),(593,15053020595190753755202),(660,37782658519626953905217568),(858,1787965337157812228),(861,1823994134176776196),(880,11806479192865621934111),(886,3910993502291873857566),(892,3449113),(895,3547417),(941,3547457),(952,3481929),(988,3514721),(1127,10330568516987066195975),(1204,99135754523020228232028167),(1214,3416445),(1230,3416405),(1296,37782658542155949306093600),(1305,229254349103172),(1354,130856582103199),(1383,11806353092076122742801),(1416,1015895),(1434,1531277205459083284),(1449,12544240884268098854917),(1495,15975317252734615683097),(1532,1711436584052072507),(1536,1884247),(1550,12986944727638753157151),(1608,1071984268623061157),(1611,99135754568063921825587268),(1628,11806353092076256960529),(1660,2150175607069896720337864199553028),(1706,1000352269719158944143426002976)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2745840 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0xf0c35d83db07f9 0x58c05b81610082 0x2fe4212801902aa 0x1d6c4ce897d0756) (w 0x307420687bd0f66 0x344048887f0b66 0xc4ab890d12c6 0x54588858f0202)) (q (w 0x66003800b0002 0x20c3de802f175d 0x4588858f183a 0x1ee4036401b802a) (w 0x57c09287230d6a 0x7402482b302b2 0x32e41d986ed0626 0x2c4403c8333159e))) (q (q (w 0x4a00ec0150002 0x33e2009c021048e 0x2d4c467840b022e 0x267437c87b9166a) (w 0x7e3a987550eb2 0x12e40098819003a 0x189c54a80950022 0x24344b18c010cb2)) (q (w 0x40400c883d0a52 0x3c58889570b1e 0x4001887f07e6 0x760058007002a) (w 0xc2c0588c910089 0x32e41d683b30dda 0xfc2c78529159e 0x4c40c807d02fe)))) (q (q (q (w 0x2a5430580950022 0x74308895f0cb2 0x6c43f800f07e6 0x244b1890d0202) (w 0x255c4a68019107a 0x23a449180171622 0x1c00080150006 0x4425c801f0016)) (q (w 0x257c32c8095152a 0xfcc00e860b0c22 0x20f4004801b10fe 0x24344ab89630032) (w 0x163c49188e90202 0xc4a680171622 0x2c00380150002 0x543708d548013))) (q (q (w 0x28cc3a987b308d6 0x24344b1896b0b1e 0x25344ab841d0202 0x341ed809110fe) (w 0xc4a08005107a 0x23a400580070002 0x1600380030012 0x244251810b1079)) (q (w 0x3074205887f0b5a 0x1dc43d98c9712d2 0x1e643ca899d0dfe 0x2c441d5858f1442) (w 0x4044868963000a 0x187420e846d11d2 0xc4a6800912ae 0x2c00380150002))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h64 h81 h91 h120 h122 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2745840 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3900,(R u1 Z3 1),(R u1 Z3 1)⟩,Z723,(R (R Z1629 u28 28) u64 64),(R Z2641 u123 123)⟩,⟨⟨Z172,(R Z3979 u126 126),Z172,Z172⟩,(R Z930 u81 81),Z1846,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z434 65),Z4089,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1109 85),Z2016,Z3446⟩,⟨Z556,(R (R u91 Z1389 91) u123 123),Z2325,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3920,(R u1 Z38 1),(R u1 Z38 1)⟩,Z780,Z1728,(R u120 Z2674 120)⟩,⟨⟨Z188,(R Z4019 u96 96),Z188,Z188⟩,(R Z985 u81 81),(R u37 Z1880 37),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z472,Z4109,Z472,Z472⟩,(R u85 Z1169 85),(R u121 Z2096 121),Z3512⟩,⟨Z599,(R u85 Z1482 85),Z2373,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3940,(R u65 Z71 65),(R u65 Z71 65)⟩,Z796,Z1760,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z318,Z4038,Z318,Z318⟩,Z1036,(R u37 Z1909 37),Z3328⟩,⟨⟨Z497,(R Z4130 u124 124),Z497,Z497⟩,(R u120 Z1221 120),(R Z2167 u122 122),Z3569⟩,⟨Z619,Z1515,Z2426,Z3778⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3959 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,Z899,Z1808,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z366,(R Z4071 u96 96),Z366,Z366⟩,(R u85 Z1066 85),Z1958,Z3399⟩,⟨⟨Z525,(R Z4152 u126 126),Z525,Z525⟩,(R (R Z1314 u28 28) u58 58),Z2253,Z3633⟩,⟨Z671,(R (R Z1575 u27 27) u63 63),Z2554,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3905,(R u1 Z10 1),(R u1 Z10 1)⟩,Z740,Z1659,(R Z2646 u123 123)⟩,⟨⟨Z176,Z3989,Z176,Z176⟩,Z936,Z1851,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u65 Z446 65),Z4093,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1128,Z2029,Z3458⟩,⟨Z565,(R (R u91 Z1393 91) u123 123),Z2333,Z3692⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3926,(R u1 Z43 1),(R u1 Z43 1)⟩,Z784,Z1735,(R u120 Z2680 120)⟩,⟨⟨(R Z272 u5 5),Z4023,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1002,(R u101 Z1891 101),(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨Z476,(R Z4115 u112 112),Z476,Z476⟩,Z1182,(R u121 Z2109 121),Z3519⟩,⟨Z604,(R u85 Z1493 85),(R (R Z2381 u112 112) u126 126),Z3750⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3946 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,Z808,Z1770,(R Z2776 u56 56)⟩,⟨⟨Z332,Z4042,Z332,Z332⟩,Z1040,(R u37 Z1913 37),Z3337⟩,⟨⟨Z501,(R Z4135 u112 112),Z501,Z501⟩,(R u121 (R u91 Z1265 91) 121),(R u59 Z2189 59),Z3602⟩,⟨(R Z643 u5 5),Z1520,Z2437,Z3810⟩⟩,⟨⟨⟨Z141,(R Z3966 u96 96),Z141,Z141⟩,Z906,Z1814,(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z375,(R (R Z4076 u96 96) u124 124),Z375,Z375⟩,(R u21 Z1077 21),(R u37 Z1969 37),Z3418⟩,⟨⟨Z539,(R Z4159 u126 126),Z539,Z539⟩,Z1328,(R (R Z2274 u112 112) u124 124),Z3642⟩,⟨Z697,(R u91 Z1591 91),(R (R Z2565 u49 49) u58 58),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3909 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,Z748,(R u101 (R u65 Z1698 65) 101),Z2651⟩,⟨⟨Z180,Z3997,Z180,Z180⟩,(R u91 Z967 91),Z1867,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z459,(R Z4099 u126 126),Z459,Z459⟩,(R u21 Z1132 21),Z2044,Z3491⟩,⟨(R (R Z588 u28 28) u44 44),Z1434,Z2342,Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3930,(R u65 Z62 65),(R u65 Z62 65)⟩,Z788,Z1751,Z2689⟩,⟨⟨Z287,Z4027,Z287,Z287⟩,(R Z1013 u28 28),(R u101 Z1896 101),Z3318⟩,⟨⟨Z484,Z4119,Z484,Z484⟩,Z1196,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3525⟩,⟨Z611,Z1503,Z2387,Z3758⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3950,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z829 u96 96) u112 112),Z1787,(R u120 Z2795 120)⟩,⟨⟨Z336,(R Z4047 u124 124),Z336,Z336⟩,(R u21 Z1048 21),(R u101 Z1934 101),Z3372⟩,⟨⟨Z505,Z4141,Z505,Z505⟩,(R u121 (R u91 Z1277 91) 121),Z2205,Z3613⟩,⟨Z648,Z1543,(R (R Z2458 u44 44) u64 64),Z3817⟩⟩,⟨⟨⟨Z151,Z3970,Z151,Z151⟩,Z922,Z1830,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z402,Z4081,Z402,Z402⟩,(R u21 Z1081 21),(R u101 Z1988 101),Z3427⟩,⟨Z545,(R Z1339 u122 122),(R u37 Z2291 37),Z3656⟩,⟨Z704,(R u127 (R u91 Z1597 91) 127),(R Z2591 u122 122),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3915 u124 124),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z775,Z1723,Z2661⟩,⟨⟨Z184,Z4006,Z184,Z184⟩,Z972,(R u37 Z1873 37),Z3178⟩,⟨⟨Z465,(R Z4105 u112 112),Z465,Z465⟩,(R u85 Z1158 85),(R u120 Z2053 120),Z3503⟩,⟨Z592,(R u21 Z1455 21),Z2346,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3934,(R u65 Z67 65),(R u65 Z67 65)⟩,Z792,Z1755,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z293,(R Z4032 u126 126),Z293,Z293⟩,Z1018,Z1905,Z3323⟩,⟨⟨Z491,Z4125,Z491,Z491⟩,Z1214,(R (R Z2143 u44 44) u58 58),Z3550⟩,⟨Z615,Z1511,(R u127 Z2420 127),Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3954,(R u65 Z117 65),(R u65 Z117 65)⟩,Z894,Z1798,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R Z349 u69 69),(R Z4067 u96 96),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),Z3378⟩,⟨⟨Z516,(R Z4146 u126 126),Z516,Z516⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R Z2220 u123 123),Z3618⟩,⟨Z657,(R (R Z1552 u96 96) u126 126),(R u121 Z2516 121),Z3850⟩⟩,⟨⟨⟨Z158,Z3974,Z158,Z158⟩,Z926,(R Z1840 u44 44),(R u120 Z2908 120)⟩,⟨⟨Z406,(R Z4085 u112 112),Z406,Z406⟩,(R u85 Z1104 85),(R u101 Z1998 101),Z3434⟩,⟨(R u91 Z550 91),(R u91 Z1373 91),(R u101 Z2310 101),Z3663⟩,⟨Z718,Z1614,(R Z2617 u49 49),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3901,(R u1 Z5 1),(R u1 Z5 1)⟩,Z724,(R Z1630 u64 64),(R Z2642 u123 123)⟩,⟨⟨Z173,Z3981,Z173,Z173⟩,(R Z932 u81 81),Z1847,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z440 65),Z4090,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1110 85),Z2020,Z3447⟩,⟨(R u91 Z557 91),(R (R u91 Z1390 91) u123 123),Z2329,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3922,(R u1 Z39 1),(R u1 Z39 1)⟩,Z781,Z1729,Z2676⟩,⟨⟨Z189,Z4020,Z189,Z189⟩,Z989,(R u37 (R Z1888 u5 5) 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z473,(R Z4111 u124 124),Z473,Z473⟩,(R u85 Z1170 85),(R u121 Z2100 121),Z3514⟩,⟨Z600,(R u85 Z1487 85),(R (R Z2376 u112 112) u126 126),Z3745⟩⟩,⟨⟨⟨Z87,Z3941,Z87,Z87⟩,Z797,Z1761,Z2753⟩,⟨⟨Z320,Z4039,Z320,Z320⟩,Z1037,(R u37 Z1910 37),Z3331⟩,⟨⟨Z498,(R Z4131 u126 126),Z498,Z498⟩,(R u120 Z1224 120),(R Z2168 u122 122),Z3570⟩,⟨Z621,Z1516,(R u127 Z2427 127),Z3780⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3961,(R u65 Z129 65),(R u65 Z129 65)⟩,Z901,Z1809,(R u127 Z2849 127)⟩,⟨⟨Z369,(R Z4072 u96 96),Z369,Z369⟩,(R u85 Z1068 85),(R u37 Z1959 37),Z3412⟩,⟨⟨Z530,(R Z4156 u124 124),Z530,Z530⟩,Z1322,Z2258,Z3635⟩,⟨Z693,(R (R Z1576 u27 27) u63 63),Z2560,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3906,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z742,(R u37 (R u1 Z1666 1) 37),Z2647⟩,⟨⟨Z177,Z3990,Z177,Z177⟩,Z943,Z1854,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u65 Z447 65),Z4094,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1129,(R Z2034 u56 56),Z3462⟩,⟨Z566,(R u91 Z1422 91),Z2335,Z3694⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3927,(R u1 Z44 1),(R u1 Z44 1)⟩,Z785,Z1737,Z2683⟩,⟨⟨Z284,Z4024,Z284,Z284⟩,Z1008,(R u101 Z1892 101),(R u127 Z3257 127)⟩,⟨⟨Z478,Z4116,Z478,Z478⟩,Z1187,Z2112,Z3521⟩,⟨Z606,Z1496,Z2382,Z3752⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3947,(R u1 Z99 1),(R u1 Z99 1)⟩,Z814,Z1771,(R Z2777 u56 56)⟩,⟨⟨Z333,Z4043,Z333,Z333⟩,Z1041,(R u37 Z1915 37),Z3339⟩,⟨⟨Z502,(R Z4136 u112 112),Z502,Z502⟩,(R u121 Z1268 121),(R (R Z2192 u41 41) u44 44),Z3606⟩,⟨(R Z644 u5 5),Z1521,Z2444,Z3811⟩⟩,⟨⟨⟨Z146,Z3967,Z146,Z146⟩,Z908,Z1817,(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z378,(R (R Z4077 u96 96) u126 126),Z378,Z378⟩,(R u21 Z1078 21),(R u101 Z1985 101),Z3420⟩,⟨⟨(R u91 Z541 91),(R (R Z4165 u124 124) u126 126),(R u91 Z541 91),(R u91 Z541 91)⟩,(R Z1336 u122 122),(R (R Z2275 u112 112) u124 124),Z3645⟩,⟨Z698,(R u127 (R u91 Z1592 91) 127),(R Z2567 u58 58),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3910,(R u65 Z25 65),(R u65 Z25 65)⟩,Z749,(R u101 (R u65 Z1703 65) 101),Z2655⟩,⟨⟨Z181,(R Z3999 u112 112),Z181,Z181⟩,Z969,Z1868,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z460,(R Z4100 u126 126),Z460,Z460⟩,(R u21 Z1140 21),(R u120 Z2047 120),Z3496⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1446 u96 96) u124 124),Z2343,Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3931 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,Z789,Z1752,(R u120 Z2692 120)⟩,⟨⟨Z288,Z4028,Z288,Z288⟩,(R Z1014 u28 28),(R u101 Z1898 101),Z3319⟩,⟨⟨Z486,(R Z4121 u124 124),Z486,Z486⟩,Z1199,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3545⟩,⟨Z612,Z1504,Z2389,Z3759⟩⟩,⟨⟨⟨Z113,Z3951,Z113,Z113⟩,(R u21 (R u1 Z836 1) 21),Z1791,Z2798⟩,⟨⟨Z343,(R Z4048 u126 126),Z343,Z343⟩,(R u21 Z1049 21),(R u101 Z1936 101),Z3373⟩,⟨⟨Z506,Z4142,Z506,Z506⟩,(R u121 Z1280 121),Z2214,Z3615⟩,⟨Z651,(R (R Z1548 u96 96) u126 126),(R Z2459 u64 64),Z3818⟩⟩,⟨⟨⟨Z152,Z3971,Z152,Z152⟩,Z923,Z1831,(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z403,Z4082,Z403,Z403⟩,(R u21 Z1083 21),(R u101 Z1995 101),Z3428⟩,⟨(R u91 Z546 91),(R Z1340 u122 122),(R (R Z2299 u41 41) u61 61),Z3658⟩,⟨Z705,(R u127 (R u91 Z1598 91) 127),(R Z2592 u122 122),Z3876⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3916 u126 126),Z35,Z35⟩,Z776,Z1724,Z2662⟩,⟨⟨Z185,(R Z4011 u124 124),Z185,Z185⟩,(R u91 Z979 91),(R u37 Z1874 37),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z469,Z4106,Z469,Z469⟩,(R u85 Z1166 85),(R u120 Z2056 120),Z3506⟩,⟨Z593,(R u21 Z1461 21),Z2348,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3935,(R u65 Z68 65),(R u65 Z68 65)⟩,Z793,Z1756,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z296 u69 69),(R Z4035 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1019,(R u37 Z1906 37),Z3325⟩,⟨⟨Z492,Z4126,Z492,Z492⟩,(R u120 Z1215 120),Z2147,Z3551⟩,⟨Z616,Z1512,Z2421,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3955,(R u65 Z118 65),(R u65 Z118 65)⟩,Z896,Z1799,(R u120 Z2838 120)⟩,⟨⟨(R Z352 u69 69),(R Z4068 u96 96),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1060 85),(R u101 Z1940 101),Z3380⟩,⟨⟨Z517,Z4148,Z517,Z517⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z2221 u123 123),Z3619⟩,⟨Z660,Z1553,(R Z2537 u81 81),Z3854⟩⟩,⟨⟨⟨Z159,Z3975,Z159,Z159⟩,Z927,(R Z1842 u44 44),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z408 1),(R Z4086 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1106 85),(R u101 Z2000 101),Z3436⟩,⟨Z551,(R u91 Z1375 91),(R u101 Z2311 101),Z3665⟩,⟨Z719,Z1620,Z2624,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3903 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,Z736,(R (R Z1631 u28 28) u64 64),(R Z2644 u123 123)⟩,⟨⟨Z174,Z3983,Z174,Z174⟩,(R Z933 u81 81),Z1848,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z441 65),Z4091,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1111 85),Z2022,Z3454⟩,⟨(R u91 Z558 91),(R (R u91 Z1391 91) u123 123),Z2330,Z3690⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3923,(R u1 Z40 1),(R u1 Z40 1)⟩,Z782,Z1732,Z2677⟩,⟨⟨Z191,Z4021,Z191,Z191⟩,Z995,(R u101 Z1889 101),(R u128 (R u127 Z3240 127) 128)⟩,⟨⟨Z474,(R Z4112 u126 126),Z474,Z474⟩,(R u85 Z1171 85),(R u121 Z2102 121),Z3515⟩,⟨Z602,(R u85 Z1488 85),(R (R Z2378 u112 112) u126 126),Z3746⟩⟩,⟨⟨⟨Z88,Z3943,Z88,Z88⟩,Z804,Z1763,Z2770⟩,⟨⟨(R Z323 u5 5),Z4040,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1038,(R u37 Z1911 37),Z3333⟩,⟨⟨Z499,(R Z4133 u112 112),Z499,Z499⟩,(R u120 Z1227 120),(R Z2169 u122 122),Z3598⟩,⟨Z622,Z1518,(R u127 Z2428 127),Z3783⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3963,(R u65 Z130 65),(R u65 Z130 65)⟩,Z903,Z1811,(R u127 Z2850 127)⟩,⟨⟨Z371,(R Z4073 u96 96),Z371,Z371⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1960 37),Z3413⟩,⟨⟨(R Z536 u27 27),(R Z4157 u124 124),(R Z536 u27 27),(R Z536 u27 27)⟩,Z1325,Z2264,Z3639⟩,⟨Z694,(R (R Z1578 u27 27) u63 63),(R (R Z2562 u49 49) u58 58),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3907,(R u65 Z19 65),(R u65 Z19 65)⟩,Z743,(R u37 (R u1 Z1672 1) 37),Z2649⟩,⟨⟨Z178,Z3993,Z178,Z178⟩,Z946,Z1865,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u65 Z450 65),(R Z4097 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1130 21),(R Z2035 u56 56),Z3467⟩,⟨Z576,(R u91 Z1423 91),Z2340,Z3696⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3928,(R u1 Z45 1),(R u1 Z45 1)⟩,Z786,Z1749,(R u120 Z2685 120)⟩,⟨⟨Z285,(R Z4025 u112 112),Z285,Z285⟩,(R Z1010 u28 28),(R u101 Z1894 101),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z479,Z4117,Z479,Z479⟩,Z1190,Z2117,Z3522⟩,⟨Z607,Z1500,Z2383,Z3755⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3948,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z826 u96 96) u112 112),Z1774,(R u120 Z2791 120)⟩,⟨⟨Z334,Z4044,Z334,Z334⟩,(R u21 Z1044 21),(R u101 Z1932 101),Z3340⟩,⟨⟨Z503,(R (R Z4138 u112 112) u124 124),Z503,Z503⟩,(R u121 Z1271 121),Z2201,Z3608⟩,⟨Z645,Z1525,Z2450,Z3813⟩⟩,⟨⟨⟨Z149,Z3968,Z149,Z149⟩,Z920,Z1818,(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z400,Z4079,Z400,Z400⟩,(R u21 Z1079 21),(R u101 Z1986 101),Z3422⟩,⟨Z542,(R Z1337 u122 122),Z2276,Z3653⟩,⟨Z700,(R u127 Z1595 127),(R Z2588 u122 122),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3911,(R u65 Z27 65),(R u65 Z27 65)⟩,Z772,(R u101 (R u65 Z1704 65) 101),Z2656⟩,⟨⟨Z182,Z4001,Z182,Z182⟩,(R u91 Z970 91),Z1869,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z462,Z4103,Z462,Z462⟩,(R u85 Z1156 85),(R u120 Z2049 120),Z3500⟩,⟨(R (R Z590 u28 28) u44 44),Z1447,Z2344,Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3932,(R u65 Z64 65),(R u65 Z64 65)⟩,Z790,Z1753,(R Z2697 u124 124)⟩,⟨⟨Z289,Z4029,Z289,Z289⟩,(R Z1015 u28 28),(R u101 Z1901 101),Z3321⟩,⟨⟨Z488,(R Z4122 u126 126),Z488,Z488⟩,(R Z1205 u56 56),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3546⟩,⟨Z613,Z1507,Z2391,Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3952 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 (R u1 Z842 1) 21),Z1796,(R Z2804 u126 126)⟩,⟨⟨Z344,(R Z4065 u96 96),Z344,Z344⟩,(R u21 Z1050 21),(R u101 Z1937 101),Z3375⟩,⟨⟨Z512,Z4143,Z512,Z512⟩,Z1288,(R Z2217 u123 123),Z3616⟩,⟨Z654,(R (R Z1549 u96 96) u126 126),(R (R Z2460 u44 44) u64 64),Z3823⟩⟩,⟨⟨⟨Z155,(R Z3972 u112 112),Z155,Z155⟩,Z924,Z1837,(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z404,Z4083,Z404,Z404⟩,(R u21 Z1085 21),(R u101 Z1996 101),Z3432⟩,⟨Z547,(R u91 Z1370 91),(R u101 Z2304 101),Z3660⟩,⟨Z706,(R u127 Z1599 127),(R Z2593 u122 122),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3918,(R u1 Z36 1),(R u1 Z36 1)⟩,Z777,Z1726,Z2663⟩,⟨⟨Z186,(R Z4013 u126 126),Z186,Z186⟩,(R u91 Z980 91),(R u37 Z1875 37),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z470,Z4107,Z470,Z470⟩,(R u85 Z1167 85),(R Z2059 u112 112),Z3509⟩,⟨Z595,(R u85 Z1475 85),Z2354,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3937 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,Z794,Z1757,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z298 u69 69),Z4036,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1023,(R u37 Z1907 37),Z3326⟩,⟨⟨Z495,Z4127,Z495,Z495⟩,(R u120 Z1218 120),(R Z2164 u122 122),Z3564⟩,⟨Z617,Z1513,(R u127 Z2424 127),Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3956,(R u65 Z126 65),(R u65 Z126 65)⟩,Z897,Z1800,(R u120 Z2839 120)⟩,⟨⟨Z353,(R Z4069 u96 96),Z353,Z353⟩,(R u85 Z1062 85),(R u101 Z1941 101),Z3390⟩,⟨⟨Z519,Z4149,Z519,Z519⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z2222 u123 123),Z3620⟩,⟨(R Z669 u69 69),Z1556,Z2541,Z3858⟩⟩,⟨⟨⟨Z160,Z3976,Z160,Z160⟩,Z928,(R Z1843 u44 44),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z411 1),Z4087,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1107 85),Z2009,Z3437⟩,⟨(R u91 Z554 91),(R u91 Z1381 91),(R u101 Z2316 101),Z3666⟩,⟨Z720,(R Z1627 u28 28),Z2630,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3904,(R u1 Z7 1),(R u1 Z7 1)⟩,Z737,(R (R Z1632 u28 28) u64 64),(R Z2645 u123 123)⟩,⟨⟨Z175,(R Z3987 u96 96),Z175,Z175⟩,(R Z934 u81 81),Z1849,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z443 65),Z4092,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1112 85),Z2026,Z3456⟩,⟨Z560,(R (R u91 Z1392 91) u123 123),Z2332,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3925 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,Z783,Z1734,(R u120 Z2679 120)⟩,⟨⟨(R Z270 u5 5),Z4022,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1001,(R u101 Z1890 101),(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z475,Z4114,Z475,Z475⟩,Z1180,(R u121 Z2106 121),Z3517⟩,⟨Z603,(R u85 Z1490 85),(R (R Z2379 u112 112) u126 126),Z3747⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3944,(R u1 Z90 1),(R u1 Z90 1)⟩,Z805,Z1765,Z2771⟩,⟨⟨Z331,(R Z4041 u112 112),Z331,Z331⟩,Z1039,(R u37 Z1912 37),Z3334⟩,⟨⟨Z500,(R Z4134 u112 112),Z500,Z500⟩,(R Z1229 u96 96),Z2170,Z3599⟩,⟨(R Z639 u5 5),Z1519,(R Z2430 u112 112),Z3784⟩⟩,⟨⟨⟨Z139,Z3964,Z139,Z139⟩,Z904,Z1813,(R u127 Z2852 127)⟩,⟨⟨Z372,(R Z4074 u96 96),Z372,Z372⟩,Z1076,(R u37 Z1962 37),Z3417⟩,⟨⟨(R Z538 u27 27),(R Z4158 u126 126),(R Z538 u27 27),(R Z538 u27 27)⟩,Z1326,(R (R Z2270 u112 112) u124 124),Z3641⟩,⟨Z695,(R (R Z1579 u27 27) u63 63),(R (R Z2563 u49 49) u58 58),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3908,(R u65 Z21 65),(R u65 Z21 65)⟩,Z746,(R u101 (R u65 Z1692 65) 101),Z2650⟩,⟨⟨Z179,Z3995,Z179,Z179⟩,(R Z962 u27 27),Z1866,(R (R u59 (R Z3024 u27 27) 59) u63 63)⟩,⟨⟨Z455,(R Z4098 u124 124),Z455,Z455⟩,(R u21 Z1131 21),(R u120 Z2043 120),Z3488⟩,⟨(R Z587 u44 44),(R u91 Z1428 91),Z2341,Z3707⟩⟩,⟨⟨⟨Z61,Z3929,Z61,Z61⟩,Z787,Z1750,(R u120 Z2686 120)⟩,⟨⟨Z286,Z4026,Z286,Z286⟩,(R Z1011 u28 28),(R u101 Z1895 101),Z3317⟩,⟨⟨Z480,Z4118,Z480,Z480⟩,Z1193,Z2135,Z3524⟩,⟨Z610,Z1501,Z2386,Z3756⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3949,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z827 u96 96) u112 112),Z1775,(R u120 Z2792 120)⟩,⟨⟨Z335,Z4045,Z335,Z335⟩,(R u21 Z1046 21),(R u101 Z1933 101),Z3341⟩,⟨⟨Z504,(R (R Z4139 u112 112) u126 126),Z504,Z504⟩,(R u121 (R u91 Z1274 91) 121),Z2203,Z3610⟩,⟨Z647,Z1532,(R (R Z2456 u44 44) u64 64),Z3816⟩⟩,⟨⟨⟨Z150,Z3969,Z150,Z150⟩,Z921,Z1825,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z401,Z4080,Z401,Z401⟩,(R u21 Z1080 21),(R u101 Z1987 101),Z3425⟩,⟨(R u91 Z544 91),(R Z1338 u122 122),(R u37 Z2278 37),Z3654⟩,⟨Z702,(R u91 Z1596 91),(R Z2589 u122 122),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3913,(R u65 Z32 65),(R u65 Z32 65)⟩,Z773,Z1712,Z2657⟩,⟨⟨Z183,Z4003,Z183,Z183⟩,(R u91 Z971 91),Z1870,(R u121 Z3150 121)⟩,⟨⟨Z463,Z4104,Z463,Z463⟩,(R u85 Z1157 85),Z2050,Z3501⟩,⟨(R (R Z591 u28 28) u44 44),(R u21 Z1449 21),Z2345,Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3933,(R u65 Z65 65),(R u65 Z65 65)⟩,Z791,Z1754,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z292,(R Z4031 u124 124),Z292,Z292⟩,Z1017,(R u101 (R Z1904 u69 69) 101),Z3322⟩,⟨⟨Z489,(R Z4124 u112 112),Z489,Z489⟩,(R Z1206 u56 56),(R (R Z2142 u41 41) u58 58),Z3548⟩,⟨Z614,Z1510,(R Z2408 u63 63),Z3761⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3953,(R u65 Z116 65),(R u65 Z116 65)⟩,Z883,Z1797,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z346,(R Z4066 u96 96),Z346,Z346⟩,(R u21 Z1052 21),(R u101 Z1938 101),Z3376⟩,⟨⟨Z513,(R Z4145 u124 124),Z513,Z513⟩,Z1305,(R Z2219 u123 123),Z3617⟩,⟨Z656,(R (R Z1550 u96 96) u126 126),(R (R Z2461 u44 44) u64 64),Z3830⟩⟩,⟨⟨⟨Z156,Z3973,Z156,Z156⟩,Z925,(R Z1839 u44 44),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z405,Z4084,Z405,Z405⟩,(R u85 Z1103 85),(R u101 Z1997 101),Z3433⟩,⟨(R u91 Z548 91),(R u91 Z1372 91),(R u101 Z2307 101),Z3661⟩,⟨Z713,Z1608,Z2594,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3919,(R u1 Z37 1),(R u1 Z37 1)⟩,Z779,Z1727,Z2667⟩,⟨⟨Z187,Z4017,Z187,Z187⟩,(R u91 Z982 91),(R u37 Z1879 37),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z471,Z4108,Z471,Z471⟩,(R u85 Z1168 85),(R u121 Z2093 121),Z3510⟩,⟨Z596,(R u85 Z1481 85),Z2362,Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3938 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,Z795,Z1758,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z300,Z4037,Z300,Z300⟩,Z1029,(R u37 Z1908 37),Z3327⟩,⟨⟨Z496,Z4128,Z496,Z496⟩,Z1220,(R Z2166 u122 122),Z3566⟩,⟨Z618,Z1514,(R u127 Z2425 127),Z3776⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3958 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,Z898,Z1801,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z365,(R (R Z4070 u96 96) u112 112),Z365,Z365⟩,(R u85 Z1064 85),Z1957,Z3395⟩,⟨⟨Z521,(R Z4151 u124 124),Z521,Z521⟩,(R (R Z1313 u25 25) u58 58),Z2251,Z3632⟩,⟨(R Z670 u69 69),Z1561,Z2553,Z3859⟩⟩,⟨⟨⟨Z161,(R Z3978 u124 124),Z161,Z161⟩,Z929,(R Z1844 u44 44),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z417 1),Z4088,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1108 85),Z2011,Z3439⟩,⟨(R u91 Z555 91),(R u91 Z1384 91),(R u101 Z2320 101),Z3668⟩,⟨Z722,(R (R Z1628 u28 28) u64 64),Z2639,Z3897⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
