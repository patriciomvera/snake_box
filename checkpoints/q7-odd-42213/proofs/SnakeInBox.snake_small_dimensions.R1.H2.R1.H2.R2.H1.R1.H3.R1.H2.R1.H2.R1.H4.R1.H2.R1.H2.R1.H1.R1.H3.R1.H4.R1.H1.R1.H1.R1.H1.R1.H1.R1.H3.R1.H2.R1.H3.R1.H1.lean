import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2755598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885737536) (lf 57349) (lf 57349)) (lf 8560081976655523119240) (lf 15906513101) (lf 3408169)) (node (lf 918828891648401540) (lf 106114751766697) (lf 53332555817045) (lf 3490133)) (node (lf 153933775577096) (lf 103916399665309) (lf 13208337187768711561254) (lf 3391869)) (node (lf 53330676293657) (lf 117111478853765) (lf 8389501021) (lf 10604036126))) (node (node (node (lf 4630683653) (lf 983107) (lf 4630683653) (lf 4630683653)) (lf 128655344124076) (lf 16040730831) (lf 3473717)) (node (lf 6493974569610265067656) (lf 33538661720085) (lf 139103053717709) (lf 3293535)) (node (lf 120407194837147) (lf 1564735) (lf 15638012073) (lf 9664552976)) (node (lf 1351717) (lf 113263053914246) (lf 211114555015232) (lf 16912449571))) (node (node (node (lf 13355835527) (lf 14228062292) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 941365585509941392) (lf 3350935)) (node (lf 29139004497941) (lf 170428463505446) (lf 14966972575) (lf 3539301)) (node (lf 121506840682645) (lf 35738356162593) (lf 16980484269) (lf 125354526933016)) (node (lf 125906229436549) (lf 8560262142083443769540) (lf 3178761) (lf 12080037940))) (node (node (node (lf 79791760605864921497911300) (lf 15772450916) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040583343) (lf 22952001623) (lf 3424585)) (node (lf 117108525703317) (lf 35738222026781) (lf 13134568226422340206628) (lf 3359091)) (node (lf 18144022470673) (lf 1614019) (lf 130857723297968) (lf 10469687324)) (node (lf 11678310534) (lf 1925325) (lf 3326235) (lf 14227767350)))) (node (node (node (node (lf 1106053) (lf 138551351017536) (lf 1106053) (lf 1106053)) (lf 385069) (lf 14832738445) (lf 3162411)) (node (lf 9961593105863934074886) (lf 11879686289) (lf 53332555767885) (lf 3473751)) (node (lf 119307817394325) (lf 106115557138589) (lf 57731273498697) (lf 3211649)) (node (lf 106113677910173) (lf 7822338331541218279556) (lf 139104127525053) (lf 11274616867))) (node (node (node (lf 13221568645) (lf 116561655005256) (lf 13221568645) (lf 13221568645)) (lf 7315267629) (lf 14966972559) (lf 3408183)) (node (lf 1204243) (lf 11363464594523139899412) (lf 995415378645057692) (lf 3408225)) (node (lf 837756402579759250) (lf 34638576148511) (lf 876643) (lf 85772107743256)) (node (lf 55528894308389) (lf 44535120453641) (lf 3195139) (lf 11274838056))) (node (node (node (lf 1122313) (lf 835670) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 186923151433748) (lf 3547567)) (node (lf 46732801155093) (lf 4094124083) (lf 53332690051105) (lf 3506535)) (node (lf 8117414157133615939732) (lf 106115691421857) (lf 1957999) (lf 10201530392)) (node (lf 1368103) (lf 8560262142083443769480) (lf 3293455) (lf 116560312827956))) (node (node (node (lf 110512261111943) (lf 1925222) (lf 110512261111943) (lf 110512261111943)) (lf 35737416622121) (lf 14564360392) (lf 3162443)) (node (lf 99516339626117) (lf 35738221977645) (lf 128108474179749) (lf 3375481)) (node (lf 35736342749209) (lf 55530505183301) (lf 1007715) (lf 10469859356)) (node (lf 26940786663433) (lf 1794243) (lf 3522847) (lf 835638)))) (node (node (node (node (lf 1597575) (lf 1597526) (lf 1597575) (lf 1597575)) (lf 876591) (lf 5436465167) (lf 3309867)) (node (lf 96217938927759) (lf 12953460881) (lf 68725718556749) (lf 3178845)) (node (lf 972861642219094152) (lf 139101174472861) (lf 57731273269289) (lf 86871082516496)) (node (lf 106113677893777) (lf 47834058006599) (lf 139104060407996) (lf 1597475))) (node (node (node (lf 13221798021) (lf 13422649416) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 12396644407632502292552) (lf 3178813)) (node (lf 1220629) (lf 12617949348) (lf 1826911) (lf 3539297)) (node (lf 33537051025429) (lf 12953575611) (lf 1941613) (lf 98966247473176)) (node (lf 88255274378863047984037892) (lf 12101532530700077006856) (lf 3293443) (lf 11274993704))) (node (node (node (lf 40133852209159) (lf 15301640288) (lf 40133852209159) (lf 40133852209159)) (lf 4228243471) (lf 121510599237781) (lf 3342661)) (node (lf 46732801122309) (lf 8254906427) (lf 6913040483) (lf 3162479)) (node (lf 52231030448159) (lf 106115624304800) (lf 16040714415) (lf 92369446043676)) (node (lf 56627600613383) (lf 876621) (lf 3178773) (lf 12080431156))) (node (node (node (lf 110512261177481) (lf 1925240) (lf 110512261177481) (lf 110512261177481)) (lf 35737416572945) (lf 6376104027) (lf 3293515)) (node (lf 87421443301523) (lf 68723570810925) (lf 1062977070777794724) (lf 3506553)) (node (lf 18143888220177) (lf 55531042086981) (lf 25233924200) (lf 98966650126366)) (node (lf 10920940892388331913224) (lf 6241787981) (lf 3195173) (lf 16912449590)))) (node (node (node (node (lf 1409359877) (lf 15302418532) (lf 1409359877) (lf 1409359877)) (lf 1532077) (lf 7449862223) (lf 3277107)) (node (lf 26940249612297) (lf 3691405331) (lf 105181121517887267174711324) (lf 3342685)) (node (lf 32437673631771) (lf 139100905906333) (lf 66527500509225) (lf 109960827043856)) (node (lf 303139) (lf 56630687883271) (lf 8389599329) (lf 15301640227))) (node (node (node (lf 4764852231) (lf 14227783764) (lf 4764852231) (lf 4764852231)) (lf 12684992677) (lf 114912858284177) (lf 3244351)) (node (lf 29139004465171) (lf 34638307680295) (lf 52232909938719) (lf 3342691)) (node (lf 85837127663781805736280084) (lf 12819325087) (lf 16980484325) (lf 109961363914776)) (node (lf 99517145063557) (lf 119310502109321) (lf 3482023) (lf 11275165736))) (node (node (node (lf 40133852274697) (lf 983136) (lf 40133852274697) (lf 40133852274697)) (lf 12819243183) (lf 118761551593620) (lf 3260743)) (node (lf 99516339626131) (lf 12819325083) (lf 55531981545509) (lf 3285391)) (node (lf 10551960982613844549646) (lf 1597507) (lf 16040927409) (lf 10469531676)) (node (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 3473689) (lf 138550545711156))) (node (node (lf 24740957921293) (lf 11879702697) (lf 14967087323) (lf 3342673)) (node (lf 18143619751945) (lf 95509714830349899919622172) (lf 56631493189671) (lf 3219847)) (node (lf 53328528777233) (lf 97926681079912863791333380) (lf 13946297033705294348346) (lf 116558836432926)) (node (lf 97318121808009) (lf 5167947789) (lf 3326245) (lf 116561118134336))))) (node (node (node (node (node (lf 155653) (lf 12885778496) (lf 155653) (lf 155653)) (lf 1044928033423917192) (lf 14832738501) (lf 3457321)) (node (lf 918828892453707908) (lf 11879686313) (lf 68725718605909) (lf 3539285)) (node (lf 1261025489527668744) (lf 139100906021045) (lf 13208364209916567142438) (lf 3416479)) (node (lf 87046201075363972919820312) (lf 125907571875973) (lf 8389500989) (lf 10604077086))) (node (node (node (lf 4630814725) (lf 1597560) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 14027448463) (lf 3506485)) (node (lf 7674638247921714299016) (lf 1387141674136125476) (lf 121510330736797) (lf 3318163)) (node (lf 120409073885339) (lf 35738356244535) (lf 128108407095464) (lf 15771762704)) (node (lf 29140078370853) (lf 1646665) (lf 211114554818624) (lf 98967321215016))) (node (node (node (lf 11208417415) (lf 138552693194836) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 1744981) (lf 3375425)) (node (lf 46731190542357) (lf 1396149973036711974) (lf 122610177917086) (lf 3359079)) (node (lf 103914386137229) (lf 4362477601) (lf 139104127590605) (lf 10201382936)) (node (lf 810742502202318980) (lf 7969930299079227113608) (lf 3326217) (lf 105565196386356))) (node (node (node (lf 110510650499207) (lf 15301804132) (lf 110510650499207) (lf 110510650499207)) (lf 16040452239) (lf 22951944262) (lf 3457353)) (node (lf 99516071190661) (lf 33539064504349) (lf 13134550210374361710628) (lf 3391859)) (node (lf 35736342749213) (lf 1630403) (lf 130857723101360) (lf 10469769244)) (node (lf 1384489) (lf 1695939) (lf 3490077) (lf 704566)))) (node (node (node (node (lf 1204357) (lf 13423370312) (lf 1204357) (lf 1204357)) (lf 483373) (lf 15906480269) (lf 3195179)) (node (lf 9961593105864873598982) (lf 106114751733905) (lf 68725987057749) (lf 3490135)) (node (lf 119307817394313) (lf 139101174472885) (lf 57731273498665) (lf 3309953)) (node (lf 106113677910169) (lf 8412634141899923931268) (lf 16980476124) (lf 12080021539))) (node (node (node (lf 11074117765) (lf 13422559304) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 1712209) (lf 3473719)) (node (lf 3422724115) (lf 1387141674136010772) (lf 1135028616763703452) (lf 3440993)) (node (lf 981871590655615122) (lf 34638307647519) (lf 1007723) (lf 86871619387416)) (node (lf 55528088969221) (lf 12101532530700077023300) (lf 3227907) (lf 13087604776))) (node (node (node (lf 22541129293831) (lf 1925206) (lf 22541129293831) (lf 22541129293831)) (lf 7449485359) (lf 186922681532436) (lf 3178821)) (node (lf 29139004465157) (lf 8254890043) (lf 6510338129) (lf 3178861)) (node (lf 8117414157133615939724) (lf 106115557105825) (lf 1648378493627121710) (lf 138548666662936)) (node (lf 30239724216359) (lf 8560262142083443753096) (lf 3522833) (lf 12080300084))) (node (node (node (lf 92919001325701) (lf 983142) (lf 92919001325701) (lf 92919001325701)) (lf 26941189333009) (lf 14564360344) (lf 3195211)) (node (lf 117110136348821) (lf 35738221977629) (lf 130307497435301) (lf 3408249)) (node (lf 53328528793625) (lf 55531042054213) (lf 1007667) (lf 10469965852)) (node (lf 10920940892388331929636) (lf 1925339) (lf 3178785) (lf 876598)))) (node (node (node (node (lf 1597587) (lf 786499) (lf 1597587) (lf 1597587)) (lf 876603) (lf 6375989319) (lf 3326251)) (node (lf 96217938911367) (lf 3691421747) (lf 51132995575837) (lf 3244381)) (node (lf 972865490711117960) (lf 103915996946589) (lf 66527500738633) (lf 9663963152)) (node (lf 106113677861009) (lf 56630687899719) (lf 1958111) (lf 13422362659))) (node (node (node (lf 1105927) (lf 15772221512) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 12396576851988690042896) (lf 3244349)) (node (lf 15944596496403) (lf 12617949332) (lf 53332690034775) (lf 3162467)) (node (lf 51131384569883) (lf 106115691307167) (lf 68726792429645) (lf 10200989720)) (node (lf 88255274414894044026257412) (lf 119311039013061) (lf 3326211) (lf 11275075624))) (node (node (node (lf 22541666164741) (lf 835680) (lf 22541666164741) (lf 22541666164741)) (lf 7449600047) (lf 121510330671253) (lf 3162439)) (node (lf 83417800140907063963435012) (lf 8254873627) (lf 106993846205060452603936802) (lf 3211631)) (node (lf 52231030431759) (lf 869299194305052832) (lf 16040714415) (lf 98966515908636)) (node (lf 56628540203047) (lf 745551) (lf 3227925) (lf 12080472116))) (node (node (node (lf 110512261243017) (lf 16912449643) (lf 110512261243017) (lf 110512261243017)) (lf 11215841098488869093392) (lf 8255152219) (lf 3342667)) (node (lf 87421443301511) (lf 68723570810909) (lf 127558718357668) (lf 3539321)) (node (lf 35736342732825) (lf 46734412128261) (lf 8389615707) (lf 10603642910)) (node (lf 97318121824421) (lf 5436448781) (lf 3227941) (lf 12885450816)))) (node (node (node (node (lf 2483101701) (lf 835651) (lf 2483101701) (lf 2483101701)) (lf 1925293) (lf 6375989263) (lf 3309875)) (node (lf 82209907356971112272592904) (lf 92484965266054652776169490) (lf 139103053766869) (lf 3162463)) (node (lf 50029859676187) (lf 7084401006900703232156) (lf 15638241481) (lf 9664380944)) (node (lf 319523) (lf 98531217785703672605851654) (lf 8389599297) (lf 835619))) (node (node (node (lf 4765048839) (lf 14227865684) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 14027448465) (lf 3277119)) (node (lf 46731190509587) (lf 1396149973036711974) (lf 52232641437727) (lf 3375461)) (node (lf 85837127663781805736280076) (lf 12819226783) (lf 15906676941) (lf 116558433779736)) (node (lf 125906229469349) (lf 128107668971721) (lf 3514795) (lf 15771959336))) (node (node (node (lf 40134926016521) (lf 16912449632) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 120960574849172) (lf 3342663)) (node (lf 117108525670547) (lf 104466222637210) (lf 57731139018789) (lf 3309935)) (node (lf 8191210140627843104918) (lf 565315) (lf 15906709681) (lf 13087506460)) (node (lf 88859811120685952352403462) (lf 1695949) (lf 3490073) (lf 12885426230))) (node (node (lf 42333143965709) (lf 106114751783057) (lf 14832853147) (lf 3375445)) (node (lf 1261025489527668744) (lf 106115557187765) (lf 61029808136231) (lf 3277179)) (node (lf 53330676293661) (lf 117111747322053) (lf 2072701) (lf 10603905054)) (node (lf 128104447385737) (lf 7315628109) (lf 3211559) (lf 12885606464))))) (node (node (node (node (node (lf 155655) (lf 15772155968) (lf 155655) (lf 155655)) (lf 1044931881915957384) (lf 15906480325) (lf 3506473)) (node (lf 17043571204103) (lf 106114751766673) (lf 51133398294557) (lf 3359063)) (node (lf 119307817394327) (lf 139100906021021) (lf 1908841) (lf 3383707)) (node (lf 87046201075363972919820304) (lf 125908377247941) (lf 68726792364093) (lf 10604183582))) (node (node (node (lf 10000343173) (lf 16912449603) (lf 10000343173) (lf 10000343173)) (lf 4094042157) (lf 16040714439) (lf 3522869)) (node (lf 7674638256168252850312) (lf 1387141674136125460) (lf 139103053717661) (lf 3342687)) (node (lf 120409073901723) (lf 35738356211759) (lf 893035) (lf 9664659472)) (node (lf 55528357437477) (lf 44535120453701) (lf 3162371) (lf 11274731560))) (node (node (node (lf 13356032135) (lf 786518) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 51132995510293) (lf 3408193)) (node (lf 29138736029701) (lf 1531963) (lf 53332690051153) (lf 3408231)) (node (lf 121508719730837) (lf 11806208975238779502624) (lf 139104127590573) (lf 10201423896)) (node (lf 1026915284316102788) (lf 8560226109437932765320) (lf 3178765) (lf 13087703092))) (node (node (node (lf 92919001325703) (lf 138553766936676) (lf 92919001325703) (lf 92919001325703)) (lf 8781505959783715618958) (lf 188022797295686) (lf 3490121)) (node (lf 117108257235077) (lf 68723570860085) (lf 13134568226422339960868) (lf 3539315)) (node (lf 53328528793629) (lf 1613893) (lf 130857454665904) (lf 125354795368476)) (node (lf 26940786663461) (lf 1794255) (lf 3522845) (lf 786486)))) (node (node (node (node (lf 1597573) (lf 14227767363) (lf 1597573) (lf 1597573)) (lf 876589) (lf 1695823) (lf 3244331)) (node (lf 87420906365063) (lf 12953460905) (lf 53332555767837) (lf 3539287)) (node (lf 720660063086346376) (lf 106115557073053) (lf 66527500755017) (lf 3342721)) (node (lf 106113677910161) (lf 8412670172895966150788) (lf 16980476092) (lf 442403))) (node (node (node (lf 11074183301) (lf 125357748158536) (lf 11074183301) (lf 11074183301)) (lf 3020201997) (lf 53331750412361) (lf 3506487)) (node (lf 1234013787435204627) (lf 103915996881045) (lf 1135028616763637916) (lf 3490145)) (node (lf 981886983952629915) (lf 11732417495893935505438) (lf 1941739) (lf 10200834072)) (node (lf 55528894341157) (lf 12101532526851584983048) (lf 3252619) (lf 109962437656616))) (node (node (node (lf 40133315338247) (lf 983126) (lf 40133315338247) (lf 40133315338247)) (lf 4228243495) (lf 1531274456545656852) (lf 3227973)) (node (lf 46731190509573) (lf 4228341811) (lf 6510338081) (lf 3309933)) (node (lf 8117414157133615890572) (lf 869299194305052832) (lf 1958095) (lf 86871887822876)) (node (lf 30239321546759) (lf 647245) (lf 3490067) (lf 12080382004))) (node (node (node (lf 110512261111941) (lf 16912449638) (lf 110512261111941) (lf 110512261111941)) (lf 35737416605737) (lf 14564262040) (lf 3244363)) (node (lf 117110136283269) (lf 35738221912093) (lf 129757943210180) (lf 3449251)) (node (lf 53328528793617) (lf 46734143692805) (lf 811059) (lf 138548935098396)) (node (lf 10920940888539839889416) (lf 1053962173398220994) (lf 3211553) (lf 1925174)))) (node (node (node (node (lf 106662426886276) (lf 1597536) (lf 106662426886276) (lf 106662426886276)) (lf 10994736881380318609442) (lf 7449731143) (lf 3178801)) (node (lf 113811198697607) (lf 3557187603) (lf 68725718556701) (lf 3277149)) (node (lf 1269787) (lf 139100905971885) (lf 66527500738601) (lf 105562780467216)) (node (lf 725166411895472272) (lf 47833655336967) (lf 16040845503) (lf 14227767331))) (node (node (node (lf 2617319431) (lf 13422755912) (lf 2617319431) (lf 2617319431)) (lf 12685025453) (lf 12396644407632502292496) (lf 3162431)) (node (lf 29138736029715) (lf 12148048020) (lf 53332690001999) (lf 3195235)) (node (lf 33537319477269) (lf 12953575599) (lf 68726792429613) (lf 105563317338136)) (node (lf 99517413531813) (lf 114912455598217) (lf 3350935) (lf 125355600674856))) (node (node (node (lf 40133852209157) (lf 876640) (lf 40133852209157) (lf 40133852209157)) (lf 7449468943) (lf 120960776315076) (lf 3211591)) (node (lf 99516071190675) (lf 12819341499) (lf 1876069) (lf 3244399)) (node (lf 10551816850933027127310) (lf 106115624206496) (lf 16040960209) (lf 10469425180)) (node (lf 56628540137479) (lf 745539) (lf 3375385) (lf 15772057652))) (node (node (node (lf 6198790635083801870468) (lf 16913358972) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11215908654132681342992) (lf 8255168603) (lf 3178833)) (node (lf 86871553228934) (lf 68723570745373) (lf 129757741613220) (lf 3187075)) (node (lf 53328528777241) (lf 55531042021381) (lf 8389615675) (lf 105563719991326)) (node (lf 92919941079177) (lf 6241755205) (lf 3260709) (lf 13087801408)))) (node (node (node (node (lf 4630585349) (lf 1597542) (lf 4630585349) (lf 4630585349)) (lf 1532079) (lf 14027448519) (lf 3375413)) (node (lf 82209907429028706310520840) (lf 1482805) (lf 121510733455517) (lf 3211615)) (node (lf 10404369013426501156891) (lf 9298023808194401632412) (lf 15638241449) (lf 9664462864)) (node (lf 417827) (lf 113812943986823) (lf 8389402689) (lf 1925155))) (node (node (node (lf 11208302727) (lf 125358553464916) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 14027432137) (lf 3309887)) (node (lf 46732801122323) (lf 170428463505458) (lf 12913153249393756454942) (lf 3391845)) (node (lf 85837127663781805736230924) (lf 1581121) (lf 15906676909) (lf 10201251864)) (node (lf 125905424130181) (lf 119311039013001) (lf 3547567) (lf 11275272232))) (node (node (node (lf 40134926082057) (lf 15301656676) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 990910679573102740) (lf 3375433)) (node (lf 117110136283283) (lf 1548349) (lf 59930162274341) (lf 3342703)) (node (lf 1318945) (lf 581699) (lf 15906513073) (lf 109961632350236)) (node (lf 96218610196615) (lf 1679555) (lf 3522841) (lf 1597494))) (node (node (lf 9887797121271134789636) (lf 12953460911) (lf 122060556427418) (lf 3391829)) (node (lf 153933775577108) (lf 106115557187741) (lf 13208364209916567371846) (lf 3309947)) (node (lf 35736342700049) (lf 125907840344261) (lf 8389615677) (lf 10603986974)) (node (lf 792726454291169416) (lf 14027432133) (lf 3309863) (lf 12885688384))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885884992) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915941000) (lf 15906611405) (lf 3522857)) (node (lf 25840603750407) (lf 12953460909) (lf 68725718605853) (lf 3408215)) (node (lf 88520954912905) (lf 106115557138605) (lf 66527500755045) (lf 3178881)) (node (lf 88521357631641) (lf 125908377182341) (lf 14020088513050138345532) (lf 138549069316126))) (node (node (node (lf 11074084997) (lf 16913031292) (lf 11074084997) (lf 11074084997)) (lf 3288702989) (lf 13893165199) (lf 3359031)) (node (lf 7674638256168252833928) (lf 1387137825643986964) (lf 139103053652125) (lf 3375457)) (node (lf 120409073868947) (lf 35738356211743) (lf 909419) (lf 138548129792016)) (node (lf 29139809902597) (lf 40136939708425) (lf 3187075) (lf 105564391079976))) (node (node (node (lf 7305658333200028598407) (lf 15301640278) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 186923151433796) (lf 3522881)) (node (lf 46730922074117) (lf 4228358203) (lf 6510338141) (lf 3457383)) (node (lf 6936696433977169445004) (lf 106115691421873) (lf 9298226494919463764140) (lf 15771828248)) (node (lf 1026919682631049348) (lf 8560262138234951729288) (lf 3211535) (lf 109963242962996))) (node (node (node (lf 110511187370119) (lf 876646) (lf 110511187370119) (lf 110511187370119)) (lf 1450033) (lf 119311307448473) (lf 3539273)) (node (lf 117110136316053) (lf 68723570860061) (lf 130307766132901) (lf 3252619)) (node (lf 18144022437905) (lf 46734412161093) (lf 129757943038128) (lf 10469818396)) (node (lf 22542605918217) (lf 1925327) (lf 3490079) (lf 15301640246)))) (node (node (node (node (lf 1204359) (lf 704579) (lf 1204359) (lf 1204359)) (lf 483375) (lf 6376005711) (lf 3260715)) (node (lf 113809185431687) (lf 11879653521) (lf 68725987057693) (lf 3391835)) (node (lf 972865490711134356) (lf 139101174472877) (lf 66527500754985) (lf 85771570872336)) (node (lf 106113677893785) (lf 1630279) (lf 16980345020) (lf 12885426211))) (node (node (node (lf 13221666949) (lf 13422608456) (lf 13221666949) (lf 13221666949)) (lf 4094009357) (lf 53331750363153) (lf 3522871)) (node (lf 84672462880915) (lf 103366241058964) (lf 1135028616360984732) (lf 3514795)) (node (lf 1286173) (lf 106115691405471) (lf 1958123) (lf 92369177608216)) (node (lf 55528894275589) (lf 12101532530700077023240) (lf 3260675) (lf 116559507521576))) (node (node (node (lf 22541666164743) (lf 16912449622) (lf 22541666164743) (lf 22541666164743)) (lf 7449468967) (lf 121510599237829) (lf 3260741)) (node (lf 46732801187861) (lf 4228341787) (lf 12986944728738600452128) (lf 3342701)) (node (lf 1302559) (lf 106115624304816) (lf 1958063) (lf 10469269532)) (node (lf 56628540153895) (lf 745549) (lf 3522835) (lf 125356405981236))) (node (node (node (lf 92919001391241) (lf 983147) (lf 92919001391241) (lf 92919001391241)) (lf 26941055115281) (lf 1794139) (lf 3260747)) (node (lf 6641530511650192507012) (lf 33538661785629) (lf 129757943210148) (lf 3473785)) (node (lf 53330676293663) (lf 55530236715013) (lf 203417839222834) (lf 92369580261406)) (node (lf 10920940892388331929608) (lf 5436448837) (lf 3178789) (lf 983094)))) (node (node (node (node (lf 1089541) (lf 15301640259) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 5302181903) (lf 3211569)) (node (lf 26939175854089) (lf 3959873587) (lf 105181121531399715726917660) (lf 3293533)) (node (lf 17044376608787) (lf 139100905971869) (lf 57731139051561) (lf 13087408144)) (node (lf 864779649745649808) (lf 56630687948871) (lf 15973728446) (lf 786467))) (node (node (node (lf 4764803079) (lf 138551887888456) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 14027448521) (lf 3211583)) (node (lf 46730922074131) (lf 103366241058964) (lf 53332690001951) (lf 3309923)) (node (lf 33537050976269) (lf 12953575583) (lf 13429788191944845393964) (lf 13087473688)) (node (lf 125905692598437) (lf 128107668906181) (lf 3416479) (lf 11275124776))) (node (node (node (lf 22541666230281) (lf 1925216) (lf 22541666230281) (lf 22541666230281)) (lf 11879702695) (lf 120960776315028) (lf 3227975)) (node (lf 117108257235091) (lf 12685107355) (lf 59930162520133) (lf 3260783)) (node (lf 10551960982613844549658) (lf 106115489988768) (lf 16040960177) (lf 105563585773596)) (node (lf 88858040197222780681601030) (lf 876635) (lf 3408153) (lf 12080578612))) (node (node (node (lf 7379454313395251101828) (lf 16912449656) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751783081) (lf 12765696389844770185242) (lf 3244369)) (node (lf 1253401) (lf 95507501207548606221221916) (lf 57731273252903) (lf 3195259)) (node (lf 35736342732817) (lf 97926090784102505085681668) (lf 8255135803) (lf 109961766567966)) (node (lf 128104447402149) (lf 7315497029) (lf 3309861) (lf 109964048269376)))) (node (node (node (node (lf 2483200005) (lf 1925187) (lf 2483200005) (lf 2483200005)) (lf 1925295) (lf 14966989007) (lf 3391797)) (node (lf 82209907429036952849072140) (lf 29140480991253) (lf 139103053766813) (lf 3277151)) (node (lf 102815008792731) (lf 9298010295745849426076) (lf 128108474212521) (lf 125353990062096)) (node (lf 811043) (lf 113263121064130) (lf 8120967233) (lf 983075))) (node (node (node (lf 13355786375) (lf 14227914836) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 14027399313) (lf 3326271)) (node (lf 15944596496389) (lf 170427993702438) (lf 14967070879) (lf 3457381)) (node (lf 103914654638229) (lf 35738356260897) (lf 16980484301) (lf 10201333784)) (node (lf 125906229502117) (lf 128107668906121) (lf 3383707) (lf 138549740404776))) (node (node (node (lf 79791760533807327459983364) (lf 15301697636) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452263) (lf 188022797295686) (lf 3408201)) (node (lf 99516339658901) (lf 35738222026805) (lf 13134568226422340206660) (lf 3482023)) (node (lf 18144022470681) (lf 811075) (lf 130857723298000) (lf 116558702215196)) (node (lf 11275657350) (lf 1794253) (lf 3277083) (lf 13422362678))) (node (node (lf 95118293082253) (lf 11879702673) (lf 1810525) (lf 3473749)) (node (lf 153933305774088) (lf 139101174472891) (lf 13208364209916567371814) (lf 3342715)) (node (lf 53328528744465) (lf 125908377215173) (lf 68727731888189) (lf 125354929586206)) (node (lf 1044931881915957412) (lf 14832771277) (lf 3375401) (lf 125357211287616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117a2bcc52b0af1 0x12d422f48798726 0x12943b5487b872e 0x3a40dc82ae90fb) (w 0xcc419a822081d3 0x1af638186bc90ff 0x17542df868508c9 0x1192440c4b70202)) (q (w 0x3241524883896e 0xc2415948858526 0x22263828684910f 0x15b415f488b8cba) (w 0x1b1c316888d8a02 0x1a2434585b90b76 0xe4c28881cf08ca 0x223e38286268b73))) (q (q (w 0xa4c07e82bd0baa 0x1c0c38048918192 0x20c04780a28e03 0xbc1c5408f87da) (w 0x162c22a84570a72 0x225644485d49127 0x2266080889788c2 0x116244dc2930579)) (q (w 0xa9244ec0ed0702 0x14e43e7489f8182 0x14e441e48a18fb2 0xccc11048a39086) (w 0x134427e432f865e 0x20d423388408667 0x119c3e448a58e92 0x39c22b48a78f8e)))) (q (q (q (w 0x1a14382867a9153 0x22ae2a782648d0b 0x163a456c18b0ef9 0x1b842b748af8616) (w 0x119c41d46e18b7e 0x1b7c34448b19056 0x223c30e48b38d8e 0x19f245bc2bb116b)) (q (w 0x22ee35488b98e06 0x1ffa45ec6a7099d 0x22fe3d387f70a3e 0x23063fb84670ff1) (w 0x1ab2461c51f09d9 0x22ec26746ad8d5e 0x231628388509177 0x190a463c18f0e99))) (q (q (w 0xa0411048c9911e 0x233614683569197 0xa9a467c6270575 0x39c42048d18526) (w 0x14e42c848d38fae 0x16ee2dd85e291ab 0xf6430886a30ce1 0x153c11045e3842a)) (q (w 0x235e17f830f0a5e 0xaca46cc58d0ac2 0xa341a748db81ba 0x237e0da82ae91bb) (w 0x14e4470c54f0ac1 0x62c19b835491c7 0x239e16e858e91cb 0x184e10a85b50c25))))) (q (q (q (q (w 0x1baa45bc8b711a1 0x1db2474c61f0e06 0xa4c45b48eb915e 0x23b62b684e2916f) (w 0x115a477c3170b1d 0xff41e448f1894a 0x8cc11043fd878e 0x23d6381861e91e7)) (q (w 0x1642411c8230029 0x188a47bc4a70a7e 0xa9c47cc6810d5e 0x23f614988fb8896) (w 0x23fe35f86df0cfd 0x23ba480c4e30896 0x1abc3404903894a 0x241614682068d03))) (q (q (w 0x1642483c18f0ff9 0x22e437549098a62 0x243638286c29217 0x852487c5390ac1) (w 0x6d410346118c22 0xa341aa49118502 0x63c06f81129227 0x14841468204922b)) (q (w 0x63c1888356922f 0x187c38186009233 0x246e1bf84f28c03 0xdee1bd843d0795) (w 0x1aac330c6ed0cc1 0x183437385aa8ddb 0xc54110491d800e 0x8c0f6491f8606)))) (q (q (q (w 0x248e14982a29243 0xaca492c6e70cd9 0xa4c15d492785ba 0xc1418c82209253) (w 0x24b60d484e29257 0x111a2d9c5b50b65 0x1a2a2dac5b70cfa 0x24be31685b78d5e)) (q (w 0x364159493188be 0x24d60d481ea9267 0x24de24680cf0891 0x119449cc92f057d) (w 0x1abc332493b8526 0x1772302c6050ccb 0xc3419745dd8b7a 0x24f60c4835706aa))) (q (q (w 0x1d4a49fc36b088d 0x6241a849418186 0x16b42d580069287 0x16b62df88ce8b57) (w 0x233e12e8257069d 0x15842b284010a8d 0x17428b83ac928b 0x181e2de8606928f)) (q (w 0x52a317c5bd0c5d 0x324468414b823e 0x16f62de86249293 0x852312c91d0429) (w 0x19b41ec460d8c1a 0x247617d82208cdb 0xc0618983010441 0x48625f812108f9)))))) (q (q (q (q (q (w 0xc4e30f87030bad 0x197a30fc2390385 0x8e4159465f8d7a 0x253606482a69297) (w 0x2502331c6df0cc5 0x22e42eb49418192 0x169c2d28006929f 0x169e24684488b4b)) (q (w 0x1764301c6df0c05 0x3f444a84628bb3 0x254649c8462912b 0x11244a9c94f01f9) (w 0x253e4a7844892ab 0x22024abc18d0699 0xc9c160488182d6 0x256e14982be92b3))) (q (q (w 0xafa4aec38709e5 0x17fa2dfc5bf0c4e 0x24bc23146278e0a 0xc1c48e47058586) (w 0x24be45a82a4923b 0x13824afc60703d5 0x15824b0c2a70ada 0x1122200c5650802)) (q (w 0x151443f4963892a 0x2596185858d06a2 0xd524b3c2370b19 0x244052496984fa) (w 0x46408d85e292d7 0x1184342844892db 0xc2c43a891c92df 0xbf4186822092e3)))) (q (q (q (w 0x25d6143835692e7 0x118a4a7c94f01f5 0x71415848b39166 0x1c0c36249778432) (w 0x25e644583ac8d8b 0x15b435786c90a01 0x1a2e23187050d16 0x137a364c30712e9)) (q (w 0xa1c197470591fe 0x1b1a4bac35106ae 0x1b1433e46c78dbe 0x189e31386c28cfb) (w 0x163a35fc6df0d7d 0x222437446c388fe 0x47c16d46c588ca 0x9401382ae8dbf))) (q (q (w 0x1464287882e92f7 0x25fe29c858c92fb 0xaba4c0c58d10e9 0x96447949838162) (w 0x2616073845891e7 0x20a4b4c87f12d1 0x16cc00340838816 0x4f403c896c8817)) (q (w 0x158a03cc1610272 0x58613e835504c2 0x2922d9c05b0761 0x70415a4987811a) (w 0x262e26884fe9313 0x3d24a5c94b0569 0x191a07ac00b0012 0x134428046478c92))))) (q (q (q (q (w 0xd524c7c393131b 0xbfc1104991865e 0x33c4b14993861e 0x85c10e831e932b) (w 0xc7e13e8992843b 0x19322f4c6490bd1 0x19361bc83d9124a 0x712492c30b0565)) (q (w 0xe82015c02b0476 0xd8c1cf423b86c6 0xe361b0838c873f 0xe2a1c4c3610711) (w 0x14b42a3438b86c2 0x151e06f88868743 0x75a29bc5250a6d 0x66c0ed41d78336))) (q (q (w 0x7660cd81d883b7 0xde214dc19d0535 0xd741cd437986b6 0x152e293854a8737) (w 0x134a1bbc35b06ed 0x6640d844d38a52 0x6ce0cc81b28363 0x259a443c509131d)) (q (w 0xfa44494967862a 0x23e008808e9127 0x1a2d8c5b1000d 0x16bc00345a98b52) (w 0x16be2e680ac800f 0x852056c5cf0159 0x182c10a45cd8c12 0x85630782148b9f)))) (q (q (q (w 0xa6a304c6190535 0x19a41ec429b8c36 0x183e33583d88c17 0xf6230cc66f07b1) (w 0x19cc1ec461b8ce2 0x11de347847687b3 0x134a334c6b909a5 0x1adc269466b8d6a)) (q (w 0x134e35984d28cdf 0x15ba338c6e30add 0x1bec2bc456f8dca 0x1a3e37f85788ce7) (w 0x15e2359c6f70af1 0x1c0c23b45798dfa 0x19c6381867088ef 0x179a2edc6af0bb5))) (q (q (w 0x1abc2d745e78d5e 0x179632485e48b5f 0x2b22e5c6490b95 0x1bd431a40ad8c92) (w 0x192637a86528c6b 0x1b42329c6f50d35 0x1bd42e6469b8dea 0x182e37a860a8b9b)) (q (w 0x17c2269c6f509a5 0x1be42d445f18df2 0x173e37c85ce8b53 0x19aa307c6f90c1d) (w 0x1be4359466b8df2 0x174e37385d28d5f 0x195a2f9c6e70be5 0x1b642fa46578dce))))))) (q (q (q (q (q (q (w 0x1ace36c86d68beb 0x1962327c6d90c9d 0x1b6400346598db2 0x85636c8214800f) (w 0x172230cc6d90c31 0x1a8c34b45c98d46 0x1a8635186a08d2f 0x186a2d8c6a30b61)) (q (w 0x190431f461b8d46 0x17e632085f88c7f 0x170a2f0c6410bc1 0xf8c00a45c38c82) (w 0xd861b0801487c7 0x52320c7910029 0xd8c00a435986b2 0xf761ee801486c7))) (q (q (w 0x521f4c3e90029 0x206400a46a38f56 0x1ade40580148d6b 0x5235cc7f50029) (w 0x204400a46d1904e 0x1b663ee80148daf 0x52371c81d0029 0x205400a46e58e6e)) (q (w 0x1bd63e280148dcf 0x5237bc7170029 0x4c1f640158eb6 0x3600683ec8027) (w 0x19a2008c01107d9 0x67c33743ed833e 0x134e0cf84d28cd3 0x224a335c19f0cd5)))) (q (q (q (w 0x24047466f87be 0x1be60d48960811f 0x226c37dc8c90689 0x6a427246fd864e) (w 0x6a447682a28dff 0x252c01381c48e07 0x1af43814717856a 0x4c411470391ea)) (q (w 0x1cde438800d0022 0xaf23adc3270579 0x6ec15a47918c5e 0x1f16120858e8f57) (w 0x11623eec8e90549 0xfdc2f147f586ca 0x138427185250452 0x20460dc82b49017))) (q (q (w 0x1bf240ac36509bd 0x24bc44d46fd85d6 0x207619388198526 0xac2413c33506a9) (w 0x8844bb8893805a 0xd5c1a8896704b2 0xac0a648c9924a 0x22e422548e9855e)) (q (w 0x232618588c891db 0xa16142827b0441 0x40a497c1cf09fd 0x73c4c54961817e) (w 0xd4c36f828492cf 0x189614b862492ef 0x263e43882850e49 0x1c7e3bf818d0e3d))))) (q (q (q (q (w 0x24224cbc2990579 0x1364338490988fe 0x266e19b87729333 0x14024cec0b701f9) (w 0xe741e1499f839e 0x101c24d87369343 0x16c24d1c58d0b1e 0x4c35c49a58166)) (q (w 0xec24d3c00d0022 0xafa4d4c05d06d6 0x18c4c349ab839a 0x261e19b835280c7) (w 0x18ea4d6c04f0201 0x18ee163832d042a 0x17da4d7c32106a5 0x111a4d8c1b30b62))) (q (q (w 0x15042c649b386b6 0x26de2a0887e936b 0x14da4dcc189130d 0x26ee292860b0d96) (w 0x26f613a85cd0c29 0x10ce219860b0ce9 0x194233ac2290a6d 0xd6c01083770816)) (q (w 0x27060d082b6937f 0xb024e1c52909c1 0x16d24e2c249048e 0x6344c349c786e2) (w 0x92c123898a9393 0x14c06381028497 0x273635f86ee9397 0x273e268857109c2)))) (q (q (q (w 0x13f24e8c971055d 0xc243b649d38832 0x177437949d58616 0x27662b8810113af) (w 0xaea1bbc3ef06ed 0x14b44db49db8642 0xcb24eec58d136f 0x134426f49df85a2)) (q (w 0x278e185858c93c3 0x13961fa83fb09c9 0x1a5405b80b30931 0x126633686190b56) (w 0x279643988af1005 0x270a1fdc3fb09bd 0x15040e249c38a4a 0x27a600f81ec93cf))) (q (q (w 0x3400980110d69 0x27ae2ed80fc8d6b 0x7c24f6c0ed0da1 0x20224f7c1030bb2) (w 0x8824f8c75711de 0x20144d349f384fa 0x16d61f785b4934f 0x27d62cf85991011)) (q (w 0x137a4fbc6ef0ae1 0x7aa4fcc5250a52 0x100c25649fb9382 0x1b1c37749fd88b2) (w 0x26d24ffc5710ddf 0x10ac1e44315862a 0x205640a845a8793 0x9a6134826d0c21)))))) (q (q (q (q (q (w 0x1b5a500c59f0ff5 0x212c009800d0022 0x21fc133834e9407 0x213c185884b062a) (w 0x3f405889fa940b 0x1bcc0e785dd0c0e 0x28142b888490fc6 0x14542cc884f0616)) (q (w 0x26e24fdca01108e 0x1c6c500c3090522 0x5fc3b087fb0ef6 0x27ec0ba818102d6) (w 0x1dee2ce88068e37 0x27ee253849f0e6d 0x7ba38dc71b1099 0xa444ab4a058c4e))) (q (q (w 0x259c20a8500940f 0x28260e784d10a16 0x282e21b843d0e6d 0x115c22c84030715) (w 0x26d2506c00b01ba 0x16aa507c221123e 0x272e4d6899d1396 0x14022d6c5ad0bfd)) (q (w 0x142c26881cf140a 0x7bc2ec8100940b 0x27ce14389f28bb3 0x137a508c31510fd) (w 0xa441ab4a138d7a 0xff41c683c6942b 0x285e06e845887fb 0x162a449c8930565)))) (q (q (q (w 0xac250cc53f0942 0x224e2c6889313ce 0x279e1b4853309bd 0x56250dc4050715) (w 0x1241004a1d864e 0xc940e982ba943f 0x16c40ea82be9443 0x1b4c2a54a238c22)) (q (w 0xdd4063844c944b 0x12bc1ef84aa944f 0x12be06f82b28957 0x159a514c5390b15) (w 0x21fc1a84a2b8a76 0x14343db4a2d8d92 0x192c1bc4a2f8f5a 0x252c0e24a318b4a))) (q (q (w 0x14f40df84ee9297 0x28d6067896e9467 0x163a51bc42b0ac5 0x25ca51cc311094a) (w 0xcdc1a8859704b6 0xd3a51dc93d0312 0xdfc22a4a3d84fa 0x29064448462947f)) (q (w 0xaf44cb81d30c49 0x11c422446258582 0xd4416c88f29487 0x223c37442d986ae) (w 0x291614982a491e7 0x5cc15289eb0c45 0xbc22b49eb8182 0x30407e4a4788aa))))) (q (q (q (q (w 0x292e0c080fc9493 0xa92526c35d08c5 0x153c2cb4a4f91f2 0x15c2529c33514a3) (w 0x295e4448a558dd2 0x27362b889cd09bd 0x26ca52cc1bb056d 0x203c526ca4d0d0a)) (q (w 0x4c006835894b7 0xb6616c82ae86b3 0xa9252dc47f14b5 0x296c4064a5d819e) (w 0x204c2cc8824901b 0x297e375857094b7 0xc442c74a618d7a 0x2996146891894c7))) (q (q (w 0x118a533c28d11c9 0xdfc22c4a6994ae 0x1534260859694d7 0x29be2898a6894db) (w 0x29c62a2830f0b19 0x1b023c8c7910d19 0x14e440b4a7392be 0x29de2de86c094eb)) (q (w 0x116253cc62f1135 0x115a53dc4570806 0x15342cb49fd93fa 0xc9c498889a94fb) (w 0x29fe19083549263 0x23c2540c0650409 0x155c1a94a8381c2 0x15c2542c5970b1a)))) (q (q (q (w 0xc2452c4a878a32 0x2a2e14685669513 0x29a2546ca410dd1 0x14542b84a8f86ba) (w 0xd6600883589523 0xd62549c87f06a9 0x242c2b84359903e 0x2a56527844a9217)) (q (w 0x2a5e20f84210b2d 0x25fa46ac31711a9 0x284c3434a99862e 0x203c40d845f0a0e) (w 0x21fc2a685970962 0x14c42a0881706b2 0x16344bf84a10936 0xd6c40f835d0b1e))) (q (q (w 0x159240bc82106be 0x10842b04a9b886e 0xa4c44f44218ace 0x2a7e2a88560953b) (w 0xcd4550ca970ac5 0x207c2c4899304fa 0x12841ac88170a9a 0x16643f988250936)) (q (w 0x203441088130b3e 0x203652d882086b3 0x205e40683590b1d 0xd7c1ad850709bd) (w 0x14c435e8a7514b7 0x117c2c586871036 0x205c4c98a530962 0x207c1ae859f0fe6)))))))) (q (q (q (q (q (q (q (w 0x20341ac88211026 0x35c5354359901e 0x203629e84f081af 0x442407c0e70569) (w 0xad2014c029005e 0x1d6240bc1bb01aa 0x32407e481f8612 0x25fc18f856094a7)) (q (w 0xce436f431f8a72 0x2a8e0dd82b094eb 0x8ea465c2771195 0xf041e58425007e) (w 0xbc229838c884b 0xe4c0f383ac954b 0x23bc3e143ad910e 0x2a9e06180c90eae))) (q (q (w 0x1d5a554c0310385 0x95c1014aab862e 0x3442054257840e 0x4c3724aad817a) (w 0x1b963a3800d0022 0x1182057c0dd015d 0xb541104aaf9112 0x2ac62c7858b0482)) (q (w 0x6c2524c15f1491 0x18342d885f31356 0xec23141b18c22 0x1ba43178889057e) (w 0x16dc2304ab38de6 0x2ade44d8ab58c5a 0x2ae607e89d70ae1 0x2202459c8b30a01)))) (q (q (q (w 0x204255dc05d0726 0x166c3cf481181da 0x27de30189f6957b 0x2afe06a80e30c81) (w 0x22724ebc9d70205 0x12c42cb489d88ce 0x2b0e48584489583 0xafa52ac88f14a9)) (q (w 0x66c479c57111e6 0x1e342828ac5833a 0x2b143c64ac78f3e 0x141c3cd4ac58f3e) (w 0x2b2e562879f1593 0x1e640dd853909dd 0x1e6a563cac71596 0x2b1456387890a1e))) (q (q (w 0x66c15f4ac78f3e 0x24e4230419b833a 0x2b2e2a48ac09273 0x19c21c4c4050711) (w 0x11220cfc19f033a 0x2af43d044058916 0x2afc3d54abd958e 0x2a8e17d8aa2957f)) (q (w 0x258a55fc065157d 0x5c408185d71172 0x14343c980710e26 0x1e5406c874f158a) (w 0x2c4012864101ba 0xf455f872d0f56 0x147410381ff0092 0x1e740dd8aa31196))))) (q (q (q (q (w 0x1e3c56387a10f3e 0x2b12320c79b157a 0x1e243cf879b0a1e 0x141c56246418c82) (w 0x19043cf879b0f32 0x1b244b4891c8c83 0xdfc22d46c9945a 0x1cb62a68a9a8e27)) (q (w 0x23d40cf857d0545 0x6640ce819b0c52 0x6663c686410f16 0x67637985bd0545) (w 0x43c086807308d1 0x11a647f893e833f 0x15f615188f514bd 0xc7c4bf854f1325))) (q (q (w 0x2b243cc431f8f3a 0x15c43c78505063e 0x223c37487970b3e 0x1e7c0cc87a10336) (w 0x23e422441998f1a 0xc7e05887f48337 0x25fa320c2dd1211 0x16fc30e474f8622)) (q (w 0x19a61af86688f13 0x134a1f6c35f07d9 0xd7c33544d386be 0x1e2e2018aa48cd7) (w 0x263206bc46701ad 0xa444e4478d8a0e 0x19be24d866e8f1f 0x273a37ec1630df9)))) (q (q (q (w 0x5a450e47938a0e 0x145e28b89a88f2b 0x259a3cbc18912ed 0x12444e347998a16) (w 0x16d61f885b48f37 0xff23cbc3110f2d 0x21723cec3c7005e 0x208a3cfc50f0a2a)) (q (w 0xf623d0c7bd00d2 0x24b23fac4810912 0x2fc4d248ff89a2 0x25f451740bf8332) (w 0x141c53088fe9213 0x1f763ee857091ff 0x73c149862f057d 0x94c2d681ea925b))) (q (q (w 0x1e640e7850b0496 0xa4c2df85fe8b5b 0x15cc2b74967839e 0x138440583f70cea) (w 0x7ac49686c109c6 0xd642e686cb12ce 0x13440e7850b1412 0x149c0d482930b5a)) (q (w 0x15ba2e6c1990f32 0x15d42b746cb8aee 0x173436583f71376 0x1b0427184e10452) (w 0x7ac5048359125a 0x1b2e26881cf0a16 0xa9a4b3c6d50a95 0x6645184969835e)))))) (q (q (q (q (q (w 0x25f647c82aa92ef 0x221a4c6c49f11dd 0xeb4271467d8cfa 0x19fc48686630d7e) (w 0xeb6268893f0cf6 0x138a4d2c39308c5 0x3f24d4c2a714ee 0xb2415d49c7912e)) (q (w 0x13a41c549c9858e 0x39c4c28a7b0062 0x13f61c984fc89d3 0x1f9442987990f65) (w 0x13f626884fc939f 0x12f235ac8610d69 0x28b63078a1d8d3a 0xafa517c483088d))) (q (q (w 0x17440694a318532 0x6ca52fc1990b4a 0x2dc4d84a778446 0x3fc11180c70192) (w 0x66402e81ef03da 0x29ee55786e89363 0x295c2304a9b9522 0x39c4a5880e94af)) (q (w 0x2a96256845a9297 0x2af61ee83e906c2 0x21c255fc38b08b5 0x21c43644ac58b32) (w 0x2b2643a86c8958f 0x4141858ac70b32 0x2b3607387aa958f 0xfac552c38b1549)))) (q (q (q (w 0xc2c23380e707c2 0xe7c0234acf8612 0x2afa131c2630aa2 0xe7e26183df08f2) (w 0x98c13280950b2e 0xc2c2338abd03ba 0x2b3c465891d0612 0x62c56682fb1022)) (q (w 0x39c563810d0692 0xf7c23d8abe812b 0x254057c0af025a 0x2044073810d0316) (w 0x2b1c18482fb08ce 0x39c55e4095959a 0x4b44c880ae825b 0x232c04a810b00ca))) (q (q (w 0xc245638acd159e 0x39c183830b05f6 0x260204ac4671022 0xaca4c0c52d0b32) (w 0x2a9204ac0e7012a 0xaca552c3db07ca 0x2a941cf4abd81ce 0xe7c1318596873f)) (q (w 0x39c05786e703ba 0x247418484671022 0x25442b82fb0616 0x42c0828abd0692) (w 0x1b9c0ee81fc815f 0x42c05788170376 0xbec465891d1022 0x2a4c04a8857157a))))) (q (q (q (q (w 0x2af417d88cb060e 0x2642057c09510ae 0x62c17d88cb060e 0x25442b8abd015e) (w 0x2044540812c812b 0x44a057c3090616 0x2832085c34b03f2 0x6ec10280af00e6)) (q (w 0x2be07380950216 0xfac110825f1289 0x6ec18582fb13fa 0x24540fb81f3036a) (w 0x254073880f03ea 0x13a2085c0e70566 0x2af405781fb122e 0x25604a880f0216))) (q (q (w 0x2be38881790e99 0x2bc0b2816d0e1d 0x3400986f6815f 0x1be2085c7230022) (w 0x1bcc37585bd0d7a 0x1182096c0c90ae2 0x196c1cd416d8972 0xdc063840b03e7)) (q (w 0x6644ce810101fa 0x31c1b9844a83eb 0xe6c32a860f0b52 0x54416089970076) (w 0x22e4444846303ea 0x1ba425c862f0bba 0x15c452b86f30dd6 0x5a408041f58332)))) (q (q (q (w 0x7e60cc896c83ef 0x202a03cc19900f1 0x6642d241fb8332 0x1e0cc800684c7) (w 0x102a1b9c1990b51 0x6642d5439f8332 0x13a60cc85b08817 0x184a2d2c1990c21)) (q (w 0x66430645a98332 0x16c60cc85ce8b57 0x178a10ac1990429 0x66413445cf8332) (w 0x178e0cc89bc84d3 0x1262306c1991395 0x6644df44998332 0x184e0cc863a8c23))) (q (q (w 0x189231dc1991445 0x66455646258332 0x6660cc81b08def 0x16920d8c4790985) (w 0x102c36a471189d2 0x20dc21787268dab 0x202e37b83d88e47 0x1702407c3f70a6d)) (q (w 0x4437345c184c6 0x245642b8013001a 0x25b629f843d0abd 0xeaa4c8c39f07b1) (w 0x1cba4dec42d0722 0xddc26749bf91ba 0x1124258864b0e7e 0x15241cc859704c6))))))) (q (q (q (q (q (q (w 0x28c43cc8501110e 0x18bc45c890d0d5a 0x1bcc37586e90de2 0xadc39e80b10ae2) (w 0x1344285847f06b2 0xf024e5c1cf02ba 0x156c2ae873b08a2 0xe3c39c83530892)) (q (w 0x137c28088871396 0x1af448680b10f16 0x1bac37482b71172 0x1e4c2b881a10356) (w 0x1d24399873d039e 0x26fc3a1850b09a2 0x22bc23f87471422 0x1d04185858d0a62))) (q (q (w 0xd4a2adc30b12fe 0x15b427f47478322 0x1e2e317890d057e 0x1e624e5c6f30dd2) (w 0x9c0ff46ef8dde 0x3043af4027840a 0x90411b835293fb 0xe5437b83ec8483)) (q (w 0x5a44e34a0d8726 0x12d4259866c9447 0x29761758a5c9527 0xe04072846708b9) (w 0x2a9614687ba88bb 0x7c2556c52d0b19 0x21d2302c3b10c0a 0x295444d4abf8b32)))) (q (q (q (w 0x19b432b839a958f 0x2a444af86f2959b 0xf84562891492bf 0x2ab443a83eb07ce) (w 0x22d41534347868e 0x2b3e0e78928958b 0xb02552c50f1549 0xdfc2764ad1839e)) (q (w 0x16c3024ad38a5a 0xa4408582671066 0xd941f083eb07ce 0x10ac27781a109da) (w 0x1816297852d0abe 0x14b4254858b157d 0xfac1f083e7122a 0x2afc1848980957f))) (q (q (w 0x2aa43028ad3122a 0x14b410d84ed09de 0xf841f583e70f76 0x73c3f6421b90e2) (w 0x15c4379860703de 0x86c28d883300b6 0xa4408587bb04ce 0x2a941f083eb07ce)) (q (w 0xd94226421b90e2 0xf9e2ee80fe87c3 0x212a10dc21b10c1 0x14bc2cb84b108c2) (w 0x12c454d884a87d7 0xd1c43887bb0b2e 0x7ba10dc21b0a5e 0x29cc2704347839e))))) (q (q (q (q (w 0x181644e894a889b 0x87c43a89711559 0x1eee1c983aa843f 0x7ca10dc28d0435) (w 0x86c43441f3873e 0x13bc55484ec8437 0x212e16e82b69067 0x21c2430c59f1009)) (q (w 0xc942e748698b3e 0x8ac11884e090eb 0x17e2e0805e913b 0x20122e0c39908c5) (w 0x2b4210dc21b10d2 0x215a402c6f30c5e 0x222443c421b8436 0x252e2d486dc90d3))) (q (q (w 0x262a4c0c5110759 0x1582313c9350c4e 0x86e10d852d0a5e 0xeaa296c8891349) (w 0xa8a297c4df0cbe 0x6a4151465f916a 0xa4c0d4865e916b 0x29ce1b5844a8cbf)) (q (w 0x2a9602b817f0201 0x28ba554c3211135 0xdd42714a2f86d6 0xe643c64aad8356) (w 0xec20e8c1d1157f 0x7342054ad380ba 0xdc2314ad58b56 0x2b6601d839e95af)))) (q (q (q (w 0xfaa56dc2cf0239 0x1ba431788891552 0xfae3f685710de6 0x86a3f6ca551551) (w 0x14842b0421b8a0a 0x21c443088569553 0x21842cc821e90c3 0xfac42b88710faa)) (q (w 0x94c27f421f90e2 0x71c10043eb849a 0x86e10d821e8fab 0x7ba10fc04f01fd) (w 0xe6c01b88578076 0xe7c231865b10c3 0x5a455c4871809e 0x2b7e209846295bb))) (q (q (w 0x19540f781cd06e5 0x1184209886110e2 0xd6423180c7016e 0x2b864bb844690e3) (w 0x111a571c5c1073d 0x19441ec837908e2 0xdc41fd844695cb 0x19b41cb8a4087f7)) (q (w 0x13ec4e74a4188ea 0xd1407c81ef08c6 0x1b8414d82cd0592 0x181c3238aaf1482) (w 0xfec14e88890de6 0x1bac45c86bd09a2 0x744063840b09d2 0x214c2b886e9121a)))))) (q (q (q (q (q (w 0x182437040f9816e 0x3e4109c52b0426 0x2dc063829d000e 0x1ba448681d109a2) (w 0x152a07cc8530ae2 0x7944c5878d082a 0x1b3c36e86750f26 0xc5c2c8424b8496)) (q (w 0x1d64412847f0a62 0x92a164c9b314b6 0x243444482c915c6 0x2dc06380c30dd2) (w 0x22e435e84d107f6 0x13fa125c5710dd6 0x10562b682cd8a96 0x2b8c0e786dd057e))) (q (q (w 0x12f4329869089f7 0x118c5218413092e 0x2b74374888908c2 0x22e4225844907ea) (w 0x1b822c8c5710dd6 0xe5c4e9460988e6 0x5cc55c465388c2 0x19b22c8c59b0b22)) (q (w 0x1c20582130ca6 0x125a329c90d1112 0x8ea33ac6190d2a 0xf140528427011a) (w 0x29623583c6811b 0x1642213c3d3092d 0x170c03045918b3e 0x3e42c8475987b2)))) (q (q (q (w 0x1644061859b0592 0x15c437588b90d7a 0x3e42cd824a81f3 0x13c42b40f98b22) (w 0xe6a125c39f08c6 0x2182164c4630826 0x196c23084630826 0x222437986070496)) (q (w 0x2dc06385710dd2 0xf6423884608f1b 0x16d44fc89470722 0x1e3428b836b127e) (w 0x1bcc30383590496 0x222437586bd1172 0x15c437886650dd2 0x84a3c6c0b7018e))) (q (q (w 0xb2452b42138a52 0x1ba4444839f0cb6 0xb2605b80c70ae2 0xb2402783430201) (w 0x1e342b886f30bba 0xe7c33c84348593 0x16d44a383950722 0x1bac164851706d6)) (q (w 0x31c2b886f10cca 0x206c3c68271016e 0x27e423884988593 0xdac49f83950b6a) (w 0x1bac35e88b90a2e 0x104c06386f10cca 0x164407c82c88687 0x28bc1cd40f98b3e))))) (q (q (q (q (w 0xe7c164c65b07b2 0x3e607c87b2886b 0xf6424cc371088d 0x3e62cf80f88b23) (w 0x1e6451885271321 0x270c307478d839e 0xe6c518865503ce 0xdd456b878d03e6)) (q (w 0x3fc52183f506d6 0x177431784490896 0x1bac35e88b90de6 0x118c2098359121a) (w 0x15c4374888908c2 0x102c19289669037 0x24340e888050f32 0x27e421a48578dd2))) (q (q (w 0x145c1b583430b6a 0x1bac35e88b903e6 0x31c20986f10cca 0xd040f74343816e) (w 0x26b40e6804f0582 0x31c05b88570686 0x181c2ee862f1036 0x118c20983590de6)) (q (w 0x15c4374888908c2 0x5f456b87588683 0x290c1fa836b06ea 0x112422580fd01fe) (w 0x1184231841306b2 0x102c54987b28a2f 0x1af4268839907f6 0x31c230846306b2)))) (q (q (q (w 0x22243dc8517016e 0x177437588b90dd2 0x3e41a085710de6 0x3e607c83410f6e) (w 0xd063c981a10561 0x1f6a28bc30b1555 0x91c0ed45b5915e 0x1f923acc1ed03e2)) (q (w 0x295c2248ab90992 0x215e2b886eb1172 0x2dc32984b30fc9 0x74455683fb10ae) (w 0x1af445c829d09a2 0x15c4374890d0dd6 0x132455c465394ae 0x15c437588b90892))) (q (q (w 0x251e10f839e90af 0x118c4e7c03b03d9 0x194c3f449d3809e 0x68440f82ae8ca7) (w 0x112c27180b10186 0x22e41ad835f0fe6 0x5b4196435f8d7a 0x94c1ec82970c6e)) (q (w 0x2b8c1fd82bf06e6 0x73c0e888050f32 0x22e4379862f09a2 0x104c48686eb0d7a) (w 0x1ba4444846108c6 0x206c05b80c70ae2 0x16c431b832c900b 0x6940fa8249103f))))))))) (q (q (q (q (q (q (q (q (w 0xe54160829703de 0x734559804f13a6 0x181c31788050686 0x118c209881b0de6) (w 0x15c4374888908c2 0x5744d782c0900b 0x21c44d681cd04ce 0x1e641b583090686)) (q (w 0x149c4fc88030ed2 0x206c23080c3100a 0x24341af865308c6 0x177430386bd1112) (w 0x1bcc37586e90c5e 0x1e9407cc0f90ae2 0xd7e56d85ae8687 0x265c14c817102ce))) (q (q (w 0x17842e1839f00c2 0xdac1ba8ad707b2 0x3f407f8a4307ea 0x118c20984490896) (w 0x12cc3d9406188c2 0x134457183fb07b2 0x118c20987b90f52 0x2dc3db888908c2)) (q (w 0x22241a18061018e 0x18bc2ee88b90d7a 0x1bcc37586e90de2 0x3e43d487b90ae2) (w 0x1f9c54c875481f3 0x7bc10481da8687 0x76e3ac8a770366 0x1932104c5390fcd)))) (q (q (q (w 0x17402984c910aa 0x118c07f8ab90826 0x112c521835b07ea 0x1bcc2ee80f90892) (w 0x1ba444486eb1172 0x1df22e1ca570ae2 0xf3425e46538312 0xd0c3f84805879e)) (q (w 0xe7c53b89d290e3 0x274a125c5f90496 0x84c2fa80070366 0x12f20d9c889041a) (w 0x2dc547824b0d4a 0x3e43798607018e 0x22242318413053a 0x170c52b84710dd2))) (q (q (w 0x6cc3fa820d8ae2 0x92c52b84630826 0x170c06380b7151e 0x1bcc30386e91112) (w 0x84e14e80f90ae2 0x118c20984710979 0x2b4c27d81f28beb 0x1fd426289ad0422)) (q (w 0x18bc109820d0992 0x1bc4332890d0bba 0x31c05b824b088a 0x3e437986070b86) (w 0x118c2098a8f053a 0x295c2b886e91112 0x1d5c46a8808841b 0x28a442d42118ffe))))) (q (q (q (q (w 0x15e437042138fce 0xf642488212898b 0x2dc547824b0366 0x181c3748889018e) (w 0x11fc14e85710de6 0x84424883d88427 0x7ca108c47f1006 0xc9c4d6805d15a2)) (q (w 0x84c108816903ee 0x18bc238820d096e 0x118c20980c30bba 0x2dc547824b14ae) (w 0x1ba444485c3018e 0x3e42b886f30c0e 0x17dc0ed420d853a 0x8461b984e90bf6))) (q (q (w 0x2b9402e8393072a 0x2002109c4bd079e 0x12f41e78ae50726 0x295c23184131006) (w 0x2dc547824b0d4a 0x1ba444485c3018e 0xa7407c86f30c0e 0x13262b886eb1172)) (q (w 0x1bac45c81b30425 0x92c35284630826 0x222406380b7151e 0x15c437986070dd2) (w 0x7c40d082b48427 0x13a4370829704d2 0x1741c9839507da 0xf5c1e7847515ca)))) (q (q (q (w 0x2c42648213097a 0x1a9452b84630826 0x31c05b8a8f0496 0x181c37488890b86) (w 0x22e414e80f90de6 0x402109c5710dd6 0x146c1e344c9899a 0x29dc0f644fb8092)) (q (w 0x7cc2fb81cf068e 0x13ec264434789d2 0x200c1ec83670fee 0x104c1c785dd0ffe) (w 0x2dc547824b08c6 0x1ba444485c3018e 0xa7407c86f30c0e 0x22e4106844706ca))) (q (q (w 0x295c25985710dd6 0x3dc221821308d6 0x292109c2130b3e 0x110c3f387df0a36) (w 0x1241b2838f01ee 0x118c37588b9088e 0x7dc02e86e91112 0x2962b886f30bba)) (q (w 0x7cc05281cf12b1 0x1ff40fb805d009e 0x3e41068213096e 0x31c37985dd0c5e) (w 0x104c54785c3016e 0x15c4374888908c6 0x27044e940a594ae 0x1ba444486f30c0e)))))) (q (q (q (q (q (w 0x92c35285f4841b 0x222406380b7151e 0x15c437986070dd2 0xf3c25e4213853a) (w 0x1944231841306f2 0x2224547824b0d4a 0xa7437986070dd2 0x15c437588b9088e)) (q (w 0x7c4116809c89f7 0x1b8414b85a504de 0x22c25e83d708ea 0x17dc0c281db0396) (w 0x26c42e385ed0bf6 0x4041f6837309d2 0x1741c983a5072a 0x1774109844709f6))) (q (q (w 0x30c37588b90b96 0x92c35284630826 0x222406380b7151e 0x15c437986070dd2) (w 0x7ca0c2c33d053a 0x6cc184820d125e 0xa7429385290ed2 0x1ba448686f30c0e)) (q (w 0x76e45787f08367 0x2b4415f832b0829 0x76c109c1f5039e 0x18bc0d983d90922) (w 0x92c36e8463121a 0xa743798607151e 0x15c4374888902da 0x215433641db88fe)))) (q (q (q (w 0xe54569840b07e2 0x1bc4332844503b6 0x2dc06380c30162 0x22240b68463151e) (w 0x7ba0edc5710dd2 0x1f92116c1ed14ee 0x243431781b30426 0x2a3c12586dd08c6)) (q (w 0x1bcc30386e91112 0xf620d9c571053a 0x111c0d9836710aa 0x22e40c2816d03b6) (w 0x104c06180b10dd6 0x2dc547824b08c6 0x181c3748889018e 0x61614e85710de6))) (q (q (w 0x11fc3fa848b13c9 0x62419b8a848367 0x27543b2877f10ca 0x84e129832c83b7) (w 0xafc2b6829709fe 0x7cc31b81cf0582 0x2754438820d06e6 0x118c48686f30c5e)) (q (w 0x166419e86e91112 0x1c82106ca8f0162 0x5fc3b487831402 0x1741b3810107b2) (w 0x12dc0d98447041a 0x29419e81850966 0x2a3c23184130496 0x170c06180c7016e))))) (q (q (q (q (w 0x181c45c888914ae 0x1bcc37586e90bba 0x29607c829d0ae2 0x61600e83a712ed) (w 0x104c00e83a70c99 0x290c0d9c46301fe 0x1ea407c8a57041b 0x222437985dd0f72)) (q (w 0x112422583f50dd2 0x2942b886eb1172 0xfd410684608497 0x2872106c4490896) (w 0x1eca20ac41306e6 0x16643df44fb814a 0x1d4427d8a990b87 0x2943da824b0186))) (q (q (w 0x161415540a581f2 0x1fc207cc12d0352 0x92e23f87e71452 0x14da27dc0c90f81) (w 0x1f02118c2ab0462 0x206c3e040f981f2 0x22243e981b28b0b 0xa5437041b386b6)) (q (w 0x8340c2852b0a52 0x22240d9846301fe 0xfd41ad8a43043e 0x16140d9c4490896) (w 0x1bcc2ee86eb1172 0x14da10fc5710dd2 0xa5444e89470d9e 0x6a426b894d0556)))) (q (q (q (w 0x1af42de821f025a 0x112422583f506b6 0x177437588b90366 0x3e42b886e90de6) (w 0x177422481b31036 0x1bac45c86f30b7a 0x295c05285710dd2 0x4b6274829a81f3)) (q (w 0x3e40d9c0c90f99 0x14c07f40f9814a 0x1bcc2ee80f9018e 0xc441a840f98ae2) (w 0x1f6210fc3370312 0x1f0c10f829b8b32 0x1dc442b89410b3e 0x3e40528a57096e))) (q (q (w 0x87c0648856843f 0x1e9207cc0f914ae 0x177431786f100c2 0x1ea437488890de6) (w 0x15c437588b90f72 0x3e405287a30192 0x222437985dd041a 0x3243dc87a90dd2)) (q (w 0x1bac45c80f90f46 0x216a052c0a50ae2 0x94c4c5421f91de 0x1616457885a86b7) (w 0x17b606f830911d1 0x17d63ec8a290f9d 0xe4c0e7892112ed 0xe444c84185830a))))))) (q (q (q (q (q (q (w 0x16d43e045f786da 0xb2c37045b58fe2 0x28a447787648e43 0x1cc42ad874a9037) (w 0x17b60c785ec8ab7 0x2642438c55b11d6 0x121606684850926 0x1b8246ac01913d1)) (q (w 0x2002294c52b0a52 0xd9c1ec48e9839e 0x9ae13585aa91d7 0x24860d182e90555) (w 0x846010836b0421 0x8c60d482310df1 0x111c37f86410e05 0xe9c1c987588c83))) (q (q (w 0x27e04f805e8e07 0x894117875983e2 0xe441bc422f86b2 0x1a4434a860b0c9e) (w 0x19a2327c3f5092e 0x1a461c883930c36 0x1934325839709a5 0x15fc370869106f2)) (q (w 0x1312269c3f50c9e 0x13161c886910c36 0x1f6a34aca290fcd 0x19b2497c7550622) (w 0x9aa241c4910906 0x146c278426b84de 0x17c0f6426f8a72 0x102c2d5826b048e)))) (q (q (q (w 0xe9c108424786b2 0xb9c2c342118726 0xf3421342e78aea 0x26e04d8274884f) (w 0x27c0f742758862 0x19a4304409f86b2 0x112c0d483f50bee 0xa4c29488d10892)) (q (w 0x79c1d846098726 0x72c2d543b19252 0xfd44bb494783d6 0xafa4a6c4490896) (w 0x109c570498b839e 0xb2c34749b1879a 0x13d24e9c4731383 0x69c46849e98b12))) (q (q (w 0x9a44a341a781a2 0xa4c15182e905be 0x27e60f38928928f 0x1a3c1f882d10761) (w 0x1a642228473092e 0x9240f743b1819e 0x15dc0cc81cb1252 0x111c1d3836707b2)) (q (w 0xe4414981a30762 0x8941d381f08763 0xb2c4e982f9088e 0x33c14983b10546) (w 0x15cc475844683e3 0x283437081f10906 0xe4431982930a52 0xe7c34c89b083e3))))) (q (q (q (q (w 0x9d603e827485f3 0x91a1c8c2510115 0x1d62112c2251392 0x7a404d43a786b2) (w 0x9242d5409b874e 0xfc62c287cc8763 0x7cc239c54b0f31 0x1b822bbc39f0dba)) (q (w 0x18ce15d858585a2 0x4ea3acc9e50fa5 0xa5c4e482bb059e 0x73c02f809904d6) (w 0xf341fc81f3068e 0xd64205844512ee 0x4ee0d285aa8133 0xb3e4048a290ffd))) (q (q (w 0xa5426287210549 0x1fda1a3c6910bee 0xc443ae43cd84de 0x27ca137c26f12fe) (w 0x1ffc18883530dbe 0x1b7e10d87650efe 0x1c863f3892f12fd 0x23ae2fa88af059d)) (q (w 0x1d3e3e7874f0ea5 0xa541cf86cf0461 0x11fc34a423186ea 0xd1e1ca83468d9f) (w 0x22e4125c24b0891 0x17da4bbc5710dd6 0x13b24d8c367072a 0x279629c89c98a36)))) (q (q (q (w 0x2f425c89b108c5 0x17ec14f87029403 0xe5423a83730dc2 0x20ac23189b1141a) (w 0x344444835913ca 0x1f9c42a8365017a 0x269443389b0853f 0xd644f287df08c6)) (q (w 0xa7c25987e706ca 0x2f444486cf088e 0x22e437986070fe2 0x25dc2b886e90dd6) (w 0x1a5c213429f94ae 0x26ec17586cd096a 0x248415584e50a6e 0x6a422486f91486))) (q (q (w 0x118c01b89ce8a6f 0x1af445c86408bf7 0x102c0e887e88c83 0x243432083711526) (w 0x1af40d489c30dd2 0xd643f285710dd6 0x19063f880bd01a2 0x1bac45c86bd0a6e)) (q (w 0x295c2b886f30b7a 0x1c8214fc29f06b2 0x92e12587f1019e 0x112c15384e50461) (w 0x1e1a118c1a90892 0x19041184537896e 0x92c44481a90bf6 0x295c3748607053e)))))) (q (q (q (q (q (w 0x16f437588b90d7a 0x8c61ac85710de6 0x19a2125c64f08c5 0x72c37084190a06) (w 0x664339860907b2 0x1c274894d073e 0x1bc417181330b5e 0x14a40d3890d0c5e)) (q (w 0xa945218ab30dd2 0x112422583f50526 0x23440d186eb1172 0x1e2b886f30b7a) (w 0x12d4326834708c5 0x290c1fa80070496 0x1bac45c84490896 0x1bcc2de81a71112))) (q (q (w 0x15c414986e90a52 0xc8c4fc83ae800f 0x1a3c209840f05f2 0x1b8423a86a5097a) (w 0x1d6c4a3898b07da 0x1bac45c86070c5e 0x1ba429486f10cca 0x102c27486f7019e)) (q (w 0xa4c5598007017a 0x1bcc2de81a706b2 0x73c0f9424b8ae2 0x118c1a3c2bf053f) (w 0x2f414984bb1402 0x140c129854a8c13 0x19a4320c1cf159e 0x11d457286e1141a)))) (q (q (q (w 0x14a448683d3079e 0x1a3a327c6dd0526 0x140c1f686e105a2 0x19a6149890d1252) (w 0xfb415189c10dc1 0xebc33481cf03ce 0x104c207841905f2 0x193c3528293097a)) (q (w 0x2f427486f7019e 0x222414985290c12 0x7c414f42f986b2 0xa4c4448463057e) (w 0x109c05e840b0dee 0x18bc12582f9088e 0x199437588b90c0e 0x1a6406786e90de2))) (q (q (w 0x69c52b80070dee 0xa4c55986f30b7a 0x7c61ac82310ae2 0x1b7a125c3cd0ffd) (w 0x9bc3bf871f066e 0x79404e886d0496 0xa8c49481a103ce 0x83c16582d10116)) (q (w 0xa4c1f686e10d1e 0xfe42cf83470c82 0x111c1b2836707de 0x12d42598a930fea) (w 0x1b742e381f1096e 0x2f437b83730816 0x295c1ac8007019e 0x1bac45c85cb0c5e))))) (q (q (q (q (w 0x1bcc2de81a7121a 0xa4c55986e90a52 0x9d2003c2310ae2 0x8bc03e83a703d2) (w 0x98c30a85c50862 0x6a40e5808b06b2 0xdac1b883730b8e 0xd6413185eb0306)) (q (w 0x6a411289348117 0x27433c808a813b 0x22e149852906d6 0x106c117807d0135) (w 0x2740e5808b081e 0xdac1b886090306 0x6a414985291112 0x17ac2e286f7019e))) (q (q (w 0xd6405e82630c2a 0x139423884968117 0x26c04584468137 0x1bdc34c80cf0352) (w 0x1fd424c408b86b2 0x251c04584b51526 0x2f437b84e90816 0x1c0d488d10546)) (q (w 0xa4c0d385291566 0x295c05283590462 0x16f4303862f0dd2 0x1af445c86f30b96) (w 0x118a003c5710dd6 0xe6c231408b89a6 0x2762cc87e48137 0x122c04541e5800e)))) (q (q (q (w 0x11242258a43054a 0x1bac45c89951112 0x14a437985bd034e 0x22e2b882930dd2) (w 0x27a0f3c1cf0a05 0x6640e589290492 0x171414981a300fa 0xa8a03ec35904c6)) (q (w 0x1b842ba807d0afe 0x166c0c181e707da 0x106c20c84bb0756 0x12442418413081e) (w 0x181c317848b088a 0x1bc4332890d0b96 0x14a437588b9132a 0x17ac20586f70dd2))) (q (q (w 0x2acc04580bd04c6 0x16f40d383590526 0x193a03ec5710de6 0x2f427488b90c5e) (w 0x1bdc37985bd034e 0x1ba41498ab30116 0x12f20c1c5710dd6 0x60c56f86a50b32)) (q (w 0x1bdc03e84470c12 0x295c05283590116 0x22e400388890c5e 0x1bcc2de81a70dd6) (w 0xa4c55986e90a52 0x24a203ec1e50ae2 0x16940e589350492 0x2f417282f109d2)))))))) (q (q (q (q (q (q (q (w 0x1f40d488d10546 0xa4c0d385291566 0x181c2de800703ca 0x15c437986e90c5e) (w 0x45c2d7400786b2 0x22e1ca846280fb 0x60008adf0c9a 0x26420c1c47f0b69)) (q (w 0x66625c84bb0002 0x68e3f389e50fbd 0x69e1ac821108c5 0x69c2fd81a113d1) (w 0x1f9c1b281a312fe 0x1f0434a83430176 0x181c36784470fe2 0x222437588b90de6))) (q (q (w 0x68e3f885710dd2 0x68a0d3c0bb0909 0x2b320d1c977000e 0x118c0e782990bee) (w 0x79625d89590eb6 0x1f60cc829900f9 0x7340e7886703c9 0x2224379862f12b2)) (q (w 0x112c1fa8a430dd2 0x15c437588b90892 0xdb40c2839a83cb 0x183c03e86550006) (w 0x7943ac80010cea 0x1bcc30384bb08c6 0x290c37886e91112 0x112422583f508fe)))) (q (q (q (w 0xe2b886eb1172 0x79c03eca2910b9 0x217a0f2c4130832 0x24340f28a2d1452) (w 0x740f641e58dd2 0x76518839f0046 0xfd423f8a4303c9 0x1bac45c84490896)) (q (w 0x216c1ac80030ae2 0x844d881f28007 0x11fc0d3881a83cb 0x1f4443381e5088e) (w 0x25644cb81cd039e 0x1bcc3178359064e 0x222423186eb1172 0x1ff20d3c5710dd2))) (q (q (w 0x12e40d387cd124a 0x69e00180b10976 0x216a0f4c1cf10d9 0xdc11641a7834e) (w 0x118a108c1cd03e3 0x17c41b981cd03e2 0x8962a281c283e3 0x1924117c1cf0735)) (q (w 0x17e43258211003a 0xf3c1eb8ae506f2 0x92e4d288528463 0x181c31783590462) (w 0x222437588b90de6 0x9be01085710dd2 0x15242b689db0b2d 0x9d60e781e70a02))))) (q (q (q (q (w 0x1c52b826f14d1 0x28b41b3839a84df 0x28c42318529039e 0x7c432c80050156) (w 0x9bc25e869d0d3e 0x18bc0038a5706b2 0x1ba444486f30c0e 0x222456f80210ae2)) (q (w 0x69c00185710dd2 0x9be52b80070346 0xb042b683250599 0x1acc03e81cf057e) (w 0x18bc20984bd0d3e 0x15c4374890d0de6 0x111c231847108fe 0x22240d386eb1172))) (q (q (w 0x68c13785710dd2 0x105203eca57000e 0xe644d28a310462 0x1f442d426f839e) (w 0x1f44492880080fb 0xd6413780b1053f 0xa7a137c0211112 0x2434258826f04ea)) (q (w 0x9be4448adf0162 0x88214fc21b10fd 0x86c04742218436 0xb2e10d832e811f) (w 0x2512166c21b1279 0x86c49542d18436 0xbe610d830085cb 0x25ca180c21b1239)))) (q (q (q (w 0x86c4b2432f8436 0xd1e10d89748687 0x247a1b6c21b1325 0x86c00643798436) (w 0xe9e10d88c8801b 0xa121e6c21b0f2d 0x86c00842858436 0x4e10d80128023)) (q (w 0x27ca1e7c21b141d 0x86c36443d78436 0x103e10d8a1087db 0x28ea16cc21b05b1) (w 0x86c55844158436 0x86e10d88ca8837 0x271413582230bc5 0x84443082970be6))) (q (q (w 0x7944d88ab30bf6 0x181c31781f10caa 0x8437488890de6 0x111c23f88ea83cb) (w 0x1bcc303862f04de 0x15c437486eb1172 0x68c001807d034e 0x78c52b80070af6)) (q (w 0x84614b86e0834f 0x118a137c2970c65 0x22241ac800703ca 0x15ec0d185710dd2) (w 0x295c0d384b3096a 0x62c1a141e583c6 0x1d1442f87831006 0x69c25b80f903ca)))))) (q (q (q (q (q (w 0x1b820f2c1e314ae 0x19ac31f834393be 0x1312222c6550cb6 0xe6c1b386910b0a) (w 0x118c29481cb088a 0x140558a31132e 0xd6400387d103ca 0x1ba444486f30c5e)) (q (w 0x12dc2bd81a30ae2 0x295c0d384b3096a 0x94c15d41e583c6 0x79c280854b0ada) (w 0xe4404f439b839e 0x5e41cd80990582 0xfbc1b383f900be 0x12dc2e585e507b2))) (q (q (w 0x295c0d384b3096a 0x171c00e86dd14be 0x98c2f7822d03e2 0x1ba4444890d0b82) (w 0x3e41ac862f1462 0x181c01081cf000e 0x15ec0d185710de6 0x6140f3405f83c6)) (q (w 0x170402f83d10a4e 0xd640f281cf1462 0x222437986070c5e 0x68c2b886e9121a) (w 0x76a02fc1e30af6 0x6162bd89f11452 0x76e51888d501a5 0x6160e781850fa1)))) (q (q (q (w 0x1d6430585d103b6 0x111c23f848d0912 0x3e41ac800700be 0x1bcc303862f0962) (w 0x68c2b886eb1172 0x12cc25a84b70af6 0x17e0f18a57034e 0x43fa81850039)) (q (w 0x11fc24684890eb2 0x1c02f84490896 0x181c31784b106b2 0x222437588b90de6) (w 0x15ec0d185710dd2 0x69c25984b5096e 0x69c2cf81e314ae 0x2ac1a1899680bf))) (q (q (w 0x8400e839f0396 0x62c1f641858c7e 0x1d2c4048787034f 0x3e400385990fb2) (w 0x78c52b84b700be 0x4c409a815483b7 0x5560ed87e48263 0xd6423184131459)) (q (w 0x1f4c493858683cb 0x1bac38085250a56 0xd0e0ed8852845b 0x1da2108c5750421) (w 0x7aa1c8c4950a8e 0x1cfa1e8c1a104ce 0x63c3b14445915a 0x79c20c839a8907))))) (q (q (q (q (w 0xe4c11884bc8737 0x1a740ed839b0826 0x111c52b81f10da6 0x181c46a8a5f092a) (w 0x78c00380f906b2 0x1ba4444890d0b82 0x18bc1a181cf1462 0x1bac45c81550de6)) (q (w 0x26404f41f18ae2 0xfbc1fc815102a6 0x66416089a508c6 0x297c2e585e514ae) (w 0x3e41ac860711aa 0x22242e081e3000e 0x18bc0e78a310dd2 0x111c0f885710de6))) (q (q (w 0x170446a8a5f092a 0x1c0aa81cf1462 0xd0c0f180f906b2 0x22e437986070c5e) (w 0x15c437488890dd6 0x200c1c8822c8133 0x15c404c87450fa6 0x2c40f1800701f2)) (q (w 0x26602f81db10b6 0x1ba4444880303c9 0x122c2488a571486 0x15c437588b90892) (w 0x54e02f88090132 0x12ec1ec88e90039 0x1244000862f02a6 0x200c02f88090892)))) (q (q (q (w 0x1bac45c8a430896 0x181c37488890132 0x295c3ed85710de6 0x120c1f6400186b2) (w 0x22e44b180010b32 0x1cfc04c85710dd6 0x54e2cc81e301f2 0x1f320aac00d0de9)) (q (w 0x78c003859902a6 0x6664ea835082a7 0x62c19b8449091a 0x12dc37587871172) (w 0x1f643a580030ae2 0x1c52b81530346 0x26402f81e301f2 0xe2cd80018002))) (q (q (w 0x78c00189f500f9 0x602f8001067a 0x4c4231824910c1 0x195c205808703a2) (w 0xe3368a2d0b9e 0x1d8a02fc89d05ed 0x1cfc3e687fd0bda 0xac16c814680fb)) (q (w 0x63c06f8309055e 0xb1c2c3402b89aa 0x18fc0c2832d09ae 0x2b3416484b908ea) (w 0x28c44cb81cb039e 0x18bc3748359000a 0x1e6c38086f30c0e 0x22e4223893f0892))))))) (q (q (q (q (q (w 0x404e8a910dd6 0x7ba043ca570826 0xa5c16081a50762 0x2acc0e685fb006e) (w 0x21c0698a5f0ba6 0x1124223837508c6 0x78c07c8359000e 0x22e437986070c5e)) (q (w 0x2a4437488890dd6 0x28b2043c001013a 0x1f204cc5cf0652 0x1c26a848b08fe) (w 0x404381e301f2 0x16ac0e5895e80fb 0x14d41088087848e 0x1bcc30386e909ae))) (q (q (w 0x34e1ac840b1522 0x2a443798607010d 0x161a043c3590816 0x1384043856905ea) (w 0x181c2fd80d305ce 0x1bac38086bd0de6 0x21e54886e91112 0x27141608251013d)) (q (w 0x4d409b84310396 0x18bc33684750b0e 0x137437985cb0c0e 0x1e6c54986770e02) (w 0xd6420585ab14ae 0x69437484d90422 0x258c05d80cd010e 0x1bac45c893f088e)))) (q (q (q (w 0x3e403e84951522 0x2b7c04e800103c6 0x2a44374888914ae 0x12e4309409f8002) (w 0x7bc2cc89c50006 0x15ac20980370b0e 0x2acc0e684630582 0x136426e8211013e)) (q (w 0x2ec0668087034a 0x12544b1893f088e 0x3e41ac8a5700fa 0x17a4303862f03c6) (w 0x1e6c38088b90de6 0x1ba448688890dd6 0xe000809d1522 0x258c2c380b11095))) (q (q (w 0x6840158769092a 0x1d143e988031386 0x3e400185250a56 0x1af445c81e3000e) (w 0x454886eb0e02 0x24943e040038b36 0x112405887db0fe2 0x1c2b886eb1172)) (q (w 0x26a015c00303c6 0x169203ec0050f1a 0xb040d288610492 0x17ec0e88463052e) (w 0x1f42058ab3039a 0x12cc549861b0cae 0x1bcc303862f096a 0x2a44374890d1112))))) (q (q (q (q (w 0x11140cc87d080fb 0x104c56684b90ffa 0x2ec23181cf0642 0xd640028a31132e) (w 0x9bc10982c0800b 0x24342688799039e 0x11141d3886c810f 0x78c04387fd0fa2)) (q (w 0x1bcc31786e909aa 0x12e4336409b9522 0xd6431c809b0976 0x18dc04d409d86e2) (w 0x92404c85b10972 0xb040d2841310c2 0x17ec0e88463052e 0x195c2058ab3039a))) (q (q (w 0x144868607013a 0xdc41ac837500fa 0x22e4224893f088e 0x18bc37488890dd6) (w 0xac0008a910de6 0x3e452b80070006 0xfc43fe400583c6 0xc0c180048057)) (q (w 0x27c203ec1e3000e 0x18fc04387d110e2 0x12dc25a848d0fea 0x135407c8359000e) (w 0x295c002847f0006 0x1bcc31786e903c6 0xac000807d1522 0x1c001800508fe)))) (q (q (q (w 0x2ab43c6400583c6 0x134450481d107f6 0x22e4379862f06b2 0x1ba448686eb0d7a) (w 0x1203ec0011522 0x4c36c40058b3e 0x143f24087801a 0x26e00986d08133)) (q (w 0xe002800310b5 0x1404c807d10a5 0x7445188a5e813b 0x27e4298359039e) (w 0x9140e8857704e9 0x163c069c37910a6 0x34c2c640df86b2 0x2ec06f84a9080e))) (q (w 0xf4c237809f025e 0x1c22187cd013a 0x295c25880f906b2 0x1ba448686f30c5e) (w 0x11240018099000a 0x22e42238375127e 0x40f185710dd6 0x7))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4464580495180378578985),(1,36573917221511103580381225),(2,36573917221513852359450665),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(14,67963069564372893894241612690201296902),(19,1044931881915957381),(20,972885831676248197),(21,990860094185406516),(47,59157055311385567436227850441782099996),(48,321047155025504792637797505635759971279747843262455828),(49,62871559003799854343397511),(60,3166850113202627131669033295454382120826470417),(62,299612925378806657869221912617),(65,1067447680156934276),(67,981897982155735094),(69,188022327418887),(70,4706034071859284608583636526178440),(71,4422080338314117699579800034803847),(74,959372835650085017),(76,36573917221508354666840105),(77,76170370343991457789018236),(82,6198651001501764984857),(86,1950086128187113491),(87,711654512695975969),(95,14942159953224739758086),(107,1031441426146336915),(116,846776247090651269),(122,10604437637),(133,981897982155816976),(144,120960977199261),(150,163425616602537183589726994436),(157,119687567306487366009823269),(165,66497856896837421320347788),(170,65894058146388948185825332),(176,1062963874222170272),(182,188022595969055),(205,169880721203220),(206,1697890048424689700),(207,7822180683561074606228),(211,106115020087449),(216,122610379243678),(217,810700715189280789),(232,108203325431501441642864647),(235,10846928735012546469894),(236,10847144907794660253702),(243,108202919607636518030991401),(244,1134975279509610535),(249,252563344724350999821138575364),(250,1349339381516710144382157631800861005954932761),(251,1261043631872221192),(252,2150128559605231334346751075393563),(253,484579372508127609298420768501293839138852),(260,139104126533686),(262,56831393532348857358355310152226381844),(264,1860055372157902903),(266,1806001728584532012),(269,106115355779241),(270,1135011022027219100),(271,990891434360930400),(272,12483674284),(274,76473302878739515617616004),(279,807160482324201356930176049158),(285,13826056326),(288,1067459227310989472),(293,188022931513417),(299,1044931332160127112),(305,1751936540138848260),(308,14905446628855839596585),(309,14610298719827592028177),(311,15238406774648604123174),(322,106115355779217),(333,1135006070264832052),(335,12953575596),(357,106115691282591),(358,106114684543133),(359,990897479460094016),(360,9298230997419579277484),(370,139100905914525),(380,103915996954781),(384,106115557138606),(393,2531609),(394,16980025517),(399,118761550553109),(407,106115557081245),(409,13208364209916567396422),(416,6936790989775047549029),(419,106115489857695),(428,67),(429,108202698242202933907546150),(431,8701851945351879022627333664309267),(432,108311694327940),(433,109411205955716),(438,139101174472878),(441,1769950938648330244),(443,11953868506667541897220),(444,139100905971886),(445,8560262144832491298952),(452,1067469673342738564),(453,1026932878649892996),(454,1026937276964839556),(463,1842008532686258180),(464,1135037413527748780),(470,2109625644956638050465994297081897),(484,8560262138234951237713),(486,9334921800489391857809),(487,139100704645294),(488,10921269719486788083750),(491,12953534641),(492,15053020595190753755202),(494,112709740839044),(496,1531332181376016404),(497,113809252466820),(499,238045945298952),(500,120406322233476),(501,13208337187768711503919),(502,12953493664),(509,107606942200102012205047885),(510,574473094970082794893887996036),(512,130857454641328),(514,1531292599292960788),(517,1787965337157812228),(519,139101174489269),(522,122058743996573),(525,139102986428590),(528,129757943029936),(530,8818588621107931717828),(531,12839492374438441771036),(537,262470492148165809933201719312),(538,31058303734153268455932658215818346623107611017220),(546,869283245211238424),(550,267426484283635801780595769380),(558,990909029500002437),(564,1607840598483181641),(569,906280311418238056168472035369),(571,15385134048311526514714),(577,869283249036984348),(597,138553297895580),(599,103366241001625),(612,1261061228353232904),(628,1823994134176776196),(637,810694665794953237),(638,108202919607636520111628361),(651,1139514621720789020),(660,27716837426),(662,227056064061513),(663,267426484283635819374929559620),(667,9297870650066969813079),(677,201218077605934),(685,869278299288141848),(695,237502699683890),(700,1819522427433730106),(702,4464580473187864035364),(712,8276064949556856468028621834534978),(722,1819512527466643500),(723,1531277205324406804),(724,1842030525603495980),(725,1783483730447679532),(726,886396201694677381888801579044),(727,1932071729677631507),(729,99135754491495030840434705),(731,3514711),(732,3800452665382795665449),(733,3514653),(734,3547445),(735,227052842532902),(736,188023401275399),(737,1134999473195065384),(740,3318031),(742,886396201694690895436865437737),(748,31433842382079912250122248),(749,3514649),(750,3547417),(752,3350811),(754,3547421),(755,3514655),(756,3547423),(762,990890882390327348),(768,2531625),(769,3481897),(770,8412674674845252124825),(771,3547433),(774,119996218156275477900427289),(775,14499618272979467206722),(776,25390246441303524251942918),(777,32038895686789422668677150),(780,14794766178158820032578),(781,14942340130748496445506),(783,851279296895164548),(786,6287809451552621436589773842071556),(787,272378244514577812723161440294),(791,3547447),(794,3187007),(797,421967749342159459622661963987299036446724),(803,3547457),(809,869283249305419806),(811,3252551),(815,11474329710398745780265),(816,3449161),(817,3481929),(818,3514697),(822,14610298737421724516418),(823,1139531116745236680),(824,229256362475570),(825,1801508028924248122),(826,2515281263158786803703400460992540),(830,12581143384562709635110),(832,3514709),(834,2810197),(837,31435871731111197359398950),(845,3187055),(848,3318111),(849,756685010740740136),(854,3514721),(855,1769982831532654650),(858,1026940575633997924),(859,900800198816596040),(860,864771401797632064),(862,3416421),(863,3481957),(865,16980082781),(866,207264250781766),(867,3481959),(869,7261835529744121302002566739337252),(872,1134987379439861884),(874,1652857348336697348),(875,80273342496854),(876,80273342496822),(880,227057339220018),(881,80273342496870),(882,981897982155882520),(883,80273342496864),(886,2892105),(887,13909340484167639949353),(891,15089819494550180372486),(893,11474167581912007573536),(894,2398324456702026702877),(895,107598382910851808959569961),(896,3416445),(898,12581165904211053658180),(904,262463237744553761983627837444),(905,1031445275242733716),(907,1026920232118288521),(909,8412530502476195242009),(913,9298059812248247607377),(918,127557242003632),(923,119860593524856),(931,7121298999746992775313),(935,9334921794987873435676),(941,1396151622304153631),(957,105561505857633),(964,169878237888550),(965,130881457479341632779640870),(967,106115489849489),(968,188570405363762),(969,544994935452770340),(970,86441664383096057816621070),(972,13208364209366676987945),(973,1878069770868924493),(974,574473094970082794893888102536),(975,125352446599209),(976,7416248718502241697832),(981,125906229469332),(989,99135754595085519656919108),(994,139104127516845),(1002,4706083583113257583045430704406660),(1006,4464580473187864035348),(1014,860254056261017653),(1018,123314344747336099095494722),(1026,1576312652513779742),(1029,2150158272886700134584118252052486),(1030,1044961020786090148),(1031,1639378441399214124),(1032,117110136447109),(1034,881479806750249127858513158242),(1035,1031423831812808851),(1036,279256165937225748),(1037,1139531664151314460),(1038,2398346975800010727444),(1039,32038895686787773401235486),(1041,80273342496888),(1043,106114684674208),(1049,8707908163810620702888),(1067,36573843403011260483313684),(1076,1860043277261791305),(1082,17614096554156082120668585983862038572),(1084,1540287703718486089),(1085,1540287703919812687),(1086,1139532216054775836),(1088,3579060201952221798408),(1089,1540284404713701407),(1090,11363577188362450542617),(1091,13208332683068834390054),(1092,3383639),(1093,2810185),(1094,108210298305266001851637798),(1095,3383607),(1096,3136225745947647541273),(1097,1139536062668251304),(1098,391851652635893780),(1099,18858360919),(1100,423386195876323336),(1101,170428463505461),(1103,11363464594523139842073),(1104,1067452076055625780),(1105,1067469668241670228),(1106,977347095474798616),(1107,8006697660041149349940),(1108,990910679572979865),(1109,855780697969049742),(1110,869283249036984350),(1111,139102986444981),(1112,977365238222061640),(1113,3837386691975114702886),(1114,11363649245956354228265),(1115,2287643992259098345492),(1116,3416405),(1117,12581116359116990316576),(1118,15200554017583746646048),(1119,8597047484457519939624),(1120,8006751703236677795904),(1121,1062975419631304873),(1122,1026887242541228128),(1123,7121168378863580069916),(1126,106115489931424),(1127,106115489980583),(1128,1387138925356941332),(1129,689132664657707060),(1131,139104261513405),(1132,1139540463667650736),(1133,117110606307475),(1134,106115624304809),(1135,846776247359185044),(1136,129757942775983),(1137,1139538264442929327),(1138,106114684543129),(1139,16980344893),(1142,229253879201812),(1143,139102986346653),(1144,1139529467276009620),(1145,544992733207871526),(1146,3416373),(1147,139101979771037),(1148,2793781),(1149,3136252766445698842644),(1150,3136252767545411797012),(1151,4464575992129231691817),(1152,31435797993682745161973780),(1153,139102516584605),(1154,1044941227764777096),(1155,725165861937872960),(1156,109962438058089),(1157,22885113960),(1158,3383655),(1159,1139541563179573424),(1160,8560158544446727987336),(1161,106115624149152),(1162,119860593524832),(1163,905329639316308104),(1164,1139516820409262233),(1165,1044961021927170212),(1169,1387141674270367780),(1170,139101174407316),(1172,1396149973036736550),(1174,1950115267191676969),(1175,1139514613868970012),(1176,28412966809700322802835487),(1177,103366241001619),(1179,1531277205324603421),(1180,423386197420032038),(1181,3468379737511575330854),(1183,1531279404817883209),(1184,810733700538114069),(1185,869299194304913565),(1188,11363577185613537116185),(1189,1652879341253935148),(1191,3394583733124747919368),(1192,391851654179602470),(1193,187468880224276),(1194,414377897109954580),(1195,7121298999746992791697),(1196,1396151622304055327),(1197,170427993727014),(1198,1044961021926867077),(1200,10330320812410021150725),(1201,1531292598487195668),(1203,217710752022574),(1204,11363649242107861958661),(1205,62870636662092569238446216),(1206,1139541563179376841),(1207,423388948346871828),(1208,869298644079460476),(1212,12654934849062871531528),(1213,103366240837765),(1214,1535760461839237140),(1215,16980418748),(1216,255046176864326375480163336233),(1217,103366241058837),(1218,972894630655205529),(1219,869298093987987615),(1220,125906229297285),(1222,139102919237789),(1223,869296994543140880),(1224,262470492037476332790507159556),(1226,1531292598487392285),(1227,170428463505427),(1228,15385134052158273372197),(1229,106115690315806),(1230,1261054627055607827),(1231,108202698242201285109932073),(1232,65289669037080275546341511),(1233,1139527817539059832),(1234,188023401275465),(1235,981897982156210240),(1236,257522057164172478927826354196),(1237,1396146124410396679),(1238,1261030437799796743),(1239,869298093987987519),(1240,2150158273491421285300415744196626),(1241,186923151433795),(1242,16980082861),(1243,139104127295679),(1244,869298093987979421),(1246,99135754568063921825587268),(1247,7121298999745381203992),(1251,423386195876323348),(1252,129757741654212),(1253,13909340484717529980966),(1254,4464598511778850947140),(1256,7121258459652959666300),(1257,1837536825943236669),(1258,869298644079050780),(1259,1697874653382606856),(1260,544992731664162824),(1262,139101174489276),(1264,13134568226422474448964),(1265,139104060186805),(1266,139103590490308),(1267,107599010100150317097787465),(1268,9335083947120890716324),(1269,2398346974700297756697),(1270,76170185763930494244798588),(1271,257506036793989633953746812936),(1274,138551350992993),(1275,19932323944),(1277,1139532215585316984),(1278,7822122094977765023765),(1279,24093073512),(1281,119860593524822),(1282,31133566412661804285370376),(1283,869299194304913553),(1285,119860794826872),(1289,15385071003414905503812),(1290,106115489857681),(1291,972894630655205523),(1292,16980287693),(1293,1067478469435760772),(1295,8560081976655523119113),(1296,11437445232199360462895),(1297,3468379734761185419284),(1298,215511728767022),(1299,12544240884268098854917),(1300,16980418780),(1301,1044961021591658672),(1302,262472306053458110236139733022),(1304,170427993604115),(1305,127558718234797),(1306,3468402264857574285341),(1307,130857722839121),(1308,139102516682909),(1310,106115624304815),(1311,1031445275444158665),(1314,1387141674270367764),(1315,120960776315013),(1316,1261037034802487321),(1317,1261061226339966996),(1318,50583374045251),(1319,1535760461839351828),(1320,14899724463),(1321,1261054628464951321),(1322,20871848040),(1323,66527433572439),(1324,1031427680908943508),(1326,11363577191111095369757),(1328,23958855784),(1329,139102986444957),(1330,1139516819939500185),(1331,106114214781081),(1332,66527433515078),(1333,1031443076219478164),(1334,13893091487),(1335,544991086088101958),(1336,139103590424749),(1337,1531279404348022804),(1338,103366643671197),(1340,238048428613685),(1341,25300811863),(1342,14899863742),(1343,106114684551231),(1344,8560081976655523029127),(1345,1139529467276009625),(1347,206716306792489),(1348,8449478080004202143892),(1349,1062977069368484009),(1350,25300754502),(1352,206716307021865),(1353,119687567288493311217205314),(1354,3136252770294190981140),(1355,14027448510),(1356,139103590326429),(1357,544991086557978665),(1358,11363464595622852796441),(1359,1062977069301235887),(1360,1071986467579347120),(1361,1031430430090764457),(1362,1261061224729354257),(1363,76472675522755589497364501),(1364,1071986467176579241),(1367,27716730967),(1369,1697904891965882375),(1370,20871626839),(1371,423386197889835061),(1372,544992731664162836),(1373,31133418915280303409061913),(1374,117110606307481),(1375,108203325431501441642840071),(1376,15973466207),(1377,544992735691186196),(1378,1400648624526098452),(1379,544992733677674549),(1380,1135013221117460604),(1381,12751593567),(1382,2150187984958800258232302042628102),(1383,11437445230550093045801),(1384,1396172513494884393),(1386,17613609726801645310645872814238875652),(1387,188022326894599),(1388,15089756444154457636868),(1391,188022864404559),(1393,123625283092460845251313668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755598,get4 s2755598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3400980110dc5 0x1f40028852800f 0x295c04c800308e2 0x219c3cc87ea8007) (w 0x42b886e9121a 0x1cba000c0030a4e 0x1d2a001c001014a 0x2b8c1ec40058b32)) (q (w 0x26cc05b837100fb 0x2665138449088e 0xc0204ec5990f0d 0x165c4df809f8a9e) (w 0x29639a872b066e 0xdc456680370991 0x24fc223809908c6 0x1ba42ee88b91112))) (q (q (w 0x2942b886f30dd6 0x425a84b306b2 0x27fc19940a58962 0xdc451684130832) (w 0x168a069c4471366 0x28b41b884df0a66 0x1a84385846306ba 0xcca06fc4d1097a)) (q (w 0x1afc06f84130832 0x19ec33f8889121a 0x75a069c7e901a6 0x13a409685fd041e) (w 0x134419984ff0732 0x93c55f812c81bf 0x1b7406f854b041e 0x289c22480ab15c6)))) (q (q (q (w 0x1ba445c8671121a 0x222426880010dd6 0x1fa414e85710dd2 0x34c1e983d508ea) (w 0x86a055c0a50e66 0xcdc1aa835105f6 0x34e39a872b088a 0x18942d282b906b5)) (q (w 0x18c402f85870a6a 0x19c413184e9052e 0x1af41ac84d10732 0xc84489405f8e02) (w 0xec08082c102ba 0x216c02f843515ae 0x17743178359053a 0x118c513890d0de6))) (q (q (w 0x2dc06186e91112 0x22e422383710892 0x11d43fe85710dd6 0x118c1b88413145a) (w 0x1ba445c8889088e 0xd6406985710dd6 0x29600180a50156 0x222449f809903e9)) (q (w 0x15c437586e91172 0x1cfc3f280ab949a 0x29425c84bb096e 0x215c064829a814b) (w 0x1dc2069c0a5000a 0x32406fc941082a 0x1f4207cc7331586 0x1f64516847500be))))) (q (q (q (q (w 0x30c05b83710826 0x112422384630192 0x22e4444890d144e 0x1bcc37586e90c5e) (w 0x3e41ac873f0ae2 0x17e06980a50962 0x1f0c39a80c91585 0x1e6c405844881a7)) (q (w 0x15c455986eb1172 0x1d2c39887330526 0x13ec56140f986b2 0x12ec25c80f90156) (w 0x17e05280d300be 0x4052c1a70edd 0x4b6533878681f3 0x3e602f80f90b32))) (q (q (w 0x3e407b844507d9 0x10543a840f980be 0x4c63b787a3019e 0x1efa09ac2931565) (w 0x17c0008599025a 0xa34472877c825b 0x3e425880010262 0x3e6561805f025a)) (q (w 0x3e4096c9f50ff9 0x4c609a86f681f3 0x78209bc0010f65 0x244448b82d10a9e) (w 0xe7c03985210066 0x1e6c49f83d91056 0xa341ac84d51172 0x27e04f834e82a7)))) (q (q (q (w 0x1484488829f05a2 0x20aa0c1c28d00e6 0x1a1c0c2c1830496 0x120c06680bb02a6) (w 0x216c1f6813709aa 0xd5c183829e82a7 0xa7c1a8419986aa 0x66413b82810602)) (q (w 0x19ec44481848333 0x135409b81530892 0x1bdc09a87a482a7 0x22e43cd844907b2) (w 0x1efc3d185710dd6 0x26520c2c3590002 0x12dc3e684831216 0xd5c186829e8347))) (q (q (w 0x1d8c0d3c28d06aa 0x1f3456180cf039b 0x76e34289a483af 0x216c25b81a303ad) (w 0x12ec25c8153030a 0x1ff402f80f9096e 0x13ca02fc0f9096e 0x275207cc1bb0a3a)) (q (w 0x21943a58a590186 0x54e00180b10b32 0x54c2cc88570e95 0x2a243b1415380be) (w 0x2c439f80c310a2 0x2b0c0a9805f0006 0x26e42a7832e82a7 0x61619b828d0b2e)))))) (q (q (q (q (q (w 0x68e39580cf0e52 0x1dc20ebc0030e62 0x75c4a080c9030a 0x75e00184b1096e) (w 0x5520f2c1530e7e 0x7920aac0130022 0x2b0c0a981d70366 0x4dc25b80a482a7)) (q (w 0x156427640a58002 0x153c19789870aae 0x1eca0ebc3370b2e 0x12c40eb876f096e) (w 0x33c3a8818f06ca 0x111c05281d78f46 0x15c437588b90892 0x54c02f80010f6a))) (q (q (w 0x27625b809c814b 0x2720f2c7ab10a1 0xa340f2809d91ca 0x33c24141f18162) (w 0x1940f041f58f9a 0x6dc107c20703fe 0xa343e7851d053e 0x14741074213866a)) (q (w 0xcbc14f8765036e 0x84c0678335051a 0x2740fa835706aa 0x54c05281f1051a) (w 0x6dc406405f80be 0x17c561409d8a3a 0x24bc4a1405f825a 0x2963aa899b0ee6)))) (q (q (q (w 0x222404c89250fa1 0x15c437586e91172 0x2662bd855b0162 0x1bac37b88b90b21) (w 0x1ccc096c571026a 0x2b0c1ac80990192 0x26602f84b50966 0x37e058892501bd)) (q (w 0x37c25d84b90155 0x15ec258855b0fca 0x37e064873e8157 0x17c04c8ac30156) (w 0xb2c10d834c8133 0x15ec0d1855a8157 0x54e25b84b10006 0x29643bf84150ec9))) (q (q (w 0x30c064874f0616 0xc25880b102a6 0x17c04c8ac3096e 0xc2c52c885082a7) (w 0x2b0c058873f0366 0x264001805f02a6 0x1bdc49287a28007 0xccc1b8839907b2)) (q (w 0x24342a484470f6e 0x1bac37485971172 0x43b78571066e 0x12d425b83590962) (w 0x86a04cc0b10966 0x62c47288cd05fe 0x2920d1c77102a7 0x24940d180cf025a))))) (q (q (q (q (w 0xc1ac80b10132 0x12cc25a84b700be 0xc2c20788dc8133 0x26604c8ac2814b) (w 0x4b600680130d45 0xbfc14f821b06a9 0x7d40f8c8cd061e 0x4dc56180b1124a)) (q (w 0x17c0018099026f 0x2c449281d68133 0x1bac45c8449088e 0x75e00087b50ae2) (w 0x7d60f8818b118d 0x68c0fa890b126d 0xc25b81d7014a 0x17c09b809900be))) (q (q (w 0x145c15940038006 0x34c39a80b10186 0xc3fe873510ae 0xcec528409980be) (w 0xacc09bc37901a7 0x7240de82028347 0x3c407982bf0d72 0x22fc3fb8073021a)) (q (w 0xf641b883670ffe 0x18bc45c86f7088e 0xa4c37986eb026a 0x1d5c0c387db0ae2) (w 0x2c40d187c3019e 0x43600087a70fe6 0x2b0a0c3c4d109c1 0x12d42598775021a)))) (q (q (q (w 0xc02f84b1096e 0xe00187fd0132 0xa02fcad7073d 0x2b6423140998b3e) (w 0xf641938959132e 0x4404d410d945a 0x166c42d409b801a 0x7620dec0990006)) (q (w 0xaf415f832509f2 0x76619c822083af 0x1cfa0fac5970676 0x2b8c3b341b38366) (w 0x12ec25c810c841f 0x10641998852845b 0x15c4374890d0826 0x91e0d1877c8463))) (q (q (w 0x8c408684b90162 0x1bcc374862f1112 0xc25887e50ae2 0xdd404c8359037a) (w 0x138a086cac306e2 0x242c223423189a2 0xcec2cb410d821a 0x1eb44d287b68493)) (q (w 0xd940f287b513ca 0x222422484470162 0x15c437586e91172 0x6f40008099021a) (w 0x1f3c0648740821b 0x79604c87e4837b 0x11d433881d708c5 0x43ad8adf145a))))))) (q (q (q (q (q (q (w 0x1a9440286e91112 0x4d427485fd0262 0x2f41ac84470042 0x1d6c37588b90892) (w 0x1bcc31781e50526 0x1f3404c80030ae2 0x165a001c099021a 0xb942c740218a92)) (q (w 0x43609b858e8133 0x29a20ebc4c70005 0x92e51681e58826 0xc248835908e2) (w 0x2674063805e84a3 0x83202fc0fd0202 0x102c063806180c2 0x5444cb82c10076))) (q (q (w 0x177445c888900be 0x1bac37486f10c5e 0x453485710de6 0x19b43f2873f00bf) (w 0x12441ac84bb07b2 0x946128800308e2 0x11fc477426390b6 0x2dc10742758006)) (q (w 0x22e4444844b018e 0x1bac37483f50d4a 0x104c2b88675097a 0xc238873f14d2) (w 0x124c125420f8af6 0x11c413a820f0497 0x75c13183590006 0x15b41fd881a841f)))) (q (q (q (w 0x1af42258aa70eb6 0x1bcc375862f1172 0x1cfc33a83f50ae2 0x22bc2bd81d708e2) (w 0x9d625d800308fe 0x3343a083750895 0x22e4444822d1452 0x1bcc37586e90c5e)) (q (w 0xf6402f87350ae2 0x1f9413a84930cda 0x98c457820f0976 0x75c001847108fe) (w 0x75c3f2405f86b2 0x216c4778762841f 0x11c423f8a2d0922 0x7940eb83590006))) (q (q (w 0x75c00184710496 0x166c10f41e586b2 0x1ff210fc47f120e 0x216c0e6824b8b36) (w 0x11fc3b1821f11de 0x80a0e6c0010f66 0x214403981bb0a3e 0x112c4d883751056)) (q (w 0x265c23181c9019a 0x22e44448959045a 0x1bcc37586e90c5e 0x124c01583270ae2) (w 0x1ecc3f281cd092a 0xc238847f0002 0x79402f835903ae 0xac0eb87cc8057))))) (q (q (q (q (w 0x17e04880a08057 0x736001848b04a1 0x1eca0f2c59b120d 0x7340f28001034e) (w 0xc24584950ec6 0x69e001848b0496 0x73613c82830441 0x265a0f2c5210402)) (q (w 0x112c011840b06be 0x4d41498131054e 0x1bcc2de862f0de2 0x4c62f086eb1172) (w 0x22e444480610fc9 0x1ba4378862f0bba 0x6cc2b886f30dd6 0x40eb88130e7e))) (q (q (w 0x112a0d9c02b053a 0x12f41fa86a50dee 0x1a4a101c471145a 0x80c21386990262) (w 0x1bac45c813508e2 0x1ff448381f08263 0xd643b181310eb6 0x1bcc317829310b6)) (q (w 0x102c25d866c8263 0x4cc0f885af115a 0xa9422587fd0046 0x33c2498a5d11a2) (w 0x1bc42de88b90262 0x4d414986f30dd6 0x1ecc42d820f0ae2 0x69c0d9835903ae)))) (q (q (q (w 0xac00184710002 0x8e0af8ab88007 0x295a015c55b0e69 0x14841e340038006) (w 0x4ce2cc87f08263 0xde209ac49f134d 0x25b42c6856704b6 0x269a0d3c53f087a)) (q (w 0x158a0d9c4bf0982 0xc0c1bc81cd0a9e 0x14fc2c5858d07fe 0x774049804683af) (w 0x4c0088014808f 0x6842704015801a 0xde42c74093855e 0x80e2b9847683bb))) (q (q (w 0x83e25f84c11229 0x87e3be824703ae 0x8b617481ad0545 0x21a096c0110259) (w 0x47c05540878022 0x20208fc1490157 0x51c1a684090516 0x20605582cb023e)) (q (w 0x2a8c28f821b040d 0x14742b040ab8376 0x22e426883fa823f 0x29943ae41478d7a) (w 0x21520a4c7f7106e 0x2152123c0030b32 0x200a128c0030b3e 0x91c4398251014a)))))) (q (q (q (q (q (w 0xc3e980010f72 0x15c429486e88003 0xc00087eb0526 0x1dac06187488003) (w 0x3c407988228007 0x3a446f808081e3 0x29d411040818612 0x91e145872481e7)) (q (w 0x95a128c4b708c1 0x254c4b142578a42 0xa3404f859684b7 0x98e2a88562813f) (w 0x9d61bc858904f2 0x1dac001817312a9 0x19441142818e92 0xb2625f8736855f))) (q (q (w 0x11fc24688ef0ed5 0x76e0ed893e8597 0x83216cc03d1045 0x18b445c85db0b6e) (w 0x147427742e78c52 0x123414042f58a72 0x21ec03e42818ed6 0x1ac03286d080fb)) (q (w 0xd0e17c84ae85ef 0x7ca1a6c40b1525 0x18a415e435b8076 0xd9e1f3868c86bf) (w 0x13cc277802f0711 0xe640ea868a805f 0x1f6444807c8713 0x1cda1c8c705088d)))) (q (q (q (w 0xe544bc439b8242 0x43f7408b8116 0xec62c08a12874f 0xbd21e9c00110b1) (w 0x76c43543d58376 0xfbe1ea886287cf 0x201a014c0f50051 0x60c41a40f5814a)) (q (w 0x133c1b2842f01f2 0x222445c86a7088e 0x1c9425b84610d0e 0x5740c581930f0a) (w 0xf9c43141838332 0x2a2400143f18002 0x81c024894f0162 0x1d2414681bb0a3a))) (q (q (w 0x25bc0da898287eb 0x1e141a784b7053e 0xfe60cc81890612 0x27c1fdc911053d) (w 0x25bc4a784b10092 0x20d429083f90006 0x60c3a483f507e2 0x201c0cc828d02ba)) (q (w 0x42bd859d0916 0x66626082c88307 0x1592164c00107cd 0xd0c505854f04f2) (w 0x165a1a1c521131a 0x7342a7820504ba 0xfc6159830306f2 0x10cc1ec8085073d))))) (q (q (q (q (w 0x133c08d841106e2 0x1a9c0ab8159088e 0x222419385e91172 0x11843c2868d0d0e) (w 0x3341f884b10332 0x75c1ac80b10176 0x20d429080730596 0xce40ad408582f6)) (q (w 0x1e740238109079e 0x208c254838f08f6 0x354086846301e2 0xfc43c2888901c6) (w 0x112425884b70cf6 0x75c221808512de 0x148403988630596 0x732023c76b106a))) (q (q (w 0xd0c02340858672 0x218c16488350687 0x60c43b82cb07aa 0xb2600083a707a6) (w 0xc5c1cfc0b10565 0x1d240c0828112aa 0x60c43b82cb0592 0xf2a164c00107a6)) (q (w 0x3a44998a0b0f42 0xfc629081e3131a 0x60c43b82c901e9 0x1a1a07ac00107a6) (w 0x153c16841838762 0xc36197830d0593 0x3d600080f50fad 0x13440ed81831349)))) (q (q (q (w 0xf2c20e823a8307 0x1a0410641db878e 0x187431188890bb6 0xd6a1d8c885041b) (w 0x118c23082bf0826 0xd44a8435b8526 0x118201ac3950116 0x1fd454989bd1116)) (q (w 0x2f406886f70816 0xc8c43a408b8912 0x18bc33182bd137a 0x23f4341867f035a) (w 0x1224240808b0896 0xd6149836b006a 0xa4c49b88f914b9 0xe561938ab68117))) (q (q (w 0x21da1fac24d0c25 0xf4c00083f98b3a 0x22ea204c001100e 0x1dac3928937085e) (w 0x10560ae818f0326 0xcd41978a350ed5 0x12dc20a835706aa 0x216424588e50f0a)) (q (w 0x106614680010e92 0x1dac161818f14fd 0x25bc34680cf0c5e 0x12dc3f7829308c2) (w 0x216424588e50f0a 0x20d403989170392 0x43a4828d0832 0x1024000887701ea)))))))) (q (q (q (q (q (q (q (w 0x106616e88848587 0x107614689870fde 0x634392805901f5 0x16f42ee841d02ba) (w 0x122c06484490d06 0x109e00080f510b2 0x220c4a783a9099d 0x109c3c284b702d6)) (q (w 0x19ec45c88890d52 0x442c848b0892 0x294a1d4c0f50192 0x16f42ee841d02ba) (w 0x122c06484490d06 0xf2220ec87710b2 0x253c267838f0092 0x1e1425b816b1106))) (q (q (w 0x22e444486a9083a 0x11ac24584490cf6 0xea441a852110b2 0x102400088770886) (w 0x3d416180c901ee 0x1a0c0a88a788587 0x324224896f12aa 0x5a60b480fc8753)) (q (w 0xf26024838f0789 0x23321d8c0c90761 0xcbc1ab4409865e 0x63c204441d831e) (w 0xcd413b83548813 0x184a204c18f0812 0x8ae15f824d0456 0xb7c1c486f70549)))) (q (q (q (w 0xf6430c86730646 0x15ec47a81470ce2 0x134407a82930586 0x12dc55a875a828f) (w 0xa4c0a3835e8713 0x1e44230414781ea 0xba40d7871086bf 0x6be1498a9511fa)) (q (w 0x23e4480856d0551 0xd41f342a98896 0x43f780359042 0xe644a843d981ea) (w 0x109e43583e783aa 0xa4c41087f50dee 0xc9438844318fde 0x8b41ad85c10646))) (q (q (w 0x18bc2de8889057a 0x10c422386830cf6 0x43f782931042 0xd6e07a80d1017a) (w 0xdc454984270815 0x2f406883d906b6 0x1fbc14984b51042 0xd21adc00101ea)) (q (w 0x45416d40358002 0xec0d780ad03ca 0x118c19083250392 0x18bc44482bd057e) (w 0x19ec0d082dd05be 0x112c47e8a950d06 0xd441a82931042 0xee00080f50fde))))) (q (q (q (q (w 0x15e408e80ad0add 0x51c1f383230816 0xa4c161857b09a2 0x18642ef886b01ea) (w 0xdc41ba8a930c36 0xd441a80730076 0x12d4410808b06b6 0x425b87ef0966)) (q (w 0x54c403403581ea 0x28842a5403b8e92 0xea056c86b0666 0xf4c25b8785006a) (w 0xd600087490586 0x13a208ec3950fdd 0x208405e80d1084e 0x274c4cc40bd8526))) (q (q (w 0x25bc15282a70896 0x8b42d285a9017a 0xc8c19285bd1172 0x11841af868d0d0e) (w 0x3d400087ef0526 0x25ba05ec2c30af6 0x10243b580cf091a 0x1d2407a80bd100e)) (q (w 0xd61e980350002 0x28a205ec96d0331 0xe6a068c44908fe 0xb9419d85970aa6) (w 0x51e2c5858f0a86 0xc1417281cd153d 0x147429c897f035f 0x796253849f0e6e)))) (q (q (q (w 0x51c2c585430331 0xe243b5878503ca 0x3d41d382930116 0x401a88630586) (w 0x12dc4b7403587a6 0x12340a98785028f 0x201c204876b019e 0x3d43a483d3006a)) (q (w 0x221201ac0010586 0xd7c19f868d0b7a 0xa4c06489c708c2 0x16a4174888485bf) (w 0x1fd4191832511ea 0x12d444889550bae 0xb7c42c81811496 0x3240008821074e))) (q (q (w 0x255216fc0f5006a 0x1e12174c48d02ea 0xc1625884b7030a 0x5fc190824706a5) (w 0xc144e3835f02ba 0xa4c174876b0622 0xb7c40383d30fde 0x3d400080350192)) (q (w 0x1c404640358586 0x12fc2608086811b 0x4d62538134848f 0x1a342c785bd0831) (w 0x3244b7846108fe 0xc9648686ca8587 0xc92199c681126d 0x138436086bb0c0e)))))) (q (q (q (q (q (w 0xc9614984d10352 0x1bfa19fca71053d 0x163c298847f08d2 0xaa21adc36b0b1a) (w 0x9ba154c36b0352 0x6a44a4426f911e 0xdd631482e711ea 0xafa1b3c3671349)) (q (w 0xdd6064829306ea 0x22e44a484db0895 0x118434686870b7a 0x57444a43958192) (w 0xb7419084f706a2 0x834152889b057e 0xe6e064829305ce 0x10540c7848d0ed5))) (q (q (w 0xf4e000886a874f 0x896276822509e5 0xf661c181c109e5 0xf9e3d9851510a1) (w 0x238220ac21b0409 0x25fc17f836d07ae 0x1066282879f0a72 0x33c429848d028d)) (q (w 0x10240a987670f02 0xf4c3a184190f6e 0x10643db414790d6 0x109c05287d0884f) (w 0x51e43583d3028e 0x18ac30186c70d95 0xafc1e9c2930352 0x1f5a218c293039e)))) (q (q (q (w 0x218c3f784311126 0x21bc01a87bd12fe 0x10d625b88588867 0x142c222c97f10c5) (w 0x11a605287d68897 0x24643b5848d146a 0x1e1442c828d096e 0x112c3de874902a6)) (q (w 0x1d02219c1470866 0x25fc3da447192fe 0x11de4bf877e88eb 0x33c0e481a1116d) (w 0x84c3f38415040e 0x1d94207833100e6 0xd3c190897f105a 0x11c423a828d1232))) (q (q (w 0x143c28380010a0a 0x84e0a384330002 0xa94311833310b1 0xb743f780cf0526) (w 0xc2c3eb83110ed6 0x97c2b043318426 0xdb429c8333882a 0x5243b2821b00e6)) (q (w 0xc4417f857b0ea2 0x158429c88508293 0x10ce039841504be 0x1d041b6821b11c5) (w 0x1ed2238c2ff0e5e 0x2344104448191c6 0x81c12f81a10ac2 0x1ec03c4209882a))))) (q (q (q (q (w 0x1c644188777027a 0x8240378073015e 0x16f42f2888910f6 0x123449b86830cf6) (w 0x33c00085070a0a 0x10cc4154079848a 0xf5c240815300f2 0x4283850f0a0a)) (q (w 0xc4417f82dd06da 0x84c1ac84710292 0x4283850f0a0a 0xcca03cc1470662) (w 0x2284039836d0436 0x1e43e387310f46 0x84c18582ff0af6 0x4283850f0a0a))) (q (q (w 0xd6a03cc1470662 0x12dc1d3407b8a22 0x2be0c588590f0a 0x1ec1a8833f10c5) (w 0x23343de407b815e 0x1e40a380af00f6 0x11fc1d6407b8e92 0x1114288836b0b1e)) (q (w 0x3d428483ee8293 0x1ec3eb81490f7a 0x1ee4378079028e 0x16c0f786010549) (w 0x99c4c781cf0526 0x218c19f83550fde 0x2bc06785110552 0x98448740f58fae)))) (q (q (q (w 0x1414284835510c6 0x3d43de80350436 0xdb43b587d7015e 0xb7417f83110616) (w 0x21bc03c814700f6 0x1434000407b8e92 0x51c03c807b015f 0xc14174876a80f3)) (q (w 0xf343b5407b90b2 0x73c1ba40f58e4a 0x1e43eb81478fde 0xf0a0a4c82110de) (w 0xe3c21c81ed0092 0x140439283650342 0x1b1c5528447056e 0x17542ff867b0ada))) (q (q (w 0x118455789390d12 0x1cdc42c846b039e 0x2c4001898d0fde 0x11fc22580f70886) (w 0x25bc457858d080e 0x3ca0f7c8af08fe 0x6241a9824104fa 0x216425b8785066e)) (q (w 0x3d2104c58d0006 0xcdc4aa82e902fe 0x22bc23f84b70f0a 0x1a0c3c5867a81eb) (w 0x3d442c42138892 0x52407b81ef0412 0x1ec16140f580f2 0x1fbc234807b8192))))))) (q (q (q (q (q (q (w 0x20d403c80f50f7a 0x21bc0a340f590d6 0x1e40a3c86b1042 0x52607a830b0fae) (w 0x1e403dc07b0fdd 0x5243de830b0fae 0x25fc3f340f581ea 0x7be4bf88508293)) (q (w 0x1ada120c4190001 0x986009800d0022 0xaa623a8507084d 0x141c3e883950fd1) (w 0x5744d742c38002 0xa4c4e3835f060b 0x25fc0a487cf037a 0x29414680f70586))) (q (q (w 0x6f612080010552 0x1e8c3d285070735 0x43dc87a9084e 0xb0e03c80f50482) (w 0x32426384cd12a9 0x1b0c1d443318fa2 0x6f419888528667 0x3d4000850700f2)) (q (w 0x250417487648663 0x12dc23b818512fe 0xcc416181bd0962 0x7ba0c2c07901ea) (w 0x226a0c2c1850662 0xb9c1d889490456 0x1f441498359041a 0x405282a8837b)))) (q (q (q (w 0x61607a8241030a 0x1f42106c3130555 0x1a04030422b8a0e 0x223c44485290bb6) (w 0xa4c442861d0c46 0xd6411587e900c3 0x1f32154c0010a0e 0xd64030875305d2)) (q (w 0xb7418583111282 0xb9e47187e68587 0xaa416187a50436 0x904000850506da) (w 0xc444a082ff05ba 0x1e407a81850616 0x51e0a387d681eb 0x1f5c0a3807b0f79))) (q (q (w 0xd9c10485b880f7 0xc2c02e80f710d6 0x2943de414780f6 0x1e403d87ef028e) (w 0xccc0de407b81ea 0x14343e880c910ce 0x3d403d80010a26 0x3d428687e900f2)) (q (w 0x1820a3c07b0002 0xb743f480c906b2 0x143403c87d1028e 0x1ec00080f50a32) (w 0x1ec0008909014a 0x2002030c0f50746 0x136c15540798a1e 0x1a3434385bd11da))))) (q (q (q (q (w 0x3d60d7813480f7 0x1a0c2de8a450fb5 0x3d43ab80cf0892 0x14e44bf847f05ba) (w 0x200428387ff059e 0x1e9c3e185050af6 0x184403800100f2 0x4283880081eb)) (q (w 0x13ba09ac061100e 0x14e403c87a70376 0x428281350ffe 0x18607a8061100e) (w 0x159207ac54103b1 0x8d42b0413584fe 0x9fc4b541478a82 0x61e2858186830b))) (q (q (w 0x10c43f741af8d7e 0x6f63eb886310d6 0x14e44bf83191065 0x22c42c41d98a36) (w 0x1843f781d90ed6 0x1ef43eb8835037a 0xa4c0e78950837b 0x76643583930fde)) (q (w 0x6f60de87d70f7a 0x5f602b817d13dd 0x82625f84c104c1 0x3ca0f9c35d03e5) (w 0x142c31340f385f2 0x98606080228483 0x1b2a154c50b0649 0x142427e42c38352)))) (q (q (q (w 0xbe61b5898085d3 0xc32040c1890101 0x12fc372430d8622 0x19f453943198982) (w 0xcc6193868a864b 0xcce21b85510ac9 0xd120d7c1af0c41 0x1bec4ac435b8c86)) (q (w 0x11fc473807a86bb 0x165a03dc96f08c2 0xd7e2a6872d010a 0xd7c4fd80d30131) (w 0xb7c282807b0962 0x142441a886f00c2 0x21bc0de82df10d6 0x1fbc42c808b0ed6))) (q (q (w 0x28a203dc7d700c2 0x1ec43181e583ca 0x1f5c42c808b0ed6 0x1ee3f78061037a) (w 0x1e1442c84b70239 0x1ee03087d700f6 0x25fc27782ad0345 0x21ac28588630a72)) (q (w 0x22e28281a70332 0x47603d82cb12dd 0x279445c847f07c1 0x256443186291452) (w 0x1e1443581cf0a16 0x1ec3f780610116 0x664069408b906a 0x146c4bf81a706f2)))))) (q (q (q (q (q (w 0x47608e88588347 0x84c3c2854903e9 0x1fbc18a82cb096e 0x2164258886b00f6) (w 0x22c08e886b039e 0x344431408b8fde 0x1a2436388871172 0x21ac0e788790d0e)) (q (w 0x4dc4bf40d18fde 0xc9419888630f0a 0x21ac1c98511039e 0x18404580d10962) (w 0xa02045c07b0fde 0xd7c08689fb008e 0x20d43f781a310b2 0x21bc3de82df0a0a))) (q (q (w 0x12c4030807b0116 0x10d43c24047823a 0x218a023c11d008e 0xf54068c86b0a12) (w 0x18416f8047023b 0x1ec04587bd10de 0x1ee2df85d4808f 0x22e459856d12a1)) (q (w 0x4de07981990491 0x68435e818710d5 0x12dc23082b70d0e 0x14c42a681370f0a) (w 0x23dc2c7858d13f6 0x218c02380b1062a 0x4de0de83170f7a 0xdc403e86bb0125)))) (q (q (q (w 0x21ac28584d10722 0x14c420384a908de 0x2c4221858f0b1a 0x2ec066882110de) (w 0x24e3b5848d008e 0x243443d89670f31 0x73c0f585ff1112 0xc8c1ad41a38a16)) (q (w 0x4ec0d141eb84de 0xe640258a048277 0x1c940f5813b0816 0x14fc2b1826704fe) (w 0xbe40cc8835087a 0x21ac2cb81cf09a2 0x208443780610676 0x7e2025c54f048a))) (q (q (w 0x133c13683710822 0xd140ab8159088e 0x191c2f488b90d4e 0x118434686871112) (w 0x12c3c284b7064e 0x24c16e8379048a 0x2ec066882110de 0x1234030817b008e)) (q (w 0x218c3f781370ed6 0x165a025c7bd037a 0x964505809388f2 0x14442b0855f106a) (w 0x24a05dc54f0a0a 0x69c2b084a904b2 0x2a6451485390a36 0x24e4bf83790a9e))))) (q (q (q (q (w 0x17fc4f483d10ac5 0x664434840307fe 0x1e1419d85970962 0x24c41a83930662) (w 0x153c43581cf0176 0x25fc51487ef06f2 0x12c03084430a72 0x12e42c81bd0f7a)) (q (w 0x27ec05dc19906bd 0x336172809911ee 0x153c19d80bd0b2d 0xe243c280cd017b) (w 0x141403087ef0526 0x2164437804b006a 0x20d402380cf0ed6 0x3a41c640cd8fae))) (q (q (w 0xc235831707e2 0x1fbc1a181d70886 0x21bc3d5885900c2 0x2c402580cd106a) (w 0xde41594003808e 0x1dac0f280d0819b 0x12c01a8047019e 0x1f5a023c00310de)) (q (w 0x12c01a8047023a 0x1eda001c00310de 0xd63cf87b50a0e 0x1ecc023c50f10a5) (w 0xc2cf80608097 0x42cf804a81a3 0x1f3a074c00300c2 0x2314429411d8456)))) (q (q (q (w 0x184000859f026f 0x23e4223413b8006 0x13b40d083650546 0x11fc16e853905ea) (w 0x1f94514858d0526 0x14e4000850501a2 0x34600180e90276 0x184068859f0f99)) (q (w 0x141c3a140038006 0xf5400140618e82 0x20ba001c0e90276 0x2172068c5130a0e) (w 0x346068882d0a1a 0x4b2074c0570e49 0x162a09dc49b0942 0x128439b41a38f8a))) (q (q (w 0x128400a41a78936 0xbb42d241bd8936 0x129404c41d785c2 0x44009836083cb) (w 0x7ca0f5c387070a 0x118423184b5006e 0xf6c1ef84c2806f 0x1ae03582ae83e7)) (q (w 0x38452282eb0ec5 0x21f42c741f58162 0x115a0fcc2dd05d6 0x99c3968213834e) (w 0x223c0588643068a 0x1484193889b103a 0x6640ad422b8fde 0x3c4110853f05ae))))))))) (q (q (q (q (q (q (q (q (w 0x68c2c5858f0836 0x2ec0d340f188ba 0x2f407880bb8942 0x8ac3c240bd8a42) (w 0x71c10340bd817a 0x69c514845d0346 0x3c603985210e5a 0x155c0adc1990b2d)) (q (w 0x2ec2c5422b8a7e 0x7940cb83390456 0x3c41478279039a 0xcf414e80bd0a42) (w 0x6bc45a40bb83f2 0x162c43185310352 0xa3407840bd9452 0x3c640387490f7a))) (q (q (w 0x69a0cbc5ad0a95 0xf5c1b68a290666 0x6be28d897f05fe 0xdb42c4834b04c5) (w 0x208c03389a08457 0xdfc54b8a6b01ca 0x69c22a424981ae 0x92619f837f0492)) (q (w 0x1842136c1c5056d 0xb7415182ab052a 0x74429883f70b1a 0xc47f81a90f26) (w 0x1ba448686f30b7a 0x11520e8c50f0ae2 0x150c2c5426f8936 0xd9423f84548503)))) (q (q (q (w 0x198c35383ab099e 0xa02147c6891112 0xa062608199034e 0xa4c0e7807b01f9) (w 0xafc17783f480f7 0x23d44478a451136 0xa4c07e85d70baa 0x142414742958182)) (q (w 0x133c23f8a2910c6 0x119421788890d4e 0x20d40c983930e4a 0xcf40f180f103e2) (w 0x1e140b284b701ee 0x1e62078ca390ed6 0x218c1cb81a9032e 0x1b1c2db824908ca))) (q (q (w 0x16e4315862d106a 0x3c43de81cf057e 0x12dc435829d0526 0x180c00e40f18f0a) (w 0x32c4b489a90c42 0xf4c4d58a3106e6 0xa4c0d4850b09a2 0x29f40d34197839e)) (q (w 0x65c4318a290502 0x3c401d83370f7a 0x21ac41080f70fde 0xee51c876b067a) (w 0x3c625b88971491 0x3c419682c70549 0x223c44d82bf049a 0x3f42eb85d511ea))))) (q (q (q (q (w 0x3040ba87ef0526 0x18d434d803b0e92 0x1dac38487070e1a 0x15ec19e8a390b42) (w 0x2c4478876a8077 0x2abc2ea81691492 0xa4c4f54249896e 0xcec29f815a8503)) (q (w 0x129404c858b0a9e 0x9243c282810ed6 0x304511415b83f2 0x201c0ad87ee8493) (w 0x29ac161886282b7 0xa9405d80b10f7a 0x16dc2328393106a 0x18b447a86030d8e))) (q (q (w 0x5bc3ad86290c56 0xa3e14981f9096e 0x1984152831f0755 0x133c35886ab0b7a) (w 0x15842b185050856 0x734110847f0a82 0x165c19d83390836 0x20d439b83930a9a)) (q (w 0xa4c0fc80bb0cde 0x286414787850332 0x165c04285608177 0x14e428e81a70a9a) (w 0x21650c81991452 0x15340d3847d0e6d 0x19ca157ca190b2e 0x89c37082d3042a)))) (q (q (q (w 0x4541578321068a 0x1914510813d0272 0x188c47a888f0b76 0x21bc2bd82a50c3a) (w 0x456149886b03f2 0x84e2cb854d0425 0x24342e086d50159 0x197431782159112)) (q (w 0xd941c983ab0cce 0x282c22c8505106a 0x15042a685630ac2 0x734110849b034e) (w 0x84c19d83390836 0x45405880b90196 0x131c042886309a2 0x2ec26584b50966))) (q (q (w 0x1e140cc82931042 0x21ac0ad8749051e 0xec403817b1432 0x158c21d8724810b) (w 0x16341a2823504e2 0x88444785410c86 0xc8419d8339159e 0x2f40d3854d0b2e)) (q (w 0x7e40bd80850f7a 0xa3c3c281990526 0x201c435815b0e92 0x1daa042ca190076) (w 0x56c3a480851506 0x11da01dc7ef0076 0xafc16e84f71106 0x23d44478889148a)))))) (q (q (q (q (q (w 0x2ae42eb85d50a0e 0xa4c060817501fa 0x1e4c1508ab8810b 0x16343b285310a0e) (w 0x291205dc2dd12fe 0x6f205ec0fd0626 0x28a429c851d0842 0x84e2838a5682b7)) (q (w 0x1d3425b815b0eca 0x89e1468a39010a 0xa3e3c080f10ecd 0xa3c04282270ea1) (w 0x73c47940859472 0x1d9a113c2930a1e 0x89c20c878104c2 0x1ce2042ca39010a))) (q (q (w 0x137c23284cf074a 0x1af444486ad0a42 0x1bac37486f10aca 0x134414f854d152e) (w 0x14c42a086e50ae2 0x11fc24d80610e82 0x28642c7897f0b1a 0x1872030c28d0e86)) (q (w 0x2a84372428f955e 0x2c422b849b0b12 0xdb414f854f148a 0xa3403082dd061e) (w 0x295a030c28f1432 0x18439782a18a1e 0x1ca439584b702ca 0x18651c80850e86)))) (q (q (q (w 0x219c4bf850710bd 0x2ae405e829505ba 0x152a042c0c102ea 0x1d7400a82e9081a) (w 0x80436d85210cde 0x2d402481a109d2 0x2ae408082a3018a 0x17741ac8a190176)) (q (w 0xfac44485c10b7a 0x134444d86e9121a 0x1bcc31782bf0392 0x56c3b285070ae2) (w 0x2ee1498a39051a 0xdb4048c0911155 0x5740bf83530e1e 0x18bc15f81c90176))) (q (q (w 0x1d9428385710de6 0x28e4149828d02b6 0x1d9c1138751066e 0x2ee0a78a39010a) (w 0xdb4372849b0b1d 0x165a0adc54f0a9a 0xcdc05d815b0632 0xd3a030ca1900c2)) (q (w 0x110205dc58d136e 0x11641038a97076a 0x153c05881a10aca 0xdb41a48a450546) (w 0x15c428280bb05ba 0xa340f8819314f6 0x295a0adc2931432 0xa5616e897f006a))))) (q (q (q (q (w 0x295c4848a6b0069 0x56c14a8a450162 0xe2a01ac4b7051e 0xbd401485891552) (w 0x2c40d0845908ae 0xb741498a450546 0x158429c877e8053 0x1bac2b885050a0e)) (q (w 0xdb42a7802911ea 0xa650c828d0176 0xb8c4bf85cd0efd 0x21a214ac2dd05de) (w 0xdb43bb854f1582 0x1dfc058897f14d6 0xc8414a88b5148a 0x18bc2de890d159e))) (q (q (w 0x143c2b886f30dd2 0xa4c01a80290ede 0xd6147815a8053 0x12dc01a842714ad) (w 0x1d42014c0290f02 0x1d3425b80350542 0xa651c80290ece 0x12fc2c788d70b2d)) (q (w 0x2864096813b006b 0x1ad2096c33714da 0x28642c7897f0936 0x1c24d80348277) (w 0x28640a9812d044e 0x184014833714da 0xb740588a448053 0x1ffc3fb897f14d6)))) (q (q (q (w 0xa3c52b85070a1a 0x49418d4035896e 0x126c23e81a30b1e 0x34c0f28a6d134e) (w 0x1fda030ca190366 0xd9421584370f76 0x2c422c82350ac6 0x1bc42de8665148a)) (q (w 0xb7428285710de6 0x15042a6858d028e 0xce424d8221134e 0x6cc06980610836) (w 0xa440080350eea 0x1d52014ca19053a 0xa3405d403584c2 0x524173836c824b))) (q (q (w 0x295c14685050a0e 0x28e401a87328293 0xd428787a4806b 0xd63b984b70292) (w 0x11fc2c48a37099d 0x14c41b289e08293 0x28a42c584550fce 0x1bc435e86ad0292)) (q (w 0x130a0adc5710dd6 0x165c24d85891542 0x71c0838256852b 0x115452384571436) (w 0x153c14a8a290b16 0x2ec1a4830f06da 0x56a083c28d03e2 0xbfc1b683d70a9e))))))) (q (q (q (q (q (q (w 0x14c40d4879282b7 0x56c4bf858d0fce 0x59408387a50a1e 0xd43b98755096e) (w 0xa43f48a39053a 0xdb412380d282b7 0x163c24d8086848f 0xcdc5368a19048e)) (q (w 0xa43ed802902b6 0x245a014c03b0b3e 0x6bc431403b80e6 0x16e415f83d3106a) (w 0x56e3de81cf0526 0x10dc35388691069 0x15441158149035f 0xbfc1eb836d034e))) (q (q (w 0xa8606089c684af 0x134428483650a5d 0x218c298842f08b6 0x424514858b0e4a) (w 0x2ec1c982570326 0x3c43a488a503e2 0x1dac00184b702ca 0x3c6146886b1472)) (q (w 0x29b4069836d1345 0x42650c83370332 0x1e1425b80f102b5 0xa43f7886b0212) (w 0x3040ba807a81e3 0x4261478a4480f7 0x2c408480350fd1 0x159425883b308b6)))) (q (q (q (w 0xa7c2a78597052a 0xd618782dd06da 0x426236828d0a42 0x12c451480d114ad) (w 0x119c2a78597052a 0xbfc10d829f06da 0x4260928109061e 0x165c28284b114ad)) (q (w 0xa7c1eb854f006a 0xd618782ff06da 0x2ec1a882910329 0xd42c68541053e) (w 0xd5201ac46d1472 0x159454b84410326 0x153c14a8a290a46 0xbfc1b6829f07ae))) (q (q (w 0x56e50c8467061e 0x155c2cb84b1155d 0x16342a0829f0176 0x24242b886e902b6) (w 0xd6084803508ce 0x12fc1048869000d 0x29b41b680d30962 0x61c0034109866e)) (q (w 0x4ec24d85310352 0x1af4084858f0b1a 0x24242b886eb0dd2 0x4b419b8a6d1432) (w 0x5403d86e48213 0x91c06984bf000e 0x1ee19b8a6d06da 0x4ec24d81d1000d))))) (q (q (q (q (w 0xe8c233807b0b1e 0x286451c812d0212 0x1b9203dc33714da 0x12fc00a8109810a) (w 0xcf41b6824701a6 0x5619b8a6d029e 0x126c0de8109010d 0xcf40a980150b1e)) (q (w 0x29b450c814f1472 0x3c401a807b066e 0x1b142b840158052 0x1ee25b8aae806b) (w 0x1e42b886e90eea 0x143401a40798f4e 0x116a043c8010726 0x153c078c5650766))) (q (q (w 0x2c4252809904f2 0x5ac15089c70eae 0x23043fb87350a42 0x12dc0018079010e) (w 0x12cc03e40798eea 0xeac267801f06d2 0x1ab44cb82a3148a 0x5e431785bd0cca)) (q (w 0x1bcc37486f10ffe 0x10ec2b884f50e2a 0x158c1c9850d0856 0xb7411a82391182) (w 0x269c2c687350a9a 0x126c2278541010a 0x106c110875708fe 0xce4400829303ca)))) (q (q (q (w 0x1843ed80d30642 0x286403c814f0366 0xc2cf88030fe6 0x7e00a8029053a) (w 0x21ac1c989310fdd 0x9ca030c785100e 0x8b430b8795012e 0xdcc2f3834503ee)) (q (w 0x18b432185d50c3a 0x226c1548aaf0732 0x14c414983271262 0x162c3f7824510c6) (w 0x1dac25280991452 0x271c12480b5018a 0xc4358061114a 0x1e1440381f91042))) (q (q (w 0x201c3c284b702de 0x88416b82ae80c3 0x1b5203cc1a30836 0x2b44cb85c106de) (w 0x222448686610756 0x1ac435386ab0c5e 0x85203ec3931042 0xd32042c821111e)) (q (w 0xebc1d5804d06d2 0x2e406580850cba 0x1f40a484b3022a 0x10ec431872509a2) (w 0x158c27a85050856 0x88411a8239028e 0x153453683210672 0x69c2278589081a)))))) (q (q (q (q (q (w 0x21bc410807908fe 0xa0445283930526 0x1dac0bd81f90fde 0x21ac00180d303ca) (w 0x29b2026ca190332 0x1344d1858d01ea 0x2864030819901a6 0xa400a801f100e)) (q (w 0x7e1c98034802b 0x3c2014c3b30ac9 0x2ae43d180b10a42 0x229c3e387311536) (w 0x28a42fa811d003e 0x12dc0b2854f052a 0x1f4414f83d70442 0xc3c17f87710ea6))) (q (q (w 0x28e4001857b0616 0x27442dc87a2809b 0xb6c095800b038a 0xa7c146827d07ae) (w 0x15044bf857b0176 0xacc3e840618b1a 0xacc453406180c2 0x99404781de80f3)) (q (w 0xccc2148521077e 0x165c0ca84c3087e 0x1f613e854f06a6 0x4041468521143d) (w 0x1bcc15b85dd0f46 0x2a6c3c985710342 0x29413640858a0e 0x212043c58d0a82)))) (q (q (q (w 0x21c3b888a102d6 0x4ac005800f03c2 0xac03e822105b6 0x15ec14f807908da) (w 0x1504298897f0006 0xb6a015c0610b1a 0x1f400582210256 0x1e43e8882f010e)) (q (w 0xa7c00180610056 0x2e2c6854112fe 0x1f9c15b81a10f25 0x21a015c7c10fd2) (w 0x165c3b8854d001a 0xac00584b1096e 0x11442988541053e 0x163c2c6897f0936))) (q (q (w 0x2e50c8a39009a 0x134429883651399 0x17d42c58455023a 0xa7c2a782951452) (w 0xbfc3e883d70442 0xae2bd830b061e 0x228454d81250f45 0x136015858d0af6)) (q (w 0x134030c0a51125 0x1bba026c02b12fe 0x1dbc2cb8a910a92 0x1e043bf80a5081e) (w 0x13425884b70ee2 0x1f02026c02b12fe 0xac026897f00c2 0x2e2cf80150016))))) (q (q (q (q (w 0xae3ba84b70425 0x1e9c28d85b90fed 0xa5454b82790abe 0x126c4d385390a9e) (w 0x21e43fb404d9432 0x1584353851b1112 0x14e402682590292 0x15ec01587ff059e)) (q (w 0x240c3ab8165096e 0x1f0c1bc854f0eea 0x14c41a0402b9002 0x1f0c4bf87ff0b1a) (w 0x2c3ed802b1002 0x34a005c59f002a 0xbfc0aa8221097e 0xcdc536830b061e))) (q (q (w 0xddc25884ce8057 0x742a486510b2e 0x137c2e08799110e 0x1af4444890d0d5a) (w 0x1bc40d5862f0c0e 0x1e4c37986eb0dd2 0x141c1ac81cf1522 0x29409686d909a2)) (q (w 0x554009800d02f2 0x14c40858011000e 0x4ec23f849b037a 0xac2c7858d0f1e) (w 0x28e40018a1914da 0x272c2b84007866e 0x2c00a8006803b 0xae19c8a6c800f)))) (q (q (q (w 0x34c24d83cf134e 0x1f0c50c81b3021a 0x542cf800b000e 0xc2c4bf8892800f) (w 0x1724134400b814a 0x46420b80390112 0x9c40ab815908ca 0x18b41a285e70b6e)) (q (w 0x73c55789590c86 0x9144358039864e 0x12dc43782dd06f2 0x1ef4481876b02ca) (w 0x1363c287ef100e 0xe42a582ed1295 0x55c0ac811904aa 0x18b436385e70f32))) (q (q (w 0xc9c0e789590c56 0x25fc206886310d6 0x21bc3de804d1346 0x1dac3c28165096e) (w 0x201c3eb87ef1206 0x116c2338a1a8073 0x13607388a91022 0x115c23685210051)) (q (w 0x186058802988b6 0x1d2455785d502d2 0xf54026858a80f3 0x6bc13a404d8fae) (w 0x59425b81a70292 0xc0c0e689030ed6 0x1c9402c883480fb 0x1f40268078810b)))))))) (q (q (q (q (q (w 0xe42a78303039a 0xde43c284b7100e 0x1f5a01cc86b0fae 0xe7c0b4404d957a) (w 0x1343a48aaf0baa 0x201c01c87d7096e 0x543eb87850016 0xac1104039800e)) (q (w 0x66408680d3034e 0x1c3eb8a19062a 0x40a003c039002a 0x65c3f24015841a) (w 0x1ecc42888530ec6 0x1c3438487cd1026 0x8ac0b0402b9472 0x2454110833f152e))) (q (q (w 0x28a42c6849b05fe 0xac29c8a1914e2 0xcf4003857b0b46 0xdb41eb82628057) (w 0xaa4429403985fe 0x15f2026c5310fca 0xb743f280798526 0x1f600387cd0352)) (q (w 0xf9c03e804d0b19 0x1c3e687b310a2 0x1df413386fc809b 0x153454b8a6d0ac6) (w 0xc8452a892880fb 0x12c3f281cf00fa 0x126c3b1891510a6 0x13429c8a29094a)))) (q (q (q (w 0x21643d987fd1432 0xae01580070f9a 0x214a026c30b1125 0x1bac35e84df09a2) (w 0x39c22d83650ae2 0xedc09a871c80fb 0x40423683b300ae 0x2c42ee845708b6)) (q (w 0x5cc2b88ab90de6 0x240c3b1807d0e7e 0x162c298854f10b2 0x73c443408786f2) (w 0x15c4374890d10a6 0x73c193835c8113 0x29b442981770efa 0x99c13f82590e3a))) (q (q (w 0x22441584370ac6 0x21c24d8589122a 0xb741bc854f0fca 0x216450c89030ec6) (w 0x1ecc02687fd1126 0x21e42c885107ce 0xaa044c1710201 0x7ba043c007010e)) (q (w 0x34a047c4d50616 0x10ec38e40978982 0xd1413382710ac6 0xc9c4ac888f0c86) (w 0x73c04b877d02c6 0x24542a788530fca 0x163424d82dd06f2 0x23c3fe8a191452))))) (q (q (q (q (w 0x1ecc3b180870a72 0xae0158903000e 0x165c45884b1003d 0xa7c0838853026e) (w 0x85c0a980030a9e 0x21e1b6858e803f 0x153c014408f803e 0x1f52043c087051a)) (q (w 0xee41db825f0702 0x115c22d802908da 0xa4c3f24029842e 0x21640478086815b) (w 0xb7405687dc810f 0x21c058858f026e 0x21e45788590f9a 0x7e00f836d0249))) (q (q (w 0x1df4047c33714d9 0x1f3400f873f04c2 0x245409b84a50ec6 0x29400384a10936) (w 0x1c42c802b010e 0x214c2688814803f 0x1bac2de86bd03ea 0x162c29885710de6)) (q (w 0x21443e687e5026e 0x14c403e40878ffa 0x214404381370b16 0x152c174882a80fb) (w 0xdcc2b086d30a42 0x214c0ea81d30a82 0xce449481cd0442 0x1df404b8a6d0642)))) (q (w 0x29143ad80cb0172 0x153420688130526 0x1bcc2de862f05d6 0x1f942b886e9121a) (w 0x43c7fd0f9a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,1134990677102043160),(3,139102515896407),(5,16980123829),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,18135842811238431282331656),(14,4464607518978239553574),(15,1139536064346071127),(16,14899724399),(17,4464580457243334615060),(19,1044931881915957381),(20,4624934147631807939056220926836884),(21,139102516478039),(23,8560320691077555454101),(26,544992735825420358),(27,846781818058660484125816856580),(28,9335115465172194959549),(29,905329639316308121),(35,66527500697641),(37,92367097765984),(38,1139536063003795624),(47,53199193144132843315757192),(48,71939203793826357093531669),(49,62871559003799854343397511),(53,761192459464155256),(60,4464580473187998277668),(61,227055661408287),(62,626466576767647217678132650080),(64,7121258456903845126292),(65,1067447680156934276),(66,900799098364567561),(67,344400152993049013119990406239283485270045),(68,1261023840260202504),(69,3837386685926659776550),(70,4706034071859284608588584395726993),(71,13893116063),(72,7010555477762455625873),(73,1139536614034841781),(74,959372835650085017),(75,13892968607),(76,139102986289309),(77,1135026966690889852),(78,125907236135081),(79,999905232900497577),(82,139101174407337),(85,8449514115399096279176),(87,544992185599828041),(94,2213857015963857395732),(95,14942159953224739758086),(102,139100369043604),(104,125357748330601),(105,14899601567),(107,1031441426146336915),(111,684599925623136277),(116,648584319790686217),(121,815247201609703581),(124,125907236200617),(143,1071986469055627433),(144,120960977199261),(152,7969898772232433639560),(153,138546586066998),(155,125352446599264),(165,66497856896837421320347788),(169,1139516819939516569),(182,188022595969055),(190,257511174986999933356833144849),(193,309516445693139239664316129348),(194,7674633752569565028488),(195,13134568225872583925796),(205,169880721203220),(206,1697890048424689700),(207,7822180683561074606228),(216,122610379243678),(230,12483698857),(235,14905446628856040898589),(236,540479788939649065),(237,8560262138234817020038),(238,139102986346670),(243,108202919607636518030991401),(244,1134975279509610535),(245,1031444175731146949),(248,139101174309024),(249,14966956190),(253,484579372508127609298420768501293839138852),(257,15385147559110408626202),(263,122609238007904),(264,1860055372157902903),(269,106115355779241),(270,1135011022027219100),(271,9334867745748252622878),(272,12483674284),(274,76473118411307575420452996),(275,544992183452082217),(279,807160482324201356930176049158),(280,13134550211474074664996),(285,13826056326),(288,33249260523574189116170278),(293,105561505865824),(296,188022998622239),(301,4612068841989846802452),(309,14610298719827592028177),(311,1139531116745236676),(322,106115355779217),(333,1135006070264832052),(335,12953575596),(340,3984960646211910934569),(353,886454532439467932373360197673),(356,9298203973619302129836),(358,106114684543133),(360,9298230997419579277484),(364,752181411314696312),(372,13208364209366677250121),(379,9297920205609078169724),(384,106115557138606),(386,869298093987192865),(390,8560316177031829520541),(393,2531609),(407,106115557081245),(409,1044948926493753519),(415,139103590424767),(419,106115489857695),(428,67),(433,109411205955716),(438,139101174472878),(441,1769950938648330244),(445,8560262144832491298952),(464,1135037413527748780),(484,8560226109437797523465),(491,12953534641),(492,1044961021121699973),(494,112709740839044),(497,113809252466820),(499,1026913082138239072),(500,120406322233476),(501,13208337187768711503919),(502,12953493664),(506,32038895686789422534418462),(508,138546518958145),(509,8560158549944822997128),(510,574473094970082794893887996036),(512,130857454641328),(514,1531292599292960788),(516,106114214764697),(517,1787965337157812228),(526,869291496783978649),(530,8818588621107931717828),(550,267426484283635801780595769380),(569,906280311418238056168472035369),(597,138553297895580),(628,1823994134176776196),(660,27716837426),(662,227056064061513),(667,9297870650066969813079),(685,869278299288141848),(722,1819512527466643500),(723,1531277205324406804),(725,1783483730447679532),(729,99135754491495030840434705),(731,3514711),(732,3800452665382795665449),(734,3547445),(737,1134999473195065384),(748,31433842382079912250122248),(749,3514649),(750,3547417),(754,3547421),(770,8412674674845252124825),(771,3547433),(774,119996218156275477900427289),(775,14499618272979467206722),(776,25390246441303524251942918),(783,851279296895164548),(791,3547447),(797,421967749342159459622661963987299036446724),(803,3547457),(809,869283249305419806),(811,3252551),(815,11474329710398745780265),(818,3514697),(822,14610298737421724516418),(824,229256362475570),(855,1769982831532654650),(859,900800198816596040),(862,3416421),(867,3481959),(872,1134987379439861884),(875,80273342496854),(883,80273342496864),(886,2892105),(905,1031445275242733716),(907,1026920232118288521),(909,8412530502476195242009),(913,9298059812248247607377),(918,127557242003632),(923,119860593524856),(931,7121298999746992775313),(941,1396151622304153631),(957,105561505857633),(964,169878237888550),(967,106115489849489),(972,13208364209366676987945),(973,1878069770868924493),(981,125906229469332),(1006,4464580473187864035348),(1014,860254056261017653),(1030,1044961020786090148),(1031,1639378441399214124),(1035,1031423831812808851),(1036,279256165937225748),(1039,32038895686787773401235486),(1041,80273342496888),(1043,106114684674208),(1049,8707908163810620702888),(1076,1860043277261791305),(1084,1540287703718486089),(1088,3579060201952221798408),(1089,1540284404713701407),(1090,11363577188362450542617),(1091,13208332683068834390054),(1092,3383639),(1094,108210298305266001851637798),(1095,3383607),(1099,18858360919),(1100,423386195876323336),(1101,170428463505461),(1103,11363464594523139842073),(1105,1067469668241670228),(1106,977347095474798616),(1108,990910679572979865),(1111,139102986444981),(1112,977365238222061640),(1113,3837386691975114702886),(1116,3416405),(1118,15200554017583746646048),(1121,1062975419631304873),(1127,106115489980583),(1128,1387138925356941332),(1129,689132664657707060),(1132,1139540463667650736),(1133,117110606307475),(1134,106115624304809),(1138,106114684543129),(1149,3136252766445698842644),(1153,139102516584605),(1154,1044941227764777096),(1155,725165861937872960),(1156,109962438058089),(1158,3383655),(1162,119860593524832),(1165,1044961021927170212),(1169,1387141674270367780),(1174,1950115267191676969),(1177,103366241001619),(1180,423386197420032038),(1181,3468379737511575330854),(1185,869299194304913565),(1191,3394583733124747919368),(1194,414377897109954580),(1195,7121298999746992791697),(1197,170427993727014),(1198,1044961021926867077),(1200,10330320812410021150725),(1207,423388948346871828),(1208,869298644079460476),(1213,103366240837765),(1214,1535760461839237140),(1215,16980418748),(1217,103366241058837),(1218,972894630655205529),(1220,125906229297285),(1224,262470492037476332790507159556),(1226,1531292598487392285),(1231,108202698242201285109932073),(1238,1261030437799796743),(1242,16980082861),(1244,869298093987979421),(1251,423386195876323348),(1252,129757741654212),(1258,869298644079050780),(1259,1697874653382606856),(1260,544992731664162824),(1262,139101174489276),(1264,13134568226422474448964),(1265,139104060186805),(1266,139103590490308),(1267,107599010100150317097787465),(1270,76170185763930494244798588),(1274,138551350992993),(1275,19932323944),(1278,7822122094977765023765),(1281,119860593524822),(1283,869299194304913553),(1290,106115489857681),(1291,972894630655205523),(1292,16980287693),(1298,215511728767022),(1300,16980418780),(1301,1044961021591658672),(1304,170427993604115),(1305,127558718234797),(1306,3468402264857574285341),(1308,139102516682909),(1310,106115624304815),(1311,1031445275444158665),(1314,1387141674270367764),(1319,1535760461839351828),(1320,14899724463),(1322,20871848040),(1323,66527433572439),(1328,23958855784),(1329,139102986444957),(1332,66527433515078),(1333,1031443076219478164),(1335,544991086088101958),(1336,139103590424749),(1341,25300811863),(1344,8560081976655523029127),(1347,206716306792489),(1349,1062977069368484009),(1350,25300754502),(1352,206716307021865),(1355,14027448510),(1357,544991086557978665),(1358,11363464595622852796441),(1361,1031430430090764457),(1362,1261061224729354257),(1367,27716730967),(1370,20871626839),(1372,544992731664162836),(1373,31133418915280303409061913),(1378,1400648624526098452),(1379,544992733677674549),(1380,1135013221117460604),(1381,12751593567),(1383,11437445230550093045801),(1384,1396172513494884393),(1386,17613609726801645310645872814238875652),(1387,188022326894599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755598 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15b414b81fb0689 0xad43ad82dd0342 0x191c31786bd0566 0x295c37986eb0972) (w 0xc9c06682450ae2 0x39c10f87e502c6 0x24542068137010e 0x1f4252849b0ec6)) (q (w 0x28643fe88511026 0x26413c802880fb 0x1f7405880c10ec6 0x163c16e88590e7e) (w 0x1f9409b87cd0526 0x18455c402990b2 0x9e42a78173026e 0xa448181dd0ec6))) (q (q (w 0xa642c87fd0e7e 0x304030c0bd0fc9 0x1ff40b987cd05d6 0x7ec11185a4810f) (w 0x5b41a2856d052e 0x75c3be83270eb6 0x21544098245012e 0x2fc066840d02e6)) (q (w 0x1af4444810115ae 0x2c4323862f0bba 0x2ae437986eb0dd2 0x1f940b988130ae2) (w 0x1d8c48a8087026e 0x1cfc01484a50936 0x7c3fe8a1900fa 0x1c42c802b10a2)))) (q (q (q (w 0x126c2508914803f 0xb540e640299452 0x15342af8561152e 0x14e428e802912fe) (w 0x1e0158007003e 0x22a00fc1cf0115 0x29ba014c1cf0726 0x1c001883f0726)) (q (w 0x1c414883d1082 0x12c4434402b8006 0x2a1c2cb86e900fb 0x25fc41f836d0a9e) (w 0xac2cf87f9067e 0x21e00180071052 0x2102014c5110051 0x1c41d87af010e))) (q (q (w 0x147446c40878006 0x167c3fc88a3051a 0x25e42084d50af6 0xac00180071076) (w 0x1343e4402b810e 0x20f454886f3125a 0x1c001883f0f5e 0x210400180070fc2)) (q (w 0x20ca026c003000e 0x228c538851b0126 0xac02684d50af6 0x2102026c0070006) (w 0x134043c7f90b3e 0x13600380031076 0x54c3bc84b714f5 0x1c001804d1076))))) (q (q (q (q (w 0xc444fe87dc8127 0xc41fe409985ba 0x40402482010262 0x72404c835302ba) (w 0x226c15f838f0642 0x24c39d846b151a 0x15c4379862f0bba 0x1f8441f82930a0e)) (q (w 0x294290828d0f92 0x20f4026802b1082 0x20ec04b8003000e 0x21c02680070006) (w 0x1e00380031076 0x3f2015c3211595 0x119c22a404d82ea 0x119c535408786fe))) (q (q (w 0x25e02989608127 0x26629382e910cd 0x221c307824f1449 0x2a3204cc09905d2) (w 0x3ac04040a58726 0xf2c01f83c08103 0x10dc21e800c807f 0x2e61458956815b)) (q (w 0x15c205dc0ed1311 0x54407e40cb93ae 0x3c60e58ad4819b 0x3d60678a4f1329) (w 0x32a081c0590195 0x7b2083c05702e2 0x2954160410993ee 0x43624e81208217)))) (q (q (q (w 0x3f208ac2f31539 0x22a00cc1010032 0x2572045c1d50732 0x14b42ea41198382) (w 0xc04159411d8202 0x49600387ca8243 0x13a2095c50f0ae1 0x2e205bc0b7018e)) (q (w 0x1c43b40b9866e 0x85c19a831c825b 0x39422c413185aa 0x4d605a837281cb) (w 0x113207ac2f301e9 0x28209dc1cf09a2 0x402050c0a70846 0xf2a0a3c9230626))) (q (q (w 0x1744ec40ad815a 0x53e14681fe8293 0x12b2072c38101c9 0x3ba0a8c3db07ca) (w 0x1bb42d940ef8012 0xa5c0784153899e 0x63c413841c81e3 0xd1c13e832e82ab)) (q (w 0x28aa0abc2cd0312 0xdb44bf4159887a 0xa443a3415b84fa 0x496092829a82c3) (w 0x29e0c98291014d 0x52a077c00f01dd 0x52e13d8285065e 0x4d20b1c18b033d)))))) (q (q (q (q (q (w 0x7ac2764135818a 0x5be2ce885882d3 0x25e04b89ad0815 0xb0a0acc51b02b1) (w 0x6440a541738526 0x5de138817c8297 0x96a09dc50b0275 0x143443641798186)) (q (w 0x141c432417b906e 0x12c404f417d90da 0x1d2c06487d88313 0x53e0dd814e832f) (w 0x1efa0ccc19b11a1 0x13820cdc8370a32 0xbcc44f41a38446 0x18340b6866c834f))) (q (q (w 0x18b43cd85db0b6e 0x143c436416d8c52 0x18bc486888c8353 0x73c09586f30dd2) (w 0x5fc39341ab8a1e 0x6be02480710202 0x2043ec813511a1 0xdcc00c81750eda)) (q (w 0x1e1c1968637104a 0x13e43384135867a 0xcb431b84630d5e 0x6ce19e81d30572) (w 0x18bc44d809f0fb1 0x15c452b86f30962 0x12dc0d9409f866e 0x222437584610966)))) (q (q (q (w 0x53a0d9c5710dd2 0x203c11841bd8a3a 0x6ec43284d109c2 0x2fc02486cd03fa) (w 0x1db40ba804d13b2 0x1e1c49187d90102 0xb1c2de86bd0436 0x1bac162820b0652)) (q (w 0x7242b881b30de6 0x22c0008843104a 0xa5c09a41b38f7e 0x2abc15f8a31096e) (w 0x1bcc374862f0b7a 0x6cc00e82530ae2 0x1efc04580011086 0x27c29b8a56826b))) (q (q (w 0x90204fc7bf026a 0xa1c0794135839e 0x12dc3c380d31372 0xfec46e40f38962) (w 0x6a60d487be8367 0x177408080490366 0x275407984610d1a 0x216c06181970eda)) (q (w 0x30e00080f70a0a 0x30c4e384c712a9 0x30e43b885b13ea 0x34c20084bf0135) (w 0xa44047832f0a9e 0x1c9c2828337140e 0x1db40c0880902fe 0x30c0b5878702ea))))) (q (q (q (q (w 0x23e43b800110b6 0x1fc2061c15513e9 0x6ec0be40f392b6 0x1f6406a82f7040e) (w 0x3ce28281c901e6 0x68406a81990fb1 0x2a0401381ff0da2 0x169c341862f01e6)) (q (w 0x216c061876d091a 0x1d2c43b80010a0a 0x9e3f880b1011e 0x9c2cf828d1011) (w 0x216a013c87710b6 0x233a061c87713ea 0x10c0f08155043a 0x1cc01d80ab051a))) (q (q (w 0x21dc000817b02fa 0x3ce061808f0e96 0x111c1b280f902f9 0x1a1c06788b90fb2) (w 0x12dc246846112de 0x58c0c787870eda 0x9c06180f3033e 0x21dc000885b0886)) (q (w 0x40d4808f0e96 0x69409d402790ee 0x3ce1cc88b2811f 0x216a07cc0c9138d) (w 0x254061413b8b3e 0x21b204ac0271086 0x19c41b87f10b72 0x1da061c787096e)))) (q (q (q (w 0x2ec06186d101ae 0x1efc01388430e2e 0x62c0c9811110b6 0x21a432e4077821e) (w 0x12dc4368393075e 0x1c9c391878700b6 0x216c3df81930316 0x1dc233819b106e)) (q (w 0x2b2404a80271086 0x29ac302405b90ee 0x4140138843012a 0x11fc0a9407780b6) (w 0x1c8c4c288a906ca 0x21dc03b88370336 0x216c3938787096e 0x57408281930316))) (q (q (w 0x2543df80271086 0x21da02dcac900b6 0x16c40440778276 0x16e42780e700ee) (w 0x210c03bc027109d 0x3f202dc05b012b 0x18a061c9ad0c22 0x1f5a031c291087e)) (q (w 0x20a082c7cd024a 0x59c4ec40838486 0xe42c6405980b2 0xb740678a448073) (w 0xfb4082410f8ec2 0x4ee1808104824b 0xcd414f836d1369 0x15c449686f282a7))))))) (q (q (q (q (q (q (w 0x2124287800b020a 0x7c43d887e302c7 0x167c2cc87fb109e 0x2c43ee4181908a) (w 0x29844f0836508b6 0xb7428387e30526 0x162c2c785311092 0x22bc5148847020a)) (q (w 0x298c087858e831f 0x1ec20cbc8af020a 0x16f40cb419991ba 0x65e41c85710de6) (w 0x1f8c0cb85071091 0x63e5148847031e 0x43e46e8409021d 0x1cf444282dd0b19))) (q (q (w 0x24b43d887ed021e 0x4142b886f30b7a 0x2124283883913c6 0xa7c0b18198821f) (w 0x63c08785410b12 0x1ec42a7811e821f 0x56c4bf816306da 0x43e08788470a72)) (q (w 0x2a5c01c858911b9 0x43c250849b1406 0x2c082411f831e 0x211c08f87b10552) (w 0x2a5c01c85310a72 0x128424d8a031092 0x2772005c18f021e 0x1f8c0c0800b0692)))) (q (q (q (w 0xe655181048017 0x2c42785991089 0x1fec2cf88448017 0xc2c082410f8016) (w 0x1c2cc8842823f 0x25c412f859682b7 0xb0425883210562 0x18bc37481c9155e)) (q (w 0x15c40dd81bd0de6 0x1b4406e87aa82c7 0x4640a78207007a 0x2a8c10d81630a0a) (w 0xac201ec0070376 0x6840fe82770602 0x1bcc2ee809f035e 0xf40be885b0ae2))) (q (q (w 0x1c02d874b03c6 0x27e003886d0fe2 0xf6003803d0fe1 0x20dc0bd839314d1) (w 0x27e003886d013e 0xf40a7c17d0ae1 0x5c407e85db0de2 0x48405c80b10e4e)) (q (w 0x1db402d874b0602 0x8c3c380070102 0x2c40be805b0e96 0x1c09080eb0eda) (w 0x1ba40c48aae8047 0x27c12e8007029e 0xf40114081807a 0x3744f640238102))))) (q (q (q (q (w 0x20602d846c807b 0x138c27083f70185 0x27c2688036813f 0x1340ba80b313b2) (w 0x2041d1884f10b6 0x1ba42ee86bd1112 0x116454886f30dd6 0x5c05d803110ca)) (q (w 0x275402d874b0886 0xf415a81a10566 0xcb414b82be802f 0xdc25b81cf0216) (w 0x222431e805308c2 0x1ba4018c0bf0c5e 0x15c44ec8ab90de6 0x213c0ba886d0116))) (q (q (w 0x1efc41283a310b6 0x2a40d4805b0e96 0x6840f48108806f 0x1d2c41b805d056a) (w 0x5c368803700b6 0x25c412289d5067a 0x1efc3f881a90566 0x2cc0184017807a)) (q (w 0x2ae412986f30dd2 0x42c00e857113b2 0x5d40a48825039e 0x6a43df886d10b6) (w 0xcc19e805b0e96 0x5e3f8884f002e 0x27543b680eb0565 0x73c00e4017802e)))) (q (q (q (w 0xc600b8876803b 0xce197814b00bd 0xfd201bc29901e1 0xafc2308529019a) (w 0xa4c522889b05e2 0x1a0c2de85dd0c5e 0x324202867b1112 0x14e12e81e0807b)) (q (w 0xb6a02ec39d0781 0x2aa02fc221053e 0x8c00b408180e6 0x1d2a00bc84f012a) (w 0x123c3af402380b6 0x1c422408b8916 0x2a60648404813f 0xf205cc71b0209))) (q (q (w 0xf600180270b3a 0x2ee0018405004d 0xd6415e80370581 0x30e0d08922806f) (w 0x412064c38103b5 0x1c3d840cd8612 0x3fa078c7bd0b86 0x412085c055018a)) (q (w 0x3c43d941219306 0x3ae075810481e3 0x4120a4c1b50209 0xacc082414b856a) (w 0x58e17d8104829f 0x4120c0c3070209 0xadc08240e781ce 0x36606c81048313)))))) (q (q (q (q (q (w 0x41206ac0d50209 0x38c08240dd81ba 0x3b6076810481c7 0x4120c7c1b90209) (w 0x6fc08241978376 0x66e0e081048333 0x71a0cfc29d0385 0xab408241af853a)) (q (w 0x6d645481048367 0x4120dcc97b0209 0xa7410e41bb930a 0x6fe40b8104837b) (w 0x412055c0ab0209 0xa7411241c19266 0x7161ec81048387 0x187a08cc1190209))) (q (q (w 0x285c08241c7853a 0x73646d81048397 0x3ba0e8ca330209 0x16c08240ef853a) (w 0x8e011810480b7 0x41200bc0170209 0xc408240818102 0x416087884c8063)) (q (w 0x267a0ebc00707f1 0x18bc48682bb0ada 0x68a0edc6f30dd2 0x64c09241a38452) (w 0x9e001802683bb 0x79a0edc1cf03b5 0x76c48683210042 0x14ec4e440218dd2)))) (q (q (q (w 0x146c05641db86fa 0x79614f8596815b 0xd8a049c0e10125 0x79e1e583c100ce) (w 0x119c07280d71045 0x73c3c48a4483d3 0xbcc3f781eb8526 0x21ac05887bd0ed6)) (q (w 0xec3bd41ed90ee 0x11442c887703da 0x19c00883c70936 0x29ac04981bb03d2) (w 0x79c21b808707fe 0x35c23380e50a36 0x92c42d41e986fe 0x4424d803b13ea))) (q (q (w 0x3940f3843707fe 0xf1c022808701ae 0xdfc23380670a36 0x843f8403b83d2) (w 0x166443681a90256 0x1f920f6c38f01e2 0x214c3b182f303d6 0xec0f687b310b6)) (q (w 0x441e384790936 0x29ac058809300ce 0x79c21b808707fe 0x7a406b80e50a36) (w 0xee1bf84670376 0xf1c25680730385 0xffc01d836307d2 0x21c072851b03ce))))) (q (q (q (q (w 0x35c23381bb0126 0x14e40b4403b86fe 0x7944fa4067895a 0xbcc0b88014810f) (w 0x216c3b1871d0e7e 0x1fba043c1a1010e 0x1dac0ba82f3028e 0x21c3a4887710b2)) (q (w 0x230c48d85550342 0x10fc024851b0076 0x9403a837f013a 0x11e424d8a6b0162) (w 0xffc21f843700ce 0xec1bf83c70782 0x54411d40758a36 0x43c03ac075000e))) (q (q (w 0x960128a6a810f 0x1d604380751099 0xec03a80ef14d5 0x17203ac37f08aa) (w 0x208a02ec011086e 0x13b42ae835713ea 0x5041b186e70782 0x129453580db028a)) (q (w 0x28fc251849d00ba 0x21e1bf851b00ea 0x127404380250159 0x961bf8075147e) (w 0x1d601280eb14d5 0xf741f1806708a9 0xdfc01281cb0a36 0x10f401f406780ea)))) (q (q (q (w 0x7141bf806700ba 0x1cfa02ec51b004a 0x7944034067800a 0x21e43b88590b3a) (w 0x1c9c0d481770f7d 0x166401880231012 0x12c08340938342 0x2b63b1871d0f66)) (q (w 0x155404380670126 0x246c27681d1032e 0x2c423c803f087e 0x9bc1f48a6b08aa) (w 0x72c03a81c500ba 0x146c01d837f004a 0x166401889f4804b 0x21b411387f08063))) (q (q (w 0xfe07885990062 0xfc02ec007021d 0x165c2aa84ec807f 0x1d614f88dc80cf) (w 0x12fc0ca813f0e25 0x1d4033835508f2 0xec4fa828d053e 0xfc04e843f0a36)) (q (w 0x10f421b809b06fe 0x1d8a01fc05d0b32 0x2c40608713093a 0x271a043c03b0e7e) (w 0x12c4107877d02ce 0x2ac14f808700ce 0xdfc04e859b0ffa 0xec39f83bd0a36)))))))) (q (q (q (q (q (q (q (w 0x211421f871d122a 0x10dc01f809f10b6 0x1df2049c025087a 0x2b4065810d02ce) (w 0x12c38e87b300ae 0x127404487628157 0x177405580b10e26 0x2454429812b0de6)) (q (w 0x10fc38e87b300ae 0x10f421b803f0e7e 0xe201fc0930076 0x1863fe822100c2) (w 0x57c38e808d0ef9 0xbcc030815d02e2 0x88401c803b0e7e 0x146c14685650a9e))) (q (q (w 0x1863fe837f013a 0x57407e84b1112d 0xcbc091835308fa 0x21c0308763093a) (w 0x15942a782210072 0x166c3fe828d053e 0xec39f803f0a36 0x27404f885b108a)) (q (w 0xa34396403986fe 0x216c28d859b0ffa 0xa340ac4061813e 0x166c54587fc810f) (w 0xe403089150a76 0x27c42d803f0a36 0x14f40cc84f08073 0x6ac1e4810880c3)))) (q (q (q (w 0x1f94429804b039e 0x1ecc01f84f30342 0xe61bf851b0072 0x1664018822710d9) (w 0xc601c800701e2 0x43a044c37f13c9 0xb7402f40318062 0x1db40ba80c1017a)) (q (w 0x2aba046c49d08f6 0x188c2ed80fd099a 0x1c4c05888d10c3a 0x159404d854f011a) (w 0x16644fa828d0e5a 0xdfc04e8039007e 0x65c0d0810f000e 0x76c018851b1236))) (q (q (w 0xec0878007000a 0x22409940058072 0xfe2ab834e8063 0x1600280310071) (w 0xc6002877b10b1 0x246a01cc0dd0295 0x140b7408d8a36 0x26e14f877a8127)) (q (w 0x165c276813b007d 0x12c425b878501a6 0xdfc28d80610136 0xfe0028859109a) (w 0x8ec02080830145 0xa441e285670e5a 0x2a9408087250092 0x146c0978175112e))))) (q (q (q (q (w 0x225c5524041909a 0x334041c1610e4a 0x201c01f80410ed6 0x26c452819b0126) (w 0x18404681970f7a 0x2164426837f0a36 0xe8c2218025000a 0x133c01f877a8083)) (q (w 0x1774358817f0856 0x10421f8725154a 0x216404681970f7a 0x110c1d18005114a) (w 0x3ac3b5403f804a 0xfc23f848f0e26 0x2134096800510b2 0x1c426403f800a))) (q (q (w 0x1863bd88768083 0x1cdc197827d0665 0x2f43f74093893a 0x24c3b581750182) (w 0x229428d81db00c2 0x22442c84430746 0xb7401f8025000a 0xdfc29e84ec80c3)) (q (w 0x30405e40938a36 0x1fbc04dc17505e6 0x27643b849d0ed6 0x1ef414880e90029) (w 0xbcc060808702b2 0x21643b584ad02ea 0x20c3de401590ee 0x1cb42cb828d0962)))) (q (q (q (w 0x5425187370a9a 0x146c049829f013a 0x216422183a3114a 0x14044803f109a) (w 0x2340d08061004a 0x216404488770ef6 0x1863898015800a 0x1442680310259)) (q (w 0x1e140a180328063 0x1dac02483530e4a 0x5740bf816b0642 0x2f440c804d01fe) (w 0x2c415586230bb6 0x226c18280fc8067 0x1874311888f0bb6 0xa4c01982a705ba))) (q (q (w 0x229438980b10fde 0x68442c84430746 0xfc0128005002a 0x2b3a012c031051a) (w 0xc843f78293158a 0x8cc0e3834e8067 0x2c40cf886b0066 0x5401287bd0e26)) (q (w 0x1401f81a10062 0x140168712800b 0x1628d891b002a 0x5641a88791099) (w 0x226a012c0070209 0x2c426402d8652 0xc610380f08017 0x3c2019c8dd01e1)))))) (q (q (q (q (q (w 0x65c078403f851a 0x20e2cc805a809b 0x65c28e806b040d 0x52403a406b837e) (w 0x20c41d800107ce 0x107c22040758016 0x21042cc883a8107 0x159454b8440810f)) (q (w 0x7741eb854f0802 0x10bc45e40898a0a 0x12dc12887251112 0xd543c2815d0326) (w 0xa7c13e800b11ca 0x216441a808b0276 0x47c02d8181019a 0x4ea046c443029e))) (q (q (w 0x234000829f0112 0x53c0b181810016 0x159428d83a08113 0x1a9c267842b0ac6) (w 0x7cc3c282511112 0x2944472815d0962 0xa7c1eb81250a9e 0x2c42c808b0276)) (q (w 0x16c0b18181019a 0x12a045c443023e 0x153c16880810b32 0x141408f805b0276) (w 0x22c00083d70302 0x53c0b1800b0112 0x110403080868097 0xb442008565152e)))) (q (q (q (w 0x4ec14f81dd0a9e 0x53c08f805b0302 0x53c0b183d70096 0xeec0da808680c3) (w 0x7cc54b81b10882 0xe84273814a810f 0x29440f980870ac6 0x4ec14f81dd0a9e)) (q (w 0x53c08f805b0302 0xf5c47280610096 0x218a025c14f02c6 0x62c092405b800a) (w 0x222412880618f0a 0x2c442c80bb0cf6 0x2043c00b0096 0x3c400580870a1e))) (q (q (w 0x234c0ad883a8113 0x39c00580890117 0x22c00540898096 0x21a045c04b01ce) (w 0x6cc045800300ea 0x39c0058521120a 0x22404080730096 0x1940cb89048007)) (q (w 0x428280d11212 0x38c00588350d6e 0x22c001804b01aa 0x218c146806a8007) (w 0x1444286850901e2 0x403040658006 0x222443c84b700ca 0x12c05880bb0cf6))))) (q (q (q (q (w 0x12e001800b0116 0xc02580af10b1 0x214a001c00b0116 0x2c01380030b32) (w 0xe045800310d6 0x214a005c39310a5 0x2c22f84b10042 0x2a1c37488890a32)) (q (w 0x12e14f83528017 0x18636b80070da1 0x156a032c52101e1 0x634031406b8006) (w 0x1d6054802680c7 0x3ca040c3351479 0x5e4013408783aa 0x9c28481828113))) (q (q (w 0xa0c078408b86d6 0x24e0a480f0811b 0x3c204ec28b01e1 0x1bc07840a38a3a) (w 0x1c603880f080df 0x3c2039c07301e1 0x63c078406980d2 0x2ae0db80f08153)) (q (w 0x3c2036c06d01e1 0x7f407840ad83fe 0x2c610280f0815f 0x77a05dc20101e1) (w 0x166403040cb83c6 0x34602684f280c3 0xf1a055c0ab1019 0x552069c07300ca)))) (q (q (q (w 0x18437340d5807e 0x34e23380d280c3 0xb02030c0611045 0x1e6454d802b8056) (w 0x19401840d7839e 0x6c15340db807e 0xc200dc0c501fe 0x119c064408d811a)) (q (w 0xa43f740098012 0x31641a884d10d6 0x1cc2cd89070225 0x32604f885b01c2) (w 0x73c2c1865f12b5 0x32442987e50552 0x27c42d803b10a2 0x376002882a8193))) (q (q (w 0x386231841308c1 0x214401d800b1055 0x441d87e502e6 0x243437986070a1e) (w 0x214c001812b0dd2 0x29a442c400b90b2 0x2392071c8530726 0x33c4be40e5807e)) (q (w 0x1d8c0d0899505e6 0xfc41d81550062 0x216c28281370076 0x1cc0018859013e) (w 0x6840ce403b8016 0xc4149857105e6 0xfc03287e50ec6 0x441d88b10192))))))) (q (q (q (q (q (q (w 0x216c41580730076 0x2c0018859013e 0x2c28680e28017 0x216c125885910a6) (w 0x372005c859013e 0xee42981370a1a 0x13414980df11f5 0xd941da80310342)) (q (w 0xa7c03340c98016 0xfc3f280c90156 0x11f417e84aa80cf 0x1a4030812700be) (w 0x13ac11083830062 0x159c2a784250a7a 0x27c41d80670aca 0x2454422800b08d6))) (q (q (w 0x17e01f872d02b2 0x141409b803b0b26 0x19e28285650ffa 0x2ae2cd809f10b5) (w 0x2ac3fe803f00ce 0x3e40684067808e 0x83c39f877d02ce 0x20ec02f800b0962)) (q (w 0x141409b803b108a 0x1c7421e80ab0ffa 0x17e0238067087e 0x211441d80c90fc9) (w 0x11c01f81370076 0x1ff4282806700be 0x1434429403b8156 0x2ea01dc03b1056)))) (q (q (q (w 0x18ec03282f10186 0xca441580b50092 0x194c02c8ab913b2 0x5841a9871d02ba) (w 0xc8401f81c9049a 0x226c113895b0036 0x177431788551026 0x1bcc2de81a70ec6)) (q (w 0x2ae200dc2930ae2 0xa7c0ae80930242 0x1cfc01f834f024a 0xac55740478006) (w 0x1ba40e7801d0c5e 0x6c2b880470de6 0x2c39f88530fca 0x604164813a8037))) (q (q (w 0x1941868763022a 0x1442880d7007e 0x16f448683931056 0x1bcc3748a8d0c5e) (w 0x441d88530ae2 0x216c00d800b0e7e 0xec04f88450fca 0x405587fc8003)) (q (w 0x1742cc80768003 0x7244ad400b8002 0x15c4379862f0162 0x141c01f806500d2) (w 0x21b400b87f110ca 0x12dc01a401b800a 0x20dc28681050726 0x1c9a00ec8430036))))) (q (q (q (q (w 0x5740c680c10206 0x5c1aa874b0eda 0x1e1c19b88e502ae 0x20dc01f850d003a) (w 0x16644fa88430036 0x35a00dc59910da 0x1bcc374862f121a 0x8200ec7f11522)) (q (w 0x1fc42b886e900fa 0x219400288370726 0x210c082801d803a 0x21b400d850f0b32) (w 0x402e85990016 0x21b4287801c8017 0x166402e81051086 0x1742cc80770002))) (q (q (w 0x294087401b8002 0x21b42cc88370ae2 0x762cc850500ca 0x860be800502f5) (w 0x142b284010105 0xc340c8854f14a2 0x2f4060876d065e 0xd3c1aa82dd02ba)) (q (w 0x12402980b08057 0x18b40b585db0202 0xc8419b889b0f0e 0x743f8803f0056) (w 0x2c00d80771086 0x42cc805d13ea 0x1744fa8599002e 0x6f404040178002)))) (q (q (q (w 0x1fc40108ac6803b 0x1ac1a783210b32 0x27d400d803f002e 0xae02e80010b32) (w 0x19941d78393021d 0x1bc39185710de2 0x166441b886d0092 0xd40f080ae806b)) (q (w 0x55400e850500ca 0xd201dc9f5007e 0xec01880730042 0xee4fa803f0b32) (w 0x68428280790fe1 0xd40f080b0808f 0x7401082dd008e 0x1d2c01d803f02aa))) (q (q (w 0x2c00d801700d6 0x166402e89f50056 0x240d740218002 0x11c010800500e6) (w 0xac16e803b0472 0x1ac00d874b0016 0x44fa8599002e 0x166402e809500ba)) (q (w 0x3403040018002 0xc2005c0130022 0x232006c237047a 0x1c401840118126) (w 0x12fc0ca4013813a 0x10042b2800b087e 0x4ec098854f14a2 0x47c001872d024a)))))) (q (q (q (q (q (w 0xcac2d54017819a 0x207a00dc0370652 0x8616082bf052e 0xae032807306f5) (w 0x2a01ac0a310c5 0x1daa005c4a3093a 0x4b4426403782ae 0x1fbc04d80368077)) (q (w 0x213400388770e92 0x264201bc80710b2 0x46c08b83f3085a 0x123c09c813d099e) (w 0x154003887705e6 0x208406080fb00a2 0x12dc3a4816b10de 0x11e42680370f0a))) (q (q (w 0x6840d680350175 0x18ec43b82f11246 0x74c02480b51472 0x220407e810b0392) (w 0x2084149802d1276 0x12dc3a4816b10de 0x21341c980370f0a 0x1dac3f78807007e)) (q (w 0x1d455d8841008e 0x16f42f288b90d4e 0x1a1c444862f0bba 0x1d2443580150d1a) (w 0x213401b8785096e 0x12dc44b4035906a 0xbc40d68922808f 0xb444d832b0c76)))) (q (q (q (w 0x1874128868d0c5e 0x3f400c80b500f6 0x14431803b008e 0x2084149803d1082) (w 0x1e143a4816b10de 0x21344358035006e 0x21aa016c8590fde 0x1041fc40298052)) (q (w 0xb401bc859006b 0xa7a01ec0e5005b 0x28540538355047e 0x10ac21787250326) (w 0x5444486a7099e 0x10641a803f10d6 0x1a9c444801510d5 0x1bc392842f099e))) (q (q (w 0xb424781650082 0xf43c284b7106a 0x3543b54015909a 0x11f200ac02d002a) (w 0x4a408880d308a6 0x7840078043008a 0x8e42b0834f0b2a 0x240d78219001a)) (q (w 0x119c002802b0e6e 0x1cb403980310162 0x35400e8065007e 0x28d44204009805a) (w 0x3543b5848f0012 0x544728785096e 0x201c016884d007e 0x2132004c03b0af6))))) (q (q (q (q (w 0x2102006c83503b2 0xa4c09a80f500b6 0x23943b587ef04ce 0x165c435854902ae) (w 0x12c425b8785066e 0x36006802d109a 0xa4c42681cf1271 0x24006886b0fde)) (q (w 0x250a004c8070076 0x3625b8785066e 0x2642681d70011 0x3e25c811b0405) (w 0x182004c00910b1 0x2200ac06d00d2 0x28400540098002 0x2e03f8289029a))) (q (q (w 0x1d2200ec0010075 0x4403402b8002 0x3e243800e805b 0xda00ec59d0039) (w 0x2401c40378002 0xc416c80ac8073 0xe4051803f0232 0xdc4038009009a)) (q (w 0x38411740398002 0x195c2058a3108c6 0xa4082403b86b2 0x1441a80390053) (w 0x1600087ef0002 0x43a48003100d 0xf600481d08073 0x76004801d0071)))) (q (q (q (w 0x3340e081b900c1 0x1a401740398012 0xfc0c480310072 0x28c0268005019a) (w 0x9c426402f8012 0xbc40380318b3a 0x2102017c0051082 0xc600080050062)) (q (w 0x5ac392878f0f09 0x584392403982fe 0x175401e8aa5053e 0x146c426800d155e) (w 0x20d201ec009019a 0xc4403803d0052 0x43f7801d005e 0x5d4044884c8053))) (q (q (w 0xa43b580051082 0x2102002c001003a 0x240a7401d8002 0xbe00481888053) (w 0x3b2018c00901d5 0x2408f403d8012 0x10e004813a8083 0x492022c0090171)) (q (w 0x240e640478012 0x8e0048022809b 0x332028c00901b1 0x2400140538012) (w 0x15600480a88007 0x5a02cc0090125 0x2400840178012 0x4600088588013))))))))) (q (q (q (q (q (w 0x43f74005800a 0x176001802a80b7 0xba019c0410065 0xf6030803d00aa) (w 0xa602980310051 0x218a01ec04d0079 0x13c05b40418002 0x1d22026c899138e)) (q (w 0x102027c8070006 0x940114041800a 0x962ce80108047 0x36a02ac00110d5) (w 0x2414f4015802a 0x5c01e834f00d2 0x201c41a803f00ca 0x2600e80370002))) (q (q (w 0x472019c1530065 0x26201ec3a3010a 0x1a9c4f384cf085a 0x222435e800f0d8e) (w 0x12dc44186870d12 0xe4c01e818d0f0a 0x57443184d10a12 0x21dc4358005091e)) (q (w 0x2134014876b0066 0x40278807008e 0x740048359006e 0x1440ca40098022) (w 0x16400a8013005e 0x5c1a7829f066e 0x11c02780f700ca 0xdc0008807007e)))) (q (q (q (w 0x20d4045886a801f 0x240008863001e 0x26000884d000a 0x73c16083eb0041) (w 0x94016400f8012 0x10a008c05d0046 0x4e3c7818d030a 0x5600480050089)) (q (w 0x644148800b0095 0x2a9408087250092 0x2402980390062 0x2e029800d112e) (w 0x21ac0c38aaf0d75 0x244318535034a 0x2ad400d400d800a 0x2443784b7001a))) (q (q (w 0x340098784801b 0x10fc04b870b0b42 0x1c9405980bf0092 0x26b400c80fd0202) (w 0x2c3b58175154a 0x2e0048011100e 0x3c0d18535011d 0x1ec435850b09a2)) (q (w 0x223c486800710ee 0x2c2eb85d50d7a 0x4400a8359006a 0x14004886310de) (w 0x442c80010fde 0x140008834800b 0x3140044005803a 0x1400083a3000f))))) (q (q (q (w 0x216401a8806800b 0xe5c0b6400b8002 0x14285801f15a2 0x1b6c239400d8012) (w 0x1a24026832b0d8e 0x94425b816b001a 0x24285801f072e 0x31c01d400d800a)) (q (w 0x223c444821104d6 0x5fc2ea85d9129e 0x140048aa500ae 0xe001800a801f) (w 0xa4406580910085 0x1c9403183370f1e 0x122c006800f0f0a 0x443781cf06b2))) (q (w 0x13442858087004e 0xe8c01581050082 0xc00280090016 0x1c02a800110b2) (w 0x5b0002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h11 h28 h41 h44 h58 h64 h81 h92 h112 h120 h123 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4072 u115 115),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1038,(R u101 Z1934 101),Z3509⟩,⟨(R Z296 u69 69),Z1219,Z2330,Z3713⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z1532,(R Z2618 u59 59),Z3874⟩,⟨Z796,Z1753,(R u64 Z3172 64),(R Z3974 u115 115)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4097 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1987 101),Z3568⟩,⟨Z400,Z1305,Z2372,Z3755⟩,⟨Z648,Z1553,(R u120 Z2692 120),Z3912⟩,⟨Z883,(R (R Z1817 u107 107) u115 115),(R u64 (R (R Z3286 u56 56) u63 63) 64),Z4013⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4121 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),(R Z2059 u112 112),Z3613⟩,⟨Z471,(R (R (R Z1366 u11 11) u28 28) u59 59),(R u127 Z2428 127),Z3783⟩,⟨Z710,Z1614,(R u120 Z2794 120),Z3932⟩,⟨Z929,Z1865,Z3351,(R Z4034 u91 91)⟩⟩,⟨⟨⟨Z164,Z4143,Z164,Z164⟩,(R u85 Z1170 85),(R (R (R (R Z2193 u11 11) u41 41) u44 44) u59 59),Z3654⟩,⟨Z498,Z1503,(R Z2563 u58 58),Z3833⟩,⟨Z779,(R u101 (R u65 Z1692 65) 101),(R (R u120 Z2907 120) u128 128),(R Z3951 u107 107)⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),(R u101 Z1892 101),Z3449,(R Z4054 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4077,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1044 21),(R u101 Z1940 101),Z3517⟩,⟨(R Z323 u5 5),(R u120 Z1224 120),Z2340,Z3721⟩,⟨Z604,Z1538,Z2650,Z3888⟩,⟨Z806,Z1760,Z3204,Z3981⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4103,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1080 21),(R u101 Z1999 101),Z3574⟩,⟨Z406,(R Z1313 u58 58),(R Z2377 u112 112),Z3759⟩,⟨(R Z665 u69 69),Z1565,(R u37 (R u21 Z2719 21) 37),Z3918⟩,⟨Z898,Z1825,Z3319,Z4020⟩⟩,⟨⟨⟨Z141,(R (R Z4126 u107 107) u115 115),Z141,Z141⟩,(R u21 Z1131 21),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3620⟩,⟨Z475,(R u21 Z1452 21),Z2439,Z3791⟩,⟨Z720,Z1635,Z2806,(R Z3937 u124 124)⟩,⟨Z936,Z1869,Z3388,Z4039⟩⟩,⟨⟨⟨Z177,(R Z4149 u115 115),Z177,Z177⟩,Z1187,(R (R (R Z2270 u107 107) u112 112) u124 124),Z3661⟩,⟨Z502,Z1511,Z2583,Z3858⟩,⟨Z783,Z1724,(R u57 Z2923 57),Z3955⟩,⟨Z995,(R u101 Z1898 101),Z3467,(R (R Z4058 u91 91) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4084 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1052 21),(R u37 Z1962 37),Z3524⟩,⟨Z334,(R u120 Z1228 120),Z2346,Z3742⟩,⟨(R Z615 u92 92),Z1542,Z2657,Z3897⟩,⟨Z817,Z1770,(R (R Z3210 u122 122) u128 128),Z3990⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4108,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),(R Z2032 u56 56),Z3598⟩,⟨Z459,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2382,Z3764⟩,⟨Z677,(R u127 Z1583 127),Z2753,Z3923⟩,⟨Z906,(R Z1844 u44 44),Z3325,(R Z4024 u107 107)⟩⟩,⟨⟨⟨Z150,(R Z4133 u112 112),Z150,Z150⟩,(R u21 Z1143 21),Z2156,Z3641⟩,⟨Z479,(R u21 Z1462 21),(R u57 Z2490 57),Z3818⟩,⟨Z734,(R (R Z1655 u92 92) u128 128),(R u120 Z2842 120),Z3943⟩,⟨Z946,(R u37 Z1876 37),Z3412,(R Z4043 u115 115)⟩⟩,⟨⟨⟨Z186,(R Z4157 u124 124),Z186,Z186⟩,Z1199,(R u37 Z2278 37),Z3668⟩,⟨Z539,Z1518,(R Z2590 u113 113),Z3863⟩,⟨Z788,Z1729,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3964⟩,⟨(R Z1015 u28 28),(R u37 Z1907 37),Z3489,(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4088,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1062 85),(R u37 Z1972 37),Z3559⟩,⟨Z370,(R u57 Z1251 57),Z2354,Z3749⟩,⟨Z621,Z1546,Z2667,Z3906⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,(R u64 Z3276 64),Z4001⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4114 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1107 85),Z2044,Z3609⟩,⟨Z465,Z1352,Z2395,Z3774⟩,⟨Z694,(R u127 Z1595 127),(R u120 Z2790 120),Z3928⟩,⟨Z923,Z1859,Z3335,Z4028⟩⟩,⟨⟨⟨Z159,(R (R Z4138 u112 112) u124 124),Z159,Z159⟩,(R u85 Z1157 85),(R (R Z2167 u105 105) u122 122),Z3647⟩,⟨Z491,(R u85 Z1487 85),Z2551,Z3823⟩,⟨(R Z749 u11 11),Z1659,(R u120 Z2892 120),Z3947⟩,⟨Z959,(R u37 (R Z1888 u5 5) 37),Z3436,Z4048⟩⟩,⟨⟨Z261,(R u120 Z1215 120),(R u101 Z2304 101),Z3696⟩,⟨Z576,Z1524,Z2610,Z3868⟩,⟨Z792,Z1735,(R Z3129 u63 63),Z3970⟩,⟨Z1027,(R u37 Z1912 37),Z3496,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4073,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1039 u92 92),(R u101 Z1936 101),Z3512⟩,⟨(R Z298 u69 69),(R u120 Z1221 120),Z2335,Z3715⟩,⟨(R (R Z591 u28 28) u44 44),Z1533,(R Z2619 u59 59),Z3875⟩,⟨Z800,Z1754,(R u64 Z3173 64),Z3975⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4098 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1077 21),(R u101 Z1988 101),Z3569⟩,⟨Z402,(R (R Z1310 u28 28) u58 58),Z2373,Z3756⟩,⟨Z654,Z1554,(R (R Z2697 u115 115) u124 124),Z3913⟩,⟨Z894,Z1818,(R u64 (R (R Z3288 u56 56) u63 63) 64),Z4017⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4122,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),Z2117,Z3614⟩,⟨Z472,(R (R Z1367 u11 11) u59 59),(R (R Z2430 u107 107) u112 112),Z3784⟩,⟨Z714,(R u64 Z1626 64),Z2796,(R Z3933 u115 115)⟩,⟨(R Z930 u81 81),Z1866,Z3359,Z4035⟩⟩,⟨⟨⟨Z174,(R Z4145 u124 124),Z174,Z174⟩,(R u85 Z1171 85),(R (R (R (R Z2194 u11 11) u41 41) u44 44) u59 59),Z3656⟩,⟨Z499,Z1506,(R Z2565 u58 58),Z3835⟩,⟨Z780,(R u101 (R u65 Z1698 65) 101),(R (R u120 Z2909 120) u128 128),(R Z3952 u112 112)⟩,⟨Z989,(R u101 Z1894 101),Z3456,(R (R Z4055 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4080,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1046 21),(R u101 Z1941 101),Z3519⟩,⟨(R Z326 u5 5),Z1225,Z2341,Z3722⟩,⟨Z609,Z1539,Z2651,Z3891⟩,⟨Z809,Z1761,(R (R (R Z3205 u122 122) u125 125) u128 128),Z3983⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4105 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),Z2011,Z3577⟩,⟨(R u1 Z414 1),(R (R Z1314 u28 28) u58 58),(R Z2378 u112 112),Z3760⟩,⟨(R Z666 u69 69),Z1570,(R u37 (R u21 Z2720 21) 37),Z3919⟩,⟨Z899,(R Z1839 u44 44),Z3321,Z4021⟩⟩,⟨⟨⟨Z147,(R Z4128 u107 107),Z147,Z147⟩,(R u21 Z1133 21),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3632⟩,⟨Z476,(R u21 Z1456 21),(R u64 Z2443 64),Z3810⟩,⟨Z721,Z1646,(R (R Z2830 u56 56) u63 63),Z3938⟩,⟨Z941,Z1870,Z3399,(R Z4040 u107 107)⟩⟩,⟨⟨⟨Z181,(R (R Z4151 u115 115) u124 124),Z181,Z181⟩,Z1188,(R (R (R Z2272 u107 107) u112 112) u124 124),Z3663⟩,⟨Z504,Z1512,Z2586,Z3859⟩,⟨Z784,Z1726,(R u57 Z2925 57),(R Z3958 u124 124)⟩,⟨(R Z1011 u28 28),(R u101 Z1901 101),Z3469,(R Z4059 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4085 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1057 21),(R u37 Z1969 37),Z3525⟩,⟨Z343,(R u57 Z1239 57),Z2347,Z3745⟩,⟨(R Z617 u92 92),Z1543,Z2661,Z3898⟩,⟨Z820,Z1773,(R u127 (R u123 Z3254 123) 127),Z3993⟩⟩,⟨⟨⟨Z88,Z4109,Z88,Z88⟩,(R u85 Z1103 85),(R Z2034 u56 56),Z3601⟩,⟨Z460,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2383,Z3765⟩,⟨Z681,Z1587,Z2770,(R Z3924 u91 91)⟩,⟨Z908,Z1855,Z3327,(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z155,(R (R Z4134 u112 112) u115 115),Z155,Z155⟩,(R u21 Z1144 21),Z2161,Z3642⟩,⟨Z480,(R u21 Z1467 21),Z2511,Z3820⟩,⟨Z744,(R Z1656 u128 128),(R u127 Z2852 127),Z3944⟩,⟨Z954,(R u37 Z1879 37),Z3415,Z4044⟩⟩,⟨⟨⟨Z187,Z4158,Z187,Z187⟩,(R Z1205 u56 56),(R u37 Z2284 37),Z3670⟩,⟨Z543,Z1519,(R (R Z2591 u113 113) u122 122),Z3864⟩,⟨Z789,Z1730,(R u57 Z3111 57),(R Z3965 u91 91)⟩,⟨Z1016,(R u37 Z1909 37),Z3491,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4089 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1064 85),(R u37 Z1973 37),Z3560⟩,⟨Z375,Z1256,Z2361,Z3750⟩,⟨Z622,Z1547,(R u120 Z2685 120),(R Z3908 u107 107)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1788,(R u64 Z3277 64),(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4115 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),(R u120 Z2047 120),Z3610⟩,⟨Z466,(R (R Z1363 u28 28) u59 59),Z2400,Z3775⟩,⟨Z695,(R u127 Z1599 127),(R u120 Z2791 120),Z3929⟩,⟨Z924,Z1861,Z3337,Z4029⟩⟩,⟨⟨⟨Z160,(R Z4139 u112 112),Z160,Z160⟩,(R u85 Z1159 85),(R (R Z2168 u105 105) u122 122),Z3651⟩,⟨Z492,(R (R Z1496 u89 89) u125 125),Z2557,Z3824⟩,⟨Z773,(R u37 (R u1 Z1666 1) 37),(R u120 Z2898 120),Z3948⟩,⟨Z962,(R u101 Z1889 101),Z3437,(R Z4050 u91 91)⟩⟩,⟨⟨Z262,Z1216,(R u101 Z2311 101),Z3707⟩,⟨(R (R Z587 u11 11) u44 44),Z1527,Z2613,Z3870⟩,⟨Z793,Z1749,Z3158,(R Z3971 u107 107)⟩,⟨Z1031,(R u37 Z1913 37),Z3500,(R Z4069 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4074,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1040 u92 92),(R u101 Z1937 101),Z3514⟩,⟨Z305,Z1222,Z2336,Z3716⟩,⟨Z598,Z1536,Z2647,Z3881⟩,⟨Z801,Z1755,Z3178,(R Z3978 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4099,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1078 21),(R u101 Z1996 101),Z3570⟩,⟨Z404,(R (R Z1311 u28 28) u58 58),Z2374,Z3757⟩,⟨Z660,Z1558,(R u37 (R u21 Z2710 21) 37),(R Z3915 u124 124)⟩,⟨Z896,Z1819,Z3317,(R Z4018 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4124 u107 107) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2135,Z3615⟩,⟨Z473,Z1447,Z2437,Z3786⟩,⟨Z716,(R Z1627 u28 28),Z2797,Z3934⟩,⟨(R Z932 u81 81),Z1867,Z3372,Z4037⟩⟩,⟨⟨⟨Z175,Z4146,Z175,Z175⟩,Z1180,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3658⟩,⟨Z500,Z1507,(R Z2567 u58 58),Z3841⟩,⟨Z781,Z1712,(R (R u120 Z2910 120) u128 128),Z3953⟩,⟨Z990,(R u101 Z1895 101),Z3458,(R (R Z4056 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4081,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1048 21),Z1958,Z3521⟩,⟨Z331,(R u120 Z1226 120),Z2342,Z3724⟩,⟨(R Z612 u92 92),Z1540,Z2655,Z3892⟩,⟨Z811,Z1763,(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z3985 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4106,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1082 21),Z2016,Z3578⟩,⟨(R (R Z429 u11 11) u41 41),Z1331,(R Z2379 u112 112),Z3762⟩,⟨(R Z668 u69 69),(R Z1577 u63 63),(R u101 (R u85 Z2736 85) 101),Z3920⟩,⟨Z901,(R Z1842 u44 44),Z3322,Z4022⟩⟩,⟨⟨⟨Z148,(R (R Z4130 u107 107) u124 124),Z148,Z148⟩,(R u21 Z1140 21),(R (R Z2143 u44 44) u58 58),Z3635⟩,⟨Z477,(R u21 Z1458 21),(R u64 Z2445 64),Z3816⟩,⟨Z723,(R Z1653 u92 92),(R u127 (R u120 Z2840 120) 127),Z3940⟩,⟨Z944,(R u37 Z1873 37),Z3408,(R Z4041 u112 112)⟩⟩,⟨⟨⟨Z183,(R Z4152 u115 115),Z183,Z183⟩,Z1193,(R (R (R Z2274 u107 107) u112 112) u124 124),Z3665⟩,⟨Z505,Z1514,(R (R Z2588 u113 113) u122 122),Z3861⟩,⟨Z786,Z1727,(R u57 Z2927 57),Z3959⟩,⟨(R Z1013 u28 28),(R u101 (R Z1904 u69 69) 101),Z3470,(R Z4060 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4086 u112 112),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),Z3545⟩,⟨Z345,(R u57 Z1245 57),Z2348,Z3746⟩,⟨Z618,Z1544,Z2662,Z3903⟩,⟨(R Z825 u112 112),Z1774,(R u127 Z3257 127),Z3995⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4111 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1104 85),(R Z2035 u56 56),Z3606⟩,⟨Z462,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2387,Z3767⟩,⟨Z683,(R u127 Z1588 127),Z2771,Z3925⟩,⟨Z920,Z1857,Z3328,Z4026⟩⟩,⟨⟨⟨Z156,(R Z4135 u112 112),Z156,Z156⟩,(R u21 Z1145 21),(R (R Z2164 u105 105) u122 122),Z3644⟩,⟨Z488,(R u85 Z1475 85),Z2541,Z3821⟩,⟨(R Z745 u11 11),(R (R Z1657 u92 92) u128 128),(R u120 Z2888 120),(R Z3945 u91 91)⟩,⟨Z956,(R u37 Z1882 37),Z3432,Z4045⟩⟩,⟨⟨⟨Z188,Z4159,Z188,Z188⟩,(R Z1206 u56 56),(R u37 Z2290 37),Z3689⟩,⟨(R (R Z564 u91 91) u107 107),Z1520,(R (R Z2592 u113 113) u122 122),Z3866⟩,⟨Z790,Z1732,(R u57 Z3112 57),Z3966⟩,⟨Z1018,(R u37 Z1910 37),Z3493,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4090 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1066 85),(R u101 Z1985 101),Z3563⟩,⟨Z376,Z1288,Z2362,Z3752⟩,⟨(R Z642 u5 5),Z1550,(R u120 Z2686 120),(R Z3909 u112 112)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1798,(R u64 Z3280 64),Z4006⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),(R u120 Z2049 120),Z3611⟩,⟨Z469,(R (R (R Z1364 u11 11) u28 28) u59 59),(R Z2406 u63 63),Z3776⟩,⟨Z697,Z1606,(R u120 Z2792 120),(R Z3930 u107 107)⟩,⟨Z925,Z1862,Z3339,(R Z4031 u124 124)⟩⟩,⟨⟨⟨Z161,(R Z4141 u115 115),Z161,Z161⟩,(R u85 Z1166 85),(R Z2169 u122 122),Z3652⟩,⟨Z495,Z1500,Z2560,Z3825⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R u120 Z2901 120),Z3949⟩,⟨Z968,(R u101 Z1890 101),Z3439,(R Z4052 u91 91)⟩⟩,⟨⟨(R Z272 u5 5),(R u120 Z1217 120),(R (R Z2325 u105 105) u125 125),Z3708⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z1529,(R Z2615 u59 59),Z3871⟩,⟨Z794,Z1750,(R u64 Z3162 64),(R Z3972 u112 112)⟩,⟨(R Z1036 u92 92),(R u101 Z1932 101),Z3505,(R Z4070 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4076 u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1041 u92 92),(R u101 Z1939 101),Z3515⟩,⟨Z317,(R u120 Z1223 120),Z2339,Z3718⟩,⟨Z602,Z1537,Z2649,Z3887⟩,⟨Z804,Z1758,(R Z3183 u58 58),Z3979⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4100,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1079 21),(R u101 Z1997 101),Z3572⟩,⟨Z405,(R (R Z1312 u28 28) u58 58),Z2375,Z3758⟩,⟨Z663,Z1559,(R u37 (R u21 Z2716 21) 37),Z3916⟩,⟨Z897,Z1822,Z3318,Z4019⟩⟩,⟨⟨⟨Z139,(R Z4125 u107 107),Z139,Z139⟩,(R u21 Z1130 21),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3619⟩,⟨Z474,(R u21 Z1449 21),(R u64 Z2438 64),Z3789⟩,⟨Z718,Z1634,Z2804,Z3935⟩,⟨(R Z934 u81 81),Z1868,Z3384,Z4038⟩⟩,⟨⟨⟨Z176,(R Z4148 u115 115),Z176,Z176⟩,Z1182,Z2264,Z3660⟩,⟨Z501,Z1510,Z2580,Z3854⟩,⟨Z782,Z1723,(R (R u120 Z2911 120) u128 128),(R Z3954 u115 115)⟩,⟨Z992,(R u101 Z1896 101),Z3465,(R Z4057 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4083 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1050 21),(R u37 Z1960 37),Z3522⟩,⟨Z333,(R u120 Z1227 120),Z2345,Z3735⟩,⟨(R Z614 u92 92),Z1541,Z2656,Z3896⟩,⟨Z815,Z1765,(R (R (R Z3207 u122 122) u125 125) u128 128),Z3987⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4107 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1084 21),Z2029,Z3579⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1335 u89 89) u92 92),(R Z2381 u112 112),Z3763⟩,⟨Z671,Z1582,(R u101 (R u85 Z2742 85) 101),Z3922⟩,⟨Z903,(R Z1843 u44 44),Z3323,Z4023⟩⟩,⟨⟨⟨Z149,(R Z4131 u107 107),Z149,Z149⟩,(R u21 Z1142 21),Z2154,Z3637⟩,⟨Z478,(R u21 Z1461 21),(R Z2457 u44 44),Z3817⟩,⟨Z724,(R (R Z1654 u92 92) u128 128),(R u127 (R u120 Z2841 120) 127),Z3941⟩,⟨Z945,(R u37 Z1875 37),Z3410,Z4042⟩⟩,⟨⟨⟨Z184,(R Z4156 u124 124),Z184,Z184⟩,Z1194,Z2276,Z3666⟩,⟨Z506,Z1517,(R (R Z2589 u113 113) u122 122),Z3862⟩,⟨Z787,Z1728,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3963⟩,⟨(R Z1014 u28 28),(R u37 Z1906 37),Z3488,(R (R Z4062 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4087,Z35,Z35⟩,(R u85 Z1060 85),(R u37 Z1971 37),Z3546⟩,⟨Z359,(R u57 Z1248 57),Z2353,Z3747⟩,⟨Z619,Z1545,Z2663,Z3905⟩,⟨(R Z827 u112 112),Z1782,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4112,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1106 85),(R u120 Z2043 120),Z3608⟩,⟨Z463,(R (R Z1339 u89 89) u122 122),Z2389,Z3773⟩,⟨Z688,(R u127 Z1589 127),(R Z2777 u56 56),Z3927⟩,⟨Z922,Z1858,Z3331,(R Z4027 u115 115)⟩⟩,⟨⟨⟨Z158,(R Z4136 u112 112),Z158,Z158⟩,(R u85 Z1156 85),(R (R Z2166 u105 105) u122 122),Z3645⟩,⟨Z489,(R u85 Z1481 85),Z2547,Z3822⟩,⟨(R Z747 u11 11),(R (R Z1658 u92 92) u128 128),(R u120 Z2889 120),Z3946⟩,⟨Z957,(R u37 Z1885 37),Z3433,(R Z4047 u124 124)⟩⟩,⟨⟨⟨Z190,(R Z4165 u124 124),Z190,Z190⟩,Z1213,(R Z2299 u41 41),Z3691⟩,⟨Z565,Z1521,Z2604,Z3867⟩,⟨Z791,Z1734,(R u57 Z3124 57),Z3969⟩,⟨Z1019,(R u37 Z1911 37),Z3495,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4092,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1068 85),(R u101 Z1986 101),Z3564⟩,⟨Z377,Z1296,Z2365,Z3754⟩,⟨Z647,Z1551,Z2689,Z3910⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1812 u107 107) u115 115),(R u64 Z3283 64),(R Z4011 u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4117 u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1110 85),(R u120 Z2056 120),Z3612⟩,⟨Z470,(R (R (R Z1365 u11 11) u28 28) u59 59),(R u127 Z2424 127),Z3780⟩,⟨Z709,Z1609,(R u120 Z2793 120),(R Z3931 u112 112)⟩,⟨Z927,Z1864,Z3341,Z4032⟩⟩,⟨⟨⟨Z163,Z4142,Z163,Z163⟩,(R u85 Z1168 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3653⟩,⟨Z497,Z1501,(R Z2562 u58 58),Z3830⟩,⟨Z778,(R u37 (R u1 Z1678 1) 37),(R (R u120 Z2906 120) u128 128),Z3950⟩,⟨(R (R (R Z986 u81 81) u91 91) u115 115),(R u101 Z1891 101),Z3446,(R Z4053 u91 91)⟩⟩,⟨⟨Z287,(R u120 Z1218 120),Z2329,Z3712⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1530,(R Z2616 u59 59),Z3872⟩,⟨Z795,Z1752,Z3168,Z3973⟩,⟨(R Z1037 u92 92),(R u101 Z1933 101),Z3508,Z4071⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
