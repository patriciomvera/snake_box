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
private def s2755598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98965710602256) (lf 57349) (lf 57349)) (lf 12953329809) (lf 46734143692805) (lf 1648378493627121710)) (node (node (lf 110511187435657) (lf 12080021539) (lf 110511187435657) (lf 110511187435657)) (lf 10994736881380318609442) (lf 6241755205) (lf 3178761)) (node (node (lf 83417800140907063963435012) (lf 14228676692) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751766673) (lf 188022797295686) (lf 3391797)) (node (lf 33537051025429) (lf 106115557187765) (lf 122060287901856) (lf 3391835))) (node (node (node (lf 4630683653) (lf 10200834072) (lf 4630683653) (lf 4630683653)) (lf 88255274414894044026257412) (lf 1630279) (lf 130857723101360)) (node (node (lf 25840603750407) (lf 109962437656616) (lf 25840603750407) (lf 25840603750407)) (lf 7315365933) (lf 6375989319) (lf 3408153)) (node (node (lf 117110136348821) (lf 125357748158536) (lf 117110136348821) (lf 117110136348821)) (lf 29140480991253) (lf 122060556427418) (lf 3350935)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 129757943210148) (lf 3309923))) (node (node (node (lf 9666409167489381498887) (lf 86871887822876) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 56628540153895) (lf 12101532530700077023240) (lf 68727731888189)) (node (node (lf 82209907429036952849072140) (lf 125356405981236) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4228243495) (lf 1513254010252492816) (lf 3326241)) (node (node (lf 88520954929301) (lf 1925206) (lf 88520954929301) (lf 88520954929301)) (lf 170427993702438) (lf 14832804045) (lf 3260743)) (node (lf 105014031999119) (lf 12953575583) (lf 66527500754985) (lf 3244399))) (node (node (node (lf 22541666164741) (lf 138548935098396) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331929608) (lf 745539) (lf 25770819648)) (node (node (lf 15944596496403) (lf 983094) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622097) (lf 51132995510293) (lf 3506473)) (node (node (lf 10404369013426366930962) (lf 16912449656) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723839311931) (lf 1827023) (lf 3211601)) (node (lf 10625612834976674545680) (lf 869299194305052832) (lf 1941739) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 13087408144) (lf 1106053) (lf 1106053)) (lf 417827) (lf 97926681079912863791333380) (lf 16040714415)) (node (node (lf 15944059559941) (lf 13422362659) (lf 15944059559941) (lf 15944059559941)) (lf 1532079) (lf 100344827939109294114897932) (lf 3244301)) (node (node (lf 117108257235091) (lf 15302418532) (lf 117108257235091) (lf 117108257235091)) (lf 12953460905) (lf 119311307448473) (lf 3408183)) (node (lf 51131384602653) (lf 139100906021045) (lf 1876069) (lf 3293533))) (node (node (node (lf 11074084997) (lf 105563317338136) (lf 11074084997) (lf 11074084997)) (lf 125906229469349) (lf 56630687948871) (lf 1007667)) (node (node (lf 113809185431687) (lf 11275124776) (lf 113809185431687) (lf 113809185431687)) (lf 11879686285) (lf 14027448519) (lf 3195163)) (node (node (lf 87421443301523) (lf 13422755912) (lf 87421443301523) (lf 87421443301523)) (lf 1387137825643986964) (lf 68725718605853) (lf 3473729)) (node (lf 8117414157133615890572) (lf 1564735) (lf 57731273482311) (lf 3457381))) (node (node (node (lf 13355786375) (lf 10469425180) (lf 13355786375) (lf 13355786375)) (lf 88858040197222780681601030) (lf 128106595147913) (lf 68726792364093)) (node (node (lf 7674638247921714299016) (lf 12080578612) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702695) (lf 1712335) (lf 3260709)) (node (node (lf 119307280490633) (lf 15301697636) (lf 119307280490633) (lf 119307280490633)) (lf 4228358203) (lf 14832738461) (lf 3408201)) (node (lf 1318945) (lf 1581121) (lf 57731139051561) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 105563719991326) (lf 40134926082057) (lf 40134926082057)) (lf 792726454291169416) (lf 1679555) (lf 3227907)) (node (node (lf 46731190509587) (lf 109964048269376) (lf 46731190509587) (lf 46731190509587)) (lf 35737416572945) (lf 1531274456545656852) (lf 3244331)) (node (lf 120407194837147) (lf 35738221977645) (lf 14966972575) (lf 3375445)) (node (lf 106113677910169) (lf 106115624206496) (lf 68726792429613) (lf 3342715)))) (node (node (node (node (lf 1597575) (lf 125353990062096) (lf 1597575) (lf 1597575)) (lf 55528357437477) (lf 117111478853765) (lf 16040927409)) (node (node (lf 95118293082253) (lf 1925155) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 14832738501) (lf 3522833)) (node (node (lf 86321931657349) (lf 1925187) (lf 86321931657349) (lf 86321931657349)) (lf 3691421747) (lf 6376104027) (lf 3178813)) (node (lf 85837127663781805736230924) (lf 139101174472885) (lf 59930162274341) (lf 3277151))) (node (node (node (lf 11074183301) (lf 116558433779736) (lf 11074183301) (lf 11074183301)) (lf 810742502202318980) (lf 109964519030918) (lf 8389615707)) (node (node (lf 113810124955783) (lf 138549740404776) (lf 113810124955783) (lf 113810124955783)) (lf 15906218149) (lf 16040714439) (lf 3490077)) (node (node (lf 86871553228934) (lf 14227914836) (lf 86871553228934) (lf 86871553228934)) (lf 103366241058964) (lf 12839492372788972978204) (lf 3178821)) (node (lf 52231030431759) (lf 35738356146207) (lf 13208364209916567371814) (lf 3457383))) (node (node (node (lf 13355901063) (lf 109961632350236) (lf 13355901063) (lf 13355901063)) (lf 11678310534) (lf 8560226109437932765320) (lf 16980476092)) (node (node (lf 1812111379) (lf 1597494) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 1712333) (lf 3227943)) (node (node (lf 972861642219094152) (lf 876646) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228341787) (lf 139103053652125) (lf 3195211)) (node (lf 18144022437905) (lf 4362592289) (lf 128108474212521) (lf 3252619))) (node (node (node (lf 92919001325703) (lf 116558836432926) (lf 92919001325703) (lf 92919001325703)) (lf 1044931881915957384) (lf 1794255) (lf 3326211)) (node (node (lf 46731190542357) (lf 12885737536) (lf 46731190542357) (lf 46731190542357)) (lf 97318524493969) (lf 120960776315076) (lf 3391789)) (node (lf 120409073901723) (lf 68723839311917) (lf 14967054497) (lf 3490133)) (node (lf 12953329823) (lf 581699) (lf 15906676941) (lf 3383707)))) (node (node (node (node (lf 1409359877) (lf 9664659472) (lf 1409359877) (lf 1409359877)) (lf 55528894341157) (lf 125908377182341) (lf 15906513073)) (node (node (lf 918828891648401540) (lf 11274731560) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094009381) (lf 14832738445) (lf 3195157)) (node (node (lf 117108257235077) (lf 16912449603) (lf 117108257235077) (lf 117108257235077)) (lf 3691405331) (lf 12765696389844770185242) (lf 3211583)) (node (lf 121506572230805) (lf 103915996946589) (lf 13134568226422339960868) (lf 3514795))) (node (node (node (lf 2617319431) (lf 10201423896) (lf 2617319431) (lf 2617319431)) (lf 30239724216359) (lf 40136939708425) (lf 2072701)) (node (node (lf 9346855575561) (lf 13087703092) (lf 9346855575561) (lf 9346855575561)) (lf 1433647) (lf 8781650092566125265038) (lf 3522847)) (node (node (lf 153933775577108) (lf 138552693194836) (lf 153933775577108) (lf 153933775577108)) (lf 103366241058964) (lf 14832853149) (lf 3342661)) (node (lf 105014166282391) (lf 106115691405471) (lf 66527500755045) (lf 3244397))) (node (node (node (lf 40133315338247) (lf 10469818396) (lf 40133315338247) (lf 40133315338247)) (lf 26940786663433) (lf 647245) (lf 1827007)) (node (node (lf 10403094675) (lf 15301640246) (lf 10403094675) (lf 10403094675)) (lf 16040452239) (lf 14027399313) (lf 3375401)) (node (node (lf 17044376608787) (lf 983147) (lf 17044376608787) (lf 17044376608787)) (lf 12819325083) (lf 52232641437727) (lf 3342667)) (node (lf 35736342732825) (lf 106115691421873) (lf 893035) (lf 3449251))) (node (node (node (lf 92919001325701) (lf 15771877406) (lf 92919001325701) (lf 92919001325701)) (lf 876589) (lf 1053962173398220994) (lf 3514795)) (node (node (lf 29139004465157) (lf 138551351017536) (lf 29139004465157) (lf 29139004465157)) (lf 11879702673) (lf 990910679573102740) (lf 3309873)) (node (lf 981886983952629915) (lf 68723570810909) (lf 122060556402896) (lf 3424599)) (node (lf 10805813393) (lf 1613893) (lf 15906480301) (lf 85771570872336))))) (node (node (node (node (node (lf 155653) (lf 9664118800) (lf 155653) (lf 155653)) (lf 7084274890716363292816) (lf 55531042086981) (lf 1958095)) (node (node (lf 110512261177481) (lf 442403) (lf 110512261177481) (lf 110512261177481)) (lf 1433773) (lf 7315497029) (lf 3227913)) (node (node (lf 83418980840616371454885892) (lf 704579) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12953460909) (lf 188022797295686) (lf 3506485)) (node (lf 51129237069845) (lf 106115557187741) (lf 120960776274080) (lf 3178845))) (node (node (node (lf 4630814725) (lf 92369177608216) (lf 4630814725) (lf 4630814725)) (lf 99517413531813) (lf 47834058006599) (lf 130857454665904)) (node (node (lf 9961593105863934074886) (lf 116559507521576) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 90673421238059478307602444) (lf 7449731143) (lf 3473689)) (node (node (lf 117110136283269) (lf 13422608456) (lf 117110136283269) (lf 117110136283269)) (lf 33538661720085) (lf 1810525) (lf 3375425)) (node (lf 8117288054694580748428) (lf 9298023808194401697964) (lf 1062977070777794724) (lf 3342691))) (node (node (node (lf 9597689991) (lf 10469269532) (lf 9597689991) (lf 9597689991)) (lf 56627600613383) (lf 12101532530700077006856) (lf 8389501021)) (node (node (lf 97316511015049) (lf 12080431156) (lf 97316511015049) (lf 97316511015049)) (lf 7449468967) (lf 14027448521) (lf 3178789)) (node (node (lf 119307280507017) (lf 983126) (lf 119307280507017) (lf 119307280507017)) (lf 170428463505446) (lf 16980353237) (lf 3293511)) (node (lf 8191075032088930599054) (lf 12819325087) (lf 57731273269289) (lf 3260783))) (node (node (node (lf 22541666230281) (lf 92369580261406) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331913224) (lf 876635) (lf 3162371)) (node (node (lf 29138736029715) (lf 16912449590) (lf 29138736029715) (lf 29138736029715)) (lf 35737416605737) (lf 186923151433796) (lf 3522857)) (node (lf 10404369013426501148690) (lf 33539064504349) (lf 14966972575) (lf 3244369)) (node (lf 88521357631641) (lf 106115624304816) (lf 1958123) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 109960827043856) (lf 1204357) (lf 1204357)) (lf 811043) (lf 117111747322053) (lf 16040960209)) (node (node (lf 24740957921293) (lf 14227767331) (lf 24740957921293) (lf 24740957921293)) (lf 1925295) (lf 14027432133) (lf 3211535)) (node (node (lf 99516339626131) (lf 835651) (lf 99516339626131) (lf 99516339626131)) (lf 11879653521) (lf 14564270233) (lf 3473719)) (node (lf 33537050976269) (lf 139100906021021) (lf 59930162520133) (lf 3342685))) (node (node (node (lf 13221568645) (lf 10201096216) (lf 13221568645) (lf 13221568645)) (lf 125905424130181) (lf 56630687883271) (lf 811059)) (node (node (lf 96217938927759) (lf 11275165736) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 14966989007) (lf 3293467)) (node (node (lf 87421443301511) (lf 138551887888456) (lf 87421443301511) (lf 87421443301511)) (lf 11363464594523139899412) (lf 68725718556749) (lf 3506497)) (node (lf 1302559) (lf 35738356244535) (lf 57731273252903) (lf 3539301))) (node (node (node (lf 11208351879) (lf 105563585773596) (lf 11208351879) (lf 11208351879)) (lf 88859811084653856798556166) (lf 128107668906121) (lf 14020088513050138345532)) (node (node (lf 7674638256168252850316) (lf 138550545711156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819243183) (lf 14027448465) (lf 3309861)) (node (node (lf 720660063086346376) (lf 15772450916) (lf 720660063086346376) (lf 720660063086346376)) (lf 4094124083) (lf 16980353181) (lf 3457353)) (node (lf 18144022470681) (lf 35738356260897) (lf 66527500509225) (lf 3359091))) (node (node (node (lf 79791760533807327459983364) (lf 10603749406) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1044931881915957412) (lf 1794253) (lf 3252619)) (node (node (lf 46732801122323) (lf 116561118134336) (lf 46732801122323) (lf 46732801122323)) (lf 11215841098488869093392) (lf 1531274456545656852) (lf 3260715)) (node (lf 120407060603027) (lf 35738221977629) (lf 14967087313) (lf 3391829)) (node (lf 10805829785) (lf 106115489988768) (lf 13429720636300764741676) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 9664512016) (lf 1597587) (lf 1597587)) (lf 29139809902597) (lf 125907571875973) (lf 16040730801)) (node (node (lf 112710479126669) (lf 983075) (lf 112710479126669) (lf 112710479126669)) (lf 3288703013) (lf 15906480325) (lf 3358995)) (node (node (lf 99516339658901) (lf 1597547) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 8255152219) (lf 3244349)) (node (lf 88521223397525) (lf 106115557073053) (lf 13134568226422340206660) (lf 3293535))) (node (node (node (lf 13221666949) (lf 10201251864) (lf 13221666949) (lf 13221666949)) (lf 1026915284316102788) (lf 113263053914246) (lf 8389615675)) (node (node (lf 783713206245908614) (lf 12080037940) (lf 783713206245908614) (lf 783713206245908614)) (lf 12684992653) (lf 16040845519) (lf 3522845)) (node (node (lf 1253401) (lf 14227955796) (lf 1253401) (lf 1253401)) (lf 12617949348) (lf 105181121517887267174711324) (lf 3227973)) (node (lf 10551816850933027127310) (lf 34638576148511) (lf 13208337187768711561254) (lf 3506535))) (node (node (node (lf 13356032135) (lf 116558702215196) (lf 13356032135) (lf 13356032135)) (lf 1384489) (lf 8560262138234951729288) (lf 16980345020)) (node (node (lf 3422724115) (lf 13422362678) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 14027432081) (lf 3260711)) (node (node (lf 972865490711134344) (lf 1925222) (lf 972865490711134344) (lf 972865490711134344)) (lf 8254906427) (lf 9298154428528259072156) (lf 3244363)) (node (lf 35736342749209) (lf 4362575905) (lf 15638012073) (lf 3375481))) (node (node (node (lf 110511187370119) (lf 10603905054) (lf 110511187370119) (lf 110511187370119)) (lf 1044931881915941000) (lf 1925327) (lf 3350935)) (node (node (lf 29138736029701) (lf 12885778496) (lf 29138736029701) (lf 29138736029701)) (lf 11879702697) (lf 120960776315028) (lf 3457325)) (node (lf 120409073868947) (lf 68723839311901) (lf 14966988961) (lf 3539285)) (node (lf 106113677893785) (lf 811075) (lf 15906676909) (lf 3211649)))) (node (node (node (node (lf 2483101701) (lf 138548129792016) (lf 2483101701) (lf 2483101701)) (lf 55528357404677) (lf 7822338331541218279556) (lf 130857723298000)) (node (node (lf 918828892453707908) (lf 105564391079976) (lf 918828892453707908) (lf 918828892453707908)) (lf 3020201997) (lf 15906480269) (lf 3227925)) (node (node (lf 117110136316053) (lf 16913031292) (lf 117110136316053) (lf 117110136316053)) (lf 92484965266054652776169490) (lf 14967087323) (lf 3244351)) (node (lf 103914386186381) (lf 139100905971885) (lf 130307766132933) (lf 3162467))) (node (node (node (lf 4764803079) (lf 15771828248) (lf 4764803079) (lf 4764803079)) (lf 25841275035655) (lf 12101532530700077023300) (lf 8389615709)) (node (node (lf 26940249612297) (lf 109963242962996) (lf 26940249612297) (lf 26940249612297)) (lf 3288719399) (lf 1712209) (lf 3178785)) (node (node (lf 153933305774088) (lf 15301640278) (lf 153933305774088) (lf 153933305774088)) (lf 34638307680295) (lf 139103053766869) (lf 3162439)) (node (lf 105014166282383) (lf 12953575611) (lf 57731273498697) (lf 3309933))) (node (node (node (lf 22541666164743) (lf 10469859356) (lf 22541666164743) (lf 22541666164743)) (lf 57727112241161) (lf 745549) (lf 16040845503)) (node (node (lf 10403111059) (lf 835638) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 14027399313) (lf 3408169)) (node (node (lf 32437673631771) (lf 1925240) (lf 32437673631771) (lf 32437673631771)) (lf 104466222637210) (lf 1576312102422429726) (lf 3457357)) (node (lf 35736342700049) (lf 106115691421857) (lf 909419) (lf 3473785))) (node (node (node (lf 110511187370117) (lf 10604183582) (lf 110511187370117) (lf 110511187370117)) (lf 483375) (lf 1679437) (lf 3547567)) (node (node (lf 46731190509573) (lf 13422362691) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766697) (lf 188022797295686) (lf 3277107)) (node (lf 981886983818403986) (lf 68723570745373) (lf 999920078052524192) (lf 3473751)) (node (lf 12953329821) (lf 46734412161093) (lf 139104127590573) (lf 86871082516496))))) (node (node (node (node (node (lf 155655) (lf 105562780467216) (lf 155655) (lf 155655)) (lf 303139) (lf 46734412128261) (lf 1958063)) (node (node (lf 110512261243017) (lf 12885426211) (lf 110512261243017) (lf 110512261243017)) (lf 1532077) (lf 5167947789) (lf 3326217)) (node (node (lf 86321931657363) (lf 1597526) (lf 86321931657363) (lf 86321931657363)) (lf 11879686289) (lf 14564368585) (lf 3522869)) (node (lf 51131384569883) (lf 139101174472891) (lf 6913040483) (lf 3244381))) (node (node (node (lf 9463472261) (lf 98966247473176) (lf 9463472261) (lf 9463472261)) (lf 125905692598437) (lf 56630687899719) (lf 129757943038128)) (node (node (lf 9961593105864873598982) (lf 11274993704) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879686309) (lf 7449862223) (lf 3490073)) (node (node (lf 6641530511650192507012) (lf 13422649416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674136125476) (lf 68725718605909) (lf 3408193)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 127558718357668) (lf 3375461))) (node (node (node (lf 10134560903) (lf 92369446043676) (lf 10134560903) (lf 10134560903)) (lf 56628540203047) (lf 128106595147973) (lf 8389500989)) (node (node (lf 6493974569610265067656) (lf 12080472116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243471) (lf 14027448521) (lf 3195173)) (node (node (lf 88520954912905) (lf 16912449622) (lf 88520954912905) (lf 88520954912905)) (lf 1396149973036711974) (lf 14832803997) (lf 3342663)) (node (lf 8191210140627843104918) (lf 12819226783) (lf 66527500738633) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 98966650126366) (lf 40133852274697) (lf 40133852274697)) (lf 97318121824421) (lf 12175328519692063703106) (lf 3187075)) (node (node (lf 46730922074131) (lf 12885450816) (lf 46730922074131) (lf 46730922074131)) (lf 26941055115281) (lf 186923151433748) (lf 3162411)) (node (lf 87421711769747) (lf 68723570860085) (lf 1826975) (lf 3260753)) (node (lf 106113677910173) (lf 106115624304800) (lf 1941613) (lf 3277179)))) (node (node (node (node (lf 1597573) (lf 116557896908816) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 125907840344261) (lf 16040960177)) (node (node (lf 9887797112474236461060) (lf 15301640227) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1925307) (lf 14832771277) (lf 3326223)) (node (node (lf 117108525670547) (lf 1597542) (lf 117108525670547) (lf 117108525670547)) (lf 12953460881) (lf 119311240331416) (lf 3506487)) (node (lf 85837127663781805736280076) (lf 106115557138605) (lf 55531981545509) (lf 3162463))) (node (node (node (lf 11074117765) (lf 13087473688) (lf 11074117765) (lf 11074117765)) (lf 125906229502117) (lf 98531217785703672605851654) (lf 203417839222834)) (node (node (lf 113810124972175) (lf 15771959336) (lf 113810124972175) (lf 113810124972175)) (lf 12684992677) (lf 16040730831) (lf 3326235)) (node (node (lf 86871620378770) (lf 14227783764) (lf 86871620378770) (lf 86871620378770)) (lf 1387141674136010772) (lf 51132995575837) (lf 3522881)) (node (lf 52231030448159) (lf 35738356211759) (lf 56631493189671) (lf 3359079))) (node (node (node (lf 13355835527) (lf 10469531676) (lf 13355835527) (lf 13355835527)) (lf 88859811120685952352403462) (lf 8560262142083443769540) (lf 139104127525053)) (node (node (lf 7674638256168252850312) (lf 12885426230) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702671) (lf 14027432137) (lf 3326245)) (node (node (lf 7969714099905612644488) (lf 15301804132) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8254890043) (lf 139103053717709) (lf 3490121)) (node (lf 18144022470673) (lf 4362592317) (lf 15638241481) (lf 3391859))) (node (node (node (lf 79791760605864921497911300) (lf 13087522846) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560081976655523119240) (lf 1925325) (lf 3260675)) (node (node (lf 15944596496389) (lf 12885606464) (lf 15944596496389) (lf 15944596496389)) (lf 11215908654132681342992) (lf 121510599237781) (lf 3309867)) (node (lf 120409073885339) (lf 68723839311925) (lf 14967087265) (lf 3424597)) (node (lf 106113677910161) (lf 1597507) (lf 13429788191944845393964) (lf 3416479)))) (node (node (node (node (lf 106662426886276) (lf 9664552976) (lf 106662426886276) (lf 106662426886276)) (lf 55528894308389) (lf 125908377247941) (lf 15906709713)) (node (node (lf 95118293049477) (lf 16912449571) (lf 95118293049477) (lf 95118293049477)) (lf 4094042157) (lf 13758931085) (lf 3490067)) (node (node (lf 117108525703317) (lf 983107) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 8255168603) (lf 3277117)) (node (lf 103914654638235) (lf 139101174472877) (lf 13134568226422340206628) (lf 3318163))) (node (node (node (lf 13221798021) (lf 125354526933016) (lf 13221798021) (lf 13221798021)) (lf 1026919682631049348) (lf 1646665) (lf 8255135803)) (node (node (lf 927837190414786694) (lf 105565196386356) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906349229) (lf 14966972559) (lf 3440927)) (node (node (lf 1261025489527668744) (lf 15772319828) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12617949332) (lf 14832853205) (lf 3260741)) (node (lf 10551960982613844549658) (lf 34638307647519) (lf 13208364209916567142438) (lf 3539303))) (node (node (node (lf 1122313) (lf 10469687324) (lf 1122313) (lf 1122313)) (lf 26940786663461) (lf 8560262142083443769480) (lf 139104060407996)) (node (node (lf 1234013787435204627) (lf 14227767350) (lf 1234013787435204627) (lf 1234013787435204627)) (lf 12819226767) (lf 14027432081) (lf 3309863)) (node (node (lf 972865490711117960) (lf 983142) (lf 972865490711117960) (lf 972865490711117960)) (lf 12819341499) (lf 1826911) (lf 3260747)) (node (lf 35736342749201) (lf 4362477601) (lf 128108407095464) (lf 3408249))) (node (node (node (lf 110512261111943) (lf 125354929586206) (lf 110512261111943) (lf 110512261111943)) (lf 385069) (lf 1794243) (lf 3416479)) (node (node (lf 46730922074117) (lf 15772155968) (lf 46730922074117) (lf 46730922074117)) (lf 106114751783057) (lf 118761551593620) (lf 3522861)) (node (lf 837756402579759250) (lf 33538661785629) (lf 14832836817) (lf 3359063)) (node (lf 10805813401) (lf 1614019) (lf 16980484301) (lf 3309953)))) (node (node (node (node (lf 4630585349) (lf 85772107743256) (lf 4630585349) (lf 4630585349)) (lf 88253503491431971867082756) (lf 8412634141899923931268) (lf 130857723297968)) (node (node (lf 17043571204103) (lf 11274838056) (lf 17043571204103) (lf 17043571204103)) (lf 7315234853) (lf 1695823) (lf 3277077)) (node (node (lf 99516339626117) (lf 116561655005256) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 14832853147) (lf 3277119)) (node (lf 121508719730843) (lf 139100905971869) (lf 128108474179749) (lf 3195235))) (node (node (node (lf 4764852231) (lf 10201530392) (lf 4764852231) (lf 4764852231)) (lf 56628003282983) (lf 12101424440460528091144) (lf 8389615677)) (node (node (lf 82209907356971112272592904) (lf 116560312827956) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 4228259887) (lf 1513254010252525640) (lf 3211553)) (node (node (lf 153933775577096) (lf 835670) (lf 153933775577096) (lf 153933775577096)) (lf 1396149973036711974) (lf 121510733455517) (lf 3211591)) (node (lf 105014032031887) (lf 106115691307167) (lf 57731273498665) (lf 3342701))) (node (node (node (lf 40134925950983) (lf 15771861020) (lf 40134925950983) (lf 40134925950983)) (lf 10920940892388331929636) (lf 876621) (lf 15973728446)) (node (node (lf 84672462880915) (lf 876598) (lf 84672462880915) (lf 84672462880915)) (lf 35737416622121) (lf 1712273) (lf 3424553)) (node (node (lf 50029859676187) (lf 16912449643) (lf 50029859676187) (lf 50029859676187)) (lf 1548349) (lf 1827035) (lf 3539277)) (node (lf 10625612834976808796184) (lf 106115691323553) (lf 876643) (lf 3506553))) (node (node (node (lf 110512261111941) (lf 138549069316126) (lf 110512261111941) (lf 110512261111941)) (lf 876591) (lf 5436448837) (lf 3383707)) (node (node (lf 46732801187861) (lf 13423370312) (lf 46732801187861) (lf 46732801187861)) (lf 97318390276241) (lf 22952001623) (lf 3309875)) (node (lf 981886983952621714) (lf 95507501207548606221221916) (lf 122060556402848) (lf 3490135)) (node (lf 10805780625) (lf 55530505183301) (lf 9298226494919463764140) (lf 9663963152))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9664225296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 319523) (lf 55531042021381) (lf 16040714415)) (node (node (lf 7379382255801213173892) (lf 1597475) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1925293) (lf 7315628109) (lf 3178765)) (node (node (lf 99516071190675) (lf 15301640259) (lf 99516071190675) (lf 99516071190675)) (lf 106114751733905) (lf 14564368537) (lf 3359031)) (node (lf 33537319477269) (lf 103916399665309) (lf 106993846205060452603936802) (lf 3277149))) (node (node (node (lf 10000343173) (lf 10200989720) (lf 10000343173) (lf 10000343173)) (lf 99517145063557) (lf 47833655336967) (lf 1007715)) (node (node (lf 96216999387271) (lf 125355600674856) (lf 96216999387271) (lf 96216999387271)) (lf 12685025453) (lf 6375989263) (lf 3522841)) (node (node (lf 7822230220957683957892) (lf 15772221512) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1387141674136125460) (lf 51133398294557) (lf 3440961)) (node (lf 8117414157133615939724) (lf 9298010295745849426076) (lf 129757741613220) (lf 3391845))) (node (node (node (lf 11208302727) (lf 98966515908636) (lf 11208302727) (lf 11208302727)) (lf 56628540137479) (lf 114912455614601) (lf 8389369917)) (node (node (lf 7674566190327676371080) (lf 15772057652) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449600047) (lf 114912858284177) (lf 3227941)) (node (node (lf 119307817394325) (lf 15301656676) (lf 119307817394325) (lf 119307817394325)) (lf 1531963) (lf 16980353229) (lf 3375433)) (node (lf 8191210140627843072142) (lf 864796144299262110) (lf 66527500738601) (lf 3342703))) (node (node (node (lf 40134926016521) (lf 10603642910) (lf 40134926016521) (lf 40134926016521)) (lf 97318121808009) (lf 1695949) (lf 3195139)) (node (node (lf 29139004465171) (lf 13087801408) (lf 29139004465171) (lf 29139004465171)) (lf 35737416605713) (lf 186922681532436) (lf 3195179)) (node (lf 102815008792731) (lf 68723570860061) (lf 14967070879) (lf 3342673)) (node (lf 10805829789) (lf 869299194305052832) (lf 68726792429645) (lf 3309947)))) (node (node (node (node (lf 1204359) (lf 9664380944) (lf 1204359) (lf 1204359)) (lf 29140078370853) (lf 125908377215173) (lf 16040927441)) (node (node (lf 9887797121271134789636) (lf 835619) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 128655344124076) (lf 15906513101) (lf 3457297)) (node (node (lf 117110136283283) (lf 876611) (lf 117110136283283) (lf 117110136283283)) (lf 7084346957107568115856) (lf 1794139) (lf 3522871)) (node (lf 85837127663780156267462668) (lf 106115557138589) (lf 57731139018789) (lf 3211615))) (node (node (node (lf 13221601413) (lf 109961363914776) (lf 13221601413) (lf 13221601413)) (lf 125906229436549) (lf 113812943986823) (lf 25233924200)) (node (node (lf 96217938911367) (lf 11275272232) (lf 96217938911367) (lf 96217938911367)) (lf 11611185293) (lf 14966972615) (lf 3440925)) (node (node (lf 86871620378758) (lf 125358553464916) (lf 86871620378758) (lf 86871620378758)) (lf 103915996881045) (lf 68725718556701) (lf 3547567)) (node (lf 52231030431771) (lf 35738356211743) (lf 13208364209916567371846) (lf 3408231))) (node (node (node (lf 11208417415) (lf 13087506460) (lf 11208417415) (lf 11208417415)) (lf 96218610196615) (lf 7969930299079227113608) (lf 16980476124)) (node (node (lf 7674638256168252833928) (lf 548918) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 14027432137) (lf 3211559)) (node (node (lf 972865490711134356) (lf 138553766936676) (lf 972865490711134356) (lf 972865490711134356)) (lf 4228341811) (lf 139103053717661) (lf 3162443)) (node (lf 35736342749213) (lf 35738356162593) (lf 15638241449) (lf 3539315))) (node (node (node (lf 110510650499207) (lf 109961766567966) (lf 110510650499207) (lf 110510650499207)) (lf 1044928033423917192) (lf 1695939) (lf 3293443)) (node (node (lf 29139004497941) (lf 125357211287616) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783081) (lf 121510330671253) (lf 3326251)) (node (lf 102815008776339) (lf 35738221912093) (lf 14967054545) (lf 3473749)) (node (lf 10805829777) (lf 565315) (lf 16980484325) (lf 3441021)))) (node (node (node (node (lf 872488965) (lf 15771762704) (lf 872488965) (lf 872488965)) (lf 55528088969221) (lf 117111747289221) (lf 15906709681)) (node (node (lf 112710479093893) (lf 98967321215016) (lf 112710479093893) (lf 112710479093893)) (lf 7315267629) (lf 15906611405) (lf 3178773)) (node (node (lf 99516071190661) (lf 1597560) (lf 99516071190661) (lf 99516071190661)) (lf 3959873587) (lf 6376087579) (lf 3309885)) (node (lf 103914386186389) (lf 139101174472861) (lf 13134550210374361710628) (lf 3342687))) (node (node (node (lf 1105927) (lf 10201382936) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 44535120453701) (lf 13946297033705294348346)) (node (node (lf 927837191354310790) (lf 12080144436) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906218125) (lf 16040714383) (lf 3490079)) (node (node (lf 1261025489527668744) (lf 14228062292) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12148048020) (lf 16980353243) (lf 3293509)) (node (lf 105014166282395) (lf 11732417495893935505438) (lf 1908841) (lf 3178861))) (node (node (node (lf 13745036271623) (lf 125354795368476) (lf 13745036271623) (lf 13745036271623)) (lf 22542605918217) (lf 8560262142083443753096) (lf 1958079)) (node (node (lf 10134659219) (lf 704566) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 1712329) (lf 3326247)) (node (node (lf 1269787) (lf 16912449638) (lf 1269787) (lf 1269787)) (lf 12685107355) (lf 52232909938719) (lf 3293515)) (node (lf 18143888220177) (lf 11806208975238779502624) (lf 1925227) (lf 3424633))) (node (node (node (lf 110510650499205) (lf 10604036126) (lf 110510650499205) (lf 110510650499205)) (lf 483373) (lf 1925339) (lf 3482023)) (node (node (lf 46732801155093) (lf 12885884992) (lf 46732801155093) (lf 46732801155093)) (lf 12953460911) (lf 120960574849172) (lf 3178801)) (node (lf 981871590655615122) (lf 68723570810925) (lf 14832771233) (lf 3408215)) (node (lf 106113677893777) (lf 1630403) (lf 16980484269) (lf 83572547584016)))) (node (node (node (node (lf 2483200005) (lf 86871619387416) (lf 2483200005) (lf 2483200005)) (lf 88255274378863047984037892) (lf 8412670172895966150788) (lf 1071986469257216176)) (node (node (lf 25840603766799) (lf 13087604776) (lf 25840603766799) (lf 25840603766799)) (lf 4094009357) (lf 6376005711) (lf 3375385)) (node (node (lf 117108525670533) (lf 13422477384) (lf 117108525670533) (lf 117108525670533)) (lf 33538661834773) (lf 14967070875) (lf 3326271)) (node (lf 103914654638229) (lf 139100905906333) (lf 129757943210180) (lf 3228003))) (node (node (node (lf 4765048839) (lf 138548666662936) (lf 4765048839) (lf 4765048839)) (lf 30239321546759) (lf 12101532526851584983048) (lf 68727732019293)) (node (node (lf 82209907429028706310520840) (lf 12080300084) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 7449485359) (lf 1513254010252525584) (lf 3244321)) (node (node (lf 1261025489527668744) (lf 876630) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 170428463505458) (lf 139103053766813) (lf 3227975)) (node (lf 122608365592731) (lf 12953575599) (lf 66527500755017) (lf 3211631))) (node (node (node (lf 13745036271621) (lf 10469965852) (lf 13745036271621) (lf 13745036271621)) (lf 10920940888539839889416) (lf 745551) (lf 8389599297)) (node (node (lf 1220629) (lf 1925174) (lf 1220629) (lf 1220629)) (lf 26941189333009) (lf 1744981) (lf 3457321)) (node (node (lf 10404369013426501156891) (lf 16913358972) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35738222026805) (lf 14967070879) (lf 3178833)) (node (lf 10625612834976808796176) (lf 106115557105825) (lf 1007723) (lf 3539321))) (node (node (node (lf 92919001391241) (lf 11274616867) (lf 92919001391241) (lf 92919001391241)) (lf 876603) (lf 6241787981) (lf 3457287)) (node (node (lf 46732801122309) (lf 14227767363) (lf 46732801122309) (lf 46732801122309)) (lf 11879686313) (lf 22951944262) (lf 3375413)) (node (lf 1286173) (lf 95509714830349899919622172) (lf 122060556337312) (lf 3539287)) (node (lf 12953329817) (lf 55531042054213) (lf 1957999) (lf 92368640737296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ea31bc5df0c6d 0xefc1474963884a 0x1fb43d349658776 0x19f43ba85008f4f) (w 0xc9a4b3c13d0d3e 0xcd24b4c31101ee 0x1fc43ba496b871e 0xd024b7c74712db)) (q (w 0x1c344b8c5b30c56 0x1df433b86790f62 0x170c12085010ef6 0x1fc43834677884a) (w 0xcfc4bac69f12e7 0x25de07b83110272 0x2d24bcc7ed0fd5 0x2a406440b585b2))) (q (q (w 0x1072054c4790136 0x13c427985ef0066 0x3640ba497b8c9e 0xd5c0be41938326) (w 0x1a7a4bec1a30352 0x260627e897f92da 0xcfa4c1c065027a 0x104427a49858622)) (q (w 0x3bc19349878246 0x1b4e3e286d29313 0x262e46585ef1181 0x263649c85ef125d) (w 0x263e47c81f110f9 0xa3a4c8c1eb02a5 0x16ba1dcc3b9077a 0x142c49443bd8b0a)))) (q (q (q (w 0x13ca4cac83d1327 0x1fc43b449978236 0x7c447b49998eea 0x1fb4392499b90f6) (w 0x267e3f18750933b 0x194a4d0c4d70af1 0x266427349a38722 0x18b24d3c4fb134b)) (q (w 0x15f23e5c67d0f96 0xe6c32949a98aca 0x142c283891c9357 0x26be285891e935b) (w 0x26c63d887c90ef5 0xcf44d9c9730dfd 0x26de3f6876a936b 0x26e61eb899d0e01))) (q (q (w 0x1abc3b6c7d90ed9 0x13c2274c19109d2 0x142c47446af8816 0x26f6285886e9377) (w 0x88c114894b051d 0x1aa63f186a8937f 0xa3a4e0c9730e45 0x102c27c49c385f6)) (q (w 0x271e18483ea938b 0xcf24e4c1e30385 0x135c2c149cb8e0e 0x273e2858850939b) (w 0x19524e8c3110651 0x19e435849d38bde 0x24e408d88ca8cf3 0x1bb43ca87568d63))))) (q (q (q (q (w 0xcd24eac28108ca 0xc241f149d7821e 0x276e302861c93b3 0xf041f449dd8bde) (w 0xd7432949df83d2 0xa0433986ee93c3 0x26d64da89d08ddf 0x278e38087ed0fa9)) (q (w 0x26d24f2c9a310c1 0x18ac2cb49b58622 0x27a61ce865293cf 0x1c024f5c2a5051d) (w 0x245c00a49ed8fda 0x15442fa8654922f 0x1dc43cc870293df 0x1ea43e4876e93e3))) (q (q (w 0x27d62cb84e713e7 0x1dc24fbc54f13d1 0x7fc45a47718f32 0x27ee0ff88ec93f3) (w 0x27f6114830904e5 0x1f5a4ffc5e50ca9 0x26dc3ea47d78fb2 0x1eb2501c4e71403)) (q (w 0x17bc30e47ad8fe2 0x1bb63768280940b 0x1602503c5430ca5 0x15f2504c1eb0aca) (w 0x152c4f44a0b8a3a 0x283e249861a941b 0x12bc28d849108f1 0x1482508c5810b06)))) (q (q (q (w 0x88c1394a1382d6 0xc241f44a1585f6 0xcfc33a8708942f 0x274450cc3110e02) (w 0x21b643680149437 0x28760f9839707d5 0x1b6a3f5c99d0fd5 0x1c9a36dc7010fda)) (q (w 0x169236ec6dd0fb2 0x133c22b499d881e 0x267c3df4a1f8816 0x1f44334499f88ca) (w 0xa3a510c0070dd2 0x97a511c3890736 0xc441924a258046 0x28a63e88752944f))) (q (q (w 0xcf2515c35d0669 0xe7c1474a2d8622 0x19cc3384a2f8716 0x19d43b584e28ce3) (w 0x28c63cc877c8ce7 0x28d627d8a338e1a 0x97251bc10b0669 0xffc4744a39842a)) (q (w 0xd741f34a3b91de 0x188c155861a947b 0x290630d85fd147f 0x1404521ca330681) (w 0x1e643a645018622 0x1a9a370c6e10e9b 0xe4c1dc46a78cf6 0x29160f283eb07d2)))))) (q (q (q (q (q (w 0x211a523c3ff09c5 0x1db43f74a4981e2 0x19ac33480068edb 0x19ae33e89ca8cd3) (w 0x17f23f7c4bb0c35 0x272e30e8623091e 0x712525c5c9087d 0x1a45254a4d82ce)) (q (w 0x22ec1ff88c09497 0x23641ff88d2949f 0x1b8e33d86e294a3 0x2742387c67b0e1d) (w 0x19ec3824a5381ee 0x1c1651082808cf7 0x1192374c6e90501 0xe0414747538ea6))) (q (q (w 0xe641c3828e9443 0x295647a884b0733 0x159c52bc1690a41 0x1c043f686a094b3) (w 0x1d263d387488e03 0xca252dc2ad0669 0x1f243a54a5d81ee 0x292607b8a488e97)) (q (w 0x1a824bac9750279 0x29862738a5f936e 0x198e3328663000d 0x199633a876b09c9) (w 0x1a8c33ac7c90dbd 0x25fe4bf84fe8dbf 0x290c27f4a638272 0x299e52f813894cb)))) (q (q (q (w 0x297c2724a6989ca 0x8141048a5c94d7 0xf860f683e094db 0xd0a537c0df0271) (w 0x1c041944a71875e 0x29d6188834094e7 0x29de27b83f90879 0xd0253cc4190b49)) (q (w 0x32a33ec67d0e0e 0x37c27247078122 0x29f6042815494f7 0x13fa53fc3791095) (w 0xd161a28a819466 0xe92510c38d1441 0x26cc1934a83855a 0x2a1e1fc84f8950b))) (q (q (w 0x1e92544c6e304b9 0x18ac2ca4a8b8fe2 0xbd45104a8d8652 0x2122547c3e907ca) (w 0x14bc2724a9181e2 0x194254ac0f11527 0xbdc1f442ab8556 0x56c0ae89d4952f)) (q (w 0x57652f813682b7 0x297e1f582a50661 0x2a6627e899909c9 0x2a6e1c8895f1441) (w 0xe0e1c18393051d 0x6840d4853902f9 0xaa60fd83eb0552 0x4da54ec30307d5))))) (q (q (q (q (w 0x26c427f413794d6 0xa141198332953f 0x2a8e0fd83ea9543 0x10fa552c7ed0f5d) (w 0x135c22b4aa78e92 0x25be4b7843e9553 0x1394555c99909fd 0x1ecc2d94aad884a)) (q (w 0xd143be862b0f32 0xe3454e434589fe 0x2a7626685828efb 0x1db43254aaf8a8e) (w 0x2ac64f985928edb 0xee2559c5e50ca1 0x2ad61f283eb0606 0x1daa3d8c7c90f61))) (q (q (w 0x13242c0476b954a 0x13442a48582954b 0x2ae63218598956f 0x2a0a3d4c7c90f51) (w 0x2a0e19b833506aa 0xd6a55dc5230ca5 0xfe42cb4abd82ce 0x9c0148330957f)) (q (w 0x2b0e1ad828e9583 0x2b162e585c11245 0x1dd2563c5ef0ca1 0xffc27f85971516) (w 0xcc2545c585084a 0xb2c4f54ac981be 0x2b2e08d84f493d7 0x188a54bc965152d)))) (q (q (q (w 0x1a566c5cd09ae 0x9044aa46718ce2 0x2b460338442959f 0x139c27181830369) (w 0x1fc43ec87690d6a 0xffc27e87750ef2 0x1ad62c285b08307 0x4c23baca5b066d)) (q (w 0x1cb23bcc00b0012 0x1374067472d8e5e 0x296e2c285b28fb3 0x15d43104ad3884a) (w 0x2b425c4ad58c9e 0x5760ae84ea95af 0x4b6097800f0259 0x4be0f883b907d1))) (q (q (w 0x15f21dcc54309e5 0xe141474ad98aaa 0x3f45494adb872a 0xa0c14483a695bb) (w 0x2b8601584f495bf 0x11e235cc72f0d71 0x28a43994ae3921a 0xcd2399c40908ca)) (q (w 0xffc4a74a298722 0xabc1194ae59256 0x12dc05a402d805a 0xabe1fb8432816b) (w 0x106a20fc3f5083d 0xfd420e441b87ea 0x10c61fb8430883b 0x25aa219c5e10bf9))))))) (q (q (q (q (q (q (w 0x17642f645fd8226 0x17ae2ec85ea8bdb 0x932124c2070491 0x81c125424d840e) (w 0xc6e104831a8497 0x10b2204c3ef0811 0x81410e442d87e2 0x18062ed8600843b)) (q (w 0x87a2c3c5dd0b0d 0x814110421f840a 0x25ae2dd8ad28443 0x2842155c39b0555) (w 0x11d44bd4a1187ea 0xaa614282a892f7 0x2592054c0110151 0x19bc0034ad391be))) (q (q (w 0x199e33380068cdf 0x102003c66d000d 0x1a4c06a40418cfe 0x35634a80d48cdb) (w 0xa0233fc6e50501 0x1bac14046938dce 0x1a5637882a28503 0xa8a372c6f30545)) (q (w 0x1bec18d42a38dea 0xc6e37e831a8dcf 0x1192375c74f08c9 0x1d5423246f18ea2) (w 0x1bd63ab84648de7 0x1222232c75908c9 0x1d7424446fb8eb6 0x14663c085188913)))) (q (q (q (w 0x161a37ec79f0b0d 0x1e742c3474f8f46 0x1d563d085868ea3 0x18b22c3c79b0b0d) (w 0x1f3c31647578f9a 0x1d663f286368c5b 0x18da3adc7e90c6d 0x1fc433646378fce)) (q (w 0x1a563f686948cdb 0x1d5a28cc7ed0a31 0x1f2434747578fda 0x1063e480408d1f) (w 0x1bea372c7c90dc9 0x1e6435246fb8f92 0x1ade3cc86b68d4b 0x1aca06ac79901a9))) (q (q (w 0x1cbc34846b38e5e 0xa8e39782a28d23 0x1e32397c7e10e75 0x1f8433f473b8fc2) (w 0x1bae3f086ea8cff 0x1a622c3c7e10b0d 0x1f8c36246998fc6 0x199e3f186668d8b)) (q (w 0x1bc2349c7e30d25 0x1f8c3a846f18fc6 0x1a0e3e886828ea3 0x1b1a34dc7d10d35) (w 0x1f4436846c78fa2 0x1cfe3e8873e8da3 0x1b2237ec7d10df9 0x1f143e146c98f8a))))) (q (q (q (q (w 0x1cd63e287348ebb 0x1d923a0c7c50e81 0x1f1400347658f8a 0xa063e28280800f) (w 0x1aaa379c7c50de5 0x1e5439b46ab8f2a 0x1d0e3ca87428e6f 0x1e4a3c0c7950f11)) (q (w 0x1e5433747898f2a 0x1bd63ca86f48cdf 0x1a3238fc7210e3d 0x1c84366468d8e42) (w 0x1ab639086ac8d9b 0x1a1236bc7210dad 0x1c8436046858e42 0x11be23780148d83))) (q (q (w 0x521fac3f50029 0x244c00a4721910e 0xfb61f680148f1b 0x521fbc3f70029) (w 0x11d400a446988d2 0x1e4e44f801488eb 0x523cac9090029 0x240400a479991fa)) (q (w 0x1e7647380148f37 0x523cfc91b0029 0x234400a47a1920a 0x1f0e48680148f47) (w 0x523e2c82d0029 0x202400a47c99172 0x5642780148f9b 0x11e2009c01308f1)))) (q (q (q (w 0x4423c400d801a 0x11e6105874e8023 0x161a3a7c20b0ea9 0x82c3a845878416) (w 0x1bf610586fc8ea3 0xaa23aac46b12f5 0x2405442a98726 0x1f3e2dd8a8a8153)) (q (w 0xf5a3e8c2151519 0x1f861d789851382 0xc923f1c2150b31 0x21823f2c21513ce) (w 0x115a3f3c36b06da 0x1fa626b85cd081e 0x1f964f687a70fc9 0x340088013122d))) (q (q (w 0xebc19f47ed92b6 0x2026387833e8fe3 0x186a416c229066d 0x42427c5f109a2) (w 0x194a443c55d0ac2 0x278c193489f856a 0x3f4501862e9173 0x135c2e9845491a3)) (q (w 0xa5c24189d491cf 0x23f62ca85970bb2 0x22ec480c4251185 0x15642ab86f4920b) (w 0x243611383369213 0x244e2b084c90af1 0x246e45d85c51181 0x13a6203808909d1)))))) (q (q (q (q (q (w 0x25ee18a81590cd9 0x26123f0c36b0fc1 0xebc4e0c311150a 0x279e1df83e893c7) (w 0xcca501c3f909ed 0x2a2e55080318062 0xf9415582cb051e 0x6a2155ca2907d6)) (q (w 0x139a546c331005a 0x90c3824aa1936e 0xe441554ae7847a 0x2a2e54583348557) (w 0xc0618082f5051d 0x1ad2574c2410b61 0xc5c3824aeb8482 0x256c18088188e0b))) (q (q (w 0x200c46f830095db 0x200c0fb88488603 0x2bc618c833e95df 0x164a579c52313fd) (w 0xfbc1f989071566 0x2bd61e088669567 0x1a7257bc0e50271 0x125404d469d800e)) (q (w 0x124c01a841c892b 0x2bee12085b295f3 0x2bf6087812307d9 0x19ba57fc12109e5) (w 0x4c3ce4b0181c2 0x110a581c00d0022 0xd02582c06907fe 0x148c2724b07847e)))) (q (q (q (w 0x2c2e1e083e69613 0x1c72586c05b0279 0x1c761a483b70502 0x1b2a587c3a907cd) (w 0x138a588c2210cde 0x17dc3284b1387de 0x2c5e2fb8964962b 0x17b258cc1e51615)) (q (w 0x2c6e2ec86eb0f6e 0x2c76176867f0ded 0x17b258fc0210b31 0x83419c4b21852e) (w 0x2c962ee85949647 0x2c9e2f182d31445 0x2ca615e82bb0685 0x19ca595c2bd0679))) (q (q (w 0x1a740814b2d8806 0xafc15d86b48207 0x1a761c88338857f 0x2cbe03080f5027d) (w 0x1654598c7a90fb5 0x16ba599c5850c5e 0xe3c4304b35894a 0x1a9c3ef4b378722)) (q (w 0x2cee317813d1673 0x2c5a59ec3a90679 0xeda58bc6510bc2 0x16142c94b3f86a6) (w 0x2c7e10b8b1e9683 0x1e8a5a1c3910ca1 0x121c2cc4b458026 0x3842994b478902))))) (q (q (q (q (w 0x1bcc334878701ca 0x1bbc3de45338ea6 0x23ca5a4c5d91642 0x164a5a5c95d1346) (w 0x17a42cc4b4d890e 0x2c962ec8b24969f 0x8ca5a8c03507e9 0x7c12f4b538bee)) (q (w 0x4c008879496ab 0x1a9409c4b57801a 0x2d6e3a687dc96b3 0xa3a5aec9e911f1) (w 0x23d45814b5f85ee 0x2d8623e86729607 0x164a5b1c30d1005 0x1f6a5b2c5d90bba))) (q (q (w 0x2c523edc62f0f62 0xac4328439b8736 0xb7417186ec96cf 0x3400887a085bb) (w 0xd0a5b4c9410026 0xc341f0497592ea 0x2bac25185b287c3 0x2dae12085850b7a)) (q (w 0x13cc27a84910839 0x2dbe005810f16db 0x2dc61478a231629 0x2c3457b8b2f0cd1) (w 0x2d460088b5096e7 0x12445bac00d0839 0x1ed25bbc4f309ea 0x19ac36c4b798e1e)))) (q (q (q (w 0x98436e83d68cd7 0x2dee1ce83388dbb 0x4f25bec3af12e9 0x2d7a36fc2610dbe) (w 0x9044ba4b5f8606 0x2e061cd896496ff 0xfaa5c1c7a70b25 0x43c27a4b85861a)) (q (w 0xc60188334970f 0x193a5c4c6031481 0xcca5c5c5f50a9a 0x2d4e328803116a6) (w 0x2e361fe85e70b25 0x10725c7cb1311fd 0x9441364b918926 0x19bc12383409727))) (q (q (w 0x10ec47d4b958dda 0x8725cbc3f107de 0x3d42754b99853a 0x9404d4b9b880e) (w 0x1602012c0cb019a 0x2e7e2b18b9d8986 0x5525d0c4af055d 0x297a5d1c07b022e)) (q (w 0x193a52fc965071a 0x148c2be4ba58bde 0x10941ff843e974f 0x2eae2f886249753) (w 0x2eb63be896507c9 0x2ebe45085bf1151 0x1160a7804502a9 0x2ec633187310811)))))))) (q (q (q (q (q (q (q (w 0xcdc5d9c7750465 0x17cc11685a0976b 0xe5c2a78652976f 0x197416783829773) (w 0x29140f283c107ca 0x2ef61ff89f49777 0x13c25dfc9a31161 0x2f0e2828bc1881e)) (q (w 0x18925e2c96d09fd 0x9143824bc789ae 0x1c161a1833f15e2 0x13925e4c4d70b01) (w 0x82419e4bcb8a22 0x1944034bcd840e 0xfc425d84dd087a 0xd644f54bcf87de))) (q (q (w 0x4f24f5c3eb07ca 0x2f4e0318bd183a2 0xc340b3880710d6 0x1f4a5eac91116be) (w 0xc441934bd792e6 0xc9c5ac870297b3 0x2f76329891897b7 0x2f7e278803309e5)) (q (w 0x4e25f0c1ff0af9 0x3bc09c4be38d4e 0x2f9e06c83ec97cb 0xc9a5f4c3f109fd) (w 0x181432e4beb93e2 0x71a5f7c3bf17db 0x2f9a5f8c65d05b2 0x2fbc1474be78232)))) (q (q (q (w 0x2fce1f88bc497df 0x5a40b581310295 0x15406f80fd109a 0x1d1c3b4843d09ce) (w 0x23ec2bf84bb17e6 0x141c285890311fe 0x7fc1f783f10afa 0x241a5f9c51f0a3a)) (q (w 0x171402a889d13fa 0x10ec21e85b70b96 0x1d1a21ec3ef07e2 0x240c47d843d178a) (w 0x15fc2be84bb0a16 0x7fc28e851f07e2 0x1d1e2838996887b 0x24545f9843d116d))) (q (q (w 0x6a404a8bee887b 0x5b41c781fb07da 0x37c078884d02d6 0xfbc488876909ce) (w 0x240a04ac51d0a3e 0x265e4b6816b97d2 0x16fc4854095812a 0x25b43e989fd8c5e)) (q (w 0x23ec5f7c90309fe 0x2bf4279850517e7 0x14741f8809511fe 0x16fc28288fa812b) (w 0x37c48584f317eb 0x19ec3ab863d064e 0xfc427f877f0eee 0x18ba5fbc31107e6))))) (q (q (q (q (w 0x2fee4b68bf98fa6 0x240c1f884ff17ee 0x20ac04a88b70a3a 0x2fde48a88cf087a) (w 0x19ec3e5863d12d1 0x3dc27387730ed2 0xfcc1f78bf711fe 0x20ac04a88b70622)) (q (w 0x2fde48a88cf087a 0x3dc27389970ed1 0x2ffe27f890297fb 0x300619386ff12da) (w 0xe5c4268c0381de 0x2fdc48c865306ba 0x22dc188851d07e2 0x233c21e882b012a))) (q (q (w 0x104427c4095922a 0xdac426443d823e 0x22dc08f8311064e 0x37c06c8afd07da) (w 0x241c2e2859295fb 0xfcc1f785e50bde 0x18bc598859297ef 0xfcc1f7890b0b72)) (q (w 0x193c2f285ef120e 0xce2603c51d180b 0x301c48c4c098452 0x303626e857e9817) (w 0x2452607c4d711f5 0x254472865f1816 0x2fb45b84095922a 0x17044854c0b9222)))) (q (q (q (w 0x304e32f89189823 0x5dc006809712f9 0x2f7204bc91107da 0x7ac0bc83570cbe) (w 0x4c04b497d83ea 0x10fc2e5889c812f 0xfbc1f8805500f2 0x1344264800c982b)) (q (w 0x13ec2aa89110afe 0x2394481897d07e2 0x13240094c17812a 0x13ec2aa857f09a2) (w 0x305c1f6891107e2 0x254472897d1206 0x30661dc8918982f 0x23945f385070cbe))) (q (q (w 0x159426880969837 0x24442be85831226 0x23ec5fb864e812f 0x197c48c80970a16) (w 0x306c47f84e701be 0x305c3bb89b70f4e 0x239404a83ef12fa 0x26dc3ea89fc92fb)) (q (w 0x23ec5fbcb1313fb 0x148c283850b11fe 0x306e2b0865c982f 0x4c1ac8c1d8c06) (w 0x282460fc17702f2 0x23fc5fb88fb09ae 0x24642a1854b0a8e 0x2fde29189110cbe)))))) (q (q (q (q (q (w 0x307e2a58547183d 0x30865f489991625 0x341f64c239206 0x309e2648c258026) (w 0x25f45fbcc1717ed 0xcc24bec8e5012a 0x148c61149eb93d6 0x308e0ff814e982f)) (q (w 0x23fa614c0fd064d 0xe3c0bd4c2b982e 0x2cc42cb4c2d86ae 0x53a617c5c70c5e) (w 0x141c6114c318a0e 0x141c6154c3381b6 0x305660a88fa986b 0x1dec0aa874b00f6))) (q (q (w 0xfc409884ff03d2 0x7a40bb4c3787da 0x30d461b41e983e6 0x2f9c61981e91862) (w 0x240c04a897d1856 0x30c65ad862e9857 0xfbc1f885cb087d 0x30d63ea862e9867)) (q (w 0x265c3e94c378f4e 0x30e61cb8654932f 0x55261dc3970ca5 0x30541f681e900f6) (w 0x53c0aa80db07da 0xfcc1f88afa80f7 0x122c2558c2481b7 0x141c2c1857d09f2)))) (q (q (q (w 0x7a65f3891103fe 0x13ec3bd874b00f5 0x7fc1f8857d0aaa 0x17c4259801280f7) (w 0x6fc312862302fa 0x309a0dfc3590ade 0x6fc2bf856f89a2 0x2274483830907d2)) (q (w 0x142c47d85cb0b8a 0x6fe0ff85b71222 0x1ec2aa80df134d 0xfc40ff81bf0afa) (w 0x16e4485407b87de 0x23fa57dc907037f 0x240c31781e900f6 0x30ac4be8095132e))) (q (q (w 0x5e4177812e80f7 0xd5c1c7838d1442 0x13fa0f4c91113d6 0x103c27a497d97f6) (w 0x3046608862e97cf 0x240c27f896d0fa6 0x30561f88229113a 0x7c40fd835702f1)) (q (w 0x30ba0f4c1e9066a 0x2272613c3f307de 0x30544838c2703d2 0x19720f4c095041a) (w 0x7a419b4c158aca 0xfb4616803083d3 0x7a604a81e901b2 0x1f2c193863d17b9))))) (q (q (q (q (w 0x139c3b987690cf6 0x65c0cc811f11fe 0x47e06f83f307de 0x19720ccc1f107c9) (w 0x6625eec6030ad2 0x5ec0bb835706b2 0x36445b8311023e 0x25406c83ed119e)) (q (w 0x17144be411f83d2 0x141447d89030333 0x7ec2a28097184f 0x309a615c90707e2) (w 0xd745594c2787e2 0x1f5433d87a7064e 0xc440df862f0fbe 0xde460041bf920e))) (q (q (w 0x213407781bf1232 0x20ac04a83f11856 0x22dc467831100f6 0x23fa08fc11f03d2) (w 0x20ac1f7811f17fa 0x47e0f488b700f6 0x6fe2fd83950ca1 0x151404b8bf51215)) (q (w 0x37c077884d03f6 0x18ec31e8b8f064e 0x3bc5dc884c812f 0xc444b4832711fe) (w 0x17ec1ae8ac68bf7 0x1f4c31780971232 0x25b433d89b70eae 0x240c27f877f0eee)))) (q (q (q (w 0x20ac04a83f307e2 0x22dc467831100f6 0x303a04bc11f03d2 0x304c472411f979e) (w 0xd5c32941e9812e 0x302a0bcc179183e 0x5bc2b28b71078a 0x1dfa0b7c91102f2)) (q (w 0x28340b741799012 0x2ffa04ac1e9012a 0x21ac3f8870d1462 0x5be18883f102ca) (w 0x5bc426836b1805 0x25445b831107e2 0x2394467807b1056 0x309c4834095812e))) (q (q (w 0x19ec57e84f70832 0x2f7c48184ff0efe 0x2e94483416f87e2 0x5ba2fdc543184e) (w 0x21320b7c3ed0a86 0x3dc07888b7141a 0x13fc3bb89b709ce 0x23fc1f783f11206)) (q (w 0x233c03d882b02de 0x2540f4809711ca 0x25654487aa80f7 0x298a04bc54b0ca5) (w 0x3c4531416f81ee 0x2ace3ab870883d3 0x13d257ec70f1309 0x36a5e7c4f30922))))))) (q (q (q (q (q (q (w 0x180c32e4bf58b86 0x15be488856e97fb 0x26125ffc74b087d 0x21ac48183af146a) (w 0x28d62aa83f10aca 0x13e2600c1fb0afd 0x26945f44c038a82 0x1ee03d8914934b)) (q (w 0x1c32605c1ef0b01 0x1fc41d781b50d6e 0x307e20d85a4981f 0x15f2613c4d10b05) (w 0x3dc2734c2b83ce 0x13440084c2d87de 0x15f42c1851f0956 0x30f6032813c985f))) (q (q (w 0x282a61fc11f0af1 0xde41934a0b8a3e 0x310e2e5862e9883 0x194c1ab8c0702f5) (w 0x245403d800f0a86 0xfbc07889a4980f 0x311e1f789a4988b 0x3f445b839113d5)) (q (w 0x24440ff8c4701be 0x311e4268c451056 0x71a5fbc51d17ed 0x147c0f5812b078a) (w 0x288c0bd8175015e 0x22dc007891106ae 0x194c42688ff01fa 0x20ac62388e517ee)))) (q (q (q (w 0x269447f884d188a 0x1ec1f78c0711fe 0x152c60240af922a 0x15e2057c915015e) (w 0x30b451a88ff0bf6 0x152c08f8a0d116e 0x1dec3a58777136e 0x240a0e3c3f109fe)) (q (w 0x245460980af815e 0x18bc5ad8c328bf7 0x1c444e89a58b96 0x265c3174bf780aa) (w 0x139a603c5cb180b 0x141c47f83ef13fa 0xfa4177838293fb 0x2134154896507ca))) (q (q (w 0x52c0958c210a5e 0x240c47f89fd01be 0x7fc00789110a0e 0xaa65fb8c07113a) (w 0x21344fec3111881 0x23fc08d8115116e 0x1ddc33d89b709ce 0x5540b580df0efe)) (q (w 0x7fc1f78bf70552 0xea41ab83e482d7 0x54c095833f02ea 0xc9c37f8973001e) (w 0x22dc426831106f2 0x7fc06f811b022a 0x5ac47d850b00e6 0x15f426688868553))))) (q (q (q (q (w 0x5dc2a28bf78b06 0xaa40a6812b1416 0x1cc0ff800f1222 0xaa60b588fb0a16) (w 0x7fc4888c1717ed 0x23fc0b588fb0a16 0x14744d0416b8552 0x150461742a98a3e)) (q (w 0x31145cf88ff0022 0x5dc0f889031222 0x20ac007884d0552 0x24642fd88e502d6) (w 0x233c03d8915015e 0x442a48c2e97ef 0x2272603c911173e 0x1dfc18486a717aa))) (q (q (w 0xd5c1f884ff07ce 0x2f560be890306b2 0x20ac00782a9180e 0x23945fb81fb02d6) (w 0x245405789190bf6 0x2c62154c07b119e 0x24446178b5f033a 0xf9a0b3c16703e2)) (q (w 0xd5c2c0819d8c26 0x5ec2b283c10cba 0x3c0f881671416 0x1a8c3a58c3e82cf) (w 0x8044038065027a 0x72c28f851d1416 0x21ac47d884d02ee 0x148c2a28b8e82f7)))) (q (q (q (w 0x7ec5058bd48c27 0x3c154816702f6 0x17ec472816b1056 0x245403d80af1232) (w 0x2f540bb4167919e 0x47a0bbc51f0ae2 0x15143bd857f0e96 0xfc4481850d09fe)) (q (w 0x47e0fd882b02ee 0x308429184d70afd 0x47c282890311fe 0x47e415817703f6) (w 0x14144818c4511fd 0x47c4268bf302ef 0x47e48a882b07e2 0x5ee47d83f117dd))) (q (q (w 0x2454415884d02ee 0xaa60bd891482ef 0x135c2b286130afd 0x240c27f8777136e) (w 0x47c0f881770552 0x17ec472816b02ce 0x3c48a80af1232 0x1ee46783f100f6)) (q (w 0x2be0fd838f0349 0x239432f81c71231 0x30b406f88b7015e 0x21344db861309ce) (w 0x23fc27f8c450eee 0xfbc1f885051206 0x15fa08fc8cf00f6 0x47c0bd41678aca)))))) (q (q (q (q (q (w 0x5ae285817a823f 0x25f20bbcbc50fa5 0x2e94609417b87e2 0x47c0b5882a838f) (w 0x9bc02988e6823f 0x46c0a283ed0836 0x124c4168107022e 0x5ae11485a10b4a)) (q (w 0x7fc154c65f11c9 0x2f1c167861a8bf7 0x24644e985ef1446 0x282e48884d70bf6) (w 0x23ec5eac0671349 0x22740fe88071416 0x26920b5c11f02d6 0x2f0c47d49a580d2))) (q (q (w 0x298409c49a5934a 0x2392530c3ef1417 0x3c442681fb038e 0x7244d288ff14c2) (w 0x21340fd82a8838f 0xaa60e48a6101e2 0x9cc1358047010d 0x197c47283090402)) (q (w 0xaa447f899d14f2 0x8a42d085ef1232 0x5ac41581c7113a 0x71e008856e82d7) (w 0x15f426884c90aba 0x47c0b589110b06 0x201c0fe858282d7 0x1a403384bb1056)))) (q (q (q (w 0x1d3447d8c33172e 0x23ec44e8bf50f66 0x16dc2e685cf1216 0x5ae08f88cf02d6) (w 0x9cc13782f304a1 0x36e3ed80da8553 0x15be48585b91809 0x241a4cec5c70c5d)) (q (w 0x304a0b5c16b0ade 0x1f544db8b8f0a86 0x2986291862f134b 0x186c1678a230ca1) (w 0x16dc48885ef0c4a 0x15dc2b7890714c2 0x2b0a530cc1302d6 0x17cc4b286051442))) (q (q (w 0x2b0e48886250c46 0xf7c5af83dd06b5 0x18bc2db8ac31222 0x241c53088e5132e) (w 0x5ac03d85770ade 0x28844b2835a8adf 0x244417b830316be 0x44612435b80f6)) (q (w 0x188c24b84b3132f 0x298628d89110c4a 0x173c48580db1139 0xd6c53040db8b6e) (w 0x233c0b580db0ad6 0x9ac16883e886b7 0x8a44e38a2105e6 0x23ec4038bd5113a))))) (q (q (q (q (w 0xd6c2c084d709ba 0x36c2b7811f1222 0x288c609435b919e 0x2b1c48c456b9222) (w 0x15ae179856b0cbe 0x71a403ca610b01 0x304a0e3c4c91222 0x12340e34a618a6e)) (q (w 0x47c2b588069587 0x298456180db0ade 0x5ac467835b11ca 0x15ae29189a481b7) (w 0x239406d889d1822 0x309206dc16b06b6 0x24645578561110e 0x18bc2e2865f11f6))) (q (q (w 0x298456185810ad6 0x25941f4435b9222 0x15ae48883090efa 0x155427dc4fb1205) (w 0x2e3c29a8ac30b02 0x1f543e989b712da 0x23942b5889d133a 0x15bc06d890706b6)) (q (w 0x5ac291811f07e2 0x15541f884fa81b7 0xd6e488899682d7 0x5ae561816b0b01) (w 0x2bea27dca010c5d 0x18f448c856b958e 0x1f54193862f06ba 0x1da44db867b0f96)))) (q (q (q (w 0xfbc06f84e70ee6 0x23fc45b831107e6 0x7d42a581a48adf 0x3dc07e882b109a) (w 0x1f542b5862e900f 0xfbc40384e7136e 0x15bc47f88b700f6 0x139a2b5c8cf01b6)) (q (w 0x201e1f7856f97d6 0xe5c2be8a3511c9 0x20ac42681f50a96 0xd7440380f701fa) (w 0x233c188811f0ad6 0x15ae47f80db116e 0x160c2be855d038d 0x1da44b6816a838f))) (q (q (w 0x2adc0e386130a72 0x3f4415884d03fe 0x18f43e5416b81ee 0x5ac27388070ed2) (w 0x15ac48c865f11ca 0xc4408f83f307de 0x23fc06d88b7119e 0x197c06f8c1882d7)) (q (w 0x1fc438686a50272 0x79c41588e510d6 0x15ae0e481f503f6 0x71a309c55d0af9) (w 0x47c2a2856b156e 0x36c45b88cf0622 0x157429041c782d6 0x2f8a03dc07b0ad7))))))))) (q (q (q (q (q (q (q (q (w 0x2fa4415877f01de 0x28d4472890303fe 0x13442c185790392 0x47c03d891306b6) (w 0x213446780db116e 0x3bc542407b838e 0x17ec1d4882b130a 0x158430185810cba)) (q (w 0x2b0c48c835b06f2 0x1ec2a185350a82 0x22dc4678311023e 0x71c426816b01b6) (w 0x12ac256865c80f7 0x47e0ff858081b7 0x24520b5c5651815 0x24c067407b80f6))) (q (q (w 0x274a0e3c4d50127 0xe74563435b873a 0x201e26286228bf7 0x1872415c3111311) (w 0x94c2ea486b8c0e 0x23ee3018622919f 0x6924cbc0730299 0x164a4d2c1f30226)) (q (w 0x274e1f983ef0b72 0x168a500c10917cd 0xc843ab4a358be6 0x2a162a184f094c3) (w 0xcda55bc5430c9d 0xcc0a84ac38236 0x41c19b4afb8056 0xbfc5e34b8f8452)))) (q (q (q (w 0xe3c4264b978be6 0x2f8e07b813897ab 0x2e2623384c91711 0x4400680130f35) (w 0xf0c55e4be9926a 0x2fce114833297df 0xaba4e1c2ef1385 0x113422b84b10092)) (q (w 0xcc277841e97eb 0x109412b843e89df 0x14442324bf792d6 0x27a445a4487890e) (w 0x301607880f71096 0x212a603c0350461 0x131c56b4c0b873a 0x2b5e0f88b0a898f))) (q (q (w 0x304607580ff0ce1 0x3400880130f89 0x43c06e4c139076 0x130c2668010982f) (w 0x30964b684fc9833 0xad4616c355051d 0x2f92617c6530c9e 0x14240aa4be58396)) (q (w 0x15043574c33810a 0x1b1c583821e8d5f 0x30fe37686e90cde 0x25b41a0803f09fd) (w 0x31063ef87d30e1e 0x26143868a3109f9 0x2ce659c862e988b 0x2a7c2d94c478272))))) (q (q (q (q (w 0x2b0c2ce8aca953f 0x48e091890c8b3b 0x224a486c3ff0b2d 0x45c3904c498cbe) (w 0x155432e4c4b820e 0x313e27d84e4989b 0xd025fcc97317f1 0x81c5ebc62f17ae)) (q (w 0x220c2db8c518412 0x31444414c539126 0x16e44474c519126 0x168262acc511126) (w 0x315444682290bde 0x17044474c5398a6 0x224c6288c5310fe 0x824103834098a7))) (q (q (w 0x31560e48a68840f 0x1072521ca4309f9 0x17fc6264c578012 0x3166249841a989b) (w 0x1d5a62dc1ff07d1 0x2252105c20b0412 0x20b2624cc531892 0x46c6194c4b9896)) (q (w 0xe045f94c3383fe 0x317e0eb813e98bb 0x2a4a625c0711895 0x75c09f86a1136e) (w 0x16fc44480830ffa 0x222c085884318a2 0x37c0138721021e 0x11c6258821105a)))) (q (q (q (w 0x173c139826b00aa 0x22441148c5d1386 0x221462988951126 0x314209fc88f1892) (w 0x21fc449888f0b82 0x16e4628413f827e 0x4fc449888f111a 0x1df454b8a20827f)) (q (w 0x267c3004721975a 0x15140fd85828ffb 0x201a43fc4d70a0a 0x18f419248078c06) (w 0x224626b8a08911f 0x22424cfc42109fd 0x223c10548918a16 0x824103870913da))) (q (q (w 0x220c09f8881040a 0x25cc10388828417 0x22140f983e4911f 0x22161ae83a9079a) (w 0x210c4428bcd1105 0x142c4e6488581fa 0x22262e28889139b 0x152c27280fd1085)) (q (w 0x2a5e09f88810a46 0x29f24ffc35d13fd 0x22244464a7d8a16 0x210c5638a9703ea) (w 0x18bc41080fd06ba 0x1f4c5368329064a 0x814104888f0dfe 0x4fc440820b112a)))))) (q (q (q (q (q (w 0x221441048899126 0x8245368329064a 0x19ec09f8881040a 0x221644487730e1e) (w 0x210a444c9f3148d 0xd7407786530a9e 0x2a1a421c3250652 0x27b461a488d81be)) (q (w 0x26a60f589a89127 0xee20a6c0850299 0x274406f89f38a0e 0x814103870913da) (w 0x82c44a88851116 0x81e410813f1102 0x220a255c4ab0b05 0x14142c14207840e))) (q (q (w 0x223c37f482189ae 0x81410482071086 0x82c44a88851116 0x139209fc13f1102) (w 0xd74579420593e2 0xd601a841a840f 0x7f4104c4dd0b01 0x1d3e1f9874e8417)) (q (w 0x11e237ec3f30df9 0xfcc2c3447987e6 0x1d461f987508b0f 0x2802277c49109dd) (w 0x14143f448438a12 0x22062dc8a5a8fd3 0x121a441c38f1349 0x14ec3aa44878bb2)))) (q (q (q (w 0x2216073897a8eab 0x2cca3f0c1cf0fc1 0x11cc5c4488b8b72 0x22562e48b04911f) (w 0x13a24bdc1d3181d 0x16f457544e981f6 0x28062958b2c934b 0x251a52dc47f16c1)) (q (w 0x2062536c5c10b8e 0x245a543c8af0106 0x2c0254bc8af00ea 0x2d42575c13f01da) (w 0x2b145d74af38026 0x298653084e69603 0xd0245cc8b90c5d 0x2c1612083110e1e))) (q (q (w 0xafc163866b04b9 0x19ae4d282410b7a 0x904188867d0db1 0x2c84318862c8cfb) (w 0x165c2ca88fd0906 0x19f412e8b050f56 0x2dac03d867f0f6e 0x19ac2c282410b7a)) (q (w 0x26942ed82150622 0x18d4316466b827e 0x2c6c319862c8cfb 0xa5c335867d0906) (w 0x2c143d585970b2a 0x16f412e8b6b00f6 0x1802316c5850482 0x4fc5d8466b8f82))))) (q (q (q (q (w 0x13944f8832c8cfb 0x193c328852306ba 0x1ede2a5884a8db3 0x25aa3e0c53f13d1) (w 0x2fdc2cb476b8ed6 0x1dbc3d6874b0f52 0x23f62c28a470ed2 0x13fa596c4d90b05)) (q (w 0x135c2864b33884a 0x4e25a8c57d0afe 0xd2c19e4b619302 0x10942d74b898692) (w 0x2d5a5d7c585175b 0x14142bc4b579296 0x240934bb189ae 0x1e3c2ad4127801e))) (q (q (w 0xd025fbc6f1179b 0x138a5bcc96b16f2 0x19f42328c0f8a4a 0xd0261ac13f0ce2) (w 0x1a5c0804c498632 0x882625c13f0cc6 0xb9425f4c518526 0x3dc0728b1098a7)) (q (w 0x97c09d829301ea 0x2c4609f806904c2 0x31864ce8c250fa5 0x2b0a5fdcbfb09f9) (w 0x5525d9c11b1766 0x13da631c50703fe 0x46c19a441d883a 0x3400987cc98cb)))) (q (q (q (w 0x15f2633c8170022 0x15242bf44ab8956 0x15842bf4c6989a2 0x1e9c3e84c6b8986) (w 0x18bc3ef87d50cf6 0xacc6164c6d81ee 0x27240d181a505aa 0x20b45b741a3838a)) (q (w 0x155c27e41a5821e 0x27263a2842c838b 0x4e401d80f50ce2 0x2dbe09f8af7027a) (w 0x199c07a840509cd 0xfc216873d0de2 0x2dbc0d6834315e2 0x1a9c4db896d09fe))) (q (q (w 0x1f543e985570e1e 0x4fc3178bfb0fbe 0x2dbe0e9813c880b 0x2b9a0adc13f02b5) (w 0x4fc3314ae7827e 0x1e09f80068cc7 0x19c2333c13f0ccd 0x4fc3344671827e)) (q (w 0x19be09f866e8cd3 0x1bba376c13f0dd9 0x4fc37446ef827e 0x19fe09f867e8dd3) (w 0xa02349c13f0d25 0x4fc4ea4281827e 0xb7609f82dc93ab 0x2dca58ec13f1639))))))) (q (q (q (q (q (q (w 0x4fc2994b73827e 0x40e09f81028a67 0x1c725a4c13f1691 0x4fc5ca471d827e) (w 0x1c1609f8704972b 0x30fa608c13f1821 0x16e446d413f827e 0x8544524c2d91b2)) (q (w 0x30442324c3f9276 0x31c62e9892898df 0xa9615882a50c3d 0x1b430fc6630d01) (w 0x87c33786ca8d03 0x2ef62c28bbc98e7 0x186a63ac0f116c1 0x119263bc5f5099e))) (q (q (w 0xe0c5514c798ce2 0x31ee4ec88229547 0x26942ff856d0cb9 0x16f431787d30f5a) (w 0x20c4276844c98fb 0xf9c27286170c32 0x25ac63e8421105e 0x1eb406f84ef0b66)) (q (w 0x1f543e98339136e 0x904445862f041a 0x161441e88271066 0x2e0463d88370b7a) (w 0x17944d185231076 0x2b1c41a83910ca2 0x7dc1f344ed8722 0xd0431585b08c33)))) (q (q (q (w 0x31f63878c7b8f5a 0x209a63fc7df0fa6 0x1892640c3a9130a 0x8541944c838bde) (w 0x9c4014826a990b 0x321e07788528053 0x322615b82b50351 0x31ca553caa70b25)) (q (w 0x31ce1928327003e 0x10942138c1108f1 0x32360e98b609917 0x323e14182890741) (w 0x31e2614c36b1851 0x138c07d80e907f6 0x324621384231526 0x104408c850909f1))) (q (q (w 0x325618488ac9927 0x17842f184d70c35 0x32662f08650992f 0x11b42cf80350b41) (w 0x1b8413140358bc2 0x2fe44c246e18886 0x32765fc833c9937 0x327e3a9873f0859)) (q (w 0x2a264ce8a890fbd 0x26fc4568c4312b5 0xa341458927177a 0x1f542858935041a) (w 0x2ef649a84e5136e 0x17042dc89bf1159 0x256c4dfc28d0516 0x46c49a852f177a))))) (q (q (q (q (w 0xcd4199885d01be 0x13ec5494bbd8bfa 0x46c089893510ba 0x2ef44af4ca181be) (w 0x2ef64a983d91932 0xcc40aa82670465 0xa1c5ab85b91942 0xc423b847308da)) (q (w 0x2ef44a98c9912be 0x1682018c3dd07b2 0xcd465085b7137e 0x32644af85e10062) (w 0xc64ad895307b2 0x170418882411939 0x254c64a83a911be 0x552018c031118e))) (q (q (w 0x256a06bc15301ae 0x90451640318062 0xa1e2e08c948467 0x2dfa1ecc2410685) (w 0xf0443c88df03a2 0x319c45680630752 0xc4609830d0612 0x254c236847308ee)) (q (w 0x249c03386e08063 0x11cc1868c6705b6 0x167c1fc846d08ee 0x186c25d85a1041a) (w 0x22b464b85e30bc2 0x98412088de8dc3 0x19c31787df0dc6 0xb6c37085cd124e)))) (q (q (q (w 0x11cc1868c67115a 0x256c143846d08ee 0x11ce07b813a850f 0x4ea275c3f909d5) (w 0xa1c4a546e18d4e 0x155427e8940850f 0x25024dfc5e30cba 0x22b432e855518c2)) (q (w 0xa1c2f1803112b6 0xa1e12082608063 0x318a04ac0950b29 0x1a945f24b7f8232) (w 0x2a6c64c4bbd8e06 0xc254dc28b12be 0x8042c140318612 0x272633889c898cf))) (q (q (w 0x167a018c03112a5 0x52a603c5a1180e 0x4241fb41118222 0x32561ae83388213) (w 0x15fa64cc65f12bd 0x17843274c9d8a8a 0xa6415085949943 0xffc01a894a9947)) (q (w 0x249c3ee874d0876 0x32842a1862f126a 0x12ec2df8941084a 0x257c64b861b124e) (w 0x23d42f085e30cbe 0xd64ad89530062 0x13fa035c61f00d5 0xebc43c461f8856)))))) (q (q (q (q (q (w 0xea432e856511be 0x1c3c1ec494b8bc6 0x254c46f895f8fbe 0xc601888f51296) (w 0x18ba4a5c55509f9 0xc62db88ad0062 0x174c456cb33124d 0xc431787d312da)) (q (w 0x254c4a080350b6e 0x1a4131403192b6 0x180437787c6806b 0x325e21289408ddf) (w 0x23f2650c20d0649 0x178c30e4ca58b86 0x2cca653c0310bc2 0x1d2421d4ca992da))) (q (q (w 0x26cc19247498b26 0x32ae10a83249367 0x139a4d9c2151365 0x325c2204cad87fe) (w 0x249c25d881700ca 0x325e1d483d8902f 0x135c26e8c31102d 0x187431085b712a6)) (q (w 0x256c01885e10bc6 0x30c61d48984902f 0x20ea657c0e31729 0x2e642c94817902e) (w 0xffc607483b8b2e 0x303e57385b29733 0x165a658c0e50275 0x220210bc217080e)))) (q (q (q (w 0x90e1218cb38856 0x19a265ac0690885 0x197265bc6e9047e 0xec27f4cb98752) (w 0x15f426c850c9977 0xfc3384cbd8afe 0x33061a8815e997f 0x2b5261cc54b1871)) (q (w 0x326401885e10bc6 0x22b247ac8f512b6 0xf1c504895309ae 0x18bc3e9896d137e) (w 0x256c40b828d0516 0x324427f428b91ea 0x1f4c2ab89b712da 0x175c3178bfb0faa))) (q (q (w 0x24d4297895b1222 0x2a6c2858507124e 0xe3c42e89df10f2 0x205c0ff803107d6) (w 0x154c32c857c851b 0x205c23b846d0236 0x2fec2a98ad88baf 0x256c23b846d09be)) (q (w 0x2ecc2ce861c88db 0x205c01885e10bc6 0x11dc61981a488ef 0xe3c31c846d126a) (w 0x205c0ff803107d6 0x1140a781310ef2 0xfac1c7828d0bae 0x7fc31c89df07d2))))) (q (q (q (q (w 0x205c018828b1536 0x25b461889be8063 0x18bc3ef87d30e1e 0x256c01888c711be) (w 0x11604288e68063 0x2502098cbf91861 0x16dc65340318062 0x19c22040318062)) (q (w 0x44603c81108517 0x16c2146c3ab0dd1 0x9a2236c2c1058e 0x4ea23bc237041a) (w 0xfc130459d80b6 0x1786216803b0baf 0x16c33884ff0e8a 0x19660e98c468bc7))) (q (q (w 0x199a40bc4a109fd 0x178c39e8261047e 0x39427e84a10bc2 0x178e03d84ff01ea) (w 0x19c242ec67d09c5 0x144427148798c3e 0x22b639c84650812 0x231e42c8a0d12ad)) (q (w 0x237e2018b4d09c5 0x212247ac65f11c5 0x7242bf88f50a96 0xc6c1a7834b07ae) (w 0x10a45e2434f8e5a 0xd3a47ac5150ea6 0x155447a87cb09ae 0x237c18e87df184a)))) (q (q (q (w 0x1f544db87a70b0a 0x90c07a86690cde 0x231c31787d30f5a 0xd3e07280f10cbe) (w 0x177c13f86e70f95 0xc74003834f0dcf 0x90c2c280e501ea 0x231c31787d30f5a)) (q (w 0x18021a7c0f10cbe 0x95435a88810946 0x1ef43e38b211116 0xe7432a44a3857e) (w 0x213448c85230bca 0x128a32acb1313a6 0x1eb44b6865510f2 0x39407a80f10fa6))) (q (q (w 0x26dc3d3858511be 0x16c2251c62f0faa 0x2206315884d8c02 0x14c42ad873b0f05) (w 0x13f427f8bcb0942 0x120432c87d312da 0x1f544db84e709ca 0x144c3e5473b8c5e)) (q (w 0x13f42148b3491eb 0x1cec0ec8c469223 0x1594606473b8cbe 0x1b249ac1ef124f) (w 0x24443a9494183b6 0x25b400386690dce 0x1e1c29849118f5a 0x15945a849538de6)))))))) (q (q (q (q (q (q (q (w 0x26fe26b845092b7 0x1b24e9c45f0a61 0x22c254dc4650d0a 0x2dec5724ad58cbe) (w 0x37c2c4834f1092 0x83432f873b01e2 0xc6c13b85ed1116 0x144428a84e30f96)) (q (w 0x21e43de866f184a 0x3c432f86551222 0x3d43d6824301ca 0x26dc3d388df0e76) (w 0x25b418e85850faa 0x2ea21a7c62f0fa6 0x197c251465580d2 0x175a1a7c73b069e))) (q (q (w 0x128e33884ff00b6 0x175e27f84a10859 0x13f427f84a10bc1 0x1f7c37184a30e8a) (w 0x3d431787d312da 0x144427e4ad981ca 0x2d94525842308ca 0x22541ff8a4714b6)) (q (w 0x1b8c03d84a315b2 0x1f543d389b70fbe 0x1f743a687d312da 0x2b6607280f50c5e) (w 0x2fea373c5dd0dcd 0x25b433887450bae 0x39407a862f0fa6 0x16c1ea813c8baf)))) (q (q (q (w 0x18bc3ef86a70bae 0x1d9c25f43d595b2 0x292c21384230ce2 0xf5444a83ff14b6) (w 0x18bc3ee874d0faa 0x2b6417480e501ea 0x144429943d59216 0x291c2138a5b16ca)) (q (w 0x1e9c4db889507fe 0x3d43ee874d0faa 0xd3c1ea45338942 0x2e64216434f8e76) (w 0x19c41eac74508ca 0x21145068ad48baf 0xd3c39d890b81e2 0x31242ed8c78869f))) (q (q (w 0x1bc239dc241134a 0x312439e8257164a 0x32ec39d89c9085a 0x2f2c24083ff080e) (w 0x1c3c27284e70276 0x1e9c4db87df0d4e 0x128403d87ad0faa 0x1f4c4b684fd09fe)) (q (w 0xeb43354a4b8c5e 0x90c4af89a50cd2 0x175a335c7d30f5a 0xffc2998a5b16ca) (w 0x1e9c4db89c9112a 0x12843ee874d0faa 0x982299c0e501ea 0x8fc02d8343079e))))) (q (q (q (q (w 0x3943358533161a 0x1a9c3878a4b01ea 0x128403d87df0dc6 0x1f4c4b684fd09fe) (w 0x32ec54d43cf8c5e 0x12041ff840703b6 0x139c09c813b1796 0x13fc250807b09ca)) (q (w 0x25b4455890b09fa 0x1a9c3ea89b70fa6 0xd3c1e7862f0fbe 0x19ae1068332869f) (w 0xe4460548959116 0x268c466490b8ca6 0x98c15d824c94b7 0x13642bf4a9b84be))) (q (q (w 0x148c2aa88d31006 0x32c462380630392 0xc742728bcb1222 0x90c5fd87df0d4e) (w 0x1d3432a87d30f5a 0x161446f82170fba 0x18bc3ea89b70f4e 0x2b6650688488cab)) (q (w 0xb6c180806304c5 0x7ec32583e70b22 0x2bd442488e3071e 0xd2c1a38ad9119a) (w 0x145427187cb0636 0x244433781c50a22 0x237c32a80f101ca 0xc742c28243042e)))) (q (q (q (w 0x26dc3ef86e3069e 0x25b43ea89790f4e 0x2fec31787d30f5a 0x1e0c25086ea8603) (w 0x12045e5853102ee 0x1f544db84e509ce 0xd2e2ce8670868f 0x13fc32ac03f04bd)) (q (w 0xc0446d491180b6 0x8345ea83308603 0x139c2cb80df01e2 0x26dc1f783f311ca) (w 0x7141db43f38f4e 0xb1c23283170e32 0x21e446f83410cce 0x904121895f134a))) (q (q (w 0x26dc3ef870f0b0a 0x12843d687d50f4e 0x1f4c4b684fd09fe 0x292c07280f50c5e) (w 0x1a4c38c83b692bf 0x9841088405057a 0x24442138343062e 0x14cc11f8c4100b6)) (q (w 0x1f7c371870f12be 0x13f427f84a11496 0x257e31787d312da 0xb6c0e48b0f0685) (w 0x14cc2f18b0d047e 0x216c4d283ff071e 0x257c2ed8b6511e6 0x13fc52584fd01e2)))))) (q (q (q (q (q (w 0x25b43d683f30602 0x1c3c35386e30f4e 0x18bc3ef87d50fa6 0xfce44c8301869e) (w 0x744299ccc101a9 0x1b4578831903ae 0x119435686850ce2 0x12041ff84071976)) (q (w 0x139c09c813b1796 0x13f427f84a109ca 0xa4455e828e8bc7 0x17fc35a82450dda) (w 0xf041f3865d059e 0x218c3e581fb062e 0x119433781c50a2a 0x161443c842b11be))) (q (q (w 0x12843d688ab113a 0x25b427e855509fe 0x152c5a84abd8062 0x2af44544b2183f6) (w 0x3d40728845071e 0x25b41f985e301e2 0x1c3c35389b70f4e 0x1f7c3ea87d30fba)) (q (w 0x2274455889b0c5e 0xc6a180c34f0602 0x320a1a7c22104ee 0x17ec42443f38b9a) (w 0x9d412645fb91b2 0x2a6c628822104c2 0x13642e68450849b 0x2524492881504eb)))) (q (q (q (w 0x1a403080630e66 0x4ec21084a100aa 0xfe41f7848109fe 0xc0427284e71796) (w 0x1f544db87df0d4e 0x2fec31787d312da 0x2af632f88cc902b 0x116c59ac4590ab5)) (q (w 0x19c46288910969b 0x2442251c6cd0946 0x1b9c36480070442 0x156a110c96d04f2) (w 0x5ec25186c98f2e 0x1f7c37180f501ca 0x13fc250831d0602 0x2fec28887d312da))) (q (q (w 0x156a373c62f102a 0x2dee27f84a10a22 0x23bc425835b11f1 0x206c0fc8b5086b7) (w 0x2e6646c8ba510c2 0x2e625d4c6370f95 0x14ac1ad8b6f00c6 0x4cc26f822108ca)) (q (w 0x5ec25180f10d4e 0x1f4c4b680f501ca 0xc7431787df0dc6 0x14ac2324b998a46) (w 0x2ece29188f306b6 0x2c3403483d91391 0x2ecc0e98b6f075e 0x1c3c28886e71732))))) (q (q (q (q (w 0x128407885550d4e 0x5ec2518bfb09fe 0x25b440a80f501ca 0x18bc3ef86e30fa6) (w 0x932373c31d0602 0x199c33786cf0d96 0x1a42128427161b 0x2e662ad845b115a)) (q (w 0x116c456842511e1 0x13fc25088f30ab6 0x5ec251879717f6 0x25b440a80f501ca) (w 0xc043ef86e30fa6 0x18bc3ea89b7063a 0x26dc1108b989767 0x1e5c27f84a10faa))) (q (q (w 0x3d4072817b0946 0x1f7c37187d312da 0x83419b4b998c5e 0x1f2c18b82dd04c6) (w 0x109421384790cde 0x116c28a88ad00d2 0x2ecc5cc855b08c6 0x2fec27f84a101be)) (q (w 0x3940bd84a30f2e 0x1f4c4b6881501ea 0xc7418087df0dc6 0x2e6631787d5136e) (w 0x9041438c5104bd 0xa1e33789c90d96 0x173456680c308a1 0x14e458186030972)))) (q (q (q (w 0x74440284d90afe 0x1f7c353813d0392 0x1f4c4b684ff0842 0x23a423d884b07f2) (w 0x1f544db84e307f6 0x9d440240c38c5e 0x23a4061805500c6 0x23bc479846507f6)) (q (w 0x5ec25184ff0842 0xfe418e87df0dc6 0x7143ea89b709c6 0x30e31787d312da) (w 0x234c13ac5cd137d 0x1541fc842111b2 0x13fc3ea89b709c6 0x2dbc03487d312da))) (q (q (w 0x2ece31787df0d4e 0x27245d9824114e1 0x30c5b7806900b6 0x1c3c18086e71732) (w 0x3c42aa87df0d4e 0x5ec40a80e501ea 0x1f4c4b684ff0942 0x253a02dcbfb0c5e)) (q (w 0x2442061c8571642 0x25b43ef86e31646 0x1e5c5bd46e78fa6 0x3d4072817b0946) (w 0x1f7c37187d312da 0x156a488c31d0c5e 0x13fc250840908b6 0x5ec25187970e72))))))) (q (q (q (q (q (q (w 0x1f7c37187d312da 0x1f544db84e3063a 0xa6c05f4b238c5e 0xc5c37682e504c6) (w 0x156c23185150f96 0x77c1268239014a 0x1a2c35e86cf0d96 0x11e4333866f1622)) (q (w 0x109421b8427027a 0x24442718b2300d2 0x1f544db86910d4e 0x1e5c27f84a101e2) (w 0x3d4072817b0946 0x1f7c37187d312da 0x2fe1e4831d0c5e 0xe3c3738ae91391))) (q (q (w 0x176c2ee885b0442 0x1eb43ef86e3063a 0x268c47141df8fa6 0xd041da88808443) (w 0xa6e202824107b2 0x77c232852b0442 0x1f1c27f87ad0e1e 0x1f7c371817b0946)) (q (w 0x1f4c4b681c5063a 0x15ea110c5230c5e 0x143409e84bb0392 0x88421a8069196a) (w 0x4cc26f852309c2 0x1f743a687df0d4e 0x39407a80f101be 0x314413042218c5e)))) (q (q (q (w 0x201c5a2443784be 0x200c5b1807700de 0x14e402a813d03a2 0x7ec5a882750b9a) (w 0x137c46c884911a6 0x10843ef86a70266 0xfe43e9896d09fe 0x18bc3ea89b709c6)) (q (w 0x77c23d829b0062 0x13fc3d6870f0812 0x5ec25187c70e72 0x1f7c37187d312da) (w 0x1f544db84e3063a 0x152c4ae406f8c5e 0x1c5c1be864b0afa 0x177c13f827910b6))) (q (q (w 0x119433781c90bb2 0xfec213850d027a 0x138c037843500d2 0x137c05f81c50442) (w 0x25e44db86a70266 0x3c406f85550faa 0x5ec25184ff0942 0x1f4c4b680f501ca)) (q (w 0xc7431787df0dc6 0xb1c1db406f8792 0x2054037805a80ef 0x19f202dc30117f6) (w 0x1cca037c01d0872 0x4ec250801d0872 0x77e5e580bf89fe 0x22ac44e830117f6))))) (q (q (q (q (w 0x1f4c4b687df0d4e 0x26dc27284e70902 0x88602d862f0faa 0x139c24081df09f9) (w 0x10ac45441df89ca 0x9fe44e867d04f3 0x226c19a839d15a9 0x1af63338bcc8537)) (q (w 0x37c14d46e78942 0x16c11080f1108a 0x9fc21288a88537 0x25b427f80e501ea) (w 0x884180862f0fa6 0x8bc3c9427f80b6 0x1014431833902ca 0x19c443c8037084e))) (q (q (w 0x148c28880af08ca 0x22ac44e827f09c6 0x39407a87d5136e 0x25b427e84ff0942) (w 0xe3c44c862f0fa6 0x88406f80f1108a 0x16c14d8301114e 0x128444e86bc815f)) (q (w 0x259418683e684ff 0x6b43ff87050522 0xc4455889d03a2 0x9d602a82748d7b) (w 0x272413f86bd027a 0xfe41fd88a104f2 0x1f7c353870f113a 0x128421080e501ea)))) (q (q (q (w 0x1f4c4b684fd09fe 0x229c1c788990c5e 0x211414d81fb0602 0x116c02d822101e2) (w 0x136404c4279815e 0x15f42bf822f0a1a 0x22c461c869d1912 0x138c291852b0352)) (q (w 0x7ec057847b04f2 0xc04453813309be 0x155406f87d5136e 0x18bc3e9896d09fa) (w 0x3c4422829b071e 0xcb202dc05b0442 0x2be63682150c92 0x238a110c1e712b5))) (q (q (w 0x9e629188d9174a 0x9fe1bf82810e29 0x1f2214dc0f71165 0xa842f643018026) (w 0x2bc45942a1865a 0x192652588b2815f 0xfbc4b688c5017d 0x177418a87ca817f)) (q (w 0x4ec0ef806f0bbe 0x16744b680bf09fe 0x139c24083ef1796 0x26dc32480bf89ca) (w 0x1f4c3ef86a70faa 0x1ef42f6459d8c5e 0xcb418a8ca30696 0x31b410a858b14ba)))))) (q (q (q (q (q (w 0xfbc3d3867b0b3a 0x2fc27284e70902 0x1f7c35387d5136e 0x292c057862f0fa6) (w 0x19ec35384e5017e 0x1f4c3ea89b70fbe 0x2be5fd805b0c5e 0xc6a05fc3cf0535)) (q (w 0x257c459431b8cde 0x3dc46288b7017e 0xd2e6068800817f 0x14321e7c98b0c9d) (w 0x116c456857d086a 0x137c43281e70ab6 0x1e5c46288b70aaa 0x232c2a583ce87df))) (q (q (w 0x197c07b80bf1492 0x2bc02d80f7116a 0x16762a58c3a879f 0x192600680110601) (w 0x16041f7848d01b6 0x143c45684350a1a 0x155426f845f08b6 0xc40fd88c5116e)) (q (w 0x1a7640b846487df 0x2cd446288b712da 0xf043cb813307de 0x9d414343ef90ca) (w 0xfec45d84050856 0x119429584e307f2 0x108425083ef038a 0x167446588b309fe)))) (q (q (q (w 0x2fc46084a3079e 0x292407288b7118a 0x1f7c37180af01ee 0x1f4c4b687d5136e) (w 0x2be5fd805b0c5e 0x129436785af1535 0x98c15d89d50d26 0x18409d40bf84be)) (q (w 0x1f7c35380af01ea 0x86419640618c5e 0xec4a040af86d2 0x1f742f1889884eb) (w 0x25b43ef86a70e1e 0x26dc455889d0fa6 0x225c07b862f0faa 0x1a9c0ef806100b6))) (q (q (w 0x22743e9896d0fbe 0x18444b80f71156 0x16c31787d5136e 0x2074506883e80b7) (w 0x3418043cf904a 0x135c22643019832 0x26ec4d4886887df 0x1ad616386b48947)) (q (w 0x1af6089838f1519 0x93238ac55d1825 0x161c23c86c30dae 0x232c5d288c08daf) (w 0x904512867c8e2f 0x31e240ac06f084a 0x22ca440c4010846 0x27aa488c8e314b6))))) (w 0x7d40898883071e 0x250645980311092 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(18,515044718053547161499015979150),(20,1044931881915957381),(22,125355601207437),(24,235),(26,89464347903039054343864345),(32,15680047735518695325703),(34,972888033719558297),(45,6198651001501764984857),(48,50779349004302458756079641),(53,178283313818643190094904737796),(55,247610980067397176060280905734),(59,11732629165626513375262),(61,67),(73,62871706577752443885592712),(74,267426484283635801780595769380),(75,16980082845),(84,38884340957047103400135936313234882695),(87,11363649248705133256724),(90,131401304367238),(95,147287522707013276751996913413756431298425727676533876182610935814),(97,564567761119410782825335259164),(106,1932071729677631507),(107,972865490711109768),(109,14027448510),(129,207993875794555023565875363844),(132,7859209275848755560580),(136,6235720159176139391109),(143,999917878492274841),(145,117110136447109),(147,954862087519248519),(150,10604445847),(151,1053948427489345695),(152,860254056261017653),(155,3394583733124747919368),(159,3456759802112509794809503356645026060241616900),(166,65289410611503914898604180),(173,2150128559605231334346751075393563),(174,27808430103891370167140360),(179,120960239009951),(181,118761215746193),(183,3210116313280252477465),(187,25300754502),(188,188570405363762),(189,66527433515075),(193,2048756128993477216217928395120669),(201,837758051981418645),(204,544991086088101958),(206,8818485025670910410912),(209,38884422116382780138394144179387285652),(210,7969952816526467080339),(223,139103590424749),(226,188022595969055),(227,7563957791726800871560),(239,56831393532348857358355310152226381844),(244,3210116313278843166745),(258,169880721203220),(259,139095536541757),(260,122060287508625),(261,122060287451281),(267,107598235323386772274356229),(270,10773132750418941878276),(271,10773348923201055662084),(272,990908476925649048),(281,11437445230550093045801),(289,108203325431501441642864647),(292,10846928735012546469894),(293,10847144907794660253702),(294,3300910509964962717898521519793856967237222404),(314,5354734420190529641733038620614660),(316,68176432570422),(319,307041168638452088749129302044),(320,1806001728584532012),(323,221502997016559089918075834167429225614762821153767428),(325,99135754491495030974652433),(326,119687567144360528807575596),(333,810694665794953237),(336,901313440463150630997365915668),(337,130870204740245898366582796),(338,1071984268623061157),(340,1044928033289470086),(341,76473192193778621430956192),(343,13826056326),(351,13208337187768912715823),(366,14905446628855839596585),(384,579421832554393842440318910516),(397,163425616602537183589726994436),(418,31435871731111197359398950),(419,7646775461746462017157867916984340),(421,8191345259611846770704),(423,8194816467083355486296141260275716),(429,66498004443748618063052828),(449,1053948428361777309),(460,1053946228801650845),(461,16980025517),(476,139102718173332),(478,13208364209916567396422),(487,684615316571127832),(490,4549814825290597219311190835733957231352758278),(492,1396172513494884393),(496,869299194304913553),(502,80273342496835),(503,1044953874296258756),(505,1139536613766406320),(506,108311694327940),(507,109411205955716),(514,1349339381516710144382157631800861005954932761),(516,11953940561512800755716),(525,954875284611965060),(526,68916889244805179399897220),(527,1026937276964839556),(534,12027736546106405347334),(536,13423403142),(537,1135037413527748780),(539,6004316231099598000573751083728900),(542,8117540287063193264261),(562,15053020595190753755202),(564,112709740839044),(566,13208337187768711503919),(567,113809252466820),(569,1261054628464893960),(570,120406322233476),(571,792726452276879397),(572,224307217989731),(579,15053034108739421585474),(580,130567973429475023482552332),(586,887303695062114436),(593,8117432167678129733662),(597,120960776265888),(611,71939277553794800009076881),(628,250091696365714678103039680517),(629,1531332181376016404),(630,1139516820744765464),(631,125359158239381),(637,22885113960),(640,3468379737511575330854),(652,15385134048311526514714),(665,8701851945351879022627333664309267),(693,14765744282),(695,3136252770294190981140),(707,213861857525859),(718,16980123805),(747,31058303734153268455932658215818346623107611017220),(752,6612798422729536300421297610293289),(753,321047155025504792637797505635759971279747843262455828),(757,1639370194458083372),(758,1639378441399271468),(765,1139510218238378012),(766,106115020071065),(768,201218077605934),(777,120960977666208),(780,7121298999746992775313),(783,188023401275399),(790,7261835529744121302002566739337252),(795,1819522427433730106),(804,8634058124478226268212),(810,89464347894028006462652423),(812,4464580475935166504980),(817,1751936540138848260),(818,229254349103124),(819,1769950938648330244),(820,1787965337157812228),(821,12617949221),(822,1860014135639703571),(823,1823994134176776196),(824,1842008532686258180),(825,229254349103172),(826,3481897),(827,3800452665382795665449),(828,3514653),(829,3547445),(830,247610980104290664207699984388),(831,1751958533056086060),(832,178283314408939000453610389508),(833,3252489),(834,3350793),(838,3350799),(839,3481873),(840,3547409),(841,1769972931565568044),(842,126034501461787381667758092),(844,3219733),(845,3252501),(846,1010262439125584990187010228290),(850,3514649),(851,3547417),(852,3219739),(853,3318043),(854,3350811),(855,118761551667401),(856,9297848145814540156980),(857,3547421),(858,108202698242202933907546150),(859,3514655),(860,3547423),(862,564567155955470666312765907097),(864,3350817),(866,3219749),(867,3252517),(868,1837520880809918494),(870,3350821),(872,3252519),(873,3285287),(875,402911604467389742150217262020350516969476),(876,9335115397541893799956),(877,2531625),(878,2109531549725444853037173026586632),(879,31433842382079912250122248),(880,238045945298952),(881,3547433),(882,128452353101016640017170444),(883,235235810914898493923309699076),(884,1783483730447679532),(885,14352044320389790793794),(886,1819512527466643500),(887,4095654608808867905580),(888,14499618272979467206722),(889,14794766178158820032578),(890,14942340130748496445506),(893,128452353245149422426816524),(894,218259904036963),(896,2531609),(898,6287809451552621436589773842071556),(899,62870636653085369849487502),(903,3547447),(906,1004415980292735000),(907,990890882390327348),(910,32038895686789422668677150),(911,3350847),(912,128655813943456),(918,3547457),(919,3187015),(921,2150183033198643116711202311913476),(922,3285317),(923,3318085),(925,3992255357787822697983132766719908444970729476),(927,3252551),(928,3285319),(929,3318087),(931,120960574726297),(932,267426484283635819374929559620),(933,3481929),(934,3514697),(935,222108194734179),(936,216060880781411),(937,14610298737421724516418),(938,1139531116745236680),(939,229256362475570),(940,1801508028924248122),(941,1837536825943212090),(942,3285359),(946,3285329),(949,12581143384562709635110),(950,12581242475300793319484),(952,3514709),(954,12148121748),(956,10604437637),(958,106115020202144),(960,3318109),(964,3318111),(966,80273342496875),(969,756685010740740136),(970,1026900988382969956),(972,900800198816596040),(973,954843394345042004),(974,864771401797632064),(975,1134987379439861884),(976,80273342496854),(977,80273342496822),(979,3416421),(980,3481957),(982,3383655),(984,3481959),(987,1139532214645030940),(992,139102919237789),(993,80273342496870),(994,684627416702812184),(996,810728206269186100),(997,227057339220018),(998,657604719426961424),(999,3800484190580992712740),(1000,881506399244266231986032812052),(1003,3449209),(1004,792721505079361672),(1005,24093073512),(1008,2398324456702026702877),(1009,107598382910851808959569961),(1010,126034354072493372836585513),(1011,1134992872366907445),(1012,125908377215112),(1013,3121473),(1014,119860593524856),(1015,130857723297873),(1016,1396151622304153631),(1022,33551602609416438540681262),(1027,127557242003632),(1028,238048428613682),(1034,27038940069584979865303311522569000223425096204294),(1035,188022864404559),(1040,120960574890144),(1045,11363464595622852796441),(1046,125906229469332),(1053,7221260807318735326679160785797124),(1057,1031441426146336915),(1062,906280311455140562511805661222),(1063,130857454837965),(1070,56494218289625949471860370900558856196),(1077,1062977069301235887),(1078,711649014467035166),(1084,123625283092460845251313668),(1087,117111478821021),(1088,144294679154210597108698960016868626284550),(1089,8117436686676624883865),(1090,1860015785242763283),(1091,128657827397767),(1092,1607840598483181641),(1093,544994935452770340),(1094,990910679572062229),(1095,138554036224207),(1096,13490184345),(1097,20737630312),(1098,6936790989775047549029),(1103,139104127516845),(1110,555397317154975466006884425784626829082628),(1116,4464580473187864035348),(1123,99514124648476),(1127,128108407095337),(1128,4464580486932766040093),(1135,107606942200102012205047885),(1139,972888033719558280),(1146,1860040528415645746),(1149,127557309161648),(1150,2109625644956638050465994297081897),(1152,810695766582026292),(1154,900818887359651892),(1156,122407650373614628820762655),(1157,1139531664151019548),(1158,107598235323386772274618404),(1160,990860092037840948),(1161,14765719759),(1163,80273342496888),(1165,8412616116501197168692),(1171,120957017776273),(1178,14765252753),(1184,8117436671276549046300),(1189,22953058391),(1193,307041169708493860410606764060),(1201,1540287703718486089),(1202,128655814025388),(1203,3468379737510031597576),(1204,11363577188362450542617),(1205,13208332683068834390054),(1206,3383639),(1207,12654934849062871531528),(1208,108210298305266001851637798),(1209,3383607),(1210,2287643984012358393864),(1211,3136225745947647541273),(1212,3416445),(1213,28412155085398837223964697),(1214,66527433515078),(1215,18858303558),(1216,18858360919),(1217,3468379739159299039249),(1218,170428463505461),(1219,972894630990749829),(1220,11363464594523139842073),(1221,1067452076055625780),(1222,1067469668241670228),(1223,1134995625105424414),(1224,972864940955320456),(1225,119307280253000),(1226,119305065267224),(1227,65289410570967669760229511),(1228,2810197),(1229,88518739623966),(1230,206716307021865),(1231,22952861783),(1232,122060556402889),(1233,139102986444981),(1234,13208364209366676987945),(1235,3468379745758919294996),(1237,139102986346669),(1238,119307279958088),(1239,119307279974472),(1240,2941271),(1241,11474329710398611537961),(1242,2287643992259098345492),(1243,3416405),(1244,11400380605617169367072),(1245,977386682523910208),(1246,977367990826237982),(1247,1044945627757707400),(1248,279256165937225748),(1249,1053948428160475305),(1250,8117540287063462060180),(1251,106115489931424),(1252,252563344724350999821138575364),(1253,76171108339870595208839340),(1254,120959769247897),(1255,977366891314610204),(1256,1387138925356941332),(1257,12839492372788234780700),(1258,262470492037476332793191841836),(1259,117110606307475),(1260,106115624304809),(1261,129757942775983),(1262,1139538264442929327),(1263,106114684543129),(1264,16980344893),(1265,2398346975800010727444),(1266,8117436686676557529116),(1267,106114684674208),(1268,139102986346653),(1269,70729281737444505093890196),(1270,3416373),(1271,139101979771037),(1272,2793781),(1273,139102516355220),(1274,31435797993682745161973780),(1275,139102516584605),(1276,810736453880905780),(1277,88520954396736),(1278,11363757329598631878676),(1279,139102985756733),(1280,1878069770868924493),(1281,120960574455877),(1282,1139541563179573424),(1283,16980287676),(1284,118761215746201),(1285,382843353869525012),(1286,16980025501),(1287,1071984268623323333),(1288,8634049118378147750048),(1289,999920078253432979),(1290,8560158544446727987336),(1291,106115624149152),(1292,169878707691573),(1293,279253417023799316),(1294,1139516820409262233),(1295,8560262144832491298952),(1296,1053948428361834670),(1297,1139539361270243502),(1299,1387141674270367780),(1300,139101174407316),(1301,12147916861),(1302,1396149973036736550),(1303,1139539361270186141),(1304,3514711),(1305,2810167),(1306,1044961020786090148),(1307,103366241001619),(1308,89464348029142593159110694),(1309,8412616123095850721344),(1310,869299193499615293),(1311,130857454665901),(1312,76171108339870595209101516),(1313,423386197420032038),(1314,1053948427489239197),(1315,1531279404817883209),(1316,810733700538114069),(1318,67102393593621030745907350),(1319,8412616116498780954676),(1320,1026930671908069430),(1321,11363577185613537116185),(1322,7084401004151520624668),(1323,999920078253449373),(1324,120960977199261),(1327,8633945526239661129876),(1328,1032544755960121346228140548133),(1329,391851652635893780),(1330,391851654179602470),(1331,187468880224276),(1332,414377897109954580),(1333,154487558414356),(1334,125352446599209),(1335,153941627371545),(1336,1396151622304055327),(1337,1265540635704983572),(1338,170427993727014),(1339,812155164550267817068918784008),(1340,1044961021926867077),(1341,186926976696405),(1342,905316444572688532),(1343,7084252354570109820981),(1344,20871569478),(1345,9298023809293577584788),(1346,139102718173380),(1347,905298849701363728),(1348,36573843420999817516859428),(1349,1026924081684324520),(1351,8633945525689905315985),(1352,702608274738061333),(1353,1531292598487195668),(1354,1531292598487195673),(1355,7416248718502241697832),(1356,423388948346871828),(1357,6004321182859828938078344638955526),(1358,990910679036272800),(1359,3837386691975114702886),(1360,229253879201812),(1361,1053948427489362077),(1362,122060287893664),(1363,267426484283635815526437519368),(1364,1044953874296242312),(1365,22884835398),(1366,3800443658184346378260),(1367,1139529466739499168),(1368,12581165904211053658180),(1369,170982246203442),(1370,1053948428294553759),(1371,16980476117),(1372,107599010100150316762169380),(1373,16980082781),(1374,105561505865782),(1375,13134969046789176180772),(1376,103366240837765),(1377,117110136406169),(1378,109959283810345),(1379,16980418748),(1380,103366241058837),(1381,972894630655205529),(1382,130857253281968),(1383,65974388989991),(1384,99135754491495030840434705),(1385,106115691282486),(1387,106115489988767),(1388,139100368060444),(1389,1139539361538744494),(1390,1531292598487392285),(1391,1135011022027219100),(1392,972894627433619589),(1393,1053962173398220902),(1394,9298185943824139460677),(1395,2150190453584585897409895756611588),(1397,14942159953224739758086),(1398,869296994543140880),(1399,869283242392649744),(1400,170428463505427),(1401,8634058124478226407589),(1402,106115690315806),(1403,1261054627055607827),(1404,1067478469435760805),(1405,972885831676248197),(1406,238048428613685),(1407,990910679572979869),(1408,109962438058089),(1409,981897982156210240),(1410,1950115267191676969),(1411,1396146124410396679),(1412,186931808477204),(1413,869298093987987615),(1414,3300651863796856685990537217635618789364121604),(1415,869298093987987519),(1417,186923151433795),(1418,16980082861),(1419,139101174489276),(1420,869298093987979421),(1421,37480722203628425615786028),(1422,32038895664264827462058000),(1423,107598382910851807147368453),(1424,9335052416975495209112),(1426,1603340298196131876),(1427,1139542110049312935),(1428,170427993694255),(1429,11437229051170506792998),(1430,990910678767501457),(1431,10330559509787811454981),(1432,3088741),(1433,188023401275465),(1435,869298644079050780),(1436,18858582120),(1437,544992731664162824),(1438,1396220891536703526),(1439,11732683208822041722910),(1440,13134568226422474448964),(1441,139104060186805),(1443,13134550210374026240036),(1444,37480722140567033904218156),(1445,990891432146198592),(1446,192420910833694),(1447,107599010100150315084259364),(1448,999920077783695512),(1449,1139536062668251304),(1450,89464347758918367367462917),(1451,1026940575633997924),(1452,235847391846420),(1453,3088713),(1454,8117432183076997267520),(1455,128655813984433),(1456,423386195876323348),(1458,1603340298196131908),(1459,139100838797477),(1460,119860593524822),(1461,13208332683068297371689),(1462,8412688192242478907524),(1463,1261043631872221192),(1464,1139539361068916910),(1465,119996218156275477900427289),(1466,70730573144651400432124101),(1467,579424855201029313284439343252),(1468,31133566489232894025154598),(1470,19647073881740212246355976),(1471,959372833770766469),(1472,1139539361538760885),(1473,15385071003414905503812),(1474,106115489857681),(1475,972894630655205523),(1476,1396149423549374502),(1477,16980287693),(1478,107599010100150317097787465),(1479,1031423831812808851),(1480,1067478469435760772),(1481,70124191575281692797108358),(1482,421967749342159459622661963987299036446724),(1483,1044961021121634473),(1485,12544240884268098854917),(1486,999917878425231520),(1487,972891332455694495),(1488,14966907014),(1489,7969898762884168753285),(1490,16980418780),(1491,122060287508573),(1492,124836496402922255510093874),(1493,1044961021591658672),(1494,108202919607636519910301769),(1495,108202919607636520111628361),(1496,122060556378313),(1498,1026920232118288516),(1499,127558718234797),(1500,139102516682909),(1501,1053964371548692637),(1502,1391641423996231705),(1503,8117436686677362835496),(1504,1031445275444158665),(1505,125908847075529),(1506,27716673606),(1507,129757942980784),(1508,122060287844512),(1509,1531276106215890964),(1510,1765463286771990558),(1511,118761551667348),(1512,1261024939771830280),(1513,1261030437732687889),(1515,544992733207871526),(1516,1387141674270367764),(1517,2213848007115335213076),(1518,13893091487),(1519,120960776315013),(1520,999920078052401305),(1521,1261054628464951321),(1522,1261037034802487321),(1523,1031443076219478164),(1524,981901280825409620),(1525,1535760461839351828),(1526,14899724463),(1527,103366643671197),(1528,8191210148874247463062),(1529,125906699329705),(1530,8818588621107931717828),(1531,32040039506528530462162974),(1532,20871848040),(1533,66527433572439),(1534,14899863742),(1535,15680200877151237996552),(1536,999920077515530397),(1537,972894631259308180),(1538,76472675522755589497364501),(1539,8707908163810620702888),(1540,1031427680908943508),(1542,122060555944081),(1543,3991977687542609296293890848450006720660520964),(1544,15089819494550180372486),(1545,981897982155882520),(1546,15973466271),(1547,959366236768223379),(1548,1053962173599522951),(1549,15973605566),(1550,1695934),(1551,70126147101309535719293060),(1552,50583374045251),(1553,972883632652992660),(1554,27716730967),(1555,120960776249504),(1556,11363577191111095369757),(1557,999920078052122781),(1558,125352446599222),(1559,1139539363350700206),(1560,170437120548917),(1562,3791296842547965798876687812898302277837701124),(1563,23958855784),(1565,139102986444957),(1566,1261048029985841169),(1567,1026913079789002789),(1568,1697904891965882375),(1569,206716306792489),(1570,423386197889835061),(1571,544992731664162836),(1572,170427993604115),(1573,163423802254450952530827460612),(1574,12751593567),(1575,544992735691186196),(1576,10773348927599706152964),(1577,101552757571491347288137769),(1578,725130123245985812),(1579,1026932878649892999),(1580,1067469673342738564),(1581,106115624206489),(1582,1031430430090764457),(1583,10330307299411780313096),(1584,544991086557978665),(1585,959372833770864776),(1586,117110606307481),(1587,990910679237533841),(1588,122059549311133),(1589,120960172236960),(1591,2150158272886700134584118252052486),(1592,128104447017032),(1593,51177306242105847302383458256748167174),(1594,3468379745756368838681),(1595,1139541563179376841),(1596,262470492037476332790507159556),(1597,124833028351989302738477094),(1598,130881457479341632779640870),(1599,13909340484717529980966),(1600,1396220898046287896),(1602,11363649242107862130708),(1603,7822122094977765023765),(1605,2028486098790218399601680219283477),(1606,3468379734761185419284),(1607,864795044384989340),(1609,990909029500002437),(1610,99516809379901),(1611,1396220894757969961),(1613,544992733677674549),(1614,999916229224562845),(1615,2150187984958800258232302042628102),(1616,1387199398966370354),(1617,13134550210374361653293),(1618,255046176864326375480163336233),(1620,227056064061513),(1621,11363649245956354228265),(1622,1531279404348022804),(1623,28317776302989068642130713966038496449290116964356),(1625,108203325431501441642840071),(1626,99135754491495030840434713),(1627,17613609726801645310645872814238875652),(1628,15973728319),(1629,188022326894599),(1630,8191345277204033634449),(1631,15089756444154457636868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755598,get4 s2755598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8f6214823d13a9 0x256e5d289e910ad 0x13b641284ed107d 0x279435ec1f30d79) (w 0x14b463c495f89da 0x2d524d4c0fb0a4e 0x7c13149e58032 0x7ac4934a258032)) (q (w 0x207c0fc89269497 0x206a493c81d0fee 0x1f2a525c87d1496 0x23c252dc5df0bba) (w 0xfec2324a5d8482 0x2b5616f86e8951b 0x2ba610783690659 0x2c32588c29704c5))) (q (q (w 0x1132586c02107fe 0x142c26b8b238b9a 0x85415087d0966b 0x1f8c10387e48543) (w 0x109454d420789c6 0x3040354b458872 0xa7c5aac2630183 0x2a6a14fc07b052a)) (q (w 0x97c374823d0da2 0x2d8e5d28a50847b 0x10225bdcb351255 0x1e1c37587350846) (w 0x1cd624085310f06 0x108c21286f50e9d 0x1cc421485868f07 0x1f2c3c184090e66)))) (q (q (q (w 0x1e1e24087350c82 0x108c3c186f51751 0x2e665d288d88f07 0x23325d4c1f51399) (w 0x1d4a5d9c849072e 0x2b525eac52b0a4a 0x152c42b4ad585ca 0x30ce2f785a69817)) (q (w 0x2e9261cc54b10a1 0x1ac12f4c6d8a96 0x19a43748ad50576 0x2cd44744c8380f6) (w 0x2362644c82911de 0x2cd641388d3166a 0x2c3621284391619 0xd9e31983670c95))) (q (q (w 0xbb24e9c45913a5 0x324625e82ed817a 0x972060c0c104c1 0x326603d8ae71906) (w 0x23d2060c07b0181 0x85424088810e9e 0x296c4e884e509ce 0x110a47ac4250622)) (q (w 0x1ba2653ca2d04ae 0x19f2658c25d0472 0x330627284e70902 0x2172661c2410681) (w 0x1d6a42ec45913a6 0x331e2898cc5869a 0x152c251c4a31051 0x169a664c84b11f2))))) (q (q (q (q (w 0x84c4e84ccb8c9a 0xb746584ccd81fe 0xc44192836906be 0x333e12b8a2c9963) (w 0x1d6c23f8353194d 0x1e2c27085130a62 0xaf4130451381fa 0x18d409f8239145a)) (q (w 0x138c21c83fb08ca 0x108c188820f0a26 0xa5421c82628a27 0xd34663837f09c6) (w 0x3f41888513064a 0x18c454684e2869b 0x322c3e5834d17aa 0x108c389831114b6))) (q (q (w 0x19c43c5885c869b 0x108e0478c9086ff 0xa5614a8b891905 0xbb2289c07b16a9) (w 0x1ba2176c51304b2 0xd4c3e54635857a 0x2d2c4624713867a 0xcf41a8818c90bb)) (q (w 0x2ec56a83171712 0x2724143824100d6 0x138433e8459090a 0x23ba035c07b0cd2) (w 0x2b1a05dc8f9174a 0x2ea0c6c8d91766 0xa82143c7171346 0x101c18a86710f7a)))) (q (q (q (w 0xd462918b988543 0x206c49584bb0515 0xa2e60689cd0afe 0x26dc13cc27909c9) (w 0x216a3dec62f0faa 0x109c4404a8d8a96 0x17342cf4b4b87f6 0x2d2c27f4b558bde)) (q (w 0x324607585571713 0x1f2c36783211689 0x322c21385150cce 0x2d5461c84ff1696) (w 0x3ac07f896d00f6 0x2e9407e8a8d07f2 0x2a361a884e311b2 0x2f225c4c0eb1711))) (q (q (w 0x2a344714bc98a16 0x1f544db87df0dc6 0x2fec3de862f0fa6 0x1eec3c089d2951b) (w 0x2d1c2f68b1b06d6 0x1f445e58ae9065a 0x2ea22f6c21509ca 0x7ac42047818a96)) (q (w 0x234c5e487810f77 0x13fc01d865495d3 0x155c2328c110cab 0x2ba44134b1b8ab2) (w 0x1ec1ff84031636 0x2ba607e82150aaa 0x2ba43d389b7040d 0x81e3d38215164a)))))) (q (q (q (q (q (w 0x2ba6334824311b5 0x1f7c37182070fa9 0x238c31787d312da 0x26dc3d385ed040f) (w 0x18bc3ef867b0faa 0x2a3402d807b17f6 0x2a360f38b508bdb 0x2c6e6058b551871)) (q (w 0x9e447180fd0319 0x9e62ce881c831b 0x139c1948b470541 0x1954103821509ca) (w 0x17b40c6896d042a 0x1e9c5fd87d30dc6 0x1f7c33d87d5136e 0x63602d807b0c5e))) (q (q (w 0xcb2103c54b0af9 0x19c2150c20f06ea 0x101c24385ed862a 0x139427387d10652) (w 0x121e03d8817042a 0x13fa605c3131931 0x16d43a74c398e6a 0x119411c87cb094a)) (q (w 0x19c409f875911ea 0x354003866f1982 0x1c3c3ee8363030a 0x1f4c52d8ccd0f5a) (w 0xc441938bcb1882 0x26dc27284e70902 0x19ec4e8820f0faa 0x2f2c61c862f0fbe)))) (q (q (q (w 0x1f544db84e509ce 0x1f7c33d8ccd12da 0x18bc18887d314b6 0xeac6678440800f) (w 0x1d6c250849f06fe 0x1f2c28a87970ab6 0x1fc46588cc308f2 0x1f544db86e30e1e)) (q (w 0x1f4c52d87dd0e9a 0x19a43378c1101fa 0xc44620800701d6 0x1f7c33d8ccd00f6) (w 0x9044e448f58c5e 0x324427f83411873 0x329e07583110ab2 0x8cc2da82c70c01))) (q (q (w 0x1f2c645874f0482 0x117c22d8515115a 0x1f1c1888a5b0f5a 0x1f2c1a9875a8467) (w 0x1eb451685b508f2 0x33143e543538622 0x90412b8479064a 0x12941bf844106a6)) (q (w 0xc442ad84a1093e 0x304407e82330f2e 0x296c65380eb0cde 0x95e03d896d0622) (w 0x13fc1a0834d1871 0x19a4608831112da 0x95c27189d301d6 0x26dc371870f11ea))))) (q (q (q (q (w 0x1f4c3ee874d0faa 0x1c608878b01fa 0x1f7c33d8ccd17f6 0x63431783111882) (w 0x964211400780f6 0x12f414f808f0a26 0x1ec33186f70d0e 0x194c2a5885884af)) (q (w 0x8e40528256869b 0x100c333868b042a 0x198c35d81dd07fe 0xa5451c40a580f6) (w 0x1d9c0524257842a 0xc4452d83ff04ae 0xa7c04782ec814b 0x8e4052849f094e))) (q (q (w 0x100c65381dd04ae 0xc4452d896d07fe 0x1a1c60880fd042a 0x3ac33186f70d76) (w 0x144429840a580f6 0x2942714257968e 0x1e2c07e821504ae 0x19a4658807b1822)) (q (w 0x274419280eb0cde 0x296c6208007042a 0x1ec0c68311199a 0x1c3c3e98bfb00b6) (w 0x1f7c348867b0dc6 0x18bc3ea87a7136e 0x29644084fe800f 0x1ec18a867d11ba)))) (q (q (q (w 0xc9c3c384fe831b 0x63414aca5b04af 0x2f2c272852b15ba 0x1f4c4b689b709ce) (w 0x18bc3ef867b0faa 0xb7c25f418d80f6 0x1d8411d844104c2 0x1bc44ea842700ba)) (q (w 0xc4c46e88170e66 0xa5432a820f00f6 0x2b743ee874d031a 0x139c5e584e50a56) (w 0x1f543e9896d136e 0x18bc3ef86e30cf6 0x8f405f418d80f6 0xc4c1bb82bb11ba))) (q (q (w 0xcb412f82630c56 0x4109801d0652 0x139c5e5852b031a 0x19ec371807b09ca) (w 0x26dc3e987ad0fbe 0x13fa05fc62f0faa 0x192c241867d168a 0x1b3c18f862909c2)) (q (w 0x3fc19086550cce 0x2f520c6c07b01d6 0x3fc32a8669102e 0x237411dc07b01d6) (w 0x1b8c190818d09c6 0x1f4c4b689790fbe 0x2fc31787d5136e 0x322c28a87ca831b))))))) (q (q (q (q (q (q (w 0x25b403d84ff1696 0x169a11eca5b01d6 0x17fc32e8ad30be6 0x27246448ae70b62) (w 0x2f2214ac07b0842 0x212c474829f83ea 0xa5427f42ed9052 0xc8c32586270c66)) (q (w 0x23642aa820d041e 0xc7e21684fe852b 0xc941b283771932 0x102422c8483052a) (w 0x1ce43a2865f047a 0x19ec371807b1822 0x1eb44b689790fbe 0x296c07580ff0faa))) (q (q (w 0xfe431787d3031a 0x169a11ec0bf09c2 0xa5628a864b0bca 0x1ccc3788c911799) (w 0x296c03d881701fe 0xa7c469432192da 0xc841fd88271092 0x25e42aa88d9052a)) (q (w 0xfe43ea89b715ba 0x25b432a8323041a 0x138411e87df0dc6 0x2fc31787d3031a) (w 0x8f602d8bfb000e 0xa5603d8c110d39 0xa7e213805d087d 0xb7c15e81e10365)))) (q (q (q (w 0x1f2c31989d502c2 0x10ac01e82610dfa 0x25b427f803b007e 0x1ec23286c10d5a) (w 0x1bc43c7855b14b6 0x1ae4371807b17aa 0x18bc3e98a5b0fbe 0x197c40b852b0a22)) (q (w 0x14ac11d820f052a 0x296c11e84e30a22 0x16c05f80eb031a 0x25b43ef86e317f6) (w 0x26dc0038add0fa6 0x302a05fc62f0faa 0x161444587cb0bd2 0x117c28a84ff1392))) (q (q (w 0x3ac11d8295148e 0x2c9432a848701fe 0x1ec05f82151402 0x19ec3718bfb00b6) (w 0x1f543d389b70fbe 0x1c31787d312da 0x139c5e58256817f 0x26dc56e896d09ca)) (q (w 0x1f7c33d8ccd0faa 0x18bc18887d314b6 0x63612085b482c3 0x8e451682bd0181) (w 0xc44107808f027e 0x8ee03d86630d0e 0x18cc11d86410649 0x7740c684790f96))))) (q (q (q (q (w 0x12942ac843b0cbe 0x2f54250849f094e 0x1b8c38784e10a56 0x1f743a687ad0d22) (w 0x296c3ea89b715ba 0x1aec3348c110fa6 0x31040b080eb0cc6 0x19ec666807b0622)) (q (w 0x8ca11dc62f0fbe 0x3ac33789b70e1e 0x30443ef867b199a 0x1f4c1888c4102c2) (w 0x1b22119c62f0faa 0x138c6538233102e 0x1ec0b08c110476 0x25b43878bfb00b6))) (q (q (w 0x33343ea89b7000e 0x1f4c52d87df0cf6 0x2fc31783111882 0x28e415e8a2c82c3) (w 0xddc33786ed0472 0x274419280eb06ca 0x296c6208161042a 0x1c05f8311199a)) (q (w 0x1f4c38786e30cf6 0x1e03d862f0fbe 0x13fc59984390499 0x586365834e817f) (w 0x13fa0acc15901a9 0x205c3998233884e 0x148c488423b8002 0x95e2918716847b)))) (q (q (q (w 0x314427f842b0bc1 0x3ec4d48655053e 0x254c365873d01d2 0xa7e27086f50de2) (w 0x155c2ac823b18f1 0x1b2c36a80be85bf 0x242411d8733017f 0xc862ab85590042)) (q (w 0xc8e46c8b5511a5 0x13fa1a7c4b10c35 0x332a1a9c07b161a 0x2b1c1a98655041a) (w 0x3a446c83f90646 0x238c4598b990bf6 0x1f7c371835109c6 0x1f4c4b687d5136e))) (q (q (w 0x2fa191c8e30c5e 0x841fd823b0dea 0x8403d873300f6 0x21440f58bc8817f) (w 0x2f2446943519082 0x108e07489a886ff 0xc8e3de80070645 0x90418c8881193d)) (q (w 0x156453887f109fe 0xb7c18c81588907 0x9044a8848282b3 0x1f7c3878a71047e) (w 0x12045e587d312da 0x1f544db84e509ce 0x205421644878c5e 0x56439e80030802)))))) (q (q (q (q (q (w 0x217411d89530de2 0x1b8c2ac84ff090e 0x1f743e9896d0fbe 0x139c24085231796) (w 0x18bc3ea89b709ca 0x5665d289468007 0x121e25084a5031a 0x121c5fb8ba51291)) (q (w 0x23c2243c7d30f5a 0x7412f44bf9346 0x97e62486710046 0x12042918bcb090d) (w 0x1f544db84e509ce 0x121e03d80030c5e 0x15545fb84a10515 0x7ac4ae87dd0e9a))) (q (q (w 0x121c41f828b90fa 0x2f2c29184810006 0x26dc03d84e509ce 0x2722001c62f0faa) (w 0x256a243c0211696 0x121c27185230846 0x8fc12088c312a2 0x1ec1d78a7115e2)) (q (w 0x1f544db87df0e1e 0x18bc3e9896d09fe 0x22ec0748b4a8a27 0x2f841cb850b108e) (w 0xc02298c8c50ca6 0x22ec28585810986 0x14dc42380e91696 0x231429885470a96)))) (q (q (q (w 0xe5c42343018062 0x148c14f86530a5a 0x22d44fc830109c6 0xc0603d8825118a) (w 0x34c57883b30f05 0x155c2ac82df0e66 0x14c6010896d09fe 0xc40ff8a5f07c9)) (q (w 0xfec5148c888b6b 0x1084387807b0a62 0x1f743a684ff0602 0x1f544db87d312da) (w 0x144c31787df0dc6 0xc06f85590aae 0x23ca2fdc3f90aaa 0x14b41ad46419452))) (q (q (w 0x138c291829f1346 0x144c18086410bf6 0x1f7c371855500f6 0x1f743a687d5136e) (w 0x155c2ac800301be 0x18bc3e9896d09fe 0x29c412089568603 0x14c41fd8b7a86b7)) (q (w 0x10843ef870f07f2 0x18bc3e9896d09fe 0x16d2289c94f12ba 0x138c14f852d166e) (w 0x20fc1ad88f90a26 0x155c180895d1196 0x1b8c387807b0ab2 0x25b43ea89b70fbe))))) (q (q (q (q (w 0x18bc3ee874d0fa6 0x10da14fc00301be 0xd6e11f83018076 0x2404456867d0d9a) (w 0x26dc3ef86e300f6 0x3a401088c50faa 0x18bc38b854b108e 0x25b422d84ff0006)) (q (w 0x13fa289c62f0fa6 0x1b14333823f0602 0x1e3c289855a8603 0x152c42380e90602) (w 0xc010829f0e2e 0x1f7c37187d312da 0x1922289c07b0c5e 0x151c29b8513093a))) (q (q (w 0x2fec19180310e2e 0x138a289c00700b6 0x1f544db851304ae 0x10b212bc0070c5e) (w 0xd6c12f872f0482 0x22b420486cd0e62 0x30ca289c45b08c6 0xb741318947041a)) (q (w 0x19bc23c87cb062e 0x841fc807b0ce2 0x98c074885884c7 0x109c3ef86e3141a) (w 0x18bc3e9896d1666 0x1c3c03d85130872 0x1f544db87df0dc6 0x145423180210c5e)))) (q (q (q (w 0x18ac59e865c84c7 0x9040c685b30bfe 0x2fec131897c85bb 0xfec2164263800e) (w 0x13fc52d824117ee 0x1d0400280d31892 0x156c3c787910602 0x1c5fd807b04c6)) (q (w 0x25b43ef86e30e1e 0x98e010862f0fa6 0xc42a3853715c5 0x25b440b826288c7) (w 0xa7c001862f0fa6 0x16c5fd80070646 0xeb4426425784ae 0x9041a083430c56))) (q (q (w 0x156c3c8875d02b2 0x1eb43ef870f0942 0x1444291862f0fa6 0x1f544db84e309fe) (w 0x18bc3e9896d053e 0x2fec003832304ae 0x144c373415980b6 0x9042158b331892)) (q (w 0x1b8c387895704af 0x25b43ea89b70fbe 0x255a131c62f0fa6 0x155403d826305ba) (w 0x1f4c3d687df0e1e 0x840ac829f0c5e 0x2fec00383230006 0x6344ab426380b6)))))))) (q (q (q (q (q (q (q (w 0x1eb413184a1094a 0xc8c0ac862f0fa6 0x2b44495426397f6 0xa2c23f8a4b139a) (w 0x98c27185230a22 0x56441f887d03d6 0x1d343ea89b700f6 0xc8c14f862f0fba)) (q (w 0x56602d8bfb000e 0x98e4618a2911e1 0x25b403d825701be 0xb7413142578042) (w 0x37c3d6855504ae 0x259212bc96d102e 0xc414742638062 0x2a601880a8851f))) (q (q (w 0x291216ec0311421 0xc44e545318062 0x19060188a2e8bf7 0x28821ccc0310731) (w 0xc41c146498062 0x1a2e0188a408707 0x4ba34ec0311569 0xc456d412f8062)) (q (w 0x1b260188a228d77 0x32365c031151d 0xc4155400d8062 0x4601880108557) (w 0x221a009c0310025 0xc45b846cd8062 0x1bde0188b768deb 0x297a397c03116e9)))) (q (q (q (w 0xc45af47458062 0x1c8601887208e9f 0x27aa3aec0311701 0xc45dd47618062) (w 0x1e0e0188c2e8ecf 0x30623c3c0311385 0xc40d147bd8062 0x20560188af28347)) (q (w 0x2c72018c0311545 0x1b1c5948ad50526 0x19541ad85e1062e 0x1cf42438b4b1882) (w 0x1f7c371870f0602 0xd6e01087d312da 0x95c2718523050d 0x26dc3ef86e30e1e))) (q (q (w 0xa7c31787d30faa 0x18e4191800302b2 0x94c0308bfb000e 0xa1e18b87ca84af) (w 0x1f2a243c3170e25 0xb1c19e4713967e 0x6342d986010c56 0x2794080433d8482)) (q (w 0x1c4c57845b39892 0x97c338823901a6 0x8ca389c71f0042 0x5843e5473d92da) (w 0x102439887370b0e 0x195400280210e7a 0x145405f416192da 0x2fec40b81610bbe))))) (q (q (q (q (w 0x1f7c3718253000e 0x58631787d312da 0x13fc3e584390dad 0x94c003835301a6) (w 0x1f4c4b687df0dc6 0x1f2a1a9c0210c5e 0x102406987310b0e 0x2fc28a8353186a)) (q (w 0xc8c03d800717f6 0x26dc3ef86e304a6 0x18bc3e9896d0faa 0x2fec40b81610042) (w 0x18bc3e988dd12da 0x31442f084fe817f 0x1d0418f81618caa 0x156c3c787910d8a))) (q (q (w 0x2fc22c845b07f6 0x1b8c129800717f6 0x18bc3e9896d0fbe 0x61c0d940bf8042) (w 0x192419841818302 0x13fc2108b34863f 0x237405f832107f6 0x1b8c5fd807b07f2)) (q (w 0x18bc3e9896d0fbe 0x2fe1298061000e 0xc8634b88170dd5 0x14000810111ba) (w 0x2fda000c96d00f6 0x1ec27f83538942 0x161e46e896d0873 0x1a5e4668aef0e41)))) (q (q (q (w 0xd2e41289f90695 0x13fc64f80670d2e 0x2374291896d049a 0x7c54d424d80f6) (w 0x1b1c368824d0032 0x161c2ac88dd17aa 0x14bc288852b0002 0x1b8c4db80bf09c6)) (q (w 0x18bc3ef87d50fa6 0x18403d80070646 0x61298bfb0aaa 0x8ec27f84270a25) (w 0x94c03d800717f6 0x26dc3ef86e30e1e 0x18bc3e9896d0faa 0x192c14e8b10817f))) (q (q (w 0x10dc11c86ed06f6 0x1f2c18b84ff00de 0x11e423286c30a2a 0x2fc33886630cde) (w 0x25b43ea897917f6 0x18bc3ef86e30fa6 0x205c129807b000e 0x1f4c4b68bfb01d2)) (q (w 0x8427080010c5e 0xd242f5864a80df 0x1c7c3dc83b704ee 0x14543e584790dfa) (w 0x3124578823917ee 0x128405f8c4b01a6 0x1c5fd806f09fe 0x1c3c129806100f6)))))) (q (q (q (q (q (w 0x25b43ea89790fbe 0x1384000862f0fa6 0xd742da406f8042 0x20e446288f30c96) (w 0x18403785d90bbe 0x25e406f8253000e 0x255c270862f0faa 0x584389406f84ae)) (q (w 0x1e5c36287510e82 0x25b42ad878f0f22 0x4a43cf40bf8042 0x116c1fd80be82c3) (w 0x1c5fd806f08b2 0x1c3c3e9825300f6 0x431787df0dc6 0xfa4167864880df))) (q (q (w 0x20dc05fc1ff0b6a 0xe3c1f2424d8cba 0x2314515864a84ef 0x1f544bc85d90bbe) (w 0x2bc41d4824c853b 0x155403d835b049b 0x155c2ac87df0e1e 0x2fec14f829d11e2)) (q (w 0x1bc27f80df09c2 0x431787d312da 0x230c1298061000e 0x255a037c253000e) (w 0x144403d8bf70a56 0x1bc271825717f6 0x205c31787d5136e 0x18bc3e9896d17f6)))) (q (q (q (w 0x93606f824c86b7 0x110a143c633050d 0x11e600c8a2518a6 0x404461824d11e1) (w 0x327c14386ed08f2 0x1d7c2d9823f0472 0x2424375869b0dfa 0x13fc297852b17aa)) (q (w 0x1c1ad8559053e 0x1c3c2aa806100f6 0x1f4c4b687df0dc6 0x138c28887dd0e9a) (w 0x18bc3ea89b700de 0x61298bfb0002 0x93629785fd10b5 0x20e4462895d11e6))) (q (q (w 0x26dc03784e30002 0x1c030862f0faa 0x972000c25704a6 0x207a037c20d05b6) (w 0xdfa1adc1ff03e2 0xdfe466882703fe 0x11e63a280bf0cb9 0x22cc466882703fe)) (q (w 0x2fec2aa800700c2 0xcf22c3c0df04a6 0x156a19ec18d094a 0xcf425084250a26) (w 0x2fec18087bf0f1e 0x2794625852f09c6 0x1c030807b0dc6 0x25b43d6861f04a6))))) (q (q (q (q (w 0x41208c490fa6 0x26dc2c387df0e1e 0x302180c62f0faa 0x12140d681b100d6) (w 0xd0c59984ff08fa 0x1a443598bfb05be 0x1ec37189e51896 0x187c129800700c2)) (q (w 0x90462487d312da 0xc0431787df0e1e 0x2794625852f09c6 0x161c1208c490c3e) (w 0x94c030807b000e 0x1f7c371870f0002 0x1f4c4b687d5136e 0x93414e406b8c5e))) (q (q (w 0x1ac41c88c511e6 0x94c00380610c5e 0x2ccc495406b81be 0x10dc02a81550a16) (w 0x279430f86630d86 0x1c3c371896d1892 0x90431787df0fa6 0xc8c41f829f131e)) (q (w 0x2fec06f800100d6 0x94c030807b000e 0x23cc21c400184ae 0x2fec5e587d312da) (w 0x1f544db84e50a56 0x95c47c80010c5e 0x119452e825e80d7 0x8ec387806b0ab2)))) (q (q (q (w 0x95c47c84e50a56 0x26dc5e584e711e6 0x1f4c4b680010faa 0x233431787df0dc6) (w 0x209a035c07b17f6 0x139454985231282 0x18431787d5136e 0x40358253000e)) (q (w 0x8ee0ff87208363 0x6bc578424d80d6 0x2d4212bc31901aa 0x137c126881d03f6) (w 0x94c5fd855500c2 0x13942918a9300d6 0x431787d5136e 0x93600687c880d7))) (q (q (w 0x1f4c4b6843917f5 0x94c00388c50c5e 0x97c12b82de84bf 0x15f428588bb0802) (w 0x1ac41288c513f2 0x139c5e585230a56 0x1c3c4db896d09ca 0x1f7c3ea87d30fba)) (q (w 0x1ec00381b10c5e 0x94c5fd855500c2 0x2cdc1f2406b8002 0x1ac00183228363) (w 0x94c030800717f6 0x56432f80018002 0x1782000c00104a6 0x90c0c084ff057a))))))) (q (q (q (q (q (q (w 0x275439f86690142 0x2f22001c75317ee 0x1ae4128a4f13f2 0x1f544db8a4706fd) (w 0x2fec2aa80010c5e 0xdf2050c25300c2 0x28c0d941599946 0x295419840a383c2)) (q (w 0x28a0f0c31f0303 0x78415c86051972 0x7d442440a38696 0x15e42bf850d03c3) (w 0x10d40518ad10976 0x327c5fb868d0d82 0x34427f84a107aa 0x155403d84df000a))) (q (q (w 0x1ae42958bfb0a22 0x1f4c4b689b70fbe 0x161406f87dd0e9a 0x190c2cc820d0b26) (w 0x18bc3ea87a709c2 0x405085230a5e 0x28e1298061000e 0x28c12bc3210201)) (q (w 0x144403d8643163e 0x1f543d3852b17f6 0x14bc31787d312da 0x18400380010142) (w 0x1af442840a384a6 0xbb441381ff1792 0xffc5fd855500d6 0x1f544db80a309ce)))) (q (q (q (w 0x284291852f0c5e 0x94c03080070b12 0x1d840d040a38002 0x44c1c78331005a) (w 0x28a016c58903e6 0x192a051c65f11ba 0x1c4c1db858b0692 0xf542ab85150e3e)) (q (w 0x2bc411c8241193e 0x1f4c03d80051892 0x25e43ef86e30e1e 0x138c52384e51402) (w 0x28c4ce87d5136e 0x97e5fd84a10002 0xd0c108863504c1 0x8fc32a803b062e))) (q (q (w 0x404625869b1882 0x138c20384ff04be 0x18403d800709ca 0x1f7c371870f04a6) (w 0x1f4c4b687d5136e 0x97e00080a3133a 0xa764ea83b317ed 0xffc14e8211169d)) (q (w 0x8e412084a1193e 0x146248af109fe 0x1e9c3ef870f00f6 0x1f4c4b687d51402) (w 0x144400080a3133a 0x1af41a8429f97f6 0xbb41ad8b5105bf 0x19a45ea855900d6))))) (q (q (q (q (w 0x155403d84df0caa 0x25b43ef86e317f6 0x1624291899d0fa6 0xa7c1298061000e) (w 0x41ff840704be 0x1ac16f82ec8603 0x7740608ad5124e 0x127c25385590472)) (q (w 0x1afc5ea86e9011e 0x155403d86690d12 0x1f7c34886e317f6 0x162429187d51402) (w 0xa7c1298061000e 0x8441ff840704be 0x1f4c180858d050e 0x7760518001133a))) (q (q (w 0x128414e83b517ed 0x77411f84ff0686 0x1c3c03d83010422 0x25b43ea8a010fbe) (w 0x4051899d0fa6 0x7765fd825f0a22 0x77412f87a71571 0xb7e000899d0faa)) (q (w 0x139c16f801f04ad 0x97c288829f03ba 0x18403d800717f6 0x1f5450089b704a6) (w 0x44ce87d312da 0x1ba411c8a88803f 0x17a414381dd9906 0x1f7c37187d30b16)))) (q (q (q (w 0x95e03d8669133a 0x26743ef86e303b9 0x192a0eec07b0cd2 0x16540ee862706f6) (w 0x1b8c32a825706ce 0x1f544bc87a70fbe 0x7764ce87d312da 0x2ca41a182c50181)) (q (w 0x61c0c584bd0472 0x1c3c3a985150c96 0x16443ef86910dc6 0x2fec500876312f2) (w 0xa1c03d86690dd2 0x77410887d30b1a 0x138c54980e901f6 0x26743ea89b7148e))) (q (q (w 0x94c030801f0a5e 0x2fec40b80a30002 0x44ce87d312da 0xc2ab871c8183) (w 0xec32582611652 0x13fc1a186290942 0xa1c0608c41047e 0x774108858d0b22)) (q (w 0x291c27180e901f6 0x2fec00f852f1526 0x1c3c129806100f6 0x26dc3ef86b90dc6) (w 0x25b43ea8a0112f2 0x28c4ce87d30f5a 0x37c64a40038002 0x216c2978a930c96)))))) (q (q (q (q (q (w 0x23cc592820d005a 0x17642ef8839118a 0x94c00380610006 0x1f544bc87a7136e) (w 0xe32f8001133a 0x33241ad81b11185 0xea42508c9f0aae 0x2bc407484ff0482)) (q (w 0x7e03d80051892 0x90424380770685 0xb63d68585134a 0x230c1ad82ab12ad) (w 0x7ac5cf8b0280ef 0x21a44dd85370a8e 0x20a447c84a31476 0x1624129802d00ee))) (q (q (w 0x26743ef870f0fa6 0x15642ab8752805b 0x100c03d871b005a 0x155c38c802c80ef) (w 0x178415e829d0d26 0xc5c1a182110942 0x8fc32a824309fe 0x1dc39f86691882)) (q (w 0x101c00f87ad0dc6 0x291c271840300f6 0x25b43ea89b709ca 0x26743ef870f0fa6) (w 0x1c00180a10002 0x7e129806117f6 0x94c0038003047a 0x109c21184e6805b)))) (q (q (q (w 0x13fc285892b15ca 0x268c14585590afa 0x155403d895f0a5a 0x26dc5fd85110b12) (w 0x26743e9896d0faa 0x18427681ff0002 0x1c001801f0a46 0x2b441a5407784a6)) (q (w 0x142c25d88bb149e 0x7fc03b8be10afe 0x2fec2aa806109da 0x26743ee874d0b12) (w 0xc00f85230002 0x1cea03bc253000e 0x2dac12188df042e 0x1f7c387807b0b0a))) (q (q (w 0x1eb43ea87a7136e 0x286000899d0fa6 0x1dc45a84bf11f1 0x2842918003000e) (w 0x2fec00f8511005a 0xc471401f84a6 0x3400987a2805b 0x28245cf87bd00ef)) (q (w 0x151c285886703d6 0x209c28589a10a6e 0x3a457440a391a6 0x13943e987ad15b2) (w 0x100c2ac8753080e 0x18bc3ea89b709c6 0x1ec5fd85570002 0x2fec2aa80610146))))) (q (q (q (q (w 0x18bc3ea89b7148e 0x22cc016800104a6 0x2682051c253000e 0x164c52880c18a16) (w 0x193c2f288db0b0a 0xb429185890aaa 0x18bc3ea87a70002 0x1845fd80a3104e)) (q (w 0x7bc606402d84a6 0x61e60688028147 0x62e60689cd1015 0x2fdc64f823f14e1) (w 0x1f7c387807b0142 0x138c2018a47005a 0x7c31787d5136e 0x6c65fd84a10002))) (q (q (w 0x340eec0130f3d 0x8f626684c30f7a 0x143c2ab887d1412 0x24ac2858bfb0362) (w 0x18bc3ea89b7148e 0x94c030883f0002 0x1f4c4b684ff0006 0xa043c842438c5e)) (q (w 0xcfc2ad83ad0756 0x237c108862b0fe2 0x403d8953168e 0x26dc3ef870f0006) (w 0x7c31787d50f4e 0x95e5fd8511005a 0x97e22c85590515 0x8fc31582170cd1)))) (q (q (q (w 0xebc53887f115e2 0x95c296828b0ea6 0x90c291851104be 0x18403d8bfb107e) (w 0x1f7c38780030002 0x7c31787d50f4e 0x20da001c02d04a6 0x94c030802d0142)) (q (w 0x17fc4d28836842f 0x2d9c19842438cba 0xf141e186c9051e 0x85c2ab881f0486) (w 0x15540038061104a 0x1f4c3d6800117f6 0x139406f8003005a 0x94c31787d5136e))) (q (q (w 0x81e2858206842f 0x3400980110f85 0x17fc65c83428487 0x97e2aa89a50482) (w 0x21dc0f58bc91245 0x1c3c5fd855504be 0xb43e987ad0fbe 0x26dc10b8001148e)) (q (w 0x13fa10bc62f0faa 0x2fec10b85570362 0x6c631787d312da 0x14b44d4848309cd) (w 0x29c412b8af1047e 0x1c3c03d8559075e 0x25b43ea89b70fbe 0xb400f862f0fa6))))))))) (q (q (q (q (q (q (q (q (w 0x7e5fd81b10a22 0x182c32e83c50d91 0x193c32981eb0afe 0x7c41b821790ee) (w 0x6c429185110142 0x2fec2aa802d0006 0x284461825300c2 0x2fec00381b10a22)) (q (w 0x2372001c02d04a6 0x1f4c3d68951134a 0xc2ed80010c5e 0x402d88228003) (w 0x100c43c84648007 0x13942718b1301ca 0x181432440079736 0x12943ed83bc803f))) (q (q (w 0x2c4c2018bf70942 0x179c330402d89c6 0xfc45fb84030b26 0x156c3c487f509fe) (w 0x12941de405b8b0a 0x1eb43d4805b0942 0xb43b4876f12da 0x79c1e08276805b)) (q (w 0xb601688da80b7 0xc6c36a827b0491 0xef42d8842b0cde 0x32cc18d40618b0a) (w 0x184300827b0586 0x139406988790f8e 0x26dc3ab87ad1736 0x161400087d50fa6)))) (q (q (q (w 0xc7431787d312da 0x117c230851511b6 0x1e1a016c827005a 0xf041f483e50702) (w 0x20a440f835b00c3 0x21f402d88608143 0x1bb419d86b48363 0x56432585e90e0a)) (q (w 0x198c33783170e22 0x1ec2c2842b0eae 0x285a0acc9790f4e 0x4f41a181c90752) (w 0x5642eb8cbb007e 0x1c3c03d831d0362 0x2e6c3d687df0d4e 0x3c43e9896d09fe))) (q (q (w 0x138c20184e501ca 0x92631787d5136e 0x79c4478c691605 0x21a4474884b0ba6) (w 0x3c452385890492 0x18bc3ea89b709ca 0x6c60d888f88493 0x2fdc28785150491)) (q (w 0x138c27f84030942 0x1f543e989b712da 0xb403d80a10c5e 0x19a2016c0030aaa) (w 0x13fc07d80e90856 0x28044b684e50ea6 0x18bc3ea87d3136e 0x7ec40e883700f6))))) (q (q (q (q (w 0x286414883f0e42 0x114450a84930865 0xc2426b85d30c4a 0xe3c0fd89c68493) (w 0x200c100820884af 0x924469850d00ca 0x1544b684ff0842 0x72c27281370ed2)) (q (w 0x137c12b884901e2 0x82600180a10b12 0x25b452380070809 0x18bc3ea87d3136e) (w 0x82446640079842 0x15642aa80a1000e 0x2192016c02d0aae 0x3dc050ca490ece))) (q (q (w 0x304a104c827189e 0x2d4463486030a72 0x26dc56e881d0493 0xf04317865d0faa) (w 0x20fc40f882506b6 0x230a12fc55509be 0x232c5fb851502b2 0x3c407284030942)) (q (w 0x139427184ff01ee 0x26dc4b687ad1736 0x1f7c3ea87d30e1e 0x82403d825f0c5e) (w 0x313a0acc02d0aaa 0x82645a882901ee 0x26dc5008c6f09c9 0xc443178c410faa)))) (q (q (q (w 0x1ec41f8825104e 0x1c14d8c4e84bf 0x5642ac855704be 0x1c82016c02d0412) (w 0x566016813306b6 0x225c07e87671089 0xc44620425f90c6 0x1f544db8a4684ef)) (q (w 0x277c53e862f10de 0x37c099835b0612 0x5642aa800104be 0x2f244504159805a) (w 0x5660ac8c4e84bf 0x9ee2ff8baf11e1 0xf141e18775051d 0x1da43d6827b0cba))) (q (q (w 0x226c53e88e9148e 0x291a140c1eb0002 0x3f4176828b89f6 0x155406f8281116a) (w 0x56462788690266 0x9dc6084159805a 0x11e44db8a7a8503 0xa7e31781ff0faa)) (q (w 0x98a00fc01f07c5 0xfa41f582ab871a 0x192413183e4857b 0xaf615e82ef05f6) (w 0x9dc44c42c383fe 0x280427284651822 0x225c31787d5136e 0xb1603d80011162)))))) (q (q (q (q (q (w 0xfa41f5839304c5 0x266459942df8612 0x22ec46184e30603 0xa2c428406b80d6) (w 0x1624018806b01fa 0xc241f483bf0612 0x313c09980df14fa 0xa7c162855503fe)) (q (w 0x5642ac85570aaa 0x174c554406b805a 0x26ec1fc8159810a 0xb1652384e311d2) (w 0x142c042899f11cd 0x9ec541865c8637 0x25b43d6831b11d2 0x444d82c50ed2))) (q (q (w 0x2aa4277857884f7 0x23c218fc5d309ae 0xc7c190c8e9155a 0x9ec06f8147028a) (w 0x444d858903ea 0xc8e59988f084f7 0xb143b4833b92da 0x444d8a7d11d2)) (q (w 0x37c5e48320858b 0x23a213dc27b058a 0x212c0fa8a7d0516 0x444d80df01fa) (w 0x1ac13d88b5189e 0x1692016c555005a 0x20d2035c2290b9e 0x20b442b427b905a)))) (q (q (q (w 0x37c12b827b01e2 0x2b3213dc02d0006 0x9ec62742c58c0a 0x2c64302838284f7) (w 0xc861e083090cba 0x197430e85f304c5 0x7ec12483090b9e 0x20d441280fd103a)) (q (w 0x9ec001855509be 0x441264249805a 0x22ec403833d8026 0x14e443285571696) (w 0x173c5a8832118d2 0x22dc2aa84df0612 0x25b427184ff03f6 0x18bc3ea87d3136e))) (q (q (w 0x292407280f71182 0x9ec001802d0492 0x155414f4249989e 0x1834308859e84f7) (w 0x197430283831616 0x324412f429f8782 0x1ec2aa829f10c6 0x3f442281f307f2)) (q (w 0x1394271827b112e 0x1f543e989b712da 0xb400088a70c5e 0x1c4128425f8492) (w 0x89413dc27304d6 0xc2446085cf04c6 0x173c13d429f877e 0xe0c1318857044a))))) (q (q (q (q (w 0xa7c07e83bf0612 0xc240ff83eb07d2 0xb4124825f0476 0x173c1128a348477) (w 0x8ee11d8c4e8493 0x26dc27183f900d5 0x444d862f0faa 0xb411d88ef0412)) (q (w 0xc6c19188e8805b 0x444d87d312da 0x9ca016c23b005a 0x18ba11dc41b00f2) (w 0x18342d0402d805a 0xa3c5f983550cba 0x9bc139824f05fe 0x20b408b879d00e2))) (q (q (w 0x97e2e78b8f0452 0x9ee0788ad90535 0x28606f8a290141 0x2922003c557000d) (w 0x1a14dc4df1642 0x13b413d80a10ab2 0x2072003c6390aaa 0x1c07b80fd1642)) (q (w 0xb4627855509be 0x9e407e84ec800f 0x167452440a18c72 0xe4460480c284f3) (w 0x37c05080f104f2 0x1554627863909be 0x1e0038003005a 0x2861c8875d13b1)))) (q (q (q (w 0x30e00680130f25 0x14dc26182798f7a 0x142c5f08aaf0b02 0x1f544db8a471142) (w 0x9ee000862f03fe 0xe14131878707d1 0xc860ff89c7072a 0x1554016800704f6)) (q (w 0x3f42ce884484f7 0x139406f80bf112e 0x1f5413189b70cba 0x4453862f037e) (w 0xb42aa827b0642 0x3c46274007800e 0x20a41048a0d1096 0x2fb205fc02d000e))) (q (q (w 0x9ee3648209878a 0x237c63c4323866a 0xd144db87a7048e 0x197427f83a90eee) (w 0x107c22786090842 0x14dc2a385771606 0x23a44dd80851342 0x23bc47885850f9e)) (q (w 0x83411482270d92 0x15642ab8337066a 0x155426f81eb10d2 0x444d88cd11ca) (w 0x8a43e788ee844f 0x23a419b88f1041a 0x3ec074822714fa 0x444d8a0d1096))))))) (q (q (q (q (q (q (w 0xcec3e9422781be 0x7d42be89bb0c5e 0x22d407e884b0f6e 0x2fc6278555044e) (w 0x209a003c007005a 0x2192016c8b301ee 0x115a05fc81f01ee 0x32ec33842278ba6)) (q (w 0xd2e0728b6f0677 0x29c45788cbf09fd 0xd9e5fb8465075e 0x776006801103b9) (w 0x174c3cf807d137d 0x7040de850d01ba 0x12e432e85810162 0x31a40ee86030992))) (q (q (w 0x143c2ab887d03ce 0x218421084a106ce 0x137c41f80f109fe 0x2b92058c0df0aaa) (w 0x6f61fc806b0636 0x2c4201806b129d 0x138c1fc8021037a 0x1c3c4db896d09ca)) (q (w 0x18bc3ef87d50fa6 0x432f88b111c6 0x532058c07b000e 0x16b4125414d8a16) (w 0xcfc1a083ad037b 0xf141e1828e8383 0x774301865d06f7 0x24ac12480a50a1e)))) (q (q (q (w 0x2d346348bc915ca 0x1e5c3f881f510fa 0x9dc188883f10c2 0x3dc07e80eb0502) (w 0x197c45888e31196 0x25b427284e307f2 0x1f543e9870f136e 0x1ec058862f0fbe)) (q (w 0x29600385550002 0x2c65fb834b08c9 0x1121a5c1f514f9 0xef441b40458a16) (w 0x207a1bec4a1094a 0xdf41b385570646 0x138c06f80210806 0x26dc4b687ad09ca))) (q (q (w 0x1f7c3ea87d30e1e 0x1c2aa88270c5e 0x1fe21bec07b014a 0x154041813d03b6) (w 0x21442e984d708a2 0xc27f8421141a 0x1f4c4b687df0d4e 0xfe427280f1148e)) (q (w 0x18bc3ea89b709c6 0xdf6052800706fa 0xdfe2e785ef0b45 0x1f544db84e307f2) (w 0x29441a82290c5e 0x21621eac37d0006 0x10de456840590f2 0x283421b842510b1))))) (q (q (q (q (w 0x10de27f89b708b6 0x10dc5a58b1b12b5 0x25b403d80a509fe 0x39407880210fa6) (w 0x26dc27183f909ca 0x25b440b862f0faa 0xdf41ea862f0fa6 0xeac31b875686fb)) (q (w 0x34c57884ff0382 0x9e2002c101000a 0x142c0f58a09173e 0x15642ab836681a7) (w 0x151c06988630203 0x2684387896d0a6e 0x18bc28587df0fa6 0x155400088991142))) (q (q (w 0xdf403d80a5000e 0x26842bb822681a7 0x2944285808514fa 0x7ac53e422787f2) (w 0x4c3cc886d04f3 0x14dc2a38011001a 0xef424e8555042e 0xffc25084a50ab2)) (q (w 0x85e31787d30f5a 0x9e6420827910a1 0x21453e8577089d 0xc8c4de886f1342) (w 0x25b427f842101be 0xd9c2ab862f0fa6 0x1f4c387896d042e 0x37c113862f0fbe)))) (q (q (q (w 0x1ec05280070aaa 0x100c20380d307f2 0x34e1be858907fe 0x313a0acc50b02b1) (w 0x142c18f40d381a6 0x34c27d84e2842f 0x89e1e28bf081a7 0x22a218fcb33128d)) (q (w 0x229c5aa88a11666 0xc6c18f8920877b 0x37c1fc83bd105a 0x26dc4b684e509c6) (w 0x34c31787d50fa6 0x34e1be80a50002 0x292440e80fd1049 0x40454680be863f))) (q (q (w 0x842aa84df0806 0x20d205fc31f0a96 0x2e941bec8c101ee 0x1f7c387807b017e) (w 0xb427187d312da 0x26dc272831f0a96 0x1c069862f0faa 0x142c5b1402d814a)) (q (w 0x7d42a580bf8afa 0x155445980fd1092 0x1f544db84e509c6 0x29401680d30c5e) (w 0x81e0fa8206877b 0x81c45043c5949e 0x1d5c0e084fe840f 0x1fc440b8bf70a2a)))))) (q (q (q (q (q (w 0x2d343e9896d0002 0x19bc36a82810f2e 0x1ec271802104ee 0x1f544db84e501d6) (w 0x1c3c1de83110fe2 0xf14003862f0fbe 0x1f544db84e30aaa 0x29401680d30c5e)) (q (w 0x4a4095824c8383 0x15f40a68aaf0a6e 0x40443281eb173e 0x293c460850b0806) (w 0xd420a6c555112e 0x3f43f88857148e 0x40e0814d0622 0x1c3c03d80a50aaa))) (q (q (w 0x37c3e9896d0fbe 0x26dc27284e30042 0x1c069862f0faa 0x167a003c3bd005a) (w 0x162431c898b0b9e 0xfe40528001112e 0x18bc3ea89b709c6 0x1eea016c00701a6)) (q (w 0x31b442240d383ea 0xd74650414d8002 0x3f40a68ac706fe 0xef4003802d0622) (w 0xfe43ef867b014a 0x1f544db84e509c6 0x190432940078c5e 0x2961038844805b)))) (q (q (q (w 0x23320a6c27b0ca5 0x25f202dc86700b6 0x81e5fb81c18942 0x1c295807b0a22) (w 0x1a9c4b680b086a3 0x19643ef87d301ea 0x1ec00385110c5e 0x95c46640b18ab2)) (q (w 0xdfe00188270162 0x4f457b80f50675 0x178c0ef433b8272 0xfc33480f5077b) (w 0xcec0d68af10686 0x1c3c35389b712da 0x1f7c3ea87d30fba 0xcee000897d0c5e))) (q (q (w 0x7ec1e2c65f1051 0x137c1bf833b16a2 0x11943a985230aaa 0x1444295807b0ab2) (w 0xcec40e437f800e 0x1d4c232837f1092 0x144429583510ab2 0x21f21bfc07b000e)) (q (w 0x21842918555151a 0xf5c1148c9487ab 0x1c1446f82e7129e 0xebc3f889c90c56) (w 0x23e440d8cbb00ca 0x7240fd81f9027a 0x1a9c387872d12fa 0x1f543d389b70fbe))))) (q (q (q (q (w 0x2d4431787d312da 0x37c07a80e507aa 0x1f5424089b709ce 0x25f4250862f12a6) (w 0xdfc471883f10c2 0x1444291855509be 0xe001807b000e 0x311c25081cb17ed)) (q (w 0x14b441f80f112fa 0x1c28880030a5e 0x148c4f4400380f6 0x394202437f800e) (w 0x26dc4b684e701ea 0x1f543e984810f2e 0x128431789530ab6 0x1c28883cf12fa))) (q (q (w 0x14b410343d58c72 0x14441bf83d5040f 0xdfe001807b000e 0x2b64466852d0161) (w 0x148c00189a3104e 0x237c4ad40b1800e 0x139c60287f10c56 0x1f5438789b70f4e)) (q (w 0x254c240862f0fbe 0x268c31c8511079e 0xf3e2ac80070a46 0x3ec41a840709cd) (w 0x26dc4b68101174a 0x1f7c3ea87d30e1e 0x119419d88290c5e 0x2c41e7852d0ea6)))) (q (q (q (w 0xc4d1837f0ab2 0x1ec00385110a46 0x238c32f805a8007 0x238a02dcad91092) (w 0x219c02d852f029a 0x16e00385230aaa 0x24aa058c90b0361 0x9e20d8c8b114fa)) (q (w 0x110c0d880a513d2 0x139c06f80050032 0x1c3c4db896d0e9a 0x1f7c3ea87d30fba) (w 0x1a6436980b10c5e 0x12043c787910f12 0x2fdc2ad852b08fe 0x144429185550002))) (q (q (w 0x16c099807b000e 0x226a002c00301a6 0xe3c3b0405b88f2 0x12052c1131106) (w 0x2efc44d40058382 0x144410380048163 0x16a002c07b000e 0x211408981f50cbe)) (q (w 0x16e29785550002 0x7d40d8c65f1095 0x1d220e0c52f03fe 0x28ec47884250b0a) (w 0x12ec321825f11de 0x148c05288e90afe 0x202a103c11314fa 0x197c1034279981a)))))))) (q (q (q (q (w 0xc2aa81c100b6 0xaf40d84207800e 0x14bc02d81c1040e 0x234a02dc003000e) (w 0x236410687cf0182 0x36a0d8c82d066e 0x9a400881c18596 0x81e2b5824f091e)) (q (w 0xcbc0c987a30af2 0x41c08b8145028e 0x40d8889886ff 0x1554003852311b6) (w 0x15fc03882068363 0xcbc1bf87a302ea 0x1b240d88107022e 0x194c0bf864f0712))) (q (q (w 0x444c88e315b2 0xc00385230aaa 0x6c602d80050356 0x139c5d28407114d) (w 0x14b401f81010846 0x25b44228a7109fe 0x1f4c4f4870f136e 0x2c431787df0faa)) (q (w 0x1c29180011162 0x18ac3f840b18ab2 0x1c3c4db87a711be 0x18bc3ef87d512b6) (w 0x148c4a9884b10c2 0x23a44dd89a0840f 0xcdc477820d0f9e 0x9a21bfc4bf105a)))) (q (w 0x123c0e0cb030382 0x1e742bc856b049e 0xcbc0a281470326 0x1b241bf8107022e) (w 0x23e4329864f0712 0x14583fe 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544992735355641897),(1,3671492508606812323850774664355892),(2,3671415751790830979205781847965726),(3,36573917221512753183383637),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(15,1076466426565796016),(18,515044718053547161499015979150),(20,1044931881915957381),(22,139102986289309),(24,106114684666013),(26,89464347903039054343864345),(32,15680047735518695325703),(34,110514207531161),(45,3671425659844690913315930111647796),(48,869294245227528351),(53,125907236200617),(55,10921269719486788083750),(59,981897982155735094),(61,67),(73,62871706577752443885592712),(74,267426484283635801780595769380),(75,16980082845),(80,139101174407337),(81,122060555935889),(82,8117436686676826235033),(84,4422080338314117699579800034803847),(87,11363649248705133256724),(88,2018446130823080633659391678625010459506827295),(90,131401304367238),(93,990897479460094016),(95,626464763378679083509079384118),(96,122060556279961),(97,8043708269822064246824),(105,88520953937948),(106,1932071729677631507),(107,972865490711109768),(109,14027448510),(128,465557787682851136399453551671585873846276),(129,207993875794555023565875363844),(132,7859209275848755560580),(136,6235720159176139391109),(143,999917878492274841),(145,117110136447109),(147,954862087519248519),(150,10604445847),(151,106114684649631),(152,860254056261017653),(155,3394583733124747919368),(159,3456759802112509794809503356645026060241616900),(162,302207299267212051401306411095971316015168),(166,1139532766280851615),(172,110514073313433),(173,2150128559605231334346751075393563),(174,27808430103891370167140360),(176,76168193389470842753155196),(179,120960239009951),(181,118761215746193),(183,3210116313280252477465),(187,25300754502),(188,188570405363762),(189,66527433515075),(192,58035117846573388292161564),(193,2048756128993477216217928395120669),(195,999920074293166096),(197,8191345248616260894736),(198,108202919607636518030991401),(204,544991086088101958),(206,8818485025670910410912),(209,4503239673990855957787666187206804),(210,7969952816526467080339),(216,3671415751790830979205781847982132),(222,88859700516782703827542022),(223,139103590424749),(224,36225702413883691660645627133227499584),(226,188022595969055),(227,7563957791726800871560),(238,1135026966690889852),(239,56831393532348857358355310152226381844),(240,88520954134556),(244,3210116313278843166745),(258,169880721203220),(259,1177092029915761147547338610132206552553182241391806504988),(260,14899601567),(261,122060287451281),(267,68916962977719034102063240),(270,10773132750418941878276),(271,10773348923201055662084),(272,990908476925649048),(275,999895335282401430),(281,188022327418887),(285,4706043976286440924873786215661721),(286,1135026966892191868),(289,119860593524838),(292,125907236135081),(293,10847144907794660253702),(294,65894058146388948185825332),(299,106115020169373),(303,69219194392096892892946496),(305,12953575596),(314,5354734420190529641733038620614660),(315,1697904891965906951),(316,8191345270606963212304),(317,1139532764200476831),(319,307041168638452088749129302044),(320,1012748896604056054748563283989),(323,1860055372157902903),(325,4464580495730469937225),(326,119687567144360528807575596),(327,12483674284),(330,56826646990458952148982588201672810502),(333,626464762382644974971554832405),(334,17614197995915266153719024705901805612),(335,58337718263382866656002100),(336,11363433064927097757716),(337,130870204740245898366582796),(338,1071984268623061157),(340,1044928033289470086),(341,106115691421877),(343,13826056326),(350,106115020169376),(351,13208337187768912715823),(353,106115020169369),(354,125907571703983),(366,972891882077593760),(367,106114214789277),(374,8191219099442209849368),(384,187473645461577),(397,1540341584821952599),(399,810733705034899477),(400,139101174309017),(401,1139532763663425684),(413,4561042781604906511909117250059467474549858329),(414,981897982156111924),(418,31435871731111197359398950),(419,7646775461746462017157867916984340),(421,905316444371361940),(422,139100838215708),(423,1062977069368598727),(424,309521583738566581477628878878),(425,32040039506527430614990878),(429,106113676853272),(435,3813849396697916516815288719781256772700266500),(445,12819202207),(446,8412526029114077519893),(447,344402645863478292928990288851825427390528),(449,106115557081245),(460,103915996954781),(461,16980025517),(476,139102718173332),(478,39190326541199315507543636593363489667171653722132),(482,864774699728445464),(492,1396172513494884393),(496,869299194304913553),(502,80273342496835),(503,1044953874296258756),(505,1139536613766406320),(506,108311694327940),(507,109411205955716),(516,11953940561512800755716),(525,954875284611965060),(526,68916889244805179399897220),(527,1026937276964839556),(529,262471398990104467994314973190),(534,12027736546106405347334),(536,13423403142),(537,1135037413527748780),(542,8117540287063193264261),(561,139103053660262),(562,15053020595190753755202),(564,112709740839044),(566,13208337187768711503919),(567,113809252466820),(569,1261054628464893960),(570,120406322233476),(571,792726452276879397),(579,15238406774648604123174),(580,130567973429475023482552332),(586,887303695062114436),(597,120960776265888),(611,71939277553794800009076881),(628,250091696365714678103039680517),(629,1531332181376016404),(631,125359158239381),(640,3468379737511575330854),(652,15385134048311526514714),(664,106114684543133),(665,8701851945351879022627333664309267),(693,14765744282),(695,3136252770294190981140),(758,15089733919010300411908),(765,9298230997419579277484),(777,120960977666208),(780,7121298999746992775313),(790,7261835529744121302002566739337252),(800,139100905914525),(804,106115557138606),(812,4464580475935166504980),(817,1751936540138848260),(818,229254349103124),(819,1769950938648330244),(820,1787965337157812228),(821,12617949221),(822,1860014135639703571),(823,1823994134176776196),(824,1842008532686258180),(825,229254349103172),(826,3481897),(827,3800452665382795665449),(828,3514653),(829,3547445),(830,247610980104290664207699984388),(831,1751958533056086060),(832,178283314408939000453610389508),(833,3252489),(834,3350793),(837,9298230997419579539660),(839,3481873),(842,126034501461787381667758092),(846,106115489857695),(850,3514649),(851,3547417),(852,3219739),(853,3318043),(854,3350811),(855,118761551667401),(856,9297848145814540156980),(857,3547421),(859,3514655),(861,139101174472878),(868,139100905971886),(869,869299193835159697),(870,14966947975),(876,9335115397541893799956),(877,2531625),(878,2109531549725444853037173026586632),(879,31433842382079912250122248),(880,238045945298952),(881,3547433),(882,128452353101016640017170444),(883,235235810914898493923309699076),(884,1783483730447679532),(885,14352044320389790793794),(886,1819512527466643500),(887,4095654608808867905580),(888,14499618272979467206722),(889,14794766178158820032578),(890,139100704645294),(891,68916815471344631649206420),(893,128452353245149422426816524),(896,2531609),(899,62870636653085369849487502),(903,3547447),(906,1004415980292735000),(907,990890882390327348),(911,3350847),(912,12953493664),(918,3547457),(919,8412697195593711812805),(921,2150183033198643116711202311913476),(922,168797668292200872429664898447055129903108),(929,3318087),(930,869299743590973588),(931,120960574726297),(933,3481929),(934,3514697),(935,12953534641),(937,14610298737421724516418),(938,1139531116745236680),(939,229256362475570),(940,1801508028924248122),(941,1837536825943212090),(942,139101174489269),(946,3285329),(949,12581143384562709635110),(950,12581242475300793319484),(952,3514709),(954,12148121748),(956,10604437637),(958,106115020202144),(960,139101711081625),(961,139102986428590),(963,106115355779241),(966,80273342496875),(970,1026900988382969956),(972,900800198816596040),(973,954843394345042004),(974,864771401797632064),(975,1134987379439861884),(976,80273342496854),(977,80273342496822),(979,3416421),(980,3481957),(982,3383655),(984,3481959),(992,139102919237789),(993,80273342496870),(994,684627416702812184),(997,227057339220018),(998,657604719426961424),(999,3800484190580992712740),(1000,881506399244266231986032812052),(1003,3449209),(1004,792721505079361672),(1008,2398324456702026702877),(1009,107598382910851808959569961),(1010,126034354072493372836585513),(1011,1134992872366907445),(1012,125908377215112),(1013,3121473),(1014,119860593524856),(1015,130857723297873),(1016,1396151622304153631),(1022,33551602609416438540681262),(1027,127557242003632),(1028,238048428613682),(1034,981897982156251301),(1040,120960574890144),(1045,11363464595622852796441),(1046,125906229469332),(1053,7221260807318735326679160785797124),(1057,1031441426146336915),(1063,130857454837965),(1077,1062977069301235887),(1078,711649014467035166),(1084,123625283092460845251313668),(1087,117111478821021),(1090,1860015785242763283),(1092,1607840598483181641),(1093,544994935452770340),(1094,990910679572062229),(1095,138554036224207),(1096,13490184345),(1097,20737630312),(1098,6936790989775047549029),(1103,139104127516845),(1116,4464580473187864035348),(1123,99514124648476),(1127,128108407095337),(1128,4464580486932766040093),(1135,107606942200102012205047885),(1139,972888033719558280),(1149,127557309161648),(1150,2109625644956638050465994297081897),(1154,900818887359651892),(1156,122407650373614628820762655),(1158,107598235323386772274618404),(1161,14765719759),(1163,80273342496888),(1165,8412616116501197168692),(1178,14765252753),(1189,22953058391),(1193,307041169708493860410606764060),(1201,1540287703718486089),(1203,3468379737510031597576),(1204,11363577188362450542617),(1205,13208332683068834390054),(1206,3383639),(1207,12654934849062871531528),(1208,108210298305266001851637798),(1209,3383607),(1210,2287643984012358393864),(1211,3136225745947647541273),(1213,28412155085398837223964697),(1214,66527433515078),(1215,18858303558),(1216,18858360919),(1217,3468379739159299039249),(1218,170428463505461),(1219,972894630990749829),(1220,11363464594523139842073),(1222,1067469668241670228),(1224,972864940955320456),(1225,119307280253000),(1226,119305065267224),(1227,65289410570967669760229511),(1229,88518739623966),(1230,206716307021865),(1232,122060556402889),(1233,139102986444981),(1234,13208364209366676987945),(1235,3468379745758919294996),(1237,139102986346669),(1238,119307279958088),(1239,119307279974472),(1240,2941271),(1241,11474329710398611537961),(1242,2287643992259098345492),(1243,3416405),(1244,11400380605617169367072),(1247,1044945627757707400),(1248,279256165937225748),(1250,8117540287063462060180),(1251,106115489931424),(1252,252563344724350999821138575364),(1254,120959769247897),(1255,977366891314610204),(1256,1387138925356941332),(1257,1567320846287626268),(1258,262470492037476332793191841836),(1259,117110606307475),(1260,106115624304809),(1261,129757942775983),(1262,1139538264442929327),(1264,16980344893),(1265,2398346975800010727444),(1267,106114684674208),(1270,3416373),(1271,139101979771037),(1272,2793781),(1273,139102516355220),(1274,31435797993682745161973780),(1275,139102516584605),(1277,88520954396736),(1278,11363757329598631878676),(1279,139102985756733),(1280,1878069770868924493),(1281,120960574455877),(1282,1139541563179573424),(1283,16980287676),(1284,118761215746201),(1285,382843353869525012),(1286,16980025501),(1287,1071984268623323333),(1289,999920078253432979),(1290,8560158544446727987336),(1291,106115624149152),(1292,169878707691573),(1293,279253417023799316),(1294,1139516820409262233),(1295,8560262144832491298952),(1299,1387141674270367780),(1304,3514711),(1305,2810167),(1307,103366241001619),(1310,869299193499615293),(1311,130857454665901),(1313,423386197420032038),(1315,1531279404817883209),(1316,810733700538114069),(1318,67102393593621030745907350),(1321,11363577185613537116185),(1323,999920078253449373),(1324,120960977199261),(1325,27716837426),(1328,1032544755960121346228140548133),(1329,391851652635893780),(1330,391851654179602470),(1331,187468880224276),(1332,414377897109954580),(1333,154487558414356),(1334,125352446599209),(1335,153941627371545),(1336,1396151622304055327),(1337,1265540635704983572),(1338,170427993727014),(1339,812155164550267817068918784008),(1340,1044961021926867077),(1342,905316444572688532),(1343,7084252354570109820981),(1344,20871569478),(1345,9298023809293577584788),(1346,139102718173380),(1347,905298849701363728),(1349,1026924081684324520),(1352,702608274738061333),(1353,1531292598487195668),(1354,1531292598487195673),(1355,7416248718502241697832),(1356,423388948346871828),(1358,990910679036272800),(1359,3837386691975114702886),(1360,229253879201812),(1362,122060287893664),(1363,267426484283635815526437519368),(1364,1044953874296242312),(1365,22884835398),(1366,3800443658184346378260),(1367,1139529466739499168),(1368,12581165904211053658180),(1369,170982246203442),(1371,16980476117),(1373,16980082781),(1374,105561505865782),(1375,13134969046789176180772),(1376,103366240837765),(1377,117110136406169),(1378,109959283810345),(1379,16980418748),(1380,103366241058837),(1381,972894630655205529),(1382,130857253281968),(1383,65974388989991),(1384,99135754491495030840434705),(1385,106115691282486),(1387,106115489988767),(1390,1531292598487392285),(1391,1135011022027219100),(1392,972894627433619589),(1397,14942159953224739758086),(1398,869296994543140880),(1399,869283242392649744),(1400,170428463505427),(1402,106115690315806),(1404,1067478469435760805),(1405,972885831676248197),(1406,238048428613685),(1407,990910679572979869),(1408,109962438058089),(1409,981897982156210240),(1410,1950115267191676969),(1411,1396146124410396679),(1412,186931808477204),(1413,869298093987987615),(1415,869298093987987519),(1418,16980082861),(1419,139101174489276),(1420,869298093987979421),(1424,9335052416975495209112),(1425,8449581677641186459844),(1427,1139542110049312935),(1429,11437229051170506792998),(1430,990910678767501457),(1431,10330559509787811454981),(1432,3088741),(1433,188023401275465),(1436,18858582120),(1437,544992731664162824),(1440,13134568226422474448964),(1441,139104060186805),(1444,37480722140567033904218156),(1445,2150158273491421285300415744196626),(1448,999920077783695512),(1449,1139536062668251304),(1450,139103590490308),(1451,1026940575633997924),(1452,235847391846420),(1453,3088713),(1454,8117432183076997267520),(1456,423386195876323348),(1457,9335043403171922223158),(1458,1603340298196131908),(1460,119860593524822),(1461,13208332683068297371689),(1462,8412688192242478907524),(1463,1261043631872221192),(1465,119996218156275477900427289),(1468,31133566489232894025154598),(1470,19647073881740212246355976),(1471,959372833770766469),(1473,15385071003414905503812),(1474,106115489857681),(1475,972894630655205523),(1476,56826646978078644987923051143015866389),(1477,16980287693),(1478,107599010100150317097787465),(1479,1031423831812808851),(1480,1067478469435760772),(1481,70124191575281692797108358),(1482,421967749342159459622661963987299036446724),(1483,1044961021121634473),(1486,999917878425231520),(1487,972891332455694495),(1488,14966907014),(1489,7969898762884168753285),(1490,16980418780),(1491,122060287508573),(1492,120959769223321),(1493,1044961021591658672),(1494,108202919607636519910301769),(1495,108202919607636520111628361),(1496,122060556378313),(1497,1139514613868970012),(1498,1026920232118288516),(1499,127558718234797),(1500,139102516682909),(1502,1391641423996231705),(1504,1031445275444158665),(1505,125908847075529),(1506,27716673606),(1507,129757942980784),(1508,122059280875673),(1511,118761551667348),(1512,1261024939771830280),(1513,1261030437732687889),(1514,119688268305299409180672066),(1515,544992733207871526),(1516,1387141674270367764),(1517,2213848007115335213076),(1518,13893091487),(1519,120960776315013),(1520,999920078052401305),(1521,1261054628464951321),(1522,1261037034802487321),(1523,1031443076219478164),(1524,981901280825409620),(1525,1535760461839351828),(1526,14899724463),(1527,103366643671197),(1529,125906699329705),(1530,8818588621107931717828),(1531,32040039506528530462162974),(1532,20871848040),(1533,66527433572439),(1534,14899863742),(1535,15680200877151237996552),(1536,999920077515530397),(1537,972894631259308180),(1539,8707908163810620702888),(1540,1031427680908943508),(1542,122060555944081),(1543,3991977687542609296293890848450006720660520964),(1544,15089819494550180372486),(1545,981897982155882520),(1546,15973466271),(1547,959366236768223379),(1549,15973605566),(1550,1695934),(1551,70126147101309535719293060),(1553,972883632652992660),(1554,27716730967),(1555,120960776249504),(1556,11363577191111095369757),(1557,999920078052122781),(1558,125352446599222),(1560,170437120548917),(1562,3791296842547965798876687812898302277837701124),(1563,23958855784),(1565,139102986444957),(1566,1261048029985841169),(1567,1026913079789002789),(1569,206716306792489),(1570,423386197889835061),(1571,544992731664162836),(1572,170427993604115),(1573,163423802254450952530827460612),(1574,12751593567),(1575,544992735691186196),(1578,725130123245985812),(1579,1026932878649892999),(1580,1067469673342738564),(1581,106115624206489),(1582,1031430430090764457),(1583,10330307299411780313096),(1584,544991086557978665),(1585,959372833770864776),(1586,117110606307481),(1587,990910679237533841),(1588,122059549311133),(1589,120960172236960),(1591,2150158272886700134584118252052486),(1592,128104447017032),(1593,51177306242105847302383458256748167174),(1594,3468379745756368838681),(1595,1139541563179376841),(1596,262470492037476332790507159556),(1597,124833028351989302738477094),(1598,130881457479341632779640870),(1599,13909340484717529980966),(1600,1396220898046287896),(1601,27038962371686654977368224277283319955580394717188),(1602,11363649242107862130708),(1603,7822122094977765023765),(1606,3468379734761185419284),(1607,864795044384989340),(1609,990909029500002437),(1611,1396220894757969961),(1613,544992733677674549),(1614,999916229224562845),(1615,2150187984958800258232302042628102),(1617,13134550210374361653293),(1618,255046176864326375480163336233),(1620,227056064061513),(1621,11363649245956354228265),(1622,1531279404348022804),(1623,28317776302989068642130713966038496449290116964356),(1626,99135754491495030840434713),(1627,17613609726801645310645872814238875652),(1628,15973728319),(1629,188022326894599),(1630,8191345277204033634449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755598 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9c40d8ba51021 0x9144ea836f07ae 0x139c5a58407193e 0x13fc01f831701f6) (w 0x29c43f88af10202 0x1cb438789b712da 0x18bc3ef87d50fa6 0x81c2968145075e)) (q (w 0x7240ff81f503fa 0x1c28885230aaa 0x1ec05885590356 0x2960528b5c828b) (w 0x29443089a31095 0x110c4168920814b 0x37c00c88df14fa 0x13fc01f862b1896))) (q (q (w 0x29c43f88af109ce 0x26dc3d3896d0e9a 0x1f543e987dd0e1e 0x2941d7862f0fbe) (w 0x148c4a9847f0902 0x702052c13300f6 0x5d43ce856b049e 0x41c08b832f0292)) (q (w 0x123c1c486c906fe 0x193c329857f0afa 0x62a08bc2bd11f2 0x27541b783d705ce) (w 0x139c5a58c9f048a 0x13fc01f831701f6 0x29c43f8810115e2 0x1cb438789b712da)))) (q (q (q (w 0x18bc3ef87d50fa6 0x14b408b83af039e 0x2c40a280a502fe 0x6ac2ac805b0362) (w 0x155403d8003000a 0xe00385110a46 0x2f54232833b17ed 0x128400385110a56)) (q (w 0x237c38b400592fa 0x219445a87f10c56 0xc7c4a981e703f6 0x148c0e4813901e2) (w 0x1c3c4be84a10a22 0x1e9c4db87df0d4e 0x2094002862f0faa 0x137c5a88007116e))) (q (q (w 0xc00385230aaa 0x24142108044800b 0x18bc3e9896d09fe 0xc0028001112e) (w 0x1b2001c0031166 0x7441ff84070076 0x4e40ef84ff0276 0x14445ea8bf70d06)) (q (w 0xa3a002c4e70a56 0x2bc202dc2f305fe 0x139c01186690a66 0x9dc18882810652) (w 0x1f7c33d870f0fba 0x29635687d5136e 0x12043cb8c1109cd 0x2c62888bf70ab6))))) (q (q (q (q (w 0x274c3c580a50f09 0x26dc13b85110162 0xd1c31740a58faa 0x209c03d800301ee) (w 0x141a3411786a2 0x5ec35389b712da 0x18bc3ef87d50fa6 0xc003800101ee)) (q (w 0x1608b88270ab2 0x2d4446681f110cd 0x18ac2d788da822f 0x128425281171852) (w 0x19ec3d6807b17ee 0x137c31787df0fa6 0xc28885230aaa 0x45e00380050a5a))) (q (q (w 0x209c0a2c1cb188d 0xc00280fd022e 0x212416f88cc800b 0x442481f51132) (w 0x2d8a08bc65f000a 0x236a0a4c8e30a46 0x234c0a4843b084a 0x15f42bf850b0976)) (q (w 0x1d342918555022e 0x140f0862f0fba 0x10042f64117800e 0x8cc14a84e7064e) (w 0x52603d855908ca 0x5ee00281ff1199 0x218c0a480c11141 0x19ec1b585550002)))) (q (q (q (w 0x25b43ea89b70fbe 0x219a060c62f0fa6 0xc6c405418b83d6 0x27541d883d705c2) (w 0x15640a48733015e 0xc4c01180c10316 0x26dc4b68c29065a 0x1f543e9872d0cf6)) (q (w 0xdac468862f0fbe 0x7240f581fd02f6 0x1403d85110a46 0x45c296800301fa) (w 0x2fc47140c1800e 0x45c29780c111a2 0x1c2918555000a 0xa0419340058006))) (q (q (w 0x14442ac84650c8e 0x1f7c33d807b0622 0x1c1a8852b0c5e 0x1f2a05fc003000a) (w 0x199c3ad86cf037a 0x139c07f80eb0502 0x13fc1da83b30902 0x15644c289530682)) (q (w 0x144400080bf014a 0x1ec1888277000e 0x1f544db87df0e1e 0x1431787d312da) (w 0x163410f40a58006 0x198c3ad86c30f96 0x6141ba80d50ce2 0xc9c273802306c6)))))) (q (q (q (q (q (w 0x29407e852f13a2 0x1f4c3ee867b136e 0xc4403d87df0faa 0xc002862f04ee) (w 0xe00385110002 0x2fea002c2db07ad 0x14fc58140038006 0x29602982ae800f)) (q (w 0x1b2205fc05b100d 0x31dc3288625059e 0x1882060c5f5099e 0xe24364805b0c0a) (w 0x17d43278651091a 0x4c008801481ab 0x2a444134117801a 0x5ee10685948293))) (q (q (w 0x194a0c2c1650345 0x142c4c8418b8d92 0x135c2e986228327 0x6f62b2814c8363) (w 0x7061b482190649 0x15942a582270059 0x7864588863108a 0x1da061c0110185)) (q (w 0x2e9c27240778022 0x87e160824a840f 0x92e038812b0295 0x18720c2c1290309) (w 0x142c4cb42778b9e 0x139c1ff81de8503 0x64e0428192852b 0x1e9c4db858511bd)))) (q (q (q (w 0x3f4069814a859f 0x13242bf42e181be 0x3fc3348bd48637 0xcee27384e301d6) (w 0xa1a3c1f100c1 0x44c1a5435191ba 0x252406f882c8697 0x19f21b4cb6509ce)) (q (w 0x37c010833702f6 0x20e402a813a82f7 0x174c0ac817b137e 0x2494210842b07f2) (w 0xc645d685af06d2 0x1e9c3ab87ad12a2 0x1f543e986a7136e 0x177c2ec862f0fbe))) (q (q (w 0x243c2ee85db08ba 0x23141a880011156 0x296c3e940018006 0x446e83110c5e) (w 0xde43b640018006 0x25aa001cadd0a5e 0x20f20bdcb331362 0x11421a8c85f01e2)) (q (w 0x12044a9436987f2 0x1864cd806086df 0x245a1bfc585154d 0x1fb21d8c1290256) (w 0x31a426483cf8a72 0x17ea1eac5810afa 0x174c200c60505e6 0x31a444783ce880b))))) (q (q (q (q (w 0x10e62e9843796a2 0x10e222ccbef051d 0x40221cc1e70aca 0x25cc4b684e701ea) (w 0x1a8434f89b71402 0xffc032898316de 0x15243f6410183a6 0x160c22ec5610aba)) (q (w 0x7e426e846187aa 0x11f61fc89be88f3 0xec2202c2830809 0x20f44ca81eb1746) (w 0x299c549447f9252 0x20f4242c1d90907 0x197224ec85f06a2 0x160a00fc309003e))) (q (q (w 0x11fc0c9449f89ba 0x11dc0bd41939252 0x5ee17989550f9e 0xcdc10687cf12a9) (w 0x1e40388917020e 0x5ee49486c902f6 0x11de4b68b3312a9 0x18820c9c1330325)) (q (w 0x764534447f8c0e 0x20f442f83510947 0x129e2b387ec894b 0x174c0d88b2704e1) (w 0x1b240bd82f3010a 0x12fe1808a4682f7 0x168424982f30475 0x44c198806b0732)))) (q (q (q (w 0x1ae2e782290696 0x76c2128a871251 0x8ee02a8975068a 0x8ec1d78c1510f5) (w 0x8dc16982d112aa 0xe64179827304d6 0x11c48b423b84a6 0x20f411d8bf28663)) (q (w 0x1ae11485cf00d6 0x26dc3528a3103bd 0x245a11dc7090e1a 0x52e125814b00f2) (w 0x92e2f785cf0b41 0x13b60ac80d5083d 0x9cc16486c917e5 0x8a404285d104de))) (q (q (w 0x1e4038879e89f7 0x10ec2ff87ee8a27 0xcfa21dc425175e 0x9d427f45158e12) (w 0x1a9451881390276 0x14ce370877e84eb 0x14fe07881d91415 0x16942d0803318b1)) (q (w 0xd122b3c3370067 0xcd22c3c42b048e 0x1c34578458b8732 0xfaa2c6c67104ea) (w 0x16460f8812f055a 0xd0a2cccab109c5 0x9d42c6803f0e1a 0x254c34281d903d2))))))) (q (q (q (q (q (q (w 0x100c20384e108ca 0x15940f383d484eb 0x11e440c810110f6 0x127426f89290a1a) (w 0x1fb2080c001107a 0x31a432e85390c06 0x109c4b743d596a2 0x7e460644038466)) (q (w 0x16362a58c2a89c3 0x2e0a2cec00111c1 0x2aac27145af8c86 0xfe4210852f0b67) (w 0xd2c0ac804510be 0x16d608983368697 0x16d442f852f097d 0x25344aa87cf041a))) (q (q (w 0x10022ebc0010b9e 0x44c2da858b0446 0x10ec2f285988803 0x1da43d683ff0b0a) (w 0x2554523876f0e96 0x2534200885f0a5e 0x159a200c6390002 0x137c2eb84010452)) (q (w 0x2532200c0011252 0x100424e810100d6 0x42ce807b09be 0x2a5c210847c8203) (w 0x42c08e8a631416 0x74c202858b01be 0x1274035843910f6 0x4042e9834b107a)))) (q (q (q (w 0x18e42ce825309be 0x18443d406b8002 0x194638406191ee 0x8041318819142a) (w 0x4dc02a82bd003e 0xd4454c85550396 0x217c29782c3107a 0x135c16e410184ae)) (q (w 0x42e0ac804503fe 0x1ac47b810100c1 0x8a412540618002 0x40625f895480d7) (w 0x25340bd86530a46 0x476000896100d6 0x37c25581c91415 0x152c4f783350fda))) (q (q (w 0x14fc42f839d0f82 0x2532161c00107fe 0x1434161834b80d6 0x137c494811d107a) (w 0xcd208ec00112c2 0x25340bd865309de 0x5ee000815900d6 0xd9a161ca0d12c1)) (q (w 0x14fc293852d080e 0x7a4250807b094a 0x1a7c4b6897318ea 0x217c0ec83510272) (w 0x16c5e341e9907a 0x25345f985ef0712 0x174c0bd82c303d2 0x4760008961023a))))) (q (q (q (q (w 0x23da0bdc77915f5 0x1844b0811d0142 0x1a7a030c0010b3a 0x76c032813d08ee) (w 0x24a428684791032 0x441e849d09be 0x7a62a483ce823b 0xf540f483c3017d)) (q (w 0x174c2b281e716a2 0x18141798acc817f 0x17c420685a28587 0x15742b087ec86cf) (w 0xb0c3648ac6873b 0xf562b484a6879f 0x181413882d10cb9 0xcd41c486c900b6))) (q (q (w 0x10161e1805a8803 0x29a221cc5af0eed 0xffc2cc443b83ae 0xe4c30285fa88ef) (w 0x18446444798706 0x10e459940618002 0x110221cc585097e 0x303425d880100ca)) (q (w 0x10bc008447d8afe 0x14dc2a3833c893b 0x1ddc4db8a608a4f 0x16141ff8b330f9e) (w 0x58609581608ad3 0x114c22b84a9055d 0x52e0c2814a8953 0x11422c5c1db1031)))) (q (q (q (w 0x1dc40ef4599881a 0x1bfc381896d0d4a 0x29922d7c96903bf 0x16d621384030072) (w 0x9422ebc9f11851 0xebc62242c98592 0x14ac29289d48bb3 0x12fc31f85928bb7)) (q (w 0x1e9c2c283ff0ad2 0x25844aa8b330eee 0x8ac15445698002 0x1e42b4894d0b9e) (w 0xaa600083b10256 0x28c45c482330675 0x1c342ac8557136e 0xebc4c28c450e12))) (q (q (w 0x21ea19dc36d13c6 0x2454030833b0552 0x447088f712c2 0xc442eb8adc8553) (w 0x11416e81588ad3 0x265449485d789ae 0x217c0fa82a90bbb 0x258447b88e10ad2)) (q (w 0xaa6000883d00c2 0x2ffa2efc3c31499 0x291c4aa876f084a 0xb840a580550a46) (w 0x25341ff856f01be 0x137c088841b0492 0x7d4634887b086a 0x13243f641118002)))))) (q (q (q (q (q (w 0x177c088828e8297 0x21ec0fa8565044e 0xdb448a833b0002 0x23842b4885f0622) (w 0x20f4030896111ee 0x7d42ee82a90002 0x23dc470856910be 0x441e806112c2)) (q (w 0x4cc21a811c8223 0x23c25e80bc823b 0x2bc40c803d0076 0x7e433486870ebe) (w 0x2d445ea86eb0e66 0xc542aa855909fe 0xcb4193802309fa 0x27b4550896d0d1e))) (q (q (w 0x1a8c291852b0a4a 0x4e453486a10d3e 0x217c05f887b03a6 0xdb448a84df090a) (w 0x47449480f70266 0x4444b0800100c2 0x255201dc00111ee 0x3f4297803d955a)) (q (w 0x20f40ff82df10be 0x2654085408f8002 0x23c057c929107a 0x44b080610002) (w 0x74440c408f8076 0x2d44291803c817b 0x4cc26f81f10aca 0x23840e58976807b)))) (q (q (q (w 0xb7c1f4885f0752 0x72c534410b8612 0x217c08ec52f0223 0x14bc0328136844f) (w 0x7ec100885f1032 0xf443d810b0392 0x25a201ec0f70002 0x2c2c470810b86ba)) (q (w 0xf403042a98612 0x1c0c3b88adc807b 0x7c405f82a910be 0xf9a05fc13309be) (w 0x7a41c18b510cb6 0x4cc26f82270c0a 0x217a113c30901ee 0x89c0e481fb0906))) (q (q (w 0x6c440380bf10f6 0x2fe2e9830901ee 0x24a2113c4cf0c49 0x44b0803d017e) (w 0xee030808f0076 0x29a43b981ad15f9 0xf607b84e51532 0x4e2047c55d0fd9)) (q (w 0x108422840bf83a6 0xc443f842a980aa 0x13fc51987f085bf 0xcee2b28c2a85c3) (w 0x25da241c0f70b5d 0x271a242c1d3075e 0xe0c1f544bd8706 0x7cc25e456983e6))))) (q (q (q (q (w 0xefc17783e8897b 0x31e225ec1f3097a 0x11022d7c42b0852 0xfe44d340398072) (w 0x304419344418842 0x1d641d5835f0b0e 0xb3c3ab84650de6 0xc4401d863913da)) (q (w 0xc4428a858500c2 0x2b406642cf80c2 0x29943a58038815b 0xe611984270ef6) (w 0x139427f80230e69 0x28c4614832909ce 0x1c2438689ed136e 0xa3a119c311067e))) (q (q (w 0x13f2178c2fd05e2 0xebc167417982f2 0x291c28889d30162 0xc0401d863900c2) (w 0x2c6000891512aa 0xb3e4fa862b0655 0xd744b68b330699 0xffc273856f0ed2)) (q (w 0x152c0fa857d132a 0x81a17ec31102fe 0xffc0f58771132a 0x81e2b7887b0e06) (w 0xe4608878b0161 0x238425d89950622 0x152c0fa857f0afa 0xec03080fd10be)))) (q (q (q (w 0x42aa883d122a 0x14dc2a387ec8073 0x14dc25687ec8163 0x2654557857d0b02) (w 0x278c10343019252 0xbf442f836b1852 0x18401c88e10622 0x42aa883d0076)) (q (w 0x81e19088f68073 0x27c41674329907a 0x14dc3f642cf89ce 0x2654557857d173e) (w 0xe4194432b9252 0xa3201cc0010076 0x1f3c0bc86690432 0xae44aa83110b6a))) (q (q (w 0x26541ff802d11c2 0x3ac01c89150afa 0x7d401d854b01fe 0x20f403080fd10be) (w 0x176447040eb8002 0x184075856510f6 0x2aba075c0010072 0x217a07fc929132a)) (q (w 0x30a42b2828d85fa 0x1dfc1d7867b10f6 0x238418884fd02f2 0x20f401d806101d6) (w 0xec10380010072 0x129a01cc001107a 0xebc11940eb973e 0x148c5d242338aae)))))))) (q (q (q (q (q (q (q (w 0x20f40f5832a85fb 0xbf617e84e48653 0x265419480ff01d5 0x3ae41e81eb1252) (w 0x217c07e82051851 0x2e94194c5230a96 0x2534030859d0622 0x81c000803b0072)) (q (w 0xe6000883d0076 0xe2c320805b10d5 0x155c2ac836e80b7 0x143c250836e840f) (w 0x1fb45058a6314d2 0x206426684c303b6 0x163465e857f0a1a 0x245431c84df0aaa))) (q (q (w 0xcae0f3817f0266 0xf2c3bf867b12d1 0x3dc5b084fd02f2 0x1c045f1434d8622) (w 0xd7e18881d91852 0xc4407b83290655 0x217c1a6848510f6 0xec2ce832b86be)) (q (w 0xd3603080390002 0xd4a1b7c37512d1 0x282c5318a690902 0x143c61d885f03ae) (w 0x206426684c30fda 0x15f465e857f0a1a 0x3dc099891509be 0xd4e0f881ab0aaa)))) (q (q (q (w 0xc1c1c5c3a91479 0x19ec40c898512d2 0x217c3b981d70e1e 0x148c2a58a6909ca) (w 0xc1e07b81f106a6 0x81c65e80bd1415 0x245426f817f03f6 0x2f629185550266)) (q (w 0xed44f6836f0dd9 0x25dc35089090766 0x217c0e58be50a5a 0xc1c43d803d017a) (w 0x2f607b89150c72 0x6241a4829904fd 0xd044b48a530582 0x5e43bf870f0cf6))) (q (q (w 0x2f45b084fd1532 0xec31c88e10622 0x23dc030803901ee 0x1a01cc001069a) (w 0x19ec08540078aa2 0x13f4291877f0ca6 0x106a01dc0f71532 0x1eb4316410b8012)) (q (w 0x16543d587a50dc6 0x6261888585042a 0x1f8a0dfc1bf04c5 0x194c2f285231112) (w 0xb3a103c3ff0ca2 0x121a13fc3ff042a 0x854529429992e6 0xb3e384823b13da))))) (q (q (q (q (w 0xd02183c5331665 0x1f42167c311059e 0xb3a1a4c32d13fe 0x163c27342cf81ee) (w 0x1ddc33d89b714a6 0xd4e07b84fd0efe 0x218a1b7c7010275 0x72453143cb83e2)) (q (w 0xd741d485ab07ca 0x77c19389850682 0x77e07b83110476 0x1692232c00112a9) (w 0x9c2243c413045e 0x1d3c4ed42718f0e 0x17bc56383850d76 0x22a2253c5b714da))) (q (q (w 0x119441b84a70642 0x171c44b446592aa 0x129c45444ad9182 0x19d43d8862c8a23) (w 0x145618882150e16 0x14b618882410682 0x23842968b531191 0xe44578ac7129a)) (q (w 0x7fc180453392b2 0x20f452185550cba 0x1546563894c8603 0x284464456f8b7a) (w 0x15bc05788ae8b0f 0x20d2057c4650a66 0x2b1c4534533958e 0x163e56388748b1b)))) (q (q (q (w 0x3f411b820d1369 0xa7c46c827104e6 0x215c3ae83bb010a 0xf8c1d48ac71242) (w 0x14cc2c68309143a 0x17042dc80010b6e 0x2be23280af0002 0x238412083110601)) (q (w 0x119401c88af04c6 0xe444648959072a 0x1d3c4ee4271815e 0xa7e2db85bd129a) (w 0x9c414f8321115d 0x1aec41e838508ca 0x1e1c4ee4271815e 0xe1441188350d76))) (q (q (w 0xc844ee88a6853f 0x16e42e085b70e9e 0xa7c1c286bb0002 0x16e42e085b7015e) (w 0x2be23282710002 0x2532103c5c3040d 0x7fc10383e5037e 0x81c4e388ae840f)) (q (w 0x20f4057846503fe 0x194c29188fc840f 0x9c62a885c307fe 0x22bc03085bb0695) (w 0x119410388c904e2 0xc9a030c959015e 0xc4403382610db6 0x238416d8aed0482)))))) (q (q (q (q (q (w 0x9fc4a681bf07d2 0x23240ff80fd0b86 0x253416b8a04837f 0x1e1c2db85bb07d2) (w 0x7fc0df88af0072 0xe5c1c886bb10be 0x1194030835d070a 0x18641e8959015e)) (q (w 0x2bc03085bf0001 0x904167406188ca 0x18446480af91c2 0xd420dfc91512b2) (w 0xd42103c4df1642 0x148c54c8133141a 0x155410342719346 0x1dcc63e8768840f))) (q (q (w 0x72c5ac427f89ca 0xf041a1887b0e1a 0x9fc2ff865d0752 0x15541038a0d10be) (w 0x148c2b7813304e2 0x6fc47082411346 0x2f401d41bf80c2 0x23842c3803b92b2)) (q (w 0x255403081bf115e 0x6fe26b83f2817b 0x255448a8959015d 0xe444648061015f) (w 0xec4704271817a 0xe4446480610077 0x2f605e8271115e 0x2138cac711b1)))) (q (q (q (w 0x443cc427f894e 0x144214fc013001a 0x236a167c58d0b72 0x42dc88c306a6) (w 0x5e40e48b0e8603 0x23041be831116c2 0x4cc1808ac704e2 0x416780a10612)) (q (w 0x4cc14d417984fe 0x22642dc81de8537 0x22ac44e8511112e 0x18405e827f0002) (w 0xc2456b887683bf 0xc0455d803c8603 0x16e40ef80611186 0x16e446d80bd0002))) (q (q (w 0x282a180c0bd0002 0x1bc44c28481035a 0x15642ab803d0476 0x2b1c2c789491182) (w 0xc243308ad70fe6 0x1ec18081df0c72 0x2f40bc85550536 0xf6180827100c2)) (q (w 0xf400080a1059d 0x23020bcc0bd04fe 0x6b603d89490906 0xef20efc5b91185) (w 0x25b452d86a50ee2 0x25a437f870312e6 0x77c46d82718622 0xa6e00085b900f6))))) (q (q (q (q (w 0x9c444b82c31175 0x1aec14d807b035a 0xd741c883971492 0x1e1c4ee88d8859f) (w 0x1aec14d82cf1132 0xd7413f80010b6e 0xe441cb8a49070a 0x2f603080bd02f2)) (q (w 0x22ba057c0af1191 0xee46480af0076 0x255418382070ced 0x22ba057c0690266) (w 0xec47080af0142 0x9c201dc0bd00c2 0x236c057c0f700f6 0x184461803d06ba))) (q (q (w 0x405e85cb0b7e 0x458080a10076 0xee05e84350076 0x1a01ec5c111e1) (w 0x2f64466400780b6 0x3f427287730cf6 0x148c1ae80071096 0x23bc05d85ef158e)) (q (w 0x16dc31c88f10b72 0x401e889b116a 0x23c2003c03b11ee 0xec47b80010b72) (w 0x226c11485a080b7 0x16c47785ef007a 0xec47b80010b6e 0x143104007800e)))) (q (q (q (w 0x255429688e0800b 0x301a01dc8c9129a 0x17342f78ac7073e 0x3ac4f1887a807b) (w 0x217c1af80fd06d6 0xec00388e1007a 0xee45788c91252 0x18ac18a8313181d)) (q (w 0xc441208a64807b 0x16e4aa842511c2 0xee01d88c9115e 0x18626185630af1) (w 0x57a05dc3550741 0xcac47040bd8a2e 0x256400380eb02bf 0x81e047857c82f3))) (q (q (w 0x217c40c854b1659 0x74c0e781d5132a 0xc920eac9290392 0x147c0be4271841e) (w 0xbe017849482fb 0x2d2213fc5cd06cd 0xfc44e4429b852e 0xc061cc8458859f)) (q (w 0x16ba183c50b0bad 0x78c0d1431387e2 0xc5607781448347 0x62210bc085042d) (w 0xfc437341898b7a 0xcae1ff8ca48643 0x11e2082c1050309 0x148c5344185872e))))))) (q (q (q (q (q (q (w 0xd4e034813a8697 0x32b2195c5230655 0xebc1a243678ed6 0x13143038622868b) (w 0xe5e5fa861a872b 0x20f44ac815f000d 0x101432e415f9192 0x25521cfc603100e)) (q (w 0xd3446481790b76 0x5e64ac80070076 0xca40bc8ba51299 0x1c46488e10622) (w 0x114220815882f3 0x155414682328653 0x23844f185d906d6 0x57c0bc813310f6))) (q (q (w 0x24544ac86391192 0xcbc191415f800e 0x25342f78ac70b42 0x3041ea89550b7a) (w 0x148c27540c18b6e 0x1c245d28b55136e 0x9042de8a71129a 0x1c060887b12aa)) (q (w 0x306494815f11c2 0xc5c17182551905 0x1fc41eb8af1047e 0x32341d781d514e2) (w 0x253420381bd10f6 0x148c3298ba506ba 0x1c4ac8a9909ce 0x1b8c387872d0182)))) (q (q (q (w 0x13f43bb89b70efe 0xd2a060c15f11c2 0x217c075814d03b2 0x2c242bc4179941a) (w 0x26dc3528139132a 0x75453887090e1a 0x90426b817910f6 0x24a4060855512aa)) (q (w 0x3060af88e1000e 0x25ac4db82fd1299 0x258c3bb877b0f62 0x75647089550482) (w 0x253443d827b158d 0x170c1208367068a 0x7542aa8955084a 0x57c47080070182))) (q (q (w 0x3541ea81788183 0x1c0af80c1115e 0x3234194883c82f3 0x22bc494817910f6) (w 0x10020eac0070182 0x85e1e78085042e 0x20f425282750a7d 0xf3c42f894d042e)) (q (w 0x155c2ac83af141a 0x7542aa817910f6 0x238448a86391252 0x22bc1a685b702be) (w 0x5e64ac80070182 0x7564aa85bb1299 0xd340bc821780d6 0x3044578959000e))))) (q (q (q (q (w 0x5ec0ac40c182be 0x12d4058415f89da 0x7f4105849f019a 0xb6c17488190102) (w 0x13bc227417989ae 0x12ac103417b82aa 0x9562b08b9c840f 0x24a407f82070162)) (q (w 0x16f4335809481ff 0x17944aa82410b0a 0x7f440c82e90ca2 0xaba04ac1ff11ee) (w 0x239c26b85ef069e 0x13ec0af42078ba2 0x2a7c3158a6482bf 0x9ee02a845084eb))) (q (q (w 0x100a146c3891515 0x3c4422405d80ba 0xb2c31142e39046 0x3f445d42fd8f06) (w 0x3f442b432390a2 0x283401d43299182 0x6f41958954865f 0xcae01d894d115e)) (q (w 0x4040c185590845 0xcac43d81cf075e 0x25642e483ff00ba 0x217c4a688af122a) (w 0x30419788e1000e 0x9042ac82ce80bb 0x29c427e84ff047e 0xf5c391897312da)))) (q (q (q (w 0x72404a83af06ba 0x3ac0bc80ff10f6 0x22bc02e89291326 0x3a407d80f1129a) (w 0xec470800710be 0x176060832f06a2 0x180c31082cb0cb9 0x2c436485610992)) (q (w 0x1742f78ba50ca2 0x4c126403b8076 0x216202ec55d0d9a 0x75204ac83701e2) (w 0x29f4494854b174a 0x10944aa40b183ea 0x2564058803881d3 0x37c01d80fd10be))) (q (q (w 0x232406080f7107a 0x57a075ca0d0163 0x85c4948193132a 0x256401d803909be) (w 0x217c07883510162 0x22a201cc0c101d6 0xee53688a70b72 0x30a058c0390002)) (q (w 0x151c30182430b82 0x135c5d2861b0a6e 0x42f785b71602 0x2302058c0b10072) (w 0xd7c42c40c183be 0x15fc0f581e7106e 0x248c26b839f08c6 0x1c2e285b911b6)))))) (q (q (q (q (q (w 0x2c401c80010b6e 0xf3419f40eb8aca 0x252407b81ad0476 0x7ac18340fb8622) (w 0x248407d88350203 0x3ac4a388d90b7e 0x406080b100f6 0x2162075c039000e)) (q (w 0x1c243c089ed1852 0xc442428985106e 0x236c4918877075e 0x1c00085c50b72) (w 0x1e0419440fb8072 0x176449088350466 0x21d446c85bf090a 0x1ec07d89471292))) (q (q (w 0x431c80c101d6 0x138a075c039000e 0x8341fc832513e2 0xd742f7824b0b3e) (w 0x2e9432883110a46 0x92a07dc5ef11b6 0x5e62f786d9041a 0x114042849d040d)) (q (w 0x3f418f8323139e 0x14dc2a3854b02f2 0x16dc07d85bf174a 0xe407580b10002) (w 0x2e94301852681f7 0x16fc45d84d70c36 0x3ac2f780fb1186 0x3ae01c80010b6e)))) (q (q (q (w 0x3ee41a85b9106d 0x248a0bcc5b910ad 0x251a0c1c5c50b72 0x64e0c189210b7e) (w 0x80a0bcc179118d 0x2d444df814d0106 0xfe42aa84210a46 0x14fc5b08a6314d2)) (q (w 0x18e4506817903b2 0x2c41e485b709be 0x3ec0c9800701d6 0x5e2003c0390002) (w 0x1c0788639141a 0x3ac01c800101f6 0x142c080815e800f 0x137c00381930203))) (q (q (w 0x3ac05880390002 0x1e05880eb00d6 0x8544f687a70691 0x1ae44f864e8073) (w 0x2c629b854717d1 0x9ac01482b10469 0x14ec2a687ec8053 0x57e165828e81d7)) (q (w 0x5e62a1854b10a5 0x6b65f4855f16a1 0x7561b183750dd9 0x1d3a0efc4d908ad) (w 0x153c0164207870a 0xd610a8034805b 0x1054008801307e9 0x1cbc27b42178832))))) (q (q (q (q (w 0x8d62a78a568467 0x4fe10a820f027d 0x4fa11fc1db1879 0x4a09fc07b0622) (w 0x29c062424b9426 0x4c1fa8a84814f 0x1d542688011001a 0x150c4e685830956)) (q (w 0x37c50140c58a0e 0xcb201cc0390fca 0x19ba126c7e5111a 0x3e60ea80e701f2) (w 0x2f920eac9b31309 0x14843f642cf9302 0x2e2c32e860301d6 0x4e43808bd88647))) (q (q (w 0x17041208bd68653 0xc54424432b8622 0xd162aa8bfa865f 0xc8a1a4c5551849) (w 0x1ac3c1828f06ae 0xd2e63f862e8647 0x2f721a6c2230665 0x2b1c5a9434f8786)) (q (w 0x24a21afc0a10722 0x2a21b1c81900ca 0xd3c14740a98092 0xf540a6820901d6) (w 0x13da075cb8b0736 0xa9c31043679722 0x3444bd43758bee 0xa141e340d18632)))) (q (q (q (w 0x19ec65543bd8506 0xf1e24984f88787 0x18141f485710cb9 0xe1435d82630e9e) (w 0x2adc2a186530bee 0xf560098124879f 0x2f7c32e81ff0aba 0x98c3a7860507d2)) (q (w 0x2ee45c583b90d76 0xe1455b85f71226 0xf3e1e785430ca6 0x3121f8c5ef156d) (w 0x150c01c43f383fe 0xf5201cc54313c2 0xe43ea43d5801a 0x10062e380398c5e))) (q (q (w 0xe1435d874f08fd 0x22641d78c9a870b 0x8d40ca812d03c2 0x1d541d0850702fe) (w 0x15742b58bb106ae 0x4b62a186391136 0xe446c832b128d 0xe62fb803b025a)) (q (w 0x4b65ab84010185 0x141432e85d505f9 0x150c48985610c06 0xe409681e18992) (w 0xe61e78ab70bea 0x15745d8890512f9 0x12b45c581e1067a 0x238201cc5430072))))))))) (q (q (q (q (q (q (q (q (w 0x2adc2f289550312 0xe44a688c9115e 0x150c5d285430ca6 0x4b61c88b528073) (w 0x8d601c85431345 0xbf64b983d912a9 0xd9a1e7c11b13e5 0x2ec40ba800b021e)) (q (w 0x304c1b3c55d0ad6 0x2e2c55b81bd03c2 0x150c4fb83cf051a 0xd9c06144018072) (w 0x2e2c55b81bd03c2 0xcda1b3c54313ee 0xee428284f715f2 0x311a201cab70a86))) (q (q (w 0x45c5ab81d90b8e 0x7840ba856b1606 0x2e2c2a189f7037a 0xa3420180df021e) (w 0x150c329838906ce 0x8d611a80390802 0x1fb408781750ad5 0x2e2c07581e10806)) (q (w 0x150c0c5828913ee 0xe61f88039046a 0x2f72075c6bb0ca5 0xb3c43641e18782) (w 0x340098117046b 0x15943668c13067a 0xefc32e85550aba 0x2e2c0508bb90c0a)))) (q (q (q (w 0x2862a180eb07e6 0x45e30383bf1835 0xe42a180eb0142 0xa362ae865c8143) (w 0x1d5432785f50465 0x1f540c9862e859f 0xb3c06f8bd913da 0x150c2838a0706ba)) (q (w 0x1fc4104881e859f 0x1f7c1ab870f051e 0x304c317855d0ad6 0x2e2c329806b0b8a) (w 0xb3c4148835105e 0x422167c3110a86 0x324c20583b90d9a 0x1414084c04502b2))) (q (q (w 0x1c521b3c5431762 0xb3c5d883671716 0xd5c2b542cf8a86 0x194c035833d0742) (w 0x209406281f51716 0x1da062c2cf0a86 0xb3e28387551716 0x141c16781091761)) (q (w 0x3162a180c5104e 0x1f7c32e870f1861 0x64c147862f0c0a 0x4262ae856b06ae) (w 0xa7c06f85c51171 0xc44084823316ae 0x65423e410986ba 0xd5c3a689050742))))) (q (q (q (q (w 0x18bc2ae856b0fba 0x42448d88bb067a 0x150c5c5865300d6 0x3cc65d866e8213) (w 0xca419e42cf81c6 0xee42ae835d01be 0x7242a18b8b0ca6 0x42428288211762)) (q (w 0x1945b741098a86 0x2ecc46981870d4e 0x5fc0ca87df10ce 0xa3c1d0862f0412) (w 0x15742b583570326 0x1dc2a1806b0ca6 0xf520c3c0c51716 0x194c1dc855d033e))) (q (q (w 0x20845d885431716 0x4cc08481870a0a 0x1072062c543018a 0x15ac0ba800b021e) (w 0x21b432c87c48213 0x4c08d85c501be 0xa7c00682330022 0x6f40848b0316ae)) (q (w 0x62c14489f71716 0x18140d841878a86 0x150c0c582f3030e 0x315c27b40c5818a) (w 0x2ec25c819f0862 0x197418d878305aa 0x194c301806b0ac2 0x61e26484670a86)))) (q (q (q (w 0xeb41d582cf0dd9 0x26140e08c47027a 0x19ec353870f0622 0x18bc3e9896d0fbe) (w 0x12e40548430833f 0x197418d820305aa 0x11c42338561037a 0x26ac0c586070992)) (q (w 0x27dc1e7818b05e6 0x7062a181870153 0xc2c32986410405 0x12bc0d8804505e6) (w 0x20845d880610966 0x150c0e080618a0a 0x18542bf40c5818a 0xd5c1d081950052))) (q (q (w 0xa44fb81088053 0x1814104865d05a2 0x15ac191835705e6 0x194c03587ed0aba) (w 0x3142a18b8b156e 0x23a014c0a10072 0xa45d8864f0bea 0xe405080c50a86)) (q (w 0x2a405081870053 0xa405080390a86 0xe4050802900c2 0xa62a18ba50a86) (w 0x9d201cc24104e9 0x15e2030c241084a 0xd4a047c505099a 0x10940cc40a194e6)))))) (q (q (q (q (q (w 0x24dc01480071262 0x1c014891d125e 0x31618881d48153 0x1aea030c5c300c1) (w 0x2e9432880b1022e 0xa400380a90bde 0xb2c37a80ba8213 0x1974310837506aa)) (q (w 0x2c426485610c06 0x26345d286510a96 0x1c01486390212 0x22f2054c0a90b12) (w 0x26743ef8b05025a 0x1c49888a3125e 0x1c01488d50052 0x2ee0038029126e))) (q (q (w 0x2ec5638207037d 0xebc06240bb8152 0x2824429887106d6 0x228c21a89ad0f02) (w 0x1c05d88eb09ae 0x1f7a062c0a90052 0x67c4ce83d30786 0x23fc18880c51062)) (q (w 0x171c05d88eb1266 0x31601480071146 0x4261208bf914e1 0xd3c37a412d8b8e) (w 0x15940de82090162 0x22f4498812d10e2 0x2ec47588a3018a 0x24dc0038029125e)))) (q (q (q (w 0x1c46a80070052 0x180c05840bb8052 0x2e9426b85cd0c36 0x3162c48639131a) (w 0x2a401480070176 0x181405880ea8177 0x174c18481b1100e 0x244c2ae800c81d7)) (q (w 0x5644d6841f0af2 0x21c2096c4d7086a 0x7240e98c6b035a 0x23fc0968831033e) (w 0x21c2096c92f1266 0x17d432741878fc2 0x3ac475812d0333 0xa400380a90176))) (q (q (w 0xe7c16d8186825b 0x2c40bc8561100e 0x3ac47585d3025a 0xa400380a90176) (w 0x2c6014800711aa 0x15422883f91075 0x10ac331813d0d86 0x38435387a70842)) (q (w 0x1f7c3ea817701da 0x20c40ec862f188e 0x22f450688530202 0x24c42c285b90162) (w 0x135c2e980eb11d6 0x2ec12980a911fe 0x2c60148007125e 0x24da05dc1ff060d))))) (q (q (q (q (w 0x31401480070162 0xa600380290152 0x92054c3a91899 0x92058c28305f2) (w 0x113a012c0cb0566 0xb6c58740c58102 0x2c605580b081c3 0x5da075c5d3073d)) (q (w 0x1d0c36a40ed884a 0x17e02f83128203 0x4b647885b911dd 0x5e646185bf1175) (w 0x11320c3c3cb1135 0x5da0cfc4570092 0x3bc62341ad920a 0x7060e5813c837f))) (q (q (w 0x3e664280f91955 0xd040eac239196d 0x81e18880e301e6 0x1a7409783810e9d) (w 0x28c414a412f8efa 0x2b72119c6a50ee2 0x2682141c0fd17d6 0x1c4a142898a6e)) (q (w 0xa43aa892c852b 0xace29b857909ae 0x24ec49e8c371681 0xffc32785e5174a) (w 0x2e9448f893b0b8a 0xa5414480070a6e 0xb3e014892c8513 0x11d2144c2890565)))) (q (q (q (w 0x106440782f1014e 0x24ec02a8065114a 0x1d345a08443196a 0x18bc3ea87dd0f4e) (w 0x12ec1fc893d0b7e 0x66c2f2857f09ee 0xb41ab8195032e 0x20cc329864f0a42)) (q (w 0xb3c0148505123e 0xb614485371426 0x29e27b8ba51721 0x6562e28ba51275) (w 0x65445c831111ad 0x3bc329891f06ba 0x215441988bf0a0a 0xb41448537125a))) (q (q (w 0x14dc0a641958052 0x2c08780a6829b 0x1414290814d02ea 0x193c1c48029125a) (w 0xa2429b81950ca6 0x141c167400b805a 0x1fea005c2890016 0x2012016c1db03a6)) (q (w 0xb6016886903a2 0x24ea053c3ff1681 0x53645289430b8e 0x6565b4800717d1) (w 0xcf20cbcbf90685 0x14f452c419b89a2 0xb3e1bc882a8567 0x6609e80190271))))))) (q (q (q (q (q (q (w 0xbc6123842b04e9 0x33a10dc21b0b29 0x9b217cc4db060a 0xc1611585a50056) (w 0x9c2066c2010199 0x8bc53c427186ee 0xc1e1ab83a4845f 0x4f4191cca90d3d)) (q (w 0x7ec1c183e4869f 0xcd6324833486cf 0x1e721bac029117d 0x170431743778cbe) (w 0xe262a08a9c8703 0x15f21cfc54509f1 0x3d433743a18a6a 0x1a423943a581ca))) (q (q (w 0xe7e283839e8757 0x319a1d6c02912c1 0x310c41743c389ba 0xf3e31384768797) (w 0x24b21e9c11909e9 0xf5628389af07fe 0x29d2141c3790505 0xc4405043e58482)) (q (w 0x3bc5de89d08143 0xfce2a08c2687e3 0x412200c5050af5 0x10441e9410583c6) (w 0xe7e08a839e83c7 0xa1e9c5450801 0x13ca001c2830c52 0x126c2d144018a8a)))) (q (q (q (w 0x89a017c09b005e 0x173c312409b8bf2 0x105460142278be2 0xb6616c80b68807) (w 0x101618c8ab31891 0x49216bc2d7051d 0x13240cd44078012 0x188c15a82d68337)) (q (w 0xc216bc3550c4a 0x1d3a208c3bb0e9e 0xe0c1f343bb8776 0x107618b81d48833) (w 0x15a220fc0db0b01 0xe0a0f9c1f313ce 0x14c40f2869d05ee 0xd4e535835283cb))) (q (q (w 0x2b1a211c4cf1755 0xb62220c2f70d76 0x135c0bc42d9896e 0x22f429a819a8887) (w 0x232422188bf0002 0x7b405580248337 0xda4271402585ea 0x110e186861886d3)) (q (w 0x11662c0819b0af9 0xcf208cc11915c1 0x3c20344638a82 0x118e29a8462880f) (w 0x57a232c35902bd 0x21520afc355054e 0xa9e45f883301de 0xc943f38a7f11f1))))) (q (q (q (q (w 0x85e10b859e864b 0x30a14ac295126d 0x87a23bc5350a82 0xd0a080c42d0202) (w 0x15043f6421f8b56 0x2a041a1442d8a6a 0xa262ae828888f3 0x23a1a6c38d0699)) (q (w 0x1414357408f8a82 0x108e2e6842288fb 0x40216bc15f05ad 0x265407f403f807e) (w 0x31c16680b681ff 0x142c22a4101819e 0x24ac2df89568903 0x255c2dc894e8907))) (q (q (w 0x234c2df88da892b 0xfe250803e893b 0x127e41f80f71195 0x13fc27e825b007d) (w 0x435087770276 0x25a432384e4807f 0xcfc01f89ed136e 0x3dc188823b0682)) (q (w 0x11cc15484fe807f 0x1ddc35080010b6e 0x2184161839884b7 0xc4411d83408553) (w 0x11ce0ff8bc88733 0x108c324838f0161 0xa0a058c30d07c2 0x146c4e644a58622)))) (q (q (q (w 0x3002253c1ff08e6 0x31541f344ad8a72 0x211c057835d0c8e 0xa3c1318c5d063e) (w 0xb0c18486250be6 0x135c00085b7108a 0x1bec5fb44b58266 0xedc0c7827d0c8a)) (q (w 0x1c7c00b81630982 0x1e5c43c86a90eca 0xa1c1fc878f0f22 0x11442ad83431892) (w 0x108425085ab0b52 0x25b409d84ff00aa 0x72c38786a70d66 0x1dcc3b4876f03ae))) (q (q (w 0x2a540788a9914d2 0x16dc2e084b50a5e 0x197c26b84350002 0x21dc1e080b0802f) (w 0x7240eb81cb1026 0x14bc46180b194d2 0x254442c8095007e 0x135c21a84ad002e)) (q (w 0x157403d850f0b12 0x104c01741638266 0x114406782290be6 0x20c45a84210c4a) (w 0x201416784ff0616 0x7240eb867b12da 0x3c453487730ed2 0x16dc425852f152a)))))) (q (q (q (q (q (w 0xfe42d2402f8002 0x26dc45a84e70452 0x4e432386a1015e 0x170444d85b714d2) (w 0x6020c7c65f0002 0x37c07b88b50452 0x14e42bf81c9031e 0x226c161802f02fe)) (q (w 0x197c0b188f10b82 0xbe2ae84d70002 0x226c12f84a51169 0x20a447882ed0b82) (w 0xa3c62e882482c7 0x18942f285f30006 0x170441182c30612 0x11cc2568837103a))) (q (q (w 0x6062ae84d70b6e 0xbc0c0865f02c5 0xbe2ae84350002 0x10841fc85230b65) (w 0x142c02281590af2 0x64190425f89ae 0x7c47c8a7107a2 0x31241d483111196)) (q (w 0x16ac21583430682 0x1a9c4b68c2509fe 0x22c43b987690e1e 0xaa4604401f8b82) (w 0x20fc06f80f1093e 0x232c11485a484fb 0x298a154c3410622 0x15fc0e482a90b56)))) (q (q (q (w 0x1394273852307f2 0x20fc00f827d0476 0x255c2e088b104be 0x16dc003802f12ba) (w 0x143c2c484d70002 0x15aa00fc55d00f6 0x1a840b989b71612 0x1f403a813b0f46)) (q (w 0x924228828f00aa 0x22ca017c2c309ae 0x189415e85e50006 0x12b418481c91092) (w 0x197c35388cd0272 0x42db84e70ee6 0x1c471855d09ae 0x12b454a884880fb))) (q (q (w 0x197c3bb88cd136e 0x1c47184d709fe 0x1f41fc802e82e7 0x197c46684ad0292) (w 0x135c2db81730842 0x226400388e30aba 0x7c00088db0b82 0x60455e402f8266)) (q (w 0x400f88e3005e 0x170444d401f800e 0x1034366402f91e2 0x1140ac825f1742) (w 0xea410f8a6280fb 0xc2c32e80eb005a 0x201c30185610612 0xf344c241498b6e))))) (q (q (q (q (w 0xc2446588f9015e 0x77413f84230452 0x20fc13e823b0292 0x170445888e300fa) (w 0x1c4ae891912ae 0x1f600f85890002 0x197c33d8a531169 0x2af41e284ff0efe)) (q (w 0xc2413384510842 0x83420680010b6e 0x304a0a4c27f0452 0x191c3324159900e) (w 0xcf405780f704b6 0x2c0c14783f518ba 0x1dc009800d0022 0x108c00f82c3100e))) (q (q (w 0x42db86250be6 0x56403e865f09ae 0x7c00085b70846 0x37c60488b480ef) (w 0xb5c016818f12ee 0x158432e80eb0752 0x2c0c46688f10c06 0x42db865f1052)) (q (w 0x5241858309003e 0xb603b84d700fa 0x1de07b8721112d 0x2d8429185551801) (w 0x1ffc43181d114d2 0xbdc181830d0602 0xc4444b838f07ce 0x8ec1a183410752)))) (q (q (q (w 0x22ac26b85ab00ee 0x74403640eb83f6 0x1ce443180370d0a 0x114420485651742) (w 0x14ac1fc801d1802 0x139427380550a46 0x42db8a630276 0x1f42c484d7086a)) (q (w 0x1ddc4db877f0d4e 0x17c42cf401d89fe 0xde2b080c3081a 0x7ec07580770039) (w 0x197c44d8001002e 0x5e03e85891152 0x11e406183a917f9 0x30d401b824718d2))) (q (q (w 0x211401080e503f6 0x26dc54a84e309ca 0x42db84ff0eee 0x22ac32f889b003e) (w 0x117c21a85891152 0x1f400b852508b6 0x31a40f080c2803b 0x30940e2855510c6)) (q (w 0x7ec61a876912da 0x208c45582e301ea 0x30a010c45b08be 0x4ec0f080550b32) (w 0x1dcc2ab86a710c6 0x101401084e51532 0x10842d585a90856 0x5c2928631003a)))))))) (q (q (q (q (q (q (w 0x208c454865f1136 0x42db802d1132 0x7c2c484d7086a 0x1c8200bc07b00fa) (w 0x14bc058401d83f6 0x7441b8859012a 0xfc461865f005e 0x17044a8883711b6)) (q (w 0x403d801704a6 0x1f42c484d7086a 0x11cc0b188cc802f 0xe5a00ec133086a) (w 0x30a010c40d0be2 0x12bc581402d8ac2 0x8401680bb008a 0x16dc2e0865f003a))) (q (q (w 0x1f400f84d70002 0x1f200ec0170a16 0x1584121402d8cbe 0xb447884730042) (w 0x7c00b850b003a 0x5e26b80010b6e 0x42db8007111d 0x6141f3401d802e)) (q (w 0x19244ec401f83f6 0x7c42c80031186 0x12542fc860504c6 0x18942f281b1000e) (w 0x16dc00b803b0612 0x47200fc4d70002 0x21dc2568859012a 0x10cc15a8ad70aba)))) (q (q (q (w 0x125400e801f0486 0x189405d80fb000e 0xec18484d70b6e 0x21d200ec0170002) (w 0xc06083470222 0x1c24a852f01e2 0x18942f280bb01f6 0x16dc00b803b0612)) (q (w 0x400e85b909ae 0x8ec1c5833e803f 0xdf44608311015e 0x215c0fd8257185a) (w 0x16e44a48907003e 0x2ec18480fb003a 0x5c000803b14da 0x7e1fc827a803b))) (q (q (w 0x125400e865f0259 0x5e00b80070002 0x9ca00eca0f0d15 0x1894268841b0056) (w 0xbfc2f98249044a 0x862db8b010326 0x89c184865f11e1 0xb64ab824309a2)) (q (w 0x89c184865f11d1 0x16fc495829f09a2 0xb400b80070002 0x1c0008b010326) (w 0xb62b0855d002e 0x307a017c4c90971 0x186c31185f104ca 0x54c18f89b4806f))))) (q (q (q (q (w 0x14e4106822908b2 0x15ac2d285750aee 0xdc26880110836 0x14c0258359005e) (w 0xa3c0048047009e 0x137c11b82d104a2 0xc9201bc65d0752 0x1c29c803f9432)) (q (w 0xf1441f40458622 0x3dc0d4804b83ea 0xe8c0ba8a1b01be 0x5e4022856b06b2) (w 0x2642d2820d0452 0x134426e80110836 0x2c042db80070992 0x98c1d4849d0326))) (q (q (w 0x84016865d06f6 0x3c26f8001002e 0x1142b5400f8012 0x1b610289d0809f) (w 0x37c07b804b0341 0x137c291855300da 0x14340fa803e8097 0x4402589130afe)) (q (w 0x8a40bc8311009e 0x106c04c85a5041a 0xb5c2f8830b08ca 0x24007861b0c46) (w 0x64c58085b7000e 0x197413183a9093a 0x400b8021005a 0x16fc14f400f89be)))) (q (q (q (w 0xc2c059404b8486 0x132425c862305aa 0xc44003803e809f 0xfc022824a807f) (w 0x8a4115817908ea 0x12740c98b01041a 0xfe00080170096 0xc4427188090ee5)) (q (w 0xce42b581790a46 0x106c182815f08ca 0xfc2d2803307f2 0x10c4427804f0096) (w 0x98c1bd8037001e 0x2c042db865d0752 0x84016849d0326 0x3e000801709be))) (q (q (w 0xde42885bf10b1 0x1f9c32f89e310f9 0x23e201fc0fd000e 0x401b803f0506) (w 0x143201fc311000e 0x15fc2bc803f03fe 0x137c28e817102da 0x3f401b4045802e)) (q (w 0x15ac291853900da 0x106c2cf860b008a 0x834114822b02f2 0x12740c98b010b6e) (w 0x180c0258605051e 0xb426f8021001e 0x2e4a010c001002e 0x106c015860d0012)))))) (q (q (q (q (w 0x16dc01085a50b42 0x426f81931602 0x260078605002e 0x7d40f5803f02f1) (w 0x15e42868147105a 0x89c184849d0afe 0x2c04004819309a2 0x5c00084df005a)) (q (w 0x5e407e806c801f 0xdc2d1820d0452 0x3c29185490922 0x64c24e80090be2) (w 0x5c00085b71602 0x3e14985948013 0x23dc475800911d9 0xae595825c8043))) (q (q (w 0xa7a016c3791311 0x13ca01fc4cb09a6 0xb0414e4045821a 0x26141a084fd0942) (w 0xc444b9896d09fe 0x2dcc0e287528097 0x1c3450086a51462 0x244a2404f8e12)) (q (w 0x141c03bc93900db 0x2562af83a080fb 0x1b9204cc5450af9 0x76c36f40af8116) (w 0xb7455440b180c6 0x2ee2a2843c8167 0x1f4c38787ad12e1 0x37c5f340eb8fbe)))) (q (q (w 0x258400489390a0a 0x261c3cf410d928a 0x2f0a088c40f170e 0x1fa449c41478a6a) (w 0x26120a4c9610012 0x25cc08888cb1972 0x4ec5fa8ba10d3e 0x52402a84490092)) (w 0x103c0868147047a 0x258400489390a0a 0x10d928a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,563009332753899549),(2,792353564936710433623025090592),(3,16979255381),(4,8120885333),(5,1139532766213251156),(6,119860593524869),(7,107598382910851810972803117),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,110509039476821),(12,153933775577093),(14,9298230997419579539653),(15,8560226109437931724809),(16,14228652096),(18,515044718680813029445344657553),(20,2072663),(21,6288279869069375453580677416796196),(22,11363757328498918924313),(23,1071978770998018190),(24,106114684666013),(25,8560320691077555454101),(26,732891939054826197901231071257),(27,900805695502098460),(28,3837386685926659776553),(29,125355600846953),(30,487301963811353665401371977905545115148292),(31,981899631154831432),(32,15680047735518695325703),(34,990910679572783251),(37,8376897636800509402816334543626284),(39,3467936037169292050687899400701112638022869017),(45,540479788939649065),(46,1004415980292964404),(47,17614360255194815450199046304487841801),(48,463918595274367017),(53,16980345005),(54,138546787590229),(55,10921269719486788083750),(59,138552693194873),(61,67),(62,1135026413377650809),(71,122060086550729),(73,62871706577752443885592712),(74,986407079945437343),(75,16980082845),(76,999917878827548829),(77,1044947826982125741),(80,22064925588528413144195092),(81,122060555935889),(82,13826056359),(83,107598382910852910686052425),(84,7449862207),(86,62871780364728738858016904),(87,1052281676603528315020660416529),(88,31434469602905265436565521),(89,70125667467947571426885768),(90,131401304367238),(93,972894630990553221),(94,10404391531424638009371),(95,1261043631872221204),(96,1026919679208005684),(97,981897982156013608),(98,65289669010057028514816145),(102,7674714826158011170952),(104,28412155085388391460806675),(105,88520953937948),(106,139101979713705),(107,972865490711109768),(109,14027448510),(112,869298092913451057),(116,65976536735815),(117,13909313462567795351590),(118,207264854761545),(124,51177428023221085351112044226535464966),(125,1026904286045216792),(127,1139498674708611096),(128,515045321926098099812703469702),(129,207993875794555023565875363844),(130,8191345248066774179987),(132,36573843430016363559985183),(133,954875284611965063),(134,76170776149840331811512345),(139,13893116079),(140,972894627769163909),(142,4612068841440090988564),(143,999917878492274841),(145,117110136447109),(147,954862087519248519),(150,1026926276277772352),(151,106115020095647),(152,860254056261017653),(155,3394583733124747919368),(159,51509734915701146394773334972493348868),(162,4464580457243334615060),(163,125908779966665),(165,119860794851448),(166,125355600715862),(172,70125741236909466212040728),(173,2150128559605231334346751075393563),(174,27808430103891370167140360),(175,12819341489),(176,9297875169613139968124),(179,120960239009951),(181,118761215746193),(183,3210116313280252477465),(187,25300754502),(188,900818889641631796),(189,4624936624419614004798504805015688),(190,1004404982089474194),(193,109959283810405),(194,8560316177031829520541),(195,756693252379574302),(196,3984960646211910934569),(197,139102986346670),(198,108202919607636518030991401),(201,125357748330601),(202,1139530566720929996),(203,544992733677674534),(204,16980345037),(205,121510062096436),(206,8818485025670910410912),(207,8560262142083443753095),(209,549711874229559411913618800788),(210,7969952816526467080339),(214,1697967022761762868),(216,130855374028969),(222,139102986346655),(223,4464580469338163879961),(224,1261024940040331272),(227,7563957791726800871560),(234,2150098843603716459575852614696964),(238,1135026966690889852),(239,8560262138234817093768),(240,13893116063),(241,972894630990520453),(242,12953313437),(244,121509860581496),(249,106114684526745),(259,51509734935509093791522633484526100501),(260,14899601567),(261,122060287451281),(267,8707908163813171175630),(269,107598382910851810972770309),(270,10773132750418941878276),(272,990908476925649048),(279,1044961021927006341),(281,1062184593451192378466970574868),(282,3204982236372320578935670207389721),(285,770030744659466993303550107668),(286,1135026966892191868),(287,1261048032200433681),(289,119860593524838),(294,567642167764628043597491691458048284762148),(298,118761148981408),(305,12953575596),(312,11363757328498919055401),(314,3837386685926659776550),(315,1071986469055627433),(316,8191345270606963212304),(319,125907840344228),(320,7416311777694326096007),(321,562996686222671901),(323,1860055372157902903),(324,16980336856),(325,4464580495730469937225),(326,15973703870),(327,12483674284),(330,16980279416),(332,1860040526133649446),(333,4575283464424686755886),(335,981897982156275784),(336,11363433064927097757716),(337,130870204740245898366582796),(338,1071984268623061157),(339,810733705034907669),(341,106115691421877),(343,13826056326),(345,120410818732189),(350,106115020169376),(351,13208337187768912715823),(353,125907571695785),(354,125907571703983),(356,11879637126),(359,11363757329598631878681),(364,131402243891334),(366,972891882077593760),(367,1396151622304178207),(368,3210048756537197215775),(376,468430991934283783),(380,7416370328337436999816),(382,1860052620962881577),(384,815247201609703581),(387,9298023808193461977243),(393,262474421489161483201370275844),(394,4464580469338096771097),(397,122060556329120),(401,154488296628297),(404,2213857015963857395732),(405,544992183452082217),(407,47152571545440427142537241),(408,752181411314696312),(410,106115020210324),(413,120960775872669),(418,122603667521623),(420,27717787735),(421,4464607518978239553574),(422,106115020202153),(423,3800421132486070968328),(424,702645112807268373),(425,3394583755665810071572),(429,106113676853272),(431,16980123829),(433,900799098364567561),(435,106115624190109),(436,841869352086347102472591081557),(439,169876224376840),(442,16980017204),(443,7084207323526202368121),(445,12819202207),(447,267426484357436302620157837320),(448,206716307038249),(449,106115557081245),(450,9335115465172194959549),(452,972894631259349152),(453,869291495843684413),(458,1044948926493753519),(460,17614299400537759427558761825027956756),(461,16980025517),(462,14966947960),(463,117111142981785),(466,14942245541958624911366),(469,10330559527381406916633),(470,8322482263),(472,716156463525953656),(476,139102718173332),(477,12953575601),(478,105565935476894),(481,120960776151185),(483,8744747601617900642452),(485,13872852346926061133848),(487,37178453918299661143810121),(489,8191313749810370314397),(490,977365238557622341),(492,1396172513494884393),(496,869299194304913553),(498,1396172513025105961),(502,80273342496835),(503,1044953874296258756),(504,2029380558681591226393),(505,118761551667360),(506,108311694327940),(507,109411205955716),(512,118761551274132),(513,1031443076219510932),(514,549493034300260371),(515,810733705035423879),(520,106115691298973),(524,7121298993149788815517),(526,2150098842696874520912291057254404),(527,999917878425141408),(529,125907840344240),(534,121510330744952),(537,1135037413527748780),(539,5111741693215412390535942986989688),(540,309516445693139239664316129348),(541,3394583731475480477713),(544,139103590424753),(545,869299194304897169),(558,122610378842232),(560,972891879460020344),(561,995412629463138356),(564,112709740839044),(566,13208337187768711503919),(567,113809252466820),(570,120406322233476),(571,995412629463040040),(572,391851654649405478),(574,14295867593),(575,1062963875161702575),(576,8560226109437932413064),(577,1135017065582633065),(578,3136239256746529644569),(579,1044961021121699973),(580,130567973429475023482552332),(586,1135032458745421929),(590,109959283810358),(593,3394583751266958254100),(595,120410013704345),(596,8560262138234817020038),(597,120960776265888),(598,999919527759716509),(606,106114214764697),(607,3800484193329906098249),(611,71939277553794800009076881),(624,122060555919505),(628,250091696365714678103039680517),(640,3468379737511575330854),(649,9297920205609078169724),(650,11474338740137988890665),(652,15385134048311526514714),(662,463926290647785513),(691,8560320691077555593380),(693,14765744282),(709,648584321401364505),(712,106114684592287),(729,414379000178720836),(748,3468379734762796261407),(749,2535563671855448907461402672087084),(751,8191196629828961018006),(765,9298230997419579277484),(777,120960977666208),(804,106115557138606),(812,4464580475935166504980),(820,1787965337157812228),(822,1860014135639703571),(825,229254349103172),(826,3481897),(828,3514653),(829,3547445),(831,1751958533056086060),(832,178283314408939000453610389508),(837,9298230997419579539660),(842,126034501461787381667758092),(850,3514649),(851,3547417),(853,3318043),(856,9297848145814540156980),(859,3514655),(861,139101174472878),(869,869299193835159697),(870,14966947975),(878,2109531549725444853037173026586632),(879,31433842382079912250122248),(881,3547433),(884,1783483730447679532),(886,1819512527466643500),(887,4095654608808867905580),(891,68916815471344631649206420),(899,62870636653085369849487502),(903,3547447),(912,12953493664),(918,3547457),(930,869299743590973588),(931,120960574726297),(933,3481929),(954,12148121748),(956,10604437637),(961,139102986428590),(966,80273342496875),(970,1026900988382969956),(972,900800198816596040),(973,954843394345042004),(974,864771401797632064),(975,1134987379439861884),(976,80273342496854),(977,80273342496822),(979,3416421),(980,3481957),(982,3383655),(984,3481959),(993,80273342496870),(994,684627416702812184),(997,227057339220018),(998,657604719426961424),(1003,3449209),(1004,792721505079361672),(1008,2398324456702026702877),(1011,1134992872366907445),(1013,3121473),(1014,119860593524856),(1016,1396151622304153631),(1022,33551602609416438540681262),(1027,127557242003632),(1034,981897982156251301),(1046,125906229469332),(1057,1031441426146336915),(1078,711649014467035166),(1087,117111478821021),(1090,1860015785242763283),(1093,544994935452770340),(1095,138554036224207),(1096,13490184345),(1097,20737630312),(1098,6936790989775047549029),(1116,4464580473187864035348),(1127,128108407095337),(1128,4464580486932766040093),(1139,972888033719558280),(1149,127557309161648),(1156,122407650373614628820762655),(1158,107598235323386772274618404),(1161,14765719759),(1163,80273342496888),(1178,14765252753),(1189,22953058391),(1201,1540287703718486089),(1203,3468379737510031597576),(1204,11363577188362450542617),(1205,13208332683068834390054),(1206,3383639),(1209,3383607),(1210,2287643984012358393864),(1214,66527433515078),(1215,18858303558),(1216,18858360919),(1218,170428463505461),(1219,972894630990749829),(1225,119307280253000),(1229,88518739623966),(1230,206716307021865),(1233,139102986444981),(1234,13208364209366676987945),(1238,119307279958088),(1243,3416405),(1244,11400380605617169367072),(1248,279256165937225748),(1250,8117540287063462060180),(1254,120959769247897),(1258,262470492037476332793191841836),(1259,117110606307475),(1260,106115624304809),(1265,2398346975800010727444),(1270,3416373),(1272,2793781),(1277,88520954396736),(1278,11363757329598631878676),(1283,16980287676),(1284,118761215746201),(1291,106115624149152),(1295,8560262144832491298952),(1299,1387141674270367780),(1304,3514711),(1307,103366241001619),(1311,130857454665901),(1315,1531279404817883209),(1316,810733700538114069),(1329,391851652635893780),(1332,414377897109954580),(1334,125352446599209),(1335,153941627371545),(1336,1396151622304055327),(1338,170427993727014),(1339,812155164550267817068918784008),(1345,9298023809293577584788),(1347,905298849701363728),(1356,423388948346871828),(1362,122060287893664),(1364,1044953874296242312),(1369,170982246203442),(1371,16980476117),(1375,13134969046789176180772),(1376,103366240837765),(1377,117110136406169),(1378,109959283810345),(1379,16980418748),(1380,103366241058837),(1381,972894630655205529),(1382,130857253281968),(1383,65974388989991),(1384,99135754491495030840434705),(1385,106115691282486),(1391,1135011022027219100),(1397,14942159953224739758086),(1399,869283242392649744),(1402,106115690315806),(1407,990910679572979869),(1408,109962438058089),(1409,981897982156210240),(1410,1950115267191676969),(1411,1396146124410396679),(1418,16980082861),(1419,139101174489276),(1420,869298093987979421),(1425,8449581677641186459844),(1431,10330559509787811454981),(1432,3088741),(1433,188023401275465),(1436,18858582120),(1437,544992731664162824),(1440,13134568226422474448964),(1441,139104060186805),(1448,999920077783695512),(1449,1139536062668251304),(1453,3088713),(1456,423386195876323348),(1460,119860593524822),(1461,13208332683068297371689),(1462,8412688192242478907524),(1463,1261043631872221192),(1465,119996218156275477900427289),(1468,31133566489232894025154598),(1470,19647073881740212246355976),(1471,959372833770766469),(1474,106115489857681),(1475,972894630655205523),(1477,16980287693),(1478,107599010100150317097787465),(1479,1031423831812808851),(1482,421967749342159459622661963987299036446724),(1483,1044961021121634473),(1488,14966907014),(1490,16980418780),(1492,120959769223321),(1496,122060556378313),(1498,1026920232118288516),(1499,127558718234797),(1504,1031445275444158665),(1505,125908847075529),(1506,27716673606),(1507,129757942980784),(1508,122059280875673),(1511,118761551667348),(1512,1261024939771830280),(1513,1261030437732687889),(1514,119688268305299409180672066),(1516,1387141674270367764),(1517,2213848007115335213076),(1520,999920078052401305),(1522,1261037034802487321),(1523,1031443076219478164),(1524,981901280825409620),(1526,14899724463),(1530,8818588621107931717828),(1533,66527433572439),(1536,999920077515530397),(1542,122060555944081),(1545,981897982155882520),(1546,15973466271),(1547,959366236768223379),(1550,1695934),(1553,972883632652992660),(1554,27716730967),(1556,11363577191111095369757),(1563,23958855784),(1565,139102986444957),(1567,1026913079789002789),(1571,544992731664162836),(1575,544992735691186196),(1581,106115624206489),(1582,1031430430090764457),(1583,10330307299411780313096),(1584,544991086557978665),(1585,959372833770864776),(1586,117110606307481),(1588,122059549311133),(1589,120960172236960),(1591,2150158272886700134584118252052486),(1593,51177306242105847302383458256748167174),(1597,124833028351989302738477094),(1600,1396220898046287896),(1603,7822122094977765023765),(1607,864795044384989340),(1611,1396220894757969961),(1613,544992733677674549),(1614,999916229224562845),(1617,13134550210374361653293),(1620,227056064061513),(1622,1531279404348022804),(1623,28317776302989068642130713966038496449290116964356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755598 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1084086849512f9 0x13ca086c94512c2 0x15ec0e48c4701be 0x24e428285350aba) (w 0x135c4b084950012 0xa6416386ec8223 0x9044d282110686 0x239c1fc88b10b2e)) (q (w 0x2cec5758055089e 0x15140e48861188e 0x24644ae8bb10b02 0x161400489390a0a) (w 0x1f7c38782f1129e 0x1f4c3d687d50f4e 0x135c4b084950c5e 0x7425981dc8293))) (q (q (w 0x22c42e9844d0816 0x4440a4855518c2 0x24e4282894f09ae 0x2c8a088c9610012) (w 0x4442078147047a 0x2449c8505021a 0x1ac2086c94512c2 0x1b603e815500da)) (q (w 0x165415d83fd0535 0x24ac4a783d70b2e 0x239c416835d041a 0xc5c49c8c651586) (w 0xcfc1a180010c56 0x238c02883af128a 0x1f7c387872d0f3e 0x44603e87d50f4e)))) (q (q (q (w 0x2b0c5c3820d157d 0x1fc4000862b1272 0x2e3c471894f128a 0x7ac0a0887d0222) (w 0x1f7c387806d0392 0x1f446587d50f4e 0x144c0d280768003 0x552036c07d010a)) (q (w 0xbe203bc07d03d6 0x244b041118122 0x52612083988283 0x1b424a80010c5d) (w 0x258418e88f9105a 0x1b463140018ef2 0x4091816080db 0x25840a0893900da))) (q (q (w 0x275c3ba83068003 0x1f40a8406d81ba 0x44b0806d0a26 0x308a036c1411272) (w 0x2584000806d00fa 0x1b624c80ca8003 0x1d1a03ec11902c1 0x45da40dd8a6a)) (q (w 0x13e44a284170802 0x141c08d85410806 0x48e165830e8233 0x1884311859b0865) (w 0x19741de84f50246 0x141c2b086030416 0x4640ee811b0992 0x53a091c1ab01ba))))) (q (q (q (q (w 0x46c0f5807700fa 0x107a03bc9610a0e 0x158409181ff0e8a 0x4640ee85070236) (w 0x1de03b887d01ba 0x151403b80011289 0x2512000c11b0e8e 0x403bc9390282)) (q (w 0x1f62e6817a8003 0x46615b849b0865 0x1a2a091c65f1191 0xe9437641518962) (w 0xdd409188ca82a7 0x22f400488be8247 0x11e023825082c3 0x173c112826b04e6))) (q (q (w 0x48c45a416385fe 0x5e45e180c08247 0x244c02e40c19192 0x6b42828bb108fa) (w 0x17646480c10c5e 0x1c3c0d88c97112d 0x16dc31787df035a 0x19741318303147e)) (q (w 0x66c23186030ac2 0x48c45f88c300ba 0x23240b088b31192 0x1940e88b3a80bb) (w 0x15940f383d28183 0x1c3c371802a8247 0x7845b4402b8472 0x158455241618a82)))) (q (q (q (w 0x24ec2f2818882db 0x19420b8cba50c9e 0x9540ca4173870a 0xa245b441758512) (w 0x14142c184ab091e 0xcfa0bcc543156e 0x3f45ec417b8752 0x2da20c0c85506ba)) (q (w 0x151c30d818f8c06 0x2e942f784d70a6e 0x16e42df893b123e 0x3c4272419b8b6e) (w 0x21540ba850b1066 0x24b4291854b0a8e 0x6640ca417582f2 0x5d4635857f0aba))) (q (q (w 0x135c31787d5136e 0x2da20bac19b02f2 0x158418d41798332 0x29c2f2864e832b) (w 0x6540bc855d0016 0x1f543d38175123e 0x2e0cd893b0c5e 0x1974310815f0ca1)) (q (w 0x158430184c90bca 0x151c4968b69014e 0x1e9c00585430a6e 0x66c49d862f0faa) (w 0x1882005c175123e 0x180c264865d02be 0x14dc2a38b690ac2 0x5d65d285ef158e)))))) (q (q (q (q (q (w 0x2e0ba800b1279 0x32ba0bcc72100b9 0x2f64188846d0766 0x235c10c835d130a) (w 0xaf4184805d07ce 0x16e42c28903127e 0xb1c1d986ee8343 0x235c4d283d916d6)) (q (w 0x20cc0d088a50422 0x1eb42c983d50046 0x1f4c387867b0f4e 0x18bc44587df0faa) (w 0x24fc2f285f904c6 0x68649d85b90b0a 0x1f7c46b8b0502f1 0x23b449e88a50702))) (q (q (w 0x69600589450cbe 0xc24310865b142d 0x21cc49e81a1034a 0x13442bf85830aca) (w 0x2c4a2865f11da 0xf9c30781848343 0xb3c0bd88550cba 0x190c523417b8622)) (q (w 0xf542838b41125a 0x26dc3d3817b1066 0x1f7c3ea870f0cf6 0xaf4184805d0c5e) (w 0x197c47688d70afa 0x24f42dc800b128a 0x15fc26b891f1276 0x6840ca8b690aba)))) (q (q (q (w 0x2dac15f87fc82f7 0x1eb41308b8d134a 0x1f543e986e30f4e 0xe0412080670fbe) (w 0x16e448f817b114a 0x235c40784d70b0a 0x1574606857f127a 0x6840ca8b690a1e)) (q (w 0x2c4a28903127e 0x2d6c568417b9276 0x1720c2c8a50702 0xffc0c282bd11a2) (w 0x14e4496893d10aa 0x2da440785c50a6a 0x132424684dd123e 0x20ca0c2c4bb09ae))) (q (q (w 0x158401685810a0e 0x14d42a28b6910aa 0x6c428641a18a82 0x158430184bd0b02) (w 0x6961848b690aa6 0x6920d6c0fd13f9 0x6b442a85490a72 0x1f7c33d81a1125a)) (q (w 0x235c2dc83110c5e 0x61415e893d00ba 0x104432e41a1928a 0x2da42b08603022e) (w 0x313a08bc5490a72 0x148c08b885501fa 0x20cc1f888d6822f 0x21cc2b085810a0e))))) (q (q (q (q (w 0x15140b08b6910aa 0x45c49685410a6a 0x6840a68185187e 0x197c476893b02f6) (w 0x23b40bc800b128a 0x45e00589450cbe 0x180c40383bb0cb9 0x1bc21141618ac2)) (q (w 0xcac02e406f84fe 0x98a0bdc93d0e42 0x229450b83bf02c6 0x2f820b1c8d702f6) (w 0x61629a817b8aba 0x197c4768163022d 0x172005c00b128a 0x1aec58a41178c92))) (q (q (w 0x1f7a0b1c3bf04c6 0xd7c02e862f160a 0x22e20d0c93d0b82 0x2d041fc84f701be) (w 0x16e446b8311186e 0x194c2f2893d06ba 0x2e9449d805d0c9e 0x60432941a59346)) (q (w 0x7164d1805d1876 0x712102c9d91149 0x24b431787df0cf6 0x7142dc893c838b) (w 0x2e9449d81a511ae 0x276425e8180834b 0x25a41ae86508303 0x229409881811066)))) (q (q (q (w 0x18bc3ef867b160a 0x16e44968b4300ba 0x6841024131927a 0x4c42fb864d04c6) (w 0x181413b4131834a 0x2b1c0d086bb114a 0x4c449d85ef0882 0x5cc32689d88263)) (q (w 0x153429d8b6901b6 0x1720c0c1a50262 0x604452818906be 0x5cc2f285ef1276) (w 0x14ec5b4893d01b6 0x36e0d281310a9a 0x2c06d83db162d 0x8b40a640db91ae))) (q (q (w 0xb3c02e8333069a 0x311c09c86a113da 0x215446b826307b6 0xf244fd883303f6) (w 0x2c0e480db128a 0x37c19a82a68263 0xf244fd83bf0262 0x63a098c00b03f6)) (q (w 0x2ec4047865d0a6a 0x13e42058b68829b 0x5342ae856d0ac2 0x16fc060414d8a0a) (w 0x24b40a68173923e 0x7ec42a80df01e2 0x21cc0988201101e 0xf244fd883303e2))))))) (q (q (q (q (q (q (w 0x317402e41318016 0x2e5c16182cf051e 0x1a84452893b13da 0x4e42db85c10b72) (w 0x7ec42a81c9188e 0x80440781730262 0x27ec41981f110e6 0x36c4a2800b0792)) (q (w 0xb94045869481b7 0x1e9c2f48ca30422 0x24f406d88d68263 0x25142a3819881b7) (w 0x53606d88ed0cbe 0x6062ae85370a41 0x14dc32e860d0c9d 0x62660e8b690aba))) (q (q (w 0xc441b589b9064d 0x24ec44a805c831f 0x19442f2893d02ea 0x25140a6818902be) (w 0x66606d88ed0cbe 0x21540cc80fd031d 0x281c496809711ae 0x5340c483a902be)) (q (w 0x251400581c905b6 0x25e06d88ed0cbe 0x2da20a6c17516a5 0x6f460e85370a8e) (w 0x18ba0afc39b06f6 0xd741eb87270fae 0x66c0e4814d0313 0x21cc1d7800b127a)))) (q (q (q (w 0x23b432f894502be 0x624503414d81b6 0x2c49e819b0392 0x36c476865f128a) (w 0x1c943d380a68313 0x17940d883d7123e 0x194c327860506ba 0x63e0ba893b0316)) (q (w 0x180c0d8828b123d 0x666291853716d2 0x3540c4892d031e 0x5d449d81c9029a) (w 0x25c005893d0336 0x25140af8873075e 0x53606d88ed0cbe 0x66c0ba81991275))) (q (q (w 0x23b432f8945127a 0x29a0c4c09701b6 0x6c448f862f1662 0x62c32786050bca) (w 0x66c0ba893b0312 0x251406a8097127a 0x35606d88ed0cbe 0x1b0c33f8317067d)) (q (w 0x164c1498023043a 0x1f5438787a70b2a 0xae431785850fbe 0x150c55b818b0bca) (w 0x24fc12980d5125a 0x24f40cd81751276 0x25140af8873075e 0x53406d88ed0cbe))))) (q (q (q (q (w 0x424452402380ba 0x21cc49e819b0046 0x197c4a2805d02be 0x8e46b80db11da) (w 0x24f40cd88931851 0x36c476865f128a 0x21ca06ac0230622 0x7d40f38833090a)) (q (w 0x36c47680d510aa 0x2da206ac0230016 0xa3c60e83570302 0x281c5c5806b0f06) (w 0x235c06a892d0a86 0x36c476865f128a 0x21cc0b9880e80d7 0x79c0fc81b11066))) (q (q (w 0x5c464788a503ea 0x3544968543140e 0xc74035860511ae 0x251449e80970046) (w 0x2c06d88ed0cbe 0x8e1c8805c8017 0xa4000810d107d 0x1ae014895711c6)) (q (w 0x120c04bc42512f9 0x255c035892b01ab 0x18c59d406b8052 0x426120834a81b7) (w 0x2aa2086c3190839 0x135c16e8ba10092 0x4d60e881348093 0x271204cc1fb0131)))) (q (q (q (w 0x142c08d814d8a82 0x5c6217844c82bf 0x321a0b9c4970865 0x26a0bac05d1492) (w 0x5c419409b8606 0x2442940179062 0x17345e3418190aa 0x2da40048be88313)) (q (w 0x536282814c8317 0x63e49e80091261 0x59a066c30d0199 0x1ac4a2416783e2) (w 0x6000883e80d7 0x66619380e318e5 0x9320cdc4d30b05 0x2ca0d0c21513da))) (q (q (w 0x149402540b389ae 0xd4c34f820f0a56 0x50403d83ab0142 0x10ca025c0f7000e) (w 0xdb45ec41a5856a 0x15642138c6e837b 0x176417089e30aae 0xd0a0e2c31100f6)) (q (w 0x43603d833f021a 0x1c2429583fb0ce5 0x3e20e2c2df038a 0x1c3c33d802b160e) (w 0xae10a831100f6 0x3e65c282ab0d95 0x2f20cdc1f90335 0x4fc27e866d035e)))))) (q (q (q (q (q (w 0x81c35580a10426 0x26144b6807b0dda 0xc444b983410472 0x3bc1b7802c8143) (w 0x4fe0e58328817b 0x5d4429887106f2 0x9c40504175863a 0x154a016c311005a)) (q (w 0x119c2bc858103ea 0x151402240a188e2 0x6be2a18bb0808b 0x1720cdc5490335) (w 0x3e402e4205871e 0x81e078843a81f3 0x24a107c0291149 0x11da049c1f7061a))) (q (q (w 0x7de2c085830ac2 0x2c0431780ed1151 0x87e45088af114a 0x132423b86130185) (w 0x54a113c3f303ee 0x22920a9c245048e 0x8e6451822d8012 0x22bc0ff850b044e)) (q (w 0x14140fb4227843e 0x22ba0fbc4d70472 0x2b2402e422d845a 0x188464d8c470562) (w 0xea413183dd07b6 0x58460e86030b6e 0xea0b0c1c909ae 0x53406f81451786)))) (q (q (q (w 0x11dc5d8855d0186 0x211411688a302c2 0x208c0fb818703f6 0xf2410f8899044e) (w 0x48402e403b915e 0x197c01d889a8187 0xec10788b08077 0x44c02e403b915e)) (q (w 0x486111805c8227 0x1720b0c33300b9 0xe3402e4187866e 0x46e08d805c83ef) (w 0x492107c33900b9 0x41c02e4125863a 0x43e087805c820f 0x17210fc31d074d))) (q (q (w 0x8a402e4223870e 0x8a618e8230844f 0x172116cac100b9 0x2a0c02e42319596) (w 0x8f618e8ade8473 0x172124c98700b9 0xc74093424b982e 0x936180805c824f)) (q (w 0x17212ac56700b9 0x121c02e4257946e 0x976632805c84b7 0x172117c22f00b9) (w 0x2e1c02e412f825e 0x9865db805c84bf 0x172132c31d080d 0x402e40dd81ba))))) (q (q (q (q (w 0x1ae035805c8003 0x1720afc15f00b9 0x2c4a1405d95fe 0x273403e845484e3) (w 0x168a03ec1ff09ae 0x9de2f886250916 0x2702111c223041d 0x45a13dc0fd06f2)) (q (w 0x141c2004025804a 0x157429c84e084fb 0xa2e0f38c688513 0x502007c297001d) (w 0x14d45814141800e 0x60442f42978a82 0x11c42a984aa8303 0x44c0aa429988ce))) (q (q (w 0x4be0f8812e8227 0x115c226807307ed 0x14240f185cd09ae 0xfba039c40f1086) (w 0x2f9a0f1c5cd081e 0x99c0d84027804e 0x9c25882a50452 0x103c25482af088e)) (q (w 0x103c2d281e30b9a 0x9945f340278b9a 0x5c2013c073004e 0x2f020b8c011098a) (w 0xfba013c0270a8a 0x9c12f85cd07ee 0x133c0cf41b1881e 0x103c0d8817182e2)))) (q (q (q (w 0x51c2e6802704b6 0x51e014800a804f 0x61a013c505004d 0xca4470410f821e) (w 0x1b20f1c0ef0363 0x45c01282f50156 0xe742c0402583da 0x45c0ce857e80db)) (q (w 0x67617386808157 0x50429780f10945 0x24a44b1894281e3 0x96e014827083db) (w 0x26120c6c4250319 0x9c417425f8766 0x29a07dc0fb0b7e 0x2446b40a78b76))) (q (q (w 0x3dc5ed426591aa 0xa6e0fe89cc84cf 0x1f0a139c2730075 0x7fc0bc429d8b7e) (w 0xa9e4ec803a854b 0xea154c3090075 0x41c0c34227844e 0x1c6038803a820f)) (q (w 0x188208ac11504f9 0x9bc01d427d8be6 0xaae13183e684df 0x11205dc5050175) (w 0x5f427040458a0a 0x2064004880c82fb 0x136401f42b7901e 0x21ec0e9883c807f)))))))) (q (q (q (q (q (q (q (w 0x217c0ec883c8573 0x6a406c817c83b3 0x15141c98091034e 0x304424880315de) (w 0xa1446981ab062a 0x209c282849d15a6 0x36647082650a0e 0x5ee29a850702f5)) (q (w 0x1e7a062c4db0189 0xea0bec7a10052 0x137406641a78ba6 0x6a62828388819b) (w 0x502049c4d50125 0x814012427b84f6 0x7160e28140804b 0xffc0a085bb0871))) (q (q (w 0xaee17d803a850b 0xea15ec2ff0075 0xbbc01d41218242 0xb062e7803a857f) (w 0xea161c30b0075 0x1fc01d42c785e6 0x20e041803a80ff 0xea042c0850075)) (q (w 0x1d401d407980f2 0x93e127803a80eb 0xea112c2250075 0x9ac01d422b8456) (w 0x9a6134803a84d7 0x8a201dc26d0075 0x94c187422984a6 0x9b632f817c84a7)))) (q (q (q (w 0x245a165c2270b49 0xac411442d18cbe 0xdda16ac5a50b3e 0x3ec41842d7854a) (w 0x2140d3845281f7 0xb8616085a485bb 0xfac1f48355043d 0x1e74154839f03fe)) (q (w 0xfd417082250cbe 0xb72170c17d0c72 0xaa41bb42dd8a12 0x326c3d142e382fa) (w 0x1e740ff83e90752 0x1e642e282e304da 0xb843ca83f705ba 0x9c3cc42dd87ea))) (q (q (w 0xb862e385cb0f2a 0xc9c15082130079 0x13d41bc80df065a 0x1eb41cf8507002a) (w 0x1f7c3e984250cf6 0x9c3cc862f0f86 0x5f41fa878d07da 0xf63d082dd05c2)) (q (w 0x18bc3ef802b0f45 0x1e5416e82e10f1a 0xfd41cf8015007a 0xb2a015c17d05ae) (w 0x11bc0c5403d8582 0xac109c46908ea 0x1514278402b922e 0x159411a42a187ea))))) (q (q (q (q (w 0xac3e285550f42 0x1f3211ac2a1002a 0x75c2df8581007e 0xc4419488b90392) (w 0x14d448b87c30f46 0x5427c80ef06f2 0x5f411a8099024a 0xfe01587c507ea)) (q (w 0x5f401f82d10f39 0x4965ec87a2807f 0x8d61d489850f45 0xf9c16d80350551) (w 0x1f142e2812506ba 0x8d433d86e30056 0x185c2d340358e1e 0xaa418182d50452))) (q (q (w 0x169c30a8166824b 0xd74196820d0b4a 0xd43ca812507ce 0xfd4387867b046a) (w 0x245c136879d03e2 0xd601f85050f32 0x1f7c092c29d0c5d 0x14143cc8917006a)) (q (w 0x4943cc4035807e 0x18841608432824b 0x33c16c80910c46 0x24c15484dd019a) (w 0x74402a80690f9a 0x4e409d80150392 0x4943ef86a717ca 0x9b43ce803510da)))) (q (q (q (w 0x14143cc817d0c72 0xac3e2803f122e 0x37c1fa84f6806b 0xb3c3d14035806a) (w 0x5409287df0cf6 0x141448b80350a8a 0x5f401587c5007e 0xae48b8213002b)) (q (w 0xd63d08009122d 0xfe48b85b90f85 0x18bc3e98ca90f85 0x33648b87a1007e) (w 0x1084092c50507dd 0x69c01a879b07ea 0x18bc0bb80cd0f32 0x33648b87a1007e))) (q (q (w 0x49644782af0249 0x3184054c0a90685 0x1f0c0bbc241134a 0x1f4c3d687df0e1e) (w 0x33448b803f0c5e 0xfe3d087a30f2a 0x1e643d180610f85 0x1e6c01f8027007a)) (q (w 0xfd401587a1006a 0xb0c0fc87d8806b 0xfe0358960807b 0x1ae15e82250075) (w 0x33615e82c7051d 0x5f604281a708a9 0x84e2f884150b45 0x17c415482c10c49)))))) (q (q (q (q (q (w 0x184470422989a2 0x9b62aa8966846b 0x24a44a1823512a9 0x85a14ec505046b) (w 0x11ac23385f10582 0x10c0654217853a 0x258c4694043819e 0x2dfa065c8d711b6)) (q (w 0x150460940cf80f2 0x4a401a429d8a6a 0xb2413741298256 0x8ac13742a184e6) (w 0x17a410c85948457 0x1c3c0548c248433 0x24c408488d48153 0xb2611b8a74858f))) (q (q (w 0x1f4c38787ad02ed 0x9c4471899d0fbe 0x125401384828597 0x188446780cc85a3) (w 0xaf431242d58c36 0x28215ec2c10be6 0x197c01040a18992 0x2a16bc14700ee)) (q (w 0x197c4ab892b01aa 0x16fc04b40d5828e 0x2c06a88e911e2 0x253c165895681ab) (w 0x14d40ee888f034e 0x9c047865f1762 0xb2e0a380d505ae 0x2ea43f389e311c5)))) (q (q (q (w 0x37c32c883f0002 0x21f40ee8541029a 0xb2c2b285610aba 0xb5c06a865f05a2) (w 0x5dc4664001828e 0x1f7c3e9870f0f5a 0x23c4477800b0702 0x2ec414b888f034e)) (q (w 0x35416b80270002 0xb341294177828e 0x14140b8812483bb 0x19140d04125804e) (w 0x8541c0888b0faa 0x4b447888f90a0a 0x69c14b802711de 0x4581840b024a))) (q (q (w 0xb5c0bb855d0ac2 0x212a092c14701aa 0x57c0618829028a 0x2c0c0a680df024a) (w 0x15942b0855d10d2 0x9c000812d02ee 0x3e2000c2d701aa 0x7fc1f540d58402)) (q (w 0x4c008802a81f3 0x7ec6344125801a 0x2c04b818e825b 0x25c2df818e812f) (w 0x2474004800a812f 0xb3c42c4097812e 0x233a0a2c957106e 0x1324301862304fa))))) (q (q (q (q (w 0x5ec0b6812482e3 0x141c15281ff07e6 0x234c65488da82ef 0x5ee005862f0fa6) (w 0x10620d0cca9105d 0xb3c428821583f6 0x51c0d080ed1256 0x19ec3e980010552)) (q (w 0x4942ae8bed0fbe 0x8540a241a1983a 0x4942ae8bed0342 0x307400082a9028e) (w 0x21420d0c7df0cf6 0x1094495882f059e 0x40a3812d178a 0x25b43ef867b1296))) (q (q (w 0xfa2129c62f0fa6 0x684129814503f6 0x18bc3ef867b02f6 0x25c0bb800b0552) (w 0x9e20d0c1470002 0x3bc19481c903ae 0x94e1bc80fb0b7e 0x1940e48c0d1025)) (q (w 0x20dc07780bd0652 0xdc1bc82531246 0x14d42ae8bed042a 0x12741148311024a) (w 0x30740d082d10326 0x25c0bb82a909be 0x212201bc1470002 0x36418a85550132)))) (q (q (q (w 0x32044c28af50196 0x1f7c3e9870f12da 0x41d480970c5e 0x242404f86ec8133) (w 0x74424481b50366 0x202c1b286450c8e 0x16fc0cc892510de 0x1945e8409f81f6)) (q (w 0x248c41b88771026 0x15c05c809e8197 0x202c0e8813d0366 0x32c07d85bf10de) (w 0x1adc29a856b02ae 0x4941fc89ed0d4a 0x168c384870d0e1e 0x261425d84c909ba))) (q (q (w 0x8a411282bd0be6 0xb440c981830622 0xa4404c85b7093a 0xdc1d482630782) (w 0x25c0bb84df00f6 0xde00581470002 0x304c310849309e1 0x2fb42ae85730ae2)) (q (w 0x307414e81170c0a 0x15c45e7829e80af 0x45c0768bed0aba 0x1f7c06f86a70196) (w 0x72460e862f188e 0x27e00081f10402 0x9ac139824f010d 0x64c113822f022e))))))) (q (q (q (q (q (q (w 0x80402b809f0b6e 0x5dc15483e307d2 0x401b800b012e 0x7dc0908160810f) (w 0x401b808704c6 0xfcc0c28124806f 0x5ea043c50703fe 0x20ba04fc037158a)) (q (w 0x21da05cc837031a 0x51401682b30766 0x26144ab89511246 0x19742ff80b90656) (w 0x19ec38781470aba 0x18bc3e987ad0fbe 0x2b140008c1d010e 0x21dc12f802c8173))) (q (q (w 0x255c4a88923106e 0x1504268816707ca 0x19ec04f80b9024a 0x18bc3ef87d30e1e) (w 0x40a38c1d010e 0xdc562800b012e 0xc0c0b88086805b 0x401682630132)) (q (w 0xb601b8ac5012e 0xf2c120842501d5 0x21e5628837105e 0x42414f85ff0519) (w 0x2aa04ccc1d00c2 0x2cec5f6865d0392 0x90c03485350aba 0x307456280991246)))) (q (q (q (w 0x26600082a5010e 0x4242ff83450cb9 0x216410283e68157 0x204c0e481cb061a) (w 0x21dc03480c11676 0x13440b380ab1246 0x27c04380990a82 0xa9401b8ac5012e)) (q (w 0x2660058001005a 0x15fa055c241032d 0x90a05cc5350aba 0x2e42aa8859025a) (w 0x80426e8bfb0382 0x248c43b80cb00d2 0x27c0438b390156 0x98c1e0830302e2))) (q (q (w 0xb415280990752 0x25c0058037158a 0x3401a402d8002 0x1324006c0130022) (w 0x4e283811e8023 0x1544b982c90075 0xc4416780bd0dfe 0x142c024817c806f)) (q (w 0x20c426b8bc9034e 0x126016800b0012 0x5436684d70025 0x404280cf01ae) (w 0x4e01681a90a0a 0x69c15480b902b1 0x1240d4801309ae 0x24ba009c02d0002))))) (q (q (q (q (w 0x1c2c28a867500de 0x62c12085c114ea 0x2f242538561031e 0x2400082651062) (w 0x4e009802d0016 0x2e42c085610019 0x5628281a909ae 0x62a009c02d0026)) (q (w 0xaac32d809b095a 0x201c0008383042a 0xb426b86230c0a 0x5d42c880368093) (w 0xaa413280490302 0x40a38939034e 0xb400580130012 0x63c19582648027))) (q (q (w 0xb400a8013006f 0x235400188488027 0x240ba400391c6 0xc0058077002e) (w 0x69c1548bc70bca 0x7c40fd802d028e 0xe000801303fe 0x3429a855d1761)) (q (w 0x201c3118bf50816 0x141426b81a70552 0xe01680010006 0xcbc4334017806e) (w 0x14b441a4037904e 0x6fc42c4049906e 0x29b401b80490656 0xb40018017004e)))) (q (q (q (w 0x7fc0f881fb0392 0xf8a001c0010026 0x188c30281170cae 0xb426b81a70552) (w 0x1f4a009c0010006 0xb1c00bc7df0152 0x24c412085c10702 0x4c00582650012)) (q (w 0x209c06d8802806f 0x7240098003054a 0xd2a024c0010402 0x904005862f002e) (w 0xb401b80150092 0x14a428c40178026 0x140c21489d502b6 0xed41d9862908f6))) (q (q (w 0x15741a18341001a 0x1c3c0988a310aaa 0x1ed43d787b31762 0x17fc30185b1053a) (w 0x20d42c282411072 0xac40b0406f804e 0x2ec40478173034a 0x15c1f14087804e)) (q (w 0x157400685f904c6 0x51c31080870ac2 0x135c0008003054a 0x15e0168037002a) (w 0x157423e881509e1 0x307432e8161053a 0xa9402b83dd07be 0x5400185050002)))))) (q (q (q (q (q (w 0x3202bc02d006e 0x307432e855d08fa 0x1fdc0378056810f 0x7ec41b835b103a) (w 0x1ec0a3803f0402 0x9c0098a6d0092 0x5400182a50016 0xe000802d006e)) (q (w 0x2cec03180171025 0x7240098a6d0006 0x5401380010402 0xaa000c02d006e) (w 0x23ea001c07100f2 0x89c13b800d0992 0x7d4089400b8582 0xa82009c50b010a))) (q (q (w 0xd9a00bc26f00a6 0xae0fd83e9057e 0x142c0ff80b300f9 0x17ea016c1a7010a) (w 0x8c08b8605159a 0xed4374403783ee 0x1f2a01fc10d0766 0x17cc0c440498632)) (q (w 0x69c0428a1e80a7 0x654145800c80af 0x24c1b1406f83ce 0x18c09a407d80aa) (w 0x24e0f2885e811f 0x9ac139807104a1 0x22c04481d4812f 0x22e2a0800c8113)))) (q (q (q (w 0x9ca04cc08303bd 0x317a023c26b008e 0x4fa04dc81906c6 0x85c201409f81de) (w 0x2ae1d689428153 0x26a05ec97f0275 0x3bc49489430646 0x26c21689348137)) (q (w 0x181460a409b907a 0x26c42f8b190706 0x24a44a180610552 0x255447083c103c2) (w 0xaa41c5409b91ee 0x266c025898512d2 0x2384119870d0e06 0x3dc47b8959122a))) (q (q (w 0x26c49b8943107a 0x2d42025c9290356 0x25a40f486ff0692 0xf9c10a835d072a) (w 0xc44141885f0552 0x250c0d38015126e 0x26e12d8961107a 0x5449b82830125)) (q (w 0xc4401489611336 0x6ac47b894311c2 0xde404f404b8096 0x37c3a58a768127) (w 0xd8c09e80bd0d46 0x151464e84e10976 0x217c0fd8929084a 0x12c43d89430126))))) (q (q (q (q (w 0x23dc41e825b12c2 0xe7403e826c813f 0x27c0b789368183 0x217c49484250182) (w 0x12c43d89430126 0x20f447b825b12c2 0x86412f8b94813f 0x1c3c3d380f301c6)) (q (w 0x91405e85850b76 0x1f44a6877f0eee 0xe7410b81ed0a02 0x151464e83c30aaa) (w 0x10941888959122a 0x24c42f81fb1252 0x23dc12d89611286 0x27c0e8881909ba))) (q (q (w 0x1f6025887b107a 0x1f4286819b00d9 0x27c0e8881909ba 0x21ec049885f03f6) (w 0x96c4b0883d0096 0x1b64aa88e111ee 0x300203ec06112a9 0x188c403865b03d2)) (q (w 0x135c0d382a90136 0x52204dc8f703f6 0x24dc07b809b0a5a 0x2454049885f10fe) (w 0x250c025887b12b2 0x23dc12d8961107a 0x12e4aa88e100da 0x20f442f81d903c5)))) (q (q (q (w 0x1b602580ab06da 0x24e2a282b300dd 0x23841888267126e 0x12c055836d107a) (w 0x27e03685550137 0x5ac05ecc9d0a19 0x2064060c4dd03ce 0x12c41e809f03b6)) (q (w 0x238204fc06d0aaa 0x2dbc34f897305be 0x1602065c04b107a 0x13740fc80bd817a) (w 0x27c43d80cb06c6 0x27e2aa883d00da 0x1594060858b0135 0x26e036804b107a))) (q (q (w 0x26c15c80e912cd 0x12c41e89291286 0xe7405e409b813e 0xb0c03681f9038e) (w 0x1541b1806909ba 0x1a641e89290136 0x15544b081af0529 0xdb40d8883c8137)) (q (w 0x27e02580690136 0x27a05ec5451761 0x2f449b883d01ee 0x27e034855500da) (w 0xdb447083d11381 0x24dc07b804b0136 0x1a42aa806d017a 0x26204dc09f107a))))))))) (q (q (q (q (q (q (q (w 0x148c54c4099834e 0x48c2b289370afe 0x27e26b894303ce 0x250c04f82b916c1) (w 0x1b404d8069107a 0xe7405e404b8096 0x37c07b8937029a 0x20f4034806d0096)) (q (w 0x24a402d89428097 0xac15d826280b7 0x12fc4a6406983e6 0x25c49b82c10a5e) (w 0x87c156817712aa 0x25844a1885f047a 0xd54016892904b6 0x12c15480f918b6))) (q (q (w 0x12c47b806911ee 0x160c245839c805b 0x2540a540698afa 0x7ac2838a0907e6) (w 0x10204ac04b00db 0x27402c8041846e 0xb04639803b084e 0x27402040598b12)) (q (w 0xb04639826b084e 0x1fc40c8b6d0b12 0xc4448a805500f2 0xb6c02585071252) (w 0x6f407380df0e16 0x27b45138293041a 0xa44b082df0e12 0x25443d87e106d6)))) (q (q (q (w 0x1064a188e1005a 0x8dc4a68b7912a9 0x7f440c826900b2 0x1c2c188804b122a) (w 0x1c244f68a27041a 0x2384016894305be 0x15f4264842c80b3 0x1641f9839d0b02)) (q (w 0x289c07382930082 0xb6c4b089ed037a 0xb7c3f080290e12 0x250c1b5809510f6) (w 0x141c49488e1005a 0x1a41cf40418096 0x10442f81f50a8a 0x168a020c04b0a0e))) (q (q (w 0x8942f982510216 0x32b202cc2c100d6 0x1a60a081bd13e2 0x159403781690345) (w 0x17941e787ca80d7 0x291c30182d50ed2 0x1ac29181e90aea 0x16142dd806901be)) (q (w 0x177c1478059129a 0xa2c104895501a6 0x71443d804b0aca 0xa0c42f836d12b2) (w 0x2384188802d1252 0x250c02089370282 0x2534160822a80b3 0xec4095828504a2))))) (q (q (q (q (w 0x1594104895500b2 0x25640e2887b0096 0x24a44a1814106da 0x10449b88e1005a) (w 0x16dc1ff837e80b3 0xb54311894d0bca 0x33414780b5057a 0x4142ef81c30aea)) (q (w 0x1c403f814302ca 0x34c02c80550006 0x824188828310be 0x12c4aa84250aca) (w 0xdb44ac81c510f6 0x24dc470802d0282 0xe49489430082 0xc19d80a103d1))) (q (q (w 0xa0c43d885f0aca 0xa540a0836d038a 0x25644948041126e 0xb4188804b1286) (w 0x7ac059400391c2 0x69c04284d702fa 0x10602580030a16 0x7401d84b10149)) (q (w 0x289c01482db041a 0x1c244f6836b0fc2 0xe741e9402985be 0x15c014885f03ea) (w 0x135c22b817d004e 0xc28581a7010a 0xb4020887b0096 0x2ca014c94311c2)))) (q (q (q (w 0x24dc13d885f03ea 0x10443d83af0052 0x135c04281a702fa 0x238401680030a16) (w 0x2062001c04b1286 0xa014c39d0416 0x10c05b402d80b6 0x82a01dc0910e0e)) (q (w 0x7f428383f3073a 0xd0404481908083 0xecc4b988850cf2 0x6b413d86ff0e06) (w 0xde449b80fd0a5e 0x7fc12d8961002a 0x238418887e111ee 0x12c4a18959122a))) (q (q (w 0xba40e6802d0006 0x21ec00181ff11ee 0x217c025802d1122 0x25cc1f289548087) (w 0xc47081ad0dfe 0x3fc00a8961126e 0xb421a81330086 0xa02001c85f0096)) (q (w 0x404062812700a2 0xa641ce84990922 0x10414d820b01fe 0xc40c808103fa) (w 0x135c28584350266 0xe025802d1122 0x7d45d4845d1791 0x12c01680030083)))))) (q (q (q (q (q (w 0xefc15d80308007 0xaba015c02b04c6 0xa016c44d033e 0x134400840038002) (w 0xc615486228023 0x22a021c5650125 0x9c5d8888f0a6a 0x1462b2804b834e)) (q (w 0x5b41f980b90019 0x15e28381fd09ba 0x20f202cc0010155 0x46c0c3405b8002) (w 0x15142554069844e 0x1a2035c50703ea 0x170c36e40698006 0xdcc03382e90482))) (q (q (w 0x217c40c81c912aa 0xe74035820b02da 0x141c06e80a90fda 0x24a408d8059075e) (w 0xc15288f700e6 0x19c036887a80cf 0x19e02d80690002 0x9aa034c003021d)) (q (w 0xaa411782730662 0xc11380690582 0x29bc107406991ee 0x30342b583570392) (w 0xe74005828f085a 0xaf431186050c06 0x8fc40c82c309ba 0x24a42128bc50d3e)))) (q (q (q (w 0x84c033802704e2 0xc00082c1044e 0x4034800112aa 0x1a603e827080cf) (w 0x4013892900ce 0x19e00180d4804f 0x9e000802711c1 0x176001854500b9)) (q (w 0xa82035c97318f5 0x982036c03500f2 0x8b401a406f8006 0x1ce001820504ae) (w 0x9cc03980750065 0x9c10282a9041e 0xce00182c1044e 0x24a2039c1411285))) (q (q (w 0x1cc49b406980d2 0x24da03ac02700e7 0x226013807f8002 0x30a045c003041d) (w 0xc10e40918006 0x8e00180228127 0x8c204ac003022d 0xc11c40978006)) (q (w 0x27600182488137 0x5e204fc0030205 0xc12540a18006 0x2a6001824c814b) (w 0x972059c00304a9 0xc0af40b58006 0x2e600180dc816f 0x81205ec0030235))))) (q (q (q (q (w 0xc09740c18006 0x9600180248187 0x89a065c0030445 0xc15240cf8006) (w 0x356001812081a7 0x2a06bc003020d 0xc009400b8006 0xe00180368027)) (q (w 0xde044814104e1 0x5c05984d70901 0x9c06b806d00e2 0x20f200bc2c1019e) (w 0x5c004c8330012 0x108c01440178112 0x73c1eb82db05d2 0x1c8c020818106e6))) (q (q (w 0x21ec1d78a7112e6 0xa6013850b1122 0x90401480611251 0xdc00b80011286) (w 0x2401380d30042 0x2600089550112 0x4cc43d82b916f9 0x54c2ed8a68802f)) (q (w 0x8240544029848a 0x4f40ce83d6806f 0x3d407286a50e46 0x29a40a9870d12e6) (w 0x18f431d8633067e 0x1b612383af0c52 0x27541eb82e7056d 0x191c143872b09c2)))) (q (q (q (w 0x1a7c35285230a56 0x298c09c8a690b5a 0x1c612280f10302 0xaf406682c5051d) (w 0x1c4538408989ae 0x2d8411d85570ab2 0xebc04480cb01be 0x60401b887b0572)) (q (w 0xe7407882bd12aa 0x9fc49b89591286 0x4cc013858909ae 0x2a038c0cf00ea) (w 0x8fc40c82c30512 0x604599877f0d4e 0x250c49480f112aa 0x2e0138071126e))) (q (q (w 0x307443d81e90441 0x138a038c3a9075e 0xdc5ea8017003e 0x13f403786690aaa) (w 0x26dc51880f501ca 0x10ac384870d0476 0x11e41a184210852 0x3c44aa818100e2)) (q (w 0x24dc4ac8943159e 0x1d409980270b12 0x1a426b85cd0016 0x2403d80010016) (w 0x11c169826a8017 0x28a00fc2a90062 0x9626e83e1004a 0x15429781cb026d))))))) (q (q (q (q (q (q (w 0x9cc0c0835110f6 0xaa401989370186 0x1dc09980cf0582 0xada018c02704b6) (w 0x940c08523040e 0x8601380208067 0x2f4a023c30300a5 0x2d4415b85551302)) (q (w 0x3040fd81e90886 0xd4408e40538266 0x4cc02980698302 0xcc0b34053926e) (w 0x14c43d8565006e 0x135c0238263183a 0xc403089371252 0x1dc00480010042))) (q (q (w 0x9c005827104b6 0x2382004c00112aa 0x26004800b8002 0x54c014842914c5) (w 0x4cc03440218282 0x8c153402780e6 0x3e00782ea8047 0x32014c42f0069)) (q (w 0x44a6403182a2 0x55403c81288067 0xffc0ae4037829e 0x4cc49b83510a5e) (w 0x2f401b404790be 0x11fa01bc1eb0a0e 0x2404a83df034a 0x2dc018817c80a7)))) (q (q (q (w 0x14140d384d70172 0x34c41e40318012 0x1b0c049406191ee 0x102c01640698cfe) (w 0xce0048032805b 0x32202ec50500b9 0x7431282d90232 0x80c04180990586)) (q (w 0x7600484d7034e 0x69415a8173078d 0x180c37b406f8012 0x18e401840758012) (w 0xc6000883d00b2 0x115c21083f90b65 0x14bc26b81a702fa 0x1fc009850b10be))) (q (q (w 0x9c402c80850062 0x1fa009c001107a 0x9c40198115050a 0x40098929107a) (w 0x4403a80048063 0xebc0e78bc50e46 0xdc05a887b00de 0x18e405e85070172)) (q (w 0xdcc212883d11c2 0x4c494803110be 0x1602c82710002 0x91400d85e900d1) (w 0x25ac21f890d014e 0x1eb4143874b0f52 0x14bc27187690ede 0x217c002807f07fe))))) (q (q (q (q (w 0x24a42dd84250062 0xcc02c85850026 0x4470895904e2 0x534366804a800b) (w 0x2ec0228091006a 0xe74205819e8023 0x12c0d38015003a 0x18e400883c909ae)) (q (w 0x18e402881330a0a 0x46000800500b2 0x5c23c840500bd 0x4e1d781ab12b2) (w 0x1e9c2d5821b0625 0x1c8c3928bc50092 0x6e2c282e707ae 0x8418b8ab30fe1))) (q (q (w 0x190c009801b003b 0x191c292863b0a56 0x25641d781d30b0a 0x10844db83688027) (w 0x5c23c870900aa 0x5e1d781ab14e2 0x6e1b083710041 0xb9c32587eb07ad)) (q (w 0x1b400d801d0bd2 0x10d42c28013002e 0x69c26b83af03a6 0x2384002801100fe) (w 0x1ec019805912b2 0x2f1a009c2710002 0x2a1c161803d0232 0x18e40d380131032)))) (q (q (q (w 0x4403f80f110be 0x4002805904e2 0x69c21b40138012 0x21ec2b281e70012) (w 0x1fc078885f0026 0x4cc02c86390022 0x461388001000a 0x27c270855501a1)) (q (w 0x3a009c17f0a8a 0xdcc57583d70df2 0x4e440c801310be 0x1a7c3d28019047e) (w 0x74c1d78bc50e46 0xbc402c858500f6 0x9d4122828500fe 0x16ec1388005084a))) (q (q (w 0x238401980111252 0x1941a7400f8002 0x10c0ec401383b6 0x15405640178266) (w 0x24d41a781ef085a 0x206400b84dd0586 0x1fc007887b0026 0x140088929050a)) (q (w 0x1601982710002 0x14007c00112a9 0x460b18022800b 0x135c1ce85610059) (w 0x44282804b034e 0x250a008c00511ee 0x444948363069e 0x28403381c912aa)))))) (q (q (q (q (q (w 0x14000806111ee 0x354131401180fe 0x135c001801f07c6 0x447b82a9034e) (w 0xd8c0234003800a 0x2ac4a680031252 0x184033881903ae 0x1447b802b10be)) (q (w 0x2400884df0002 0x18840ee84b88007 0xef404b8433088a 0x224460e8603111e) (w 0x158426b80d300ae 0xc05c80b7001a 0x24a405e83b90012 0x21a002c9ad0002))) (q (q (w 0x16a006c5ff0752 0x2c2002c07f000a 0x24a2008c00305d2 0x27401440138002) (w 0x6ec0db802f014a 0x10b460e86030372 0x5428285651762 0x10b404d8c1c802f)) (q (w 0x660a6839d1762 0x37c05f82fd0d3d 0x5c43d83af0032 0x17400088e104b6) (w 0x5e00183c9000a 0xf7431082b10115 0x3074301805304c6 0x5341ce8bb1085a)))) (q (q (q (w 0xf6200cc01509ae 0x1a7c4b9806b001a 0x90400c80df011e 0x8044aa88190b7a) (w 0x266c05588f70c72 0x5400088e1129a 0x240018005002e 0xa002c07f0026)) (q (w 0x421a800d846a 0x1f40014005800a 0x5626f80048027 0x5e001825914e1) (w 0x1200cc44b111d 0x2ba00dc015004e 0x25cc08685e90422 0x13a41eb87230e52))) (q (q (w 0xc297837305d2 0x134062401d800a 0x12642488101018e 0x20414d8299073a) (w 0x7415b81fd0416 0x21ec0c083af039e 0x25644c988910082 0x238414a8073129a)) (q (w 0x54000892909ae 0x10a4027401d8012 0x142de803907b2 0x131c43d82b90006) (w 0x13842d881e90bfe 0x4438582b70f62 0xe412084210686 0x25644aa85bd0b0a))))) (q (q (q (q (w 0x1c44948073122a 0x9c441e80f10302 0x7400088e1129a 0x240028003002a) (w 0xdc410882a28023 0xfc00b808d0bd2 0x2cbc5e9870f0d12 0x1a7c3bf8b6f16e6)) (q (w 0x13f423d887b0572 0x15541ce8565184a 0x7441e80f10022 0x9c44a6891512b2) (w 0xc00088e100e6 0x4c0048015000a 0x413888f711c2 0x1182009c0d30023))) (q (q (w 0xea00bc01103f6 0xaac1df81110032 0x7ec26b830d0886 0x2600880090182) (w 0x74436f80e112e9 0x21ec00482b700c6 0x1c01985bd0482 0x3040fd805b04e2)) (q (w 0x4400084d7002e 0x1400980150006 0xada001c0110186 0x81c2b283c1004a) (w 0x60400d852f10f6 0x413881410006 0x1400a801100b6 0x4006800f0026)))) (w 0x16 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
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
  have good : Claims4 f s2755598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3901,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u112 Z823 112),Z1727,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z185,Z3983,Z185,Z185⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),Z3351⟩,⟨⟨Z480,Z4082,Z480,Z480⟩,Z1222,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3564⟩,⟨Z677,Z1527,(R (R u112 Z2486 112) u128 128),Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3920,(R u1 Z44 1),(R u1 Z44 1)⟩,Z908,Z1765,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z317,Z4022,Z317,Z317⟩,(R u21 Z1085 21),(R u37 Z1969 37),Z3433⟩,⟨⟨Z504,Z4106,Z504,Z504⟩,Z1296,(R (R Z2325 u105 105) u125 125),Z3613⟩,⟨Z718,Z1547,(R (R Z2589 u113 113) u122 122),Z3773⟩⟩,⟨⟨⟨(R Z113 u11 11),Z3940,(R Z113 u11 11),(R Z113 u11 11)⟩,Z945,(R Z1843 u44 44),Z3168⟩,⟨⟨Z377,Z4042,Z377,Z377⟩,(R u21 Z1140 21),(R (R Z2036 u48 48) u56 56),Z3475⟩,⟨⟨Z592,(R Z4128 u107 107),Z592,Z592⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R u112 Z2366 112),Z3647⟩,⟨Z767,(R u127 Z1589 127),Z2656,Z3821⟩⟩,⟨⟨⟨Z155,Z3959,Z155,Z155⟩,(R Z1014 u28 28),(R u37 Z1882 37),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64)⟩,⟨⟨Z460,(R (R Z4062 u91 91) u124 124),Z460,Z460⟩,Z1190,Z2135,Z3514⟩,⟨⟨(R Z643 u5 5),(R Z4165 u124 124),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1504,(R u127 (R u112 Z2416 112) 127),Z3690⟩,⟨(R Z803 u48 48),(R Z1653 u92 92),(R u101 (R u85 Z2736 85) 101),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3905,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z847 1) 21),Z1735,(R u127 Z2852 127)⟩,⟨⟨Z258,Z3993,Z258,Z258⟩,(R u85 Z1066 85),Z1931,Z3375⟩,⟨⟨Z489,Z4088,Z489,Z489⟩,(R u120 Z1226 120),Z2264,Z3574⟩,⟨Z687,Z1533,Z2541,Z3747⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3925,(R u65 Z64 65),(R u65 Z64 65)⟩,Z924,Z1782,(R u57 Z2925 57)⟩,⟨⟨Z333,(R Z4027 u115 115),Z333,Z333⟩,(R u85 Z1105 85),(R u101 Z1985 101),Z3443⟩,⟨⟨Z539,(R Z4111 u124 124),Z539,Z539⟩,(R (R Z1312 u28 28) u58 58),Z2339,Z3617⟩,⟨Z723,Z1553,Z2597,Z3780⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3945 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,Z957,Z1854,Z3178⟩,⟨⟨Z402,(R Z4047 u124 124),Z402,Z402⟩,(R u85 Z1156 85),(R u120 (R u112 Z2045 112) 120),Z3493⟩,⟨⟨Z606,Z4142,Z606,Z606⟩,(R u21 Z1449 21),(R u112 Z2370 112),Z3653⟩,⟨Z777,Z1606,Z2663,Z3830⟩⟩,⟨⟨⟨Z161,Z3966,Z161,Z161⟩,(R Z1036 u92 92),(R u101 Z1890 101),Z3321⟩,⟨⟨Z466,Z4067,Z466,Z466⟩,Z1199,(R (R Z2142 u41 41) u58 58),Z3521⟩,⟨Z648,Z1511,(R u127 Z2428 127),Z3707⟩,⟨Z809,(R (R Z1657 u92 92) u128 128),Z2771,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3910,(R u65 Z27 65),(R u65 Z27 65)⟩,Z896,Z1753,(R u120 Z2892 120)⟩,⟨⟨Z287,Z4006,Z287,Z287⟩,Z1076,(R u101 Z1936 101),Z3399⟩,⟨⟨Z496,Z4092,Z496,Z496⟩,(R u57 Z1239 57),(R u37 Z2278 37),Z3598⟩,⟨Z697,Z1539,Z2560,Z3754⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3929,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z930 u81 81),(R (R Z1815 u107 107) u115 115),(R u57 Z3111 57)⟩,⟨⟨Z344,Z4032,Z344,Z344⟩,(R u85 Z1109 85),(R u101 Z1996 101),Z3456⟩,⟨⟨(R (R Z564 u91 91) u107 107),(R Z4117 u115 115),(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,(R (R Z1335 u89 89) u92 92),(R Z2353 u48 48),Z3632⟩,⟨Z744,Z1561,(R Z2616 u59 59),Z3789⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3949,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z988 u81 81) u91 91) u115 115),Z1867,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u1 Z411 1),(R Z4052 u91 91),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1166 85),(R u120 (R u112 Z2051 112) 120),Z3501⟩,⟨⟨(R Z615 u92 92),(R Z4148 u115 115),(R Z615 u92 92),(R Z615 u92 92)⟩,(R u21 Z1461 21),Z2375,Z3663⟩,⟨Z782,(R u64 Z1616 64),Z2689,Z3854⟩⟩,⟨⟨⟨Z175,Z3970,Z175,Z175⟩,(R Z1040 u92 92),(R u101 Z1895 101),Z3327⟩,⟨⟨Z472,(R Z4072 u115 115),Z472,Z472⟩,Z1214,(R (R Z2164 u105 105) u122 122),Z3528⟩,⟨Z660,Z1515,(R u112 Z2468 112),Z3713⟩,⟨(R u112 Z813 112),(R u37 (R u1 Z1672 1) 37),(R u120 Z2791 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3915 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z901,Z1758,(R u120 Z2901 120)⟩,⟨⟨(R Z296 u69 69),(R Z4018 u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1081 21),(R u101 Z1940 101),Z3413⟩,⟨⟨Z500,Z4099,Z500,Z500⟩,(R u57 Z1251 57),(R Z2299 u41 41),Z3608⟩,⟨Z704,Z1543,(R Z2567 u58 58),Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3934,(R u1 Z91 1),(R u1 Z91 1)⟩,Z941,Z1822,Z3158⟩,⟨⟨Z354,Z4037,Z354,Z354⟩,Z1129,Z2009,Z3467⟩,⟨⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z4122,(R (R (R Z588 u11 11) u28 28) u44 44),(R (R (R Z588 u11 11) u28 28) u44 44)⟩,(R (R Z1339 u89 89) u122 122),(R u112 Z2359 112),Z3641⟩,⟨Z756,Z1582,Z2649,Z3813⟩⟩,⟨⟨⟨Z148,(R Z3954 u115 115),Z148,Z148⟩,Z995,(R u37 Z1873 37),(R u127 (R u123 Z3256 123) 127)⟩,⟨⟨(R u65 Z437 65),(R Z4057 u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1171 85),(R u112 Z2055 112),Z3508⟩,⟨⟨Z619,(R Z4156 u124 124),Z619,Z619⟩,(R u85 Z1487 85),Z2400,Z3670⟩,⟨Z789,Z1634,(R u37 (R u21 Z2710 21) 37),Z3861⟩⟩,⟨⟨⟨Z181,Z3976,Z181,Z181⟩,(R u21 Z1048 21),(R u101 (R Z1904 u69 69) 101),Z3337⟩,⟨⟨Z476,Z4077,Z476,Z476⟩,(R u120 Z1218 120),(R Z2169 u122 122),Z3550⟩,⟨(R Z668 u69 69),Z1519,(R (R u112 Z2482 112) u128 128),Z3719⟩,⟨(R u112 Z818 112),Z1712,(R u120 Z2795 120),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3902 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,Z824,Z1729,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z186,(R Z3985 u91 91),Z186,Z186⟩,(R u85 Z1060 85),(R u37 Z1911 37),Z3353⟩,⟨⟨Z484,(R Z4083 u107 107),Z484,Z484⟩,(R u120 Z1223 120),(R (R (R Z2196 u11 11) u41 41) u59 59),Z3569⟩,⟨Z678,Z1529,(R (R u112 Z2487 112) u128 128),Z3742⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3922,(R u1 Z45 1),(R u1 Z45 1)⟩,Z920,Z1770,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z323 u5 5),Z4023,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1102,(R u37 Z1970 37),Z3436⟩,⟨⟨Z505,(R Z4107 u115 115),Z505,Z505⟩,Z1305,Z2329,Z3614⟩,⟨Z719,Z1548,(R Z2590 u113 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3941,(R u65 Z115 65),(R u65 Z115 65)⟩,Z946,(R Z1844 u44 44),(R u64 Z3172 64)⟩,⟨⟨Z385,(R Z4043 u115 115),Z385,Z385⟩,(R u21 Z1142 21),(R u112 Z2042 112),Z3488⟩,⟨⟨Z600,(R (R Z4130 u107 107) u124 124),Z600,Z600⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),(R u112 Z2367 112),Z3649⟩,⟨Z772,(R u127 Z1595 127),Z2657,Z3822⟩⟩,⟨⟨⟨Z158,Z3963,Z158,Z158⟩,(R Z1015 u28 28),(R u37 Z1885 37),Z3317⟩,⟨⟨Z462,(R Z4063 u91 91),Z462,Z462⟩,Z1193,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3515⟩,⟨(R Z644 u5 5),Z1506,(R u112 Z2417 112),Z3691⟩,⟨Z804,(R (R Z1654 u92 92) u128 128),(R u101 (R u85 Z2742 85) 101),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3906,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z849 1) 21),Z1749,(R u120 Z2888 120)⟩,⟨⟨Z261,Z3995,Z261,Z261⟩,(R u85 Z1068 85),(R u101 Z1932 101),Z3384⟩,⟨⟨Z491,(R Z4089 u115 115),Z491,Z491⟩,(R u120 Z1227 120),(R u112 Z2267 112),Z3577⟩,⟨Z688,Z1536,Z2547,Z3749⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3926,(R u65 Z65 65),(R u65 Z65 65)⟩,Z925,Z1785,(R u57 Z2927 57)⟩,⟨⟨Z334,Z4028,Z334,Z334⟩,(R u85 Z1106 85),(R u101 Z1986 101),Z3447⟩,⟨⟨Z543,Z4112,Z543,Z543⟩,(R Z1313 u58 58),Z2346,Z3618⟩,⟨Z724,Z1554,Z2604,Z3783⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3946,(R u65 Z126 65),(R u65 Z126 65)⟩,Z959,Z1864,(R Z3183 u58 58)⟩,⟨⟨Z403,Z4048,Z403,Z403⟩,(R u85 Z1157 85),(R u112 Z2046 112),Z3495⟩,⟨⟨(R Z612 u92 92),Z4143,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u21 Z1452 21),(R u112 Z2371 112),Z3656⟩,⟨Z778,Z1609,Z2667,Z3833⟩⟩,⟨⟨⟨Z163,Z3967,Z163,Z163⟩,(R Z1037 u92 92),(R u101 Z1891 101),Z3322⟩,⟨⟨Z469,Z4068,Z469,Z469⟩,(R Z1205 u56 56),(R (R Z2143 u44 44) u58 58),Z3522⟩,⟨Z651,Z1512,(R u112 Z2463 112),Z3708⟩,⟨(R u112 Z810 112),(R (R Z1658 u92 92) u128 128),(R Z2776 u56 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3911 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,Z897,Z1754,(R u120 Z2895 120)⟩,⟨⟨Z288,(R Z4011 u124 124),Z288,Z288⟩,(R u21 Z1077 21),(R u101 Z1937 101),Z3401⟩,⟨⟨Z497,Z4093,Z497,Z497⟩,(R u57 Z1242 57),(R u37 Z2284 37),Z3601⟩,⟨Z698,Z1540,(R Z2562 u58 58),Z3755⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3930 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z932 u81 81),(R (R Z1817 u107 107) u115 115),(R u57 Z3112 57)⟩,⟨⟨(R Z347 u69 69),(R Z4034 u91 91),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1110 85),(R u101 Z1998 101),Z3458⟩,⟨⟨Z565,Z4118,Z565,Z565⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2354,Z3635⟩,⟨(R Z745 u11 11),Z1565,(R Z2618 u59 59),Z3791⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3950,(R u65 Z130 65),(R u65 Z130 65)⟩,Z989,Z1868,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u1 Z414 1),(R Z4053 u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1168 85),(R u112 Z2052 112),Z3503⟩,⟨⟨(R Z616 u92 92),(R Z4149 u115 115),(R Z616 u92 92),(R Z616 u92 92)⟩,(R u21 Z1462 21),Z2380,Z3665⟩,⟨Z783,(R u64 Z1622 64),(R u120 Z2692 120),Z3858⟩⟩,⟨⟨⟨Z176,(R Z3971 u107 107),Z176,Z176⟩,(R Z1041 u92 92),(R u101 Z1896 101),Z3328⟩,⟨⟨Z473,Z4073,Z473,Z473⟩,(R u120 Z1215 120),(R (R Z2166 u105 105) u122 122),Z3531⟩,⟨Z663,Z1516,(R u112 Z2470 112),Z3715⟩,⟨Z815,(R u37 (R u1 Z1678 1) 37),(R u120 Z2792 120),Z3888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3916,(R u1 Z38 1),(R u1 Z38 1)⟩,Z902,Z1760,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z298 u69 69),Z4019,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1082 21),(R u101 Z1941 101),Z3415⟩,⟨⟨Z501,Z4100,Z501,Z501⟩,Z1256,(R u101 Z2304 101),Z3609⟩,⟨Z705,Z1544,Z2579,Z3765⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3935,(R u1 Z92 1),(R u1 Z92 1)⟩,Z942,(R Z1839 u44 44),(R u64 Z3161 64)⟩,⟨⟨Z370,Z4038,Z370,Z370⟩,(R u21 Z1130 21),Z2011,Z3469⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),(R Z4125 u107 107),(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,Z1352,Z2361,Z3642⟩,⟨Z758,(R u127 Z1583 127),Z2650,Z3816⟩⟩,⟨⟨⟨Z149,Z3955,Z149,Z149⟩,Z999,(R u37 Z1875 37),(R u127 Z3257 127)⟩,⟨⟨(R u65 Z443 65),(R (R Z4058 u91 91) u115 115),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R u120 Z2056 120),Z3509⟩,⟨⟨Z621,(R Z4157 u124 124),Z621,Z621⟩,(R (R Z1496 u89 89) u125 125),(R (R Z2406 u48 48) u63 63),Z3675⟩,⟨Z794,Z1635,(R u37 (R u21 Z2716 21) 37),Z3862⟩⟩,⟨⟨⟨Z182,(R Z3978 u124 124),Z182,Z182⟩,(R u21 Z1050 21),Z1905,Z3339⟩,⟨⟨Z477,Z4079,Z477,Z477⟩,Z1219,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3559⟩,⟨(R Z669 u69 69),Z1520,(R u112 Z2483 112),Z3721⟩,⟨(R u112 Z819 112),Z1723,Z2797,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3903,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z836 1) 21),Z1730,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z187,Z3987,Z187,Z187⟩,(R u85 Z1062 85),(R u37 Z1912 37),Z3359⟩,⟨⟨Z486,(R Z4084 u107 107),Z486,Z486⟩,(R u120 Z1224 120),(R u112 Z2260 112),Z3570⟩,⟨Z681,Z1530,(R u57 Z2490 57),Z3745⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3923,(R u65 Z62 65),(R u65 Z62 65)⟩,Z922,Z1773,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z326 u5 5),(R Z4024 u107 107),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1103 85),(R u37 Z1972 37),Z3437⟩,⟨⟨Z506,Z4108,Z506,Z506⟩,(R (R Z1310 u28 28) u58 58),Z2335,Z3615⟩,⟨Z720,Z1550,(R (R Z2591 u113 113) u122 122),Z3775⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3943,(R u65 Z116 65),(R u65 Z116 65)⟩,Z954,Z1847,(R u64 Z3173 64)⟩,⟨⟨Z400,Z4044,Z400,Z400⟩,(R u21 Z1143 21),(R u120 Z2043 120),Z3489⟩,⟨⟨Z602,(R Z4131 u107 107),Z602,Z602⟩,(R (R Z1367 u11 11) u59 59),(R u112 Z2368 112),Z3651⟩,⟨Z773,(R u127 Z1599 127),Z2661,Z3823⟩⟩,⟨⟨⟨Z159,Z3964,Z159,Z159⟩,Z1016,(R u37 (R Z1888 u5 5) 37),Z3318⟩,⟨⟨Z463,Z4065,Z463,Z463⟩,Z1194,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3517⟩,⟨Z645,Z1507,(R u127 (R u112 Z2418 112) 127),Z3692⟩,⟨Z806,(R (R Z1655 u92 92) u128 128),Z2753,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3907,(R u65 Z23 65),(R u65 Z23 65)⟩,Z883,Z1750,(R u120 Z2889 120)⟩,⟨⟨(R Z269 u5 5),Z4001,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u85 Z1073 85),(R u101 Z1933 101),Z3390⟩,⟨⟨Z492,(R Z4090 u115 115),Z492,Z492⟩,(R u120 Z1228 120),(R (R Z2273 u107 107) u124 124),Z3578⟩,⟨Z695,Z1537,Z2551,Z3750⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3927,(R u65 Z67 65),(R u65 Z67 65)⟩,Z927,Z1788,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z335,Z4029,Z335,Z335⟩,(R u85 Z1107 85),(R u101 Z1987 101),Z3449⟩,⟨⟨(R (R Z561 u91 91) u107 107),(R Z4114 u107 107),(R (R Z561 u91 91) u107 107),(R (R Z561 u91 91) u107 107)⟩,(R (R Z1314 u28 28) u58 58),Z2347,Z3619⟩,⟨Z734,Z1558,Z2610,Z3784⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3947,(R u65 Z127 65),(R u65 Z127 65)⟩,Z962,Z1865,Z3204⟩,⟨⟨Z404,(R Z4050 u91 91),Z404,Z404⟩,(R u85 Z1158 85),(R u112 Z2048 112),Z3496⟩,⟨⟨Z613,(R Z4145 u124 124),Z613,Z613⟩,(R u21 Z1456 21),Z2372,Z3658⟩,⟨Z779,(R u64 Z1610 64),(R u120 Z2685 120),Z3835⟩⟩,⟨⟨⟨Z164,Z3968,Z164,Z164⟩,Z1038,(R u101 Z1892 101),Z3323⟩,⟨⟨Z470,(R Z4069 u107 107),Z470,Z470⟩,(R Z1206 u56 56),Z2156,Z3524⟩,⟨Z654,Z1513,(R u112 Z2465 112),Z3710⟩,⟨Z811,Z1659,(R Z2777 u56 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3912,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z898,Z1755,(R u120 Z2897 120)⟩,⟨⟨Z290,Z4013,Z290,Z290⟩,(R u21 Z1078 21),(R u101 Z1938 101),Z3408⟩,⟨⟨Z498,(R Z4097 u124 124),Z498,Z498⟩,(R u57 Z1245 57),(R u37 Z2290 37),Z3602⟩,⟨Z700,Z1541,(R Z2563 u58 58),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3932,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z934 u81 81),Z1818,(R u57 Z3124 57)⟩,⟨⟨(R Z349 u69 69),Z4035,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1999 101),Z3463⟩,⟨⟨(R (R Z586 u11 11) u28 28),Z4119,(R (R Z586 u11 11) u28 28),(R (R Z586 u11 11) u28 28)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u112 Z2356 112),Z3637⟩,⟨(R Z747 u11 11),Z1570,(R Z2619 u59 59),Z3792⟩⟩,⟨⟨⟨Z141,(R Z3951 u107 107),Z141,Z141⟩,Z990,Z1869,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R (R Z429 u11 11) u41 41),(R Z4054 u91 91),(R (R Z429 u11 11) u41 41),(R (R Z429 u11 11) u41 41)⟩,(R u85 Z1169 85),(R u120 Z2053 120),Z3505⟩,⟨⟨(R Z617 u92 92),(R (R Z4151 u115 115) u124 124),(R Z617 u92 92),(R Z617 u92 92)⟩,(R u85 Z1475 85),Z2382,Z3666⟩,⟨Z785,(R u64 Z1626 64),(R (R Z2697 u115 115) u124 124),Z3859⟩⟩,⟨⟨⟨Z177,Z3973,Z177,Z177⟩,(R u21 Z1044 21),(R u101 Z1898 101),Z3331⟩,⟨⟨Z474,Z4074,Z474,Z474⟩,Z1216,(R (R Z2167 u105 105) u122 122),Z3534⟩,⟨(R Z665 u69 69),Z1517,(R u112 Z2472 112),Z3716⟩,⟨(R u112 Z816 112),(R u101 (R u65 Z1692 65) 101),(R u120 Z2793 120),Z3891⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3918,(R u1 Z39 1),(R u1 Z39 1)⟩,Z904,Z1761,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z305,Z4020,Z305,Z305⟩,(R u21 Z1083 21),Z1958,Z3417⟩,⟨⟨Z502,Z4103,Z502,Z502⟩,Z1288,(R u101 Z2311 101),Z3610⟩,⟨Z707,Z1545,Z2583,Z3767⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3937 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,Z943,(R Z1840 u44 44),(R u64 Z3162 64)⟩,⟨⟨Z375,Z4039,Z375,Z375⟩,(R u21 Z1131 21),(R (R Z2032 u48 48) u56 56),Z3470⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),(R (R Z4126 u107 107) u115 115),(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,(R (R Z1363 u28 28) u59 59),Z2362,Z3644⟩,⟨Z764,Z1587,Z2651,Z3817⟩⟩,⟨⟨⟨Z151,Z3956,Z151,Z151⟩,(R Z1011 u28 28),(R u37 Z1876 37),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z4059 u91 91),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1187,(R u120 (R u112 Z2057 112) 120),Z3510⟩,⟨⟨Z622,Z4158,Z622,Z622⟩,Z1500,(R u127 (R u112 Z2411 112) 127),Z3679⟩,⟨(R Z800 u48 48),Z1640,(R u37 (R u21 Z2719 21) 37),Z3863⟩⟩,⟨⟨⟨Z183,Z3979,Z183,Z183⟩,(R u21 Z1052 21),(R u37 Z1906 37),Z3341⟩,⟨⟨Z478,Z4080,Z478,Z478⟩,Z1220,(R (R (R (R Z2193 u11 11) u41 41) u44 44) u59 59),Z3560⟩,⟨(R Z670 u69 69),Z1521,(R (R u112 Z2484 112) u128 128),Z3722⟩,⟨(R u112 Z821 112),Z1724,Z2804,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3904,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z842 1) 21),Z1732,(R u120 Z2842 120)⟩,⟨⟨Z189,Z3990,Z189,Z189⟩,(R u85 Z1064 85),(R u37 Z1913 37),Z3372⟩,⟨⟨Z488,Z4087,Z488,Z488⟩,Z1225,(R u112 Z2262 112),Z3572⟩,⟨Z683,Z1532,Z2511,Z3746⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3924 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,Z923,Z1774,(R u57 Z2923 57)⟩,⟨⟨Z332,Z4026,Z332,Z332⟩,(R u85 Z1104 85),(R u37 Z1973 37),Z3439⟩,⟨⟨Z510,Z4109,Z510,Z510⟩,(R (R Z1311 u28 28) u58 58),Z2336,Z3616⟩,⟨Z721,Z1551,(R (R Z2592 u113 113) u122 122),Z3776⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3944,(R u65 Z117 65),(R u65 Z117 65)⟩,Z956,Z1851,(R u64 Z3174 64)⟩,⟨⟨Z401,Z4045,Z401,Z401⟩,(R u21 Z1144 21),Z2044,Z3491⟩,⟨⟨Z604,(R Z4141 u115 115),Z604,Z604⟩,Z1447,(R u112 Z2369 112),Z3652⟩,⟨Z775,(R Z1600 u91 91),Z2662,Z3825⟩⟩,⟨⟨⟨Z160,(R Z3965 u91 91),Z160,Z160⟩,Z1027,(R u101 Z1889 101),Z3319⟩,⟨⟨Z465,Z4066,Z465,Z465⟩,Z1196,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3519⟩,⟨Z647,Z1510,(R u127 Z2424 127),Z3696⟩,⟨(R u112 Z807 112),(R Z1656 u128 128),Z2770,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3908 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,Z1752,(R u120 Z2891 120)⟩,⟨⟨(R Z272 u5 5),(R Z4003 u115 115),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1934 101),Z3395⟩,⟨⟨Z495,Z4091,Z495,Z495⟩,Z1229,Z2276,Z3579⟩,⟨Z696,Z1538,Z2557,Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3928,(R u65 Z68 65),(R u65 Z68 65)⟩,Z929,Z1798,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z343,(R Z4031 u124 124),Z343,Z343⟩,(R u85 Z1108 85),(R u101 Z1995 101),Z3454⟩,⟨⟨(R (R Z563 u91 91) u107 107),Z4116,(R (R Z563 u91 91) u107 107),(R (R Z563 u91 91) u107 107)⟩,Z1331,Z2348,Z3620⟩,⟨Z740,Z1559,(R Z2615 u59 59),Z3786⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3948,(R u65 Z128 65),(R u65 Z128 65)⟩,Z968,Z1866,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z405,(R Z4051 u91 91),Z405,Z405⟩,(R u85 Z1159 85),(R u120 Z2049 120),Z3500⟩,⟨⟨(R Z614 u92 92),Z4146,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u21 Z1458 21),Z2374,Z3661⟩,⟨Z780,Z1614,(R u120 Z2686 120),Z3841⟩⟩,⟨⟨⟨Z174,Z3969,Z174,Z174⟩,(R Z1039 u92 92),(R u101 Z1894 101),Z3325⟩,⟨⟨Z471,Z4071,Z471,Z471⟩,Z1213,Z2161,Z3525⟩,⟨Z656,Z1514,(R u112 Z2466 112),Z3712⟩,⟨(R u112 Z812 112),(R u37 (R u1 Z1666 1) 37),(R u120 Z2790 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3913,(R u1 Z36 1),(R u1 Z36 1)⟩,Z899,Z1756,(R u120 Z2898 120)⟩,⟨⟨Z291,Z4017,Z291,Z291⟩,(R u21 Z1080 21),(R u101 Z1939 101),Z3412⟩,⟨⟨Z499,(R Z4098 u124 124),Z499,Z499⟩,(R u57 Z1248 57),(R u37 Z2291 37),Z3603⟩,⟨Z703,Z1542,(R Z2565 u58 58),Z3757⟩⟩,⟨⟨⟨Z88,(R Z3933 u115 115),Z88,Z88⟩,Z936,Z1819,(R Z3129 u63 63)⟩,⟨⟨(R Z352 u69 69),Z4036,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1112 85),(R u101 Z2000 101),Z3465⟩,⟨⟨(R (R Z587 u11 11) u44 44),(R Z4121 u124 124),(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u112 Z2358 112),Z3639⟩,⟨Z753,(R Z1577 u63 63),Z2647,Z3810⟩⟩,⟨⟨⟨Z146,Z3953,Z146,Z146⟩,Z992,Z1870,(R u127 (R u123 Z3255 123) 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z4055 u91 91) u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1170 85),(R u120 (R u112 Z2054 112) 120),Z3506⟩,⟨⟨Z618,(R Z4152 u115 115),Z618,Z618⟩,(R u85 Z1481 85),Z2395,Z3668⟩,⟨Z788,(R Z1627 u28 28),Z2700,Z3860⟩⟩,⟨⟨⟨Z180,(R Z3974 u115 115),Z180,Z180⟩,(R u21 Z1046 21),(R u101 Z1901 101),Z3335⟩,⟨⟨Z475,(R Z4076 u124 124),Z475,Z475⟩,(R u120 Z1217 120),(R (R Z2168 u105 105) u122 122),Z3545⟩,⟨(R Z666 u69 69),Z1518,(R u112 Z2476 112),Z3718⟩,⟨Z817,(R u101 (R u65 Z1698 65) 101),(R u120 Z2794 120),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3919,(R u1 Z43 1),(R u1 Z43 1)⟩,Z906,Z1763,(R u120 Z2908 120)⟩,⟨⟨Z308,Z4021,Z308,Z308⟩,(R u21 Z1084 21),(R u37 Z1960 37),Z3432⟩,⟨⟨Z503,(R Z4104 u107 107),Z503,Z503⟩,Z1294,(R u101 Z2317 101),Z3612⟩,⟨Z709,Z1546,(R (R Z2588 u113 113) u122 122),Z3769⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3938,(R u1 Z104 1),(R u1 Z104 1)⟩,Z944,(R Z1842 u44 44),Z3166⟩,⟨⟨Z376,(R Z4040 u107 107),Z376,Z376⟩,(R u21 Z1133 21),(R (R Z2035 u48 48) u56 56),Z3471⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4127 u107 107),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2365,Z3645⟩,⟨Z766,(R u127 Z1588 127),Z2655,Z3820⟩⟩,⟨⟨⟨Z152,(R Z3958 u124 124),Z152,Z152⟩,(R Z1013 u28 28),(R u37 Z1879 37),(R u64 Z3277 64)⟩,⟨⟨Z459,(R Z4060 u91 91),Z459,Z459⟩,Z1188,Z2117,Z3512⟩,⟨⟨(R Z642 u5 5),Z4159,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1501,(R u112 Z2412 112),Z3689⟩,⟨(R Z801 u48 48),Z1646,(R u37 (R u21 Z2720 21) 37),Z3864⟩⟩,⟨⟨⟨Z184,Z3981,Z184,Z184⟩,(R u21 Z1057 21),(R u37 Z1907 37),Z3345⟩,⟨⟨Z479,Z4081,Z479,Z479⟩,(R u120 Z1221 120),(R (R (R (R Z2194 u11 11) u41 41) u44 44) u59 59),Z3563⟩,⟨Z671,Z1524,(R (R u112 Z2485 112) u128 128),Z3724⟩,⟨(R u112 Z822 112),Z1726,Z2806,Z3900⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
