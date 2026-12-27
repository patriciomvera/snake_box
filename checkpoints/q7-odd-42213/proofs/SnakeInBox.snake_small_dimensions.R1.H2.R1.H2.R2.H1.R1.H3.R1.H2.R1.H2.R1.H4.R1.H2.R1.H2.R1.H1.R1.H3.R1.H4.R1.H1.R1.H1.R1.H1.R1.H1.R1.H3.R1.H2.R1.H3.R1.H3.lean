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
private def s2754725 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (lf 125905692598437) (lf 125908377182341) (lf 15906676941)) (node (node (lf 918828892453707908) (lf 13087522846) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315234853) (lf 15906611405) (lf 3293443)) (node (node (lf 3691241479) (lf 876598) (lf 3691241479) (lf 3691241479)) (lf 33538661720085) (lf 6376104027) (lf 3359023)) (node (node (lf 2080595983) (lf 15033368672) (lf 2080595983) (lf 2080595983)) (lf 9298023808194401697964) (lf 123710025179345) (lf 3473751))) (node (node (node (lf 2483200005) (lf 125353990062096) (lf 2483200005) (lf 2483200005)) (lf 56628540203047) (lf 44535120453701) (lf 16040927441)) (node (node (lf 82209907429028706310520840) (lf 1597475) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 7449485359) (lf 14966972559) (lf 3326223)) (node (node (lf 118757994471560) (lf 13422362691) (lf 118757994471560) (lf 118757994471560)) (lf 1531963) (lf 53332555767837) (lf 3359035)) (node (lf 53328528793617) (lf 12953575611) (lf 59930162274341) (lf 3440993))) (node (node (node (lf 11208351879) (lf 10201251864) (lf 11208351879) (lf 11208351879)) (lf 10920940892388331913224) (lf 630851) (lf 8389615707)) (node (node (lf 29139004497941) (lf 116559507521576) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715618958) (lf 123709085556881) (lf 3490077)) (node (node (lf 837756402579759250) (lf 983107) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504349) (lf 139103322218653) (lf 3178821)) (node (lf 88521357598865) (lf 106115691421857) (lf 13208364209916567371814) (lf 3506535))) (node (node (node (lf 40134926082057) (lf 109961632350236) (lf 40134926082057) (lf 40134926082057)) (lf 876603) (lf 1794243) (lf 16980345020)) (node (node (lf 117108525703317) (lf 123157382692916) (lf 117108525703317) (lf 117108525703317)) (lf 97318390276241) (lf 120960776315076) (lf 3309863)) (node (node (lf 85837127663781805736230924) (lf 14227914836) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115557187741) (lf 15101321435) (lf 3244363)) (node (lf 303139) (lf 55530505183301) (lf 128108474212521) (lf 3408249)))) (node (node (node (node (lf 9518817198302440767492) (lf 83572547584016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229502117) (lf 1630279) (lf 139104127590605)) (node (node (lf 87420906365063) (lf 123155906297886) (lf 87420906365063) (lf 87420906365063)) (lf 11879686309) (lf 6376005711) (lf 3416479)) (node (node (lf 10256632915856673882118) (lf 12885450816) (lf 10256632915856673882118) (lf 10256632915856673882118)) (lf 11363464594523139899412) (lf 8255135771) (lf 3244337)) (node (node (lf 6375858207) (lf 15772450916) (lf 6375858207) (lf 6375858207)) (lf 35738356244535) (lf 1013431976714764496) (lf 3178845))) (node (node (node (lf 11074084997) (lf 138548129792016) (lf 11074084997) (lf 11074084997)) (lf 88859811120682653817520134) (lf 12101532526851584983048) (lf 15906513073)) (node (node (lf 7674638256168252850312) (lf 15033172003) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228243471) (lf 53331750412361) (lf 3277077)) (node (node (lf 50029859676187) (lf 704579) (lf 50029859676187) (lf 50029859676187)) (lf 4228341811) (lf 105181121531399715726917660) (lf 3309885)) (node (lf 53328528777233) (lf 12819325087) (lf 13134568226422339960868) (lf 3162467))) (node (node (node (lf 1122313) (lf 10201423896) (lf 1122313) (lf 1122313)) (lf 97318121808009) (lf 745551) (lf 2072701)) (node (node (lf 29139004465157) (lf 11275124776) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622097) (lf 15101206673) (lf 3211553)) (node (node (lf 981886983952621714) (lf 116561655005256) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738221977629) (lf 139103053652125) (lf 3342661)) (node (lf 123705863954577) (lf 106115624304800) (lf 66527500755045) (lf 3342701))) (node (node (node (lf 92919001325701) (lf 125354795368476) (lf 92919001325701) (lf 92919001325701)) (lf 1925293) (lf 5436448837) (lf 8389599329)) (node (node (lf 117110136348821) (lf 15772057652) (lf 117110136348821) (lf 117110136348821)) (lf 12953460905) (lf 990910679573102740) (lf 3424553)) (node (node (lf 121506572230805) (lf 138552693194836) (lf 121506572230805) (lf 121506572230805)) (lf 139100906021021) (lf 15101321375) (lf 3178833)) (node (lf 1351717) (lf 55531042086981) (lf 893035) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 9664118800) (lf 1204359) (lf 1204359)) (lf 1026919682631049348) (lf 56630687948871) (lf 1648378493627318350)) (node (node (lf 96217938911367) (lf 15771877406) (lf 96217938911367) (lf 96217938911367)) (lf 12684992677) (lf 7449862223) (lf 3178761)) (node (node (lf 1261025489527668744) (lf 12885606464) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12617949348) (lf 14967070875) (lf 3391797)) (node (node (lf 999887088878043278) (lf 1925222) (lf 999887088878043278) (lf 999887088878043278)) (lf 35738356146207) (lf 1013431976446263456) (lf 3293533))) (node (node (node (lf 13221666949) (lf 92369177608216) (lf 13221666949) (lf 13221666949)) (lf 1384489) (lf 119311039013061) (lf 130857723101360)) (node (node (lf 417811) (lf 983075) (lf 417811) (lf 417811)) (lf 11879702695) (lf 12396644407632502292496) (lf 3277079)) (node (node (lf 87421711769747) (lf 15301640259) (lf 87421711769747) (lf 87421711769747)) (lf 94905178124558541550665754) (lf 139103053766869) (lf 3244351)) (node (lf 87045020344130017658339344) (lf 35738356260897) (lf 130307497435301) (lf 3375461))) (node (node (node (lf 40134925950983) (lf 86871887822876) (lf 40134925950983) (lf 40134925950983)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 68727731888189)) (node (node (lf 83417800140907063963435012) (lf 138549740404776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11215908654132681342992) (lf 186923151433796) (lf 3195173)) (node (node (lf 33537319477269) (lf 13422608456) (lf 33537319477269) (lf 33537319477269)) (lf 33538661785629) (lf 9298154428528259072156) (lf 3375433)) (node (lf 106113677893777) (lf 1597507) (lf 66527500754985) (lf 3342703))) (node (node (node (lf 110512261243017) (lf 10469965852) (lf 110512261243017) (lf 110512261243017)) (lf 128655344124076) (lf 7315497029) (lf 211114555015232)) (node (node (lf 5838675987) (lf 548918) (lf 5838675987) (lf 5838675987)) (lf 3691421747) (lf 123709622493337) (lf 3162411)) (node (node (lf 121506840682645) (lf 876630) (lf 121506840682645) (lf 121506840682645)) (lf 106115557073053) (lf 1843297) (lf 3375445)) (node (lf 55528894308389) (lf 97926681115943859833552900) (lf 1941739) (lf 3219847)))) (node (node (node (node (lf 1409359877) (lf 109960827043856) (lf 1409359877) (lf 1409359877)) (lf 56628003282983) (lf 113263121064130) (lf 16040714415)) (node (node (lf 1187857) (lf 12080021539) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 16040730831) (lf 3244301)) (node (node (lf 87971199090824) (lf 12885778496) (lf 87971199090824) (lf 87971199090824)) (lf 4228309043) (lf 68725718605909) (lf 3359031)) (node (node (lf 18144022470673) (lf 1925240) (lf 18144022470673) (lf 18144022470673)) (lf 11732417495893935570974) (lf 1876069) (lf 3318163))) (node (node (node (lf 319495) (lf 10201096216) (lf 319495) (lf 319495)) (lf 26940786647049) (lf 8560262138234951729288) (lf 1007667)) (node (node (lf 46730922074131) (lf 105564391079976) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 14027448465) (lf 3162395)) (node (node (lf 120409073885339) (lf 876611) (lf 120409073885339) (lf 120409073885339)) (lf 104466222637210) (lf 139103322218709) (lf 3408193)) (node (lf 87046201075363972785569808) (lf 4362575921) (lf 127558718357668) (lf 3539301))) (node (node (node (lf 40134925950981) (lf 10469425180) (lf 40134925950981) (lf 40134925950981)) (lf 385069) (lf 1925325) (lf 14020088513050138345532)) (node (node (lf 117108525670547) (lf 13087703092) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783057) (lf 1531274456545656852) (lf 3162407)) (node (node (lf 51129237020685) (lf 138551887888456) (lf 51129237020685) (lf 51129237020685)) (lf 95509714830349899919622172) (lf 53332690001951) (lf 3490121)) (node (lf 123705863905425) (lf 1614019) (lf 57731139051561) (lf 3506547))) (node (node (node (lf 9887797121270329483268) (lf 98966650126366) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288702989) (lf 14832771277) (lf 3195139)) (node (node (lf 5838921753) (lf 704566) (lf 5838921753) (lf 5838921753)) (lf 92484965266054652776169490) (lf 123159866671256) (lf 3309867)) (node (node (lf 8117414157133615939732) (lf 125359358771296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905971885) (lf 6510321697) (lf 3490133)) (node (lf 88253503491431971867082756) (lf 117111478853765) (lf 68726792429613) (lf 3342715))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (lf 99517145063557) (lf 7822338331541218279556) (lf 15906676909)) (node (node (lf 25840603766799) (lf 109961766567966) (lf 25840603766799) (lf 25840603766799)) (lf 4094009357) (lf 8707854109071898083468) (lf 3318163)) (node (node (lf 5838725127) (lf 1925174) (lf 5838725127) (lf 5838725127)) (lf 1387141674136125476) (lf 8255152219) (lf 3522863)) (node (node (lf 4228112411) (lf 138553498501216) (lf 4228112411) (lf 4228112411)) (lf 9298023808194401632412) (lf 123710025179297) (lf 3539287))) (node (node (node (lf 4630683653) (lf 9664512016) (lf 4630683653) (lf 4630683653)) (lf 56628540137479) (lf 40136939708425) (lf 16040927409)) (node (node (lf 82209907429036952849072140) (lf 13422362659) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4228243495) (lf 16040714383) (lf 3522833)) (node (node (lf 972865490711117960) (lf 13423370312) (lf 972865490711117960) (lf 972865490711117960)) (lf 4228358203) (lf 68725718556749) (lf 3178813)) (node (lf 18143888220177) (lf 106115691307167) (lf 13134568226422340206660) (lf 3490145))) (node (node (node (lf 13355835527) (lf 123155503644696) (lf 13355835527) (lf 13355835527)) (lf 97318121824421) (lf 745549) (lf 8389615675)) (node (node (lf 46731190542357) (lf 11274993704) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 15101206729) (lf 3522845)) (node (node (lf 981871590655615122) (lf 1597560) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860085) (lf 139103053717709) (lf 3227973)) (node (lf 106113677910169) (lf 106115557105825) (lf 13208337187768711561254) (lf 3178861))) (node (node (node (lf 79791760533807327459983364) (lf 116558702215196) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994736881380318609442) (lf 1925339) (lf 139104060407996)) (node (node (lf 99516071190661) (lf 125356405981236) (lf 99516071190661) (lf 99516071190661)) (lf 11879686313) (lf 120960776315028) (lf 3326247)) (node (node (lf 88521223397525) (lf 14227955796) (lf 88521223397525) (lf 88521223397525)) (lf 139101174472891) (lf 123710025195679) (lf 3260747)) (node (lf 319523) (lf 55531042054213) (lf 15638012073) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 85771570872336) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 47834058006599) (lf 139104127590573)) (node (node (lf 96216999387271) (lf 125354929586206) (lf 96216999387271) (lf 96216999387271)) (lf 12685025453) (lf 6375989319) (lf 3514795)) (node (node (lf 1253401) (lf 13087801408) (lf 1253401) (lf 1253401)) (lf 1387141674136010772) (lf 12765696389844770185242) (lf 3277107)) (node (node (lf 86441664369572614550798350) (lf 15301804132) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35738356244511) (lf 8302034753247350751392) (lf 3195229))) (node (node (node (lf 13221568645) (lf 85772107743256) (lf 13221568645) (lf 13221568645)) (lf 88859811120685952352403462) (lf 12101532530700077023240) (lf 130857723298000)) (node (node (lf 172051) (lf 15301640227) (lf 172051) (lf 172051)) (lf 7449600047) (lf 53331750363153) (lf 3293461)) (node (node (lf 10404368998033204142098) (lf 1597526) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8254906427) (lf 123709890978005) (lf 3326269)) (node (lf 53330676293661) (lf 12819226783) (lf 130307766132933) (lf 3228003))) (node (node (node (lf 22541129293831) (lf 15771828248) (lf 22541129293831) (lf 22541129293831)) (lf 128104447385737) (lf 876623) (lf 8389615725)) (node (node (lf 46731190509573) (lf 11275165736) (lf 46731190509573) (lf 46731190509573)) (lf 35737416605737) (lf 8265082710607389065360) (lf 3244321)) (node (node (lf 1286173) (lf 13422477384) (lf 1286173) (lf 1286173)) (lf 68723839311925) (lf 8265136760400524181660) (lf 3162439)) (node (lf 123708011454623) (lf 869299194305052832) (lf 57731273498697) (lf 3211631))) (node (node (node (lf 110511187370117) (lf 10469818396) (lf 110511187370117) (lf 110511187370117)) (lf 1532079) (lf 6241787981) (lf 8389599297)) (node (node (lf 117110136283269) (lf 12080578612) (lf 117110136283269) (lf 117110136283269)) (lf 11879653521) (lf 6376054855) (lf 3457321)) (node (node (lf 103914386186381) (lf 15033172054) (lf 103914386186381) (lf 103914386186381)) (lf 106115557138605) (lf 14967070879) (lf 3211601)) (node (lf 29140078370853) (lf 55531042021381) (lf 909419) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 105562780467216) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 56630687883271) (lf 1648378493627121710)) (node (node (lf 113810124955783) (lf 10604183582) (lf 113810124955783) (lf 113810124955783)) (lf 11611185293) (lf 6375989263) (lf 3211529)) (node (node (lf 88520954912905) (lf 123158187999296) (lf 88520954912905) (lf 88520954912905)) (lf 12617949332) (lf 122060556427418) (lf 3473717)) (node (node (lf 999903581619609754) (lf 983142) (lf 999903581619609754) (lf 999903581619609754)) (lf 34638576148511) (lf 1013430876934635680) (lf 3342685))) (node (node (node (lf 13221798021) (lf 98966247473176) (lf 13221798021) (lf 13221798021)) (lf 26940786663461) (lf 128107668971721) (lf 130857454665904)) (node (node (lf 10403094675) (lf 16912449571) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 123709085573321) (lf 3293463)) (node (node (lf 102815008792731) (lf 15302418532) (lf 102815008792731) (lf 102815008792731)) (lf 12819341499) (lf 121510733455517) (lf 3326271)) (node (lf 87046201075363972919820312) (lf 4362592317) (lf 129757943210180) (lf 3391845))) (node (node (node (lf 40133315338245) (lf 10469269532) (lf 40133315338245) (lf 40133315338245)) (lf 1044928033423917192) (lf 1695949) (lf 8389501021)) (node (node (lf 86321931657363) (lf 12080037940) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 186923151433748) (lf 3260709)) (node (node (lf 51129505521685) (lf 13422649416) (lf 51129505521685) (lf 51129505521685)) (lf 68723570810925) (lf 1826911) (lf 3408201)) (node (lf 123705863938193) (lf 565315) (lf 57731273269289) (lf 3482023))) (node (node (node (lf 6198790635083801870468) (lf 138548935098396) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 5167947789) (lf 211114554818624)) (node (node (lf 3691241497) (lf 1597494) (lf 3691241497) (lf 3691241497)) (lf 3959857203) (lf 119311307448473) (lf 3195179)) (node (node (lf 121508719730837) (lf 1925206) (lf 121508719730837) (lf 121508719730837)) (lf 139101174472877) (lf 6510338141) (lf 3391829)) (node (lf 55528088969221) (lf 117111747322053) (lf 1958123) (lf 3244411)))) (node (node (node (node (lf 2483101701) (lf 116557896908816) (lf 2483101701) (lf 2483101701)) (lf 30239321546759) (lf 109964519030918) (lf 16040714415)) (node (node (lf 44531361882121) (lf 442403) (lf 44531361882121) (lf 44531361882121)) (lf 1433647) (lf 14966972615) (lf 3260685)) (node (node (lf 972865490711117960) (lf 15772155968) (lf 972865490711117960) (lf 972865490711117960)) (lf 3691405351) (lf 51133398294557) (lf 3408183)) (node (node (lf 35736342749213) (lf 16912449643) (lf 35736342749213) (lf 35736342749213)) (lf 11732417495893667069982) (lf 59930162520133) (lf 3342687))) (node (node (node (lf 581639) (lf 13087473688) (lf 581639) (lf 581639)) (lf 10920940892388331929636) (lf 8560262142083443769480) (lf 811059)) (node (node (lf 29139004465171) (lf 11274838056) (lf 29139004465171) (lf 29139004465171)) (lf 12819226767) (lf 123709085556937) (lf 3244315)) (node (node (lf 102815008776339) (lf 1925187) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 123709890928797) (lf 3440961)) (node (lf 88521357631641) (lf 4362575905) (lf 129757741613220) (lf 3359079))) (node (node (node (lf 22541666230281) (lf 105563585773596) (lf 22541666230281) (lf 22541666230281)) (lf 483373) (lf 1695939) (lf 139104127525053)) (node (node (lf 117110136283283) (lf 109963242962996) (lf 117110136283283) (lf 117110136283283)) (lf 12953460911) (lf 121510599237829) (lf 3211559)) (node (node (lf 51131384569877) (lf 14227783764) (lf 51131384569877) (lf 51131384569877)) (lf 95509714816837451367415836) (lf 52232909938719) (lf 3539273)) (node (lf 123708011454617) (lf 1630403) (lf 66527500509225) (lf 3539315))) (node (node (node (lf 9887797121271134789636) (lf 10603642910) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315267629) (lf 15906513101) (lf 3227907)) (node (node (lf 3691241491) (lf 15033172022) (lf 3691241491) (lf 3691241491)) (lf 1482805) (lf 119311240331416) (lf 3326251)) (node (node (lf 8117414157133615890572) (lf 15033221216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905971869) (lf 12986944728738600452128) (lf 3539285)) (node (lf 88255274378863047984037892) (lf 125907571875973) (lf 13429720636300764741676) (lf 3375485))))) (node (node (node (node (node (lf 548869) (lf 3211649) (lf 548869) (lf 548869)) (lf 125906229469349) (lf 8412634141899923931268) (lf 16980484301)) (node (node (lf 9961593105863934074886) (lf 116558836432926) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315365933) (lf 1695823) (lf 3326211)) (node (node (lf 5838921759) (lf 983094) (lf 5838921759) (lf 5838921759)) (lf 1387141674136125460) (lf 6241869851) (lf 3178801)) (node (node (lf 4228112399) (lf 15301656676) (lf 4228112399) (lf 4228112399)) (lf 9298010295745849426076) (lf 123709890961617) (lf 3359067))) (node (node (node (lf 4630814725) (lf 15771762704) (lf 4630814725) (lf 4630814725)) (lf 88858040197222780681601030) (lf 44535120437257) (lf 15906709713)) (node (node (lf 6493974569610265067656) (lf 14227767331) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3154436111) (lf 8781650092566125265038) (lf 3178773)) (node (node (lf 1269787) (lf 14227767363) (lf 1269787) (lf 1269787)) (lf 4094124083) (lf 51132995575837) (lf 3244349)) (node (lf 35736342732825) (lf 12953575599) (lf 13134568226422340206628) (lf 3514795))) (node (node (node (lf 13356032135) (lf 125354526933016) (lf 13356032135) (lf 13356032135)) (lf 92919941079177) (lf 876621) (lf 8255135803)) (node (node (lf 46730922074117) (lf 123156577386536) (lf 46730922074117) (lf 46730922074117)) (lf 35737416622121) (lf 123709085524113) (lf 3522847)) (node (node (lf 981886983952629915) (lf 16912449603) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860061) (lf 121510330736797) (lf 3260741)) (node (lf 123705863954585) (lf 869299194305052832) (lf 13208364209916567142438) (lf 3244397))) (node (node (node (lf 92919001325703) (lf 10469687324) (lf 92919001325703) (lf 92919001325703)) (lf 1433773) (lf 1053962173398220994) (lf 16040845503)) (node (node (lf 117108257235077) (lf 12080431156) (lf 117108257235077) (lf 117108257235077)) (lf 106114751766673) (lf 118761551593620) (lf 3375401)) (node (node (lf 103914654638235) (lf 15772319828) (lf 103914654638235) (lf 103914654638235)) (lf 103916399665309) (lf 15101321423) (lf 3293515)) (node (lf 417827) (lf 46734143692805) (lf 128108407095464) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 86871082516496) (lf 1204357) (lf 1204357)) (lf 810742502202318980) (lf 56630687899719) (lf 9298226494919463764140)) (node (node (lf 113809185431687) (lf 10604036126) (lf 113809185431687) (lf 113809185431687)) (lf 11879686285) (lf 7449731143) (lf 3547567)) (node (node (lf 2214797333) (lf 109964048269376) (lf 2214797333) (lf 2214797333)) (lf 103915996881045) (lf 14967087323) (lf 3309875)) (node (node (lf 122608365592731) (lf 138553766936676) (lf 122608365592731) (lf 122608365592731)) (lf 35738356211759) (lf 1013431976714764448) (lf 3244381))) (node (node (node (lf 11074117765) (lf 86871619387416) (lf 11074117765) (lf 11074117765)) (lf 96218610196615) (lf 12101532530700077006856) (lf 130857723297968)) (node (node (lf 3422724115) (lf 835619) (lf 3422724115) (lf 3422724115)) (lf 7449468943) (lf 12396644407632502292552) (lf 3211543)) (node (node (lf 10404369013426366930962) (lf 15033172035) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 3959840795) (lf 139103322218715) (lf 3162431)) (node (lf 35736342700049) (lf 864796144299262110) (lf 130307766132901) (lf 3309923))) (node (node (node (lf 40133315338247) (lf 10201530392) (lf 40133315338247) (lf 40133315338247)) (lf 792726454291169416) (lf 745539) (lf 8389615709)) (node (node (lf 46732801187861) (lf 15771959336) (lf 46732801187861) (lf 46732801187861)) (lf 26941055115281) (lf 1744981) (lf 3326241)) (node (node (lf 33537051025429) (lf 123158724870216) (lf 33537051025429) (lf 33537051025429)) (lf 35738221912093) (lf 9298167940976811344028) (lf 3227975)) (node (lf 106113677893785) (lf 106115624206496) (lf 57731273498665) (lf 3244399))) (node (node (node (lf 92919001391241) (lf 10469859356) (lf 92919001391241) (lf 92919001391241)) (lf 1925295) (lf 7315529805) (lf 8389402689)) (node (node (lf 6641530511650192507012) (lf 138550545711156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460881) (lf 188022797295686) (lf 3506473)) (node (node (lf 121508719730843) (lf 15301640278) (lf 121508719730843) (lf 121508719730843)) (lf 106115557138589) (lf 14966972575) (lf 3293521)) (node (lf 55528357437477) (lf 97926090784102505085681668) (lf 876643) (lf 3162491)))) (node (node (node (node (lf 1597587) (lf 9664225296) (lf 1597587) (lf 1597587)) (lf 30239724216359) (lf 98531217785703672605851654) (lf 1958095)) (node (node (lf 113811198697607) (lf 138549069316126) (lf 113811198697607) (lf 113811198697607)) (lf 15906218149) (lf 14027448519) (lf 3326217)) (node (node (lf 119307817394325) (lf 125357211287616) (lf 119307817394325) (lf 119307817394325)) (lf 12148048020) (lf 1810525) (lf 3506485)) (node (node (lf 999903581619609742) (lf 16912449638) (lf 999903581619609742) (lf 999903581619609742)) (lf 34638307647519) (lf 6913040483) (lf 3211615))) (node (node (node (lf 73735) (lf 10200989720) (lf 73735) (lf 73735)) (lf 22542605918217) (lf 8560262142083443769540) (lf 129757943038128)) (node (node (lf 10335977619) (lf 98967321215016) (lf 10335977619) (lf 10335977619)) (lf 16040468655) (lf 14027448521) (lf 3408153)) (node (node (lf 120407194837147) (lf 835651) (lf 120407194837147) (lf 120407194837147)) (lf 12685107355) (lf 139103053766813) (lf 3350935)) (node (lf 87046201075363972919820304) (lf 4362592305) (lf 129757943210148) (lf 3457381))) (node (node (node (lf 22541666164741) (lf 92369446043676) (lf 22541666164741) (lf 22541666164741)) (lf 1044931881915957384) (lf 1679555) (lf 8389369917)) (node (node (lf 99516071190675) (lf 105565196386356) (lf 99516071190675) (lf 99516071190675)) (lf 97318524493969) (lf 186922681532436) (lf 3309861)) (node (node (lf 51131384602653) (lf 15772221512) (lf 51131384602653) (lf 51131384602653)) (lf 68723570810909) (lf 53332690034775) (lf 3424585)) (node (lf 123708011454621) (lf 581699) (lf 66527500738633) (lf 3359091))) (node (node (node (lf 24740957921293) (lf 10603487262) (lf 24740957921293) (lf 24740957921293)) (lf 3288703013) (lf 7315628109) (lf 3162371)) (node (node (lf 5838725145) (lf 13422362678) (lf 5838725145) (lf 5838725145)) (lf 3557187603) (lf 123709622395033) (lf 3244331)) (node (node (lf 6936696433977169445004) (lf 983126) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472861) (lf 53332690051105) (lf 3424597)) (node (lf 55528894341157) (lf 125907840344261) (lf 1941613) (lf 3277179)))) (node (node (node (node (lf 4630585349) (lf 9664380944) (lf 4630585349) (lf 4630585349)) (lf 56628540153895) (lf 113263053914246) (lf 16040960209)) (node (node (lf 26940249612297) (lf 12885426211) (lf 26940249612297) (lf 26940249612297)) (lf 3288719399) (lf 16040714439) (lf 3211535)) (node (node (lf 118757994471572) (lf 12885884992) (lf 118757994471572) (lf 118757994471572)) (lf 4228309031) (lf 53332555767885) (lf 3473719)) (node (node (lf 53328528793629) (lf 16913358972) (lf 53328528793629) (lf 53328528793629)) (lf 11732412989545260630046) (lf 55531981545509) (lf 3375457))) (node (node (node (lf 11208302727) (lf 109961363914776) (lf 11208302727) (lf 11208302727)) (lf 10920940888539839889416) (lf 8560262142083443753096) (lf 203417839222834)) (node (node (lf 46731190509587) (lf 13087604776) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 14027432137) (lf 3277083)) (node (node (lf 120407194820755) (lf 1597547) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026805) (lf 139103322218701) (lf 3522881)) (node (lf 106113677910173) (lf 4362477601) (lf 56631493189671) (lf 3408231))) (node (node (node (lf 40133852274697) (lf 10469531676) (lf 40133852274697) (lf 40133852274697)) (lf 876589) (lf 1794255) (lf 16980476124)) (node (node (lf 86321931657349) (lf 116560312827956) (lf 86321931657349) (lf 86321931657349)) (lf 11879702673) (lf 121510599237781) (lf 3227943)) (node (node (lf 85837127663781805736280084) (lf 123159530176596) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 95509714830349899516968988) (lf 52232641437727) (lf 3162443)) (node (lf 7084274890716363292816) (lf 1613893) (lf 15638241481) (lf 3252619))) (node (node (node (lf 112710479093893) (lf 105563719991326) (lf 112710479093893) (lf 112710479093893)) (lf 4094009381) (lf 14832738501) (lf 3252619)) (node (node (lf 5838725139) (lf 15301640246) (lf 5838725139) (lf 5838725139)) (lf 33538661834773) (lf 123159866572952) (lf 3391789)) (node (node (lf 1302559) (lf 15033262176) (lf 1302559) (lf 1302559)) (lf 139100905906333) (lf 123710025212113) (lf 3359063)) (node (lf 88255274414894044026257412) (lf 125908377247941) (lf 13429788191944845393964) (lf 3391869))))) (node (node (node (node (node (lf 155655) (lf 3342721) (lf 155655) (lf 155655)) (lf 125905424130181) (lf 8412670172895966150788) (lf 16980484269)) (node (node (lf 9961593105864873598982) (lf 10603905054) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 90673421238059478307602444) (lf 5436465223) (lf 3350935)) (node (node (lf 5838921735) (lf 16912449590) (lf 5838921735) (lf 5838921735)) (lf 1387137825643986964) (lf 8255168603) (lf 3211569)) (node (node (lf 6375596047) (lf 15301697636) (lf 6375596047) (lf 6375596047)) (lf 1564735) (lf 123709890896033) (lf 3391835))) (node (node (node (lf 10000343173) (lf 9664659472) (lf 10000343173) (lf 10000343173)) (lf 88859811084653856798556166) (lf 12101532530700077023300) (lf 15906709681)) (node (node (lf 7674638247921714299016) (lf 704547) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449468967) (lf 1712209) (lf 3227925)) (node (node (lf 32437673631771) (lf 14228676692) (lf 32437673631771) (lf 32437673631771)) (lf 8254890043) (lf 68725718556701) (lf 3277117)) (node (lf 35736342732817) (lf 12953575583) (lf 13134550210374361710628) (lf 3539297))) (node (node (node (lf 891803995215036551) (lf 10201382936) (lf 891803995215036551) (lf 891803995215036551)) (lf 128104447402149) (lf 647235) (lf 13946297033705294348346)) (node (node (lf 46732801155093) (lf 125355600674856) (lf 46732801155093) (lf 46732801155093)) (lf 26941189333009) (lf 14027399313) (lf 3178785)) (node (node (lf 981886983818403986) (lf 16913031292) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977645) (lf 139103053717661) (lf 3293509)) (node (lf 106113677910161) (lf 106115624304816) (lf 1908841) (lf 3309933))) (node (node (node (lf 110511187370119) (lf 123155772080156) (lf 110511187370119) (lf 110511187370119)) (lf 1532077) (lf 1679437) (lf 15973728446)) (node (node (lf 117110136316053) (lf 12080472116) (lf 117110136316053) (lf 117110136316053)) (lf 12953460909) (lf 120960574849172) (lf 3408169)) (node (node (lf 103914386186389) (lf 14228062292) (lf 103914386186389) (lf 103914386186389)) (lf 139100906021045) (lf 123710025097375) (lf 3342667)) (node (lf 811043) (lf 55530236715013) (lf 1925227) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 98965710602256) (lf 1597573) (lf 1597573)) (lf 1026915284316102788) (lf 47833655336967) (lf 1957999)) (node (node (lf 96217938927759) (lf 10604077086) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 5302181903) (lf 3383707)) (node (node (lf 1677893641) (lf 116561118134336) (lf 1677893641) (lf 1677893641)) (lf 103366241058964) (lf 14832853147) (lf 3375413)) (node (node (lf 855771900802187406) (lf 876646) (lf 855771900802187406) (lf 855771900802187406)) (lf 35738356211743) (lf 1013431976714698912) (lf 3277149))) (node (node (node (lf 11074183301) (lf 10200834072) (lf 11074183301) (lf 11074183301)) (lf 11678310534) (lf 114912455614601) (lf 1071986469257216176)) (node (node (lf 221203) (lf 1925155) (lf 221203) (lf 221203)) (lf 91277957943850287122137102) (lf 12396576851988690042896) (lf 3227927)) (node (node (lf 10404369013426501148690) (lf 15033983072) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8254873627) (lf 123709890977949) (lf 3211583)) (node (lf 53330676293657) (lf 1581121) (lf 128108474179749) (lf 3342691))) (node (node (node (lf 40133852209159) (lf 138548666662936) (lf 40133852209159) (lf 40133852209159)) (lf 1044931881915957412) (lf 876635) (lf 8389615677)) (node (node (lf 46732801122309) (lf 11275272232) (lf 46732801122309) (lf 46732801122309)) (lf 35737416572945) (lf 51132995510293) (lf 3178789)) (node (node (lf 51129237069845) (lf 125357748158536) (lf 51129237069845) (lf 51129237069845)) (lf 68723839311901) (lf 9298167940976811278492) (lf 3342663)) (node (lf 123705863938201) (lf 106115489988768) (lf 66527500755017) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 15771861020) (lf 110511187435657) (lf 110511187435657)) (lf 1925307) (lf 6241755205) (lf 8120967233)) (node (node (lf 7822230220957683957892) (lf 12885426230) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7084346957107568115856) (lf 123709622493385) (lf 3522857)) (node (node (lf 103914654638229) (lf 835670) (lf 103914654638229) (lf 103914654638229)) (lf 139101174472885) (lf 1008928926708908190) (lf 3342673)) (node (lf 29139809902597) (lf 97926681079912863791333380) (lf 1007723) (lf 3187075)))) (node (node (node (node (lf 106662426886276) (lf 13087408144) (lf 106662426886276) (lf 106662426886276)) (lf 25841275035655) (lf 113812943986823) (lf 1958063)) (node (node (lf 927837190414786694) (lf 11274616867) (lf 927837190414786694) (lf 927837190414786694)) (lf 12684992653) (lf 14966989007) (lf 3178765)) (node (node (lf 119307817394313) (lf 12885737536) (lf 119307817394313) (lf 119307817394313)) (lf 103366241058964) (lf 53332555817045) (lf 3522869)) (node (node (lf 1318945) (lf 983147) (lf 1318945) (lf 1318945)) (lf 11732417495893935570990) (lf 106993846205060452603936802) (lf 3277151))) (node (node (node (lf 4764803079) (lf 105563317338136) (lf 4764803079) (lf 4764803079)) (lf 26940786663433) (lf 8560226109437932765320) (lf 1007715)) (node (node (lf 1220629) (lf 11274731560) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 15101206735) (lf 3522841)) (node (node (lf 120407060603027) (lf 1597542) (lf 120407060603027) (lf 120407060603027)) (lf 12819325083) (lf 123709890928845) (lf 3375425)) (node (lf 87046201075363972919787536) (lf 35738221944865) (lf 1062977070777794724) (lf 3506533))) (node (node (node (lf 40133852209157) (lf 98966515908636) (lf 40133852209157) (lf 40133852209157)) (lf 1044931881915941000) (lf 1794253) (lf 68726792364093)) (node (node (lf 117108257235091) (lf 12080144436) (lf 117108257235091) (lf 117108257235091)) (lf 11879702697) (lf 1531274456545656852) (lf 3326245)) (node (node (lf 33537050976269) (lf 13422755912) (lf 33537050976269) (lf 33537050976269)) (lf 68723570745373) (lf 53332690001999) (lf 3457353)) (node (lf 106113677861009) (lf 811075) (lf 66527500738601) (lf 3391859))) (node (node (node (lf 42333143965709) (lf 92369580261406) (lf 42333143965709) (lf 42333143965709)) (lf 4094042157) (lf 14027432133) (lf 3187075)) (node (node (lf 5838675975) (lf 14227767350) (lf 5838675975) (lf 5838675975)) (lf 3959873587) (lf 123159866671304) (lf 3260715)) (node (node (lf 8117288054694580748428) (lf 16912449622) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103915996946589) (lf 6510338129) (lf 3473749)) (node (lf 55528894275589) (lf 125908377215173) (lf 68726792429645) (lf 3309947)))) (node (node (node (node (lf 4630618117) (lf 123154966773776) (lf 4630618117) (lf 4630618117)) (lf 56627600613383) (lf 1646665) (lf 16040960177)) (node (node (lf 82209907356971112272592904) (lf 548899) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 4228259887) (lf 16040845519) (lf 3244303)) (node (node (lf 118757524668552) (lf 138551351017536) (lf 118757524668552) (lf 118757524668552)) (lf 1396149973036711974) (lf 68725987057749) (lf 3522871)) (node (node (lf 35736342749201) (lf 16912449656) (lf 35736342749201) (lf 35736342749201)) (lf 106115691405471) (lf 57731139018789) (lf 3408225))) (node (node (node (lf 13355786375) (lf 116558433779736) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331929608) (lf 647245) (lf 25233924200)) (node (node (lf 46732801122323) (lf 109962437656616) (lf 46732801122323) (lf 46732801122323)) (lf 16040452239) (lf 15101206733) (lf 3326235)) (node (node (lf 120409073901723) (lf 1925315) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026781) (lf 123709890863261) (lf 3547567)) (node (lf 123705863954589) (lf 11806208975238779502624) (lf 13208364209916567371846) (lf 3457383))) (node (node (node (lf 40134926016521) (lf 13087506460) (lf 40134926016521) (lf 40134926016521)) (lf 483375) (lf 1925327) (lf 16980476092)) (node (node (lf 99516339658901) (lf 12080300084) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 121510330671253) (lf 3260711)) (node (node (lf 85837127663781805736280076) (lf 125358553464916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115557187765) (lf 12913153249393756454942) (lf 3195211)) (node (lf 8265006124671624773776) (lf 46734412161093) (lf 15638241449) (lf 3375481))) (node (node (node (lf 918828891648401540) (lf 10603749406) (lf 918828891648401540) (lf 918828891648401540)) (lf 3020201997) (lf 15906480325) (lf 3260675)) (node (node (lf 5838921747) (lf 835638) (lf 5838921747) (lf 5838921747)) (lf 29140480991253) (lf 1794139) (lf 3522861)) (node (node (lf 6375612447) (lf 15772418144) (lf 6375612447) (lf 6375612447)) (lf 7084401006900703232156) (lf 123710025212065) (lf 3408215)) (node (lf 99517413531813) (lf 117111747289221) (lf 16980484325) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b2323c5ef0c8d 0x155c27649a1881a 0x151c43849a38822 0xe841d28270934b) (w 0x1ece3ff87b2934f 0x26a617880c70609 0x1df24d5c36d0625 0x26be3a889ad9006)) (q (w 0x1ff24d8c8030e31 0xafc04b47fd8ffe 0x20404680a69367 0xc4202408188ca) (w 0x197427084e30bfe 0x58c0598140811b 0x5ec19a8148814f 0x304182416382ee))) (q (q (w 0x1b7e3e786de936b 0x26de47685ff11c5 0x26e64b485ff12bd 0x260c48f81cb1129) (w 0x26f60e281209377 0xe7e1cf83a304e1 0x16fa1d1c1c30241 0x13cc4b349bf8b2a)) (q (w 0x255a4e0c84d12ae 0x21344e1c98109ea 0x271e07384e2938b 0x1df63be88030ee1) (w 0x1d7a4e4c7ff0e71 0x70c44449cb8fe2 0x130c2c449cd83b6 0x27461d3818e939f)))) (q (q (q (w 0x274e46084f11189 0x13524eac36f0cc1 0x18f23bec4ed0efa 0x16323eac68f0faa) (w 0xde433049d78ad2 0x2534279895c93b3 0x13d4278894893b7 0x13d44a549db93b6)) (q (w 0x26c438749dd92d6 0x1ffc3b949df863e 0x243a4f1c79f13c3 0x16ca4f2c90d09e6) (w 0x1e943d149e78bc2 0xefc4e487108f47 0x1424197812e9393 0x27a612f812e8a13))) (q (q (w 0x27423bac7e50ee9 0x278c2bd49d18386 0x243427a891293c7 0x220c27a888893d7) (w 0x23d427988f693db 0x27c62e4897893df 0x4224f9c1cd10a1 0x6ec0c746ad8d5a)) (q (w 0x27d616f8270831f 0xaa615482a5063d 0x6424fbc2e9079d 0x1c6418f49f98376) (w 0x27f6261859293f7 0x27fe43084f510cd 0x259a500c2f1060d 0x198a501c8eb01ce))))) (q (q (q (q (w 0x1a0c3594a058bfe 0x1a2e34586c08d07 0x114437c87990ec9 0x185c13846b384c6) (w 0x1b061b183730be6 0xc4a503c65f0c5a 0xba41e34a0981b6 0x283630b862c9417)) (q (w 0xe9c1e64a0f8bfe 0xcec3304a118386 0x98c34386fa9427 0x73406f88d48df7) (w 0x277e4ef8a00942b 0x285e38887ff0fc1 0x215c50cc9d510e5 0x277a50aca1510b6))) (q (q (w 0xe9c0ca49df85e2 0x287631d85a69437 0x21da50fc37b0cc1 0x1f743574a21820a) (w 0x288e2a384e28d5f 0x1c42512c28904e1 0x250c00b4a278ffe 0x28a630286629287)) (q (w 0x1e9438a4a2b8a92 0x28be1838a2d8ef2 0x28ce1788a3189aa 0x28d63da87d30eed) (w 0x287a51bc5a709aa 0x1e943bc4a398a8e 0x23840ed88d48ef3 0x25ac0ed89109477)))) (q (q (q (w 0x28fe1748256947b 0x29060e781cd1225 0x290e0e781bb1111 0x1f8a522c5f50cc5) (w 0x27843f047e38fca 0x1632524c4d5148f 0x1eea525c1c50a72 0x17fc3154a4d9006)) (q (w 0x29460e18118949f 0x98a529c5ff0c59 0x14e433046f98df2 0x7142b4859094ab) (w 0x29662a08a1e94af 0x126c286847d08c9 0x144a52dc5910b26 0xba41e64137826e))) (q (q (w 0x72c2b48a1a94bb 0x73406f81229437 0x2206440801694bf 0x29862f182e904a9) (w 0x298e0e68375079d 0x1b9a532c06f0235 0x8ec533c7110ffe 0x1ba43f2873a94d3)) (q (w 0x29ae1fb85b88dd3 0x272e22889cb0f95 0x19ea3aac7e50ea9 0x2437a87e58fba) (w 0xd9c1bc827094db 0x243f2876094df 0x9411e47e588a2 0x29ce178830294e3)))))) (q (q (q (q (q (w 0x1d4a53ac7dd0ec1 0x29de21387730ffe 0xc7a53cc33b0625 0xdf41384a7b85e2) (w 0x7c42d34a7d86d2 0x1a16343868494ff 0x1a1e344877309a1 0x134a344c1f10475)) (q (w 0x2432540c521019a 0x18aa541c91507c6 0x1834542c633051e 0x1e943ac4a878c56) (w 0x10ac376c6ed0eb3 0x1a3435b47a5847e 0xf341b8839e8d6f 0x1342544c1bd079e))) (q (q (w 0x30c42b4a8b87c6 0x1dd63ba8800951b 0x22400c1bd0791 0x27ea33dc67d0cf6) (w 0xf8c430467d8d1e 0x129c315468f90d2 0x18cc23d860c93f7 0x4cc0c94a8f8c5a)) (q (w 0x236c1f188e29523 0x23f41f188f49527 0x1bbe34686ee952b 0x1c5a38fc68d0e3d) (w 0x29b4131468d8d1a 0x1bd637a82628e2f 0x442536c0610851 0x1d842284a97832e)))) (q (q (q (w 0x2a661af82708ec3 0xd961bb836504e1 0x2a6e2b581350a25 0x1c4638887ff0d69) (w 0xc4a54ec7b30ea5 0x31c1834a9f8522 0x1d5e3e987569543 0x1ad2546c0c71519)) (q (w 0x1ad608884d513c2 0x19d633b86750011 0x1baa33bc52109a5 0x79455046eb8fa6) (w 0x16c40e4aa383c2 0x2a9e07a887a954b 0x1b9235cc7ef0d71 0x1c6638c8aa99006))) (q (q (w 0x134a054c06d0151 0x1c40914aab816e 0x2a661b58a98955b 0x8ea054c2eb0151) (w 0x18ec2d24aaf8dde 0x11ec3164ab1860e 0x149c2694ab38c66 0xf2430589a6956b)) (q (w 0x197a55bc36f0cbe 0xb6c1e6428f851e 0x49c09486b29573 0xf3c144830e9577) (w 0x18402d8818957b 0xdbc4ce8a98957f 0xd841b882709583 0x2b0e17383ce86c3))))) (q (q (q (q (w 0xc42562ca8309a9 0xf3a563c267041e 0x1ffc3de4ac983aa 0x2b2e54e84288f7b) (w 0x10a2566c4c30879 0xdac56149af935e 0x2b3e25d85929587 0x1dd432c4ad18a7a)) (q (w 0x2b4e51a85a28eeb 0xf241e782e7073d 0x1efe3e987be95ab 0x170c3b9c7bd0ee5) (w 0x16423dec4d30b2a 0x14fc2c94ad7896e 0x2aa43dd4ad9897e 0x135e51684d68f77))) (q (q (w 0x1ed2554c6530b51 0x145433047b58fa6 0x4cc19c47d389a2 0x176c2e8895095b7) (w 0x2b7e2ff865e95bb 0x2892570c65f1339 0x2ad44384a258566 0x1392571c0b701be)) (q (w 0x269c55c4ae581ce 0x177426186329573 0x1a16342800895cf 0x5740b080751575) (w 0xaf43184ae98332 0x10b2575c2db079a 0x16542e04aed80be 0x2a7e54f831495df)))) (q (q (q (w 0x170a39ec73f0e79 0x2bce2068af18b2a 0x2bd632e85850c61 0x72c57bc39f0799) (w 0x2bee29c84e295f3 0x2bf61b9836304e1 0x2bf257fc0cd1569 0x1cfc3624b0185b6)) (q (w 0x2c0e49b84648d8b 0xfbc2288a750e85 0x2254082890694eb 0x2c1e1b78312960b) (w 0x2c26446810511fd 0x2c2e4ac83e31319 0x2c360168293041d 0x10724d9c4a31365))) (q (q (w 0xf6c20c441d87b6 0x101e1ec84068833 0x1012201c3d90805 0xf6c20d440587b2) (w 0x18362f8860c8837 0x17f24d5c0df1355 0x17a42fd45fd8bd2 0x8a60f182288bf7)) (q (w 0x8aa112c1e30449 0x78c113422b83c6 0xbe60f282f8844f 0xfba1f8c3d307e1) (w 0xf5420a43ef87a6 0x7e60f081f8882b 0xfb2309c5eb0c25 0x17ac30843ed87a6))))))) (q (q (q (q (q (q (w 0x165e2f685968c23 0x7f20fdc1e103f5 0x172c57941fd83c2 0xa3e1bc828e95e7) (w 0x23ba52dc3d914b5 0x11840464b0f81f2 0x2060098080811b 0x22340c6810011)) (q (w 0x19fc00446798cf2 0x19fe37882628013 0x98a378c6f304c5 0x1bf414342638dee) (w 0xa1e37f82868de7 0xaba37bc701055d 0x1c2c17c42af8e06 0xbe638682f88dfb))) (q (q (w 0x1142198c7210661 0x1d7c22846ff8eba 0x1c0e3b184508e03 0x1142385c76508a1) (w 0x1e1428544518ece 0x142e3c3850a8e1b 0x165a390c7ab0b2d 0x1eb42cb475d8f5e)) (q (w 0x165e3d485968ebf 0x18f23b1c7d70c79 0x1f6431e47658fb6 0x1d9e3fa86468c7b) (w 0x191a3c2c7f90c8d 0x1fcc32347878fee 0x191e3f686468f53 0xcc237bc8030ded)))) (q (q (q (w 0x200c38643319006 0x1bce3ff86f28e1b 0x1d8a285c7ff0a15 0x1cfc36147638ffe) (w 0x1a8e39f86a28d87 0xaba143c73f050d 0x1fbc39642af8e7e 0x1b663f786d88e5b)) (q (w 0x19fa39fc7ef0e95 0x1fbc37f467f8fde 0x165e3f785968dff 0x1b42323c7ef0c8d) (w 0x1fc43c546d18fe2 0x19e63f886788e97 0x1c02378c7f10de1 0x1f7435347018fe2))) (q (q (w 0x1b763ee86dc8d4f 0x1d323a1c7dd0e85 0x1f74390474d8fba 0x1b4e3e786d28e43) (w 0x1a6a3a2c7cf0e89 0x1f3c004469b8f9e 0x98e3e782628013 0x1aaa381c7cf0e05)) (q (w 0x1e643a346ab8f32 0x1db63cc876c8e8f 0x1a023c5c7990f21 0x1e6438546818f32) (w 0x1cce39a87328e17 0x1b5a350c7350d41 0x1cd435f46d78e6a 0x1b8e39a86e28d7f))))) (q (q (q (q (w 0x1caa34ac7350d29 0x1cd4366472b8e6a 0x1cd649f80168d9b 0x5a22dc45b002d) (w 0x228400b43d987b2 0x1e6649e80168f23 0x5a1e8c3d1002d 0x115400b43db87b6)) (q (w 0x1186230801688ab 0x5a3d5c8bd002d 0x248c00b47ad9266 0x1f3e49380168f5f) (w 0x5a3ebc90b002d 0x24ac00b47d9928e 0x1f7647980168fb7 0x5a3f6c937002d))) (q (q (w 0x24bc00b47ef9076 0x1fce46c80168fe3 0x5a3fac817002d 0x54232401790be) (w 0x3e0078464802b 0x1d72009c01308c9 0x79c3af446583ce 0x165e0f385968ebb)) (q (w 0x232390c1e70e41 0x2c040408d88ae 0x1d7e31d83068103 0x16a23fbc1f11561) (w 0x287418147f983e2 0xfdc21e47ff83e2 0x83a401c4c30bba 0x205e18a8a9f0052)))) (q (q (q (w 0x1ffe51387b30ffd 0x3c00980151285 0x81418a483b9332 0x180425f862a90bf) (w 0x15842b280129143 0x236614c8660917b 0x1392479ca170609 0x292431f490b87ba)) (q (w 0x178c21d4923819a 0x11c435949278986 0x16942d385e904f6 0x236c20688e49257) (w 0x24ce1018314925f 0x24de2b284b70b11 0xf3249ec3dd0b45 0xf74273493f874a))) (q (q (w 0xbe0178310928f 0xacc1388a17958e 0x2c1c1e783c9051e 0xc3c586817a851f) (w 0x86410f8716943b 0xa3e1b7828e9493 0x9c250bca170625 0x4aa16cc2e505b2)) (q (w 0x87457740af815e 0x78c0f0823a8257 0x266416c882685cb 0x204448182d89563) (w 0x222c0e38820958f 0x20440e888589043 0x2c4e05b84d49623 0x291258ac22b0475)))))) (q (q (q (q (q (w 0x97c1cd4b178a2a 0xe9c43d43998732 0x2c662cd87d48737 0x170a58dc5151555) (w 0x14c441d4b1d843a 0x2c7e32f86610902 0x3c00980150fad 0x2c8e1d383ca9643)) (q (w 0x7460e881bd1019 0x197a592c3d309a1 0x181c4d34b278c0e 0x2cae0de8b229653) (w 0x2cb637f87c30bf9 0x2cbe2f4827b08da 0x16a2596c5e91659 0x1bfc3b44b318046))) (q (q (w 0x2cce13d85fc8ed3 0x8c1f686850e91 0x7a418b4b3587a6 0x2ce62f685a4966f) (w 0xf1259dc63b0b85 0xc7a59ec39b06da 0x78411e4b3f853e 0xfa43434b4183c6)) (q (w 0x71e0e38b228d0f 0x2bba5a1c03b0b85 0xc5a5a2c2a1053a 0x3140884b4786de) (w 0x1ed43f34b4980aa 0x165431f85a51697 0x2d3e560830e969b 0x21ca5a8c4910b7d)))) (q (q (q (w 0x2d0a5a9c36f06da 0x1adc3f54b438072 0xfb623483ec96ab 0x2ca25abc387063d) (w 0x2d6632f8b298be2 0x62a5adc5950b45 0x7cc5984b5d825a 0x2d7e53783169663)) (q (w 0x16a25b0c36f0cbd 0x1f225b1c46f08ea 0x2d962f48b330df6 0x2d9e4cd89d51231) (w 0x168a5b4c4cf1669 0x16545a14b6b88ea 0x2dbe030842a96db 0x83a59cc5e91671))) (q (q (w 0x8411e4b718c0e 0x5400987ac96e7 0x1d643f44b75801e 0x216c50f891e96ef) (w 0x2dee16d827096f3 0x2c825bec07902bd 0x19a448f4b219236 0x17b42d14b7f8cde)) (q (w 0x11f42a74b818bd2 0x1efc3f34b8389ca 0x2c9a5c2c63f0fcf 0xa5432f437986f2) (w 0x24f649e84e6970f 0x2e2616282cb0df1 0x25ba5c5c66f1221 0x175c333860f0256))))) (q (q (q (q (w 0x3c00987da971b 0x2e325c7c973002a 0x269c2eb88f9170a 0x23e25c6c97306f2) (w 0x2e4e4438b9181e6 0x2e342868b8f0ada 0xdbc4ea865f0902 0x2e2c4b6866912ee)) (q (w 0x2e36336891c9717 0x20ea5cac14d0e19 0x25d25cbc5490a6a 0x1eec11f4b8b9716) (w 0x169431b86588f77 0x1ecc13d827504ee 0xf9c2144b998ffa 0x4ac24685c29737))) (q (q (w 0x2e7610e85950b9a 0x20ea5cfc4a70af5 0x10125d0c4b5097a 0x36c27184e508fa) (w 0x29bc5934ba3801a 0x3c2024ba584e2 0x19f633e86e4974f 0x1ba611f86e9077d)) (q (w 0x170a5d4c37b062d 0x17342ca821d0f76 0x2dee1738b7a8f77 0xf1a5d5c379134d) (w 0x1ecc2d14bad96f6 0x10ec0158434975f 0x2ece06d84e49763 0x2a1a017c02f0625)))) (q (q (q (w 0x150c32e4a878c2a 0x3cc4434bb58c0a 0x2eb650b8bac976f 0x197c0178b710621) (w 0xf842fb85a2805f 0x2dc659289248bef 0x9425dcc47f0809 0x88418f4bbb845e)) (q (w 0x109c4904bbd871a 0x13625dfc3d507a6 0x4225e0c3eb018a 0xc4a358c0090d62) (w 0x12cc2c84bc381be 0x25a5e3c567178b 0x158c0c981910576 0x38c0914bc988ba))) (q (q (w 0xdac55e4bcb80d6 0x17fc32e4abd934e 0x2f3e28a858c979b 0x2f4620683e30851) (w 0xf225e9c6010c69 0x23225eacac3134e 0xfba5ebc8bf0b9e 0x83a5ecc6750e82)) (q (w 0x16d25edc315153e 0x231a5eec6030412 0x129c3184bdf8bfe 0xdd42a3866097c3) (w 0x3c407b868497c7 0xf742704be588a2 0x199c15a836097cf 0x2a240de83a70792)))))))) (q (q (q (q (q (q (q (w 0x2fae1f18a3697d3 0x13bc5f6c3f709c1 0x2fc6261863497df 0x13625f9cad309a9) (w 0x130c2c844d987c6 0x2fde28084d297eb 0x2fe60f181e5063d 0xf3c1e483371449)) (q (w 0x2fee079887e944b 0x25125fec2f10609 0xc42714bff8cc2 0x76c2c64c0189c2) (w 0x301628f8b249807 0xf42603c4a70b1d 0x28b41824c098166 0x30360668a811817))) (q (q (w 0xe94607c6170ccd 0x199c15f81949823 0x30260728c089827 0x198449d8c1115f9) (w 0x19a44a2850f0a22 0x199c26489b2982b 0x41443f8a1b074e 0x306605b8118982f)) (q (w 0x76c4948c170b1d 0x143c4a08c15125a 0x271a60ac8f10a22 0x3e44944c1789e2) (w 0x18fc2e789349837 0x307e3ef863e983b 0x3054610cc1b1071 0x2bf43304c1591e2)))) (q (q (q (w 0x24c42ea85a29847 0xf5c1e985f50bfe 0x18fc5a585a2984b 0xf4c49a85c9184f) (w 0x17d42ff893107ae 0x30ae2878c298cba 0x2512616c205062d 0x13242c74c2f9856)) (q (w 0x19ac61789409863 0x30564a08c151212 0x24c4617c5d70b4d 0x174449a4c339176) (w 0x2424337892c986b 0x30e63358944986f 0x50c007807d02c5 0x50a03ec93b07a2))) (q (q (w 0x2ffa0b1c1cf038a 0x7140a283350cd6 0x5403e4bff839e 0x10a42ed88ba80fb) (w 0xf4c1ea804900d2 0x12fc25b800e9877 0x13b42a9893b0b1e 0x24244948bff07aa)) (q (w 0x5261ecc15186e 0x154c2c784bf096e 0xf4449d83d509da 0x30dc5ff8929187a) (w 0x251261ecc151212 0x3024278866b15f6 0x1f261fc909186e 0x164c49b8569097e))))) (q (q (q (q (w 0x197203ec93b0b1a 0x1f427a8921184a 0x135405b866b128a 0x27843d98c3f124a) (w 0xf4c5ff8c3d0efe 0x1f661b8909182a 0x2ffe4f087e11839 0x30f64908c25964a)) (q (w 0x145427884f5124a 0x31062b28666987f 0x5419b8c438c2a 0x130c52b8143028a) (w 0x14f44928c251242 0x19ac4a285390a82 0x24a2622c5151276 0xf42623c87f020a))) (q (q (w 0x12dc624c015001e 0x311661f8c449897 0x242460a8c3700fa 0x135e26b830480fb) (w 0x51c19a83370791 0x30de0ed80b302d2 0xc3a626cadf1261 0x76c08e4a25944a)) (q (w 0x313c27a8c3c989f 0xc1261ec9250a2a 0x30dc61e4c51819a 0x4c4583854c986f) (w 0x24a4059810510fe 0x85437b40b3986e 0x1bec45d82a9072a 0x1e1416182e90c1e)))) (q (q (q (w 0xc841a886350c56 0x514606848108f2 0x70c42e854b10fe 0x113449c889f039a) (w 0xbc43ea877b0e3e 0x171c334877107ae 0x2c944f087e10c7e 0x153649689250a2a)) (q (w 0x30445bd8afd1645 0x13b443f85530276 0x25142a68929020a 0xf5405988d70cd2) (w 0x2c943b889ad1276 0x249428a8c37125a 0x1ae03581188167 0xc140a1833b15a9))) (q (q (w 0x248403580b702d2 0x24ec178854d184a 0x1454592877b0d1a 0xdb40a3406b924a) (w 0x80c619454d866a 0x153418781e90416 0xf4403588d701c6 0x2c943bb87b50166)) (q (w 0xf5c1e98925186e 0x2dec508406b8a2a 0x5b4059c1451276 0x4ec6234203866a) (w 0x19a44a240b38166 0x14ec2a3813b925a 0x294443f40b38166 0x1fa43ac81051876)))))) (q (q (q (q (q (w 0x175462689448a9b 0x80c2a6863f0cd2 0x13cc49084f1125a 0x7340e181428407) (w 0xf44101811c8a9b 0x1ac60480b30a9a 0x24a460a807d11e2 0x2ce5bb863e80d7)) (q (w 0xf4c1ea85db0851 0xf4c0f88c2e8407 0x1f8431f454d87ae 0x24d244fc7b30def) (w 0xe9c333860f0b7e 0x13b42ed887f0aa6 0x13cc4948921020a 0x29344d683d707aa))) (q (q (w 0x154c2c749398fbe 0xf5449484f709da 0x20540eb87df135a 0x109c21484a700be) (w 0xf4c1ea841f0bb6 0x294649c87e90eb2 0x2174606c3750cc1 0x24b46028521128a)) (q (w 0x2dc4528892109ea 0x1f844f08939124a 0x29461748a629273 0x3014290894510ba) (w 0x30961748a10980b 0x22ec494810510fe 0x70c08e49399272 0x24a4604810510fe)))) (q (q (q (w 0x14845b84c2f9272 0x76c0e6892d10ba 0xf5458e4c33924a 0x24e408e4c3787ae) (w 0x23c40358c2f1866 0x2c4c03e87e113c2 0x1f844f08c2f124a 0x1ac03e88f107a6)) (q (w 0x11dc24b8c489627 0x13c42c9858d09d2 0x5223bc93b03b6 0x51c0a28c110ada) (w 0x2f8c302833515fa 0x19a44a2865d0cc2 0x302449d8477125a 0x180424f801488ef))) (q (q (w 0x63431a86330292 0x312a0a4c3370b02 0x5242c7818d897e 0x22ec49882e9079a) (w 0x13d449085db0baa 0x5260ed85c71276 0x313c2a980b70ef9 0xf540ed81490b1a)) (q (w 0x3044611414987a6 0x24ec1ea877d0aa6 0x1606334894507a6 0x302649885c91269) (w 0x33442e8375140a 0x25144ea88d70b02 0x24940a4892d0cd2 0x2c4c494863f08ee))))) (q (q (q (q (w 0x1ae035807d182a 0x1f633489d51289 0x18fa0a4c3f709c9 0x1ac6104477986a) (w 0x15a4333406b91e2 0x18542b686668b03 0x182c1b9865e9627 0xcd42a18660982b)) (q (w 0x30be5e689309847 0x24c2619c5410cc1 0x1a343dc4c3b8bfe 0x29960e08a64987b) (w 0x14841e980cd09ad 0x138c23e84e489af 0x2e0e5c184e29897 0x199a626c5d3186d))) (q (q (w 0x24ec0c64c538c2a 0x31563ab8428831b 0x163a62bc569188d 0x14dc2744c5983aa) (w 0x1ae035894098b7 0x163262ec4bf0b25 0x28144984c5f837e 0x14545b84c6186ea)) (q (w 0x440b1819498c7 0x3196032825482c7 0xc12511c0e11445 0x15346304c6786aa) (w 0x1f445d885d11ae 0x2c9428a8c050a42 0x19a44a289e10f66 0x304457e83c880fb)))) (q (q (q (w 0xe9c3bf84ed0aa6 0x19bc484807d0386 0x24ec1ea8669128a 0x1f4082887e80fb) (w 0xf2a03ec9411252 0x1536333865f0c3e 0x70c60883a715fa 0x19bc3348909128a)) (q (w 0x1f7c4d684ed0aa6 0x3192602c93b07aa 0x65445d804105d2 0xe9c0e185c7186a) (w 0x51c61180128083 0x2f8c02085110ada 0x19bc3348909128a 0x4449d8c050c7e))) (q (q (w 0x176c31f4041924a 0xcd42878660980b 0x25145f181410286 0x10433789090cd2) (w 0x44494807d124a 0x106478894100d6 0x308203ec9e118c5 0x51a020c8f10082)) (q (w 0x14e433083351856 0x24b44a0806b0022 0x17546174c238082 0x129c27a8921177e) (w 0x30be0ed858f0b1a 0x4c19b809302c5 0x30bc287853d028e 0x154c3ab810510fe))))))) (q (q (q (q (q (q (w 0xf5426a877d0eee 0x20e400883d31276 0xdbc512416381f2 0x58c05b80cd11ae) (w 0x3e441c893b03b6 0x143c622416390ba 0x7141d58194985f 0x51c0a080910a22)) (q (w 0x4449d833514de 0x217449280cd11ae 0x58c4848c2f0cc2 0x24b449280f91072) (w 0x12fc61580128a23 0x21fc0e2858f096e 0x14443be8553020a 0x20e40b18909185e))) (q (q (w 0xf54611892501f2 0x250403583d31276 0x58e020892d11e2 0x24b40b185411851) (w 0x30e449489410082 0x2ddc10141639282 0x22ec288c5db0c7e 0x13523bec04900ca)) (q (w 0x13c449283d317fe 0x2ffe3be81db1832 0x48260cc2f118cd 0x1df60ed877d17fe) (w 0x13d403381db0241 0x2424610877d1242 0x2504020892d02c6 0x30b2020c8f100d6)))) (q (q (q (w 0x306c478406b86da 0x1df62b4858e82c7 0x30743f0807d1271 0x1f627884f51242) (w 0x154c25381c50b1d 0x4142768bbf10fe 0x1f7c3f489ad0eb2 0x13d449483d50c7e)) (q (w 0x23c40b18839187e 0x30fc5e68c389273 0x242449c85d51262 0x20e427a892100fa) (w 0x249a03ec8f102c6 0xf442018253008a 0x35407180e70226 0x16d42dc847f10be))) (q (q (w 0x19ac4844163840a 0x18aa5ffc1db1273 0x17fc5378bf1056a 0x130c5ff8945140a) (w 0x17c2884c1b9276 0x205460d8921183b 0x1f40b188bb03b2 0x1446030851082c7)) (q (w 0x14462888bef1241 0x2054061805b0d69 0xf4c0df81c910ba 0x14444928bfb032e) (w 0x1ad607988f08a23 0x1ad443f81cb1271 0x8142da85ff128a 0x58c41c85111176))))) (q (q (q (q (w 0x4c0c6416391e2 0x12fc25b8561031b 0x58c49d85930b1a 0x7642c9416380fa) (w 0x17c2538839102a 0x24841018bbf00c2 0x31343e087590407 0x177c49a89211176)) (q (w 0x23c40b185c70bba 0x2e1461b416380fa 0x20e40e2887e8a23 0x1ad649480f9020a) (w 0x21fe26187c18b26 0x21fa49cc5d70c7d 0x20e243fc8f100fa 0x12c42fe805d17fe))) (q (q (w 0x1b5436b876d0f92 0x11062b88441088e 0x164c220820303f1 0x2efc2148281094e) (w 0x1ecc3ac85a70b46 0x175431f87e10fd2 0x58c498887f1242 0xf5c1e9800507aa)) (q (w 0x30e20b1c2fb00fa 0x1f844f08b710a72 0x110635a88f08407 0x2dec54c89a70671) (w 0x10449d82db05ce 0x1ad60098c48888f 0x18d43198481093e 0x22ea43fc50d1276)))) (q (q (q (w 0x171c2ef89350a22 0x15f4223887e8a23 0x111e47881630a22 0xb5c12782b70799) (w 0x22ec10289f71532 0x13244908815183a 0x24ec22385910986 0x23c4288844100fa)) (q (w 0x24ec5378c38888f 0x19ac56f89448afb 0x16422bec2d70afa 0x24ec0c6481590fe) (w 0x14b461c418d896e 0x2efe23c818c90ff 0x110403e857d1029 0x242443f8bbf0a22))) (q (q (w 0x14460b188f1088e 0x11dc101c5150405 0x111c48485111176 0x22f4624444782c6) (w 0x24844a28ad10aca 0x80c31f85d50cd6 0x24ec43f8bbf0b22 0x11de4d383cc8407)) (q (w 0x24ec17485119586 0x154c27689288afb 0x2dc42958bbf0b22 0x1f843ef89e1135a) (w 0x24242be88bb1272 0x110422389310406 0x58c28a807d07aa 0x80e2b38c4682c7)))))) (q (q (q (q (q (w 0x1642220c93b0d69 0x80e5df84410406 0x18fa223c0b70235 0x2b7c604457d948e) (w 0xcec32789450d6b 0x1f543f083050c7e 0x1dec3b889e10d1a 0xf5c1e980b709aa)) (q (w 0x205649288d705e2 0x21740e7854102f1 0x21fe06380cd1072 0x27843f086b50c7d) (w 0xf4c43f84d50d6b 0x205449288d70082 0x135240ac8f102c6 0x22ee1e9887f9816))) (q (q (w 0x73c2a08c570b19 0x31c066883910ba 0x1f440a833b1176 0x58c46b88f105e2) (w 0x15840c64815924a 0x80a0c6c5930b1a 0x76c56c818d0a5e 0x31c066883910ba)) (q (w 0x1dc432787d4831b 0x24240c684d51176 0xf4c40a89450cd6 0x23c4178807d07ae) (w 0x58e492816311ae 0x16320c6cbfb1071 0x158428942038ac2 0x1f02020c041102b)))) (q (q (q (w 0x10449b8441097e 0x632020c8f100fa 0x15942c88bff0396 0x2514220866b1212) (w 0x14e42958537177e 0x58c478807d0082 0x125c24c86668083 0x106020894080fb)) (q (w 0x205a0b1c34b0605 0xdec56f418d80e2 0x17245d7877e8933 0x154c494893509da) (w 0x11044d386150cce 0x14c42fa86071262 0x198432f8adf0a86 0xf5c1e9893b07aa))) (q (q (w 0x12d431947c19282 0x20e617889b4902f 0x179245dc6190c59 0x1f431849218462) (w 0x2bf416d83a51263 0x1f0430a893b0cb6 0x251429885430882 0x24b433786691212)) (q (w 0x1342220c9410082 0x145422089250d6a 0x24b4334894507a6 0x135a35ac9410082) (w 0xdbc42e88d705e2 0x251435a833b06ea 0x23c433786691212 0x24944a08041125a))))) (q (q (q (q (w 0x37c0bc44418882 0x10409d44d7839a 0x1104330413b9282 0x17242d146b58276) (w 0x30ec3e0c3d707a6 0x1dfc49a85f50f66 0x30442a984ed0cba 0x19bc48486b515fa)) (q (w 0x104496893b07aa 0x24a409d84411282 0x4ee06b81488083 0x301a220c6030b6d) (w 0xa9c30946b58aa6 0x249629c84e091e3 0xc52523c5390cb9 0xc408f4ad981ce))) (q (q (w 0x35418a4b718056 0x1c40904baf840a 0x2fc25fdc4f5177f 0x47a5ffc60305c6) (w 0xdb442e418d831a 0x2ec423f8406980f 0x12dc5434bb1886a 0x2c043164a8788a6)) (q (w 0x1f3a580c5ff15be 0x2594009800f002a 0x30261d48ada8f9f 0x2ef41c480ab0e2d) (w 0x8141884c11863e 0x27d616989f49837 0x10f424e803f0839 0x137c2034c1d886a)))) (q (q (q (w 0x8d421444df8062 0x1142610caf3081a 0x83223ac4750a02 0xdec42d4c238066) (w 0x95c15882529853 0x170c15382249857 0x72c5914c2f8b7e 0x2fc0678684986b)) (q (w 0x4c00a87ee986f 0x2d261cc84b001e 0xcdc0a34c3b81b6 0x12cc25d8012828f) (w 0x31161998270987f 0xa66330865d0532 0x13da0a3c1470321 0x311e08c811d00de))) (q (q (w 0xbc417a80250d61 0x1ac626783050616 0x312637c81070d01 0x58a626c4870829) (w 0x1e1a0b1c1e103ca 0x10342e14c578e16 0x24ca0f1c1e703c6 0x19a445440eb81d6)) (q (w 0x31861f185a69267 0x2272631c66b1161 0x38c3c84c678cde 0x2d54088479181aa) (w 0x31a62a9866696ab 0x197a635c57d09a5 0x173c4564c6d8c0a 0x307e4d88c1e98df))))))))) (q (q (q (q (q (q (q (q (w 0x31c608289bd10e9 0x78e4568b8503c5 0x31ce2e385e31146 0x31c437780491681) (w 0x2d0644b863f0fd6 0x226c45385c718e6 0x2d044534c739162 0x4725a0c8b11136)) (q (w 0x21d403281c50f22 0x2d0444d810518e2 0x17244564791914e 0x31c63c888b11683) (w 0x22ac10285ff0b69 0x22b2638cc7318e2 0x31d644b8c738ba2 0x1e46458879118e2))) (q (q (w 0x78a525c5691495 0x13d445188b118de 0x229a3c8c791114e 0x226c3c8882f01f2) (w 0x31be63788a28f23 0x2eb2638c1c30791 0xdbc1e38adf05d2 0x319c4578bab115e)) (q (w 0x1e4645887911152 0x10125d6c38717f1 0x183c6344c678016 0x31e623f840298ef) (w 0x134a63dc1db0799 0x318c4594c7d8a3e 0x3e444d4c638f22 0x32061af8c1a98ff)))) (q (q (q (w 0x229a641c1a30221 0x2ae454c4c8598fe 0x76c55ccbd51586 0x22cc45786691152) (w 0x321441788b10f22 0x184a3c8cc63113a 0xd5442949cb9396 0x79405b80e10612)) (q (w 0x2b0e3c8889903c2 0x22c408e84f11265 0xd54429889d039a 0x78456181630606) (w 0x1e4444c8a27114a 0x31fc417416383ca 0x185440b416382c6 0x24ce2618a56902f))) (q (q (w 0x30742e483f71155 0x31d2456c5c7115a 0x2274456863305d2 0x130c2e388a50cd6) (w 0x13bc63786691152 0x229433488a918de 0x22c40b187e10c7e 0x22b627a893282c7)) (q (w 0x41443a86691152 0x31bc0f149339162 0x78e45889331146 0x226a499c2e90789) (w 0x193426941e383c6 0x1c3c38a87d50ef2 0x78c41780c71546 0x22640f381e502c6))))) (q (q (q (q (w 0x2f3445541638f22 0x2eb444d41e39166 0x2274531885283cf 0xc1c16183b9019a) (w 0x1bbc34682e50606 0x784639863f0fd6 0x22640f281631166 0xb9663f882f0f22)) (q (w 0xecc44e81cd0791 0x226a561c33b070e 0x3344298ac317f2 0x1a3418183071587) (w 0x7840f2863f0fd6 0x214a5d6c7911132 0x1e4444c8a8114a2 0xdd40f383c897ab))) (q (q (w 0x27f627a89fc83cf 0x31ce2ea8c639146 0x334269851503c6 0x22a40ed81e710a6) (w 0x22cc3c8889917aa 0x1c427a8acc83cf 0xf740f185d51146 0x171c26984d50a2a)) (q (w 0x15044fe8c6e83c7 0x78c0668853039e 0x79c44e866f1152 0x22cc1728897175a) (w 0x1e4444c89b102c6 0x214a0f1cc7f105e 0x14542a084d3019a 0x29120f3c7911132)))) (q (q (q (w 0x13d455642e58676 0x46403884f69147 0x78c4584a45823a 0x2ab65ea8c7483c7) (w 0x27d25d6c5db18c5 0x225c53183c9066e 0x22a40f38179175a 0xcde45781cd155a)) (q (w 0x79c0e78c731155 0x79e33788a915be 0x79c05b83371139 0x20bc066833b10a6) (w 0x2a8c18383030c7e 0x7940f1870f0fbe 0x22640b188b303c2 0x20ba0f1c8b10f22))) (q (q (w 0x2a8c18383031586 0x1e4444c81e103ca 0x78c3bd871f0d1a 0x79e51a8a8a83c7) (w 0xcde330854710a5 0xc0c37bca270ded 0x225e37b88b090a7 0x31c444e8349066d)) (q (w 0x78444b83030676 0x58c45981e3114a 0x2fe41c387911132 0xcde0f2810510ea) (w 0x292a44bc1c513ad 0x22cc33788a909e2 0x22c40f188a502c6 0x2bf251ac10510ea)))))) (q (q (q (q (q (w 0x22bc5808adf0c2e 0x227419b85c7115f 0xcde0b188b3146a 0x1a34181833b18e1) (w 0x1e4444c81e103ca 0x1fac5a0863e83cb 0x227419b88ab03ca 0x2fe41c388b1146a)) (q (w 0x796417810510ea 0x22aa19bc4f115f5 0x22742e388af1682 0xcdc454866f0c7e) (w 0x289c3ef8a01016e 0x7840f2871b1362 0x58c45981e3114a 0x20bc3c888991162))) (q (q (w 0x78624b859282c7 0x226a0f1c1db1806 0x13bc2c9416382c6 0x31fc0b141e58986) (w 0x125e51684d282c7 0x2c5a3c8c0b71215 0xcc201482f8676 0x181425f863490eb)) (q (w 0x226e1618a629133 0x164244ec37515bd 0x22a60ec88a58992 0x229a455c3751455) (w 0xf5c3ae416382c6 0x1c861eb87208ebb 0x165a232c3d708c9 0x11f426f459787ae)))) (q (q (q (w 0x4ee279813a89bf 0x2bc2401c4ef1005 0x17245b648a78b92 0x71e17681c6915f) (w 0x11d226bc36d09ad 0x14c404644758bd2 0x22c62e48b4c811b 0x4aa459c45f150d)) (q (w 0x148c343412b8b9a 0x17442eb89848d0f 0x145c28e84509217 0x292e2ca8a7e946b) (w 0x292a53fcadd17ad 0x18fa543c5c9113e 0x2d0c38b48f391e6 0xc0c14f83230156))) (q (q (w 0x1a3453d823b060e 0x874178871f0dde 0x9dc181471782c6 0x1bbc34687170476) (w 0x8ea38bc21d05e2 0x17345a282ab0cfa 0x1a0233ec12b043a 0x169c0118b430156)) (q (w 0x1b9c51387b3060e 0x7c42ca804105e2 0xc1a373c1630b9a 0xbc434687170032) (w 0x19043b247178082 0x169449584711666 0x8ec38b87b90b4e 0x19fc3e186e7047a))))) (q (q (q (q (w 0x17345ce80410df2 0xbc433e8595043a 0x58c09585eb03e2 0x1b9e32287648cfb) (w 0x11c459686430ec9 0x169413d867d0dce 0x10438b87b90b4e 0x8ec09585eb173a)) (q (w 0x165410e85cd047a 0x1d963e686128dcf 0x2f62495c1f7060d 0x28b41854aa382c6) (w 0x197c28a833b09a6 0x150442d4aad8cba 0x2bc629a8a1e9587 0x169a3b9c77315e5))) (q (q (w 0x29343ab87b51842 0x165454587710eee 0x135461b8a349603 0x169a58bc1631516) (w 0x13ea5a0c307187a 0x2d362c6858f0986 0xc8e1918325063d 0x312c01985af0809)) (q (w 0x16fa2d7c0e715ca 0x4ac4624b6d881a 0x2db25d6c8fb12f6 0x26245ba4bd58b2a) (w 0x130c277858896eb 0x3c420887e497af 0x157a3f2c16309da 0x2fe63808bd98f2a)))) (q (q (q (w 0x1144610c51909a1 0x58c3428aa3187b 0x19d435280d09897 0x12242154c6382c6) (w 0x7f2637c40b09da 0xb342584c7384ea 0x31fe2a784e698eb 0x321622a846107b2)) (q (w 0x2ae2643c40509cd 0x39c42f4c89933a 0x118c2028c7e9917 0xdbc27980e708b2) (w 0x10640234c7f86da 0x321a15fc2bf0c32 0x199c2b784570a1a 0x8b415f82c1012a))) (q (q (w 0xdb41b784f3190a 0x3ac63f89f51532 0xf040e18c8b06be 0x321a04ac0e70232) (w 0x30ec0a284570a1e 0x4640e18095028b 0xd7c27980eb01ce 0x321204acc8b06da)) (q (w 0x2bdc0a242bf81ce 0x25408b8065057e 0xdb46458c7f13ea 0x39c1b5836f06be) (w 0x2b8204ac4f301d6 0xc4a08bc5f10cd2 0xc4a04ac0e7012a 0x8b4126414581ce))))))) (q (q (q (q (q (q (w 0x3ac63282be8833 0x48a075c36d06de 0x2e8a091c3c30492 0x81412a80eb00e2) (w 0x3ae07380950246 0x118c13882b9151d 0x8141b7835f1706 0x297c123824303fe)) (q (w 0x2540738ad9048a 0x16ba091c0e70626 0x514075824b14c2 0x25604a8ad90246) (w 0x3ae40681a910a1 0x3ac0ce81a11015 0x3c00a87f481d7 0x1632091c8250026))) (q (q (w 0x41c631414583c2 0x163a0f0c0f901fe 0x163a121c4bf0a7e 0x1fda122c4b30aca) (w 0x1fac3f0868d0f66 0x3112123c0c70c7e 0x5dc0bc82bb052e 0x10520bbc19313f2)) (q (w 0x58c55d42978e9e 0x16be0b18ae8857f 0x19d23fac1631491 0x58c004467582c6) (w 0x19e60b186788013 0x19ea342c1630d09 0x58c340467b82c6 0x1be60b186f88d03)))) (q (q (q (w 0x1bd237dc1630df5 0x58c33f46f582c6 0x1bc60b186f08cff 0x1aca131c16304c5) (w 0x58c5c446b382c6 0x29260b18b6893f3 0x2d9252fc1631669 0x58c5f24abb82c6)) (q (w 0x2b860b18c1095b3 0x30da358c1630d61 0x58c6244ae982c6 0x2bde286856e82c7) (w 0x2cd606980dd1285 0x2d9647e85c911fd 0x62a5b4c67b0f99 0x12ac4144b83810a))) (q (q (w 0x2ba42284b8992b2 0x169423885fc9747 0x2f960f885951496 0xa2614a82890c5d) (w 0x1be435d82ad16b9 0x1a42317c6810cf6 0x1a0436a4b5d8cea 0x140c62b4c1183f6)) (q (w 0x30de4f0876309a6 0x1fc25f5c59517d5 0x25fc00a800f0026 0x181425e862a9877) (w 0x31263428450988b 0x12a6254840b084d 0x20c2564c3611591 0xfb42bd4c579416))))) (q (q (q (q (w 0x154c2bf87411086 0x104c333867509a6 0x4ac2e18af30c1e 0x278452687a301fe) (w 0x18fc3f087df0fd2 0x10418b8841016e 0x65c2ca85cd0a2a 0x137421a457f843a)) (q (w 0x134c3138629107e 0x15fc204883d0796 0x137c2d185c315e6 0x27843d98a4d016e) (w 0x7cc3f087df062e 0x874458863f03d2 0x165442688351082 0x2eac62b88470b9a))) (q (q (w 0x17d44ea85151096 0x2b7c422836f0cbe 0x414416457f86de 0x31961d3883518af) (w 0x93a63fc1f1060d 0x168a642c2550052 0x846084acb9596 0x1192645c303060a)) (q (w 0x3236206840f15d2 0xdfa356c6790d59 0x318a647c26504d6 0x15543b04c918156) (w 0xd246284c938aae 0x32561ef8c4898a3 0x2ad426880cb017a 0x13a264bc40f0816)))) (q (q (q (w 0x32661fc80e509e6 0x18aa64dc2e91199 0x32762f885f30986 0x16d264fc5f10cbd) (w 0x17c422c85b310ea 0x10b4376824090eb 0x3286334899c8ddb 0x117c22c86691875)) (q (w 0xc7a651c99908c6 0x1d3420a4ca5983e 0x2abc3f54ca78ec2 0x15f455a4aaf9272) (w 0x39c06f896510de 0x4144484ca9816e 0xbc410e8ca49957 0x1c6411f4ca58ba2))) (q (q (w 0x29ea38cc21d14f6 0x174464d4cad843a 0x17c41fb85b29937 0x255402f86ec995f) (w 0x117c17681230586 0x16cc1ee845908c6 0x18ac25385b503d2 0x3282376c5f30be2)) (q (w 0x30ec2f8854b0cba 0x3286231845908be 0x30ec650836d022d 0x308c3768c9d195e) (w 0x17c413485b30b6a 0x1164231845f119a 0x87448141179332 0x18fc3f586ef047e)))))) (q (q (q (q (q (w 0x45c2ee895500be 0xbb409188cd0586 0x326c22c846308be 0x240a08bc9891332) (w 0x199c2b489731956 0x32a456044598be6 0x7c44748311062a 0x9b41618aaf03d2)) (q (w 0x240c10e80f91096 0x266446685cd12e6 0x87411f4117822e 0x23cc060886e8ddb) (w 0x26745608c9e9937 0x10342134ac184da 0x45e17481169943 0xa5a5c5cb8b11d1))) (q (q (w 0x45c4c842978d0a 0x16d461185b2822f 0x32a606e81189847 0x1cd606a80e30e69) (w 0xc5a06bc0d707b5 0x19bc4bf4caf8676 0x14042448c489963 0x13b421380ab08d6)) (q (w 0x179c1f184d509a2 0x19ac4ce45e79276 0x146c29287609277 0x1972659c67b18c6) (w 0x19bc4cc4cb58be2 0x32e627588a6996f 0x32ee13e82850b49 0x109c1f188751311)))) (q (q (q (w 0x25944aa87e90eb2 0x103465a85390c7e 0x255425385cf12e6 0x26744bf8c9d0c56) (w 0x17c42f9866b0cde 0x26644c881171236 0x292e1f18a4a90eb 0x18a64ec1ef0481)) (q (w 0x26844b94b5d96ba 0x32f62f986670aa6 0x32fe08b8cb71235 0x2242660c5df10e9) (w 0x199c2b48903071e 0xc7a661c5f3070e 0x1c7c5268b3b9676 0x18fc3f587df198b))) (q (q (w 0x330c4c88903043a 0x25cc20681171236 0x23342ee89551322 0x25fc43a85c71982) (w 0x291c49d4cc1997e 0x45c48d85f1198f 0x25cc07c89029993 0x111e22384d29997)) (q (w 0x14542238cc712c9 0x76427a806f13fa 0x1f844f08ccb1096 0x45c48d85f10c7e) (w 0x9b413482ef0bca 0x179a037c1170b8e 0xf8c01c842900a6 0x2554412840d15e6))))) (q (q (q (q (w 0x33244b285e305d6 0x27844d68a4d0eb2 0x18fc3f087df0fd2 0x25cc43a85c700de) (w 0x26244c88cbf12fe 0x8ea029c9991982 0x26b44d0406f8fea 0x9a62068972822f)) (q (w 0x2c02223c1e90605 0x17cc31645e78ba6 0x1b8243ac0530be2 0x109a65fcc2f0d02) (w 0x197254ec5a3153a 0xc0a660c5f10a82 0xdd464d4cc783e2 0x240a64dc9990676))) (q (q (w 0x267464f8c9b05e2 0x1352560cac111d2 0x2cc2154c9b87c6 0x25cc412840d00ba) (w 0x25542538ca30992 0x26644c885e31582 0x17cc318862d0b8e 0x10aa560c0530be2)) (q (w 0x9a6412805d04d2 0x2e2a651c955094e 0x16c11e81f101f2 0x17742638989104a) (w 0x3cc44849898b8e 0x26244aa8cbd074e 0x1fac3ef86ef135a 0x18b42e386310c7e)))) (q (q (q (w 0x26642f885f300a6 0x240c56088cd043a 0x2cc65149899322 0x26244bf84c30992) (w 0x18b431885c71322 0x266402985f10be6 0xc0a059c84b1236 0xf8c610498985e6)) (q (w 0x2e2e3fa85c29583 0x30860f682cb0481 0x30ba3b4c7690961 0x165445784eb01f2) (w 0x7cc1f585a6915f 0x32f620988a69947 0x13244124cc9843e 0x6be0d781ad12fe))) (q (q (w 0x332e4cc866b0165 0x1fac19d873d077d 0xb3c661863f193e 0x26744cc84c9104a) (w 0x18b42e388cd1996 0x17cc31880b3035e 0x32c442580530be2 0x9a20d7c9990166)) (q (w 0x1d6465884a70992 0x25544c8863f0fd2 0x18b431885c70bc6 0x17c42f980b3035e) (w 0x2ce425899900a6 0x1a120d7c0610859 0x32d2134c0f101ee 0xcec33148258a72)))))))) (q (q (q (q (q (q (q (w 0x278426983050a2a 0x18fc3f587e10d1a 0x212e17889990be2 0x14c2f885f315e9) (w 0x48403287348be3 0x2cea39ac0b3023a 0x330c4c8840d043a 0x29343f5871f1236)) (q (w 0x240c4cc863f0fbe 0x26642f8893a9323 0x1cd446645f19236 0x295c26189551322) (w 0x9b422c83ad038a 0x25fc2f880b304de 0x240c5088caa84db 0x9b6059805304da))) (q (q (w 0xbc46288cc110dd 0x2cc27889651206 0x1fac346893b1236 0x9b4474891b0c7e) (w 0x32aa137c97f1332 0x240c22c85f1874e 0x249a137c97f04de 0x275c448445980e2)) (q (w 0x21bc08281cf0a82 0x20944b2884b019a 0x246c481893b0166 0x266413688e912fe) (w 0x17c41e6426d84de 0x14c13681db1206 0x9b64b9897f0166 0x9b613685c710e9)))) (q (q (q (w 0x1702137c0df1489 0x17c21547358c6e 0x212e2f1862c904b 0x19ea437c0691951) (w 0x32dc1364875820e 0x233627b81209123 0x17cc508856f0ccd 0x2cc029846308be)) (q (w 0x246c2f8826d0ae2 0x17f2029c9031122 0x8f2059c67b0f8a 0x9b60f885950e2e) (w 0x3242029c05312e5 0x1f7c4d684ed0076 0x90222fc0410c7e 0x1342231c01903e6))) (q (q (w 0x140426845f19546 0x17ce3a4845107de 0x25ec4358a591329 0xcb6196870c8e2f) (w 0x19142d187d51492 0x1f242ca87e50bfa 0x26b405c80c504d2 0xfa45b584d08f8b)) (q (w 0x8fc3e287f49123 0x2e4062810f1842 0x23a633589068f8b 0xc9c481c10d077d) (w 0x1ea628387a90656 0xbe419483251205 0x107c3e287a90faa 0xbec3f586ef0e7a))))) (q (q (q (q (w 0x27843d985951122 0x31433d86810fc2 0x18fc3ef8a4d1992 0x2e4061866b0e2e) (w 0x98437e87d48f53 0x243d482618bde 0x165405c80c505f6 0x18fc3ef8a4d1992)) (q (w 0x1ea6061866b0e2e 0x2bbc453848d0c25 0x1f4459988b10466 0x198a481cb450f92) (w 0x251428a85f506f6 0x198e59287c110ba 0x198c3e0c2691205 0x31406187df149a))) (q (q (w 0x27843d985951122 0x30f242ec63f0fc2 0x225248dc74907de 0x130c2c78a1f0ad2) (w 0x184c0cb8859175a 0xca4192825f077e 0x112428187d505f2 0x1a043c987d10a52)) (q (w 0x145417d8a4d04d2 0x1fac39e80f10b2a 0x11bc1e980f50fbe 0x278426a83eb09a6) (w 0x1f5249dc63f0fc2 0x8d457749558a06 0x24ea4b2c5eb1672 0x18fc3ef8a4d1992)))) (q (q (q (w 0x1f942088b509277 0x9a4004826108a2 0x24ec28d80f112e7 0x26b42ca8cc90cd6) (w 0xf4c17d87df149a 0x13541f584d308de 0x24ee31f87e113c2 0x2d3451585671605)) (q (w 0x14c0df837b15e2 0x25fc335899492ff 0x30c24bfc515099a 0x26660e489918ad2) (w 0x694088805b1046 0x25ec446897f10d6 0x3d43f586b71276 0x1f844f084d30a2a))) (q (q (w 0x1f0249dc8b70c7e 0x11bc1e987df149a 0x278426a83eb09a6 0x25ca3e0c63f0fc2) (w 0x3c44b9ca4d135a 0x33243e0851912ff 0xf4c3ef8a4d0b2a 0x13541f584d308de)) (q (w 0x1f0631f87e113c2 0x1c0e381878f0a51 0x2d3249dc10b1275 0x22340e4899d8ad2) (w 0xb3c3e0882312f6 0xbec08584cd1276 0x2784269851501ea 0x14a23e0c63f0fc2)))))) (q (q (q (q (q (w 0x13b41348bf70f26 0x11bc1e987df135a 0x1f844f084d309aa 0x10dc26184f89277) (w 0x11242944a498872 0x69450f886095eb 0x14543f586b70222 0x18fc3f089e109a6)) (q (w 0x13240e485929677 0x19ac5858b3b157e 0x13ec26985150b32 0x3d444184cd0216) (w 0x278426a83e3129a 0x19bc3e0863f0fc2 0x1f0633588d08393 0x2c2a0e4c1c9116d))) (q (q (w 0x16643d488591752 0x19ac0e480c3016e 0x96c2fe88b103d2 0x141c26887d505f2) (w 0x1fac37787c50a02 0x113c13487c90d02 0x30c335866312e6 0x3145268cc90172)) (q (w 0x27843d988910392 0x1f7c17d85950fc2 0x1845e846638c7e 0x198c335885c8f53) (w 0x1fa43ac87a90392 0xd6c1df46638c7e 0x8fc115825f0546 0x1b6c086810f1842)))) (q (q (q (w 0x30c33d86790e4a 0x3dc33580c50172 0x18fc3f586ef0e7a 0x2652151c2fb0082) (w 0x8f40f4886b1752 0x18fc3f586ef021e 0x982392c0c3016e 0x8ac39247c58bda)) (q (w 0x2e406286790db6 0x19ac15180f7058a 0x19bc0e48663126a 0x114456084148547) (w 0x1c9634286638e9e 0x21544628a590f81 0x72615181c90186 0x1144151c3e909a1))) (q (q (w 0x72633781c88f83 0x4ac07f85eb1891 0x72607c81c890bb 0x24d645881e90621) (w 0x14644838a1f10b1 0x278426985150a36 0x30a255fc63f0fc2 0x2cdc2d34b3b86de)) (q (w 0x2dc3f087b3099e 0x18e419682f896a3 0xf2c3138bb0865b 0x15ec0de865f094e) (w 0xe6c47d887b11ea 0x216452c84f911de 0x16642668b3b16a2 0x13b420487e90f46))))) (q (q (q (q (w 0x13e631f87df135a 0x189e320832d0fa9 0x43427c89070a32 0x1a044b98abf0186) (w 0x16543d48ca31122 0x1f7c0e482fb0216 0x1d643f087b313c2 0x3dc078863f0fd2)) (q (w 0x2cec33044f981ea 0x2afe4ea88ee8f53 0x2afa194c32905f1 0x278426985150392) (w 0x26ca5a8c63f0fc2 0x199c09a84c5187e 0x15a450d81930b1e 0x23ec5b5c0530396))) (q (q (w 0x21641cd887b11ea 0x265455a851f11de 0x135428a83e316a2 0x1f844f081c909a6) (w 0x2d4627c80f50c7e 0x8f4120829d0455 0x72459d830e9763 0x2ec40f480c3016e)) (q (w 0x3c406286790db6 0x3dc27c8b51021e 0x2f4631f87eb0dde 0x30a6297853f1641) (w 0xdb443d81c71021 0x123c04f885911de 0x1a1c392807b090e 0x2ec40f68bd1132a)))) (q (q (q (w 0x2436d86970f8a 0x43408786790cea 0x13e45a880c3018a 0x13b407880f701ea) (w 0x1a8c37781c905f6 0x26b43f089e10fd6 0x25fa27cc63f0fbe 0x332427c82fb17ee)) (q (w 0x224465187df149a 0x1f844f087b30b2a 0x296447d47258c7e 0x16c120497f90b2) (w 0xf2c2d082c3158e 0x23ec1b681d50cb2 0x23bc1cd8859120e 0xbe4192832112fe))) (q (q (w 0x140428384d10faa 0x25cc340855501ea 0x224439280c30172 0xbec2ca8cc91946) (w 0x27843f586ef0392 0x29343f087fd0f66 0x13e627c863f0fbe 0x24ec3c4848b0dfd)) (q (w 0x13542378bf70a52 0x1c963f089e109a6 0x134c2ab82691469 0x24ee31f87e113c2) (w 0xc3a27cc4f911fd 0x2dc06181e9180e 0xf5c48484d50b4e 0xf5e3d989e107a6))))))) (q (q (q (q (q (q (w 0x1f841eb80f909f1 0x72645b81c90c7e 0xf5e0ea85411699 0xbe20e4c0f90391) (w 0x1f5427cc1fd04b6 0x1b6c36a85031762 0x1194030840b15b2 0x9a455186790d02)) (q (w 0xf5407b80f101f2 0x25ce23789ad09da 0x2b1e47e849910b1 0x945a483bd0481) (w 0x10345518b51803a 0x1f144b94bd187aa 0x3dc07880f90012 0x25ce4d684ed07aa))) (q (q (w 0x25ca5e8c46f17a1 0x13545878bd116a2 0x1bbc35b82fb09a6 0x13b43f089e10fd6) (w 0x3c431f87df135a 0x9641154b5181ee 0x2ec463981fd047e 0x9f41ce83be97a3)) (q (w 0x31cc0fe825b04b2 0x23bc56388e8873b 0x3e40e48b510186 0x301e1b783ce96a3) (w 0x301a61ec5ff11f9 0x9040cb8c9f8586 0x32a600e80251692 0x1bbc35b840d1546)))) (q (q (q (w 0xf5407b80f10fd6 0x11bc3ef89ad09da 0x1f844f084d309aa 0x32a44b94cab8c7e) (w 0x1bbc35b82fb1956 0x134c26a87df0fd6 0x32a631f87e113c2 0x3c44b9840d1545)) (q (w 0x26b427683d501ee 0x2cf442c497388de 0xb0c4838ab5167b 0x945a48241032e) (w 0x13546548973003a 0x1bbc35b82fb09a6 0x3e43f089e10fd6 0x32a631f87df01ea))) (q (q (w 0x902655c36f166d 0x21640de8cab193e 0x18fc3f586ef10f6 0x27c0e883ca993f) (w 0x90414e82c3010e 0xe6c1b68b37047a 0x1344234847310b2 0x327c4838c4b0a46)) (q (w 0x1f145e8840d0822 0x2434e86db0daa 0x43408786790d02 0x32a405b80c3018a) (w 0x3dc07a83d516a2 0xbec27680f901e2 0x1fac35186ef0392 0x1f7c4d687e113c2))))) (q (q (q (q (w 0x122422841d18c7e 0x2455187c516de 0x3c407c83d304d2 0x2bc1984b5189d6) (w 0x3e41de88ee9897 0x1bbc01282411692 0x134c2378b51003a 0x2fdc3f586b701ee)) (q (w 0x1f7c3f4875903a2 0x278426a82fb0392 0x2cf264fc63f0fc2 0x1bbc12082c3032e) (w 0x241a654c63f0fd6 0x327c6548ab5180e 0x2d2412081970586 0x3d45a8801d004a))) (q (q (w 0x1f7c0e482fb01f2 0x2fdc3f487590dde 0x1fac35b80f703a2 0x278426984d508de) (w 0x23ba64fc63f0fc2 0x324c2948ca98cd6 0x19d43c4867b0186 0x2e43ef80090f8a)) (q (w 0xbec07c80f7018a 0x157a655c63f0a02 0x1404655843f0a3a 0x19e43ca80f503a2) (w 0x3dc64f80c50172 0x90416784b09957 0x11245b788ef073a 0x3d45a88c931546)))) (q (q (q (w 0x1dac397867b09d6 0x1a0436a80090f8a 0xbec07c80f70cf2 0x1e5407a855e8e5f) (w 0x23ba5a8c0f70cf2 0x10fc2218b510cde 0x72465584d10e5e 0x1fac377873d0fbe)) (q (w 0x1fa43ac87e113c2 0x2e406281d10c7e 0x327c087810d01f2 0x6f40ea8888821b) (w 0xb0c59b82408e5f 0x21641b6872f167a 0x1cbe07a80f91926 0x2cde221843f0abd))) (q (q (w 0x19a459ecac7120d 0x1f14086872f166e 0x19e4004867b0f2a 0x1bbc3ef81c905f6) (w 0x2dc0e8863f0fd6 0x3e405c80c50186 0x327c08780f501ee 0x19ac48c40b98082)) (q (w 0x43e3c387d4821b 0x1a0436d86d517a1 0x103448b41c98cf2 0x1bb4639823c83a3) (w 0x1a0414b86d5043a 0x29262ee8a488e5f 0x21a44bc83d71319 0x327e4ea890696a3)))))) (q (q (q (q (w 0x8fa2c5c58b12f9 0x1532655c23d18e6 0x222c4c681bd074e 0x22da2a6cb5310d2) (w 0x2e605c8cb181f2 0x32d600e84231545 0x24ec2ba801d0221 0x135426987eb0d6e)) (q (w 0x15d631f87e113c2 0xd6249dc66911a1 0x7c418582f31976 0xd1c5f24cb791aa) (w 0x32dc46981f10616 0x140c14b85950faa 0x1a0439485290892 0x195c1854cb787aa))) (q (q (w 0x2672660c24703e2 0x21e4470899d837e 0x13341f18cb71982 0x3e43d9868d0216) (w 0x11bc28a80f501ee 0x1f844f084d309aa 0xf5413487c90f26 0x3c43ef89ad09da)) (q (w 0x330e0a5863f0fd6 0x145447e8bcd120d 0x278426980f91997 0x2b62666c63f0fc2) (w 0x102c6668519021a 0x3dc0788cc31546 0x1f7c4d684ed07aa 0x278426984d508de)))) (q (q (q (w 0x1142086c63f0fc2 0x1f843d9829712ca 0x25961ea87df149a 0x234c0f883490615) (w 0x1ecc3468cb711de 0x3dc269846f01f2 0xf5413487c90f26 0x3c43ef89ad09da)) (q (w 0x278426a83e30fd6 0x215a65bc63f0fc2 0x1a3465b8ab51982 0x1f844f084d30fd6) (w 0x2b6265bc10d0c7e 0xf5428d81a51232 0x44442c84ed0816 0x43465b8cb51546))) (q (q (w 0x3c407c87eb0d6e 0x26b427683d501ee 0x134c26a846f0fbe 0x43631f87e113c2) (w 0x9dc1ac82630e4d 0x2354550830b05e6 0x55418547279232 0x1a341de88d50e4e)) (w 0x1f844f084d30fd6 0x393c29d0c7e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(23,1139536062668251304),(32,67),(41,235),(53,8449478080004202143892),(55,3300654586388159899674493626128887334977028100),(62,14027448510),(64,38884340957047103400135936313234882695),(70,1139531116745236680),(74,8265100717857529208985),(83,837758051981418645),(84,7674606730971398152334),(87,1270064574955225115),(89,307042075775561167789715668996),(92,54710091988563471920439321),(107,7859209275848755560580),(117,711654512695975969),(134,2141116562469805941839655444956019780252499972),(135,124836496402922255510093874),(139,1860043277261791305),(145,981897982155816976),(149,13208364209366676987945),(155,999920078253432979),(157,1031441426146336915),(162,1013430876934627488),(163,549711270947254738864305225870),(164,1031443076219478164),(177,2150150839503328814783444000325636),(187,4746633559128757341112566428147860),(198,8412688185644134113428),(199,7010478906672380321934),(215,99135754491495030840434713),(227,106115489849489),(228,3300651863796856685990537217635618789364121604),(232,864738962110472256),(240,26296571794562482897592324),(241,8302025743848468652185),(242,1013430876733251744),(243,1607840598483181641),(252,10773132750418941878276),(253,10773348923201055662084),(254,10773348927599370608644),(257,1013430877136027808),(274,10846928735012546469894),(275,10847144907794660253702),(276,10847144912192706764806),(277,10847144912193109417990),(289,1013431975707672733),(290,1013430876330598560),(291,299614134341569299140057571353),(304,124836348752408469752414226),(305,1806001728584532012),(308,1842020080779730948),(310,589428548463732511108972005697780283940902),(311,67707668133150938658742425),(323,130870204740245898366582796),(324,1071984268623061157),(327,76473192193778621430956192),(331,252563344724350999821138575364),(332,1139539363350700206),(337,1531279404817883213),(340,1396146124410445839),(343,130870278536229392593764366),(351,2150128559605231334346751075393563),(364,1053948428160475281),(370,139102985756733),(380,14905230450026009223186),(401,1396149423549374502),(404,14905252968024146075666),(406,8377635450273033844062937831333906),(408,124826092160020613624643610),(411,1139534415078301844),(432,1053948428361777309),(434,1053946228801650845),(444,16980025517),(460,1432179870104207390),(461,106115690315806),(462,435614272394344895560249314996095111380996),(463,1053948428495978655),(465,972883633055670408),(488,80273342496835),(491,76472860125374143060484248),(492,108311694327940),(493,109411205955716),(502,11953868506667541897220),(503,11953940561512800755716),(504,11953940565911115702276),(513,954875284611965060),(514,1026932878649892996),(515,1026937276964839556),(522,12027736546106405347334),(524,6494042136800291520647),(525,13423403142),(526,13826056326),(544,1044961020786090148),(547,1387199398966370354),(552,15053020595190753755202),(554,112709740839044),(556,8302007721203017785497),(557,113809252466820),(559,2454429081982990209009982887862276),(560,120406322233476),(561,89464348029139843910115333),(562,224307217989731),(570,15053034108739421585474),(571,1053948427489345696),(587,169880721203220),(588,139103590326429),(596,99135754568063921825587268),(619,8117436686676624883865),(620,12544240884268099248148),(623,125359158239381),(636,8194816467083355486296141260275716),(644,1270082716897075218),(645,15385134048311526514714),(648,1053948427824922784),(678,564567760418380449434069876764),(698,20106723629185687782493006037950603284),(702,22885113960),(703,1139516820744765464),(704,130856984756383),(709,67103500528896230858514528),(715,213861857525859),(727,3166850113202627131669033295454382120826470417),(755,255046176864326375480163336233),(760,56494218289625949471860370900558856196),(761,555397317154975466006884425784626829082628),(763,107599010100150317097787465),(765,1639370194458083372),(766,1639378441399271468),(774,1135037413527748780),(776,201218077802574),(777,201218077605934),(787,68629589685390789185838208370570854418),(791,1753257968495126248690778603419513006452332608870556942340),(798,235303676428338),(803,1751968433023172666),(817,4549814825290597219311190835733957231352758278),(826,1751936540138848260),(827,1531277205324406804),(828,1769950938648330244),(829,1787965337157812228),(830,886396201694690895436865437737),(831,1751958533056086060),(832,1823994134176776196),(833,3318039),(834,1842008532686258180),(835,1878069770868924493),(836,89464348029142593159110694),(837,3514653),(838,3547445),(839,8412616103304641421340),(842,3350793),(845,3285261),(848,3350799),(849,3547409),(851,3252501),(853,3318037),(854,19949268407122526182883332),(855,3252503),(856,51177164312283063796289460847652306950),(857,262470492037476332793191841836),(858,1013430873175613521),(859,3547417),(860,3186971),(863,3350811),(864,139104261513405),(865,3547421),(866,3547423),(870,3350817),(872,3219749),(873,3285285),(875,3350821),(876,3186983),(878,3252519),(879,3285287),(881,3350823),(883,7261835529744121302002566739337252),(884,2109531549725444853037173026586632),(885,3481897),(886,89464348038150891925479432),(887,3547433),(888,1769972931565568044),(889,126034501461787381667758092),(890,1783483730447679532),(891,20737630312),(892,1819512527466643500),(893,1842030525603495980),(894,14757656497436332810258),(895,14352044320389790793794),(896,14499618272979467206722),(897,2515281263158786803703400460992540),(901,14942340130748496445506),(902,15237560095721850101786),(904,2531609),(907,815219709120872476),(908,257522660298858166140035997704),(911,3547447),(912,218259904036963),(914,4203859267591233538364351341578260702002577412),(915,2141116562968611261026580119004388080845266964),(917,3350845),(918,3187007),(919,221502997016559089918075834167429225614762821153767428),(921,3350847),(922,13208422760010325221414),(926,3547457),(927,3187015),(929,3252549),(930,3285317),(931,3318085),(933,3219805),(934,3252551),(938,3449161),(939,3481929),(940,3514697),(942,222108194734179),(943,1387163114612752404),(944,14610298737421724516418),(945,229256362475570),(946,217710752022574),(947,1801508028924248122),(948,262472305868950137102397882384),(950,3318097),(953,12581143384562709635110),(954,12581242475300793319484),(956,3514709),(958,1013430876397371551),(962,1837536825943212090),(963,1819522427433730106),(965,3318109),(968,118761550553109),(972,80273342496875),(977,3514721),(978,257515709381291302889053274120),(980,1139531664151019548),(981,756685010740740136),(982,1026900988382969956),(983,900800198816596040),(985,3416421),(986,3481957),(989,31133566412661804285370376),(990,257522661737870854669256146964),(991,3481959),(992,8276064949556856468028621834534978),(994,15238812103562534223890),(999,981901280825409620),(1001,1531362974144045124),(1002,227057339220018),(1003,864771401797632064),(1004,1134987379439861884),(1005,80273342496854),(1006,80273342496822),(1009,3449209),(1010,465523892308108917260761160676294680166404),(1011,3088743),(1014,80273342496870),(1015,684627416702812184),(1016,1008886589873487968),(1017,810728206269186100),(1018,2150190453584585897409895756611588),(1019,881506399244266231986032812052),(1020,107598382910851808959569961),(1022,3416445),(1023,126034354072493372836585513),(1024,869299194304913565),(1025,1031448024021803144),(1034,123709823869082),(1035,127557242003632),(1040,8412584580857035210768),(1042,99135754491495030974652433),(1047,139095536541757),(1052,11363464595622852796441),(1053,119860593524856),(1061,1071986467176579241),(1065,4464580473187864035364),(1070,3991973603655482048055875720232058106662666244),(1071,125906229469332),(1079,761196308493181061),(1082,14647106643980540067844),(1087,3136252770294190981140),(1088,711649014467035166),(1096,107606942200102012205047885),(1099,1013430876934234265),(1100,1139538264174731440),(1101,1139516819134160945),(1102,139103590424733),(1103,23958855784),(1104,1071984270032773325),(1105,8301940149613870915732),(1106,1013431976445870225),(1107,13208413748962578186278),(1108,1013431976445812881),(1109,139101979811997),(1110,123708548309145),(1111,59488916139411384282406208302727102489),(1112,544994935452770340),(1113,1135034664748851407),(1117,1062977069301235887),(1118,1053966022829768839),(1126,8265096218104783118472),(1132,139104127516845),(1140,138546585804854),(1144,201218077605927),(1145,4464580473187864035348),(1153,67797889194714520402310277521419411497),(1157,125352446599209),(1165,555397317540356105267894862921209861390340),(1168,128108407095337),(1169,4464580486932766040093),(1170,1139534415280120004),(1171,8302007721203017785480),(1173,11363649242107861958661),(1175,900818887359651892),(1176,1071986467579347120),(1177,869299194304995488),(1178,6936790989775047549029),(1179,123709823844559),(1180,206716307021865),(1181,1134999473195065384),(1182,881479806750249127858513158242),(1183,106114684674208),(1185,80273342496888),(1187,120960574455877),(1194,1860040528415645746),(1202,305336283823982144756312752356105744825891931329445892),(1209,4605506795101000488792976094630749972472209412),(1215,1139510217969942556),(1220,1387141674538803236),(1224,1013430873176137873),(1228,123709823377553),(1230,8302025741646223876248),(1232,1540287703718486089),(1233,1540287703919812687),(1234,1139532216054775836),(1235,128655814025388),(1236,11363577188362450542617),(1237,106115020071065),(1238,3383639),(1239,12654934849062871531528),(1240,3383607),(1241,131401304367238),(1242,11363464594523139842073),(1243,1067452076055625780),(1244,1067469668241670228),(1245,9297884160865784561694),(1246,1013428674085724296),(1247,13208364209916567396422),(1248,977347095474798616),(1249,977365239832772680),(1250,977347096280104984),(1251,990910679572979865),(1252,11400380605617169367072),(1253,33551602609416438540681262),(1254,869283249036984350),(1255,1013431976714764489),(1256,869282149592932494),(1257,8006643616846426308648),(1258,139102986444981),(1259,1013430876934242463),(1260,139102986346669),(1261,977365238222061640),(1262,977365238222078024),(1263,2287643992259098345492),(1264,3416405),(1265,12581116359116990316576),(1266,8006751703236677795904),(1267,1062975419631304873),(1268,10404369007379187195922),(1269,8006751703237483102272),(1270,8006598580850152505374),(1271,977365237416656950),(1272,8412724170455587283040),(1273,7121168378863580069916),(1274,1053948428160475305),(1275,106115489931424),(1276,14905446628855839596585),(1277,130857723297873),(1278,1013430875927609497),(1279,8006589573650897764380),(1280,1387138925356941332),(1281,689132664657707060),(1282,139103590645948),(1283,1139540463667650736),(1284,117110606307475),(1285,106115624304809),(1286,129757942775983),(1287,1139538264442929327),(1288,106114684543129),(1289,16980344893),(1290,544742282195181600853513895964),(1291,1026924081684324520),(1292,8117436686676557529116),(1293,123708011438222),(1294,564567155771003225575670390932),(1295,139102986346653),(1296,756691604655759400),(1297,1139529467276009625),(1298,70729281737444505093890196),(1299,3416373),(1300,139102986543292),(1301,139101979771037),(1302,2793781),(1303,1535756613347213332),(1304,3136252766445698842644),(1305,3136252767545411797012),(1306,123314344747336099095494722),(1307,31435797993682745161973780),(1308,139102516584605),(1309,6641553030194527731764),(1310,725163659089330240),(1311,1044941227764777096),(1312,725165861937872960),(1313,725165861937872926),(1314,8265096201062352887956),(1315,139104060448981),(1316,69218825497757163009015944),(1317,881444743842984925567394422825),(1318,3383655),(1319,1139541563179573456),(1320,1139516819939500185),(1321,1139541563179573424),(1322,139103322153148),(1323,1013428677374107801),(1324,139103321890973),(1325,70730462455180858096132256),(1326,106115624149152),(1327,25390246441303524251942918),(1328,905329639316308104),(1329,1139516820409262233),(1330,7969898750789071044753),(1331,2531625),(1332,11400556238304780271652),(1333,1044961021927170212),(1334,99135754459968184181399577),(1335,1139539361270243502),(1336,89464347885020807342129157),(1337,1387141674270367780),(1338,2150183033198643116711202311913476),(1339,12581147876616525365316),(1340,12147916861),(1341,1396149973036736550),(1342,1139539361270186141),(1343,109962438058089),(1344,1531277205324603421),(1345,8412616123095850721344),(1346,130857454665901),(1347,4464575992129231691817),(1348,1053948427489239197),(1349,1531279404817883209),(1350,810733700538114069),(1351,76171108339870595208839340),(1352,8191210155471317229725),(1353,8412616116498780954676),(1354,1026930671908069430),(1355,1261096408027660296),(1356,1053948428361834670),(1357,120960977199261),(1358,267426484283635819374929559620),(1359,12148121748),(1360,11363577184513824161817),(1361,247610980104290664207699984388),(1362,648565628093014025),(1363,86867257507865),(1364,107599010100150316762169380),(1365,186926976696405),(1366,9335115397541893799956),(1367,36573843420999817516859428),(1368,869296994543140880),(1369,130857454641328),(1370,1531292598487195668),(1371,9335106469516872687776),(1372,128655813943456),(1373,37480722140567033904218156),(1374,8633945526239661129876),(1375,1139531664151019574),(1376,12544348975607361216585),(1377,9335065932722111774748),(1378,102767107283366575700705300),(1379,1139510218238378012),(1380,8634089642526913183901),(1381,267426484283635815526437519368),(1382,8560302678878136598664),(1383,8302025743848334500000),(1384,9335065929974206242976),(1385,12581165904211053658180),(1386,1053948428294553759),(1387,1013431976446255264),(1388,262470492369526738817313349636),(1389,855787295844065437),(1390,109959283810345),(1391,16980418748),(1392,3456759802610970310560007358970267057571020804),(1393,102765373077730827701256277),(1394,972894630655205529),(1395,1071982620496699568),(1396,15089819494550180372486),(1397,1062963874222170272),(1398,99135754491495030840434705),(1399,13208364209916567396390),(1400,139102919237789),(1401,13208332683068834390054),(1402,105181121531399714988720156),(1403,1008928926910234782),(1404,8634089642526913167519),(1405,1139534415280119956),(1406,1139539361538744494),(1407,1531292598487392285),(1408,2109625644956638050465994297081897),(1409,1053962173398220902),(1410,138549069316183),(1411,139101174407316),(1412,10604036183),(1413,9298185943824139460677),(1414,125355601207437),(1415,105558955261977),(1416,869283242392649744),(1417,13893091487),(1418,49187399129987718660769329979488239622),(1419,462801633332184016474497205829285567700998),(1420,15237560103968791109682),(1421,186931809001557),(1422,108202698242201285109932073),(1423,1139527817539059832),(1424,981897982156210240),(1425,869298093987987615),(1426,186923151433795),(1427,16980082861),(1428,139104127295679),(1429,869298093987979421),(1430,37480722203628425615786028),(1431,37480722203630075017445425),(1432,107598382910851807147368453),(1433,1639378441399271473),(1434,707149264137011320),(1435,1576312652513779742),(1436,1603340298196131876),(1437,1139514621720789020),(1438,815219708986310684),(1439,11437229051170506792998),(1440,257522057164172478927826354196),(1441,1612345848116297735),(1442,13208337187768912715823),(1443,1139516820744863892),(1444,10330559509787811454981),(1445,3088741),(1446,8302034753247081922712),(1447,7121258459652959666300),(1448,4624939099090213132905146443628572),(1449,869298644079050780),(1450,1697874653382606856),(1451,1396220891536703526),(1452,139101174489276),(1453,13134568226422474448964),(1454,178283313818643190094904737796),(1455,9335106443127318413460),(1456,139104060186805),(1457,13134550210374026240036),(1458,125352446599222),(1459,990891432146198592),(1460,1652857348336697348),(1461,68010194826044964005470365),(1462,108202919607636519910301769),(1463,99135754491495030974652441),(1464,118760477499525),(1465,89464347758918367367462917),(1466,1026940575633997924),(1467,3088713),(1468,8117432183074782183452),(1469,128655813984433),(1470,386605299826214757733571640212996665507844),(1471,138551350992993),(1472,1603340298196131908),(1473,389327891109150983242244042177918917541894),(1474,24093073512),(1475,139100838797477),(1476,9298059812248247607377),(1477,3991977687542609296293890848450006720660520964),(1478,105561505857633),(1479,119860593524822),(1480,5771616281),(1481,10603905049),(1482,1022575348155624620311491878933),(1483,1139532215585316984),(1484,126035128849273411609174061),(1485,99135754586070623149162501),(1486,13208332683068297371689),(1487,12987449133546267705376),(1488,119860794826872),(1489,2150158272886700134584118252052486),(1490,1139539361068916910),(1491,70730573144651400432124101),(1492,1139510222534189204),(1493,1139539361538760885),(1494,13208877655458929483872),(1495,1031423831812808851),(1496,6004321182859828938078344638955526),(1497,972894630655205523),(1498,16980287693),(1499,86867190407193),(1500,1067478469435760772),(1501,70124191575281692797108358),(1502,11437445232199360462895),(1503,972888031773327513),(1504,12544240884268098854917),(1505,103366241001625),(1506,8302034751047723458720),(1507,8302007724501753921695),(1508,68010157747890537750462598),(1509,7969898762884168753285),(1510,16980418780),(1511,1013431976445870173),(1512,3300910509964962717898521519793856967237222404),(1513,1044961021591658672),(1514,108202919607636520111628361),(1515,1013431976714739913),(1516,14462679751585358790686),(1517,1026920232118288516),(1518,127558718234797),(1519,1139541009127735336),(1520,130857722839121),(1521,139102516682909),(1522,7383678546517717019819654160678953),(1523,120960776314949),(1524,1053964371548692637),(1525,31435871794169839217836052),(1526,1031445275444158665),(1527,1031448024491663561),(1528,1062977070509400240),(1529,32644834507279763442794516),(1530,1013431976446206112),(1531,1531276106215890964),(1532,262472306053458110236139733022),(1533,1013420428419661977),(1534,1387141674270367764),(1535,8560320698224448217257),(1536,120960776315013),(1537,8302034753247350628505),(1538,206716306792489),(1539,1139516820744962208),(1540,103366643671197),(1541,1535760461839351828),(1542,139102986444957),(1543,14899724463),(1544,247607956756593339174915981316),(1545,999903582626250911),(1546,139103590424749),(1547,1013430876733087897),(1548,11363757329598631878676),(1549,125906699329705),(1550,8818588621107931717828),(1551,20871848040),(1552,89464348029149190027550728),(1553,8707908163810620702888),(1554,106114214781081),(1555,4464598511778850947140),(1556,8302030241949530955840),(1557,1044931332160127112),(1558,1031427680908943508),(1559,7261830578286269596025549368918022),(1560,1013431976714305681),(1561,139103321948317),(1562,1013416031648350367),(1563,567611593208238103180267554874140695871508),(1564,981897982155882520),(1565,1008926177124515936),(1566,139104126533686),(1567,8634089656273023344775),(1568,130856984895678),(1569,15101190334),(1570,1139541563179376841),(1571,8265096196114080759953),(1572,262470492037476332790507159556),(1573,68627115223989084413959222400227983388),(1574,12027736547755672788998),(1575,1013428676367425684),(1576,11363577191111095369757),(1577,14899863742),(1578,15680200877151237996552),(1579,711652309847171096),(1580,8302034753246813757597),(1581,8302007727800557535380),(1582,1013430876934611104),(1583,8302034753247350349981),(1584,107598235323386772274618404),(1585,163423802254450952530827460612),(1586,869299741644218392),(1587,1026932878649892999),(1588,15973466207),(1589,544992735691186196),(1590,16980222140),(1591,103375259109585343207776264),(1592,869299194304913561),(1593,10773348927599706152964),(1594,831924723608170158329017245737),(1595,12751593567),(1596,1067469673342738564),(1597,1013416031782568089),(1598,1531292599292960788),(1599,11363649242107862130708),(1600,1031430430090764457),(1601,10330307299411780313096),(1602,1044931881915957381),(1603,68916889244805179399897220),(1604,1135013221117460604),(1605,51177306242105847302383458256748167174),(1606,2028486098790218399601680219283477),(1607,864795044384989340),(1608,19949194611139032291262468),(1609,119687567288493311217205314),(1610,17614096571487847391846150224063021060),(1611,462804790350073675779050220645598882185245),(1612,990909029500002437),(1613,1531279404348022804),(1614,89464347812967061796225029),(1615,990898033041309750),(1616,99135754595085519656919108),(1617,107598235323386772274356229),(1618,4464575970687882534953),(1619,2150187984958800258232302042628102),(1620,105561505865782),(1621,6004316231099598000573751083728900),(1622,11437445230550093045801),(1623,99516809379901),(1624,92364815532057),(1625,144295177574126863061208438789530416365572),(1626,247610980067397176060280905734),(1628,108203325431501442180112422),(1629,13134550210374361653293),(1630,108203325431501441642840071),(1631,487301631484059930168359232224634370834436),(1632,419248647688459410396223541238256514572308),(1634,1072180899449401205105204060198),(1635,11363649245956354228265),(1636,108203325431501441642864647),(1637,68176432570422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754725,get4 s2754725 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754725 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235465bc6550615 0x23844c8880e9987 0x6b41db830b10f2 0x9040cb87271986) (w 0x740128b49047a 0x134c26a8515021a 0x1fac34686ef0d6e 0x3d431f87e113c2)) (q (w 0x6b606388d2821b 0x43605c80f9021a 0x234a393c0150fe5 0xa142fe4cc381f2) (w 0x7c4666c30b050b 0x1fac3468cc3048e 0x13b41ea82690f92 0x135423787df135a))) (q (q (w 0x18fc3f089e109a6 0x8fc15280a0999f 0x1f5417986f9058e 0x1ec0da844f0a06) (w 0x240456c4cd18a52 0x2ec40f58cd10a36 0x1034210840b0eba 0x25cc65a8aa30222)) (q (w 0x1a8c37786b7199e 0xebc07a80f90fd6 0x1b2413487930d02 0x19d434b86790db6) (w 0x26b427683d501e2 0x135423780f70fbe 0x18fc3f089e109a6 0x330666088d292e7)))) (q (q (q (w 0x13ec4be89d7111d 0x107c2058ad9032e 0x330465a8aa30222 0x145423789730a32) (w 0x42c26684d309aa 0x27843f5868d0d6e 0x3dc07880f90fc2 0x26b427683d501ea)) (q (w 0x3e40d6863f0fbe 0x1e2c227852892e7 0xd6439187290cfe 0xc2c179815504ee) (w 0x5561d788d31542 0xa740aa8cb711a5 0x11bc012823d0482 0x1545a484d309aa))) (q (q (w 0x3e40868973018a 0x1fac34686ef0d6e 0x2e431f87e113c2 0x65c2c58450821b) (w 0x13ec08884a70912 0x2a8c20f806116de 0x42c07884eb04d2 0x13341e980f70aa6)) (q (w 0x1354237851517ee 0x1f242fe415589a6 0x166c1858cbb04d2 0x1a34661824703e2) (w 0x135423783d30f66 0x1fa43ac815509a6 0x1fac35b87e113c2 0x55407c8cc10c7e))))) (q (q (q (q (w 0x1fac34686b709a6 0x1fa43ac87e113c2 0x55608680b90c7e 0xbe20d6c0f90359) (w 0x30c440743d38d02 0x25ce4db865c8b17 0x5560aa80b90359 0x1c9a4ebc5411819)) (q (w 0x330a5a4c00f0026 0x16fc5d84cb78172 0x1acc37884910db6 0x330611e8241053a) (w 0x18ec17982771202 0x90465b8aa10616 0x3e4237802509d6 0x15426984d517ee))) (q (q (w 0x5540028001018a 0x1fac34686ef021a 0x1f7c52687e113c2 0x19bc1ac40058c7e) (w 0xc2c39482f31976 0x7c4340859b1542 0x1fac34683eb048e 0xf5407b80f10f66)) (q (w 0x2a043ef89ad09da 0x31c269851f09aa 0x15631f87e113c2 0x15465a85790221) (w 0x31c26984d50a3a 0x3c407b83d51986 0x27843f586b709da 0x18fc3ef89ad0fc2)))) (q (q (q (w 0x6f41ba83c880ab 0x19a447640c5874e 0x19bc46a80c501ef 0x239c43c8575151a) (w 0x2e402a855911ae 0x3e448040c5800a 0x31402080c70aea 0x1605c800500aa)) (q (w 0x1561a381f50615 0x287205cc0051961 0x247c0e780df1676 0x23ba062c91310b6) (w 0x2964427410d81fe 0x55641988431056 0x21844ac80df1751 0x22c44fe81e9048f))) (q (q (w 0xc941df85fd032e 0xca417c890304b6 0x2c434086850f8e 0x1c5c52685950faa) (w 0xec23785150082 0xbe60aa89ad09da 0xc964338a1f1305 0x91a17cc51505f2)) (q (w 0xefc0cb832513fa 0x8ec0f481ed06b6 0x1f5418c82f713f2 0xa5c3948595043a) (w 0x31417c80ff0d02 0x13b401d85150082 0x3160aa8599135a 0x2b4461f800f0e4d)))))) (q (q (q (q (q (w 0x13d40e781450b26 0x238454988ed10ae 0x146c28c8155018a 0x2e422484ff0a06) (w 0x1fac377873d0fbe 0xfac2cc85150c7e 0x20d2062c05307c6 0x1044423424781fe)) (q (w 0x104123868508a2 0xc9627682f98076 0x13b423780b905f1 0x3141f587df135a) (w 0x1f844f084d309aa 0x8cc1df42f98c7e 0x27f457788b1032e 0x23ec47a86130bfa))) (q (q (w 0x96c12f833f0656 0x165447787d5186e 0x3fc05884150a52 0x1d343c487c30f96) (w 0x1d8437f87010d0a 0x1fac39e804108a2 0x11bc28a87df149a 0xf8c1f5803b09a6)) (q (w 0x18fc3f089e109aa 0xd6e52c88588653 0x1c5e4f5889710f9 0x25444fe81c51119) (w 0x23fc08283e30e4f 0xbe419484110a2a 0x278426984d5018a 0x1f7c4d684ed0fc2)))) (q (q (q (w 0xca4208897b0c7e 0x3143ef89ad09da 0x1f844f084d309aa 0x2392194c2f90c7e) (w 0x19343ea47298822 0x104422886850162 0x21aa3a6c03b0b2a 0x1d3447a89fd039e)) (q (w 0x145431f87df0082 0x225e1f183eb08de 0x1a1422884110e4d 0x10444b810501fe) (w 0x13b401d846f0a2a 0xfac31f87df135a 0x25ea44bc0c507c6 0xca455a88970e9a))) (q (q (w 0x11bc02080c505f2 0x1f7c4d684ed09a6 0x1f844f084d507d6 0x275442740c58c7e) (w 0x19c3ec42f99066 0x2f2c08e812101aa 0x76c4ea8b0b09ea 0x1d364ea89828653)) (q (w 0x27f2194c5990652 0xca44708a931476 0xebc2cc80b905f2 0xca61d38b6a85f3) (w 0x20ac41a8105105a 0x287244bc83d1086 0x214250ec0df06da 0x27fc082858d0ad2))))) (q (q (q (q (w 0x2a860ed8a1d10b2 0x2a844338a411439 0x4143ee4aa1875e 0x21e400780151753) (w 0x12ec2b488bd0ac2 0x13d412285930b1a 0x2a844708a931476 0xebc17c8ab5112e)) (q (w 0x134c28a80b9018a 0x278426a83e30b32 0x316029863f0fc2 0x24130885d052d) (w 0x113c2f687d50162 0xf8c06285ef0896 0x11bc526804107d6 0x1f844f084d309aa))) (q (q (w 0x1f7c4d684ed0076 0x1b745e840c58c7e 0x98637f87610d9e 0x211428a8bcd109d) (w 0x1041238aa285f3 0x3fc5e842478076 0x114436b86e30d0a 0x102c211840d1543)) (q (w 0x91e01d8041048e 0x18045e5c5611871 0x177431a82451862 0xb3c40484c503a6) (w 0x9441e82410586 0x20ac12383e5003a 0x1bbc17c8ab50a32 0x1f7c4d684ed0fd6)))) (q (q (q (w 0x134c26a846f0a2a 0x210c31f87e113c2 0x13ec2c64247908a 0xbe61d381cb16d6) (w 0x2ad4416882b0ad2 0x275441a884f020a 0x20cc4218247106e 0x27842698515099a)) (q (w 0x2a8a123c63f0fc2 0xc6c655410d821a 0x119436a84c58faa 0x23bc07f86850d02) (w 0x108c2068aa10a06 0xec237810d0816 0x1b3c3718bd0821b 0x2142550c59708ca))) (q (q (w 0x32ac1bd8049137a 0x146c3ea85bd0cc2 0x14542088a750a06 0x11bc1f787490dae) (w 0x2c522dec8f509ea 0x69c323839d04be 0x18c3ea835b059e 0x10545e8875d0892)) (q (w 0x234c3a380b10b7a 0x2a8c07f80fd120e 0x1b6439680410076 0x1a5436b87410e7e) (w 0x23ec23783ef0e92 0x11bc0208aa301fe 0x140c130435b8076 0x7240588aa10faa))))))) (q (q (q (q (q (q (w 0x1b5428184c484c3 0x1a04228839d88ca 0x103413080ff0d0a 0x4341ad840b0846) (w 0x43601d846f0082 0x1c5c1adc10511dd 0x2f3447144c59226 0x146c59e45bd91da)) (q (w 0xafc1c5818a8c8f 0x14a408480850336 0x1acc3c486af0d42 0x10437f876108a2) (w 0xe2c093818a810b 0x1a0c29481090336 0x1b6c370874b0de2 0x21424784111762))) (q (q (w 0x8f414e803b0c8e 0x21612082cb059e 0x87415fc72712f5 0x13142de8085020a) (w 0xf9400e8025047a 0x1bbc39e810d0006 0x11bc28a87eb0d8a 0x18fc3ef89ad09da)) (q (w 0x8745388aa2810b 0x3122086ccb5081a 0x2992262c3e50816 0x131415f464789ea) (w 0x32a408280ff021a 0x1bbc02080850a32 0x135423785150fd6 0xec3f089e109a6)))) (q (q (q (w 0x18fc3ef89ad09da 0x21605c80c5048e 0x131434286810739 0x3fc0868cb507ca) (w 0x234a15fc46f0076 0x2afc469439d993e 0x14541ce4695920e 0x301c5088894873b)) (q (w 0x300a350c74d03b6 0x236c43c84f50ad2 0x90416186a111c2 0xafc65a8aa3004a) (w 0x1041ce810501fe 0x11bc28a87eb0dde 0x1f7c4d684ed0076 0xdb4512439d8c7e))) (q (q (w 0x216452080df09ae 0x1abe4698053075e 0x25ec02981db0a21 0x21e419488da8a23) (w 0xca628888e110ae 0x2a8c01282410586 0x41407f82bf021a 0x1fac37780410d5e)) (q (w 0x13b401d846f0a2a 0x1bc631f87df135a 0x1bc465a80ff0d5d 0x91c042839d156a) (w 0x11bc28a80b90082 0x1f844f084d309aa 0x1f7c4d684ed0076 0x266a042c0c50c7e))))) (q (q (q (q (w 0x134c28a8bcd0cd6 0x91e31f87e113c2 0x21b455a89d51335 0x261c12389191356) (w 0x314042884911ce 0x278426985150172 0x1aca042c63f0fc2 0x1f52062c4110432)) (q (w 0x19bc5bc4247864e 0xe76290851f0a2a 0xe761ce866f11a9 0x102c21182bf04c1) (w 0x11bc4d689a107ca 0x15fc42742618076 0x73450e42bf9066 0x215a378ca190aff))) (q (q (w 0x1bc4393c8ed181a 0x145405c8599057e 0x1cb61ce85210a3e 0x27c0e681d71015) (w 0x9041618579079e 0x9400f8487091e 0x43465a8aa3194e 0x1045a98c9f01fe)) (q (w 0x14543f586a30dde 0x26b4276803b08de 0x147c28b863f0fbe 0x98415f87270a42) (w 0x2e4020839d0e5a 0x26b427687eb0dde 0x147c28a863f0fbe 0x32d411e410d8a42)))) (q (q (q (w 0xc5c18d81e91672 0x37c1bd80b11202 0x239c4cd886d0faa 0x4342f785ed1092) (w 0xec042851f0a42 0x134c26a84ed08de 0x1bbc4f087b3135a 0x18fc3f587e10fbe)) (q (w 0xafa042c0b90082 0x149462440b18de2 0x2dca086c0cb0a36 0x8412042618032) (w 0x43459d439d8032 0x145438b86610816 0x27aa2bcc9131232 0x163c2c684a7085a))) (q (q (w 0x117c00c86f19226 0x15a42bc891f0a4e 0x23bc082887d038a 0x14540208913106e) (w 0x1fa43ac80ab099e 0x1f7c4d684ed0076 0x1da421645798c7e 0x25fc47447278816)) (q (w 0x8fc05180628e5b 0xe441c5822b13f2 0x123c20584110316 0x1b6c3e2810d090e) (w 0x19e434080090d26 0x54c0ac814f0d5a 0x2ac020872d0196 0x1fac35186c50dde)))))) (q (q (q (q (q (w 0x1f7c4d684ed0076 0x7144c841598c7e 0x219c428880b0d27 0x19240aa8a1f0e5b) (w 0x20b40e989908e97 0x74e421882b1012 0x22544c186931051 0x220c4c888189017)) (q (w 0x17bc2f687d49323 0x26464fe89909433 0x2864393897b039e 0x1cb440585230a32) (w 0xc6c10e874b03a6 0x841ce823d059e 0x1454020845f0032 0x1d643f586ef099e))) (q (q (w 0x56408284ed0fd2 0x1c9e31f87df135a 0x203250ec8490649 0x261a532c1c503b2) (w 0x2644205810d1702 0x29942678515179a 0x29c601d80ab059e 0x1bd40f6841108c9)) (q (w 0x286411d87d5021a 0xe3418c831d0f0e 0x56c0a983bf0712 0x19ec34285270a36) (w 0xec05580cb0d02 0x434208897a82b7 0x1ecc50e8a7112fa 0x149428d81050fc2)))) (q (q (q (w 0x56c01d80ab0196 0x1cf437789ad09da 0x10431f87df0fd6 0x2874405884e943b) (w 0x1c9c293815b059e 0x1042bc8159020a 0x1cf428a80850172 0x26b427687eb0dde)) (q (w 0x245a0acc63f0fbe 0x2876477880b843a 0x1bd2538c4f512b1 0xd1c1854aa1858e) (w 0x9dc1854abf83d6 0xf8c0e44b1583d6 0x226c1ce4b3d8046 0x1344086845f10ae))) (q (q (w 0x236c205840d167a 0x47408c84f50092 0x27843f586ef0082 0x26b4276803b0fc2) (w 0x239c419863f0fbe 0x10d244dc0ab016e 0x2dae27a84c30bba 0x2dce0f88ccd0fed)) (q (w 0x1ffa5e8c1db0231 0x20be26887f9105e 0x108c603c40d1761 0x327e0518b5c986f) (w 0x9dc1418ca78482 0x146c1ac42838082 0x12460389589963 0x76c08e811909ea))))) (q (q (q (q (w 0x2ec2603c983109e 0x8f437a80c50dba 0x268c4d08a74818b 0x33365e68a94996f) (w 0x10342628519132a 0x14540f88aa3083e 0x2dcc5514ccf88de 0x333c1858c370caa)) (q (w 0x1a1433c87c90db6 0x1fac34686ef0082 0x134c26a846f0f66 0x13b401d87e113c2) (w 0x333e31f87df135a 0x19544838a0511f9 0xc1c18281f10676 0x32c2502c51505ea))) (q (q (w 0xee433f80c50e46 0xbcc32a8b15053a 0xc1c185823d0482 0x10466781ef003a) (w 0x13b4502803b08de 0x134c26a87df135a 0x1bbc34687e113c2 0x1c8e480863f0fd6)) (q (w 0xfba502cb6b12b1 0x1e3c37f87450816 0x1d1623785290f12 0x102c206870b0eb9) (w 0x1d0420885968f1f 0x1f543c783ef14ea 0x1d1623787450ca2 0x102c3c7870b021d)))) (q (q (q (w 0x32c63ae87d4821f 0xefa391c7230109 0x8fc1c88b5d033e 0x1a0433d89f90dea) (w 0x2f3447e4ccf8082 0x19ac206899519a3 0x1043fa8cce99a7 0x21144fe894e999f)) (q (w 0x211443481cf12f2 0x27f266acbcd12f2 0x21cc4ac8cd7839e 0x334c66a8983109e) (w 0x19ac28a80cd03e2 0x334e28a8cd299b3 0x334c3358cd5120d 0x1ffa669c515019a))) (q (q (w 0x2d8c2d48285850a 0x1f843d98cd919a6 0xec57487c90c7e 0x334e33584cf0082) (w 0x246c3ea84110eb9 0x23ba66cc5230c9a 0x19ca66dc85906ea 0x14643b04cd999b2)) (q (w 0x337e3398cdd8a46 0x2ba4403867b0816 0x2a82670c0bf019e 0x104447f4aa1859a) (w 0x278433985231236 0x33c57488070fc2 0x246e020863f19c2 0x16a43ff86570ce5)))))))) (q (q (q (q (q (q (q (w 0x334c480891b03e2 0x18fc3f087b3099e 0x10401d8ae9100e 0x25e42a088689237) (w 0x33862ff85ba99a7 0x23a41ee8ccd19a6 0x23a60f480cd083e 0x338e4a6854110c1)) (q (w 0x33962ff85dd0b6d 0x7a466a8cd319c6 0x213c502898c99ab 0x3344748cd51306) (w 0x246c26883dd0812 0x19ac31f87e113c2 0x27e43798cce91d3 0x10434082f305fa))) (q (q (w 0xd1c19e806e8de7 0xa5c37983030772 0x2a8c21f847108e6 0x1bbc39e88e9186e) (w 0x1b6c35687eb0d1a 0x2fc067803b0cf2 0x278448d84d10082 0x2f32037c63f0fc2)) (q (w 0x261c4cd86f38a82 0x334037897d10da 0x60c285406f8cd6 0x67c20883bf12ca) (w 0x8ec12c8b5d0456 0x16944fc85fd0482 0x18e431d82f305fa 0x1ab43f586ef0e7a)))) (q (q (q (w 0x19e436d87c90d02 0x7c459c80410076 0x28a0cfc7e10f66 0x1bd45ae8c4d054a) (w 0x90411d8be500f6 0xee41dd8347067a 0xfa459c819f0606 0x19ac03781f107c6)) (q (w 0x1a8c34686ef019a 0x1f243a787b30fd6 0xec33d869915d2 0x134402080cf017e) (w 0x1f7c4d684ed1236 0x1be31f87e113c2 0x1d843ea86410ce5 0xbfc2058c8d07be))) (q (q (w 0x21145e88914833f 0x46441e43bb92f2 0x133408c8a488a17 0x1f7c4d684ed0812) (w 0x1f844f084d107ba 0x1241dd850b0092 0xa84317823f032e 0x1bd43fa85c10556)) (q (w 0x19cc32c86430c6e 0x1ff43f586c50dde 0x240433d86ad149a 0x10fc14b84710886) (w 0x1f844f084d11546 0x26b427680410076 0x244a150c63f0fbe 0x67c15043bb9586))))) (q (q (q (q (w 0x19ec05b81eb0602 0x2ba440380cf017e 0x246c26880410076 0x27843ef89ad09da) (w 0x1bc480863f0fc2 0xd0c3fa450b819a 0x10fc14b89010542 0x1f844f084d11546)) (q (w 0x26b427680410076 0x18be339863f0fbe 0x8ec3178353050d 0x30dc551847308e2) (w 0x1fac37786790db6 0x1f7c4d684ed0076 0x1f844f084d10082 0x2d72143c6730c7e))) (q (q (w 0x18bc1a1823d1542 0x30dc480867b0542 0x134402086790db6 0x13b401d87e113c2) (w 0x1fac37787df135a 0xa8614386730c7e 0x4b41cb81b91705 0xa8412d8259059a)) (q (w 0x1cc435686c5050e 0x19ec36586bb0d3e 0x30dc5518443087e 0x1fac37786790db6) (w 0x1f7c4d684ed0076 0x18fc3f089e109a2 0x201c05b850b0082 0x2fc067803b15d2)))) (q (q (q (w 0x26b4276891b0082 0x334037863f0fbe 0x23ec5e888ee825b 0x1bbc1208049106a) (w 0x2dc09681f10fd6 0x1c8c05c863f00de 0xa745ae823c8373 0x10433d86f51542)) (q (w 0xa1c1a18988850f 0x33c33981b91732 0x1fac34686ef017e 0x10401d8ae9100e) (w 0xf8c0f8806f1202 0x13b448d84d1025a 0x2e439187df135a 0x1be31f87e113c2))) (q (q (w 0x16f2096cb5d1761 0x57a0dcc51502b2 0x9fc0c1c3bf0306 0x66c0fe8c73069a) (w 0xd3419f87f48543 0x2d740518185077e 0x66c02082410476 0x27e4093815e830b)) (q (w 0x11cc14b81850772 0x30dc551843f08d2 0x1b6c36a87c50542 0x19e434080090336) (w 0x13440118c910d5a 0x1bc05c80410372 0x1c8c055866b075e 0x1a8c36186ef0e7a)))))) (q (q (q (q (q (w 0xec3f089e10fd6 0x18fc3ef89ad09da 0x564394810c830b 0x13b401d80ab0082) (w 0xa8631f87df135a 0xb361c583910de9 0x20c1528b5d047d 0xcfc0a686f50316)) (q (w 0x19ec166819b077e 0x49c5be40838082 0x20c1dc89f9059e 0xa842688a8b07d2) (w 0x240cd86990f8a 0x3244356867b0d02 0x2e4020802103da 0x1c8c05583af00de))) (q (q (w 0x1b0c36286ef0e7a 0xec3f089e10fd6 0x18fc3ef89ad09da 0x5644694127830a) (w 0x60a0acc3af00de 0x20c5ae834d00ea 0x66c05580410482 0xb3c481812c8107)) (q (w 0x1a1433c86db0106 0x8c1f48c910d5a 0x2ce40ac84d11516 0x13b401d8185024e) (w 0x27843d989ad149a 0x1cf437786c50d86 0x1fac3f087df0156 0x2e4020866b0c7e)))) (q (q (q (w 0x62a041c06f0e46 0x54c0a7810d091e 0x23d45b588fc824f 0x190464b883511f6) (w 0x201c20486730cb2 0x13441ee80410d0a 0x10342118b3c825b 0xe5c093812c829f)) (q (w 0x96c12c827d0502 0x1cc436a87c503fa 0x1ab433d86810012 0x2ac02080211922) (w 0x1ff44f087eb0d8a 0x26b4276803b0fc2 0x337a093c63f0fbe 0x2ec437186dd100e))) (q (q (w 0x23520a9c40b081a 0x1abc44b41598af2 0x117c480801902a6 0xec3f586ef0082) (w 0x18fc3ef89ad09da 0x54e0ac8515024e 0x2c1c4708a3b1135 0x19e415f86db180e)) (q (w 0x5640a980cb0a4e 0x1bbc05580b70082 0x26b4276803b0fd6 0x54e093863f0fbe) (w 0x1a140c1c8070ce5 0x54c2688023030b 0x10401d87e113c2 0x18fc3ef89ad09da))))) (q (q (q (q (w 0xd1437a419b8156 0x28c0c0815f06ae 0x8ec5ae82190332 0x606020867b0482) (w 0xa0632183450cb1 0x19ec37a83570259 0xa1a096c2810082 0x604140812d04b2)) (q (w 0x11c423982970336 0x2a8c3e2843f08d2 0x53c64886ad0012 0x49c0a984d10046) (w 0x1b0c37780ab0082 0x1ff44f087eb0d46 0x26b4276803b0fc2 0x60a093c63f0fbe))) (q (q (w 0x10464886850a4e 0x26b4276803b0156 0x1a52096c63f0fbe 0x14540968b310ca6) (w 0x49c31f87e10f66 0x16543138450825b 0x1f1433988ff0822 0x1a143408009100e)) (q (w 0x4b4268802307d2 0x26b4276803b024e 0x1f843ef80ab13c2 0x1c8c05c80410c7e) (w 0x2bd2037c08300de 0x27c1684083887e 0x8fa096c4ad024f 0xa1c11d4153993e)))) (q (q (q (w 0x54a0c0c0410fea 0x6640c541538082 0x2bbc5ae82ab055a 0x4a414b87f5047e) (w 0x10433d86f50892 0x1144371822a8307 0x25520c5c40b081a 0x7c423784c50eba)) (q (w 0x286450084d309aa 0x10b20ccc40d05e2 0xe242358a7b046a 0x1f5428187850a52) (w 0x1e4c17881f1191a 0x85437a419b899e 0xd1c19e82a18476 0xab617883030772))) (q (q (w 0xe3410a82a9055d 0x1314322816313f2 0x323426887d507be 0x103430881990336) (w 0x1f844f0871f0816 0x1f7c50c87e90eb2 0x314434287d10d02 0xbc431f87eb0d1a)) (q (w 0x2a8a0cdc1eb03e2 0xaa626984d508de 0x17c21a2c21d15c1 0xa5c1c5c43f0106) (w 0x7ac0cd82a9068a 0x19ac62882ad03e2 0x1fac34686ef0e3e 0xbc450c87e113c2))))))) (q (q (q (q (q (q (w 0x1e4c33d863f0fbe 0xc9c3c2419b8d0a 0x337a1cbc503055b 0x1f7c1788a190082) (w 0x140e20588070c7e 0x85413b83270de9 0x8f412083030faa 0x2a2c211819f0eba)) (q (w 0x10340cc850309a2 0x27843f5868d0dde 0x1f7c1788a190fc2 0x201c340867b0c7e) (w 0x67e020819b0d0a 0x140e50081f10551 0x142e4898717106d 0x1f7c1788a1919b1))) (q (q (w 0x66c34288070d02 0x18fc3f089e1033e 0x16ea2bcc1f10082 0x1040c245f18cb6) (w 0x170415581628c23 0x184432c86370c86 0x11c414b821d195a 0x15e42688aa3087e)) (q (w 0x1c7c0f881eb0602 0xbc450c8a4d0ffa 0x67c281819b0fbe 0x1fac34687e113c2) (w 0x10407f81070c7e 0x1f540c0875c8af3 0x614327834306a6 0x10434082f11432)))) (q (q (q (w 0xd0c14382a0830b 0x313424782830ce6 0xc0c0c286e7052e 0x140c06681b30af2) (w 0x201c365819b033e 0x104342867b0e9e 0x41c08280ff0172 0x1fac351868d0dde)) (q (w 0x286452687e113c2 0x61631f87df05e2 0x66e06781ef1401 0xd1c19e89f90541) (w 0xe2a0cfc2f10606 0x4b2150c6850f26 0xc8c143412d80f6 0x104653432384ee))) (q (q (w 0xe2c11b81268717 0x1a340cd8184824f 0x22520c2c63f0fd6 0x33844ca4503979a) (w 0x43426883dd130a 0x27840f481fd04ba 0x102c36a863f0fc2 0x103408380ff0d02)) (q (w 0x134450c810c84bb 0x90411d84230636 0x57c28487d48af3 0xf7c11e80790636) (w 0xef40dc84d10846 0x4141d783b9059e 0x19ec35d86990d86 0x15e420686810eba))))) (q (q (q (q (w 0x21422f840b04ba 0x27844d684ed030a 0x41c3f586ef0fc2 0x1bc31f87df01fe) (w 0x201c33980b90082 0x1bc07f81070d0a 0xb2c33943b98082 0x1bbc12e85790772)) (q (w 0x117c3f089e10fd6 0x1a144038185010a 0x3fc05c8041020e 0x1f7c4d684ed0816) (w 0x325a12ec06f0c7e 0xc6c50c87d50c82 0x149c26884231956 0x1fac377875d04ba))) (q (q (w 0x21422f87e113c2 0x3fc34086d5030a 0x103408380b90082 0x18fc3ef89ad09da) (w 0x2e04086425d80de 0x9741dcc3e31516 0x41c07f80410816 0x117c3f087b313c2)) (q (w 0x13b40c280850172 0x1bc31f87df135a 0x13440ad867284bb 0x87414b843f1546) (w 0x1a1440381fd0476 0x41c07f86810daa 0x2d740d3815e877b 0x10fc221872f025e)))) (q (q (q (w 0x1f7c0ad84d11546 0x1b0c377873d020a 0x18fc3f089e10fd6 0x41c07f867b0d76) (w 0x9f413f86730082 0x3fc0838685100e 0x13b422f83bd04b6 0x1bbc3f089e1135a)) (q (w 0x18fc3ef87eb0e7a 0x1e143ea412f8082 0xc6c14b875d0892 0x96c097823b043a) (w 0x1fac377873d077a 0x26b427687e113c2 0x1a1422f863f0fbe 0x41c02080ff0d02))) (q (q (w 0x9fe1678672825f 0x6140dcc3af0371 0x18fc3ef89ad09da 0x1a8447243bd80de) (w 0x14541de8159057e 0x87421f8aa309a2 0x9fc5ae8cab0e5e 0x1bbc082812f0586)) (q (w 0x2143f089e10fd6 0x1f7c4d684ed030a 0x1b5434288070c7e 0x2e402080ff0d02) (w 0x4be12e806f020e 0x96432c86130e69 0x2a8411d81fd04fa 0x1cbc140821d16ba)))))) (q (q (q (q (q (w 0x10fc2228471052e 0x4bc29384d11546 0x1ff44f087eb0dde 0x21422f8a4d0fc2) (w 0x1f7c4d684ed030a 0x1a143e8867b0c7e 0x10407f86810daa 0x97403781070172)) (q (w 0x1c340a683be825f 0xd140d386390632 0x7b408684510ce6 0x2abc2f5889116ba) (w 0x87409585950dda 0x1a144038a4d052e 0xabc37a414d8082 0x96617b83190636))) (q (q (w 0x112421f89910649 0xb7416043198896 0x22041d58617011e 0x48c00988e5174a) (w 0x14b429e800f002a 0x191c41442c180a6 0xd165828959109e 0x104424282c10631)) (q (w 0x69c5d6834509da 0xc7c1df8213032e 0x1e1419583270642 0x1040838685020a) (w 0x13b4246844901fe 0x1bd419f83be877b 0x2d7410a831d034e 0x1f542ce82410476)))) (q (q (q (w 0x2dc5268259077a 0x123c246844b0cf6 0x1ecc12e812f029a 0x134407f81070e3e) (w 0x1fac39e86ef02b6 0x13b40c2808508be 0x2e402087df135a 0x1bc31f87e113c2)) (q (w 0xc740d383be829b 0xd34610823b16ba 0x3fc020814d03da 0x1fac377873d020e) (w 0x61404280b908be 0x18fc3ef89ad09da 0x536097825d00de 0x19ca0adc74d11c1))) (q (q (w 0x41c3428807029a 0x53603780ff0082 0x1f4414b86130255 0x299419241a78d0a) (w 0x112c224843f0632 0x104424283450582 0xc7c1098bad09da 0x12344fc832105ee)) (q (w 0xed416281a70896 0x29343f5871f020a 0x13b40c28085016e 0x1a0431f87df135a) (w 0x53413f812f04ba 0x1040838685100e 0x53603780ff0172 0x96618f832b0fa9))))) (q (q (q (q (w 0x244c4708b071305 0x201c0a6867284ff 0x3fc02081070d0a 0x2e5432c414d80de) (w 0x217455786410b42 0x13b45268297043a 0xa0437a42c1935a 0x8fc0f685a1042a)) (q (w 0x273408c42c58482 0xb1402488470633 0x112c20882c5922e 0x1fac37781050582) (w 0x1f7c4d684ed0ffa 0x41c07f867b016e 0x149c26886870082 0x18fc3f089e108be))) (q (q (w 0xa5c5a281a68583 0xc964e689908643 0xf3a19fcc351059 0xcfc4214345939a) (w 0x27a40af4345868a 0x1e60db807905a2 0xbdc14086431631 0xd1419d80791542)) (q (w 0x11242258411122e 0xb041618b990642 0x19ac293868709a2 0x41412e812f029a) (w 0x1ff44f087eb0d86 0x21422f8a4d0fc2 0x1f7c4d684ed030a 0x1b2c35d86990c7e)))) (q (q (q (w 0x41c07f867b0e12 0x1e605c804100de 0xee2097cb6711cd 0x7b437a414d8816) (w 0x8c0dc84d0836f 0x13b40c2808500f2 0x1f844f087df135a 0x21e20dcc06f0c7e)) (q (w 0x9fc4e686a10efa 0x2e40aa81b902b2 0xb0c06580b7020a 0x14543f586ef073a) (w 0x21403c802309a2 0x1f7c4d684ed030a 0x1bc31f87e113c2 0x190c63a86fa82ab))) (q (q (w 0x114438087d50ed6 0x55466e85190e42 0x102c21684a708d6 0xe743f487590082) (w 0x1f844f0802309a2 0xc6c50c821d042a 0x1fac3778019047a 0x61404280790042)) (q (w 0x18fc3ef89ad09da 0x1a4c43c415580de 0x1c9c40781d312f6 0x225a0dcc515059e) (w 0x5660dc81590652 0x32c08280b902aa 0x8f410e839d0586 0x843f586ef0032))))))))) (q (q (q (q (q (q (q (w 0x1e401184d10a2a 0x26b42768185010a 0x18fc3f089e10fbe 0xb3c1ae415580de) (w 0x1cac3b683310962 0x2cbc3e487c70a0a 0x6e613d85fd1576 0x195c35986bf1895)) (q (w 0x10b40dc8ac10cc6 0x56413d84d10816 0x328c5988b630c6e 0xc6c28a8a1902aa) (w 0xb0c10a831d043a 0xe74065823d09a2 0x1e400c80230042 0x1d642768185010a))) (q (q (w 0x1bbc4f087b3135a 0x1f7c3f48105020e 0x1bc31f87eb0fc2 0x43a037c0b90082) (w 0x13140c582f504be 0x1e6020898f07be 0xbc407f8a190989 0xf7c01d804100f2)) (q (w 0x247c5e6891480f3 0x213c670884482ab 0x2dc0cb8159823a 0x1e428b84d30af6) (w 0x108411f824103d2 0x1fac37783dd0846 0x1f844f087e90f46 0x1f7c4d689a109da)))) (q (q (q (w 0x15c420f84f70c7e 0x30344cd4079899a 0x28d40c2c86d1232 0x134426a851515d2) (w 0x2a04020866f00f2 0x102c01d87e113c2 0x18fc3ef89ad09da 0x43c123830480f3)) (q (w 0x13543c784c505ea 0x145c28e8a3515d2 0x7a40ac410f8816 0x19e436d80b71762) (w 0x5660cb80410156 0x1f540d886451541 0x1b240ac82f1020a 0x131433c867b0af6))) (q (q (w 0xf74211842107be 0x134405580cf191a 0x19bc4c7810f09a6 0x1a34377804100f2) (w 0x2a043f487a30fd6 0x13b401d87e113c2 0x18fc3ef89ad1342 0x13342b8841f09ee)) (q (w 0x32d464e40798cd2 0x32dc3ae410f9546 0xd641938a190faa 0x1d243a381eb0e56) (w 0xbd41f78305060e 0x3120acc9ad0006 0x8f4179829d1202 0x7bc0cd8b15060e))))) (q (q (q (q (w 0x5645518cb5021e 0x1bbc02084cf0cde 0x278454087eb0d1a 0x26b4276803b0fc2) (w 0x145c03c863f0fbe 0x2f344ca410f8a3a 0x26b428a89a3130a 0x2ba43378185146a)) (q (w 0x10428a810f09aa 0xec3f089e11502 0x18fc3ef89ad09da 0x566672890c821f) (w 0x339456f837510c1 0x23f40c5c159030b 0x213c62388288373 0x7a40dc82478ae2))) (q (q (w 0x1ab40d08b5d0482 0x1fac3778041099a 0x18fc3f089e11502 0x33c05580b70076) (w 0x2dea0dcc1970cde 0x24541ba83cb15b6 0x97602988691116 0x4c3ec418b8316)) (q (w 0x199c2b5800f002a 0x16dc21b861d096a 0x2c144ac898d0bba 0x8ec1c381e90316) (w 0x1bb410e8cad0092 0x1bbc38f81b9020a 0xf742048a810fd6 0x19bc21f829708ce)))) (q (q (q (w 0x2a8c234857b032e 0x26b4276803b019e 0x134c05580790fbe 0x1f844f084d10082) (w 0x43c31f87e90f46 0x6e602980b900de 0x9fe47e8cdb15bd 0x133435681a1048e)) (q (w 0x18fc3f089e11502 0x91e0cb866f0082 0x25644c685dd0b71 0x27411e81e90316) (w 0x87465681b1070e 0x65c0dc8247020a 0x11a414b857b0cde 0x19ec55186cb087e))) (q (q (w 0x2dc05580cf07ba 0x10408784d309a2 0x1e8c3f586ef0e3e 0x1f844f08a810fd2) (w 0x1f7c4d684ed0076 0x2e403780790c7e 0x1ba03cc06f0cd2 0x734439409d8cde)) (q (w 0x2d4c15f83cf0fa6 0x1f844f085bd143a 0x8412082c3047a 0x6431f87eb0dde) (w 0x21426780b908be 0x147c28a809d00f2 0x15ea04ec06f0a42 0x1ab4551819d08d2)))))) (q (q (q (q (q (w 0x8c0558041029e 0x47415f410f8076 0x15ec0cb80b7122e 0x107c4d0842109ee) (w 0x13b43378571099a 0x278426887df135a 0x18fc3f487a30fc2 0x1bc03c8085013a)) (q (w 0x6a45ae414f8172 0x10fc234872f0af6 0x53a0c5c0411546 0x117c087818b0cd2) (w 0x134427680230076 0x1bbc4f089ad0f46 0x1f843ef87e90156 0x1bc05c863f0fd6))) (q (q (w 0x1e604e8079010a 0x276471889d10ad 0xbd434287c916e5 0x147428f810f87d6) (w 0x10426984d5060e 0xa143fc414f83e2 0x2ba43e4851d099e 0x13b401d814f0082)) (q (w 0x1a344f087df135a 0x18fc3f087b30fd6 0x9044818bb08317 0x241c66d865e8373) (w 0x15ec62688b10bea 0x1ab40dc8b5d0342 0x1b6c3a781f10dde 0x686020803b0cf2)))) (q (q (q (w 0x5d404b800b00fd 0xb6c1388133031e 0xe9c59588ab05ce 0x211c029888d10d6) (w 0x6c404c8917132a 0xcec242857b032e 0x1b9c1818297189a 0x29340d082f1020a)) (q (w 0x2dc54087e90f46 0x19ec3658ae90e9e 0x33c05f866f0082 0x26b4276803b029e) (w 0x1fac377868d0fbe 0xfa454581f10f66 0x2e4037818b09a2 0x1e431f87e113c2))) (q (q (w 0xd720a7c06f0cd2 0xc7405783310cde 0x1b64395822b020a 0x2aec3e187c90d72) (w 0x9ec14e803b1666 0x8f431d86370b2a 0x842318ca31662 0x1474290845f0032)) (q (w 0x1e403780b90a2e 0x1fac377814f010a 0x26b427687e10f66 0x57a057c63f0fbe) (w 0x19140c180751976 0x240c19681290faa 0x313422884af0b2a 0x1f140ce857b090e))))) (q (q (q (q (w 0x243408a4d0d5a 0xec342876f0e9e 0x2d7c48f40758082 0x2392094c05311aa) (w 0x7a448b8995168e 0x9cc02984768307 0xb0c14e82d1122e 0x2d740c18241047a)) (q (w 0x31342bd81970352 0x1c24342874f016e 0x19bc020803b0cf6 0x2a2c26883eb08be) (w 0x26b427680af13c2 0x1bbc3f087e90f46 0x1f7c04280ab0fd6 0x1bc03c814f0c7e))) (q (q (w 0x2bf463641838172 0x199c25080970026 0x23b443c83a713a2 0xafc0928b4f00a6) (w 0x26431c81290e1a 0xa6c5ae831f03d2 0x13fc30782ab155e 0x4ac10e81a70dda)) (q (w 0x60c4d1890310ba 0x1c7c05b8075020a 0x1fac36186c50dde 0x1fa43d18a4d0f66) (w 0xfa4037866f1516 0x13441f5868508be 0x1e43f089e1015e 0x1f7c4d684ed0076)))) (q (q (q (w 0x2ac05c80410c7e 0x1bc334814f010a 0x1d628a8cd080df 0x20a44ac84a71049) (w 0x1e661889fd0b1e 0x2784042cccb09a5 0x21b204cc63f0fc2 0x3392057c97d0a82)) (q (w 0xf7c1818ce303d2 0x1a044fc845105e6 0x62408183bf0d0a 0xf7405f80cf02fe) (w 0x156c2ae80cd015e 0xf7c20784c4815f 0x17fc2ee85b28253 0x8f40f485ba829f))) (q (q (w 0x1043568039006a 0xcec05781838bfe 0x2fc067804115be 0x2be47e8bcd07ba) (w 0x156447e83dd0305 0x33c03a84d1015e 0x40c57440af817e 0x6261ef818388a2)) (q (w 0x6220c5c4f517e9 0x241a0c4c55d0ab6 0x1a34377873d015e 0x18fc3f089e10fd6) (w 0x2be05c806f0132 0x1f1c2ab878b0105 0x2d8c2fe8b2d0692 0x1fdc5fb8abf0616))))))) (q (q (q (q (q (q (w 0x335a0c7c1f109a6 0x71442841a18a82 0x23ec0c581a10363 0x156c0c141a191ea) (w 0x68441a41838aba 0x1041f183e90306 0x20ba0d0c0cd0aa6 0x6840dcc7b313c2)) (q (w 0x6863d981f11672 0x8ae33d8cc911fd 0x29340dc83e91926 0x1ecc0f88b390fbe) (w 0x1040d0863f0fc2 0x2fc067863f0fc2 0x6e601a823c8343 0x63c0d0c1a1120d))) (q (q (w 0x1a343f089e10f66 0x104037863f0fd6 0xe40dc418f8172 0x2be0c780ae8373) (w 0x9fa0c7c1bf1699 0x2160428907019a 0x43a123c9d71055 0x134c26a830716c6)) (q (w 0x7c40dc81a103e2 0x1bc37780af010a 0x1a343f089e10f66 0x2e4020863f0fd6) (w 0x2be2a0858c810b 0x43e0f583510615 0x1a120d0c2471085 0xfac23a824785ea)))) (q (q (q (w 0x134c26a87f7060e 0x1574356427b83e2 0x9ec1f582f504ff 0x7c402084d5060e) (w 0x1e2407f867484f7 0x1d72142c46f0a52 0x8543ea84910b8a 0x58c3b3819908a2)) (q (w 0x2434082a90d0a 0x66c526834101fe 0x2fdc08387df1432 0x135423782f1060a) (w 0x7ac3f089e109a6 0x18fc3f5868d1402 0xa5e07f867a8333 0x11bc0cc82851926))) (q (q (w 0x278426984d517ee 0x1fac346819b0fc2 0xbc408387df1432 0xaac30941998c7e) (w 0xa1610e8cad0b8a 0x17cc3ea8c8d0eba 0x293422484430a0e 0xb063e882f11432)) (q (w 0x20dc4898a650231 0x1f5419587848643 0x293453d85c508ca 0xab43ea432985e2) (w 0x87411a84650606 0x1244150842b0652 0xbc42af848b0912 0x2ba406682c10f36))))) (q (q (q (q (w 0x10408280bf0d02 0x1d643f089e10e3e 0x1bc0cc87df0fd2 0x41c3f5868d0336) (w 0xa8602080850c7e 0x9720acc1591229 0x6144458821074e 0x8cc050899502b2)) (q (w 0xc0c53d81e9046a 0x97c193832b010e 0xbc423287d50f0a 0x11cc33784eb050a) (w 0x13441ee83df08d2 0x155c2aa8c93146a 0x1f4434e82a10ab2 0x2fc57486790cf6))) (q (q (w 0x1bc0208199019a 0x1f844f086a30e3e 0x1fac346819b149a 0xbc408387df1432) (w 0x4b20c2c0850c7e 0xa0c03d838b046e 0x19d43828697095a 0x7c410a80870082)) (q (w 0xf8c1f486790d3a 0x10433a86c70366 0x7c41918688810f 0x4b43b78086825b) (w 0x21e1788a1907c6 0x124c141807b024d 0x4b410a80870912 0xf8c1f481050366)))) (q (q (q (w 0x3340f882f11432 0x1c14363869715d2 0x21e02080bf0cea 0x49e5b185010a51) (w 0x7c4093808709a1 0x1045748793019a 0x324c51a82a2810f 0x19ec0cf80870aae)) (q (w 0xc0c05f8ae90d02 0x41c0c281f11402 0x214178819b1432 0x1f7c03780b90082) (w 0x1a8c34686ef0e3e 0x1f843d989e10fd6 0x9fc22840858c7e 0xbd43428901010f))) (q (q (w 0x3f42af41278082 0x114438086850f2a 0x171411a842a81fb 0x29343a4846507de) (w 0x4b63f487590fbe 0x61611c8235055d 0x1d042cb82190b89 0xe640c2842b07de)) (q (w 0x157409687330df6 0x3f424484930922 0xd0c32887450faa 0x2864183830503d6) (w 0x1fa43ac8a4d024e 0x148c335851f15fe 0x278426a8bf709a6 0x1fac34687e10fbe)))))) (q (q (q (q (q (w 0x12c2093c0410c7e 0x85c215823f058e 0x1acc20780510ed6 0x23ea0c2ca750e02) (w 0x74c3968a411322 0x8fc1f787431542 0x157401a80390856 0x24040c2848b0912)) (q (w 0x6e40f5804105e6 0xfbc3a3875c8333 0xd401c842b0b8a 0x6143ea84890922) (w 0xc141a186510e8a 0x6e40f581991432 0x1fa43ac8a4d024e 0x19ac28f851515fe))) (q (q (w 0x13545fb84d30a46 0x1a343f087df13c2 0x10431f87eb0dde 0x24040628cc0824f) (w 0x18ec1798353053a 0xc1c185823d0482 0x49c00081ef003a 0x134c26a8bf70a46)) (q (w 0x1fac34686ef0082 0x1f844f087df149a 0x60c35640c58c7e 0x19642f48471024f) (w 0x6e417e8639099e 0x10405f80cf05fe 0x33c0dc81268307 0x6162918041017e)))) (q (q (q (w 0xbfc0c184d11202 0x27843fe87eb0dde 0x60e062863f0fc2 0x33c02081890d59) (w 0x62a0ccca19017e 0x244c486819f9482 0x23fa10bc83710b6 0x62a10cc0410fea)) (q (w 0x20d447d88f51622 0x85c10c81531542 0x1964321817f030e 0x19ec2a981eb0602) (w 0x5fc05142198082 0x2ec411d8063054a 0xd4c37c8181050e 0x157c10c83030686))) (q (q (w 0x1b6c33a86910d02 0x11cc33480410cf2 0x10fc221846908e2 0x1e6c335819907de) (w 0x1bbc0208ae90e92 0x1ff43f586a30d1a 0x33c3f089e115fe 0x1f7c0c18a19017e)) (q (w 0x18e06284cf0c7e 0x141c32c85f50b75 0x1c040c48bd88303 0x23fa0ccc0cf14ea) (w 0x122c24880390b8a 0x286452680410332 0x23ec0cf88f48333 0x6641ef883510b2))))) (q (q (q (w 0x1ff42a988fd0302 0xf743f089e115fe 0x6e4180866b03d2 0x133c03187eb0dde) (w 0x31431f87df0306 0x19a405c806f010a 0x2ba40434063810a 0x21e05f80cf0082)) (q (w 0x60620780510851 0x1c043ca81030abd 0x18fc3ef8a190082 0x66629185010a3e) (w 0x27c423832512f5 0x1a64365807b0366 0x19343ea82170e42 0xd401c85c50a2a))) (q (q (w 0x122424984910aba 0x60433581990916 0x148c0c281eb010e 0x18c268851f0a02) (w 0x31406781831432 0x1bbc03785530172 0x1f7c52687eb0d46 0x21457f87e90eb2)) (q (w 0x18e31f87e113c2 0x9ec06780bf024d 0x7c43438b390372 0x1bc05c804100c6) (w 0x27843f5868d0dde 0x21431f87e10f66 0xc7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,50779349004302458756079641),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(23,1139536062668251304),(32,67),(41,235),(42,11363649248705133256724),(49,415984427043245742130677063721),(53,8449478080004202143892),(55,50779349004306307181355049),(58,139094932561974),(60,446492340646230361609836235130176828653609),(62,14027448510),(64,38884340957047103400135936313234882695),(65,12839492374438441771036),(66,415985334364876313903940149289),(67,144295509982560145972425375716587975385094),(70,1139531116745236680),(74,8265100717857529208985),(76,37481164988548684659998740),(78,9334921794987873435676),(83,837758051981418645),(84,7674606730971398152334),(87,9335065933273478987933),(88,4624934141587215698414380054183960),(89,307042075775561167789715668996),(92,6198651001501764984857),(107,7859209275848755560580),(117,711654512695975969),(123,1135006070264832052),(126,17614218290707897381584515254370484228),(134,2150165700526935801809428260470790),(135,11363433064927097757716),(139,1860043277261791305),(145,981897982155816976),(148,2150158273491421285300415744196626),(149,13208364209366676987945),(150,37272495592149470874300367221658348349984134701060),(151,990860094923604020),(155,999920078253432979),(157,1031441426146336915),(162,1013430876934627488),(163,549711270947254738864305225870),(164,1031443076219478164),(166,32522202698870588043303341353592679073664773275654),(167,139103590490308),(169,1814678264449886429628391664237996152915349817181549412356),(170,990897479460094016),(172,76471790079083484564488256),(173,8265132243051094999092),(177,2150150839503328814783444000325636),(187,4746633559128757341112566428147860),(192,99135754523020228232028167),(196,17614197988489741427524116663320698901),(197,1013431975439237273),(198,8412688185644134113428),(199,68010268698600095043788952),(205,11363577185613537157125),(208,9334921779594442014744),(211,3991970877574651069675960339124778832918265860),(214,810695767386955797),(215,99135754491495030840434713),(216,8301759998481479745564),(219,119687567306487366009823269),(220,1333122667058069511),(227,106115489849489),(228,3300651863796856685990537217635618789364121604),(232,864738962110472256),(233,66496528321365071093760016),(240,26296571794562482897592324),(241,8302025743848468652185),(242,1013430876733251744),(243,1607840598483181641),(252,10773132750418941878276),(253,10773348923201055662084),(254,10773348927599370608644),(257,1013430877136027808),(267,67102466970721374605377560),(274,10846928735012546469894),(275,10847144907794660253702),(276,10847144912192706764806),(277,65970200693076575584901230485055881220),(289,1013431975707672733),(290,1013430876330598560),(291,15089733919010300411908),(300,124833028297921364977139750),(302,626466575660603831891800604700),(304,10920940888539839766533),(305,1806001728584532012),(308,1842020080779730948),(310,589428548463732511108972005697780283940902),(311,67707668133150938658742425),(320,14020088505352482938909),(323,27038962371686654977368224277283319955580394717188),(324,1071984268623061157),(327,76473192193778621430956192),(331,14647106643980539969540),(332,1139539363350700206),(340,6896266878941755315403101130768388),(343,130870278536229392593764366),(351,869278299288141848),(352,169918836480246066540570684968114312133014471306068382616547139588),(354,10933646932557712791237943469259312921433701845699422331178913899665924120),(358,14610298723676822274079),(364,1053948428160475281),(370,139102985756733),(380,557140121178931997290551025816),(396,7121132344567862657054),(400,475413710358858535640338989072),(402,557139515719632244285479567376),(411,1139534415078301844),(415,68009198643308840133836824),(429,105558955261983),(432,1053948428361777309),(434,1053946228801650845),(444,16980025517),(459,1837536825943236669),(461,106115690315806),(462,10920940892388331790341),(463,1053948428495978655),(465,972883633055670408),(477,9335047902374241239068),(488,80273342496835),(489,163425616602537183589726994436),(491,76472860125374143060484248),(492,108311694327940),(493,109411205955716),(502,11953868506667541897220),(503,11953940561512800755716),(504,11953940565911115702276),(513,954875284611965060),(514,1026932878649892996),(515,1026937276964839556),(522,12027736546106405347334),(524,6494042136800291520647),(525,13423403142),(526,13826056326),(544,1044961020786090148),(547,1387199398966370354),(552,15053020595190753755202),(554,112709740839044),(556,8302007721203017785497),(557,113809252466820),(560,120406322233476),(562,224307217989731),(587,169880721203220),(588,139103590326429),(596,99135754568063921825587268),(610,144294679154210597108698960016868626284550),(619,8117436686676624883865),(620,12544240884268099248148),(623,125359158239381),(636,8194816467083355486296141260275716),(641,1031445271551115294),(644,1270082716897075218),(645,66498004060914060018040856),(648,7121258460751732719712),(678,564567760418380449434069876764),(698,20106723629185687782493006037950603284),(702,22885113960),(703,68916889154720540321357977),(704,130856984756383),(709,68010268698582502923993104),(715,213861857525859),(727,3166850113202627131669033295454382120826470417),(734,990890882390327348),(755,255046176864326375480163336233),(760,9335083947120890716324),(761,555397317154975466006884425784626829082628),(763,107599010100150317097787465),(765,1639370194458083372),(774,1135037413527748780),(777,201218077605934),(798,235303676428338),(826,1751936540138848260),(827,1531277205324406804),(828,1769950938648330244),(829,1787965337157812228),(830,886396201694690895436865437737),(831,1751958533056086060),(832,1823994134176776196),(833,3318039),(834,1842008532686258180),(835,1878069770868924493),(836,89464348029142593159110694),(837,3514653),(838,3547445),(839,8412616103304641421340),(842,990860092037840948),(845,3285261),(849,3547409),(851,3252501),(853,3318037),(854,19949268407122526182883332),(855,66498041211120579665887260),(856,51177164312283063796289460847652306950),(857,262470492037476332793191841836),(858,1013430873175613521),(859,3547417),(864,139104261513405),(865,3547421),(870,3350817),(872,3219749),(873,3285285),(875,3350821),(876,3186983),(878,3252519),(879,3285287),(881,3350823),(883,7261835529744121302002566739337252),(884,2109531549725444853037173026586632),(885,3481897),(886,89464348038150891925479432),(887,3547433),(888,446487355939759825620551601589223699251208),(889,139103590686877),(890,1783483730447679532),(891,20737630312),(892,1819512527466643500),(894,14757656497436332810258),(895,14352044320389790793794),(897,2515281263158786803703400460992540),(901,14942340130748496445506),(902,15237560095721850101786),(904,2531609),(908,257522660298858166140035997704),(911,3547447),(914,4203859267591233538364351341578260702002577412),(917,3350845),(926,3547457),(927,3187015),(929,3252549),(930,309052973786958668513041360132630424808235081111142404),(931,3318085),(933,5131994378048593531207407756312592),(938,3449161),(939,3481929),(940,3514697),(943,1387163114612752404),(944,14610298737421724516418),(945,229256362475570),(946,217710752022574),(947,1801508028924248122),(948,262472305868950137102397882384),(953,12581143384562709635110),(954,12581242475300793319484),(956,3514709),(958,1013430876397371551),(962,1837536825943212090),(963,1819522427433730106),(968,118761550553109),(972,80273342496875),(977,3514721),(978,257515709381291302889053274120),(980,1139531664151019548),(981,756685010740740136),(982,1026900988382969956),(983,900800198816596040),(985,3416421),(986,3481957),(989,31133566412661804285370376),(990,257522661737870854669256146964),(991,3481959),(992,8276064949556856468028621834534978),(999,981901280825409620),(1002,227057339220018),(1003,864771401797632064),(1004,1134987379439861884),(1005,80273342496854),(1006,80273342496822),(1009,3449209),(1010,465523892308108917260761160676294680166404),(1011,3088743),(1014,80273342496870),(1015,684627416702812184),(1016,1008886589873487968),(1017,810728206269186100),(1019,881506399244266231986032812052),(1020,107598382910851808959569961),(1022,3416445),(1023,126034354072493372836585513),(1024,869299194304913565),(1025,1031448024021803144),(1029,864726316518547495),(1034,123709823869082),(1035,127557242003632),(1052,11363464595622852796441),(1053,119860593524856),(1061,1071986467176579241),(1065,4464580473187864035364),(1070,3991973603655482048055875720232058106662666244),(1071,125906229469332),(1079,761196308493181061),(1082,14647106643980540067844),(1087,3136252770294190981140),(1088,711649014467035166),(1096,107606942200102012205047885),(1100,1139538264174731440),(1103,23958855784),(1104,1071984270032773325),(1105,8301940149613870915732),(1106,1013431976445870225),(1107,13208413748962578186278),(1108,1013431976445812881),(1109,139101979811997),(1110,123708548309145),(1111,59488916139411384282406208302727102489),(1112,544994935452770340),(1113,1135034664748851407),(1117,1062977069301235887),(1118,1053966022829768839),(1126,8265096218104783118472),(1132,139104127516845),(1144,201218077605927),(1145,4464580473187864035348),(1157,125352446599209),(1168,128108407095337),(1169,4464580486932766040093),(1170,1139534415280120004),(1171,8302007721203017785480),(1173,11363649242107861958661),(1175,900818887359651892),(1176,1071986467579347120),(1177,869299194304995488),(1178,6936790989775047549029),(1179,123709823844559),(1180,206716307021865),(1181,1134999473195065384),(1182,881479806750249127858513158242),(1183,106114684674208),(1185,80273342496888),(1187,120960574455877),(1209,9335043392179423445044),(1215,1139510217969942556),(1228,123709823377553),(1230,8302025741646223876248),(1232,1540287703718486089),(1233,1540287703919812687),(1234,1139532216054775836),(1235,128655814025388),(1236,11363577188362450542617),(1237,106115020071065),(1238,3383639),(1239,12654934849062871531528),(1240,3383607),(1241,131401304367238),(1242,11363464594523139842073),(1243,1067452076055625780),(1244,1067469668241670228),(1245,9297884160865784561694),(1246,1013428674085724296),(1247,13208364209916567396422),(1248,977347095474798616),(1249,977365239832772680),(1250,977347096280104984),(1251,990910679572979865),(1252,11400380605617169367072),(1253,33551602609416438540681262),(1254,869283249036984350),(1255,1013431976714764489),(1256,869282149592932494),(1257,8006643616846426308648),(1258,139102986444981),(1259,139103321989277),(1260,139102986346669),(1261,977365238222061640),(1262,977365238222078024),(1263,2287643992259098345492),(1264,3416405),(1265,12581116359116990316576),(1266,8006751703236677795904),(1267,1062975419631304873),(1269,8006751703237483102272),(1270,8006598580850152505374),(1271,977365237416656950),(1272,8412724170455587283040),(1273,7121168378863580069916),(1274,1053948428160475305),(1275,106115489931424),(1276,14905446628855839596585),(1277,130857723297873),(1278,1013430875927609497),(1279,8006589573650897764380),(1280,1387138925356941332),(1281,689132664657707060),(1283,1139540463667650736),(1284,117110606307475),(1285,106115624304809),(1286,129757942775983),(1287,1139538264442929327),(1288,106114684543129),(1289,16980344893),(1290,544742282195181600853513895964),(1291,1026924081684324520),(1292,27716837426),(1293,123708011438222),(1295,139102986346653),(1296,756691604655759400),(1297,1139529467276009625),(1298,70729281737444505093890196),(1299,3416373),(1300,139102986543292),(1301,139101979771037),(1302,2793781),(1303,1535756613347213332),(1304,3136252766445698842644),(1305,3136252767545411797012),(1306,123314344747336099095494722),(1307,31435797993682745161973780),(1308,139102516584605),(1309,6641553030194527731764),(1310,725163659089330240),(1311,1044941227764777096),(1312,725165861937872960),(1313,725165861937872926),(1314,8265096201062352887956),(1315,139104060448981),(1317,881444743842984925567394422825),(1318,3383655),(1319,1139541563179573456),(1320,1139516819939500185),(1321,1139541563179573424),(1322,139103322153148),(1323,1013428677374107801),(1324,139103321890973),(1325,70730462455180858096132256),(1326,106115624149152),(1327,25390246441303524251942918),(1328,905329639316308104),(1329,1139516820409262233),(1331,2531625),(1332,11400556238304780271652),(1333,1044961021927170212),(1334,99135754459968184181399577),(1335,1139539361270243502),(1336,9298172442373052661832),(1337,1387141674270367780),(1338,2150183033198643116711202311913476),(1339,12581147876616525365316),(1340,12147916861),(1341,1396149973036736550),(1342,1139539361270186141),(1343,109962438058089),(1344,1531277205324603421),(1345,8412616123095850721344),(1346,130857454665901),(1347,4464575992129231691817),(1348,1053948427489239197),(1349,1531279404817883209),(1350,810733700538114069),(1351,76171108339870595208839340),(1352,8191210155471317229725),(1353,8412616116498780954676),(1354,1026930671908069430),(1355,1261096408027660296),(1356,1053948428361834670),(1357,120960977199261),(1358,267426484283635819374929559620),(1359,12148121748),(1360,14610298719827592028177),(1361,247610980104290664207699984388),(1362,648565628093014025),(1363,86867257507865),(1364,107599010100150316762169380),(1365,186926976696405),(1366,9335115397541893799956),(1367,36573843420999817516859428),(1368,869296994543140880),(1369,130857454641328),(1370,1531292598487195668),(1371,9335106469516872687776),(1372,128655813943456),(1374,8633945526239661129876),(1378,102767107283366575700705300),(1379,1139510218238378012),(1380,8634089642526913183901),(1381,267426484283635815526437519368),(1382,8560302678878136598664),(1383,8302025743848334500000),(1384,9335065929974206242976),(1385,12581165904211053658180),(1386,1053948428294553759),(1387,1013431976446255264),(1388,262470492369526738817313349636),(1389,855787295844065437),(1390,109959283810345),(1391,16980418748),(1392,3456759802610970310560007358970267057571020804),(1393,102765373077730827701256277),(1394,972894630655205529),(1395,1071982620496699568),(1396,15089819494550180372486),(1397,1062963874222170272),(1398,99135754491495030840434705),(1400,139102919237789),(1401,13208332683068834390054),(1403,1008928926910234782),(1404,8634089642526913167519),(1405,1139534415280119956),(1406,1139539361538744494),(1407,1531292598487392285),(1408,2109625644956638050465994297081897),(1409,1053962173398220902),(1410,138549069316183),(1411,139101174407316),(1412,10604036183),(1413,9298185943824139460677),(1414,125355601207437),(1415,105558955261977),(1417,13893091487),(1419,462801633332184016474497205829285567700998),(1421,186931809001557),(1422,108202698242201285109932073),(1423,1139527817539059832),(1424,981897982156210240),(1425,869298093987987615),(1426,186923151433795),(1427,16980082861),(1428,139104127295679),(1429,869298093987979421),(1432,107598382910851807147368453),(1434,707149264137011320),(1435,1576312652513779742),(1436,1603340298196131876),(1437,1139514621720789020),(1439,11437229051170506792998),(1440,257522057164172478927826354196),(1441,1612345848116297735),(1442,13208337187768912715823),(1443,1139516820744863892),(1444,8634058124478226268212),(1445,3088741),(1446,8302034753247081922712),(1447,7121258459652959666300),(1448,4624939099090213132905146443628572),(1449,869298644079050780),(1450,1697874653382606856),(1451,1396220891536703526),(1452,139101174489276),(1453,13134568226422474448964),(1454,178283313818643190094904737796),(1456,139104060186805),(1457,13134550210374026240036),(1458,125352446599222),(1460,1652857348336697348),(1462,108202919607636519910301769),(1463,99135754491495030974652441),(1464,118760477499525),(1466,1026940575633997924),(1467,3088713),(1468,8117432183074782183452),(1469,128655813984433),(1471,138551350992993),(1472,1603340298196131908),(1474,24093073512),(1475,139100838797477),(1476,9298059812248247607377),(1477,3991977687542609296293890848450006720660520964),(1478,105561505857633),(1479,119860593524822),(1480,5771616281),(1481,10603905049),(1483,1139532215585316984),(1485,99135754586070623149162501),(1486,13208332683068297371689),(1487,12987449133546267705376),(1488,119860794826872),(1489,2150158272886700134584118252052486),(1490,1139539361068916910),(1491,70730573144651400432124101),(1492,657599221734236191),(1493,1139539361538760885),(1495,1031423831812808851),(1496,6004321182859828938078344638955526),(1497,972894630655205523),(1498,16980287693),(1499,86867190407193),(1500,1067478469435760772),(1501,70124191575281692797108358),(1502,11437445232199360462895),(1503,972888031773327513),(1504,12544240884268098854917),(1505,103366241001625),(1506,8302034751047723458720),(1507,8302007724501753921695),(1508,68010157747890537750462598),(1509,8302039249149590962200),(1510,16980418780),(1511,1013431976445870173),(1513,1044961021591658672),(1514,108202919607636520111628361),(1515,1013431976714739913),(1517,1026920232118288516),(1518,127558718234797),(1519,1139541009127735336),(1520,130857722839121),(1521,139102516682909),(1523,120960776314949),(1524,1053964371548692637),(1525,31435871794169839217836052),(1526,1031445275444158665),(1527,1031448024491663561),(1528,1062977070509400240),(1529,32644834507279763442794516),(1531,1531276106215890964),(1532,262472306053458110236139733022),(1533,1013420428419661977),(1534,1387141674270367764),(1535,8560320698224448217257),(1536,120960776315013),(1537,8302034753247350628505),(1538,206716306792489),(1540,103366643671197),(1541,1535760461839351828),(1542,139102986444957),(1543,14899724463),(1544,247607956756593339174915981316),(1545,999903582626250911),(1546,139103590424749),(1547,1013430876733087897),(1548,11363757329598631878676),(1549,125906699329705),(1550,8818588621107931717828),(1551,20871848040),(1553,8707908163810620702888),(1554,106114214781081),(1555,4464598511778850947140),(1556,8302030241949530955840),(1557,1044931332160127112),(1558,1031427680908943508),(1559,7261830578286269596025549368918022),(1560,1013431976714305681),(1561,139103321948317),(1564,981897982155882520),(1565,1008926177124515936),(1566,139104126533686),(1567,8634089656273023344775),(1568,130856984895678),(1569,15101190334),(1570,1139541563179376841),(1572,262470492037476332790507159556),(1575,1013428676367425684),(1576,11363577191111095369757),(1577,14899863742),(1578,15680200877151237996552),(1579,711652309847171096),(1580,8302034753246813757597),(1581,8302007727800557535380),(1582,1013430876934611104),(1583,8302034753247350349981),(1584,107598235323386772274618404),(1585,163423802254450952530827460612),(1586,869299741644218392),(1587,1026932878649892999),(1588,15973466207),(1589,544992735691186196),(1591,103375259109585343207776264),(1592,869299194304913561),(1595,12751593567),(1596,1067469673342738564),(1597,1013416031782568089),(1598,1531292599292960788),(1599,11363649242107862130708),(1600,1031430430090764457),(1601,10330307299411780313096),(1602,1044931881915957381),(1603,68916889244805179399897220),(1604,1135013221117460604),(1605,51177306242105847302383458256748167174),(1606,2028486098790218399601680219283477),(1607,864795044384989340),(1608,19949194611139032291262468),(1609,119687567288493311217205314),(1610,17614096571487847391846150224063021060),(1612,990909029500002437),(1613,1531279404348022804),(1616,99135754595085519656919108),(1617,107598235323386772274356229),(1618,4464575970687882534953),(1620,105561505865782),(1621,6004316231099598000573751083728900),(1622,11437445230550093045801),(1623,99516809379901),(1624,15238830126210602532914),(1625,144295177574126863061208438789530416365572),(1628,108203325431501442180112422),(1630,108203325431501441642840071),(1631,487301631484059930168359232224634370834436),(1633,98961885397017),(1634,1072180899449401205105204060198),(1635,11363649245956354228265),(1636,108203325431501441642864647),(1638,9335043403171922223158),(1640,139102985682998),(1641,9335079443514820132892),(1645,1139514613868970012),(1646,119688268305299409180672066),(1649,9335047906772287815708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754725 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122424886850259 0x1d143ea80fd01fe 0xc1428f85230ca2 0x134c26a8a0117ee) (w 0x66c3f089e115fe 0x1f7c50c87eb0d1a 0x31631f82f1020e 0x54a07ec21d0b89)) (q (w 0x58c10a8a7b053e 0x19d434b81eb00f6 0x194418141278082 0x11943ea8643024e) (w 0x109c33581b301fa 0x122424984910aba 0x133c2918cdd0916 0x1a8c377871f0a3e))) (q (q (w 0x2bfc3f48759149a 0x1f7c50c87e113c2 0x19d4363867b15d2 0xbc408380c5017e) (w 0x1fac346819b0082 0x1c7c16041278c7e 0x66c05f868113c2 0x31457487eb0d1a)) (q (w 0x18fc3f087df020e 0x1e6c334855e825b 0x208c1b081c68307 0xa6c029886b1612) (w 0x10418181eb02c6 0x8ea0b1c2f10d1a 0x1be410a8a7b053e 0x190c0b1830106a6)))) (q (q (q (w 0x17c23283210faa 0xfbc21580fd0092 0x155c24584890922 0x4140968183087e) (w 0x1d2409384d10cd6 0x2dc05f8ae90d02 0x1bc05c8041018a 0x1d6452686ef0e3e)) (q (w 0x27840428aff0fd2 0x1fac346819b0fc2 0xbc408387df1432 0x29ea062c0630c7e) (w 0x1be410a8689053e 0x2fc1a183530d02 0x3140f88a010606 0xbc40cd8a19020e))) (q (q (w 0x1bbc346808500c6 0x18fc3f587df0e3e 0x2d3442140638082 0x31636a84f8810b) (w 0x32ac1f787470da9 0x122401a80390856 0x32aa093c0010916 0x29d436a80510072)) (q (w 0x4b600081270e16 0x16f20b1c5150d29 0x4b462441838a2a 0x2ac0c2c55b0aba) (w 0x53c47a41998046 0x1274315414f91fa 0x6641ef814e833f 0xf7448380411202))))) (q (q (q (q (w 0x1fa43ac87eb0dde 0x2784483807509a2 0x1ab20a7c63f0fc2 0x17c210cc0230082) (w 0x2b7c10c81b903d2 0x2b1c05e88fd07ba 0x53c48388d319a2 0x1fac377807509a2)) (q (w 0x241c31f87e113c2 0x53e055821880eb 0x29d402083df025a 0x62a119c0230082) (w 0x21444308235838a 0x8e60c588f4846f 0x1d2086c0bd0219 0x264031806f0172))) (q (q (w 0x2665e6898480eb 0x122c13dc49101fa 0x2fe45e6898684ff 0xa0e3ef8a4d04fe) (w 0x8f2142c9d5122d 0x3fc3428025003a 0x14545fb8282853b 0x278426984d508de)) (q (w 0x104082863f0fc2 0x2fe424580788507 0x266c3f487590aa6 0x1e64c18895038a) (w 0x41414182a1909e 0x13545fb851508de 0x1f844f0804109a6 0x2af41e442838c7e)))) (q (q (q (w 0x32aa151c05303b6 0x32c210dc21b006e 0x1b3c655821d0636 0x46433a86810092) (w 0x1bbc0208507020e 0x8c05b87df0fd6 0x16f42a08857017a 0x20cc0828879038a)) (q (w 0xa9614188e10c7e 0x157a156c1070cf1 0x2f41568795054a 0x4142de854110ae) (w 0x104141802311c2 0xa942428b48854b 0x23842de853d0a5a 0x182c10642a580a6))) (q (q (w 0x1bc15280748583 0x1342152c0630172 0x1f844f082a50306 0x10520c1c0630c7e) (w 0x86c14e873f043a 0x17cc1f786d70e82 0x199a10dc443089e 0x170c307863b16ae)) (q (w 0x2612152c21d01fa 0x7a418b865b0b76 0xbdc18d89f90476 0xa9423280990faa) (w 0x1a141ee80b7149a 0x8c02080ab0d02 0x1bbc38f806f0aa6 0x18fc3ef81070fd6)))))) (q (q (q (q (q (w 0x1bc227850709d6 0x1e5407f82ac8133 0x1bc02080990abe 0x14b458140998046) (w 0x46a163c0530a7a 0x222427b881f0382 0x17c163811b9086 0x2a8c20f8c6f0092)) (q (w 0x49c13f80fd0156 0x121421f848b0922 0x10426680230132 0x29344d687eb0dde) (w 0x18fc3f487590fbe 0x1d40828283016e 0x60c05c806f00c6 0xe74167874a8133))) (q (q (w 0x157c3ca82ad0196 0x140428a87eb0dde 0x1f844f084d10156 0xa0c31f8041020a) (w 0x134428a84eb04f6 0x29343f089e10132 0x18c03a863f0fbe 0x2660c180b900de)) (q (w 0x154c27582a51329 0x1f7c52687eb0e3e 0x1bc03a80990c7e 0x239458389168133) (w 0x29342a984eb054a 0x14c4d34183816e 0x9c602982708383 0x296a040c0530101)))) (q (q (q (w 0x14c1cf427b80a6 0xbf60298a8884ff 0x29f217fc053151d 0x14c1b2430180a6) (w 0xc8e0298a988643 0x2ada194c05306c1 0x14c56a432b80a6 0xcc60298af8865b)) (q (w 0x29ba1a1c05315f9 0x14c007434580a6 0xa3e029828e801f 0x4a16cc05305b1) (w 0x14c00a401380a6 0xd3602988bc802b 0x2e9a1aec0531749 0x14c55e436180a6))) (q (q (w 0xe2e0298b7a86cb 0x2eaa1ccc0531571 0x14c512439f80a6 0xef60298be88773) (w 0x27d214cc0530531 0x14c61f440f80a6 0x5de02981768823 0x60a029c0531591)) (q (w 0x18fc3ef87eb0e3e 0x192403a82830132 0x8c4002806f00c6 0x105617b87d48307) (w 0x8ec0f48b4702b1 0xbdc12c41598636 0x2a840ac87d484b3 0x32ac5ae82590f0a))))) (q (q (q (q (w 0x1b3c33d86850c92 0x9020acc0410cea 0x57c0d48b5d05a2 0x142412d832703fa) (w 0x85418d87d50f0a 0x1af4342864902b2 0x10433a86cf0012 0x119422883df08e6)) (q (w 0x1b0c38f8c630d0a 0x60c2aa85570ab2 0x133c1ee80b700de 0x1f7c01182ad0e0e) (w 0x1d431f87eb0dde 0x1402080630c92 0x192403a81070462 0x70c19540098462))) (q (q (w 0x21244c3888f1232 0x60c2ac80050012 0x239407f823100de 0x8c4324807500c6) (w 0x18ec155831e8013 0x87407e85c30c26 0x60c2ab84eb02b3 0x41c14e87d100de)) (q (w 0x10438f87df149a 0x18fc3f586ef043a 0x24118864900ea 0x2de45e6854c8013) (w 0x984068415f8c92 0x57c472424181fe 0x1a94120815f843a 0x148428e812f0dfe)))) (q (q (q (w 0x18c00484d10a2a 0x1bbc2a980050082 0x18fc3f089e10fd6 0x155c2ac864900ea) (w 0x8c403781830aaa 0x28d40af829c8013 0x148428e812f025a 0x2426984d50a2a)) (q (w 0x1bbc2a9804100c6 0x1d643f089e10fd6 0x192403a863f0fd2 0x60c2aa85570ab2) (w 0x60c337823100de 0x4be07f86848013 0x70c1cc415f8046 0x213c48f88950307))) (q (q (w 0x14031866911da 0x8c403785590012 0x17ec14086fc8483 0x1aac3e487d501a2) (w 0x1b5c36982750b2e 0x32ac11f86cf0daa 0x6e400380510072 0x165c06287d480a3)) (q (w 0x1441f787410e8e 0x1460dc80070046 0x1442f785070465 0x18c0378005024e) (w 0x1fac377823100ea 0x1d643ef87e10ffa 0x146267863f0fd2 0x1441188005029d))))))) (q (q (q (q (q (q (w 0x10405586ac80a3 0xe401a8caa818b 0x1e5436880c50073 0x14421f84430abe) (w 0x8c4031806f000a 0x8c31f87eb0dde 0x2d7455080a280a3 0x32440e4867b0502)) (q (w 0x104055817f030e 0xf7c23884730206 0x2404028819908d2 0x1bc02084cf0046) (w 0x1fac35186ef00ea 0x1fa43ac87e10ffa 0x1403182410c7e 0x1b4c01c40518462))) (q (q (w 0x1c00080d10d52 0x1b843418108800f 0xc00c80211762 0x162a001c007018a) (w 0x3242051c8331476 0x845d840c58082 0x337436e80c50032 0x1c001855d1202)) (q (w 0x278402884d10a4e 0x18fc3f587e10dde 0x14020806300ea 0x2292001c23100de) (w 0x20b440484fb0396 0x1e08d89170632 0x32ac024805f099a 0x154c03180050636)))) (q (q (q (w 0x107c31f87eb0dde 0x141c3ea823100de 0x2a8c23284510d9e 0x1bc08386850cea) (w 0x8c4020863f0fbe 0x12402f800680a3 0x2a8c003c41f18de 0x133405e8051024e)) (q (w 0x154c002804100c6 0x90405b823100de 0x1f7c4d687eb0dde 0xc31f87e90eb2) (w 0x10403181e10046 0x14601180030462 0x246432c833b0545 0x17bc42488e712fa))) (q (q (w 0x18c00280510bd2 0x1ff412080b70462 0x2654267863f0fc2 0xe40af40518012) (w 0x157c3ca879b0da2 0x14421f84430046 0x8c4020806300de 0x18fc3f586ef0482)) (q (w 0xad419140398006 0x1460ed82a3079a 0x1962062c36d0791 0x17a42f788e714f2) (w 0xe2084c7e10ffa 0x265201cc003020a 0x14040208bf90a46 0x904004823100de))))) (q (q (q (q (w 0x1f844f0803909a2 0x1444423411b8c7e 0xe74161891711ca 0x104031852703c2) (w 0x1fac3778241000a 0xe43f089e109a2 0xa84001863f0462 0x14020811b087e)) (q (w 0x140428a82410012 0x1f844f0803909a2 0x46e118806f0c7e 0x46a093c6430829) (w 0x21b2001c003020a 0x246408dc5271356 0xc42488e71336 0x1f844f0803909a2))) (q (q (w 0x8c403180050c7e 0xb0c11d40038012 0x188c2dc403983d2 0xb0c11d866703d2) (w 0x1bc2a988fd079a 0x8c431f87eb0dde 0x8620a7c9cd0736 0x8c4002814f043e)) (q (w 0x149c26883dd017a 0x20d431f87e113c2 0x20b20a7c231000a 0x57e4e688430396) (w 0x904001814f11dd 0x23ec0ed8238829f 0xf7c0bfc8ef106a 0x104031814f0332)))) (q (q (q (w 0x8c40378553000a 0x1d643f586ef0482 0x278429384d10fd2 0x219a0a7c63f0fc2) (w 0x199a0c3c1cd03b6 0x61c0ccc36500a2 0x234c47788fb106a 0x154c0318005029e)) (q (w 0x90405b823100de 0x3f42488158829f 0x103410d855e8393 0x1e5412081c90916) (w 0x134403782ad0f96 0x1bbc1308c630a4e 0x8c403180050082 0x3fc3ef8a4d020e))) (q (q (w 0x1fac38f8003043a 0x18fc3f089e1029e 0x4220a7c14f020a 0x212447389190236) (w 0x18c002863f029e 0x462084c0b70462 0x19d43678cab0092 0x1bbc07f8261020e)) (q (w 0x26ec10e863f0fd6 0x42403a884f020a 0x18c05b80030482 0x2411880050082) (w 0x154c26680068007 0x216c06f87e90eb2 0x20dc03188d5156a 0x122c526849101fa)))))) (q (q (q (q (q (w 0x148c5fb891917f2 0x1f844f084d30a3e 0x104004891f0006 0x26b4118806f000a) (w 0x1e477863f0fbe 0x24344f584bb0b21 0x5dc09a8b21000e 0x10443e8bf9090a)) (q (w 0x1bc5fb89190aa6 0x37c48985230a2a 0x216c520806311aa 0x2784269851f156a) (w 0x247c001863f0fc2 0x8c400288370012 0x1144405829c800f 0x148c09680070aba))) (q (q (w 0x2464004891f09a6 0x2fdc3f4875909aa 0x1bbc00187e113c2 0x18c477863f0fd6) (w 0x1e118804100de 0x2ad428a86af1069 0x18fc3f089e109a6 0x1c1188063000a)) (q (w 0xe62084c0030cd2 0x2ad40038669030e 0xc31f87e113c2 0x4b60ea80848237) (w 0x133408d88431056 0x8c40378553000a 0x145455a8669000e 0x18fc3f089e109a6)))) (q (q (q (w 0x3c3f9411b8006 0x22409a8131029f 0x203c50d81930982 0x121463783a700be) (w 0x154c0208bf910f2 0x1d643ef89ad00de 0x239c470863f0fd2 0x612044c23100c6)) (q (w 0x236c1f2808901fe 0x215c2c7858d09ea 0x238441988e71476 0x2ad428a85230236) (w 0x1d6426984d517ee 0x1f843f486ef13c2 0x19a4084863f0fd6 0x154c002804100c6))) (q (q (w 0x1c001823100de 0x14845a983c88113 0x27840e183a709a6 0x18fc2ac87e1112a) (w 0x1d4476884f0506 0x14031806f0112 0x1c00180090462 0x1e1c686f88007)) (q (w 0x26203ac66b0005 0xebc118807516fe 0x62a001c0090006 0x264198a931476) (w 0x1f844f08a8b02fd 0x154c00186690c7e 0x1d6118800500de 0x2384489857f10cd))))) (q (q (q (q (w 0x27c19240899086 0x6cc0af8b4d006a 0x1224249855d00f6 0x1bfc34d86cb042e) (w 0x1a9435486a70302 0x7b405580d118c6 0x133c3298b310b52 0x14042a98041099a)) (q (w 0x1fac351852300de 0x1fa43ac87e10f66 0x147c29380890c7e 0xc2cc80750a2a) (w 0xd6118800500c6 0x61c0c5857f10c1 0x2240048217106a 0x13541f1806f0aa6))) (q (q (w 0x18fc3f089e1006a 0x1d428a851f0a4e 0x8c400280630b32 0xee40ba40358006) (w 0x37c1b6830f161a 0xd203ac599039a 0x78201ac66b1202 0x18c26984d107d6)) (q (w 0x1f844f082310082 0x26600180351272 0x8da04fc0ff0069 0x57c04280ab8afe) (w 0x33742ae8009042e 0x10426681b90cf6 0x1fac377806f0aa6 0x147c28a80891272)))) (q (q (q (w 0x8c400280630b32 0xf8c1f58099013e 0x2ac10b40d18006 0x54c55081d30012) (w 0x124c2ae82150366 0x337437a807b0912 0x10433d86990d96 0x1a8c377806f0aa6)) (q (w 0x2243f086870fd6 0x18c2cc851f0a2a 0x26404f8231000a 0x49c0f683e307d6) (w 0x24e43ef80d10b3a 0xd408380350006 0x2643d98aa880f7 0xc49c87e100f6))) (q (q (w 0x22401081e08113 0x104031807b09aa 0x24e43f089e10462 0x2aba03dc003006a) (w 0x22614386f5042a 0x1f7c2cd85f9024e 0x19ec49c87eb0dde 0x1bbc04440998082)) (q (w 0x10433d89390fd6 0x18dc1ab86588113 0x26414085a50112 0x1ecc3f586ef0372) (w 0x22649c87e10ffa 0x2204cc3191225 0x211c04c8009862e 0x22240af8b228133)))))))) (q (q (q (q (q (q (q (w 0x2616180091226 0x56404c8049047e 0x141c32c833b09d6 0x154c03187610ab6) (w 0x1fac377871f0b32 0x16840f480b7149a 0x1a1c64987cd0ffa 0x19ec37a821500de)) (q (w 0x1f7c2ce81270082 0x2f4065808903da 0x278454584d1156a 0x1ec29389390fc2) (w 0xd40018231000a 0xc7c14f82c48133 0x85429386590c72 0x55c0048152813f))) (q (q (w 0x2e7404f833b02a2 0x26424484930aba 0x19ec64986f5042a 0x1bc2a9804100c6) (w 0x1a8c377871f0b32 0x2dc52686870fd6 0x167409381ed03d2 0x32c04485a10fbe)) (q (w 0x145458ab5017a 0x149c4f084d10462 0x24e43f087fd00f6 0xd40838003006a) (w 0x196405b8cae8013 0x1d44368527156a 0x239c48c8b3903d2 0x242f485ef1092)))) (q (q (q (w 0x27841188063000a 0x24e43f087fd0f66 0x234a004c66b0006 0x2dc4778907160e) (w 0x1f844f084d3006b 0x2411880630c7e 0x1ee58388ee80eb 0x22664980ff10e9)) (q (w 0x293404cc21d1971 0x57c1478994813f 0x2f1c59040ab91ca 0x27ac296853d038a) (w 0x142c541891310fa 0x27c0558837123e 0x24e43ef85990462 0x15742ad87608157))) (q (q (w 0x21d41f480410156 0x1041f5808901fe 0x278454584d107d2 0x1d400189390fc2) (w 0x1403780630012 0x56c48940758462 0x240b180748113 0x2de2055c23100c6)) (q (w 0x148404f88e50162 0x242cc800500c6 0x8c403780750a2a 0xc05589390fbe) (w 0x34608684d4813f 0x2754084c10500f1 0x166402080b10a4a 0x2ac49c806f0a02))))) (q (q (q (q (w 0x27c00282bf0006 0x18c00480750a2a 0x2bb405140b18462 0x13d425388db1526) (w 0x76c0588c030b1e 0x1bc2a98005057e 0x24e43f487590b32 0x145404f80890006)) (q (w 0x8c4031800900ea 0x2244651885c8113 0x1042ca8b9d1992 0x29343f087b313c2) (w 0x27e00189390fbe 0x22446a8285123d 0x27c28a800900c6 0x1bc03a85010156))) (q (q (w 0x241a03ac66f0462 0x543ee40898012 0x2f1c20880a3801e 0x13d443d81c514ae) (w 0x13d44e7852d0a7a 0x2ae47d88f5106a 0x29344bf80bd0455 0xfac26980750fbe)) (q (w 0x13441f4855d0ec2 0xc31f87e113c2 0x8c4020806f0ab6 0x1bc2a980050156) (w 0x1f844f08a8b00ea 0x22400182310c7e 0x2ae118806311a6 0x2a54058c4f5139d)))) (q (q (q (w 0x17d447f85950b46 0x14542cc85530cba 0x1ecc001808911f6 0x2ac41a863f0fc2) (w 0x8c4002806f00ea 0x2ae0828bf88113 0x2c1208dc0150fb1 0x154c5458959046a)) (q (w 0x1f844f0800300de 0x8c4002884f0c7e 0x54603a80091306 0xfa40f981e109a9) (w 0x104031870316c6 0x1ecc4f080090006 0x22403a863f0fc2 0x54e118806f0a02))) (q (q (w 0x1e621f855d00f1 0x1e40a985250211 0x213c0a885150a02 0x24002804100de) (w 0x22403a82310c7e 0x22404f88468013 0x211a03cc231000a 0x426333860f0256)) (q (w 0xd141388b87061d 0x20b408483ab0752 0x1441980790ab6 0xc037855300c6) (w 0x2404487df149a 0x1f844f084d3016e 0x25ea03cc2310c7e 0x42603a8089013e)))))) (q (q (q (q (q (w 0x10466480ff18c5 0x69c152415192f6 0xd144bd829b1992 0x55e020866102a7) (w 0x152c24081530cbd 0x5440a580bd02ae 0x2384084844909fe 0x140208063099a)) (q (w 0x1fac38f806f0aa6 0x22403a87df149a 0xfac54584d30012 0x18fc3f089e109a2) (w 0x2ba084c0030462 0x4c3f640af89ea 0x25420a8c00f002a 0x26444681c50316))) (q (q (w 0x1f7c526806f0aa6 0x1e40018a8b0112 0x18fc3f089e10212 0x1e604481050462) (w 0xd1204cc1050111 0x163c30e86670756 0x42632e8661038a 0x25ec4238153911a)) (q (w 0x140404f809900ea 0x22400480790a2a 0x8c4002806f0aa6 0x1e4280809f11ca) (w 0x224118806f00c6 0x263c0958900800b 0xc31f87df149a 0x20c2001c0050bd6)))) (q (q (q (w 0x213a002c0030172 0xfa456c40098cd2 0x27845e084d1164a 0x155c031c63f0fc2) (w 0x19a444a406f8aaa 0x1be037800880eb 0x26fa03cc3230791 0x2fe42458491170a)) (q (w 0x2262688b2507d2 0x157c3cb86df115d 0x12444df40998006 0x1dc452680990916) (w 0xe9c06240898112 0x22447f4099837e 0x1b8412f82248113 0x1704209868107a6))) (q (q (w 0xf4a04fc595137e 0x184c12f82a7197a 0x2b413487d1013e 0x1d8c5268bc109a6) (w 0xc3f087df13c2 0x23fc17d863f0b2a 0x224224844d0a0e 0x103a044c06f106a)) (q (w 0xe9c1e683c906be 0x27e41b882d02be 0x14037808901f2 0x226082883480df) (w 0x2b61b681d513ed 0x1bc044c0f50111 0x19a44a2857480df 0x2e406380f68173))))) (q (q (q (q (w 0x21e205cc06f0012 0x31c062ca8d077a 0x30e20abc83518d6 0x21412186150a5e) (w 0x2bfc41581599086 0x18fc33387e113c2 0x20b4419815f074e 0x3e42a984cd109e)) (q (w 0x2e4037855302ae 0x55e0638c6a8173 0x134a0adc8d5106e 0x1f844f086871746) (w 0x20cc41a863f020e 0x156c07a8041109e 0x1bc0ad80b90aba 0x2e60c1887680df))) (q (q (w 0x309444a41638006 0x1bc0b1866902ff 0x60e0cc88c482c7 0x616085815f0731) (w 0x6120ccc0b718d5 0x21520b1c06f02c6 0x21dc45a80cd077a 0x19a40bf88d0834f)) (q (w 0x2a2a0bfc06f0006 0x18fc44187e113c2 0xba450888891146 0x69c05b810b02be) (w 0x5fc0b185530006 0x62c45f416380de 0x69e612887882ff 0x109a0b1c16318d5)))) (q (q (q (w 0x245a0d9c48b0912 0x9c20dcc60f17aa 0x199c1d583a9153e 0x2a2c3b88a4d0372) (w 0xc45c88a3121a 0x15f454541b9838a 0x235406682170393 0x42c2a980b70372)) (q (w 0x2dfc635887d1226 0x2ba20b1c06f02c6 0x278455541d3820e 0x18fc0ed87e10306) (w 0x23ea10cc003118a 0xdac0e0421b820a 0xf2210fc3cd079e 0xb4c16f83230382))) (q (q (w 0x8960ed821f843e 0x22da115c2190436 0x134c2288ae9020e 0x18fc3f089e10d0e) (w 0x10400188d1116a 0x61c2be8afe8467 0x70211ac5591476 0xba41e683cf06e2)) (q (w 0x31ac06688670473 0x414469424191c2 0x3340e4886084b7 0xe94174805304b6) (w 0x228c12082e9079a 0x8d46358241016e 0x7244ac42358ab2 0x31ac4c180b71146))))))) (q (q (q (q (q (q (w 0x8cc11a898303b6 0x15742ad85530456 0x1be03781630ab2 0x8ae03885e31599) (w 0x8ce27a8071023d 0x130c56684df0b11 0x1bc1ad42358bc6 0x177c2dc406f82c6)) (q (w 0x30c5a94163840a 0x19a44c6884f185a 0x213a120c005016e 0x90433489450aea) (w 0x1ac433424180de 0x2dc42180c312f2 0x98642f884480d7 0x984061885f10d1))) (q (q (w 0x1403580b7015a 0x1ae635824100de 0x199c59586170651 0x20ac056c3a705d2) (w 0x20cc120c82d019a 0x2b443c4261800a 0x15641308a8d018e 0x702056c0050aa6)) (q (w 0x177c333862d0c06 0x210c0ea815905d2 0x211441980cd1056 0x2b40028553099a) (w 0x53a056c06f00d6 0x2b20acc0150026 0x1ae635806b035a 0x154c10c85590171)))) (q (q (q (w 0x188c2d940ad8006 0x185c1948b230c3e 0x231205cc3a70cce 0x21dc2ac818902fe) (w 0xf7402085530172 0x22d40668855039a 0x134c26880ad02ff 0x231c31f87e113c2)) (q (w 0x2b6035806f0006 0x25e203ac55900e9 0x6b61cc81db10be 0x6b403aca1100e9) (w 0x103a0d6c0b705d2 0xe9c0e683c515b6 0x28ec06681868433 0x93c032822e84c3))) (q (q (w 0x704100828384ae 0xe9417488e30bbe 0x8042ef8282850b 0xba419481c110d2) (w 0xf3414280cd074a 0xba403a8261079e 0x1bc03580ad035a 0x177c100844080d7)) (q (w 0x1ae0358c6a80eb 0x278426883dd02c5 0xc45c863f0fc2 0x1bc035891502b6) (w 0x5d41998380815b 0x1f5c03f81310326 0x464034806d00ca 0x216c43e81bb0486))))) (q (q (q (q (w 0x235448680cd0312 0x24242a981630466 0xf7403a8913016e 0x22e43f089e109a2) (w 0x2b45bf89150006 0x1ae31f806b00de 0xccc333861f0b69 0x8b417182711836)) (q (w 0x1f5c032825304ae 0x2ebc102885f01c6 0x1ac635406f8bbe 0x21ec66d880080d7) (w 0xafa03fc8590736 0x1f02031c64900c6 0x41c3f08ae913c2 0x31c41a80ad8c7e))) (q (q (w 0x1554635804100c6 0x312031c06b0aae 0xafc07a80b7160e 0x20aa062c6490aa6) (w 0x31c066884307ae 0x31ac2a984cd018a 0xf12031c06b00c6 0x90415f40c5881e)) (q (w 0x15642a980050c92 0x222c1de886882eb 0x31c04e836f185a 0x154c05b81750186) (w 0x18c6358559000a 0x33415f409d80d6 0x2a320bac6490342 0x62606388e113ae)))) (q (q (q (w 0x6241b78c2d16a1 0x133405b81750186 0x154c04e8c6b0c92 0x18e031800500d6) (w 0x11445748b071169 0x23244df83e90826 0x2784526860f09a2 0xe9c3f087df0cce)) (q (w 0x154c00188770c7e 0x15542ab85590082 0xd8c207409d816e 0x5d60e18a1113ee) (w 0x2b403f418990f2 0x2745838189019a 0x1ac0318041016e 0x1fe2aa85570ab2))) (q (q (w 0x2761b7839f1415 0x1eaa03fc07f18d5 0x1044056c00f002a 0x164429684b30343) (w 0x22fc27a8c0315a2 0x76c3f089e11516 0x6b600188c50c7e 0xd8c0e0840f0799)) (q (w 0x984120c9f706e6 0x902130c0b7160e 0x984635428383b6 0x18c03f81ad04c3) (w 0x5fa03fc55300d6 0x134c26880b7160e 0x231c31f87e113c2 0x70c4f9417f8006)))))) (q (q (q (q (q (w 0x2a02143c241035b 0x2740c482870afa 0x18c2ac817f0313 0x21520bfc07f00d6) (w 0x14445a80cd13ae 0x278433384d3016e 0x18fc60a87e10382 0x98400188c7118a)) (q (w 0x1ac2a9807f02fe 0x2cec189405180c6 0x56c41b80b70186 0x18c484857480c7) (w 0x30c6354063906e 0x18c4898a5910b6 0x1ac028883702b6 0x1fe1d58c0e80c7))) (q (q (w 0x5fe189815b868a 0xf7c48680710231 0x278457484d108a2 0x23bc31f87e1020e) (w 0x2354066885b0376 0x22e448480b702fe 0x16542d242618006 0x21f41308c6a851f)) (q (w 0x15642ab855504c3 0x18c028806b0aa6 0xa86082887c853f 0xa8e4778913038a) (w 0xa84152c3ab1825 0x23bc1518313068a 0x1972150c0b70aa6 0x1f454d8b2108f6)))) (q (q (q (w 0xd6c43e42a38756 0x198418082a3054f 0x216c1dd8a410b1e 0x154c15088d5019a) (w 0x51c0ca42a19226 0xa8463541478126 0x14414f806b00c6 0x18e063883480a3)) (q (w 0x31c43c406b91a6 0x178c21e4195905a 0xa865a18c2e853f 0x2562151c66f00a1) (w 0x464451804918de 0x23442ae8895038a 0x4c08d42ab8006 0x3e4427411b801e))) (q (q (w 0x58c1198b0a855b 0x134405b82ad07ba 0x18fc3f089e109a6 0x19ac46889071306) (w 0xb1615180510006 0x5e40c983a90701 0x121408d852f026a 0x260c1d785530156)) (q (w 0x9c20bcc105112a 0xbde1d582d18752 0x13fc08d86150cce 0x62c585807502f2) (w 0x73c44a8b370486 0x213c439879b020a 0x260c06380cd03a6 0x19ac468890711da))))) (q (q (q (q (w 0x134c26880b707ba 0xb1431f87e113c2 0x1442a980030082 0x31c47041798546) (w 0x13d422c42c59086 0x26fc47888a68633 0x12444df8846864b 0x5fc41643278916)) (q (w 0x19bc19380ab0ab6 0x134c26880b707d2 0x1f843ef89e1149a 0x1442a988350c7e) (w 0x25fa193c04102f2 0x134c061832b81f2 0x19bc31f87e113c2 0xc9e0bc8051064e))) (q (q (w 0xd5e2ef85ff0b6d 0x1f844f084d107ba 0x5e442282050c7e 0x21aa193c327000a) (w 0xcac0bc4381881a 0x278426980c30cde 0xc9c028863f0fc2 0xcae02081e0864f)) (q (w 0x71452b8bc70341 0x156c05541a189ea 0x68443b838d8aba 0x13d44e7852d0a7a) (w 0xc46288b7117e 0xc9c02081790aa6 0x161c14f439b8546 0x13d403888a3139e)))) (q (q (q (w 0xa7e1ee88fb152a 0x22041cec1c51145 0x4c00780150f5e 0x25ec0a9852d0a7a) (w 0x15744df84850aa6 0x29341f1848b0922 0x22220a9c63f0fbe 0xe7443043bb82fe)) (q (w 0x63444143c590a2 0x2dc2cc817f13da 0xa7c0a980ab0ab6 0x1040bc8553016e) (w 0xf8c1f4839b0546 0x8aa0a9c3270b32 0x54c635418d89ea 0x23fc2ca85a682a7))) (q (q (w 0x8d2115c31503d2 0x15f4268423589ea 0x8b4129415382a6 0x19456f85df068a) (w 0x2ebc42f80e30fba 0xc45b88fd040a 0xf4e1d586668737 0x185c33383ab1441)) (q (w 0xf5e4638adf068a 0x217c0bf81051115 0x278426980b707ae 0x54c1cd863f0fc2) (w 0xc9c0bc85530006 0x20ac066883282a7 0x63c0ca4327951a 0x154c26683e9071a))))))))) (q (q (q (q (q (q (q (q (w 0x65616283270a82 0x2f3447180c71089 0x1ac2688041032a 0x19bc16283270a82) (w 0x18fc3f089e109a6 0x1460bc805102a6 0x1ae2c684f51999 0x33442c81cf0a82)) (q (w 0x13442a988d311f6 0x18fc3f089e109a6 0xa8c0bc805102a6 0x2be0e780ae832b) (w 0x22fa162c8e11526 0x25ea057c8c5015e 0x12444df839b9146 0x16541cd43d78916))) (q (q (w 0xf5c5fc85070ec6 0x26fc113439b820a 0x97c12c848b0922 0x1f54283878717f2) (w 0x1982113c6e1149a 0xc0c19d839b19c6 0x2a2c05782270b3a 0x5e432485530006)) (q (w 0x2dc3ef8a4d0d1a 0x74c3cd8b370296 0x134401181070d02 0x278426980bf0082) (w 0xbc40828a430fc2 0x18fc3f5871f032a 0xc02113c0510546 0x222c12fc661054a)))) (q (q (q (w 0x414521822719a6 0x13442a9814b058a 0x54c31f87e113c2 0x654151817900a2) (w 0xe341ce8878844f 0x238454988e307d2 0x2a2c11b42c5916a 0x334082886910ce)) (q (w 0x154c0018227058a 0x134c26880b70082 0x54c31f87e113c2 0x1460ca82a300a2) (w 0x19244db85df0b65 0x183c33342278b32 0xc11388b4846f 0x278426883dd02f2))) (q (q (w 0x1440a9863f0fc2 0x290c0d8886682a7 0x231437988548363 0xcec22342278006) (w 0x3341138adf06ae 0x654028815305e2 0x1fac34681790546 0x278426984d107ba)) (q (w 0x1982028c63f0fc2 0x2bc42a41538602 0x5e60ad8660815f 0x23ba0cac57300a1) (w 0x89e43d88fb0132 0x210c41681bf0109 0x3e4415408581f2 0x63c47d42a390b2))))) (q (q (q (q (w 0xa8c042855310f6 0x14428a8553099a 0x63e07a8834810b 0x212151c66b106d) (w 0xab448340858112 0x1440428527058b 0x154c0bc887a810b 0xd5e0288515010a)) (q (w 0xd5c07c81791059 0x21402885150aa6 0x89a042c089032a 0x25fc42c89070cd6) (w 0x5e44834089832a 0x154c43d80890a4e 0x2562044c0510a2a 0x89e46889831146))) (q (q (w 0x2bc50f83c510cd 0xcac00c842d044e 0x27843ac84d5016e 0x11bc31f87e10fd2) (w 0xc5fc852308d6 0x14428085150aa6 0x6540d880890082 0xdb410c40af810a)) (q (w 0x86646288891226 0x220a0c1c1831171 0x245204cc90d0132 0x61401085a900de) (w 0x1d4c3d981e10ca6 0x228c04c84cf084e 0x8640d880df0306 0xdb41dc41e18006)))) (q (q (q (w 0x2b12113c0df09ae 0x89c0378a8314ee 0x60c451809903c2 0x6c428a80df0432) (w 0x87c42d40998006 0x6c4001809910aa 0x78652288c48133 0x163c12b86290b6d)) (q (w 0x26210cc2050bbe 0x122424585530cd6 0x23440bc88768133 0x78450f82aa8657) (w 0x78600184cd01be 0x16344ff83e5084d 0x3fc33a81e110ce 0x1fa44d68759020e))) (q (q (w 0x20c3c4863f0fbe 0x2bc24584890132 0x14428a85530362 0x2240428041032a) (w 0x260c0bc88888113 0x140c44540998aa6 0x1f7c526888d137e 0x220a057c1c50c7e)) (q (w 0x19846378345054a 0x228c15581190092 0x78600185530656 0x26f427a82191615) (w 0xcac44a87d900ca 0x38c06a80030aa6 0x78405b84d507ba 0x1f7c4d687e90eb2)))))) (q (q (q (q (q (w 0x86631f87e113c2 0x22040a088150025 0x11ec1b38345054a 0x86432e86610b1e) (w 0x1d640f080d501c6 0x18fc3ef87e9135a 0x122c2488099015e 0x149c2928bf9090a)) (q (w 0x14542a980890296 0x1040ca80510a02 0x19ac4894089810a 0x2240ca821a8133) (w 0x73c3358182815f 0x154c001885501be 0x19ac42d41838a4e 0x149c0ed81cf03c3))) (q (q (w 0x10342ca8a9c8433 0x1bc48a8a83122e 0x24342c784a70ca6 0x37c4518515044e) (w 0x8640ca81830cd6 0x14404280af0aa6 0x89c10f81e0844f 0x14429381830432)) (q (w 0x60e0578085032a 0x93400982b300f9 0x78640a822d08f6 0xc3405387dd0b12) (w 0x3540718113022a 0x16540868a36814f 0x23f414f81e90206 0x1574020885f062a)))) (q (q (q (w 0x23fc4bf8003116e 0x782086c55300a2 0x1f740a0858f00ca 0x354071830d014e) (w 0x19741b38345021a 0x241c4bf86610296 0x14542a98003116e 0x5f4042819500a2)) (q (w 0x4140c180af0112 0x19ac43e40858112 0x21407c88328113 0x8e433588d4814f) (w 0x215c0e78003116a 0x147c47080a70a4e 0x2382057c08500a2 0x21e2086c085032a))) (q (q (w 0x7860e28183820a 0x86608282a510f1 0x2ae29285010155 0x2ac0d983e312e5) (w 0x1fa43ac88d710ae 0x13d446d85710c7e 0x2bc47681e10b1a 0x29c02885150aa6)) (q (w 0x8640a98085021a 0x2bc476810d03c2 0x14428a8553014e 0x21604288d3010a) (w 0x210c053c0f911f5 0x2be028851f0157 0x1fc2086c66b1481 0x231206ec0d301ba))))) (q (q (q (q (w 0x2bc08680030472 0x14428f852710ce 0x2be028851f0132 0x43616b82e304e1) (w 0xc1c26a8025052d 0x1a3408382f103a6 0x7863f089e10fd6 0x21f210cc1950155)) (q (w 0x216a0d6c1ad0376 0x23ea113c873050e 0x2ba426a4287832a 0x2fe42af846f0f36) (w 0x7843c642978a02 0x41c14b80830f26 0x78608287e113c2 0x15743b0429f8082))) (q (q (w 0x90407f89cd0cf6 0x280426a8913004a 0xa7c066852518a2 0x1fac3f0868d13c2) (w 0xa1c31f810705e2 0x1040ca88c51306 0x140400180af0432 0x23ba057c08500a2)) (q (w 0x133443d885905f2 0x2bc02885150aa6 0x86636781fa832b 0xd620cac66b0329) (w 0x6d417980a104ee 0xc1c185872b0d9a 0x9400f87930222 0x12242498083003a)))) (q (q (q (w 0x1a8c4f0829709aa 0x1f8400086b70d1a 0x31c31f87250fd6 0x2bc2b8808500a2) (w 0x19fc11482ae803f 0xedc1d883470db2 0x12443c482f30b7e 0x1d7c185848b0926)) (q (w 0x1c0c2948111060e 0x11bc00e80250002 0x10426a801f0e4a 0x1adc34689e1149a) (w 0x18fc3f587e10fbe 0xc0ca8835018e 0x15c404280510a02 0x21ea000c18f015e))) (q (q (w 0x2d34477801f8396 0x18ec2df88fe8107 0x122c248808318a2 0x1a34526804117f2) (w 0x133431f87eb0fbe 0x15c428085150aa6 0x42928085015e 0x23ba000c18f00a2)) (q (w 0x28645b88590472 0x63e2b888591482 0x6560ed81cf10b5 0x6d64f58bbf1219) (w 0x2bc114c003031d 0x73c42c42778002 0x9de3358276850f 0x10b42138037052d))))))) (q (q (q (q (q (q (w 0x1d643f089e10366 0x145466640378fd2 0x103447f4297920e 0x23d414b8427053f) (w 0x16342c784f5094e 0x1d6428a855304ee 0x4143863f0fd2 0x91a13bc051015e)) (q (w 0x21c26a830507ca 0x1042ae84510206 0x40e0ed88ee810f 0x22fa123c001015e) (w 0xc43b80870162 0x1a341a4810b0aa6 0x18fc3f089e10fd6 0xa5e0e2887a8163))) (q (q (w 0x206403882350465 0x1acc1c883bf0592 0x21c53a859900aa 0x9405882970aba) (w 0x2784628830b05e6 0x1fac3f0873d0d1a 0x91c1a489230c7e 0x154c0cb81c503b2)) (q (w 0x10405785010a2a 0x21406680010216 0x21e02882770a4a 0x2c64778241120d) (w 0x241a11ac003116d 0x149c043892300d6 0x14542a9800104ee 0x6057808500a2)))) (q (q (q (w 0x1334415812d106d 0x231a035c5710a2a 0xdc1ee83e30172 0x22fc082855310ee) (w 0x16342c784f5094e 0x145400188551172 0x1ac0ca863f0ae2 0x214000804101f2)) (q (w 0x21e057855300a2 0x2e62a984f50b19 0x862096c2391219 0x1ac4500867506a6) (w 0xdc26783e307ca 0x122431f87eb0d1a 0x148c280804117f2 0x4b60968860806f))) (q (q (w 0xc07f80b9006e 0x65408385710a2a 0x21400080f900d6 0x21c057855300a2) (w 0x19540e98304806f 0xbc4280855d08a2 0x18fc3f5868d0082 0x19ac01b406b8a46)) (q (w 0x214000805100d6 0x2bc2b8805103c2 0x214000863f0082 0x1f542ce81fa806f) (w 0x1a1433a87850d9e 0x941a0835101fe 0x149c500830509aa 0x1a344f08037019a))))) (q (q (q (q (w 0x1043f587e10fbe 0x431f810705e2 0x1442808003010a 0xde09980c48003) (w 0x23ba028c2bf106d 0x19a40028907013a 0x1ec483406b91a6 0x1ae337806a80f7)) (q (w 0x20d2042c24111d9 0x6f442c408782ae 0x2c407a88ef10f6 0x148428f8005106a) (w 0x24ca035c06b010e 0x19bc035408786ea 0x146334805080d7 0x143348087109d))) (q (q (w 0x2a04415882d037a 0x27840828c65106e 0x20dc028863f0fc2 0x146035866f01f2) (w 0x1ec4768a5110ad 0x87c042406b91de 0x31ac334803480f7 0x1ac50a807a806b)) (q (w 0x145428f852111de 0x2c201ac235006a 0x1ae3348859039a 0x11fc01985b1080d) (w 0x178c21b82570c6a 0xba425588f500e2 0x75c2bd84a71022 0x13b420480b1032e)))) (q (q (q (w 0x1dc44f089ad0f3e 0x19a4266806b1502 0x1ee29a8b208067 0xce11a803311dd) (w 0x23bc001806b116d 0xce01a80330a42 0x13fc2508013012d 0x4cc3b089d10326)) (q (w 0x97416d838b07d2 0x22ac0e383cb15be 0x2a044d1885506ea 0x234458388b51192) (w 0x2dc011867b0cd2 0x26b402084d309a2 0x22e443b81c3074e 0x234460688548047))) (q (q (w 0x8c28a851f0a42 0x41407f810713c2 0x22e431f87e10fbe 0x402880330006) (w 0x19a46128b048047 0x1f5201ac1050312 0x1ae342859d072e 0x402880350065)) (q (w 0x6b413740358046 0xad41a2408590b6 0x12f4622865f0c6a 0x15b459040878c0a) (w 0x26b44d140af8ad6 0x134c27f877104c2 0x5e405b854b122e 0x2dfc43e80af02fe)))))) (q (q (q (q (q (w 0xcc08280850296 0x14401180350002 0x18c2042c4cd0ae2 0xd9c1a2810d0c2e) (w 0x181432e865f08f2 0x3161d483388173 0x8c5bf80b90109 0x6b45224085806a)) (q (w 0x134c54080b710b6 0x235431f87e113c2 0x4142b884cd010a 0x1440198023006a) (w 0x24ac03540238002 0x1ae26a8307060a 0x74c51a89a3122d 0x26b407f815500d6))) (q (q (w 0x1f843ef868d13c2 0x18fc08382f10fd6 0x148448f87a911aa 0xd401185150a3e) (w 0x14402080010066 0x8b404880468047 0x5400980168067 0x19bc0114035801e)) (q (w 0x23bc0ea80a08047 0x7a023c14b11f6 0x23bc469821f01ea 0x1401188fb106a) (w 0xc3c0f485a480a3 0x20cc082809e810b 0x8c002805101f2 0x23bc11288d280a3)))) (q (q (q (w 0x1e2048c23511f6 0x21dc2b483a7054a 0x22e445a81db020a 0x245203cc003118a) (w 0x1943eb8baf0372 0x7142b4811900d2 0x26b40e884ec813f 0x27c05b84d30ee2)) (q (w 0x244c43e81c5036a 0x61a04fc105030a 0x27544c1821f0a4e 0x932050c2250a2a) (w 0x5da0abc22d05ae 0x53442d81858262 0x1ecc4d68ac509da 0x1bc43a9875113c2))) (q (q (w 0x1f5c5d789151506 0x464024806900ca 0x7140da841f0082 0xd1433041879226) (w 0x216c293891f0313 0x714152818701be 0x3fc083887d0ad2 0x14540508913020a)) (q (w 0x1440488079013e 0x69a04fc0010046 0x1e404f88d5020a 0x14601180510122) (w 0x21ec03cc56902fd 0x66441a890701ea 0x8c02888fb0cd6 0x3d44ce887a8123))))) (q (q (q (q (w 0x23fa04fc83510b2 0x44400e80a18fca 0x146c06181a509aa 0x20d4483897f0a4a) (w 0x26b4276803b07aa 0x1f843ef86b713c2 0x244335863f0fd6 0x234c02880230002)) (q (w 0x5e458d817e8123 0x2784419866b109e 0x20b42b4863f0fc2 0x3e44218051020a) (w 0x26f2048c0230122 0x15b461d418789ea 0x22241dd80b90ad6 0x278426980b70333))) (q (q (w 0x23ec082863f0fc2 0x69600188c51306 0x58e1ee81631529 0x13b40d3c29f11e9) (w 0x58c2688771135a 0xc640d341ad8466 0x26b427681b58812 0x6b405b84d30ee2)) (q (w 0x2a2c5ef41ad846a 0x14f432f81a1117e 0xa9419583450a5a 0x234443b8569038a) (w 0x256420689948343 0x220c2068b088373 0x68411981b900f2 0x26b426984ed016e)))) (q (q (q (w 0x18fc3f087df13c2 0xc0d281ad020a 0x8c02880910cd6 0x228c49741a18002) (w 0x134c27681c5016e 0x4144f089ad10f2 0x234c31f87e10fbe 0xc0d088b511c2)) (q (w 0x68600080230122 0x69600181991189 0x1fc403280330311 0x10240d280d501c6) (w 0x4144d6888909da 0x260c47d863f0fbe 0xce28a8003118a 0x69626185e30c65))) (q (q (w 0x1dfc47e87b30455 0x58c0da84ed179a 0x8d41198907046a 0x19ac0d080330a2a) (w 0x244000802300a2 0x1f74032815682c7 0x241c330830d068a 0x8d40b180d501c6)) (q (w 0x24433581a10a2a 0x15a40bc415780a2 0x6b6468887702c7 0x14540d682330371) (w 0x29c44de41b58006 0x11bc28d8065098a 0x38c26a88730fb2 0x6d405b80df01aa)))))))) (q (q (q (q (w 0x14540d68041160a 0x53426a41b58006 0x2144441888b07c6 0x8cc52c8bcd00f2) (w 0x4220a6c5150082 0x4a2084c5150ad2 0x42442888830a36 0xf7452c8041031a)) (q (w 0x6d40a680b709aa 0x1ecc4d684ed035a 0x41407f810713c2 0x55c31f87e10fbe) (w 0x24433580030066 0x1454000802300a2 0x4a406840338342 0x234a068c51b0816))) (q (q (w 0x54c42b41098066 0x13b427a88db01a2 0x27844d6858d054a 0x1f843ef8569038a) (w 0x3fc083863f10f2 0x23844768109020a 0x19ac0d085150066 0x402880910082)) (q (w 0x9415440338046 0x24601180aa80a3 0x14643ea859d0e89 0x135427680250ca2) (w 0x28041828aff09a6 0x26b44c180b70213 0x904522868d13c2 0x27343f587e10fbe)))) (q (q (w 0x23ec17881050c7e 0x231449684cd1226 0x1ac028414d8006 0x14626a84d3060e) (w 0x23320abc02311f5 0x3740288065083e 0x24b42668a45016e 0xd1c0fa830281bb)) (q (w 0x6b619e86f88343 0x314443381b101b9 0x55c178810501fe 0x26b4276803b0cd6) (w 0x1f843ef868d13c2 0x2440a6863f0fd6 0x8c0008003118a 0x918066))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4464589504579193462869),(1,544992735355641897),(2,6198790622437203173461),(3,122105418783589787358388268),(4,1134990677102043160),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(15,1013416029835411486),(17,4464589504579327680597),(23,1139536062668251304),(25,4464589504578656575540),(26,981897982155915292),(27,477902286077325449020279333019),(28,10921269719486788083750),(32,67),(35,707117922350710824),(40,4605566718693379222019119705173781192745566214),(41,1013416030843027613),(42,11363649248705133256724),(49,684593876228808725),(53,37728802559536162911351181507737600328370181259270),(55,69219194392096892892946496),(58,125907236135081),(60,1139534412930867348),(61,76472712479359561232523328),(62,14027448510),(63,14899601567),(64,4422080338314117699579800034803847),(65,557140121178931974744186470430),(66,881470134163100590107704205410),(67,1139538262832521397),(68,864777998263328798),(70,1139531116745236680),(72,8264686338857887260757),(74,8265100717857529208985),(76,1008911878036856928),(78,139101174407337),(79,68010194875562013005103132),(80,465523892125557326400481605695383390961668),(81,981897982155735094),(83,123151745474585),(84,7674606730971398152334),(85,123155503644759),(86,8043708269822064246824),(87,1004414879975858240),(88,761196306277859382),(89,307042075775561167789715668996),(92,139101979713705),(98,103366643671194),(104,462801633169899980844313658383171229728774),(107,7859209275848755560580),(117,711654512695975969),(123,1135006070264832052),(126,108202919607636518030991401),(129,1013398437112578102),(132,2531938579353495862633636833430820761417144606200489721876),(134,12483698857),(135,11363433064927097757716),(139,1860043277261791305),(141,1135026966690889852),(145,981897982155816976),(147,1860055372157902903),(148,2150158273491421285300415744196626),(149,13208364209366676987945),(150,7379458825786608844828),(151,15089828501749569208324),(155,999920078253432979),(157,1031441426146336915),(162,1013430876934627488),(163,549711271537550549223010877575),(164,1031443076219478164),(167,65894058146388948185825332),(168,119860593524838),(169,139102986289309),(170,990897479460094016),(172,981897982156111924),(173,1139532764200476831),(175,869283245211238424),(177,1139534415548293279),(186,1139516819939516569),(187,549711874266461908909627220116),(188,1139532766280851615),(191,1139532763663425684),(192,99135754523020228232028167),(193,810734800184205364),(194,549711874266461908909560070291),(195,1013420427748515976),(196,139102986346670),(197,1013431975439237273),(198,1013420430231675033),(199,8301723919100282208284),(202,1013398437112578076),(204,76472823047214768398794782),(205,11363577185613537157125),(207,1062977069368598727),(208,11363649248705133297709),(210,1071980419862626473),(211,109957001830454),(214,122105418783588687511142444),(215,99135754491495030840434713),(216,725163659088871452),(217,12101532538946816909380),(219,119687567306487366009823269),(220,1135017065582354503),(224,12953575596),(227,106115489849489),(228,4464580495730469937225),(241,8302025743848468652185),(242,1013430876733251744),(243,1607840598483181641),(252,10773132750418941878276),(254,10773348927599370608644),(257,1013430877136027808),(267,67102466970721374605377560),(269,123151745474591),(271,106115020169376),(275,51082871951987997015261212),(276,4563921007047490529722015913787420),(282,6198651001501764984886),(283,14899724399),(284,106114214789277),(288,139101174309024),(289,1013431975707672733),(290,1013430876330598560),(300,15238406774648604123174),(301,98961885397023),(303,9335052421371327144093),(305,1806001728584532012),(308,1842020080779730948),(310,589428548463732511108972005697780283940902),(312,12483674284),(317,8302007725051375820960),(319,106115691282591),(320,14020088505352482938909),(321,1139534413736255641),(322,58337718263382866656002100),(323,1013398437112496156),(324,1071984268623061157),(327,13134568226422474448932),(332,139102986428590),(334,67962785135264329750536289693427089414),(335,47833655337014),(336,886453928013460644046087569448),(337,864774699728445464),(338,122057536045215),(339,105563720179776),(340,6896266878941755315403101130768388),(342,1134990677303287863),(352,76473302878739515617616004),(354,138548666662999),(355,1139534415615606886),(358,14610298723676822274079),(360,105015038804127),(364,106115355779217),(370,139102985756733),(379,12819202207),(382,106114684543133),(383,9298230997419579277484),(384,139100905914525),(396,1013420430365892761),(400,103915996954781),(401,106115557138606),(402,906280312082334367367880622150),(403,810733705034899477),(404,106115557081245),(406,106115489857695),(408,1013416030843011231),(411,1139534415078301844),(415,68009198643308840133836824),(417,139101174472878),(418,139100905971886),(422,123710025072775),(429,105558955261983),(430,139100704645294),(432,8412697195593711812805),(434,869299743590973588),(444,16980025517),(448,702609375525134364),(453,12953534641),(459,1837536825943236669),(460,12953493664),(463,139101174489269),(465,972883633055670408),(478,122058743996573),(488,80273342496835),(489,130856783306911),(492,108311694327940),(493,109411205955716),(502,11953868506667541897220),(504,11953940565911115702276),(513,954875284611965060),(514,1026932878649892996),(519,106115355779241),(524,6494042136800291520647),(525,13423403142),(526,13826056326),(552,15053020595190753755202),(554,112709740839044),(557,113809252466820),(560,120406322233476),(587,169880721203220),(588,139103590326429),(596,99135754568063921825587268),(620,12544240884268099248148),(623,125359158239381),(702,22885113960),(704,130856984756383),(727,3166850113202627131669033295454382120826470417),(734,990890882390327348),(755,255046176864326375480163336233),(760,9335083947120890716324),(763,107599010100150317097787465),(765,1639370194458083372),(774,1135037413527748780),(777,201218077605934),(798,235303676428338),(827,1531277205324406804),(828,1769950938648330244),(829,1787965337157812228),(830,886396201694690895436865437737),(831,1751958533056086060),(832,1823994134176776196),(834,1842008532686258180),(837,3514653),(838,3547445),(839,8412616103304641421340),(856,51177164312283063796289460847652306950),(858,1013430873175613521),(859,3547417),(864,139104261513405),(865,3547421),(881,3350823),(883,7261835529744121302002566739337252),(884,2109531549725444853037173026586632),(885,3481897),(886,89464348038150891925479432),(887,3547433),(889,139103590686877),(890,1783483730447679532),(891,20737630312),(892,1819512527466643500),(902,15237560095721850101786),(904,2531609),(908,257522660298858166140035997704),(911,3547447),(926,3547457),(929,3252549),(938,3449161),(939,3481929),(940,3514697),(944,14610298737421724516418),(945,229256362475570),(946,217710752022574),(947,1801508028924248122),(948,262472305868950137102397882384),(953,12581143384562709635110),(954,12581242475300793319484),(956,3514709),(958,1013430876397371551),(968,118761550553109),(972,80273342496875),(977,3514721),(978,257515709381291302889053274120),(982,1026900988382969956),(983,900800198816596040),(985,3416421),(986,3481957),(989,31133566412661804285370376),(990,257522661737870854669256146964),(991,3481959),(999,981901280825409620),(1002,227057339220018),(1003,864771401797632064),(1004,1134987379439861884),(1005,80273342496854),(1006,80273342496822),(1009,3449209),(1011,3088743),(1014,80273342496870),(1015,684627416702812184),(1016,1008886589873487968),(1019,881506399244266231986032812052),(1020,107598382910851808959569961),(1023,126034354072493372836585513),(1025,1031448024021803144),(1034,123709823869082),(1035,127557242003632),(1052,11363464595622852796441),(1053,119860593524856),(1061,1071986467176579241),(1065,4464580473187864035364),(1071,125906229469332),(1079,761196308493181061),(1087,3136252770294190981140),(1088,711649014467035166),(1100,1139538264174731440),(1103,23958855784),(1104,1071984270032773325),(1105,8301940149613870915732),(1108,1013431976445812881),(1110,123708548309145),(1112,544994935452770340),(1113,1135034664748851407),(1117,1062977069301235887),(1132,139104127516845),(1145,4464580473187864035348),(1157,125352446599209),(1168,128108407095337),(1169,4464580486932766040093),(1170,1139534415280120004),(1171,8302007721203017785480),(1173,11363649242107861958661),(1176,1071986467579347120),(1178,6936790989775047549029),(1179,123709823844559),(1180,206716307021865),(1181,1134999473195065384),(1182,881479806750249127858513158242),(1183,106114684674208),(1185,80273342496888),(1187,120960574455877),(1228,123709823377553),(1232,1540287703718486089),(1233,1540287703919812687),(1234,1139532216054775836),(1236,11363577188362450542617),(1238,3383639),(1239,12654934849062871531528),(1240,3383607),(1241,131401304367238),(1242,11363464594523139842073),(1243,1067452076055625780),(1244,1067469668241670228),(1247,13208364209916567396422),(1248,977347095474798616),(1249,977365239832772680),(1250,977347096280104984),(1251,990910679572979865),(1252,11400380605617169367072),(1253,33551602609416438540681262),(1255,1013431976714764489),(1256,869282149592932494),(1257,8006643616846426308648),(1258,139102986444981),(1260,139102986346669),(1261,977365238222061640),(1262,977365238222078024),(1263,2287643992259098345492),(1264,3416405),(1265,12581116359116990316576),(1266,8006751703236677795904),(1267,1062975419631304873),(1271,977365237416656950),(1272,8412724170455587283040),(1275,106115489931424),(1276,14905446628855839596585),(1277,130857723297873),(1278,1013430875927609497),(1279,8006589573650897764380),(1280,1387138925356941332),(1281,689132664657707060),(1283,1139540463667650736),(1284,117110606307475),(1285,106115624304809),(1286,129757942775983),(1287,1139538264442929327),(1288,106114684543129),(1289,16980344893),(1291,1026924081684324520),(1292,27716837426),(1293,123708011438222),(1295,139102986346653),(1297,1139529467276009625),(1299,3416373),(1300,139102986543292),(1301,139101979771037),(1302,2793781),(1303,1535756613347213332),(1304,3136252766445698842644),(1305,3136252767545411797012),(1306,123314344747336099095494722),(1307,31435797993682745161973780),(1308,139102516584605),(1309,6641553030194527731764),(1310,725163659089330240),(1311,1044941227764777096),(1314,8265096201062352887956),(1315,139104060448981),(1317,881444743842984925567394422825),(1318,3383655),(1319,1139541563179573456),(1320,1139516819939500185),(1321,1139541563179573424),(1322,139103322153148),(1323,1013428677374107801),(1324,139103321890973),(1326,106115624149152),(1327,25390246441303524251942918),(1328,905329639316308104),(1329,1139516820409262233),(1331,2531625),(1332,11400556238304780271652),(1333,1044961021927170212),(1334,99135754459968184181399577),(1337,1387141674270367780),(1341,1396149973036736550),(1343,109962438058089),(1344,1531277205324603421),(1346,130857454665901),(1347,4464575992129231691817),(1349,1531279404817883209),(1352,8191210155471317229725),(1355,1261096408027660296),(1357,120960977199261),(1358,267426484283635819374929559620),(1359,12148121748),(1362,648565628093014025),(1363,86867257507865),(1366,9335115397541893799956),(1368,869296994543140880),(1369,130857454641328),(1370,1531292598487195668),(1381,267426484283635815526437519368),(1382,8560302678878136598664),(1383,8302025743848334500000),(1384,9335065929974206242976),(1385,12581165904211053658180),(1387,1013431976446255264),(1390,109959283810345),(1391,16980418748),(1392,3456759802610970310560007358970267057571020804),(1393,102765373077730827701256277),(1394,972894630655205529),(1395,1071982620496699568),(1397,1062963874222170272),(1398,99135754491495030840434705),(1400,139102919237789),(1401,13208332683068834390054),(1403,1008928926910234782),(1405,1139534415280119956),(1407,1531292598487392285),(1408,2109625644956638050465994297081897),(1410,138549069316183),(1412,10604036183),(1415,105558955261977),(1417,13893091487),(1419,462801633332184016474497205829285567700998),(1422,108202698242201285109932073),(1423,1139527817539059832),(1424,981897982156210240),(1427,16980082861),(1428,139104127295679),(1434,707149264137011320),(1436,1603340298196131876),(1439,11437229051170506792998),(1440,257522057164172478927826354196),(1441,1612345848116297735),(1442,13208337187768912715823),(1445,3088741),(1447,7121258459652959666300),(1450,1697874653382606856),(1452,139101174489276),(1453,13134568226422474448964),(1454,178283313818643190094904737796),(1456,139104060186805),(1458,125352446599222),(1460,1652857348336697348),(1462,108202919607636519910301769),(1463,99135754491495030974652441),(1464,118760477499525),(1466,1026940575633997924),(1467,3088713),(1471,138551350992993),(1472,1603340298196131908),(1476,9298059812248247607377),(1477,3991977687542609296293890848450006720660520964),(1478,105561505857633),(1479,119860593524822),(1480,5771616281),(1481,10603905049),(1483,1139532215585316984),(1485,99135754586070623149162501),(1486,13208332683068297371689),(1487,12987449133546267705376),(1488,119860794826872),(1492,657599221734236191),(1495,1031423831812808851),(1497,972894630655205523),(1498,16980287693),(1499,86867190407193),(1500,1067478469435760772),(1501,70124191575281692797108358),(1502,11437445232199360462895),(1505,103366241001625),(1506,8302034751047723458720),(1507,8302007724501753921695),(1508,68010157747890537750462598),(1509,8302039249149590962200),(1510,16980418780),(1511,1013431976445870173),(1513,1044961021591658672),(1514,108202919607636520111628361),(1515,1013431976714739913),(1517,1026920232118288516),(1518,127558718234797),(1520,130857722839121),(1521,139102516682909),(1523,120960776314949),(1525,31435871794169839217836052),(1526,1031445275444158665),(1527,1031448024491663561),(1528,1062977070509400240),(1529,32644834507279763442794516),(1533,1013420428419661977),(1534,1387141674270367764),(1535,8560320698224448217257),(1536,120960776315013),(1537,8302034753247350628505),(1538,206716306792489),(1540,103366643671197),(1541,1535760461839351828),(1542,139102986444957),(1543,14899724463),(1544,247607956756593339174915981316),(1546,139103590424749),(1547,1013430876733087897),(1548,11363757329598631878676),(1550,8818588621107931717828),(1551,20871848040),(1553,8707908163810620702888),(1555,4464598511778850947140),(1556,8302030241949530955840),(1557,1044931332160127112),(1560,1013431976714305681),(1561,139103321948317),(1564,981897982155882520),(1565,1008926177124515936),(1566,139104126533686),(1568,130856984895678),(1569,15101190334),(1570,1139541563179376841),(1575,1013428676367425684),(1576,11363577191111095369757),(1577,14899863742),(1578,15680200877151237996552),(1579,711652309847171096),(1580,8302034753246813757597),(1581,8302007727800557535380),(1582,1013430876934611104),(1583,8302034753247350349981),(1584,107598235323386772274618404),(1586,869299741644218392),(1587,1026932878649892999),(1588,15973466207),(1589,544992735691186196),(1592,869299194304913561),(1595,12751593567),(1596,1067469673342738564),(1597,1013416031782568089),(1598,1531292599292960788),(1599,11363649242107862130708),(1600,1031430430090764457),(1601,10330307299411780313096),(1602,1044931881915957381),(1603,68916889244805179399897220),(1604,1135013221117460604),(1605,51177306242105847302383458256748167174),(1606,2028486098790218399601680219283477),(1607,864795044384989340),(1609,119687567288493311217205314),(1610,17614096571487847391846150224063021060),(1612,990909029500002437),(1613,1531279404348022804),(1616,99135754595085519656919108),(1617,107598235323386772274356229),(1618,4464575970687882534953),(1620,105561505865782),(1621,6004316231099598000573751083728900),(1622,11437445230550093045801),(1625,144295177574126863061208438789530416365572),(1631,487301631484059930168359232224634370834436),(1633,98961885397017),(1634,1072180899449401205105204060198),(1635,11363649245956354228265),(1636,108203325431501441642864647),(1646,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754725 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc57f804710b1 0x18fc3f089e10046 0x15a443d40478066 0x145441a80f50106) (w 0x18fc3f089e109a6 0xcc0488063099a 0xde19480368107 0x2bfc02880d109a5)) (q (w 0xa9401b882b064e 0x319427685690326 0x27844d6882d02be 0x1f7c08280ff0d1a) (w 0x10441b87eb0fc2 0x3e4178863f020e 0xbec01180010106 0x1600280910066))) (q (q (w 0x28201bc0630065 0xd2428d830b004a 0x1fac34684cd013e 0x26b4276803b0082) (w 0x134c23785150fbe 0x18fc3f089e109aa 0x140488037106a 0x1201bc0010066)) (q (w 0x150412f40518cd6 0x15a4028884f00c7 0xbc4628882b037e 0x24431f87eb0d1a) (w 0xcc0028105105a 0x8a2002c03701f2 0x2440028033019a 0x5ec29f8012806f)))) (q (q (q (w 0x9c416c828d012e 0xca409981350796 0xa940c986670946 0x21542b483a71436) (w 0x4b2028c8b910ee 0x19043b14083832a 0x13445458129191a 0x228c041840b19ba)) (q (w 0x4144d684ed00a2 0x41c3f087df0cf6 0xc01b82f10c7e 0x2fc05b80410002) (w 0xcc0668195019e 0xde2be8091000a 0x89c0ca8239122d 0x13b44518083081a))) (q (q (w 0x1f7c08289ad00a2 0x65401b818f0c7e 0x400180b7019a 0xde00280910066) (w 0x1a344f089ad0211 0x18fc3f587e10fbe 0x8c000804705e2 0x11e01b80410066)) (q (w 0xc45b81030161 0x9f40358c1080a3 0xc1426984d5004a 0x3fc34689e11402) (w 0x41c3f587e10fbe 0x11c02882f10c7e 0x2440198003006e 0x69a01bc0050082))))) (q (q (q (q (w 0xc45b82871146 0x18a023c0cd016e 0x21dc42a80518ad2 0x228c0dc406391a2) (w 0x220c2b4825e8107 0x144446409f8a82 0x228c041809f081a 0x2dc001866b00c6)) (q (w 0x13b402381050362 0x24431f87df135a 0xcc0668001006e 0x2182041c0050046) (w 0x18c45180830702 0x33402381050362 0x13b43358003016e 0x431f87df135a))) (q (q (w 0xcc0488005006e 0x63434740238046 0x134c28a8873179a 0x1f844f084d507ba) (w 0x2062023c1cf0c7e 0xb341df82c9031a 0x19ec15480550df2 0x1ac409480250d02)) (q (w 0x146c17a82f30616 0x22dc0238c510692 0x104001819703b2 0x1fac346873d0216) (w 0xf74269866b0076 0x18fc3f089e109aa 0x20e00980ac808f 0x23d204fc0130145)))) (q (q (q (w 0x11c11a829f17f6 0x43ef89ad09da 0x18fc0118091000a 0x3042002c033006e) (w 0xc140358025068e 0x1417880ff1402 0x19ac01184d309aa 0x27844d684ed0076)) (q (w 0x1fac3f087df0d1a 0xcc02080370c7e 0x134a000c0010006 0x7c47d4005979e) (w 0x17842078256803f 0x462011c2051902 0xb7c13f403380ca 0xcc201bcc71079e))) (q (q (w 0xdc1b98363081e 0x11e2ef862c8077 0x61a035c3e51929 0x6c408c409180e2) (w 0x163a050c0b7019a 0x26bc27640a3896e 0x294443040ad881a 0x2058c90d12b2)) (q (w 0x2dc42f40bf9202 0x3465c084d5130e 0x76c06ec0f91091 0x19a448c897d043e) (w 0x239c00188cb0cd6 0x372081c0bf0002 0x3444a983dd031a 0x1ecc526898f16da)))))) (q (q (q (q (q (w 0x25f43f087df13c2 0x17b42f5866f0c7e 0x239c05f80031196 0x27448c40bf8002) (w 0x232c081899b017e 0xe00088e70006 0xbc431f8a190fbd 0x600080031202)) (q (w 0x2bfc29383550ee9 0x2fe2ca8aca8007 0xbfa068c52f1075 0x9c206ec61705ae) (w 0x178c61541039812 0xb5c11682548213 0x4b607c884c8253 0x23c41d83451451))) (q (q (w 0x132405485670ac6 0x2444ab408f9862 0x4ce2b3883a8153 0x250a0a6c5670145) (w 0x354071830d0832 0x4f45e441578232 0x20ec1258898827b 0x250c06a813d062a)) (q (w 0xb5c0ab806900ca 0x19844cf81c5068a 0x23c0e2899f029a 0x18c2047c1c5133e) (w 0x51c4a1413d8c32 0x250a0a3c0d501c6 0x15ac41d414d80ca 0x148450f887082af)))) (q (q (q (w 0x1a44a1415f8a2a 0x16d2019c0330232 0x20ea0bdc5ff0bbe 0x3fc0354147828e) (w 0x1144083868480d7 0x1943ec41879346 0xc845e1418f80d2 0x37c190830e834f)) (q (w 0x6e633d8c92836b 0x268c213855500d5 0x1ae083840d1342 0x2a2c0d980191965) (w 0x1d643bc84ed0852 0x41c3d887b7135a 0x10345f585a701fe 0x2a7200cc3e30b2a))) (q (q (w 0x183c4fd41b3881a 0x7462068bd5084e 0x31e2059c46d0165 0xc542dc85b50062) (w 0x74e19083128063 0x13420c3c9ad030d 0x12a451a41e195a6 0x1a144f087571516)) (q (w 0x2b400d877f0f02 0x4b2056c0191342 0x4d441d41f58002 0x86654d883a83f7) (w 0x224a112c0011209 0x107c0548227820a 0x8a606f83148153 0x293431e831b15e5))))) (q (q (q (q (w 0x7843b887790c96 0x8a443885271516 0xf8c2ca801903d2 0x1042ef898b1326) (w 0x6608582250002 0x8a40e981ff01b9 0x17d40f040dd81be 0x29341f1859503a2)) (q (w 0x2a2c3bb87570ee2 0x37443885271326 0x37632480011316 0x6406e82050061) (w 0x4b40008957099a 0x4b200cc001044a 0x260411280190152 0x8140bd40198002))) (q (q (w 0x1e429681468153 0x224c0e28569011e 0x267c05c8a59020a 0x2a44c540798002) (w 0x403c812c811f 0x247203cc0011302 0x6403c40dd813a 0x14fc0684019844a)) (q (w 0x185c16b8ae680f3 0x18041fa85b681a3 0x15842b2883a828f 0x87c0e1822683a3) (w 0x4336891d025a 0x55e2b6815683a7 0x264c056857700d5 0x1ddc4d6875701fe)))) (q (q (q (w 0xf8c54581070ee2 0x18ca035c0010082 0x69c5d0861705ae 0x199a056c5e315e2) (w 0x43430b8255056e 0x69e1898367068a 0x954114c3a90219 0x170c30782130cce)) (q (w 0x10da115c595137e 0x8ac20484eb173e 0x1dc44f08a4d0f3e 0x2dc4c984df09a6) (w 0x224c0ab817f02f2 0x2b443881ab020a 0x1ac4ab80710bc6 0x2e408580a91316))) (q (q (w 0x640e9899f02be 0x8940968001044a 0x74c4cf80dd0002 0x6611280010032) (w 0xbfa035c3e303c1 0x2b619483710c2e 0x66000801911d5 0x56206ec4170025)) (q (w 0x28ca0e9c52d0a7a 0x125420e41f783ee 0xca115c439087a 0x28b46284033830a) (w 0x8ce1788a81045b 0x2bfa11ac2b1045d 0x632116c2f1045a 0x255c261831904f6))))))) (q (q (q (q (q (q (w 0xea45484239938a 0x1ddc2068c54848f 0x12428a8a8b1326 0x21fc05b80a10066) (w 0x100c03a898b07c6 0x224c20f84cd10de 0x44c081cf0486 0x28625b883a8067)) (q (w 0xa94123803304e1 0x224c4c081cf0ad2 0xbc41a581050002 0x2474482822d10e2) (w 0x44268019133e 0x8b443881cf0472 0x267c48e8981120a 0xce000884d0032))) (q (q (w 0x4116c66d133d 0xce000891d0066 0x5142b184bf1075 0x241211cc5930b1a) (w 0x7d6000810b03ea 0xca125c0f91209 0x414482403383ea 0x284412ec893049b)) (q (w 0x97e1748001109a 0x209c54084ab13c5 0x65c0e681d710e2 0x7d412f803284c3) (w 0x97e2b0883a8067 0x27da137c56918bd 0xca41e742778652 0x73413b427d839a)))) (q (q (q (w 0xe9416983cc84ef 0x135213bc1cd04ee 0x278418382a9004a 0x4bc1cb427f944e) (w 0x1d8c182892b09a6 0xcc3248a2713c2 0x4be2ca801905e2 0x9c20fbc3eb03ed)) (q (w 0x64a143c2e105aa 0x18ec18441fb83f6 0x2714002428d946e 0x14f441d40058ef2) (w 0xa0c48e42978a5a 0x1354516828c853f 0x2f1c296883a851b 0x255c4e28ad10b1a))) (q (q (w 0x21340ba891c8553 0x26fc5de86128557 0x271456842af9326 0x972158c98112ae) (w 0x33443881cf00a2 0x260442680330032 0x158c41d42b58002 0x71402842bf978e)) (q (w 0x1c541f1800480a3 0x21c41a48c5110fe 0x224c0e2856900a2 0x6448282f1020a) (w 0x44c0884d0066 0xec12e4005856a 0x2604002891d03b6 0x16000884d0066))))) (q (q (q (q (w 0x1a01dcc4502ad 0x133452240078712 0x972028c0b70ae2 0x33443880510376) (w 0x6b2028c0010032 0x1dec346830500aa 0x2ef44d18a3509a6 0x264c097871b0efe)) (q (w 0x3fc0fb86810d0a 0x6411282f1020e 0x14602880011282 0x15608281751125) (w 0x14028891d044a 0x16000884d0066 0xaa2028c5151799 0x4be4c0884d038a))) (q (q (w 0xafa028c05109a5 0x255c4e2812f0562 0x4be4c0884d038a 0x21c4066849718a1) (w 0x2f340d6c5150a82 0x262c00c822505e2 0x44c08033000a 0x21340198981053e)) (q (w 0x186c10c429f8002 0x182418083ab0cce 0x22ea10cc65d0cc2 0xaa61b48301021a) (w 0x20ec2ef85ff15be 0x55a158c5490a6a 0x86610c865d0c12 0x41443888930562)))) (q (q (q (w 0xcc00c82250466 0xa7c00080051316 0x15602a8904800b 0xcc4268005123a) (w 0x1be2002c1f50002 0xce1a3833d177a 0x7d62b5856d013d 0x100a03dc54900f5)) (q (w 0x293437342258016 0x7c41f18a30853f 0xafe51784d2856b 0xa7a164c7791501) (w 0x16943dc87b10dde 0xa7e178859503e2 0x1fe2166cc150381 0x19842fa851503ce))) (q (q (w 0xa320f3c3e30cbe 0x962146c3e303e2 0x18ec51b42599362 0xad60f883e3056a) (w 0xb4e18582e50fed 0x21da16ac59f09a9 0x148443842d98396 0x224a130c261039a)) (q (w 0x44c942df8386 0xb96033811885c3 0xb062d982c10b71 0x82e1fd820b0b71) (w 0xbe646285d712f1 0x283212ac40f04a9 0x2b7c1b183430716 0xc262e3890b0bfe)))))) (q (q (q (q (q (w 0xc2446481751611 0xb864c982e1108e 0x1c7437587bf0dcd 0xf22187c2f103e2) (w 0x32b41c3810505be 0xbc47542df861e 0x2b7c4c5890505be 0x265c00288cf109a)) (q (w 0xc6e56f898a85bf 0x154426432b8b9a 0xb8416f832b119e 0xb7e56f884480ab) (w 0x277a195cadf118d 0x95c066821303d2 0x1c414288fd04aa 0x253c434839f0742))) (q (q (w 0x298c1e3838715be 0x171c16f832b05d2 0x42e885c90002 0x4ba02ac2e100aa) (w 0xc1444987150592 0x241406682f1020a 0x23ac1ba88710676 0x18b2142c05506de)) (q (w 0x17fc164c2550572 0x21a420780710686 0xd8c32488550162 0x17fc4bc40b186ea) (w 0x95415c81a50c5a 0x103c50742df80e2 0xd8c41888450686 0xcc650788c68657)))) (q (q (q (w 0x7a43168a011879 0x95612a82570572 0x220c0b080770b5d 0x1c4075881912a6) (w 0x26b44d1825500da 0x1dec3b8868d0d86 0x17242e385211502 0x1de14d80cd0002)) (q (w 0x1dc16f82831299 0x171c1c5833102ea 0xd0c00085c90ba2 0x2c41ba83630676) (w 0x171c02a80410656 0xa1400085c90ba2 0x103c164407785c2 0x22d44db80710686))) (q (q (w 0x192403b88db1066 0x171c02a836f06c6 0xa1400085c90ba2 0x174c0f3405585c2) (w 0x224c2ac826080ef 0x2c60ed81c31302 0x1dc1e482cd1315 0x27dc46740778162)) (q (w 0x15417080b100ee 0x14545804077909a 0xc6c2e983e30cc2 0x642e5808e83cf) (w 0x1dc47581e7119e 0x664cb805505c2 0x17c11f8a670609 0xb0c558821d05e2))))) (q (q (q (q (w 0x262c16683cd120a 0x2c406685d3051a 0xaf4529407791d6 0x171c2e583cd1316) (w 0x1dc4678005081e 0xd0c43888eb0162 0xcec1b1837506de 0x265c02a82e10032)) (q (w 0x173c0004019909a 0xb8402a801900ef 0x23f202ac24b0033 0xc24000408f95be) (w 0x3c00987ae8163 0x3d400f41e7802a 0x3e447f401f81f2 0x98600085c904ab))) (q (q (w 0x6413080f9011d 0x1c44185408f80aa 0xa162e488e48507 0x22dc2078a0f11f9) (w 0x171c1a1826101f2 0x23c1b180b10002 0xad200cc01900aa 0x174448b40558bb2)) (q (w 0x1ee154807a811f 0x2c63468bfd11dd 0x216c06684d30ef6 0x2b7c28a833b00f6) (w 0x172448a81550bfe 0x23542e38649122e 0x2474000808f1172 0x172448b407b8032)))) (q (q (q (w 0x55600c891d0002 0x23c45c82050b69 0x171c0aa89150bfe 0x1ec00c891d0002) (w 0x1ee30382d08033 0x23e303828b0c59 0x1ed40aac5cd051d 0x1c3c28b818684c3)) (q (w 0x28cc18382bf07d2 0x682146c2f103ee 0x33c57082cb14d2 0x414449812f051a) (w 0x874187810701fe 0x173448280f905e2 0x23ac4c5899303e2 0x33e00c89971282))) (q (q (w 0x17fc56f837d1845 0x4bc11341a18bba 0x21c4119828d81f2 0x33c00c89050342) (w 0x33e46788eb12ae 0x18ec17a82f31715 0x12a40c08b168343 0xf8c2ec87590ef2)) (q (w 0x176452589928303 0x265c4a081810f6e 0x13b435a84268303 0x1ec43db89ad0eb2) (w 0x73c4c9840d1496 0x21c40c089810a82 0x15406380cd109a 0xc6c02ac5d907c6)))))))) (q (q (q (q (q (q (q (w 0x8640b9811c8303 0x213444988710376 0x241407c81050466 0x1544c580190302) (w 0x13dc4c088eb119e 0x606067841f099a 0x60402a86f31315 0x86606788eb119e)) (q (w 0x264c2e9840d1715 0x1dc40f581ef149a 0x18ec17a82f3155a 0x265c28a81ad09a6) (w 0x262c2ff80191282 0x1544c58bcd00aa 0x8644758871019a 0x15606788cf0302))) (q (q (w 0x33e25985670b11 0x6062b5856d03cd 0x4ba10cc33306fd 0x7ac181412f8496) (w 0x51e2ee814683d7 0x2d72147c5d10dd9 0xc8408142a98082 0xde0e180368207)) (q (w 0xa7a0bbc1bb02ed 0x7c4373429f8b9a 0xae62e58bd4856b 0x61215ec3e30bcd) (w 0xdd405640d381a6 0x15b42b58c38815b 0xb2628a82bc830b 0xc1a168c7731935)))) (q (q (q (w 0x1a344f0827f05aa 0x1c4a13fc7830efe 0x3074315426184c2 0xb7e39b83be85ab) (w 0x4ca170c24b1099 0xcc43f41338ac6 0xafc3bd859f0e3e 0x9fc4d18a3509a6)) (q (w 0x172c0fb86850d02 0x2c9a019c2f1020e 0x91c15282710602 0x205c114866683ef) (w 0x3fc019427f8c2a 0x15400289411326 0x644828981132e 0xac45e6403391d6))) (q (q (w 0x21c4019898b0563 0x15447589810466 0x264a019c9050032 0x154002812f0b96) (w 0x4be0198571132e 0x6b40978bcd1315 0x23ac48282f10066 0x1dc2019c25d0032)) (q (w 0x5fa097c77b198a 0x17fc56f85b5061a 0x55c4c985cd1316 0x241411385c7010e) (w 0x7da0bfc9570066 0x21c41bd8a2b02ae 0xd720d6c1970356 0x494062c345018a))))) (q (q (q (q (w 0x1144309870d0536 0x7de234829d0fa2 0x2fcc65181ed0165 0x177452740b3946e) (w 0x183c0fb80b31316 0x192431c863b0b82 0x8740bf8941132e 0x1bbc482810701fe)) (q (w 0x1ddc3da8a4d0ef6 0x264c3b889ad1346 0x1e7c2bd84a712ae 0x224c0d6815f13c2) (w 0x2ce00c8033049a 0x5844c5849910e1 0xaa437a809b03da 0x8ec11f801b0cf6))) (q (q (w 0x2ef41d98389076a 0x1e7c2bd80b3063e 0x278438f86ef0d86 0x25044cb84d30ef6) (w 0x87407c815f02fe 0x241408380ff1326 0xcc1268893035a 0x55c03f409b8032)) (q (w 0x177456f8087068a 0x26c14689048167 0x2cc3de898a8137 0xa34275889302be) (w 0x255c0198905020a 0x26c4c9821d1326 0x262a04dc90502fe 0x1efc57989e100a2)))) (q (q (q (w 0x8744d0877f0f02 0x2b7a028c9051326 0x4144c5889302b6 0x154c4c9821d05a2) (w 0xcc482809b00a2 0x143c09480c480a3 0x354071883b1286 0x1c40d3827f02f2)) (q (w 0x3e4449884d02ae 0x26e05c8905020a 0x171c0198957119e 0x265c02888cf000a) (w 0x264c2e5898a8167 0x2cc094c0a9018b 0x1444678997000a 0x4d40c940338066))) (q (q (w 0x2ce2b28bc480a3 0x130c2ff819f0839 0x285a0adc5e1124e 0x55c1e9415f86ce) (w 0x2e5c30a82270206 0x24141bc8a2b0cc2 0x2120bfc05506f6 0x7841f481870f62)) (q (w 0x13fc4c985cd0b2a 0x197c2fa84810a96 0x265c05b84cd0cc2 0xcc05e80cb1282) (w 0x4aa042c8710a42 0x26b452689a30eca 0x173410e823b0dca 0x9641c482de833f)))))) (q (q (q (q (q (w 0x67e0db819e834f 0x19ec209804b0f75 0xb7441381a7033e 0x12f430286310586) (w 0x165415e815712ae 0xeac4c98667043a 0xa6c4a089970032 0xcec1a282270c2e)) (q (w 0xcc05e80cb010a 0x21c429080190356 0x1544c5890502fe 0x1434333404b919e) (w 0x255c1598ba1010b 0x171c2e9862d0c56 0xacc04240bd8c2e 0x1774043862d0a96))) (q (q (w 0x185c24c8bcd0bfe 0x18c2042cadf068a 0x11e437285f10072 0x154c0ab811708fa) (w 0x41444983ab0cce 0x87405e808512ae 0x24141a286171326 0x13342ff8adf179a)) (q (w 0x260402a88cf0096 0xa6415986328097 0x218406688da810f 0x5fe1648992817b) (w 0x262c467804b02c6 0xa34482822700aa 0x67e482804b0ae2 0x185431882b30ccd)))) (q (q (q (w 0xa5c1a28565096e 0x12c2ff8bcd0cbe 0x53a025c055033e 0x15942b0834d002a) (w 0x53e0ab827e80ab 0xc040a98a2b172e 0xeac01d8666833f 0x224c0cf803b8c2e)) (q (w 0x142e38905020a 0x33443889970096 0x67e47589570066 0x265c00285c70135) (w 0x26e025819f12ae 0x33443882b10189 0x265c02580050066 0x4a447540338136))) (q (q (w 0x265c02580050066 0x172446440058136 0x25ea019c90b118e 0x62025c8c50ba2) (w 0x204dc0050cde 0x12a062c0050066 0x1400c80010cde 0x5442e880828253)) (q (w 0x18ac296853d0c2a 0x171c53f84c3179a 0x31400280010bfe 0xa1447140c58252) (w 0x67e4f8897a8253 0x1400c80010cde 0x6b607c8846834f 0x9fc163858f038a))))) (q (q (q (q (w 0x172447f89510986 0x1400085c70baa 0x21120dbc569018a 0x173c4a780f90122) (w 0x3140db898511fa 0x69e0d380050002 0x1400085c91611 0x222c08288fc836f)) (q (w 0x13420d3c1a7036e 0x7a41ee8303145a 0xcec2ff817b0b66 0x2f3432f82f10a2a) (w 0x171c04d88fb036f 0x3140d385ff0002 0x19bc470409b800a 0x6600280190136))) (q (q (w 0x26e2ff81b711fd 0x17fc55681e902f5 0x1c406e815a836f 0xc9c05e89ff0632) (w 0x14f42a081b7019a 0x26c2e78bcd0a5a 0x69c06280010b8e 0x26e00280190ae2)) (q (w 0x18ac5e6861503a5 0x23942e788db0986 0x69c2ff80190136 0x1600280010b8e) (w 0x6642285c9108d 0x26e2ea85c912a1 0x26c4a785cf1309 0x6407c8b648137)))) (q (q (q (w 0x1405481a6817b 0x1ecc1694005818a 0x20a054c1f1144e 0x1972062c5310a86) (w 0x14f43e740dd91b2 0xa54108415b8a5a 0x20ea0d3c24f190a 0x9c20dbc5310a86)) (q (w 0x150c01a41d38566 0xd4437c40358a62 0x151c0a941e18682 0x4c00a83d882a7) (w 0x139a0f6c40107fa 0x3e455341f786c2 0x114c22b856e8467 0x536034814c849b))) (q (q (w 0x219a045c08b0149 0x2dc0708bfd0692 0x541ec8924814b 0x23425f8013001e) (w 0x14e44fe8593028a 0x2dc4a3425989e2 0x1a02054c0a90ffe 0x7860f080bb0192)) (q (w 0xcec1a489a50cc1 0xa160db84e284ff 0x181419a81570325 0x1974330829904e2) (w 0x53c0db428d81ba 0xec146814f8a86 0x95a01dc25d0bc6 0x2f3464c80dd0422))))))) (q (q (q (q (q (q (w 0x1c42f18817036e 0x187c0ab8666851b 0x53c32e42978c0a 0x54c0ef83a9052e) (w 0xa3417582d7021a 0xebc17d803b0bc6 0x7c41308cc68077 0x2f3432e898b0bea)) (q (w 0x196c1e1813c829f 0xbd452f41df8686 0x197c19d83030616 0x22c466485f508e2) (w 0x1a340028a8703e2 0x18fc3ef8a4d0fd6 0x14c427042618ba2 0x6dc304865c851b))) (q (q (w 0x45a14bc56d02ae 0xa7214dc0fd18ee 0x24ac5a087130dd6 0x41c07f86790192) (w 0xbc40f885cd0b2a 0x314c0db42a9843a 0xaa44c58bcd052e 0x89c15583a7119e)) (q (w 0x264c4a0810b120a 0xb845f18871075e 0xebc3388805100e 0x1e4421342978c92) (w 0x1e843468755060a 0x171c253857b0f4e 0x1454303862d0c62 0xea414c810d04e2)))) (q (q (q (w 0x103430a86670756 0xec04689571076 0x55c178827f0ae2 0xee5da81051126) (w 0x185433382290c59 0x2f342ff85df036e 0x20ea114cbb502ae 0x199c30a81b70a26)) (q (w 0x98c3b342ab976a 0xefc13c87d5065e 0x57409282ab070e 0x1a2c39c8bbd02c2) (w 0x1c3c38a8a271362 0x9fc4cb8649060a 0xa12092c2f11326 0xaba0aec6670c2a))) (q (q (w 0x586526810716d2 0x109c3ad87510e3e 0x171c4ab83dd081a 0x18c43168ba109ca) (w 0x14c40db86070c2a 0xea414c810d04e2 0x2ec064815d0756 0x262c2ca8125016e)) (q (w 0x155c2aa85730452 0xbc44a0803b0aee 0x2134082889302ae 0x6ac5da89930496) (w 0x209a01dc297123a 0xa2c16786310972 0x181c39b865f077e 0xea465682711362))))) (q (q (q (q (w 0x185433383870756 0xec467814f036e 0x55c178827f0356 0x24744c981051126) (w 0x21c201dcbb5052e 0x92c426803b1446 0x3e462b403b920a 0x30e42988660829f)) (q (w 0x57630b86150686 0x3e40ae81850ccd 0x5765da814f074e 0x61632f8b29078d) (w 0x2dc432d884b0809 0x7a427284e302f6 0xbc45fe8303016e 0x17fc445417b8676))) (q (q (w 0x18fc2e385c90c5a 0x185c0bd8a270fc2 0x2ed417481850686 0x2b7c33e888a82f7) (w 0x8a619d83510682 0x220c30b8c69022d 0x2dc56f81490686 0x8a46638bfd1116)) (q (w 0x1a345268cad070e 0x18fc3f587df0e3e 0x4140bd88770ba2 0x21420bdcb0905e2) (w 0x5ee5f1817b020a 0x15ac33086c10ccd 0x2ed404180c50453 0x2dd2062c3a71626)))) (q (q (q (w 0x2ed43308adf0a62 0x6040a48b7484c7 0x2ff415280b70ad6 0x984131833b0686) (w 0x1a341d38b13176a 0x9e62e8863f0fd6 0x293413c840d0535 0xe9c2e8863f0fbe)) (q (w 0x544298822884f3 0x2ed40ba80c504f2 0x5ec1d38b130386 0x4fc1bf415d82ba) (w 0x14c428980dd0cc2 0x1fc0a98b131642 0x24320bdcbb5015e 0xf7425384b51942))) (q (q (w 0x2dc272828b0c62 0x1fa4346875917fa 0xcec2e3863f0fd6 0x181c30a865f011e) (w 0xea429882711642 0x2bc03f817b0532 0x57448b810510fa 0x6120aecbb505f6)) (q (w 0x8cc41a422985d2 0x196c5f0857a84f3 0xf745ad427f8a2a 0x197427088fd0bea) (w 0x1ecc3d1827f179a 0xa1631f87e10fd2 0x14c432d89310add 0x44c08442978cce)))))) (q (q (q (q (q (w 0x30042718bb90422 0xa5c5e6865d09c2 0xf041b983430c2e 0x4261748241030a) (w 0xd0c1c586170509 0x7c4458411386c6 0x2b7c32f88fd0bea 0x42445b85d10226)) (q (w 0x21ec42c8559033a 0x2f8c17d857104f2 0x1fa084c15d11fe 0x27a089c34303ea) (w 0x2ed408986610a62 0x57408483a71626 0xec337815d11de 0x4260388a608077))) (q (q (w 0x2c4c03f8343163d 0x89c5da83a702ae 0x53c13c415d920a 0x2c2408b8882833b) (w 0x7d631f87df020a 0x27bc2ca84ab0365 0x7d447f88fd1022 0x139c2fa809b07ba)) (q (w 0xa5c32e8553179a 0x15c400286170cce 0x103c0e0834309e6 0x90408a81d706c6) (w 0x6ce114819d06e6 0x1f426581d70799 0xa5c5e685e50c66 0xd0c0e0838b0c2e)))) (q (q (q (w 0x13cc2b8837306c6 0x12ac44141f5976a 0x12ac4f74211901a 0x15ec10881051022) (w 0x187c07586670aa6 0x181c0e0818505da 0x7d4330865f0a2a 0x1fa43d18be3000a)) (q (w 0x6742798a7f0c7e 0x45c0a840eb8366 0x1fc2a9856b0302 0x6061d38b130686) (w 0x17d40f8815502a1 0x198432f82630a62 0x1f843ef87b30302 0x2c4c5da8a7f0c7e))) (q (q (w 0x30e20aac0c5074e 0x1fc2b5818181f2 0xe9c58983430226 0x14c413081508227) (w 0x13cc089866104c6 0x2ed40628155083e 0x27a0aac3a71626 0x44c33085310302)) (q (w 0xe9c5898bb502ea 0xec0ae80eb02aa 0x44e08b87de81d7 0x841f08555030d) (w 0xc0c5fe84270af6 0x1a343ac87a301fe 0x1f7c3f489150352 0x18fc2dd88130fd6))))) (q (q (q (q (w 0x10342e784a70972 0xa2c14889e50c62 0x197c41b86150676 0x136c30380f91642) (w 0x9c442d85150a62 0x245c17881530532 0x5ec477807f0752 0x24245da82a7015e)) (q (w 0xbec002866f1232 0xaaa010c0eb0076 0x37414c8271066a 0x41c1f38b6882ab) (w 0x1d5421382af01fe 0x1e743d0871f149a 0x57620689410f4e 0x5864a089b102c1))) (q (q (w 0x109c02683e10371 0x3240b087510856 0x9fc2aa81250176 0x262c413859502ba) (w 0x16ec2e384a70972 0xa2c148808f0c62 0x185458983a904e2 0x6dc26d865b090a)) (q (w 0x265c4a081550a2a 0x3e44e0840d05e2 0x54c43881ab120a 0x55c4c9800500fe) (w 0x1ec589404d976a 0x1fc0268b1f0cbe 0x24745da825d02ae 0x8601d80eb0042)))) (q (q (q (w 0x21e201dc4310c65 0x60a026c36f04b6 0x50c006820f169e 0xba416d838b0672) (w 0x2b7c32481850382 0x22c203dc65f0c0e 0x23fc47e831703d2 0x13742fa807b11a6)) (q (w 0x198432f8adf0a62 0x309a026cbe3009a 0x4a42ca85f507ba 0x2f342de865d09c2) (w 0x9c40e08617052e 0xdcc1b188e50716 0xba03dc64906de 0x2b7c0c1808f813a))) (q (q (w 0x234a075c57100f6 0x1ec0758adf011e 0xa9c0108571009a 0x15ac03f404d8cde) (w 0xdcc1b1815904e2 0x1ee1d38b1306de 0x199c1f685530af5 0x2bcc14e860f0e92)) (q (w 0x1e8c2d181070256 0x7cc37787b3149a 0x1fac3f087df0fd2 0x10410e89391162) (w 0x3143ee85950b92 0x5400781a9013a 0x48c009815102b2 0x145429880350bea))))))))) (q (q (q (q (q (q (q (q (w 0x198432f81c704c6 0x145da8b1300f6 0x13401083a717c6 0x1ee1d48b12806b) (w 0x1fc298835d1642 0x23545da80af02f2 0x84337804d006a 0xdbc56f802e806b)) (q (w 0x178c01d404d813a 0xee27384e309fa 0x202047c03504b9 0x1ec1384081807e) (w 0x55c0bc807f036e 0xd44758bb506f2 0x139a010c08f0042 0xa2c31840359772))) (q (q (w 0x99c1d6407b8c0e 0xeac14c408f84ca 0x2be1418110813b 0x25ec43382a911f5) (w 0x238449688c512f2 0x199a062c807100a 0xe2c30b83cd0b06 0x181c1b183430382)) (q (w 0x31452385390cc2 0x5407640eb97c6 0x300433381db0ac2 0x7041c58617079a) (w 0x2f8c5da8afb0686 0xd8c5238607126e 0x2f8c06285390cc2 0x77c57540c581d6)))) (q (q (q (w 0x30ec13882cd00fa 0x197c523853106c6 0x17fc5da8c15179a 0x4460ed825881d7) (w 0x192433980eb0189 0x2a2062c3af0042 0x1f8429c8a130a72 0x3ae2eb80a98c7e)) (q (w 0xd8c1a1838b0279 0x23ec14f897a8247 0xbc442941258bea 0x23840f8833b11f6) (w 0x49432f41298042 0x23144bc82f90252 0x2222092c02111c2 0x4f65898129820a))) (q (q (w 0xe1c0a1cc1f14f5 0x12c47d821d027a 0x2f342988c3b12f6 0x26044628bb5024a) (w 0x22da092c02111c2 0x52c0b28063020a 0x192440a833506fe 0x3e442240638a72)) (q (w 0x2f5c47e808d09e2 0x14e403180a90ac2 0x20a031c6070066 0x21a054cb7501d6) (w 0x185427786670bca 0x12dc29c89370aca 0x181403180a9010f 0x18e09280c5148e))))) (q (q (q (q (w 0x2342788cc31065 0x21c0ac856117ae 0x49429c8063176a 0x264c14f890480c7) (w 0x23ac4678a470bea 0x198409280631316 0x14e45e681250a72 0xdbc0174063824a)) (q (w 0x168c2ca897a8153 0xf7431f87e10f66 0x210a062c0e709ce 0x23ec4c080c501f2) (w 0x2bca075c65d0bea 0x29344bd8125843a 0x4f20a5c63f0fbe 0x253425a86310566))) (q (q (w 0x14c432d8c3b0296 0xd1430b88fb01d6 0x23140178981176a 0x18c4c0897905f2) (w 0x15b403f40eb8042 0x30ec47d8129027b 0x2f3432f8531068a 0x8407585ff176a)) (q (w 0x39c19b40eb80c6 0x3406d80348253 0x158440a8bd70282 0x291c0b180871872) (w 0x28e4094815f176a 0xd607580630a72 0xd429c81630465 0x2f3201ac06301d6)))) (q (q (q (w 0xd607580350a72 0x5d4031c21b1111 0x3ae1a18660810f 0x3ac17486170075) (w 0x52e17888fa8077 0x23ca01dc0870075 0x19840cf833b0296 0x2604470803b016e)) (q (w 0xe9c589403b93aa 0x210c07a88890297 0x150c2988c3b010e 0x8401a803b0042) (w 0x25ec2ca893c8077 0x1f8434687b3014a 0x19742fa863f0fd6 0x25e447088fb033e))) (q (q (w 0x17d406240879226 0x25e4043819f0cba 0x184c15c894c810f 0x19e431687cb0bc6) (w 0x25ec11182210c0e 0xea453d810d04e2 0x222409e8b13070e 0x2ff408280c90176)) (q (w 0xd2430a8485125a 0x29343f5868d0e3e 0x238447d863f0fbe 0x86c0cc40a59226) (w 0x30ec0cf80a501ce 0x21c2a3853110ce 0xec0558bb512f2 0xee0108981006a)))))) (q (q (q (q (q (w 0x2f3429885431875 0x1f4199810c810f 0x2b7c30a862b0c5a 0xec2ff85df010e) (w 0x2202010c0350042 0x30e4007801501ea 0x199c2b08569069a 0x4445da8617074a)) (q (w 0x310201dc53901d6 0xec043c619074a 0xee010853901d6 0x23432e860503ed) (w 0x1f8404d863e814b 0x29405b8bfd144e 0x14e42788a550676 0x41403f882c814b))) (q (q (w 0x158440a833504e2 0x2ed433080dd1872 0x35a052c539014a 0x32641f98afb069a) (w 0x13bc05dc319031a 0x2f2a062c53917ae 0x2945eb80c5176a 0xcd440a40a58a72)) (q (w 0x198406e815906fe 0x20cc12c81cf176a 0x27a052c0a50a72 0x316278808d176a) (w 0x13c406280bb17ad 0x29629c80a5106a 0xcd4138807f154d 0x3743308561102a)))) (q (q (q (w 0x2945da809f0a72 0x321a052c0a501f2 0x20540a0800d01b6 0x220407a87ee8177) (w 0x7dc009801501ce 0x2ed40b180bb001e 0x14e40c4826b1472 0x31430b81a4818b)) (q (w 0x29429c818905ae 0x106c63384e6814b 0xaec10c84a502de 0x159433380a30532) (w 0x14e4330861501ba 0x106a062c4b708a6 0x77415d84a50102 0x15940b186670146))) (q (q (w 0x186425b845d08a6 0x62416b89d90312 0x314040ca390252 0xc040ee40c98a72) (w 0xc6416b82eb0cc2 0x33c24f849b034a 0x33e27781e517ae 0x29605285390192)) (q (w 0x5940d386250b1d 0x2ea064c33506fe 0x199c15b80c91472 0xcd416b861700fe) (w 0x20ec2b0881502aa 0x2ed4523866101ba 0xd401080a50a72 0x181412f40bb8076))))) (q (q (q (q (w 0x14e405d8bd70cba 0xd4010803b014a 0x8401d80c5014b 0xec01a85390102) (w 0x2940678021014a 0x8429c80350076 0x860108539179a 0x162201ac4f103c5)) (q (w 0x24e201dc4ef0976 0x258447b81250fce 0x20601080051182 0x5d444285590225) (w 0x296010800512c2 0x29405dc0f9107d 0x243c04085d50c7e 0x23dc01080050cde))) (q (q (w 0x25744b38021000a 0x14010894912be 0x12dc2b385908103 0x23040928960814b) (w 0x1f7c5268021000a 0x252447b85d50c7e 0x84002896712be 0x12dc3038630818b)) (q (w 0xea40ad810d04e2 0x15a403f8667013a 0x3260828884813b 0x1415c860f013a) (w 0x1f7c52689610042 0x175401080050c7e 0x314010800511ee 0x844af894912ce)))) (q (q (q (w 0x45a040c081000a 0x199c3ef809d8aa6 0x25841a18617180a 0x19bc48782cd15be) (w 0x1401089490102 0x844ae88c112ce 0x177c50340c5800a 0x19bc48789b905d2)) (q (w 0x25744b385990c92 0x31404080050042 0x56c0438342818b 0x3142ff8bcd0cbe) (w 0x33e01080050102 0xccc159835d0431 0x1854333863100f6 0x15040ad84b70aca))) (q (q (w 0x33c4dc8bcd0cbe 0x166400280210c92 0x9b203dc0c50102 0x2372040c6ef043a) (w 0x1f7c52680810152 0x175c4b189390fd6 0x144b088c112be 0x1401088f70042)) (q (w 0x2a6002802112ce 0x30542ee80851845 0x2a42cc86491372 0x216010800500f6) (w 0x2a6487866f12cd 0x84002895d010a 0x23dc0ba80c8810b 0x2ec0108005010a))))))) (q (q (q (q (q (q (w 0x2a4002802111ee 0x216010800512ba 0x107c4ed8a570191 0x14054c4c30ae2) (w 0x2ec042807b0042 0x1447b8021000a 0x181432e40218042 0x2160ed8bfa80f7)) (q (w 0x3160f88b390101 0x33e1fb84f309c1 0xfc206bc4f30291 0x762158427003a) (w 0x3ae48b85c91229 0x3d647285cf11b5 0x22e2086c40d14d9 0xfc21a411185b2))) (q (q (w 0x12f4007403f887a 0x15c5cd4113896a 0x10340788cbe824b 0x293418e85c481e3) (w 0x31fc0f08cc68253 0x3c652680f0827b 0x25620aacb550c7d 0x260c4b4898d1006)) (q (w 0x56e24484ec82af 0x5760668c0b15fd 0x273a0afc5690779 0x144ba41618a5a) (w 0x84046895a82df 0x23629685890986 0x25b44b7889f16b5 0xf8c32e85f5179a)))) (q (q (q (w 0x2f344a5896d0baa 0x5bc0b080050a5a 0x5d6010895a82c3 0x1182046c1610119) (w 0x100440e82870116 0x25b4024805d1186 0x1d645ad842d035e 0x18fc3f087e90f66)) (q (w 0x129c1ee896f0b9e 0x5ac2fa858f09ce 0x54c19a816502ce 0x2104330865d0a26) (w 0x5d401084ef1296 0x22e046852d026e 0x4de2738bcd1771 0x54e2ea8bcd12d9))) (q (q (w 0x54c47982f111f1 0x304330894b0676 0x219442088df09de 0x22c046852d12b6) (w 0x14b40bc41538042 0x3406d813682c3 0x13bc28981610282 0x19741b3802112b6)) (q (w 0x23429681530cc2 0x13c40ba400d8116 0x552006c08d001a 0x2d6a02dc05b0346) (w 0x175c4b6408b87c6 0x1f3a06dc8c312ea 0x56209bcb8f000a 0x14cc54d4141897e))))) (q (q (q (q (w 0x5561aa883882a7 0x7aa0acc53709c1 0xcd41c1416186a6 0x237a0b3c16d02cb) (w 0x19ac3eb416b8042 0x5d62e8863e82db 0x13a20bcc537159d 0x14ac2c6417b8a76)) (q (w 0x5ee278817a8303 0x20f20c1c021133d 0x18dc0354185980a 0x39607284e480d7) (w 0x13c44ee83e312b5 0xd540ae41878ae2 0x15c02780f082bb 0x15e089843c809f))) (q (q (w 0x139a078c53718b9 0x6ec06941138a56 0x3961fc80e481a7 0xa0bdc0e102f5) (w 0x138a001c15d0c72 0x177c31a418d8a76 0x11742a741998c02 0xff462d419f88a6)) (q (w 0x6a63078580834f 0x5020d5c00b01d9 0xe2c0294141896e 0xe841c540538742) (w 0x6ce19483ca835f 0x9f20dbc07d0b21 0xca20dcc1cd127e 0xbf40de832d05b6)))) (q (q (q (w 0x71e33488e0837b 0x12f45e941dd91da 0xb6c1a18ade83bf 0x78e26180f483c3) (w 0x7760f1816b03b9 0x23b40e3852b0281 0x237c00088dd02d6 0x3da0a0c8eb03ba)) (q (w 0x5042c640f782d6 0x440d541418b22 0x71e0e18a448357 0x74a0adc48702b5) (w 0x21920e9c3330516 0x77646f88410182 0x129c2128a970b1d 0x7960f685b283c7))) (q (q (w 0x20a0b7c16f12cd 0x320a0f5c52b0a6e 0x158404640c18182 0xee29b803a811b) (w 0x4320efc5dd03bd 0xbc415a410d8ba6 0x3162e680c483e7 0x13a040c5cd0101)) (q (w 0x13d421d404f80c2 0x25642e7899483eb 0x26542e4898c83ef 0x23d42e788fe841f) (w 0x62e0ed818a8423 0x316210cc2f102b9 0x86446a421b8a5e 0x85c2e888b900de)))))) (q (q (q (q (q (w 0x20ca037c837122e 0x180c00182711902 0x34417486350bea 0x211c41585d11062) (w 0x130c2e3818b0436 0x19ac03742178ac2 0x42b880f9042e 0x2c1210cc561083e)) (q (w 0x24615680050122 0x8644ca85d111a2 0x64a10cc001000a 0x7c1d3858f0a1e) (w 0x15c4119866b11de 0x86448385610986 0x85c654401f800a 0x410c8907003e))) (q (q (w 0x244483401f800a 0x144ca85d111a2 0x3e415140918002 0x30e210bc2e91952) (w 0x3e404f4219902e 0x171c0ef801f102e 0x171c0ef82190002 0x20da10cc01f0002)) (q (w 0x85c0484223961e 0x3e441842178432 0x85e10b8219916e 0x85c2e88255108d) (w 0x1bc47742178002 0x42c20f85710316 0xfd430082d480df 0x8a62b280828217)))) (q (q (q (w 0x21418c849b1641 0x19ac037810b0452 0x130c00085c70ba2 0x85c27a8091003e) (w 0x246335809080df 0x62c085856502a1 0x13d40378091122e 0x42e3801f042e)) (q (w 0x21405e401f8986 0xce00f80010066 0x83c019866b01d5 0x7e00f80050002) (w 0x12fc201802b04ad 0x180c03a82010c6a 0x171c53f809b05c6 0xba433589168067))) (q (q (w 0x26540a884bf0332 0xba4335890c80df 0x25640f384bf0332 0x7c00280010b9e) (w 0x453f809b00de 0x15942b0801f000a 0x2c14082808880df 0xbdc0e08211000a)) (q (w 0x7c019806f0cce 0x2802042c4cd0002 0x173c0f34089892e 0x173c435409182a2) (w 0x41444a40bd90c2 0x247a075c0050cd6 0x405e80eb02ba 0x13ea075c2f1000a))))) (q (q (q (q (w 0x163c2c480eb03b6 0x1334287813f0272 0x33405e410b803e 0x205428a852f0112) (w 0x100c2d9861d0216 0x7a4102820701ea 0x84404d8a7f0b8e 0x1854048861704e2)) (q (w 0x1bc2668033010a 0x2eea019c001003e 0x100c015861f0016 0x171c01985b90b6a) (w 0x4266809b14fe 0xae0428617003e 0x73c0e280eb01e9 0x162427d811510be))) (q (q (w 0x66417482110b1e 0x29fc015809b097e 0x7c00084cd00de 0x3d406680888067) (w 0x2f42db81e9040a 0xcc28a853f08fa 0x26c108802b0c02 0x7c00085c714fe)) (q (w 0x25642ed88d0803f 0x243c00f89108057 0x2cfc11d4033923a 0x2161aa89b480df) (w 0x1462b581bb00a1 0x25da044c5d11329 0x2462788969003e 0x2b3205ec5630301)))) (q (q (q (w 0x14ac5f740eb84f6 0x42e07c897681eb 0x241a08ac01f133d 0x224468413981f2) (w 0x5460dc8b7e8113 0x2ff419d80371609 0x8141074037920e 0x23b406a818f04ae)) (q (w 0x247c05b85c7006e 0x19dc3bd868d0cde 0x4544c1815110e6 0x4e4427899f0002) (w 0xba448f4037816e 0x4544c180370cde 0x2dfc4c14037933e 0x6064cf811502a3))) (q (q (w 0xdc0c081c71609 0x4e44278115099a 0xde4cf80010112 0x2d45048a9f02c9) (w 0x47c0488150816b 0x25a44cf80b5031e 0x24462740b5806e 0x267c05a80950123)) (q (w 0x2c1204ac03712d2 0x1d4205ac11d0386 0x103408ac42b022e 0x225402f8559132a) (w 0x75c0e188291712 0x2564048898311a2 0x25a405a84f30056 0x267c6448095006e)))))))) (q (q (q (q (q (q (w 0x2462958c168057 0xffc0c6809517b5 0x14dc0d384e912ee 0x260a05ac4f101ce) (w 0xacc1774117982e 0x18cc2d5860c823f 0x23c272811f0c62 0x159430a88a90cce)) (q (w 0x46c07384b709e2 0x260c0be8091016a 0x39c0e2811c811f 0x6da08ec98309e2) (w 0x159404781db06ca 0x2d408d84f101ce 0x47444a89830122 0x23c04a8976811f))) (q (q (w 0x39c4c181170a76 0x3222047c99f0cde 0x23c48f802b039a 0x25da015c97701ce) (w 0x2564b4808f806e 0x1540a0402b8056 0x19ac475405581e2 0x45e2ed8b6e816b)) (q (w 0x2d60b580b511d9 0x23aa02ac4f100a9 0x15407bc8e101ee 0x237400f88de80ab) (w 0x15607b88eb00aa 0x93c12b803d045d 0xf617185df0402 0x237a05ac0b511a9)))) (q (q (q (w 0x12fc0cc411d9986 0xebc51d8054823f 0x20cc07b8571016a 0x1bbc0374055823a) (w 0x2e3a037c2150e3e 0x2e3a05ac5370296 0xd62c98035097e 0x2e3c07bc56515ad)) (q (w 0x197a01ac0350a6e 0x2cc09b411d8246 0x2345c740b3811a 0x13bc2c9814508f6) (w 0x2eda046c539148e 0x3345fe4123874e 0x2e3a09cc8650676 0x14b429e862b0c2a))) (q (q (w 0x252c5e685ff0986 0x171c2e485cf12da 0x30e06184d28283 0x219405984f51082) (w 0x256c28a85410a7a 0x1ec09b40b3811a 0x2cc122858f0ac2 0x130c31f87e113c2)) (q (w 0x2e3a046c141011a 0x159405140b380f6 0x22c2fa865c8147 0x28c0598561001a) (w 0x1f843d9808d1296 0x360a0896d0c7e 0x199c31881d30cbd 0x159430a84b70bea))))) (q (q (q (q (w 0x14f44ad8b8f0116 0x1ecc00685390a5a 0x5044b6863f0fc2 0x18c2006c08d1296) (w 0x185425b866703a6 0x14b429e8b8f0aca 0x2365e685ff15be 0x36046800d12dd)) (q (w 0x2102059c39900a9 0x168c0c381379722 0x17d431f87e10f66 0x5464b685c90b2a) (w 0x293447c80c50165 0x1fac3f087df0f66 0x25bc4b688c302ea 0x344bb866b1222))) (q (q (w 0x18c43328a5c82cb 0x25bc0a8816505d2 0x163c2c98569110e 0x25dc3358911097e) (w 0x18840564151801a 0x48c43286670796 0x194c54540ad82aa 0x61c2788b5b12b6)) (q (w 0x27843d980ad1082 0x18fc3f587e10d1a 0x163410f82e900aa 0x25dc335891111f2) (w 0x25b44b785c9001a 0x15842c784c31296 0x2b60a880a3171e 0x4ac5ce8b451395)))) (q (q (q (w 0x1ecc526823f0bee 0x1fac3f087df0dde 0x230c0ba821d00be 0x16542e4894b015a) (w 0x25bc47c881d0986 0x13fc2b08c310b1e 0x25c40a880a3171e 0x25b400689771252)) (q (w 0x5d45bb8aec815b 0x248c02a412b9186 0x21941f1812b043e 0x14ac297895b12de) (w 0x252c5c7881d0baa 0x130c25b84790992 0x13c4420412b894e 0x21942b280850b22))) (q (q (w 0x14dc295853b171e 0x16440d284fa82a3 0x15442b2861504ee 0x30620b2c2e9171e) (w 0x14bc0b2416b819a 0x256c0b588650a7e 0x18fc3f5868d02a2 0x15447c85c905e2)) (q (w 0x25dc095821f12de 0x21c029866682a3 0x14bc5c785650c2a 0x33463540538a7e) (w 0x14e28a805310ca 0x15942c884f1026d 0x14ac05a8b8f110e 0x4ac029895b0a6e)))))) (q (q (q (w 0x25b4056815101b6 0x344bb866b1222 0x25dc33589110166 0x6bc3334053801a) (w 0x21e2b28615102e 0xe60a3803903bd 0x163c43285150185 0xe45c785610436)) (q (w 0x177404384c3043a 0x1fac3f086ef13c2 0xe64b781750ba2 0xf2c001832910c9) (w 0x1545f881c10bea 0x87c17480d117fe 0xe2ee80391186 0x23cc19d81230795))) (w 0x1542e780c705e2 0xe610f82e912de 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,311736036714203306842171487567012629504025),(2,16979255381),(3,14905446628856175190060),(4,1134990677102043160),(6,1139534411521269846),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(12,1026904286045216792),(14,6653432566578965862614287772098630),(15,123703179010133),(16,2072663),(17,8449514115399096279176),(21,138550613057660),(23,1139536062668251304),(24,8560320691077555593380),(25,123709286776896),(26,557138912105542933671394353238),(27,138546787311701),(28,3914923525599548134362042199367705),(29,1013431976244912329),(30,125905759740073),(31,8560262142083443753095),(32,67),(35,1071986469055627433),(37,1008898683628757088),(38,16980123829),(39,68623504908040331697814292930874253321),(40,986392782670373017),(41,1026944420837007446),(42,1474612),(43,70125741290952663082532997),(45,36573843150773393440276497),(49,123155906297943),(53,37178453918299661143810121),(55,130870057143776410199203876),(58,125907236135081),(59,544992185599828041),(60,1013431426018943096),(61,16980345037),(62,14027448510),(63,14899601567),(64,1072164276793168497290850508841),(65,981897982156013608),(66,11363757328498918924313),(68,1134999473396588649),(69,107598382910852910686052425),(70,139103590686806),(71,16912449621),(72,1013430326977274009),(74,16913170556),(76,1008911878036856928),(77,125357748330601),(78,1860109248563437641),(79,119860593524790),(80,1013429776953213048),(81,123709823770784),(82,1013428677307007135),(83,123151745474585),(84,68009899678117787507261495),(85,123155503644759),(87,18135842811238431282331656),(88,15975745094149325889556),(89,12953321524),(92,139101979713705),(93,954846689725415479),(94,8302021240249243664543),(95,267426484357436302620157837320),(96,10330415388002196004872),(98,1072164286016540534145626316841),(100,954849988260298807),(103,1031445275242733721),(105,8191345248066774179987),(107,1031441426146336916),(110,16980345005),(114,972894630990520453),(117,574472188275700069523564789896),(120,1013428677710028960),(122,1031448024424554697),(123,123709555335328),(126,108202919607636518030991401),(129,815247201609703581),(132,905329639316308121),(133,138546787049497),(134,99135717629532080812924953),(135,11363433064927097757716),(136,8301791526421677801502),(137,1013430326977396884),(138,257522661479593916890608091144),(139,99136381680793537099407385),(141,1135026966690889852),(142,1139540462057152705),(143,1031448023484727465),(145,869299737214771225),(146,99135754586070623149301765),(147,1860055372157902903),(148,124825649627337669183266871),(150,83570937487415),(151,103064763508823717417771046),(153,1013432525396369528),(156,93094261682195135237382197),(157,1031441426146336915),(158,51177428023221085351112044226535464966),(160,9335065877740692234326),(161,4464580474287509905446),(162,1013430876934627488),(164,1031443076219478164),(165,13893116063),(166,761192459464155256),(167,86871619854391),(169,120410818732189),(170,11363757329598631878681),(171,76167344708611022822998088),(172,1013428677710028996),(173,188022327484495),(174,562996686222671901),(175,123708011438237),(176,11363757328498919055401),(177,1139534415548293279),(179,9298154414233064145051),(181,11363757346091440709661),(182,7084207323526202368121),(183,16980279416),(186,206716307038249),(187,67103500272163014149611668),(188,8302007727800557576352),(189,1013427027301343385),(191,66797579207197349019983913),(193,8322482263),(194,13872852346926061133848),(196,139102986346670),(202,1013398437112578076),(205,11363577185613537157125),(206,10604445783),(207,1135030266232430748),(208,487301963811353665401371977905545115148292),(210,1071980419862626473),(211,8449622214436684669076),(212,123707810111599),(213,810733705035423879),(214,83569729527863),(216,725163659088871452),(217,7121298993149788815517),(218,815247201072816281),(222,12953313437),(224,12953575596),(228,4464580495730469937225),(232,123710025072760),(233,12819341489),(238,810733705034907669),(240,139103590424753),(241,5679631829143646060664992987029524),(242,8707908163813171175630),(245,8302030245798761267240),(246,1031444175731146949),(249,108209781791927237838544937),(250,70125999509340898131648648),(251,1135017065582633065),(252,10773132750418941878276),(253,549707644649546349432007794808),(254,10773348927599370608644),(257,1013430877136027808),(261,1044961021121699973),(264,109959283810358),(268,92369177993256),(269,8302034752697057943709),(271,106115020169376),(273,105563317526592),(274,954875284611965063),(275,86869472370743),(277,8560262138234817020038),(278,138546518958145),(281,10603913241),(282,11879637126),(283,14899724399),(284,8302025743845314257016),(288,139101174309024),(289,1013431975707672733),(291,999901932352168093),(293,8053776409),(294,123160269267102),(302,10604183639),(308,1842020080779730948),(311,1013430876934234269),(312,12483674284),(315,106114214764697),(316,86871619854390),(320,14020088505352482938909),(324,1071984268623061157),(326,1139531116745236676),(327,89464975227449398050234376),(332,139102986428590),(335,3984960646211910934569),(336,886453928013460644046087569448),(338,122057536045215),(339,105563720179776),(348,13208364209366677250121),(350,31133566511758590756855849),(352,76473118411307575420452996),(354,138548666662999),(358,139103590424767),(368,10201530455),(370,905311496300560519),(379,12819202207),(380,8412724196295184293984),(383,9298230997419579277484),(401,106115557138606),(402,906280312082334367367880622150),(404,106115557081245),(406,106115489857695),(415,68009198643308840133836824),(417,139101174472878),(429,105558955261983),(444,16980025517),(453,12953534641),(460,12953493664),(465,972883633055670408),(488,80273342496835),(492,108311694327940),(493,109411205955716),(526,13826056326),(554,112709740839044),(557,113809252466820),(560,120406322233476),(620,12544240884268099248148),(760,9335083947120890716324),(765,1639370194458083372),(774,1135037413527748780),(829,1787965337157812228),(831,1751958533056086060),(832,1823994134176776196),(838,3547445),(859,3547417),(881,3350823),(884,2109531549725444853037173026586632),(887,3547433),(890,1783483730447679532),(891,20737630312),(908,257522660298858166140035997704),(911,3547447),(929,3252549),(939,3481929),(940,3514697),(944,14610298737421724516418),(948,262472305868950137102397882384),(958,1013430876397371551),(972,80273342496875),(978,257515709381291302889053274120),(982,1026900988382969956),(983,900800198816596040),(985,3416421),(986,3481957),(999,981901280825409620),(1002,227057339220018),(1003,864771401797632064),(1004,1134987379439861884),(1005,80273342496854),(1006,80273342496822),(1009,3449209),(1014,80273342496870),(1015,684627416702812184),(1016,1008886589873487968),(1025,1031448024021803144),(1034,123709823869082),(1053,119860593524856),(1088,711649014467035166),(1103,23958855784),(1104,1071984270032773325),(1108,1013431976445812881),(1110,123708548309145),(1113,1135034664748851407),(1145,4464580473187864035348),(1168,128108407095337),(1178,6936790989775047549029),(1179,123709823844559),(1180,206716307021865),(1181,1134999473195065384),(1185,80273342496888),(1228,123709823377553),(1232,1540287703718486089),(1236,11363577188362450542617),(1238,3383639),(1240,3383607),(1241,131401304367238),(1248,977347095474798616),(1249,977365239832772680),(1251,990910679572979865),(1252,11400380605617169367072),(1256,869282149592932494),(1257,8006643616846426308648),(1258,139102986444981),(1264,3416405),(1267,1062975419631304873),(1276,14905446628855839596585),(1281,689132664657707060),(1285,106115624304809),(1288,106114684543129),(1302,2793781),(1310,725163659089330240),(1311,1044941227764777096),(1315,139104060448981),(1318,3383655),(1322,139103322153148),(1323,1013428677374107801),(1326,106115624149152),(1333,1044961021927170212),(1337,1387141674270367780),(1343,109962438058089),(1346,130857454665901),(1349,1531279404817883209),(1362,648565628093014025),(1369,130857454641328),(1370,1531292598487195668),(1387,1013431976446255264),(1390,109959283810345),(1391,16980418748),(1393,102765373077730827701256277),(1394,972894630655205529),(1401,13208332683068834390054),(1403,1008928926910234782),(1410,138549069316183),(1422,108202698242201285109932073),(1424,981897982156210240),(1427,16980082861),(1434,707149264137011320),(1441,1612345848116297735),(1445,3088741),(1452,139101174489276),(1453,13134568226422474448964),(1456,139104060186805),(1462,108202919607636519910301769),(1471,138551350992993),(1478,105561505857633),(1479,119860593524822),(1481,10603905049),(1492,657599221734236191),(1495,1031423831812808851),(1497,972894630655205523),(1498,16980287693),(1499,86867190407193),(1510,16980418780),(1515,1013431976714739913),(1518,127558718234797),(1523,120960776314949),(1526,1031445275444158665),(1534,1387141674270367764),(1537,8302034753247350628505),(1538,206716306792489),(1542,139102986444957),(1543,14899724463),(1556,8302030241949530955840),(1560,1013431976714305681),(1561,139103321948317),(1569,15101190334),(1576,11363577191111095369757),(1584,107598235323386772274618404),(1586,869299741644218392),(1597,1013416031782568089),(1598,1531292599292960788),(1605,51177306242105847302383458256748167174),(1607,864795044384989340),(1613,1531279404348022804),(1618,4464575970687882534953),(1621,6004316231099598000573751083728900),(1622,11437445230550093045801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2754725 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa3c16181230799 0x18fc3f586ef12de 0xe446185db00c2 0x2e3a001c0031296) (w 0x52c2b480510486 0x1bd40cd867a8073 0xe4c1ca80fb0202 0x5844328039110e)) (q (w 0x1c7c3468cad02d6 0x24a44b881750fd6 0x25bc1cc805505e2 0x25ba001c0031082) (w 0x1540018387194a 0xf40e040038732 0xc4618a5d074a 0x57c443400391f2))) (q (q (w 0x23e40aa80f310ca 0x2a9414740399082 0x300a01ec2c305da 0x21e29580518ac2) (w 0xc4ad84f1006a 0x25dc335891100a6 0xc8c02a4035801a 0xf401c83cb015b)) (q (w 0x23e43f586ef0d1a 0x25bc42088c302ea 0x252c2e788f28073 0xcec19480f503ba) (w 0xf2c47c82f1171e 0x87c1748055023e 0x256c30b86150072 0xe2001c96f0006)))) (q (q (q (w 0x18042ef863105b6 0x15945c784bf1142 0xe00186670ac2 0x210400183a71725) (w 0x19ac4888053006a 0x2c9a001c00d12ee 0x361d281c10686 0x143403e81ed12b5)) (q (w 0x199c31880cd0be2 0x2ff430b886503d2 0xcec1a1837514e6 0x17fc0f08bcd15be) (w 0x1ecc52680c512da 0x1fac3f087df0d1a 0x174402680550c7e 0x230c47c803592de))) (q (q (w 0x24444bb8241001a 0xc4b5866f0cd2 0x139c05b88f28007 0xbc444f8b5b07ba) (w 0x25bc19d85c911f2 0x15432e86610bea 0x364ea8bcd12da 0x15460681390cc1)) (q (w 0x282c461403993aa 0x1fac3468038807b 0x25ba01cc95b0c7e 0x3447c80390b92) (w 0x1362006cbcd12da 0x424432894b019a 0x50c420821304ee 0x1f844f083870246))))) (q (q (q (q (w 0x9dc09c40398c7e 0xcec32f40539416 0xe402988411352 0x1ecc52680c51186) (w 0x1fac3f087df0d1a 0x14545b080550c7e 0x344b785c912b6 0x70401a803c8073)) (q (w 0x3401c86070cb6 0x230c30b80468073 0xb3456f80350686 0xe44b685ff03c2) (w 0x47432d8a0a806b 0x150c2988b8f00fa 0x15201cc00d006a 0xe4461829f009a))) (q (q (w 0x4742fa85ff12da 0x14c45c7896f00fa 0x3600680350a86 0xc00683c116b1) (w 0x72c5db400d91f2 0x19a451e884112d6 0xc1d7800d12ee 0x14f403d400d91f2)) (q (w 0x19bc4b5866b12ee 0x144a01ac00d1222 0x197201cc5610a5a 0x158429686670c3e) (w 0xc1201ecc43171e 0x11e17883491392 0x2344b6893500a9 0x74c32f85f512de)))) (q (q (q (w 0x19ac4bb8035007a 0x34488866f12d6 0x1340668046809b 0x256c61988f910ca) (w 0xf41c381d314aa 0xc0cb82c3006a 0x19ac4bb866f12d6 0xba01ac00d1222)) (q (w 0x14f45c7402f811a 0xbdc0b18c430a5a 0x1f8c31f403d86f2 0x11e19d83bf0e76) (w 0x25bc0a08197005e 0xf4443838f0006 0x19ac4bb866f12d6 0x2952017c00d1222))) (q (q (w 0x25bc0a08197008e 0x25dc337896b0006 0x11e00689110cd6 0x252c39c87b30115) (w 0xcec2fa81a5077e 0x624330865d0c2e 0x252a026c08d12da 0x2e3c30a81a50392)) (q (w 0x134029c5150a5a 0xbc05c804712b6 0x504046896d032e 0xe3c01a800312de) (w 0x19bc4b5803d110e 0x34488866b12ee 0x234029896c805f 0x19ac4bb896f0282)))))) (q (q (q (q (q (w 0x34488866f12d6 0x2d2c0454047806a 0x17d40d2894b0c7e 0x11c0c4865d0c2e) (w 0x25bc0a0808d12da 0x2e401a866f12d6 0x34488866b12ee 0x2d0c07d8680806b)) (q (w 0x9d401281f90daa 0x1ecc52685a50b46 0x18fc2ca87e10fbe 0xd44ad8a470bea) (w 0x2344b689290462 0xf4443896f0282 0x19ac4bb866f12d6 0x154017800d1222))) (q (q (w 0x7640798840806b 0xd446182cf103a 0xf44438003005e 0x25dc337896b00aa) (w 0x23e400689110cd6 0x50437b8c50805f 0x25ac335897712de 0xbc400689110cde)) (q (w 0x2edc4204035805e 0x219401ec1cf037e 0x2444337896b006a 0x2e3a01ac003001a) (w 0x9c462183350072 0x29545da80dd0532 0x23e401a895b0a72 0x19ac4bb866f12d6)))) (q (q (q (w 0x323a01cc00d1222 0xd44ad8a55007a 0xbc17d803911f2 0x19ac337897712d6) (w 0xe001800d1222 0x25a2017c36f00a9 0x213a01ac0210cd2 0xe6483802b0216)) (q (w 0x213a01ec0670241 0x105c21a40478042 0x8e0388022809b 0x14e432801f10c5) (w 0x1ee5c7801f0f9d 0x2364b7801f12c1 0x213a05ac1cb0ef9 0x844b540b98056))) (q (q (w 0x31626180ea8187 0x31e0028c7d006d 0x1632066c34b17f9 0x34642d81951852) (w 0x1a3403781070279 0x1be0f882f10082 0x16242c881cf0aa1 0xda06dc45d08a6)) (q (w 0x20a06ec005156a 0x44405e80f1014a 0x230a052c3af10ee 0x233c49d80eb8042) (w 0x164c2b281ea81f7 0x86446141018b22 0x42e26680fb13a6 0x12dc0f582030105))))) (q (q (q (q (w 0x22da041c0f10202 0x76c41880a501e6 0x3ec462810b0106 0x230400f88c28107) (w 0x3ec46288cf0106 0x29607480548107 0x20e33580831171 0x233c04180eb11a1)) (q (w 0x37e06f80548107 0x152074c37700a9 0xc4402a40eb83fe 0x3ee18a805481e7) (w 0x152080c31300a9 0xdac02a410b86be 0x39e07380548223 0x3b208ec31700a9))) (q (q (w 0xbec07740ed85f6 0x35606a805481df 0xe12071c0e300a9 0x81402a411f85f6) (w 0x48e10480548243 0x152095c2fb0419 0x271c02a4137861a 0x4f657280548273)) (q (w 0x1520a0cae300a9 0x40c02a4143975e 0x51e0da80548207 0xb02018c03100a9) (w 0x82c02a415185f6 0x5865d9805482bf 0x6aa0b1cbdd00a9 0x24402a416585f6)))) (q (q (q (w 0xae01580548123 0x15205cc0b900a9 0x8c02a40398072 0x15600189748047) (w 0x8b202ec05d0181 0x6fc12140c18042 0xc7c31d8b1c82d7 0x1f7c38f817d949a)) (q (w 0x75c05941818fd6 0xde0028036830f 0x62629b852b1641 0x3f20c0c21d0301) (w 0x6045268387046e 0x14c43841818fbe 0x15e2ee805680a7 0x35a0c5c1c10ccd))) (q (q (w 0x19c1ed40d781c2 0x250a070c43d086a 0x63627980e50276 0x260412e83a31719) (w 0x4c298899f12ea 0x33c23c818d00ce 0x177407084b50986 0xfdc09d84f301ca)) (q (w 0x2dfc04c8156831b 0x133420f85990212 0x11e400985310986 0x4ec07280e1096a) (w 0x177421c8045019e 0x6341fb84f300ce 0x5d40c089068213 0x20c33489950112))))))) (q (q (q (q (q (q (w 0x274403140898812 0x25ac0ab866b1226 0x14c402181090112 0x4c21c850d0a1e) (w 0x133420f859900ce 0x12d426180cf08f2 0x4ec07285dd01c2 0x10e1fb84f3031a)) (q (w 0x10e42a7807102a1 0x130c02183db08c2 0x3942ee80e108f2 0x13cc09e80d7019e) (w 0x792021c3f70276 0x2dfa033c54f0bfe 0x68c05740898316 0x219c40f884306aa))) (q (q (w 0x2260f480891306 0x2134057c24b12e9 0x29ac30e8089019f 0x1242ee804313ce) (w 0xfdc03a84c70986 0x52405b802700e6 0x12d4033850d0a62 0x10d423c84c3098e)) (q (w 0x177402183f70872 0x1d60cf841c80e7 0xc2b880730042 0x35e29c80c28113) (w 0x22406b807500e5 0x92424e863280eb 0xa54076812b002a 0x16e42d981490052)))) (q (q (q (w 0x130c2ee804307ee 0x1d4401853701ea 0x9c0a4402980e6 0x4ac12481a4804f) (w 0x9c0cf849d0512 0xfdc115841d085e 0x25d401080730bba 0x17741fb85b90052)) (q (w 0xa40b281488053 0xa61fb84e10086 0x13600984b50099 0x18a41e78b7f1285) (w 0xf6c3f884350b66 0x52406c817302e2 0x14cc02685470a76 0x17740148bed0a8a))) (q (q (w 0x9c02b407387ee 0xa45f6853300e6 0x2940a4402787ee 0x130c0334029804e) (w 0x115422d843509c2 0x9c0b085dd07b6 0xfa02bc02907ee 0xfdc02b804d097a)) (q (w 0x1362ee802702be 0x2e4a004c0091085 0x62c48e40578466 0x19e4cf89810cda) (w 0x16a01cc6690071 0x219c40f88c50096 0x187403380090072 0x29ac2d981630242))))) (q (q (q (q (w 0x2dc286803f098e 0xa34230814909c2 0xa40af804d01ea 0x10c1fb802702c2) (w 0x19a416240098bba 0xa013c0430006 0x9e01380298042 0x25aa01cc1c11415)) (q (w 0x13bc0138843014e 0xa013c0430012 0x2bc4e0403f81f2 0x24266841f004e) (w 0x13601089748013 0x3f202dc1230239 0x1d0c00e4067881a 0x20f200ec7610ed2))) (q (q (w 0x6600c85cf004e 0x23e2013c5cb0115 0x1ce47d88f7003e 0x20a006c00d12e9) (w 0x76c059407584ae 0x22e17480828113 0x3ea052c1210105 0x19a401540a781aa)) (q (w 0x177c0a6825681af 0xe206cc1430242 0x257400082f901d6 0x257201cc00d01ae) (w 0x132a06bc9670cd2 0x185c559863300fa 0x3862e381870716 0xb6c0068a11044d)))) (q (q (q (w 0x404072c905015a 0x70407080ac81db 0x44400680ed0002 0x38604481010216) (w 0xbfc01186690095 0xbc01580ad0c2e 0x41c581110b8e 0x42c00680e101ca)) (q (w 0x35a025c0890202 0x18cc03e84cb0012 0x61c30b82ff1566 0xac08880ad0382) (w 0x12c0448101005e 0x386080810b0716 0x132c219813901ad 0x1f6126807d15ee))) (q (q (w 0x18c430685ad01f5 0x185c607824d00fa 0x44405681c1030e 0x224080802f0056) (w 0xe2c50880e10096 0x2ca015c1010216 0x414017c8930386 0x2025c00d120a)) (q (w 0x20c006804b0ba2 0x280c01a895c80fb 0x39c006807d006b 0x3203ec0890056) (w 0xac04480e7006a 0x1401c804a806b 0x178c51f8137006a 0x22401580e7001a)))))) (q (q (q (q (q (w 0x1603e802300e2 0x29fc0328121147d 0x1ebc00085c70136 0x354071800d12ae) (w 0x1601a80050056 0x20c4c582e901b1 0x142e985cf0b96 0x8c000802e8047)) (q (w 0x1dc44d689a10ab2 0xd401580b7018e 0x2602011c005001a 0xd4002802300ee) (w 0x25ea002c00d0112 0x7c01b80050cd2 0x194041400d801a 0xae33487f08047))) (q (q (w 0xd4002800d1325 0x3610e87a4800b 0x18c2017ca4d0101 0x94c04140358c06) (w 0x12e206897a8073 0x13b42a9818112f5 0x1f7c4d685db0096 0x7c40d404b980a)) (q (w 0x142032c81d104e 0x1f62028c52b09e2 0x20a010c7db0042 0x13bc0bc40778bc6) (w 0x2060a08a0280fb 0x20a044c5c90649 0x3ac041409b85c6 0x2ce2ef8082815b)))) (q (q (q (w 0x20a063c2d70105 0x1c4041406d80da 0x1a6034808280e3 0x20a06ac2010105) (w 0x8c4095408384a2 0x366334802081af 0x5b2070c66b0041 0x6441f40e3800a)) (q (w 0x84045816c8033 0x2ea41d3888081cb 0x1f5c0ed83cd0fb6 0x3643f880e501c2) (w 0x1eb400487ae81c3 0x682072c5d70bb6 0xc2c182810f03de 0x5c2728355016e))) (q (q (w 0x3643f8817b09e2 0x1f7c206868d149a 0x1ebc31f87ed0fd6 0xf643cc83d10012) (w 0x1f6c07080e50042 0x1fac03787dc81d7 0x38407287990c7e 0x5c07587ad0fb6)) (q (w 0x8401583d902f6 0x1fc200bc02101c6 0x118422d80d900f6 0x5e4a1801708aa) (w 0x5c3f780f90fb9 0x9a43e840178fb6 0x862068a4d0112 0xae04d80d50105))))) (q (q (q (q (w 0x1be04d80c704e1 0x1ee03880770875 0x180404580b30c69 0x13c41704083897e) (w 0xb406b40c792ea 0x18042dd84830526 0x8d401c402d897e 0x12c4a6407580ea)) (q (w 0x23ec0f989790086 0x1bbc2e8800112ba 0x5d43ef8a4d0fd6 0x64c0897b000a) (w 0x18c025c08b1421 0x30c4c180990002 0x25ac05580019302 0x1fac01787de80c7))) (q (q (w 0xbc07c80b8805f 0xbe483899b1272 0x18fc3ef809d0301 0x244ac840d120e) (w 0x15204cc02f131a 0x174404c402f805e 0xa402a8969132a 0x19a404780630cd2)) (q (w 0x241a047c0630052 0x19a401fc029007e 0x2c14001409980c6 0x2dfc334808b1422) (w 0x19a40478099109e 0x1ba047c02900c6 0x26631586311242 0x2cc301809b0c69)))) (q (q (q (w 0x27625b80da8137 0x23c04a866b0065 0x2f9c21340958052 0x2c12055c589094e) (w 0x14dc08d84b714ae 0x23c27880ab0a56 0x1fa43ac8995081a 0xa433580030c7e)) (q (w 0x7b40ac40b9812a 0x2e42b285610236 0x19ac04a808f09e2 0x41415040b98052) (w 0x24843e888950dc6 0x12dc459808914ae 0x14ac29b811b090a 0x25404784f10156))) (q (q (w 0x16543f48759081a 0x1f7c52680b9131a 0x256400181f70c7e 0x226014866b132a) (w 0x26b4044855309d9 0x7dc206863f0fbe 0xa4335899512b2 0x2dc05840898006)) (q (w 0x23c05584e30eb6 0x12fc590809106aa 0x13c449b858901a2 0xa448f890d011e) (w 0x21f41ad80028157 0x12dc52b82a68163 0x23c27880ab0312 0x173c001840d012a)))))))) (q (q (q (q (q (q (q (w 0x2ae044890d122e 0x23c05585690161 0x19ac01f40898112 0xc044866b008e) (w 0x10ac0ad8020807f 0x26b40278759024a 0x173c20687df0fd2 0xfc11140218b2a)) (q (w 0x265201fc0030112 0x22cc03b898d005e 0x19ac5eb852b0236 0xfc04a80090076) (w 0x2c12004c08f0052 0xc33580090ad2 0xa9a004c029011e 0x240018223115a))) (q (q (w 0x5a004c08f007e 0x3e00780150026 0x2ea009c1d50485 0x15c40018073003e) (w 0x23c004808b18f6 0x1cc00f80c8802b 0xe9c04785710006 0x21aa00ac009002a)) (q (w 0xbe4ca884702aa 0x60408285691109 0x7c31f8949081a 0x2b74001808d00e6) (w 0x560478571002a 0x185431980351241 0x3dc0074035896e 0x13c40ed80f100a2)))) (q (q (q (w 0x54c04288588077 0x183c5b680570c76 0x20c00785610cce 0x23d447f802111fa) (w 0x310c0208907106a 0x1f7c52687eb0d1a 0x5401d80030c7e 0xfe04780290012)) (q (w 0xcec08f82731915 0x53c19f8153027e 0x20f415c810501fe 0x11e526810705e2) (w 0x11a027c1d50365 0x24045802901f2 0x20543f5868d0fbe 0x1584333860f0a56))) (q (q (w 0x11e0478c43001e 0x303c023804f005d 0x22c014800f0ac2 0x1a340478c430012) (w 0x2d40a740298fd6 0xa4017c537097e 0xc020863f007e 0x23c00480150076)) (q (w 0x6b407c80188053 0xc26680290422 0x23c00480150076 0xc1198c648033) (w 0x64014c009074e 0x23c00480150076 0xfe0e582788033 0x23c00481cb029d))))) (q (q (q (q (w 0xec04583cd007e 0x24001808f002a 0x44405680f28077 0x2400c803b0382) (w 0x3c4043800e8033 0x216201dc4f103b6 0x158410d801d00ba 0x2404020857109fe)) (q (w 0x3c29b802c803b 0x11a4253815b003a 0x43447e842b07ba 0x23fc0108061081a) (w 0x1334020883511ea 0x1f7c4d687eb0d6e 0xec31f87e90eb2 0x2b740018009002a))) (q (q (w 0x20f200ec08f0032 0x183c07c884700ce 0x1f7c52685610cce 0x24621803b0c7e) (w 0x3a010c08f15ba 0xec00e8021005e 0xc00a80091886 0xea00ec019011e)) (q (w 0x70401482e7006a 0x54004808f003a 0x2dc0f1401d8032 0xf7429585610226) (w 0x14dc05a82328043 0x45c2538021013e 0x1fa435b8759021a 0x23fc0ba840d0fd6)))) (q (q (q (w 0x23c00a883511ea 0x2400e80050032 0x15a40a740158006 0x20f40c2840d0302) (w 0x3e456e808f108e 0x640478c43002a 0xc004801d000a 0x14ac2b0858e8043)) (q (w 0xd40a780148053 0x840e083a705ce 0xc00c801d000a 0x3a00ac009011e) (w 0x20fa00cc0bd0ace 0x7c2b880730152 0x7604780150006 0xa42c88565001d))) (q (q (w 0x86277807d0986 0x7600a808f003a 0x742b880f900e5 0x23c010808f0006) (w 0x6740014015802a 0x2400a81db0396 0x1a400b4003811e 0x44b540098046)) (q (w 0x40c05681468003 0xe1c0d48128802b 0xe40228074803b 0xa600088428043) (w 0x3a016c0e900b5 0xbe0df80a302d6 0x25d201cc0c7034d 0x4c0fd403b8306)))))) (q (q (q (q (q (w 0xfe026822c8027 0x12c06740459302 0x11e4ba825d123a 0x17c20685d30229) (w 0x264c0c985530956 0xbb41c58827066a 0x70c50883a7065a 0x255c06781051126)) (q (w 0x11c48e890512ea 0xb9427980ee8097 0x25c008800b007a 0xe2c16d833513a2) (w 0x52c0de832d05da 0x12c12e81c31422 0x30448e80cf12ea 0x2f4050400b92ea))) (q (q (w 0x7142788a5701e2 0x33c00589810023 0xf64ba8905044e 0x12e482810512e9) (w 0x180c11782250b6d 0xae059802b01aa 0xdc0668a2d1935 0xbc09a8176809b)) (q (w 0x1ac3ea402f8ad2 0x185404c87710bea 0x145403c85851516 0x172c02680b7005e) (w 0x9c4015898b0b2a 0x1fc4c981b1048e 0x224c067856902d6 0x21c40058981020a)))) (q (q (q (w 0xbc4023895702ba 0xf44b38037120a 0xf8c05f402b92ea 0x18cc4c585f50b8e) (w 0x9c44d9809b0132 0x91c0c8858500de 0x8c036813101a6 0x6c401580490012)) (q (w 0x1fc178815d10e2 0x33c4c9840d0ad2 0x241401b81051126 0x2c4c0803d12ce) (w 0x1e2004c95712ea 0x15a4004826f013a 0x4140ae889310e2 0xf44b3816f006e))) (q (q (w 0x2c4c080cf12ea 0x312004c90505e2 0x1c4261807b038a 0x33c00484f500ee) (w 0x2414113800b1302 0x24c0c8400992ea 0x1034006402b82d2 0x1e4099809c801b)) (q (w 0xbe0e782390a7e 0x15a41d3814b0025 0x21c40e781051126 0xdc48282f102ba) (w 0x26044ba803d12ce 0x32009c0cf0016 0xb3c4c9800d8ba6 0x163c41384a700be))))) (q (q (q (q (w 0x2cd2023c5691332 0x1c644c9402b8056 0x1361c389050012 0x12402682c30069) (w 0x2a142e3802b0232 0x15a403f824704e2 0x310c0b7802f0b0a 0x224c02380790c2a)) (q (w 0x73c009891d020a 0x255c0ae8871019e 0xdc48282f10012 0x26044ba803d12ce) (w 0x12c44940098016 0x33c0048013915a 0x3a004c00b1302 0x3c405e801915ae))) (q (q (w 0x2600180088017 0x2e27881c50015 0x2132007c0030075 0x39c07d40198006) (w 0x14ec0a2402b814a 0xaa017c4f1039e 0x19b4000402b8012 0x8742e986e8806b)) (q (w 0x264c1a7805f059e 0x3dc4388827032e 0x20ec0e8802f1152 0xd427880910072) (w 0x255c073800f071e 0x24002891d0086 0x17c167800c805f 0xd64d8817c801b)))) (q (q (q (w 0x3c00480051719 0xbc44980110002 0x600c802b0006 0x112008c66d001d) (w 0x3e402a402b8006 0xc4828001005f 0x8f401284288003 0x963a886e500b2)) (q (w 0x5e00b806900e9 0xc42680051239 0x25d201cc0090022 0xbc01c403b806e) (w 0x259a01cc003120a 0xc4b3403b8076 0x472021c001007b 0x240fc40458012))) (q (q (w 0x12e00481fc8093 0x32aa026c0090101 0x24081404f8012 0xc6004803080a3) (w 0x29202bc00901bd 0x2400240598012 0x16e00480a6800b 0xb200ac0090029)) (q (w 0xdc02a40098012 0x130c0fa402d8086 0x8c01080290062 0xe4000805b002e) (w 0x213200bc0b300b2 0x7e4218841003e 0x5e0218039002e 0x89a010c0390051))))))) (q (q (q (q (q (w 0x240284023915a 0x414449856900fe 0x34032400980ae 0x15a452b88a9094e) (w 0x44ab81051126 0xa610e8034801b 0xb2c4fc85fb0501 0xbdc0c940318f8e)) (q (w 0x12c022827302ce 0x30c4018823b03d2 0x1b94027805f104e 0x1a0436a80290ff6) (w 0x134402680cb07be 0x19242cc812f01ba 0x10344cb8005043a 0x71407f81070a4e))) (q (q (w 0x174c08288930ad2 0x7a419a80448053 0x27e4139823b04e2 0x940268681000e) (w 0x740c986e50ee2 0x1fc01483870712 0x3fc44981c50ad2 0x174c2068107020a)) (q (w 0x344e1899700a6 0x87401c80230012 0x4020800312ea 0x10c01680170042) (w 0x400280210066 0x264c0218039003e 0xe403140018006 0x60178000800f)))) (q (q (q (w 0x600080031209 0x2132004c0031315 0x122006c91d000a 0x2200bc67f0d9e) (w 0x8c01540098002 0xc426890500aa 0x15a41528014803b 0x18c0e781051126)) (q (w 0x213448280550022 0x2c11340118006 0x18c005c84d120a 0x3c02a80030cda) (w 0x6c2fc8016802b 0x10a463080270442 0x49c3ab87b515e6 0x13443b88777149a))) (q (q (w 0x5401e83e30a4e 0x172c206801110e2 0x3c2ca801d12ae 0x24144cb80550012) (w 0xc48280f90006 0xc4c9400980aa 0x2bc00640098012 0x92a004c0090006)) (q (w 0x2a006c0550006 0x1c01e80550006 0x2e2668007801a 0xc4c0803f1239) (w 0xc0098956801b 0xc4828055025a 0x4615e8992801f 0x414449817f008d))))) (q (q (w 0x1c0e780031316 0x42009c0010012 0xc4c5803b0a4e 0x24003800b00aa) (w 0x4c09640018002 0x2414007800100a6 0xc02a800d123a 0x2bc00c80050016)) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  intro h11 h28 h41 h44 h58 h64 h81 h92 h120 h123 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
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
  have good : Claims4 f s2754725 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,Z922,Z1758,(R u120 Z2791 120)⟩,⟨⟨(R Z298 u69 69),Z3968,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1083 21),(R u101 Z1939 101),Z3325⟩,⟨⟨(R u11 Z529 11),(R Z4059 u91 91),(R u11 Z529 11),(R u11 Z529 11)⟩,Z1305,(R u37 Z2278 37),Z3536⟩,⟨⟨(R u11 Z735 11),(R Z4138 u124 124),(R u11 Z735 11),(R u11 Z735 11)⟩,Z1548,Z2466,Z3721⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3910,(R u1 Z43 1),(R u1 Z43 1)⟩,Z954,Z1819,(R u120 Z2891 120)⟩,⟨⟨Z376,Z3990,Z376,Z376⟩,(R u21 Z1133 21),(R u101 Z1999 101),Z3390⟩,⟨⟨(R (R Z616 u75 75) u92 92),Z4079,(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,Z1447,Z2342,Z3589⟩,⟨Z786,(R u127 Z1583 127),Z2560,Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3930 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1015 u28 28),(R u37 Z1874 37),(R u57 Z3111 57)⟩,⟨⟨Z471,Z4023,Z471,Z471⟩,Z1180,Z2052,Z3456⟩,⟨⟨(R Z665 u69 69),(R Z4097 u124 124),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1506,Z2371,Z3632⟩,⟨Z808,Z1635,(R Z2616 u59 59),Z3791⟩⟩,⟨⟨⟨Z161,Z3949,Z161,Z161⟩,(R u21 Z1057 21),(R u101 Z1898 101),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z498,Z4041,Z498,Z498⟩,Z1220,(R (R Z2164 u105 105) u122 122),Z3505⟩,⟨⟨Z697,(R Z4117 u115 115),Z697,Z697⟩,Z1529,(R u127 Z2411 127),Z3665⟩,⟨(R u21 (R u1 Z836 1) 21),Z1724,Z2689,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z927,Z1765,Z2796⟩,⟨⟨Z331,Z3972,Z331,Z331⟩,(R u85 Z1103 85),(R u37 Z1960 37),Z3331⟩,⟨⟨(R u11 Z533 11),Z4065,(R u11 Z533 11),(R u11 Z533 11)⟩,(R Z1313 u58 58),(R u37 Z2296 37),Z3547⟩,⟨⟨(R u11 Z743 11),Z4143,(R u11 Z743 11),(R u11 Z743 11)⟩,Z1554,(R Z2482 u128 128),Z3742⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3916,(R u65 Z64 65),(R u65 Z64 65)⟩,Z960,(R Z1842 u44 44),(R u120 Z2901 120)⟩,⟨⟨Z404,Z3999,Z404,Z404⟩,(R u21 Z1143 21),Z2016,Z3417⟩,⟨⟨Z622,(R Z4083 u107 107),Z622,Z622⟩,(R u21 Z1458 21),Z2353,Z3603⟩,⟨Z792,(R u127 Z1595 127),(R Z2567 u58 58),Z3765⟩⟩,⟨⟨⟨Z141,Z3934,Z141,Z141⟩,Z1027,(R u37 Z1879 37),Z3158⟩,⟨⟨Z476,(R Z4027 u115 115),Z476,Z476⟩,Z1190,(R u120 Z2057 120),Z3470⟩,⟨⟨(R Z670 u69 69),Z4103,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1512,Z2375,Z3641⟩,⟨Z812,(R (R Z1655 u92 92) u128 128),Z2649,Z3817⟩⟩,⟨⟨⟨Z181,Z3953,Z181,Z181⟩,(R u85 Z1064 85),(R u37 Z1906 37),(R u64 Z3276 64)⟩,⟨⟨Z504,Z4045,Z504,Z504⟩,(R u120 Z1226 120),(R Z2169 u122 122),Z3510⟩,⟨⟨Z704,Z4122,Z704,Z704⟩,Z1536,(R u127 Z2418 127),Z3689⟩,⟨Z883,Z1729,(R u37 (R u21 Z2710 21) 37),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3902 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z934 u81 81),Z1782,(R (R Z2827 u56 56) u63 63)⟩,⟨⟨Z343,Z3976,Z343,Z343⟩,(R u85 Z1107 85),(R u37 Z1972 37),Z3351⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4069 u107 107),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u101 Z2317 101),Z3564⟩,⟨⟨(R Z772 u75 75),(R Z4149 u115 115),(R Z772 u75 75),(R Z772 u75 75)⟩,Z1561,(R Z2486 u128 128),Z3747⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3922,(R u65 Z70 65),(R u65 Z70 65)⟩,Z989,Z1855,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),(R Z4011 u124 124),(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,(R u85 Z1156 85),(R Z2035 u56 56),Z3427⟩,⟨⟨Z645,Z4087,Z645,Z645⟩,Z1470,Z2361,Z3609⟩,⟨Z798,Z1609,Z2586,Z3775⟩⟩,⟨⟨⟨Z151,Z3940,Z151,Z151⟩,Z1038,(R u37 (R Z1888 u5 5) 37),Z3168⟩,⟨⟨Z480,Z4032,Z480,Z480⟩,(R Z1206 u56 56),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3489⟩,⟨⟨Z683,(R Z4107 u115 115),Z683,Z683⟩,Z1517,Z2380,Z3652⟩,⟨Z817,Z1659,Z2656,Z3825⟩⟩,⟨⟨⟨Z187,(R Z3958 u124 124),Z187,Z187⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1911 37),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨(R u11 Z516 11),(R Z4051 u91 91),(R u11 Z516 11),(R u11 Z516 11)⟩,(R u57 Z1239 57),Z2262,Z3517⟩,⟨⟨Z710,(R Z4127 u107 107),Z710,Z710⟩,Z1540,Z2435,Z3707⟩,⟨Z898,Z1737,(R u101 (R u85 Z2736 85) 101),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3906,(R u1 Z37 1),(R u1 Z37 1)⟩,Z943,(R (R Z1812 u107 107) u115 115),(R u120 Z2842 120)⟩,⟨⟨Z353,Z3983,Z353,Z353⟩,(R u85 Z1111 85),(R u101 Z1987 101),Z3375⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z4073,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,(R u11 Z1353 11),Z2335,Z3572⟩,⟨⟨Z779,(R Z4157 u124 124),Z779,Z779⟩,(R Z1576 u63 63),Z2541,Z3756⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3926,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z1001,Z1868,(R u57 Z2925 57)⟩,⟨⟨Z463,Z4019,Z463,Z463⟩,(R u85 Z1168 85),(R u120 Z2047 120),Z3441⟩,⟨⟨Z654,Z4091,Z654,Z654⟩,(R (R Z1496 u89 89) u125 125),Z2367,Z3615⟩,⟨Z803,(R u64 Z1621 64),(R (R Z2591 u113 113) u122 122),Z3783⟩⟩,⟨⟨⟨Z157,(R Z3945 u91 91),Z157,Z157⟩,(R u21 Z1044 21),(R u101 Z1892 101),(R Z3183 u58 58)⟩,⟨⟨Z492,Z4037,Z492,Z492⟩,Z1216,(R (R Z2143 u44 44) u58 58),Z3498⟩,⟨⟨Z689,Z4112,Z689,Z689⟩,Z1524,Z2389,Z3658⟩,⟨Z821,(R u101 (R u65 Z1692 65) 101),Z2663,Z3840⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3964,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1079 21),(R u101 Z1933 101),Z3319⟩,⟨⟨(R u11 Z522 11),(R (R Z4055 u91 91) u107 107),(R u11 Z522 11),(R u11 Z522 11)⟩,Z1256,(R (R Z2272 u107 107) u124 124),Z3524⟩,⟨⟨Z720,Z4133,Z720,Z720⟩,Z1544,(R u64 Z2451 64),Z3713⟩,⟨Z904,Z1753,Z2771,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,Z923,Z1760,(R u120 Z2792 120)⟩,⟨⟨Z308,Z3969,Z308,Z308⟩,(R u21 Z1084 21),Z1957,Z3326⟩,⟨⟨(R u11 Z530 11),(R Z4060 u91 91),(R u11 Z530 11),(R u11 Z530 11)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2284 37),Z3543⟩,⟨⟨(R u11 Z736 11),Z4139,(R u11 Z736 11),(R u11 Z736 11)⟩,Z1550,Z2468,Z3724⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3911 u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,Z956,Z1822,(R u120 Z2892 120)⟩,⟨⟨Z377,Z3993,Z377,Z377⟩,(R u21 Z1140 21),(R u101 Z2000 101),Z3399⟩,⟨⟨(R Z617 u92 92),Z4080,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u21 Z1449 21),Z2346,Z3598⟩,⟨Z788,Z1587,(R Z2562 u58 58),Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3931,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1016,(R u37 Z1875 37),(R u57 Z3112 57)⟩,⟨⟨Z472,(R Z4024 u107 107),Z472,Z472⟩,Z1182,(R u120 Z2054 120),Z3458⟩,⟨⟨(R Z666 u69 69),(R Z4098 u124 124),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1507,Z2372,Z3635⟩,⟨Z809,Z1646,(R Z2618 u59 59),Z3810⟩⟩,⟨⟨⟨Z163,Z3950,Z163,Z163⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z499,Z4042,Z499,Z499⟩,(R u120 Z1221 120),(R (R Z2166 u105 105) u122 122),Z3506⟩,⟨⟨Z698,Z4118,Z698,Z698⟩,Z1530,Z2412,Z3666⟩,⟨(R u21 (R u1 Z842 1) 21),Z1726,(R u120 Z2692 120),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3896,(R u65 Z19 65),(R u65 Z19 65)⟩,Z929,Z1770,Z2797⟩,⟨⟨Z332,Z3973,Z332,Z332⟩,(R u85 Z1104 85),(R u37 Z1969 37),Z3337⟩,⟨⟨Z565,Z4066,Z565,Z565⟩,(R (R Z1314 u28 28) u58 58),(R Z2299 u41 41),Z3559⟩,⟨⟨Z748,(R Z4145 u124 124),Z748,Z748⟩,Z1556,Z2483,Z3743⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3918,(R u65 Z65 65),(R u65 Z65 65)⟩,Z962,(R Z1843 u44 44),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4001,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R u21 Z1144 21),Z2029,Z3418⟩,⟨⟨(R Z640 u5 5),(R Z4084 u107 107),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u21 Z1462 21),Z2356,Z3604⟩,⟨Z793,(R u127 Z1599 127),Z2579,Z3769⟩⟩,⟨⟨⟨Z147,Z3935,Z147,Z147⟩,Z1031,(R u37 Z1880 37),(R u64 Z3160 64)⟩,⟨⟨Z477,Z4028,Z477,Z477⟩,Z1193,Z2059,Z3471⟩,⟨⟨Z671,(R Z4104 u107 107),Z671,Z671⟩,Z1513,Z2377,Z3642⟩,⟨Z813,(R Z1656 u128 128),Z2650,Z3820⟩⟩,⟨⟨⟨Z182,(R Z3954 u115 115),Z182,Z182⟩,(R u85 Z1066 85),(R u37 Z1907 37),(R u64 Z3277 64)⟩,⟨⟨Z505,(R Z4047 u124 124),Z505,Z505⟩,(R u120 Z1227 120),(R u11 Z2188 11),Z3512⟩,⟨⟨Z705,(R Z4124 u107 107),Z705,Z705⟩,Z1537,(R u127 Z2424 127),Z3690⟩,⟨Z894,Z1732,(R u37 (R u21 Z2716 21) 37),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3903,(R u65 Z27 65),(R u65 Z27 65)⟩,Z936,Z1785,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z344,(R Z3978 u124 124),Z344,Z344⟩,(R u85 Z1108 85),(R u37 Z1973 37),Z3352⟩,⟨⟨Z602,Z4070,Z602,Z602⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2325 u105 105) u125 125),Z3568⟩,⟨⟨(R Z773 u75 75),(R (R Z4151 u115 115) u124 124),(R Z773 u75 75),(R Z773 u75 75)⟩,Z1565,(R Z2487 u128 128),Z3749⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3923,(R u65 Z71 65),(R u65 Z71 65)⟩,Z990,Z1861,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4013,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1157 85),Z2042,Z3428⟩,⟨⟨Z647,Z4088,Z647,Z647⟩,(R u85 Z1475 85),Z2362,Z3612⟩,⟨Z800,(R u64 Z1610 64),(R (R Z2588 u113 113) u122 122),Z3776⟩⟩,⟨⟨⟨Z154,Z3941,Z154,Z154⟩,(R Z1039 u92 92),(R u101 Z1889 101),(R u64 Z3172 64)⟩,⟨⟨Z486,(R Z4034 u91 91),Z486,Z486⟩,Z1213,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3493⟩,⟨⟨Z684,Z4108,Z684,Z684⟩,Z1518,Z2382,Z3653⟩,⟨Z818,(R u37 (R u1 Z1666 1) 37),Z2657,Z3830⟩⟩,⟨⟨⟨Z188,Z3959,Z188,Z188⟩,Z1076,(R u37 Z1912 37),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨(R u11 Z518 11),(R Z4052 u91 91),(R u11 Z518 11),(R u11 Z518 11)⟩,(R u57 Z1242 57),Z2264,Z3519⟩,⟨⟨Z716,(R Z4128 u107 107),Z716,Z716⟩,Z1541,(R u64 Z2438 64),Z3708⟩,⟨Z899,Z1749,(R u101 (R u85 Z2742 85) 101),Z3869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3907,(R u1 Z38 1),(R u1 Z38 1)⟩,Z944,(R (R Z1815 u107 107) u115 115),(R u127 Z2852 127)⟩,⟨⟨Z366,(R Z3985 u91 91),Z366,Z366⟩,Z1129,(R u101 Z1995 101),Z3376⟩,⟨⟨(R Z613 u75 75),Z4074,(R Z613 u75 75),(R Z613 u75 75)⟩,(R u11 Z1355 11),Z2336,Z3574⟩,⟨⟨Z780,Z4158,Z780,Z780⟩,(R Z1578 u63 63),Z2547,Z3757⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3927,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R Z1011 u28 28),Z1869,(R u57 Z2927 57)⟩,⟨⟨Z465,Z4020,Z465,Z465⟩,(R u85 Z1169 85),Z2048,Z3445⟩,⟨⟨Z656,Z4092,Z656,Z656⟩,Z1500,Z2368,Z3616⟩,⟨Z804,(R u64 Z1622 64),(R (R Z2592 u113 113) u122 122),Z3784⟩⟩,⟨⟨⟨Z158,Z3946,Z158,Z158⟩,(R u21 Z1046 21),(R u101 Z1894 101),Z3204⟩,⟨⟨Z495,Z4038,Z495,Z495⟩,(R u120 Z1217 120),Z2154,Z3500⟩,⟨⟨Z690,(R Z4114 u107 107),Z690,Z690⟩,Z1525,Z2395,Z3660⟩,⟨Z822,(R u101 (R u65 Z1698 65) 101),Z2667,Z3841⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z3965 u91 91),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1080 21),(R u101 Z1934 101),Z3321⟩,⟨⟨(R u11 Z524 11),(R Z4056 u91 91),(R u11 Z524 11),(R u11 Z524 11)⟩,Z1288,(R (R Z2273 u107 107) u124 124),Z3525⟩,⟨⟨Z723,(R Z4134 u115 115),Z723,Z723⟩,Z1545,(R Z2457 u44 44),Z3715⟩,⟨Z906,Z1754,(R Z2776 u56 56),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3888,(R u1 Z7 1),(R u1 Z7 1)⟩,Z924,Z1761,(R u120 Z2793 120)⟩,⟨⟨(R Z323 u5 5),Z3970,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1085 21),Z1958,Z3327⟩,⟨⟨(R u11 Z531 11),(R (R Z4062 u91 91) u124 124),(R u11 Z531 11),(R u11 Z531 11)⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2285 37),Z3545⟩,⟨⟨(R u11 Z741 11),(R Z4141 u115 115),(R u11 Z741 11),(R u11 Z741 11)⟩,Z1551,Z2472,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3913,(R u1 Z45 1),(R u1 Z45 1)⟩,Z957,Z1831,(R u120 Z2897 120)⟩,⟨⟨Z400,Z3995,Z400,Z400⟩,(R u21 Z1141 21),Z2009,Z3412⟩,⟨⟨Z618,Z4081,Z618,Z618⟩,(R u21 Z1452 21),Z2347,Z3601⟩,⟨Z789,(R u127 Z1588 127),(R Z2563 u58 58),Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3932,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1018,(R u37 Z1876 37),(R u57 Z3124 57)⟩,⟨⟨Z474,Z4025,Z474,Z474⟩,Z1187,Z2055,Z3467⟩,⟨⟨(R Z668 u69 69),Z4099,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1510,Z2373,Z3637⟩,⟨Z810,(R Z1653 u92 92),(R Z2619 u59 59),Z3813⟩⟩,⟨⟨⟨Z175,(R Z3951 u107 107),Z175,Z175⟩,(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R u127 Z3257 127)⟩,⟨⟨Z500,(R Z4043 u115 115),Z500,Z500⟩,Z1222,(R (R Z2167 u105 105) u122 122),Z3508⟩,⟨⟨Z700,Z4119,Z700,Z700⟩,Z1532,(R u127 Z2416 127),Z3668⟩,⟨(R u21 (R u1 Z847 1) 21),Z1727,(R (R Z2697 u115 115) u124 124),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3897,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z930 u81 81),Z1773,Z2804⟩,⟨⟨Z333,(R Z3974 u115 115),Z333,Z333⟩,(R u85 Z1105 85),(R u37 Z1970 37),Z3339⟩,⟨⟨(R u11 Z566 11),Z4067,(R u11 Z566 11),(R u11 Z566 11)⟩,Z1331,(R u101 Z2304 101),Z3560⟩,⟨⟨Z766,Z4146,Z766,Z766⟩,Z1558,(R Z2484 u128 128),Z3745⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3919,(R u65 Z67 65),(R u65 Z67 65)⟩,Z968,(R Z1844 u44 44),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u1 Z414 1),(R Z4003 u115 115),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1145 21),(R Z2032 u56 56),Z3424⟩,⟨⟨(R Z643 u5 5),Z4085,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1464 21),Z2358,Z3606⟩,⟨Z794,(R Z1600 u91 91),Z2580,Z3773⟩⟩,⟨⟨⟨Z148,(R Z3937 u124 124),Z148,Z148⟩,(R Z1036 u92 92),(R u37 Z1882 37),(R u64 Z3161 64)⟩,⟨⟨Z478,Z4029,Z478,Z478⟩,Z1194,Z2117,Z3475⟩,⟨⟨Z677,Z4105,Z677,Z677⟩,Z1514,Z2378,Z3645⟩,⟨Z815,(R (R Z1657 u92 92) u128 128),Z2651,Z3821⟩⟩,⟨⟨⟨Z184,Z3955,Z184,Z184⟩,(R u85 Z1068 85),(R u37 Z1908 37),(R u64 Z3280 64)⟩,⟨⟨Z506,Z4048,Z506,Z506⟩,(R u120 Z1228 120),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3514⟩,⟨⟨Z707,(R Z4125 u107 107),Z707,Z707⟩,Z1538,(R u127 Z2428 127),Z3694⟩,⟨Z896,Z1734,(R u37 (R u21 Z2719 21) 37),Z3865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3904,(R u65 Z32 65),(R u65 Z32 65)⟩,Z941,Z1788,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z345,Z3979,Z345,Z345⟩,(R u85 Z1109 85),(R u101 Z1985 101),Z3359⟩,⟨⟨Z604,Z4071,Z604,Z604⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2329,Z3569⟩,⟨⟨(R Z775 u75 75),(R Z4152 u115 115),(R Z775 u75 75),(R Z775 u75 75)⟩,Z1570,(R u57 Z2490 57),Z3752⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),(R Z3924 u91 91),(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,Z992,Z1865,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R (R (R Z455 u75 75) u89 89) u105 105),Z4017,(R (R (R Z455 u75 75) u89 89) u105 105),(R (R (R Z455 u75 75) u89 89) u105 105)⟩,(R u85 Z1159 85),(R u120 Z2043 120),Z3433⟩,⟨⟨Z648,(R Z4089 u115 115),Z648,Z648⟩,(R u85 Z1481 85),Z2365,Z3613⟩,⟨Z801,(R u64 Z1615 64),(R (R Z2589 u113 113) u122 122),Z3780⟩⟩,⟨⟨⟨Z155,Z3943,Z155,Z155⟩,(R Z1040 u92 92),(R u101 Z1890 101),(R u64 Z3174 64)⟩,⟨⟨Z488,Z4035,Z488,Z488⟩,Z1214,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3495⟩,⟨⟨Z687,Z4109,Z687,Z687⟩,Z1519,Z2383,Z3654⟩,⟨Z819,(R u37 (R u1 Z1672 1) 37),Z2661,Z3833⟩⟩,⟨⟨⟨Z261,Z3961,Z261,Z261⟩,(R u21 Z1077 21),(R u37 Z1913 37),Z3317⟩,⟨⟨(R u11 Z519 11),(R Z4053 u91 91),(R u11 Z519 11),(R u11 Z519 11)⟩,(R u57 Z1245 57),Z2267,Z3521⟩,⟨⟨Z718,(R (R Z4130 u107 107) u124 124),Z718,Z718⟩,Z1542,Z2439,Z3710⟩,⟨Z901,Z1750,Z2753,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3908 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,Z945,(R (R Z1817 u107 107) u115 115),(R u120 Z2888 120)⟩,⟨⟨Z370,Z3987,Z370,Z370⟩,(R u21 Z1130 21),(R u101 Z1996 101),Z3384⟩,⟨⟨(R (R Z614 u75 75) u92 92),(R Z4076 u124 124),(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,(R u11 Z1358 11),Z2340,Z3577⟩,⟨⟨Z781,Z4159,Z781,Z781⟩,(R Z1579 u63 63),Z2551,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3928,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1013 u28 28),Z1870,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z466,Z4021,Z466,Z466⟩,(R u85 Z1170 85),(R u120 Z2049 120),Z3446⟩,⟨⟨Z657,Z4093,Z657,Z657⟩,Z1501,Z2369,Z3619⟩,⟨Z806,(R u64 Z1626 64),Z2610,Z3786⟩⟩,⟨⟨⟨Z159,Z3947,Z159,Z159⟩,(R u21 Z1048 21),(R u101 Z1895 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z496,Z4039,Z496,Z496⟩,(R u120 Z1218 120),Z2156,Z3501⟩,⟨⟨Z694,Z4115,Z694,Z694⟩,Z1526,Z2400,Z3661⟩,⟨Z824,Z1712,(R u120 Z2685 120),Z3854⟩⟩,⟨⟨⟨Z291,Z3966,Z291,Z291⟩,(R u21 Z1081 21),(R u101 Z1936 101),Z3322⟩,⟨⟨(R u11 Z525 11),(R Z4057 u91 91),(R u11 Z525 11),(R u11 Z525 11)⟩,Z1294,(R (R Z2274 u107 107) u124 124),Z3528⟩,⟨⟨Z724,Z4135,Z724,Z724⟩,Z1546,Z2463,Z3716⟩,⟨Z908,Z1755,(R Z2777 u56 56),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3892,(R u1 Z9 1),(R u1 Z9 1)⟩,Z925,Z1763,(R u120 Z2794 120)⟩,⟨⟨(R Z326 u5 5),(R Z3971 u107 107),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1102,(R u37 Z1959 37),Z3328⟩,⟨⟨(R u11 Z532 11),(R Z4063 u91 91),(R u11 Z532 11),(R u11 Z532 11)⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2290 37),Z3546⟩,⟨⟨(R u11 Z742 11),Z4142,(R u11 Z742 11),(R u11 Z742 11)⟩,Z1553,Z2476,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3915 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,Z959,(R Z1839 u44 44),(R u120 Z2898 120)⟩,⟨⟨Z402,(R Z3997 u107 107),Z402,Z402⟩,(R u21 Z1142 21),Z2011,Z3415⟩,⟨⟨Z621,Z4082,Z621,Z621⟩,(R u21 Z1456 21),Z2348,Z3602⟩,⟨Z791,(R u127 Z1589 127),(R Z2565 u58 58),Z3764⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z3933 u115 115),(R Z139 u75 75),(R Z139 u75 75)⟩,Z1019,(R u37 Z1878 37),(R Z3129 u63 63)⟩,⟨⟨Z475,Z4026,Z475,Z475⟩,Z1188,(R u120 Z2056 120),Z3469⟩,⟨⟨(R Z669 u69 69),Z4100,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1511,Z2374,Z3639⟩,⟨Z811,(R (R Z1654 u92 92) u128 128),Z2647,Z3816⟩⟩,⟨⟨⟨Z176,Z3952,Z176,Z176⟩,(R u85 Z1062 85),Z1905,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z501,Z4044,Z501,Z501⟩,(R u120 Z1223 120),(R (R Z2168 u105 105) u122 122),Z3509⟩,⟨⟨Z703,(R Z4121 u124 124),Z703,Z703⟩,Z1533,Z2417,Z3670⟩,⟨(R u21 (R u1 Z849 1) 21),Z1728,Z2700,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3901,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z932 u81 81),Z1774,Z2806⟩,⟨⟨Z334,Z3975,Z334,Z334⟩,(R u85 Z1106 85),(R u37 Z1971 37),Z3341⟩,⟨⟨(R u11 Z567 11),Z4068,(R u11 Z567 11),(R u11 Z567 11)⟩,(R (R Z1335 u89 89) u92 92),(R u101 Z2311 101),Z3563⟩,⟨⟨(R Z771 u75 75),(R Z4148 u115 115),(R Z771 u75 75),(R Z771 u75 75)⟩,Z1559,(R Z2485 u128 128),Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3920,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z988 u81 81) u91 91) u115 115),Z1851,(R u120 Z2908 120)⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z4006,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,Z1154,(R Z2034 u56 56),Z3425⟩,⟨⟨(R Z644 u5 5),Z4086,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1467 21),Z2359,Z3608⟩,⟨Z796,Z1606,Z2583,Z3774⟩⟩,⟨⟨⟨Z150,Z3938,Z150,Z150⟩,(R Z1037 u92 92),(R u37 Z1885 37),(R u64 Z3162 64)⟩,⟨⟨Z479,(R Z4031 u124 124),Z479,Z479⟩,Z1199,Z2135,Z3488⟩,⟨⟨Z678,Z4106,Z678,Z678⟩,Z1516,Z2379,Z3651⟩,⟨Z816,(R (R Z1658 u92 92) u128 128),Z2655,Z3823⟩⟩,⟨⟨⟨Z185,Z3956,Z185,Z185⟩,(R u85 Z1073 85),(R u37 Z1910 37),(R u64 Z3283 64)⟩,⟨⟨Z510,(R Z4050 u91 91),Z510,Z510⟩,Z1229,Z2260,Z3515⟩,⟨⟨Z709,(R (R Z4126 u107 107) u115 115),Z709,Z709⟩,Z1539,(R Z2430 u107 107),Z3696⟩,⟨Z897,Z1735,(R u37 (R u21 Z2720 21) 37),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3905,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z942,Z1798,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R Z349 u69 69),Z3981,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1110 85),(R u101 Z1986 101),Z3372⟩,⟨⟨Z609,(R Z4072 u115 115),Z609,Z609⟩,(R (R Z1339 u89 89) u122 122),Z2330,Z3570⟩,⟨⟨Z777,(R Z4156 u124 124),Z777,Z777⟩,(R Z1575 u63 63),Z2511,Z3754⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3925,(R u1 Z92 1),(R u1 Z92 1)⟩,Z995,Z1867,(R u57 Z2923 57)⟩,⟨⟨Z459,(R Z4018 u91 91),Z459,Z459⟩,(R u85 Z1166 85),(R u120 Z2045 120),Z3439⟩,⟨⟨Z651,(R Z4090 u115 115),Z651,Z651⟩,(R u85 Z1487 85),Z2366,Z3614⟩,⟨Z802,Z1620,(R Z2590 u113 113),Z3782⟩⟩,⟨⟨⟨Z156,Z3944,Z156,Z156⟩,(R Z1041 u92 92),(R u101 Z1891 101),Z3178⟩,⟨⟨Z489,Z4036,Z489,Z489⟩,(R u120 Z1215 120),(R (R Z2142 u41 41) u58 58),Z3496⟩,⟨⟨Z688,(R Z4111 u124 124),Z688,Z688⟩,Z1520,Z2387,Z3656⟩,⟨Z820,(R u37 (R u1 Z1678 1) 37),Z2662,Z3835⟩⟩,⟨⟨⟨Z262,Z3963,Z262,Z262⟩,(R u21 Z1078 21),(R u101 Z1932 101),Z3318⟩,⟨⟨(R u11 Z521 11),(R Z4054 u91 91),(R u11 Z521 11),(R u11 Z521 11)⟩,(R u57 Z1248 57),(R (R Z2270 u107 107) u124 124),Z3522⟩,⟨⟨Z719,(R Z4131 u107 107),Z719,Z719⟩,Z1543,(R u64 Z2443 64),Z3712⟩,⟨Z903,Z1752,Z2770,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3909,(R u1 Z42 1),(R u1 Z42 1)⟩,Z946,Z1818,(R u120 Z2889 120)⟩,⟨⟨Z375,Z3989,Z375,Z375⟩,(R u21 Z1131 21),(R u101 Z1998 101),Z3385⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4077,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,(R (R Z1363 u28 28) u59 59),Z2341,Z3579⟩,⟨⟨Z785,(R Z4165 u124 124),Z785,Z785⟩,Z1582,Z2557,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3929,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1014 u28 28),(R u37 Z1873 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z469,Z4022,Z469,Z469⟩,(R u85 Z1171 85),(R u120 Z2051 120),Z3449⟩,⟨⟨Z660,Z4094,Z660,Z660⟩,Z1503,Z2370,Z3620⟩,⟨Z807,(R Z1627 u28 28),(R Z2615 u59 59),Z3789⟩⟩,⟨⟨⟨Z160,Z3948,Z160,Z160⟩,(R u21 Z1050 21),(R u101 Z1896 101),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z497,(R Z4040 u107 107),Z497,Z497⟩,Z1219,Z2161,Z3503⟩,⟨⟨Z695,Z4116,Z695,Z695⟩,Z1527,(R Z2406 u63 63),Z3663⟩,⟨Z827,Z1723,(R u120 Z2686 120),Z3858⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3967,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1082 21),(R u101 Z1937 101),Z3323⟩,⟨⟨(R u11 Z528 11),(R (R Z4058 u91 91) u115 115),(R u11 Z528 11),(R u11 Z528 11)⟩,Z1296,Z2276,Z3534⟩,⟨⟨(R u11 Z731 11),Z4136,(R u11 Z731 11),(R u11 Z731 11)⟩,Z1547,Z2465,Z3718⟩,⟨Z920,Z1756,(R u120 Z2790 120),Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
