import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2639297 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1884262) (lf 57349) (lf 57349)) (lf 2751782921) (lf 121510330785989) (lf 16443547829)) (node (lf 1187857) (lf 1387141674136125476) (lf 53332555816989) (lf 3350935)) (node (lf 47832446984199) (lf 1135011022429913260) (lf 1585320401457348688) (lf 3195211)) (node (lf 88521357615247) (lf 15906611405) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 10000375941) (lf 138552827412566) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 1540278906820018198) (lf 1024123)) (node (lf 10403111059) (lf 1396149973036613654) (lf 123709890977949) (lf 3473689)) (node (lf 7896026202252887867526) (lf 5704818693) (lf 1859683) (lf 3391835)) (node (lf 53328528777241) (lf 14027448463) (lf 132507192058063) (lf 98966515908636))) (node (node (lf 13355786375) (lf 16040468655) (lf 136903762043093) (lf 141304224768237)) (node (lf 29139004465157) (lf 16711491737) (lf 9298167940976811278492) (lf 3162407)) (node (lf 87421711769747) (lf 127007486173319) (lf 1108016365720846534) (lf 3178861)) (node (lf 29140078370853) (lf 6510223377) (lf 1153054011731837104) (lf 125354929586206))) (node (node (lf 92919001325703) (lf 1466419) (lf 6376087579) (lf 210014103650366)) (node (lf 6641530511650192507012) (lf 1548349) (lf 6376054863) (lf 3522869)) (node (lf 85837127663781805736230924) (lf 14631420108) (lf 991333) (lf 3449251)) (node (lf 1368103) (lf 6107619411) (lf 2023603) (lf 126455917625396)))) (node (node (node (node (lf 1204357) (lf 117661971955796) (lf 1204357) (lf 1204357)) (lf 11342766217) (lf 9003002018649834406084) (lf 16712130743)) (node (lf 7674638247921714299016) (lf 12685058227) (lf 68725987057749) (lf 3547567)) (node (lf 118207768879251) (lf 1564735) (lf 1585320401457250336) (lf 3342667)) (node (lf 122608365592731) (lf 5436465223) (lf 139104127590573) (lf 1179664))) (node (node (node (lf 13221666949) (lf 138553498501216) (lf 13221666949) (lf 13221666949)) (lf 11611185293) (lf 122610110881991) (lf 1007675)) (node (lf 7748434236364146507923) (lf 12282290327) (lf 123709890928845) (lf 3293467)) (node (lf 1261021641035644936) (lf 125907840311429) (lf 7315693605) (lf 3277149)) (node (lf 88521357631641) (lf 16040845519) (lf 131957436039342) (lf 123155772080156))) (node (node (lf 13355901063) (lf 12819226767) (lf 136903762043033) (lf 141304224653533)) (node (lf 83418980732527781374738436) (lf 136351522816152) (lf 53332690034775) (lf 3326247)) (node (lf 120409073885339) (lf 581701) (lf 1108016365720617126) (lf 3211631)) (node (lf 55528894275589) (lf 132505178595473) (lf 1007699) (lf 98967321215016))) (node (node (lf 9887797121270329483268) (lf 3959873587) (lf 14832853203) (lf 141304224686305)) (node (lf 17044108140563) (lf 68723570810925) (lf 123710025195735) (lf 3506487)) (node (lf 103914386186389) (lf 7315529805) (lf 8121098281) (lf 3219847)) (node (lf 56628540203047) (lf 14295916691) (lf 1859795) (lf 116560447045686)))) (node (node (node (node (lf 872488965) (lf 131955623329876) (lf 872488965) (lf 872488965)) (lf 163831125229612) (lf 9003002017000365523092) (lf 2039929)) (node (lf 1204243) (lf 12685058197) (lf 68725987057693) (lf 3391763)) (node (lf 118209782161559) (lf 11732412989545260630046) (lf 123709890961617) (lf 3424597)) (node (lf 8191210140627843104910) (lf 7449731143) (lf 1135037413527748780) (lf 100065759117336))) (node (node (node (lf 1543577607) (lf 138553766936676) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 122609976533143) (lf 138555311210682)) (node (lf 46730922074131) (lf 12282405017) (lf 123709890863261) (lf 3440927)) (node (lf 10805780631) (lf 125358017388676) (lf 1062975421309026468) (lf 3408225)) (node (lf 123705863954585) (lf 6510223439) (lf 7584211025) (lf 136349911810076))) (node (node (lf 1677795335) (lf 1450033) (lf 136904298930329) (lf 9445872513900345131196)) (node (lf 117110136283283) (lf 12685107355) (lf 6510338135) (lf 3244331)) (node (lf 1286173) (lf 581641) (lf 925799) (lf 3482023)) (node (lf 125906229469349) (lf 132506252353681) (lf 2023669) (lf 123156577386536))) (node (node (lf 112710479126669) (lf 12148170899) (lf 16846151899) (lf 3162371)) (node (lf 30238650343447) (lf 103916399665309) (lf 123710025097375) (lf 3211583)) (node (lf 8117414157133615939724) (lf 7315628109) (lf 68727060930661) (lf 3441021)) (node (lf 127005875314855) (lf 981902380739747986) (lf 16980582645) (lf 126456051843126)))) (node (node (node (node (lf 2483200005) (lf 125358687682646) (lf 2483200005) (lf 2483200005)) (lf 12483674284) (lf 47834326425623) (lf 17249018101)) (node (lf 82814444134824463330082835) (lf 34638307680279) (lf 105180088500219139439820828) (lf 3277079)) (node (lf 100615985488007) (lf 105015844126878) (lf 8302034753247350751392) (lf 3408215)) (node (lf 18144022470681) (lf 100949364644900102929432590) (lf 7584210991) (lf 136349643374616))) (node (node (node (lf 4765048839) (lf 136355548954736) (lf 4765048839) (lf 4765048839)) (lf 7449468967) (lf 9076770979996205891734) (lf 1711436586065559612)) (node (lf 46731190542357) (lf 16711606425) (lf 139103053717661) (lf 3178789)) (node (lf 1269787) (lf 5839052807) (lf 61029808365607) (lf 3539297)) (node (lf 123705863938193) (lf 6510223437) (lf 141303419363537) (lf 1294366))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 1117015867454554264) (lf 9445872510601273245884)) (node (lf 99516339626117) (lf 16845889723) (lf 6510338079) (lf 3375413)) (node (lf 33537319477269) (lf 181425459019852) (lf 843817) (lf 3252619)) (node (lf 125906229436549) (lf 1728595) (lf 2007219) (lf 136350717116456))) (node (node (lf 96217938927759) (lf 837769598330101906) (lf 9224371956933029675162) (lf 3252619)) (node (lf 47832447000599) (lf 139100905971885) (lf 1008928926708908190) (lf 3408201)) (node (lf 34636831121431) (lf 14027432077) (lf 13429734148748914294828) (lf 3383707)) (node (lf 127005875298439) (lf 1531270608053633044) (lf 16980549861) (lf 1736788))))) (node (node (node (node (node (lf 155655) (lf 1966192) (lf 155655) (lf 155655)) (lf 10920688686960707141640) (lf 117112149942421) (lf 16443416757)) (node (lf 88520417992845) (lf 1387141674136125460) (lf 68725718605909) (lf 3416479)) (node (lf 84023517438318590189256710) (lf 1135011022429913244) (lf 12986944728738600452128) (lf 3244363)) (node (lf 105014166282395) (lf 15906480269) (lf 139104396091565) (lf 85771570872336))) (node (node (node (lf 11074117765) (lf 125359358771296) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 1540282755446259734) (lf 8389615707)) (node (lf 12013723795) (lf 12282388647) (lf 139103053766869) (lf 3490073)) (node (lf 1253401) (lf 55531042086981) (lf 194620404039779) (lf 3440987)) (node (lf 53328528744465) (lf 14966972615) (lf 132507192058031) (lf 100066027552796))) (node (node (lf 11208351879) (lf 12819226791) (lf 119311441764505) (lf 141304224768221)) (node (lf 46732801187861) (lf 100067639099544) (lf 9298154428528259072156) (lf 3211559)) (node (lf 102815008792731) (lf 127008023044231) (lf 1108016365720846502) (lf 3309933)) (node (lf 29139809902597) (lf 62128917192721) (lf 1085498367919390896) (lf 131951999451166))) (node (node (lf 92918464454789) (lf 3691421747) (lf 8255135771) (lf 1720442135247568958)) (node (lf 7822230220957885309074) (lf 33539064504349) (lf 6376054815) (lf 3359031)) (node (lf 88521223397525) (lf 1679437) (lf 8120999977) (lf 3506553)) (node (lf 30239724216359) (lf 5839151123) (lf 2056419) (lf 131953475846196)))) (node (node (node (node (lf 1204359) (lf 123159530176596) (lf 1204359) (lf 1204359)) (lf 11342749833) (lf 8117540287063797563540) (lf 16577781975)) (node (lf 7674638256168252850316) (lf 12148170917) (lf 53332555767837) (lf 3358983)) (node (lf 87421443301511) (lf 4228341815) (lf 1585320401323032608) (lf 3359055)) (node (lf 7010483411371519295630) (lf 6376005711) (lf 139104127393965) (lf 116557896908816))) (node (node (node (lf 13221798021) (lf 126459138850916) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 119311441649815) (lf 16980599003)) (node (lf 1220629) (lf 105015642742935) (lf 139103322218709) (lf 3375389)) (node (lf 1261025489527685128) (lf 125908377182341) (lf 130307497435301) (lf 3211615)) (node (lf 88521357631633) (lf 16040714383) (lf 1974385) (lf 125354795368476))) (node (node (lf 13356032135) (lf 16040583343) (lf 136904298930389) (lf 141304224522429)) (node (lf 117108257235091) (lf 4228358203) (lf 6510338139) (lf 3408169)) (node (lf 120409073901723) (lf 4765294601) (lf 9076870067985174806694) (lf 3244399)) (node (lf 10773348923201055662084) (lf 132506252353741) (lf 1007667) (lf 1376296))) (node (node (lf 86321394720901) (lf 3691405331) (lf 16846135515) (lf 141303956250849)) (node (lf 30238247673875) (lf 68723570810909) (lf 123710025195679) (lf 3522871)) (node (lf 6936696433977169445004) (lf 6241755205) (lf 925737) (lf 3375485)) (node (lf 56628540137479) (lf 14698602707) (lf 1859763) (lf 117659958689846)))) (node (node (node (node (lf 1409359877) (lf 136353669906516) (lf 1409359877) (lf 1409359877)) (lf 1433773) (lf 9003002018649834291348) (lf 3080313)) (node (lf 1812111379) (lf 12148056213) (lf 68725718556749) (lf 3178773)) (node (lf 100615985488019) (lf 105015911309471) (lf 123709890961569) (lf 3490133)) (node (lf 8191210140627843072142) (lf 5302181903) (lf 1957999) (lf 1245208))) (node (node (node (lf 2617319431) (lf 131956831289446) (lf 2617319431) (lf 2617319431)) (lf 8707709976289488437388) (lf 9076798002144061571270) (lf 2072701)) (node (lf 29139004465171) (lf 16711606453) (lf 139103322218653) (lf 3490079)) (node (lf 10805780629) (lf 1630279) (lf 1099004218327990436) (lf 3440993)) (node (lf 123705863954577) (lf 7583965263) (lf 141303419363565) (lf 138548935098396))) (node (node (lf 1140924421) (lf 97318524493969) (lf 1008925627905638552) (lf 9445872513900345000124)) (node (lf 86321931657349) (lf 16845873339) (lf 53332690001951) (lf 3260715)) (node (lf 18143888236565) (lf 5436383241) (lf 7584145449) (lf 3359091)) (node (lf 125905424130181) (lf 1080987069898670284) (lf 2056437) (lf 125355600674856))) (node (node (lf 95118293049477) (lf 12550856883) (lf 14967070875) (lf 3187075)) (node (lf 47830836387863) (lf 139100906021045) (lf 122610245099679) (lf 3326271)) (node (lf 8117414155484147122316) (lf 14027432133) (lf 68727060930637) (lf 3506557)) (node (lf 127004935774343) (lf 1744981) (lf 16712114405) (lf 131953610063926)))) (node (node (node (node (lf 4630683653) (lf 126458199326806) (lf 4630683653) (lf 4630683653)) (lf 4094009381) (lf 52232641372183) (lf 17249018073)) (node (lf 10134659219) (lf 1396149973036711974) (lf 105181121517887267174711324) (lf 3375385)) (node (lf 118208171532423) (lf 1613893) (lf 9445746397716005191840) (lf 3424599)) (node (lf 53328528793629) (lf 14027448519) (lf 7449927759) (lf 138548666662936))) (node (node (node (lf 79187223900077411688054791) (lf 138554572243056) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 4228243471) (lf 9076798002144061472918) (lf 14020088513050138345532)) (node (lf 29138736029701) (lf 12148088985) (lf 139103053652125) (lf 3195173)) (node (lf 10404224882845128286226) (lf 56630687883271) (lf 61029808136231) (lf 3228003)) (node (lf 123705863905425) (lf 5436448785) (lf 132507191877809) (lf 116558836432926))) (node (node (lf 1677860873) (lf 132503030833321) (lf 1794139) (lf 210014909087838)) (node (lf 117108525670533) (lf 12550824091) (lf 6376087639) (lf 3391797)) (node (lf 51129505521685) (lf 1695949) (lf 8121098341) (lf 3375481)) (node (lf 810742502202318980) (lf 5839167571) (lf 2056439) (lf 138549740404776))) (node (node (lf 113810124972175) (lf 1482805) (lf 1810525) (lf 3260675)) (node (lf 47832446984211) (lf 139100905971869) (lf 1004422578034032798) (lf 3457353)) (node (lf 52229017165847) (lf 14832738501) (lf 139104396091621) (lf 3408255)) (node (lf 819750800968704134) (lf 12544200348022960848916) (lf 16980549845) (lf 1753174))))) (node (node (node (node (node (lf 141838207991812) (lf 2031736) (lf 141838207991812) (lf 141838207991812)) (lf 11342766245) (lf 121510599237829) (lf 16712130791)) (node (lf 114910844559503) (lf 1387137825643986964) (lf 68725718605853) (lf 3449251)) (node (lf 84023517546408279781031942) (lf 1135011022429847708) (lf 1585320401457348640) (lf 3260747)) (node (lf 122606352326807) (lf 8707854109071898083468) (lf 132507057627309) (lf 86871082516496))) (node (node (node (lf 13221601413) (lf 126458870415456) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 12617996332616565440534) (lf 8389615675)) (node (lf 12013756563) (lf 12282388631) (lf 121510733455517) (lf 3522841)) (node (lf 18143619751945) (lf 125908377247941) (lf 15504023779) (lf 3490139)) (node (lf 10625473221738958618640) (lf 16040714439) (lf 132507191861423) (lf 1277980))) (node (node (lf 13355835527) (lf 11745419407) (lf 136904298930391) (lf 139105067180253)) (node (lf 46732801122309) (lf 136351657132200) (lf 9298167940976408625308) (lf 3227943)) (node (lf 120407194837147) (lf 117661570228358) (lf 1071983720075411622) (lf 3342701)) (node (lf 55528894308389) (lf 132506252353743) (lf 1153054011731607728) (lf 136350046027806))) (node (node (lf 92919001325701) (lf 3959857203) (lf 104576584825608357357961242) (lf 141304224751857)) (node (lf 7822230218758660702340) (lf 68723570860085) (lf 6375989279) (lf 3408183)) (node (lf 103914654638235) (lf 5436448837) (lf 827433) (lf 3539321)) (node (lf 30239321546759) (lf 14430150867) (lf 2056403) (lf 138550545711156)))) (node (node (node (node (lf 9798992004) (lf 125358553464916) (lf 9798992004) (lf 9798992004)) (lf 792726454291169416) (lf 9003002018649834406036) (lf 16577781943)) (node (lf 7674638256168252850312) (lf 12148170901) (lf 68725987057741) (lf 3383707)) (node (lf 118208171548823) (lf 4228309039) (lf 123710025212121) (lf 3375445)) (node (lf 8191075032088930599054) (lf 7449747535) (lf 1080994217999302828) (lf 125353990062096))) (node (node (node (lf 7231862348606289805445) (lf 131956697071716) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992653) (lf 122609976631495) (lf 16980598971)) (node (lf 15944596496403) (lf 9076653868811560468630) (lf 123709890928797) (lf 3440925)) (node (lf 1261025489527668744) (lf 125358554316997) (lf 1099008066820260036) (lf 3318163)) (node (lf 123705863954589) (lf 8781650092566125265038) (lf 7584211053) (lf 126454307012636))) (node (node (lf 1122313) (lf 16040452239) (lf 123709622493337) (lf 139104127525053)) (node (lf 99516339626131) (lf 8254890043) (lf 53332690034719) (lf 3162411)) (node (lf 837756402579759250) (lf 663623) (lf 843877) (lf 3285391)) (node (lf 95119098552453) (lf 123709085556881) (lf 679987) (lf 116559507521576))) (node (node (lf 112709673787525) (lf 12282405043) (lf 14832853147) (lf 141304157569248)) (node (lf 47830433718291) (lf 11658617006051033448476) (lf 123710025162959) (lf 3178813)) (node (lf 8117288054694580748428) (lf 7315497029) (lf 991273) (lf 3391869)) (node (lf 10847144907794660253702) (lf 14430134419) (lf 1728691) (lf 123157516910646)))) (node (node (node (node (lf 2483101701) (lf 138552693194836) (lf 2483101701) (lf 2483101701)) (lf 1532077) (lf 1761367) (lf 17249018103)) (node (lf 1812127763) (lf 9002857884217955877012) (lf 68725718556701) (lf 3227925)) (node (lf 118208171532435) (lf 105015642808479) (lf 123709622460577) (lf 3539285)) (node (lf 8191210140077751713934) (lf 7449862223) (lf 7584211047) (lf 125354526933016))) (node (node (node (lf 4764803079) (lf 136354877866086) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 8191327264458147414166) (lf 1711436586065690716)) (node (lf 46732801122323) (lf 12282306713) (lf 139103053717709) (lf 3211553)) (node (lf 10268876937) (lf 5839118407) (lf 1099008066820014244) (lf 3490145)) (node (lf 88521223381137) (lf 62128917192783) (lf 132507192107217) (lf 92369580261406))) (node (node (lf 22541666164741) (lf 132503030849705) (lf 1117012018962530456) (lf 9445872513899808129212)) (node (lf 117108525703317) (lf 12819325107) (lf 6510338127) (lf 3309867)) (node (lf 51129505521691) (lf 663561) (lf 991335) (lf 3391859)) (node (lf 125906229502117) (lf 1008921229322190992) (lf 2007267) (lf 126455112319016))) (node (node (lf 918828891648401540) (lf 12282388627) (lf 14698569883) (lf 3195139)) (node (lf 30238247673863) (lf 139100906021021) (lf 122609976598687) (lf 3350935)) (node (lf 8117414157133615890572) (lf 14832771277) (lf 68727060930605) (lf 3539325)) (node (lf 127005875364007) (lf 1531274456545771588) (lf 16712114389) (lf 136351656640566)))) (node (node (node (node (lf 4630814725) (lf 131955757547606) (lf 4630814725) (lf 4630814725)) (lf 7315234853) (lf 1540282755446358086) (lf 1153058410315284696)) (node (lf 10403094675) (lf 1396149973036711958) (lf 123709890978005) (lf 3408153)) (node (lf 118209782210711) (lf 5704884293) (lf 9445746397716005126304) (lf 3490135)) (node (lf 18144022437905) (lf 14966989007) (lf 7449927727) (lf 86871887822876))) (node (node (node (lf 10134560903) (lf 138555109113976) (lf 10134560903) (lf 10134560903)) (lf 7449600047) (lf 9076798001593970114710) (lf 14020088513050138345532)) (node (lf 46730922074117) (lf 16711590057) (lf 9298167940976811344076) (lf 3227941)) (node (lf 10404369013426501156891) (lf 127008023109831) (lf 127008828350631) (lf 3309923)) (node (lf 725166411895472272) (lf 62128917192781) (lf 132507057660081) (lf 117658348077086))) (node (node (lf 2751668233) (lf 132503030833297) (lf 6241869851) (lf 210014909087806)) (node (lf 117110136348821) (lf 16845856923) (lf 52232909938719) (lf 3424565)) (node (lf 51131384602653) (lf 1794253) (lf 925797) (lf 3408249)) (node (lf 1026915284316102788) (lf 6107603027) (lf 2023651) (lf 1474612))) (node (node (lf 927837190414786694) (lf 33538661834773) (lf 53332555817045) (lf 3293443)) (node (lf 30238650327047) (lf 139100905906333) (lf 1843297) (lf 3490121)) (node (lf 86441664369572614550798358) (lf 15906480325) (lf 132507057823949) (lf 3441023)) (node (lf 1384489) (lf 1531274456545656852) (lf 16980549813) (lf 1835104))))) (node (node (node (node (node (lf 1106053) (lf 2064508) (lf 1106053) (lf 1106053)) (lf 11879653543) (lf 119311307415701) (lf 16712130775)) (node (lf 6493974569610265067656) (lf 1387141674136010772) (lf 53332555767885) (lf 3514795)) (node (lf 87421443301523) (lf 1135011022027194524) (lf 12986944728738600452128) (lf 3293515)) (node (lf 122606218076311) (lf 1695823) (lf 139104127590605) (lf 92368640737296))) (node (node (node (lf 11074183301) (lf 131956428636256) (lf 11074183301) (lf 11074183301)) (lf 12684992677) (lf 119311441748167) (lf 1007707)) (node (lf 14161240211) (lf 12819292327) (lf 139103053766813) (lf 3277083)) (node (lf 1261025489527685140) (lf 117111747289221) (lf 1876069) (lf 3178845)) (node (lf 10625756950164884652048) (lf 13893165199) (lf 131407143362735) (lf 116558702215196))) (node (node (lf 11208417415) (lf 16040452263) (lf 123709622509721) (lf 139105067180221)) (node (lf 83417800140907063963435012) (lf 136351657132184) (lf 1826911) (lf 3309863)) (node (lf 120407060603027) (lf 126457663250566) (lf 1108012517094375590) (lf 3162479)) (node (lf 55528894341157) (lf 123709085573265) (lf 1153054011597390000) (lf 138549069316126))) (node (node (lf 92919001391241) (lf 3557187603) (lf 14967087323) (lf 141304224751841)) (node (lf 1237015) (lf 33538661785629) (lf 105784551419033653416149022) (lf 3424567)) (node (lf 121506840682651) (lf 6241787981) (lf 991345) (lf 3187075)) (node (lf 56628540153895) (lf 14698586323) (lf 2056371) (lf 1490998)))) (node (node (node (node (lf 1089541) (lf 126458065109076) (lf 1089541) (lf 1089541)) (lf 483373) (lf 9002984002601856041108) (lf 16577650871)) (node (lf 7674638256168252833928) (lf 12685058213) (lf 53332555702301) (lf 3178765)) (node (lf 118207768879239) (lf 4228309023) (lf 123710025179297) (lf 3391829)) (node (lf 8191210140627843104918) (lf 6375989319) (lf 1135039063399170220) (lf 136349106503696))) (node (node (node (lf 1105927) (lf 136354743648356) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 118211661586583) (lf 16846119099)) (node (lf 29138736029715) (lf 12282405033) (lf 139103322218701) (lf 3490077)) (node (lf 10268893333) (lf 116561924366468) (lf 1099008066820260004) (lf 3375457)) (node (lf 88521357598865) (lf 1712209) (lf 62129856946257) (lf 131951865233436))) (node (node (lf 22541666164743) (lf 8781505959783715618958) (lf 136903762026649) (lf 9445872513900345131228)) (node (lf 117108525670547) (lf 8254873627) (lf 53332690001999) (lf 3195179)) (node (lf 981886983818403986) (lf 5436399625) (lf 6913040425) (lf 3342703)) (node (lf 125905692598437) (lf 132505178579089) (lf 1666398938913718322) (lf 117659019165736))) (node (node (lf 95118293082253) (lf 12550840499) (lf 14967070931) (lf 141303889133792)) (node (lf 17044108140551) (lf 11658900734477227884572) (lf 123710025162911) (lf 3277117)) (node (lf 8117414157133615939732) (lf 5167947789) (lf 1941613) (lf 3416479)) (node (lf 127005338443943) (lf 14698569875) (lf 9224480056518695862450) (lf 125356540198966)))) (node (node (node (node (lf 4630585349) (lf 123159664394326) (lf 4630585349) (lf 4630585349)) (lf 1532079) (lf 52232641470487) (lf 16712130777)) (node (lf 3422740499) (lf 1499191) (lf 68725718491165) (lf 3211543)) (node (lf 118209782145171) (lf 105015844192430) (lf 9445746397716005191888) (lf 3359063)) (node (lf 1318945) (lf 7449731087) (lf 7584211023) (lf 126454038577176))) (node (node (node (lf 2617434119) (lf 138553901154406) (lf 2617434119) (lf 2617434119)) (lf 4228243495) (lf 9076798002144061571222) (lf 1711436586065690684)) (node (lf 29139004497941) (lf 16711606441) (lf 121510330736797) (lf 3293473)) (node (lf 7969714099905612644488) (lf 6912925767) (lf 1892455) (lf 3514795)) (node (lf 123705863938201) (lf 53331750412305) (lf 132507192107185) (lf 100066161770526))) (node (node (lf 1677795333) (lf 132503030849681) (lf 1117015867454570648) (lf 9335178535360133824700)) (node (lf 117108257235077) (lf 12819325083) (lf 53332689936415) (lf 3326251)) (node (lf 33537051025429) (lf 1477224662940811272) (lf 8121016361) (lf 3506547)) (node (lf 125905692565637) (lf 1080978823360118928) (lf 2007251) (lf 131952670539816))) (node (node (lf 87420906365063) (lf 12550824083) (lf 16846119067) (lf 3227907)) (node (lf 47830433718279) (lf 103915996946589) (lf 1008928926708973774) (lf 3375433)) (node (lf 1302559) (lf 15906513101) (lf 68726792429645) (lf 3359103)) (node (lf 127005338427527) (lf 1531274456545771540) (lf 16712114357) (lf 138550679928886)))) (node (node (node (node (lf 13221568645) (lf 136353804124246) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 1540282755446358038) (lf 2056315)) (node (lf 12013707411) (lf 1396146124410372118) (lf 139103322218715) (lf 3424537)) (node (lf 6715326495144419672198) (lf 6778691653) (lf 9445746396616225063072) (lf 3539287)) (node (lf 53328528793625) (lf 16040730831) (lf 13503521126143398363182) (lf 92369446043676))) (node (node (lf 11208302727) (lf 11879702695) (lf 123709622509781) (lf 1711436585126035516)) (node (lf 46732801155093) (lf 16711590041) (lf 9298167940976811344028) (lf 3309861)) (node (lf 10404369013426501148690) (lf 118211393151111) (lf 131407143297191) (lf 3342691)) (node (lf 1351717) (lf 7584096337) (lf 1153054011731837136) (lf 123155906297886))) (node (node (lf 92918464454791) (lf 132503030800529) (lf 6376087635) (lf 210014908956734)) (node (lf 117110136283269) (lf 9224227824150620029082) (lf 6376087583) (lf 3506485)) (node (lf 85837127663781805736280084) (lf 1794255) (lf 7584129065) (lf 3424633)) (node (lf 1026919682631049348) (lf 5704933395) (lf 2023635) (lf 125356405981236))) (node (node (lf 927837191354310790) (lf 11363464594523139899412) (lf 68725987057755) (lf 3326211)) (node (lf 47832447049751) (lf 851282596235411612) (lf 53332690051105) (lf 3162443)) (node (lf 88521357615255) (lf 13758931085) (lf 132507057823917) (lf 3506559)) (node (lf 22542605918217) (lf 121510599237843) (lf 16443547861) (lf 1867876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fe34f87610e65 0xc3c420c6210cbd 0x21161ed841e9087 0x211e31a85c907e9) (w 0x108a424c5c90cbd 0x212e34d868d0e2e 0x213e269884d8256 0x195632c85d30ca9)) (q (w 0x196613180bf0505 0x1b8a428c7790e2d 0xa7434d88538ef2 0x215605f8263024e) (w 0x1db242bc4d91085 0x216e39888598ede 0x21761bf837b02e5 0x15602780550009))) (q (q (w 0x14c629885d50a69 0x84418681e30535 0x19e435c86d10396 0x1433886770ce6) (w 0x17842f585428a6b 0x218607c812690bf 0x10342bd80290661 0x17ec315864f0812)) (q (w 0x2740a6486387ce 0x214434d416382c6 0x197c2e5829c90cb 0x1a14343877d0dd2) (w 0xd82433c71b0e3a 0x21ae278886989d6 0x32436c5cd083d 0x10242068029019e)))) (q (q (q (w 0x104c2eb840a90df 0x193c2f2840c8817 0x98c14e44138bf6 0xfda439c0ff10e3) (w 0x182c1a3487587b6 0x1dda43bc435086e 0x197c3b588798ef2 0x42c006487b8c72)) (q (w 0x219c20f487d820e 0x21fe1ed80ff09c6 0x10d621a85df0875 0x1f2a21dc0b70505) (w 0x220e40288818582 0x204440a857b1019 0x221e33387fc910b 0xaec3e54889900e))) (q (q (w 0x1ddc3bc875a9117 0x1de4386488d8c26 0x1d84356488f8e2e 0x9fc0b088918dba) (w 0x224e3b4870084ff 0x1ddc44ac7790e5d 0x226644783f8912f 0x1d4e34687530b9d)) (q (w 0x187244dc5f10c39 0x1ddc32f489d8bea 0x1d8436e489f8d1a 0x228e39785089143) (w 0x1cc4452c76f0e1d 0x1f2c15a87e6914f 0x1c5a455c7931153 0x1cd244ac41d112a))))) (q (q (q (q (w 0xb3c09f47358e6e 0x220c3c942cf88c6 0x22b6310865a88c7 0x1ab4457c7610e21) (w 0xa121fdc16107f6 0x22c638986870dbe 0x196a459c4ef086d 0x22de20e88b58b92)) (q (w 0x142a45cc7670dd9 0x22ee38786830e62 0x197245ec88b0f25 0x1d7430948bf8c42) (w 0x117428348c18d06 0x6a40c5446188c2 0x230646086da8a0f 0xa12461c263050a))) (q (q (w 0x15ec32a48c584c6 0x232644a8508918f 0x842357c6870d5d 0x204a465c2e705c6) (w 0x1f72466c5f10bf6 0x1cb4383488b9116 0x233e10883590daa 0x22da468c0d10019)) (q (w 0x194a1c9c393072e 0x1b5a1cbc47b05c2 0x194a36bc2110d02 0x1422469c2fb0bfa) (w 0x6a409b48d589a2 0x23662ca866091af 0x236e25c85fb0819 0x129446ec4b706c1)))) (q (q (q (w 0x23863b786da91bf 0x1b7a471c5d70ca5 0xfe2472c7130e6e 0x22ec1fe48b19162) (w 0x239e39b87129177 0x1d72474c7610ebd 0xf6c30983f9114a 0x23b6277843491d7)) (q (w 0x197a477c6270cbd 0x18ac23c48f18b96 0x23d6257851691e7 0xfe247bc4a706c1) (w 0x1b5410848f98b9a 0x119c1bd83608dab 0x23f62ec864e91f7 0x51e1f7814708f1))) (q (q (w 0x3247fc849083d 0x582480c10f0212 0x22843b849038922 0xbac31c8283120b) (w 0x21ba483c0b70922 0x1884483490991be 0x24363b087709217 0x2342487c9050c71)) (q (w 0x124431c48d181be 0x16442e1866c9223 0x35c065800c9227 0x2456310863881af) (w 0x130248bc6210c6d 0x1034484832708d6 0x240413c85ef081e 0x1032480c12f0212)))))) (q (q (q (q (q (w 0x35c47dc40f11f6 0x85c23886309233 0x24762c885c29237 0x103c19583271225) (w 0xf9408a800d01be 0xf9448c84369227 0x9e432185ee9233 0x24640978109081a)) (q (w 0x188443d410987ca 0xe8c23984f690f7 0x17ba239c1930316 0x243c14044f78c5e) (w 0x247e31082eb0922 0x1c5c490c4d10839 0x173414149238d1a 0x249e15182c2924b))) (q (q (w 0x1d22494c1fd08c5 0x24ae2cf83591126 0x12c1a283e51211 0x24be3b0871a925b) (w 0x1d8437349318efa 0x197c14d86e78efa 0x24d63ac86769267 0x14b4299822b0b1d)) (q (w 0xbcc17c8218926f 0x1449a87029273 0x15bc31b493586b2 0x1a0c3b686389277) (w 0x216e42d8638927b 0xa0249fc32b126d 0x1db431b494184c6 0x251617086369287)))) (q (q (q (w 0x1be2491c9230e19 0x11e24a3c70f0ede 0x14ba253c145094e 0x18b42f749498b0e) (w 0x73c006821904ee 0x161c296852f0652 0x2536131829a9297 0x253e17a82fd0431)) (q (w 0xe1247bc4bb11ed 0x864006858b0052 0x5140a1809d06c2 0x23dc4a7817502e2) (w 0x343158146870b 0xe14038806b06c2 0x9c119438591ee 0x18b404e8219001a))) (q (q (w 0x21432b817502e2 0xe141e9837706f2 0x91403e807f129e 0xb5c18b408591ee) (w 0x19fa04ec193031a 0x9c405443798d02 0x19fe1138218870b 0x1402340c2730bdd)) (q (w 0x215c26c877f0e6a 0x254e39b871c92a3 0xa2c49349558dd2 0x255e0508120924f) (w 0x18d24acc4750bdd 0x18ac2f7495b8c42 0x122c06183f692bb 0xd842c5821892bf))))) (q (q (q (q (w 0x1954329862b0c5a 0x18724b0c8f7129e 0xc3c499496388a6 0x118a499c62109b2) (w 0x14124b2c6110aca 0xc7c3ff4895912a 0x25a6453850492cf 0x25324b5c5f30c39)) (q (w 0x25b63b5868d0dc6 0xd824b7c3bf0a15 0x17142e0839b0b0a 0x216e42d85048b0b) (w 0x8962e282250b7d 0x25c62fa84410c39 0x7ea4b9c9550845 0x20724bac23f040e))) (q (q (w 0x25e63e789778ad6 0x255414f497b8b8a 0x3e4131842312fb 0x200a4c0c4d112ff) (w 0x260e1a2839b0b8a 0x260c4c2c56b0f95 0x260e02581fb047e 0x65c0cf84730f71)) (q (w 0x3cc427498789fa 0x107442886aa909f 0x2dc24882eb02be 0x50c2f787a507b2) (w 0x1ee40ca813905ba 0x89410c8987109e 0xd141d3839b0746 0x1f2c3ee880300ba)))) (q (q (q (w 0x1a0c4a146ab8666 0x261435549438ade 0xa9c15482a30566 0x12c268898303ea) (w 0x14fc30287fb0a7a 0x1bf639b86fc8d57 0x26263f3897f0fb9 0x7c415e898b89a2)) (q (w 0x78419987fb0d56 0x1a9634486a48d57 0x181435589710ff1 0x1aac2fa87f88d57) (w 0x157c40846ab8f26 0x263e1e18508931b 0xfd24c8c31f07f9 0x2e43d04993863e))) (q (q (w 0x265615e87dc8f43 0xff44cbc8af0ee1 0x14cc2b7831b0c6a 0x1c444c849998a5e) (w 0x266e24487710d0a 0x15bc2b885c11005 0x26643ff899b0c6a 0x122429e853f0c42)) (q (w 0x17241fb499b817e 0x1a1c3b887130c72 0x267636e86df0d0a 0x81415e899b0fb9) (w 0x26443f7499b840e 0x26863688210933f 0x268e00286770cf2 0x25b414f830d01ea))))))) (q (q (q (q (q (q (w 0xba4172801d133e 0x17341ef8283050a 0x1b7438883fd07ee 0x1dc434686850dc6) (w 0x264236ec0bf0ed6 0x124b6c489017e 0x268a4cfc6790cee 0xc3407580f50392)) (q (w 0x1b7c14d829f050a 0x1c4c34686870dc6 0x98c3ff896d0e1a 0x18e417282e9017e) (w 0x12240f081f10dba 0x17cc0f887e70c42 0x1b7615e87dd1336 0xfda4b6c5f31331))) (q (q (w 0x1dc42e686850e22 0x266e4ce86390506 0xd5a4d2c5f30a59 0xfda4a3c3fd128e) (w 0x1fec491c3db1246 0x1e4c05f83330912 0x7d416149a78d56 0xd8431782189353)) (q (w 0x17142e083770afe 0xd841c0852c9357 0xac013802302e6 0x8640ed82dd0c5e) (w 0x1e942f789ab0442 0x26a42f981fb0546 0x17cc30e8999084e 0x14f429f804b0c0a)))) (q (q (q (w 0x15943ff49a9867a 0xb8413d89a91357 0x1224310899b05d6 0x1aac3c986dd017e) (w 0x17341fb49a7934e 0x1b6c38789a9850a 0x26be2b58802935b 0x1aac36e87cb134e)) (q (w 0x11dc05449a78f26 0x7642f7800d0c62 0xb0c10b828b0526 0x26c62f9863303f6) (w 0x16424d9c2b30fb9 0x26d62e085c506ee 0x26de3e9856b1059 0x26dc109823f1369))) (q (q (w 0x26e63ef82b303f6 0x26e44ddc5650f95 0x85431849b98c66 0xcbc2f781db06ba) (w 0x26c401582a30566 0x18d42b7852f0a5a 0xfcc3b686330c42 0xebc2e249bd8912)) (q (w 0xc6c1be83570b1e 0x84c11f852f0a66 0x12c19981fb1362 0x50c0c749b18c66) (w 0x1744d989b0937f 0x10ac4de86830df2 0xfcc30e8453084e 0x1b744d389b909fa))))) (q (q (q (q (w 0x14fc29e86ab0f26 0x1b743e586050096 0x26e42f987930d56 0x1aac36e853f0096) (w 0xcba355c9a70f26 0x170c01586dd86e6 0xfac27b49a78a5e 0x8644d9c3611363)) (q (w 0x76a4dcc57f0afa 0x1b5c3a749bd8056 0xdb61b686349383 0x269e2f989a71349) (w 0x1baa4e1c0ab07f9 0x7bc10c46eb8d12 0x271e184865c938b 0x1b824e4c0bf1189))) (q (q (w 0x14a44e446898d12 0x1a1c3b886df0c6a 0xff438887130d0a 0x18843ee80bf0912) (w 0x14a63c987e712ce 0x1ffc29481f11375 0x80c12889a68a53 0x7d4151805d1372)) (q (w 0x1b2c33682c30f96 0x6fc10289ad0d06 0x78430280bf12da 0x18641f986210c66) (w 0x14fc27e85290fba 0xcf435587930a7a 0x15bc31a42038912 0x14a615981fa84a3)))) (q (q (q (w 0xd742f78631042e 0x3419783ed04e2 0x12c4d2852f0056 0x8fc04446cb8be6) (w 0xacc0fd8789048a 0xebc1e0801f004a 0xc6c1be8357065e 0x7f41f9804b0666)) (q (w 0x1db434186f900ba 0x1884244856f0c6a 0x1ee408a81948dc3 0x18c423b87e710ae) (w 0x85c12282431236 0x17bc159863303f6 0x76400683ed04e2 0x1be62f986050a66))) (q (q (w 0x1ddc37c86e10f95 0xaf431a876b0d1a 0x1e4c29e804b0ade 0x1b8610186210912) (w 0x1b8429781d10d95 0xfcc29e86050406 0x14ca365c5f30c66 0x267414146e18636)) (q (w 0x18d2388c5cb0df3 0x26ea389c3f70b92 0x20b23bbc7ff057a 0xd624b6c56b0aca) (w 0x1ddc101499d8e06 0x26ec3ff42038d96 0xbdc17882188d97 0xfd42e4863885ef)))))) (q (q (q (q (q (w 0x1c3e341870f0eda 0x8640fd862d0d01 0x1714112823f040e 0x269e0a28478844b) (w 0x26b636d876f0d39 0x1954147822703b5 0x2694015832f06f6 0x249e10289269373)) (q (w 0x1b2a4ddc55d0fad 0x26e610283f31372 0x17ba4e5c2050d95 0x161c1b0862b124e) (w 0x109c2f889b91396 0xcf429e86050c3a 0x25b43eb49278be2 0x272e4b687ca9373))) (q (q (w 0x8144e6c9af0f95 0x1ffa493c9270cca 0x2fc14249cf8aba 0x3c4187885493a3) (w 0x63c041802c90ab 0xb5400680e3032a 0x18ac0a585ef04ee 0xcb41b082190f72)) (q (w 0xf542c1857b10aa 0x8942e081a106ee 0x109c10382090f4a 0x18744b084290856) (w 0x13f440187e70cca 0x249c2f883f30096 0x1e4c19e81f103de 0x1f74302853f0a7a)))) (q (q (q (w 0x1b843ff4083857a 0xefc2ae8357040f 0x216042809c865b 0x6840cf87a50f72) (w 0x1bea1eac4fd032e 0x4b419686a10ea2 0x2160d58084865b 0x9e2350c0bf0f41)) (q (w 0xb6c10c40a5814a 0x19042c484790bde 0x252c29783610c92 0xc6c45d46e1939e) (w 0x1e94071848b005a 0x16c3c4806d010a 0x2fc42a832d0f72 0x1f9c3ee83bf06c2))) (q (q (w 0x341f984fd0666 0x10bc02585ab07aa 0x12c37083ed07d6 0x7bc0f8833d0a7a) (w 0x1b60cf8854805b 0x13cc3f387dd0f72 0xb44e7894906c2 0xcf429e8209057a)) (q (w 0x18140f889270be2 0x22ea016c7930106 0x1e94245855d040e 0xf544b086a1077e) (w 0x187415e84290856 0x7bc04185ab005a 0x14f4025860503e2 0x249c2f88793067a))))) (q (q (q (q (w 0x1e1a041c985005b 0x14ba042c05d00b6 0x3c415040e38b12 0x16141118654840f) (w 0x162c025822506ea 0xd8410c89491372 0xa8c2f7862b0c5a 0x181443b85f10c36)) (q (w 0xcf429e853f0096 0x25244b6432d83ea 0x187433287d706c2 0x17c41eac3eb084e) (w 0x1904297896c885f 0x199415187d70bde 0xcb22c2c5f10c3a 0x10bc2c284290856))) (q (q (w 0xcb619e853d0c0a 0x259c3d280b9128d 0x161602e87ca885f 0x6843d2442f885e) (w 0x11ec47b842e8b17 0x17bc16182890ca6 0x16042bd83610c56 0x200c11285c1075e)) (q (w 0x14fc30283330c36 0x7ec11f85f1067a 0xb4041832d0096 0xcb629e8793124e) (w 0xcb430e86651005 0xf5404185f10c0a 0x17c4493802d0106 0xb619e853d0c0a)))) (q (q (q (w 0x12041c8a50d39 0x81a196c6730ce2 0xb44034207861e 0x122c491402d8406) (w 0xf5624583f68407 0x1082217c8510db1 0xf6c07c886110ca 0x19ce1ed89208ce3)) (q (w 0x1412370c48b0a09 0x25f421046fb8342 0x1e862af883a8ea3 0x122443bc0bf1245) (w 0x251e0738422924f 0x252e1fb8083024d 0x167c17688b90e8d 0xb2c11e838d0b5e))) (q (q (w 0x18d4420865b043e 0x1dac3be85010c72 0x1c6c34686850e5e 0x248c49080b90e2e) (w 0x14dc199862109a2 0xccc49383db0912 0x1e4c01688070ff6 0x1a0c3b689148e8f)) (q (w 0x22e618d83f48edb 0x1a3439785b10a01 0xa7c2e5865b0e2e 0x1a1c37481e101f2) (w 0x1df426887e70e3a 0xf6c490871b0d0a 0x255c0b745b18666 0x4ac0558197130e)))))))) (q (q (q (q (q (q (q (w 0x19dc12280550252 0xaf433c81fb0f96 0x1e941ac82fb0e06 0x11ec245848708fa) (w 0x9ac32d85970b62 0x219c14f83090b96 0x7843f3898901f2 0x199440187930096)) (q (w 0x1c5c346869b09a2 0x1ba438d86850efa 0xf6c490871d0d0e 0xccc3a3802d0ff6) (w 0x71429987fe8b63 0x67c4274687837e 0x1bc433b831100aa 0x1c0438187690cf2))) (q (q (w 0x197c2cb859906b2 0x172c13382650cb6 0xfe418d868713a2 0x11f415987dd017e) (w 0x1b64268853d090e 0x1df438b868d0e1a 0xf6c490871b0d0a 0x7c43e582970666)) (q (w 0xacc43b87dc80ab 0x1fec40185b100aa 0x1e4c01685f10666 0xd8202ac7470cca) (w 0x134444a45b1828a 0x17c402a89628d0f 0x18141f9802d0e8e 0x11044c1402d89fa)))) (q (q (q (w 0xcf44bd40558ff2 0x10544c147018736 0x7bc0fa80548e07 0x181430e802d0a7e) (w 0x8bc17f40558be2 0x194c327894f05a2 0x1ee40ca85ef07fe 0x261c112884f0bca)) (q (w 0xd141d3839b0746 0x1fe43e5880300ba 0xaa415382a3130a 0x12c19981fb0566) (w 0xb43c9853d0a7e 0x1542f886050c3a 0xe6c1a24055882a 0x262a1ffc5c5044b))) (q (q (w 0x1540f882bd0666 0x1fe202ac79303c2 0x11043fd471d805a 0x181430e80550e3a) (w 0x98c14f40558be2 0x21de2b587cc8e8f 0x103244ac4d10ff5 0xd82491c0ab08f6)) (q (w 0x10341bd89278946 0x12d44934957881e 0x340148409096b 0xf9421b89570136) (w 0x12c302833d0882 0x225626388950be2 0x154493c6651399 0x232c141495783e2))))) (q (q (q (q (w 0x1433b86790da2 0x3ac07a830d00ae 0x1a7c14f829b025a 0x1a0c34286e30db6) (w 0x1cbc39887330d1a 0x98c05b83bf0a12 0x1e943f387dd1006 0x225433281e10b16)) (q (w 0x21bc1f287fa8cef 0x17c402586770972 0x22540f083331312 0x1e4c02a89570e3a) (w 0x1f744c087fa8cef 0x19dc22086798fce 0x1e4c0f0833312ae 0x19944d746778e3a))) (q (q (w 0xaf43e5405580aa 0x15633b80550d07 0x12c1a2835f0c62 0x1a3619585328cef) (w 0x170c336870312f1 0xfa4006868d0b22 0xa2414786770bde 0x17dc29e853f0c0a)) (q (w 0x84c27e8055057a 0xd6c0fa823f042e 0xa2602583450736 0xc1233bc1650329) (w 0xcf422083e51212 0x17dc02a804b0512 0x244a144c2170426 0x1ccc08f850b075e)))) (q (q (q (w 0x1a7c2f7868504e2 0x162c1b0812b08d6 0x17423d837b01ce 0x23ec206840f086e) (w 0x25c422083e51212 0x14fc27e8605067a 0x17dc02a87930a7a 0x84c341804b11a2)) (q (w 0x1c02182c1f5047e 0xd1429f861b0e06 0x76448e46838096 0x1a3448e46858cda) (w 0xa2c138800d0cda 0x14ac2e189cc8d3f 0x340ee83e9081e 0x187434f82950d0a))) (q (q (w 0x14f429f86050d06 0x15415e88d10bee 0x7d411f821309fa 0xd141cd835b0512) (w 0x4aa144c04b060a 0xa24294430580ba 0x2042144c04b057a 0xa243fc45298ad6)) (q (w 0x2ec096402d805a 0x1a0e48487a48513 0x201a342c5f50096 0x1f9c1318685120e) (w 0x201a342c3e50882 0x1e4c19e86850c42 0xd12342c71d00aa 0x5040b7469f8096)))))) (q (q (q (q (q (w 0xccc34286788da3 0x19e6016879303c2 0x1a1614185cb0c71 0x17d434f84411259) (w 0x241c2e686868d3f 0x22a343c6210922 0x3403986db84ba 0x63418981410432)) (q (w 0xf041ec88c880e7 0x6ac0b3878910de 0x213c3dc8473032a 0xe8c15482a700ba) (w 0x1e9430d869f074e 0x12c27e83330d0e 0x1f2c38e85f50f26 0x1fec268867903e2))) (q (q (w 0x12c039898682cf 0x67c3dc858b032e 0x862039c1a30f12 0x340a1806b0db6) (w 0x1cc15581130322 0x1a7c1d3839b0746 0x68c2c587b90f12 0x19b40b38197033e)) (q (w 0x1543c9804b09fa 0x1ce33c81f50e3a 0x17bc34e861f1279 0x2dc24882eb025a) (w 0x1a0c02e858b0546 0xcf422083e50d3e 0x12c30287cb00e6 0x1c742fa87930a7a)))) (q (q (q (w 0x154403867903e2 0x59e2b287aa80e7 0x17ba155c9bb136d 0x2a233cc3e904ea) (w 0x1f72341c0cf0282 0x1f2a016c02d00e6 0x1a1e3f3807383e2 0x15401686ab100d)) (q (w 0x1564b88344805b 0x1f7231dc6210c75 0x1aae016869f857e 0x17ba101c0c30405) (w 0xae401646db87e2 0x1c064de852c8dc7 0x14ca381c5871292 0x9e400481db065e))) (q (q (w 0x1c0c1b0862b0bde 0x1c741f583608e3b 0x157440147038e06 0x424381896c8e3b) (w 0x7ec13d8213042e 0xb0430e86650096 0x263440647338892 0x1c0c39982aa909f)) (q (w 0x7ec10982170212 0xcf430e82c10cca 0x14f402586050892 0x1b8c355827b005a) (w 0xaae33285c48213 0x21fa381c4b90819 0xaac4d74733861e 0xe6c0fe81fb047e))))) (q (q (q (q (w 0x1844441804b068a 0x424371802d0a7e 0x21be0a2816e8213 0x21fe0a780a70bdd) (w 0x1e82084c109100d 0x7ec3ed8213136a 0x14fc02582c112ea 0x17cc41886e3005a)) (q (w 0x42430c81090be2 0xbac06186f88213 0x1e8613189328df3 0x53a44ac4490ff5) (w 0x1fec21b83eb07da 0x90c0c981950352 0xb040fd8217048a 0x1ee40a7c04b112a))) (q (q (w 0x181426384d10dc6 0x141c3d24895805a 0x17bc13080a50df2 0x1ee40a7842d1236) (w 0x7ec10b82450486 0x9ec319804b0582 0xe8c1a2442d8912 0x10b43de814f0a0f)) (q (w 0x27042cf414f8096 0xb941c6823d085b 0x196c420821f0b5e 0x1df431a86390a02) (w 0x1de43b0876b0e5e 0x188433987170e36 0xae40a745af8912 0x181429b88950b5e)))) (q (q (q (w 0x1864016853d0666 0x18c443f414f8212 0x19cc23b89588ce7 0x64c05281a90ce7) (w 0x85c1228243032a 0x12c16081fb0f72 0x24643fc46f984f6 0xe8c02583450892)) (q (w 0x1d8616081fa8e37 0x1814371871b0df1 0x1864319802d0a7a 0x18d20a7c14f0212) (w 0xcac3b5840b08f6 0x1ee438b887d0ef2 0x188419984d10846 0x15bc2c887fb01ce))) (q (q (w 0xd141ad839b0b86 0x4bc02589750c66 0xcf41f28900825f 0x19b41098217025e) (w 0x113c15c82c103f6 0x14fc29e804b0c0a 0x424319802d09fa 0x4be0a7861904f6)) (q (w 0x19cc0a286310db5 0x434083819104f2 0x85c12282430f72 0xae4160813103f6) (w 0x17ba083c27b0c66 0x16ba121c2dd05b6 0x4bc08342dd89a2 0xb429e804b0c0a))))))) (q (q (q (q (q (q (w 0x41e0a786190212 0x12c097c4310a0d 0x1f9a083c14f020e 0x41c08481e10f42) (w 0x15d41748636820f 0xb415c8106829f 0xd64449872a820f 0x14f616883008a0f)) (q (w 0x10722d7c2eb0f49 0x41c35546198b92 0xc0c10a8306820f 0xb402587608607) (w 0x19ce227889c860f 0x12c20a83ff0a51 0x26d442743ff8ce6 0x2024224861d0be6))) (q (q (w 0x1f34339863307fe 0xb743ee43ff8ce6 0x171422482bf12f2 0x14dc22483450736) (w 0x1c743ff42dd8666 0x26d44b688828a53 0x184416e861d0be6 0x7bc02583ff0c66)) (q (w 0x1b8c1838213047e 0x181429f802d020e 0xe9c2d8402d8212 0x41e4358193031e) (w 0x103a084c37d0a5d 0x12544cd42dd87ca 0x91403f430785d6 0xffe19e8452848b)))) (q (q (q (w 0x16c605c849510e9 0x196a355c0790119 0x12541fb46db8b2a 0x181429285468dc7) (w 0x1c5e27684328df3 0x1c6e1f584e90865 0x1cae422888f07ed 0x16a23b0c96707f1)) (q (w 0x167446747a1874a 0x14942a147bd8b36 0x21d44478420909f 0x210a43ac3db066e) (w 0x265c31e487f89c6 0x224e2b88636911f 0x93a44ac3330a95 0xccc2a348c980f2))) (q (q (w 0x24343af48cb83c2 0x21443ad475f8c72 0x23ee0a182de91a3 0x1942480c9311089) (w 0x240443f46518af6 0x151a480c0ff09c6 0x131c0c949098082 0xde61bc8004921b)) (q (w 0x244e292860b0a8d 0x17ba48cc0770119 0xf44047491b85a6 0x24b60118174923b) (w 0x1b8a498c4ab0819 0x14942a046e38186 0x1cae1ed872a9267 0x776011822903b9))))) (q (q (q (q (w 0x25c2021c0430489 0xb6c05242458c0e 0xb6e2fc8948814b 0x1a32071c5f901c5) (w 0x30c183468d8bfe 0x41e0d68106860f 0x24fa1c9c4e10725 0x19f4002493d8bfe)) (q (w 0x19d633a80048cfb 0xea002c67b0009 0x1a4404c403b8d16 0x19ee36682108133) (w 0x842345c6cf0421 0x1bfc1ac42118da6 0x1b3638283588d23 0xd62367c70706b1))) (q (q (w 0x1c2c1cc43598e12 0x1b4e39084648733 0x119237fc72508c9 0x1cec29144658e46) (w 0x1c1e39f85228e0b 0x173a291c73d0a45 0x1d5c2e747098eaa 0xee3bc803a8b9f)) (q (w 0x2621ccc7790731 0x1dbc36940998ede 0x1c263b787088da7 0x1aca351c7370d45) (w 0x1cdc37f46b38e6e 0x1b063b386c08dff 0x1a4233dc7670cf5 0x1da435d46918ece)))) (q (q (q (w 0x19d63b486748d77 0x1a52345c7690d15 0x1d6435e46958eb2 0x1b163ac86c48d7b) (w 0x12382c7590e09 0x1d3410840058e9a 0x1b363a686cc8423 0x1ada354c72d0d51)) (q (w 0x1cb433e46b78e5a 0x1b3e39686ce8cfb 0x1b22379c6f50de5 0xd7443146c98dea) (w 0x1c2e30685468deb 0x1bac14e472183e2 0x21fc392c7810e47 0x1cb607f8263061e))) (q (q (w 0x171c316825b05fd 0x17e42bd86550c9e 0x163411786528e6f 0x1cf61be85e50e77) (w 0x104c2fd840d0816 0xce44cf473f8956 0x1d3620f842307c6 0x1fba3aac5610f81)) (q (w 0x158440647578ac2 0x1cee39d864e8eb3 0x1f7a3b3c3c50a2d 0x158441847698ac2) (w 0x1de60f885428edf 0x1f7e1ef83dd1269 0x20c624580b91175 0x218e096808307f9)))))) (q (q (q (q (q (w 0xa0a43fc48b0172 0x23e647088a511f2 0x267a388c7111335 0x132c477493f81d6) (w 0x16342f3865691df 0x7740378071052a 0x133428241dd82ea 0x13cc1f584a6899b)) (q (w 0x45405444a78c56 0x3340a0827107da 0x1a6600286989293 0x225c2824105820a) (w 0x23be23e84cb11de 0x3ac4abc26b0539 0x2586265850492b3 0x11f4266497188fa))) (q (q (w 0x2c40748126899b 0x25e62e6829c81d3 0x22a4bdc62d0ca5 0x12044b0498180f6) (w 0x1e240d587a492c3 0x261e06f840c9307 0x142a4c4c1e5053d 0x3d449f43bd877a)) (q (w 0x47608e87b8927f 0x1a6a4c5c0f10539 0x1884449498d90f2 0xbb637682ec9127) (w 0x256a4cbc6250c71 0x46c006499b90b2 0x167c32d49b7822a 0x232618a88c89373)))) (q (q (q (w 0x26724ddc6a50ec9 0x2b424d49c18762 0x1b344cf87290162 0x179c32940ad933a) (w 0x18a432f449b852a 0x126e2fe849a8d9b 0x1354284838d0cb5 0x274e015800c8e53)) (q (w 0x14124eac1f50559 0x7fc14f49d789b2 0x2766184865e83ff 0x19723a5c74b0b3d) (w 0x164c4e349db8c52 0x168419e83ac938f 0xeb627a807b0792 0x1d0e36787430af1))) (q (q (w 0x27762d181f50a85 0xfd248ac2e11229 0x18b432b49df87ba 0x278e18686d493c3) (w 0x8624f2c5930cb5 0x18b42a38541048e 0x195432985830bc6 0x27a6373885693cf)) (q (w 0xdec19849eb840e 0x15224f6c40d081e 0x132c4ce49ef8b46 0x17a421e49f189aa) (w 0xf94220840c93e7 0x13cc27a836093eb 0x4b441f850893ef 0x150412381fa93f3))))) (q (q (q (q (w 0x229c1fe49fb8a8e 0x27fe2af880293fb 0x32500c46b0c61 0x225c32d4a0387da) (w 0x153c40d4a058a0a 0x28261cf85a8940f 0x211a505c37d0661 0x216445285770646)) (q (w 0x24fc0f5829e8647 0x283636a89a10cfa 0x23c03b806b0019 0x135c2844a0f811a) (w 0x12a424e836089af 0x4be024812e9423 0x12fe262835d097d 0x13160d183c10a11))) (q (q (w 0x63c0c6824900f9 0x6362fa840e80fb 0x193a509c6690c9d 0x4344594a158af6) (w 0xfc48448b3888e 0x2426428841e807f 0x21ea50bc5050e5e 0xd1a43dc49105d6)) (q (w 0x1f5250cc4370746 0x7542974a1b8aaa 0x159c3eb4a1d8afe 0x150401685428faf) (w 0x2886292852e943f 0x10e2511c5251349 0x3340064a2587ca 0x18142928a1e944f)))) (q (q (q (w 0x3b407b83789453 0x26741ac874d01db 0xcd41c983989457 0xe4e43c88510b2e) (w 0x5b21ccc0d9144d 0x19720c2c185030e 0x10820c3c621111a 0x23443094a2781f2)) (q (w 0x184c429875a91a3 0x17ba517c29d145b 0x28ce2f98a318a4a 0x103251ac2630505) (w 0x17d451bc4090052 0x21fe0d0887e9473 0xff251dc8a507e9 0x28a251ec0b90916))) (q (q (w 0x22bc1fa4a3f8b26 0x239647282829483 0x1d72521c24d0325 0x30c141476d8eda) (w 0x291e3b18612948b 0x10e2468c8d10841 0x8ac0ed4a498c16 0x292e29584108457)) (q (w 0x195a3b6c76d0c25 0x1c7a526c5fb0972 0x17ec49847238e46 0x10dc1d18438949f) (w 0x181c220843694a3 0x29560cb817494a7 0x295e3a986d90505 0x18724c5c2631315))))))))) (q (q (q (q (q (q (q (q (w 0x112c4984a598c0a 0x98c3844a5b8be2 0x25ae302896a94bb 0x102a4c5c30f1315) (w 0x12421b4a5f8952 0xcfc21a4a618866 0x1104530433f8236 0x16a2531c60707ca)) (q (w 0x151c2a081f70752 0x299e08d843c94cb 0x181c222866b0c39 0x10d42eb8a6514d3) (w 0x151c02384450872 0x14ba532c6070686 0x181444d4a6b8af6 0x194c148893094db))) (q (q (w 0x17c430e85db0bbe 0xa3c29742918956 0x296c2ef861c9263 0x29be02d812a94b7) (w 0x1c0a517c5cb145d 0xf9422185fb01aa 0x238e2f288e28e07 0x2852538c19f0a09)) (q (w 0x7cc4894a158bf2 0x22344204a738686 0x291e3518a46911b 0x103253ac6d90501) (w 0x8c42c74a7787d2 0x29ee292853294f3 0x194253ec4e911e5 0x23941fc46518bf2)))) (q (q (q (w 0x10242f2864e94ff 0x2a062fd837306ee 0x163a541c07102e1 0x18841834a85845e) (w 0x17d406a89f4860f 0xf3c038808e950f 0x2a2e292852c9513 0x1702546c1bf0a61)) (q (w 0xd1c2194a8f8b4a 0x2a4e1f584369523 0xab254ac669118d 0x17ec2044a978c1e) (w 0xd7427c4a998956 0x2a7623d86569537 0x118a54fc22903b5 0xa7a550c7e701f2))) (q (q (w 0xd0c5014aa390da 0x280e3058435086e 0x1702552c2410b51 0x19544a785a304aa) (w 0x23461ed88d0954f 0x150c2a2860b0689 0x1a0630686809553 0x2aae185830d119d)) (q (w 0x19fa44ec44b1139 0xdec32788c70c5a 0x14bc123802b065e 0x1be42bd85410a5a) (w 0x18142f8889d0a4a 0x234c3ee467f8cd6 0x2e405f87a5155b 0x269411389bc955f))))) (q (q (q (q (w 0x231c32785e30a5e 0x1e924dec6650af6 0x14943904ab185f6 0x12243108a049567) (w 0x8644a789e0940b 0x2d4062837893c3 0x1c3e244870e956b 0x29f624f83eb14f9)) (q (w 0x2ade2aa85671065 0x214c07c886d0539 0x1bac38a4ab990a2 0x235e08588d69577) (w 0x244631082eb1221 0x72a55ec2e90c71 0x19f435e81011312 0x18fa4c4c6d51342))) (q (q (w 0x23841748281043a 0xe4210463f90b2 0x1d6c3758851053e 0x167a55fc1010eca) (w 0x26ec0964ac18e92 0x291c09349bb8c26 0x213e0fa884e948f 0x4b245ac8b5083d)) (q (w 0x15ec510405980b2 0x25f420f4ac383a2 0x2b160ea80e292fb 0x195a563ca2d053d) (w 0x1b9c32e4ac985c2 0x2b361be832e9597 0x2b3e31084d10cb5 0x27ba568c57d065d)))) (q (q (q (w 0xe6c55449ef83de 0xe941a24aa98a8a 0x1c8456ac54315a7 0xe0c118858c95af) (w 0x2acc2928ad495b3 0xef256dc1f10c1a 0x134428043bd890e 0x2b7e2028a2295bb)) (q (w 0x19e03382530d55 0x1c221cec39d0a3d 0x172449046ab8c4e 0x213a394c7290712) (w 0x9cc47d484f8c1a 0x2b8e18d8a2295c3 0xcba388c4890e21 0x14b425d8ae58056))) (q (q (w 0x178c2fc86550a5e 0xf2c2e34ae78ca2 0x18c42f74ae98b02 0x2bae12180a5028a) (w 0x27d253cc38314f1 0xf9452949f58bea 0x287e3028a1e94a7 0x28ca1bac3751501)) (q (w 0x180c4c34a338c0a 0x128e25186f4930f 0xa42191c4930645 0x17cc4de42918cce) (w 0x20c60d088308deb 0xe4a4dec1ab141d 0x17742a4439389c2 0x112c14845458a8a)))))) (q (q (q (q (q (w 0xe4e1d983928523 0xece1bd837f02e1 0x195424d85e51495 0x37417d84b90ca6) (w 0x10440158a0a8a93 0x234c24d86550bca 0x17ec25c80dd05f6 0x286e2b68a1a941f)) (q (w 0x5d208ec11d0fcd 0x1c12540c65515b2 0x8f416589a10f7a 0x18d4420865b043e) (w 0x216438486d30efe 0x24c422871912a6 0x24e1ed826b01f6 0x87c11e82cb1341))) (q (q (w 0x1dfc31a88410cb6 0x108438c895310b2 0x1a5419683390202 0xb2c4f146958d26) (w 0x1dfc31a8841043e 0x1b4e38c895310b2 0x1dac31a821f1341 0xa64165830d0ea6)) (q (w 0x31c0ab86fe8f7b 0x1dfc384827d06b2 0x1c1c3de865f0ef6 0x1b4c20e8335066e) (w 0x3e44cf867d06f2 0x4ea063c6950202 0x165c367846502ae 0xc3433d87410af2)))) (q (q (q (w 0x210432d821f0596 0x21643bf86a90c6a 0x1c644a9892f0da6 0xf6c04980c7108a) (w 0xc74190831f1202 0xde438387528127 0xce419b80fb0532 0x21e420e841f1082)) (q (w 0x24c1fb40c790a2 0x31c3b5870d0c72 0x24e1ed831f0642 0x1d3c38385710b3d) (w 0xc3410f85cf0dae 0xcd419b82990596 0x210432d86350c72 0x21e43b9841d083e))) (q (q (w 0xfd438688e710a2 0xa12049c3db0126 0x9742e340c78392 0x231c4d541578b06) (w 0xbec15e87cb0cca 0x26ac2bd8ae68393 0x12e415e87cb05f6 0x19520e4c6650392)) (q (w 0x12d44f3425d86fa 0x15142d185a11272 0x214c4288aa303c2 0x2004199869b0c0a) (w 0x1742ac884d0256 0x13440e4858b0be2 0x1fec07c82910ffa 0x199415987e7048a))))) (q (q (q (q (w 0x214c4288aa284fb 0x1e4c13e87ca8523 0xa662a687fe84fb 0x289a13ec2bd04f9) (w 0xcdc094857190ca 0x1e9405c80f900ba 0xf6c15e87cb0392 0x9f43fc82b30fce)) (q (w 0xccc33f45978f26 0x22944288761144e 0x174094869d0d36 0x2004302861d08a6) (w 0x10541ed80f90b2e 0x1fe405c87e70be2 0x1e4c0e487a504fa 0x199415982bd0f96))) (q (q (w 0x178c14786508b2f 0x21fc18d89a50a62 0x1ff44d5857b00ba 0x1f2c2cb87fb14d2) (w 0x1e4c13e87f9057a 0x19940e487a50be2 0x9f61bd8ae48393 0xafc0e445978a5e)) (q (w 0x49c43288448393 0x1a5607c88748cff 0x2822369c0f90251 0xbe432a46ff8482) (w 0xcdc21042f98b06 0x3ec135829e8e83 0x124c1b683f484d7 0x20ea3dec859114a)))) (q (q (q (w 0x1584416483b8ace 0x155441b482d8ace 0x138c18788fe90cb 0x158441149e381fe) (w 0xe761ce851a9547 0x184a56cc43f1531 0xdc081475f8ebe 0x280a081c29d0536)) (q (w 0x45600484ef022a 0x2b9e31384db0cb5 0x2bb607984e31169 0x137607984dd083d) (w 0xd82577ca2f0cb9 0x10421e3c3cd078e 0x14121e6c5d50bd2 0x226a1b3c50906ce))) (q (q (w 0x233a44dc6070cca 0xd9c1ac4af18762 0x19f436381ec95e7 0x1e6c15a87f68d8f) (w 0x1de6292877895eb 0x1afe0e5867d0d7d 0x253257bc0f90cfd 0x16741868acb9596)) (q (w 0xdec12e459d83d2 0x2be60e2828484bb 0x23f257dc577119d 0x2dc3d348fd8bce) (w 0x8c4117817495fb 0x2c064e2854495ff 0x126634887270931 0xa0414180190d7d))))))) (q (q (q (q (q (q (w 0x138419a841c8d23 0x84c10b82fe8d7f 0x1c9e1a1854685ff 0x238424a80c30d09) (w 0xddc28c468590b2 0xc7449a45198702 0x98c07c829c9607 0x1a2445289a8960b)) (q (w 0x14ba4d4c7650eba 0x18343bc4b0795ca 0x2c2e02083449613 0x1502586c3330a89) (w 0x299a587c5430096 0x13440494a678686 0x79c4a640938c42 0x2c4e05f81289623))) (q (q (w 0xa4258ac6a50251 0x3e42114b1781f2 0xab419989469633 0x2c6e306854b128f) (w 0x289a58ec029065d 0x14ba58fc29f0b9a 0xf8c38447018e02 0x2c8e07d841e9643)) (q (w 0x289a592c38b1269 0x1d9437580f912f2 0xd124bcc75b10a2 0xf9456c4b27888a) (w 0x17ec1f28a3695b3 0x86c3454b298956 0x29845484b2b8d86 0x2cb635e89a09523)))) (q (q (q (w 0x2cbe31184830c69 0x2b72598c04b068d 0x21b43924b33877e 0xa0259ac8670e4b) (w 0xc7c1fc4b37838a 0x2c662688b189673 0x196a59dc2650501 0x277a2cdc4d50b36)) (q (w 0x1a0a4efc31f0906 0x1a0e1f482750226 0x2cf64d081e5133d 0x189631282e50c6d) (w 0x1241a24b3f919e 0x1bee24886fa9683 0x2c7a243c4870a15 0xd607c80350066))) (q (q (w 0x2c7e0f6868b0d85 0xa823dec3db0f79 0x1a6408142a183c2 0x2d0e062899e8d33) (w 0x22b25a2c10106f1 0x138420e8b478722 0x2a606680a89693 0xd82066c38f168d)) (q (w 0x196a1c7c4a10962 0xd2c09444a18c3e 0xd2e1ed83f90842 0x12c617782110ddd) (w 0x1bbe19083351269 0x151a166c2cd0ea5 0x189c1ac475383f2 0x1b3618586cc926b))))) (q (q (q (q (w 0x71413181c10a69 0x2d1e36785228a6b 0x2d2e24984831339 0x1bba59dc2e51675) (w 0x1ff2377c31d0672 0x8c54f4b4d8cd2 0x2a7e56482828047 0x14b2564c5f90a65)) (q (w 0x3ec4ab4b4f8bc6 0x2d462c481da92af 0xbb2134c2690599 0x168c46442cd8cf6) (w 0x2afa12bc1f504ae 0x14ba176cab504c6 0x14c233dc1cf0afe 0xbb2464c1cf0afe))) (q (q (w 0x1b5c38342ed87b6 0x40419c842096a7 0x6a40d7878296ab 0x1e740da8784835f) (w 0x74453d41af835e 0x1e404347838c02 0x95412d82188f0b 0x2d5e0d487b88f3b)) (q (w 0x1bc5acc1430431 0x2d6e4a7817502de 0x1e925aec1ad0f71 0xc4c10c4b5f836e) (w 0x176447d4313862a 0x2d8e113865496c3 0x255c5b2c23703d9 0xc84581495784d6)))) (q (q (q (w 0x44c08c800c9607 0x2c405e837896cf 0x2dae17b829496d3 0x1aaa2ccc5990cb9) (w 0x1e843bc46ab8e0e 0x15123bcc60d1566 0x8741404b6d8b6a 0x19a41e2851c96df)) (q (w 0xc4c4df821896e3 0x2dce3348806937f 0x150c3d083151485 0x3144d14a438e42) (w 0x17e45a749a3816a 0x72a5a7ca150af6 0xde43554b758436 0x1aae190831f1606))) (q (q (w 0x1b8c24a82eb111d 0x2b5656a8546911f 0xb325bbc7a10a85 0x73c0714b79843e) (w 0x1e3e02d878e96f7 0xd825bec5a30a85 0x13c45b84b7f89e2 0x2e0e4a9834a9703)) (q (w 0x1b9437488a50d46 0x2e1e3348a14970b 0xcba5c4c5890431 0xd7427d4b8b86f6) (w 0x24e2448092971b 0x2e3e297837d0b1d 0x2cca5c8cacd0a5d 0x1c7a453c993114e)))))) (q (q (q (q (q (w 0xa45664b15962a 0x77a566c5330a5e 0x8e432e4b93800e 0x2e5e1978936972b) (w 0x18b410c89c516f9 0x1440944b998bc6 0x2e762c985449737 0x2e7e07c8b851609)) (q (w 0x214435188e70695 0x19641a5c6d90dbe 0xfc45194ba181f2 0x2e960f0829e9747) (w 0x39251dca3b0ef5 0x39604d8121000e 0x4860d183c30a15 0x257c24581a112d1))) (q (q (w 0x25a61e5832e8787 0x1de45d3c3150559 0xf2c28f4ba983e2 0x2eb60a2816c9757) (w 0x2b525d0c0bf1741 0xccc5ce4ad58c0a 0x2ebe23e86ee973b 0x2ea2391c7231089)) (q (w 0xcec3a84ba98c1a 0x178c53541eb83d6 0x8625d8c5f9170e 0xab42f5827316fa) (w 0xd825d9c60d0626 0x18ac1e28bb58796 0x12c25dbcb870e6e 0x2eee1658bb98436)))) (q (q (q (w 0x252e24581a11295 0x279e4f7894f13cd 0xc8418f83790e0d 0x194a4f7ca7f14ae) (w 0xe5c1414a57929e 0x2ef64f28a1e872f 0xcba0f6cb2b03d9 0x29ec16d8ad5000e)) (q (w 0x272414f81bf03c2 0x14d60e185349657 0x21d20f5c10103d5 0xc7c4584397872e) (w 0x1bbc4904875838a 0x27bc36c862710a2 0x27be1ed828314fe 0x24841fb8baf07f1))) (q (q (w 0x1b6436f885111ce 0x9a429a4a7f87b6 0x9a638a870d0dd6 0x1bbc2e789530839) (w 0xfe4177847d0c52 0x1bb4134895f07ee 0x70c1bc832d0e0e 0x27bc53f82850436)) (q (w 0x21d426880fb0202 0xa1207dc3db04c6 0x1c7c34482831772 0x2114245830b061a) (w 0x98c07d872b0e46 0xe6c28e40fb89a2 0xeac04e41c38746 0x1be204ec5a70752))))) (q (q (q (q (w 0x92c134c24d08e6 0x231a177c5a9048e 0x229a23ec2e108f6 0x274177462987b6) (w 0xbbe56989fa813b 0x16a41a282470df1 0x3cc0cf867e8ddb 0x1dfc25086528ddf)) (q (w 0x2114395895308f6 0x20fc0d180588943 0x2b9202cc1a3131e 0x1bd4511852f095e) (w 0x2c54422483f8af6 0x19fa453c4e310eb 0x19fe07984e30332 0x1c8e271830f0e45))) (q (q (w 0x258a269c4d30ddd 0x48c20a83f30be2 0x11ec31446ef89fa 0x151a314c1c91006) (w 0x2abc0f088f7074a 0x196c2e5861f12fa 0x28a415985930fce 0x2e43d283db0a4a)) (q (w 0x287c400496389a2 0x234c2c985950bc6 0x1e94558847b0942 0xf6c268894b0e56) (w 0x12860e488030be2 0x1b6c32d8a3f1001 0x134442289530efe 0x13c1da80ac8b2b)))) (q (q (q (w 0x285c28483bd12e2 0x1a9405e83db0256 0x2114428872f0e3e 0x18a40ee404f89a2) (w 0x2ac0e485f10ffe 0x77605c8ab10f4a 0x11ec3248ae307e9 0x8642d38360876b)) (q (w 0x1c40378143028a 0x28a41da817502de 0xacc3f343b5910e 0x20040f3897c877b) (w 0x7742ca83b50b96 0x1ee455887a507b6 0x1c6445281970e66 0x68c3c484d1108a))) (q (q (w 0x2e41de80f9009e 0x1f2c0e488030156 0xa12027c8870c66 0x23dc3d241dd8a6a) (w 0x28a437a80c30b42 0x1ffc401880101f6 0x1f9c2b2856b0ab2 0x18cc16084630572)) (q (w 0x3ee13d87930c22 0x1f720f3c5511001 0x3ee3c982bf01f6 0xea44df45358dde) (w 0x9a60fa82688c53 0xc4c13486290b51 0x229407283b484d3 0xb8438c809d0f12)))))))) (q (q (q (q (q (q (q (w 0x2e8442281970346 0xfcc3f380f915ee 0x9ec09184fd082a 0x28a405f84d30f72) (w 0xf0c3d2871d0ffe 0xadc33283db09a2 0x3ec4008535124e 0x39615b87e6813b)) (q (w 0x14d433285511005 0x258c250409d813a 0x21143ff89530efe 0x1f9c3e580f90abe) (w 0x200c26882b3057a 0x172c4be43b58392 0x21d43ff82010b2a 0xf6c3e5804f0abe))) (q (q (w 0x3e40e4880309a2 0x1f7440083b5057a 0x1f741de80fb013a 0x7244018551013a) (w 0x289a027c09d0fba 0x1a94428812906a2 0x2fc3b087150e1a 0xadc3ee87e71542)) (q (w 0x149c2b287cb057a 0x20fa04ec61107b6 0x7f42b588030392 0x2caa07dc5250be2) (w 0x10541f98b850696 0x98c05f85250be2 0xadc3ee87e71542 0xfcc07d87cb057a)))) (q (q (q (w 0x1e4c04e87ff0c22 0x221c30e87fd08a2 0x1a5207dc5f1009e 0x1f9c05f8ba108fa) (w 0x200c15e82b70fba 0x20042ac85510f96 0x1e4c04e87ff01f6 0x221c30e87fd08a2)) (q (w 0x118a027c5f1009e 0x181440086110ab2 0x724401409d809e 0x3ee0fe85530586) (w 0x2fc131834b072d 0x3ec3e582bd0fba 0x20042ed85f10c2a 0x27407c81230c0a))) (q (q (w 0x13e02786090fce 0x11ca04ec1c90fb9 0x3fc39140fb849a 0x14ca1a5c2630403) (w 0xd462fc852d16a2 0x29aa023c0470a8d 0x180456143978bf2 0xd343988500876b)) (q (w 0x257c101848b114a 0x151a101c4d107b6 0x3ec2a3434d96ee 0x9cc151885f0432) (w 0x27245ba865881f7 0x18ac2d083608547 0x88412e86510b82 0x14bc380852d044e))))) (q (q (q (q (w 0x20042fc857b0a4a 0x15a42ab87ff1006 0xd821dec1fd0ac6 0x1cda1e1c49f095e) (w 0xcbc1b9837b154e 0x1494535852d03a6 0x1ffc400857b0bf2 0x159c2b085551006)) (q (w 0x20141f983bd0f96 0x15844024473809e 0x2002250c04f08fb 0x14bc29284d38aaa) (w 0x15ec2b687cb03a2 0x13c40284a10ffe 0x150a239c4730bfa 0xd8410c89c50b4e))) (q (q (w 0x14d62ed862b0c5a 0x11cc2abc5671005 0x2012239c04f100a 0x15a602785638ada) (w 0x27842d182550b85 0x74c197837b06e6 0x14945bd8a6b0a5a 0x155410188010f4a)) (q (w 0x2d342bd85690f96 0x11cc027880507e6 0x12843ff85f90fba 0x11ce2ab88048407) (w 0x2002101c04f0406 0x15842aa87ff1586 0x80c2fe804f100a 0x20142ab85690f96)))) (q (q (q (w 0x160c10c404f809e 0x18b44ee86550407 0x1702250c6530bc6 0xd12111c5830446) (w 0x2e042a28bb30232 0x15a64a781ad03ea 0x86211fc23f0b81 0x16942df459595c2)) (q (w 0x8fe123823e8b7f 0x288a2e1c2210b8d 0x76a2cbc5250b2e 0x170c2974629800e) (w 0x88429745c38e02 0x7845ce42218e02 0x18b44ee82188db7 0x168c2b446ef8bc6))) (q (q (w 0x2b922b4c94f05fa 0x178c4d2852f04ba 0x15ec33285f10ca2 0x1c8e18989d484bb) (w 0x1cae2f1861f1779 0x3ee18985eb01f5 0x1652399c62d1711 0x165632b85890626)) (q (w 0x1cde2c384bb0c9d 0x1d8658886e711b1 0x1cea41fc00705dd 0x6dc28f487586ee) (w 0x1ccc32a48d388a2 0x193a399c94f0ca6 0x7d45d3487590ea 0x169c08c86ec91b3)))))) (q (q (q (q (q (w 0x7d418a884f055a 0xcbc1a843158c0a 0xd12493c00706a3 0x16a42a1854103f2) (w 0x16245b180e29297 0x15ac2ac883281c7 0x7060e082809067 0x38c39980fb0e45)) (q (w 0x3ee30685250bf2 0x183418989d513c1 0x236630688d88e47 0x11d6053847507e1) (w 0x258e139868105be 0x2ca247cc31b11f1 0x18042a44971887e 0x25f63348ae88a93))) (q (q (w 0x1cda4c7c60d13b9 0xf8426e47378bf2 0x1cce2fc873289bb 0x14d2001c00312ad) (w 0x17e42ca45358bc6 0x15262a48a0e8b2b 0x19fa342c2eb0d09 0x253c2ca467f8172)) (q (w 0x255e02e86d28b2b 0x80a4dfc5590fe1 0x253c32986550c5a 0x275619785308407) (w 0x27760f8860d1485 0x20ba4f7c56b0fb1 0x63a507c8350a9a 0x15944154145828a)))) (q (q (q (w 0x1f542a687d2831f 0x20bc2b287d88fab 0x27be4f78838942f 0x2a9a51fc66514b1) (w 0x15843e94a438b02 0x15b43eb47d38ada 0x29ae2ed8b7c8faf 0x1c0253fc56d0fa1)) (q (w 0x2abe2928a21044e 0x1982558c14b08f1 0x17ac2c982ad0612 0xccc07385470a8a) (w 0x214443c8921083e 0x1e52330c4d10c1a 0x15544154921856a 0x15ec2598aa69057))) (q (q (w 0x15543f044b38cd2 0x2b0e15a87968fc3 0x862570c5550fe1 0x17f62fe893912f6) (w 0x194a415c5611055 0x1de24bdc5e30baa 0x159c3f14ae38496 0x2ba62b387f28fc7)) (q (w 0x80a2b4c5690941 0x49a12bc4b904ae 0x199c44e484b9096 0x20bc4068823162b) (w 0x1f3458a87d0901b 0x2b7c22947d98fb2 0x20be51f857b0dea 0x1bd4417889d0b2d))))) (q (q (q (q (w 0x165e30286650af6 0x1ccc07d82a50629 0x1e243328256854b 0x200c3f3858b0f72) (w 0x235212bc1a3033e 0xc5609686a50e72 0x18143fc889d0ff9 0xa92399c6331112)) (q (w 0x67c2c587b90972 0x2c5420a8315032e 0xefc3f386050ff2 0xa9602787331006) (w 0x252c50482211301 0x1494109858900de 0x16542d386ec862b 0x1c0413486410232))) (q (q (w 0x162c3dc84b9062a 0x27e43c48197033e 0xefc15284d100b2 0x105440187e700ba) (w 0x14943fc8b150f96 0x13c3998a290c0a 0x10543e589ab0b2e 0x1663c9804f119a)) (q (w 0x102a134c5a30b89 0xa96195868d004e 0x1f2a02cc0591009 0x18441644315877a) (w 0x1ca4284405980b2 0x165613082ac877b 0x1bb603580db02e9 0x1ca602c82b71009)))) (q (q (q (w 0x1f9a399caa50419 0x23643d047298e52 0x25ec2f385430e42 0x20be0f8860d0ca6) (w 0x23560f8860d15ad 0x2c524a5c3450a89 0x74c34649818c0a 0x217c4a34a098a4a)) (q (w 0x196c18485930a8a 0x134433085c91092 0x198643c88510c1a 0x1ca43fe86130eb6) (w 0x1fe24a3c05903e2 0xe943994ad78bf6 0x217c1428721037e 0x1cce0f882610bd6))) (q (q (w 0x14742a285bb0dfd 0x1342638333041a 0x1734094886d0842 0x1ccc01f88d48b77) (w 0x2c2237fc60d0bd6 0x5a4208473395c6 0x934083818b06fa 0x17b442f88fd0e42)) (q (w 0x253c18988d90bd6 0x12ac0f881ad05fa 0xab44e38222820f 0x16ea0b4c60d1766) (w 0x5a40738127032e 0xa1c13085cb037e 0x19a425082e10506 0x1ffa0b4c1f10c1a))))))) (q (q (q (q (q (q (w 0x200c5d4818b8ab6 0x214443c81690dfe 0x1fe425586a50eb6 0x184c3b28689009e) (w 0x28240c54223882a 0x88c08c8113001a 0x1fe425581691006 0x1d9434486a5009e)) (q (w 0x184c3ad887910a2 0x164c58684228227 0x1ee40798aed09c6 0x1d6c42888790226) (w 0x7c439487dd0c26 0x13c56b894700b2 0xf84313846480b3 0xb9c36a411389b6))) (q (q (w 0xdcc198416985c6 0x88e2598bb68317 0x1663c980590fcd 0xa0a232c1f10cc1) (w 0x11943ad455b84ca 0x225420e45bb8c26 0xc2c01a81ec8dff 0xa7c3698a35061a)) (q (w 0x1a943448851053a 0x184c3b2875b0dd6 0xd607c82631186 0x184c2c98b0d12f1) (w 0xa8407c887915de 0x1f720f6c0f910a6 0x1640fe8537006a 0x1c861f186c68543)))) (q (q (q (w 0x2c6414886db1169 0x230c0ff80348db7 0x1f220ffc0f904c6 0x1a9436981ff12ae) (w 0xa8430987650dd6 0x16320ffc0590a6e 0x8644f081431506 0x1b42150c25904a6)) (q (w 0x26043fc46d1819e 0x2ddc37c46d3900a 0x94c15085250e53 0x83412f8605041a) (w 0x1bb4368800d03e6 0xa0c14282e1037e 0xc3439042a18972 0x214455c8291083e))) (q (q (w 0x21e436d46d181f2 0x1b6e26880f910a2 0x67c3c482a10f71 0x1340cb858b0346) (w 0x1a6c36c8129024e 0x1fe436987fd0db6 0x7fc46680f9100a 0x1f7402c8263009e)) (q (w 0xa8614b82c283ff 0x77202cc1ff00b2 0x1344185841f07c6 0x776131829f03ca) (w 0x108a02cc0590f25 0x40414f81ff8072 0x17ec25c8a568203 0xe6c1e383d68da7))))) (q (q (q (q (w 0x158441c43c786e6 0x80c3d147218aba 0x15123e4c1f103de 0x16f42da820d1616) (w 0x25f241cc51d16e2 0x150c2d083610f3a 0x176c2f1862d0c56 0x23662b087b0912b)) (q (w 0x27141b0839f0a95 0x147417e8373078e 0x1d543e243c79502 0x1e9247ec1ad0eab) (w 0x23f446c494796ba 0x20e45c9834491b3 0x20e628e8b6d16e2 0x194c327822f11b2))) (q (q (w 0x105439087c9112a 0x138c26385fb016e 0x1042390c5270956 0x178c2f2862b078e) (w 0x17ec540887505ea 0x6b41e3c4ab0a3a 0x1fbc3d587c10c1a 0x151c1cd836091b3)) (q (w 0x18ac20889c5064a 0x17ec2ed85e50c5a 0xbfc3bc49798a4a 0x2d9c08342ff8f46) (w 0x1fd43e28a090bf6 0x235402489dc820f 0x1f0c4e3c5251566 0xbfc08385670fe6)))) (q (q (q (w 0x17ec28e89790ca6 0x41e255852501c6 0x151c2a183a506c1 0x18ac20889c5064a) (w 0x17ec2ed85e50c5a 0x251c08349798a4a 0x18342b4410791b2 0x88c3f787ab0f82)) (q (w 0x2dc0558415020e 0x138c26385fb00b2 0x41e02c87210956 0x236c205873d0825) (w 0x105422b84b90bf6 0x171408c82248447 0xbf412a85a31766 0x17ec25089e70406))) (q (q (w 0x89625c81f10c1a 0x934417867701f5 0x2c243bc873316ce 0x12e411282231412) (w 0x41c3f687a90f7e 0x2ac20a84c709c6 0x3ee2fd8059016e 0x179c30f89e51635)) (q (w 0x23f41e341078bc6 0x251c28e42238bb6 0x12ac2fd822310ea 0x21e44ec81068447) (w 0x2d9a083c61f10a2 0x1f144358723064e 0x17ec083875b0c26 0x1bfa083c5e70956)))))) (q (q (q (q (q (w 0x196c515859307c2 0x214443c839306c6 0x184c278875b06c2 0x41c3fa87b70fe6) (w 0x187c31586470822 0x17ec2ed85e30bca 0x1f9a083c2fd0956 0x177c2f68189055a)) (q (w 0x13ec208818502da 0xd6c1ae837d0706 0x2714083864f0e76 0x143c54082fd05ea) (w 0x2ec05b84150446 0x2ac39f84ab0bf6 0x4ac309878e820f 0x152a0c2c69b0eb6))) (q (q (w 0x108c2c983330d0e 0x614428887915da 0x178c1e381970372 0x62607981fd0bb6) (w 0x6e41ec89090309 0xdf428e8411032e 0x624327873b10ea 0x61607984ab0bf6)) (q (w 0x13ec1d483a30a95 0x6262ed85e30c56 0x62439d835b1719 0x2a0417e82f5138a) (w 0x41c0bb81850a1e 0x1054293873f0f4a 0x12ac2fd80b70156 0xbfc4bc8652820f)))) (q (q (q (w 0x12ac29280e30bf6 0xccc2c988b6830b 0x25e20c4cab31612 0xf9c52542238956) (w 0x90401f8361041a 0x2c243bc88d5074a 0x1f9c292860d1566 0x193c39b82f5138a)) (q (w 0x38c0c282230ca6 0x105408387ff0a4a 0x17ec02c80b70156 0x21a441c40e38956) (w 0x194c17e81ad1702 0x12ac44a864f0b02 0x41e20a87550bf6 0x108c2c983331601))) (q (q (w 0x3cc428887915da 0x1d6c3098804830b 0xbf417a8107030a 0x12ac2fd88950ca6) (w 0x38c3e487a50966 0x17ec02c80b70956 0xd82071c0fb0ffa 0x7d410140fb864a)) (q (w 0x1fe407182c8820f 0x11943f340e3809e 0x38c40286130eb6 0xc6c1e640e38592) (w 0x88e2b387ae830b 0x271c4164225816e 0x131c11281ad082a 0x1d341c8874a844b))))) (q (q (w 0x273a120c423116a 0x8940c4c8030312 0x184c3ad887910a2 0xbd62b387c2844b) (w 0x21440c442fd89c6 0xbf4309875b10f2 0x38c3378ae9044a 0xce4426418980b2)) (w 0x22580a2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,220453289377796),(17,98967322140813),(22,1121523314164293729),(26,299612320325443395514253123604),(29,124824173590529663033212935),(31,1108012517093875847),(33,113260906135695),(35,9076838540037124710535),(39,16979255381),(42,77380440041887594685456518),(44,9335092931777203462164),(51,62870599741582824055185553),(54,3579051186508106293273),(57,127005875298344),(62,549707643026093256057979797638),(65,2793753),(66,92368640614409),(73,563003285574426679),(76,126033542186047456325828627),(78,139104932995124),(82,100067639189659),(84,63475284052849770200481939),(86,2515249074903823188992562502352900),(99,11363649242107861958661),(102,210015110160455),(107,117108257235078),(113,42540427928835113398682907279530303513),(114,16711491638),(116,10330559504839942021139),(118,1842020078028251140),(125,1031444175731146949),(128,103374594981762691779411975),(129,6288235297788053268561628361850898),(130,25993897505195122300600324),(131,5192923329948073398537975430963357),(132,9003042556543501901988),(137,1891562427138105370),(138,8523409190731656716435),(142,118207633866782),(144,12987016787981905371153),(151,14966907031),(162,67103463518288104782012566),(163,9224371956933029240979),(167,14020088513050473570349),(171,9445872508950126370961),(177,837758051981418645),(179,125354794885148),(180,1819487788119474205),(194,1022438075987558469),(195,68727597809726),(196,2821381867603634954235440619053532509341392921),(197,125358352932996),(198,9187451443338951557268),(199,126459138850857),(215,725163654659670032),(224,11363464594523139973161),(225,9445746396615621009568),(228,139104932995253),(238,465557791779902828096768453937919871336468),(243,1884273),(245,3800421137435417001991),(246,124830113815955903930097689),(255,12617996332613679366151),(256,391859900516810783),(257,77380587606848379209236637),(259,1396146123605008409),(264,220455974060076),(272,73753182891143742128267432),(273,131951865307164),(274,3468379716618840883207),(277,1067452079008948356),(287,1153054011597119655),(288,7748727253435495810442731448352772),(289,9076897086833086128283),(290,140754200223957),(296,1711498158918287452),(299,42041886290873836242684212021020598297),(302,9335174030110769184956),(308,9445818460257039810735),(309,1396163716931960851),(318,121510263562405),(319,1866130252360779871084523250941964),(324,10330415389651463372805),(328,15237433991081509568534),(332,1867879),(336,98967322034231),(337,6247705145133938837241673724141572),(338,8449626720235536687237),(341,9335174030111373131952),(358,2250764014361342476316),(359,1270082716897075218),(365,1139536614974398628),(366,9002984003701568995476),(374,123626574292487310632460309),(375,609138741169542762573115752582),(378,131951999524894),(379,103915996954781),(380,9445872508950931742893),(385,138551150149788),(386,1261030437799796758),(387,68725181423645),(393,105015642783903),(394,1153060604908732537),(401,1878069770868924493),(406,213856219611140),(415,8191327264457945768071),(421,391859900516835359),(422,9076879075184429351078),(424,626466879220458553219195666564),(428,224306412503116),(435,1585320401457225760),(438,14020088513049064480837),(442,9445872495206566863053),(444,224851335888900),(450,7748447747163028619411),(455,123709890871453),(459,1139543212245663908),(460,99516339626118),(462,9445746396616225054880),(470,8892371093253319286929),(473,7564052382712339865754),(474,9335137995816191828137),(478,945892588104166464654378917920),(481,139103322218702),(486,1022438075987951764),(490,12544222866021097381908),(509,1866192158128120523177374324523020),(511,69823731201487537983512728),(517,990910679573102740),(534,33854018585804027250196524),(535,2810165),(538,999917878962077846),(541,11363464594523139842073),(560,12986944727088527310875),(561,8053391384),(562,15238051037014668353623),(569,2031856),(570,117661972979867),(574,2031717),(579,12986944723789992796192),(588,29017651170518961356374044),(589,77380587498732848476881044),(593,9445872508950864920789),(595,1139531116677685405),(600,4575067281746162974748),(602,139103053717710),(607,1135030266232471708),(610,1585320401456799761),(614,12986944727088862855199),(617,1884281),(619,12986944721041146249247),(622,1540281106178498585),(635,74357940935341590908985522),(643,192970331111500),(652,8744770122914773704864),(657,222108194734179),(660,1966308),(664,129757741613220),(666,9335183031810787737769),(670,1135011022027194523),(674,130857387475110),(676,1153060607123431581),(683,1966201),(685,1387141674538803220),(689,2031657),(696,10367462027677024051225),(706,11274493961),(709,85768416796697),(714,9076653868810755031091),(715,42041886290876859221843020733790617752),(716,1720442135448633391),(717,1720442134777831503),(718,549495783079452719),(727,85770296074293),(728,12544348967910376710169),(733,8523220013702475161687),(735,9445818463005819134127),(737,5192901046120487420537419228151976),(743,1927607717301207090),(766,9445872497403442348204),(780,1540298698834763846),(786,1711436585125765173),(788,810742502202318983),(797,1711436585126035516),(799,15385147558008279416877),(808,9445872513900143747260),(810,1153060608667254972),(812,11363577188362450542617),(816,15238051037014467027031),(824,26297272838392927807021076),(825,1153058410315030681),(826,216055242866692),(828,75566940623001156706558099),(829,9003096601389706879145),(830,222652312633348),(831,391859898906026009),(832,75566866777478066511241399),(833,959367336615452819),(834,1878069769794920477),(835,127004800630824),(836,3547445),(837,216057927548972),(838,1031448573777313925),(840,6247229764068414440926157362839558),(842,31133234447846164322787348),(844,51509329277412593564895366843241381892),(847,16711360564),(848,810733700538114069),(849,3514649),(850,3547417),(852,3318043),(853,8458017370183460068519748978229254),(855,3514653),(857,3514655),(859,3318049),(861,3219749),(862,3252517),(863,188022327492687),(864,3186983),(866,3252519),(867,30829305680793252013326340),(868,3350823),(869,1867944),(870,210013029621815),(871,222657145061452),(872,8376887734489120844798876685746180),(873,9445872513898264248477),(874,222105241501740),(875,224854020571180),(877,15238050989730165088281),(878,116562259910788),(880,12986944728738130296861),(881,12544348966810663952413),(883,3137847),(885,3547447),(886,66498779238544706290983045),(887,76473819464168312483012780),(889,3350847),(890,76473745654667421699965096),(892,1121523316177813670),(893,12987070831177568067609),(894,3514697),(896,73753182891143742128226472),(897,1139528917520195737),(898,218259904036963),(899,224307217989731),(900,1878068121400131634),(901,1040455772025577638),(903,15385147560759206117436),(904,4612122914324513988628),(905,114860497212369227316109332),(907,74357239914028594649227462),(909,9076811514592278274246),(910,1966181),(914,115767265224433358701256726),(915,9076838540038265684103),(916,616568497357503289397765062822),(917,14094443012725268029534),(918,562997785868541983),(922,3514721),(927,633901773527669425848832401556),(928,1540287703248683030),(929,33853944789827131569438764),(931,1396146124611698710),(934,14648255077280829849604),(936,26297162157928486757777430),(937,9076838540037124972679),(939,125356540370998),(940,125358553636948),(943,563017031751532604),(944,34155954856764911877791785),(947,77380144799411771899838671),(948,125356406153268),(950,68727597662268),(951,138553766936697),(955,16711975093),(956,8855477612800871088297),(961,1040457421158785193),(962,53199193144132843315757192),(974,132503634845865),(976,131957435981998),(990,15385147574503235821645),(1001,15302197369),(1002,126459139391528),(1003,16107503737),(1004,76473634645380274938609704),(1007,3136320334185749331972),(1008,126455917781044),(1009,131953475919924),(1030,76473634915596252849373268),(1045,15436906617),(1046,16107995257),(1048,3579051200253008257049),(1049,16108011561),(1053,138554572243065),(1055,609138741169542762573115752581),(1056,210015110283326),(1057,1720443783440949279),(1058,1540282755446382614),(1059,114860497212369227316109380),(1060,210013029818430),(1061,28412966809682178847457300),(1062,28412966809682178847457288),(1063,1071983720276615343),(1064,3383639),(1065,3383607),(1066,3136194219649335025689),(1067,1720443783642275871),(1068,3416445),(1069,37783433305411993916112928),(1070,7564052382712138514580),(1071,130857387319462),(1072,10330568524683647590420),(1073,27808430103891370167140360),(1074,138553901154425),(1075,1544786353395785750),(1078,1540282755446104086),(1079,66499000599473590939918484),(1080,1396149973036736534),(1081,11437373172956055117855),(1082,633901773896676373164203933905),(1083,116559507759188),(1084,3383679),(1085,4612122919272450531357),(1086,87421443301508),(1087,3579051193653321211912),(1088,16711360552),(1089,10268639272),(1090,8744711522236567945300),(1091,141304224751712),(1092,141303955292256),(1093,10268082216),(1094,68727597678654),(1095,37783433354946641343717405),(1096,2531613),(1097,1711436585461653564),(1099,3137889),(1100,1544781406935744532),(1101,1139547611097399511),(1102,1153058410315129045),(1103,227057339187262),(1104,3449141),(1105,1855536379099480096),(1106,3416405),(1107,26297272662736048994025480),(1108,10268098600),(1109,3624206360),(1110,210015110414430),(1111,3449173),(1112,25692699239112873404039188),(1113,9076811512392851906713),(1114,14094852763866106617878),(1116,1531332181376016466),(1117,29319845709414273399390228),(1118,12147032088),(1119,210015110414398),(1120,2531449),(1121,544965795038658580),(1122,1387138925356941332),(1123,9445872508951536042172),(1124,1085493417432424617),(1125,1108012517093335079),(1126,139104663568468),(1127,3320765255823988736044),(1128,544983389372465174),(1129,77380439947315850935247001),(1130,8523413693229625057414),(1131,65287861030954679141466247),(1133,9335025395928627650708),(1134,995415378712182941),(1135,121510330744989),(1136,3416373),(1137,1153060607593439420),(1138,1535760461839351828),(1139,3514709),(1140,3449209),(1141,544983389372448788),(1142,8302007728899599098006),(1143,436899197338763296),(1144,210013029646387),(1145,9335052421375286984858),(1146,77380587521269540660576461),(1147,139103053660317),(1148,15385471813333629181972),(1149,75564874335441879278280861),(1151,14094852755069543628822),(1152,562997787881824287),(1153,703187724824897537175839735820),(1154,3121461),(1155,37783433305389451108917273),(1157,4612122896731656658969),(1158,7010483411371250794591),(1159,1391681012522254396),(1160,1711436584387518493),(1161,1040457422433992870),(1162,208919893876828),(1163,208915598770236),(1164,62870636594538024132477063),(1165,74357940935336641697374386),(1166,72846082459336082153635976),(1167,4612122896731656716317),(1168,1026921331696631832),(1169,9002984002601855197205),(1170,1387154318989631508),(1171,626466879220458553219195666567),(1172,11342381080),(1173,33854018585810625662386222),(1174,66497856797758229383905413),(1175,3449175),(1176,9003074083391570157749),(1177,1108016365720871110),(1178,224308627095628),(1179,76171329727819428086251716),(1180,139100905971886),(1181,1711498158918287420),(1182,76171182104325592368906373),(1183,1787959290313760772),(1184,1387141674270367780),(1185,1878131345130995772),(1186,1711471770639220844),(1187,123705862897692),(1188,968373436358566035),(1189,8781690628261239111814),(1190,1396149973036736550),(1191,139100905914525),(1192,4612122918174146879519),(1193,3514711),(1194,2810167),(1195,10330568524684251570196),(1196,1396149973036507155),(1197,208915598770268),(1198,76473634987712128990462130),(1199,12544222866021097578525),(1200,1585320401255530525),(1201,41543324348218522390642658449754120375),(1202,16710934552),(1203,15301517381),(1204,8892344070006422151300),(1205,1153058409308528856),(1206,16107995177),(1207,1585329197751697440),(1208,1139534415213011077),(1209,1400671166997774358),(1210,100067437764742),(1211,131955757334569),(1213,1153060608063275196),(1214,1139543211977056432),(1215,28412966809694825110355993),(1216,1139547610426384597),(1217,88521356574736),(1218,1376369),(1219,8117540287063797440645),(1220,421966752096624259329823143097241952206852),(1221,1396146124611641369),(1222,3137817),(1223,1085494518957400239),(1224,1531279404817883156),(1225,1531279404817883218),(1226,16711491636),(1227,1711436584052031547),(1228,4949474988139360190908788021829652),(1229,229256563884124),(1230,217709342736460),(1231,218254266122244),(1232,217707194990636),(1233,25691813727839492241530886),(1234,1121526064957112516),(1235,75566055071195379098968221),(1236,13909259409475521249300),(1237,1867817),(1238,2531609),(1239,1966121),(1240,74357940935341591244529842),(1241,609140252142300296130017583282),(1242,77380550699847784177467564),(1243,118208171532420),(1244,945896811228035281817214500910),(1245,544953148775759880),(1246,62870636590033325060661384),(1247,126456051449897),(1248,1783478784793124940),(1249,1531305793096949828),(1250,1040433780048076967),(1252,11363577185613537116185),(1253,16107995304),(1254,1966248),(1255,1867889),(1256,11363577184513824161817),(1257,108312969494662),(1258,8707894643667500302468),(1259,1585320401322639391),(1261,210014103388219),(1263,1531292599561445461),(1264,76473561164703735578198173),(1265,1720563079982800927),(1267,42540427923887284501313768215067041949),(1268,1400688210098970655),(1269,4612122897830362996761),(1270,73752887684684622807072900),(1271,136355549347960),(1272,217709812637772),(1273,9076820523440733208726),(1274,1121517267924459668),(1275,122609976574111),(1276,29319919473846178935898120),(1277,74357461319984127709347974),(1278,1589821251701473300),(1279,16106954793),(1280,138555311235258),(1281,8523395679932774531204),(1282,4612181467719021535264),(1283,1035945568818085929),(1284,1040457422299537541),(1285,130307430326404),(1286,51509674068472335329081600336944316420),(1287,136354878750840),(1288,123709890928846),(1289,76473782561672966145056988),(1290,9445872513900143747292),(1291,136354744041592),(1292,609136020532996765652402487430),(1293,15436415097),(1294,9003096601389706944685),(1295,1121527164602957921),(1296,1099008066954502308),(1297,1121526065091354820),(1298,9076770979996407218326),(1299,12617964804669589348377),(1300,1121527164602982497),(1302,2547833),(1303,554009278781251606),(1304,75566940623003906559590578),(1305,9224493560170953719986),(1306,1387141674270367764),(1307,9003002018649834406021),(1308,9187469459386929922181),(1309,1724929240522702916),(1310,12544222866020157857817),(1311,9335174031760842088664),(1312,1896066026362781764),(1313,633901773564576422045615988893),(1314,11363577188362316300317),(1315,544953148775776276),(1316,8523368657784919343254),(1318,9335178530960543547549),(1319,9335065929974743187604),(1320,9076770979996205965462),(1321,1121518367436087446),(1322,8117414155483744403489),(1324,1153058410180960472),(1325,633901773859782876769642258580),(1326,15385134050509878386741),(1327,8302007727800557535380),(1328,9076798002144061571207),(1329,1121518367436087431),(1330,9187519004481194483847),(1331,74357461301979076927676551),(1332,1121530463808921815),(1333,9261351019521152245926),(1334,1153060609539760344),(1335,1261025489527685137),(1336,12986944728738600050713),(1337,1040457422433755271),(1338,1855516035382657060),(1339,9003002018649833898131),(1340,138554573168781),(1341,1099005318040944804),(1342,1139534415481462938),(1343,123156577591392),(1346,1135039063399170237),(1347,9187469458837173674137),(1348,72845344589573134576918664),(1349,1099008066954502340),(1350,129757741613093),(1351,9445818463005751771311),(1352,74357424408491479600349390),(1353,9076798003793396162710),(1354,9335137994716412084412),(1355,7932955736241568268438),(1356,9335065929974743187652),(1357,1008928925903593630),(1358,9335178535360133562461),(1359,6247608631151459692987607928946708),(1360,819721108717895703),(1361,125359358943328),(1362,131957436039345),(1363,633901773564598946092073427101),(1364,8781690634858510205062),(1365,3320765255824324354092),(1366,9445872513898733871156),(1367,73753182900152591254454440),(1368,75566055071195379099197599),(1369,1040457421293019305),(1370,1842018980395655174),(1371,16108011641),(1372,15237433991081979469849),(1373,2793783),(1374,14020088513049064284205),(1375,13909236889828251287559),(1376,14462751817976295047214),(1377,1035928530951389208),(1378,1139536614974202029),(1379,544965794837348374),(1380,1139536614974324900),(1381,4501500984032693231654),(1382,9003042556543971393685),(1383,1720443784515035223),(1384,8892398122548000759940),(1385,131406002446470),(1386,9187519004480455884934),(1388,1139534415213011140),(1389,8523427204028507168902),(1390,1585320401323090000),(1392,126456051998774),(1394,116561924366501),(1395,210014103625815),(1396,131953610137654),(1397,41875671944170399535920279178701938843),(1400,29319771904421380357472300),(1401,123323420545420914286247968),(1402,1135000023151853592),(1403,28412966877248818111520788),(1404,11363649242107862130708),(1405,309517956776577237110430744620),(1406,7822122094977765023765),(1407,8744747577974843482260),(1409,3320796782121629925382),(1410,11437373172956055117849),(1411,73753182891143744275972293),(1412,1071983720276615337),(1413,117661570228361),(1415,1108016365720846471),(1416,11437445230550093045801),(1417,10330559516384411435016),(1419,15237433991081509568537),(1420,12618009843414642122777),(1422,116561924366485),(1423,30829748429675369062522886),(1424,15385134050510213890067),(1425,12617996332616565317651),(1426,28715308994614063085436932),(1427,9187491977934352736390),(1430,161082346160172),(1431,1711436585126027349),(1432,126457663250599),(1433,1585329197751697495),(1434,14130629346659406372886),(1435,11363649245956354228265),(1436,1531279404348096532),(1437,1387177408666705956),(1438,143617668984422448746939432964),(1439,7707625167041774001019491640000556),(1440,117661570228375),(1441,14647097629632178044934),(1442,15089828495700107870212),(1443,3763586205431351590988),(1444,14094852772111974023247),(1445,1783494178157273166),(1446,141304224686176),(1447,9445872508951536042180),(1449,3763586205429203845164),(1450,1540278906819895303),(1451,88521223381022),(1452,783720903834050715),(1453,626464157218668824716580651153),(1454,123705863938078),(1455,123705863905308),(1456,75566903486297736943493277),(1458,10847144917140509089798),(1460,1842018978516606982),(1461,73751153519583464705466516),(1463,11363685274753373192237),(1465,141303419248764),(1468,4021664959535279095836),(1469,1139536614974136489),(1470,9076883578784056729766),(1471,1013432526336262303),(1473,1062255322732092060519150829588),(1474,11474266673745844420628),(1475,9335178533710396661980),(1477,121510263562372),(1479,623995533130296754882104098980),(1480,73752924623208215871783044),(1482,1720442132025958439),(1483,623995533130296754883110994052),(1484,76473819464168312482922665),(1485,1261021641035644935),(1486,127004733988935),(1487,26297272802364132197343252),(1489,5071218964876397398796687138766994),(1490,1396207697397170198),(1492,594281042772498319145079922838),(1493,77380144799410672119685280),(1494,66499000473372251483439244),(1496,9335137994716412084388),(1497,72846303851796762539057302),(1498,1085491219885859022),(1501,4575076290594685100060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2639297,get4 s2639297 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2639297 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ba0c4c1891009 0x6260c482fd8fae 0x62217fc5671021 0x195a0c4c0e3169a) (w 0x2df42a1894f0b66 0x236a1c9c5e50bd2 0x1ec425c839308ae 0x11940f8875b0c26)) (q (w 0x17ec27e84150c1a 0x19bc05b80ab0fce 0x16ec409439389fa 0xb2402783930fd2) (w 0x1f7402c80e30312 0x107c11e884881c7 0xb1a0c4c241116a 0x2c62071c0e3052e))) (q (q (w 0x214414886d10072 0x1b42120c4d101f2 0x214407c829103fe 0x184c36d875a83ff) (w 0x39607280e2858f 0xe6c198800700a9 0x16042bd82ab079a 0x1cfa02ac25516fa)) (q (w 0xaae333844b12d6 0x209c164c56b0fa1 0x38c02c80ab0556 0x1594406439381ca) (w 0x10541c987d90b2e 0x18142f88611009e 0x27321c9c0e501c6 0x59c3cf43c781ca)))) (q (q (q (w 0x198439581f50da6 0x59e26880b710f2 0x189c11a877f1371 0x2b410189530e92) (w 0xec43cf84230cea 0x18cc02e834f044a 0x134405780bb016e 0xd9c095847b0b56)) (q (w 0x134429b85050a12 0x8962f88256815b 0x41e08381571765 0x55e3cf87870f6a) (w 0x1eac3e081070f19 0x3cc26281570aca 0x2b423d83af01ce 0x1cbc11285050a12))) (q (q (w 0xb0c2cb81670d36 0x13441e385ab0cca 0x38c2f884150726 0x2b60728059016e) (w 0x1fe2072c8771021 0x1ff2056c04f015a 0x16405580e30556 0xccc37c89ce820f)) (q (w 0x6141ab41579632 0x1b1c017833915aa 0x55c38f86eb053e 0x1ee45ad823503de) (w 0x4942c5819f0f12 0x2ccc284847b032e 0x3e40558415077e 0x90439784c50dee))))) (q (q (q (q (w 0x200c268853703fa 0x273413180af0176 0x214443c8188824b 0x38c092810682af) (w 0x152083c0ad00b2 0x181455389e703de 0x199425c82030b46 0x41c16187a50be2)) (q (w 0x16405b80e30156 0x13c3fc80ad052e 0xf8420f40558fba 0x1e4a056c4db00b3) (w 0x1a4c06440e380aa 0xf8c59140c9865a 0x4960d58b5a820f 0xd9c28489611381))) (q (q (w 0xc340f1894c82cf 0x6262b38826830b 0x197c478861f153d 0x1f9c4f187b8844b) (w 0x90643c88510362 0x38c33482b50629 0x128c5da425788e6 0x1134255851f073a)) (q (w 0x9043ad42ab8cd2 0x11cc155861304ae 0x9063fe880501c6 0xb2212bc3311531) (w 0x28fc4c088270582 0x38c2fd8241089e 0xaae2fc8a208483 0x90602782410ff1)))) (q (q (q (w 0xb2609389ad1469 0x2384428886d0505 0xc56093869d0d36 0x21ca1a7c57b155d) (w 0xe4e18780ff12e6 0x193c51c8a0b0811 0x178c32843c78bf6 0x21440ee8ab8879b)) (q (w 0x1a7434d88e110a6 0x104620289a483bb 0x176c2ef8617078d 0x2d3c31580fa878f) (w 0x18ac50a4413942a 0x288c2d0840501f6 0x17ec51f857b1452 0x115e5d28546880b))) (q (q (w 0x3e426881dd12ad 0x1e74547821883bb 0x15ec2f1862d16f6 0x11ce05b8a3488cb) (w 0xc521c9c4e30725 0x15843ff431581e6 0x17ec51b82568943 0x119420942578956)) (q (w 0x119604d80e08827 0x231c37a85e31261 0x95a259c57b142a 0x17ec43a83750bca) (w 0x17ec52d42578956 0x79c40143758896 0x13c617c85fc83cf 0x1b5227dc2050df1)))))) (q (q (q (q (q (w 0xec41ac454b8616 0x56c08985010772 0xde44cf816702a6 0x23a451a82810032) (w 0x41c3b187350d12 0x1d6c42882630202 0x54e30987650dd6 0x56e1dc848f0a15)) (q (w 0x3fc433872511fd 0x15b43e5448f861e 0x165e08380c88ad3 0x23a328c4e3091d) (w 0x41c5a24677807e 0x1a4c43681008d27 0x41c3b286eb06f2 0xef2083c75b10a2))) (q (q (w 0x167a1dec87910a2 0x2d6a2cfc65b047a 0x1e943c480d500ce 0x19e23d81af0f72) (w 0x304112830d02d1 0xd6408387dd02a6 0x1a242bd82bb0d9e 0xd9c3ad88790eca)) (q (w 0x120423d85090762 0x41e3b187350a0a 0x54e199841b08ad 0x5a605d80af06f1) (w 0x19a0d7c0e30f2d 0x15841e087ff020e 0x141424785690bf6 0x1cd42688509075e)))) (q (q (q (w 0x184c2b388030ec6 0x19e2aa81af0fce 0x19c091805509a5 0xddc1b9852c80cf) (w 0x6be0fe88bc820f 0x2002033c0670ad2 0x155403387e7058e 0x56452687a480cf)) (q (w 0x1d94344828105c2 0x14d413186131186 0x14b40df83250fba 0x15ec2928a2116f6) (w 0x19c0d785fb0942 0x38c45484d30ad2 0x134c2b481fd035e 0x19c16387e680cf))) (q (q (w 0xaec3cb406789a6 0x19e033855682b3 0x6be278825504d1 0x12841da82b501c5) (w 0x2adc033856909a6 0x19c2dd8568844b 0x4641564067844a 0x12ac2098b86844b)) (q (w 0x2adc41582698cd2 0x155403388251436 0xdce1d38190858f 0x9060338241058d) (w 0x1d6a1bcc0671545 0x7e411243af913e 0x104e10b84f0844b 0x1514585828f0419))))) (q (q (q (q (w 0x6bc3ce85a3078a 0x27142fd865309e2 0x19a425582f90826 0x178c5be85fc835f) (w 0x104c4e281af0bb6 0x90433484ab05f2 0x20b41bc82c7082a 0x14ac14a41af8fa6)) (q (w 0xde60338a7e85f3 0xde412083b50311 0x19e16381af00ce 0x29aa0c4ca950fad) (w 0x14945c3857b047e 0xb1c49c87d70cd2 0x19c12084ab035e 0x6bc03384ab0312))) (q (q (w 0x62413485568313 0x2012033c1af00ce 0x153c3ff41898cca 0x1f542ac818e835f) (w 0x8fe0338a16831f 0x1f42120c67301c5 0x902134c8230aca 0x272c30286650392)) (q (w 0x1bba0c7c18f047e 0x11b425e423f8bb6 0xf9421f84328483 0xde62d08932858f) (w 0x10121dac92507ed 0x2fc09344058cca 0x1244175885a8837 0x78c59e44578342)))) (q (q (q (w 0x2d2c24280c883c7 0xa7a064c99f133a 0x2bc05d81e3127e 0x174c5b041e384c6) (w 0x150402581fa88db 0x241431e44818a86 0xbac06184950506 0x1a8c4738b82890b)) (q (w 0x30c47286e2891f 0xb440b2814c897b 0xf5a295c17f0142 0x14d61ae835f0946) (w 0x182c50745bb9026 0x5fc1eb8a93170e 0x16ec027881f14fa 0x145c315835d06be))) (q (q (w 0x16ee24f851b0366 0x226c40d854d1031 0xd7c1eb8a3f170e 0x18ac24f85f106ba) (w 0x22142a6880e8ba7 0xf5c29a85ab147e 0x17c4319835d06be 0x17c432785d3009e)) (q (w 0x6cc28b862b0b76 0x1d622ddc49f0a36 0x13c03383d7170e 0x127c315835d06be) (w 0x1a4e2b088188c7b 0x182c598824f0431 0x1a4c1af8a93086a 0xf5c5c385bd0b6a))))))) (q (q (q (q (q (q (w 0x52c0bf81830302 0x16ec31e835d06be 0x8bc28b851b0366 0x18ac24f864f0ca6) (w 0x52c53e87fa8297 0x146c0d985bb0c7a 0x1a4a0a5c49f0a2e 0x17e423c817f086e)) (q (w 0x18f40a585d10bae 0x145c31581b30b76 0xd1a0a5c49f0a36 0x14ac0a684350016) (w 0x1744548417f85a2 0x2b1a0bfc17f0ca6 0x7843ab876904c6 0x195420985b51552))) (q (q (w 0x14ac088814d12f6 0x2a4c53080e70142 0xfac53e817f0c16 0xf5c5c381b70296) (w 0xd7c28b851b0376 0x1a4c1ae849f0c56 0xd7c0dd83d7170e 0x146c28b862b06ba)) (q (w 0x862088c04f093e 0x298408f8347131e 0x17442c18a930866 0x5944bd86530caa) (w 0xd7c1f58a7d0292 0x18ac0a3814b0a36 0x13c3494147893e 0x52c28d81bd028e)))) (q (q (q (w 0xf443158b870222 0x2072088c49f0a2e 0x59602781498ace 0x195410a85f90b19) (w 0x284295814d0ca6 0x29f40bf860b1526 0xf5c0dc816507d6 0x18ac1ae835f0222)) (q (w 0x52c24f851b0a2e 0x16341e881bc8223 0x194c32a82150bf2 0x2a4c050852b029a) (w 0xd741af817f0c16 0x127c28b851b0c56 0x28653e83eb0296 0x2840dc814707ad))) (q (q (w 0x145c28d835d06be 0xf442e940a1893e 0x25ac2a8881a828f 0x8bc0a3858d103a) (w 0x207c2f886530c9e 0x145c315835d0142 0x51e088804f093e 0xb0451f8a070f9d)) (q (w 0x2e1c40f88190be2 0x182c0988a92829b 0x5341f58a7d02fe 0x51c0db81bb07ae) (w 0xd741af804f0222 0x127c28b851b0c56 0x1d6446641118296 0x2e1c549852b0ca6))))) (q (q (q (q (w 0x5fc29a83d70c16 0x29f405081b70376 0x18ac1ae835f07d6 0x52c24f851b0a2e) (w 0x19c3fd40a18222 0x44405081478ff2 0x11e41688162829b 0x127c31583e7149e)) (q (w 0x1dfc424842482c7 0x5f435886b3125e 0xc3c27180ff066e 0x11e43f4880f0272) (w 0x18742ef86090c0a 0x58c3dd88091026 0x2840a688cd0ca6 0x127c28d81970c56))) (q (q (w 0xc5a050c1110296 0x6743c440ff8496 0x16c3c541118f72 0x14bc11487008273) (w 0x5bc01080748297 0x3f44cf402182e2 0x28627480a081fb 0x2f4096801707f9)) (q (w 0x1cc445287390d4a 0x58e1758472829b 0x5964568b9d0839 0x4e0958013024d) (w 0x8320b8c66f0ca9 0x5f60e98533003e 0x7020bfc6051265 0x11fc1ac418185d2)))) (q (q (q (w 0x67626388ac8307 0x29620d9c9ab0f9d 0x8ac4d241b78cd6 0xaaa0ddc5f30a66) (w 0xdc424c41bd8af6 0x8a628384e68383 0x98c05a80c50d31 0xaae05a8b428457)) (q (w 0x2d4160c3df07ed 0xc5e1d3819285a3 0x14021b8c30f1621 0xc2c4ed43d793fa) (w 0x10960d188ba8827 0x11ce18e8573108d 0x1c4a23cc99b0eb9 0x184c3ae88a510b2))) (q (q (w 0x19b452c44998912 0x10be2178a2689cf 0x1ca2283c30f0ec1 0x127428d452b8c0a) (w 0x70e0e18344893b 0x14d6223810d11d9 0x11ca2a8c4830c71 0x2f433e44738926)) (q (w 0x91c2d440b18162 0x63205ec5470a82 0x21e40ce418d8882 0x15ce2748a60833b) (w 0x19d2210c5c90841 0x10bc32c4583815e 0x2fc18a442f87b6 0x12f617584bc862b)))))) (q (q (q (q (q (w 0x21a2c6c33d06f1 0x14b2043c08f0742 0x13cc54943a18afa 0x6361f2818c8b77) (w 0x3ea2dec2130b51 0x280c21c84670746 0x10ca1d1c60b07ca 0x10e630585410752)) (q (w 0x17461d283a90869 0x174e02880370255 0x1c5a023c04713f5 0x2eaa2efc60b067a) (w 0x14f40ba463d8952 0x19ac28b416d82da 0x17cc53d453d878a 0x1a6627980fa8d27))) (q (q (w 0x180c1f480d10819 0x172c2e6888e8d63 0xd6c1af84c08d67 0x2c5c46584228983) (w 0x297a368c0f910a2 0xe6c21a46d3864a 0x13b41ce85170262 0x34e06981368263)) (q (w 0x21fa1cdc24d00fd 0x26dc501443580ba 0x38600380e08dc7 0xb3223ac4750485) (w 0x2102166c30b061a 0xcd458c46f7966a 0x134407c86f6866b 0x150c02581c28dff)))) (q (q (q (w 0x1c4e302852502fe 0x15042a1804b12e9 0x17bc23b86308e2f 0x20c4ab44778486) (w 0x50c0b540838b62 0x10dc23885ee8b63 0x17ba04fc09b013e 0x103c23583a30146)) (q (w 0x17fc1f2809f081a 0x163204fc5250c16 0x15f454543a38c16 0x11ae1b080fb081f) (w 0x267a1cdc3ab0735 0x2a4a2c6c05700a2 0x1c863038449021a 0x181c22083e50865))) (q (q (w 0x184c51783ae8867 0x194a1d7c30f01e2 0x1422391c6570b66 0xeba392c4d9033e) (w 0xd6c54d43af89b2 0x167e2cf865e8e53 0x1cae26a83b10a01 0x32399c3431491)) (q (w 0x1cde5318a530136 0x29c2394c7290661 0x12944d3473b89b2 0x38600580e08e7b) (w 0x29ba39fc4a51759 0x27c40b3474b8346 0x28e439b89f482cf 0x135a3aac3e50882))))) (q (q (q (q (w 0x24944af43b18762 0x1ce434480c309af 0x16a23acc731114a 0x14945bd47618496) (w 0x941bf832e8f0f 0x160e05d8582804b 0x230a1dec4d10779 0xa2614480bb002a)) (q (w 0x217c2a2812f0559 0x13da097c60d03e2 0xaa41c243ef87de 0x213c12582ac870b) (w 0x1c2a27bc60d03ea 0xfb4005852515a6 0xa3c5c885328f17 0x24300852512c6))) (q (q (w 0x1e361f683e90bca 0x1e34153878b0a85 0xd123c5c5250c1a 0xab41d2878d822e) (w 0xb64005870b0a86 0x1494136878b0bde 0x2b323c7c6010c1a 0xe14068879d8526)) (q (w 0x18343c582430f1e 0x2b321c2c6010a4a 0x14bc117829501a2 0x14940fa821903aa) (w 0x1e2e1c2860104da 0xa4c297857f0ec1 0x26c27b82ad0432 0xe941c2860104da)))) (q (q (q (w 0x14943c585430e16 0x8bc14a409b8c1a 0x8be30081d50a5e 0x8bc10c878d09ed) (w 0x1c2c2a183a50136 0x183400583850f16 0x246a04dc26d0a4a 0xd7c14a821907e2)) (q (w 0x14bc1a28acd0afe 0xe16300800703b2 0x1bbc3918b8b0a59 0x13dc2d489390af6) (w 0x1c2c2a180490682 0x1804136860d03f2 0x26c0068525158a 0x21e45678a7e8ddf))) (q (q (w 0x201415786130eb6 0xd1438547238ff6 0x24e40fa884f0b4e 0x1c0ec8acd052a) (w 0x180413685250dde 0x1c8e39188070ddf 0xa542c782f30431 0x14bc5668329045e)) (q (w 0x340ec83850a66 0x150c2a0884f03f2 0x180413685250c1a 0x2b3411743858136) (w 0x1804136852503aa 0x16cc2da85168f17 0x11a41ae832f0a5a 0xb642f783f108de)))))))) (q (q (q (q (q (q (q (w 0xac415684550e46 0x1c2c02487a10566 0x9b4292860d03f2 0xe142c9809b0c02) (w 0x1e2c10c809b001a 0x11bc23485168f1b 0x16cc2da85ef06c2 0x11542c782d30b42)) (q (w 0xacc19482950e46 0x764299852f159a 0x183410c878d0562 0x164c300826d0a4a) (w 0xac63c586ef070a 0x169c27b8b410e15 0x9b429282b103ea 0x180450e42b1870a))) (q (q (w 0x3ec1d083608567 0xab416c85ef07ce 0x9b429f83450092 0x263c15982190c02) (w 0x168430682b10a4a 0x11560ec800c870b 0x1a34006446f83f2 0x11be0fc846f0a7f)) (q (w 0x149404d83850a8e 0x14fa1c2c60d0562 0x150a29fc00d03b2 0xac404d852508de) (w 0x13dc3d0446f8c1a 0x14fc0fc870b0092 0xac404d826d0a4a 0x7e6237838508de)))) (q (q (q (w 0xac6292809b0a7d 0xe1630683430ea5 0xd8417985a10b1d 0x274c19482950a5e) (w 0x1804292800d0052 0x11be23c86128053 0x26c401484550a65 0x15040fa878b0432)) (q (w 0x1804136860d0a8e 0x7e41c282b10136 0x191c2c740298a4a 0x8642f781f516fa) (w 0xa541b089b107d6 0x14cc2978acd0652 0x18343c5800d03b2 0xac404d860104da))) (q (q (w 0xa419e8525070a 0xfac4ae402983f2 0x7d630682248137 0x7e63e6804f0f9d) (w 0x12f2112c0fb0a59 0x17fc112426d87b6 0xe0c1bf8a22844b 0x1e8410b86308563)) (q (w 0xb2e1658b7888ab 0x15ec545827d0379 0x11e6335896a84fb 0x2bc227bc5ff1461) (w 0xd9c282850908fe 0xa745b2829e86cf 0x210411e88ac8a0b 0x1bbe2f88a3e8a13))))) (q (q (q (q (w 0xdd2385c4f30e41 0xfac2b943758cce 0xe862f983a08ae7 0xd3a390c3e70e79) (w 0x17cc259434f8bf2 0x1c8e2ed8b988967 0x4c221cc33d0871 0x18541e34131888e)) (q (w 0x14ae292852a878f 0x18563cd80bf0fc9 0x8c0b6822702e9 0x29e457f816c844f) (w 0x39c2ca87088e7b 0x61c468875d0612 0x16561ed86130c42 0x3cc4648bb30f8d))) (q (q (w 0x23ac468831b01ce 0x13c559833303e2 0x16543de8b468ea7 0x21e4573875d0c42) (w 0x1d6c428841d09c2 0x12f220ec3db0c26 0xabc30a45958d66 0x1e2e2aa87ac8d67)) (q (w 0x1f8c45288b90f05 0xbf430983070eba 0x125455b882d0c22 0x7441cc8b6a8f1b) (w 0x98413187e30c02 0x1e3e416861105fa 0x1b3c5a5813b0225 0xc2c29187050d52)))) (q (q (q (w 0x9ac3c7829b0e12 0x149c1ed81e103de 0x23a43ae86210a6e 0x184c3b286eb0446) (w 0x105446a8ae91202 0x20b4292861105fa 0x44e027883b156e 0x2e3a09dcb470e11)) (q (w 0x84c300878303a2 0x4ec131878f0fc6 0x2ba4089816509b6 0x149c17e841511aa) (w 0x2adc29b882d0a4a 0x1ef4308878d0446 0x21e45a486210eba 0x20ec309875b10a2))) (q (q (w 0x2e42089c3db009e 0x1494300878303a2 0x2ba408c8ba884d7 0x1f8c09d826104c6) (w 0x138c26d82f504d6 0x44c00381f302ca 0x1ef442888791692 0x1884309875d0eb6)) (q (w 0x2adc41d85270a6e 0x13c1f982fd105a 0x23aa089c3db0c22 0x136c1ac8b03156a) (w 0xf6c0b287bd1692 0x21443ae82670b96 0xbd6309875b10f2 0xbf657a86b30ea5)))))) (q (q (q (q (q (w 0x13c17a87f7056a 0xbf217ac1f3005e 0xccc2c982b5083a 0x13c5598b090c1a) (w 0x1b3a17ec5270a6e 0x148c35f816509b6 0x1ef4384885110f2 0x1884309875d0eb6)) (q (w 0xbd417e87f702cb 0x14dc08983db009e 0x59217ac1f30a4e 0x23aa0b2c53707b6) (w 0x1b2417680030d56 0x1d94375875d04c6 0x184c3ad88510d7e 0xf4448c42ed87b6))) (q (q (w 0x1ecc0b6807504be 0x30c23d81b100c2 0xfd446480ab0c2a 0xd8c18e832f11d6) (w 0x1c1c52e862706b2 0x229442886bf05da 0xfcc309875d0eb6 0xbc003811307b6)) (q (w 0x13c3e381fd0a4e 0x149c29b81650696 0xfcc003826b03e6 0x9ac3ee82f504c6) (w 0x1d62b4800707e6 0x1d3c2cf84db06b1 0x1d603a84a082cb 0x9ae3e982bb0ed1)))) (q (q (q (w 0x1d144ad8abd0af1 0x31405a8ab50192 0x16ac13580c98c42 0x1d743de88590226) (w 0x214443c8b490c42 0x13c3b786130eb6 0x9ae2b0879507b6 0x234409d80971605)) (q (w 0x23ac1fb83490906 0x15843de88a507b6 0x25c5b4826a812f 0xf6c4288b4902ca) (w 0x1d743de875b10f2 0x13c3b786210c26 0x4ee08985ab0a6e 0x23443ab80f71241))) (q (q (w 0x158409d833916aa 0x1f4c309875b10a2 0x15b4454413b87b6 0x1d420a88d50f22) (w 0x2d542b4813b0a4a 0x184c3ad885107b6 0x3dc19c88d080eb 0x25c3ae407580ea)) (q (w 0x21e44288b490c42 0x25e1ed86130eb6 0x14dc04b8b6902c9 0x1d6c43c88511692) (w 0x1d7431087bd07b6 0x1d408985ab0c26 0x25c064888a84d7 0x21445a4856d10b2))))) (q (q (q (q (w 0x1ef41ed875b10f2 0x16ac309875d0c42 0x9ac3c985270a6e 0x1d6089813b00ea) (w 0x201a064c93502c9 0x1f8203ac04f00ea 0x25c1768b6902b2 0x3242b68a1b16aa)) (q (w 0x2d24310875d0f7a 0x184c3ad885110f2 0x1d4027886507b6 0x44e08985ab0aaa) (w 0x286c0898ac315c1 0x25a09dc0750aaa 0x4ec05f848f01ee 0x44c57082af0fc2))) (q (q (w 0x184c3b18a1b0aaa 0x1d603a804f10ca 0xba448b821d1281 0x1d7442c87650d12) (w 0x3de244875e812f 0x4b409580f516d1 0x13544f883590b1a 0x4ee1dc84868227)) (q (w 0x20143fc80750ff5 0x596175843a82b3 0xcac34985591049 0xd041bc426b83b2) (w 0x181429283a106c2 0xbb60678a768577 0xbd60278067101d 0xbf61c6838b1159)))) (q (q (q (w 0x86204bc0970c25 0xd262f582730cf6 0x12720a2c1a90289 0x22643a041a989d6) (w 0x156441b438b87b6 0xee629d88b4871b 0x1a6c35287390779 0xd6c0038b96877b)) (q (w 0xfd629280bd13f6 0x14bc01281cf02d9 0x14942f9873d1446 0x19c40a98af6883b) (w 0x114127443b970a 0x2c0a243c1f70a8a 0xff41fb83dd07be 0x8c41c18590893b))) (q (q (w 0xe0e26885088463 0x29a2193c3270815 0xf6452044d58be6 0x5ac31a8aeb0ee2) (w 0xca42b78a8508f6 0x14bc20e831b004a 0x1b8c0e98acd0d26 0xadc3038633035a)) (q (w 0x107629285f3088a 0x148e1f2873713d9 0x1646585803f13f5 0x1d141ac8579165d) (w 0xb2e16586388af3 0xab22e5c5ff1441 0x70448b461590be 0xd262ec83488c4f))))))) (q (q (q (q (q (q (w 0x2da22ecc0250465 0x1634096812b01de 0xec40748359133a 0x18d2074c4cd0276) (w 0x3be246850106d2 0x44a074c19f01d1 0x15843a1413b92b2 0xec607a8b9a86d3)) (q (w 0x1b8c162806501a5 0xc5c1e140d3821a 0x18bc16f42c5821a 0xdae1b5836c862f) (w 0x2052159c5250565 0x19a447a436d8916 0x16364608658899b 0x1d0a354c4a510dd))) (q (q (w 0x19741ca88cf0b32 0x8fc3b046ab9082 0x9d408b8679152e 0x1e1c0a38a73001a) (w 0x17fc58485250c1a 0xab20a3c7f91412 0x29cc0068275022e 0x5944a341178c1a)) (q (w 0x7d402282610326 0xad43c98adb0232 0x134427187fd0f72 0x197418481170ff6) (w 0x1d9434486210cb6 0x28242c9875b10f2 0xe940a388070ff2 0x6743ad41199612)))) (q (q (q (w 0xa43ee86130232 0x4664038b090b26 0x1494109867b0ef1 0x6762ff846a828f) (w 0x6741f3862f0d01 0x51c29287790432 0x46440241478bfe 0xa415a82b701c6)) (q (w 0x92c08b87fb07e6 0x282458483a5028e 0x4660878732822f 0x180c3588a370019) (w 0x7d629d8b18828f 0x1c4211fc48907ed 0x16dc1104261817e 0x11ae4f4898a8443))) (q (q (w 0x210a29dca2d1315 0x2c922dbc98b0dce 0xf7400b836501ea 0x49c285812d07be) (w 0x2e41ea8a3d0dc2 0x1d9435281a10916 0x1d8c39a875d114a 0x99c59043658c26)) (q (w 0x1f743508afc84cf 0xf7e05f89a887ab 0x15bc285c31b1519 0x245c10e82868cf3) (w 0x12443d3421d85d2 0xbd440d42878912 0x1a2c378831085eb 0x14bc192858e8cf7))))) (q (q (q (q (w 0x1a8629285f30d26 0x1e841fa46b383b6 0x14942f986050902 0x285235fc96b0cd6) (w 0x1b263c3872304fa 0x1712367c27d0965 0xac4b446e18e2e 0x1bc628a86e08dcf)) (q (w 0xcbc29781d90e01 0xd141ad89370b1e 0x150c2a0821303ee 0x1b3a388c5250902) (w 0xfbc1b046cf8be6 0xcac1c08a2287df 0xa9629282a5127a 0x9722c7c58f0e01))) (q (q (w 0xd3e01482b7069e 0x8642be82731365 0x1b742e147238e02 0x1c8c2bf81d7134a) (w 0x1e4c22980bf1332 0x17cc302896b0572 0x1fe44c780290fba 0x14941a788070c42)) (q (w 0x9d41f68a3283af 0x1b76292838513a6 0x1fec1ed8a3b159d 0x8541ae86310dba) (w 0x1c0418d802b065e 0x75c2d989a50a5e 0x16842c984fd0be6 0x12240148525143e)))) (q (q (q (w 0x75e3fc834f100e 0x260c18280f30f71 0x90c10c4631832e 0x101c0ba816f00de) (w 0x101e2f986ed0376 0x101c170893b155d 0x131425287890c62 0x1a9442c87350f4a)) (q (w 0x1e043bd877f08ae 0x11043fd8acf09a2 0x1f2c2c985f30c0a 0x287c2d0819d07ce) (w 0x101440386210fba 0x19dc00644078a4a 0x129417687890c62 0x1a9439a87a5098a))) (q (q (w 0x13443c0877f08ae 0x274a22bc621159e 0x115c3fd8385013e 0x2694297814b0656) (w 0x101c4b585b30b72 0x10140ce8793100e 0x1f7430281d70572 0x8842d0898f0b26)) (q (w 0xadc3e585f30052 0x52e3f38525143e 0x52c40182b71309 0x1114050414b8fce) (w 0xca41b041d78cce 0x38c33388168653 0x12cc208834e880b 0x1494332857b0dde)))))) (q (q (q (q (q (w 0x101e22587fc869f 0x3cc02e80bf114d 0x1e4c3fc87b90ff6 0xde2208c7dd0f96) (w 0x5b41c7850d06e6 0x16543d289470286 0x1f743fc87fb07b6 0x18bc4b1437382ee)) (q (w 0x1044189837288af 0x8643fe8451088a 0x15bc2bf8023004e 0x181451186930376) (w 0x201c292898f0052 0x170a011c407069e 0x1c4a0ddc52f0dce 0x111428885150b6a))) (q (q (w 0xa9c22b43138cd6 0xc0c1d4854706c2 0x5b428e87130386 0xa429285f30c0a) (w 0x138c18a416d800e 0x1e4c3fc87b90ff6 0x1f741708303035a 0x19fc3d241c3832e)) (q (w 0x1e4c3fc87b90ff6 0xe9c2a182a9032a 0xb6419483790b42 0x17cc29284750c5e) (w 0x2c9c37c42a98c0a 0xb7c1f882a706be 0x70c0b982a91466 0x11441a7816d0a1e)))) (q (q (q (w 0x241398b1d004a 0xc4c2be832f000e 0x6ec2bf821908ea 0x11144c780290cd6) (w 0x5b630285f30a4a 0x70e31784691465 0x130c34082d302d5 0x5b428981c307e2)) (q (w 0xcbc139800908ea 0x15fc2be8219163a 0x111433580250376 0x263c01485f30c0a) (w 0x8c3fe834f0a4a 0x6dc3fe4023880e 0x1f9c2f989cd0046 0x8e3f382b70296))) (q (q (w 0x1f2a08dc11b0e65 0x8c4d5414b8abe 0x5b615b87ca8047 0x27e2011c7e70046) (w 0x237c51b41bb80b6 0x168419e854484e7 0x5ae120816a854f 0x16a44fd835b124d)) (q (w 0x2df2120c5250f42 0x34414a42a983de 0x132402c40d184e2 0xf94220840880b3) (w 0x237c19342b78bea 0x53c59f42df86c2 0xa6c01b822a8627 0x28ca115c263053a))))) (q (q (q (q (w 0xcba14dc62d04ee 0x3f414e43158012 0x2d4062822b133a 0x1cd41fe89df0e56) (w 0x1dfc37588a50646 0x98c32e87810ef6 0x2d618f86210912 0x1272062c6111251)) (q (w 0x1c1c3828ab51696 0x1c4a07ec8a514ba 0xa5c30286e10a22 0xc8e4b585250046) (w 0xa5c0db85f70585 0xb1428d43278046 0xb160d8853509de 0x1fec027818f0ff1))) (q (q (w 0x1144443896b058a 0xf2c4d742c58ffa 0x147c1ce84eb06c2 0x6044d1434f8a36) (w 0x1a7c13181c51162 0x1c34344885116aa 0xd3c23d89930e2a 0x1ffc0d8802312ce)) (q (w 0xd3e1ed845112d6 0x1fe42fa81b713fd 0x1f2c4b587ff069e 0x19ac4d7434f88a2) (w 0xd3e3e587fb069e 0x14643ff83291445 0xcf400683610aca 0x14d408a84ef0686)))) (q (q (q (w 0xb14403834f0e16 0x1ff43dc84510362 0xc2c186830f0f96 0x1e4c06283090046) (w 0x7960f289a2822b 0x95e25582570a3d 0x26d20a5c0c50295 0xb1638b84810426)) (q (w 0x2be40c08b3b03c9 0x1bac3448185129a 0x146a0c2c1c504c6 0x7963d28b5f071e) (w 0x39c21b826d0ff5 0x2cdc36c8853053a 0x198c26381e505d6 0x164c2d081850f02))) (q (q (w 0x17542eb87f9058a 0x200c33581b7113a 0xa5c30285270296 0x98c3198451022a) (w 0x1ff406287cb0046 0x9c113414b8f26 0x1a4c3d28b5f03b6 0x15bc1be8381090a)) (q (w 0x1afc10987010b1e 0x9ec319829707e6 0x14942f9802304c6 0x2b2a013c45108f2) (w 0x14ac24081e10b26 0x1fe415286b30426 0x1ffc2928479004e 0x8c14b86050296))))))))) (q (q (q (q (q (q (q (q (w 0x9ec3198451022a 0x18843c987fd018a 0x25b2013c7930d3e 0x95a08ac96b0dde) (w 0x4ce22883750266 0x9c40388890229 0x1e4c3fe84510f96 0x4640064027818a)) (q (w 0xf944fa8a390196 0x235c32887b8822b 0x3144c2403f807e 0x4d4113414b9006) (w 0x247c3d281b5011e 0x88437a8263100e 0xdec0df82bf0fba 0x15f420782b10a5e))) (q (q (w 0x8c2f985251452 0x52c1e78027018a 0x4d44b287fe826b 0x342f4803e826b) (w 0xbb420682df0ff6 0x1e9425b80d5022a 0x201c13181c5123e 0x674377869f0ffe)) (q (w 0x8c30285f5089e 0xf5a01fc35d06b6 0x1b8c11384c70156 0x1fec3dc8b570892) (w 0x122404987a512a2 0x6fc12e8807123e 0x2abc18d837b0782 0x15f420783290a5e)))) (q (q (q (w 0x25943ff85f30a4a 0xd6c011827b04c6 0x1fe409a878906ba 0x3143e5814b007e) (w 0x201a01fc69f004e 0x8c049c04f0126 0x28a42d08590826b 0x4dc2b287ff0a4a)) (q (w 0x1e9407380d516ae 0xa5c302887b0dee 0x201c34f80c50f96 0x113c32884d10dde) (w 0x1fec09a87f90046 0x13da06ac14b004e 0x11c41f3821504f2 0x16cc1b0800b0e02))) (q (q (w 0x149451485a105de 0x31401182970c0a 0x1f2c4d585f5004e 0x181415f8673018a) (w 0xfc3fd81350ff2 0x26aa0c2c14b004e 0x24443d241b58a4a 0x1dec0a28859038b)) (q (w 0xbbc56783610216 0x6d450f85930b42 0x1ee406a8309030a 0x1bbc34f88070ca2) (w 0x181409a87f9089e 0x1f2c0138023052e 0x1fec01f814b018a 0x3140da87ca81ab))))) (q (q (q (q (w 0x18d439587428217 0x1fe424480b501de 0x39c21b8467022a 0x216439a829d0302) (w 0x1dec3bf86eb0d12 0x215c26c830f0f02 0x116c38583eb0f72 0x287c2c985a106c2)) (q (w 0x201c13186210216 0x112415f86ef0fba 0x16ac01f80d5082a 0x8c30287cb0296) (w 0x10ca013c027018a 0x90201fc33d09ea 0x8c14b86050b4e 0x9e0138792816b))) (q (q (w 0x1a4a062c5b30cd9 0x1bd42de40d58212 0xb2a084c5f30e02 0xc3424486350df6) (w 0x1bdc3fc876b0e5e 0x3e431084d10db6 0xe9450f82688217 0xf9420583450656)) (q (w 0x344c380df0bd2 0x27ea06fc6b1057a 0xa5c30289870bd2 0x3406f82bd0046) (w 0x1ca415b40df8d62 0x4561f284330236 0x4d636d869b0609 0x8c0d9814581f2)))) (q (q (q (w 0x1f2c013858b057a 0x5143e5414b857a 0x7dc17b8175032e 0x17a4198837f0a8e) (w 0x52c06e89ed0816 0x9c01187fd0366 0x181406f8007057a 0x37c00381150bee)) (q (w 0x14bc32080c4822b 0x103414682931466 0x31629285f714b2 0x5162d080fb0575) (w 0x6162f6840305f1 0x6d620582930d25 0x19b417981850cad 0x6d4201822f0432))) (q (q (w 0x17942f683e7028a 0x5fc37c81f7018a 0x17dc52c81150a4a 0x3ec0da411581be) (w 0x6162c2812a82ff 0x6d607c8175032e 0x6d417b8b7d0cd9 0x12c3028a590296)) (q (w 0x100c1b0837f0bd2 0x1c7c352818f0bee 0x5fc13481b3144e 0x37c1a1834107ce) (w 0xaf41ec81150666 0x255a0c7c0270046 0x52c3e888170ae2 0x63c20580ab01ba)))))) (q (q (q (q (q (w 0x8c1ec83e702fe 0xd0419982bd004e 0x5fe06f81150686 0xd0c15e814b04d1) (w 0x103406e80df022a 0x150a0a5c5f702fe 0x5fc0a58525018a 0x181406f81150096)) (q (w 0x31615e89cc8097 0x1f742fb804b036e 0x17dc0db89cc8097 0xaf44e540df857a) (w 0x100414584f6822b 0x190c3248a230a5e 0x19b429285f70c0a 0x45606f811512d6))) (q (q (w 0x89410c828b0385 0x17dc2d185b31442 0x1ff20a5c2b30a4a 0x13040a5817f9452) (w 0x4543778a590d96 0xaf402580df0bee 0x280451941158fba 0x3410b827107d2)) (q (w 0xd842d08b0f0902 0xa5c30287d104d6 0x52a0c7c5250046 0x1ddc0c78a290b42) (w 0x37c15e85f714b2 0x52c2fb84e68297 0x45425c84a5096e 0x12e3ee804b01be)))) (q (q (q (w 0x1494388883f172d 0x31606287dc81bf 0x4560ec83290d25 0x1ee20a5c7770fb9) (w 0x16cc51081d90dc6 0x17dc52c8a2909b2 0x48c19387fd098e 0x1ff20c7c2bd004e)) (q (w 0xaf40138123064e 0x281452a87a4836b 0xc6c3fc8807086a 0x1f2c197837b004a) (w 0x28840ec8293051e 0x28a42c985b31446 0x9c377818f036a 0x63e2fb8a59057a))) (q (q (w 0x8c013810b0ff5 0x1f740a5818f100e 0x1ff406286ef0096 0x48c15e80c5064e) (w 0x5ba025c7dd004e 0x19440a8838f128e 0x20a085c7fb0046 0x1f2c3fc87a50172)) (q (w 0x86423a810b0ff6 0x181401185a10b46 0x114c3ce82bd0566 0x149402580270246) (w 0xc8a041c7dd0bee 0x8c14b86050de2 0x1a4a05cc66b0a4a 0x1c147852f15a2))))) (q (q (q (q (w 0x201c05c82ef0106 0x181433582bd0d9e 0x1f742fb8023052e 0x9c09184530a4a) (w 0x149406a40838096 0x28cc22a83f48173 0xd741f880b90516 0xbbc00585f701be)) (q (w 0x8c14b8525057a 0xa3c32a40d58c0a 0x37e16d8587095e 0x194c2d3862b06c1) (w 0x19145d1410b8bfa 0xa2c147810b093e 0x37c19786931446 0x2c00380d5158a))) (q (q (w 0x17dc011829705de 0x35615e86050a4a 0x37e3fc804f0ff5 0x7e4072804f12ed) (w 0xaf430d80d50e22 0x17dc01182970c0a 0x9c09184530fba 0x1ff2041c0830096)) (q (w 0x52c0258083088a 0x612041c04b080e 0x8c01380f90d36 0x20c01380230db6) (w 0x39630d854881ab 0x168c0a282f70d51 0x1ffc2928a2905de 0xa5c30289cd0aca)))) (q (q (q (w 0x1f2c0cb80dd0046 0x1054229819f0f72 0x1f7402584fd0246 0x2654013808301aa) (w 0x9bc121831681ab 0x51417b821907ce 0xacc51482ef0b46 0x181422081b30a4a)) (q (w 0x1f742fb8023052e 0x196a085c0830096 0x6ac042812d131a 0x131c27c81970156) (w 0x10f430f83b310ba 0xbdc2c985ef0486 0x26c41d183610576 0xacc10c85f704de))) (q (q (w 0x11c51485a30fba 0x9c09184530686 0xa5c04184fd0096 0x11e29286050046) (w 0x23ec3dc89eb100d 0x1be40f080470bca 0x9bc17b80230686 0x48c06a810b08a6)) (q (w 0x86427e804b004e 0x28a42d187dd0566 0x90c05440478106 0x27ec213842b001a) (w 0x9bc4d88115008e 0x8c14b86050432 0x1f7415985250bee 0x35408584530746))))))) (q (q (q (q (q (q (w 0x13f402580270246 0x1b2c0418a290b46 0x26544e687dd0392 0xd841d983a0808f) (w 0xbdc13782d71362 0x28a41d185a301fe 0x1bfc4d587fb0a4a 0x65c3e581c9100e)) (q (w 0x20c3ee85f70c0a 0x8c14b80270612 0x1a941b1813a810b 0x26c43c083610dd6) (w 0x23bc502865d04de 0x18843fc859301fe 0x11041d185251452 0x7243fd89ab100e))) (q (q (w 0x1f742fb86050f96 0x9c18480830096 0x3140428023052e 0x1f6a054c047132a) (w 0x2ae4072869b060a 0x3e426886ff08a6 0x31404280a9082a 0x8c0238309132a)) (q (w 0x12c3ee80270246 0x4d2023c08309fa 0x3e404180470b16 0x1fec3e58023004e) (w 0x86413789b0810b 0x16842d1840f06c2 0x1a4c0ea856b1006 0x1e943fc887f0636)))) (q (q (q (w 0x1744d585251452 0x11c3ee85f70c0a 0x2142208083004e 0x22ea023c7cb0096) (w 0x12e18f886306aa 0x12a023c995008d 0x104c011404b8916 0x27cc50f405d8b26)) (q (w 0x21600482788107 0x11c13d80550ff5 0x288a054c0270246 0x7ea062c525160e) (w 0x169c37c82050c52 0x9ec0118297074a 0x18ac27b40d5808e 0x161c1b040e587ce))) (q (q (w 0x3fe13c80e5044a 0x1be2085c3e90535 0xd442148589138a 0x17c41ae88f3018a) (w 0x17b429280a90882 0x9ec13c8009014a 0x2960118297008e 0xd842c3861b0c9d)) (q (w 0x2962f885e7014a 0x1a7447089d10ff1 0x1b43fc411584c6 0x4ee0ca81358f72) (w 0xefc0a088310f49 0x4ec3fc8803026a 0x9342158429001a 0x16a43b080bd14e6))))) (q (q (q (q (w 0x288c084831b0652 0x29404d83610b0e 0x9ec01380230c0a 0x17c45148441008e) (w 0x2cb204dc0a90a4a 0x1a2415182e705c6 0x25bc39c814d0eb2 0x1fe440187a50b16)) (q (w 0x86411a847b11ee 0x149c01181fd0f0e 0x110402380270136 0x21451940a58152) (w 0x1c042c3864506a2 0x16a405e8213084e 0x9ec01182970c0a 0x2a422085f1008e))) (q (q (w 0x28a404d80a50a4a 0x199436486ce810b 0x26e05484410be2 0x111404d80850ff9) (w 0x16a40bf40858152 0x26c0428217088a 0x2aec1fc40858152 0x253c0a18172814b)) (q (w 0x4d41df88310f4a 0x91c10c87f91006 0x2b341ad80c50b12 0xc6c3fe80250be2) (w 0xfb400681d30d26 0x2d401186f914e6 0x48c22283ff0a82 0x11042928605004e)))) (q (q (q (w 0x214023827b0152 0xefc21241098136 0x1fe44018789017e 0x42423d89750112) (w 0xc6c012801f0ffa 0xfb400681d30d26 0xe7c37c8023052e 0x150405a8a730756)) (q (w 0x9c091844507fe 0x110404d85250c0a 0x2a4042804704f6 0xf540d58138803f) (w 0x1a8c093812b017e 0xa7c0c886e9032e 0x10f416a80e7023e 0x7c121829b1466))) (q (q (w 0xeac10c8a730c5a 0x78412380b50752 0x31437c85410b12 0x26c042835b07fe) (w 0x48c14b86050a4a 0x8c023826304f6 0x110422285f1004e 0x11043fc401f8152)) (q (w 0x12ec52140858152 0x2fc0d0804a8113 0x2a422280850ffa 0x20a025c027008e) (w 0x27dc1b083ff0b42 0x111401381230c0a 0x1a8c3a540838882 0x7843c4829f0dd2)))))) (q (q (q (q (q (w 0x20c15383ad01ce 0x1e94253808906c2 0xb0c33280a904c6 0x11c13d8023052e) (w 0x4d402580270246 0x2a422084450ffa 0x1ffc01380470046 0x7e00f8529003e)) (q (w 0x1bbc38e404b94da 0x27c07d4083803e 0x2824042c2b7001a 0x10e416184b514e6) (w 0x101441183e50a4a 0x8c14b804b0cce 0x11c13d80270246 0x2c07f4089803e))) (q (q (w 0x2f42d48345042e 0x42c006400b8a4a 0x169c1a6821903e6 0x8c14b86050016) (w 0x7c377804704f6 0x2e50487870a4a 0x10e453984b50109 0xb0c504800b07ca)) (q (w 0x2243ff85251452 0x9c0918023052e 0x1fe400f804704f6 0xc6c052400b8106) (w 0x39c34981e1053e 0x174406a86f907b2 0x2fc131833d0872 0xb0c3c385250016)))) (q (q (q (w 0x11c13d8023052e 0x20e0138123003e 0x196c1fe84ff0225 0x1b7c08a887911ce) (w 0x27242e483dd0db2 0xd8c05c81bf1162 0xfcc131831b062a 0x340488593017e)) (q (w 0xb42f88aa502fa 0x2c5148083017a 0xb0c53985250c0a 0x11c13d8023052e) (w 0x7c37780270246 0x28c2dd8134810b 0x161c32083611466 0x341f680851446))) (q (q (w 0x2f4552802d02fa 0x17c43028a730106 0x149400583f30dde 0xa5c4b582c31452) (w 0x7c023827b0046 0xd32005c0270246 0x78458f802d846a 0x2c3fd40838a6e)) (q (w 0x11c091827b00aa 0x1bbc294400b804e 0x12c443800b003e 0x7e13b83ee8017) (w 0x205c3df84e30b6d 0x214c0a986d08097 0x98c21786590db2 0x2162db87b880ab))))) (q (q (q (q (w 0x1435382cf120d 0x3c407580f50022 0x4b4093890302be 0x124436f86a30d5e) (w 0x8c131816505d6 0x9c0d08047016e 0x288c4b34089900e 0x172418d84850ade)) (q (w 0x2dc24a84bd07fa 0x98c0b286df11ce 0x1fe40138023008e 0x1d52048c00b100e) (w 0x26e1f285df1422 0x1f0c19288930f81 0xd84254898b0812 0x177c04d84ef09d2))) (q (q (w 0x11c013802307ca 0x1dd43fd85f5036e 0x59436c88530d12 0xbac013802304c6) (w 0x201c3fe8091008e 0x110440b40a38016 0x22404880a30896 0xfc08f40898016)) (q (w 0x24003827314a2 0x48c01182970c0a 0xf9422085f5004e 0x260058806800f) (w 0x1cac22f831d1555 0x22b432e823f07fa 0x1b7c43c88e70e6a 0x26640df82850db2)))) (q (q (q (w 0x164c13082e90c42 0x98c2f985251452 0x9c24480bf0046 0xc3457d403f808e) (w 0x22b432e86350996 0x287c2c986210e56 0x24fc43840918046 0x15dc1ee899d1556)) (q (w 0x188439586350b9e 0x1dcc45287310dd6 0x71c13180c711ce 0x264438a86891392) (w 0x2442908489017e 0x2294398870d10f2 0x27240e388e70ee6 0x1c54344865905ca))) (q (q (w 0x9c24480bf1322 0xfc3ff80470046 0x46c042403f8012 0x148c06784c7001a) (w 0x17d4011804713da 0x1104013800707ca 0x27c46e82ec8123 0x10e41618a73001a)) (q (w 0xf9400380910a4a 0x1fe43d285f50882 0x9c0918023052e 0xfc004804704f6) (w 0x21544a340078112 0x1fe41c7851b032e 0x13bc042403f8bbe 0x175c01f8085898e)))))))) (q (q (q (q (q (w 0x9c01181b70cd6 0x14a43d28445008e 0x26a01fc00b100e 0x11c222803f010a) (w 0x2c40380270046 0xbb4006403f8ffa 0x13bc20e40859412 0xa5c22282c308f2)) (q (w 0x48c023827b0046 0xc4a048c621004e 0x53c2cc82e50d56 0x21643c0865908e6) (w 0x139426f88e1114a 0xc3c2db86e50dd6 0x1fe404887b91316 0x8c2938047004e))) (q (q (w 0x111423c88030c42 0x24425680848123 0x111453282c30f4a 0xfc2f985250ffa) (w 0x8c14b8007100e 0x11c13d80270246 0x1e3fd80890016 0x9c09182a10045)) (q (w 0x228a01fc04704f6 0x9c01186db09a2 0x10ea042c3bf000e 0x22607c8263017e) (w 0x28d402e82e90d15 0x1a7434d88e110f2 0x14143618583024e 0x8dc56a8543005e)))) (q (q (q (w 0x14dc582829f03c2 0x105402382630c0a 0x8c013800701f2 0xb44d040918a4a) (w 0xccc02e8421029e 0x181429286f90a86 0x1e044a986e510b2 0x49c057899f0dd6)) (q (w 0x1a8c009812b00a2 0x11c2d580910dd2 0x9c003802301f2 0x103425687a48027) (w 0xfa4006402d8896 0x1fe42f98a09005a 0x2ac00981f30ffa 0x23843518165024e))) (q (q (w 0x22404886e50dd2 0x8c07c82630c0a 0x21401f8027000e 0x15743ff8525008e) (w 0x24bc19a40138ad6 0x1df40a7847f119e 0x1cbc28080ef0616 0x1bfc1868acf0ed6)) (q (w 0xefc31086db09a2 0x8c0238a290b26 0xb63ff8027000e 0xba4172830d16a5) (w 0x123c02a8b9f0b9e 0x98c29b80bf07b6 0x25fa01fc62101f2 0x124022824b121a))))) (q (q (q (q (w 0x20c37c834d0666 0x3401781f3161e 0xb943d284ad05da 0x8c30282eb05d2) (w 0x17cc0038047004e 0x112c3e58a090a4a 0x14bc4a186e480ab 0x1760f08205053e)) (q (w 0x131c0df86d114e9 0x84c12581930d42 0x150c56a8049008a 0x15402e86f9069a) (w 0x19443dc803f0ff2 0x18143fe87cb0c42 0x3e420a800b04c6 0x9c00380470046))) (q (q (w 0xb43ff85250be6 0x4c0cb85ab0ad6 0x4e00588070aba 0x26840f189550e99) (w 0x255c016c0bb01f2 0x98c34d86d90302 0x9c0038023008e 0xc2c26886db0012)) (q (w 0x2400386ff061a 0x141201fc023004e 0x15c028874d12aa 0xe1c4a5404581f2) (w 0x2b3c06481e10b26 0xbc19c877f12fe 0x26843a6899f12a6 0x3e420a85370dae)))) (q (q (q (w 0x3bc37f830d0616 0x1cbc26886210ed6 0xbe05d80af0db6 0x1261748b6f0c6d) (w 0x14dc01780450251 0x268434d84d101f2 0x1b64024868b0d86 0x98c31086db0ed6)) (q (w 0xbe37f830b061a 0x9c0118047007e 0xfe0048013000e 0x1dc1a284fb0d25) (w 0x2342d080250462 0xf442e285c7011e 0x9c3e6813904be 0x227400384150016))) (w 0x2e02686050cd6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,220453289377796),(3,16711999574),(4,16711999612),(5,5050916748231969327096728276762633),(9,16711999601),(15,74357940935334443680751763),(16,544755279439118145865691381904),(17,16711999542),(18,14228693133),(19,16711999512),(20,127008962437301),(22,15620193663725948444632490996685545493),(23,4685546137306859222403864081006617),(26,299612320325443395514253123604),(29,124824173590529663033212935),(31,16711999585),(33,113260906135695),(35,16711999540),(36,114859316620756203868667949),(37,554661820960933875841543610393),(39,16979255381),(44,1540284404982276118),(51,139102516093015),(54,3579051186508106293273),(57,127005875298344),(58,123703179010133),(62,549707643026093256057979797638),(67,7637744768020833730696),(73,53332153114679),(75,563016477566214189),(76,126033542186047456325828627),(78,139104932995124),(80,9445872500154771898583),(86,188022595969046),(88,1824004580007124998),(100,123324527417623729115086924),(102,210015110160455),(104,9002970478057132163219),(105,337598493947179032295618056261278813626521),(107,117108257235078),(111,16980295892),(112,810733705035423879),(113,1139537711398584407),(114,76473634929166983102111922),(116,12987768889119206531097),(118,1842020078028251140),(119,114860939934234693262360653),(123,4612235524108890841148),(125,1031444175731146949),(126,567611759686266038007222782675464416043014),(128,103374594981762691779411975),(129,6288235297788053268561628361850898),(130,25993897505195122300600324),(131,1099004218328096973),(136,86871082541081),(139,69823915650906728133107878),(140,8523368657784918974599),(142,118207633866782),(144,12987016787981905371153),(146,76472675441731484377055377),(151,8781690633207967834281),(152,9445746396616157946009),(153,633901773859764864021004198041),(163,8117540287063797440646),(164,131955757621334),(171,124825723405301818104922116),(172,136354543091924),(173,1585320400316006429),(177,11363757329598631878681),(179,14611406626778213777437),(180,1842001386330562566),(181,41875225674209645930340890209701494924),(182,16711606312),(184,76473708756679523212951740),(193,15053106167432971141196),(195,68727597809726),(196,141304224686200),(197,125358352932996),(198,1121514519011033236),(206,8892371100950639321294),(212,77379554476576516424859807),(215,15301664809),(221,29319919473846178935898129),(222,1139543212379906212),(224,32946770778245046251143196),(226,1711453628697157685),(235,1139547610023682263),(238,29319661106850702263787540),(243,1966310),(245,3800421137435417001991),(246,124830113815955903930097689),(250,846784538363160590171068751897),(255,1022569303526504009374862876676),(256,391859900516810783),(257,77380587606848379209236637),(259,1396146123605008409),(264,220455974060076),(270,14020912673427523215380),(273,131951865307164),(276,29017724957496355706208286),(277,6287759928510736227634059071914005),(290,140754200223957),(296,1711498158918287452),(302,9335174030110769184956),(304,4612122914324513988633),(307,15385134050510213914643),(318,76473561187227784720392404),(319,1866130252360779871084523250941964),(323,954848891298914397),(324,84629271732816998652125189),(328,15237433991081509568534),(332,1867879),(337,6247705145133938837241673724141572),(339,1085494518219399334),(340,9076883578784056729769),(341,1787975784867209222),(345,1085494519158710445),(347,1121517267924459716),(352,1531274456545263635),(355,9076811516241478590662),(356,18135916674775919785852948),(358,2324564503104732889116),(360,1531274456545533971),(366,9002984003701568995476),(374,9003002018649833971859),(378,1139537163924217958),(379,103915996954781),(382,210015110176847),(383,131955623403604),(385,138551150149788),(387,68725181423645),(406,213856219611140),(415,8191327264457945768071),(420,8892362068459999576233),(421,391859900516835359),(428,224306412503116),(434,4464548961734501834777),(435,871547570167862391244243435552),(436,36574138604956886116171820),(437,1711436586065436741),(438,9298113844446847803421),(440,11437445226701668032543),(449,1720443783642538031),(450,1040455773166428295),(453,3800421139085556629524),(454,138553901154345),(455,123709890871453),(457,391851654179627039),(459,1139543212245663908),(460,99516339626118),(461,131402243891334),(465,1085494519158989007),(471,544988884917018649),(472,1261038133911388167),(474,102770058275970783923052564),(476,945889556972060246200029601814),(478,1265564827444174880),(481,139103322218702),(483,9335174033409237024981),(486,9445872508951536099516),(495,13909259409475521249305),(509,1866192158128120523177374324523020),(525,10330559516384881221654),(534,33854018585804027250196524),(535,26297272838395678129823769),(560,12986944727088527310875),(561,8053391384),(562,6641530511650326749316),(565,4612122897831369629721),(566,9039760383413524357277),(567,68727597793372),(571,76171403532808471092543643),(574,2031717),(579,8781690615065086386311),(583,15827698275141298602004),(588,4612231013362437890068),(589,77380587498732848476881044),(590,12544200348022692020230),(592,1867897),(593,9445872508950864920789),(595,1139531116677685405),(600,4575067281746162974748),(602,139103053717710),(607,1135030266232471708),(614,76473450434700799750308045),(617,1884281),(618,1121528813736173783),(619,841892317581220102634742194196),(622,1540281106178498585),(632,9445872508950931742894),(635,75566940564456010818404530),(642,767611684168060962188527058950),(643,34155954856761063452778527),(644,210015110283311),(645,129757740572709),(664,129757741613220),(669,544965795038617625),(670,75264524615086170844102863),(671,8449626716384896630918),(677,1819488887765319724),(680,14020088513048997437500),(683,1966201),(685,1387141674538803220),(689,2031657),(692,1376377),(697,9076811514592278274183),(700,8276163990502802806015771724578860),(710,4464494904795078238233),(715,56826403581734853130793640006887981060),(717,1720442134777831503),(718,549495783079452719),(719,115465919339359775612452942),(727,85770296074293),(728,56826413324834500674486412),(731,4612109387032487518233),(733,9076784491345179041942),(735,9445818463005819134127),(741,1062976521022120100),(745,1261029338288168967),(748,71334445664062866655125668),(751,8523409190731657134287),(778,74357719596914759800504470),(780,1540298698834763846),(786,1711436585125765173),(787,7707625163415107276687641625985052),(797,1711436585126035516),(798,77380144799408472895103136),(799,15385147558008279416877),(808,5838921759),(810,1153060608667254972),(812,11363577188362450542617),(816,15238051037014467027031),(824,26297272838392927807021076),(826,216055242866692),(828,125901396811813),(829,2324550991755692310558),(830,222652312633348),(833,959367336615452819),(834,1878069769794920477),(835,127004800630824),(836,3547445),(837,216057927548972),(838,1031448573777313925),(840,6247229764068414440926157362839558),(842,31133234447846164322787348),(844,69219231389185426411004063),(849,3514649),(850,3547417),(852,66196547783641049131622548),(859,3318049),(861,3219749),(862,3252517),(864,3186983),(866,3252519),(867,30829305680793252013326340),(870,210013029621815),(873,8449622214436684669076),(874,222105241501740),(875,224854020571180),(877,15238050989730165088281),(881,8523395679932774604932),(885,3547447),(889,3350847),(894,3514697),(895,4612122915424159850521),(897,1139528917520195737),(898,218259904036963),(900,1878068121400131634),(903,15385147560759206117436),(909,9076811514592278274246),(912,9224371956382870790301),(914,1585320400517324825),(915,9076838540038265684103),(917,193520556802127),(918,562997785868541983),(922,3514721),(923,9187478466036428349572),(925,1585320401322631193),(927,66196547657539709675143308),(928,1540287703248683030),(929,33853944789827131569438764),(931,1396146124611698710),(936,26297162157928486757777430),(938,1121518367771648213),(940,13023838211936069525533),(943,563017031751532604),(947,77380144799411771899838671),(950,68727597662268),(951,138553766936697),(961,1040457421158785193),(962,53199193144132843315757192),(965,126454307168284),(1007,3136320334185749331972),(1045,15436906617),(1046,16107995257),(1049,16108011561),(1053,138554572243065),(1056,210015110283326),(1057,1720443783440949279),(1058,1540282755446382614),(1061,28412966809682178847457300),(1062,28412966809682178847457288),(1064,3383639),(1065,3383607),(1066,3136194219649335025689),(1067,1720443783642275871),(1068,3416445),(1072,10330568524683647590420),(1074,138553901154425),(1075,1544786353395785750),(1080,1396149973036736534),(1084,3383679),(1086,87421443301508),(1088,16711360552),(1089,10268639272),(1092,141303955292256),(1093,10268082216),(1094,68727597678654),(1096,2531613),(1099,3137889),(1101,1139547611097399511),(1102,1153058410315129045),(1104,3449141),(1106,3416405),(1108,10268098600),(1109,3624206360),(1110,210015110414430),(1111,3449173),(1113,9076811512392851906713),(1114,14094852763866106617878),(1118,12147032088),(1119,210015110414398),(1121,544965795038658580),(1122,1387138925356941332),(1123,9445872508951536042172),(1129,77380439947315850935247001),(1135,121510330744989),(1136,3416373),(1137,1153060607593439420),(1139,3514709),(1147,139103053660317),(1148,15385471813333629181972),(1157,4612122896731656658969),(1159,1391681012522254396),(1160,1711436584387518493),(1161,1040457422433992870),(1162,208919893876828),(1163,208915598770236),(1166,72846082459336082153635976),(1169,9002984002601855197205),(1173,33854018585810625662386222),(1174,66497856797758229383905413),(1180,139100905971886),(1183,1787959290313760772),(1186,1711471770639220844),(1187,123705862897692),(1188,968373436358566035),(1190,1396149973036736550),(1191,139100905914525),(1193,3514711),(1195,10330568524684251570196),(1197,208915598770268),(1199,12544222866021097578525),(1208,1139534415213011077),(1210,100067437764742),(1214,1139543211977056432),(1215,28412966809694825110355993),(1217,88521356574736),(1220,421966752096624259329823143097241952206852),(1221,1396146124611641369),(1224,1531279404817883156),(1226,16711491636),(1227,1711436584052031547),(1230,217709342736460),(1231,218254266122244),(1232,217707194990636),(1234,1121526064957112516),(1237,1867817),(1240,74357940935341591244529842),(1243,118208171532420),(1245,544953148775759880),(1246,62870636590033325060661384),(1247,126456051449897),(1249,1531305793096949828),(1252,11363577185613537116185),(1256,11363577184513824161817),(1257,108312969494662),(1258,8707894643667500302468),(1259,1585320401322639391),(1264,76473561164703735578198173),(1265,1720563079982800927),(1272,217709812637772),(1274,1121517267924459668),(1275,122609976574111),(1284,1040457422299537541),(1285,130307430326404),(1286,51509674068472335329081600336944316420),(1288,123709890928846),(1289,76473782561672966145056988),(1290,9445872513900143747292),(1292,609136020532996765652402487430),(1296,1099008066954502308),(1298,9076770979996407218326),(1306,1387141674270367764),(1308,9187469459386929922181),(1310,12544222866020157857817),(1314,11363577188362316300317),(1315,544953148775776276),(1320,9076770979996205965462),(1321,1121518367436087446),(1328,9076798002144061571207),(1331,74357461301979076927676551),(1347,9187469458837173674137),(1348,72845344589573134576918664),(1349,1099008066954502340),(1358,9335178535360133562461),(1360,819721108717895703),(1365,3320765255824324354092),(1366,9445872513898733871156),(1368,75566055071195379099197599),(1371,16108011641),(1375,13909236889828251287559),(1376,14462751817976295047214),(1380,1139536614974324900),(1382,9003042556543971393685),(1383,1720443784515035223),(1388,1139534415213011140),(1390,1585320401323090000),(1394,116561924366501),(1401,123323420545420914286247968),(1410,11437373172956055117849),(1412,1071983720276615337),(1417,10330559516384411435016),(1419,15237433991081509568537),(1420,12618009843414642122777),(1423,30829748429675369062522886),(1436,1531279404348096532),(1437,1387177408666705956),(1450,1540278906819895303),(1451,88521223381022),(1452,783720903834050715),(1454,123705863938078),(1455,123705863905308),(1465,141303419248764),(1470,9076883578784056729766),(1471,1013432526336262303),(1482,1720442132025958439),(1496,9335137994716412084388),(1497,72846303851796762539057302),(1498,1085491219885859022),(1501,4575076290594685100060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2639297 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xc2c18682e9163d 0x1b7c582829f0cb2 0x65c005848f0dd2 0x255c094812700a2) (w 0x8c07c82630a6e 0x240138007008e 0x2c05f87f88017 0x19ac44e8027008e)) (q (w 0x138407e400b8c0a 0xf6c59c884516aa 0x229442887f9017e 0x2274005869d0d36) (w 0x3e402385370cd6 0x2431080270046 0xfc3fe80070c0a 0x1ee2005c0131006))) (q (q (w 0x22743fc82630402 0x8c00386050cd6 0x77201fc00b008e 0x1b640178049005a) (w 0x1b6c185830d0ed6 0x188413184d10dfe 0x105401380470096 0x240098023000e)) (q (w 0x1f0a004c03f0016 0x1c01180090ca2 0xbb2003c00b0026 0x181c38d4009895a) (w 0xfac2798ab08017 0x8e07d84088027 0x2672013c4b7056d 0x2afc4cf86910aee)))) (q (q (q (w 0x172431180b30182 0x18fc3af8a350c76 0x1d94344826305d6 0x1862016c75d10b2) (w 0xbac016875f0712 0x4a2017c75b10a2 0x1f7201fc0570176 0x3743ee4045917a)) (q (w 0x12e276853c808f 0x1f7202ac3cb0999 0xa543ee405d84e2 0x20e06c87dc80ef) (w 0x1f72042c6030fb9 0xabc3ee40898c02 0x26e13787dc8123 0x1f7204fc2f10fb9))) (q (q (w 0x9ec0ed40a383a2 0x2a613d81de814b 0xc02059c27b0605 0xbec3ee40b584f6) (w 0x2f617b87dc8173 0x1f72060c9390fb9 0x126c3ee40c59292 0x33e1cc87dc818f)) (q (w 0x1f7206ac7830fb9 0x9ec07140d989e2 0x38e13d846481bb 0x382078c53f0fb9) (w 0xa43ee40e184f6 0x3f60a387dc8053 0x1f72069c27b01a5 0xacc3ee40d181a2))))) (q (q (q (q (w 0xfe42e689d081ff 0x42e1e7808e8213 0x44e4098007101d 0x8a208ac2631489) (w 0x188432e8841072a 0x17c41e3861c8237 0x12440168612823f 0x133c0178500805b)) (q (w 0x184c3b18735005a 0x13c40d402d8922 0x27c03b402f8226 0x17fc011409f8136) (w 0x201a011c43f07ca 0x1c43d2404f809e 0x44e0bb81990222 0x10fc371853b0f71))) (q (q (w 0x128209ac007100a 0x20143f381351412 0x45c2504135800e 0x182c163813503e2) (w 0x200a08bc007100a 0x15842b387ff033a 0x13a409ac007100a 0x4e61f2843f0bbe)) (q (w 0x284407e81170ad1 0x10fc2ef813914c2 0x1c402860b07ca 0x201c5b98a1481fb) (w 0xc2418c818705b2 0x10c42c98349055a 0x14944898b090552 0x13bc00388050c16)))) (q (q (q (w 0x45e0fe86870fce 0x9242db812f0fcd 0x17c1cd807f100e 0x1e94544808b12fa) (w 0x444089819904be 0xf2c3dc84c7032e 0x1ffc003847c80ff 0xd8403f8855022e)) (q (w 0x13bc3dc84ed09d2 0x1e9203fc0fd0ff2 0x12bc1c78807060e 0xd8407e87f900fe) (w 0x128203fc4ed09d2 0x1c402837b01aa 0x1fc27684e906c2 0xc3c04887e68117))) (q (q (w 0x2014263888c81ab 0x95406c4111800e 0x4444038b7312fa 0x1ee403f808b01aa) (w 0x13b4274836109de 0x1c2b3880480ff 0x201203fc07f1006 0x1fe03f80070ad2)) (q (w 0x111c00384ef01a5 0x34e0cd89d68117 0x35647088a50769 0x2c5c58c83b903fd) (w 0x21e442884d101f2 0x16fc06040d98176 0x134445a40c18c96 0xc42088c87910a2)))))) (q (q (q (q (q (w 0xf84379841f01f2 0x422064c92b0192 0x14b4297831b037e 0x2fc1154109817e) (w 0x2c2b983468227 0x1c1af8607088a 0x253401b88708017 0x941bd816a806f)) (q (w 0xaac24e4117897e 0x4e64e18076825f 0x253209dc0f91095 0xc344298879172a) (w 0x51649186388283 0x1542048c0910f95 0x3d419641478c46 0xcc28240eb81d6))) (q (q (w 0x1b0407587471626 0x152a019c2a30d72 0x1eca075c30d012e 0x5d207ac28706da) (w 0x1a240194117822e 0x184c3b286eb0d4a 0x1fa403a87ea8297 0x98c019414d8fda)) (q (w 0x52e131814a8067 0x56c02b893f02cd 0x1a8c39a812d024e 0x49e4ca87ca80af) (w 0x176c30b8a15023d 0x28e05187ca823f 0x1f2a0a7c0071065 0x51451a406180c2)))) (q (q (q (w 0x128a0a2c8e110b2 0xe5421641538312 0x34604280d082b7 0xcfa009c62f0025) (w 0xbd4017416589ea 0x59e2fc827c805f 0x3020b5c5a3090d 0x9643e540c18c9a)) (q (w 0x5d612d87ca82e7 0x1f2a0bec1cd0f95 0x9543e5417f84be 0x61612987ca8303) (w 0x1f2a032c0650f95 0x17c3e5406380c6 0x63e15a87ca80bf 0x1f2a0c8c1ef0f95))) (q (q (w 0x73c3e5419383e6 0x6660e987ca832b 0x1f2a0cdc2090f95 0x8343e541b38416) (w 0x2960fe80a4836b 0x6de04480a30a65 0x3bc36683910191 0x1bfc1c18acf1632)) (q (w 0x3264f1862109a2 0x5fc0e1c1b91239 0xfc36341c780d6 0xa1201cc039066e) (w 0x72605d8129002a 0x7360bf80730369 0x6d60ba81950369 0x42a042c08500ed))))) (q (q (q (q (w 0xb0433e410b82fe 0xd4c23040b18162 0xc400286a7027e 0xedc0344005812a) (w 0x144f8820f0a06 0x28f44af836f0fbe 0x196434786df11ce 0xc4082832d133e)) (q (w 0x1d6406a869d025a 0x1962002c095017e 0x1408281611122 0x35434e812d0062) (w 0xfea002c095017e 0x5c008827f0b9a 0x228426b4011802a 0x140af86ad115e))) (q (q (w 0x35434e812d0022 0x1c4004005817e 0x5d40c082188023 0xc6222804a802f) (w 0x105406e8067005d 0xa0c00c81ca805f 0x1a2c17282651676 0x3f4400404b8d76)) (q (w 0x25606d873680d3 0x1a3206dca191449 0xb7206ec5250332 0xf9406d41058656) (w 0xf40208a2481b7 0x7400d88c4807b 0x76172855a8037 0x2b92020c19116f9)))) (q (q (q (w 0x5c296839712fa 0x231c50a82d30bc6 0x1d9a09fc5f90af6 0xf341cb415f89da) (w 0xae01580a482c3 0x172a052c1a916fd 0x14ba0c8c1950afe 0x6662fc8589032a)) (q (w 0x18603080650019 0xff417080ab022d 0x229418d80250e1e 0x2cc11940658912) (w 0x654298802500ca 0xff2059c1750afe 0x2fc1ef84990cf2 0x45e244875d114a))) (q (q (w 0x3a203dc07b06c1 0x1d8c39a87650d4a 0xc6c2f5813881d3 0x4e604485310a5e) (w 0xf4a0d4c2e10ade 0x23c043823306ee 0xd0c1cd408780de 0x10e02185430a8e)) (q (w 0x23e3628003133d 0x1a24142850b07f9 0x72e3ae88a50eca 0x73e041892d00ed) (w 0x746006845914c1 0x18d20e9c09b1361 0x265a0eac75f043e 0x18c00641d985ca))))))) (q (q (q (q (q (q (w 0x64c393405f80be 0x260c038810a80c7 0x412038c7a50f12 0x1ec04641058bfe) (w 0xd8203dc1ab1512 0x5fc544807b0792 0xff400d867480f7 0xdc08181130d2e)) (q (w 0x278201bc2d104c6 0x40e2fc857b0332 0x200c3dc81b51765 0x134c2b380e900e6) (w 0x39c02680e98942 0x42e05f8a471376 0x200c40381b30379 0x4742b3811701d2))) (q (q (w 0x42c0cf84a109a6 0x149408440e98c26 0x1f9a084c5f90af6 0x40a074c8ab01d2) (w 0x11b410c410391ee 0x2cc03283090a5a 0x2d5c01b82e10ade 0x215c3b6846f0f72)) (q (w 0xe8c08188070912 0x149430588030082 0x1e4c25084d30ace 0x1a2437584fd082a) (w 0x21e43ae88a50eca 0xde07486130eb6 0x172436681410961 0xff41fc84ff0912)))) (q (q (q (w 0x2294352801b0512 0x2fc3ad88790eba 0x1d9434489d10436 0x1962c682630c26) (w 0x1942b085550295 0xde0748151006e 0x20ec18d81bf1591 0x30c34283fd118a)) (q (w 0x20b411185250916 0x22943b28689156e 0x2192032c6130eba 0x30c34281cb0af6) (w 0x1d74415878b0916 0x1e9406188c28167 0x128440381bd037e 0x98c30980650166))) (q (q (w 0xdc3ae8859038a 0xde3fc80e90c26 0x1961418bbb0509 0xd8203dc1ab00f5) (w 0x17042f185a5020e 0x38406d40b38b8e 0x176429840c381c6 0x36e0ba857f032a)) (q (w 0x2692070c4f50d31 0x28542f183970056 0x28e4061402b8af6 0x1c1f2844113ea) (w 0x199401540c38c0e 0x234c0058bb48057 0x4ca071c0310cd6 0x4c40eb82b701f6))))) (q (q (q (q (w 0x57c1b040e98cce 0x15633480550142 0x1c400855902d9 0xf040d181ba8143) (w 0x27dc3ff854f00e2 0x1f9c23587b901c2 0x1ff440387931002 0x181c01e84c7000e)) (q (w 0xbb4055800d0142 0x27d451c85f50186 0x1fe423d83e5056e 0x3d4405403d9136) (w 0x11ec01e81510186 0x1224403403d9136 0x226c01e80718ffa 0xae01589aa807b))) (q (q (w 0x171c2f181070531 0x1ee44fb85810c9e 0x6040b687e700da 0x1e9410182130056) (w 0x1fe43c988010916 0x17c4003847b0ffa 0x30e01e84410312 0x30c07ac0710ff1)) (q (w 0x2ca01ec03d0882 0xa64059ca150af6 0x1f9c03687b9094e 0x84c015818102da) (w 0x200424587a50406 0x11ec3fe87f90f26 0x1d540c485f1000e 0x1d5407a847b007a)))) (q (q (q (w 0x79a015c47b007a 0x6143c2403d800e 0xae015803c8187 0x2012032c68900c9) (w 0x182c533402b8056 0x13a42768022820f 0x42e35e82a28047 0x6ba01ec03d1009)) (q (w 0x1c40087550046 0x45e2a988028227 0x1fe40b688550fcd 0x1ffc3dc854f048a) (w 0x13bc0cb87931002 0xd841e585170a3e 0x1354018866b0016 0x20140038445007a))) (q (q (w 0x141a005c47b0056 0x220c005402b89b2 0x54c01588028063 0x1ffc07080fb0f72) (w 0x294415c87e70a9e 0x28e4065800d021e 0xf943aa82b713ea 0x122c24887f9100e)) (q (w 0x1124303847b0f4a 0x2c40287fd0022 0x226c0a7402b8062 0xc40158a8701ea) (w 0x2c402844908f6 0x125408987f88057 0x214c1b8403188f6 0x45445986d90f72)))))) (q (q (q (q (q (w 0x195432782e10bca 0xd842a787ff0b0e 0x3a409887e70ff2 0x22242f881d70572) (w 0x443038031100e 0xc6440847b09fa 0x1e9401884d5035d 0x45a018c8810022)) (q (w 0xac440803101c6 0x11ec00588050022 0xae4878a348017 0x2682010cb590041) (w 0x106a018c2e505d2 0x2fc06a80050d3a 0xc743a140058342 0xfdc1fe863507ba))) (q (q (w 0x42a065c8a510b2 0x5041fe80310642 0x1a7434d88e1114a 0x38e31080bf0056) (w 0x1b541fe83210161 0x1b6436f814111ce 0x8c02a40b1817e 0x1caa011c43f0956)) (q (w 0x86202ac59b112e 0x3a6061894f0b62 0x253c0b9817d010d 0x1ae03580c301d2) (w 0x2fc15183b10161 0x167435e8030810f 0x21e1728621010e 0x1274059838711ed)))) (q (q (q (w 0x129c1d888e70302 0x1e9434e86df129e 0x1ee400280d50506 0x97405f806d05c2) (w 0x226c33284410ff2 0x1613185f3082a 0x18d41b1856f13a9 0x239c0df87730af2)) (q (w 0x3c058812f1392 0xc404383b10dae 0x98407182e505d2 0x167429387f9017e) (w 0x294a02ac62100aa 0x4140c689b701c2 0x9c4fb406d8882 0x154036809501c2))) (q (q (w 0x11ac48587b90f4a 0x16ac1318005100e 0x1f9a002c0071002 0x1e4c3fe800502da) (w 0xa64008400589aa 0x201401e800b000a 0x201400388010ab2 0x20042ac8880800b)) (q (w 0x2014002800b800e 0x2104284867a800b 0x136c428887909ba 0x14940398542804f) (w 0x14e41338a0c80ab 0xa7c36680490392 0x22b442c862104c6 0x18bc11680b48093))))) (q (q (q (q (w 0x1b6390873f0d52 0x2bca043c0731765 0x214439c816900b2 0x1a6c35283bd0676) (w 0x4f202cc12b109a 0xf8c04c815508ba 0x84436a86a70cfa 0x26625c8124812b)) (q (w 0x292002c0050ff5 0x68c02c40a58c7a 0x1ff43c484d100b6 0x16600280f9000a) (w 0x153430f8a150ffd 0xc2412785930cb6 0x219c03c81e10efe 0x26425c897f12a6))) (q (q (w 0x201c3d284d11632 0x1407c83370ffa 0x1643dc803d02fe 0x2ac00283370726) (w 0x19944034059816e 0x219c0d0806480f3 0x108c09d81e90e3e 0x98c07c805912fe)) (q (w 0x20043f384d1066e 0x5b400280070ffa 0x1fe4402803d00f2 0x4440fa829080b3) (w 0x47a032c4d110a2 0x201c3fc889d0956 0x201401e807900b2 0x1bac3bf804880b3)))) (q (q (q (w 0x1c644a9869b0db2 0x3e458c80650e3e 0x1f9c26883370b3a 0x188400387fd1002) (w 0x164402816d000a 0x16c03d87888093 0x29428d4079809a 0xac0cb847b00f7)) (q (w 0xae31082eb0592 0x1e944a384ad00f5 0x2dc015407b8f72 0xcdc1c987b900f6) (w 0x22743048aa10fce 0x19ac3fc88010896 0x1400380590092 0x252015c805007a))) (q (q (w 0xc8417282e903d2 0x10bc33887510e32 0xcdc34a87410716 0x7ac07c80bf009e) (w 0x1c40083db04c6 0xd2c00287e7100a 0x5b401580050fce 0x444024005900a)) (q (w 0x442ac80048023 0xae2ac8800800b 0x118a008c5590021 0x15a002c011000a) (w 0x155c00240118342 0x1d6c06c8034807b 0x42024c0050c26 0x143098763016e)))))))) (q (q (q (q (q (q (q (w 0x13e17a88368023 0xd5a02bc56d0009 0x1661b581a70776 0x1440580371011) (w 0x1e94020810280f7 0x128400883a30a4a 0x182c00287e70ffa 0x67204ac03d1002)) (q (w 0x10446f82190026 0x6443e387b30027 0x262c00883a30a4a 0x25441487f70ede) (w 0x1430987650dd6 0x4601e88010c16 0x9d41c289d31515 0x394292857b037a))) (q (q (w 0x17ec30581350942 0x440398807054e 0x1fec01e8801000a 0x20a408488228023) (w 0x2084084881880e7 0x4403d8073006e 0x22943b286890ac2 0x200400286130eba)) (q (w 0x18b400b4011807a 0x282c0c58a130b8e 0x2b6425589710046 0x201c3fd85fb0cd2) (w 0x19a40b3813e8047 0x256250800480e7 0x201c00280730941 0xf440080110046)))) (q (q (q (w 0x4401788068023 0x46002856d000a 0x167a011c03f02ad 0x644009402f85fa) (w 0x4e30583a30a4a 0x11fc17e823d1255 0x1c9407788ad1082 0x216431084d90e76)) (q (w 0x1cd43ad88790eba 0xfe00286130ec6 0x1ee43d280130ffd 0x32a009c5610ff6) (w 0x122410e872b1322 0x2004009807b017e 0x1a2431085ab007e 0x1d8c39a88a50eca))) (q (q (w 0x184c3ae88591222 0x4401e87fd000a 0x1e92009c0050ada 0x184c3b2868902c6) (w 0x1f201fc011000a 0x2041ec8143020e 0x26dc0d383f90432 0xa2400d804101b6)) (q (w 0xe8c29282e1001e 0x1ffc05f86590066 0x2d7403f87b90ff2 0x158402586b5007e) (w 0x2294352860b00d2 0x1a240b184fd0eba 0x1d94375898b012e 0x2004310875b0282))))) (q (q (q (q (w 0x4400980050c26 0x3e3f387fb007a 0x15fc17088f90a61 0x21c25080db032a) (w 0x184c3ae811d0f72 0x1fe405f8297000a 0x10c29280a88067 0x70c0e6808d00de)) (q (w 0xf440bf81b9038e 0x183c026805b0f12 0xfe14b8687054e 0x4b40bc817b1081) (w 0xcc0bb803f1626 0x1fe405f83070f4a 0xf43fd880100d2 0x21e43b286a50022))) (q (q (w 0x4c00286130eb6 0x3e002856d001e 0x2aac35b805100b1 0x19f42e9803909c2) (w 0x2b43a3802301d6 0x2c140a080bb015e 0x58c01a809701f2 0x1a9437586210092)) (q (w 0x1d7442c87650d12 0x1d8c37e875b10a2 0x16ac3f380050c26 0x4e0078011007a) (w 0x1d6c07984e30045 0x1430987650d4a 0x61c0ad88408067 0x1a2410e801d0cf6)))) (q (q (q (w 0x21e43ae88590eca 0xd600286130eb6 0xf42d580330025 0x1a1c3304013801e) (w 0x1d6c14b88010ffa 0x4c00780050c26 0x245c24b83688073 0x9c2d582eb0eda)) (q (w 0x1a2410e8297003a 0x1d6c3ae88590eca 0x1282013c0050c26 0x1407380870322) (w 0xf440bf89bc807f 0x4a4026805b0f12 0x9c3d28683007e 0x21e401a850909c2))) (q (q (w 0x56440082970eb6 0x1a943dc8611082a 0xcc00286130eca 0x7040ec40278b56) (w 0x10b40c340358c4a 0x189c0ea403f8cf6 0x138401a803f05d2 0x1d7442c862109b6)) (q (w 0x185201ac0050c26 0x8c2c9830901ce 0x1d9435288ad1082 0x14309875b10f2) (w 0x3b401d40238c1a 0xd8c1ac81690672 0x61c1b082370476 0x184c3ad85930b42)))))) (q (q (q (q (q (w 0x128201dc0bb000a 0x1b403c803b00aa 0x131c26d84e1006a 0x2dc3d289470046) (w 0x1ee430680270156 0x1d4400868702b2 0x4c14b803909fa 0x1400886330c22)) (q (w 0x16ac0078033082a 0x1554002856d007a 0xd5a007c793000a 0x141420c8417005e) (w 0x400d80150e12 0x744d089890e0a 0x21e43ae82631186 0xc3a487630dfa))) (q (q (w 0x504344804b0d86 0x1d9437586210eb6 0x60a000c0050c26 0x63c0074003891a) (w 0x34369801e8023 0xf9410c811901ae 0x111c2ff80dd0322 0x182c29280410746)) (q (w 0x56454800e8027 0x22fc02584e51581 0x21e40a0830f1086 0x1d943ad87b90d12) (w 0x2d7c30980970116 0x18843fc83070f4a 0x4c00a800f000a 0x1ff44018527001e)))) (q (q (q (w 0x7600887fb012a 0x3c0098073100d 0x1fec00e87fd1006 0x142b38801012a) (w 0x242d781448027 0x2ac09b806107d2 0x6c443e875d0002 0x1cb43dc8613012e)) (q (w 0x443f388070c42 0x1403385270b56 0x113404a80dd0bfe 0x155c00780130ffa) (w 0x10543088159000a 0x200400280130ffa 0x48c08085968003 0x1d6c42886eb001e))) (q (q (w 0x98c14182810032 0x1430987650d12 0xd5c06680028013 0x6941e0805315ba) (w 0x1944007812306ce 0x1b5c3b187350dfa 0x25c1c186d50d6e 0x13443ad88790d9a)) (q (w 0x184c3b286890036 0x24018808f000a 0xfcc403802d0706 0x1d94375810100ce) (w 0x1d6c43c885104c6 0x1400084d10c26 0x3c09188ab0a6e 0x29442dd81348007))))) (q (q (q (q (w 0x21e442b87b9021a 0xf9430586130eb6 0x400787fb0886 0x2600280030a6e) (w 0x1cd408680d30f71 0x11ec25a876314a2 0x46406b840d0c26 0x110c1f2860b0f4a)) (q (w 0x201c3fd85fb0e06 0x14dc0008005001e 0x24aa001c0090006 0xc45440098472) (w 0x24c3fc4003801e 0xc29b80010ff6 0xc29b8001006e 0x12000c015000a))) (q (q (w 0x602b800109a6 0x74a001c56d1116 0x6dc07d82190002 0x149407f83a30082) (w 0x1600080890c16 0x174068864709ed 0x1600284d2801f 0x3c2007c001001d)) (q (w 0x14942e5800f00c6 0xf940518ab70c16 0x3e40380050002 0x13a008c0010121) (w 0x3c05181bd0aaa 0x19c0a48001100e 0x3e2b6800f100e 0xe32009c001024d)))) (q (q (q (w 0x3c41e8013000e 0x3c0098804802b 0x6e04887f48033 0x7600080a31761) (w 0x272007c00f1009 0x3c00c814f0002 0x4022400f802a 0x200a00cc563002b)) (q (w 0x162b387fb000a 0x1d7442c80650191 0x1cd43ad887910a2 0x1ff407c86130ec6) (w 0x159c0028019001e 0x1fec07e84d2800b 0x862002c019000a 0x1e9200bc01702d6))) (q (q (w 0x2ac023886102ba 0x3400b809b010a 0x256c48b82e101a2 0x6440f6856f0612) (w 0x155440085cb01ba 0x1d6c00080a3001e 0x1d7442c87650d4a 0x6400288030c26)) (q (w 0x20142b688050ace 0x42007c7e7000b 0x6a007c00f0ada 0x1564000800f000a) (w 0x143fa8029106a 0x49c002c001001e 0x1c4df400f8002 0x1c015800e802f))))))) (q (q (q (q (q (w 0x2a7409c4005800a 0x11ba007c0010112 0x3a00dc0f70352 0x15ec1cb80b90bc6) (w 0x742007c0010146 0x161c041836109ea 0x5c447180c70bb6 0x31425380b9155a)) (q (w 0x1fe200fc001000a 0x3c3d24023800a 0x2294244848b100e 0x9e01186130eba) (w 0x1d7445286210035 0x1e9200dc0010c26 0x6c403800f06ca 0x1d7445280a3004e))) (q (q (w 0x400c80230c26 0xbfa007c7e70ada 0x61a00dc00f000a 0x11bc2ba82cd0b5a) (w 0x201c40183650eda 0x6c00084fd00e2 0x1e92013c019001e 0x37c33787b9003e)) (q (w 0x11ec245801f800a 0x4051812309fa 0x33c035800c8057 0x31402f845902ca) (w 0x1e943c4898311ee 0x1ee41b28121003e 0x48c27e80df1006 0xac00080a3000a)))) (q (q (q (w 0x184c3b18735075e 0x3c00d80270ada 0x4e2007c7e70032 0x4452885904a2) (w 0x3e00788048033 0x6e2ac8001024e 0x200200fc5590025 0x3e00780070036)) (q (w 0x22200dc00100ed 0x404d40278002 0xb600080bc8057 0xa2017c0010189) (w 0x407f40298002 0xce00080828063 0x30201ac001013d 0x40db40378002))) (q (q (w 0xee00080a28073 0x52000c001039d 0x29c23b403d8ab2 0xac000816f001a) (w 0x2df41a18219005a 0xc429280271226 0x2c40240018c16 0x15b400a40038006)) (q (w 0xc3cb80070f32 0x3c3fe4003807a 0xf0c1e280368017 0xec334801d02c2) (w 0x15bc4a2801a802b 0x17742f0852f159a 0x6200dc005004e 0x763108859122a))))) (q (q (q (q (w 0x41a180330019 0xb8400c40019226 0x21642418147001b 0x1884006876c8033) (w 0xe540048206801b 0x188432f81870236 0x8401281c28013 0x25d401c857d005a)) (q (w 0x288402081930336 0x200400085250062 0x14013802f035a 0x1ee43d280150076) (w 0x124c2aa8009061e 0x64006847b092a 0x105400786210036 0x1d7442c86eb0076))) (q (q (w 0x201c011875b10f2 0x2c00a86130eca 0x2c26a88050006 0x2c26a88050ada) (w 0x1400f81588003 0x562001c00b0002 0x140018801000e 0x6401800b0002)) (q (w 0x1fcc26a85550fe9 0xe000800f0fda 0x10456680350431 0xc3f885250062) (w 0x7424a87a30036 0xec00a87f70c42 0x184c3ae8859004e 0x13543fa80050fd2)))) (q (q (w 0x400787ed0fe6 0x1fcc26a87f50ada 0xe000800f0fda 0x5343fa80170025) (w 0x3c00080050006 0x4c40285670003 0x44000c0010ad6 0xa002c56d0007)) (q (w 0x401488350ab2 0x600080a1000a 0x26ac00988050942 0x2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h63 h64 h92 h96 h100
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u36 := (R (R (R Z4067 u32 32) u96 96) u100 100)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2639297 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4072 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u52 Z999 52),Z2148,(R u121 Z2981 121)⟩,⟨Z353,(R (R Z1310 u28 28) u58 58),Z2333,Z3328⟩,⟨Z532,(R Z1548 u96 96),(R (R Z2456 u44 44) u64 64),Z3663⟩,⟨Z752,(R u101 Z1939 101),Z2793,Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4131,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),(R (R Z2194 u44 44) u59 59),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u65 Z443 65),(R (R Z1366 u28 28) u59 59),Z2359,Z3436⟩,⟨Z562,(R u36 Z1727 36),Z2488,Z3735⟩,⟨Z790,(R u101 Z1988 101),Z2838,Z3944⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1159 85),Z2252,Z3186⟩,⟨Z476,(R u92 Z1440 92),Z2379,Z3498⟩,⟨Z645,Z1810,(R Z2641 u116 116),Z3810⟩,⟨Z894,(R u36 Z2029 36),(R Z2907 u116 116),Z3973⟩⟩,⟨⟨Z175,Z1235,(R u37 Z2291 37),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z506,Z1500,(R u63 Z2399 63),Z3570⟩,⟨Z697,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u52 (R u36 Z2661 36) 52),Z3861⟩,⟨Z936,(R u57 Z2076 57),(R u121 Z2938 121),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4114,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1023 92),Z2164,(R u121 Z3029 121)⟩,⟨Z402,(R u92 Z1315 92),Z2341,Z3339⟩,⟨Z542,Z1553,(R (R Z2460 u44 44) u64 64),Z3670⟩,⟨Z766,(R u37 Z1959 37),Z2797,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4139,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1108 85),Z2201,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z455,(R u92 Z1375 92),Z2366,Z3447⟩,⟨(R (R Z589 u28 28) u44 44),Z1757,(R u52 Z2554 52),Z3746⟩,⟨Z804,(R u101 Z1998 101),(R (R Z2856 u117 117) u127 127),Z3952⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1169 85),Z2259,Z3198⟩,⟨Z481,(R (R u92 Z1446 92) u96 96),Z2383,Z3506⟩,⟨Z654,(R u52 (R u36 Z1821 36) 52),(R Z2645 u116 116),Z3820⟩,⟨Z903,Z2047,(R u57 Z2924 57),Z4017⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1248 57),(R u101 Z2307 101),Z3304⟩,⟨Z513,Z1518,Z2409,Z3578⟩,⟨Z703,(R u37 Z1908 37),(R u52 Z2665 52),Z3868⟩,⟨Z954,(R u121 Z2100 121),(R u121 Z2942 121),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4120,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2168,Z3052⟩,⟨Z406,(R u92 Z1326 92),Z2345,Z3403⟩,⟨Z548,(R Z1574 u32 32),Z2472,Z3710⟩,⟨Z774,(R u37 Z1970 37),(R Z2804 u117 117),Z3924⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4146,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),Z2214,(R (R Z3155 u117 117) u127 127)⟩,⟨Z463,(R u92 Z1423 92),Z2370,Z3463⟩,⟨(R u92 Z597 92),(R (R Z1761 u97 97) u100 100),(R Z2590 u116 116),Z3759⟩,⟨Z810,(R u36 Z2016 36),(R u52 Z2865 52),Z3958⟩⟩,⟨⟨(R u36 Z150 36),Z1182,Z2268,Z3206⟩,⟨Z495,(R u85 Z1481 85),(R u63 Z2388 63),Z3521⟩,⟨Z671,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z2653 36) 52),Z3830⟩,⟨Z924,Z2057,(R u121 Z2930 121),Z4025⟩⟩,⟨⟨Z288,(R u121 Z1271 121),(R u101 Z2316 101),Z3317⟩,⟨Z518,Z1532,Z2417,Z3608⟩,⟨Z721,(R u37 Z1913 37),Z2764,Z3876⟩,⟨Z971,(R Z2112 u97 97),(R u121 Z2973 121),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4125,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2185,(R u92 Z3091 92)⟩,⟨Z429,Z1353,Z2351,Z3427⟩,⟨Z555,(R (R Z1603 u96 96) u127 127),Z2483,Z3718⟩,⟨Z778,Z1983,(R u63 Z2815 63),Z3937⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4162,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1142 21),Z2220,(R (R Z3181 u58 58) u64 64)⟩,⟨Z472,(R u92 Z1430 92),Z2374,Z3488⟩,⟨Z618,(R u36 Z1774 36),Z2607,Z3764⟩,⟨Z818,(R u36 Z2022 36),Z2893,(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨Z158,Z1220,(R Z2275 u100 100),Z3210⟩,⟨Z502,(R u85 Z1488 85),(R u63 Z2392 63),Z3563⟩,⟨Z683,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u52 (R u36 Z2657 36) 52),Z3854⟩,⟨Z929,Z2064,(R u121 Z2934 121),Z4031⟩⟩,⟨⟨Z334,(R Z1282 u81 81),Z2325,Z3322⟩,⟨Z522,Z1544,(R Z2432 u127 127),Z3653⟩,⟨Z730,(R u101 Z1935 101),(R Z2776 u53 53),Z3881⟩,⟨Z982,(R (R Z2141 u44 44) u58 58),(R u121 Z2977 121),(R (R Z4068 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4075 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1010 u28 28),Z2152,(R u121 Z2982 121)⟩,⟨Z381,(R (R Z1311 u28 28) u58 58),Z2335,Z3331⟩,⟨Z534,(R Z1549 u96 96),(R Z2457 u44 44),Z3665⟩,⟨Z753,(R u101 Z1941 101),Z2794,Z3896⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4133,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),(R (R Z2195 u44 44) u59 59),(R u57 Z3111 57)⟩,⟨(R u65 Z446 65),(R u92 Z1369 92),Z2361,Z3437⟩,⟨Z565,Z1729,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3737⟩,⟨Z795,(R u101 Z1995 101),Z2839,Z3945⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1166 85),Z2253,Z3187⟩,⟨Z478,(R (R u92 Z1441 92) u96 96),Z2380,Z3500⟩,⟨Z647,Z1811,(R Z2642 u116 116),Z3816⟩,⟨Z897,Z2031,(R Z2908 u116 116),Z3977⟩⟩,⟨⟨Z179,(R u57 Z1239 57),(R u37 Z2296 37),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z508,Z1506,(R u63 Z2401 63),Z3572⟩,⟨Z698,Z1905,(R u52 Z2662 52),Z3863⟩,⟨Z941,(R u57 Z2080 57),(R u121 Z2939 121),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4115,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1029 92),Z2165,(R u121 Z3039 121)⟩,⟨Z403,(R u92 Z1316 92),Z2342,Z3340⟩,⟨Z543,(R u63 Z1566 63),(R (R Z2461 u44 44) u64 64),Z3680⟩,⟨Z771,(R u37 Z1960 37),Z2799,Z3907⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4141,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),Z2205,(R u121 Z3137 121)⟩,⟨Z459,Z1384,Z2367,Z3451⟩,⟨(R (R Z590 u28 28) u44 44),Z1758,Z2586,Z3752⟩,⟨Z805,(R u101 Z2000 101),Z2859,Z3953⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1170 85),Z2261,Z3200⟩,⟨Z489,(R u21 Z1449 21),(R u63 Z2385 63),Z3509⟩,⟨Z660,(R u36 Z1822 36),Z2646,Z3821⟩,⟨(R Z906 u17 17),Z2051,(R u57 Z2925 57),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨Z284,(R u57 Z1251 57),(R u101 Z2310 101),Z3307⟩,⟨Z515,Z1519,Z2412,Z3579⟩,⟨Z718,(R u37 Z1910 37),(R u52 (R u36 Z2666 36) 52),Z3873⟩,⟨Z956,(R u121 Z2102 121),(R u121 Z2943 121),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4121,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1060 85),Z2169,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u1 Z411 1),(R u92 Z1328 92),Z2346,Z3412⟩,⟨Z550,Z1591,Z2474,Z3713⟩,⟨Z775,(R u37 Z1971 37),Z2806,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4150,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1128,Z2217,Z3158⟩,⟨Z465,(R u92 Z1424 92),Z2371,Z3465⟩,⟨(R u92 Z603 92),Z1765,(R Z2591 u116 116),Z3760⟩,⟨Z812,(R u36 Z2017 36),Z2887,Z3959⟩⟩,⟨⟨(R u36 Z154 36),Z1214,(R Z2271 u100 100),Z3207⟩,⟨Z496,(R u85 Z1482 85),Z2389,Z3522⟩,⟨Z672,(R u36 Z1831 36),(R u52 Z2654 52),Z3833⟩,⟨Z925,(R Z2058 u100 100),(R u121 Z2931 121),Z4026⟩⟩,⟨⟨Z290,(R u121 Z1274 121),(R u101 Z2317 101),Z3318⟩,⟨Z519,Z1533,Z2421,Z3612⟩,⟨Z722,(R u101 Z1932 101),Z2767,Z3878⟩,⟨Z972,Z2117,(R u121 Z2974 121),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4126,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1081 21),Z2188,(R u92 Z3097 92)⟩,⟨(R u65 Z434 65),(R (R Z1363 u28 28) u59 59),Z2354,Z3432⟩,⟨Z556,Z1712,Z2484,Z3719⟩,⟨Z781,(R u101 Z1985 101),(R u63 Z2823 63),Z3938⟩⟩,⟨⟨⟨Z113,Z4163,Z113,Z113⟩,(R u21 Z1143 21),Z2221,(R Z3182 u64 64)⟩,⟨Z473,(R u92 Z1434 92),Z2375,Z3489⟩,⟨(R Z639 u5 5),Z1785,Z2613,Z3769⟩,⟨Z821,(R u36 Z2024 36),Z2895,Z3970⟩⟩,⟨⟨(R u36 Z159 36),Z1221,Z2276,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z503,(R u85 Z1490 85),(R u63 Z2394 63),Z3564⟩,⟨Z684,(R u101 Z1889 101),(R u52 Z2658 52),Z3858⟩,⟨(R Z930 u81 81),(R u57 Z2067 57),(R u121 Z2935 121),Z4032⟩⟩,⟨⟨Z335,Z1288,Z2329,Z3323⟩,⟨Z528,Z1545,(R Z2434 u127 127),Z3656⟩,⟨Z731,(R u101 Z1936 101),Z2790,Z3882⟩,⟨(R Z983 u81 81),(R Z2142 u58 58),(R u121 Z2978 121),(R (R Z4069 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z4076 u32 32) u96 96),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u92 Z1017 92),Z2154,(R u121 Z3027 121)⟩,⟨Z389,(R (R Z1312 u28 28) u58 58),Z2339,Z3333⟩,⟨Z538,(R Z1550 u96 96),(R (R Z2458 u44 44) u64 64),Z3666⟩,⟨Z757,Z1957,Z2795,Z3897⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4134,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),(R Z2196 u59 59),(R u57 Z3112 57)⟩,⟨(R u65 Z449 65),(R u92 Z1370 92),Z2362,Z3439⟩,⟨Z576,Z1755,(R u121 Z2516 121),Z3739⟩,⟨(R Z798 u32 32),(R u101 Z1996 101),Z2842,(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1167 85),Z2255,Z3192⟩,⟨Z479,(R (R u92 Z1442 92) u96 96),Z2381,Z3501⟩,⟨Z648,(R (R Z1813 u97 97) u100 100),(R Z2643 u116 116),Z3817⟩,⟨Z898,Z2045,(R Z2910 u116 116),Z3978⟩⟩,⟨⟨Z181,(R u57 Z1242 57),Z2299,Z3301⟩,⟨Z509,Z1507,(R u63 Z2402 63),Z3574⟩,⟨Z700,(R u37 Z1906 37),(R u52 (R u36 Z2663 36) 52),Z3864⟩,⟨Z944,(R u121 Z2093 121),(R u121 Z2940 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4116,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z1038 u116 116),Z2166,(R u121 Z3040 121)⟩,⟨Z404,(R u92 Z1317 92),Z2343,Z3341⟩,⟨Z545,(R u63 Z1571 63),Z2462,Z3707⟩,⟨Z772,(R u37 Z1961 37),(R Z2802 u117 117),Z3910⟩⟩,⟨⟨⟨Z87,Z4144,Z87,Z87⟩,(R u85 Z1110 85),Z2207,(R u121 Z3138 121)⟩,⟨Z460,Z1393,Z2368,Z3454⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1759 u97 97) u100 100),(R Z2588 u116 116),Z3756⟩,⟨Z807,Z2009,(R u52 Z2860 52),Z3954⟩⟩,⟨⟨Z141,(R u85 Z1171 85),Z2262,Z3204⟩,⟨Z491,(R u21 Z1456 21),Z2386,Z3517⟩,⟨(R Z665 u69 69),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z2650 36) 52),Z3823⟩,⟨Z921,Z2052,(R u57 Z2928 57),Z4023⟩⟩,⟨⟨Z286,(R u121 Z1265 121),(R u101 Z2311 101),(R (R Z3314 u96 96) u127 127)⟩,⟨Z516,(R Z1521 u32 32),Z2413,Z3598⟩,⟨Z719,(R u37 Z1911 37),(R u52 (R u36 Z2667 36) 52),Z3874⟩,⟨(R Z959 u17 17),(R u121 Z2106 121),(R u121 Z2944 121),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4122,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1062 85),Z2170,(R u92 Z3085 92)⟩,⟨(R u1 Z417 1),Z1339,Z2348,Z3415⟩,⟨Z551,Z1596,Z2479,Z3715⟩,⟨Z776,(R u37 Z1972 37),(R u63 Z2811 63),Z3932⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4151,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,Z2218,(R (R Z3179 u58 58) u64 64)⟩,⟨Z469,(R u92 Z1428 92),Z2372,Z3470⟩,⟨(R u92 Z605 92),(R u36 Z1770 36),(R Z2593 u116 116),Z3762⟩,⟨Z814,Z2019,Z2888,Z3963⟩⟩,⟨⟨Z155,Z1215,(R Z2273 u100 100),Z3208⟩,⟨Z498,(R u85 Z1484 85),(R u63 Z2390 63),Z3524⟩,⟨Z675,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z2655 36) 52),Z3835⟩,⟨Z927,(R Z2059 u100 100),(R u121 Z2932 121),Z4027⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1277 121),(R u101 Z2320 101),Z3319⟩,⟨Z520,Z1536,Z2426,Z3613⟩,⟨Z723,(R u101 Z1933 101),Z2768,Z3879⟩,⟨Z980,(R (R Z2138 u44 44) u58 58),(R u121 Z2975 121),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4129,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1083 21),(R (R Z2191 u44 44) u59 59),(R Z3099 u116 116)⟩,⟨(R u65 Z437 65),(R (R Z1364 u28 28) u59 59),Z2356,Z3433⟩,⟨Z557,(R u36 Z1723 36),Z2485,Z3722⟩,⟨Z782,(R u101 Z1986 101),(R u63 Z2824 63),Z3940⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4165,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1144 21),Z2222,(R Z3183 u58 58)⟩,⟨Z474,(R u92 Z1435 92),Z2376,Z3491⟩,⟨(R Z642 u5 5),Z1808,Z2636,Z3773⟩,⟨(R Z824 u96 96),Z2025,Z2901,Z3971⟩⟩,⟨⟨(R u36 Z161 36),Z1224,(R u37 Z2285 37),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z504,(R u85 Z1493 85),Z2395,Z3566⟩,⟨Z687,(R u101 Z1891 101),(R u52 (R u36 Z2659 36) 52),Z3859⟩,⟨(R Z932 u81 81),(R u57 Z2070 57),(R u121 Z2936 121),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R Z349 u69 69),Z1294,Z2330,Z3325⟩,⟨Z529,Z1546,Z2435,Z3658⟩,⟨Z747,(R u101 Z1937 101),Z2791,Z3883⟩,⟨Z989,(R (R Z2143 u44 44) u58 58),(R u121 Z2979 121),(R (R Z4070 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4077 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1020 92),Z2158,(R u121 Z3028 121)⟩,⟨Z400,(R (R Z1314 u28 28) u58 58),Z2340,Z3337⟩,⟨Z539,(R Z1552 u96 96),(R Z2459 u64 64),Z3668⟩,⟨Z763,Z1958,Z2796,Z3900⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4137,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1107 85),Z2198,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u65 Z450 65),(R u92 Z1372 92),Z2365,Z3446⟩,⟨(R (R Z588 u28 28) u44 44),Z1756,Z2541,Z3742⟩,⟨(R Z801 u32 32),(R u101 Z1997 101),Z2851,Z3950⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1168 85),Z2256,Z3193⟩,⟨Z480,(R (R u92 Z1443 92) u96 96),Z2382,Z3505⟩,⟨Z651,(R (R Z1814 u97 97) u100 100),(R Z2644 u116 116),Z3818⟩,⟨Z901,Z2046,(R Z2911 u116 116),Z3979⟩⟩,⟨⟨Z184,(R u57 Z1245 57),(R u101 Z2304 101),Z3302⟩,⟨Z512,Z1517,Z2404,Z3575⟩,⟨Z701,(R u37 Z1907 37),(R u52 (R u36 Z2664 36) 52),Z3866⟩,⟨Z945,(R u121 Z2096 121),(R u121 Z2941 121),(R (R Z4050 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4117,Z35,Z35⟩,(R u21 Z1046 21),Z2167,(R u121 Z3041 121)⟩,⟨Z405,(R u92 Z1325 92),Z2344,Z3372⟩,⟨Z547,(R u63 Z1572 63),Z2468,Z3708⟩,⟨Z773,(R u37 Z1969 37),(R Z2803 u117 117),Z3915⟩⟩,⟨⟨⟨Z88,Z4145,Z88,Z88⟩,(R u85 Z1111 85),Z2211,(R u121 Z3150 121)⟩,⟨Z462,(R u92 Z1422 92),Z2369,Z3456⟩,⟨(R u92 Z594 92),(R (R Z1760 u97 97) u100 100),(R Z2589 u116 116),Z3758⟩,⟨Z808,Z2011,Z2862,Z3957⟩⟩,⟨⟨Z149,Z1180,Z2265,Z3205⟩,⟨Z492,(R u21 Z1467 21),Z2387,Z3519⟩,⟨(R Z669 u69 69),(R u36 Z1825 36),(R u52 Z2651 52),Z3825⟩,⟨Z922,Z2053,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4024⟩⟩,⟨⟨Z287,(R u121 Z1268 121),(R u101 Z2313 101),(R (R Z3315 u96 96) u127 127)⟩,⟨Z517,(R Z1524 u32 32),Z2415,Z3602⟩,⟨Z720,(R u37 Z1912 37),Z2753,Z3875⟩,⟨Z969,(R u121 Z2109 121),(R u121 Z2945 121),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4124,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1066 85),Z2183,(R u92 Z3088 92)⟩,⟨(R u1 Z420 1),Z1341,Z2349,Z3424⟩,⟨Z554,(R (R Z1601 u96 96) u127 127),Z2482,Z3716⟩,⟨Z777,(R u37 Z1974 37),(R u63 Z2814 63),Z3933⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4152,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1140 21),Z2219,(R (R Z3180 u58 58) u64 64)⟩,⟨Z471,(R u92 Z1429 92),Z2373,Z3473⟩,⟨Z613,(R u36 Z1773 36),Z2594,Z3763⟩,⟨Z816,Z2020,Z2889,Z3965⟩⟩,⟨⟨(R u36 Z156 36),Z1218,(R Z2274 u100 100),Z3209⟩,⟨Z500,(R u85 Z1487 85),Z2391,Z3525⟩,⟨Z677,(R (R u36 Z1840 36) u44 44),(R u52 Z2656 52),Z3840⟩,⟨Z928,(R Z2060 u100 100),(R u121 Z2933 121),Z4030⟩⟩,⟨⟨Z331,(R u121 Z1280 121),(R u101 Z2322 101),Z3321⟩,⟨Z521,Z1543,(R Z2429 u127 127),Z3652⟩,⟨Z724,(R u101 Z1934 101),Z2770,Z3880⟩,⟨Z981,(R (R Z2140 u44 44) u58 58),(R u121 Z2976 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4130,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),(R (R Z2193 u44 44) u59 59),Z3105⟩,⟨(R u65 Z440 65),(R (R Z1365 u28 28) u59 59),Z2358,Z3434⟩,⟨Z559,(R u36 Z1726 36),Z2487,Z3724⟩,⟨Z784,(R u101 Z1987 101),(R Z2829 u53 53),Z3943⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1156 85),Z2250,(R (R Z3184 u58 58) u64 64)⟩,⟨Z475,(R u92 Z1436 92),Z2378,Z3495⟩,⟨(R Z644 u5 5),Z1809,Z2639,Z3774⟩,⟨Z883,(R u36 Z2028 36),(R Z2906 u116 116),Z3972⟩⟩,⟨⟨Z173,Z1227,(R u37 Z2287 37),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z505,Z1496,(R u63 Z2398 63),Z3569⟩,⟨Z694,(R u101 Z1895 101),(R u52 Z2660 52),Z3860⟩,⟨(R Z934 u81 81),(R u57 Z2074 57),(R u121 Z2937 121),Z4042⟩⟩,⟨⟨(R Z352 u69 69),(R Z1309 u28 28),Z2332,Z3327⟩,⟨Z531,(R Z1547 u96 96),Z2439,Z3661⟩,⟨Z751,(R u101 Z1938 101),Z2792,Z3885⟩,⟨Z992,Z2144,(R u121 Z2980 121),(R (R Z4071 u32 32) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
