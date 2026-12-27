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
private def s2628954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126458065109076) (lf 57349) (lf 57349)) (lf 10920688686960707141640) (lf 14698602707) (lf 16980599003)) (node (lf 87420906365063) (lf 3691405331) (lf 68725987057693) (lf 3244315)) (node (lf 47832447000599) (lf 103916399665309) (lf 6778806309) (lf 3490135)) (node (lf 88521357615255) (lf 1794255) (lf 131407143362735) (lf 125354526933016))) (node (node (node (lf 4630814725) (lf 138553766936676) (lf 4630814725) (lf 4630814725)) (lf 12685025453) (lf 1540282755446358086) (lf 9445872513900345000124)) (node (lf 3422740499) (lf 34638307581975) (lf 139103322218653) (lf 3162411)) (node (lf 118209782145159) (lf 4228341791) (lf 61029808365607) (lf 3228009)) (node (lf 88521357631641) (lf 15906611405) (lf 1153054011597390000) (lf 100066161770526))) (node (node (lf 4764917767) (lf 7449600047) (lf 119311441764505) (lf 141303956250849)) (node (lf 46731190542357) (lf 16711606441) (lf 52232909938719) (lf 3506487)) (node (lf 10404369013426501148690) (lf 1548465) (lf 8121098341) (lf 3408249)) (node (lf 1351717) (lf 14966972615) (lf 2056419) (lf 125355600674856))) (node (node (lf 9740061023700435124228) (lf 11879702673) (lf 14967087323) (lf 3522821)) (node (lf 117108525670533) (lf 12685107355) (lf 53332555735073) (lf 3195211)) (node (lf 85835946946058649289785356) (lf 125358017388676) (lf 139104127590605) (lf 3441023)) (node (lf 56628540153895) (lf 132505178595473) (lf 16712130791) (lf 123157516910646)))) (node (node (node (node (lf 1106053) (lf 123159664394326) (lf 1106053) (lf 1106053)) (lf 11879653541) (lf 1531274456545771588) (lf 2072701)) (node (lf 113810124972175) (lf 12282388627) (lf 105181121517887267174711324) (lf 3490077)) (node (lf 84023517546408279781031942) (lf 12685058205) (lf 6778560549) (lf 3277149)) (node (lf 8191210140627843104918) (lf 6241787981) (lf 7584211053) (lf 138548666662936))) (node (node (lf 11074117765) (lf 15906218149) (lf 119311441748167) (lf 8255168575)) (node (lf 12013707411) (lf 1396149973036613654) (lf 139103053652125) (lf 3309867)) (node (lf 13745439023113) (lf 11732412989545260630046) (lf 131407143297191) (lf 3162479)) (node (lf 10805829785) (lf 5436465223) (lf 811059) (lf 123155906297886))) (node (node (lf 10134610055) (lf 16040468655) (lf 123709622493337) (lf 1157563659344281824)) (node (lf 29139004465157) (lf 12148088985) (lf 105784551419033653416149022) (lf 3277117)) (node (lf 102814874558611) (lf 2105505) (lf 1621357445350457384) (lf 3506553)) (node (lf 55528894275589) (lf 14966972559) (lf 1859763) (lf 138549740404776))) (node (node (lf 756688309946753158) (lf 11879686289) (lf 16846119067) (lf 3293455)) (node (lf 7822230220957885309074) (lf 9224227824150620029082) (lf 1585320401457250336) (lf 3342667)) (node (lf 103914654638235) (lf 56630687883271) (lf 1135037413527748780) (lf 92368640737296)) (node (lf 10847144907794660253702) (lf 132506252353681) (lf 16577781943) (lf 136351656640566)))) (node (node (node (node (lf 1089541) (lf 136353804124246) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 119311307415701) (lf 1711436586065559612)) (node (lf 927837191354310790) (lf 1387141674136125476) (lf 139103053766869) (lf 3227941)) (node (lf 118207768879239) (lf 16980091037) (lf 1099008066820260004) (lf 3440993)) (node (lf 1318945) (lf 5167947789) (lf 132507192107217) (lf 100066027552796))) (node (node (lf 13221798021) (lf 1433647) (lf 9076798002144061571270) (lf 210014103650366)) (node (lf 7748434236364146507923) (lf 12282290327) (lf 53332690034719) (lf 3375413)) (node (lf 1261025489527685128) (lf 12819292319) (lf 1108012517094375590) (lf 3342703)) (node (lf 15100813471) (lf 7449731143) (lf 2056437) (lf 136350046027806))) (node (node (lf 13355901063) (lf 12819226767) (lf 1117012018962530456) (lf 3252619)) (node (lf 83418980732527781374738436) (lf 16711491737) (lf 123710025162911) (lf 3350935)) (node (lf 120409073901723) (lf 46734412128261) (lf 68727060930605) (lf 3375485)) (node (lf 125905424130181) (lf 62128917192783) (lf 16712114389) (lf 123157382692916))) (node (node (lf 86321394720901) (lf 16174686377) (lf 68725987057755) (lf 3326229)) (node (lf 17044108140563) (lf 33538661785629) (lf 9445746397716005126304) (lf 3277139)) (node (lf 6936696433977169445004) (lf 127008023044231) (lf 7584210991) (lf 136349106503696)) (node (lf 100617059360903) (lf 6107603027) (lf 17249018101) (lf 1835104)))) (node (node (node (node (lf 4630585349) (lf 131956428636256) (lf 4630585349) (lf 4630585349)) (lf 4094009381) (lf 9002984002601856041108) (lf 139105067180221)) (node (lf 7674638256168252850312) (lf 103915996995749) (lf 139103322218709) (lf 3211559)) (node (lf 118209782145171) (lf 139100905906333) (lf 1892455) (lf 3195235)) (node (lf 18143888220177) (lf 15906513101) (lf 1153054011731837104) (lf 123155772080156))) (node (node (lf 2617319431) (lf 4228243495) (lf 9076798002144061472918) (lf 17249050873)) (node (lf 29139004465171) (lf 1499305) (lf 6510338127) (lf 3522869)) (node (lf 10404224882845128286226) (lf 860289795624386718) (lf 6913040425) (lf 3391859)) (node (lf 15100813469) (lf 14027448519) (lf 2056439) (lf 1376296))) (node (node (lf 22541666164743) (lf 1450033) (lf 6241869907) (lf 3350935)) (node (lf 117110136283283) (lf 4228341787) (lf 1008928926708973774) (lf 3293509)) (node (lf 981886983952621714) (lf 117111747289221) (lf 132507057823917) (lf 3539325)) (node (lf 1026919682631073957) (lf 62128917192721) (lf 16980549813) (lf 138550545711156))) (node (node (lf 112710479093893) (lf 1466419) (lf 68725987057749) (lf 3408153)) (node (lf 30238650343447) (lf 11658900734477227884572) (lf 15504023779) (lf 3490133)) (node (lf 8117414155484147122316) (lf 745551) (lf 13503521126143398363182) (lf 1245208)) (node (lf 819750800968704134) (lf 12470404365078758055954) (lf 8389615707) (lf 2031736))))) (node (node (node (node (node (lf 155653) (lf 131955623329876) (lf 155653) (lf 155653)) (lf 11342766245) (lf 14430134419) (lf 16980598971)) (node (lf 96216999387271) (lf 12550840499) (lf 68725718556749) (lf 3277083)) (node (lf 47832446984211) (lf 139100906021045) (lf 55531981545509) (lf 3539287)) (node (lf 122606352326811) (lf 14631420108) (lf 131957436039342) (lf 126454038577176))) (node (node (node (lf 78582687194285503361908741) (lf 131956831289446) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15906250925) (lf 1540282755446358038) (lf 9445872513899808129212)) (node (lf 5570224147) (lf 1396149973036711974) (lf 139103053717709) (lf 3195179)) (node (lf 6715326495144419672198) (lf 4228309039) (lf 56631493189671) (lf 3178861)) (node (lf 88521357631633) (lf 15906480269) (lf 1007699) (lf 1294366))) (node (node (lf 4765048839) (lf 91277957943850287122137102) (lf 136904298930391) (lf 17249018097)) (node (lf 29138736029701) (lf 1482921) (lf 6376054863) (lf 3522871)) (node (lf 87421711769747) (lf 1548449) (lf 7584129065) (lf 3424633)) (node (lf 29140078370853) (lf 16040714439) (lf 2056403) (lf 126455112319016))) (node (node (lf 92918464454791) (lf 16174686383) (lf 16846135515) (lf 3547567)) (node (lf 117110136348821) (lf 12819325083) (lf 1585320401457348688) (lf 3244363)) (node (lf 85837127537679366701088780) (lf 1630279) (lf 139104127590573) (lf 3539327)) (node (lf 30239724199943) (lf 132506252353741) (lf 16712130775) (lf 125356540198966)))) (node (node (node (node (lf 1204357) (lf 125358687682646) (lf 1204357) (lf 1204357)) (lf 792726454291169416) (lf 1531274456545771540) (lf 68726792364093)) (node (lf 96217938911367) (lf 837769598330101906) (lf 123709890978005) (lf 3522847)) (node (lf 87421443301523) (lf 16980091061) (lf 59930162274341) (lf 3211615)) (node (lf 8191210140627843104910) (lf 7315529805) (lf 62129856946257) (lf 86871887822876))) (node (node (lf 13221601413) (lf 12684992653) (lf 122610110881991) (lf 210014909087838)) (node (lf 10403111059) (lf 12282388647) (lf 1826911) (lf 3326251)) (node (lf 10330320810210796666888) (lf 12819325111) (lf 1108016365720846534) (lf 3211631)) (node (lf 123705863954585) (lf 6376005711) (lf 679987) (lf 125354929586206))) (node (node (lf 11208351879) (lf 12819226791) (lf 136903762026649) (lf 3162371)) (node (lf 46732801187861) (lf 1384601) (lf 123710025195735) (lf 3211583)) (node (lf 120407060603027) (lf 1153025970829394080) (lf 1941613) (lf 3539321)) (node (lf 10773348923201055662084) (lf 16040714383) (lf 9224480056518695862450) (lf 1474612))) (node (node (lf 756688309946753156) (lf 16174686381) (lf 9224371956933029675162) (lf 3522833)) (node (lf 7822230218758660702340) (lf 1548349) (lf 1585320401323032608) (lf 3178833)) (node (lf 86322065875085) (lf 1468229558850871302) (lf 1957999) (lf 1179664)) (node (lf 127005338443943) (lf 1080978823360118928) (lf 16577650871) (lf 138550679928886)))) (node (node (node (node (lf 872488965) (lf 138552827412566) (lf 872488965) (lf 872488965)) (lf 1532079) (lf 9003002018649834406084) (lf 14020088513050138345532)) (node (lf 82209907429028706310520840) (lf 1387141674136125460) (lf 121510733455517) (lf 3309861)) (node (lf 118209782161559) (lf 103915996946589) (lf 1062975421309026468) (lf 3490145)) (node (lf 18144022470681) (lf 7315628109) (lf 132507192107185) (lf 1277980))) (node (node (lf 7231862348606289805445) (lf 3288719399) (lf 8191327264458147414166) (lf 1720442135247568958)) (node (lf 1220629) (lf 9076653868811560468630) (lf 53332690001999) (lf 3391797)) (node (lf 1261025489527668744) (lf 12819226783) (lf 1108016365720617126) (lf 3457393)) (node (lf 123705863938201) (lf 7449862223) (lf 2007267) (lf 138549069316126))) (node (node (lf 13356032135) (lf 16040583343) (lf 1117015867454570648) (lf 3260675)) (node (lf 86321931657363) (lf 1116992775226982552) (lf 123710025097375) (lf 3547567)) (node (lf 120409073868947) (lf 55531042021381) (lf 13429734148748914294828) (lf 3391869)) (node (lf 125906229502117) (lf 53331750412305) (lf 16712114357) (lf 125356405981236))) (node (node (lf 95118293082253) (lf 132503030800529) (lf 53332555816989) (lf 3162391)) (node (lf 30238247673875) (lf 68723570810925) (lf 9445746397715736690848) (lf 3375445)) (node (lf 8117288054694580748428) (lf 117661570228358) (lf 7449927759) (lf 138548129792016)) (node (lf 127005875364007) (lf 5704933395) (lf 1153058410315284696) (lf 1867876)))) (node (node (node (node (lf 2483134469) (lf 136354475212896) (lf 2483134469) (lf 2483134469)) (lf 7315234853) (lf 9003002017000365523092) (lf 139104664527037)) (node (lf 7674638256168252833928) (lf 12685058213) (lf 123709890928797) (lf 3227943)) (node (lf 100615985488007) (lf 9298010295745849426076) (lf 6913024039) (lf 3228003)) (node (lf 53328528777241) (lf 14832738501) (lf 1085498367919390896) (lf 131951865233436))) (node (node (lf 4764803079) (lf 3154436111) (lf 9076798001593970114710) (lf 141304224686305)) (node (lf 46732801122323) (lf 1499289) (lf 53332689936415) (lf 3359031)) (node (lf 10404368998033204142098) (lf 1564861) (lf 8121098343) (lf 3506547)) (node (lf 123705863905425) (lf 14966989007) (lf 2023651) (lf 116559507521576))) (node (node (lf 13745036271621) (lf 11216124826914795126824) (lf 6376087635) (lf 3416479)) (node (lf 117108525703317) (lf 8254873627) (lf 1004422578034032798) (lf 3227975)) (node (lf 1286173) (lf 125908377182341) (lf 139104396091597) (lf 3359103)) (node (lf 1368103) (lf 12396716465226540220432) (lf 16443547861) (lf 1490998))) (node (node (lf 918828891648401540) (lf 3691421747) (lf 53332555767837) (lf 3424537)) (node (lf 47830836387863) (lf 12685107381) (lf 1876069) (lf 3359063)) (node (lf 8117414157133615890572) (lf 181425459019852) (lf 132507192058063) (lf 116558433779736)) (node (lf 1384489) (lf 14430150867) (lf 8389615675) (lf 2064508))))) (node (node (node (node (node (lf 155655) (lf 136353669906516) (lf 155655) (lf 155655)) (lf 11879653543) (lf 14698569875) (lf 16846119099)) (node (lf 113809185431687) (lf 12148170899) (lf 68725718556701) (lf 3293467)) (node (lf 47832447049751) (lf 139100906021021) (lf 7315693637) (lf 3391835)) (node (lf 7010483411371519295630) (lf 1679437) (lf 131407076245678) (lf 131951596797976))) (node (node (node (lf 9463472261) (lf 136354877866086) (lf 9463472261) (lf 9463472261)) (lf 12684992677) (lf 1540278906820018198) (lf 9335178535360133824700)) (node (lf 82814444134824463330082835) (lf 1396149973036711958) (lf 121510330736797) (lf 3244331)) (node (lf 1253401) (lf 4228309023) (lf 61029808136231) (lf 3309933)) (node (lf 10805829789) (lf 8707854109071898083468) (lf 1007667) (lf 116558836432926))) (node (node (lf 11208302727) (lf 11879702695) (lf 123709622509721) (lf 17249018081)) (node (lf 46730922074117) (lf 1482905) (lf 6376054815) (lf 3522875)) (node (lf 102815008792731) (lf 2105533) (lf 8120999977) (lf 3449251)) (node (lf 29139809902597) (lf 13893165199) (lf 2056371) (lf 131952670539816))) (node (node (lf 92918464454789) (lf 132503030849681) (lf 16846151899) (lf 3383707)) (node (lf 117110136283269) (lf 12550824091) (lf 12986944728738600452128) (lf 3260747)) (node (lf 85837127663781805736280084) (lf 56630687948871) (lf 1080994217999302828) (lf 85771570872336)) (node (lf 56628540203047) (lf 123709085556881) (lf 16712130743) (lf 126456051843126)))) (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (lf 163831125229612) (lf 1531270608053633044) (lf 1711436586065690716)) (node (lf 113811198828687) (lf 1482805) (lf 139103322218715) (lf 3293473)) (node (lf 100615985504407) (lf 12684992669) (lf 130307497435301) (lf 3318163)) (node (lf 8191210140627843072142) (lf 6241755205) (lf 62129856946225) (lf 92369446043676))) (node (node (lf 11074183301) (lf 15906349229) (lf 119311441649815) (lf 210014909087806)) (node (lf 12013723795) (lf 12819292327) (lf 53332690034775) (lf 3457327)) (node (lf 1261025489527685140) (lf 12819325087) (lf 1108016365720846502) (lf 3244399)) (node (lf 10805829777) (lf 7449747535) (lf 1666398938913718322) (lf 126454441230366))) (node (node (lf 13355835527) (lf 11745419407) (lf 136904298930329) (lf 3187075)) (node (lf 46732801122309) (lf 2039977) (lf 123710025195679) (lf 3309887)) (node (lf 120409073885339) (lf 1613893) (lf 68727060930661) (lf 3187075)) (node (lf 125905692598437) (lf 8781650092566125265038) (lf 16980582645) (lf 116560312827956))) (node (node (lf 1155085) (lf 132503030833297) (lf 1810525) (lf 3490067)) (node (lf 7822230220957885309060) (lf 33539064504349) (lf 9445746397716005191888) (lf 3162451)) (node (lf 103914386186381) (lf 127008023109831) (lf 7584211047) (lf 116557896908816)) (node (lf 127005875314855) (lf 1728595) (lf 2039929) (lf 1736788)))) (node (node (node (node (lf 1409359877) (lf 125359358771296) (lf 1409359877) (lf 1409359877)) (lf 12483674284) (lf 8117540287063797563540) (lf 14020088513050138345532)) (node (lf 6493974569610265067656) (lf 1387137825643986964) (lf 139103053766813) (lf 3326245)) (node (lf 100615985488019) (lf 139100905971885) (lf 1099004218327990436) (lf 3514795)) (node (lf 18144022437905) (lf 14027432133) (lf 132507191877809) (lf 116558702215196))) (node (node (lf 1105927) (lf 4228259887) (lf 9076798002144061571222) (lf 141304224751857)) (node (lf 29138736029715) (lf 1499317) (lf 6510338135) (lf 3424565)) (node (lf 10805780631) (lf 105015911309471) (lf 9076870067985174806694) (lf 3482023)) (node (lf 10805813393) (lf 6375989263) (lf 2007251) (lf 98967321215016))) (node (node (lf 1122313) (lf 16040452239) (lf 1117015867454554264) (lf 3293443)) (node (lf 99516339626131) (lf 4228358203) (lf 122610245099679) (lf 3178821)) (node (lf 837756402579759250) (lf 1459221259950268420) (lf 139104396091621) (lf 3416479)) (node (lf 125906229436549) (lf 62128917192781) (lf 16980549861) (lf 126455917625396))) (node (node (lf 112710479126669) (lf 16174686353) (lf 68725718605909) (lf 3277079)) (node (lf 47830433718291) (lf 68723570810909) (lf 9445746396616225063072) (lf 3391829)) (node (lf 8117414157133615939732) (lf 126457663250566) (lf 7449927727) (lf 92369177608216)) (node (lf 127005338427527) (lf 6107619411) (lf 2056315) (lf 1884262)))) (node (node (node (node (lf 2483200005) (lf 131956697071716) (lf 2483200005) (lf 2483200005)) (lf 7315365933) (lf 9003002018649834291348) (lf 9445872513900345131228)) (node (lf 1543675923) (lf 9002857884217955877012) (lf 139103322218701) (lf 3309863)) (node (lf 118208171532423) (lf 1564735) (lf 7449927751) (lf 3309923)) (node (lf 53328528744465) (lf 15906480325) (lf 9445818464107209818288) (lf 136349911810076))) (node (node (lf 4764852231) (lf 7449468967) (lf 123709622509781) (lf 17249050865)) (node (lf 15944596496389) (lf 2039991) (lf 6510338079) (lf 3408183)) (node (lf 10404369013426501156891) (lf 12819341473) (lf 7584145449) (lf 3252619)) (node (lf 15100813465) (lf 16040730831) (lf 2023635) (lf 117659019165736))) (node (node (lf 22541666164741) (lf 11879702697) (lf 8255135771) (lf 3449251)) (node (lf 117108257235077) (lf 94905178124558541550665754) (lf 1843297) (lf 3342663)) (node (lf 33537319477269) (lf 125358554316997) (lf 139104396091565) (lf 3383707)) (node (lf 30239724216359) (lf 132506252353743) (lf 16443547829) (lf 116560447045686))) (node (node (lf 918828892453732493) (lf 3959857203) (lf 68725987057741) (lf 3490073)) (node (lf 30238247673863) (lf 12685107357) (lf 7315693667) (lf 3408215)) (node (lf 34636831121435) (lf 1695949) (lf 132507192058031) (lf 117657945423896)) (node (lf 22542605918217) (lf 14698586323) (lf 1007707) (lf 123159530176596))))) (node (node (node (node (node (lf 141838207991812) (lf 138552693194836) (lf 141838207991812) (lf 141838207991812)) (lf 11342766217) (lf 1744981) (lf 138555311210682)) (node (lf 96217938927759) (lf 12550856883) (lf 68725718491165) (lf 3326235)) (node (lf 47832446984199) (lf 12685058221) (lf 7315693605) (lf 3440987)) (node (lf 8191075032088930599054) (lf 5436448837) (lf 1974385) (lf 136349643374616))) (node (node (node (lf 10000343173) (lf 138553901154406) (lf 10000343173) (lf 10000343173)) (lf 11611185293) (lf 1540282755446259734) (lf 9445872510601273245884)) (node (lf 10134659219) (lf 1396146124410372118) (lf 139103053717661) (lf 3260715)) (node (lf 18143619768341) (lf 4228243487) (lf 127008828350631) (lf 3342701)) (node (lf 123705863954589) (lf 1695823) (lf 811091) (lf 117658348077086))) (node (node (lf 13355786375) (lf 11879702671) (lf 136904298930389) (lf 17248952545)) (node (lf 46732801155093) (lf 2039989) (lf 6375989279) (lf 3178813)) (node (lf 120407194837147) (lf 12685025441) (lf 8121098281) (lf 3473785)) (node (lf 55528894308389) (lf 16040845519) (lf 1859795) (lf 136350717116456))) (node (node (lf 756688309476966532) (lf 132503030833321) (lf 14967070875) (lf 3326217)) (node (lf 6641530511650192507012) (lf 16845856923) (lf 1585320401457348640) (lf 3293515)) (node (lf 85837127663781805736230924) (lf 47834057990151) (lf 1135039063399170220) (lf 86871082516496)) (node (lf 56628540137479) (lf 132505178579089) (lf 16577781975) (lf 131953610063926)))) (node (node (node (node (lf 9798992004) (lf 131955757547606) (lf 9798992004) (lf 9798992004)) (lf 1433773) (lf 1531274456545656852) (lf 1711436586065690684)) (node (lf 927837190414786694) (lf 33538661834773) (lf 123709890977949) (lf 3178789)) (node (lf 118208171548823) (lf 16980091053) (lf 1099008066820260036) (lf 3375457)) (node (lf 8191210140077751713934) (lf 7315497029) (lf 13577312605488510795824) (lf 98966515908636))) (node (node (lf 13221666949) (lf 15906218125) (lf 118211661586583) (lf 210014908956734)) (node (lf 12013756563) (lf 12819292311) (lf 6510338139) (lf 3178801)) (node (lf 1261021641035644936) (lf 12819292335) (lf 1071983720075411622) (lf 3285391)) (node (lf 123705863954577) (lf 6375989319) (lf 2023669) (lf 131951999451166))) (node (node (lf 11208417415) (lf 16040452263) (lf 1008925627905638552) (lf 3227907)) (node (lf 83417800140907063963435012) (lf 2039961) (lf 123710025162959) (lf 3326271)) (node (lf 120407194820755) (lf 55531042086981) (lf 68727060930637) (lf 3219847)) (node (lf 125906229469349) (lf 1712209) (lf 16712114405) (lf 117659824472116))) (node (node (lf 24740957921293) (lf 11879653521) (lf 53332555817045) (lf 3178773)) (node (lf 1237015) (lf 68723570860085) (lf 9445746397716005191840) (lf 3227987)) (node (lf 121506572230797) (lf 127007486173319) (lf 7584211023) (lf 131951059927056)) (node (lf 127004935774343) (lf 5839167571) (lf 3080313) (lf 1753174)))) (node (node (node (node (lf 2483101701) (lf 126458870415456) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 9003002018649834406036) (lf 1711436585126035516)) (node (lf 7674638256168252850316) (lf 1387141674136010772) (lf 123709890928845) (lf 3162407)) (node (lf 118208171532435) (lf 139100905971869) (lf 1099008066820014244) (lf 3162467)) (node (lf 53328528793625) (lf 14832771277) (lf 1153054011731837136) (lf 117658213859356))) (node (node (lf 1543577607) (lf 7449485359) (lf 9076770979996205891734) (lf 141304224751841)) (node (lf 46730922074131) (lf 12282405033) (lf 53332690001951) (lf 3506485)) (node (lf 1269787) (lf 105015642808479) (lf 8121016421) (lf 3359091)) (node (lf 123705863938193) (lf 7449731087) (lf 2007219) (lf 100066832859176))) (node (node (lf 13745036271623) (lf 8781505959783715618958) (lf 6376104027) (lf 3326211)) (node (lf 117108525670547) (lf 4094124083) (lf 122609976598687) (lf 3227973)) (node (lf 981886983818403986) (lf 125908377247941) (lf 132507057823949) (lf 3441021)) (node (lf 810742502202318980) (lf 53331750395921) (lf 16980549845) (lf 131953475846196))) (node (node (lf 95118293049477) (lf 8855234388183685070992) (lf 68725718605853) (lf 3375385)) (node (lf 17044108140551) (lf 11658617006051033448476) (lf 194620404039779) (lf 3424597)) (node (lf 8117414157133615939724) (lf 745549) (lf 7449731119) (lf 98966247473176)) (node (lf 127005875298439) (lf 5839151123) (lf 1024123) (lf 1966192)))) (node (node (node (node (lf 4630683653) (lf 136354743648356) (lf 4630683653) (lf 4630683653)) (lf 11879686309) (lf 1761367) (lf 9445872513900345131196)) (node (lf 5570207763) (lf 1499191) (lf 123709890863261) (lf 3408169)) (node (lf 118209782210711) (lf 4228341815) (lf 6912794663) (lf 3342691)) (node (lf 10625756950164884652048) (lf 13758931085) (lf 1153054011731607728) (lf 92369580261406))) (node (node (lf 2617434119) (lf 4228243471) (lf 136903762043093) (lf 17249050849)) (node (lf 29139004497941) (lf 12282306713) (lf 6376087639) (lf 3424567)) (node (lf 10404369013426366930962) (lf 1564849) (lf 8121016361) (lf 3375481)) (node (lf 15100813457) (lf 14027448463) (lf 2023603) (lf 123156577386536))) (node (node (lf 22541666230281) (lf 132503030849705) (lf 104576584825608357357961242) (lf 3514795)) (node (lf 99516339626117) (lf 12819341499) (lf 53332690051105) (lf 3162443)) (node (lf 51129505521685) (lf 116561924366468) (lf 132507057627309) (lf 3408255)) (node (lf 30239321546759) (lf 123709085573265) (lf 16443416757) (lf 117659958689846))) (node (node (lf 9961593105864873598982) (lf 3557187603) (lf 53332555702301) (lf 3522841)) (node (lf 47830433718279) (lf 16980091067) (lf 6778806341) (lf 3424599)) (node (lf 86441664234464075638292494) (lf 1794253) (lf 132507191861423) (lf 123155503644696)) (node (lf 2751766537) (lf 14295916691) (lf 1007675) (lf 125358553464916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20a63f2853b0fcd 0x19ee33d87450e21 0xc94415c5f70c5d 0x20be1f78422905b) (w 0x89e112822702e1 0x109a418c5a30c5d 0x20ce33b86650df6 0x188a41ac39f00f5)) (q (w 0x109a311c6270b62 0x31c1494627896e 0x1d7437d483784f6 0x20ee3ae86ba9073) (w 0x9ec09682a50cee 0x20b241fc0c7107b 0x1d543a94841897a 0x144c2d985169087))) (q (q (w 0xc8c0ee82a28a27 0x1a3c35281cb041a 0x192c327864d0ca2 0x9540474517800e) (w 0x16fc2e4852c84ab 0x211e080812c908b 0x105c2aa802f06c1 0x175c300861d0826)) (q (w 0x20e433b484987fa 0xa92426c4231097 0x1b04427c62f0b4a 0x1c0432e865f0ec2) (w 0x13341c148518dfe 0x16ac211485389a6 0x215e06b800e90ab 0x21662098417005e)))) (q (q (q (w 0x105620e85b50829 0x175c30e85c3082d 0x216e13d82a4883b 0xfbc205485d820a) (w 0x10d42f3837490bf 0x1d743ad48618866 0x10cc2de843890c7 0x10e605f82928867)) (q (w 0x1f4a313c0fb0c4d 0x21963eb87d90aaa 0x200c40385550ffd 0xcb41998214900f) (w 0x1fe422687f0865b 0x1d7439f444d8ef2 0x1bca433c5ef0eb6 0x1ec23aec6fb0eba))) (q (q (w 0x1b82434c81b0362 0xb2c3e346e18e9e 0x6a43d447c7859e 0x1cdc2d641a9837a) (w 0x17342f947378cca 0x21b62e885f290d7 0x1d6e332875b0c5d 0x1ac2437c7450d69)) (q (w 0x1d5437a48719076 0x19743a185ee90e7 0x21de38a871290eb 0x50622e82db0281) (w 0x1f1c3ba82cd0f0d 0x11762fb862a85b7 0x1d1437b43b7876e 0x21e626884348f8f))))) (q (q (q (q (w 0x1b1a43dc5a30c55 0x21d4388487d8e9a 0xb1416187748e23 0x21fe2fb862c90eb) (w 0x220632d87410bdd 0x220435948838dea 0x221613d82951103 0x8ee11f823b0545)) (q (w 0xa520c3c1a1030d 0x17343ec488784f6 0x155431148898ba6 0x1a2632f86889117) (w 0x22362e685d71009 0x223e16282cb0f69 0xdec354870d0dcd 0x3640074891841a))) (q (q (w 0x225618586209127 0xbac31048978bb2 0x5860b1816108da 0x58e10686590d55) (w 0x1aae35987550e81 0x188244cc3fb082d 0x85244dc3170bb2 0x175c20b489d8c06)) (q (w 0x12941c1489f894e 0x1d5435948a18926 0x12a42ad86229147 0x1be438a86b6914b) (w 0x22a638a86f8914f 0x1ff2455c1bd0fa1 0x6843d448ad837a 0x1d143a148af8366)))) (q (q (q (w 0x103443987409163 0x18ba459c3ef0bde 0x169431748b58bfa 0x22e6300846a916f) (w 0x11aa354c6a90419 0x167a0a5c4050296 0x99c2d0440584e2 0x20c421148bb8aba)) (q (w 0x22fe2408166917b 0xa2a460c36d0fdd 0xb3416381f90426 0x118c2e580ad1187) (w 0x105c20c839b0706 0x181a462c2b10ba2 0x7e42e5821308c6 0x104c16686391186))) (q (q (w 0x2314053800f005e 0x17cc1fd88610562 0x21bc3ab48618ba2 0xbd4308829310df) (w 0x2162462c0bf0902 0x17dc46248599142 0x1d143ab48c784f6 0x232e43786109193)) (q (w 0x172c0e385f5052e 0x1f6c16082ab0f72 0x224a160c2f5118e 0x2cc16087cb01ca) (w 0x1fec28784190fe6 0xe0c25183a10736 0x21643c9846d08c2 0xb02072c3fb0ba2)))))) (q (q (q (q (q (w 0x18e43fd42c18902 0xe0c1ab87f30582 0x2a43e585cb08ca 0x2cc017800f01b2) (w 0x1e4c07284170826 0x17442f9886110b2 0x17841b987ed07f6 0x1842072c52700a6)) (q (w 0x18e440942c18902 0x17dc308485985ea 0x224e2fb860e90c3 0x119c26c48c78a96) (w 0x13660c681850782 0x1082302c6050b95 0x199437d88cd896a 0xdec370872a919f))) (q (q (w 0x1d1437f472b8af2 0x1d1435f48d18ec2 0x18bc15186bf8ec2 0x234e39e864e8e8b) (w 0x159a46ac0070d4a 0x235e28785150452 0xc0e18183150429 0xdec00388d30dc5)) (q (w 0x23661ad88d691a7 0x1b8a46dc27b0521 0x233c37948dd8e7a 0x51c24a846a919f) (w 0x238613d82a291bf 0xc1618283190429 0x172a18cc6590cad 0x11a43034657850e)))) (q (q (q (w 0x10bc46184698b96 0x14c0c5818d0156 0x181e38a8700885f 0x17dc30646598d82) (w 0x230e30085ca8e03 0x10ba471c44f0be5 0xc943a2442f834a 0x7e2472c5f7097a)) (q (w 0x173c2f948e7857a 0xee42af838291d3 0x165a2afc59f0b32 0x17ca475c59f0446) (w 0x7e2476c5d1087e 0xa9a477c245040a 0x9ec21386598cb2 0x12d43ed88f18202))) (q (q (w 0x23c2479c7cb06c6 0xb1c47948f5896a 0x23ce3f781db057a 0x19fa47bc8430cf1) (w 0x10bc3ca467f8cc6 0x9ec47288c50f4a 0x1f34109824d0496 0xaf416381f90fba)) (q (w 0x23b421585f7059a 0x76c2f085f311e6 0x10be304852700a6 0x152c2a685991005) (w 0x1ad432e87570c1e 0x6941a582eb0522 0x239446287a50f2a 0x1f74125824504f6))))) (q (q (q (q (w 0x17dc0ed82bd03f2 0x1ffc16687bb038e 0x174c2e885cf0f9a 0x1de42948053085e) (w 0x174e060878e885f 0x183420787c70ead 0x144428a854b069a 0x23ce2d1840a8f8f)) (q (w 0x197c3ab86f90c22 0x1be635a86b70cba 0x193e328864f000d 0x1f1a328c2eb106d) (w 0x1bdc20548f98b9e 0xa4c3ab85ab0cba 0x143a37bc6f90c22 0x23e440548fb8b9e))) (q (q (w 0x102a47ec1c1038e 0x7e2467c3ef119e 0x23fe1a582bd0496 0x240614a85ab0815) (w 0x23fa481c6b30dea 0x4cc100819104b2 0x9141a5420183b6 0x6d447388ff8496)) (q (w 0x80402f87930ed6 0x240c32d86790d3e 0x1bdc17a82eb00a6 0xb3406384790bee) (w 0x1fca100c42f0ef2 0x8040e081c711f2 0x1de406384790a4e 0xb343dc85f7085e)))) (q (q (q (w 0x167c1cc85688403 0x5140c4442f8b32 0x1a7e26e844e8ad3 0x804473c2c70f95) (w 0x241602f81308403 0x1832302c4010c09 0x198c3614907871e 0x24260f582148d87)) (q (w 0x221a0bbc14502ed 0x198c35c490b818e 0x1ae61a987f28cc7 0x242a46ac8d50419) (w 0x15340e3860d10de 0x190c16687f70f72 0x17dc3e584790fb6 0x1fcc15e87790402))) (q (q (w 0x197435a890a921b 0x18340bd87570f22 0x23ec46b854b0742 0x75c018802d0052) (w 0xd2415e81f9041e 0x7042f886090c86 0x23e417582f50406 0x1f2c2fb80c70dee)) (q (w 0x1de42938053121a 0x240a014c4790402 0xd3428a4203818e 0x1bd4101840f0382) (w 0x1be41494349818e 0x1a9410645f18b4a 0x1ad62d1860c8d4b 0x1b8c1bd46f58816))))))) (q (q (q (q (q (q (w 0x1fcc2a187f68dc7 0xbee17d82148df3 0x852014c2c70051 0x1cca180c3130602) (w 0x180c32b43138e6a 0x914102821503f2 0x11aa102c59f11d6 0x1d5433c446b828e)) (q (w 0x1be43dc46578d66 0x1cce06382948d67 0x1d5e07c8325107d 0xa2a2e9c0c70ba5) (w 0x6343d1483f815e 0x13aa46bc191032e 0xf6423d81330cf6 0x6943b5879300be))) (q (q (w 0x1d5c3d1818d035a 0x31c126824b11ae 0xaf43e581f90fb6 0x17cc215842d058e) (w 0x1ee42e680530c72 0x19ee2b1851087b3 0xaa21a4c7550691 0x17841ec42a981f2)) (q (w 0x1e8a1ecc2cd0ef2 0x1f2c41f8757031e 0xe0c30085cb058e 0x91446b85990ab6) (w 0x1f6c109824d0496 0x63e2e6863503f2 0xe5c2af82210c45 0x180c1c182150ab6)))) (q (q (q (w 0x7cc15585cb0c02 0x10b42148205031e 0x1fdc31a85f30856 0x149c29480530bc2) (w 0xb341ec85cd06da 0x192c003418f8ef2 0xc9415442058c9a 0x22240e388208443)) (q (w 0x63c3fd42a98b9e 0x11ec20540298052 0x109441c86b0831f 0xaae1f781011216) (w 0xd8c15582bd0fd5 0x211c42584248557 0x1bf21ecc3ef0202 0x109426f88210692))) (q (q (w 0x40447883d9038e 0xaf416687eb0f92 0x149c0ed83630556 0x31c014881307de) (w 0xd263bc82c70fb2 0x10921ecc47b09cd 0x40413d84298cb2 0x1f2415482aa8857)) (q (w 0x222421587eb03da 0xd8c40983ef0692 0xaa6014877903b6 0xaae23c80c7119d) (w 0x1ca21a4c0ef084d 0x162c2bc82f710fa 0x87416a8241075a 0x1844306882b0c56))))) (q (q (q (q (w 0x1c3c3a8876109c6 0x1bec37f86650cba 0x12d446788cd0182 0x11e428c83630bee) (w 0xaae1b182ab07de 0x3bc32d86bd054d 0x92c47e84d90406 0x76c0fc87bd049a)) (q (w 0x9ec2fb80c700a6 0x1e9c0d282cd0fbe 0xaf43ef827b11ca 0x17dc37b88590f2e) (w 0x149c0ed84dd018e 0xa410082ab08f2 0xb1c3e742018ef2 0xa415482ab0402))) (q (q (w 0x1d4c43042018ef2 0xd3420442038cb6 0xaa631c82008497 0xba2155c1470705) (w 0x3ec3d0442b850e 0x173415488e28a4f 0x178420380290402 0x9ec153402989ba)) (q (w 0xaa61ad85148403 0x197c38984b509cd 0x157e06181328a53 0xa9a325c0290fd9) (w 0x392326c6650d76 0xa43bc836d087e 0x14c1b940298c96 0x192e0a1817481cb)))) (q (q (q (w 0x1de401488f50fdd 0xa63ed836303b6 0xa232dc073012d 0x50c0584029857a) (w 0xa43e5465d81ae 0x17dc3094029858e 0xa616780288c27 0x10d232fc14702e9)) (q (w 0xb942e5466587f6 0xbcc30742e785ce 0x1b8438546bb8aa2 0x93404746e186f6) (w 0x93618382fa811f 0xa4a17dc44b10d9 0xf14155430790e2 0x112e429818d0312))) (q (q (w 0x1bda37dc3fb0831 0x166237fc2f5090a 0x113a385c59f0732 0x121442f444f86da) (w 0x21c04c47138182 0x1d4e2b6862a8e53 0x14c23b0c4850815 0x10c23cbc5e109f2)) (q (w 0x100c21b47c9899e 0x204e08c800e8f9f 0x1d76417875d0815 0x852410c05f0ed5) (w 0x160a17ec2fd061a 0x13e4296484b8786 0x217e262882c90b3 0x13ca43ec4d109e5)))))) (q (q (q (q (q (w 0x13ba444c3dd099e 0x183a467c4cb091e 0x21c12b48d78a9a 0x1844464874291cb) (w 0x232641c873e8e87 0x20ba475c14505d1 0x10f433248d191a2 0x23d62b5852a8ccb)) (q (w 0x1fd247cc14502e9 0x155430f48fd8a7e 0x1314468885e9207 0x11c29848d1820a) (w 0x243e255818c921b 0x1a488c39909e9 0x179c29843198632 0x151440e491389f2))) (q (q (w 0x21c0c6481d8a8e 0x245e1ee859e922b 0x85248cc499082d 0x23d248dc30f05fe) (w 0x32c3b048f586c6 0x83c109831a8ec3 0x247627c852a8637 0x1a2a3aec3ef0eb9)) (q (w 0x237436b468b8da6 0x1fda36bc35506f6 0x131441548dd8a8e 0x9561e58254923f) (w 0x23a1e5c02b1069 0x178c476408f8096 0x20fe172883e906b 0xaa233dc5d50cf5)))) (q (q (q (w 0x32c37f42a98bb6 0x112e0d3844a8dff 0x1a46cc5db11b1 0x194c00346558caa) (w 0x8e3308022800f 0x832052c66d0149 0x1a8c10646538d42 0x836353820c8cc3)) (q (w 0xb72121c6ad0485 0x1b7c1bd42dd8d8a 0x1a86372837a8cdb 0xdea351c6e706f5) (w 0x1bbc1fc437b8dd2 0x1ab637883f88d4f 0x117a1fcc6ed07f1 0x1c1c22f46c58e0a))) (q (q (w 0x1b7e38d84f688bf 0x13da372c71f09ed 0x1c7427b46e78e32 0x13de38b84f68dd3) (w 0x16b2376c7390b59 0x1d5436245ad8e76 0x1bb63aa86ec8d8b 0x19f2121c7350485)) (q (w 0x1c54052467d8e2a 0x19ae369866a814b 0xb72011c6d30045 0x1d3433942dd8da6) (w 0x1a5e3a686968ce7 0x19b2329c74d0ca5 0x1d341fc466d8e9a 0x13de3a684f687f3))))) (q (q (q (q (w 0x1b9a330c74f0cc1 0x1cf434846d38e9e 0x1a6e39e869a8d23 0x1c8236dc73d0db5) (w 0x1cf435346e78e7a 0x1b7e39e86de8d4f 0x832003c72f000d 0x1cbc350420d8e5e)) (q (w 0x19a638686688d43 0x1a32342c70d0d09 0x1c3436c468d8e1a 0x195638686548db3) (w 0x1b3a351c70d0d45 0x1b4434a46cf8da2 0x1a1e36886868d2b 0x19c2333c6d10ccd))) (q (q (w 0xdfc42446718da2 0x1bbe2a287f28da3 0x71413f827d11a9 0x14c2378c2970526) (w 0x1c1e0f687058bd2 0x1d8c386c6c30549 0x9ec192885f0e2b 0x8b43104717820a)) (q (w 0xe742e187198aca 0x10742eb8417082a 0xc9442e441d8932 0x1f8c2a087e68e37) (w 0x1c7e2a087f28e3b 0x217238cc7190c39 0x14b2183c27b060e 0xfc4469472183da)))) (q (q (q (w 0x88c44e472f87e6 0x1bda39ac6230c42 0x98410a45f18be2 0x3cc32746f784d2) (w 0x1cee25788b48e73 0x1cf61e883d506f5 0x139a05ec0bd0265 0x3e442744b18962)) (q (w 0x100446f474d864a 0x2c23a7c60109aa 0x50c1428403022e 0x1c33a40b181aa) (w 0x49c15242858212 0x1d561c7840e8ceb 0x3cc424c2810549 0x217625784e6909f))) (q (q (w 0x217e30f83a10ac9 0x217244ec6030c41 0x12f4318485d88e6 0x169415148b5864a) (w 0x237e0ef82a691ab 0x252476c46d0815 0xf54275492180e6 0xc86190862e9247)) (q (w 0xa9239cc0fd0e71 0x17dc46b492581f2 0xbde36382f691af 0x1b1e1cf802b06c1) (w 0x1c02493c5fb0c21 0x47400749299086 0x484409492b822e 0x8d411b862c9027)))))))) (q (q (q (q (q (q (q (w 0x8ce11a823311aa 0x8d61ed866d0dd5 0x1cba11bc33711c9 0xf6e205840f069e) (w 0x1f9a375c67f0e95 0x188246ac7eb0c7a 0x24be14e892d8b8a 0x24ba498c5ff0c5d)) (q (w 0xfec20d492f8bb2 0x13a41d6862a9267 0x7cc15949358972 0x2dc051840a926f) (w 0x24e60fe82a68147 0x106a0acc1a502b1 0x18ba49dc3fb01c6 0x14c21d493d863a))) (q (q (w 0x12e4317493f8566 0x1e94253878a9283 0x2241f080969287 0x15ec1b683cc928b) (w 0xf3626b808907c2 0x1dce3b284a70ee5 0x251e35187250aa5 0x14b24a4c7310af1)) (q (w 0x1fe24a5c57d03e6 0x204c21a494d8dde 0xfc420448138bd6 0x9d40d6834a929f) (w 0x254e2b5862a92a3 0x14c4295824f0429 0x18842ae85c10c06 0x1afc42049558c46)))) (q (q (q (w 0xe6c1b049578442 0x187a4acc4170832 0x15f4299495b8c06 0x257e2fa875a92bb) (w 0x258625c84af0d45 0x258e25c84af0dc5 0x25961fd843f082d 0x13aa4b3c67d0255)) (q (w 0x98c10a43d787ae 0xb1c4a6426b84d6 0x25a62fc860c929b 0x14c4295824f03f1) (w 0x25b6201800e92d7 0x25a4b7c07502f5 0x252132c265010e 0x23dc30649718102))) (q (q (w 0x25ce29c880c91ef 0xd823d3c0f90f4d 0x1b643924975873a 0x7c36cc55306aa) (w 0xa9a392c40b043a 0x1a9432a873903ce 0x9404b41e78d52 0x12ec27440258132)) (q (w 0xd4c062840e92ef 0x25ee245838292f3 0x1c8c2a9497d892e 0x260624c841492ff) (w 0x24324c1c5550c39 0x20e42114045808a 0x1f12486c4e70e1e 0x6124c2c7c10a82))))) (q (q (q (q (w 0x1b541aa4987810e 0x74c2884355840a 0xa429646d58ab2 0x13e428840298a56) (w 0x262e27c88fa9313 0x26362f084f90051 0x22624c7c56f0c55 0x12643114899887a)) (q (w 0x12b41fa890c9323 0x219c316499388e2 0x116c20549958bee 0x404212445788ae) (w 0x232646485ee932f 0x1cfa441c8830811 0xa944ccc5ef1076 0x267627c85ca9337))) (q (q (w 0x13ba4cfc27b0525 0xbc20b49a18c8a 0x268e2e8802f8826 0x4b24d2c19b09d5) (w 0x11ec20749a7817e 0x229c14949a98182 0x18ec1f484f0914f 0x26b6046818c9357)) (q (w 0x17ba101c2030e81 0x232421249af8e92 0x26ce2f384369363 0x18824dac3110c45) (w 0x143420d49b78622 0x26b626989ac8a1b 0x1892101c2030bdd 0x72a4dcc5d7094e)))) (q (q (q (w 0x1c3438146918d22 0x24662eb89188e1b 0x26ee21a83c1086d 0x26f62f1843f0869) (w 0x249243cc44310f1 0x17842f9492584f6 0x270613d86ec937f 0x2492474c5e111d1)) (q (w 0x6e42784925864a 0x271633182949387 0x271e21880510869 0x27262f183fb087e) (w 0x14ac0fa83c70b05 0x47421d49cb8a62 0x110c32085f2939b 0xa6c28849cf8bc6))) (q (q (w 0x266e2d2899a93a3 0x138a4e9c2f50525 0x65c27349d5879e 0x260e2ea898293af) (w 0x13ba488c9110c45 0x244a4ecc63f037a 0x274a489c37103de 0x219c41549d384f6)) (q (w 0x26be33e89ae93b7 0x9c42d049dd8262 0x256e2aa895a93bf 0x22e24f0c4f90a29) (w 0x18fc44a48b98996 0x240e2ea8902912b 0x104c4f1c5c30c39 0x27962eb83950732)))))) (q (q (q (q (q (w 0x1bfa279c1bd09e5 0x1d404d46ff8bee 0x13e4287409b87ce 0x27a62bf859893cf) (w 0x10c24f5c4b709cd 0x100421a49ed86ea 0x27c631d888a93df 0x104a4f9c5eb0565)) (q (w 0xa9a4fac4990bae 0xdc44b649f790aa 0x25b62f38433086a 0x26c24fcc2490b05) (w 0x179c1b949b187de 0x22424fdc52d0a5e 0x21b24fec31f0646 0xc40eb486d888e))) (q (q (w 0x144447d822513ff 0x1554445861d0b82 0x13e43834a018c6a 0xc4431e86229407) (w 0x2ec0668318940b 0x123420088b8940f 0x40442a82a49173 0x852504c8391076)) (q (w 0x64c4d342df85be 0x17dc17a82c0934f 0x282e17986108583 0xbcc148821b0c2d) (w 0x109230bc8431146 0x1b0c41c82a70086 0x2836083874b0e7e 0x4ca507c4b51179)))) (q (q (q (w 0x4b2375c5ef0dd6 0x7cc42c4a11935e 0x21ee43d842290b3 0x2622509c05f0265) (w 0x19642114a158aaa 0x74e0e9867a8cb3 0x1ab250bc999054d 0x1afc3164a198d42)) (q (w 0x28761ce835e9437 0x18aa50fc6fd132d 0x2572510c5f7096a 0xee44fd495d83d6) (w 0x66409949fb8a5e 0x28961e183729447 0x49c2134a278a5a 0x1c1e51387069453))) (q (q (w 0x27aa513c643137d 0x11b412549eb832e 0xe8c11785649457 0x28be2508620945b) (w 0x13d2518c5c30835 0x168c46643bb8776 0x2162519c9350752 0x11e42f848598bd2)) (q (w 0x16841de8584946b 0xc41af45858b32 0x156c1f185a0946f 0x244624e89109473) (w 0xd82452c3111149 0x176c363439f873e 0xbac20b817b082a 0x25962e889648d8f))))) (q (q (q (q (w 0x22924dec3fb1379 0x177c49d48a58c7a 0xa62f080289277 0x21e24f2c39713c9) (w 0x17544ad48798bc6 0x22562ec889492b7 0x2802368c4910da1 0x240354a018b9e)) (q (w 0x2c076406980d2 0x16ec299406b81d2 0x29c3e740e98a5e 0x14be0e3888481db) (w 0x188c49785c30a19 0x38c18b84a70c42 0x106c01889748a1b 0x226c49786230b86))) (q (q (w 0x175c25380e3062e 0x14ce47e87b8862f 0x5ea3e7c8210ef1 0x24be311889b945a) (w 0xa52516c6e50e6d 0x9b42d041c98392 0xe74311426d8aba 0x20ec41c89f69477)) (q (w 0x28f61cd8a3693ef 0x4ba51fc45109dd 0xc543114a418202 0x3d421143158aba) (w 0xdec23a84089487 0xa9a522c31906aa 0x1022523c1030502 0x210c4398483120e)))) (q (q (q (w 0x292e38f87f69493 0x41426283251179 0xeee1dd84ee949b 0x293e1f1849f09e1) (w 0x294622c845b09c5 0x27d24c7c5a3131d 0x116c3564a53887a 0x1d0e3a185ee94ab)) (q (w 0x5d4128822b05bd 0x61e0c4818702e6 0x2c268811712d9 0x17f425f862a8457) (w 0x3ec262887a84a3 0x3ec260842285bf 0x295e4cd862c8983 0x139a36ec6dd06d5))) (q (q (w 0x7a21c4c4e90712 0x1faa34ec6550d3a 0x1c223f5c789057e 0x193c39646a18d42) (w 0x13e439047098af2 0x72c32a86928e43 0x286e50d88e08d27 0x29660f285750646)) (q (w 0x100c2f581190869 0x5e40c1817a8807 0x28ee1cd8a3a8307 0x1d5a52dc1c70529) (w 0x1e8c3c987ed0326 0x13d252ec7db0f96 0x5ea52fc1bd088a 0x1a4a530c22f045a))))))) (q (q (q (q (q (q (w 0x1a4e1488293003a 0x298e11682230695 0x22444ca823d11c1 0xbbc241847513fa) (w 0x12b43714a6585e6 0x172417444b38966 0x40415242e98b82 0x3ec2114a6784f6)) (q (w 0x21cc4804a69898a 0x24063a587410cc6 0x1c82535c1db0a59 0x11c1b94a6d8bd2) (w 0x29be26d84f0808f 0x29c629680530a55 0x29ce37186db06d5 0x4ca4e6c3711399))) (q (q (w 0x4c253ac7cf032a 0x31c0974a77832a 0x29ee33f812e94f3 0x13d22a8c5511121) (w 0x4044fb4a7d837e 0x2a06080842694ff 0xd2236ec3190db9 0x14d41a4c2b306c6)) (q (w 0x16ac4cb4a838bd2 0x27fc2874a85854e 0xfdc3764a878a22 0x2a2e08184229513) (w 0x234a546c04f03f1 0x126c2784a8f8756 0x218c45b82a29523 0x22de3a5873f0d86)))) (q (q (q (w 0xba529c3fb14a5 0x2a4e24c85d707f6 0x18324f6c9c713d9 0x1c5254ac5f908ea) (w 0x2a5e428871590aa 0x102a54cc1c70521 0x2d40f34a9b87da 0x1ce43524a9d8186)) (q (w 0x2a0625a8a80953f 0x18aa550c27d0521 0x1c8a2b9c4b90ae6 0x45432e4aa38ca6) (w 0x193a08ac3ff0512 0xc62144c6a503be 0x183a32ec0f501fe 0xdca552c5fb05de))) (q (q (w 0x17dc3a9405180a2 0xec01c8a848ea7 0xb6409e4a858202 0x7a43308698827b) (w 0x2a9e1f78a4885b3 0x26d234cc69903d1 0x5ea554c63f0942 0x11f41eb4aab8056)) (q (w 0x16407f812e87af 0x2abe1d8845c955b 0x2aba558c4c30842 0x17e43a14aaf875e) (w 0x4f40524ab388ea 0x213c1408199032a 0x1a1c333831900c2 0xe341a98a8506f6))))) (q (q (q (q (w 0x10344238a4108ae 0xfbc4cb83af0816 0x28fa030c101105e 0x2960dc863f0942) (w 0x1ea209ec5210e6d 0x1b5a140c1a50372 0x109409783af0032 0x10341c6882f08ae)) (q (w 0x1b2222bc3ef0816 0xaca17cc2f9041a 0xd2c2dc873511fe 0x14862ea863f0c42) (w 0xc82333c3b114e5 0x17f41bd43218bfe 0x14842ea892c8d0f 0x1b2618f89308a43))) (q (q (w 0x71c13d81c30a2d 0x17fc16a862e908f 0x24c635186e8925b 0x1b8a55ac3110f21) (w 0x2a8255bc48308ea 0xe341aa4aa185de 0xd2a55cc40b081a 0x8fc03f4abb8622)) (q (w 0x6ae0d5878a80ff 0x8fe0e182f1052d 0xa940f086291459 0x17042874a2d854e) (w 0x21260818848957b 0xbda55fc56303ad 0x15f411b42f78ca6 0x283613d8a0c846f)))) (q (q (q (w 0x6c43c54ac1940e 0x144a140c2810f32 0x174a289c1cd0ab2 0x2b0e20387d1014a) (w 0xa42560c3ef1581 0x31c3e84ac58b4a 0x2b14308477f8efe 0x1e1406387d68c23)) (q (w 0x22bc0d58798958b 0x17740e789e08357 0x2b1e0438094915f 0x852564c0570261) (w 0x115a133c25f04ce 0x269a030c0610202 0x6c43d049a781f6 0xcdc19a82149597))) (q (q (w 0x2b361128622866b 0x1b120c3c143030d 0x280c40a45f98bf2 0xcac10a46c5902e) (w 0xc1447c8214959f 0x2b4e11c81e895a3 0x1dda565cacb0fc1 0x42c0c34ac39586)) (q (w 0x61e1978ace8217 0x2de05b80c50631 0x18b214ec3010539 0x212c39043018ae2) (w 0xa42390c5e91406 0xf742784acf8436 0x15a410a4ad58c76 0x175455e4569866a)))))) (q (q (q (q (q (w 0x72a55ec9830aaa 0x9ac1a54ad78432 0x2b6e425852c95b3 0x19ea517c637145d) (w 0x15ec0284add839a 0x2b7e2be852c80a3 0x2b52570c4d30705 0x15fc2ce4ae389a6)) (q (w 0x2b9e0ce877095cb 0x21cc33e860708ad 0x1a62574c6bd0d82 0x18ec4c146998da6) (w 0x2bae2b182148da7 0x159a26dc37f09b5 0x14421cec511073a 0x193c2594a1d943a))) (q (q (w 0x2bb612480e88967 0x243253dca7b0e05 0x153c2a8490d832e 0x243625b890c8aa3) (w 0x18b23c7c3110f1d 0x12741c14aef847a 0xec5394af1891a 0x4bc41784250986)) (q (w 0x2bce1f786790dfa 0x115a57ac56b01d1 0x1adc41c867d1152 0x40441b84578d62) (w 0x16bc2dd851495ef 0x120c23a889095f3 0x2bf6551855295f7 0x7b439083370565)))) (q (q (q (w 0x1c861f184f4866f 0x2bda57fc14702e5 0xd944694af7818e 0xd8c57a48d386d2) (w 0x2ae4010840c95eb 0x2c064518873052a 0xcda386c70d105d 0x97439a43378bd2)) (q (w 0xa1c56f82149607 0x17a419a82b30b92 0x2c1e10c82f8960b 0x1c0c31086630ca1) (w 0xfbc3ae842308da 0x7144234651818e 0x211e1888a2e8ebb 0x28be2c088ff0a59))) (q (q (w 0x14ac0ed83630851 0xee427844298a5a 0x1341b94b098782 0x2896512896a9617) (w 0x1cd2482c19d1209 0x984134860310be 0x1f0242fc34b0dee 0x242c20681fd0a06)) (q (w 0x19fc3318873025e 0x1c0c37e86070b5a 0x194441786590bea 0x31c1f7810104f6) (w 0x284e0ce8a128a07 0x22a4579834f0819 0x2bce48586b71146 0x2ba445181c71215))))) (q (q (q (q (w 0x31c0808a670d7a 0xfbc0e38af2961b 0x4ba579c101018e 0x1c0c485867f03fa) (w 0x9ec41784570cb2 0x2c3e06383ef0202 0x19da53dca7b105d 0x7f40b1812f145a)) (q (w 0xc8c153890b0386 0x2c345748457063e 0x31c1f7810104f6 0xc8c34c85ac961b) (w 0x13ec2fa86070072 0x20bc53d86590e1a 0x31c1f785030ca2 0x2c3a281c27b0202))) (q (q (w 0x23fc56f45ad961a 0x144418789fe8c0f 0x155434cc90311f6 0x1bc611f86f08e1b) (w 0xa52423c5cd108d 0x16b42814b0d8eba 0x107c20388e28a07 0x173431c82cf09ba)) (q (w 0x242c284840c91c7 0x1c0c37e866310e6 0x31c1f78101105e 0x2c462f6844c961f) (w 0x1f6c58784bf15e5 0x16b43ed4af38f72 0x15544254b0f95e6 0xd2c3cb85110492)))) (q (q (q (w 0xc740ed81c10362 0x299c153890b0f3e 0x115c21484c505d6 0x140c57b84f915d2) (w 0x1edc3e0827b0202 0x2bcc58787bf0f86 0xfbc58888e7018e 0x18e415e82cd0be6)) (q (w 0x1ee2214c5cd11c6 0x16b43e545038a72 0x113428187b90fb6 0xb1c2f985ed0852) (w 0x238c31c82bd059a 0xb3c3c144298b9a 0x14e416d444d8bc2 0x17ce21485ed089a))) (q (q (w 0x1e0429e870d0f09 0xb1c16682cf05b6 0x16ec2dc85cd0bda 0x17cc214844d0c72) (w 0x10a42f087f485b7 0x17ce16687b8889b 0x1f0a226c44d0a72 0xb1c16687d50b5a)) (q (w 0x1e062f285e10fca 0x17343f1870d0fcd 0x18e42f285bb0b72 0x1a62386c2cd058e) (w 0x16b43e987d710ca 0x1734304853d0e1a 0x1e0431c85bb0b72 0x287a2d6c2cd058e))))))))) (q (q (q (q (q (q (q (q (w 0x18a428f851b1382 0x19445748a67054e 0x1ed408080c704f6 0xb1c16685ad0f6e) (w 0x17942dc85cd07de 0xb6c22687810c72 0xc3c51d42db8852 0x144401889ff06be)) (q (w 0x13e42ea85550a1e 0x143c55f85148853 0xb6c3fc444d8baa 0x13e02785308a37) (w 0x147e0ea8a3b06bd 0x1cd22d6c91b0695 0x82412e89e11456 0x1bba104c5d50696))) (q (q (w 0x101c2ddc7b90852 0x26122f2c51b051a 0x23743dc4629903a 0xb2c28d85e50ca3) (w 0x1f4a2f2c7f50ef2 0x1a66162888f0a8a 0x1c363e985450f69 0x1444287851f0f95)) (q (w 0x1a642ea84f90aaa 0x179428d84070ef2 0x1dd42a387848a3f 0x1f5c2a387b48d33) (w 0x147c34c82c50eeb 0x166228fc5e50a36 0x246c2aa826b0afa 0xbfc185870d0eea)))) (q (q (q (w 0x147e2f2851b0a3e 0x179443a82cb0eed 0x147e3fa851f03f6 0x208a2f2c63d0ca1) (w 0x146a34cc7c30a8e 0x20ba28fc51f0bca 0xb2c3bc470d9192 0x1ee228fc51f0eef)) (q (w 0x1e0e3bc87818596 0x147e28f851b0a7e 0x10ae0a286030855 0x14c2124c24910b1) (w 0x21cc104478595b6 0x1f0e2368a3e8413 0x2ae23e9c8ff15d9 0x198c439873304fe))) (q (q (w 0x1bf402e805903fe 0xfbc4178a7b0e06 0x18aa0ffc0c70a8a 0x23341a8846f0cce) (w 0x218c55c840b0b4a 0x1cfc4398b011072 0xfbc2f788b30e82 0x1fd42dd88dc88df)) (q (w 0xa342ddc53f03f6 0x4043864667880e 0x1f2c15a87db0dfb 0xcb456c47038cce) (w 0x74c4ad81b10e1b 0x1bbc46e87a309f2 0x12d43f8853f0fea 0x199c3e58703098a))))) (q (q (q (q (w 0x74c18585ba83a7 0xae43ed41d3880e 0x404333c7b90b77 0x17bc39f8839105e) (w 0x1f8e581834a8e07 0x1ee2381c1d30e05 0x441aa481d8586 0x11341c680ff01ea)) (q (w 0x20e41a6840b105e 0x1d0439f88b310e6 0x1a642f780c709f2 0x1ed61f787b50f82) (w 0x208e4858ad7106d 0x216609280c71585 0x219644285091165 0xcb445d83dd0705))) (q (q (w 0x6c451f834b091a 0x1fc43d182711472 0x49420f84070f72 0x12d426284ab03a6) (w 0x1a3c411488f8e06 0x27f432988b306a2 0x299c10c8323063e 0x2bdc22b8ae91216)) (q (w 0x40456287d710ca 0x1f1415c87e70586 0x130c0e98125111e 0x1821a8c703097e) (w 0x1b0c33f88731072 0x1d2c3a0873f0e92 0x23b439a40618bde 0x1d041a588730492)))) (q (q (q (w 0x17bc2ea81b10662 0x1a643df87b70f3e 0x8243a042498f82 0x13e456e85ef065a) (w 0x20a438e87a11596 0x216403082490572 0x12ac0e983ef083e 0x161c38184b5098a)) (q (w 0x20741a885410a76 0xb6c28f851b03a6 0x174c03085ba8413 0x74c18583110f72) (w 0x74e28d851f0412 0x7fc55680f508dd 0x2b143a584b50cfe 0x14fc3ba85ef1032))) (q (q (w 0x4940fd85450a8e 0x14ec25a87b483ff 0x18a43e287bf09f6 0xae446a420983fe) (w 0x4942a08ac500c2 0x1bf425a877e8493 0x1f2a030c12500c2 0x1b143f042db818e)) (q (w 0x1694315851d08de 0x3fc07a83631602 0x1d041f7882f0842 0x17bc39f88631072) (w 0x12d415c87e086a3 0x82416d87cb06a2 0x82412481ff00c2 0x146c28f860903fe)))))) (q (q (q (q (q (w 0x1860e9863f0c7a 0x12d437e82b511a9 0x18440e85471032 0x18f428d851f0c12) (w 0x1bc2030c1d30c7e 0x15f448d41d38462 0x256c13541ff8b32 0x9262ad85a08413)) (q (w 0x180c014857d0429 0x85216dc55d0b82 0xb6c31043518aba 0x93c122859885b7) (w 0x115e1128510849f 0x87e543821f0a21 0x28da237c1db15e9 0x170447d85111476))) (q (q (w 0x155431a85cd1206 0x147e2e08a868a37 0x13a22ddc22f02e1 0x180c57543d387a6) (w 0x147e28f861c8ba7 0x1fdc314c53d0fe9 0x1b1602c81308d33 0x188a1ccc3990e31)) (q (w 0x174e18286210ba6 0x11321ccc3990c39 0x1876004844d86be 0x19ee2b18acd0cf5) (w 0xa42378c4a10ba5 0x10f454946fd8386 0x14362ee850c8e07 0x252a38cc63b1471)))) (q (q (q (w 0xfd4260471d8bd2 0x174e2ea85d28983 0x2912378c5d50de1 0x143418b472f8e5e) (w 0x34e069810a862f 0xd42085c0fb1219 0xd4631086230c06 0xf7c3b54305860a)) (q (w 0x16e42e282b28a1b 0xcd448a85688eeb 0x1dfe0ef86dc866b 0x28ec2cb857d0605) (w 0x143c0ea835f07c6 0x18ec2ec84f91312 0x193433b45978aaa 0x1e860a381888c9b))) (q (q (w 0x13c23dac1c50529 0x18d44df43df87be 0x1f0637787b88f6f 0xd7a3e2c5450f55) (w 0x16e456f47e7872a 0x26241128a869033 0x14dc3fa422589f2 0xacc18e8630903b)) (q (w 0x14c407485c90ad6 0x2334211836301de 0x12d42f4883910c6 0x216628e84208c63) (w 0x1764181889d0429 0x223e40e87f290cb 0x22762e085b30c41 0x1f5245dc4c30db9))))) (q (q (q (q (w 0x1fd23ebc7d70a76 0x1fc2464c7f70a76 0x23563fc87ed10da 0xfdc07a884d0259) (w 0xec419812c81eb 0x18dc436483381fe 0x155411289f0909b 0x1244251838291c7)) (q (w 0x243615e87da91db 0x26d2303c89d0c0d 0x15f42cf4915894e 0x256e13a8aba9297) (w 0x10524c2c90d0ff1 0xb61ad82a9005a 0x26d61a582610e69 0x14a62f785290e91))) (q (q (w 0x6b44da87291235 0x1dac2eb833104ea 0xf3c3f687f70f46 0x4cc02a84b509d2) (w 0x1d2433f88771426 0x1ca603085ef0e96 0x23341fa83190e79 0x12d427483d10dba)) (q (w 0x1ca62a3872893ff 0x1ca250fc0fb1421 0x261450f852908da 0x26142f682d30f72) (w 0x1db44ad87948a53 0x7cc11b47299006 0x9d41a582379236 0x1ca425387730f36)))) (q (q (q (w 0x1bda394c3310c12 0x1e54188834b0856 0x1ca2215c3310eda 0x1844a180610a8e) (w 0x1dce18889b48e53 0xd2a3b7c76f0f36 0x1e6e188830504c6 0x1d944da8275046d)) (q (w 0x151c198876f0f36 0x8de030842b0bae 0x188439f831d12bd 0x12d418885ef136a) (w 0x1e943b3878b0bae 0x6440308729046e 0x8de0cd819d032e 0x175c19884a70ee5))) (q (q (w 0x1eec3cf87690f1a 0x65c0c88061046e 0x14a4169819b033a 0x13a211bc9850bda) (w 0x1bdc04b45299466 0x6141e7814502de 0xe0c25a808909c6 0x129c25484950eda)) (q (w 0x200a394c06108da 0x9e415947658a8e 0x8dc2f289848ed3 0x61c0f98768846f) (w 0xbac187891b0526 0x8dc3bc476f8bd2 0x1dce2a287fe846f 0x9fc42a88bb0849))))))) (q (q (q (q (q (q (w 0x3840bd44258b56 0x1843f6478b80e2 0x1cd40f987749177 0x1fc239ac34b0c42) (w 0x1dbc39a4237846e 0x26442b187c48e6b 0xcbc195891b042a 0x3bc07d87350662)) (q (w 0xcae31f84990bae 0x18fc24c85d71369 0x1fcc2b181868e6b 0xbac4c887cf0e6a) (w 0x109414a8293038e 0x1464195812f00ba 0xcae3e58aad0c7e 0x1ee2212c03b0db9))) (q (q (w 0x1d2c331867f0656 0xcae2f7873f1072 0x3ec3cf805f0ecd 0x6c40df8133025a) (w 0x22ec11b832b0322 0x26142f7874b0cfe 0x1de44c285ed05a6 0x7b42f48706846f)) (q (w 0x1c1e2f0884c8657 0x1c46236871109cd 0x1cd627c81d10551 0x15ac07488450691) (w 0x168c418862b063a 0x20e42f484b50c62 0x12843ca434990c6 0x17f422f46318932)))) (q (q (q (w 0x1aa222fc4bf07ea 0x8da178c2ed05e2 0xd2211bc7db0572 0x9f4149434983da) (w 0x17bc1a4873e8bfb 0x1d9e1fb869c8693 0x2a1410c82d505b1 0xa9c520899f0472)) (q (w 0x19fc331883914ce 0x17bc3a5873f0d86 0x1dbe080827b110a 0x2a044fb846f10f5) (w 0x221449c876e88df 0x29043e5810104f6 0x17bc3a586c30cfe 0x192a3bac2370a32))) (q (q (w 0xc8c3b3464b81ae 0x20e450489f70846 0x218c23747678202 0x11be25a81011072) (w 0x1e7e3ba82cd0ff1 0xc7c21183f71619 0x9ec15381df096a 0x1e7c14f82d28f8b)) (q (w 0x1dd446a4939846e 0x137431c85e100c2 0x8bc04a48d59272 0xcfc007832d0102) (w 0x245432589b50f16 0x1e4c3d18311094e 0x1fb402a86391042 0x4b40c8819b032e))))) (q (q (q (q (w 0x8be0808061025e 0x20ec41c87c51411 0x8bc33c86771146 0x1ee43f88101096a) (w 0x1e7c0308775111a 0x1f2c46a8939046e 0x10c213422f8ef2 0x1dd608382a7046f)) (q (w 0x147a3cfc2750b3d 0xc143c8467b8cf6 0x1c623e2c1ed03d6 0x14b42bd838304ce) (w 0x16e42e086030c02 0x14b41e1838291ab 0x106c48483570a62 0x16e42e186030c02))) (q (q (w 0x2a0a49cc4f90bae 0x17042e285f512a6 0x17d441c8863127a 0x136e1be84da8b8b) (w 0xe0a49cc4991271 0xd5c1c1493d8c02 0x254e0f983049287 0x227a4adc6510ff1)) (q (w 0xec4212495f88a6 0x30c094842710f6 0x24e2094c4b5016a 0x6e4310892f0ac6) (w 0x2ad425384259552 0x175c15c87910fc2 0x8bc05f80b30ca2 0x18843e288d49273)))) (q (q (q (w 0x1e443f08ab5094e 0x1bba3c8c5d70572 0x1e343cc863111c6 0x2b523c6c5d700c2) (w 0x227c25584530372 0x188449e85c30b8a 0xc442538953114a 0x1e442eb841f0f1a)) (q (w 0x2fc2f7873f1272 0x1e44169822f0166 0x171611780bf1272 0x129c31085c312bd) (w 0x3fc09389fe8f1b 0x1cfc41c80b50186 0x1e462f7874910ee 0x13743c983110f19))) (q (q (w 0x2cc20f85d70b8a 0x14aa2e2c22f017e 0xe8c1c183c1078e 0x22740ba817b08ce) (w 0x18c40dc8aa9014a 0x1e921d1c7950622 0x24140c881970856 0x18409487910262)) (q (w 0x20e43a5867f017e 0x4a62f7873f10c6 0x1843048545100d 0x6440ce842a88cf) (w 0x11b44f584e70f4a 0x4a44018467140a 0x1ff425a82b90f76 0x1f743ca85e90746)))))) (q (q (q (q (q (w 0x17bc3a488770b8a 0x2cc28c8061083e 0x26d2094c22f017e 0x5ec53083cb030e) (w 0x6e422943a38622 0x170c20d889f0746 0xc4425389150c42 0x22343f488050f3a)) (q (w 0x2cc030841f0252 0x1942094c22f017e 0x4a43ed863d0572 0x1b12094c7cb0ff2) (w 0xc443f143a381fe 0xf2e31f85d70f26 0x18c41e580a50f29 0x1e644af87fc814b))) (q (q (w 0x109c0c884ab014a 0x10c1f681311502 0x7ec34e8a0d0072 0x20e433f8061083e) (w 0x9ec08082a70e7e 0x1b0c5338323063a 0x17bc16980a58e96 0x2fc14f80b30797)) (q (w 0x1092215c0b50186 0x109625383110c7e 0x27dc3b380431501 0x119e25a81011072) (w 0x21443618763141d 0x171625a810114ce 0x3c098878b15cd 0x1b1634e80350072)))) (q (q (q (w 0x19641f68453082d 0x1ec40d2864b0d8a 0x19dc2e28323064a 0x9ec080841f08ce) (w 0x7ec212881b096a 0x129c188888d0a32 0x1e741698061100a 0xa7c05985190856)) (q (w 0x2d406180bf0252 0x14641e54425845e 0x2fc094829f0166 0x4a611780b50186) (w 0x114c4ba81b91555 0x18842e1841b082e 0xc4425389151116 0x4a444688050f3a))) (q (q (w 0x107c05f84250c7a 0x4a611780b300c2 0x4044fb82370ecd 0x4a43e542379072) (w 0x111c474841c8253 0x243409443cb8c6e 0x4a41e587f0884b 0x2a021e5c22f0166)) (q (w 0x40441c89f70efe 0x94c4c6442b896a 0x24bc530832d0672 0x24143b581b5136a) (w 0xe0c1d3842b0cee 0x180c300841b1476 0xc4448a86210b86 0x18e43dc8793094e))))) (q (q (q (q (w 0x2cc28c83cb059a 0x30c05f81290b9a 0x40414f822f016a 0xee449e4339884a) (w 0x98c31089550b3e 0xc142be88a50622 0x18d42f08799094e 0xf2e2e687b7088e)) (q (w 0x129c18882db1229 0xf2c3c986350b9a 0x8bc05f81290672 0x1584517838285b7) (w 0x24bc44e86010de2 0xc444238aa90372 0x2cc3fe86370c62 0x2fc3ca81290bc2))) (q (q (w 0xce616d8061045e 0x26d401482530ba5 0x18e42e6889d125e 0xcb21e5c1b50622) (w 0x10ae0da833f0cb6 0x217c3e98a8d0f2d 0x224215834b0e52 0xe0c1e787a5089e)) (q (w 0x12a424a84e313d6 0x1db40da83cb08da 0x11bc33b870f120a 0x18e418887bb137e) (w 0xce426e84b5059a 0x40409485cd0166 0xb6c3ca8425053e 0xce611780bf00c2)))) (q (q (q (w 0xc1418881b90c0d 0x1a7c3ca87fd0c62 0xb6c19c87b70c6a 0x17842e68061083e) (w 0x1f2c11780bf0252 0x8be08085268253 0x12fc16dc3f50845 0xce60948778860b)) (q (w 0x346102866f01a1 0x23821e5c3f71515 0x1942212c32303ba 0x10ae3fc8339057e) (w 0xce2227c2cb0ca1 0x113c19c44678596 0x18841758306889f 0xe0c3d88601064a))) (q (q (w 0x13d41dd89e510a6 0x1fa40de863f13b2 0x10ac2eb80b3089e 0xc1e19c84490932) (w 0x18fc20e83bb1285 0x24641fe89810932 0xce418381bd0892 0x8e40b143078f96)) (q (w 0x291c42483cb145a 0x14bc3ae83f70206 0x1cfc41c86c304f6 0x1d2c331899f0432) (w 0x237a081c8850bde 0x9ec0818107820e 0x40e2f7874b0d86 0xe0a183c3070fe1)))))))) (q (q (q (q (q (q (q (w 0x13d41dd86d107c6 0x18ec2248499083b 0xce418381bd0857 0x12560b18948889f) (w 0x1c32254c2bb0671 0x188431186030aba 0x2e406486548a4f 0xbb417881030173)) (q (w 0xbac29384a70f32 0x41c38d87a90bae 0x1d2c361842504f6 0x285440a40c98bde) (w 0x3241488a990382 0x18f40d482cb0f7e 0x12a43f0827b0e36 0x17bc3a586c30cc6))) (q (q (w 0x113c40d85d70672 0x22ac21540c9860e 0xce418380c90fa2 0x40e1b089f48193) (w 0x32606487070fe1 0x1eea05cc0b905e1 0x18419c82cb0eca 0x229415581748353)) (q (w 0x2e4318879515c6 0x262205cc2eb0166 0x201c3ff82ab8baa 0x221429782f18382) (w 0xa42183c5870c12 0xc1c05c8a9905e2 0x109438d81070f4a 0x161c15d87dd04f6)))) (q (q (q (w 0x1d2c36186630352 0x182416587bb0bde 0x1f3440287fd0672 0xce445680610192) (w 0xce416780610192 0x3264518a5a8173 0x6a60968657133d 0x284a178c57f04ad)) (q (w 0x155411243078cfa 0x129c0d28526844b 0x40448243618bae 0x12a6482876a889f) (w 0x26da297c5610705 0x250a2bfc5d7094e 0x17164c18abd0c02 0x107624c83430839))) (q (q (w 0xbfc48d826b15c9 0xd4648d83508ba7 0x2b7413389e90429 0x181e2aa85c10c06) (w 0x40a318c0bf133d 0x40e24c85d7005e 0xeea31ac6070b89 0x55a32dc449037a)) (q (w 0x19be0c6818b0156 0x16040fa836f0a69 0x1a7e2de841a86df 0x5e2073c0a701cd) (w 0x17044e8415982b2 0x15544c1888b1402 0x156c2e1810282f3 0x175c20e89910c42))))) (q (q (q (q (w 0xd0c27a441d8932 0xe66310839909eb 0x104c4f284f51475 0x10741cc85c30206) (w 0x21321ccc4990bae 0x278c4fa441d8b72 0x12642eb89430a5e 0x175c20e862089eb)) (q (w 0x1a643dc441d8932 0x1b1618a88648a5f 0xd82214c5970851 0x11fc27543618622) (w 0x8d402d831888ff 0x4cc07a883306f6 0x13a41c4885d017e 0x1c5445e40f5896a))) (q (q (w 0x416192810510a2 0x222c187830b0a3d 0x165e2e988ec8a3f 0x18ac2b582090b39) (w 0x15542cb89030bea 0x155428f4597896a 0x138c1e785968a3f 0x1cfc3a4886310ee)) (q (w 0x147c23684b50bde 0x165e3f887c10bae 0x1e3a2ceca630ac9 0xf2c06845f58616) (w 0x165e2cb86508de3 0x11fa082c4c50209 0x1a8424443d587aa 0x129c44d89b888ff)))) (q (q (q (w 0x2f602e80bc8913 0x14a643188390a51 0x1a863a488770e7e 0x15e631582410af1) (w 0x29ca383c5a31062 0x10621084230082 0x165e26e85e50b2d 0x1cf22f2c0a10dd9)) (q (w 0x11ce27484e708e6 0xc62386c63d13bd 0x1dba38ac0c3016a 0xec429286dd0186) (w 0x165c0fd887b0086 0x10e08084270796 0x1de41e5c2cb0b2d 0x218c02189f68e53))) (q (q (w 0x4042f7873f1072 0x167c2b582508087 0xe2407a83cf08fe 0x19fc35084e909ce) (w 0x21dc39f88630e96 0x1f2c25a85ef0e92 0x18430482710c7a 0x10a07ac53b0b2e)) (q (w 0x3d43eb8829096a 0x10e39481250252 0x30c05f80b50149 0x1f543b785ef0166) (w 0x7ec2f680430fca 0x1ca409281290b2e 0x2960fd88748087 0x10e02182c30b2d)))))) (q (q (q (q (q (w 0x66c3c9863d1229 0x10c44785550e52 0x10c1e583388087 0x4a2052c597014a) (w 0x10c05281250586 0x119a021c8c90b2e 0x10e2cb80430586 0x2794052c3bd0705)) (q (w 0x18f438685990da2 0x17b4229855504e2 0x137420f83cb111e 0x97c4a540f58b2e) (w 0xb0c19c425f8d8a 0x165c02180f5057e 0xd242cb40f59192 0x13c2021c0f50086))) (q (q (w 0x46c15940f5835e 0x3fc1b48426835f 0xda61fb8a428693 0x18ec24c86350da5) (w 0x14cc02188c90fe2 0x134c54843cb911e 0x14ac072852c87ef 0x10c05c83ca81cb)) (q (w 0x10e02187f08173 0x6ba233c75b0e7d 0x84c36241af83ee 0x11c14d820a88ff) (w 0x99c2be83dd01d2 0x175c31086c504be 0x126418a847f1212 0x2b7c43240478c76)))) (q (q (q (w 0x242402385b90b82 0x18ec24c831508fe 0x10c1e5841f0172 0x342023c7c11496) (w 0x27c432840d1813a 0x1554127881884bf 0x194431d84f90da6 0x126402383cb0606)) (q (w 0x126412f80430172 0x2e2021c0470086 0x1fca021c0430586 0x1fe2023c7f50a06) (w 0x93e31c80b98086 0x11c05c82c70671 0x2e42f0824f05f6 0x10f421840b9808e))) (q (q (w 0x15ec48e424f87f6 0x99e32389c284bf 0x4b214dc1b91341 0x15640eb42c7818e) (w 0xa260ee828885f7 0x30c1448739054d 0x7e2181c27b016a 0xc56296852b00a6)) (q (w 0xf2e2dc85bf11d5 0x1214149886f0c29 0x1d82281c2f50196 0x5522cbc0cb114e) (w 0x60405582e102d2 0xe0436883ea8303 0x13ba2dfc7ed06fe 0xdd230ac48d0362))))) (q (q (q (q (w 0x6040aa8433001a 0x16bc4f6463585c2 0x285a31ac6350c42 0x76c3ed87cb04f6) (w 0x188c23f859113f6 0x6040898155113a 0x27bc4e380ef0156 0x100445c86350bce)) (q (w 0x6ec1f581b30c2a 0x18041c084ed09de 0x1843f7837f091a 0xdd438e82148227) (w 0x27bc21889c70246 0x188431185af0aba 0x22e40a68169113a 0x185427783810802))) (q (q (w 0x5a624686010296 0x188c2c882b10a59 0x2ac0c08123113a 0x18d42f389ef138e) (w 0x18041c084011172 0x13bc0dc861509da 0x1843f782b1891a 0x1843f741138226)) (q (w 0x8442ea85648b23 0x6040aa86210c46 0x18d42f389ef0156 0x6dc2c884011172) (w 0xdfc1c0811307d6 0x123427784ed0c02 0xac42b241138c2a 0x188431182110baa)))) (q (q (q (w 0x27bc055818102aa 0xdfc1c086350bce 0x185424684ef0c02 0xfaa0c0c8b90802) (w 0xe040c081b702d2 0x123427684ef06fe 0x1ef20b4c0610fde 0x173416887b712e6)) (q (w 0x60636988111016 0x18d42f3813513dd 0xfac0c084011172 0x44c0b481b30376) (w 0x18041bf838100c2 0x185424684ed09de 0x13b40df85be8227 0x44e089848d09de))) (q (q (w 0xdec07880f70631 0x2460488094826b 0x25640786d31015 0x188431185d50b39) (w 0x606187862282d3 0xcc0078121127d 0x18842ea835d03b2 0xb8c17082e500fa)) (q (w 0x18041bf81550422 0x852019c4010bd6 0x1fe203ec187126e 0x18842ea855d1496) (w 0xdd403e830f0c46 0x2ac0a980af0876 0xae40348033001a 0x6c40df81b900d6))))))) (q (q (q (q (q (q (w 0x22e424688970702 0x110c20086010bd6 0x132c089843d088a 0x15740c041b38c7e) (w 0x10ec1ba807d0303 0x340558153015e 0xe041f580690066 0x1ac20085eb06fe)) (q (w 0xdd2019c601112e 0xd2c00682ad13f6 0x9a42c18155113a 0x1a61078211061e) (w 0x54c057807d06e9 0x1672006c381001a 0x55417086230a42 0x10b40348187001a))) (q (q (w 0x26ac2f5837f0702 0x10f427882b90066 0x18fc45c8113088a 0x5a2006c4cb091a) (w 0x464157815505c2 0xcc4d5800d0876 0x17ac45c860106fe 0x44c21e84450802)) (q (w 0xae4265848d09e2 0x1bdc2d6400d8c7e 0x21144f94033810e 0xdd4019808f04aa) (w 0x47c0c6843b009a 0x17ac1c081510662 0x61c1a540338802 0x242034c26b0aba)))) (q (q (q (w 0x3ac013832f0012 0x16742b280730dee 0x175403483eb1136 0xc44554814d0c42) (w 0xe04019800d0296 0x22e4300889706fe 0x13c4089843d088a 0x6cc265848d0c7e)) (q (w 0x200429f87ba801b 0x9e19c80610086 0x20442a385450129 0x1ef4300848d057a) (w 0x1fe2006c00d0572 0xaec0134033857a 0x225c00680330572 0x3631f8601091a))) (q (q (w 0x9e15a8339008d 0xaf440240478572 0xae43dd80698a7e 0x14ba035c3391002) (w 0xce403584991306 0x18fc15c8047056a 0xae430c867a808f 0x18fc15a85c10b62)) (q (w 0x10743fc406b8932 0x1ae31f804300d6 0x1ac3dd80691001 0x11c15c82b50672) (w 0x2012013c2b9004e 0x2042023c7bb0ee6 0x1ef4034c80b0a8a 0x18fc21e839880d7))))) (q (q (q (q (w 0xaf402382bd00d6 0x133c27a4047804e 0xfec21e87031026 0x203a03ec81100d7) (w 0x1ef42ea85470a3e 0x3403582bd00fa 0x11c3f6863f0932 0xca006c2b9004e)) (q (w 0x1ee2013c2b90f82 0xc9c18040478f9e 0x1944214853280d7 0x101c013807d8c7e) (w 0x3600680330572 0x32013c05f14ed 0x2224297400d8576 0x11140de863f15e2))) (q (q (w 0x171c088896a8067 0x133c1b684310866 0x3401985e715e2 0x1f43e04033888a) (w 0x1f416787f880fb 0xf941c1407d880e 0x10ac4f283ea810f 0xeec26580870fda)) (q (w 0x1f40198a5f09de 0xce22281bd0c7e 0xca03ec4cb0225 0xbd431840338596) (w 0x117457a8420810f 0x4c400a812c8123 0x4cc01b83da802b 0x26204ac979025a)))) (q (q (q (w 0x84c13b40ab837e 0x125c20940af8422 0x3ae2ed83831286 0x23f2089c2f30df9) (w 0x38c44c411981d2 0x19044df414b8bbe 0x54e2aa82aa829b 0x25a20aac6e10991)) (q (w 0x24a43a0416988e2 0x21cc42186f48367 0x11e40dbc5ef0e82 0x7660d8887c8377) (w 0x13ba108c39709dd 0x9a626582558916 0xdca0a5c49b0295 0x65c16342ab9612))) (q (q (w 0xabe2d28742855b 0x271a158c4cf138d 0xfa453e42cb8996 0x210c30842d18c8e) (w 0xbd42cb42e19146 0x97e1b6825e85c7 0x10dc23083c11285 0xb962f383fb12da)) (q (w 0xc061e183c70865 0x1f22027c04f12d5 0x1c82197c5e706da 0xbd414b435d892e) (w 0x27ec2cf4375817e 0xa261778288872f 0x34a1e0c3af14e5 0x18fc1cc40d38342)))))) (q (q (q (q (q (w 0xf962e789e08733 0x105a1f5c4d51285 0x3662ef83ff01b2 0x28c02c839106a9) (w 0x2f40998167081e 0x19f434488a9025a 0x15bc57d40a38182 0x59e1f38248817b)) (q (w 0x9262f5811f0cc9 0xbda1aac2fd0695 0x10ba17bc31f0646 0xe4617e830d0afa) (w 0x12d40808a971055 0x14b402988ee87ff 0xb9c23440538a56 0x117447a842085cf))) (q (q (w 0x98c48d82088853 0x10d423285ca8413 0x172a054c0a70152 0x106423182e5015a) (w 0x176c1fd80a9082e 0x97a054c4f90bce 0x155c4f340ad8bce 0x2c054425f9286)) (q (w 0x10fc1fd84308153 0x141438042e58bc6 0x266c23344198812 0x10ae19280f90bde) (w 0x1b5a104c63d0411 0x65c274442d803e 0x12f4215442f897a 0x10c62bc862e8857)))) (q (q (q (w 0x27e22d809f1431 0x3a21bc3711365 0x29e4e489bd014e 0xca222dc4bd13ad) (w 0x18bc22e8241125a 0x118635186cd0bee 0x11aa231c64706b9 0x124c57f44658926)) (q (w 0x1bdc17e817688cf 0xd6c499417784c2 0x29c4b242618bb6 0x11a61fd843f1346) (w 0x14a2235c4f915b9 0x5c442448b896a 0x612264c55f0186 0xa1c0a282b3011e))) (q (q (w 0x11e023812e811f 0x3c607880f70c9d 0x17ba26ac5dd0da9 0x100446141b38366) (w 0x6be2f481ae89eb 0x35606a80df001d 0x37e2ed89430a1d 0x148640280611021)) (q (w 0x14a61f884750bf1 0x2bc13b82470cdd 0x91e05f8a22815f 0x15544f38a3d02a5) (w 0x155e2ed899c84ef 0x157e1528ad3054d 0x1596415824108b9 0x9222bcc5cd0f6d))))) (q (q (q (q (w 0x18dc20e424989a2 0xb2e20082ca883b 0x892232c3fd08c9 0x18f41a842258baa) (w 0x5e62e7817886a3 0xcd21b0c63d06c1 0x18f42e943358346 0x147e31e851e8b2f)) (q (w 0x1e6a0bbc1b502ed 0x494023459d8c7a 0x1e2406387d8808f 0x3bc3b486ec8b4b) (w 0x26544d88741063a 0x16fe1f785ef0bee 0x3ec2898b050f65 0x22cc4d8834d01de))) (q (q (w 0x184501836303da 0x16fc55389308a27 0x218c12887410bee 0x1cfc41c84210986) (w 0x102a128c3ef0bde 0x279a204c409085a 0xbee2d78af905f6 0x2acc54a8725129d)) (q (w 0x21cc1f7837708ea 0xdde2f787411086 0x166c29682450629 0x99e2478266848b) (w 0x117218ac2eb118d 0xadc2d2442d90b2 0xddc282894e856f 0x210c4398475152a)))) (q (q (q (w 0x1062247c5ef0e82 0x21cc204884310e6 0x2dc1a988b28833 0x22ba05bc0ff0cba) (w 0x1d043e588730496 0x17b44ad85ef0dfe 0x92e24288c91496 0x17740e780d50539)) (q (w 0x256c13c827b0f96 0x117a06aca4b0bda 0x1a143518ab70272 0x1bb418f86e90dbe) (w 0x7ac52380d50546 0x146427d83ef03b6 0x1e4c45887410bee 0x23442f7874b0d86))) (q (q (w 0x256c20f832b0fb6 0x232452584f90bda 0x1bb209cc0610ff6 0x73c1ce429d9262) (w 0x1f2c10785dd115e 0x12fc14e827b01aa 0xcac3ed81390122 0x13e427d895b083e)) (q (w 0x1e4c46485191496 0x1d0455385ed0496 0x20e44318ab10bee 0x1843fd85ef0e7e) (w 0x73c50e40d587de 0x4e627c85dd115e 0x9ec3ed811b066d 0x4e43e5829d04f2)))))))))) (q (w 0x24426284bf0f46 0x2ac406a800903de 0x1cfc553883910c6 0x14642fb85ef0e82) (w 0x292c46487fb09f6 0x17b4030840712b6 0xd587de 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(6,16980385975),(10,1261025489527685125),(17,130868728892618215167950853),(18,7674638256168252850309),(19,10330361345906179227665),(20,1121527164602957921),(22,8449626720235536687237),(23,9003002018649834406021),(25,139103322169497),(32,846781817947993538733074399308),(33,139102516093015),(34,1108012517093875847),(35,10330933365181262250004),(39,74357461319984127709347991),(40,8892407130846901362839),(41,9076870067985174675633),(48,16979255381),(52,1117018066275450921),(53,1720442135448510495),(62,9445872500154771898583),(63,9961593115210722435078),(67,11363757329598631878681),(71,40877939517238254298639882952757133456),(72,945889561694751009135110316114),(74,6896712542192339286123809593303060),(77,72845344589573134576918664),(79,28715161434176124608938005),(81,8701401335782853755795872046882841),(82,131406270963916),(83,9187478466036428349572),(84,69823915677937673894011027),(85,8301971678658546483336),(86,1085494519158989007),(87,326707962743019720652619255306788776673424),(88,968373436358566035),(91,123617129622573067649884183),(92,1139536064345866327),(94,309519166071345247860969291820),(100,15385039450176544382996),(104,25388475337674377253666820),(105,8191345248066774179987),(106,131949516218453),(108,990910679572979859),(111,8707894651365021622478),(114,9076870067985174937806),(115,6641530511650326749316),(116,130857387475110),(117,69219305189674169868632270),(118,9076770979995400183955),(120,1787946096174227460),(122,77379554490089513994674321),(129,76472970819351584565772492),(130,5838921759),(131,11437373169107428777991),(133,3579082729299630088217),(137,11363757328498919055401),(138,959367336615452819),(140,1071965574106390569),(148,9335092931777203462169),(154,27203708975695270909239300),(156,8523427202928861323396),(158,124826092380720636409298983),(160,1270082716897075218),(165,1013428127954018461),(166,9187577559523090243800),(169,1139543212379906212),(170,29017724957496355706208286),(172,4462669911486872354917104068214924),(176,47192786773696275059997253661658087436),(177,224854020571180),(179,9445872508949925068945),(180,1711436585126076507),(187,8117364616987958976652),(188,77380587629366377950445736),(192,1153060609002799277),(193,67405731857672160349945996),(195,12819292332),(199,12544222866021097381908),(212,18135916674775919785852948),(213,725163659088871452),(215,8523251546600273862791),(217,68727597793372),(219,4612231013362102345748),(221,4612231013362437890068),(228,11363649242107861958661),(233,762623956918250391531585437702),(236,9445746394417134698655),(243,51509674068472335329081600336944316420),(255,77380587593334832286376112),(256,1396146124611698710),(257,68727597662268),(258,213856219611140),(260,139104396026033),(262,220455974060076),(264,77379554490087315038904480),(271,73753182891143742128267432),(272,1396146123605008409),(274,76473450461726243993059496),(275,6383316631413488566420),(277,8523409190731656716435),(279,819741999438700567),(281,1720545485649223727),(282,4132476041012858945552),(283,1022569303526504009374862876676),(285,1396146124410445839),(287,11363433064927097757716),(289,128452426897000134244352014),(290,4990069521537040648312524694274216),(291,10330415388002196004872),(292,1013428127954034847),(294,12685058222),(295,9076811516241478590662),(296,334868258507796543788616710204224376053830),(298,77379554490088964776173728),(303,604187585475324561788092661965),(304,8449599695888791535749),(306,72845455265533977341075596),(307,8892344075504651468957),(308,77379554476576516559511712),(309,16174760113),(310,9445872508950126370961),(315,76473561187227784720392404),(320,88517128732700),(322,25993897505195122300600324),(324,2535452245765937192140834678652932),(333,9187491980684071469213),(334,8458066892923630353929916713107506),(340,1031448573777313925),(341,77379554481079015601078406),(342,84628386424209449347653654),(343,563016480049299507),(344,74357239914028594649227399),(347,76169078905244523933900821),(352,1711436584387518493),(355,10330559516384881221654),(357,9076811514592278274183),(360,1085491220020134033),(364,30829748429675369062522886),(365,1540282755714834454),(366,130870721258093759498174490),(367,14094852763865636397081),(368,15385147558008749203492),(369,4612068869479248314397),(370,1121518367436087494),(371,76171403532808471092543643),(372,1022421581635739802),(376,72845418439608621499465870),(379,2324564503104732889116),(380,4575067281746162974748),(381,611615225711036831340644597892),(382,12685000861),(384,1076479072627450006),(385,8052884153005523859052699559600149),(386,188022595969046),(387,15827743286948316479505),(393,3481969),(394,208923115626621),(395,1153060607123431581),(396,224851335888900),(397,1135011022027219100),(400,210013029621791),(406,12819202207),(407,8523409190731657134287),(410,67102135271649454511538321),(412,1139537711398584407),(420,12618036868861837647879),(424,1139544862318362798),(426,9445588746437192319133),(430,77380144799408472895103136),(432,1139543211171373213),(436,1540282755445891091),(439,9076838540037728886919),(442,11363757328497979400217),(443,37783396479481139375562837),(445,224306412503116),(452,1585320401457225760),(456,633901471333121522785295138973),(459,633898146676437117012423262342),(460,1139536065151566037),(463,125357547167876),(465,10330568516987066195975),(475,1720443783441145871),(477,9445746396616225054880),(480,3763563682484472832006),(485,9113547359708362563741),(486,8892371093253319286929),(489,12986944728737727643665),(490,12987016787980898795549),(491,12987070831176427241489),(492,12986944728738130296861),(493,841829755485587614731245502468),(495,77379554490089513927573649),(498,1121523316177797284),(501,69219231389185426411004063),(507,633893310050717861572383072413),(508,14351972260597132320786),(511,4612122915424159850521),(513,999917878961954963),(514,1153054011731607721),(516,841829453254155232924540715084),(522,990910679573102740),(524,1032479775090476386691347759180),(526,1139547610023633084),(530,1396146124611772457),(532,7748727293939270621999870620917842),(533,544988884917018649),(534,115465033909150088096833618),(535,1585320400517324825),(536,115465919339359775612452942),(537,999917878962077846),(539,8523368657784918950023),(540,11363464594523139842073),(549,68009604521225754697244822),(550,626466879220458553219195666564),(551,84628386433217748785111057),(555,9003074083391570157741),(557,1585320401322631193),(558,210015110414430),(560,7748189982017836973216184568037406),(561,8892344072205713907872),(562,9224371956382870790301),(563,66196547657539709675143308),(564,1121518367771648213),(565,1139537714687090857),(567,15238050989730165088281),(569,123323420617480157859676189),(575,9445872508950931792053),(580,5132068672287477158941551637012628),(581,15238595925285077114912),(583,4612231015561058508885),(586,33854018585804027250196524),(596,10330825252952755871766),(600,12986944727639021322271),(601,29319956398883712532529156),(608,1540281106178498585),(612,84629271732816998652125189),(618,1085493419445756077),(620,554661822473859659052858130574),(621,122609909473438),(633,9445746397715736690841),(634,76473634987712128990503090),(635,213861857525859),(641,37783433354946639397535773),(646,123709085573136),(649,328070587815287904596825411489375746990100),(651,51509613221243524374061317447175159812),(653,9335174030110769184956),(655,9335151512112632397992),(656,1139547059529613432),(659,633901773675301922483006079135),(660,15385147559110341468186),(663,16108011688),(665,15436415097),(680,37783101318059662709833774),(683,75566940564456010818404530),(687,767611684168060962188527058950),(690,210015110283311),(692,549700692219197856098387468438),(697,1720442134777831503),(700,1139547611097522392),(703,1153060609606721693),(706,9445818463007295275182),(712,16980295765),(715,9335137998563561824445),(718,76473561187221734788694173),(726,9445872480910432387232),(733,71635791567149200395419796),(738,77380587593330983257678030),(754,15385134050509878124563),(760,4612100396326377136148),(761,2039848),(762,139100904914972),(766,1387141674538803220),(770,74357940935341591244529842),(771,77380587638373577205080233),(777,1711436585126035516),(779,15385147558008279416877),(782,626466879220458553219195666567),(785,1153060608667254972),(787,12618009843414641926169),(788,15435964457),(805,66498779238544706425299091),(806,1265541735216627734),(807,218254266122244),(809,213858904293420),(810,222652312633348),(811,2531609),(812,28412966863738020437475350),(813,9445746396616023728281),(815,66499000599473590939918484),(816,216057927548972),(817,3547445),(819,442408),(820,3318031),(821,3547409),(822,213861052039244),(824,3350805),(825,3186967),(826,93694038664124370534998037),(830,3514649),(831,3547417),(835,224308627095628),(836,3514653),(837,3547423),(838,3318049),(840,14647165178680061501444),(841,6247229764068414440926157362839558),(842,3350821),(843,3186983),(844,16108011561),(845,3252519),(846,30829305680793252013326340),(847,9113790571682171748500),(849,222657145061452),(850,217707194990636),(851,14647120165776485146642),(852,222105241501740),(853,3088693),(854,14757800630218742456338),(857,16107995304),(858,1711436585126035539),(860,125350030385157),(861,14020088513050473570349),(863,3137847),(865,3547447),(866,9445872508950931742894),(867,544758907139085330224533110845),(868,210013029621815),(871,3350847),(872,9445872508950864920789),(875,3689754181594427990020),(876,33853944789819434383802372),(877,3252551),(878,3763487110841554223108),(881,217709342736460),(882,224307217989731),(883,3252585),(884,222108194734179),(885,544953148775759880),(886,1878068121400131634),(887,15301812265),(888,56826403581734853130793640006887981060),(892,16107995177),(893,9002984003701568995476),(895,68725181423645),(896,208915598770268),(897,1139534415213011077),(898,1040455772025577638),(899,115465919294318281243648078),(900,277332120254906584634660798468),(901,1153054011731583152),(902,1139543212715278505),(904,995362044612689952),(905,12544348967910376710169),(906,1842001386330562566),(907,562997785868541983),(908,1139543211977056432),(909,1396163716932083743),(910,1085494518957400239),(911,15301812337),(917,33854018585810625662386222),(919,6896328780477671077391603794493444),(921,11363577184513824161817),(922,1040457422299537541),(923,1860053722890649650),(924,1787959290313760772),(925,210013231210558),(929,563017031751532604),(930,4501428926438655279142),(934,14094708639879320035353),(935,1139531116677685405),(937,1720443784716410974),(938,12544276913065118244884),(939,3136194219649335025689),(942,767540355810700743991263117318),(951,299612320325443395514253123604),(954,103374594981762691779411975),(955,1384472),(960,1253416),(961,327704),(962,9076879075184429351078),(965,66498779238544706290983045),(971,1121523316177813670),(975,1153054011731607697),(976,67103463518288104782012566),(979,7895918079571503816727),(986,11363433067675876753413),(992,15302197369),(993,5192910944804581848725343641469021),(995,4949474988139360190908788021829652),(999,83572547723273),(1011,116562259910788),(1013,1135000023151853592),(1038,15436030053),(1040,79167588868105),(1041,6247705145133938837241673724141572),(1045,210015110283326),(1046,1720443783440949279),(1047,1540282755446382614),(1050,140754200223957),(1051,11363577188362450542617),(1052,3383639),(1053,3383607),(1054,18740379584583234373206036),(1055,100067639189659),(1056,1720443783642275871),(1057,3416445),(1061,131957435981998),(1063,1396149973036507155),(1066,1540282755446104086),(1067,959353042293014660),(1069,1396149973036736534),(1070,1585320401255530525),(1072,208915598639164),(1073,3383679),(1075,3137657),(1076,1116981226327769118),(1077,1153060609539883224),(1078,1153058410315129045),(1080,2548021),(1081,3416405),(1083,3514721),(1084,9187491976835109216406),(1085,14094852763866106617878),(1086,77379554463065167451390111),(1087,210015110414398),(1088,2531449),(1089,544986138151632964),(1090,544965795038658580),(1091,1387138925356941332),(1092,77380144799408473029337248),(1093,9445872508951536042172),(1095,15436906617),(1096,3320765255823988736044),(1097,208915598770236),(1098,1139548159779504309),(1099,1153060609606779061),(1104,121510330744989),(1105,3416373),(1106,139104395829405),(1108,3514709),(1113,544983389372448788),(1114,1720435537305067551),(1115,1697908740726382630),(1116,1139534415481462938),(1117,16980279383),(1119,703187724824897537175839735820),(1120,127007486173270),(1122,37783433305389451108917273),(1124,16108011641),(1125,1391681012522254396),(1126,1540284404713799750),(1127,77379554476576516559077533),(1129,31133160660864922755940356),(1131,1711436585461653564),(1132,76171182104325592368906373),(1133,1387141674270367780),(1134,16107118633),(1136,1396149973036736550),(1138,71938096822548198350643345),(1139,2039860),(1140,1153058409308528856),(1142,139103053717710),(1143,100067437764742),(1144,28412966809694825110355993),(1145,1531291499445788692),(1147,1265580222956011612),(1148,66497856896837421320347796),(1149,1121526064957112516),(1150,15436029993),(1151,1153024870445277344),(1152,13909259409475521249300),(1154,10330613552982870114321),(1155,14020088513049064480837),(1157,11363577185613537116185),(1158,2039862),(1159,7010483411371250794591),(1160,77380587521266241387331744),(1161,1040457422433755271),(1162,1153060608667197597),(1163,9445818464106471612592),(1165,16980091054),(1167,1720443782971244575),(1168,53199119357155448965939336),(1169,12987016787981905797152),(1170,1396146124611641369),(1171,1711436584052031547),(1173,118208171532420),(1177,9003002018100078477460),(1178,14094897806459651350560),(1181,8117535783463230546077),(1184,1720442134375030846),(1185,1031444175731146949),(1186,72845418376549429549342860),(1187,33853944789827131569438764),(1190,15302303785),(1192,9445818437715709124753),(1195,4612122897830362996761),(1196,73752887684684622807072900),(1197,16644964520),(1198,9076883578782177681577),(1200,222657614962764),(1201,217709812637772),(1203,15827450544176243048456),(1205,74357461319984127709347974),(1207,66498484090639526938181777),(1208,53198639737299335484866695),(1210,130307430326404),(1211,12986944721041146249247),(1212,12544240884268098854917),(1213,1013431426489106636),(1214,123709890928846),(1215,14315177864286972772396),(1217,9445872513900143747292),(1219,57430433512784046031290513),(1220,1099008066954502308),(1221,1121526065091354820),(1222,1121527164602982497),(1223,1720437186371412047),(1224,9445872506202488479932),(1225,4612122917624860639254),(1226,68727597809726),(1227,12617964804669589348377),(1228,2547833),(1231,1387141674270367764),(1234,12986944727638283100185),(1235,10330568523584068886553),(1236,12544222866020157857817),(1238,68009715161149554038136982),(1239,2302073),(1240,544983389372465174),(1242,633901773675207330398156882065),(1245,9076770979996205965462),(1248,15385134050509878386741),(1250,1950087779065298964),(1253,74357793383910848532627591),(1254,74357461301979076927676551),(1255,1121530463808921815),(1257,11363757329598631878676),(1258,1585381974309847132),(1261,68727597678654),(1262,544953148775776264),(1267,1099008066954502340),(1272,9335137994716412084412),(1275,15237433991081509568534),(1276,131957436039345),(1278,3320765255824324354092),(1281,1040457421293019305),(1283,1842018980395655174),(1285,14020088513049064284205),(1288,544953148775776276),(1289,10330613552982870097937),(1293,4501500984032693231654),(1296,1720443784515035223),(1298,609138741169542762573115752582),(1299,1121530463808970968),(1300,103366625956788304536084501),(1304,9261364524271848161428),(1306,4612122914324513988628),(1309,1153060606586691772),(1311,5192910944804581875748044407046296),(1312,10330568524683177787400),(1315,1396163716931960851),(1316,15385147574503101579341),(1317,16107995257),(1318,1720563079982800927),(1319,77380144799411770892746909),(1320,1585320401255948368),(1321,1139534415213011140),(1322,14757823148216879308818),(1323,14093857468346309992470),(1324,549495783079452719),(1325,11363649242107862130708),(1326,7822239241351682293785),(1327,9445746396616157954201),(1330,6287856498715276697081468565250101),(1331,11437373172956055117849),(1332,1540278906819698713),(1333,1108016365720846375),(1334,1071983720276615337),(1335,5192853998051469872759626200776862),(1336,1108016365720846471),(1337,3763541157889266212870),(1338,693292366493805267709329571857),(1340,10330559516384411435016),(1343,15237433991081509568537),(1344,12618009843414642122777),(1347,73753182891143742128226472),(1348,15385134050510213890067),(1351,28715308994614063085436932),(1357,1531339877957410836),(1358,51509674068472335439780080278497861653),(1359,17531453733450004876681220),(1360,1387177408666705956),(1361,200664764760108),(1362,1711436585125765173),(1363,15385147574503235821645),(1365,66498188942734347585355909),(1366,10330568516986596392967),(1367,210015110160455),(1368,14094852772111974023247),(1371,1783494178157273166),(1372,841829452995864751357164568580),(1373,9445872480910432272541),(1376,123626574292487310632460309),(1379,53199193144132843315757192),(1380,10330320810210796642311),(1383,11363685274753373192237),(1384,626464157218722868461999202452),(1388,9445818437715709345952),(1392,1013432526336262303),(1396,93997672215712058747043860),(1399,1720442132025958439),(1406,33853944789819433645621292),(1411,4575067281746162917404),(1413,117661570228367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2628954,get4 s2628954 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2628954 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9443f582b70a25 0x17a41b1856b057e 0x14640308a0314da 0x12fc351424b89f6) (w 0x35412587da84a3 0x2ac4128424b83de 0x20e443186e90122 0x1d0439f8aa70dda)) (q (w 0x14641f785f70bde 0xade03087fa84a3 0x9ec0f784fb04a2 0x101c09c87cb0496) (w 0xb143bc41398012 0xfbc3e58a73132e 0xa7413d824b806a 0x146404884bf04a3))) (q (q (w 0x17dc3a08aa709f6 0x1cfc41c88631562 0x1843fd83ef0bde 0x1cbc066824a857f) (w 0xd406a858706ee 0x17dc3a08aa710e6 0x1cfc41c88631562 0x1843fd83ef0bde)) (q (w 0x146415f81db148e 0x17bc3a586c309f6 0x102c23a82508497 0x21cc27d85190496) (w 0x2ac42fb8741154e 0x17bc39f883910c6 0x92e1f780610ff6 0x1f6c128c2b50f95)))) (q (q (q (w 0x1e8c19881ae857f 0xbec21484c50fb6 0xd3423a829d04f2 0x2428c88b30816) (w 0x2a9c43984f909f6 0x218c55885f70e82 0x1fec2f7873f1072 0xafc14683ef00c2)) (q (w 0x10c425f837a835f 0x6bc50382798e62 0x218c558824b057e 0x1d0439f8aa71072) (w 0x161c1f785f70bde 0x1fec01a851901aa 0x1f0209cc0610272 0xb243e541af8572))) (q (q (w 0x1f0401a8a070497 0x13fc2f2864e857f 0x1de415f88b30d72 0x1b8c1bd89b1016e) (w 0x2ac425f87f314e6 0x2a9c41c88630122 0x17dc2f787410e7e 0x4e43e087fb03de)) (q (w 0x14641f78061006a 0x193c05089b08123 0x28fa050c6e314e6 0x1ddc05bc1250c8e) (w 0x11b43e08407083e 0x10642428793034e 0x12ac26287a30bda 0x1d0455385190082))))) (q (q (q (q (w 0x2ac42c3848f0bee 0x17bc39f883910c6 0x3541f780610ff6 0x34c008800e8273) (w 0x1c7410b856881a7 0x224c3ed8553021a 0x6ac3d1828f1382 0x16a43918793019e)) (q (w 0x121425584c51166 0x1b5c14e866d0ce2 0x2a9c13c84090082 0xddc3bc85f71562) (w 0x21cc421883910c6 0x13742f787410e7e 0x146406a858707de 0x1409c84f909f6))) (q (q (w 0x191c3e140cf8002 0x17dc2558aa70832 0x27741bb882f0322 0x1cfc01d83671072) (w 0x3fc2f789b10e82 0x101c20f80cf024a 0x3542c383ef0bda 0x13ba067c13909f6)) (q (w 0x11b425581b90c8e 0x2ac455384190082 0xfbc1bb87930bee 0x13ec28c80d50b0e) (w 0x101c09284510272 0x1cfc4318839083e 0x17bc3a088730e26 0x34c3d141ab8bda)))) (q (q (q (w 0x12ac26280a10f26 0x10414e846d090a 0x17dc5588aa70832 0x20e443183770ef2) (w 0x6ac2f787410e7e 0x3542c383ef019e 0x4e427d80910a32 0x28634382788123)) (q (w 0x24603080910ff5 0x11b4203841f016d 0x13143d181a70956 0x12143c987f5085a) (w 0x2ac42fb8aa70832 0xddc39f883910c6 0x1d0406a8587103a 0x1fec2f683ef0bde))) (q (q (w 0x1de205bc09100c2 0xa4a067c0b70576 0x1b0c13d8ac114ca 0x218c558874b0cc6) (w 0xfbc2f7873f1072 0x1de406787db0496 0xddc20c837b016e 0x2a9c41c88631562)) (q (w 0x17dc2f787410e7e 0x244299881d0ff6 0x1841f780d50b0e 0x224c10d88da8123) (w 0x210c3a5866305e6 0x9c43e040b78e82 0x11e43a140cf9496 0x4e617a843881a7)))))) (q (q (q (q (q (w 0x69e16b82d50549 0x9120d5c63f1575 0x179c0ea81cf0fce 0x17744f3898909f2) (w 0x11d40f083c0839f 0xa9c4cb84230906 0x20ec41c840b020e 0xfbc33c867710e6)) (q (w 0x41e063827b0202 0x1fcc4548ab707b5 0xdac3cb86b70db6 0xd8c1d787f51216) (w 0x108c0ed81e103fa 0x20ec41c82a7132e 0x174556827b07de 0x1843fd8107025e))) (q (q (w 0x291a0eac0c70202 0x296c55c81fd15d2 0x75435886f31216 0x41c556812f00ba) (w 0x4041f7827b018e 0x4ba083c0610ff6 0x239a062c05d018a 0x2443fc87b9020e)) (q (w 0x1344108887c83ab 0x184021880083df 0xeb41d5845c8423 0x2de05b85ee842f) (w 0x16641de88ed0b89 0x223c2aa870d0c7a 0x916464853304e2 0x952125c1a10f41)))) (q (q (q (w 0x259c35b4255899a 0xa76292887a84f3 0x85215fc37312d5 0x13412b42c980e6) (w 0x15920fac1f501d2 0x173c4e742d5896a 0xfec053895885af 0xbee24089a4814f)) (q (w 0x1832195c01511a5 0xcde23e84e30716 0x189c07d83690655 0x2b62195c4b7032e) (w 0x3ec21343538c7a 0xdce2cb861e86cf 0x1f2a065c0cb13a5 0x28c42bf424d849a))) (q (q (w 0x94c48b43778bae 0x180413183530706 0x2254362847f0ab6 0x94e18584991322) (w 0x1f2a161c2c30f95 0xe34483430b8616 0xb2c158838286a7 0xb2e27c84d48563)) (q (w 0x2392134c43d04d1 0x220441b438d8afa 0xbf40bb8ac6873b 0xeae249865e82ef) (w 0x68c0b6898705f9 0x8f41a9889082db 0x1d643168941081e 0x1adc33188631152))))) (q (q (q (q (w 0xbf211ec5f70d62 0x275404b43ad8666 0x12d45588040812f 0xebe23c840a8083) (w 0x28d21e0c0e110ad 0x12e44fe43db818e 0x11741f8834f1416 0xebc20785f70c5a)) (q (w 0x218c45487590ad6 0x1ac435b86630052 0x31c29c890b0fea 0x2434014c1c708f2) (w 0x1fec3f982cd0f72 0x17442e685cf0fda 0x15642c244098b66 0xcce19f832d0666))) (q (q (w 0x4044fb8677089d 0x23dc5094419896a 0x20d43f680c708f2 0x87c2a584190fde) (w 0x9ac3b5814505d2 0x190c146834b12a2 0x17dc46287930f72 0x1f6c4ab87a304f6)) (q (w 0xcdc4a34429857a 0xd941fa860f0226 0x19643a886b10e1e 0x12d408089f711e2) (w 0xf6c3f688350fde 0xd960f085f704f6 0xd9417583330851 0x14e44ab87f30f46)))) (q (q (q (w 0x1f6c32187f503c2 0x239c3fb8409057a 0xc7450d43338f72 0x15ac2be82fd0852) (w 0x17dc4628793131a 0xd9615e87db04f6 0x242c214c8350fd9 0x1af425a88a30fde)) (q (w 0x10b613d88e10e8a 0xba43f780290851 0x9ac3b581450832 0x23143c9834b12a2) (w 0xc744ab87a304f6 0x190c2fb81c7085a 0xe461a083908833 0x18241b287f30832))) (q (q (w 0x17dc46287930f72 0x190c15e87db04f6 0x8f4431873a86cb 0x242c17982ef0d62) (w 0x8f606383db08f2 0x1fb441a83ff0fdd 0x20d43f7423d847a 0xa423783db8fda)) (q (w 0x51448282e90cee 0x1e8c13a826b0ed6 0xc7419282a10696 0x13ec0e38391047a) (w 0x23143c986090c86 0x87a014c27b0bee 0x2a943ae42a18b26 0x1b0c421854b109e))))))) (q (q (q (q (q (q (w 0x7043b1875f1312 0xd2c18e823d0c5a 0x15ac2be82fd0542 0xa43f9898d09f2) (w 0x1e4c199836503be 0x190c14685f7118a 0x102415e87db04f6 0xa63dc88e70fee)) (q (w 0x8f609c8657048d 0x1682014c2cd0051 0x12442518599014a 0x2e428f82090aaa) (w 0x1ee432181070fda 0x1adc0cd80a2814b 0xbac18888370f26 0x13ec28f851b08da))) (q (q (w 0x190c41a87ed0f72 0x258a051c0a50fde 0x168c31982a50e72 0x103c205831d069e) (w 0x246c236834b12f2 0xa862b5857d06a2 0x11ec04a84b909c9 0x1d3c1e787930336)) (q (w 0xa841e683830b3e 0x284c3d1876b02ce 0x19f44548877124a 0x1ac435b883b10c6) (w 0x1fcc29c8a5b0fea 0x20d43f680c70146 0x1fbc3dc827b0c86 0xa43fd82cd014a)))) (q (q (q (w 0x1fdc20482bd0fb6 0xc1c35b409591ce 0x9d40638a5b0ed6 0x28c04a87ed0fe6) (w 0x1ee405287ef106a 0x9ec01487fb059a 0x239c20482bd0fb6 0xf6a014c7f70c86)) (q (w 0x1de204ac7f70c86 0x752014c2cf0052 0x110c3f687ef059a 0x6543d142a1888e) (w 0x3ac059812b099a 0xeec20b876b0f9e 0x1e4c24d829b05a2 0x1fcc451867d0272))) (q (q (w 0xa9c29c86bd0d82 0x16f43fa87fb03c2 0x1744436814d014a 0x190c08081d50fda) (w 0xa8416687b904f6 0xb3c01487790fe2 0x1e4a0eac8e70fee 0x1f3c467812b0332)) (q (w 0xfa41c180ef0ed6 0x1e8c0ec81ef10f2 0x1adc41d867d124a 0x16d43f98a5b0d62) (w 0x31c4e782d71112 0x1ee40ea80950fde 0x190c13d82a1059a 0xb3c47387f70ef2))))) (q (q (q (q (w 0xa648680290fe2 0x9e204ac8711249 0x1f3c05f813901f2 0x6c40df87930f46) (w 0x4ae13d81910372 0x4e20eac83b1249 0xf6a04ac27b012a 0x19da0ecc2c7089e)) (q (w 0x6d43b581d903aa 0x64407c80950f26 0x1f3c11e40958c86 0x6940d687930ed6) (w 0x4ac3f880950f46 0x1ee415e87db04f6 0x2561678029059a 0x32633c80c90fe5))) (q (q (w 0x1dac05f8a130146 0x6c40d687930fe2 0x173413d87b9034a 0xa416680950ff6) (w 0x31c06482c68257 0x20d43f887ed0146 0x9ec3dc8643139e 0x3e42e680a50fde)) (q (w 0xb340c8812b0f46 0x243404a87fb0052 0xa647382cf0ef2 0x8cc12140958fee) (w 0xc8c11d857503ca 0x6e424d84ee8147 0x3264cc8924814b 0x4ae49286bf1059)))) (q (q (q (w 0xa940d38239160d 0xe3c36c41a7854e 0xb84309850b03ab 0x33444188430c2e) (w 0x17bc2f885a30e82 0x76613d847901a6 0x103c010850b0db1 0x1d044398885036e)) (q (w 0xc8c47041e18bde 0x121446541e383c6 0x2a3a065c0cb05ea 0xfc400c838701fa) (w 0x4b4275813307e6 0x3040c789a907b2 0x1d2c33f819b08f6 0x1d2443b874110e6))) (q (q (w 0x120415740198bde 0x1b72060c13905ea 0xe241d4803b0656 0x12dc4c9862709d2) (w 0x1d2443b873f1072 0x1d2c33f80150262 0x26bc1234015832e 0x17bc35580c0831f)) (q (w 0x7141a986d88183 0x1834480840f14b6 0x11e42d585a30c2e 0x21cc3a58663075e) (w 0x6120f2c7411086 0x12ca119c1890792 0x284c1d184e7013a 0x2760ce890507ae)))))) (q (q (q (q (q (w 0x71c102839312fd 0x2ab4430823f1126 0x1f2c05f82f506ea 0xdd413f81c50477) (w 0x9fc544423d8272 0x90e433891e847f 0x1f2c09c827f0475 0x2ae13a80aa8477)) (q (w 0x29ba047c3cb011d 0xf8c1bf837d0c8e 0x1f3c4ee4279892e 0x3ec15c87790f72) (w 0x6f40df87790537 0x1fbc3d182790322 0xa86323879e84f3 0x167c1358341011d))) (q (q (w 0x1e4c08a800f0236 0xa843b587cf048e 0x19fc431845d0ad6 0x1de42f7874b0e7e) (w 0x13c422487cb0956 0x6c43dc835d056a 0x191c13c82b90662 0xf8c1be800d0ff6)) (q (w 0xc541d2408f892e 0x1e4c07080790306 0x19fc33188430476 0x125c2f7874b0e82) (w 0xae43dc83590022 0x13c4224877909b6 0x1fec323835d056a 0x125c1f187ef001a)))) (q (q (q (w 0x1e8a047c7f7011e 0x6c40df87790536 0x23c0dfc191037a 0x6fc3f7408f8fde) (w 0x2cc47c87a2837f 0x19fc097849b004e 0x63c3a580ef0f26 0x1f3c14385ef0566)) (q (w 0xcfc13583410ed6 0xad43e5877904ea 0x63e15c87b90bd2 0xacc02482ab0231) (w 0x13415540498bd2 0x95c02485c90a6a 0x1e4c24d82fd0afa 0xd2c15c87b90bd2))) (q (q (w 0x115a024c647031e 0xa1c10a86ef045a 0x1c12026c5b70b92 0x1f0427c852d00a2) (w 0x56c18d804d0566 0xad4006834b0092 0x191c15c87b90bd2 0x90c3d14049831e)) (q (w 0x1252026c31d0662 0x21542138113155e 0x131419082df0aca 0x20e43a5866301f6) (w 0x23e2028c73f10c6 0xd2c007826b01c2 0x191c24d82fd022a 0x63e11e87928233))))) (q (q (q (q (w 0x146402887a30232 0x7dc0f982b90f72 0x1f2c3bc804d0092 0x343fd87ef056a) (w 0x198c33f87f7037e 0x1263a088430e96 0x2cc20d802b02e5 0x3bc08d8047001e)) (q (w 0x11940a385b10312 0x1f3c1238793022a 0x1ee427883e90ed6 0xad43e582b9099a) (w 0x1461fe87790c8e 0x131416f851d084d 0xf741fb411981f6 0x191c24d80510706))) (q (q (w 0x1e8c15c87b9031e 0x20e443187f50232 0x12433f86631086 0x17bc3a587410e7e) (w 0x343fd8779009a 0x6fc15a87cb0fde 0x12615d87f7011e 0x3c01785db035d)) (q (w 0x25f41c184cb0806 0xfec21e85eb0562 0xf0c2028532809b 0xf74267832f049e) (w 0xfec21e85eb009a 0x3ac0d7404d8c8e 0xfec026837d06fe 0x1263fb8049087a)))) (q (q (q (w 0x103c1a983f1128d 0x21cc42181c70816 0x1d0c3a08901043a 0x11b42fb85ef036e) (w 0xe9c1ee84cf09e2 0x2443f7800d0ff6 0xad43e580490fda 0x1e8a026c7f70c8e)) (q (w 0x3bc0ca843b0896 0x1dac3e780470266 0xe0c200826707d2 0x6e43bc8647149e) (w 0x29d43b540478f72 0x9d438540518ef2 0xe0c3d1856b00a2 0x12ac26584d108ba))) (q (q (w 0x19fc3dc8647008e 0x17bc39f88630e96 0xfa41338382808f 0x1e8c2558051149e) (w 0x11c18e83311056 0x1d2c39f867f10c6 0x1f2c063804d0bde 0x6e415c82b50f72)) (q (w 0x343fd87f70c8e 0x1de404887ef0bd6 0x1fea023c0490fda 0x9443f6800d0dfe) (w 0xaec02480470f26 0x12f418e89da808f 0x188a024c3310f46 0x18f42ae830f0e22)))))))) (q (q (q (q (q (q (q (w 0x65c25e80490ff6 0x1260c383310f46 0x1e8c3b5831112a1 0x66c0cb819d0f26) (w 0x8944a8404d8c7a 0xae43dc87c10f9e 0x2fc099863d048a 0x1f2c3bc83610f26)) (q (w 0x2a6c21a4051856a 0x1443f68455018e 0x17ac08f82b50f96 0x1e8c25584b50fde) (w 0x21cc43b845b09ce 0x1d2c3a087490cfe 0x1de4024804d0bde 0x222c37740518fe2))) (q (q (w 0x74c3c9408f8f72 0x23c17583111236 0xdc15c863d0f72 0x19fc331812d0266) (w 0x12402685ef0e96 0xac0058158806f 0x180c300855512ea 0x245418883770b3a)) (q (w 0x1fb43c985d70afe 0xdc05980c7017e 0x14423682b50f96 0x1fc43bc80490c7a) (w 0x1b8c25d83d2806f 0x27743a480f110ee 0x1e8c3b587cf0bde 0x1de40c881a5036a)))) (q (q (q (w 0x12043c9847108fa 0x176c499404d8f72 0x1f0427c871c80a3 0x214178408f8a66) (w 0x20c12b408583e2 0x9f4551408383e2 0x3c644982930aa6 0x250436581970651)) (q (w 0xbbc4488661126a 0x1d2c33185f701e2 0x1cfc43187411086 0x3c62f7874910ee) (w 0x46625c857708b9 0x1e8c2308081121d 0x1dac0da8235085e 0x61e15c87b882b3))) (q (q (w 0x251c30781591426 0xb543f781210232 0x11f4024829f01e2 0x17dc240879308e2) (w 0x1d04421874b0cfe 0x1d2443b873f10c6 0x1fdc01b87fb0bde 0x1de402387f1012a)) (q (w 0xa5a090c4fb0576 0x56617988930436 0x210c0ac8121035d 0x17bc3a586630e82) (w 0x11c15d80370ff6 0x4d2090c0950fee 0x24d43d1876b00b6 0x6940da8133025a))))) (q (q (q (q (w 0x284c3dc41358322 0x63e13a82710ed6 0x8d408a842f0f45 0x3c43c58119001e) (w 0x1ee450985450ed6 0x11b414f82eb0572 0x210c0ac84790fda 0x4d409086630e82)) (q (w 0x1cfc431874910ee 0x11c424087930bee 0x17bc3a5867f08fa 0x1de404a80370ff6) (w 0x1fdc02387f10576 0x3c408c89468243 0x210c0ac873f10c6 0x17bc3a586630e82))) (q (q (w 0x3c40e3818681e3 0xa7c0908893052e 0x1d2c331847108fa 0x1fec2f787411086) (w 0x1fc404a87f7006e 0x3c615d8779008e 0x45400782610f81 0x27743f780f70f46)) (q (w 0xc6401a80590746 0x1663dc893506f6 0x119c4a283e70705 0x1e2c03882fd04ca) (w 0xb240c1411984ea 0x6140c682fd028a 0x3c08d80810106 0x45413a856b0232)))) (q (q (q (w 0x137c3d1876b08ba 0x13402c8197033a 0x2cc06180b50572 0x19fc431887701e2) (w 0x17dc3a5873f0e92 0x11c43f687930bde 0x11b423e84790902 0x1fdc01b87fb0092)) (q (w 0x1de402387f1012a 0x1cc254404d8576 0x8c416a8215050a 0xbcc33f88630d52) (w 0x1d0c3a5873f05de 0x5d40a285ef0bee 0x19543d181a502f6 0x95c2be853280b3))) (q (q (w 0x16417e81f10116 0x1e8c3dc8049053e 0xbf447c4059806a 0x20e0d2826304d6) (w 0x135c046811f0319 0x85420a838308a6 0x1dc0158079028a 0x1de0bd81750756)) (q (w 0x1dc03cc08f05f9 0x1fb408a8059001e 0x1de402480c7016a 0x69401b87fb0fe2) (w 0xe0a02cc7a30106 0x1cc03a8215010a 0x284c03b876b001e 0x1d2c0f2867f0fda)))))) (q (q (q (q (q (w 0x5140a381430bde 0x16403c817b02ea 0x1243d181a50106 0x2543fb80370ff6) (w 0xaec3bc80470fe2 0x116a02cc7b9009a 0x1de2f7874910ee 0x1de402387f100b2)) (q (w 0x1de202cc04d0576 0x135c1c1408580ee 0x1cc03a833508a6 0x284c1a6876b082a) (w 0x79433f80230fda 0x3c2f7811b0e96 0x5d403681470286 0x1e8c0d2807902f6))) (q (q (w 0x30c02e81c5010a 0xdc3fd80590022 0x11c3f880950fee 0x1ee402682bb0ef2) (w 0x5ac25580968047 0x20408d8185031a 0x454070876b001e 0x21dc3f6818f1426)) (q (w 0x1d2c3a481e50cfe 0x2143d181a50bde 0xdc3fd80490166 0x11c3f880950fee) (w 0x1ee402682bb0ef2 0x19c08d823280b3 0x251404c802502de 0xe0c012c3e10112)))) (q (q (q (w 0x1fb43b583ab094a 0x1fdc0f2818f1426 0x19fc0d287b90ef2 0x13f44a3405d8e96) (w 0x139c04f84af0dda 0x1dac0ce809d07ae 0x92033c5f70ef2 0xe0c1d3806704ea)) (q (w 0xa3c3f683ab094a 0x1c0402e80c70186 0x210c43b82eb05e6 0x1d043a487430cfe) (w 0x1242f785f70e96 0x2543fb80370ff6 0xaec3bc80470fe2 0x16401187b9009a))) (q (q (w 0x1fc403b87a3034a 0x13415d8779008e 0x1de406087930572 0x1fdc15d80370ff6) (w 0x94402387f1012a 0x96108880c8047 0xde33086cb0651 0x159a024c6430b05)) (q (w 0x173c1f2851106ae 0x16ea026c1d709f2 0x1661138511045a 0x160a02ec28b09e9) (w 0xdf41ca80490b42 0x2a1c018820f06be 0xc62e788fb043e 0x23641ad83a11315))))) (q (q (q (q (w 0x1a4a016c4f9005a 0x10da033c293016a 0x25343e5406d823a 0x1fec19c87ee80f3) (w 0xbe450802e810b 0x22e2bd836d01d1 0x187202ec00b00b9 0x212c2c1896b06fa)) (q (w 0x12b416d408f89f2 0x2761798288812f 0x27e1b684d705c9 0xa7c2f08581011d) (w 0x83c02640e9921a 0x2ec066809c81e3 0x2ee1678778813b 0x1ee208ac223043d))) (q (q (w 0xa6431241198a86 0x180424883fd0aae 0x47e08087a68237 0x13e1b6804f0601) (w 0xa2090c43f0fdd 0x17422640298b0e 0x84c54385610706 0x263404780e9041e)) (q (w 0x243414f85e109f2 0x1be42e688e7051a 0x4a409082cd0f72 0x239c05d8125051a) (w 0x17622187f10052 0x23e01481190fed 0x17404240e9859a 0x494473828d0c12)))) (q (q (q (w 0x1cd415f405d8176 0x23a2090c4f90012 0x1aca094c05d0c72 0x4a402e8579059a) (w 0x1a0c0a088c480bb 0x3cc07e8013000e 0x4b445f816501f2 0x1adc33e86890266)) (q (w 0x9ec09c82f50902 0x66c47380bf121a 0x1743fd40078176 0x17400387fa8027) (w 0x1fcc2a680948253 0xd34281854b1316 0x1214171840f0b46 0x4e435b88a9017e))) (q (q (w 0x2ec48688e704f6 0x4d602e87fb0fda 0xfec197897d08d1 0xd5c46b87aa8283) (w 0x125c49284130f5e 0x50426884cb0706 0x2ec48683fb065e 0x5062e8814d11ce)) (q (w 0x235c405864511d1 0x198c3ac8141101e 0x9ec09c86b11076 0x239c17a80bb121a) (w 0x1fc409a85d1029a 0x202209cc05d0ff6 0x4d409c8447087e 0x27c09141298252))))))) (q (q (q (q (q (q (w 0x2c004802f1376 0x494486829f0bc2 0xfec21f85d10176 0x13c07880488017) (w 0x13e44c688e9005a 0xa34486829f0bc2 0xb34513805d11ce 0x1e8a016c5d1087e)) (q (w 0xfec076800f00da 0x3c06b8792805f 0x4ac017404986e2 0x29c4ac84ab0092) (w 0x2ec48688e70bc2 0xb42e8843f07f6 0x2c3c9402d8026 0x23c3f9400b805a))) (q (q (w 0xc4288402d859a 0x13e42e788e7051a 0x7044e28758805f 0x17dc2a587c70c1a) (w 0x173c486827b005e 0x2ec063898d09f2 0x1fb4166847911ce 0x4a4009800b005a)) (q (w 0x161c47486b28017 0x2542218645059a 0x21b2005c00b0fe2 0x1fba009c6450bc2) (w 0x8e416c400b8016 0x4b433b883b054e 0x9ec00280b5107a 0xbe1668118805b)))) (q (q (q (w 0x24026820f0f09 0x2894473828d00ba 0x178427c800b083e 0x2482018c90d053e) (w 0x19f4482876b036a 0x76c02582a70d82 0x11402681150062 0x26343c98a250012)) (q (w 0x1fb400987f1000e 0xa7c2f081fb020e 0x174473827b051a 0x2ec0058101083e) (w 0x13e42e78587121a 0x1fec2f9802f0fe6 0x2b3c307400780ba 0xc0c352400985e6))) (q (q (w 0x2e13d8113133e 0x1f2a003c0070129 0x5e41cc40138612 0xbe32184470932) (w 0x8ca018c5e310d5 0x3ec00a40458286 0x1cfc41c83690bde 0x16c451840158bde)) (q (w 0x85c29488908093 0xcdc10e832702fa 0x20ac3a184e709c6 0x210c23c85f70e02) (w 0xc843a488770e82 0x12f42f7873f10c6 0x136285840e8097 0x13e41589fd08c1))))) (q (q (q (q (w 0xeac233830d00f5 0x1f0202ec37f034a 0x52047c533015a 0x52c3e54015896e) (w 0x29e07187ca813f 0x176c2aa894313cd 0x262d580088177 0x19a071c5db04bd)) (q (w 0x1aec177827d11ae 0x18f40c040678bee 0x3c616287ca81db 0x1f2a083c5d90f95) (w 0xa0c3e541158bba 0x48e14682d28233 0x20fa094c28d03ad 0x2c43e5412b851a))) (q (q (w 0x4d649d87ca8163 0x1f2a09cc8970f95 0xa3452e4141862e 0x51e1468338828b) (w 0x1f2a073c28d01cd 0x73c3e540d981b2 0x21614680848297 0x1f2a0a6c2530f95)) (q (w 0x46c3e541658596 0x201400388008237 0x20ac1d9815482df 0x4ba0bcc5f70c5a) (w 0x714442417d8e72 0x109454f40cd819a 0x2520c0c27b054e 0x1ef4003880d0a7a)))) (q (q (q (w 0x30c3da4183859a 0x238418f8180831b 0xe0a0c0c1c50386 0x63e31f89110776) (w 0x6be0b780611019 0x49c32783890dc5 0x151c01141278186 0x103c1a981e08047)) (q (w 0x7820dac5f708f2 0x6de43981b70eaa 0x47e117811f0fbd 0x29fc540829d046d) (w 0x218c41c84b50202 0x4143d841bf8186 0x4b40ed864c8387 0x153c35a810a838b))) (q (q (w 0x404194410b88fa 0x2841fa86cf0846 0x12f419040a18e56 0x73e252896e838f) (w 0x216a07ac3e901e9 0x10201fc8e1007e 0x6a2020c83910c6 0xa7c08f819105d6)) (q (w 0x9744ad41d38362 0x20ec15381db04ae 0x4b441e8677063a 0x4b62b18603042a) (w 0x2644310841d13e2 0xf241e3811f03a6 0x175c13d829f099e 0x12641dd81b10322)))))) (q (q (q (q (q (w 0x107409641d78c7e 0x9ec31f89910c42 0x95a096c5d70932 0xcf41a3891b038a) (w 0x9ec14f811f025a 0x10ca08fc1b10322 0x47c38180e781ce 0xf741df83bd0772)) (q (w 0x6e432d81d709da 0x2cc31f84990776 0xfec0e98620823f 0x2cc08f81030b86) (w 0x12641dd85d706fa 0xd0c31041038c7e 0xeec08184170b86 0x40e31f84990bae))) (q (q (w 0x47e08184470ff1 0x47c096c0430fdd 0x1072081c103087a 0x18fc22383bb0686) (w 0xee4073411f8932 0x10f405284ed082e 0x1df4267870307f6 0x40c08f87870086)) (q (w 0x18fc24c85d70cb6 0xcc2c887ec814b 0xc2073c779014a 0x60a018c63f0886) (w 0x40e05285211176 0x146416b82cd0a5d 0x1dc425083de823f 0x6440c981950f3a)))) (q (q (q (w 0x181c1b941838eae 0x40c08f87f8838b 0x1c3fa41038fe6 0x49414f8122823f) (w 0x23bc2d641d381ce 0x14ac298832d0b02 0x21a40e9891308d6 0x179c1b681830f62)) (q (w 0x207c41284cf09f2 0x40c0b7811f0a42 0x29431f84dd053e 0x45c0ab410381ce) (w 0x246c04689ad0316 0x18fc1a581ab05fe 0x1fe2046c4cf0702 0x48a074c10301d2))) (q (q (w 0x18fc1ee8555038a 0x15ec48b41038baa 0x47e4478a4b019e 0x14c419688ef0119) (w 0x230427c891308d6 0x40c464895b0bce 0x18fc08f85ed0362 0x65428684f0811b)) (q (w 0x5143ab84a10372 0x1644267808d0f46 0x49407487ed00c2 0x18fc14f80a501ce) (w 0x29606487a2811b 0xbac1a589f900a5 0x13e4235839d065a 0x292c464895b0bce))))) (q (q (q (q (w 0x1fe4046863f053e 0x1843f781b10062 0xc7c03786a480a7 0x20ec34488e102c2) (w 0x1ce435886b70d3a 0x267c00880fd01e6 0xdc4007861b0352 0x179c4ae859905d6)) (q (w 0x15f40cc834b0a6e 0xcb43f9888f0462 0x260c10a87930ed6 0x1d3c07a80ed026e) (w 0x22e4300814f02a2 0x9c438c8383091a 0x1344029812303f6 0xc43fc80a50362))) (q (q (w 0xa7c03080c70fde 0xc6092808d0c7e 0xe0c52580cf0e31 0xfec21e807d01d6) (w 0x14e31f80430fde 0x1c166802f0a5d 0x1de2017c0530ff2 0x1843f780330062)) (q (w 0xbe046802f0fda 0x1a2018c2c30f71 0x1ee44c885630172 0x63c223843d0586) (w 0x4e4300830b0362 0xce31f802f0932 0xe0c2b080b90fdd 0xd2c4da80af09a6)))) (q (q (q (w 0x63c21e8033065a 0xc2c4c88141020e 0x18fc24c81390c02 0x53401781b10586) (w 0xce017863f0362 0x70a029c02f0585 0xc2c3f78043083a 0xce3f68033005e)) (q (w 0x28ec06c82b1001d 0xcc5298703087a 0x126409c85b90b86 0xbc185863f0fda) (w 0xbc47387f88067 0x1ee404788dc80c3 0x12341c1806100a6 0x15544ad4069893a))) (q (q (w 0x18403486230f82 0xc2c31f88e700a6 0x1644019402f805e 0x2bbc470402f805e) (w 0xce191883b10c6 0xd2c0c484d10c91 0x812029c143034a 0x157a030c0f301fa)) (q (w 0x1841008a790072 0x9ec411868f0d2e 0x1be003869880d3 0x1f624f83e314bd) (w 0x23601f801d01a1 0x2aa047c025035d 0xdf407140a587d2 0x2be2ea82768157))))))))) (q (q (q (q (q (q (q (q (w 0xada05cc57d03e9 0xeb40b640cf891e 0x3660d6817681a3 0xe42071c1070235) (w 0x9bc3dc40e7868a 0x3ae13887b881d3 0x1ee2081c2730f71 0x18c3dc406580ca)) (q (w 0x41e0f587b880c7 0x1ee208dc1ed0f71 0x7443dc411f839a 0x4e610387b8826f) (w 0x7e20a0c20b0f71 0x7ec094414583f6 0x48e0fd81228253 0xb2029c11700a5))) (q (q (w 0x11c4258402d81e6 0x143c114812881e7 0x56401b41298a2a 0x1b241d880a0829b) (w 0xb545108a81066e 0x29342fb84b507fe 0x4bc00b8294829f 0x18f444541518186)) (q (w 0x265c291820082af 0x1fb20b0c5a70202 0x524007416d8122 0x1cc0f981f7042a) (w 0x1dac0bd817506b6 0x654059841b0a6a 0x5fc09785db09f2 0xec3f985e90372)))) (q (q (q (w 0x1fd43f88793007a 0xbac23687ed0fb6 0x224c306864f0a82 0x15441b181510216) (w 0x215409f83ed1122 0x29a4260836706d2 0x161c06a80fb134e 0x1c6c331868b0cfe)) (q (w 0x1d4c41c874b0d86 0x1a9422e856f0ad6 0x1aec2b2820d0d06 0xc843a088430bee) (w 0x17bc39f8863098a 0x1dea01dc7a30ef2 0x23a01ec7890086 0x1fec20f81470086))) (q (q (w 0xf416f856d00e7 0x20e443187a30076 0x161c2f780d50e7e 0xf615d87da8077) (w 0xee01d87a3020a 0xaa2021c0430fd9 0x1bea047c4f9026e 0x7c44340d586b6)) (q (w 0xbbc2fe401f8042 0x3ee03189708043 0x222a085c4b50691 0x8242aa81ff015e) (w 0xbc00687da815f 0x4de1cd84f0801b 0x13ca09fc1b906a9 0xd741c141478892))))) (q (q (q (q (w 0x13bc1ee897a8293 0x11240de814706ba 0x9544448382828f 0x5be21e81b103de) (w 0x10f444482690291 0x5de12a8ae08293 0x2224467807d0705 0x2e41cb407d837a)) (q (w 0x4fc27c857d020e 0x47c28840b981d6 0xe0a08fc5d50ac6 0x185c0db413f8112) (w 0x5fe2f7874104f6 0xf520c1c3d112ed 0x3e4156418b8336 0xbbc2fd80d2831f))) (q (q (w 0x46608c8604832b 0x6ea0ccc47d1245 0x44a026c479009a 0x874306411384f6) (w 0xbbc49341a98e86 0x5f60be86a48357 0x1940b98143001d 0x26c252807500c6)) (q (w 0x295409e40758206 0x6be39c8200827b 0x3520dbc0e104c1 0x250c02840d58bb6) (w 0x2d407b812680a3 0x3de0cb81330262 0x68c04d813f0131 0x49e1f083828133)))) (q (q (q (w 0x266081809b0132 0xc942b58a6b116d 0x1cfc43184bd116a 0x1b2401982f88137) (w 0x103426f84790b46 0x19fc00f84c9081e 0x1cfc431874110e6 0x198c3998219018e)) (q (w 0xe7413d85ef0e96 0x146427d80688207 0x69a034c8c91496 0x208c34781b500c2) (w 0x31c3a0884310e6 0xe7413d87330432 0x19fc33180690b0e 0x1862f7874b0d86))) (q (q (w 0x3bc1f689bb0705 0x69c20688a50e9e 0x14243d187fb0bce 0x1a4030881d009a) (w 0x63c39984550206 0x1e0c09280c7073a 0x9ec26e85ed02b6 0x1d2c331867f0d86)) (q (w 0x199c2f7874110e6 0x1e0c00c8792809b 0x1363f68667009a 0x1861c184ab0495) (w 0xe0a034c1a30131 0x135c1f540998156 0x694196859c8157 0xa403740ed81da)))))) (q (q (q (q (q (w 0x1be3fc80298be6 0x3be1e08261001d 0xf040078aab1265 0x192c1d681888207) (w 0x4ce0d281170286 0x273409fc08f001d 0x3620adc3fb0bce 0x6943c5807100ca)) (q (w 0x192c068817280e3 0x3460d280d70286 0x2f206cc5e71399 0x191c03e40bd8ae2) (w 0x344007407d888a 0xe0c24980711256 0xbbc17986a480e3 0x16ac0c681d481a3))) (q (q (w 0x210c205840f0c1a 0x23cc06388a310e6 0x3520a1c0c710e6 0x4ac17340d581ba) (w 0x20ac2b2803681bb 0x12fc41c88630982 0x13e408d852c8257 0x5ce11f81e68237)) (q (w 0x2c2a0c4c19d1591 0x4820c7c4d9078a 0x4862ed835b0d3e 0x484094805d1285) (w 0x122202ec4f90bb6 0x5ec047802b0092 0x12623881aa8057 0x2a040a8809711a5)))) (q (q (q (w 0x12d41b4827b0202 0x25604a87f8812f 0x17bc39f81bf0edd 0xdbc077412180de) (w 0x129c568864b00a2 0x179c1d584f9023e 0x1ec074834a80a3 0x5d40b8832d094a)) (q (w 0x14432480dd00b2 0x1bc2f683fb0bce 0x1662ed84f9011e 0x1ee35282d9035d) (w 0x1a02015c02b073d 0x12bc42d813b0e72 0x17fc364831f05ba 0x236c00e842b0d86))) (q (q (w 0x198c14980b5017e 0xfe2047c06f04f6 0x1a3c27b86ed14a2 0x12e431540dd8396) (w 0x17a408d40ef8ade 0x1b0c047800a8237 0x94413400b8cc6 0x19fc010817c804b)) (q (w 0x3fc033411f8cc6 0x1aec41c83050256 0x36400740678bee 0x1244093826c8257) (w 0x6b44a88527065a 0xe32093c63d0bae 0x49c48d833b020e 0x41e075863d02ce))))) (q (q (q (q (w 0x10f4268822b02b5 0x2d427080dc824f 0x267c46d82030186 0x1d2c33187410bee) (w 0x9ec2f7874910ee 0x1c1a05ac06f016e 0x3763538a5506f2 0x1caa099c133001d)) (q (w 0x20ac23882170482 0x116c217833708ba 0x1d0442185f7097a 0x1d2443b873f10c6) (w 0x10c209dc06f0bde 0x4ca0b3c72d12c6 0x6dc09480ab01b2 0x2b427c85db1142))) (q (q (w 0xa040a4413387f6 0x39a0b8c4dd0c8e 0x45c02240b98172 0x1941d5800f0706) (w 0x6940a0834500c6 0x18e177808e808b 0x522032c27b1539 0xe0a047c6470372)) (q (w 0x128c24881db0116 0x8c419183510546 0x234152408b8bae 0x23613d831f1542) (w 0x262fb80091199 0x42205dc0ad0175 0x5c375812f0326 0xa4c0e5827f0002)))) (q (q (q (w 0x39e03780bf052e 0x42613e82ed0525 0x58c354896108e5 0x2fc0cd818b0212) (w 0x162c2c68092822f 0x1f6c08d87f2825f 0xb40f185168237 0x45c08488850992)) (q (w 0x19fc36180bf0336 0x1d2443b874b0cc6 0xb613d806f0bde 0x40c0ad83711395) (w 0xc4425381a50c96 0x26c3d1802d0f26 0x175c0c384f90fb6 0x179c2f7804d0e3e))) (q (q (w 0x1fec03785410b0e 0x2fc084807a805b 0x1e4c123805b00ae 0x22c08383610ed6) (w 0x199c13d89250f46 0x19fc36187fb009a 0x1bc2f7874b0cc6 0xb63fa802d0fee)) (q (w 0x1fec006c00d0fe1 0x92016c7ef005a 0x1cc0164025810a 0x8644cf402d80de) (w 0x17bc355806f110a 0x144015405780de 0x3b418881a502f6 0x175c25387a30836))))))) (q (q (q (q (q (q (w 0x1fb43c9892507f6 0x2cc06380bf0d86 0x1bc2f780570e96 0x1fec01687f50cce) (w 0x48a012c06f004a 0x9403785ed053e 0xb62a3806e8057 0x1f6c03780230049)) (q (w 0x91402640238056 0x9603785190fde 0x8a015c53b00dd 0xadc0214025804a) (w 0x1bc29f806f004a 0xadc3f640238046 0x8c00640258fde 0x8e02187ee801b))) (q (q (w 0x1b2006c00d0ff5 0x16428a83c10822 0x161c38f84f90bb6 0x61c0d283fb00de) (w 0x1ec00286ac8087 0x141c0e4873702d2 0x1b9c02185490a02 0x70417580d1041a)) (q (w 0x9ec442899f0066 0x1e8c20381870fb6 0x1fbc3fa804d0f26 0x1cfc2fb80c109ba) (w 0x210c0ac80210d86 0x17bc3a586630e82 0xe4100400580de 0x1b0c03d811f0e72)))) (q (q (q (w 0x198c4cf80d10042 0x16002800c8087 0xd2c17588d70169 0x18242f685870c92) (w 0x17bc3a0884309ba 0xf34038405180de 0x4c402887f700ea 0x8043b5803901d2)) (q (w 0xfc07e8189063a 0x1e8c03d81a5006a 0x1fbc3fa804d0f26 0x2dc33f86c30182) (w 0xcc3a5886300c6 0x1bc2f7873f0bee 0x30c06380b3001a 0x2242002c667000a))) (q (q (w 0x1ac35d819901e6 0x4ec0cb81c70306 0x1d0442185f7000a 0x1d2443b873f10c6) (w 0x16037800d0bde 0x2a8201fc0210299 0xdc37188d70d22 0x1aec0778067009e)) (q (w 0x1d2443b85f7066e 0x12d4415803f0186 0x210c39f886305aa 0x17bc3a586630e82) (w 0x28a4245403780de 0x12d44318839155e 0x1cac02480a0809f 0xcdc01f8037009e))))) (q (q (q (q (w 0x12d416a8a211056 0x17dc00280150242 0x1d04421874b0cc6 0x21dc39f88631072) (w 0x1bc00685ef0e92 0x132439c8a10800b 0x1bc2f7874b0cfe 0x2040b58184806f)) (q (w 0x384007811d01f6 0x4e4022404981ae 0x1241d5807500d2 0x11607581a50696) (w 0x20ac427813d11c1 0x1dac022831d10fe 0xac3fb8037033a 0x267c44282eb0382))) (q (q (w 0x194352820d080e 0x1fbc02687930f46 0x21042fb86630182 0x1b0c3a3827b0146) (w 0x1cfc4318063016e 0x199c03785ef0e96 0x80a022c00d000a 0x193c1bd80d108e2)) (q (w 0x25c01f80c30e2a 0x541b4882b066e 0x42c2b982d5096a 0x1d2c331867f0bee) (w 0x218c41c87411086 0x17bc3a488770e7e 0x198c0ac401580de 0x1263a088430e96)))) (q (q (q (w 0x3400280150089 0x10e0198042800b 0x12439f874b0bee 0x10a022c06f0bde) (w 0x12439f85f70992 0x1bc2f7874b0cfe 0x2002021c00d0cce 0x205c3d6880d0492)) (q (w 0xe9c2c1811b0fb6 0x117401f81550462 0x16242a78477132a 0x150404388930406) (w 0x1d2c33186ff05ea 0x1cfc43187411086 0x1362c3806f0bde 0x117403f812f0e01))) (q (q (w 0x1a9c52a837908b2 0x7a4376819f11c2 0x1b94334868d0d36 0xc00080170036) (w 0x58c35486a5041a 0x221401980450392 0x1b0c02485f704f6 0x218c3a088430cd6)) (q (w 0x1d2c33180210e7e 0x3a028c06f0bde 0x1fd43d180d900a6 0x9643c985ed0fde) (w 0x23842c784ab063a 0x182c1f68217131e 0x299434d81e9017a 0x44000840f081a)))))) (q (q (q (q (q (w 0x7c02882eb0d4a 0x18244cf8033008a 0x21cc36180490bee 0xc4c39f88630e82) (w 0x1d2c33180210e8e 0x1342c3806f0bde 0x10c002800d0cce 0x19cc34a80e68003)) (q (w 0x462a987230e4e 0x1d2c33180870ccd 0xeda00fc06f0bde 0x299410b8093076a) (w 0x67c12d80dd02fe 0x1b9434686af0dda 0xc00b801b0e62 0x1aa43528653041a))) (q (q (w 0xcc02281c902c6 0x17dc13d899f110a 0x19ac36180490e82 0x198c010873f10c6) (w 0x7c03785ef0e96 0x3402180010cce 0x49c3f94001800a 0xe3f787ed0f46)) (q (w 0x5e3f781710fd9 0x10f424d86c711ad 0x1fc400183fb0502 0x1fbc3fa87ed0f26) (w 0x1fdc00b87f08007 0x17bc3a088430006 0x2fc0378005001a 0x600080b3018e)))) (q (q (q (w 0x224c24385370021 0x12417a89d30406 0x198c3a088430cfe 0xe03785ef0e96) (w 0x1fc43f6808f0f25 0x3ac323834a8023 0x64418e87f1002f 0x11d4241803702f2)) (q (w 0xe740bf86a505d6 0x1243a3827b0146 0x8439f88630d86 0xc008874b0cc6) (w 0x1fdc03787ef0bde 0x5ba001c6670056 0x6e3f687a30c8e 0x7e037853b0001))) (q (q (w 0x7c3fb80110fdd 0x400180c7017e 0x199a000c005001a 0x1f6a001c06f0ede) (w 0x192c09f4011808e 0x1fd401d87930e3e 0x64423682eb00de 0x154409881b31126)) (q (w 0x1ec2618039006a 0x1fb411b83050402 0x299c0808033063e 0x20e43a5867f0d86) (w 0x210c2fb86bb0e7e 0x199c03785ef0e82 0xc05f80c3018e 0x5a00fc00d0002))))) (q (q (q (q (w 0x1fd43c986470172 0xe409881910fe2 0xc8c18e820105b2 0x299c08080b7063e) (w 0x1d2c33f86c30c12 0xc05f806f0bde 0x5e00887f08007 0x3400f87f70006)) (q (w 0xe0378001000a 0x2dc18f815102e5 0x299c080816114b2 0x19fc361874104f6) (w 0x1cfc41c874b0cc6 0x7e2fb806f0bde 0xac00f801700dd 0x1400680010006))) (q (q (w 0x199c064806e8003 0x32400840018002 0x3fc1b5400380de 0x12fc1fa83050842) (w 0x6c46e400586f2 0xa00fc40700de 0x1fbc037801f0a8e 0xc0c06840038002)) (q (w 0x47c0fe8180803f 0x151c00b402b8d86 0xac485401780de 0x31c02480cd084a) (w 0x17bc3a586630d86 0xc3f6801700de 0xe006800109ba 0x2e0058063003d)))) (q (q (q (w 0x1b0c212802b1109 0x198c13d818d016e 0x5e03785ef0e96 0x3da00fc54500dd) (w 0x50a015c23500be 0x1d0406384790092 0x11c410b802a806b 0x12f4217854708fa)) (q (w 0x4cc47e402b80ee 0x1bc3fb801f0fe6 0x1e4c3f785470f46 0x7e03787f10182) (w 0x109405b800b002d 0x1cfc431874b0d86 0xaa005c06f0bde 0x1cfc431874b0cfe))) (q (q (w 0x1bc2f7874910ee 0x15142a38034802f 0x1fc400b801f0fda 0x3403780030bde) (w 0x11c09140038002 0xb4000806f0bda 0x1b6c002401f8002 0x13c19b81670e56)) (q (w 0xb5451084b5002a 0x20e43a088430bee 0x1d2443b873f10c6 0xfc2a3806f0bde) (w 0x12d400580171056 0x218c00f87f105aa 0x1d0439f86631086 0x1bc00185ef0e96)))))))) (q (q (q (q (q (w 0x63bc8001001a 0x5dc0a340038f02 0x160de864708c6 0x409287750de1) (w 0x7439f88390d86 0x198c13d82930522 0x2e03785ef0e96 0x1bc1fd843711f9)) (q (w 0x3600081110006 0x2bc22086d101bd 0x2b427c863d0aaa 0x4a40548942802b) (w 0x3406a85db001e 0x2b427c80010882 0x1bc47e88dd0dde 0x18419b400d8006))) (q (q (w 0x238457e831d070a 0x1b0c421803310ee 0x1d0439f8749013a 0x6cc0bf810f0e96) (w 0x6543d185ef016e 0x1fc402581d908f2 0x151c065879300fa 0x1fec2fb80ad0a8a)) (q (w 0x237447e86ef002a 0xc00687ed0002 0x36000803d00de 0x82002c4490009) (w 0x3e0008125011a 0x561d581cf0705 0x101c037800d0045 0x7600687ee802f)))) (q (q (q (w 0xd8c1d380090929 0x1f6c2f4852b01ca 0x151c00688410642 0x210c3a586630a7e) (w 0x23f427c88390e82 0x28842b582d5096a 0x742f7873f10c6 0xc03780170ff6)) (q (w 0x11b400a805c8013 0x12541758701074e 0x44c007800b15fa 0x14fc2a3800d0fb6) (w 0x1d2c33186c3080e 0x218c16a8a2111fa 0x21dc25a83370e7e 0x68406d85f70e92))) (q (q (w 0xb043c980090f46 0x742f787411086 0xc2a280170ff6 0x14aa005c00100de) (w 0x2c2f4810d031e 0xc7400487a30342 0xb04415856b0f26 0x137400684b51442)) (q (w 0x1cfc43187411086 0x5c3fd801d0bde 0x1bc00088fd09f2 0xc03786ef0006) (w 0x1c5c00287a28013 0x1bc00b87fb11ba 0x243f8801d0006 0x1fc42a380110002))))) (q (w 0x603780030012 0x1cfc52480410fe1 0x24406785f70e82 0x1fbc3f685ef07de) (w 0xc29f8547004a 0x6006806f0002 0x38232 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,9076897086833690337467),(3,2040039),(9,12684861492),(12,4464548961734501834777),(13,1085491219683508254),(19,10330361345906179227665),(20,249),(23,16980385847),(24,426024),(60,15301247017),(65,8892321532763476041876),(74,983152),(76,8892371100950639321294),(79,1013428127953821748),(82,1085491214986363016),(83,117108525670452),(85,8449613206687674048671),(86,1085494519158989007),(87,9445872508951670333652),(88,968361341596360756),(93,76473450461726245939503317),(98,10330559509787341668357),(105,4612235524108890841148),(113,5132058767558347808823805551616052),(120,1253428),(122,77380144799411771899371665),(130,5838921759),(138,16443547700),(149,69823657405502941157277828),(150,139102583955577),(154,8117535783463230349364),(155,77379554490082916723892384),(162,819750800901324841),(165,4888650045273899197649841059971124),(167,520014602125248724931322913378735390908441),(169,1139543212379906212),(171,1139543212245614780),(178,1085494519158644788),(182,123709286195287),(212,14020088513051010760749),(217,68727597793372),(257,68727597662268),(272,1396146123605008409),(294,12685000756),(296,1499188),(360,1085491220020134033),(363,1121528813736173783),(379,2324564503104732889116),(381,12987070831176628543513),(394,208923115626621),(406,12819202207),(533,544988884917018649),(762,139100904914972),(788,15435964457),(826,93694038664124370534998037),(831,3547417),(865,3547447),(896,208915598770268),(900,277332120254906584634660798468),(925,210013231210558),(934,14094708639879320035353),(1040,79167588868105),(1052,3383639),(1057,3416445),(1063,1396149973036507155),(1070,1585320401255530525),(1073,3383679),(1081,3416405),(1083,3514721),(1104,121510330744989),(1134,16107118633),(1139,2039860),(1150,15436029993),(1151,1153024870445277344),(1178,14094897806459651350560),(1184,1720442134375030846),(1187,33853944789827131569438764),(1214,123709890928846),(1262,544953148775776264),(1267,1099008066954502340),(1312,10330568524683177787400),(1316,15385147574503101579341),(1323,14093857468346309992470),(1336,1108016365720846471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2628954 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0xd2a002c0010061 0x424d80130106 0x2ec07181528013 0x23f400085550bce) (w 0xd6c055812a8017 0x2c46e400d87f6 0x1fea005c0050ff6 0x2e3fc800b025a)) (q (w 0x2a006c0b10019 0x29c004400b8052 0x262004c0010c8e 0x1de2007c4d3099a) (w 0x1fba008c00101e2 0x43c987f1013e 0x561c589468027 0x3409a40178352))) (q (q (w 0x1e4c21588a10f46 0x3600087ef0026 0xbec42e80170e01 0x4e2fb89350902) (w 0x3e401382d10ed5 0x1fc400d843d12fa 0x23f4056800d0026 0x1d2c33f840709f6)) (q (w 0x1cfc43187411086 0x1fbc2f7874910ee 0x1fc2009c00b0fee 0x340cd81930036) (w 0x1fbc00988fd015a 0x142a384070fee 0x2244be400d8022 0x15441080a501ea)))) (q (q (q (w 0x57410140138c8e 0x4c52089dd02be 0x6c400780090f26 0x53c0b287f1065a) (w 0x4043fb87f50f46 0x1d04421874b0cfe 0x21dc39f88631072 0x14fc00585ef0e92)) (q (w 0x142a38001020a 0x263fc8011001a 0x1f6a005c00104a1 0x239c00082510012) (w 0x363f680098002 0x139c27584af0029 0x11e43fd400f926a 0x4c2fa81568027))) (q (q (w 0x4006846d08f6 0x103c2d586748027 0x25044a3838f1492 0x6cc17b800f0e76) (w 0x1fec2fb80d30352 0x1b0c2c384fb0032 0x1d0442188730e96 0x1d2443b873f10c6)) (q (w 0x4c008800d0bde 0x2bc47e400f8002 0x24002800f0c7a 0x1fe400288dd0fb6) (w 0x408a400f8052 0x56000824c8027 0x52a00bc00100f1 0x40b240198002))))) (q (q (q (w 0x29c447f81448003 0x3c3f8401b8a5a 0x7742638708801f 0x31452b884f03be) (w 0x3e419282210e9a 0x218c3a5867f0d86 0x1fea00ec5ef0e7e 0x1200fc00f005e)) (q (w 0xc5400d40218a7e 0x179c27c80090032 0xe0c09b89e68033 0xd2c00185930b2a) (w 0x642be8015042a 0x1e8c26881b1065a 0x13e400080ad0bce 0x3400e864711fa))) (q (q (w 0x210c00780130042 0x1400f85ef0e82 0x3c16b87f90022 0x240b687ee8003) (w 0x1fdc0078001012a 0x142a380018fb6 0x1431480008007 0x400387f88003)) (w 0x1400b800b0006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h32 h36 h44 h52 h58 h59 h63 h64 h92 h96 h100
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2628954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4117,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1010 u28 28),(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨Z331,(R u57 Z1251 57),Z2345,Z3445⟩,⟨Z522,Z1532,(R u52 Z2545 52),Z3722⟩,⟨Z751,(R u101 Z1895 101),Z2851,Z3932⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4146,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1104 85),(R (R Z2191 u44 44) u59 59),Z3207⟩,⟨(R u1 Z420 1),Z1358,Z2371,Z3517⟩,⟨Z558,(R u63 Z1569 63),Z2607,Z3795⟩,⟨Z804,(R u101 Z1939 101),(R Z2911 u116 116),Z3965⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1144 21),Z2253,Z3307⟩,⟨Z472,(R u92 Z1429 92),Z2395,Z3578⟩,⟨(R Z644 u5 5),(R u96 (R u92 Z1643 92) 96),(R u52 Z2658 52),Z3859⟩,⟨Z883,(R u101 Z1995 101),(R u121 Z2939 121),Z4026⟩⟩,⟨⟨(R Z164 u36 36),(R u96 Z1216 96),(R u101 Z2304 101),Z3338⟩,⟨Z503,(R u85 Z1481 85),Z2450,Z3663⟩,⟨Z692,(R (R Z1761 u97 97) u100 100),Z2796,Z3883⟩,⟨Z945,Z2047,(R u121 Z3027 121),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4124,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1026 92),(R (R Z2138 u44 44) u58 58),Z3158⟩,⟨Z335,(R u121 Z1277 121),Z2354,Z3456⟩,⟨Z538,(R u96 Z1538 96),(R u52 Z2557 52),Z3746⟩,⟨Z773,(R u37 Z1907 37),(R u52 Z2860 52),Z3938⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1109 85),Z2198,(R u63 Z3227 63)⟩,⟨(R u65 Z440 65),(R (R Z1366 u28 28) u59 59),Z2375,Z3524⟩,⟨Z567,(R Z1574 u32 32),Z2639,Z3818⟩,⟨(R u96 Z809 96),(R u37 Z1959 37),(R u57 Z2927 57),Z3972⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1159 85),Z2262,(R Z3311 u127 127)⟩,⟨Z476,(R u92 Z1434 92),Z2404,Z3602⟩,⟨Z650,(R u96 (R u92 Z1651 92) 96),(R u52 (R Z2670 u36 36) 52),Z3863⟩,⟨Z903,(R u101 Z1999 101),(R u121 Z2943 121),Z4032⟩⟩,⟨⟨(R Z192 u100 100),(R u96 Z1222 96),(R u101 Z2322 101),Z3388⟩,⟨Z508,Z1496,(R (R Z2460 u44 44) u64 64),Z3670⟩,⟨Z700,Z1785,(R Z2804 u117 117),Z3900⟩,⟨(R Z959 u17 17),Z2057,(R u121 Z3040 121),Z4062⟩⟩⟩,⟨⟨⟨⟨Z35,Z4130,Z35,Z35⟩,(R u85 Z1062 85),Z2158,(R (R Z3181 u58 58) u64 64)⟩,⟨(R Z352 u69 69),(R (R Z1310 u28 28) u58 58),Z2361,Z3491⟩,⟨Z547,(R u96 Z1542 96),(R Z2589 u116 116),Z3760⟩,⟨Z777,(R u37 Z1912 37),Z2888,Z3945⟩⟩,⟨⟨(R u65 Z71 65),Z1129,Z2217,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z455,(R u92 Z1375 92),Z2386,Z3563⟩,⟨(R (R Z590 u28 28) u44 44),(R u96 Z1585 96),(R Z2644 u116 116),Z3825⟩,⟨(R u96 Z813 96),(R u37 Z1970 37),(R u121 Z2931 121),Z3978⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1169 85),(R Z2273 u100 100),Z3322⟩,⟨Z481,(R u92 Z1440 92),Z2415,Z3613⟩,⟨Z660,Z1730,Z2768,Z3873⟩,⟨Z925,Z2019,(R u121 Z2975 121),Z4041⟩⟩,⟨⟨Z284,(R u96 Z1226 96),Z2332,Z3420⟩,⟨Z513,Z1517,Z2485,Z3703⟩,⟨Z718,Z1811,(R u63 Z2815 63),Z3915⟩,⟨Z979,(R u57 Z2070 57),(R u92 Z3091 92),(R (R Z4105 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4137,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1081 21),Z2167,Z3193⟩,⟨Z404,Z1319,Z2367,Z3500⟩,⟨Z554,Z1546,Z2594,Z3767⟩,⟨Z788,(R u101 Z1934 101),(R Z2907 u116 116),Z3952⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1140 21),Z2221,(R u96 Z3303 96)⟩,⟨Z465,(R u96 (R u92 Z1425 92) 96),(R u63 Z2390 63),Z3570⟩,⟨(R Z639 u5 5),(R Z1605 u127 127),(R u52 Z2651 52),Z3835⟩,⟨(R u96 Z819 96),(R u101 Z1985 101),(R u121 Z2935 121),(R (R Z4022 u36 36) u100 100)⟩⟩,⟨⟨Z149,Z1182,(R u37 Z2281 37),Z3328⟩,⟨Z495,(R u21 Z1461 21),(R Z2429 u127 127),Z3639⟩,⟨(R Z670 u69 69),Z1756,Z2792,Z3879⟩,⟨(R Z931 u81 81),Z2031,(R u121 Z2979 121),Z4048⟩⟩,⟨⟨Z291,Z1235,Z2341,Z3433⟩,⟨Z518,(R Z1524 u32 32),(R u121 Z2516 121),Z3713⟩,⟨Z722,(R u37 Z1879 37),(R Z2829 u53 53),(R (R Z3928 u36 36) u100 100)⟩,⟨(R Z983 u81 81),(R Z2086 u33 33),(R u57 Z3111 57),(R (R Z4111 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4120,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u92 Z1017 92),(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨Z332,(R u121 Z1268 121),Z2346,Z3446⟩,⟨Z528,Z1533,Z2551,Z3724⟩,⟨Z754,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2856 u117 117) u127 127),Z3933⟩⟩,⟨⟨⟨Z61,Z4150,Z61,Z61⟩,(R u85 Z1106 85),(R (R Z2193 u44 44) u59 59),Z3208⟩,⟨(R u1 Z421 1),(R (R Z1363 u28 28) u59 59),Z2372,Z3519⟩,⟨Z559,(R u63 Z1571 63),Z2610,Z3810⟩,⟨Z805,(R u101 Z1941 101),(R u57 Z2924 57),(R (R Z3969 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z104 1),Z1154,Z2255,(R u96 Z3308 96)⟩,⟨Z473,(R u96 (R u92 Z1431 92) 96),(R u63 Z2399 63),Z3579⟩,⟨Z645,(R u96 (R u92 Z1644 92) 96),(R u52 Z2660 52),Z3860⟩,⟨Z894,(R u101 Z1996 101),(R u121 Z2940 121),Z4027⟩⟩,⟨⟨Z173,(R u96 Z1217 96),(R u101 Z2310 101),Z3339⟩,⟨Z504,(R u85 Z1487 85),(R (R Z2456 u44 44) u64 64),Z3665⟩,⟨Z693,Z1765,Z2797,Z3886⟩,⟨Z953,Z2051,(R u121 Z3028 121),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4125,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1038 u116 116),(R (R Z2140 u44 44) u58 58),Z3178⟩,⟨Z343,(R Z1282 u81 81),Z2356,Z3467⟩,⟨Z539,(R u96 Z1539 96),Z2560,Z3752⟩,⟨Z774,(R u37 Z1908 37),Z2862,Z3940⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1110 85),Z2201,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u65 Z443 65),(R u92 Z1369 92),Z2382,Z3525⟩,⟨(R Z586 u28 28),(R u96 Z1580 96),(R Z2641 u116 116),Z3820⟩,⟨Z810,(R u37 Z1960 37),(R u57 Z2928 57),Z3973⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1166 85),Z2265,Z3317⟩,⟨Z478,(R u96 (R u92 Z1437 92) 96),Z2409,Z3608⟩,⟨Z651,(R u96 Z1656 96),Z2753,Z3864⟩,⟨(R Z906 u17 17),(R u101 Z2000 101),(R u121 Z2945 121),(R (R Z4038 u36 36) u100 100)⟩⟩,⟨⟨(R Z193 u100 100),(R u96 Z1223 96),Z2325,Z3399⟩,⟨Z509,Z1500,(R (R Z2461 u44 44) u64 64),Z3689⟩,⟨Z702,(R (R Z1788 u33 33) u36 36),Z2806,(R (R Z3906 u36 36) u100 100)⟩,⟨Z969,(R Z2060 u100 100),(R u121 Z3041 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4131,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1066 85),Z2164,(R Z3182 u64 64)⟩,⟨Z376,(R (R Z1311 u28 28) u58 58),Z2362,Z3495⟩,⟨Z548,Z1543,(R Z2590 u116 116),Z3762⟩,⟨Z778,(R u37 Z1913 37),Z2889,(R (R Z3949 u36 36) u100 100)⟩⟩,⟨⟨Z87,(R u21 Z1130 21),Z2218,(R u63 (R Z3237 u59 59) 63)⟩,⟨Z459,Z1393,Z2387,Z3564⟩,⟨(R (R Z591 u28 28) u44 44),(R u96 Z1587 96),(R Z2645 u116 116),Z3829⟩,⟨Z816,(R u37 Z1972 37),(R u121 Z2932 121),Z3979⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1170 85),(R Z2274 u100 100),Z3323⟩,⟨Z486,(R u92 Z1444 92),Z2417,Z3620⟩,⟨Z663,Z1732,(R Z2776 u53 53),Z3874⟩,⟨Z927,Z2020,(R u121 Z2976 121),Z4042⟩⟩,⟨⟨Z287,Z1227,Z2333,Z3422⟩,⟨Z515,Z1518,Z2486,Z3707⟩,⟨Z719,(R (R Z1813 u97 97) u100 100),(R u63 Z2823 63),Z3916⟩,⟨Z980,(R u57 Z2074 57),(R Z3099 u116 116),(R (R Z4106 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4138,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1083 21),Z2168,Z3202⟩,⟨Z405,(R u92 Z1325 92),Z2368,Z3501⟩,⟨Z555,Z1551,(R u52 Z2598 52),Z3769⟩,⟨Z790,(R u101 Z1936 101),(R Z2908 u116 116),Z3957⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1141 21),Z2222,Z3304⟩,⟨Z469,(R u96 (R u92 Z1426 92) 96),Z2391,Z3572⟩,⟨(R Z640 u5 5),(R u96 (R u92 Z1633 92) 96),(R u52 Z2652 52),Z3840⟩,⟨Z821,(R u101 Z1986 101),(R u121 Z2936 121),Z4023⟩⟩,⟨⟨Z152,(R Z1204 u32 32),(R u37 Z2287 37),Z3331⟩,⟨Z498,(R u21 Z1467 21),(R Z2434 u127 127),Z3645⟩,⟨Z671,Z1758,Z2793,Z3880⟩,⟨Z936,(R Z2034 u36 36),(R u121 Z2980 121),(R (R Z4053 u36 36) u100 100)⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1239 57),Z2342,Z3434⟩,⟨Z519,(R u96 Z1527 96),Z2541,Z3716⟩,⟨Z723,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2838,Z3929⟩,⟨Z989,(R u121 Z2093 121),(R u57 Z3112 57),(R (R Z4112 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4121,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u92 Z1020 92),(R u121 Z2109 121),(R u121 Z3150 121)⟩,⟨Z333,(R u121 Z1271 121),Z2348,Z3447⟩,⟨Z531,Z1536,(R u52 Z2553 52),Z3735⟩,⟨Z771,Z1905,(R (R Z2858 u117 117) u127 127),Z3936⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4151,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1107 85),(R (R Z2194 u44 44) u59 59),Z3209⟩,⟨Z429,(R (R Z1364 u28 28) u59 59),Z2373,Z3521⟩,⟨Z565,(R u63 Z1572 63),Z2613,Z3816⟩,⟨(R u96 Z806 96),Z1957,(R u57 Z2925 57),Z3970⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1156 85),Z2256,(R u96 Z3309 96)⟩,⟨Z474,(R u96 (R u92 Z1432 92) 96),(R u63 Z2401 63),Z3596⟩,⟨Z647,(R u96 (R u92 Z1645 92) 96),(R u52 Z2662 52),Z3861⟩,⟨Z897,(R u101 Z1997 101),(R u121 Z2941 121),Z4030⟩⟩,⟨⟨Z179,Z1218,(R u101 Z2316 101),Z3341⟩,⟨Z505,(R u85 Z1490 85),(R Z2457 u44 44),Z3666⟩,⟨Z694,Z1782,(R Z2802 u117 117),Z3896⟩,⟨Z954,Z2052,(R u121 Z3029 121),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2141 u44 44) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨Z346,Z1288,Z2358,Z3473⟩,⟨Z544,(R u96 Z1540 96),Z2586,Z3756⟩,⟨Z775,(R u37 Z1910 37),Z2863,Z3943⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1111 85),Z2205,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u65 Z446 65),(R u92 Z1372 92),Z2383,Z3540⟩,⟨(R (R Z588 u28 28) u44 44),(R u96 Z1582 96),(R Z2642 u116 116),Z3821⟩,⟨(R u96 Z811 96),(R u37 Z1961 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3974⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1167 85),Z2268,Z3318⟩,⟨Z479,(R u96 (R u92 Z1438 92) 96),Z2412,Z3611⟩,⟨Z654,Z1712,Z2764,Z3866⟩,⟨Z922,Z2009,(R u121 Z2973 121),Z4039⟩⟩,⟨⟨Z247,Z1224,Z2329,Z3408⟩,⟨Z511,Z1506,Z2482,Z3697⟩,⟨Z705,Z1808,(R u63 Z2811 63),Z3907⟩,⟨Z971,Z2064,Z3052,(R (R Z4103 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4133,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2165,(R Z3183 u58 58)⟩,⟨Z400,(R (R Z1312 u28 28) u58 58),Z2365,Z3496⟩,⟨Z550,Z1544,(R Z2591 u116 116),Z3763⟩,⟨Z782,(R u101 Z1932 101),Z2895,Z3950⟩⟩,⟨⟨Z88,(R u21 Z1131 21),Z2219,Z3301⟩,⟨Z462,(R u96 (R u92 Z1421 92) 96),(R u63 Z2388 63),Z3566⟩,⟨(R u92 Z597 92),Z1591,Z2646,Z3830⟩,⟨(R u96 Z817 96),(R u37 Z1973 37),(R u121 Z2933 121),Z4017⟩⟩,⟨⟨Z141,(R u85 Z1171 85),(R Z2275 u100 100),Z3325⟩,⟨Z491,(R u21 Z1449 21),Z2421,Z3632⟩,⟨(R Z665 u69 69),(R (R Z1735 u33 33) u36 36),Z2790,Z3875⟩,⟨Z929,Z2025,(R u121 Z2977 121),Z4043⟩⟩,⟨⟨Z288,(R u96 Z1228 96),Z2335,Z3427⟩,⟨Z516,Z1519,Z2487,Z3708⟩,⟨Z720,(R (R Z1814 u97 97) u100 100),(R u63 Z2824 63),Z3922⟩,⟨Z981,(R u57 Z2076 57),Z3105,(R (R Z4107 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4144,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1085 21),Z2169,Z3205⟩,⟨(R u1 Z408 1),Z1339,Z2369,Z3505⟩,⟨Z556,Z1553,(R u52 Z2600 52),Z3773⟩,⟨Z795,(R u101 Z1937 101),Z2909,Z3958⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1142 21),Z2250,(R u96 Z3305 96)⟩,⟨Z470,(R u96 (R u92 Z1427 92) 96),(R u63 Z2392 63),Z3574⟩,⟨(R Z642 u5 5),(R u96 Z1635 96),(R u52 Z2654 52),Z3854⟩,⟨(R u96 Z822 96),(R u101 Z1987 101),(R u121 Z2937 121),Z4024⟩⟩,⟨⟨Z155,(R u96 Z1213 96),(R u37 Z2296 37),Z3333⟩,⟨Z500,Z1470,Z2435,Z3651⟩,⟨Z683,(R (R Z1759 u97 97) u100 100),Z2794,Z3881⟩,⟨Z941,Z2045,(R u121 Z2981 121),Z4054⟩⟩,⟨⟨(R Z297 u69 69),(R u57 Z1242 57),Z2343,Z3437⟩,⟨Z520,(R u96 Z1529 96),(R u52 Z2542 52),Z3718⟩,⟨Z727,(R u101 Z1889 101),Z2839,Z3930⟩,⟨Z992,(R u121 Z2096 121),(R u63 (R u57 Z3117 57) 63),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4122,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u92 Z1023 92),Z2117,(R (R Z3155 u117 117) u127 127)⟩,⟨Z334,(R u121 Z1274 121),Z2349,Z3449⟩,⟨Z532,(R u96 Z1537 96),(R u52 Z2554 52),Z3737⟩,⟨Z772,(R u37 Z1906 37),Z2859,Z3937⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4152,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1108 85),(R (R Z2195 u44 44) u59 59),Z3210⟩,⟨(R u65 Z434 65),(R (R Z1365 u28 28) u59 59),Z2374,Z3522⟩,⟨Z566,(R u63 Z1573 63),Z2636,Z3817⟩,⟨Z807,Z1958,(R u57 Z2926 57),Z3971⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1158 85),Z2261,(R u96 Z3310 96)⟩,⟨Z475,(R u96 (R u92 Z1433 92) 96),(R u63 Z2402 63),Z3598⟩,⟨Z648,(R u96 Z1646 96),(R u52 Z2665 52),Z3862⟩,⟨Z898,(R u101 Z1998 101),(R u121 Z2942 121),Z4031⟩⟩,⟨⟨(R Z191 u100 100),Z1221,(R u101 Z2317 101),Z3359⟩,⟨Z506,(R u85 Z1493 85),(R (R Z2458 u44 44) u64 64),Z3668⟩,⟨Z697,Z1783,(R Z2803 u117 117),Z3897⟩,⟨Z956,Z2053,(R u121 Z3039 121),Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4129,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1060 85),(R (R Z2143 u44 44) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨(R Z349 u69 69),Z1294,Z2359,Z3488⟩,⟨Z545,(R u96 Z1541 96),(R Z2588 u116 116),Z3758⟩,⟨Z776,(R u37 Z1911 37),(R Z2883 u64 64),Z3944⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1112 85),Z2211,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u65 Z449 65),(R u92 Z1373 92),(R u63 Z2385 63),Z3545⟩,⟨(R (R Z589 u28 28) u44 44),(R u96 Z1584 96),(R Z2643 u116 116),Z3823⟩,⟨Z812,(R u37 Z1969 37),(R u121 Z2930 121),Z3977⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1168 85),(R Z2271 u100 100),Z3321⟩,⟨Z480,(R u96 (R u92 Z1439 92) 96),Z2413,Z3612⟩,⟨Z657,Z1729,Z2767,Z3868⟩,⟨Z924,Z2011,(R u121 Z2974 121),Z4040⟩⟩,⟨⟨Z261,(R u96 Z1225 96),Z2330,Z3412⟩,⟨Z512,Z1507,Z2484,Z3701⟩,⟨Z706,Z1810,(R u63 Z2814 63),Z3914⟩,⟨Z972,(R u57 Z2067 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z4104 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4134,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,Z2166,(R (R Z3184 u58 58) u64 64)⟩,⟨Z403,(R (R Z1314 u28 28) u58 58),Z2366,Z3498⟩,⟨Z551,Z1545,(R Z2593 u116 116),Z3765⟩,⟨Z784,(R u101 Z1933 101),(R Z2906 u116 116),Z3951⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1133 21),Z2220,Z3302⟩,⟨Z463,(R u92 Z1422 92),Z2389,Z3569⟩,⟨Z618,Z1596,(R u52 Z2649 52),Z3833⟩,⟨Z818,(R u37 Z1974 37),(R u121 Z2934 121),Z4018⟩⟩,⟨⟨Z146,Z1180,(R u37 Z2278 37),Z3327⟩,⟨Z492,(R u21 Z1452 21),Z2426,Z3635⟩,⟨(R Z669 u69 69),Z1755,Z2791,Z3876⟩,⟨(R Z930 u81 81),Z2026,(R u121 Z2978 121),Z4046⟩⟩,⟨⟨Z290,Z1231,Z2339,Z3432⟩,⟨Z517,(R Z1521 u32 32),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3710⟩,⟨Z721,(R u37 Z1875 37),(R u63 Z2826 63),Z3923⟩,⟨Z982,(R u57 Z2080 57),(R u63 (R u57 Z3106 57) 63),(R (R Z4110 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4145,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1103 85),Z2170,Z3206⟩,⟨(R u1 Z415 1),Z1341,Z2370,Z3509⟩,⟨Z557,(R u63 Z1566 63),(R u52 Z2604 52),Z3774⟩,⟨(R Z801 u32 32),(R u101 Z1938 101),(R Z2910 u116 116),Z3963⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1143 21),Z2252,(R u96 Z3306 96)⟩,⟨Z471,(R u92 Z1428 92),(R u63 Z2394 63),Z3575⟩,⟨(R Z643 u5 5),(R u96 (R u92 Z1637 92) 96),(R u52 Z2656 52),Z3858⟩,⟨(R u96 Z823 96),(R u101 Z1988 101),(R u121 Z2938 121),Z4025⟩⟩,⟨⟨Z158,Z1215,Z2299,Z3337⟩,⟨Z502,(R u85 Z1475 85),Z2439,Z3661⟩,⟨Z684,(R (R Z1760 u97 97) u100 100),Z2795,Z3882⟩,⟨Z944,Z2046,(R u121 Z2982 121),Z4055⟩⟩,⟨⟨(R Z326 u5 5),(R u57 Z1245 57),Z2344,Z3439⟩,⟨Z521,(R u96 Z1530 96),(R u52 Z2544 52),Z3719⟩,⟨Z746,(R u101 Z1891 101),Z2842,Z3931⟩,⟨(R u52 Z1005 52),(R u121 Z2100 121),(R u63 (R u57 Z3118 57) 63),Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
