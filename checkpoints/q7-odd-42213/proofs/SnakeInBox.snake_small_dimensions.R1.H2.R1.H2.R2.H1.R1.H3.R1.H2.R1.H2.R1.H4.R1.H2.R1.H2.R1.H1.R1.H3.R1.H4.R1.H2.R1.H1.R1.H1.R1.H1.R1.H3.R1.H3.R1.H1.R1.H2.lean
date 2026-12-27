import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2680474 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 123710025195735) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 118207768879239) (lf 1859763) (lf 118207768879239) (lf 118207768879239)) (node (lf 1053944579064430754) (lf 105563317338136) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 105015911309471) (lf 2031683) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 11074183301) (lf 1612349146718330950) (lf 11074183301) (lf 11074183301)) (node (lf 120407194837147) (lf 1153060608667254972) (lf 120407194837147) (lf 120407194837147)) (node (lf 62126769446953) (lf 123155772080156) (lf 62126769446953) (lf 62126769446953)) (node (lf 127008023044231) (lf 15302656096) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 84122371432581) (lf 132506789388457) (lf 84122371432581) (lf 84122371432581)) (node (lf 1351843) (lf 3424553) (lf 1351843) (lf 1351843)) (node (lf 103366241173668) (lf 14362632278) (lf 103366241173668) (lf 103366241173668)) (node (lf 62128917192777) (lf 2064632) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 14161207443) (lf 7584210991) (lf 14161207443) (lf 14161207443)) (node (lf 127005875364007) (lf 3359103) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548349) (lf 2064564) (lf 1548349) (lf 1548349)) (lf 794711))) (node (node (node (lf 1597573) (lf 122609976598687) (lf 1597573) (lf 1597573)) (node (lf 118209782145171) (lf 17181909224) (lf 118209782145171) (lf 118209782145171)) (node (lf 12684992677) (lf 123155503644696) (lf 12684992677) (lf 12684992677)) (node (lf 11806208975238779502624) (lf 14362001480) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 11208302727) (lf 1071984270166999206) (lf 11208302727) (lf 11208302727)) (node (lf 990895282651824268) (lf 141304224751857) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 132504104607919) (lf 10940039198) (lf 132504104607919) (lf 132504104607919)) (node (lf 12175328519692063703106) (lf 16644833376) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 86321394720901) (lf 1958123) (lf 86321394720901) (lf 86321394720901)) (node (lf 1351717) (lf 3375425) (lf 1351717) (lf 1351717)) (node (lf 103366241058964) (lf 2031779) (lf 103366241058964) (lf 103366241058964)) (lf 132506252353741)) (node (node (lf 99516339658901) (lf 1080995317913600174) (lf 99516339658901) (lf 99516339658901)) (node (lf 8486322024707295297670) (lf 85771570872336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 139100906021045) (lf 16644489270) (lf 139100906021045) (lf 139100906021045)) (lf 794697))) (node (node (node (lf 1335443) (lf 123709958095056) (lf 1335443) (lf 1335443)) (node (lf 118209782145159) (lf 16846119099) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819243183) (lf 131951596797976) (lf 12819243183) (lf 12819243183)) (node (lf 140750441906352) (lf 1925192) (lf 140750441906352) (lf 140750441906352))) (node (node (lf 11208417415) (lf 62129454243913) (lf 11208417415) (lf 11208417415)) (node (lf 35736342749201) (lf 141304224555201) (lf 35736342749201) (lf 35736342749201)) (node (lf 132503030833321) (lf 123155906297886) (lf 132503030833321) (lf 132503030833321)) (node (lf 1794243) (lf 131956831289446) (lf 1794243) (lf 1794243))) (node (node (lf 96217938927759) (lf 139104396091597) (lf 96217938927759) (lf 96217938927759)) (node (lf 125906229436549) (lf 3244363) (lf 125906229436549) (lf 125906229436549)) (node (lf 104465887019174) (lf 123156577386536) (lf 104465887019174) (lf 104465887019174)) (lf 14698602707)) (node (node (lf 1237015) (lf 141303419363565) (lf 1237015) (lf 1237015)) (node (lf 792726454291169416) (lf 9664266256) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 139100905971885) (lf 123158187999296) (lf 139100905971885) (lf 139100905971885)) (lf 139103322218715))) (node (node (node (lf 9463472261) (lf 1062977070778040516) (lf 9463472261) (lf 9463472261)) (node (lf 10268885128) (lf 139104127525053) (lf 10268885128) (lf 10268885128)) (node (lf 1450033) (lf 10940022812) (lf 1450033) (lf 1450033)) (node (lf 125907840311429) (lf 123159664394326) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 40134926016521) (lf 132506789404901) (lf 40134926016521) (lf 40134926016521)) (node (lf 53330676293661) (lf 3252619) (lf 53330676293661) (lf 53330676293661)) (node (lf 8855234388183685070992) (lf 16912728094) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14966972615) (lf 2031851) (lf 14966972615) (lf 14966972615))) (node (node (lf 936845489248256140) (lf 9298240007368015970476) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 100617059377319) (lf 3457393) (lf 100617059377319) (lf 100617059377319)) (node (lf 1414164371881811994) (lf 16912810024) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 122060220809414)) (node (node (lf 118207768879251) (lf 2056419) (lf 118207768879251) (lf 118207768879251)) (node (lf 10994736881380318609442) (lf 16912613392) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 4362592287) (lf 1597512) (lf 4362592287) (lf 4362592287)) (lf 139103322218653)))) (node (node (node (node (lf 1106053) (lf 123710025162959) (lf 1106053) (lf 1106053)) (node (lf 118209782161559) (lf 1728691) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879686309) (lf 13087473688) (lf 11879686309) (lf 11879686309)) (node (lf 105015642808479) (lf 2031811) (lf 105015642808479) (lf 105015642808479))) (node (node (lf 13221666949) (lf 1612349146718330918) (lf 13221666949) (lf 13221666949)) (node (lf 1286173) (lf 25636487230) (lf 1286173) (lf 1286173)) (node (lf 62126769446929) (lf 126454307012636) (lf 62126769446929) (lf 62126769446929)) (node (lf 963883583311200390) (lf 126458870415456) (lf 963883583311200390) (lf 963883583311200390))) (node (node (lf 92919001325701) (lf 136904835899561) (lf 92919001325701) (lf 92919001325701)) (node (lf 1368227) (lf 3244331) (lf 1368227) (lf 1368227)) (node (lf 103366241173652) (lf 15033172003) (lf 103366241173652) (lf 103366241173652)) (lf 62127843385361)) (node (node (lf 99516071190675) (lf 132507192058063) (lf 99516071190675) (lf 99516071190675)) (node (lf 127005875298439) (lf 3383707) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738222026781) (lf 12214403126) (lf 35738222026781) (lf 35738222026781)) (lf 712777))) (node (node (node (lf 1204359) (lf 1008928926708908190) (lf 1204359) (lf 1204359)) (node (lf 100615985488007) (lf 2097401) (lf 100615985488007) (lf 100615985488007)) (node (lf 11611185293) (lf 15302066200) (lf 11611185293) (lf 11611185293)) (node (lf 1441187619047702560) (lf 15033172040) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 13355786375) (lf 1044962122311188646) (lf 13355786375) (lf 13355786375)) (node (lf 87421577519247) (lf 141304224751841) (lf 87421577519247) (lf 87421577519247)) (node (lf 132503030849681) (lf 13087522846) (lf 132503030849681) (lf 132503030849681)) (node (lf 1679555) (lf 16913268832) (lf 1679555) (lf 1679555))) (node (node (lf 95118293082253) (lf 62129722466349) (lf 95118293082253) (lf 95118293082253)) (node (lf 99517145063557) (lf 3408193) (lf 99517145063557) (lf 99517145063557)) (node (lf 170428463505446) (lf 2064419) (lf 170428463505446) (lf 170428463505446)) (lf 123709085556881)) (node (node (lf 99516071190661) (lf 1974385) (lf 99516071190661) (lf 99516071190661)) (node (lf 10920940892388331929636) (lf 86871082516496) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 106115557138605) (lf 16912924726) (lf 106115557138605) (lf 106115557138605)) (lf 794649))) (node (node (node (lf 1597587) (lf 140752589668560) (lf 1597587) (lf 1597587)) (node (lf 6715326495144419672198) (lf 139105067180221) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226791) (lf 16644243480) (lf 12819226791) (lf 12819226791)) (node (lf 1614019) (lf 16107044936) (lf 1614019) (lf 1614019))) (node (node (lf 13355901063) (lf 62129454243881) (lf 13355901063) (lf 13355901063)) (node (lf 53330676293663) (lf 141303956250849) (lf 53330676293663) (lf 53330676293663)) (node (lf 132504104607917) (lf 126454441230366) (lf 132504104607917) (lf 132504104607917)) (node (lf 1053962173398220994) (lf 16644882534) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 82209907429036952849055752) (lf 139104396091565) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8412490009117514285188) (lf 3359079) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 104465887019158) (lf 126455112319016) (lf 104465887019158) (lf 104465887019158)) (lf 14430134419)) (node (node (lf 30238650327059) (lf 9445818464107210014928) (lf 30238650327059) (lf 30238650327059)) (node (lf 1044931881915957412) (lf 117657408552976) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 139100905971869) (lf 16644571200) (lf 139100905971869) (lf 139100905971869)) (lf 123709890977949))) (node (node (node (lf 10000343173) (lf 1062977070778040484) (lf 10000343173) (lf 10000343173)) (node (lf 10268868744) (lf 1153060609606910172) (lf 10268868744) (lf 10268868744)) (node (lf 62125695688745) (lf 100066027552796) (lf 62125695688745) (lf 62125695688745)) (node (lf 112163408068740) (lf 15772336214) (lf 112163408068740) (lf 112163408068740))) (node (node (lf 84122371432583) (lf 136904835916005) (lf 84122371432583) (lf 84122371432583)) (node (lf 35736342700049) (lf 3383707) (lf 35736342700049) (lf 35736342700049)) (node (lf 12282405043) (lf 1474723) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 2064619) (lf 1712209) (lf 1712209))) (node (node (lf 936845489248256136) (lf 1957999) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 96218610196615) (lf 3482023) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819341499) (lf 1474632) (lf 12819341499) (lf 12819341499)) (lf 122060220809366)) (node (node (lf 100615985504407) (lf 2056403) (lf 100615985504407) (lf 100615985504407)) (node (lf 1433773) (lf 85772107743256) (lf 1433773) (lf 1433773)) (node (lf 4228341815) (lf 14362894422) (lf 4228341815) (lf 4228341815)) (lf 1826911)))) (node (node (node (node (lf 1204357) (lf 123710025162911) (lf 1204357) (lf 1204357)) (node (lf 100615985488019) (lf 137454121795762) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685025453) (lf 10201137176) (lf 12685025453) (lf 12685025453)) (node (lf 864796144299262110) (lf 2064451) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 13221798021) (lf 128108608413863) (lf 13221798021) (lf 13221798021)) (node (lf 846763051944411276) (lf 25636356158) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106114751783081) (lf 131951865233436) (lf 106114751783081) (lf 106114751783081)) (node (lf 1035941177349128326) (lf 15772418144) (lf 1035941177349128326) (lf 1035941177349128326))) (node (node (lf 92919001391241) (lf 136905372803241) (lf 92919001391241) (lf 92919001391241)) (node (lf 1466531) (lf 3359031) (lf 1466531) (lf 1466531)) (node (lf 99517749035156) (lf 15033720928) (lf 99517749035156) (lf 99517749035156)) (lf 132506252353743)) (node (node (lf 99516339626131) (lf 132507192058031) (lf 99516339626131) (lf 99516339626131)) (node (lf 6715398561535624495238) (lf 3441023) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115557187765) (lf 123157516910646) (lf 106115557187765) (lf 106115557187765)) (lf 712729))) (node (node (node (lf 1335431) (lf 1843297) (lf 1335431) (lf 1335431)) (node (lf 118208171532423) (lf 2040040) (lf 118208171532423) (lf 118208171532423)) (node (lf 15906349229) (lf 126454038577176) (lf 15906349229) (lf 15906349229)) (node (lf 1441187619047604256) (lf 1867848) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 10134610055) (lf 1071983720075411622) (lf 10134610055) (lf 10134610055)) (node (lf 35736342749213) (lf 141304224751809) (lf 35736342749213) (lf 35736342749213)) (node (lf 106114751766697) (lf 10603790366) (lf 106114751766697) (lf 106114751766697)) (node (lf 1695939) (lf 2031844) (lf 1695939) (lf 1695939))) (node (node (lf 112710479126669) (lf 139104396091621) (lf 112710479126669) (lf 112710479126669)) (node (lf 125906229469349) (lf 3440961) (lf 125906229469349) (lf 125906229469349)) (node (lf 170428463505430) (lf 2064547) (lf 170428463505430) (lf 170428463505430)) (lf 132506252353681)) (node (node (lf 99516339626117) (lf 13577312605488242360368) (lf 99516339626117) (lf 99516339626117)) (node (lf 10920940892388331929608) (lf 10939924496) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 139101174472885) (lf 12885491776) (lf 139101174472885) (lf 139101174472885)) (lf 598041))) (node (node (node (lf 873787397950718084) (lf 140752589652176) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1253401) (lf 141304224653501) (lf 1253401) (lf 1253401)) (node (lf 16040452263) (lf 16912678936) (lf 16040452263) (lf 16040452263)) (node (lf 1630403) (lf 2031688) (lf 1630403) (lf 1630403))) (node (node (lf 13356032135) (lf 57731273269289) (lf 13356032135) (lf 13356032135)) (node (lf 35736342732825) (lf 141303956119745) (lf 35736342732825) (lf 35736342732825)) (node (lf 132504104607913) (lf 131951999451166) (lf 132504104607913) (lf 132504104607913)) (node (lf 14027432133) (lf 16913317990) (lf 14027432133) (lf 14027432133))) (node (node (lf 792713258540826760) (lf 139104127590605) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1368103) (lf 3424615) (lf 1368103) (lf 1368103)) (node (lf 100617260679318) (lf 131952670539816) (lf 100617260679318) (lf 100617260679318)) (lf 981902380672499858)) (node (node (lf 30238650327047) (lf 8892402629997261095088) (lf 30238650327047) (lf 30238650327047)) (node (lf 1044928033423917192) (lf 123154966773776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1564735) (lf 16913006656) (lf 1564735) (lf 1564735)) (lf 139103322218701))) (node (node (node (lf 11074084997) (lf 1044961022799544484) (lf 11074084997) (lf 11074084997)) (node (lf 32437673631771) (lf 1153060609606910140) (lf 32437673631771) (lf 32437673631771)) (node (lf 62125695672361) (lf 13087506460) (lf 62125695672361) (lf 62125695672361)) (node (lf 56630687899719) (lf 16644751446) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 92918464454791) (lf 128108608659625) (lf 92918464454791) (lf 92918464454791)) (node (lf 53330676293657) (lf 3457297) (lf 53330676293657) (lf 53330676293657)) (node (lf 12550840499) (lf 589859) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434569) (lf 16644964464) (lf 62127843434569) (lf 62127843434569))) (node (node (lf 10134659219) (lf 7584211047) (lf 10134659219) (lf 10134659219)) (node (lf 127005338443943) (lf 3449251) (lf 127005338443943) (lf 127005338443943)) (node (lf 16845873339) (lf 15033860192) (lf 16845873339) (lf 16845873339)) (lf 118211594469526)) (node (node (lf 118208171548823) (lf 2056371) (lf 118208171548823) (lf 118208171548823)) (node (lf 1532077) (lf 86871619387416) (lf 1532077) (lf 1532077)) (node (lf 106115691405495) (lf 15033172035) (lf 106115691405495) (lf 106115691405495)) (lf 6376087583)))) (node (node (node (node (lf 1335429) (lf 122610245099679) (lf 1335429) (lf 1335429)) (node (lf 118208171532435) (lf 17181909224) (lf 118208171532435) (lf 118208171532435)) (node (lf 15906250925) (lf 117657945423896) (lf 15906250925) (lf 15906250925)) (node (lf 1581121) (lf 2064579) (lf 1581121) (lf 1581121))) (node (node (lf 10134560903) (lf 1071984270166999238) (lf 10134560903) (lf 10134560903)) (node (lf 990878240020267148) (lf 210014103650366) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 132503030849705) (lf 16644276252) (lf 132503030849705) (lf 132503030849705)) (node (lf 5436416009) (lf 131956428636256) (lf 5436416009) (lf 5436416009))) (node (node (lf 1155085) (lf 1941739) (lf 1155085) (lf 1155085)) (node (lf 1859747) (lf 3391803) (lf 1859747) (lf 1859747)) (node (lf 846776247694688404) (lf 2031651) (lf 846776247694688404) (lf 846776247694688404)) (lf 123709085573265)) (node (node (lf 86321931657349) (lf 132507191861423) (lf 86321931657349) (lf 86321931657349)) (node (lf 8486285992611741450374) (lf 83572547584016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 103916399665309) (lf 131953610063926) (lf 103916399665309) (lf 103916399665309)) (lf 5839069209))) (node (node (node (lf 1597575) (lf 141302345490641) (lf 1597575) (lf 1597575)) (node (lf 118209782210711) (lf 16980598971) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702695) (lf 15771828248) (lf 11879702695) (lf 11879702695)) (node (lf 140750441922748) (lf 15435874376) (lf 140750441922748) (lf 140750441922748))) (node (node (lf 11208351879) (lf 1908841) (lf 11208351879) (lf 11208351879)) (node (lf 35736342749209) (lf 141304224686305) (lf 35736342749209) (lf 35736342749209)) (node (lf 97318390276241) (lf 117658348077086) (lf 97318390276241) (lf 97318390276241)) (node (lf 1794255) (lf 2064612) (lf 1794255) (lf 1794255))) (node (node (lf 87420906365063) (lf 132507057823917) (lf 87420906365063) (lf 87420906365063)) (node (lf 125906229502117) (lf 3473729) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015642742935) (lf 11274879016) (lf 105015642742935) (lf 105015642742935)) (lf 1080978823360118928)) (node (node (lf 702645114753925252) (lf 13577312604388730732592) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 128104447402121) (lf 13087408144) (lf 128104447402121) (lf 128104447402121)) (node (lf 103915996946589) (lf 117660629778496) (lf 103915996946589) (lf 103915996946589)) (lf 6510157849))) (node (node (node (lf 1089541) (lf 15504023779) (lf 1089541) (lf 1089541)) (node (lf 10268885140) (lf 141304224522429) (lf 10268885140) (lf 10268885140)) (node (lf 16040583343) (lf 86871887822876) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 2064456) (lf 1728707) (lf 1728707))) (node (node (lf 1122313) (lf 62129453998121) (lf 1122313) (lf 1122313)) (node (lf 35736342732817) (lf 3227907) (lf 35736342732817) (lf 35736342732817)) (node (lf 8855301943827497320616) (lf 16644292638) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15906480325) (lf 2031723) (lf 15906480325) (lf 15906480325))) (node (node (lf 936828446616682632) (lf 8855504637150434525356) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 56628540153895) (lf 3375473) (lf 56628540153895) (lf 56628540153895)) (node (lf 104465886920854) (lf 16644374568) (lf 104465886920854) (lf 104465886920854)) (lf 1761367)) (node (node (lf 100615582834835) (lf 9445818463007429755056) (lf 100615582834835) (lf 100615582834835)) (node (lf 1044931881915941000) (lf 16644177936) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 4362592311) (lf 589891) (lf 4362592311) (lf 4362592311)) (lf 123709890863261))) (node (node (node (lf 11074117765) (lf 1062975421309026468) (lf 11074117765) (lf 11074117765)) (node (lf 87421711769747) (lf 1153060609606779068) (lf 87421711769747) (lf 87421711769747)) (node (lf 35737416572945) (lf 10469572636) (lf 35737416572945) (lf 35737416572945)) (node (lf 127008023109831) (lf 16913186902) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 92919001325703) (lf 136905372803301) (lf 92919001325703) (lf 92919001325703)) (node (lf 53330676293649) (lf 3375401) (lf 53330676293649) (lf 53330676293649)) (node (lf 12148170899) (lf 1335368) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 16913399920) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 14161191059) (lf 7584211023) (lf 14161191059) (lf 14161191059)) (node (lf 100616656707719) (lf 3416479) (lf 100616656707719) (lf 100616656707719)) (node (lf 16845889723) (lf 2031796) (lf 16845889723) (lf 16845889723)) (lf 122060220711062)) (node (node (lf 100615582834823) (lf 1859795) (lf 100615582834823) (lf 100615582834823)) (node (lf 1532067) (lf 10939990040) (lf 1532067) (lf 1532067)) (node (lf 106115691372719) (lf 15033983072) (lf 106115691372719) (lf 106115691372719)) (lf 6376054815)))))
set_option maxRecDepth 65536 in
private def p2680474 : Prog := (q (q (q (q (q (q (q (q (w 0xb121e1c13b02a5 0x97415142c585c6 0xf1e17182e0878b 0xaee15d82e1054d) (w 0xf2615682ab06e1 0xf241d582b506e9 0x62415d82c886eb 0xa960bb82a48313)) (q (w 0x642096c12d0201 0xb8c16b4135826a 0xf2612682a08577 0x4021e5c13f0285) (w 0x40c08043cd851e 0xd241c18014879f 0xf460b981428707 0xb4a1e9c20503bd))) (q (q (w 0xa0c0aa42d385c6 0xaee15d82e08507 0xb86194832b0029 0xe5a171c13b07a1) (w 0x7a41ad432b83d2 0xd8e0f4836286b7 0x52a1e8c1e90609 0x7a41a743d582ee)) (q (w 0xa46148828487af 0x402059c0b305f9 0xb7416043d982e2 0xf660b483d88583) (w 0x4021edc13b0289 0x5140a181810212 0xf2a1eec13b0786 0xadc00043cb80ca)))) (q (q (q (w 0x74414840018572 0xade09d81408523 0xb0c07c42b9819e 0x6a616881a881f3) (w 0x402161c1650201 0xb620b3c16f02ce 0x840a142d185b6 0x426084814285b3)) (q (w 0xb0a1efc0490151 0x6dc10d42c382d6 0x40c0a043e1843a 0xf8e083829d04fa) (w 0xb9215dc2bb04d9 0x3f409b43e585ba 0x6121f3c111030a 0xa2a07dc0fb01fa))) (q (q (w 0xb6415b43e9856a 0x2241c142d98276 0x4f406981408113 0xd40aa40fd81fa) (w 0x85c11440338066 0xfb6014809887d7 0x1ac04d801d0289 0xf961f282d487df)) (q (w 0xfc60e282030425 0xfce04c801b012d 0x5221fac23b0519 0x740a443f780d2) (w 0x93414e43f98036 0xf3e08883ce87f7 0x6440a18149027a 0xa06140814087fb))))) (q (q (q (q (w 0x6121ffc0e302a9 0x3440a2418582b6 0x100e08a81508803 0x4ec1e1811302a9) (w 0x62612e81888227 0x6161e181130309 0x622084c1090289 0xa120c4c1ff02f2)) (q (w 0x40c09b440582ba 0x44c1ee8184826f 0x1521eec13b0286 0xe52203c029005e) (w 0xc40a841e783ce 0xf961f282a68813 0xa7216ac2dd05a9 0x50c1fe827d048e))) (q (q (w 0x34a13ec16d031e 0x7e060801f0216 0x68a085c1950349 0x65c0ea41a3832a) (w 0x66e0c9819a834b 0x3a2072c0c301c9 0x30c07340e98186 0x756124826881cf)) (q (w 0x962124c24704ad 0x3040694247848e 0x95e06083ce81a7 0x3f20b8c17107c5) (w 0xb1c0ac40fd81fe 0xb6c15e40ff85be 0x6b60d6801482b3 0x520cbc1970029)))) (q (q (q (w 0x65400a41938326 0x6ae0d58014832b 0x520d8c1b10029 0xe1c00a425986f2) (w 0xaf61bd801484d3 0x52163c3030029 0xbbc00a42db86fe 0x5618e801485bb)) (q (w 0x6ca009c0130365 0x3c0d940098012 0x6ce19f8258801f 0xaf212cc34d04d1) (w 0xbfc16342698682 0xb1e1a282da857b 0x5216dc2ed05b9 0x4c1c140158632))) (q (q (w 0xb761dc8009001e 0xb7e03f80770705 0x4f4010c0210281 0x5c4088810101fa) (w 0x3f613e8191031e 0xa8414f81070799 0x3f60b680fc820f 0x34a13dc27b03b9)) (q (w 0x12c02a41038206 0x8240ef427d809e 0x22604880888413 0x50a14fc08f03b9) (w 0x940c942a18276 0x3c13442ed8182 0xbbe1cd80130012 0xa72181c2c50299)))))) (q (q (q (q (q (w 0xb640694319851e 0x94c14e40d3856e 0x34a129c10107b2 0x34e1e1818501f6) (w 0x3ee09981290201 0x4a606280c10281 0xb22095c12b00b1 0x840a141338606)) (q (w 0x6160e981968043 0xa2a026c04d0151 0x6402c42ad855a 0xaac145401980b6) (w 0xa6e126829a80b3 0x26a181c083012d 0xaa4145431d8082 0x20c14181dc867f))) (q (q (w 0x76c0dc810a8507 0x26a085c1d303ba 0x86a0dcc097004e 0x86a0e9c24f019e) (w 0x43c02a4341842e 0x45c201437980a2 0x4ec20483c2822f 0x5be0b782b886f7)) (q (w 0x2440ef820501a5 0xdda1bfc13b0066 0x5dc0a6437783d2 0xe1602c8384829b) (w 0xe041c2837706f9 0x84e0e3821286ef 0x632099c1330315 0x93410d418b823e)))) (q (q (q (w 0xe060cd821c86fb 0x9b218cc24d0631 0xa1a091c1230386 0x9b2122c2b3048a) (w 0x7440ed43858242 0xa40158282870f 0xe5c0f1839e8507 0x76c0d081848737)) (q (w 0x4f40a0418583be 0x49409641db819a 0x2ce05e80b2825b 0x2400780130579) (w 0x7a419e430f861e 0x3841f5433d8686 0xd1e02c83468687 0x9260fa82490539))) (q (q (w 0xcf214ec3e50445 0x6dc0cd433d868e 0xcf619e834a836f 0x66a0edc16503b5) (w 0x72413b4025804a 0x2c08541c984a2 0x42e1f4837e8017 0xa1a128c1ed0601)) (q (w 0x9de154823f847e 0xc720cec19d0441 0x18c04b422180d6 0xac0ef428780f2) (w 0xaec15342a9804e 0x72c0e38008854f 0x619e80008577 0xe5207cc33d01f1))))) (q (q (q (q (w 0x90c146430183d2 0x2400782c6863b 0x100219ec3a50026 0x354116434780d6) (w 0xc601883ec8697 0xe421bfc0830131 0x1641dd439183d2 0x3e21c8c391074a)) (q (w 0xe441dc426184c2 0x5b415881908723 0xee6071822a874b 0x5f40bf80c30201) (w 0x54e1c8815302aa 0x3e608e811b01f1 0x46e10b82390431 0x59a080c3910201))) (q (q (w 0xe44161411d8722 0x95e1c8825682cf 0xf72161c39107b1 0xe4400443bb8722) (w 0x3f61c880fc8013 0x3a083c391020d 0xe44009400f8722 0x94e1c882528027)) (q (w 0x4b207dc39101f5 0xe4415d412d8722 0x5b409480fc8577 0xe4612e838481fb) (w 0x41c0ed828f0491 0x4d40928171025a 0x512092c16d074a 0xada096c0c50182)))) (q (q (q (w 0x6040804135819a 0x1b415e41db8306 0x402124c2fb00ca 0xac4092417d82fa) (w 0x5f60bf817c824b 0xb1a092c1290249 0x25a0bfc0850116 0x2141c1428f80f6)) (q (w 0x16412c43cd8116 0xf6603f8077079f 0x4ec08481530775 0xc03f806e82a7) (w 0x994114406f80ba 0xf601e827c87bb 0xe5213ec17307ed 0x6dc10d43e383c6))) (q (q (w 0x75c1cd43e5843a 0xfac02c838a87d7 0xfae1f181e103c6 0x87410d8023036d) (w 0xf6097803c836f 0x4a097c1e30609 0x6521f6c1f303ee 0x43c07443f78066)) (q (w 0xff603b815481d3 0xb72201c1e306d9 0x41a204c1f103ea 0x1740aa41078222) (w 0x2400781b28817 0xc6407d440d8026 0x99e133827281f7 0xd02139c0b50641))))))) (q (q (q (q (q (q (w 0x19c1ef43218472 0xd1e09d834680cf 0xeea0e4c2af0391 0x5b409243bb825a) (w 0xa7612e829c824b 0xf7e11b82350761 0x7860f081e30715 0x564167440f80b2)) (q (w 0x103c1f1405380a6 0x2e405e82fa82b3 0x66e0da819a881f 0x6d617d824905c5) (w 0x31606280c302a9 0x15a171c0e10201 0x2ae05080ab0576 0x41e0c781070321))) (q (q (w 0x2aa0c8c1110201 0x92c13040ab8092 0x3e40df826f04da 0x13c02b40f98352) (w 0x15e13c83fa809f 0xf7c1c98233071d 0xd3c11883528353 0x5420dfc1a906aa)) (q (w 0x4a419d424b81c6 0x974169819c8253 0xeac15983be833b 0x89c01a80e484c3) (w 0x7b41ca40358452 0xbaa136c31301cb 0xb8a137c0bb015e 0xaee10b822d0186)))) (q (q (q (w 0xb4e02c81590739 0xb8e158828b06bd 0x4e420482030425 0x3ec0c781070222) (w 0x3f40b6812902e2 0xac414582e3074a 0xa2c092835e81f7 0x76207dc0fb0562)) (q (w 0x8aa07ec195032e 0xd12083c0c3018e 0x340d9805903d2 0xd241a68011000e) (w 0x4961268320801b 0xf82094c255043d 0xf4a063c0c70182 0x82c07e413980fa))) (q (q (w 0x340d681b1041a 0x5b41e7833c82db 0x340d581ad0362 0x340cb8195053e) (w 0x764102833c82db 0x77404a809303de 0x6540d8816d081a 0x340cb81ab035a)) (q (w 0xf3c16e40938706 0x6540ee807d0416 0x6ac049830f032e 0x3f400681b1035a) (w 0x4540ea4093801a 0xbba08ac22b044e 0x6ac0d6809303c6 0x5b60d9800d0362))))) (q (q (q (q (w 0x9a20c7c1e70739 0xe1a0cbc07700fe 0xacc11f41ab840e 0x62e058818a8363) (w 0x6ce14582ab06c1 0x8cc0bb80d70539 0x23404380fc83ab 0x4841534087830a)) (q (w 0x3f616a8222811b 0x6ce1ad81b306b9 0x3f615180fd05c9 0xf120ecc1b306bd) (w 0x4140c841e7878e 0x96c1a5410582b6 0x646090838501da 0x7be10b80cf07c9))) (q (q (w 0xf0a0adc15b0541 0x17e02f815b00c2 0x57c150805d0785 0x85c02f828502ba) (w 0x7bc080405f8276 0x17c008800501c2 0x1409d840a800b 0x86c086814680c3)) (q (w 0x45c080410d819e 0x141148061021a 0x4ec10b801100be 0x3440db8400800b) (w 0x4040d284048023 0x6dc12781af028e 0xc068821b0346 0x91c0b4810080bf)))) (q (q (q (w 0x6dc0cc810d028e 0x34402f821d0436 0xd0c06180e3032a 0x4ec10b8229044e) (w 0x6dc086405f800a 0x18609d8217019e 0x85c07180330455 0xa241c140c38276)) (q (w 0x64c08a821904e2 0x85c0618195035a 0x85c008805f000a 0xee2008c00d0276) (w 0x98c123405f8342 0x51c10d800902d2 0x64c01182ed0332 0x3440494023842e))) (q (q (w 0x4041488023043a 0x89c08380e100c2 0x17c002813b0456 0x91a011c2170022) (w 0xa1407083dd0526 0x2414881d10202 0x86c0db8199028e 0x1840ca80d1043a)) (q (w 0x85c02f80050276 0x160088023033e 0x1c06080c70701 0x4a2002c217000a) (w 0x1e06880090332 0xfda008c23b04d9 0x4409d834707fa 0x46002800d044a)))))) (q (q (q (q (q (w 0x59c011c1170575 0x4ec150810902ca 0xae202fc011001a 0xffa030c17d02ce) (w 0x45c030409380fe 0x8b4006813b0496 0x306008821701c6 0x341e1811300c1)) (q (w 0x59c0b5802280c3 0x1740b6802102ca 0x4ec02f80c100c2 0x5b2008c011001a) (w 0x18c09d83470126 0x8ec1a382df0776 0x8ec1368011000a 0x20c0cb4005800a))) (q (q (w 0x8609681528023 0x3e2011c2310339 0x43c01a405d846e 0x5b201ac2750452) (w 0x28404f80098012 0x7e40b980a880bf 0x24e0be815080c3 0x27e14582ab072d)) (q (w 0x344066819b0069 0x8e408d8321042e 0x2860e6812a806b 0x2a60e382030421) (w 0xe5a060c0590765 0x90c1d740c383da 0xe6a063c359051a 0x58409940cf8102)))) (q (q (q (w 0x26c17c83f90162 0x96419c806b0442 0x78c1cf828700fa 0xa2c1068375072e) (w 0xfba038c0cf00e2 0x33e0d983d90276 0x33c1b5817700e1 0x6cc145820d06ea)) (q (w 0xb04168819080e3 0x75416682cf076a 0x62c0e1827f046e 0xbe40ee839703f6) (w 0x5dc01d802b0552 0xc412c403b806e 0xeec0aa806300d6 0x1c414582b50276))) (q (q (w 0xec19c40cf8366 0xe5c0f1839f0272 0xfcc03182590056 0x33c1b58099012e) (w 0xdd406380710366 0xae145820d04c2 0xae01580c30629 0xf04015832b0755)) (q (w 0xe240f483988077 0x30e0b381d880e3 0x31e10b823903a5 0x55a067c17b01fd) (w 0x762068c029004e 0x5641cc40e184a6 0xe2c0f1839881c7 0x3fe01583aa81f3))))) (q (q (q (q (w 0xaa069c0d303b1 0x7b41c9410780b2 0x4560f48392821b 0x45e1c581ed0611) (w 0x3fa08dc08102d9 0x8ec1d04129855a 0x46c0c2412b851a 0x4ac02c80fe8237)) (q (w 0x46c03c81848257 0x4ae0f4812a8237 0x822096c1e90719 0x4ac1c6413380fa) (w 0x3c004412b87ea 0x7dc1f681f30013 0x29c02481ce801f 0xd4202fc00300be))) (q (q (w 0x1a40ec40a787ae 0x4e61e181d880d3 0x76209fc13f03b1 0x5040ec414785b2) (w 0x5160a281d88283 0x7620a1c14303b1 0x5240ec415382d6 0x1b603681d88293)) (q (w 0x762032c06503b1 0x1ac0ec406380c6 0x32e06581d880d7 0x76209dc13b03b1) (w 0x5a40ec413d827a 0x33606681d882b3 0x7620adc17303b1 0x4740ec415f856e)))) (q (q (q (w 0x5961ed81d8823b 0x7620b3c3f903b1 0x4240ec416982e2 0x5ae16181d88213) (w 0x7620b8c3bb03b1 0xfbc0ec41138226 0x5ee20081d882e7 0x7620bec28103b1)) (q (w 0x42c0ec418586f6 0x5be0b781d88217 0x7620c8c22103b1 0x840ec4193868e) (w 0x65612481d88043 0x7620cbc3cb03b1 0x9f40ec4135826a 0x66e0da81d88333))) (q (q (w 0x762003c00703b1 0xd40ec4005800a 0x18603081d8806b 0x39a063c0c703b1) (w 0x2640aa803101de 0xfc4204821481df 0x68602c839e833b 0x3f606b817701f9)) (q (w 0x1c603881a10739 0x68614b826702d5 0xd5c1ac8059014d 0x68e0f382d6814f) (w 0x29a0d2c0fb05a5 0x83c02d4135826a 0x5540ef802f0052 0x6c4145809107ce)))))))) (q (q (q (q (q (q (q (w 0x29a019c13b0066 0x4a41d440f781ee 0x33606680a68253 0x1c409480fb0075) (w 0x18c09f814481f7 0xec1568300827f 0x20c08940fb81f6 0x1e40408382835b)) (q (w 0x6be156803a8103 0x9740bb81a30709 0x6d618e80a68367 0x6e404d801d02d9) (w 0xfa41f180fa839f 0x29a07dc0fb03c2 0x1e4005403f807e 0x3d4053400b8256))) (q (q (w 0xcc4057830880f3 0x9cc18440b38166 0x2b417040f5881e 0x7460358063002a) (w 0xb8405b804105d5 0x10417440b7862e 0x2dc05680b1002a 0x25c0dc809b00ee)) (q (w 0x1bc0188154802b 0x5609d801503a2 0x1ec09d802902a9 0x5403d8099002a) (w 0x1ac031816c8063 0x5600a8031051e 0x5600a8069012d 0x1dc09d817302d9)))) (q (q (q (w 0x29200ac01500fe 0xc602481670156 0xbd2027c029009d 0xc22037c2e7017a) (w 0x101a03dc0bb017e 0x12c163815f04ae 0x6040368065023a 0x840aa811303b6)) (q (w 0x25e09d83450272 0xf4203810302bd 0x65408e816f0096 0x55408981db00da) (w 0x2f400681390042 0x2cc051813b012e 0xf600a807b00de 0x47400e837902a1))) (q (q (w 0x50c0a2804903b6 0x65415e801d8212 0x25e051813b001a 0xd140bf806d0039) (w 0x22c0428097017a 0x2cc03d806f007a 0x17a00ec0150276 0x2840e381cb001e)) (q (w 0x14403680490032 0x214045810f02da 0x3e09d818302a2 0x4740b6806d0061) (w 0x3c00680850116 0xbfc0578328801f 0x2440f2832e8033 0x2bc018c19705c2))))) (q (q (q (q (w 0xf600a8019023a 0x244024c12f060d 0x28c01e8143032a 0x3c00c811d0276) (w 0xc4a00cc015003a 0xc201ec337015e 0x7400780af028e 0xc40ad802a8063)) (q (w 0x5400e800f007a 0x28c0cd802a8063 0x6fc12e808c8057 0xc340dd81cd0622) (w 0x44402d4051814e 0x6418381ff00a2 0x2440168027030a 0xf4095802b0006))) (q (q (w 0x3c01882fd02f2 0xc2a001c015003a 0xf40188003063a 0xe00e8015001e) (w 0x65415e817b0615 0x2c417e808b010a 0x28c00a813b05ce 0x78c178400f8006)) (q (w 0x2ec137808f05e6 0xbca001c003001e 0xb6c06f810b03ca 0x76c036806502de) (w 0x4e401080c502aa 0x4ec05d826f05ee 0x122007c003003a 0x37c0ed816f0216)))) (q (q (q (w 0x2c40aa819505fa 0xc4c17381390042 0x5409d800f001a 0x3e001801d0146) (w 0xacc02d823f0205 0xafc0754019839a 0xc44119812103ce 0x57c05380c90032)) (q (w 0x474014802f01be 0x5d4036819501aa 0x8418681550226 0x34189812b0272) (w 0x7405180150276 0xe1200cc00f0006 0xcbc011825d05ae 0x6fc1968333066a))) (q (q (w 0x7c0dd81db0066 0x4dc02a805b0096 0xa401780df014e 0x1b4095818702da) (w 0x8e08e815f00ca 0x39c069801f009d 0x7341598245047e 0x44c08e815f0046)) (q (w 0x4e401080c502aa 0x740c3813b0256 0x64057800f0006 0x76c0b783ac801f) (w 0x3c19b83490272 0xe0018019015e 0x3e19380b50625 0xc007810701e9)))))) (q (q (q (q (q (w 0x7ac1e84003802a 0x5609d8092801f 0x68200cc00d0235 0x4c4053401d8532) (w 0x8612180a6803f 0x29a011c241014d 0x49c0534027847a 0xae02280a68053)) (q (w 0x29a016c043014d 0x364053402f8196 0xce06d80a68063 0x29a01ec0dd014d) (w 0x3cc053404381be 0x12607880a6808b 0x7e00f80290201 0xcda004c0130011))) (q (q (w 0x1241e681190312 0x4e02180d102ae 0xdc2015c02b0131 0x8bc146404b8252) (w 0xafc076404f8752 0x35c0d981e7034e 0xd92028c12102ee 0xe2c1d3805106fe)) (q (w 0xeac19f804b0746 0x38c1d4812b009e 0x6d41d0404f8756 0x522027c04f0752) (w 0xb22017c06b005e 0x13c08b405183ce 0xe9c19f83aa809f 0x4ac1d1804b03aa)))) (q (q (q (w 0x154141836480ab 0x7ec08b803f0752 0xf5202ac04f0552 0x35c07682bf058a) (w 0x8d408f830306ca 0x10400d802d05ea 0x4ac00583a302da 0xdc025838b0752)) (q (w 0x3e408b8055009e 0x3dc0748078806f 0x1fc03b816c8083 0x13e06681648097) (w 0x5202ac13f02d9 0x560a980c30062 0x16e0fa81f10011 0x8641be81c90049))) (q (q (w 0xa6c0ae8279003e 0x8c126800d0792 0x7402b837c803f 0x760068023019a) (w 0x9612680050069 0xd603b806302e1 0x122014c02901ed 0x50202bc14f020a)) (q (w 0x5f40db405f827a 0x196041813880c7 0xc12035c1c10721 0xe3a036c30d0462) (w 0x3041d1406f83d2 0x1ee18083a880ef 0x5aa03fc00d0201 0x340704083801a))))) (q (q (q (q (w 0x21e0068086810b 0xfda045c00d0209 0x3402b408d801a 0x36006801480af) (w 0x200ac2af003d 0x632000c07500e6 0x6941b9401f80a2 0x1ce0d7836c80a3)) (q (w 0xed2004c2010011 0x9c1a0407580ee 0x23e0cf813280ef 0x68a004c0090031) (w 0xc8c035c06b02ee 0x6a418f83250636 0x24e0ac83188123 0x34204bc25d01f9))) (q (q (w 0x10c02280790116 0x5b40168040808b 0x20c02f807e8083 0x3dc03c81690066) (w 0xf4041405f807e 0x104016802f00f2 0xb609f805f02da 0x1e2017c233012d)) (q (w 0xa404140338066 0xdf4020817d007e 0x33409f8023024a 0xec13b81148053) (w 0x18c0a4403d8602 0x18e0bb81e680bf 0x1ba03cc069039d 0x4840c682c900c6)))) (q (q (q (w 0xf40958177036a 0x1e40cc40638602 0x4ac0da800b0122 0x2e401e826b0602) (w 0x334010805e8017 0xc14207815b00d6 0x1c4005830d00da 0xc04095803b07d6)) (q (w 0x1ca005c063007a 0xd8c005830103d2 0x994012400b83d6 0xec157809300fe) (w 0x71400e4021818e 0xc24157801500b6 0xca00ac00b0052 0x17c0208083007e))) (q (q (w 0xef200ec0cd027e 0x5601d81b5002a 0xabc19f81cd0339 0xafc162814a804b) (w 0xbdc08f803901da 0xdc1ca8235004a 0x1c419f80d702ee 0x5401d800b07d6)) (q (w 0xec07d833f06e6 0xe9c02c83bc802b 0x5601d800b002a 0x1d2012c00b006d) (w 0x9400a800b0042 0xb414a805e8043 0x9e0668077004e 0x1a4033804d0011))))))) (q (q (q (q (q (w 0x4ac1de40098152 0x5600a80210762 0x43401281b101ca 0x6c41b44015802a) (w 0x54005836506ce 0x644040802a802b 0x79c16b812305ee 0x6d400e8395045e)) (q (w 0xc4c1d9801504ba 0xdcc0bb802700b2 0xec0d280590626 0x6d4136401d804a) (w 0x7600e8021812a 0x52013c09f0729 0xdca014c01d005e 0x694060802900b2))) (q (q (w 0xf02014c0250076 0x6ac003402b81fe 0x1f4102808f010e 0x2c40294007842e) (w 0x48401c81c30316 0xb400482f6805b 0x7e40ad8061008e 0x33a004c12b00d2)) (q (w 0x40a6402d813a 0x7f400c805d002e 0xf1c16282a503f6 0x63416782d10592) (w 0x60908177015a 0x8dc0de825f0709 0x40b1802c802f 0xb2c16782d1002e)))) (q (q (q (w 0x2419380ad031a 0xe541898007066e 0x4ac1bb803b076e 0x4840bb80250052) (w 0x4ac072801d002a 0x14401540018052 0x2c014812b0002 0x3ec1b94001804a)) (q (w 0x260138024800f 0x400481e300e1 0xda402c836a8003 0x6000800b06ca) (w 0x152004c0230089 0x2e00080cd0326 0x33418983bd0012 0x840da8001026a))) (q (q (w 0x340da83728013 0x15a006c001026a 0x44c0a880890036 0x4ec1e080830062) (w 0x40278135019a 0x22c0244015836a 0x2c01f80430026 0x4d40b080cd0326)) (q (w 0x141d980030012 0x2600a839d0002 0x241898015031d 0x212004c00d036a) (w 0xd40d6808d04f6 0x75c09d81930022 0x2e15780930002 0xc0328175003d))))) (q (q (w 0xe00481210002 0xef41e0800b04d9 0x9b2004c07b030e 0x400283b30006) (w 0x6b407740038012 0x4ec004c1930096 0x3a005c001000a 0x4ec01b828d0012)) (q (w 0x41c0018001000a 0x61f580710006 0x2c1284003800e 0xc1b7836d051a) (w 0x3ec00084030002 0xe01b812d0003 0xc08380010759 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2680474 : (runProg 5 (evenMask 217) (s2680474,get4 s2680474 0) p2680474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h42 h44 h58 h59 h63 h64 h80 h92 h100 h106 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u58 (R u57 (R u42 Z2949 42) 57) 58)
  have u62 := (R u58 (R u57 (R u42 Z2952 42) 57) 58)
  have u50 := (R u58 (R u57 (R u42 Z2954 42) 57) 58)
  have u26 := (R u58 (R u57 (R u42 Z2956 42) 57) 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2680474 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2409,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z547,(R u121 Z2943 121),Z547,Z547⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3925,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1591,(R Z4097 u60 60),Z1591,Z1591⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z2615 u49 49) u59 59),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z648,(R Z3210 u122 122),Z648,Z648⟩,⟨Z1200,Z3952,Z1200,Z1200⟩,⟨Z1811,(R Z4133 u50 50),Z1811,Z1811⟩⟩,⟨⟨Z178,Z2686,Z178,Z178⟩,⟨(R u85 (R u65 Z862 65) 85),Z3510,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1336 u92 92) u122 122),Z3998,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2028,(R (R Z4165 u60 60) u62 62),Z2028,Z2028⟩⟩,⟨⟨(R u65 Z447 65),(R u63 Z2815 63),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z980,Z3880,Z980,Z980⟩,⟨Z1500,(R (R Z4048 u26 26) u62 62),Z1500,Z1500⟩,(R u44 (R u42 Z2224 42) 44)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2426,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z554,(R (R (R Z3100 u92 92) u122 122) u123 123),Z554,Z554⟩,⟨(R u85 Z1107 85),Z3931,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R Z1627 u28 28),(R Z4104 u100 100),(R Z1627 u28 28),(R Z1627 u28 28)⟩⟩,⟨⟨(R u65 Z117 65),(R Z2642 u123 123),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z723 u80 80),Z3301,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1217,Z3962,Z1217,Z1217⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z4138 u60 60),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z284,(R u101 (R u85 Z2742 85) 101),Z284,Z284⟩,⟨Z883,Z3614,Z883,Z883⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z4012 u60 60),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,Z2051⟩,⟨⟨Z497,(R Z2856 u127 127),Z497,Z497⟩,⟨Z988,Z3896,Z988,Z988⟩,⟨Z1533,(R Z4062 u60 60),Z1533,Z1533⟩,(R u44 (R u42 Z2234 42) 44)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2483 u80 80) u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z558,(R u121 Z3150 121),Z558,Z558⟩,⟨(R u85 Z1157 85),Z3936,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R (R Z1658 u80 80) u92 92),(R Z4109 u100 100),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩⟩,⟨⟨(R u65 Z128 65),Z2653,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z785,Z3306,Z785,Z785⟩,⟨Z1221,Z3972,Z1221,Z1221⟩,⟨(R u101 Z1898 101),Z4150,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨Z334,Z2793,Z334,Z334⟩,⟨Z929,Z3665,Z929,Z929⟩,⟨(R (R Z1389 u92 92) u123 123),Z4025,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,(R u121 Z2102 121)⟩,⟨⟨Z512,Z2887,Z512,Z512⟩,⟨(R Z1036 u92 92),(R Z3906 u100 100),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1544,Z4070,Z1544,Z1544⟩,Z2358⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2588 u122 122),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z3204,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1182,Z3942,Z1182,Z1182⟩,⟨Z1757,Z4124,Z1757,Z1757⟩⟩,⟨⟨Z160,Z2674,Z160,Z160⟩,⟨Z793,Z3322,Z793,Z793⟩,⟨Z1231,(R Z3979 u62 62),Z1231,Z1231⟩,⟨(R u101 Z1995 101),(R Z4157 u60 60),(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R Z403 u80 80),Z2803,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z967,Z3829,Z967,Z967⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z4032 u62 62),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,(R (R Z2217 u108 108) u123 123)⟩,⟨⟨Z542,(R u121 Z2939 121),Z542,Z542⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z3916 u62 62),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u63 Z1563 63),(R Z4080 u100 100),(R u63 Z1563 63),(R u63 Z1563 63)⟩,Z2371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2413,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z548,(R u121 Z2944 121),Z548,Z548⟩,⟨(R u85 Z1103 85),Z3927,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1596,(R Z4098 u60 60),Z1596,Z1596⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z2616 u49 49) u59 59),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z671,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z671,Z671⟩,⟨Z1202,Z3954,Z1202,Z1202⟩,⟨(R Z1813 u100 100),Z4134,(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩,⟨⟨Z181,Z2688,Z181,Z181⟩,⟨(R u85 (R u65 Z868 65) 85),Z3521,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1337 u92 92) u122 122),Z3999,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,Z2030⟩,⟨⟨Z488,Z2838,Z488,Z488⟩,⟨Z982,Z3881,Z982,Z982⟩,⟨Z1503,(R Z4053 u100 100),Z1503,Z1503⟩,(R u44 (R u42 Z2225 42) 44)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z2432 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z555,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z555,Z555⟩,⟨(R u85 Z1108 85),(R Z3932 u50 50),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z4105 u100 100),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z118 65),(R Z2644 u123 123),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z761,Z3302,Z761,Z761⟩,⟨Z1218,Z3968,Z1218,Z1218⟩,⟨(R u101 Z1890 101),(R Z4139 u62 62),(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨Z287,Z2769,Z287,Z287⟩,⟨Z923,Z3615,Z923,Z923⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z4013 u62 62),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,Z2052⟩,⟨⟨Z499,Z2859,Z499,Z499⟩,⟨(R Z1011 u28 28),Z3897,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1537,(R Z4063 u62 62),Z1537,Z1537⟩,(R u44 (R u42 Z2236 42) 44)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2486 u80 80) u108 108),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z559,Z3193,Z559,Z559⟩,⟨(R u85 Z1166 85),(R Z3937 u60 60),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4110 u100 100),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u65 Z129 65),Z2654,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z787,Z3307,Z787,Z787⟩,⟨Z1223,Z3974,Z1223,Z1223⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z4151 u60 60),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨Z379,Z2794,Z379,Z379⟩,⟨Z932,Z3784,Z932,Z932⟩,⟨(R (R Z1390 u92 92) u123 123),Z4027,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,(R u121 Z2106 121)⟩,⟨⟨Z524,Z2906,Z524,Z524⟩,⟨(R Z1037 u92 92),Z3908,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1545,(R Z4076 u60 60),Z1545,Z1545⟩,Z2359⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2589 u122 122),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z3205 u122 122),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1189,Z3945,Z1189,Z1189⟩,⟨(R (R Z1760 u100 100) u106 106),Z4128,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩⟩,⟨⟨Z172,Z2675,Z172,Z172⟩,⟨Z794,Z3341,Z794,Z794⟩,⟨(R u121 Z1265 121),(R Z3984 u26 26),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2011,(R Z4159 u62 62),Z2011,Z2011⟩⟩,⟨⟨(R Z404 u80 80),Z2806,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z968,Z3830,Z968,Z968⟩,⟨(R u85 Z1475 85),(R (R Z4038 u26 26) u100 100),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R (R Z2219 u108 108) u123 123)⟩,⟨⟨Z544,(R u121 Z2940 121),Z544,Z544⟩,⟨(R u85 Z1060 85),Z3918,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u63 Z1566 63),Z4084,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2415,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z550,(R (R (R u121 Z2945 121) u122 122) u123 123),Z550,Z550⟩,⟨(R u85 Z1104 85),(R Z3928 u100 100),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R Z1603 u127 127),(R Z4099 u62 62),(R Z1603 u127 127),(R Z1603 u127 127)⟩⟩,⟨⟨(R u65 Z71 65),Z2630,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z718 u80 80),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1213,Z3957,Z1213,Z1213⟩,⟨(R Z1814 u100 100),Z4136,(R Z1814 u100 100),(R Z1814 u100 100)⟩⟩,⟨⟨Z184,Z2691,Z184,Z184⟩,⟨(R u85 (R u65 Z873 65) 85),Z3572,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R (R Z1338 u92 92) u122 122),Z4000,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,Z2045⟩,⟨⟨Z491,Z2839,Z491,Z491⟩,⟨Z983,Z3883,Z983,Z983⟩,⟨Z1527,Z4056,Z1527,Z1527⟩,(R u44 (R u42 Z2227 42) 44)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2435,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z556,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z556,Z556⟩,⟨(R u85 Z1111 85),Z3933,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z4106 u50 50) u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z125 65),(R Z2646 u123 123),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z780,Z3303,Z780,Z780⟩,⟨Z1219,(R Z3969 u100 100),Z1219,Z1219⟩,⟨(R u101 Z1894 101),(R (R Z4145 u50 50) u60 60),(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨Z288,Z2790,Z288,Z288⟩,⟨Z924,Z3616,Z924,Z924⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z4014 u62 62),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,Z2057⟩,⟨⟨Z502,(R Z2884 u64 64),Z502,Z502⟩,⟨(R Z1014 u28 28),Z3899,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1539,(R Z4067 u100 100),Z1539,Z1539⟩,(R u44 (R u42 Z2238 42) 44)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2487 u80 80) u108 108),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z565,Z3199,Z565,Z565⟩,⟨(R u85 Z1168 85),(R Z3938 u62 62),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4111 u60 60) u100 100),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u65 Z130 65),Z2657,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z789,Z3309,Z789,Z789⟩,⟨Z1226,Z3977,Z1226,Z1226⟩,⟨(R u101 Z1932 101),(R Z4152 u62 62),(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R Z400 u80 80),Z2796,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z936,Z3787,Z936,Z936⟩,⟨(R (R Z1391 u92 92) u123 123),Z4030,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R Z2112 u106 106)⟩,⟨⟨Z529,Z2908,Z529,Z529⟩,⟨(R Z1039 u92 92),Z3909,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1553,(R Z4077 u62 62),Z1553,Z1553⟩,Z2369⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2591 u122 122),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z621,(R Z3206 u122 122),Z621,Z621⟩,⟨Z1195,Z3948,Z1195,Z1195⟩,⟨Z1773,(R Z4130 u60 60),Z1773,Z1773⟩⟩,⟨⟨Z173,Z2677,Z173,Z173⟩,⟨Z796,Z3395,Z796,Z796⟩,⟨(R u121 Z1268 121),(R Z3993 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2017,(R Z4162 u60 60),Z2017,Z2017⟩⟩,⟨⟨(R u65 Z434 65),(R u63 Z2811 63),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z969,Z3861,Z969,Z969⟩,⟨(R u85 Z1482 85),(R Z4041 u26 26),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R (R Z2220 u108 108) u123 123)⟩,⟨⟨Z545,(R u121 Z2941 121),Z545,Z545⟩,⟨(R u85 Z1062 85),Z3919,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1580,Z4085,Z1580,Z1580⟩,(R u63 Z2398 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2421,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z551,(R (R (R Z3099 u108 108) u122 122) u123 123),Z551,Z551⟩,⟨(R u85 Z1106 85),Z3930,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1606,(R Z4100 u62 62),Z1606,Z1606⟩⟩,⟨⟨(R u65 Z116 65),(R Z2641 u123 123),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z719 u80 80),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1215,(R Z3958 u60 60),Z1215,Z1215⟩,⟨(R u44 Z1836 44),Z4137,(R u44 Z1836 44),(R u44 Z1836 44)⟩⟩,⟨⟨Z247,(R u101 (R u85 Z2736 85) 101),Z247,Z247⟩,⟨(R u85 (R u65 Z875 65) 85),Z3591,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1339 u122 122),(R Z4011 u60 60),(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2046⟩,⟨⟨Z496,Z2842,Z496,Z496⟩,⟨Z985,Z3895,Z985,Z985⟩,⟨Z1532,Z4061,Z1532,Z1532⟩,(R u44 Z2232 44)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2469,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z557,(R u121 Z3138 121),Z557,Z557⟩,⟨(R u85 Z1156 85),Z3935,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z4107 u100 100),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩⟩,⟨⟨(R u65 Z126 65),Z2647,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z783,Z3304,Z783,Z783⟩,⟨Z1220,Z3971,Z1220,Z1220⟩,⟨(R u101 Z1895 101),(R (R Z4146 u50 50) u62 62),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z331,Z2792,Z331,Z331⟩,⟨Z927,Z3617,Z927,Z927⟩,⟨Z1384,(R Z4022 u100 100),Z1384,Z1384⟩,(R Z2060 u100 100)⟩,⟨⟨(R Z507 u106 106),(R Z2885 u64 64),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1025,Z3905,Z1025,Z1025⟩,⟨Z1543,Z4069,Z1543,Z1543⟩,(R u44 Z2241 44)⟩⟩,⟨⟨⟨Z35,(R u121 Z2516 121),Z35,Z35⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z3200,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u85 Z1170 85),Z3940,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4112 u62 62) u100 100),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z141,Z2666,Z141,Z141⟩,⟨Z791,Z3321,Z791,Z791⟩,⟨Z1230,(R Z3978 u60 60),Z1230,Z1230⟩,⟨(R u101 Z1937 101),(R Z4156 u60 60),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R Z401 u80 80),Z2802,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z945,Z3826,Z945,Z945⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z4031 u60 60),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,Z2170⟩,⟨⟨Z541,Z2911,Z541,Z541⟩,⟨(R Z1041 u92 92),(R Z3915 u60 60),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u63 Z1560 63),(R Z4079 u100 100),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2370⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2592 u122 122),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z645,(R Z3207 u122 122),Z645,Z645⟩,⟨Z1199,(R Z3949 u100 100),Z1199,Z1199⟩,⟨Z1808,(R Z4131 u62 62),Z1808,Z1808⟩⟩,⟨⟨Z175,Z2684,Z175,Z175⟩,⟨Z797,Z3508,Z797,Z797⟩,⟨(R u121 Z1271 121),(R Z3994 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2023,(R Z4163 u62 62),Z2023,Z2023⟩⟩,⟨⟨(R u65 Z441 65),(R u63 Z2814 63),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z970,Z3875,Z970,Z970⟩,⟨(R u85 Z1488 85),(R (R Z4047 u26 26) u60 60),(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨Z546,(R u121 Z2942 121),Z546,Z546⟩,⟨(R u85 Z1069 85),Z3921,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1584,Z4086,Z1584,Z1584⟩,(R u63 Z2401 63)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2680474 ok2680474)
