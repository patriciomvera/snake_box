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
private def s2691951 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449468967) (lf 139103322218715) (lf 3359031)) (node (lf 96217938927759) (lf 12819292327) (lf 66528037642341) (lf 3539315)) (node (lf 10268885128) (lf 864796144299327646) (lf 13577312605488510795824) (lf 105563719991326)) (node (lf 55528894275589) (lf 7449731143) (lf 141304224751809) (lf 589891))) (node (node (lf 4630585349) (lf 26941055115281) (lf 105784551419033653416149022) (lf 3547567)) (node (lf 1812111379) (lf 68723570860061) (lf 136905372803301) (lf 3506557)) (node (lf 33537319477269) (lf 811075) (lf 811091) (lf 589859)) (node (lf 56628540137479) (lf 123709085556881) (lf 3318163) (lf 876616))) (node (node (lf 1543626759) (lf 132503030833297) (lf 140752589652176) (lf 3211615)) (node (lf 86321931657349) (lf 139100906021021) (lf 62129722662957) (lf 125353990062096)) (node (lf 86441664369572614550798350) (lf 127008023109831) (lf 2039991) (lf 131952670539816)) (node (lf 10920940892388331913224) (lf 12617996332616565440534) (lf 3277083) (lf 131956428636256))) (node (node (lf 92918464454791) (lf 11363716796102272647188) (lf 13208364209916567371846) (lf 3260777)) (node (lf 87421443301511) (lf 35738356211743) (lf 62129856897103) (lf 86871887822876)) (node (lf 35736342700049) (lf 1679437) (lf 14020088513050675347516) (lf 126456051843126)) (node (lf 4094042157) (lf 6376087635) (lf 3408169) (lf 138554572243056)))) (node (node (node (lf 1204357) (lf 12819243183) (lf 123709890863261) (lf 3522871)) (node (lf 113811198697607) (lf 4094124083) (lf 66527500738601) (lf 3424633)) (node (lf 32437673631771) (lf 11806208975238779502624) (lf 141303419347121) (lf 123155906297886)) (node (lf 99517413499013) (lf 14027448463) (lf 141303956250849) (lf 15033983072))) (node (node (lf 9463472261) (lf 62125695639569) (lf 123710025162911) (lf 3195211)) (node (lf 84672462880915) (lf 68723839311917) (lf 1080992019110461608) (lf 3408255)) (node (lf 103914386186389) (lf 6778593349) (lf 8389599349) (lf 15033720928)) (node (lf 96218610196615) (lf 712787) (lf 3449251) (lf 16912449608))) (node (node (lf 9597689991) (lf 132504104607889) (lf 107598678076773038304280644) (lf 3342691)) (node (lf 702645114753925252) (lf 106115557073053) (lf 68726792429613) (lf 10939990040)) (node (lf 999886538786652302) (lf 99135754491495030974873608) (lf 2039929) (lf 12080185396)) (node (lf 8560081976655523119240) (lf 991319) (lf 3440925) (lf 15772450916))) (node (node (lf 92919001325701) (lf 103366241058964) (lf 1071984270166769830) (lf 3342701)) (node (lf 118207768879239) (lf 4228341815) (lf 7449927759) (lf 105563585773596)) (node (lf 303139) (lf 7315497029) (lf 140754468831452) (lf 138550679928886)) (node (lf 7315365933) (lf 122060556427418) (lf 3162411) (lf 7315365933)))) (node (node (node (lf 1335431) (lf 16040583343) (lf 1826911) (lf 3277117)) (node (lf 79724190736521) (lf 12819325083) (lf 62129453998121) (lf 3539321)) (node (lf 102815008792731) (lf 1441187619047604256) (lf 9445818464107209818288) (lf 136350046027806)) (node (lf 8412490009117514285188) (lf 62127843434569) (lf 1157563659344281792) (lf 16107724912))) (node (node (lf 11074117765) (lf 132503030849705) (lf 1004422578034032798) (lf 3342667)) (node (lf 1946361877) (lf 68723570810909) (lf 909419) (lf 85771570872336)) (node (lf 990895282651873428) (lf 112163408068740) (lf 8389566565) (lf 16107462768)) (node (lf 8486322021408760414342) (lf 761877) (lf 3178761) (lf 14362173526))) (node (node (lf 13355835527) (lf 3959857203) (lf 130307766132901) (lf 3457381)) (node (lf 47832446984211) (lf 139100905971885) (lf 139104396091621) (lf 10201137176)) (node (lf 18144022470673) (lf 1794253) (lf 8389615707) (lf 12080472116)) (node (lf 10994736881380318609442) (lf 991329) (lf 3293473) (lf 15435915366))) (node (node (lf 42333143965709) (lf 103366241058964) (lf 57731273498697) (lf 3375473)) (node (lf 100615985488007) (lf 4228243487) (lf 132507192058031) (lf 123155772080156)) (node (lf 1368227) (lf 14027432077) (lf 1153060608667254972) (lf 123158187999296)) (node (lf 12684992677) (lf 6241869853) (lf 3309867) (lf 12684992677)))) (node (node (node (lf 873787397950718084) (lf 26941189333009) (lf 6376087639) (lf 3440961)) (node (lf 936845489248256136) (lf 35738222026781) (lf 132506789404901) (lf 3391869)) (node (lf 102815008776339) (lf 140750441922736) (lf 958515) (lf 12215148598)) (node (lf 30239321546759) (lf 62127843385361) (lf 3227907) (lf 14362001480))) (node (node (lf 7231862348606289805445) (lf 106114751766697) (lf 1153045214564942032) (lf 3539285)) (node (lf 3556941829) (lf 106115557187741) (lf 1958123) (lf 13087408144)) (node (lf 52229017165851) (lf 56629748359175) (lf 7852564533) (lf 11274879016)) (node (lf 26940786663433) (lf 1761367) (lf 3211543) (lf 138552827412566))) (node (node (lf 40134925950981) (lf 1482805) (lf 1892455) (lf 3408231)) (node (lf 84023517438318590189256710) (lf 9298023808194401632412) (lf 8855504637150434525356) (lf 10201423896)) (node (lf 53330676293663) (lf 1925327) (lf 8255135803) (lf 12214403126)) (node (lf 1532079) (lf 991257) (lf 3309861) (lf 16643981419))) (node (node (lf 112710479093893) (lf 1396149973036711958) (lf 62129454243881) (lf 3482023)) (node (lf 18143619768329) (lf 106115691307167) (lf 62129856946225) (lf 136349911810076)) (node (lf 29139809902597) (lf 8707854109071898083468) (lf 210014103650366) (lf 15772155968)) (node (lf 1433647) (lf 8389369933) (lf 3424565) (lf 1433647))))) (node (node (node (node (lf 155653) (lf 7449600047) (lf 123709890977949) (lf 3408183)) (node (lf 113810124972175) (lf 104465886920854) (lf 62129454227529) (lf 3252619)) (node (lf 10268868744) (lf 864796144030826654) (lf 13577312605488242360368) (lf 13087522846)) (node (lf 88255274378863047984037892) (lf 7449862223) (lf 141304224686305) (lf 1597512))) (node (node (lf 2483200005) (lf 62126769446957) (lf 123710025195735) (lf 3342663)) (node (lf 82814444134824463330082835) (lf 35738221977645) (lf 132506789388457) (lf 3539325)) (node (lf 85837127663781805736280084) (lf 1614019) (lf 811059) (lf 1335368)) (node (lf 88858040197222780681601030) (lf 132505178579089) (lf 3326211) (lf 1925192))) (node (node (lf 2617434119) (lf 106114751733905) (lf 6913040483) (lf 3318163)) (node (lf 99516339658901) (lf 106115557138605) (lf 68727060930637) (lf 131951059927056)) (node (lf 86441664369572614550765582) (lf 118211393151111) (lf 1892567) (lf 136350717116456)) (node (lf 128104447385737) (lf 122060220711062) (lf 3326235) (lf 136354475212896))) (node (node (lf 92919001325703) (lf 93091568025196665124454420) (lf 13208364209916567371814) (lf 3309929)) (node (lf 100615985504407) (lf 4362592311) (lf 62129856897071) (lf 10940022812)) (node (lf 53330676293657) (lf 6241787981) (lf 14020088513050675216444) (lf 12214689846)) (node (lf 7315267629) (lf 104576584825608357357961242) (lf 3424553) (lf 138555109113976)))) (node (node (node (lf 1335429) (lf 12819226791) (lf 139103322218653) (lf 3391803)) (node (lf 927837190414786694) (lf 94905178124558541550665754) (lf 57731139051561) (lf 3449251)) (node (lf 50029859676187) (lf 1441187619047702576) (lf 9445818464107210014928) (lf 125354929586206)) (node (lf 125906229502117) (lf 13893165199) (lf 141303956250817) (lf 15302418532))) (node (node (lf 10000343173) (lf 62126769446929) (lf 123710025097375) (lf 3244363)) (node (lf 1220629) (lf 68723839311901) (lf 1117020816129425576) (lf 3441023)) (node (lf 121508719730843) (lf 6778626117) (lf 8121131109) (lf 15302156388)) (node (lf 127005338443943) (lf 745555) (lf 3514795) (lf 123159664394326))) (node (node (lf 10134560903) (lf 8855301943827497320616) (lf 107598678076773038304280612) (lf 3375461)) (node (lf 810733704834072708) (lf 139101174472877) (lf 110016382146554406048989228) (lf 100065759117336)) (node (lf 999903581552459926) (lf 12175328519692063703106) (lf 206716307144808) (lf 117659824472116)) (node (lf 1044928033423917192) (lf 712729) (lf 3490077) (lf 131956697071716))) (node (node (lf 92919001391241) (lf 12617949348) (lf 1908841) (lf 3211631)) (node (lf 118209782161559) (lf 4228341791) (lf 7449927727) (lf 13087506460)) (node (lf 319523) (lf 7315628109) (lf 140754468831420) (lf 13087801408)) (node (lf 11879686309) (lf 1810525) (lf 3195179) (lf 11879686309)))) (node (node (node (lf 1597575) (lf 8781505959783715618958) (lf 6510338139) (lf 3350935)) (node (lf 792713258540826760) (lf 104466222637210) (lf 66527500509225) (lf 3187075)) (node (lf 120407194837147) (lf 1441187618913386528) (lf 9445818463007429755056) (lf 138549069316126)) (node (lf 1368103) (lf 62127843418185) (lf 3162371) (lf 16643981379))) (node (node (lf 11074183301) (lf 106114751783057) (lf 1843297) (lf 3391829)) (node (lf 3556974613) (lf 68723570745373) (lf 876643) (lf 86871082516496)) (node (lf 990895282651873420) (lf 125357547602052) (lf 1024117) (lf 16643981347)) (node (lf 8486322024707295297670) (lf 565269) (lf 3211529) (lf 15772336214))) (node (node (lf 13355901063) (lf 3557187603) (lf 129757943210180) (lf 3506533)) (node (lf 30238650327047) (lf 139100905971869) (lf 139104396091597) (lf 117657945423896)) (node (lf 35736342749213) (lf 1925325) (lf 8389615675) (lf 136351522422836)) (node (lf 1433773) (lf 794649) (lf 3178789) (lf 131956831289446))) (node (node (lf 86321394720901) (lf 1499191) (lf 57731273498665) (lf 3408241)) (node (lf 118209782210711) (lf 106115691405495) (lf 132507191861423) (lf 125354795368476)) (node (lf 1351717) (lf 14832738501) (lf 210014909087838) (lf 125357211287616)) (node (lf 11611185293) (lf 68725718605853) (lf 3326251) (lf 11611185293)))) (node (node (node (lf 1089541) (lf 62125695688745) (lf 6376087583) (lf 3473729)) (node (lf 936845489248239752) (lf 68723839311931) (lf 128108608659625) (lf 3416479)) (node (lf 981886983818403986) (lf 140750441906352) (lf 1007715) (lf 12886237248)) (node (lf 56628540153895) (lf 132506252353743) (lf 3252619) (lf 15033172040))) (node (node (lf 1105927) (lf 97318390276241) (lf 123709958095056) (lf 3424599)) (node (lf 86321931657363) (lf 139101174472891) (lf 1941613) (lf 9664266256)) (node (lf 52229017165847) (lf 56630687948871) (lf 958517) (lf 117659019165736)) (node (lf 10920940892388331929636) (lf 6376054855) (lf 3227927) (lf 125359358771296))) (node (node (lf 40134926016521) (lf 11363464594523139899412) (lf 61029942616103) (lf 3424615)) (node (lf 87421443301523) (lf 1564735) (lf 9298240007368015970476) (lf 131951596797976)) (node (lf 35736342732825) (lf 1794243) (lf 2072701) (lf 117659958689846)) (node (lf 1532067) (lf 8120967241) (lf 3211559) (lf 16644923512))) (node (node (lf 918828892453707908) (lf 1396146124410372118) (lf 66527500755017) (lf 3539313)) (node (lf 84122707067016) (lf 105015911309471) (lf 13577312605488510992464) (lf 138548935098396)) (node (lf 55528894308389) (lf 1695823) (lf 1720442135247568958) (lf 131954281152576)) (node (lf 3288719399) (lf 8389369885) (lf 3473717) (lf 3288719399))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449468943) (lf 139103053766813) (lf 3424567)) (node (lf 113811198713999) (lf 1531963) (lf 62129454227497) (lf 3375481)) (node (lf 1269787) (lf 1581121) (lf 13577312604388730732592) (lf 10603790366)) (node (lf 99517145063557) (lf 14027448519) (lf 141304224686273) (lf 14362001475))) (node (node (lf 4630683653) (lf 35737416572945) (lf 123710025195679) (lf 3490121)) (node (lf 10134659219) (lf 35738221977629) (lf 136904835899561) (lf 3359103)) (node (lf 85837127663781805736230924) (lf 1630403) (lf 679987) (lf 14362001443)) (node (lf 88859811084653856798556166) (lf 132506252353681) (lf 3350935) (lf 16107044936))) (node (node (lf 4764917767) (lf 132504104607913) (lf 106993846205060452603936802) (lf 3490145)) (node (lf 99516071190661) (lf 106115557138589) (lf 68727060930605) (lf 136349106503696)) (node (lf 87421577519247) (lf 1035941177349128326) (lf 1892535) (lf 100067638165556)) (node (lf 128104984289417) (lf 794711) (lf 3375389) (lf 138553498501216))) (node (node (lf 84122371432581) (lf 11363716799950764670996) (lf 13208337187768711561254) (lf 3178861)) (node (lf 118208171548823) (lf 4362592303) (lf 7584211023) (lf 92369446043676)) (node (lf 53330676293649) (lf 7315529805) (lf 114852565098911132447113276) (lf 131953610063926)) (node (lf 4094009381) (lf 14967087323) (lf 3457321) (lf 4094009381)))) (node (node (node (lf 1597573) (lf 11745419407) (lf 139103053652125) (lf 3506491)) (node (lf 1187857) (lf 12819341499) (lf 66528037642313) (lf 3473785)) (node (lf 10404369013426366930962) (lf 1441187619047702560) (lf 9445818464107210014896) (lf 126454441230366)) (node (lf 125906229436549) (lf 14966972559) (lf 141303956119745) (lf 15436636262))) (node (node (lf 11074084997) (lf 106114751783081) (lf 122610245099679) (lf 3260747)) (node (lf 29139004465171) (lf 33538661785629) (lf 1117024664621465768) (lf 3473791)) (node (lf 846763051944411276) (lf 6778560517) (lf 991349) (lf 15436374118)) (node (lf 100616656707719) (lf 679955) (lf 3547567) (lf 125358687682646))) (node (node (lf 11208302727) (lf 8855234388183685070992) (lf 107598678058756990325784612) (lf 3391845)) (node (lf 1237015) (lf 139101174472861) (lf 110016824881924623630434348) (lf 105563317338136)) (node (lf 999903581552459918) (lf 1695949) (lf 17181909224) (lf 125356405981236)) (node (lf 1044931881915941000) (lf 6510272585) (lf 3522845) (lf 136354743648356))) (node (node (lf 756683911430455428) (lf 12617949332) (lf 62129454243941) (lf 3285391)) (node (lf 100615985488019) (lf 4228309039) (lf 110620845065368920025317422) (lf 10469572636)) (node (lf 811043) (lf 14832771277) (lf 140754468700348) (lf 12885491776)) (node (lf 12685025453) (lf 68725987057755) (lf 3244331) (lf 12685025453)))) (node (node (node (lf 1335443) (lf 1450033) (lf 6510338127) (lf 3375425)) (node (lf 936828446616682632) (lf 1548349) (lf 108807751488355205487820872) (lf 3219847)) (node (lf 102814874558611) (lf 140750441922748) (lf 1007733) (lf 11275624488)) (node (lf 30239724216359) (lf 62128917192781) (lf 3187075) (lf 16644595832))) (node (node (lf 13221666949) (lf 132504104607919) (lf 6510321697) (lf 3424597)) (node (lf 29139004465157) (lf 95509714816837451367415836) (lf 1007723) (lf 10939924496)) (node (lf 990895282651824268) (lf 1630279) (lf 8389566517) (lf 16644333688)) (node (lf 1384489) (lf 958485) (lf 3457297) (lf 131955757547606))) (node (node (lf 1122313) (lf 3959873587) (lf 129757943210148) (lf 3539301)) (node (lf 47832447049751) (lf 139100905906333) (lf 139104396091565) (lf 123155503644696)) (node (lf 35736342749209) (lf 1695939) (lf 1007707) (lf 105565330604086)) (node (lf 1417379) (lf 991305) (lf 3227941) (lf 136354877866086))) (node (node (lf 95118293082253) (lf 34638307680295) (lf 66528037642343) (lf 3441009)) (node (lf 7896026205551422750854) (lf 106115691405471) (lf 1076488969238724782) (lf 126454307012636)) (node (lf 29140078370853) (lf 15906480325) (lf 210014909087806) (lf 126456722931776)) (node (lf 15906218149) (lf 8389402717) (lf 3375413) (lf 15906218149)))) (node (node (node (lf 1409359877) (lf 62126769446959) (lf 6376054815) (lf 3506497)) (node (lf 1204243) (lf 33539064504349) (lf 136905372803303) (lf 3441021)) (node (lf 981886983952621714) (lf 581699) (lf 1007699) (lf 1335363)) (node (lf 56627600613383) (lf 123709085573265) (lf 3260675) (lf 15301640264))) (node (node (lf 1543577607) (lf 106114751766673) (lf 140752589668572) (lf 3391835)) (node (lf 99516071190675) (lf 103916399665309) (lf 68727060930661) (lf 117657408552976)) (node (lf 52228882882575) (lf 56630687883271) (lf 2040039) (lf 125355600674856)) (node (lf 10920940888539839889416) (lf 5839052823) (lf 3277079) (lf 126458870415456))) (node (node (lf 79791760533807327459983364) (lf 11363716799950764785700) (lf 61029808365639) (lf 3457383)) (node (lf 100615582834835) (lf 35738356244535) (lf 1957999) (lf 136349643374616)) (node (lf 35736342732817) (lf 1925339) (lf 68726792364093) (lf 123157516910646)) (node (lf 1053944579064430754) (lf 1794139) (lf 3227943) (lf 16912449643))) (node (node (lf 43432789811215) (lf 1396149973036613654) (lf 66527500754985) (lf 3359091)) (node (lf 84122707067016) (lf 105015642808479) (lf 13577312605488510992432) (lf 10940039198)) (node (lf 55528088969221) (lf 6376005711) (lf 141304224751857) (lf 136352327729216)) (node (lf 4228259887) (lf 68725718491165) (lf 3506485) (lf 4228259887))))) (node (node (node (node (lf 1106053) (lf 11879702695) (lf 139103322218701) (lf 3473719)) (node (lf 113810124955783) (lf 4228358203) (lf 66527500738633) (lf 3408249)) (node (lf 17044376608787) (lf 35738221944865) (lf 132507057856721) (lf 117658348077086)) (node (lf 125906229469349) (lf 14966989007) (lf 141304224555201) (lf 14362894422))) (node (node (lf 4630814725) (lf 62126769446953) (lf 123710025162959) (lf 3162443)) (node (lf 10403094675) (lf 68723839311925) (lf 136905372803241) (lf 3383707)) (node (lf 86322065875085) (lf 55530505183301) (lf 13651140117477859147826) (lf 14362632278)) (node (lf 100617059377319) (lf 1080978823360118928) (lf 3416479) (lf 16643981384))) (node (node (lf 4765048839) (lf 132503030800529) (lf 1876069) (lf 3514795)) (node (lf 99516339626117) (lf 139101174472885) (lf 68726792429645) (lf 138548129792016)) (node (lf 855771350710796430) (lf 4899528773) (lf 1761463) (lf 13087703092)) (node (lf 792726454291169416) (lf 712777) (lf 3391773) (lf 126459138850916))) (node (node (lf 92918464454789) (lf 103915996881045) (lf 13208364209916567142438) (lf 3309933)) (node (lf 100615582834823) (lf 4362592287) (lf 7584210991) (lf 100066027552796)) (node (lf 87046200935750735069642768) (lf 6241755205) (lf 139104127525053) (lf 136351656640566)) (node (lf 7315234853) (lf 14967070875) (lf 3522857) (lf 7315234853)))) (node (node (node (lf 1204359) (lf 12819226767) (lf 1135028616763637916) (lf 3522875)) (node (lf 82209907429036952849072136) (lf 12685107355) (lf 66528037642281) (lf 3506553)) (node (lf 87421711769747) (lf 11806208975238779502624) (lf 8892402629997261095088) (lf 131951999451166)) (node (lf 6641602578041397330052) (lf 1712209) (lf 141303419248833) (lf 16107044931))) (node (node (lf 13221568645) (lf 97318524493969) (lf 122609976598687) (lf 3293515)) (node (lf 3556941843) (lf 68723570810925) (lf 893035) (lf 3539327)) (node (lf 990878240020267148) (lf 125358017388738) (lf 8121131061) (lf 1925283)) (node (lf 8486285992611741450374) (lf 5839151123) (lf 3383707) (lf 126458199326806))) (node (node (lf 13355786375) (lf 3691421747) (lf 107598678076773038304034852) (lf 3424613)) (node (lf 30238650327059) (lf 103915996946589) (lf 110016824868412175078228012) (lf 13087473688)) (node (lf 999903581552427150) (lf 1679555) (lf 1024123) (lf 126455917625396)) (node (lf 385069) (lf 794697) (lf 3359007) (lf 138553766936676))) (node (node (lf 24740957921293) (lf 12148048020) (lf 66527500755045) (lf 3342703)) (node (lf 118208171532435) (lf 4228309023) (lf 132507192058063) (lf 117658213859356)) (node (lf 1351843) (lf 15906513101) (lf 139104060407996) (lf 117660629778496)) (node (lf 15906250925) (lf 8389369947) (lf 3260715) (lf 15906250925)))) (node (node (node (lf 1597587) (lf 35737416622121) (lf 6510338079) (lf 3408193)) (node (lf 936845489248256140) (lf 35738222026805) (lf 108807751488355205487591464) (lf 3375485)) (node (lf 120407060603027) (lf 1153027620231151792) (lf 958547) (lf 12080930868)) (node (lf 56628003282983) (lf 53331750395921) (lf 3195139) (lf 16913031292))) (node (node (lf 13221798021) (lf 132503030849681) (lf 12986944728738600452128) (lf 3490133)) (node (lf 3557007381) (lf 106115557187765) (lf 1941739) (lf 100065222246416)) (node (lf 1302559) (lf 56630687899719) (lf 958565) (lf 16912769148)) (node (lf 26940786663461) (lf 12544308438262308438036) (lf 3522835) (lf 136353804124246))) (node (node (lf 40134925950983) (lf 3691405331) (lf 127558718357668) (lf 3359079)) (node (lf 47832446984199) (lf 9298023808194401697964) (lf 139104127590573) (lf 125354526933016)) (node (lf 35736342749201) (lf 1794255) (lf 1007675) (lf 13087719478)) (node (lf 1532077) (lf 598041) (lf 3260709) (lf 138553901154406))) (node (node (lf 112710479126669) (lf 1396149973036711974) (lf 62129454243913) (lf 3457393)) (node (lf 1253401) (lf 106115691372719) (lf 1974385) (lf 131951865233436)) (node (lf 55528357437477) (lf 15906611405) (lf 210014908956734) (lf 12885778496)) (node (lf 15906349229) (lf 68725987057741) (lf 3391797) (lf 15906349229)))) (node (node (node (lf 2483101701) (lf 35737416605737) (lf 6375989279) (lf 3522881)) (node (lf 1543675923) (lf 68723570860085) (lf 132506789404841) (lf 3473789)) (node (lf 1286173) (lf 680003) (lf 1007667) (lf 1597603)) (node (lf 56628540203047) (lf 132506252353741) (lf 3293443) (lf 15435874376))) (node (node (lf 4764803079) (lf 132504104607917) (lf 140752589668560) (lf 3277149)) (node (lf 99516339626131) (lf 139100906021045) (lf 62129722662989) (lf 123154966773776)) (node (lf 86441664369572614550798358) (lf 98531217821735768159698950) (lf 2040023) (lf 126455112319016)) (node (lf 10920940892388331929608) (lf 52232641372183) (lf 3293463) (lf 15772418144))) (node (node (lf 84122371432583) (lf 11363716799950764785684) (lf 61029808136231) (lf 3539303)) (node (lf 118207768879251) (lf 4362592315) (lf 7584211047) (lf 138548666662936)) (node (lf 53330676293661) (lf 1053962173398220994) (lf 14020088513050675347548) (lf 125356540198966)) (node (lf 3288703013) (lf 6376104027) (lf 3375401) (lf 136355548954736))) (node (node (lf 87420906365063) (lf 11437260579116744491030) (lf 57731273269289) (lf 3391859)) (node (lf 10268885140) (lf 864796144299327662) (lf 111225344864161882050265136) (lf 100066161770526)) (node (lf 55528894341157) (lf 7449747535) (lf 141304224751841) (lf 138551351017536)) (node (lf 7449485359) (lf 105181121531399715726917660) (lf 3522869) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f960a982e10619 0x1f9e1e883c90f55 0x31c0c482cf04d1 0x1fa62a785768313) (w 0x1a6c32647eb85de 0x9b23f6c6730c9b 0x1a9c30042c5858a 0x1fc634d86988fdf)) (q (w 0x4723f9c4df0ae9 0x1fd60978135051e 0x9e23fbc51f04f1 0x1fee06a87f9849e) (w 0x623fec6a70d49 0x19ca06dc0db01c2 0x146c2bd47ff8fe2 0x16bc35285789003))) (q (q (w 0x16042bf87709007 0xbd417c81dc900b 0x1a94353868485f3 0xc244018614900f) (w 0x202634d86169007 0x1a5431445c78b8e 0x16bc33e85268c53 0x16bc35285768cfb)) (q (w 0x1a2c2fc480b8c2a 0x18ce34d8632901b 0x17da322c6470c89 0x153c2b9480f9012) (w 0x204e00e82609023 0x15d231ac68b0c69 0xb8c2bb48158a9e 0x185240cc54f102f)))) (q (q (q (w 0x14b41db481b8d4e 0x16bc30a8310903b 0x20862ba881f8d4a 0x1852411c6a70d2d) (w 0x16e406c48258fde 0x209e11c81dc8b73 0xc6a414c2e30621 0x180413b482b848a)) (q (w 0x99428c825a905b 0x996353867084b7 0x16fa417c4d10ae1 0x16ac2e545a18b42) (w 0x17c4321862e8b57 0x1e622dfc1d10696 0x20c63d385cb8a7e 0x17ce0e885a50be5))) (q (q (w 0x16ea419c2d30ad9 0x137c2bc45bb8d06 0x20de34d85f6906b 0x1e5639a87950031) (w 0x1034269c4d30ae1 0x69e0d382829073 0x15e240dc81b0d49 0x191c31b483b903e)) (q (w 0x20f634586888c6f 0xc442a5883f8c32 0x210e21483c29083 0x15da422c6a70cad) (w 0x147c2bb48478aaa 0x212e20384389093 0x1a922f8c5f103a1 0x1a962ba826584ca))))) (q (q (q (q (w 0xfa2419c40b1065 0x1c0c00c4117822e 0x3a406f87038dfa 0x36c383484d81ca) (w 0x36e42687270f0e 0xc6a426c5470e31 0x2094186484f859a 0x214e406869c90a3)) (q (w 0x158a42ac68b0d39 0x216612d885790a6 0x185c42dc2e30619 0x93c12f85f70b4e) (w 0x153c34e85628bef 0x158a2d4c5f90b52 0x153c2b045f98a9e 0x217e1e787a890bb))) (q (q (w 0x158a430c7ef0d2d 0x185434b830d086a 0xb8c13b86010d4e 0x10d629a82a70a9e) (w 0xb8c2b1886104ed 0xf3c36848618a9e 0x2196171827690c7 0x17d4433c5af0c02)) (q (w 0xb8c428827690d3 0x2026404869890a3 0x304081486b861a 0x178c345861890db) (w 0x21c61ba84da90df 0x20a641488670c29 0x19aa433c85704b9 0x13b4335c34b0c52)))) (q (q (q (w 0x18ee345863a90e7 0x1816355868b0c09 0x166243ac57704ee 0x142f688778d06) (w 0x115c0fa84da90f3 0xb440ee487b88a6 0x178e34585e290fb 0xafc43e46758cea)) (q (w 0x1443b862a90fb 0x1a642b148778696 0x93c12e487f8b4e 0x16be2d7882c9103) (w 0x1016089840507d1 0x9da416c52304ed 0xb540ee4883849e 0xa4417f42c18582))) (q (q (w 0x168a16ac14f0292 0x142443842ff8b4a 0x11540e6845703de 0x2fc1364509830e) (w 0x16962a7855e8b47 0xc5a438c2e31105 0x12f43b24885852a 0x203c18648878ebe)) (q (w 0x1582445c25f1113 0x13142b0488d9012 0x18963238624911f 0x1a72323c4f90ac1) (w 0x166400248918c6a 0x4440a545998b36 0x1e7425e87a48b37 0x2256066827c9127)))))) (q (q (q (q (q (w 0x179a44bc3690abd 0x16b430445e78b5a 0x17fa44dc2771133 0x21e40e845ad8b5a) (w 0x21e60c5826a8bff 0x11222f6c5ed03a1 0x18ac1a5489d8a36 0x227e15b81dc8c57)) (q (w 0x228616782bd03b9 0x1bb233bc6790ced 0x19342f040b18162 0x2296019826c9147) (w 0x4d2453c1f104d9 0x164c00248a980e6 0x19e42f245938b2a 0x169c34c85f88b2b))) (q (q (w 0x216c2f2c6170b4f 0x216e127827a8d33 0x25a455c2ef0e1d 0x147c2b148ad80ea) (w 0x90404b48af84be 0x22ce08780a89163 0x14d435085fd115d 0x22d635385de8d43)) (q (w 0x29c0a446018c02 0x22e61708882916f 0x1582444c88904b9 0x190245dc4c5055e) (w 0xb5a314c34b0c52 0xb0c44f42d7851e 0x15cc13284fc8c83 0x10ea10dc4e70436)))) (q (q (q (w 0xb9c2bb489f870a 0x148c22548bd883a 0x1a9635284fc917f 0xc6418a82330c81) (w 0x15ac228826a9183 0x7bc2b544518a9a 0x231626f85729187 0x231e084810b0b7d)) (q (w 0x1aaa132c2650a05 0x215432748c98d16 0x2296452826a9197 0xae615c82c903b9) (w 0x118c2b088230cad 0xb262988443097a 0x208e0eb819104d5 0x233627484eb0b7d))) (q (q (w 0xba417684190b7d 0x15cc1be8365098a 0x1aac28184fd0aea 0x196c353868b0ce2) (w 0x153c0cd84670cae 0x19c4281441989be 0x153c26f82c8919f 0x40c016826e8593)) (q (w 0x10743f548d1818a 0x15ec28f827e91a7 0x1a2c33c86ab0c0e 0x13f246ac65b0cba) (w 0x137c23048d78fda 0x236e28d846091b3 0x1884291860904fd 0x234c46a86af08c6))))) (q (q (q (q (w 0x182617780d5083a 0x1592469c8d508c5 0x193a46ac3b71122 0x232c225464f8d16) (w 0x14c426481770aca 0x2326464865a91bb 0xc5418d823f05f1 0x197633c865c91bf)) (q (w 0x2372470c429087d 0x109c21f48dd8566 0x102422048e38736 0x100c21e48e5873e) (w 0x22d432b48e78846 0x22d625e85608caf 0x15923a5c3c70e95 0x1942227c44f1196))) (q (q (w 0xac07f46518cf2 0x12742a648e98202 0xc62475c589093b 0x190417c88ed840e) (w 0x8f417c48ef8586 0x84a478c3150636 0x23bc17c82330102 0x23be47882c30c82)) (q (w 0xbcc17b823f03b9 0x1a22479c3150636 0xbcc0ee468990aa 0xac016826890ab) (w 0x124c23e879e91eb 0x23e6268856a91ef 0x23ee2af87ff0a09 0x1247ec36f0881)))) (q (q (q (w 0x1bc46342ff85fe 0x23fe0a88123024a 0x240614a82db0629 0x53a304c4df0c11) (w 0xfec2b149038102 0x241e0c6826e920b 0x200a484c38f087d 0x110c231480389be)) (q (w 0x229e453826e9217 0x3d6004800701e9 0x243620e82e71005 0x1b0e11382250d85) (w 0xa0a30fc6210c3d 0x110c232490f840e 0x8a435d4337866e 0xbe418c49118f4a))) (q (q (w 0x245646485789227 0xc3a32dc68b0cb5 0x9cc426430f82a6 0x2136208843c8d17) (w 0x245e16582bb03b9 0x243e17b890f0631 0x22f2426c3eb1099 0xaac37a48bd8a9e)) (q (w 0xaac37649198fae 0x123c3d2491b8f52 0x8fc18d491d8926 0xb1c136491f8586) (w 0xc40f981909243 0x5c40d8403182de 0x7ce25c84f48363 0xcba1a2c3250689))))))) (q (q (q (q (q (q (w 0xc8c198432f8646 0xcce19183328663 0x6ba0d9c1710365 0x12dc26c41af82e2) (w 0x12de25b84da8973 0x63a0c8c16f0321 0x30c162418f82de 0x133e25784ce858b)) (q (w 0x132a266c4af0999 0x5ac0d144cb895e 0x5ae0b581a48347 0x13b20d2c31d067d) (w 0x12cc222433f8962 0x5a60b48182888b 0x230a0c1c471066d 0x76c411433785a2))) (q (q (w 0xb2623682c889b3 0x2332227c531089d 0x11e420c44db8962 0x13b62cf80048833) (w 0x1227ac5970009 0x16dc05140058b3a 0x165e2f481d08147 0x7422cec5eb03a1)) (q (w 0x182c14541d18bde 0x16de306828a8b3f 0xd2a145c60f0515 0x18b41a545e98c4e) (w 0x17be317834a8bd7 0xf8a1a5c6310695 0x192422243e38c7a 0x182e33f8526888b)))) (q (q (q (w 0x173a293c6810a4d 0x1a6c2cf45cf8d4e 0xf8e34d83e28b3f 0x16d2305c69b0c15) (w 0x18842e645b58cf2 0x28e31080a28b9b 0x165a145c6210515 0x1a4c2f445978d26)) (q (w 0x13d634a84f48bd3 0x17522cec6950b39 0x1a0c2ee45d58d06 0x175e33685d68bbb) (w 0x12306c66d0cc1 0x19b40e840058cda 0x17ae33685ea83a3 0x13b22e8c6430ba1))) (q (q (w 0x190c2f744ed8c86 0x170e30985c28bdf 0x621aac3550031 0xc9400c43238646) (w 0xd3e1a78018864b 0x621adc35b0031 0x1e0c00c460f8f16 0x18863b580188c27)) (q (w 0x62313c7970031 0x1e1c00c462d8f22 0x18c63ab80188c5f 0x6231ec78d0031) (w 0x1e2400c46438d9e 0x19863a380188c93 0x62336c6b90031 0x5c1af40198dd6))))) (q (q (q (q (w 0x19e638f835e802f 0xd7a006c00d06bd 0x1cbc33c40138026 0x5b60b6844486bf) (w 0x184a222c72b0c1d 0x1c6c310460f8e46 0x188639b86268c27 0x18ba313c7310c59)) (q (w 0x1c64318462d8e4e 0x18c6396863c8c5f 0x192231ec6c90c85 0x1c5c33046438e52) (w 0x198635a866c8c93 0x142200cc6e30031 0xb9c4204509894a 0x124c244879c8cdb))) (q (q (w 0x94c12885fe8cf3 0x96c12f81790cff 0x229c01681908d03 0x5c3ca468384de) (w 0x1a4e3ed800d0026 0x16b432788bf04b9 0x12f42b086a30d3a 0x1a5629a817b090a)) (q (w 0x15b234dc5311169 0xc3234ec4b903ee 0xb9c353c54b107e 0x78c1b485be8d6b) (w 0x1ae6225844d095e 0x9ba367c22b1081 0x121c38246e3830a 0x12343ce46eb8e16)))) (q (q (q (w 0x121c3ac471b8902 0x1a742b4471f8ebe 0x14a429587ce8d3b 0x10e61cd84388e5f) (w 0x146c2fd86510895 0x14e4242869504ba 0x21523a3c4bd02f6 0xc6c18a8233047a)) (q (w 0x1dae17b83188eaf 0x1d5e3ab89170466 0x1a5634a851f0e8d 0x24a3a3c86f0375) (w 0x9aa3c1c209041e 0x8240ee84d90066 0x248418d8315066e 0x9a4018813489b3))) (q (q (w 0xeb41d588768063 0xddc0fa84b88f0f 0x7d62b5856d04d6 0x6760cb819d0bfd) (w 0x77226cc2c709b1 0x211a11ec23d0466 0x66c48544138826 0x101621684048f13)) (q (w 0x2fc08780ef0151 0x17bc33384ce81df 0x1e2e12b8278899f 0x121624784850f99) (w 0xad615a81d10c21 0x11920f5c1eb0321 0x5c30946118336 0x9da3c6c00d0026)))))) (q (q (q (q (q (w 0x1d404947918a3e 0xbac2bb479780fe 0x12d42b087dc8f9f 0x10bc1e147dd895e) (w 0x7f40ff85749047 0x17a433284cc9083 0xba413b45e9895e 0x13360f184cc90ab)) (q (w 0x112a42ac25510a9 0x148c23248778966 0x22fe0228464916b 0x230e0ff81fb1215) (w 0x112245fc043117d 0xb1c13548cd8886 0xb7c2ab85769243 0x21de25788769247))) (q (q (w 0x1582492c2df0619 0x13540c8489d913a 0x249e01181bc89ab 0x3400b80130889) (w 0x24a606683c2888b 0x1e32495c4110785 0xcd449547798ef2 0x15d2495c0cd0f1b)) (q (w 0x1974346492d8aae 0x17bc33384ca925f 0x19be337833e9263 0x18b2492c29b1249) (w 0x1ecc00b800d0026 0xc4443781be8f67 0x24d630f830c9267 0x6fa405c80b0619)))) (q (q (q (w 0x228c0de46578cae 0x228e221819b089a 0x11cc3c4838108c9 0xf0a1c0c19b0886) (w 0x17e249bc0cd066a 0x1324227486b90d6 0x197a227c1770552 0x24ee13b89399132)) (q (w 0x177a446c88d0619 0x21bc18445af8b5e 0x119249ec1bf10df 0x11cc221819b0cae) (w 0x230410886408caf 0x772108c8f111de 0x9aa11fc23f046a 0x8dc04b48ef82de))) (q (q (w 0x18543f78278927f 0xc4e40483129283 0xf0a404c19b1265 0x1dc09a4895912a) (w 0x8dc04080969287 0x229426a826a928b 0xa404b44d58ad6 0xa9c2b040298132)) (q (w 0x2526061826c928f 0x52c0a4820f0115 0xc040ec83028117 0x12f42a786a48603) (w 0x1a9626885688607 0x404065800f00d9 0x1daa4a5c8e901fe 0x23cc15d8917047e))))) (q (q (q (q (w 0x2536341810291e7 0x2352448c891076d 0x159246ac51b0a42 0x18dc34f83b70a3a) (w 0x1a7e22486530ca2 0x14743298637076d 0x14c446a85650892 0x4c006806c8acb)) (q (w 0x1aa2329c3a5073e 0x1614479487f90fe 0x23ce032810291ab 0x384080494f8182) (w 0x1cfa4a9c05f12a3 0x7d24aac73908f6 0x12c08144d589aa 0xbc081495781fe))) (q (q (w 0x9bc4538190805f 0x256e246874092b3 0x2576060806501f5 0x15d24afc207035d) (w 0xb3c43c48c99192 0x110c236844a90f3 0x258e3f7868492c3 0x1a524b2c2e304f1)) (q (w 0xaac4354695854e 0x259e1fd815305c2 0xc2c323c6470ae9 0x19f430b86a90d2e) (w 0xc7c12782a70c16 0x25a6171854f0642 0x227a4b5c3d50f01 0x1e43fa489f884e)))) (q (q (q (w 0x152c2d3868680f3 0xe261c4814e8b4f 0x97a4b6c39d087d 0x15fc419496f816e) (w 0x25c62d686549067 0xc324b9c6a30bf1 0x89418849759282 0x25e62c6854c92ef)) (q (w 0x14fc3c283c70f01 0x25f62c4854c92f7 0x11521a1c3430785 0x1fb427d497f89a2) (w 0x14d44b449818892 0x197c44c886492d3 0x93c29a825e9307 0x261e152825e930b))) (q (q (w 0x152a4c4c8fd0ae1 0x262e17187f30a2a 0x97a4c6c24f0c15 0xe7c21d498f849e) (w 0x264e342854a9323 0x2a606f80bd0151 0x109c1a1c0e90685 0x265e05580fc932b)) (q (w 0xc2a4ccc42307d1 0x182c301499b85c6 0x25ac4bd8792933b 0x223e154888e92d7) (w 0x140a4bdc24f12c9 0x12da4cfc22b0732 0x129c2a641f783ee 0x26861138502896f)))))))) (q (q (q (q (q (q (q (w 0x19b2255c1b50955 0xa9435a49a382ae 0x61c05e826e934b 0xc8418e88d8934f) (w 0x46608c829291b3 0x1ee2149c8d90f1d 0x9aa3c7c7a9078e 0x8b441348d9830e)) (q (w 0xdac1ef834a904f 0x63e01b818e9353 0x1aca4d5c57d0d49 0xbfa4d6c16502b2) (w 0x22da4d7c0af0172 0x10044cc48b7814a 0xa46148811a9333 0x26c623d848d0fa5))) (q (q (w 0x158401182ff1351 0x26ce12e856304be 0x26d6019802b038d 0x52233fc67f04bd) (w 0xca422642918522 0xaac0a986a6936f 0x1654346854a9373 0x26f6296854a9377)) (q (w 0x24be2a5892f08c5 0xc324dfc1530d69 0xf5439049c182a6 0x1fbc4c947338e66) (w 0x101c25c856a9327 0x245648a84629387 0x15d233ac6750a05 0xdd419849c58c0a)))) (q (q (q (w 0x236615b88d8938f 0x1c824e4c48f0a95 0x102c2b64721878e 0xe1e1c384409397) (w 0x12e24e6c2e70619 0x85418d41ef83de 0x14fc39244b9852a 0x1a408147218e42)) (q (w 0x1c8639087328e4b 0x220a399c52f0a95 0xdc19849cf9326 0x2626203898893a3) (w 0xc6a4e9c2cd1071 0xc840b649d5852a 0xc862c289d282db 0x133a4d4c4af1351))) (q (q (w 0xe6c32944cf895e 0xbe01a802e8ca7 0x1d5a4c5c4751315 0x14c444e47578b0e) (w 0x228e23988a2913b 0x11323c4c4730f11 0x274e221817b0a72 0x17fa4aac8f712a9)) (q (w 0x7f4143809f117e 0x9ec0dd826104ba 0x22642f385ad1106 0x7f6390819b049e) (w 0x7f40dd81e104b9 0x66c12785e70b5a 0x80c2d781ba83fb 0x1e240cd84731186))))) (q (q (q (q (w 0x22fc04f84ec8407 0x984226827b004a 0x177c41b864d0fde 0x25ac12785390bc2) (w 0x66c239817b0886 0x204c0fe40258e42 0x7f64b5824f0b5a 0x13b42a883ad0a4d)) (q (w 0x841b484f9099a 0x1954226844b0d72 0x6f40dd803f03fa 0x17c42cb8665004a) (w 0x11941c0896b0a72 0x80c221819b08e6 0x1e24258817b049e 0x1e1c29340258e42))) (q (q (w 0x1c841b485e90aa6 0x15641d585268407 0x13e40f180250406 0x7f432a844d0896) (w 0x12c41c0896b0a72 0x6f401f81bb0f12 0x110c0cd847308ca 0x80e1eb876c807f)) (q (w 0x27421c0c3750ae1 0x114c22a84cd86e6 0x1284268857d0d4a 0x9844b8844c89f3) (w 0x20b423145278a72 0x11163e484448ab3 0x32a2d7c96304f1 0x11222f4c00f000e)))) (q (q (q (w 0x148428b8327097e 0x34412b827a864f 0x148606288f28a2f 0x17fe06f80bd01fd) (w 0x1c6c3e584870f49 0x10d612784348d73 0x15ba1c3c3870879 0x804281456f8816)) (q (w 0x250418541fb83f6 0x3623e4c2e3049e 0x1f2e13c82770086 0x204e025804f0785) (w 0x1fac403c8070a95 0x9961328578905b 0x112c1b484c10b7d 0x9f21b4c721089a))) (q (q (w 0xc2a45fc2ef01aa 0x32461c6a30c3e 0x231a479c3a1073a 0x1c8447f48c78e42) (w 0x1066390841891ff 0x1a0226dc72109b5 0x1c840ce46818e42 0x164e3908592833b)) (q (w 0x13d2002c7210009 0x1c843c344f58e42 0xbfe39082fe8f0f 0x13b22ccc7210b31) (w 0x1c842f844ed8e42 0x17ce39085f28be3 0x165a2f6c7210bd9 0x1c842ce45978e42)))))) (q (q (q (q (q (w 0x74639081d08b3b 0xad22dfc7210b7d 0x1c8433f42b58e42 0x250639089b28cff) (w 0x1e9a390c721135d 0x3043ca4963879e 0x56444549af8176 0x105c2bb85151092)) (q (w 0xf444b149b385ce 0x4fc020814093a3 0x275e390810d0083 0x14fc3d684f90f69) (w 0x27c050813e93b3 0x5a424a81be8143 0x5ec24b8448827f 0x73c27581ff027e))) (q (q (w 0x11260bf89d8827f 0x81409f803d0285 0x175c30681d10402 0x12c4020810d0b82) (w 0x80402e813e8083 0x17b42ec86630b66 0x1042cc84ed09ea 0xe541b283970892)) (q (w 0x1062a484b1082e 0x1041a585c313ad 0xecc05b843706fe 0x217c1e783c50762) (w 0x8c28d85150962 0x104c2bb85570166 0x173c05085790fd2 0x25ac173841702b2)))) (q (q (q (w 0x187432685e30c8a 0xc3430a86170c32 0x27444d982e702b2 0x145442481591112) (w 0x10617384170aee 0x1cea050c33908c9 0x71a086c7ad02f6 0x64c0e3413f80d6)) (q (w 0x10449a86ae8287 0x16c2020c15905ce 0x13b42ec41d18b26 0x17740d1420582d2) (w 0x4c32141a38bda 0xd963df8017001a 0x118a1bfc2ff0695 0x2264422827b0a46))) (q (q (w 0xbb44e28882872b 0xe021cbc19f09d6 0x5ec130437386e6 0x3a440980fc8703) (w 0x150c1a283c28767 0x97c01182048827 0xdf427d420584ba 0x1a143fe84e50ae6)) (q (w 0xcfa20bc68d0cee 0x2dc45741ff83fe 0xcfe3f8883707f6 0x10ea21bc0c5120d) (w 0x25ba224c37706de 0x1e6224ac53b054a 0x1e8a24bc3c907aa 0xbc198459387aa))))) (q (q (q (q (w 0x6ec2f186aa805f 0x137c23c819b0aea 0xf441b245b18a9e 0x40405281028b67) (w 0x170e30081be8b83 0x1a7a2ebc3c70f45 0x14ec15883fb097a 0x17760cd88828bb3)) (q (w 0x1ff42f1c54f0fe5 0xc0e26f83028c03 0x136a306c32913a5 0x18762ba87e90836) (w 0x1532322c53f0f65 0x26ec0e046638942 0x131626285be8d3f 0xd641a985d70c89))) (q (q (w 0x66c0df435386ba 0xba40f4802486b3 0x20dc12785dd04ba 0x112c2ef88450fde) (w 0x110c0bd85e10c9a 0xd760dd802588e6 0x16fa1a9c3530fb5 0x63c22945d787be)) (q (w 0x54c336464588aa 0x1fa429488068f47 0x1f6e07581008f7f 0x22643fe884904ed) (w 0x112a42fc6910d0a 0xc2a0f2c1e503d2 0x11b418148af901e 0x1c8639089a88607)))) (q (q (q (w 0x15842fc81a109d2 0x220c2ba881704be 0x1fbc3fe88370fe2 0x93c18586150c2e) (w 0xa9c2a7853b05c6 0x9bc06182d8926b 0x164c1a949a984d6 0x5ec29c835c86a7)) (q (w 0x21921aec4730336 0x1a4444c819b116a 0x16e22c9c685108a 0x17227ac25709ea) (w 0x14ac2a5405d83a2 0x15441f7855e83a3 0x146428a88748b73 0x1466208885f0a96))) (q (q (w 0x97c13c809f0409 0x1a6c0d0824f0bba 0x14d41538871111e 0x1abc2d688990a9e) (w 0xb8c2f186a90fe2 0x130425f85be813f 0x5ec29c825c911f 0x20261718808916b)) (q (w 0xc2a461c8c30d35 0xd124d9c5e31036 0x94412e49bb80a2 0x10542748572938b) (w 0x15ce2cb8664882b 0x1132332c19d08c9 0x24b2226c17d065a 0x139428142df85be))))))) (q (q (q (q (q (q (w 0x6642cc437d86fa 0x89c18549d78bda 0x15441ef855e93b3 0x154c14f856093b7) (w 0x7860f085be8aa7 0xaa44eec2230615 0x16762ce85da93bf 0x130c2af836309f5)) (q (w 0x1a3433b86870fe2 0x5ae2ce816a86c7 0x118a2cec8db0fe5 0x137c46285db8a36) (w 0x220c0db825c91b7 0x187c44c85ad0616 0x1f2c00285bc836f 0x16f617185dc800b))) (q (q (w 0x5ec22181fd0379 0x486090830a83fb 0xffe2f5863f07fd 0x15d2264c4c90ac1) (w 0x8ac28245eb85c6 0x5ec152825a8c7f 0x132615484c88f97 0xc6a4f0c2550be1)) (q (w 0x249a4f1c2c70b0e 0x8642f64927803a 0x5d4151825a8433 0x1f3e2ab87ce93cb) (w 0x18ae1fc83ef0c55 0x1bb210cc2210431 0x2712110c79b0816 0x66c23349c5853e)))) (q (q (q (w 0x1d742c1876493cf 0x27ae24c845293d3 0x772068c0d10f15 0xd4c17c41dd86a6) (w 0x14261a9850885f3 0x2282160c3530581 0xd4c43d478b86a6 0x19061a9864090f7)) (q (w 0x237a15cc3530571 0xd4c47848a186a6 0x23c61a9891291bf 0x21f2489c353122d) (w 0xd4c460487d86a6 0x361a9800c9183 0x8f226cc35309b1 0xd4c009423d86a6))) (q (q (w 0x5e1a980168027 0x842329c3530ca5 0xd4c11f421186a6 0x23561a988d4847f) (w 0x209a3abc3530ead 0xd4c479482786a6 0x6e442a821886a7 0x1764b5859900ba)) (q (w 0xa0a0dcc00d0c91 0x89c282421981e2 0x136647784d88a0b 0x5c3174855858e) (w 0x41c05148f3801a 0x5c00981b88147 0x15b446c89c2820f 0x278c4158337104e))))) (q (q (q (q (w 0xbcc41341b9858e 0x1daa415c31b062a 0x20ac15d8913104e 0x20ae221844a8ed7) (w 0x3840438291029d 0xe60398038810f 0xc2a148c49b08ad 0x77e12e820503be)) (q (w 0x81614b82a30be1 0x40a46cc16f04dd 0xbec0ee491780d6 0xb4c4a442fb85fa) (w 0x5c00980189293 0x94c05149c3801a 0x23ce00988f28147 0x6e2179c2f303b9))) (q (q (w 0x6b410c41b98b0e 0xc6c11c82f8835b 0x209c4784219862a 0xbca11cc2cb0576) (w 0x23bc0dc42f385ee 0x6a403181c685ef 0x27b62738574904f 0x71a0d3c2fd034d)) (q (w 0xc2a4f7c87d0412 0x7720ffc57503fe 0x1dfa2cdc2fb0b36 0xc2a3bfc58f0b06) (w 0x139c27e49f19082 0x27d6031860e93e7 0x3fa18bc23f062d 0x3b43ca49f781c6)))) (q (q (q (w 0x99c4f740ed81e2 0x1c07380c881e3 0x15fc4e540a5814a 0x15041e487a68193) (w 0x1ffc34d49cb878e 0x27be20186928fff 0x27e61ce83a10d25 0x27ee2c183a50881)) (q (w 0x14424fec42b0d25 0x1843cb44f389e6 0x27fe104814e8f2f 0xf24500c3c70f4d) (w 0x254603189509407 0x1a5a502c4a712f9 0x14242a646018c02 0x23f42b44a07894a))) (q (q (w 0x178a34ec69d11fb 0x1ff433e827584ea 0x110c34d82c90d2e 0x14f4135879f052a) (w 0xb262a78a050f4a 0x1ff433e82751215 0x137c4b0864b108a 0x5cc29e879f0886)) (q (w 0x1e943ce88930592 0x27d213ac54f140a 0x9d44d38a0700d2 0x1e3c3cd87590a66) (w 0xf1c1e283a90772 0x10440a6870484eb 0x1aec0ae8803121a 0x209c0788215045e)))))) (q (q (q (q (q (w 0x4c43e80890352 0x183c08d801100c6 0x1bb413780bd018a 0xb1c3b682bf052a) (w 0x70c13381028113 0x101c3b682e30112 0x7d434e82c70802 0x14f425288330f3e)) (q (w 0x15fc502854d0f4a 0x9d4044c79b0eb2 0x280c4e583c5078e 0x46e42089f281e3) (w 0x536253857d0a99 0x115c22a8035138d 0x242a117c26f0387 0x8ec3cb42679272))) (q (q (w 0x9d626184c48477 0xf2c15fc3c70da1 0x5a078c0f10593 0xda2262c4030812) (w 0xf1c3a443698a36 0x10244f740f181e2 0xc5426b82f88f2f 0xb944f842f98ad6)) (q (w 0x200e464890a89af 0x16fa0d9c2070365 0x132a413c3f907de 0x17442f845738ae6) (w 0x224e1cf84408ba3 0x1db2485c8370929 0x12942a6490d878e 0xdfa4e5c79d138f)))) (q (q (q (w 0x183a1bfc33d0676 0x1a403184ed013a 0x67c0d081c70be2 0x242c30149ef8326) (w 0x100420386929217 0x86611c821893e3 0x1e9211cc2e71069 0x111c34e49f3829a)) (q (w 0x8864e5879b0442 0x1e7a4fac5410eb1 0x211401f4a078a7a 0x149c2fa832d1413) (w 0x5ec221802504c2 0x172505c24f0a76 0x940de803f1272 0x66c127817b06ba))) (q (q (w 0x283616680c880bb 0x195432585e71411 0x93c221817b0896 0x263629d898c8897) (w 0x16040dc845109b1 0xb2c1b941b9858e 0x115401b818f0662 0xde268849908a6)) (q (w 0x15dc27384e506d1 0x1f7a0c7c7cf0af2 0x1caa1b4c7cd0906 0x5bc38a848912fe) (w 0x247439c44d988d6 0x1974226803e8aef 0x180c303864d0b2a 0x93c0bd84430a6e))))) (q (q (q (q (w 0x21143fe88da8b03 0x2826071890e91b7 0x23fe092807111fd 0x123c0da84d90e61) (w 0x34009860e89b3 0x26343a84a0f802e 0x143427889129423 0x20ae239882a8a1b)) (q (w 0xc3440dc81b1091 0x1152509c2e310a2 0x134447c864503e2 0x19920f8c4a10afa) (w 0x15f6291825304a2 0x282a322c49908a9 0x235c4b04a0b88e6 0x2856276820491af))) (q (q (w 0x285e2ee86051069 0x97250cc24f0929 0x304454425d82ea 0x206e40d888a9153) (w 0x97a08ec3e70239 0x185c3fe88371092 0x6fa1f3c30b0c2a 0x22bc12f405780ae)) (q (w 0x1e5250dc24f05c6 0x11cc4e94a1d80be 0xc9e241832693a7 0x263a2d2c5290b49) (w 0xc7c3c3498f8a5e 0x1e1e29489c8863f 0x18321acc47d06b1 0x14dc226460d8916)))) (q (q (q (w 0x22ee29a88ba889b 0x251a051c0ad0145 0x14d419f49478a6a 0x21e0078086867f) (w 0x223a13ac4af04e9 0xc741bf488f895e 0xdfe297882c863b 0x112a2ecc0b70bb1)) (q (w 0x11b446b444b88e6 0xfe0bd803e905b 0x250246bc7a113dd 0xb1c17b49418a6a) (w 0xcfe158833e85ef 0x21a012c5390049 0x161c10c408786ae 0x160623985809393))) (q (q (w 0x235a225c5390895 0x148c44d48d78f02 0x137c41a89150d5e 0x574112893c9137) (w 0x254c08086bb00aa 0x9bc05e860f01c2 0x1f4a070c8d10322 0x8e248ac49108fe)) (q (w 0xf1c3cd493d883a 0x100434e49ef878a 0x1fec302893c943f 0x1bb414a80c88c0b) (w 0x180c41b849504be 0xb8c29e879f0bba 0x1d243ac853b049e 0xf1c4f785410e72))))))))) (q (q (q (q (q (q (q (q (w 0x21142ca803e8193 0x9ec1de89e6807f 0x1fee0cd86030cb2 0x7be2b581ef0635) (w 0x1d243ac8a0b140d 0x24f61e385410e72 0x226446986af1001 0x1c142ee80d5083a)) (q (w 0xa5418a82f905b6 0x137c3fd883704be 0x11ac3cf87a50336 0x14ec127853d03e2) (w 0x1c8c3a4879d12f2 0x24f43ac87390eda 0x324402879b0a82 0xc22064c3c5078e))) (q (q (w 0xef423241f18c2a 0xef6301865904fa 0x1c1420e81531425 0x135414a82d101c2) (w 0x66c17189490dda 0x279a070c3c70e72 0xc2c1dd8615108a 0xa5426f82271136)) (q (w 0x38427c84510f4a 0x1d643cf82e30336 0x14f42a083c70e72 0x27bc2bf854d08d6) (w 0x1db439181b881c3 0x32416489ef01c2 0xb8c30240c9878e 0x10fc1ce86ba81c3)))) (q (q (q (w 0x1c1450d842b0456 0xc72070c0e1054a 0x15541e081810656 0x263431d8263076e) (w 0x1aac2d680a30c66 0x14ec1d486af0d52 0x107406a8443049e 0x6040bf88d685a3)) (q (w 0x25c4131431d82e6 0x155c447831d12c2 0x234c168857b0aaa 0x107417781f9045a) (w 0x1c1414a891301aa 0x3843b6821903de 0xfac2038a0f06f6 0x110c50f869d09be))) (q (q (w 0x1e8439189f3049e 0x272c110846b094a 0x15fc2a689f5140e 0x1d240a6853b13de) (w 0x25ac1e283c70592 0x150404440e18192 0x32407080898da2 0x3261e383cb078a)) (q (w 0x166a070c42513f9 0x21f210cc2fb1206 0xe7c1b9850b09e2 0x1914229818d0662) (w 0xb2626885830932 0x48a168c9af01fd 0x324500431d8b8e 0xcae40d830c8193))))) (q (q (q (q (w 0x16fa0a1c2150285 0x48418843318aaa 0x102c16980308243 0x2c605886d08063) (w 0x89c0cd87470241 0x1ce437687a50f3e 0x35c13d412185c6 0x93c2c0819b00ba)) (q (w 0x1e7c23980af0172 0xf2c3d0879d0e92 0x1d6439c83b5078e 0x1761e385410a7a) (w 0x35e3a280b70dcd 0xdce37680b70e91 0xed63a780b70de9 0xeee3a680b70de5))) (q (q (w 0x2c202ec05d0191 0x174018894d078e 0xc606489ef0156 0x1db202ec2e3142d) (w 0x1e7c3d2805d141a 0x104439c87590e92 0x102c4d58541087a 0xf1c1b9857f0a7a)) (q (w 0x1764f780310192 0x9bc3b681730241 0x13e40dc846b0eb2 0x150441988d90a9a) (w 0xf1c018853d00ba 0x27bc06480ab0afe 0x27fc16a40319402 0x2c633b860680bb)))) (q (q (q (w 0x27ba090c5db0fe5 0x1d2405b82210afe 0x3241e283c7029a 0xf1c04440c98062) (w 0xc406483cb078a 0x19e439c40319402 0x224243873c8113 0x256c2bb40898cf2)) (q (w 0x136438a40c9923a 0x8861e48030829b 0x1e7a1e0c87d0ad9 0x1f1a228c48708de) (w 0x1146228879d08f6 0x1e7a229c0cd12f5 0x25226cc7a508ea 0x516089814506a6))) (q (q (w 0x20e2158083029d 0x5121a9c20903b9 0xab42f8414580e6 0x94412f429d853a) (w 0xe0629c8380855b 0x13c616685870ad9 0x220a08bc117002d 0x2522bbc2ed032a)) (q (w 0xe7c479457b80fe 0x166e2f9866e8b03 0x22d22e3c8af1169 0x82c4894605849e) (w 0xe0231dc3190636 0x19542f385ad124e 0x11cc0bd844b1056 0xe060cd824f0a72)))))) (q (q (q (q (q (w 0x13620c1c19b0305 0x1d5c1d3444b9362 0x1e9423c879e89b3 0x11dc39f466f922a) (w 0x1cf633787410e72 0x7f201bc2c9006d 0x5ec43b85e70336 0xb9410b831083fb)) (q (w 0x8de11b81dc8593 0x1c5a39fc19b11b5 0x83c489474191de 0x1ac04c831b0632) (w 0x4fc33047458486 0x2c008816f02e2 0x121c379413f802a 0x1bb424686f682e3))) (q (q (w 0x1dd423d876c8cc3 0x1dec24087728def 0x1d3615289c08e8f 0x1ac23a7c2e50615) (w 0x63a0b2c15f02ca 0x1a242a5418f908e 0x1d444a387768d13 0x12c423e892e8ea3)) (q (w 0x151c3b147758966 0x6544eb48018f62 0x25ac2cc862a900b 0x10ac1c4843a9037) (w 0xbb40cf88028713 0x8fe15b823e9007 0xade48f88a111e2 0x1e9a105c20b11d9)))) (q (q (q (w 0x20ce36e882b87ae 0x211e3cc83d70da5 0x1b42457c4010879 0x235e1ec88b587aa) (w 0x1d9c127890b12f5 0xd5c46a84d891b3 0x55435944d986a2 0x108c45748ed82c2)) (q (w 0x1eda477c587115f 0xf643db40318062 0x1c9a479c5410da6 0x136422049038442) (w 0x23bc39385870802 0xbcc18a44d98442 0xbce49082c70316 0x20aa477c64d1199))) (q (q (w 0x245629f890b87b2 0x15d2490c3291199 0x235c36e492f8bb6 0x23ce11088f2927b) (w 0x12443d34915922a 0x245436e495b8fbe 0x2552479c8f30a7e 0x161c0a680c9006e)) (q (w 0x53646b88f2806f 0x282448780eb0861 0x11041d389891226 0x13642c3843d070e) (w 0x13660a6875711aa 0x1364345c68b1205 0x235624b87b689b3 0x2152479c5410442))))) (q (q (q (q (w 0x161c345876b05e6 0x23cc075894a85e7 0x1a2c3b5875705e6 0x161c0a684d90816) (w 0x32c0368102829b 0x1d9c50587cc85e7 0x13663a187530faa 0x1e7c177819b139d)) (q (w 0x1d643a487390e0a 0x1a2e39e852d07aa 0x1366256845709b2 0x228a39ec0ab0066) (w 0x14dc05b86e502f6 0x1b9434587528dcb 0xdcc1dd83b50652 0xb422b84d901ae))) (q (q (w 0x12b439e810300aa 0xbcc00688e30a86 0x252c07280e901be 0x5342c3853f005e) (w 0x35e200840b080e 0xbce1c280130689 0x27c41b9c3d5141d 0xeee2008407076b)) (q (w 0x1d9c256c3d50eb1 0x1a2e1ea874889b3 0xdbc2b446e58ea6 0x263c05b89c306df) (w 0xdca39ec295059a 0x1a442d6873d1312 0x1cf62c383870e66 0xde39e80370111)))) (q (q (q (w 0x14fc01b836f0d25 0x10f421183870882 0x14fc0a684d90b0e 0x14fc06b86e5006f) (w 0x110408383a10113 0x161c21e8423070e 0xe741dd4037806e 0x10fc21383b481af)) (q (w 0x100420385870a7e 0x14fc06b8088820f 0xde01b8107006e 0xed4044c42712d9) (w 0x15b41048401049a 0xcdc47c83151312 0xdc4f18855058e 0x1ea01bc5870a7e))) (q (q (w 0x18ec3c183a1136a 0x40c16589130e8a 0xc6c18c813f109e 0x161c046824300d6) (w 0x161c20388fc81af 0x41c1b98692820f 0x41e2c388af0a7e 0x4fe23584570d71)) (q (w 0x82612785af0e65 0xf0c066813f095a 0xeb4051424d85b6 0x173447f829d09da) (w 0x15ac25d84ff0cf6 0x1f5426f819f0342 0x1f641e180cd0a86 0x13fa051c1510fbe))))))) (q (q (q (q (q (q (w 0x15ac3ea84bb09be 0x2c413f42918522 0x1f7c12780a30522 0x1d9c36287110df2) (w 0xf0c066896b049a 0x1b9422b846b05b6 0x35c17b853f029a 0xbc20583eb06f6)) (q (w 0xf0c072838f070e 0x7bc18d8215062a 0xe14471834d006e 0x161c0838427087e) (w 0x6c39280330156 0x3a401b891306aa 0x10fc1c283c301be 0x28e08384270b0e))) (q (q (w 0x1bf409f82ef0411 0x5bc38c87170e6a 0x71a058c3c3019a 0x1c94019822d0416) (w 0x2c41aa80a300d2 0xf0c07280e901be 0x109c21f802f070a 0xbdc083834d11c6)) (q (w 0x161c29f814d006e 0xbc1ec863c805f 0x28e1ec86ca806f 0x972058c2bb0231) (w 0xa3c16c40d7855e 0xfb41a541078256 0xb8c2a788c28233 0x4fe1e4876e8257)))) (q (q (q (w 0x89402d886f0381 0x826153830a83df 0x240a105c40306bd 0x7544d4422d8a7e) (w 0x60a0eac1db02de 0x1ca20c1c5dd1272 0x60c38a8a05079a 0x1504317418385c6)) (q (w 0x76e008800b002a 0x7520c1c1830e45 0x75629f87270442 0x1c9c309818303b5) (w 0x440ea86490a7e 0x1cb20c1c0150016 0x1cd40c1824d8a7a 0x17740d081de8307))) (q (q (w 0x22642d6887101a2 0x93c2b086a30c3e 0x18c40ed82e30a9e 0x1cdc29a82a70a7a) (w 0x128422a84bb09a2 0x1c740b781830e56 0x192429f87270c26 0x2c008873503aa)) (q (w 0x8b439b40d1802a 0x1c7430981db013e 0x4439a81d50c92 0x34439880150016) (w 0x34639a824d0d92 0x183a0b7c4d10c89 0x54005818387aa 0xb8c31741d58022))))) (q (q (q (q (w 0x77e204820a83b7 0x14a42a788070ae9 0x8b631484208417 0x12068c1d501a1) (w 0x2be12780af0172 0x2e60d0833908cd 0xf0c045838b0291 0x93617785dc8117)) (q (w 0x201a12ec3850689 0xb1c3a0427f8a5a 0xf1c307428f8e2e 0x2c00a853f0e4e) (w 0x2e0ea87350022 0x4634387f10b49 0x17ea00ac259051d 0xfe12785f5007e))) (q (q (w 0x10f20eac3d70c1d 0x1ffc27e428f86da 0x12f423684df0a9e 0xb8c323899a8523) (w 0x210a14ec5290a9e 0x137c10542bb81ca 0x76a16cc475058f 0xfbc2b141db8a8e)) (q (w 0x93c153897485ef 0x11d413f8834866f 0x14fc2a187950c62 0x24a413c43398822) (w 0x1fcc348851f1132 0xc9423a827f1316 0x1a4a13fc3390016 0x18bc318827f0a7e)))) (q (q (q (w 0xd541a785470a86 0x76e0ed800b06b6 0xbbc38182bb0b65 0x151c29f862f0f2a) (w 0xd3c1ad8355064a 0x75431e427f8016 0x11e439f41d584fe 0x120443d844484ff)) (q (w 0x18c219cc4f708d6 0xc8c19c8543058e 0x2c1a7835b06aa 0x188429f879503aa) (w 0x76c01b877883ab 0x2c1a7835b06aa 0x16cc0ea853f0f2a 0xd541a7853f0f2a))) (q (q (w 0x152a01bc00b06b6 0xf1c3d940118022 0xd6c1a78355006e 0x16fa01bc60f0016) (w 0xfcc15082b30236 0x10ac043411b87fa 0xdf42728810810f 0x105c08d869a83ab)) (q (w 0x1fc425e854f0b4a 0x19dc34287fd0d0e 0x314316411b8d1a 0x39c31641db817a) (w 0x17c31642a181ba 0x1a431642b380ca 0x66c42d42c780c6 0x14d415388888647)))))) (q (q (q (q (q (w 0x4bc16b81348673 0xd7e2c4866285af 0x206c40c83830ae9 0x8c05680430ffa) (w 0xce444589750c2a 0x93c4288699061a 0xaac29a82e30a9e 0xce621484128047)) (q (w 0x26ca1b7c15712ed 0x2404181437385c6 0x18042b042918522 0xc6c18c829505b6) (w 0x14c425e8291042a 0x14fc3a542918a9e 0x102403c43038e92 0x23243c4407986a2))) (q (q (w 0xed6173886a870b 0x209a1ddc3fb0556 0xf36272829b0552 0x95c28b83af1339) (w 0x66c3c88384875f 0xe163c4865f1132 0x11e4171819b1135 0xfce171838487db)) (q (w 0xff644c865b0ab1 0x7ce285823503e5 0xe5635183950d2d 0x144a210c2551009) (w 0xff435541f383e6 0x12721fec5750d5e 0xc0c3a9442b8b16 0x8d448988f88607)))) (q (q (q (w 0xc0e3458302846b 0x137c42287fd0b39 0x119e29485a6888b 0x8d224ec8071069) (w 0xcd423042358b0a 0x142e3fb85ea89ff 0x2172289c8ef0ce5 0x1fc444e45178a52)) (q (w 0x144c27e456b8c9a 0x267a289c4df08da 0x30403c456d8906 0x30c36840798012) (w 0xd4a2c3c7490dda 0x1eda0f6c28d03da 0xdc313428d8fce 0x16761ea87a486a7))) (q (q (w 0x5222d2c8d71065 0x1c122d3c113084a 0x16be3d48799117a 0xd4a2d9c3d50ed9) (w 0x1b4a05fc0bf018e 0x151c24b46018442 0x1afc0ab87088c27 0x3244ad87428c43)) (q (w 0x27ac266816e8193 0x264c432416f89a2 0x19aa266c51f0a2a 0x119c2b081ff06d6) (w 0x158c1ef854f0a52 0x1fc4348861f0a9e 0x152c34287fd0d0e 0x82c3df83830a52))))) (q (q (q (q (w 0xc2c0f1856083ff 0x179418541e38552 0xa822f2c2e30556 0x540dc42a181d6) (w 0x6e629a8552802b 0x16e2058c2f50161 0x25a404f42f58a66 0x13c620584f0813f)) (q (w 0x26da2a9c5371241 0x14d406b45b98a6e 0x166e258859a81af 0x7f215bc58f056d) (w 0x120408d41fd88e6 0x5460a888fe8237 0x63a057c96b015d 0x11ec3eb418f90ee))) (q (q (w 0x11ec3b046278f52 0x28443b146298eb2 0x1d42259c4b50966 0xd342074631895e) (w 0x1bb423d86f48c77 0x191600683528c7b 0x1e6a323c113021e 0x151c317464987a2)) (q (w 0x4fe09f877c8c5f 0xa26144828704f1 0xfc010801d0a4d 0x66c0128881037a) (w 0x760bd8443049e 0x1e7c14a879d13ea 0x10ac450835f08d6 0x162439c872312f2)))) (q (q (q (w 0x21844268874804b 0x1d64127819b05c6 0x153c39c879f0a82 0x943b682a70b12) (w 0xef2012c8eb0a6a 0xfec15585630fe2 0x234422189590b0e 0x11ac299819b05c6)) (q (w 0x1d643b6879f0f3a 0x20c429e835f0a9a 0x943a48541056e 0x1ce42a480f70e46) (w 0x1bb2012c5890a9e 0xb142f8862b11ba 0xcf43b684ed0b32 0x113412a84650b5e))) (q (q (w 0x1934305865d0d5e 0x181c44c84e909d6 0x107445f88d30c06 0xebc38282ef01aa) (w 0xea43d4854f004a 0x11ac29b84430442 0x20c42a6879d0336 0x16241af87390a7e)) (q (w 0x15243c087a1140a 0x15240788830804b 0x3c62a6846b01ab 0x66c30482210f51) (w 0x153423580f10e72 0x943d285491062 0x61c117417b8e92 0x354235846d0f3a)))))))) (q (q (q (q (q (q (q (w 0x14f43cf85890f4a 0xb401b40d58e92 0x161c13489570206 0xa54155891b0b46) (w 0x16343b6874901ee 0x16243d2857f0f52 0x1e7c1b989f4806f 0x1ce411380370a7a)) (q (w 0x1db43d487a501aa 0xde2c6857f0b12 0x1a5c1ca83bf11b5 0xa541fd84190bf2) (w 0x84418a86ed1222 0xb6c171876d058a 0x137c2a7853307fa 0x8843d287050f52))) (q (q (w 0x1e7c0cd802502f6 0x1d6429e846b0e72 0x1504418854d01e2 0x1e843918549006e) (w 0x2382012c7490f02 0xce201bc429051e 0x39415d8101009e 0x3c61d2893e81ab)) (q (w 0x1f540bdc3d50f3d 0xe74213843a8423 0xa3e11087ae84d3 0xa3a19cc3d70f3d) (w 0x10fa108c2110a7e 0x12a2147c43d06da 0xf1c3d4433d873e 0x2264356850a86db)))) (q (q (q (w 0xdce171865f0cba 0x10c21cac53f0f1d 0x10fc22083e50c76 0xef626f8384875f) (w 0x44e089840307d1 0x24ca1dfc3d50f51 0x5e417f43e5844a 0xfa61ca87e285ff)) (q (w 0x20fc1b7441d877e 0x118a218c2e10a96 0x25d2231c4e3032e 0x8da232c29b04aa) (w 0xfec2f242378482 0xc4c264446d8a66 0x87e29882a9043e 0x19a41a584cb05e9))) (q (q (w 0x1d603a88b085eb 0x1a7a189c585062d 0x9f2013c021004e 0x66c23e8593126e) (w 0xc5e348889905c6 0x12a617081570d9d 0x1eaa1c5c38b1375 0x1ea1e7c799079e)) (q (w 0x83c3c1809906e2 0x1ee32082c303da 0x1cec3d781730b61 0x90c29e826b0f6a) (w 0x10743ad82150492 0x163400a85410636 0x1c9c16d807b079e 0x2f415980c50186))))) (q (q (q (q (w 0x23042c683ce80f7 0xc6203dc72700f6 0x7b62c58315047e 0xa32107c4b711a9) (w 0x83e107858f0b16 0x2dc11fc2b1131d 0x92632083028487 0xa3620084070f65)) (q (w 0xff2161c367112d 0xd9e171819b099a 0x1e621b8c633076d 0xba42cf44b787ae) (w 0x212a266c55704aa 0x95c21044e38b06 0x8544ea801c8843 0x155e012835d0a72))) (q (q (w 0x15242ab89ef1061 0x1ce4235842b0f3e 0x1534250879d094e 0x1e942a087590b16) (w 0x1b441e588308857 0x44a250c42b0a92 0xfec42b4113884a 0x90e29782430562)) (q (w 0x52e0a5838d028d 0x1bba1c6c6890a2d 0x12c14144258792 0x151c3cc404b809a) (w 0x79c12d45578792 0x16fa0f3c2af0a2e 0x1eaa178c2eb05e2 0x53a28bc79b078e)))) (q (q (q (w 0xe84220405380a6 0x15c620585708b17 0x17ca2cfc3c70eb1 0xf1c3ce45af8552) (w 0x16fe061894c8b63 0x1ee22f2c2e707cd 0x32304c76f0d2a 0x11a2305c4090806)) (q (w 0x1192234c4ef0682 0x25e43d542dd85ba 0x2be02180ae88cb 0x17e4351889912f6) (w 0x14ec17184350082 0x2bc13b4041854e 0x9f2057c24f04f2 0x10864b582790842))) (q (q (w 0x6da21ac2210edd 0x171c26541b7849e 0x21cc33381cf042e 0xf7c1b583830bde) (w 0xd220e7c8190aea 0x229418141a5834a 0x1f740e789468693 0x6dc35186af0bf2)) (q (w 0xa9c127896b0a9e 0x39441141cf8a6a 0x156c17181ce8997 0x103620687f4839f) (w 0xc92277c0e501fd 0x1bba192c60b098a 0x19122e3c76f0556 0x1314201860b8026)))))) (q (q (q (q (q (w 0x5c30544038812 0x162e2c588e70112 0xe9a305c3cb0f31 0x1c323812f00e6) (w 0x18ae2728274825f 0x172a31dc2b11209 0xa444e545cb8796 0x9404f876d0b1a)) (q (w 0x27d43cf85cb0da2 0xe5629e83950f4a 0xe5429f82210f31 0x16341484395940a) (w 0xcde17183368b97 0x88c260817f1059 0x99e133887082ff 0xcb619681810a4d))) (q (q (w 0x1a1444c87fd0a15 0x138a285c2e30d22 0x30c18144e3873e 0x139c42085028187) (w 0xb3e16783028a4f 0xc0a162c2c50605 0x9bc181426b84d6 0x6260c4830284df)) (q (w 0xc0a136c26d0605 0x31c181427184e2 0x32e12c80ca818f 0xc0a05ec0bd0605) (w 0x61418140c5818a 0xaf615e8302830b 0xc0a0c3c1870605 0x634181418b8316)))) (q (q (q (w 0xb4e1698302831b 0xc0a284c5090605 0x247c18146418f16 0x191e47a83028c8b) (w 0xc0a32fc8a70605 0x2344181466390fa 0x19a648383028ccf 0xc0a077c0ef0605)) (q (w 0x1a0c18141f583ea 0x135626a83028cd7 0xc0a339c8790605 0x269c18140a98152) (w 0x17fe2ff83028d07 0x17a2290c5210605 0x10dc18145e984b2 0x168e2d18302886f))) (q (q (w 0xc0a344c9490605 0x54181422f845e 0xf061e08302802b 0xb5a15bc2b70605) (w 0x256418142d784b2 0x18c612c86308d17 0xc0a12cc2590965 0x1b8c18140bf817e)) (q (w 0x7b60f683028967 0xc0a0edc1db0605 0x16fc181407b80f6 0xe8e1d1809a8607) (w 0x25ba2dfc58d087d 0x17a44ab4695849e 0x107c20d82f08d37 0x1fa41c1822c85e3))))) (q (q (q (q (w 0x752116c54f0aea 0x1a3433b86850ffa 0xe6060803883ab 0x222234fc17504b5) (w 0x14f414b87b70a5e 0x5ae3d887af02d6 0x1fcc28a899704c1 0x10c0e3817302d6)) (q (w 0x21c44bd8193019a 0x1ff43f7824f05c6 0x7820b5c06b036a 0x13f44ed82871082) (w 0x1a1c3f8838d082e 0x2044105868d0cee 0x152c1b186850ffa 0x1eda0e3c54f0a52))) (q (q (w 0x6fa0f0c4970a82 0x1af402d83990cea 0xc6415c82150466 0x11e41fe82db062a) (w 0x137c393873b0336 0x8cc25284648467 0x153c14887ad0f32 0x10cc37784f10f72)) (q (w 0x1d6c2c6853d0f5e 0x2692119c7b703c2 0x24ec3c442878a5e 0xaf413842b98336) (w 0x81c1068098857b 0x14cc48240998c82 0x8362998562840f 0x1aa43f8854f040d)))) (q (q (q (w 0x170c13d42078fd2 0x145614d85ae882f 0x15e402805709d9 0x14c446688cb0ac9) (w 0x836155820c89db 0x18422b2c54f0c39 0x16be42282770a46 0x170e34886851132)) (q (w 0x1da21b6c22106d9 0x28a30ec78f0a8e 0x28e24b814d005e 0x187405186130eb9) (w 0x1d542a384348147 0xb94176861d0146 0xcd422f88948147 0xbb6299863a829b))) (q (q (w 0x1be221ac19b0b85 0x151c3db4425884a 0x9ea22fc3c70ece 0xe1a0ccc19901a6) (w 0xd361a68357081e 0xd5e47189f10881 0x1ed21c3c2e30779 0xef62bf85890c12)) (q (w 0x1ed41278229082d 0xd7c13780cd0336 0x11fc0f080ff0eb6 0xacc39d87990d7a) (w 0x154015802d00d2 0x2429e87af0f56 0xac417c87b88013 0x180c41b825f052a))))))) (q (q (q (q (q (q (w 0x271c39d819b04f6 0x93c29e87af0e4e 0x1ee42ec87b484f7 0xe544e48a050652) (w 0x1eb42218a0b0e76 0x14f43d7872704f6 0x11ac0f0875b0b1a 0x1bbc29d843308ca)) (q (w 0x3d405580c103b6 0x7844748103019a 0x115a07ac0070ede 0x50c133427b894a) (w 0x15043ad84df1436 0xa9429d827b0f5a 0xcc01a81db0dde 0x3d400380ab0182))) (q (q (w 0xe5450287b508ee 0xce081853d0f5e 0xa9c37785710f71 0x1d6a01ac295054a) (w 0x89c50d81438a82 0x14ec152835f0f6a 0x1e6213dc6ef0156 0x1f2c2fd86510c1a)) (q (w 0x76c377827b0f5a 0x1cec08180ab0182 0x14f43d780f50066 0xca44514033800e) (w 0x1d6c137810d0a72 0x15429e87af0a82 0x1a439d802d0056 0xcc00487ad0f32)))) (q (q (q (w 0x844e940098866 0xfc2ca8651037a 0x12ec01a86050bf6 0x50c239819b0702) (w 0x1ebc39d810d077a 0x8618287ad0a7a 0x1ebc502809f0f69 0xce2a0875b0a7a)) (q (w 0x1af412f80ab122d 0x144c32a822b0b5a 0xca423885390aa6 0x18dc18f83b6806b) (w 0x286405b85fd065a 0x102c14686ef06f6 0x12ec25f856907d6 0xfe12785390f62))) (q (q (w 0xc1c2d6816b0d79 0x195432582150456 0xfc2a98513006a 0x99c0bf81a1033e) (w 0x1ee42bf832909be 0x15043ad824f0066 0xe5450284710f6a 0x1eb422185390042)) (q (w 0x863db853d0f5e 0x1ff43f9892d0661 0x87411183910726 0x154c28989810c96) (w 0x11c422183290a6e 0x15fc0fa403389be 0xa5401984bd0f72 0x14f43d787850f62))))) (q (q (q (q (w 0x28143da83950f5a 0x15b43f685b8806b 0x245c13786bd02e6 0x137c1ca84710886) (w 0x28143da853d0f5e 0x231c0a9831c807f 0x76c4a887070fca 0x7e41bd803f0156)) (q (w 0x1bbc33183eb051a 0x15fc34481f50ad2 0x12f425f84c10f72 0x1c9c3d880330976) (w 0x1eb429e87af0f0a 0xd450287b5072a 0x137c3da403385c6 0x14f43d78589070a))) (q (q (w 0x187c10a830e806b 0x21c31c85110e0e 0xfac14683b70736 0x110201fc6ef0ad2) (w 0x7c207ac5070ace 0x1c1c3f7821502a6 0xe6c04388650a22 0x15a401f828d0a4a)) (q (w 0xb8c26a829501ea 0x1ed437785370336 0xfcc26e8329070e 0x224201fc7ad0e76) (w 0xfec43085f90a4a 0xca401f87b90b8e 0x76c01a854d0f32 0xc0c34586ef0156)))) (q (q (q (w 0xcc39d819b0a6e 0x2429e87af05c6 0x840a183050f5a 0x14941b840218f6e) (w 0xce3c482b90cb2 0x54412a85ab0b6d 0xcc27484db118e 0x1ecc0fc84c707ba)) (q (w 0xa5412484ed11ba 0xca41fd833d0d7a 0xebc055807b04d6 0x1c1c0c882db069a) (w 0x19140f6873b0d16 0x1284377820f056e 0xa442a782c50f6a 0x1ec400a87b90a62))) (q (q (w 0x110c00487850e4e 0x163429e87af0f5a 0x119423581e10eb6 0x12e41ae40338866) (w 0x7629c873b003a 0x98c1938181063d 0x203432780b9076e 0x17142e488450c6a)) (q (w 0xfac146837b02a2 0xa5448981f90d3a 0x1ac0e286bd0636 0xca431680b70b82) (w 0x272434d82330e0e 0x172c26f87b909e2 0x741ca8a050f6a 0x1ec40198539049e)))))) (q (q (q (q (q (w 0x14f43d787850e4e 0x1d6c2c687ad0012 0x1dbc232846b03c2 0x763db84330042) (w 0x1044281838f0b7d 0x177c2f3827f0cf6 0x8540808055037e 0xb6c177831901b6)) (q (w 0x1634004854f07fa 0x1d6c0cd846508d6 0x137c39d843303c2 0x23c2010c53d0f5e) (w 0x237c05882cb047a 0x97c25c81be8067 0x180c30388370b2a 0xcc38382ef0bba))) (q (q (w 0x18b42e0805500da 0x1a6c12780b70a76 0x1ee400a84f10466 0x11ac0cd87b50042) (w 0x1634232875b06be 0x14f43d7872703c2 0x1edc00e80090866 0x260c2ed40098e76)) (q (w 0x5617183fd0a3e 0xd7c3da866f09be 0x1ebc2a0875b0336 0x19742ed40218a7a) (w 0x137c019c60707fa 0x22e201ac2e310e2 0x1cea01fc7e5104a 0xff2010c76f0042)))) (q (q (q (w 0x8203dc19b05c6 0x263db801d0012 0x27c34182c70a11 0x1d6c3b7857f0f72) (w 0x15043da84650a9a 0x740048a05094a 0x1edc29e87af0866 0x1042d4825e8013)) (q (w 0x761fa824f054e 0x1772010c009079d 0x40a019c19b0066 0x125c01040418186) (w 0x11412b80d88163 0x11f421a886504fa 0x17b42cd85bb0336 0x2e617186911132))) (q (q (w 0x5e429184630cfd 0x36e12d825f02ea 0x261a07ac18b04e1 0x14fc3a1410d8a5e) (w 0x1ce41e383d50e76 0x11e02381a28287 0xc2a0a8c2970559 0x5ae11184fd03d2)) (q (w 0x13ea0bfc3fb0419 0x2cc05741818722 0x149c0fd85da815f 0x1a143fe884509be) (w 0xd2a059c68d0cee 0x1fe20c5c41b083e 0xbb20c8c8830086 0x147424a819f90a6))))) (q (q (q (q (w 0x1a8431b83b70a4a 0x6f620384d28347 0x20aa0e2c02f092d 0x2442341e18a7e) (w 0x108c34941e98442 0x7a4017883283db 0x235c0f4c1e90a7e 0x17c20e2c1e9038a)) (q (w 0x1b4a02bc96b00ae 0xf5c30041e98042 0x7c4110800883e3 0xd243ca4009892e) (w 0x1cd40d386410b46 0x31c25941a7835a 0x1e520d3c1a701da 0x24c0a1806700c2))) (q (q (w 0xc2030c215044e 0x1ff4090403181ca 0xbda033c4df108a 0x14a44dc40938aa2) (w 0x6b602d83e48243 0x5e406d819d0141 0x96c291825104a6 0x154a050c47f04be)) (q (w 0xf243ad40db88e2 0x7c603385de833b 0x211a07cc0f906e5 0x7ee2a481f58042) (w 0x1eda106c3990c7d 0x2dc0d1420f87aa 0x107c03e81408347 0x5060fd88d480fb)))) (q (q (q (w 0x1f0c10ec3d50f35 0x7360e681428467 0x1e5211ec02d04dd 0x183c2ff853f07aa) (w 0x92605886670bfe 0x8ce058853f0465 0x1faa0c3c1870285 0x1d641fd854f10fe)) (q (w 0x14a41ea87050b0e 0x1c44177820684a7 0xa5412987670df2 0x150c3ea42078a7e) (w 0xe6413284df04a7 0x50c3ef80c90452 0x150c0f942298f4e 0xd1c1db41f388d6))) (q (q (w 0x9dc29185250c22 0x177c31987ef108a 0x5cc0cd81c10bc2 0x2ac2a1826b0faa) (w 0x30c37c83fb0a66 0x110410a837703e6 0x8a42c786530636 0x1e9c3b3871105de)) (q (w 0x17c02a853f0d8a 0x109c00982070286 0x204c20884290846 0x4042a380c300c6) (w 0xbc20e895701d2 0x150c47b41f381ee 0xc5416d87bf0453 0x10a410381430b1e)))))))))) (q (q (q (q (q (w 0x30c03188130822 0x255c07481010a8e 0x7cc07b802f083a 0xd64177870c840f) (w 0x50c02a85430f7e 0xf54488425b80c6 0x1a442f384ad04b6 0x14a410380c90a96)) (q (w 0x1044214814303e6 0x151c409805f00c6 0x14fc017841d0202 0x2c412480e90466) (w 0x7ce05e826e8193 0x1bb2103c3d10191 0x14fc4b1417182e2 0x2c406482070467))) (q (q (w 0x81e05e826c8193 0x1e52124c5210d89 0xde212dc0df01d2 0xb41a942638976) (w 0x92016c9570206 0x322132c0c9078e 0x3244f782651406 0x18e03181428193)) (q (w 0x99629e83c70f3d 0x209a133c5410b3d 0x8542b184190676 0xc5418c80d7052a) (w 0xba441b87f104b2 0x50c01987fb05b6 0x25e42c6839508d6 0x9cc1d4853b12d6)))) (q (q (q (w 0x153c1cb84df049e 0x99c06483c70856 0x8212cc9ef04ca 0x152412c80218a7e) (w 0x9641b6802084b3 0x72c0a140218a92 0x10bc21683648397 0x9be1c1859a84b3)) (q (w 0x147c424827b8bd6 0x11dc24687d4851b 0x5740a986b28523 0x92612487948567) (w 0xade321815f0031 0x57e0af81590dc1 0x2f400c81530e05 0xf2438342b9818a))) (q (q (w 0x57403286b2858b 0x1ac2163c6e10e06 0x54c0ab801900ca 0x255c08180dd058e) (w 0xacc212401981fe 0x4042a3805f0a82 0x6600c82b9014a 0x29635e83c90d89)) (q (w 0x17c2a0842502ba 0x40400c808701aa 0x1a4a043c01901c6 0xd6c2a081db0792) (w 0x2f41a783550c5e 0x3dc0688273018a 0xc1400c808713ee 0x6406189f68033))))) (q (q (q (w 0x12c32f82fa810f 0x76e06180fe81ab 0x55c12442b38032 0xf2415042498e22) (w 0x2940ab82c48543 0x150412482a100ca 0xacc07580e701ba 0x640618103010e)) (q (w 0x190c0ac87028033 0x14844d68620810f 0x38c07380dd010e 0x8f407d40878032) (w 0x190a052c087018a 0x30c07d80d51166 0x3fa068c0f701a2 0x254c15b40d5810e))) (q (q (w 0x1afc06a80bd01bb 0x1c2406886f102ba 0x2940438019060a 0x57c06e816481a3) (w 0x29400c80c3017a 0x29604380d101fe 0x54c0ac81db0de1 0x6600c8087014a)) (w 0xe842bd408791ae 0x20c0a38013024e 0x1fc0898281009a 0x9b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,421964425521710937570674693505602948218884),(4,139103322161225),(5,163),(6,119860593524869),(8,4612231017761222754396),(9,119860593524871),(10,4058752127206559244326),(11,119860593524883),(12,824242848810827809),(14,309520072249169588576273735704),(16,16711688345),(17,37782842865465004040388637),(18,1121520012541624372),(19,36574286156379930770087941),(20,936845489248256133),(22,1080954630547079314),(23,1139534415212847257),(24,9335169481426064302200),(25,33249297426074484062199849),(26,34155991790787105210671142),(27,1153045214095057055),(28,59243416400322270162124933),(31,19647258425753688349073437),(32,86321931550772),(35,262464748901864310168371920935),(37,104465886683271),(38,4563995297354524035242567169876103),(41,8191250689517163757703),(43,3300654586387551407578436753094382396029157380),(46,67102467358088673296040078),(48,5030399104025886063096356072333361),(49,84121834545192),(51,15237519568823499866150),(58,8892267487368790024334),(60,8301958157964865118341),(61,36876296250373396387782697),(62,86441110967250403264249873),(65,8301967182756440096913),(67,824225256624783393),(68,1153045214095073425),(69,67103315804720627518144646),(73,1711436585662898236),(76,515040184249637175666559483956),(79,4612194981814492127285),(80,32704533607949322257717609316852706240407930216468),(81,558512880690389039),(84,968358592548855860),(87,93694924139367856106356757),(88,14362550358),(89,13909353995516412297263),(92,2311093828806945619470829106257066924936480872837056544792),(95,1080950232232017972),(97,86321931657268),(98,84122639835188),(99,86321663090740),(100,12953264180),(101,702643465285042229),(107,11363757328498919055401),(109,1603340847884836937),(112,9150598493085333971064),(118,9150409306713055330424),(119,968361341596360756),(120,8892344049661161619596),(122,1031427680371900468),(124,108505150886873399094878217),(131,9298154414233064145051),(134,93091752515155400356765716),(137,123709756268701),(139,8191345273908451582099),(140,1010196854899879905402200621122),(141,933444573017660715312148398109),(142,1004404982089474194),(144,37783396443433098956496925),(149,37783101282017120587538480),(151,4868323061667661521312784332259461),(159,136353804714048),(160,1753174),(161,1376296),(162,557121078272726585324201902213),(165,932349587141902486),(166,767589927672524290240012599351),(168,11363716802699946532884),(180,10773348923201055662084),(181,911220587149068666456068571181),(182,224307217989731),(183,1139543212379906269),(184,1026906485068472348),(189,15436030054),(191,1711436586065338397),(192,111225344864161882050256969),(193,80273342496889),(194,92919806599220),(195,125905154768936),(196,95118292983860),(197,15053020597939398524959),(198,125905155432500),(199,520010609654045720836650860347833543065631),(200,1396149973036736519),(204,11437229051169969790983),(206,117659958976566),(207,1391681012521934877),(209,309520072064621083046221094941),(210,446504633550722663928413208842008329781254),(211,614075690214249837972197146676),(214,257513593465923039463133675537),(215,1035923583082487942),(216,1035927981128999046),(217,1035927981732978822),(219,1072091135268264128056886992937),(220,1711436585125765173),(222,9445872508951267483836),(225,127558718095509),(226,16980385985),(227,309521583996848027255427629122),(229,1044926384022028328),(230,1044931881580167208),(231,37783064393032572460245033),(232,206716307046501),(234,13909408043659810168880),(238,102266259734690),(239,1013431426018992285),(240,14429388825),(241,940931148534693700615275003949),(242,107598678058756990325727277),(243,114859316620755654112813076),(244,117655797940248),(245,1026918033095172228),(246,74961702855361106359713912),(247,2109551357672841624852033526038545),(248,10957874943722883891238),(249,90170222338100),(250,14362280022),(251,1135039063399170237),(253,16711860310),(254,8783169831047979680099375392399401),(255,20771641883031961537770422966644359228),(257,12885426201),(258,14905446628856040955950),(259,103364361871412),(260,11806479192865823432752),(261,563016481257619518),(262,111225344855152481691770897),(263,136353803845705),(264,16980426854),(268,549700692145365843257385468049),(269,36876406948852788856479785),(270,15033376864),(271,37783433323410446352719904),(272,2072663),(276,118205621018665),(278,63473172362402495258932434535149191198),(279,127558718095412),(281,14429388897),(282,9335137994714264248482),(283,1085469776657268881),(284,14093821435703147896863),(285,6383334645262242160775),(287,93091900341310668878880788),(289,4612235524106072006685),(294,11437445226701668032543),(297,136353871233126),(300,8265145765949974241376),(301,9150553418602596302968),(302,126457864577158),(305,8117504253867792105581),(306,16710942807),(307,16710819894),(308,1013430876867518609),(309,12617809972),(310,12617678900),(311,33854018585813373099032620),(312,103365100077108),(314,309519165997544756919495245870),(317,63473111530030778348448003184524640300),(319,15237519568273140015145),(323,36573843258872979106553885),(324,1396149423549374486),(325,130870721258093759498174490),(326,63472908681164757264688087182405386284),(327,140752589668557),(328,1117019159009239113),(329,1612420614974136387),(334,7748821399743472791143216371433527),(342,11363716799951167463444),(346,307041168527758110209454997532),(349,1013428126947205273),(350,842263300809064500),(351,10201260056),(352,1139514621251829917),(353,14020088513050675093573),(356,1441187618040913952),(359,103915459944500),(360,9150292209824141721720),(361,139100905775156),(362,67102467358087024028598414),(363,623988277804234892915739033653),(364,563016481458937918),(366,4611978784842451255318),(367,210014103412795),(376,32040039443471537736613919),(377,1035947775090065607),(378,67798335410198960808309684846675378220),(381,860288145685758111),(383,123615100264526885496700934),(384,105565935550622),(393,76473450290568017609179298),(395,933473892936810283072366239785),(400,1139543210634780829),(401,11437445226701668032534),(402,68010231742054406217244806),(405,287230501269325153310246961172),(407,15302492357),(409,15302434948),(411,4611978782643293782038),(412,15435874329),(415,229256563433501),(417,999917328669024391),(418,126457663250566),(421,15053020595190753755202),(427,633901773822875877823273894008),(431,136905372770529),(433,933444573054567718107344601165),(435,36574064795469739094106153),(436,9150666049822886010953),(438,1015895),(439,11806208975237504294929),(446,13577312602189103489072),(447,37783396443449041405517855),(450,4058747622507218919465),(452,8302025738899525197974),(453,15436669071),(454,4612231017761222754364),(459,549495783079452719),(465,8892253978218370007176),(473,999917325045104775),(474,37783211921949166198325279),(477,4612208471720438521885),(479,16912449657),(480,9445872497402972487732),(486,2535581008456939921856173227614254),(497,126035018123768025208995866),(499,287230501269325153310247092244),(500,16912449656),(502,4169428083101386858537),(511,2515281263158786803703400460992540),(513,1080987620459790493),(514,1139531116677685405),(518,626463553899448141672615133324),(521,999917328601890950),(522,1720442134777831503),(526,2064508),(528,767554863178799545422083964932),(536,299616552193046382318341840913),(538,113945095885355379990126633),(539,125904350126132),(540,9445818456959444811983),(546,15237519568823499931710),(548,130307229204685),(549,131956831363177),(550,13134550210374361489413),(551,2535603289261842402432283144724521),(552,126459139006569),(553,1396198901975277621),(559,136347495505974),(563,563016480854868028),(564,8892375605649576943782),(566,562985691240595485),(578,1117018059497611305),(586,1387144422915194909),(587,1753209),(590,36574286196931572561330238),(596,299616552525263421529078882321),(597,1117020816129425449),(598,12214804534),(603,14362001433),(610,1013431426018943123),(612,114852565098911131977130029),(613,968387732626989209),(614,1878034033922203674),(615,307042076661112988414421516332),(619,14094753691269427855407),(620,16644489270),(625,1139543211977195725),(631,118208171548820),(633,77380144848943670346776751),(634,1744450650623841049373604325670916),(636,139104932995301),(639,13208765033582005379170),(642,111225344855152482161532969),(645,1697917537020731414),(646,42540427911505465924779328036943560866),(650,15089999660526313381934),(651,15034138720),(652,8227792849608137695270),(656,84122371399732),(683,12281913416),(684,886458763938104537795170590758),(690,7748189984737403504464144032432159),(693,126035128867289459990233148),(695,1139540463197847709),(697,277331515939669825596911108140),(699,1396146124611772457),(701,7674561686727914750087),(702,487301963811353665401371977905545115148292),(704,72846082648514208632062006),(707,671075930386694168),(709,77380107905922524633079953),(713,113945095885355380191453225),(714,3481897),(715,1751958533056086060),(716,1787965337157812228),(717,33854018585804027250196524),(718,16107118704),(719,12214526006),(720,3318039),(721,103364630306868),(722,2031768),(723,8302021208909404094606),(726,3547445),(727,8377402720568368475406257415856166),(728,15301640279),(729,12885893184),(730,3481873),(734,11437445232199360487465),(742,3547421),(743,3383583),(744,1301598570319036460),(746,3252517),(747,2150170654704944627616125928456236),(749,13208422760010325221414),(750,11437445230550093045801),(753,1720443784716410942),(754,287230501269316142262365970452),(755,3547433),(756,85771907293237),(757,1720442135247331383),(758,1783483730447679532),(759,14942340130748496445506),(761,1842030525603495980),(763,35061247115800046077214740),(764,1711436585662906428),(767,118207768846388),(768,139102583455768),(773,14361886745),(775,80273342496840),(776,108202698242201285109932073),(777,1499257),(783,3547457),(786,3514697),(787,1135033558257049705),(788,1035927977974374454),(789,309519166071417308204323258414),(790,963850593599782998),(792,14020390255875379257397),(793,3416405),(798,1035913684323213340),(800,851275997957562420),(803,103363288014900),(804,15033376840),(806,3416421),(811,31133566412661804285370376),(813,3449191),(816,1080949680596918300),(817,1139514621251829812),(818,3991977687542609296293890848450006720660520964),(820,125904014581812),(821,1026913083950440500),(822,36574286156377731746758687),(825,125905692500020),(827,3481969),(828,125352446599209),(830,15237560107816880586802),(832,419247152002633912475140212974033521770502),(836,139098758258740),(841,1117012568181407864),(842,11363716799950899027997),(844,37783211921949166198513696),(845,85772175728693),(847,11363464594522804396052),(850,1153060609002873052),(851,36574286156377732686512160),(858,36574286156377732552065055),(865,1080943079768596521),(871,299616552525263421529548652561),(885,1026907584580100126),(891,1035933475532513344),(909,125352446664809),(911,1026920778719633462),(912,269899643983874462139260510214),(919,138553766912117),(931,8855464081656862548032),(934,11806208975238309601309),(935,1441187618913386543),(954,4464634542225271103526),(959,1157557610485874752),(963,1693422187489140777),(966,118207567093831),(970,1116972980930379896),(971,9150598491985956544632),(977,36574286156377731746750493),(991,563016480854884414),(996,2398346975800010866710),(999,210013029621791),(1005,118209782161544),(1010,11806208974138932191261),(1013,1720443783440949279),(1015,3383607),(1016,3416445),(1020,1396149973036736534),(1022,3383679),(1024,7181353014),(1025,36876296250373398803701807),(1028,257522660409538627833044402184),(1029,4501428928088392564768),(1031,2629941),(1032,210015110414430),(1033,122060220211335),(1034,210015110414398),(1035,1720442134173589559),(1036,1720443783441031223),(1038,12544330956260445290516),(1039,1724914395571945504),(1040,4501500985682430394400),(1043,309517049787010571166598676524),(1044,2398324455052759318560),(1045,16643981337),(1047,9445872508951536042172),(1049,16644243576),(1050,1720437186975481918),(1051,3416373),(1052,9445872508949925167261),(1053,4058707070319363227680),(1054,3449209),(1058,3383655),(1062,140752588628061),(1064,2398346975799809458208),(1068,309521886338902304169849552916),(1071,1697908740726382630),(1072,309520072064607569498224345126),(1073,10201341976),(1074,1396151622304153638),(1075,309521886338902304169849667620),(1076,1391648022676783142),(1078,86321931550853),(1082,4501428926438655279142),(1088,11363716799950899028004),(1090,1153027620231053373),(1091,8855464076159572877366),(1094,309521886338974364513270726688),(1095,279807395833728110513388732462),(1097,1153054010859290829),(1100,3547447),(1103,1013430876867518663),(1108,8117414155484079988869),(1109,1080950779504222263),(1110,7674638263315883761806),(1111,1153060607929049303),(1113,716158662482231443),(1114,10201538584),(1115,999886538451083406),(1116,11437274089915827929119),(1117,14020088513050473570349),(1122,1720442135448969310),(1125,3121509),(1127,15200626083974682902576),(1130,16644751446),(1131,1245305),(1132,74960115971417532077940758),(1136,1153045214095081631),(1137,1153054010859249871),(1138,1153054010859167901),(1139,1153045214363574429),(1140,10268885125),(1142,711647910324084761),(1147,126451958226985),(1148,1153060609002873020),(1149,2535603292889062655211326757535792),(1156,140752589668433),(1157,2031641),(1158,12885614656),(1164,9298194926832661831741),(1166,131949516365865),(1169,210013029670971),(1170,1441220604597854240),(1171,10920940888539839766533),(1173,118203875909655),(1175,115465624137407002751516710),(1176,2271899778577775274351287710793772),(1178,37782732189509659102978096),(1182,16644243480),(1184,34714098371530974360876913147404806476809793323014),(1185,8117490733720443977873),(1186,8892267488468435869836),(1187,14020088513050138124341),(1191,86321931624581),(1195,10268868743),(1198,707149264204210309),(1199,1035925232349929606),(1201,16643981409),(1202,1396151622304153622),(1203,4612208471721982025757),(1205,67),(1209,1945623766286172220),(1213,1396151622304178198),(1214,136905372795105),(1215,1139543212447015076),(1218,11363757332347545362452),(1220,1153060607928934588),(1224,1085491220154384589),(1226,1013428127551135879),(1228,1139534415481462938),(1231,111225344864159680946511889),(1232,111225344864159681416273961),(1233,36574286156377731746750481),(1239,9150292209824074612856),(1246,25233924200),(1247,36574286156377732552056861),(1250,11363757363134139375652),(1254,1441187618913255455),(1256,2031713),(1260,11806425149670295044137),(1262,11806425149670295044141),(1263,11806479219254303899693),(1264,14905446623357811671084),(1266,11363487112520941248532),(1267,108202919607636518030991401),(1268,9482765964655509372982),(1270,1720442135448633391),(1271,1835095),(1272,9335169517714511872120),(1276,9150598490336890331256),(1277,1139543211977179281),(1280,16643981399),(1281,2031703),(1290,2150098845719558045365482201071620),(1292,1387144423049437213),(1294,74959046177398833338679416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691951,get4 s2691951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc32381450259 0x2f62a087c2814b 0x58c068c5410db9 0x2f600c8087017a) (w 0xe741d08403025d 0x31c039802901e2 0x19ac04a40298102 0x69c063866900e6)) (q (w 0x150408980ed13f2 0x292040c2fd0102 0x15040764095818e 0x2040058641012a) (w 0x1c440aa86dc8103 0x21c05e80810a82 0x6406840818032 0xf1c35d4095810e))) (q (q (w 0x58447680f30d7a 0x1b12040c081012a 0x34404381610a82 0x15ea052c0870032) (w 0x86402580e100ee 0x1cd403f807505f6 0x1dc3494075874a 0x69c0d78113128a)) (q (w 0xe942a282830106 0x168c3ca408380ea 0xbf417d86410312 0x1cd403a8083018f) (w 0x20e39a80c680eb 0x257c45980290f29 0x151414181a7035e 0xa603a80bf0106)))) (q (q (q (w 0x12c026809904d9 0x7ac135404b8506 0x1904339823b115a 0x27e402582fd05f6) (w 0xa4003807f0b4e 0x5542a087110e6a 0x2f404080a5012a 0x56c36e4007810e)) (q (w 0x1c04385410df2 0x160c0de40078032 0xa61a8840c8033 0x962025c3d310c5) (w 0x12d4318404d8852 0x1fe29a89c480eb 0xe2040c1df0649 0x14cc049403980ca))) (q (q (w 0x21e29884c88107 0x15ca049c53b0d29 0x13ac4014095895e 0x29625789308133) (w 0x18aa05ec153050d 0x14e40fe40bf89ce 0x34623e8366818f 0x68a06ac54f09ad)) (q (w 0x129c0a140dd8562 0x38e122814281c3 0x50a073c4a50285 0x126c0a140ed8946) (w 0x3ce24f814281e3 0x50a07dc2470285 0x1ac0a1412d8462 0x1a6034814280d7))))) (q (q (q (q (w 0x50a097c1850285 0x6ac0a141458352 0x50e0e48142828f 0x92a0aac1b50361) (w 0x6d40364159836a 0x386070897c80db 0x56e0c1853f0f29 0x183c0ad83c70c59)) (q (w 0x954100828c82b7 0x17ac043827904fa 0xe8a0afc54f05c6 0xa419740fb81f6) (w 0x96c06f80730072 0xc0b440298062 0x16842cb80d90ba6 0x98410282970546))) (q (q (w 0x2bc13c81a104be 0x16b444c824f04ee 0xa9c4c240038a76 0xe621381ec8063) (w 0x5c009800d02b5 0x5e2708180801b 0x12604d8049012d 0xf0a04bc06302b5)) (q (w 0x334208851b09fe 0xbbc3fc849d0aea 0x1ff442286911132 0x137c297854b0d0a) (w 0x5861ea86ec81b3 0x4020b1c2a313b9 0xe2c0a7416580d6 0x1e34222414f8786)))) (q (q (q (w 0x28520c0c7fd106a 0x104442f4183819e 0x57a0c2c19b062e 0x1a1444c87f10ffa) (w 0x145a0afc6910d0e 0x62610e87c30a7e 0x316062812f04e1 0x4be0c981730285)) (q (w 0x89c23c81f1037d 0x7340d981ca8287 0x69e1c984ce8347 0xd2a0d4c29f0559) (w 0x9d4261807f05fe 0x6ae09d86a680ff 0xaac14d85d102cd 0xb94275881482cf))) (q (q (w 0x11e40cd8034835f 0x14340b7882e806b 0x5be11a849909a2 0x1a4444c819b0ab1) (w 0x320d8c685108a 0x10e20d9c4070802 0x5340d841b5884e 0x1a4444c82ef086a)) (q (w 0x3b40c3897e829b 0x1da412687128363 0xac404941bd8fae 0x736471800c8393) (w 0x238c47388e50019 0x77e034815a83b7 0x7dc13841eb80c6 0x115422b81c306ea)))))) (q (q (q (q (q (w 0x6da0f6c0f1030e 0xb840ca87f90306 0x93c44c81991172 0x1b9c4a786b68307) (w 0x3d616780f483e3 0x7de12b83ad0cf9 0x7f63aa80c90d95 0x158c2b083f90129)) (q (w 0x81605582d68403 0x219a06bc24f01ad 0xa9c0db4219854e 0xe2c0298344836f) (w 0x3ee03b80fa80a7 0x12d425885eb1001 0x34088814a843b 0xb3420283210626))) (q (q (w 0xa9c2f241118016 0x14c1e1414b8a6a 0x114c0c042318712 0xffa11dc2e30fde) (w 0x224c006423d86d6 0x8ec2fa8a18848b 0x92629f8832848f 0x822125c7fd1029)) (q (w 0x15bc3f18031101e 0x52416d80ab0252 0x9741c580530766 0x8ac2a385430ece) (w 0x1b141cf84490fbe 0x227c08989f9001a 0x10a415d80e50876 0x1b140ab880a8413)))) (q (q (q (w 0x10f41cf803884b3 0x52a12fc58306ae 0xc1410a8241040a 0x52c02482d08297) (w 0x9643f1871100ee 0xe7c2a782e704b6 0x1c44208803900f2 0x97c3f182a70412)) (q (w 0x1fbc2ee81ce8297 0xdbc2a386150ece 0x10ec1d286c505ce 0x13dc10487110296) (w 0x3ea0a5c25f0fc6 0xb9c12c80fb80d6 0x1c4420880390a9e 0x107c3904205854e))) (q (q (w 0xcdc446880b0086 0x1d9c12785f710a2 0x153c17381570a8e 0x81421d83a50d8a) (w 0x97c3f182a70296 0x82438887930a76 0xfac11987c30492 0xec41f340438a7e)) (q (w 0x82438882e70822 0x8cc3e183eb0a76 0x10c3ef82270492 0x56402442058a7e) (w 0x4744d781d703b2 0xa540998135014e 0x9241048305040a 0x108c4fc804307d6))))) (q (q (q (q (w 0x8cc3e1803900ee 0x1e412d81650a7e 0x1f0c1f582090072 0x12629f82490466) (w 0x205c2aa87eb07fd 0x20ec30a84e50ffa 0x8ac2a387670622 0xb9c02486c502ae)) (q (w 0x1f64208803906c2 0x824388811f0f26 0xfac11987c30492 0x12629f80430fbe) (w 0x151c3b3803504a5 0x29e29f80430fbe 0x8ec0938061119d 0xf0c07f805109be))) (q (q (w 0x96c0ad87d50522 0x1863b387df0a86 0x1754014844702d1 0x133444085ed02e6) (w 0x7e43018223106e 0xa54160897b0f92 0x3044ae88a9019a 0x4143b380610036)) (q (w 0x1e9c4cc87db022e 0x9a44fc83a100d6 0x10ec1c787df0fb2 0x10f418285910a76) (w 0x107c11e401b8016 0x137c11c850107be 0x186c3fe867704a6 0x55c11583110c2a)))) (q (q (q (w 0x16442ad801b0d8a 0x1e4c3ec830505ce 0x1f7c1048711023e 0x10ec1c7843d0086) (w 0x1f0c05383eb0092 0x6e29f82490466 0x2362014c3fb0fc5 0xcaa021c0cd01d6)) (q (w 0x54c20882a50a76 0x126214871105ce 0x972030c5470ecd 0x10ec2a180ff0bd2) (w 0x2dc02480430786 0x92400d86f907d6 0x6e119853f0f86 0x209a021c2af0d3d))) (q (q (w 0x2842ae80170436 0x196c33b80430352 0x1abc35586ad0b5a 0x11e42a78535118a) (w 0x10e4b187c2802f 0x12607f80df03d5 0x29e12480a18206 0x96c081c0630201)) (q (w 0xfec37c80c1135e 0x10c01787e3014e 0x29e00d877d0492 0x1df4124802f0051) (w 0x76a014c0430036 0x14c38841178b1e 0xb6c17783430786 0x137c00b80330822))))))) (q (q (q (q (q (q (w 0x1f8c3ec896b0faa 0x2ac2a38767005e 0x1244060825b135e 0x1be408b87df0f4e) (w 0x6c3be80430052 0x5e2a180a70492 0xaec21d83b304b9 0xcc17787110852)) (q (w 0x151c3b383eb09be 0x29c3ea8479002e 0xa437c81170fbe 0x92400d877d0086) (w 0x77200bc53f0a86 0x2c331401b8016 0x14e00583c08053 0x8da053c00b0469))) (q (q (w 0x2c0b7411d8016 0x102c2c186a48017 0x16b40e4845e824f 0xac42a785630d46) (w 0x1df401787e30a6a 0x4ce3d38833002e 0x4cc3ef82470df1 0xa443ea86f90086)) (q (w 0x150c03087df0f4e 0x1d9c0cf80928267 0x1f8c2a786f90562 0x1df44198043005e) (w 0x564139845e82b3 0x2d400241598f4e 0xc4002c24f015a 0x1a8c0d088990b5a)))) (q (q (q (w 0x8c2fc886102a6 0x14d412782a505c6 0x238c4f840238fc6 0x2b6099858304be) (w 0x1f6400b83b90046 0x56437c80f70f26 0x20cc3ea89630f86 0x2b605680428047)) (q (w 0x2d617381090ac9 0x1c44214869b0115 0x4140378071016a 0x17343fe8123024a) (w 0x5c2fc86a30d2e 0x57441982a50f26 0x1be405b85350d8a 0x5640b280ad0fc6))) (q (q (w 0x8c3b380eb0faa 0x97a011c8330086 0x64c3f1846913e2 0x1fbc35188650bf2) (w 0x286429d85f50b5a 0x151c0798767049e 0xa9409980170046 0x8e02186f902b2)) (q (w 0x21141a3857d0929 0x3740ba81790b5a 0x17e442c86a30d2e 0x2dc23f82a50a9e) (w 0x1f5405687e30a76 0x1e9c3ec8793002e 0x150c0ac80230df2 0x3fc05d81ea8047))))) (q (q (q (q (w 0x7ac436406f8202 0x1c603780df04b6 0x1662045c8330046 0x97a056c0d3019e) (w 0x10a40a740b58816 0xb6c177871101ca 0x1d9c3ef84df0066 0x8c0218547022e)) (q (w 0x1f54045847f1066 0xd403040338f4e 0x1df43ef87d50116 0x26bc27740358066) (w 0x52c3cb84270686 0xd4019877d0116 0x34e01180431066 0x1c4417385dd00c1))) (q (q (w 0x17e4351889901a6 0x2d43f182a70a6a 0x22c019877d006a 0x8c02187d5002e) (w 0x53a00bc53f0a86 0xce214802385b6 0xaec470803705e5 0xa9c0db8972806b)) (q (w 0x8443eb403785c6 0xde29a80368087 0x1f5a045c5470ec9 0x19450e40b5839e) (w 0x5c1e387b680cb 0x7143be40d38f4e 0x5c25b40dd8fc6 0x8415f40eb8796)))) (q (q (q (w 0x5c07581e9121a 0x5c0fd402181a6 0x48e1b680f381a6 0x99a092c3c70f49) (w 0x840798265013e 0xc204fc0d30246 0x3ce127819b10d2 0x5c091c1250f69)) (q (w 0x354340409f813e 0x34c29e80b481ab 0x27ba05ac09f09ee 0x5c0f4809f01c2) (w 0x3ca04fc0d301d6 0x2d41b680370762 0x5c07581e90442 0x7a2010c09f0042))) (q (q (w 0x34c00b80eb04ce 0xf6c0c440178042 0xde1e880168043 0xa2a04fc1c50edd) (w 0x9443e782eb0272 0x1a143fe8691053e 0x27c3dc40b58a9e 0x34e0e286de813f)) (q (w 0x1ef2070c3d5002d 0x32075c01707a2 0x14bc0a840f38846 0x16140054125802e) (w 0x205c0d580ae8017 0x1a4444c82e312f6 0x14bc2a586850ffa 0x13a417a40af802e)))))) (q (q (q (q (q (w 0x153c05780308267 0x7143cd4031854e 0xf6400b40af8eda 0x65c051892e8273) (w 0x1e92051c47d09d6 0x52e376879d024e 0x1d6208cc3f70231 0xbc446241518aae)) (q (w 0x21143fe88bb0526 0x1a1c34283630fe2 0x137c23a82d90a96 0x153c00b852f09ee) (w 0x14bc15380d482b3 0x79c05240d5802e 0xec420f88370fe2 0x202c30b836b07de))) (q (q (w 0x14bc4e6888d076a 0x29617380170a9e 0x38609c80e10da1 0x9fc191892b13cd) (w 0x1e6424387ac8273 0x5a624b801682bb 0x5c0bd816f8a86 0x7ac436815a82e7)) (q (w 0x1be03780df01d2 0x4320bac0b101c1 0x3dc4b580bd000a 0x64412785ad01c2) (w 0x152c348889905c6 0x1d52002c0170a5e 0x2ba0c9c769005e 0x243cc419787aa)))) (q (q (q (w 0x67e1ea87048013 0x3820d0c5b3002d 0x4bc430406f80de 0x5c2a7852f0432) (w 0x17ca097c2a7049e 0x1ad40c580b503c6 0x153c4b5852f05ce 0x1a4430f82a7002e)) (q (w 0xb9c3df86870fe2 0x14bc153856306d6 0x1fc400b854f128e 0x22bc12240b58d0e) (w 0xf543d2858311c6 0x8ec0b083bf0816 0xdc0b986850312 0x14bc2a583b9000a))) (q (q (w 0x16020c5c01702d2 0x27a44578441036a 0x2ca0d4c75d0eca 0x1044023843b071e) (w 0x1114033816305be 0x102c0d484df0472 0x187c05e82e70dce 0x1ff410e81730d22)) (q (w 0xee4297854b0d0a 0x11e0b4875d002e 0x27a4059c8af0069 0x10a40a782db0302) (w 0x1d7402386ff01ca 0x1a14070818b0ed2 0x5c0b7852f0a96 0x16cc0b4803702e6))))) (q (q (q (q (w 0xb6c1184047802e 0x1bfc11680e50852 0x20c05a836b07d6 0x6bc4a3875d08ce) (w 0x3844b58031054e 0x1a1c3f886910b5a 0x14bc2a586850ffa 0xee40b9801702de)) (q (w 0xdc2d9854f02d2 0x1a1c3f8804700ea 0xc600b852f0a96 0x11bc3d4814b0f35) (w 0xdc0b9847508f6 0x17da023c0170062 0x11c1528153016e 0x2ca023c0170a5e))) (q (q (w 0x112c3cd87050b06 0x5cc23d80470f52 0x5bc0708017006e 0x5c314803102d2) (w 0x5bc37b803102de 0x72023c031002e 0xee407080f70a5e 0x76023801702d2)) (q (w 0xfac13480f30875 0x1ac1d280fb025e 0x85405281570d76 0x18f4225879b126a) (w 0xa9c235816f12d6 0x5cc23d847508de 0x1ae0708169002e 0xfc30a845b0495)))) (q (q (q (w 0xb8c153806b0e9a 0xfbc116403f82e6 0xc09786af07f2 0x3dc4b5810f03d6) (w 0x1e841dc817305c6 0x5bc15d838b0292 0x1c14072879b0852 0x18f2001c16901c2)) (q (w 0x174001806b8486 0xaec07284290716 0xe5c01f879b0e0a 0x740b9846f08f6) (w 0x5c0b4816f01c2 0x11c2a7803108d6 0xc400b816f0c52 0xc40b780170dee))) (q (q (w 0x7603781688007 0xc6378802f0df5 0x1f843bf80e30635 0xa540cb83050f8a) (w 0x16b418280d90126 0x14bc2a5869102e6 0x5a400e8031002e 0x22dc0f5403f81c2)) (q (w 0x39421481010716 0x1f1438982bb09de 0x65c070816902de 0xfe00b8305007e) (w 0x2504158801d02c1 0x64420f84b1019e 0xbbc1bf820b04f2 0x1a1c3f885ad12d6)))))))) (q (q (q (q (q (q (q (w 0x152c3488899049e 0x11e00b854f0a5e 0xe2c01588b70195 0x13bc07284290202) (w 0x5bc37086f10576 0xae00e80e102d2 0xac11f80ab0141 0x11c0708169002e)) (q (w 0x152c34885ad007e 0x189a015c0170a5e 0xc140b78017015e 0x5c0b9802b08f6) (w 0x740b7806a807f 0xfc2a780170056 0x5c2568003006e 0x58405e80168007))) (q (q (w 0x151c001401d802e 0xdc0c4400382d2 0x1ba42de86f48057 0x1d3a01fc0030dce) (w 0x14bc3408003042e 0xc4f2801712d6 0x1bfc11289a2808f 0x14bc070897b03e2)) (q (w 0x22640ad80170006 0x1a4406680df01ca 0x14bc2a580ff12ae 0x176070811f002e) (w 0x10ec006839f0b21 0x5c2a4889f087a 0x1ae21480e10576 0x1b1a02ec54700b9)))) (q (q (q (w 0x14bc3b487130862 0x1ada037c003002e 0x1a444b581831346 0x5c001852f0a96) (w 0x1b0c0e08179033e 0x4c03789890b06 0x15402f88130846 0x179c07489950202)) (q (w 0x87406a8047052a 0x56c01d896b0772 0x1a143fe861f13ca 0x14bc2a586910b5a) (w 0x2ec06080170006 0xac02e80ab01c2 0x15bc035403b8a8e 0x52420484490252))) (q (q (w 0x10a408980510026 0x2654074803b0576 0x17405d80c102b6 0x74009c0e10056) (w 0x199200ec017033e 0x1d8404e80010a46 0x11c09289e5021a 0x2ac152800502b6)) (q (w 0x3fc474803f009e 0x4c4b585430202 0x7415d833501ca 0x226430f802b01c2) (w 0x87442286910b5a 0x14bc2a586850ffa 0x151c00b83b90006 0x8a400b40058342))))) (q (q (q (q (w 0x1c22002c0050006 0xc3de875d049a 0x1a4444c81388027 0x14bc2a58685108a) (w 0x7626f80170006 0x1bd2015c0370025 0xaa01dc7d7067e 0x1407081bd005e)) (q (w 0x14bc2a586911132 0x1772015c0170006 0xdc3eb87c50066 0xce07080e50006) (w 0xc405388850125 0xb6c08880370f76 0x19342d685dd018e 0x39434288450d0e))) (q (q (w 0xcc2c280e1005e 0x14bc2a586911132 0x3ac00280170006 0x140708033005e) (w 0x14bc2a586911132 0x67a015c02b002e 0x45c01d85dd05de 0x1a1c00280370026)) (q (w 0x14bc2a586911132 0xac2ad80170006 0x441b080948027 0x10bc2168119001a) (w 0xb6c174814f0be6 0x177406384150eea 0x19344b5852f0336 0x1a143fe88450d0e)))) (q (q (q (w 0x15dc2d6801701ae 0x153c34888990006 0x4ca018c0e101ca 0x1044026881106c2) (w 0xb6c174814f0be6 0x66c2ee80c70eea 0x1fc4326896b0a5e 0x1a143fe88450d0e)) (q (w 0x15dc2d6801701ae 0x39434888990006 0x45c01d403381c2 0x1401b80330f7a) (w 0x4c2ad84f70d0e 0x5c297854b0056 0x177400e88aa8027 0x14bc2a586911132))) (q (q (w 0x1f02015c0170006 0x743f0802f006e 0x8201dc00501c2 0xec3cf87d7005e) (w 0x4c00b800501c2 0x440dc8826805f 0x107c20d80cf00fe 0xbbc3f581990ff2)) (q (w 0xac38687d10fa6 0x1ff434387f112d6 0x15dc009824f0d0a 0x1a442d680d71132) (w 0x5c001852f0a96 0xc40194013805e 0x5c297854b003a 0x5c017801302f6)))))) (q (q (q (q (q (w 0x3840c980208027 0x1d6400b8005060a 0x45c373401d8026 0x1401b833f0eba) (w 0x5c297854b0d0e 0x740ac87650043 0x4c3b087630dfe 0x10a401185e28057)) (q (w 0xdc010875d0eca 0x152c34287fd003a 0x4c3b080170a5e 0x4e070802b01ca) (w 0x4a00ec3410995 0x1922009c5470a86 0x153c12186ed022e 0x23dc33c800b0f52))) (q (q (w 0x4c2498005123a 0x124c0a880170006 0x5d400b80030026 0x56a001c0170792) (w 0x104418b400580be 0x142c06681808017 0x4e26f82e30d0a 0x1b4a00bc11d0a1d)) (q (w 0x137c03d40218162 0xae3f785ae8047 0x9f413c819513c1 0x249413d8818805f) (w 0x1842018c54f0592 0x1a40d14033866a 0xa4135403782b6 0xc03181cb028a)))) (q (q (q (w 0x72c0a380288077 0x56c01b8069018a 0xee00181f30076 0x11f42a5800b0f7d) (w 0xb8c0c2400b85c6 0x8e23c8022807f 0xc36980c90edd 0x1360a281ca808f)) (q (w 0x2c2027c0030361 0x13e436d853f06da 0x14fc0f44051883a 0x14fc1e280b080bb) (w 0x56a025c04b13a2 0xc06189570a42 0xc0e1827080bf 0xb8c0cd806680d3))) (q (q (w 0x8c28f882880cf 0x9c2035c19b044e 0xc0c6406f8006 0x1fe00182d280eb) (w 0x3ba014c0030051 0xc15a40838006 0x25600180a88127 0x10da04ec0030bfd)) (q (w 0xc11740a18006 0x14e0018052814b 0x92053c0030b0d 0xc06140258006) (w 0x2ae00185208153 0x1a22057c0030579 0xc0c340b38006 0x2de00180c8816b))))) (q (q (q (q (w 0x1a05dc003040d 0xc0f940078006 0x30600180c4817b 0x7b2020c0030081) (w 0xc0fe40c38006 0xe00180f4818b 0xdc01480630099 0xde05a80bd00d2)) (q (w 0x13c026c59d0fbd 0x622027c41d00a2 0x14620e804b024e 0x14b423e803f0a95) (w 0x14fc1d2835680c7 0xa5447c40698b06 0x6fc2ca861b0612 0x1a4362822500b6))) (q (q (w 0x1e9c388847f02a6 0x22bc01a80630df2 0x116417181890b06 0x2c429f80510336) (w 0x13c20e804b06da 0xbbc28c814c80a3 0x22bc2a580350e02 0x1dc43bf852d08fa)) (q (w 0x2c429f80510efa 0x107422c804b016e 0x146027819b06da 0x14fc36680630db9) (w 0x14436a860101a6 0x146027841d0096 0x18c058c53f0fbd 0x1f043da81c50ef6)))) (q (q (q (w 0x1074025804f00a2 0x14fc49e404f86da 0x2d407680a480a3 0x3260258188818f) (w 0x2a407e895d0009 0xce01982ba800b 0x32e05b80630b65 0x26a067c1570359)) (q (w 0x1d403980af023a 0x2a4032800504b6 0x1fc40f1820080cb 0x1abc35482550c3e) (w 0x4d43f58875052a 0x2141e184c50822 0x474109838b0122 0xc08a80fd0036))) (q (q (w 0x3c04a80df02aa 0x33c36283a500ca 0x14cc22381370602 0x1df4171854f0f4e) (w 0xe05480b70a7e 0x1d421d810700dd 0x524036825d03a6 0x3f400283b305aa)) (q (w 0x39421480830716 0x2a400187110576 0xe05b853f0ab6 0x1a5c38888450065) (w 0x21842fc81530a46 0x1be41fd82ab0d32 0x1ec26e84eb0006 0x66c29984590a9e))))))) (q (q (q (q (q (q (w 0x1e9c23f80b70efa 0x2072001c53f0196 0x15942cc82c3124e 0x11405c88270bda) (w 0x78c0fb852504aa 0x1ff422e886504fa 0x22642f386330fe2 0x164c27584e90c3e)) (q (w 0x34434886870d0a 0x4fc2a5854f05c6 0x152423e87750792 0x2802007c19b0a66) (w 0xaa00dc1e906be 0x3c00d402b8336 0x324001896b016e 0x144001c04f018e))) (q (q (w 0xf241af86dc8067 0xc36a80330da6 0x14fc02640038096 0x2d407380a48067) (w 0xf240198020808b 0xce00180450fbe 0x2dc3bd8063001d 0x14fc091400f8db6)) (q (w 0xc019800f0fbe 0x9ba001c96b009e 0x1efc105829b0552 0x150c0bd400f83fe) (w 0xce1e480210006 0x94a022c53312cd 0x324001801b0a7e 0x3c401d401b8066)))) (q (q (q (w 0x2b42104033816a 0x1f4c29e804c8077 0x242c001c0030036 0x3dc46b401b8a7e) (w 0xf2c25b8002809b 0x1362001c01b0006 0x13e001801b8a7e 0x13c0ce835f0ecd)) (q (w 0x12c001875d0eca 0x5ac1be81a68007 0x19c44d084fd0aaa 0x137c1f680230c2a) (w 0x124411382e300ce 0x248c09d82888097 0xf54009876c809f 0x112c2a580c9038a))) (q (q (w 0x14b400184f7083a 0xcc2d2401382f6 0x1462a4841d0026 0xf0c07480a102b5) (w 0x104428d8461066a 0x1ff426f88350aea 0x96c0b24063908a 0x267c032c6c50156)) (q (w 0x1e9c23580630ce2 0x2d429f8037017a 0x1b743ea800309be 0x1df417180330a7e) (w 0x714028853f0dba 0xb62019c0c9083a 0x2a4037403785c6 0x5fc14e86f5052a))))) (q (q (q (q (w 0x1a1430f87f10ffa 0xdc2a586910d0e 0x14a42a780b50006 0x13dc22580b70b66) (w 0x14601988d70006 0x267c37c805f0d89 0x18c34b867102fe 0x1e9c17184df0522)) (q (w 0x14fc05e877d0faa 0x1b742a780b5016e 0xcc29f800300a2 0x13dc019855b0186) (w 0x20cc02680338006 0xce01980f70a7e 0x9636880250f4d 0x92026c53f0fa9))) (q (q (w 0xc4b584470096 0x1df2025c0330192 0x13402580518a7e 0x4c064841d038a) (w 0x50c07c85da8097 0x137c23c806b0046 0xc19c82e30336 0x80a02fc04b0066)) (q (w 0x12c02f83e9038a 0x15e2009c0c90026 0x1ff4171850b0276 0x150c009404b8d0a) (w 0x17e08484cc8027 0x6544f6851f10c9 0x18e3fe87ef05c6 0xf8a033c29900bd)))) (q (q (q (w 0x106c1f883ab0216 0x150c3cf406b8aaa 0x16401381a480db 0x95c03680570002) (w 0x141405f83e10cfa 0x1454484862302da 0x19dc4ec89df0536 0x104430f85e70c4a)) (q (w 0x1a340ea84b109ce 0x1efc34886850d1e 0x1e1c294820b0b22 0x25ac2238549091e) (w 0x156c06483b909ee 0x8c11382e3060a 0xc009854f0066 0x153c011879e8003))) (q (q (w 0x9e01980030026 0x4013853d0f4d 0xcc011804c804f 0x400180130a9e) (w 0xe3c1f588fa8047 0x106c21f843d017e 0x153c40a88190822 0x1e5c2c5404d85c6)) (q (w 0x4f416e40578112 0x16d440c804d011e 0x55c30a861b0ffa 0x1b1402d839906de) (w 0x124429982e300ae 0x156c27b83050b22 0x15e113846d0df2 0x7421e83b30101)))))) (q (q (q (q (q (w 0x16621480a90576 0x1be402b87110b4a 0x9c011853d0b22 0xc14113800108da) (w 0x32401984f712d6 0x600180130ab6 0x1db4001c0b70b49 0x4e1ea85490002)) (q (w 0x1df2011c53f0db9 0x14fc00080130006 0x32401284970003 0x83a001c0010c16) (w 0xc1e380030002 0x15241eb81e88027 0x40018013078e 0xb840a983108003))) (q (q (w 0x4e000801a8007 0x27640b580a30125 0x89c17387a305b2 0x137c16f84df091e) (w 0x6c2a187608037 0x187c42287fd0cee 0x152c34886850d1a 0x14fc3b187670a5a)) (q (w 0x167c3ad401b818a 0x62a380010026 0x2352009c3c70049 0x940c440278002) (w 0xf24019c3c7078a 0x9e01383cb004e 0x622000c0010281 0x9c1e285490026)))) (q (q (q (w 0x600083cb0002 0x52009c0e902b5 0xf543ce40158336 0x14fc3e640278002) (w 0x9e00087ad004e 0x16c2024c0490081 0x56a013c0270002 0x30405d800d132a)) (q (w 0x1b62c188af0032 0x238c35881b313f5 0xa543f286a702ae 0x1a4430f858300da) (w 0x67a039c0b30a96 0x3242c188af006a 0x4044748096806b 0x167203ac0e5013a))) (q (q (w 0x9c29582e300e6 0x150c01a40738192 0xd603a80730e1e 0x1ce2c188af0399) (w 0xd620e803511ad 0x1ee000854308a1 0x20e40394035806a 0x84203fc58300fe)) (q (w 0xec2f640818a86 0x152c01f8080810b 0xd4013852b0912 0x26fa01ac021083a) (w 0x1ec37386ff052a 0x1d4059854700da 0x9c295808b0192 0x64039403f91ae))))) (q (q (q (q (w 0xb9c0a986a7052a 0x32403f85470dce 0x1ce271807280f7 0x1ec37f80818852) (w 0x14ac04580c90a8e 0xd401f80270912 0x77a010c41d0042 0x2a402083b3013a)) (q (w 0xd40908160806b 0x67c17187bf0822 0x1240b8403f80ea 0x121c3758045014e) (w 0x403a8027007e 0xd42a386e6807f 0xb9c09087bf0822 0x1c7a020c075033e))) (q (q (w 0xfc02085470002 0x13d201fc4970042 0x6ec432801f007a 0x85c0ca813b037e) (w 0x2064007803102be 0x187c4b582e30016 0x21c34885e71132 0x842a786870fe2)) (q (w 0x152c34287fd043a 0x2e013852b0912 0xfc00585470959 0x13ca005c8d7092e) (w 0x160c0d985670736 0xa4096825f0052 0x3e29f87df00da 0x185c3f7805f0109)))) (q (q (q (w 0xc240bb817d0c2a 0x14c14a81f903de 0x109c01c81b30032 0x55c11287a700e6) (w 0x1fc3ec86c50df2 0x3242c1853f00d2 0x122c012401985c6 0x1c443b38019003f)) (q (w 0x14fc3ef80810a8e 0x9c064841d001e 0x11437c400f92d6 0x6603a80710e22) (w 0x1c1dd40218a7e 0x1c438887670df2 0x14c4010853f00ea 0x10ea003c027001e))) (q (q (w 0x14fc1d289430072 0x173c03e40218152 0x185440481950b36 0xdbc02d80cf1042) (w 0x41401086c5044a 0x2a429f82e30262 0x232c06d40298192 0x207a018c5310abe)) (q (w 0x131c2878565042a 0x12ac26e80310976 0x87c1718459070a 0xe6c12980010a9e) (w 0xa6c01483eb0f2e 0x9c2a7821f052a 0x14fc02286f90f4e 0x33420940298192))))))))) (q (q (q (q (q (q (w 0xecc21d802f0736 0x104420f85ef0fde 0xfac1f783f90c2a 0xa434c830d1016) (w 0x9c298854f043e 0x1be405487d905c6 0xa6064853f008a 0x1aa419982630ad5)) (q (w 0xe43f5807900ee 0x8421d82950822 0x4dc3d38329074a 0x8600080c90a7e) (w 0x2264326844d0075 0x131c2b286af0d52 0x110c04c80310bda 0xa1400b402f8a9e))) (q (q (w 0xc401784dd0976 0x150c3ea84ab070a 0xca401083eb089e 0x55c36283a50f4e) (w 0xb8c2a780270052 0x14fc02286f90fb2 0x3200bc0010192 0x1f5400e87971322)) (q (w 0x15436282250cae 0x44c04180fd000a 0x394214853f0152 0x94a002c2bb066a) (w 0xfec2fc86970056 0xcd400286f90556 0x7c00b87110576 0x14c4064896b0a7e)))) (q (q (q (w 0xb8c0038027001e 0x14fc03040058162 0x2c0f48023000a 0x1405b85b2800b) (w 0x131c1fc8010800f 0x1c45a400b8a56 0x8c05b8050800f 0x140238007001b)) (q (w 0x12003c3d9000b 0x1c0fa800703c2 0x12003ca03000b 0xf1c002400f8796) (w 0x1c2a480c9004a 0x2dc36e4005801e 0x6c3ad40078efa 0x1426f8014801f))) (q (q (w 0x42a187ac802b 0x148c09d8964802f 0x24c0bb81e5031e 0x18c25889d9009e) (w 0x187c44c864d0ffa 0x1a4434386850096 0xb9c29581d10cda 0x7a200dc005044e)) (q (w 0x10c00b801b0a86 0x14242896b002a 0x10cc242800f0002 0x3e00080050192) (w 0x5e00080b30de5 0x274055801302c9 0x198429584a90d62 0x13dc00480b30df2))))) (q (q (q (q (w 0x5e0648017000a 0x3c00b80b30dcd 0x4a007c41d0b4a 0xa5405581650176) (w 0x1c6c36786b50d82 0xb9c00287cd0a5a 0x187c00140138002 0x5e4cf822b0cf6)) (q (w 0x3040ad80e90205 0x14ac35a82950176 0x834033888e8037 0x185c30d806b0cee) (w 0x5c00184e709ca 0x9403280050456 0x24009896b0036 0x92001c1530192))) (q (q (w 0x4c00184810906 0x3240048153000a 0x6c36540038b4a 0x1d7c3ad87670e3e) (w 0xe00081530006 0x186441e89bd04a5 0x89c1888485002a 0x40a9800505ce)) (q (w 0x1d9a009c0c90012 0x20f4009875f03a2 0x121411383110c32 0xb9c00781530006) (w 0xe000841d000a 0xe001819f0e21 0x121400a85430085 0x1694000800500ea)))) (q (q (q (w 0xc20e80c90012 0x2134233400389b2 0x1efa004c0c90f7e 0x2462007c011109a) (w 0xe9a009c0350a86 0x23438587c7003a 0x1342828167097a 0xc44484843f051e)) (q (w 0x1ff433b8013044e 0xa6c15484110c3e 0x139c34886850d1a 0x152c00487bf0962) (w 0xdc397871b0416 0x25ac00284f70866 0x406482e30ab6 0x16402b87108013))) (q (q (w 0x4ac3ea82ab0df2 0xda400c8227002a 0x32400487cd004a 0x13dc2ad859112d6) (w 0x260008305000a 0x57429584bd001d 0xb8c00487ad03d2 0xc2ad85910192)) (q (w 0x4182800509ee 0xe3427383cc8013 0x1c7c2958011038e 0x20043af8767110e) (w 0xc4b5800509ee 0xaa42eb400f8002 0x1efc27384e50536 0x440e3838d0016)))))) (q (q (q (w 0x1b7429584bd0902 0xb8c00486d70db2 0x25ac0028003001e 0x7a430980038002) (w 0x172001c0030a8e 0xf64001c0030a92 0x2441580028013 0x243db40038a7e)) (q (w 0x16ca001c00303f6 0x1c20e80c9038a 0xc04f83d90a7e 0x32400180dd0192) (w 0x324001809f0a7e 0x274016806e800f 0x1427b86cd0152 0x46c14a83d90dd2))) (q (q (w 0x1d1c25e854b071a 0xc27b87730eee 0x1c294896b000a 0x2dc46b40018002) (w 0xc00640018002 0x60a0800103c2 0xcc00040038792 0xf2c00040038006)) (w 0x6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h42 h44 h59 h63 h64 h80 h92 h100 h106 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2691951 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1142 21),Z2358,Z3572⟩,⟨Z334,(R u123 Z1385 123),Z2658,Z3841⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z1602 u127 127),(R Z2883 u64 64),Z3966⟩,⟨Z903,(R u37 Z1970 37),Z3303,(R Z4079 u100 100)⟩⟩,⟨⟨(R u1 Z39 1),Z1194,Z2404,Z3620⟩,⟨(R u1 Z411 1),Z1510,Z2684,Z3878⟩,⟨Z683,(R u37 (R u1 Z1678 1) 37),(R u57 Z2926 57),(R Z3993 u100 100)⟩,⟨Z956,Z2052,Z3326,(R Z4108 u100 100)⟩⟩,⟨⟨(R u1 Z99 1),Z1224,(R (R Z2487 u80 80) u108 108),Z3752⟩,⟨Z496,Z1536,Z2766,Z3910⟩,⟨Z748,Z1808,(R u123 (R u121 Z3029 121) 123),Z4030⟩,⟨(R Z1015 u28 28),(R Z2196 u59 59),Z3446,Z4137⟩⟩,⟨⟨Z173,(R Z1312 u28 28),(R Z2615 u59 59),Z3797⟩,⟨Z543,Z1559,Z2812,Z3940⟩,⟨Z794,Z1905,(R Z3180 u64 64),Z4058⟩,⟨(R u21 Z1078 21),(R u37 Z2287 37),Z3509,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1157 85),Z2370,Z3579⟩,⟨Z345,(R u21 Z1452 21),Z2662,Z3860⟩,⟨Z621,(R Z1627 u28 28),Z2900,Z3972⟩,⟨Z926,(R u101 Z1988 101),Z3307,Z4086⟩⟩,⟨⟨(R u65 Z62 65),Z1201,Z2415,Z3663⟩,⟨(R (R Z455 u89 89) u105 105),Z1515,(R Z2696 u100 100),Z3882⟩,⟨Z703,(R u42 Z1726 42),(R u57 Z2947 57),Z4000⟩,⟨Z968,(R u57 (R u42 Z2067 42) 57),Z3333,(R Z4112 u100 100)⟩⟩,⟨⟨(R u65 Z115 65),Z1228,Z2562,Z3774⟩,⟨(R Z507 u106 106),Z1540,Z2771,Z3921⟩,⟨(R Z772 u80 80),Z1841,Z3052,(R Z4038 u100 100)⟩,⟨Z1038,(R u44 (R u42 Z2226 42) 44),Z3454,Z4143⟩⟩,⟨⟨Z181,(R (R Z1335 u89 89) u92 92),(R Z2643 u113 113),Z3817⟩,⟨Z547,(R u63 Z1566 63),(R u63 Z2823 63),Z3946⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),(R (R Z3205 u122 122) u125 125),Z4063⟩,⟨(R u21 Z1085 21),(R (R Z2325 u105 105) u125 125),Z3517,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1170 85),Z2382,Z3602⟩,⟨Z380,(R u85 Z1487 85),Z2666,Z3864⟩,⟨Z647,(R (R Z1631 u28 28) u64 64),Z2909,Z3978⟩,⟨Z932,Z2017,(R Z3312 u127 127),Z4096⟩⟩,⟨⟨(R u65 Z67 65),Z1215,(R Z2434 u127 127),Z3670⟩,⟨(R u42 Z472 42),Z1519,(R u37 (R u21 Z2716 21) 37),Z3896⟩,⟨(R Z720 u80 80),(R (R Z1760 u100 100) u106 106),(R u57 Z2951 57),Z4010⟩,⟨Z986,(R u44 (R u42 Z2130 42) 44),Z3351,Z4127⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1242 57),Z2580,Z3780⟩,⟨Z528,Z1544,Z2790,(R Z3928 u100 100)⟩,⟨Z779,(R u101 Z1891 101),(R u57 Z3111 57),Z4044⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u44 (R u42 Z2235 42) 44),Z3473,Z4148⟩⟩,⟨⟨Z262,(R (R Z1339 u89 89) u122 122),Z2650,Z3826⟩,⟨Z555,(R u63 Z1573 63),Z2839,Z3952⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1935 101),(R Z3210 u122 122),Z4070⟩,⟨(R u85 Z1107 85),(R u42 Z2336 42),Z3524,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1188,(R u63 Z2394 63),Z3616⟩,⟨(R Z404 u80 80),Z1503,Z2674,Z3874⟩,⟨Z656,(R (R Z1657 u80 80) u92 92),(R u57 Z2918 57),Z3986⟩,⟨Z944,Z2030,Z3321,(R Z4104 u100 100)⟩⟩,⟨⟨Z87,Z1219,(R Z2482 u108 108),Z3715⟩,⟨(R u42 Z479 42),Z1529,(R u101 (R u85 Z2742 85) 101),Z3905⟩,⟨Z728,Z1775,(R u57 Z2955 57),(R Z4022 u100 100)⟩,⟨Z995,Z2170,Z3424,Z4131⟩⟩,⟨⟨Z157,Z1288,Z2594,Z3786⟩,⟨Z534,Z1550,Z2802,Z3934⟩,⟨Z787,(R u101 Z1896 101),(R u57 Z3124 57),(R Z4053 u100 100)⟩,⟨(R u85 Z1066 85),(R u44 (R u42 Z2239 42) 44),Z3495,Z4156⟩⟩,⟨⟨Z291,(R (R Z1364 u28 28) u59 59),Z2654,Z3830⟩,⟨Z570,Z1587,Z2863,Z3958⟩,⟨Z897,Z1957,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4074⟩,⟨Z1129,(R u42 Z2346 42),Z3566,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1144 21),Z2359,Z3574⟩,⟨Z335,(R (R Z1388 u89 89) u92 92),Z2659,Z3854⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z1604 u127 127),(R Z2884 u64 64),Z3968⟩,⟨Z906,(R u37 Z1972 37),Z3304,(R Z4080 u100 100)⟩⟩,⟨⟨(R u1 Z43 1),Z1197,Z2409,Z3651⟩,⟨Z429,Z1511,Z2686,Z3879⟩,⟨Z694,(R u101 (R u65 Z1692 65) 101),(R u57 Z2927 57),(R Z3994 u100 100)⟩,⟨Z957,Z2053,Z3327,(R Z4109 u100 100)⟩⟩,⟨⟨(R u1 Z102 1),Z1225,(R u57 Z2490 57),Z3756⟩,⟨Z497,Z1537,Z2767,Z3914⟩,⟨Z749,Z1809,(R u123 (R u121 Z3039 121) 123),Z4031⟩,⟨Z1031,(R (R Z2218 u105 105) u108 108),Z3449,Z4138⟩⟩,⟨⟨Z175,Z1313,(R Z2616 u59 59),Z3799⟩,⟨Z544,(R u63 Z1560 63),Z2813,Z3942⟩,⟨Z796,(R u37 Z1907 37),(R Z3181 u64 64),Z4059⟩,⟨(R u21 Z1080 21),Z2299,Z3510,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1166 85),Z2371,Z3591⟩,⟨(R Z349 u69 69),Z1470,Z2663,Z3861⟩,⟨Z622,(R (R Z1628 u28 28) u64 64),Z2906,Z3973⟩,⟨Z927,(R u101 Z1997 101),Z3308,Z4088⟩⟩,⟨⟨(R u65 Z63 65),Z1202,Z2417,Z3665⟩,⟨Z459,Z1516,(R Z2697 u100 100),Z3883⟩,⟨Z707,(R u42 Z1729 42),(R u57 Z2948 57),Z4002⟩,⟨Z969,(R u57 (R u42 Z2070 42) 57),Z3337,Z4124⟩⟩,⟨⟨(R u65 Z116 65),Z1230,Z2563,Z3775⟩,⟨(R Z510 u106 106),Z1541,Z2776,Z3924⟩,⟨(R Z773 u80 80),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3074 u28 28) u59 59) u64 64),Z4040⟩,⟨(R Z1039 u92 92),(R u44 (R u42 Z2227 42) 44),Z3456,Z4144⟩⟩,⟨⟨Z184,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2647,Z3820⟩,⟨Z548,(R u63 Z1569 63),(R u63 Z2824 63),Z3948⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),(R (R Z3206 u122 122) u125 125),Z4066⟩,⟨(R u85 Z1103 85),Z2329,Z3519,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1180,(R u63 Z2385 63),Z3613⟩,⟨(R Z400 u80 80),(R (R Z1496 u89 89) u125 125),Z2667,Z3866⟩,⟨Z648,(R (R Z1632 u28 28) u64 64),Z2911,Z3979⟩,⟨Z936,Z2023,Z3317,Z4097⟩⟩,⟨⟨(R u65 Z69 65),Z1216,Z2435,Z3708⟩,⟨(R u42 Z475 42),Z1520,(R u37 (R u21 Z2719 21) 37),Z3897⟩,⟨(R Z721 u80 80),(R (R Z1762 u100 100) u106 106),(R u57 (R u42 Z2952 42) 57),Z4011⟩,⟨Z988,(R u44 (R u42 Z2132 42) 44),Z3352,Z4128⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1245 57),(R (R Z2588 u113 113) u122 122),Z3782⟩,⟨Z529,Z1545,Z2793,Z3930⟩,⟨Z780,(R u101 Z1892 101),(R u57 Z3112 57),Z4047⟩,⟨(R u85 Z1060 85),(R u44 (R u42 Z2236 42) 44),Z3488,Z4150⟩⟩,⟨⟨Z284,Z1341,Z2651,Z3827⟩,⟨Z557,Z1580,Z2842,Z3953⟩,⟨Z883,(R u101 Z1936 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4071⟩,⟨(R u85 Z1108 85),Z2339,Z3525,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨Z35,Z1189,(R u63 Z2398 63),Z3617⟩,⟨(R Z405 u80 80),Z1504,Z2677,Z3875⟩,⟨(R Z669 u69 69),(R (R Z1658 u80 80) u92 92),(R u57 Z2923 57),Z3988⟩,⟨Z945,Z2045,Z3322,(R Z4105 u100 100)⟩⟩,⟨⟨Z88,Z1220,(R (R Z2483 u80 80) u108 108),Z3719⟩,⟨Z486,Z1530,Z2753,(R Z3906 u100 100)⟩,⟨Z731,Z1782,(R u57 (R u42 Z2956 42) 57),Z4024⟩,⟨(R Z1011 u28 28),(R u44 Z2175 44),Z3425,Z4133⟩⟩,⟨⟨Z160,(R Z1309 u28 28),Z2601,Z3787⟩,⟨Z539,Z1553,Z2803,Z3936⟩,⟨Z789,(R u101 Z1898 101),Z3158,Z4055⟩,⟨(R u85 Z1069 85),(R u44 Z2240 44),Z3500,Z4157⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1365 u28 28) u59 59),Z2655,Z3832⟩,⟨(R (R Z612 u80 80) u92 92),Z1591,(R Z2880 u64 64),Z3959⟩,⟨Z898,Z1958,(R u63 (R Z3237 u59 59) 63),Z4075⟩,⟨(R u21 Z1130 21),(R u42 Z2348 42),Z3568,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1145 21),Z2365,Z3575⟩,⟨Z336,Z1447,Z2660,Z3858⟩,⟨Z618,Z1606,(R Z2885 u64 64),(R Z3969 u100 100)⟩,⟨Z923,(R u101 Z1985 101),Z3305,Z4083⟩⟩,⟨⟨(R u1 Z44 1),Z1199,Z2412,Z3658⟩,⟨(R u65 Z434 65),Z1512,Z2688,Z3880⟩,⟨Z697,(R u101 (R u65 Z1698 65) 101),(R u57 Z2928 57),Z3997⟩,⟨Z959,Z2057,Z3328,(R Z4110 u100 100)⟩⟩,⟨⟨(R u1 Z103 1),Z1226,Z2511,Z3762⟩,⟨Z499,Z1538,Z2768,Z3915⟩,⟨Z761,(R Z1814 u100 100),(R u123 (R u121 Z3040 121) 123),Z4034⟩,⟨Z1034,(R u44 (R u42 Z2224 42) 44),Z3451,Z4139⟩⟩,⟨⟨Z178,(R Z1314 u28 28),(R Z2618 u59 59),Z3810⟩,⟨Z545,(R u63 Z1562 63),(R u63 Z2814 63),Z3943⟩,⟨Z797,(R u37 Z1908 37),Z3183,Z4061⟩,⟨(R u21 Z1081 21),(R u101 Z2304 101),Z3512,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1167 85),Z2375,Z3595⟩,⟨Z353,(R u85 Z1475 85),Z2664,Z3862⟩,⟨(R Z643 u5 5),(R (R Z1629 u28 28) u64 64),Z2907,Z3974⟩,⟨Z929,(R u101 Z1999 101),Z3309,Z4090⟩⟩,⟨⟨(R u65 Z64 65),Z1213,Z2421,Z3666⟩,⟨Z465,Z1517,(R Z2698 u100 100),Z3884⟩,⟨(R Z718 u80 80),(R u42 Z1732 42),(R u57 (R u42 Z2949 42) 57),Z4004⟩,⟨Z970,(R u57 (R u42 Z2074 42) 57),Z3339,Z4125⟩⟩,⟨⟨(R u65 Z117 65),Z1231,Z2565,Z3776⟩,⟨Z512,Z1542,Z2777,Z3925⟩,⟨(R Z774 u80 80),(R u101 Z1889 101),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4042⟩,⟨(R Z1041 u92 92),(R u44 Z2228 44),Z3458,Z4145⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2648,Z3823⟩,⟨Z550,(R u63 Z1571 63),Z2829,(R Z3949 u100 100)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1933 101),(R (R Z3207 u122 122) u125 125),(R Z4067 u100 100)⟩,⟨(R u85 Z1104 85),Z2332,Z3521,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,(R u63 Z2390 63),Z3614⟩,⟨(R Z401 u80 80),Z1500,Z2668,Z3868⟩,⟨Z650,(R (R Z1655 u80 80) u92 92),(R u57 Z2915 57),Z3982⟩,⟨Z941,Z2025,Z3318,Z4098⟩⟩,⟨⟨(R u65 Z70 65),Z1217,(R u44 Z2448 44),Z3710⟩,⟨Z476,Z1525,(R u37 (R u21 Z2720 21) 37),Z3899⟩,⟨(R Z723 u80 80),Z1765,(R u57 Z2953 57),Z4012⟩,⟨Z989,(R u44 (R u42 Z2133 42) 44),Z3395,Z4129⟩⟩,⟨⟨Z141,(R u57 Z1248 57),(R (R Z2589 u113 113) u122 122),Z3783⟩,⟨Z531,Z1546,Z2794,Z3931⟩,⟨Z783,(R u101 Z1894 101),(R u63 (R u57 Z3117 57) 63),Z4050⟩,⟨(R u85 Z1061 85),(R u44 (R u42 Z2237 42) 44),Z3491,Z4151⟩⟩,⟨⟨Z287,Z1352,Z2652,Z3828⟩,⟨Z564,Z1582,(R Z2858 u127 127),Z3954⟩,⟨Z894,(R u101 Z1937 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4072⟩,⟨(R u85 Z1109 85),(R u42 Z2341 42),Z3563,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1191,(R u63 Z2401 63),Z3618⟩,⟨Z406,Z1506,Z2678,Z3876⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1672 1) 37),(R u57 Z2924 57),Z3991⟩,⟨Z946,Z2046,Z3323,(R Z4106 u100 100)⟩⟩,⟨⟨(R u1 Z90 1),Z1222,(R (R Z2484 u80 80) u108 108),Z3735⟩,⟨Z488,Z1532,Z2764,Z3908⟩,⟨Z742,Z1785,(R u123 (R u121 Z3027 121) 123),Z4026⟩,⟨(R Z1013 u28 28),(R u44 Z2179 44),Z3427,Z4134⟩⟩,⟨⟨Z163,(R Z1310 u28 28),Z2606,Z3789⟩,⟨Z541,Z1554,Z2806,Z3937⟩,⟨Z791,(R u101 Z1901 101),Z3178,Z4056⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2276,Z3501,Z4158⟩⟩,⟨⟨Z309,(R (R Z1366 u28 28) u59 59),Z2656,Z3833⟩,⟨(R (R Z613 u80 80) u108 108),Z1596,(R Z2881 u64 64),Z3962⟩,⟨Z899,(R u37 Z1960 37),Z3301,Z4076⟩,⟨(R u21 Z1131 21),Z2349,Z3569,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),Z2369,Z3577⟩,⟨Z344,(R u21 Z1449 21),Z2661,Z3859⟩,⟨Z619,Z1620,Z2897,Z3971⟩,⟨Z924,(R u101 Z1986 101),Z3306,Z4084⟩⟩,⟨⟨(R u1 Z45 1),Z1200,Z2413,Z3661⟩,⟨(R u65 Z437 65),Z1513,Z2691,Z3881⟩,⟨Z702,Z1724,(R (R u57 Z2929 57) u59 59),Z3998⟩,⟨Z967,(R Z2060 u100 100),Z3331,(R Z4111 u100 100)⟩⟩,⟨⟨(R u1 Z104 1),Z1227,Z2541,Z3763⟩,⟨Z502,Z1539,Z2770,Z3916⟩,⟨(R Z771 u80 80),(R u44 Z1820 44),(R u123 (R u121 Z3041 121) 123),Z4037⟩,⟨(R Z1036 u92 92),(R u44 (R u42 Z2225 42) 44),Z3452,Z4141⟩⟩,⟨⟨Z179,Z1331,(R Z2619 u59 59),Z3816⟩,⟨Z546,(R u63 Z1563 63),(R u63 Z2815 63),Z3945⟩,⟨Z799,(R u37 Z1910 37),Z3204,Z4062⟩,⟨(R u21 Z1083 21),(R u101 Z2317 101),Z3515,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1169 85),(R Z2380 u106 106),Z3596⟩,⟨Z378,(R u85 Z1481 85),Z2665,Z3863⟩,⟨Z645,(R Z1630 u64 64),Z2908,Z3977⟩,⟨Z930,Z2011,Z3310,Z4095⟩⟩,⟨⟨(R u65 Z65 65),Z1214,Z2426,Z3668⟩,⟨(R u42 Z469 42),Z1518,(R u37 (R u21 Z2710 21) 37),Z3886⟩,⟨(R Z719 u80 80),(R (R Z1759 u100 100) u106 106),(R u57 Z2950 57),Z4008⟩,⟨Z985,(R u57 Z2080 57),Z3341,Z4126⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1239 57),Z2567,Z3778⟩,⟨Z524,Z1543,Z2778,Z3927⟩,⟨(R Z775 u80 80),(R u101 Z1890 101),(R u63 (R u57 Z3106 57) 63),Z4043⟩,⟨(R u21 Z1044 21),(R u44 (R u42 Z2234 42) 44),Z3460,Z4146⟩⟩,⟨⟨Z261,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2649,Z3825⟩,⟨Z551,(R u63 Z1572 63),Z2838,Z3951⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1934 101),(R (R Z3209 u122 122) u125 125),Z4069⟩,⟨(R u85 Z1106 85),(R u42 Z2335 42),Z3522,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1187,(R u63 Z2392 63),Z3615⟩,⟨(R Z403 u80 80),Z1501,Z2672,Z3873⟩,⟨Z651,(R Z1656 u80 80),(R u57 Z2917 57),Z3984⟩,⟨Z943,Z2026,Z3319,Z4100⟩⟩,⟨⟨(R u65 Z71 65),Z1218,(R Z2459 u64 64),Z3713⟩,⟨(R u42 Z478 42),Z1527,(R u101 (R u85 Z2736 85) 101),Z3902⟩,⟨Z724,Z1773,(R u57 (R u42 Z2954 42) 57),Z4014⟩,⟨Z990,(R u42 Z2142 42),Z3410,Z4130⟩⟩,⟨⟨Z151,(R u57 Z1251 57),(R (R Z2591 u113 113) u122 122),Z3784⟩,⟨Z532,Z1548,Z2797,Z3932⟩,⟨Z785,(R u101 Z1895 101),(R u63 (R u57 Z3118 57) 63),Z4052⟩,⟨(R u85 Z1062 85),(R u44 (R u42 Z2238 42) 44),Z3493,Z4152⟩⟩,⟨⟨Z288,(R (R Z1363 u28 28) u59 59),Z2653,Z3829⟩,⟨Z565,Z1584,Z2859,Z3957⟩,⟨Z896,(R u101 Z1939 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4073⟩,⟨(R u85 Z1111 85),Z2343,Z3564,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1193,(R u63 Z2402 63),Z3619⟩,⟨(R u1 Z408 1),Z1507,Z2680,Z3877⟩,⟨Z671,(R u37 (R u1 Z1677 1) 37),(R u57 Z2925 57),Z3992⟩,⟨Z954,Z2051,Z3325,(R Z4107 u100 100)⟩⟩,⟨⟨(R u1 Z92 1),Z1223,(R (R Z2486 u80 80) u108 108),Z3746⟩,⟨Z491,Z1533,Z2765,Z3909⟩,⟨Z747,Z1791,(R u123 (R u121 Z3028 121) 123),Z4027⟩,⟨(R Z1014 u28 28),Z2188,Z3428,Z4136⟩⟩,⟨⟨Z172,(R Z1311 u28 28),Z2613,Z3792⟩,⟨Z542,(R u63 Z1557 63),(R u63 Z2811 63),Z3938⟩,⟨Z793,(R u101 (R Z1904 u69 69) 101),(R Z3179 u64 64),Z4057⟩,⟨(R u21 Z1077 21),(R u37 Z2278 37),Z3508,Z4162⟩⟩,⟨⟨Z331,(R Z1367 u59 59),Z2657,Z3835⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z1601 u127 127),Z2882,Z3965⟩,⟨Z901,(R u37 Z1961 37),Z3302,Z4077⟩,⟨(R u21 Z1133 21),Z2353,Z3570,(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
