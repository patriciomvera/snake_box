import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2752736 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 57349) (lf 57349)) (lf 1053944579064430754) (lf 15906480269) (lf 62129856946257)) (node (node (lf 112710479093893) (lf 12080021539) (lf 112710479093893) (lf 112710479093893)) (lf 1387141674136125476) (lf 1098999269653250196) (lf 17114833147)) (node (node (lf 14429642887) (lf 13087719478) (lf 14429642887) (lf 14429642887)) (lf 68723570810909) (lf 69825498701915) (lf 3383707)) (node (node (lf 29140078370853) (lf 139652339056726) (lf 29140078370853) (lf 29140078370853)) (lf 8412670172896167502018) (lf 6912794663) (lf 3359055))) (node (node (node (lf 1089541) (lf 123154966773776) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 14966972615) (lf 2056439)) (node (node (lf 10134659219) (lf 15301640227) (lf 10134659219) (lf 10134659219)) (lf 30239992635415) (lf 1108007568553853078) (lf 141304224522429)) (node (node (lf 10404224882845128286226) (lf 14228676692) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8523341883) (lf 140202833862875) (lf 3227943)) (node (node (lf 8412526037914533249156) (lf 15435915366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 118210990497927) (lf 7584145481) (lf 3178845))) (node (node (node (lf 2617434119) (lf 116558702215196) (lf 2617434119) (lf 2617434119)) (lf 16040452263) (lf 1008921229322191048) (lf 16980549845)) (node (node (lf 10182836931262867980292) (lf 98967321215016) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 101717107974313) (lf 53332555817045) (lf 141304358887647)) (node (node (lf 103914386186381) (lf 16913031292) (lf 103914386186381) (lf 103914386186381)) (lf 139650796044470) (lf 141302345490641) (lf 3506485)) (node (node (lf 127005338427527) (lf 17046683760) (lf 127005338427527) (lf 127005338427527)) (lf 114912455598217) (lf 909419) (lf 3178861))) (node (node (node (lf 11342520455) (lf 548894) (lf 11342520455) (lf 11342520455)) (lf 97318457409680) (lf 1744981) (lf 3080313)) (node (node (lf 117110136348821) (lf 100067638165556) (lf 117110136348821) (lf 117110136348821)) (lf 16845873339) (lf 121510733455517) (lf 141304291852512)) (node (node (lf 794655) (lf 125358553464916) (lf 794655) (lf 794655)) (lf 46734412161093) (lf 7315693637) (lf 3178821)) (node (lf 828755251310133384) (lf 1794243) (lf 130307497500845) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (lf 4094009381) (lf 6376005711) (lf 13577312605488510795824)) (node (node (lf 113809185431687) (lf 548899) (lf 113809185431687) (lf 113809185431687)) (lf 1387141674136010772) (lf 1540282755446358038) (lf 17114816699)) (node (node (lf 963870385950048390) (lf 123157516910646) (lf 963870385950048390) (lf 963870385950048390)) (lf 103915996946589) (lf 69825498701903) (lf 3293461)) (node (node (lf 55528894275589) (lf 15772418144) (lf 55528894275589) (lf 55528894275589)) (lf 8412670172895966150788) (lf 131407143297191) (lf 3473749))) (node (node (node (lf 9463472261) (lf 136349106503696) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 16040714383) (lf 2056419)) (node (node (lf 10403111059) (lf 876579) (lf 10403111059) (lf 10403111059)) (lf 1396149973036613654) (lf 8255152219) (lf 9445872513899808129212)) (node (node (lf 119857237680274) (lf 15033983072) (lf 119857237680274) (lf 119857237680274)) (lf 4228243487) (lf 140202699612375) (lf 3522857)) (node (node (lf 30239321546759) (lf 138553901154406) (lf 30239321546759) (lf 30239321546759)) (lf 127007486173319) (lf 6912811049) (lf 3318163))) (node (node (node (lf 10134560903) (lf 126454307012636) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 5839167571) (lf 16443416757)) (node (node (lf 14295408787) (lf 109962437656616) (lf 14295408787) (lf 14295408787)) (lf 136901614297257) (lf 53332555767885) (lf 9445881521099734106334)) (node (node (lf 990895282651873428) (lf 117661166649416) (lf 990895282651873428) (lf 990895282651873428)) (lf 516157) (lf 140752589668572) (lf 3424567)) (node (lf 8486322024707295297670) (lf 114362699792520) (lf 1958123) (lf 3342703))) (node (node (node (lf 92918464454789) (lf 14362001438) (lf 92918464454789) (lf 92918464454789)) (lf 3557187603) (lf 1531274456545771588) (lf 1153058410315284664)) (node (node (lf 30238650327059) (lf 116560312827956) (lf 30238650327059) (lf 30238650327059)) (lf 16845856923) (lf 123709890928797) (lf 3195139)) (node (node (lf 794641) (lf 14227996756) (lf 794641) (lf 794641)) (lf 55531042021381) (lf 13134568224772871192612) (lf 3342661)) (node (lf 483373) (lf 6241755205) (lf 69826572574823) (lf 3162491)))) (node (node (node (node (lf 1335429) (lf 10939924496) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 5302181903) (lf 811059)) (node (node (lf 936828446616682632) (lf 13422362659) (lf 936828446616682632) (lf 936828446616682632)) (lf 6936804533563976614036) (lf 122609976631495) (lf 1711436586065690684)) (node (node (lf 12416360585) (lf 15772074038) (lf 12416360585) (lf 12416360585)) (lf 851282596235411612) (lf 69825364451359) (lf 3293463)) (node (node (lf 125905692598437) (lf 139653010145376) (lf 125905692598437) (lf 125905692598437)) (lf 47833655336967) (lf 1108012517094375590) (lf 3408215))) (node (node (node (lf 10000375941) (lf 10469269532) (lf 10000375941) (lf 10000375941)) (lf 7449600047) (lf 62128917192777) (lf 1859763)) (node (node (lf 14161240211) (lf 917539) (lf 14161240211) (lf 14161240211)) (lf 101717107859607) (lf 14832853147) (lf 69827243663455)) (node (node (lf 1286173) (lf 15436636262) (lf 1286173) (lf 1286173)) (lf 69823216705567) (lf 1144037465621446862) (lf 3260715)) (node (node (lf 88859811084653856798556166) (lf 16643981419) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8486466154191170060422) (lf 8121000009) (lf 3514795))) (node (node (node (lf 13355835527) (lf 136349911810076) (lf 13355835527) (lf 13355835527)) (lf 3288703017) (lf 5839151123) (lf 16712130743)) (node (node (lf 10537312389) (lf 125355600674856) (lf 10537312389) (lf 10537312389)) (lf 16711622837) (lf 68725987057693) (lf 9445881518900173848766)) (node (node (lf 2080595991) (lf 13422649416) (lf 2080595991) (lf 2080595991)) (lf 581699) (lf 1859683) (lf 3359035)) (node (lf 92919941079177) (lf 745551) (lf 68727060930661) (lf 3359091))) (node (node (node (lf 110512261111941) (lf 876574) (lf 110512261111941) (lf 110512261111941)) (lf 12550840499) (lf 1531274456545656852) (lf 2056315)) (node (node (lf 47830836371463) (lf 126455917625396) (lf 47830836371463) (lf 47830836371463)) (lf 68723570860085) (lf 139103053717709) (lf 3293443)) (node (node (lf 319523) (lf 123159664394326) (lf 319523) (lf 319523)) (lf 112713432342661) (lf 1062975421309026468) (lf 3342663)) (node (lf 1417379) (lf 14832771277) (lf 69826438291503) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 9664225296) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 14027448519) (lf 2056437)) (node (node (lf 936845489248239752) (lf 14362001443) (lf 936845489248239752) (lf 936845489248239752)) (lf 9002857884217955877012) (lf 1108007568553951430) (lf 139105067180221)) (node (node (lf 101165137297544) (lf 139650191573046) (lf 101165137297544) (lf 101165137297544)) (lf 1135011022027194524) (lf 69825364353055) (lf 3178789)) (node (node (lf 125906229502117) (lf 15301738596) (lf 125906229502117) (lf 125906229502117)) (lf 118211393167559) (lf 8121016421) (lf 3539287))) (node (node (node (lf 13221666949) (lf 100066027552796) (lf 13221666949) (lf 13221666949)) (lf 11879702671) (lf 123709085556937) (lf 16712114405)) (node (node (lf 46732801122323) (lf 16912449571) (lf 46732801122323) (lf 46732801122323)) (lf 9076653869361651925142) (lf 14698569883) (lf 1720444884026638398)) (node (node (lf 51129237069845) (lf 1597552) (lf 51129237069845) (lf 51129237069845)) (lf 96114251522628260181950494) (lf 6510321745) (lf 3375413)) (node (node (lf 100616656707719) (lf 17046683755) (lf 100616656707719) (lf 100616656707719)) (lf 5436416071) (lf 8121098281) (lf 3457381))) (node (node (node (lf 7305658333200028598407) (lf 1335326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7583703057) (lf 14698602707) (lf 16577781975)) (node (node (lf 14295408773) (lf 11275206696) (lf 14295408773) (lf 14295408773)) (lf 8254890043) (lf 123709890978005) (lf 141304358969569)) (node (node (lf 253981) (lf 138551887888456) (lf 253981) (lf 253981)) (lf 1630403) (lf 1876069) (lf 3375425)) (node (lf 101716168319113) (lf 1794253) (lf 110016382146554406048989228) (lf 3252619))) (node (node (node (lf 7379454313395251101828) (lf 16912449566) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12550824083) (lf 1098999269653364932) (lf 8523833435)) (node (node (lf 10256777031044682629126) (lf 136351522422836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 8389107757) (lf 9298167940976811344076) (lf 3416479)) (node (node (lf 1368227) (lf 15772336214) (lf 1368227) (lf 1368227)) (lf 125908377247941) (lf 1892455) (lf 3244363)) (node (lf 1532079) (lf 15906480325) (lf 131407143362735) (lf 3506557))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (lf 1417261) (lf 8707854109071898083468) (lf 62129856946225)) (node (node (lf 112711552966797) (lf 12080930868) (lf 112711552966797) (lf 112711552966797)) (lf 1387141674136125460) (lf 1761367) (lf 16980599003)) (node (node (lf 14429905047) (lf 109963377180726) (lf 14429905047) (lf 14429905047)) (lf 103916399665309) (lf 53332690001999) (lf 3391763)) (node (node (lf 29139809902597) (lf 125359358771296) (lf 29139809902597) (lf 29139809902597)) (lf 7822338331541218279556) (lf 61029808136231) (lf 3375445))) (node (node (node (lf 2483200005) (lf 125353990062096) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 16040714439) (lf 2023651)) (node (node (lf 10403094675) (lf 15302156388) (lf 10403094675) (lf 10403094675)) (lf 1396149973036711974) (lf 9076798001593970114710) (lf 9445872513900345131228)) (node (node (lf 10404369013426501156891) (lf 14362001475) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228309039) (lf 123710025162959) (lf 3309863)) (node (node (lf 8412526040113556504708) (lf 15772467302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 127007083520135) (lf 7584145449) (lf 3277149))) (node (node (node (lf 4764917767) (lf 117658213859356) (lf 4764917767) (lf 4764917767)) (lf 12819226767) (lf 941365585509941392) (lf 16980549813)) (node (node (lf 10182981046450943836164) (lf 100066832859176) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12416639157) (lf 68725987057755) (lf 141304358887615)) (node (node (lf 121506572181645) (lf 17046683715) (lf 121506572181645) (lf 121506572181645)) (lf 139650796044462) (lf 141302345474257) (lf 3522869)) (node (node (lf 127005875298439) (lf 138555109113976) (lf 127005875298439) (lf 127005875298439)) (lf 114362699792580) (lf 876643) (lf 3309933))) (node (node (node (lf 13490004103) (lf 1597470) (lf 13490004103) (lf 13490004103)) (lf 1466419) (lf 51132995625029) (lf 141303956283577)) (node (node (lf 117110136283269) (lf 12080144436) (lf 117110136283269) (lf 117110136283269)) (lf 12819325083) (lf 139103053766813) (lf 141304157634784)) (node (node (lf 237585) (lf 126458065109076) (lf 237585) (lf 237585)) (lf 55531042054213) (lf 7315693605) (lf 3227973)) (node (lf 828759099802173576) (lf 1053962173398220994) (lf 1067481769849749676) (lf 3473785)))) (node (node (node (node (lf 9518817198302440767492) (lf 85771570872336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234853) (lf 7449747535) (lf 1007715)) (node (node (lf 113261375774854) (lf 1597475) (lf 113261375774854) (lf 113261375774854)) (lf 103915996995749) (lf 1540278906820018198) (lf 9372081034554964132026)) (node (node (lf 10134659209) (lf 125356540198966) (lf 10134659209) (lf 10134659209)) (lf 139100905971885) (lf 69825498701855) (lf 3162391)) (node (node (lf 88255274378863047984037892) (lf 15033303136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1630279) (lf 1108016365720846534) (lf 3490133))) (node (node (node (lf 10000343173) (lf 138548129792016) (lf 10000343173) (lf 10000343173)) (lf 3154436111) (lf 1712209) (lf 2056403)) (node (node (lf 12013723795) (lf 1925155) (lf 12013723795) (lf 12013723795)) (lf 11437260579116744491030) (lf 104576584825608357357961242) (lf 9335178535360133824700)) (node (node (lf 119859250954395) (lf 15301640259) (lf 119859250954395) (lf 119859250954395)) (lf 8523341871) (lf 140202699579599) (lf 3162411)) (node (node (lf 56628540153895) (lf 139653412798566) (lf 56628540153895) (lf 56628540153895)) (lf 127008023044231) (lf 8121098341) (lf 3375457))) (node (node (node (lf 11208302727) (lf 10469859356) (lf 11208302727) (lf 11208302727)) (lf 3288719401) (lf 6107603027) (lf 17114800375)) (node (node (lf 99516339626131) (lf 116559507521576) (lf 99516339626131) (lf 99516339626131)) (lf 16711622839) (lf 68725987057749) (lf 9445881521099734106302)) (node (node (lf 990895282651873420) (lf 123158724870216) (lf 990895282651873420) (lf 990895282651873420)) (lf 175926021685296) (lf 1153045214564942032) (lf 3473719)) (node (lf 1384489) (lf 114362699776136) (lf 1925347) (lf 3408241))) (node (node (node (lf 110510650499205) (lf 15033171998) (lf 110510650499205) (lf 110510650499205)) (lf 3959873587) (lf 1531274456545771540) (lf 136905708437688)) (node (node (lf 47830836371475) (lf 117659824472116) (lf 47830836371475) (lf 47830836371475)) (lf 9224227824150620029082) (lf 139103322218701) (lf 3227907)) (node (node (lf 1297089471254331408) (lf 136353669906516) (lf 1297089471254331408) (lf 1297089471254331408)) (lf 97926681079912863791333380) (lf 130307497435301) (lf 3211591)) (node (lf 483363) (lf 7315497029) (lf 69826572574799) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 92368640737296) (lf 1597573) (lf 1597573)) (lf 11879686285) (lf 7449862223) (lf 679987)) (node (node (lf 7674638247921714299016) (lf 13423108168) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9002857885867424759972) (lf 118211661586583) (lf 1711436586065559612)) (node (node (lf 101165137297544) (lf 12214730806) (lf 101165137297544) (lf 101165137297544)) (lf 1135011022429913260) (lf 69825364418639) (lf 3162395)) (node (node (lf 99517145063557) (lf 126459138850916) (lf 99517145063557) (lf 99517145063557)) (lf 56630687948871) (lf 1108016365720617126) (lf 3424599))) (node (node (node (lf 11074117765) (lf 10940022812) (lf 11074117765) (lf 11074117765)) (lf 91277957943850287122137102) (lf 123709085573321) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 1335408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105015642742935) (lf 14967070931) (lf 1720444884832075870)) (node (node (lf 1946378261) (lf 1925187) (lf 1946378261) (lf 1946378261)) (lf 69823216672815) (lf 1144036915530088654) (lf 3309867)) (node (node (lf 100617059377319) (lf 16644923512) (lf 100617059377319) (lf 100617059377319)) (lf 8486466157489704943750) (lf 8120999977) (lf 3228003))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (lf 7583703085) (lf 14430150867) (lf 17114783975)) (node (node (lf 12147990677) (lf 126455112319016) (lf 12147990677) (lf 12147990677)) (lf 16711622825) (lf 68725718556749) (lf 9408965512754617893054)) (node (node (lf 4228112411) (lf 15772221512) (lf 4228112411) (lf 4228112411)) (lf 680003) (lf 6913040483) (lf 3391803)) (node (lf 101716705222823) (lf 12175328519692063703106) (lf 68727060930637) (lf 3391859))) (node (node (node (lf 11342585993) (lf 1925150) (lf 11342585993) (lf 11342585993)) (lf 12148170899) (lf 121510330785989) (lf 8523849851)) (node (node (lf 47832447049751) (lf 12080472116) (lf 47832447049751) (lf 47832447049751)) (lf 4094074925) (lf 121510330736797) (lf 3318163)) (node (node (lf 417827) (lf 125358687682646) (lf 417827) (lf 417827)) (lf 125908377215173) (lf 1099004218327990436) (lf 3408201)) (node (lf 1532077) (lf 15906513101) (lf 110620845065368920025317422) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 13087408144) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 14966989007) (lf 2007267)) (node (node (lf 1543675923) (lf 14362632278) (lf 1543675923) (lf 1543675923)) (lf 9002857885867424645268) (lf 999917328870719638) (lf 141304224719037)) (node (node (lf 12349259912) (lf 13422362691) (lf 12349259912) (lf 12349259912)) (lf 1564735) (lf 105784551419033653416149022) (lf 3227941)) (node (node (lf 125906229436549) (lf 136354743648356) (lf 125906229436549) (lf 125906229436549)) (lf 127007486189767) (lf 6913040457) (lf 3391835))) (node (node (node (lf 13221798021) (lf 10469531676) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 114912724066449) (lf 16712114389)) (node (node (lf 29139004465157) (lf 16912769148) (lf 29139004465157) (lf 29139004465157)) (lf 9076626847213796245654) (lf 16846119067) (lf 141304358985967)) (node (node (lf 51131384569883) (lf 16643981379) (lf 51131384569883) (lf 51131384569883)) (lf 140200551866551) (lf 1585320401457348688) (lf 3391797)) (node (node (lf 127005875314855) (lf 17047576702) (lf 127005875314855) (lf 127005875314855)) (lf 12101424440460528091144) (lf 7583899689) (lf 3359079))) (node (node (node (lf 1122313) (lf 11274616862) (lf 1122313) (lf 1122313)) (lf 97318524493969) (lf 14430134419) (lf 16577781943)) (node (node (lf 14295670933) (lf 136350717116456) (lf 14295670933) (lf 14295670933)) (lf 94905178124558541550665754) (lf 139103322218715) (lf 141304224751841)) (node (node (lf 6509813789) (lf 139651399532616) (lf 6509813789) (lf 6509813789)) (lf 1728707) (lf 7315693667) (lf 3408193)) (node (lf 6789194545579406164104) (lf 1695939) (lf 110016824881924623630434348) (lf 3375481))) (node (node (node (lf 86321394720901) (lf 17046683678) (lf 86321394720901) (lf 86321394720901)) (lf 6863008549520194945170) (lf 990909030104334484) (lf 8523833403)) (node (node (lf 12282159251) (lf 138550545711156) (lf 12282159251) (lf 12282159251)) (lf 8389107741) (lf 9298167940976811278492) (lf 3449251)) (node (node (lf 1466531) (lf 14362214486) (lf 1466531) (lf 1466531)) (lf 117111747289221) (lf 6913024039) (lf 3260747)) (node (lf 1925295) (lf 13758931085) (lf 1144045712696983758) (lf 3539325))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (lf 3288703013) (lf 1695823) (lf 7584210993)) (node (node (lf 918828891648401540) (lf 12214255651) (lf 918828891648401540) (lf 918828891648401540)) (lf 1387137825643986964) (lf 52232641372183) (lf 16980598971)) (node (node (lf 118209782145171) (lf 116560447045686) (lf 118209782145171) (lf 118209782145171)) (lf 139100906021045) (lf 69825498701911) (lf 3178773)) (node (node (lf 55528894308389) (lf 126458870415456) (lf 55528894308389) (lf 55528894308389)) (lf 8412634141899923931268) (lf 13208364209366475784230) (lf 3391829))) (node (node (node (lf 4630683653) (lf 126453501706256) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 13893165199) (lf 2023635)) (node (node (lf 12013707411) (lf 15435874339) (lf 12013707411) (lf 12013707411)) (lf 1396149973036711958) (lf 1794139) (lf 9445872513900345131196)) (node (node (lf 120407060603027) (lf 14362894422) (lf 120407060603027) (lf 120407060603027)) (lf 4228309023) (lf 140202833862871) (lf 3408169)) (node (node (lf 1368103) (lf 15435956326) (lf 1368103) (lf 1368103)) (lf 127008023109831) (lf 8121016393) (lf 3293533))) (node (node (node (lf 4765048839) (lf 123155772080156) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 1008921229322190992) (lf 16443547861)) (node (node (lf 10537312403) (lf 11274838056) (lf 10537312403) (lf 10537312403)) (lf 136901614297269) (lf 68725718605909) (lf 141304358756543)) (node (node (lf 846763051944411276) (lf 17047249022) (lf 846763051944411276) (lf 846763051944411276)) (lf 139650796011694) (lf 1153045214564942032) (lf 3359031)) (node (node (lf 6715398561535624495238) (lf 139654620758136) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 936859236700815496) (lf 1007723) (lf 3211631))) (node (node (node (lf 110512261111943) (lf 13422362654) (lf 110512261111943) (lf 110512261111943)) (lf 3691421747) (lf 51132995624981) (lf 140754200477940)) (node (node (lf 7822230220957683957892) (lf 13087703092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16845889723) (lf 123709890928845) (lf 3162371)) (node (node (lf 6509797393) (lf 14227955796) (lf 6509797393) (lf 6509797393)) (lf 46734143692805) (lf 6778560549) (lf 3260741)) (node (lf 828759099802157192) (lf 1679437) (lf 1135037413930401964) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 9663922192) (lf 1106053) (lf 1106053)) (lf 7315365933) (lf 6375989319) (lf 1007699)) (node (node (lf 3288473609) (lf 1335363) (lf 3288473609) (lf 3288473609)) (lf 103916265447589) (lf 1540282755446259734) (lf 2072701)) (node (node (lf 12416376981) (lf 126456051843126) (lf 12416376981) (lf 12416376981)) (lf 139100905971869) (lf 69825364451415) (lf 3211543)) (node (node (lf 99517413531813) (lf 136354475212896) (lf 99517413531813) (lf 99517413531813)) (lf 47834058006599) (lf 1108016365720846502) (lf 3539285))) (node (node (node (lf 11074084997) (lf 139647641436176) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 62127843434569) (lf 2056371)) (node (node (lf 14161207443) (lf 1335403) (lf 14161207443) (lf 14161207443)) (lf 105015777091751) (lf 14967087323) (lf 9445872510601273245884)) (node (node (lf 981886983818403986) (lf 15302418532) (lf 981886983818403986) (lf 981886983818403986)) (lf 8523341855) (lf 1144037465621479638) (lf 3195179)) (node (node (lf 56628540203047) (lf 917611) (lf 56628540203047) (lf 56628540203047)) (lf 7896134315035445444742) (lf 7584129097) (lf 3408225))) (node (node (node (lf 13355786375) (lf 15771861020) (lf 13355786375) (lf 13355786375)) (lf 3288719377) (lf 5704933395) (lf 16712130791)) (node (node (lf 117108525670547) (lf 117659019165736) (lf 117108525670547) (lf 117108525670547)) (lf 12416622761) (lf 53332555767837) (lf 9445881521099733975230)) (node (node (lf 8117414155484147122316) (lf 125357748158536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1597507) (lf 140752589668560) (lf 3506487)) (node (lf 26940786663461) (lf 647245) (lf 2056427) (lf 3457393))) (node (node (node (lf 11342520453) (lf 15301640222) (lf 11342520453) (lf 11342520453)) (lf 3691405331) (lf 1531270608053633044) (lf 140754200477880)) (node (node (lf 47832446984211) (lf 123157382692916) (lf 47832446984211) (lf 47832446984211)) (lf 1548349) (lf 123709890863261) (lf 3252619)) (node (node (lf 1335331) (lf 138552693194836) (lf 1335331) (lf 1335331)) (lf 117111747322053) (lf 1099008066820260036) (lf 3227975)) (node (lf 10994736881380318609442) (lf 7315628109) (lf 69826572574767) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 98965710602256) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 7449731087) (lf 1666398938913718322)) (node (node (lf 936845489248256140) (lf 14227767331) (lf 936845489248256140) (lf 936845489248256140)) (lf 9002857885867424759956) (lf 122609976533143) (lf 1711436585126035516)) (node (node (lf 10067542152) (lf 136351656640566) (lf 10067542152) (lf 10067542152)) (lf 1135011022429913244) (lf 52232641437727) (lf 3293467)) (node (node (lf 125906229469349) (lf 15301697636) (lf 125906229469349) (lf 125906229469349)) (lf 56630687883271) (lf 9076870067985174806694) (lf 3473751))) (node (node (node (lf 13221601413) (lf 92369446043676) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 114912858284177) (lf 9224480056518695862450)) (node (node (lf 1220629) (lf 16643981347) (lf 1220629) (lf 1220629)) (lf 7010591510958326464662) (lf 16846151899) (lf 1720444884832075838)) (node (node (lf 6241361947) (lf 1597547) (lf 6241361947) (lf 6241361947)) (lf 69823216672799) (lf 1843297) (lf 3326251)) (node (node (lf 96218610196615) (lf 16912449643) (lf 96218610196615) (lf 96218610196615)) (lf 1646665) (lf 6778593321) (lf 3309923))) (node (node (node (lf 13355901063) (lf 139648446742556) (lf 13355901063) (lf 13355901063)) (lf 3288670225) (lf 14698586323) (lf 17114783959)) (node (node (lf 14295474325) (lf 11275165736) (lf 14295474325) (lf 14295474325)) (lf 1116994424628740264) (lf 68725718556701) (lf 141304359002361)) (node (node (lf 4228112407) (lf 13422690376) (lf 4228112407) (lf 4228112407)) (lf 811075) (lf 106993846205060452603936802) (lf 3522875)) (node (lf 101716168335497) (lf 1695949) (lf 68727060930605) (lf 3506547))) (node (node (node (lf 13490069641) (lf 917534) (lf 13490069641) (lf 13490069641)) (lf 12550856883) (lf 117112149942421) (lf 8389615707)) (node (node (lf 47832446984199) (lf 15772057652) (lf 47832446984199) (lf 47832446984199)) (lf 4094074909) (lf 139103053717661) (lf 3326211)) (node (node (lf 811043) (lf 126458199326806) (lf 811043) (lf 811043)) (lf 117111478853765) (lf 9003074083391570215076) (lf 3162443)) (node (lf 1925293) (lf 14027432077) (lf 140203773452495) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 116557896908816) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 16040730831) (lf 2007251)) (node (node (lf 1812111379) (lf 15033172003) (lf 1812111379) (lf 1812111379)) (lf 1499191) (lf 1108007568553951382) (lf 141304224653533)) (node (node (lf 12349243528) (lf 13423370312) (lf 12349243528) (lf 12349243528)) (lf 4228341815) (lf 105785658228184424664121374) (lf 3309861)) (node (node (lf 6641602578041397330052) (lf 138553766936676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 113812943986823) (lf 6913040425) (lf 3440987))) (node (node (node (lf 7231862348606289805445) (lf 13087506460) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226791) (lf 123709085556881) (lf 16712114357)) (node (node (lf 46732801187861) (lf 17046683683) (lf 46732801187861) (lf 46732801187861)) (lf 9076653869361651826838) (lf 9224371956933029675162) (lf 141304358985951)) (node (node (lf 4093878293) (lf 16644595832) (lf 4093878293) (lf 4093878293)) (lf 140200551833775) (lf 123710025212113) (lf 3424565)) (node (node (lf 127004935774343) (lf 16643981424) (lf 127004935774343) (lf 127004935774343)) (lf 114912455614661) (lf 8120770601) (lf 3408231))) (node (node (node (lf 9731907719) (lf 12080021534) (lf 9731907719) (lf 9731907719)) (lf 97318390276241) (lf 14698569875) (lf 16577650871)) (node (node (lf 99516339626117) (lf 138549740404776) (lf 99516339626117) (lf 99516339626117)) (lf 12819341499) (lf 123709890977949) (lf 141304291885304)) (node (node (lf 253969) (lf 117661971955796) (lf 253969) (lf 253969)) (lf 1859779) (lf 6778806309) (lf 3522881)) (node (lf 828759099802173604) (lf 1794255) (lf 139104127590605) (lf 3408249))) (node (node (node (lf 95118293082253) (lf 11274616867) (lf 95118293082253) (lf 95118293082253)) (lf 1482805) (lf 1098999269653364884) (lf 8255135803)) (node (node (lf 14429642899) (lf 139650057355316) (lf 14429642899) (lf 14429642899)) (lf 33538661785629) (lf 1826911) (lf 3514795)) (node (node (lf 1859747) (lf 136353804124246) (lf 1859747) (lf 1859747)) (lf 125907840311429) (lf 7449927751) (lf 3293515)) (node (lf 1532067) (lf 15906611405) (lf 1076488969238724782) (lf 3359103))))) (node (node (node (node (node (lf 286727) (lf 3506559) (lf 286727) (lf 286727)) (lf 7315267629) (lf 5436465223) (lf 7584194609)) (node (node (lf 918828892453707908) (lf 12215148598) (lf 918828892453707908) (lf 918828892453707908)) (lf 11363464594523139899412) (lf 1540282755446358086) (lf 17114816731)) (node (node (lf 118209782145159) (lf 117659958689846) (lf 118209782145159) (lf 118209782145159)) (lf 139100906021021) (lf 53332690001951) (lf 3227925)) (node (node (lf 55528894341157) (lf 15033262176) (lf 55528894341157) (lf 55528894341157)) (lf 8412670170696942895236) (lf 127008828350631) (lf 3424597))) (node (node (node (lf 4630814725) (lf 9664593936) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 16040845519) (lf 2023603)) (node (node (lf 14161191059) (lf 15436374118) (lf 14161191059) (lf 14161191059)) (lf 1396146124410372118) (lf 6376104027) (lf 9445872513900345000124)) (node (node (lf 120409073885339) (lf 15033172035) (lf 120409073885339) (lf 120409073885339)) (lf 8523341879) (lf 140202833862863) (lf 3457321)) (node (node (lf 30239724216359) (lf 136354877866086) (lf 30239724216359) (lf 30239724216359)) (lf 118211393151111) (lf 8121016361) (lf 3211615))) (node (node (node (lf 9597689991) (lf 125354795368476) (lf 9597689991) (lf 9597689991)) (lf 16040452239) (lf 1728595) (lf 16443547829)) (node (node (lf 12147925139) (lf 13087604776) (lf 12147925139) (lf 12147925139)) (lf 12416639145) (lf 68725718605853) (lf 140204578824383)) (node (node (lf 990878240020267148) (lf 116561655005256) (lf 990878240020267148) (lf 990878240020267148)) (lf 4228358193) (lf 123709958095056) (lf 3408183)) (node (node (lf 8486285992611741450374) (lf 139654889193596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 110514207752328) (lf 1941739) (lf 3285391))) (node (node (node (lf 9731907717) (lf 14227767326) (lf 9731907717) (lf 9731907717)) (lf 3959857203) (lf 51132995510293) (lf 1153058410315284664)) (node (node (lf 1237015) (lf 109963242962996) (lf 1237015) (lf 1237015)) (lf 12550824091) (lf 139103322218709) (lf 3187075)) (node (node (lf 794653) (lf 15772319828) (lf 794653) (lf 794653)) (lf 55531042086981) (lf 59930162274341) (lf 3293509)) (node (lf 385069) (lf 7315529805) (lf 1957999) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 9663963152) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 7449731143) (lf 1007667)) (node (node (lf 792713258540826760) (lf 1597603) (lf 792713258540826760) (lf 792713258540826760)) (lf 101716973625493) (lf 12617996332616565440534) (lf 1711436586065690716)) (node (node (lf 12416376969) (lf 12214689846) (lf 12416376969) (lf 12416376969)) (lf 139100905906333) (lf 52232909938719) (lf 3277079)) (node (node (lf 95119098552453) (lf 138553498501216) (lf 95119098552453) (lf 95119098552453)) (lf 56630687899719) (lf 1071983720075411622) (lf 3359063))) (node (node (node (lf 13221568645) (lf 10469228572) (lf 13221568645) (lf 13221568645)) (lf 4228243471) (lf 44535388905489) (lf 1859795)) (node (node (lf 12013756563) (lf 1925283) (lf 12013756563) (lf 12013756563)) (lf 105015777091735) (lf 16846135515) (lf 2089087)) (node (node (lf 119859250946194) (lf 15435874371) (lf 119859250946194) (lf 119859250946194)) (lf 69823216705591) (lf 1144037465621479630) (lf 3244331)) (node (node (lf 56628540137479) (lf 1925232) (lf 56628540137479) (lf 56628540137479)) (lf 8486430125394151096454) (lf 7584129065) (lf 3490145))) (node (node (node (lf 11208351879) (lf 10469900316) (lf 11208351879) (lf 11208351879)) (lf 7583703087) (lf 6107619411) (lf 16712130775)) (node (node (lf 117110136283283) (lf 123156577386536) (lf 117110136283283) (lf 117110136283283)) (lf 136901614280873) (lf 68725987057741) (lf 9445881521099197104318)) (node (node (lf 990895282651824268) (lf 126457259802696) (lf 990895282651824268) (lf 990895282651824268)) (lf 565315) (lf 140752589652176) (lf 3522871)) (node (lf 10920688686960707141640) (lf 745549) (lf 1941613) (lf 3482023))) (node (node (node (lf 13490004101) (lf 15435874334) (lf 13490004101) (lf 13490004101)) (lf 12282405043) (lf 12544200348022960848916) (lf 140754200461496)) (node (node (lf 30238650327047) (lf 125356405981236) (lf 30238650327047) (lf 30238650327047)) (lf 4094124085) (lf 139103322218653) (lf 3260675)) (node (node (lf 303139) (lf 139652204838996) (lf 303139) (lf 303139)) (lf 125907840344261) (lf 1099008066820260004) (lf 3293511)) (node (lf 1433773) (lf 14027432133) (lf 69826438291535) (lf 3342715)))) (node (node (node (node (lf 1335431) (lf 100065222246416) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 100949364644900102929432590) (lf 2023669)) (node (node (lf 936845489248256136) (lf 14228414548) (lf 936845489248256136) (lf 936845489248256136)) (lf 9002839869819446395028) (lf 135804653068439) (lf 141304224768221)) (node (node (lf 12349259924) (lf 138550679928886) (lf 12349259924) (lf 12349259924)) (lf 1135011022429847708) (lf 69825364418591) (lf 3244321)) (node (node (lf 125905424130181) (lf 15772450916) (lf 125905424130181) (lf 125905424130181)) (lf 98531217785703672605851654) (lf 7584145509) (lf 3490135))) (node (node (node (lf 11074183301) (lf 98966515908636) (lf 11074183301) (lf 11074183301)) (lf 12819243183) (lf 123709085573265) (lf 16980582645)) (node (node (lf 29139004465171) (lf 16644333688) (lf 29139004465171) (lf 29139004465171)) (lf 9076653869361651925158) (lf 14967070875) (lf 1720444884831944766)) (node (node (lf 33537051025429) (lf 917571) (lf 33537051025429) (lf 33537051025429)) (lf 69823216607263) (lf 6510338141) (lf 3457327)) (node (node (lf 127005338443943) (lf 16913358972) (lf 127005338443943) (lf 127005338443943)) (lf 4899528773) (lf 8121098313) (lf 3342691))) (node (node (node (lf 13356032135) (lf 286750) (lf 13356032135) (lf 13356032135)) (lf 7583703081) (lf 14295916691) (lf 17114783927)) (node (node (lf 12147925125) (lf 15771959336) (lf 12147925125) (lf 12147925125)) (lf 4228358203) (lf 105181121531399715726917660) (lf 141304359002337)) (node (node (lf 6375596055) (lf 136352864600136) (lf 6375596055) (lf 6375596055)) (lf 1614019) (lf 15504023779) (lf 3277119)) (node (lf 101716705222821) (lf 1679555) (lf 68726792429645) (lf 3539315))) (node (node (node (lf 13490266249) (lf 16643981342) (lf 13490266249) (lf 13490266249)) (lf 12282388627) (lf 121510330671253) (lf 8389615675)) (node (node (lf 10256632915856606773254) (lf 12080513076) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 8389107765) (lf 139103053652125) (lf 3350935)) (node (node (lf 1351843) (lf 14362173526) (lf 1351843) (lf 1351843)) (lf 125907571875973) (lf 1099008066820014244) (lf 3195211)) (node (lf 1433763) (lf 14832738501) (lf 140203773452463) (lf 3441021)))) (node (node (node (node (lf 873787397950718084) (lf 117657408552976) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218125) (lf 14027448463) (lf 2007219)) (node (node (lf 82814444134824463330082835) (lf 15033720928) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 34638307680279) (lf 1108003719927611542) (lf 141304224653501)) (node (node (lf 1269787) (lf 14227767363) (lf 1269787) (lf 1269787)) (lf 4228341791) (lf 123710025195735) (lf 3211559)) (node (node (lf 8412490009117514285188) (lf 139653278580836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 127008023060679) (lf 8121098343) (lf 3490139))) (node (node (node (lf 1105927) (lf 109961632350236) (lf 1105927) (lf 1105927)) (lf 11745419407) (lf 123709085524113) (lf 16980549861)) (node (node (lf 46732801122309) (lf 17046986878) (lf 46732801122309) (lf 46732801122309)) (lf 9076653868811560468630) (lf 1810525) (lf 141304358953199)) (node (node (lf 6241361941) (lf 16912449603) (lf 6241361941) (lf 6241361941)) (lf 105015844192430) (lf 141302345490653) (lf 3473717)) (node (node (lf 127005875364007) (lf 16912449648) (lf 127005875364007) (lf 127005875364007)) (lf 110514274869385) (lf 893035) (lf 3424615))) (node (node (node (lf 92918464454791) (lf 12214255646) (lf 92918464454791) (lf 92918464454791)) (lf 97318457409704) (lf 8043744303020015894674) (lf 2039929)) (node (node (lf 117108525670533) (lf 139649252048936) (lf 117108525670533) (lf 117108525670533)) (lf 12685107355) (lf 139103053766869) (lf 141304291885280)) (node (node (lf 6509813777) (lf 123159530176596) (lf 6509813777) (lf 6509813777)) (lf 1613893) (lf 59930162520101) (lf 3547567)) (node (lf 792726454291169416) (lf 1925327) (lf 139104127590573) (lf 3424633))) (node (node (node (lf 112710479126669) (lf 11275624488) (lf 112710479126669) (lf 112710479126669)) (lf 33538661834773) (lf 1098995421161226388) (lf 114248139091603012690067514)) (node (node (lf 12282159239) (lf 12214362166) (lf 12282159239) (lf 12282159239)) (lf 68723570810925) (lf 53332690034775) (lf 3547567)) (node (node (lf 1351717) (lf 138552827412566) (lf 1351717) (lf 1351717)) (lf 125908377182341) (lf 7449927719) (lf 3342667)) (node (lf 1925307) (lf 14832738445) (lf 1144045712696787118) (lf 3383707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x121a33fc5c50cfd 0x140c24349c9871e 0x167c48949cb8726 0x189c15e49cd921a) (w 0x187c14d42b5856a 0x9bc15c42918522 0xaf633986b68537 0x112424449cf866a)) (q (w 0x85c10c814493a3 0x275630686b693a7 0x275e031806f003d 0x1aa24ecc3fb0109) (w 0x1262354c6ad0c32 0x1e3a356c6550a56 0x1ffc3a249db8ffe 0x277e3fa87f293bb))) (q (q (w 0x15c62b8861b0aed 0x7b419981a70545 0x1bb438c872f0316 0x2c37286eb0dce) (w 0xffc25683e28aef 0x16324f0c1450292 0x1ad24f1c6270c62 0x18ac36449e58bd2)) (q (w 0xb7c09749e78c4a 0x27ae0a3814f13d3 0x27b635b860f0549 0x1bec37e88030e9a) (w 0x12224f7c7930f2e 0x33400f49f18c26 0x27ce23c847d0072 0x11ee240861d08f5)))) (q (q (q (w 0x1a8c240c62b08f9 0x99415249f58c82 0x1a8a4fcc0f313ef 0x11aa4fdc6410d02) (w 0x195424e49fd8892 0x127432c83ae93ff 0x1ffc3fe4a018936 0x1adc502c7f11407)) (q (w 0x19cc28b8a078d26 0x282e079848a9413 0x27bc2444a0d8892 0x283e22480f30a2e) (w 0x126e24d86250941 0x11fa250c5230732 0x19aa508c0e306ea 0x190c4e14a13859e))) (q (q (w 0x1ffc3ed4a158c7a 0x28663308a178ffa 0x19ba50dc0db08f9 0x287636d82d30c6e) (w 0x23e447688c111f6 0x1e3c3ff8782943f 0x288e3fa875a9443 0x19be33786170cd9)) (q (w 0x1a9a512c7ed0eed 0x1ffc3d54a278d02 0x28ae510846c9453 0x1f4638087d10c29) (w 0x1992516c6370cc9 0xb4446d4a2f8c76 0x1f8439e4a31859a 0x28d61d080589467))))) (q (q (q (q (w 0x1e1251bc9dd0e71 0x28a43c74a398fea 0x28ee38087389453 0xe7c32c81bb0b21) (w 0x28fe1cf8590947b 0x1cea520c7b10f5d 0x1cec1424a439446 0xe7c24f4a458df2)) (q (w 0x292631b8668948f 0x1aca525c7e10f0d 0x293e2438a4d8c1a 0x23e2528c36d08f1) (w 0x294e51888c105a6 0x286a52ac6810d49 0x265c1004a1b8c92 0x295e0bb818d032a))) (q (q (w 0x1ada52cc3a10935 0xb3c3374a5b864e 0x297e3ff875894bb 0x260a530c6d7144d) (w 0x1c3407b4a638b32 0x299e4ee875894cb 0x29a642882d31069 0x29ae41b80db1081)) (q (w 0xa8a536c6270529 0x11ea115c22f0456 0x994142422f86da 0x18f431b88fa94df) (w 0x1bce379871094e3 0x1c4631b864112d5 0x29ce4b680db11f5 0x29d647e80db12dd)))) (q (q (q (w 0xf4c39987a90ef9 0x193c3344a7783da 0x29ee139829494f3 0x10545274a7d819e) (w 0xe8400f44118822 0x7b437b8734882b 0x19ac30e849e8e6b 0x1f72527c64f0742)) (q (w 0x198453fc73b0fea 0x11f2541ca6f1503 0x195c15c4a8588a6 0x2a264ea8486950f) (w 0x1a9a545c1b90569 0x23a2546c30d0c86 0x29ae53580d301aa 0x11f2547c61f0575))) (q (q (w 0xf8a548c4f50c82 0x2382549c4e109e6 0x230a54ac8c1058e 0x2a5654a82cd0586) (w 0x2a5e41a82c71071 0x2a661e383ef0791 0x1cea54dc20f0401 0x24f400f4a9d8fea)) (q (w 0xb1c487493d916e 0xb4c48a4a9f91aa 0xb4c4ab4aa1858e 0x1ec43a04aa39192) (w 0x2a9e1428aa58f16 0x11ea554c26508da 0x2aae1b684f3019a 0xa52556c277003d)))))) (q (q (q (q (q (w 0xcec1004aaf861a 0x297e52f87fc9563 0x199a559c7b10f15 0xb3c3334ab58daa) (w 0x10561ac8414956f 0x2ae60bb817903c1 0x1f7255dc7e10fbd 0x19842368abd9472)) (q (w 0x2962560c449157f 0x1ffc3dd4a598a3e 0x2b0e33c86b68f77 0x2b1631286330575) (w 0xaea563c6830979 0x184c2364ac98cae 0x1cce39981ec9597 0x153a566c64b0cd1))) (q (q (w 0xb4c4c64acf89de 0x6f40f14ad1919e 0x2b562778a8c95a7 0x196c1d18aad0575) (w 0xfdc1f14aad8376 0x49425e4ad7895a 0x27542444ad988ba 0x40407e801e95b7)) (q (w 0x2164431801e95bb 0x21a408080fd10c7 0x2b8632e82ba95bf 0x2b8e0bc817b110e) (w 0x2abe1378643155d 0x246407f80fb003d 0xe6c4a44ae5928a 0x28cc3fb4ae7874a)))) (q (q (q (w 0x27ce54989f29467 0x1a4a549c7e10fed 0x13cc1174ae99466 0xf2c1f8847a95d7) (w 0x115c1f189d706da 0x1b4c36f49d788aa 0xf8c25684df095e 0x275c23f847d06da)) (q (w 0x32400f49d786b2 0xd644eb8aed81b2 0x2bbe0b3884293af 0x5644344af181a2) (w 0x2bc400f80c51086 0x1d408a4af182f2 0x58440f8adf15e7 0x1ec0474af582d2))) (q (q (w 0x19cc3fb869295ef 0x1b2c39e89810df6 0x99411e82f70502 0x233448381c5030a) (w 0x5e416982cb0cc6 0x25cc31e88eb0c32 0x18dc4bf84cb0c72 0x21a257cc63b12ba)) (q (w 0x12bc27d4afb82c2 0x11fc23e89f306f6 0x2b7413d863506f7 0x11f24f9c10d01fa) (w 0x2b5e576847f15ae 0x1fc2576ca050d21 0x2b5c24e4afd93ba 0x2bf41514aff88a6))))) (q (q (q (q (w 0x2bf633983270d26 0x114c086837b15b9 0xb2c16888e086f7 0x2c0e16589049603) (w 0x11f413d86970c69 0x114c57f810d01fa 0x2c1627e8a5a8d2f 0x7a583c3270545)) (q (w 0x1fca584c0d1018a 0xbdc57e4a239446 0x1cec3fa87249617 0x2c36068811c8e4b) (w 0x1e62587c3f90bc9 0x2c463a7848f0dfe 0x15c0bc839b13ad 0xdcc2b949d78b12))) (q (q (w 0x2ba657482809627 0x17cc1e98a250f89 0x200c3cb8a88962b 0x1d243a686fb0dfa) (w 0x2a2619385050546 0x200c58bc7e10f25 0x184c52d84871633 0x2a262828a890c1e)) (q (w 0x1d2258dc6810d91 0xa8c3a4c8030fc2 0x1f643754b1d8d6e 0x179258fc00b0e5e) (w 0x2c862b685730436 0x179410a821b03c9 0xc1418582009647 0x1be43f98692964b)))) (q (q (q (w 0x2ca61bf8b20964f 0x1de2595c2650501 0x9bc14b4b2d8fb2 0x2cc62828486965f) (w 0x15ba599c5dd0ad9 0x1a1431a4b358bba 0x9941514b3784f2 0xc1c18782009673)) (q (w 0x2cee11f808a860f 0x2ca37ac6f70de9 0x85458746f784e6 0x6542b781e50ae6) (w 0x9d431a4b0f859e 0x2cfe3d88796967b 0x32c53d4b418e9a 0x2d0e13a820094f7))) (q (q (w 0x200c34983490579 0x1e4c38086fb0fe2 0x19cc22484870f1e 0x19cc3474b458996) (w 0x2d261938b38968f 0x18d25a5c3271639 0x2f42354b4d8d06 0xcd458e4b4f899a)) (q (w 0x19925a8c6730a16 0xbdc1414b538c72 0x2d5e224848696ab 0x1c0638087451671) (w 0x1d1636586190cc9 0x2d6611a81d30389 0xa9a5adc6890401 0x17543484b5d9682))))))) (q (q (q (q (q (q (w 0x2d86301869096bf 0x11a25b1c50710f5 0x18f455b4b6586c6 0x2d9e52587f6956f) (w 0x1e2c349860d08d5 0x1d0437d86fd0fee 0x1bac005473d8e7a 0x1e1c23546eb8dda)) (q (w 0xa0c3fb86130df6 0x15b2376c73d0d26 0x288459846fb8c72 0x2d123c3c44908d6) (w 0x17444aa4b458a0a 0xec0ce4b69929a 0x2db639a87c896d7 0x2dbe48583631205))) (q (q (w 0xae25b8c3eb0d1d 0x2dce0bc81bf1686 0x1ca25bac26f0525 0x1bfc3a747298dfe) (w 0x2dde0db82008e9f 0x2de64aa85b511b1 0x7b237fc6ff0e85 0xb145974743963e)) (q (w 0x5fc1af8572963f 0x2dee39e8282965f 0x9e431a4b7d8c1e 0x1cbe39781ec96ff) (w 0x1a3c5c0cb6708d5 0x2e162da89989707 0x8023bcc77907a5 0x1a4a181c3090606)))) (q (q (q (w 0x1e143f984690c1a 0x1f3c3e64b878df2 0x267436a899e8f9b 0x2e2e36a89be9713) (w 0x18b414c4b8d9382 0x2e460f9833e971f 0x2cda5c9c5e10add 0x85c14a4b3788b6)) (q (w 0x2e5e057827a972b 0x15ba5ccc07b029d 0xd7c2364b9b8bbe 0x2e7e30786b6973b) (w 0x13242344ba1960e 0x1b9c372800a9747 0x1b9e3e787268dcb 0x2d6a393cb5d0915))) (q (q (w 0x117431a4b5b8b9a 0x2e9e1af8468974b 0xaa25d4c32d10d1 0x1a043654bab864a) (w 0x2d660bc8b58975b 0x21925d7c4491661 0x58443d4bb1865a 0x2ed6196885e9767)) (q (w 0x122a5dbc37f0ae5 0x1bf43fc4bb98c26 0x1be43f9868e8dfb 0x2eee17b86908df3) (w 0x2ef630f86630571 0x2efe141860f0d25 0x1d62389c7eb0e25 0xdfc23d47018e02))))) (q (q (q (q (w 0x233428288de9783 0x2f160ac885c9787 0x2f1e3fc8741177d 0x23ac1cf85bb11cd) (w 0x1b5447b88fd1512 0x2c041688a5311f6 0x19ac1c5865f034a 0x19343328a710c9a)) (q (w 0x13343c34bc994e2 0x2d408b4bcb817a 0x2f3e0b08878979b 0x216a5e8c0670121) (w 0x5844324bd382c2 0x2f5e0b0887497ab 0x2f3a5ecc63b0cd5 0xb2c3358bdb8c6e))) (q (q (w 0x18dc3354bdd8c9a 0x2f861328b4a97bf 0x177459a8b6b0ad9 0x6741c1857297c7) (w 0x1a0c31a827b001e 0x26625f2cbe307c6 0xf8a5f3c94d0b76 0x2f8e5f18be508b2)) (q (w 0x2de25f2c5ad1205 0x2f8c5bccbe70b5e 0x7bc0fc81fb0d2e 0x5e40e2835904fa) (w 0x19ac169866500ae 0x25842d7896897cf 0x23642d688d097d3 0x1a5c5f18be71546)))) (q (q (q (w 0x7140f781f903f6 0xe94335866505a6 0xd64326865f02f2 0x2f2413e858700ae) (w 0x58442f469797ba 0x6945f1ca891547 0x1a5c5ee8afb0716 0x2f9e27a847c8d2f)) (q (w 0x21ea5f5c335141d 0x2fbe59c8bed864a 0x1a5c33286d51765 0x2d8c5ab46978c9a) (w 0x2fbc3a687b10f2e 0x24644b789810716 0x207c0378af696c7 0x59c0b48af51086))) (q (q (w 0x8fc1cf835915e2 0x2f7416981c516b2 0x1934335805702f2 0x275c5b1838b17c6) (w 0x71411e853503f6 0xb4c36a805702f2 0xe7c32686650cd6 0x6945e48bdd0d2e)) (q (w 0x2dea34bcbdb179e 0x2d42578c301017a 0x6944b7886704ca 0xc9459c4af78c76) (w 0xbdc57e8bb296a3 0x6941328af70996 0xa1a57bcaa30d2e 0xcb435b42878e7a)))))) (q (q (q (q (q (w 0x2d8e2e8868e8e7b 0x2f260818b4510d1 0x19cc17b8bcd0dd9 0x5844338bc90996) (w 0x18ec3318af71766 0x19aa57bc6970716 0x2f2657b864d0596 0x217c585c2651615)) (q (w 0x132c0d28bc9179b 0x2f8442f4bc98d2e 0x2db25eec1a517b7 0x8c430a85f302ea) (w 0x1804178827f0816 0x1acc15e85bf041a 0x1f5434786930a76 0x1ec43f887ab1006))) (q (q (w 0x1e4c3cb87ff0fc2 0x11245d787870f1e 0x219a3c7c4cb0ce6 0x1e4e32682cb17b2) (w 0x2f723cbc2d317b1 0x2f2434b86730f26 0x1eae229849c8f27 0x2bfa5b6c96712f2)) (q (w 0x21a457fc359074a 0x219c02b864d02f2 0x1e4c27e850516da 0x1e4e57b864d1792) (w 0x19cc0d2850517b5 0x114c4f94b6d95f6 0x7140fc8b6d074a 0x5e45ec82cb05a6)))) (q (q (q (w 0x161c02b83590c9a 0x9f434b868d0a6a 0x2f323c9c79315ee 0x18d24f9c1a50596) (w 0x1e3a5b6c2e905ce 0x27cc335478f8a0a 0x19343c988670996 0x5844398af70d2e)) (q (w 0x3cc43d47939766 0x28a6514853a93e7 0x2bde3c587b1178d 0x1e9a5e4cb17090d) (w 0x23a512c3d3144a 0x2d640e28bcd847e 0x1ec08e82cb05a6 0x5e44a48af500ea))) (q (q (w 0x5a440f81671086 0x2d6603d8bd095eb 0x25cc31c8b210706 0x16b41ea8419084a) (w 0x2c2457a83b5075a 0x59c0b48843103e 0xd640bc897912f6 0x2bd6230868d00ae)) (q (w 0x8445e8c2df0625 0x2f6e04a814f028e 0x1a240e2833b0da5 0x21b219dc17903f2) (w 0x1f42f286fb0b5a 0x2c245ac838317b6 0x118413e868d02f2 0x20340b3882f076a))))) (q (q (q (q (w 0xf7420c842509f2 0xed41d683df07aa 0x1a3429a805706b2 0x47227cc16908c2) (w 0x2f761698bdb80ee 0x5225f0c1691019 0x12b425b882f1612 0x10ec1f186870da6)) (q (w 0x8fc11e8313012e 0x7bc0fc81fb046a 0x712584c07502f2 0x5e45ee811d0596) (w 0x2d457b846a97c7 0xe6c03a8b0917c6 0x162402b83590c9a 0x1a5c265827d0d1a))) (q (q (w 0x112427c8be110ca 0x161c3c9816115ea 0x21d40b3869705ee 0x2d0424544f982c2) (w 0x2c262dd887495eb 0x216c58489d710c9 0x198c0e281fb047a 0x15c326817905a6)) (q (w 0x13e4433829d0a6a 0x13e4326886717b2 0x2f8e306848697c3 0x219a5f0c16117c1) (w 0x19345ec8bf182c2 0x275c2dd890297e7 0x24440e288c3047a 0xb4c3318b031226)))) (q (q (q (w 0x5e45f08bf30596 0x13e429a80570c9a 0x275e5de866a89f3 0x19ac081861d1401) (w 0x12740818aa29403 0xb2c5514bbd8c3a 0x28025decbbd0cd6 0x2040a24a018596)) (q (w 0x1d1c1548325105e 0x2b743f9812f0fea 0x1a4c1f180e701fa 0x18ac3388687093a) (w 0x7ec11e83130da6 0xb4c19d81c503de 0xcee3468179034a 0x2b740e2806d0239))) (q (q (w 0x1874369849d047a 0x2d419d866b0c32 0x2ef41328b7b15e2 0xbdc13e81791402) (w 0x95c42d433b8996 0x20ba500c8750fe7 0x2e5c189816113c2 0x18d40f781f903f6)) (q (w 0x45c1698663038a 0x9945bd8af1016a 0x9f43468179053a 0x1af635e84cb05ee) (w 0x584432843110e9 0xb2c4eb49e18a76 0x11a41af86fb16de 0x1a4c34a860d0b9e)))))))) (q (q (q (q (q (q (q (w 0x1ec43fa87f90f0a 0x1af44f087af0f5a 0x13f424a86c50922 0x15c1ac84cb0676) (w 0xdec369433b85ee 0x7ec11e8aff15ae 0x114c16582d3038a 0x19340bc863b17b2)) (q (w 0x14d42c4805706b2 0xdee1d286970d1a 0xe941bd833b17e1 0x19343c984f9073e) (w 0xcee34b85890b0e 0xb441bdc63d0cd5 0x13e60b0885c8923 0xcee19d864d0922))) (q (q (w 0x215235ec1671081 0x7cc18c46c582ce 0xb4c3364315862a 0x15c3268179038a) (w 0xb2c33643198676 0x296a3c2c33b0c9a 0x1ebe28287938ce6 0x28bc332863917d1)) (q (w 0x230a4ebca2f1196 0xe7c5bc88c11616 0x124431c8b4515f2 0xe2c0d2866f0cca) (w 0x6dc02b89d70996 0x162419d87850632 0x270234bc6970c9a 0x18e44ebc99f0b5e)))) (q (q (q (w 0x1d1434b88df0cca 0x1e1418c823d036e 0xc662c4864d0676 0xb4c31c89d711bd) (w 0x71219dc66f0cca 0x8f433682cb05a6 0x15c0bc833b0e8a 0x19b651b82828677)) (q (w 0x1cec3fa874717dd 0x1624326833a8d2f 0x24645f6834a8677 0x15cc1fc856e8e8b) (w 0x1cec140817f0f0b 0xbdc3a2875b0fea 0x246413286db138e 0xb4c46f82570596))) (q (q (w 0x15ba39dc9c10cd6 0x1cec2f28b2116d6 0x237c0f785af133e 0x19ac16582d3038a) (w 0x1b6c4dd805702f2 0x1a5a39dc27d1382 0x11243934745834a 0x1b40738add1302)) (q (w 0xa0c05a811d022e 0x6ec48c82650e8a 0x267c4b785af11be 0x1cec31c863b0cc6) (w 0x19340bc81a505ee 0x271c2c383590716 0xc644c889c10db6 0x10642a345878676))))) (q (q (q (q (w 0x1d1627484210e77 0x19342c3849111f9 0x278632684908b0f 0x260c56bc6390cd5) (w 0x262c32682cb0b5e 0xcec2c386d90632 0xc94380834a95bb 0x69447682f710d6)) (q (w 0x12444c58257131e 0x1b543268add1212 0xcec2c386d90632 0x2b76192886a8e03) (w 0x19aa57cc45308fd 0xc64326865f15a2 0x1c0419d85870db2 0x2bc626a8af095a3))) (q (q (w 0x21aa57fc0f310d5 0x252a585c84502b2 0x1c9a5b5c39f0b5a 0x9941c581a501e6) (w 0x2dac4b8886b0892 0x1c0446781bb1212 0x18e44c1863b12be 0x2b4431e88ed1316)) (q (w 0xc6419d85870db2 0x161e28b873c8677 0x13544fe8b670d25 0x27f2380c301017a) (w 0x145c42f473d89aa 0x18b4107829295a3 0x1aca5b5c2150d4a 0x13542354b6f8bd2)))) (q (q (q (w 0x7bc0f9834296f3 0x19342ab859096f7 0x2f862fb8200977b 0x12625f4c5230931) (w 0x127a5f6c4590a3e 0x2fbe32e810508b6 0x2fce4e88a2108d5 0x2e0626a8b810d25)) (q (w 0x2fd602a80570575 0x53a5fbc4230bfd 0x17c453b4bf98432 0x155c2c64bfb8bde) (w 0x2ffe11e81c697fb 0x30063198ac50572 0x2ffa601c04b0235 0x127c15d82b917ea))) (q (q (w 0xb414b4bff8206 0x273a602c0d7023a 0x10e42a74c078a2e 0x28ec3fe4c0989d6) (w 0x28ee0818ae28ffb 0x13742a44ae397fe 0x71a605c51f17ff 0xae40bc823501fe)) (q (w 0x1bc5864c0d856e 0x30462e88690981f 0x304e2f3838b0b29 0x25fc4e3851710f1) (w 0x305e552846e982b 0x45a3dcc7cf0f71 0x2b5a60cc11b0056 0x34c1484c1b8c9a)))))) (q (q (q (q (q (w 0x307e0df82b6983b 0x1f7e3498a930fbd 0x1224549c9db0fb5 0x308e58c89d09843) (w 0x253a612c5e70b15 0x2a6a613c5bd0b4e 0x308c6034a9b846e 0x1642614c0f30a2e)) (q (w 0x36c23f4c2b809a 0x186c3188292985b 0x30c63298590985f 0x30ce30d8631052d) (w 0x30d632484531859 0x2a61bc3f30a9d 0x147c24d46f58dea 0x30ee292849a9873))) (q (q (w 0x30f62ab86590b21 0x30fe2dc85b31331 0x21d2620c1c30575 0xd0a621c91301e6) (w 0xcb45044c4585ba 0x2ac619e8ab09413 0xa5a623c4d50d25 0xada624c6470336)) (q (w 0x8f415d4c4b8482 0x307a11ec26f0536 0x196c14d4c1f8cb6 0xa6c11e8c44989b) (w 0x313e1d183c8988b 0x27fa5cacb95052d 0x340844c518a4a 0x2cfc2474c53801e)))) (q (q (q (w 0xc6c15a4c55900e 0x95c12a882698af 0xbec26a8a0898b3 0x1d763af875c98b7) (w 0x53a62ecab10535 0x2c642444c5f8066 0x19cc28b858718c3 0x9bc622829498c7)) (q (w 0x317632b8c5c988b 0x23a632c6730d25 0x1efa633c04b009e 0xa7451d47bf8fc2) (w 0x28ee273847c8fc3 0x3092634c4fd0a91 0x2f45bc4c258716 0x31b62ab858a98d7))) (q (q (w 0x16525f9c44917e5 0xbc23f4c6f8bce 0x200c28b8bc898e3 0x1e2c37e86949793) (w 0x1e2e57682bc8dfb 0x161a576c6730d69 0xbec4244c738ce6 0xbec41f4c759352)) (q (w 0x2cb43b14c7792b2 0x25523b1c36b07a6 0x245a596c5bd0b72 0x1b4263cc87901e6) (w 0x2672367c6cf0c42 0xaf2368c95906c6 0x8640cf4c7b8a2e 0xd44ec4c7d8066))))) (q (q (q (q (w 0x13e0278b3a93b3 0x9ea59dc17718f9 0x1734345427b82f6 0x17ee2e485fa8d17) (w 0x17f21d9c3590765 0xd641d745fd8b92 0xeb61ac83ac875f 0x117a1c0c3570701)) (q (w 0xd5c1c4445f86b6 0xe0e1ab83828713 0xe1a1c2c3570709 0x5e40e2438786ae) (w 0x7260bc81c8838b 0xec20e3c179038d 0x17242ff43b186b2 0x178e2e385e28bff))) (q (q (w 0x67a2f2c5c70bc9 0x5dc0ce419f82ee 0x6860bb81a0833b 0x28ba0d1c1770345) (w 0x18f458f4c7d8c9e 0xb9e1738b96963f 0x2a6a5cbc64f17b1 0x17245fb4a9b82ee)) (q (w 0x176e2df85da97ef 0x6c22ecc5bf0bb1 0xd3c1b541b182e2 0xe5e1a8839686d7) (w 0x15522f9c5c10be5 0x5bc0c545558b86 0x2b4e0328ad28317 0x2cd2572c8bf15c9)))) (q (q (q (w 0x19145894b358c7e 0x2e6e31f8b9a9627 0x19aa5dbc645176d 0x19246164c7f8c9a) (w 0x2eae0798baa985b 0x2dca5b5c30b16d5 0x171c5914b738cb6 0x30063128c009647)) (q (w 0x1042556c3591559 0x191459444118a26 0x2fee2e08bfa9653 0x2b8a587c63d161d) (w 0x5bc2bb4ae3853a 0x1bc6378800a8aef 0x2a374c6e90015 0x1c0c04f400b8dde))) (q (q (w 0x1bbe39581ec813f 0x7b2381c72d03d9 0x1cdc11941ed8e62 0x1cae3a882da8467) (w 0xb6a396c75305b5 0x1dd41e942db8eaa 0x1cde3bb83d28e63 0xf4a3a8c77b07a5)) (q (w 0x1dfc1e947538efa 0x105e3c0841687a7 0x12aa3aac79b0955 0x1e7425547758f3e) (w 0x1dde3d985548957 0x15523bdc7b70aa9 0x1f4c30a45558f6a 0x1dfe3eb86148efb))))))) (q (q (q (q (q (q (w 0x19fa30ac7d50c29 0x1fa433f47818fde 0x1cae3ff872a8cff 0x27a20bc7ff082d) (w 0x1fd4396409f8fea 0x1d563fa87548e5b 0x8ca3bec7f50ef9 0x1ec43ba42338f9e)) (q (w 0xb6e3af82da8eeb 0x1bba385c7eb0e15 0x1fac39846ef8fd6 0x19fe3f5867e8e63) (w 0x1c0a374c7ed0dd1 0x1fb439b47038fda 0x1c1e3ec87068e6f 0x1c8238dc7d90e35))) (q (q (w 0x1f643b647218fb2 0x1db63ec87768ebf 0x2a3b2c7c70ec9 0x1f1c0f6400b8f8e) (w 0x1d463e3875083db 0x1c52384c7a90e11 0x1ea43b347158f52 0x1dbe3d4876e8ecf)) (q (w 0x1bc23bbc7a90f49 0x1ea43a946f18f52 0xf6e1ed801e8ea7 0x7a1adc35b003d) (w 0x222c00f435786ae 0x1e7649a801e8f37 0x7a1a6c34d003d 0xd7400f435986b2)))) (q (q (q (w 0xf5e1eb801e86bb 0x7a1f0c3e1003d 0x24b400f479f918e 0x1ea648e801e8f4b) (w 0x7a3d8c921003d 0x251400f47b39282 0x1ede49c801e8f6b 0x7a3e3c925003d)) (q (w 0x24c400f47cf9202 0x1f56494801e8fa7 0x7a3ebc8e5003d 0x20f400f47d99036) (w 0x7600e83e2803f 0xf8a3f4c88f07c5 0x641f140138026 0xf8e45787e88033))) (q (q (w 0x1e6a173c17b05cd 0x22b43ce479b82da 0xd36446834c8f3b 0x1dea1aec17d06b9) (w 0x5d42aa477b82ea 0x1db60ba876c8aab 0x1e923cfc87f0f3d 0x224c3d447a59146)) (q (w 0x1ec644b87b08f53 0x1ed23d9c8bb0f65 0x22cc3db47b5917e 0x1f1e44d87c68f6f) (w 0x1f4a3e7c8870f9d 0x227c3ea47d3914e 0x1f5e44187d68fab 0x7a3ecc8110fb1))))) (q (q (q (q (w 0x190c5b5401f9066 0x1fae5b982b48fd3 0xd6a3f6c65d15c5 0x11f423d845706ea) (w 0x31aa3f7c64109ce 0x1fd605e84d515ee 0x1ffe17a82f710a5 0x16f4408c5b31299)) (q (w 0x9a413387429037 0x1d0e14482830306 0x67a419c3730795 0xa5c5ca883d805a) (w 0x6400e893c9117 0xd5a447c9b30026 0x24f2456c0ff01f6 0xa92457c0ff01f6))) (q (q (w 0x1642463c32501e6 0x24060dd88e58cb6 0x202448ec74f0549 0x99419a8c071243) (w 0x149c00c492581e6 0x87435349298a42 0x18ac498c5e3125b 0x11f423d893587f2)) (q (w 0x24e627389f50c82 0x2b4c0f0820f0345 0xcd44fc4941837a 0x2b4e5588a86928b) (w 0x2c6c3668245067d 0x143c3a94ae38d02 0x17a44784af78a2a 0xc9448c4b6b91ee)))) (q (q (q (w 0x9944634b73865a 0x23dc641c9131903 0x22b41ac83c6990b 0xa5a643c0fb01fe) (w 0x190c1378c898326 0x23dc2d588ee9917 0x267c2d589c0991b 0x242c2d58912991f)) (q (w 0x256c2d8899e9923 0x21b42d888649927 0x16ac2db894c992b 0x242c2d88902992f) (w 0x26742d589be9933 0x25842d589689937 0x16642d589a4993b 0xbdc17d8836993f))) (q (q (w 0x24c649886a29943 0x286c651c45706ad 0xc944814ca588f6 0x16c44774ca790ca) (w 0x19b44fc4ca991ce 0x32ae192866d84ca 0x32b607f80fb0f3d 0x1f5a657c9ef13a1)) (q (w 0x1632658c0ff01f6 0x19ec52d4cb38376 0x8dc121808e996b 0x32de01b82928487) (w 0xa0a65cc21b0bc5 0x2b2e54e8a391596 0x1b32376cb7d0dd9 0x14045614b7d8d02)))))) (q (q (q (q (q (w 0x12fc33886a68a03 0xa92561c53b0d6e 0x16bc4cd4cbb84da 0xff42f14cbd8b72) (w 0x33061968876997f 0x330e19a850b0d71 0xf12662c32510c1 0x39c4f64cc7873a)) (q (w 0x332624c849f09fa 0x190c27a80e108f9 0x33361cc86ac9997 0xa8a667c4f114a1) (w 0x6a41534cd18c1e 0x4c00c87b499a7 0xcc435b4cd59376 0x27b650189ec8663))) (q (q (w 0x16fc2e286911369 0x33663398c1099af 0x1a3a66dc96d12c2 0x19543694cdd8b8a) (w 0x28463248a1099bf 0x338611282270d69 0x338e1a9834f08d1 0x16fc39887c10bb5)) (q (w 0x88c6688ce08bb7 0xe7c24c4cd1844a 0x88c1544ce58cb2 0x16fc66e4225844a) (w 0x17142e086b299bb 0xc8433d86b699cf 0x33ae1cf858a99d3 0x1e92676c03b06ad)))) (q (q (q (w 0x33be009801d0032 0x33b2678c6e30d99 0x19ec35a4ced82ee 0x33d600e835899e7) (w 0x33de3a987c30bb1 0x7400980190f8d 0x280c35b4cf992f2 0x1d5c19c4cfb8eb2)) (q (w 0xe84083849e8673 0x112c23447578cba 0x27b64ee89ec99fb 0x339267fc683111d) (w 0xccc3994ce588a6 0x340e1cf83c89a03 0x11f423f83f70709 0x341e00780cf1a0b))) (q (q (w 0xe12684c01919d9 0x11f423f83f70026 0x26ec00e8cd49a17 0x2e865018ba099ab) (w 0x280c686c5e70d71 0x295636a8a549a1f 0xa4a5c2c5bb1709 0x1642688c17b02ee)) (q (w 0x33d2251c4a30c5e 0x1eda67ac3990742 0x344e4d7801d0032 0x34563ac89dd0549) (w 0xf2a68bc0cf06b1 0xf2268cc43b06e2 0xe241e34d1b886a 0xc9c4f64d1d9532))))) (q (q (q (q (w 0x162c12081c493db 0x1ac68c4d1f8b22 0xf2454c844480d7 0x346420d83c89a33) (w 0xf2401783c29a43 0x34961c483c29a47 0x17f265bccb70529 0x1241e24d27848a)) (q (w 0x34ae257868a9a53 0x34b61d081070935 0x1aca697c45b06b5 0x1fc0a74d318ce6) (w 0x34d620e85fe9a67 0xa9269bcce3123d 0x1d9c3e14d39864a 0x9469dc5d906d6))) (q (q (w 0xa8a69ec46b041a 0x21da69fc323035a 0x173c34a4d4182b2 0x351629484989a87) (w 0x28e46a3c7dd0cc1 0x16326a5cce31a93 0x1abc2c58d4d8676 0x12541d64d4f8c96)) (q (w 0x67a24ac0550842 0x34c14a4d5186e6 0x3556219854c9aa7 0x1b2a6abc77d1001) (w 0x29226acc64b0bfa 0x277c6084a498db6 0x1d408e4d5b9002 0xd040fc83449abb)))) (q (q (q (w 0xd1636c8acc8683 0xc41ff8143010d 0xc604880970426 0x1e7a0a1c63b08fd) (w 0x45c08d80c500c6 0x472109cc0f195a 0x29221ffc06f01ae 0x139c23d4acd8ca2)) (q (w 0x357e40386b8995b 0x3102445c88b0239 0x2acc2374c418cb6 0x148c02683ae88df) (w 0x110a6b0c49d093e 0x12c6154d6380ce 0x359631c83449857 0x1ae26b3c0bd1069))) (q (q (w 0x12c08c4c6f98de 0x18342444d698576 0x35b627a88349ad7 0x23626b7c1030939) (w 0x20026b8c8d10b56 0x4726b9c673164e 0x35de0688d7580ce 0x35e60818ac5093d)) (q (w 0xd6a6bdc04d0f3d 0x10841d74d7d80c6 0x193c22d849f093a 0x36062f486b89aff) (w 0x4726c1c1010235 0x35426c2c1170092 0x1d841b54d5186ea 0x2e540cf47618dca))))))))) (q (q (q (q (q (q (q (q (w 0x16dc46c4d87852e 0x362e32686669b13 0x1e7a6c6c9db13a1 0x16326c7c0c501a2) (w 0x357a18cc58b0632 0x27242f48d5f967e 0x27245108b649b23 0x36562ab856e9b27)) (q (w 0x312a6cbc5570df5 0x114c24f4c4b848a 0x35466a8847a9b33 0x17f26cdc1c31779) (w 0x14c0e34d9d884e 0x19342ab83189b3f 0xe3420884169b43 0x104650189db0bd6))) (q (q (w 0x11e220bc45308f1 0xc045034da386e6 0x1ad2503c67309aa 0xa8a6d2c6731432) (w 0x19826d3c17102e6 0x27743ed4da99526 0x36b61528dab8cc2 0x155c31a4daf84ca)) (q (w 0xa0a6d9c6391b63 0x5844304db584ca 0x1d1c339877c9b6f 0x1b6c1528943127e) (w 0x36dc49385490db2 0x12740738861064a 0x12dc25c835506a6 0x23fc132864f0962)))) (q (q (q (w 0x11e401c847c9b73 0x238a6dec63b1b77 0x36e66dc8dbf85a2 0x151a6e0c15910c1) (w 0x34408e8c0f1ac6 0xf641ee8dc11076 0x11a26e1c4b1096e 0x5844934dc59472)) (q (w 0x2a41a688611b86 0x193c25b84b9093a 0x1b45864db99b72 0x370e2658ce2961b) (w 0xa4414a827319d9 0x99446388609b8f 0x145c4f7848e9b93 0x3736051834c9b97))) (q (q (w 0x373e282832713dd 0x199c1688dc911c5 0x372631b87990e9e 0x374624580f310c1) (w 0x37261a983511b92 0x374e1a983511ba1 0x28e46e18a2f123d 0xd4c1a88dd10f22)) (q (w 0x36e44918dc9127e 0x276c6e84dc991fe 0xd4c1a88dc30f06 0x11f46de8dcc9ba3) (w 0x375625884b90c76 0x37444a186d5127d 0x375448f83511796 0x13542378bc69797))))) (q (q (q (q (w 0x249c36d893f1942 0x20ec1a783531796 0x11be6ea891f11c6 0x2f1e6e48549124d) (w 0x2d406b80d108de 0x36e449184b1096e 0x12dc5e3446f91fe 0x2d8435a4bc78962)) (q (w 0x1d6c40087f10696 0x99417b877d0fa2 0xc9c339835506a6 0x151c6b1811c96c3) (w 0x316c41d4bcb87fe 0xb445e54d6390c2 0x24dc49f8b6111c6 0x2f2e36c86db1286))) (q (q (w 0x2f2c6e4cdb7124d 0xf641ee846f178e 0x11be47f84b1096e 0x20ea5e5c5e71b41) (w 0x11bc1a68ad902ce 0x374625884b70976 0x2b644a18d63127d 0x2f1c1a686d90db6)) (q (w 0x247c49184bb08de 0x36e46e889271baa 0x20ea237c4b70962 0x145c62a4bc79b82) (w 0xd4c1a880f318e6 0x15226b1c86118ab 0x21840b089270db6 0x12c425b8d63127e)))) (q (q (q (w 0x338e26a8ce29ac7 0x11bc3258d631285 0x11be47f8db91246 0x37326b1caa50505) (w 0x35c1a64db981b2 0x37363ed86609b83 0x374606f837508f5 0x375649583731235)) (q (w 0x10fc6ebc5b71235 0x57440c85471bb3 0x376e25884b710c2 0x24da6eec15d10c1) (w 0x24ec6db89271bb6 0xd44505446f88de 0xc946d74a0b86a6 0x1f6c4ed8dd29bb7))) (q (q (w 0x122a6efc9230cc2 0xe6c2c54de19b52 0x24da6f1c6530bea 0x19146f2c92b0b56) (w 0x36e62298db908fa 0x13f429282bd1285 0x37a62d2892e9bcf 0x1cea6f5c91b0cb2)) (q (w 0x2044f5473b8a46 0xd3409480131bdb 0x155c4954def9266 0x1adc33885b10c6a) (w 0x2a4057849d09fa 0x332439d83af1bde 0x1cec6f740af9236 0x149462884990152)))))) (q (q (q (q (q (w 0x18fc2d8892a9be3 0x2a424e8de7127e 0x3324057873b1bde 0x1f9c3ed874f1406) (w 0x246c6f889430cc2 0x2be6f58861064a 0x1ec39dc15d1031 0xd6c430812913d6)) (q (w 0x2be44680af08b6 0x2bc55fc0b5157d 0x36e448f834f06a6 0x148c2198546815f) (w 0x4a40688dee9993 0x33aa6dcccc9069a 0x377440c4de78cb2 0x2a408a8ddd80ea))) (q (q (w 0x2be0578db90146 0x3cc1a983511b95 0xd4c1a8848a9b73 0x37be2de88c49b97) (w 0x1f7451c813f1a6d 0x247c1a78ac10cc2 0x2bc6e989229be3 0x36a447f846f1b92)) (q (w 0x74009834c815f 0x2bc2748bc69b53 0x305c1414df39b92 0x19846e287dc982f) (w 0x247c25f8d4a9b8b 0xf12057c0af1be6 0x2f41414d4b86ee 0x37d632c849e9be7)))) (q (q (q (w 0x4626fbc21b0339 0x19645234df980ee 0x37060518dc0948f 0xf1a6fdc37308fd) (w 0x13d43554dfd873e 0x348c6924dff8c82 0x380638d818a9a4b 0x28ea48ec91d0f31)) (q (w 0x1bfc1414e038c82 0x381e169866a9c0b 0x452704c2d1196d 0xa6068814f0052) (w 0x13bc3538685025d 0x4a44f486db0c6e 0x24ec2378db7124e 0x10dc2a649e9815e))) (q (q (w 0x1274210849e9c17 0x383e327849c9c1b 0x2c44998e0d0039 0x14ba708c64f0152) (w 0x1a9c709c6db0daa 0x193c24e83d50c6e 0x14ba70ac0a90162 0x385427583fd14aa)) (q (w 0x2a40588637093a 0x295670883d50c9e 0x2f1a708c2d10529 0x38566db892709de) (w 0x250c6dccdb910c1 0x18dc70a86a70daa 0x295652a8923198a 0x19926dcc3271b71))))) (q (q (q (q (w 0x372470ac6370db6 0x199252aca550c42 0x2f460b4e178c9a 0x282a60bc34f06a6) (w 0x994463874d167e 0x2184095830d11c6 0x384c332412b85be 0x127424f84210c6e)) (q (w 0x248c05480b10c9e 0x28ea095ca550256 0x4ac4f44a0b8c6e 0x2bc49d846f11fe) (w 0x11f41fb847e8257 0x27a61d286ac88df 0x384251dc39f1531 0xb8c3664a558c7a))) (q (q (w 0x2d8449b4e1185d2 0x246c5ee88c49c27 0x193449785a10b46 0x238c2488dc1126e) (w 0x23126e0c93f1c26 0x24dc169892b0b5e 0x199433786391c33 0x37044a1864b0db2)) (q (w 0x3cc58889f89b83 0x14944308923064a 0x386e27e835306a2 0x250c3398d570f25) (w 0xd541a984fd1c36 0x37046e44e1d84ca 0x23fc057893b0256 0x238c17b8c10815f)))) (q (q (q (w 0x193460d84911256 0x370619386b48257 0xd541a982650c29 0x15424e4e1f8ce6) (w 0x12dc0974e218932 0x389606a81289c47 0x126a713c05b0229 0xc9c6c043a7874e)) (q (w 0x193c2298e209c53 0xe842d4891a9c57 0x404169849b118a 0x193c710861d0cd6) (w 0x238c70e8dc89c5b 0x46a717c64f0922 0x38bc7164e3180c2 0x24dc2d188c49c5b))) (q (q (w 0x18dc33582d31c5f 0x2bc47f8e2d127e 0x109c2ff4e2d8c9e 0x38ce2c8858b0382) (w 0x126c20d84590031 0x193c1e48a99093e 0x127a71ac04b00a6 0xeac327862f0202)) (q (w 0x30ec719849a9c6f 0x193c1d5859100a6 0x38ee1c185729c73 0x187471986c10cc9) (w 0x162c029849f0936 0x24bc1d58e370b22 0x38b632780af1c5a 0xcfa71bc053093d))))))) (q (q (q (q (q (q (w 0x1b243668e3d8bee 0x54708812f0976 0x384636c864d015e 0x13b42a7843d0e75) (w 0x12dc49488610252 0x384436c80151266 0x17840ce473b815e 0x174437e4e118ae6)) (q (w 0x24ac17b8dc30996 0x18ec31c88e3123e 0x1cec6e446fd8c7a 0x18dc37e893e8e77) (w 0x2d5c5108dc28dfb 0x18ec31b891f127e 0x368470c4dc386a2 0x201c19386b90bce))) (q (q (w 0x19346e1866b167e 0xd4c1a88b310a0a 0x386624888e29b87 0x1b6c49f893716c2) (w 0x250c3268dc3124e 0x28b63268a2c9b87 0x18ec31c8c2b1a39 0x341d186650c36)) (q (w 0x28344304e3f8c9a 0x247c49f8e1f167e 0x18f431d863711c6 0x1cec4a18dc30cca) (w 0x38b449188ff06a2 0xc9c152473b8c9a 0x168449b4dc384ca 0x390631286649c3f)))) (q (q (q (w 0x7e417482e31ab1 0x12dc20d812f0a66 0x356600a85490a9e 0x1b32721ce1f125d) (w 0x249a693c6c91a4e 0x31544a14d599ab2 0x64219854d1252 0x4a427784ed127e)) (q (w 0x544998d590962 0x2184721891b124e 0x315449f4d599246 0x356436c86db1286) (w 0x2bc493892310c2 0x315639d88ff1c5a 0x2a226acc1ab1639 0x14147144e438356))) (q (q (w 0x192c37e8e069c53 0x2c647144e45926e 0x24dc72289431662 0x24da714c35306a2) (w 0x38a47174e458b46 0x248c39d892f18aa 0xa0a39dc8ff1c5a 0x37ea62ac26505ea)) (q (w 0x19046674dfb8c8a 0x36b63078dac999f 0x12ee34284bb0259 0x2f9e32080d517cd) (w 0x2afc08a4e2988a6 0x2a62716c34f06a6 0x377c49d4e2f8742 0x12e4258847c9c8f))))) (q (q (q (q (w 0xc4425c8a1a9c93 0x1a8c16f821d025a 0x190427384bb0d4e 0x12ee1d183c6825b) (w 0x1b5c6dccdb91285 0x2bc00a812d1c97 0x4b66db892711fe 0x24ec0968df11075)) (q (w 0x31a4243412d8e76 0xd4433087db13b6 0x249c09684ef06a6 0x392c39d893b1b6e) (w 0x4b66db892711fe 0xe8c2ab81bd1861 0x4a625b81289863 0x31a62ee85ab1255))) (q (q (w 0x1aa26f8c4ef0a91 0x1347164e4b986e 0x1aac30b861d093e 0x247c49b810118d2) (w 0x13bc71482df05d2 0x148c094812f0032 0xba600a8933096e 0xe8448d83ab1bd1)) (q (w 0x248c17481010936 0x1cec49d80af025a 0x1df2096cdb7124e 0xe846f542e984ca) (w 0x391c0808e211872 0x31a625b84b91276 0x387409480d311c5 0x4041d081150936)))) (q (q (q (w 0x247a094c063002a 0xd3c05a8ac11c4a 0x37ae00a81291246 0xd2c0bf824903bd) (w 0x277454e87590502 0xbdc4fc82d50e8e 0x3876192827d04ca 0x389646285b9126d)) (q (w 0x218470e88e3059a 0x37ac08e811500a6 0x24fc03181291246 0x249c0968c691276) (w 0x23fc057873b1b6e 0x19845498dca8253 0x2a4e07381011246 0x3544718ca11b69))) (q (q (w 0x38b405a891f01b6 0x19843f386ff022a 0x31a40308dee98d3 0x24fc094891b1526) (w 0x2bc39d893b025a 0x10e42a340af91fe 0x10e41b783c48253 0x19cc50c8a5a825b)) (q (w 0x28661b9847a8e77 0x116c0594a9381b6 0x31a607e80c704e6 0x29662508a590031) (w 0x36a26dbc45708f9 0xe9a6d4c9330032 0x4b452c43a78202 0x4b603181010742)))))) (q (q (q (q (q (w 0x179252cc9331bbe 0x377e2b88dcb843e 0x12f26f5c4330795 0x15cc6ef862909b6) (w 0xd3406b819b007a 0x2bc63484590a3e 0x29646f58da90c8e 0x16e44624c6991fe)) (q (w 0x15cc70ec1951bbf 0xf1c63483b30aae 0x24dc52c8deb0c8e 0x10e41e54c6991fe) (w 0x377a634cc691bd7 0x452723c297059a 0x38747234e4d81ce 0xddc1a680c704e6))) (q (q (w 0x24dc52c864718d2 0x115c6fd4a5991fe 0x296403b8dde98d3 0x155c2b94a59926e) (w 0x387628f8ac69bbf 0x24dc6eb8a591bc9 0xd3c1a98abe94b3 0x358c2364abf923e)) (q (w 0x964662834a9ac7 0x148c6d44cc59032 0x121c4918dd78a3e 0x33146ec854709fa) (w 0xd2a662c35306a2 0x9644a18dd9864e 0x1fc2a388191c36 0x5241768cc507ea)))) (q (q (q (w 0x12fc05e883b028e 0x28e44ed8d3708da 0x1f9c3ee87db0eba 0x2bc1a783530cc2) (w 0x296455f891f11c6 0x33121fac93711fe 0x5240a382ed07f6 0x13a405780d508f6)) (q (w 0x1f6c4ed87e70eba 0x24dc47f83f50cc2 0x148434384bc87eb 0xfd61fa8bc694b3) (w 0x20ec55fc301182d 0x13ac276893f178f 0x1dc1e44c17897e 0x3cc5888944998b))) (q (q (w 0x11e431586a29623 0x34de32083ef07e6 0xeca70dc06f0789 0xf2c1e1864f00c6) (w 0x18f41688c7f0922 0x238c1328c169c8f 0x13941fb891f1c8e 0x24ba60bc3d50a8e)) (q (w 0x394670f8e4f93c2 0x238c55fc265157d 0x247c49f883b1ca2 0x12fc27284eb09da) (w 0x305e60b891b0a8e 0x338a55fcabf127d 0x29e449184871442 0x2afc471863d05a2))))) (q (q (q (q (w 0x14fc48f893f1076 0x12fc27284eb09da 0x305c27e835306a2 0xf5453c85329443) (w 0xb4431e834507b2 0x24ac1b78e46957f 0x24bc70f85971236 0x1e4c40089df0256)) (q (w 0x13f41ea893f0ce6 0xd144a18c17126e 0x2afc36d82d10c7a 0x384c49f412b982e) (w 0x2afe36c86db1286 0x288409588e30a9e 0x288617c8b5e8257 0x23fc1fa812b1275))) (q (q (w 0x6ac16988c48257 0x250c49785e90b0a 0xd541a8864b0c9a 0x12fc26e8bc696bf) (w 0x1df43de8b5e978f 0x9941aa83530ce6 0x19a616886688f7b 0x2c444304b5f8c7a)) (q (w 0xd442908b119286 0x2c4260bc4fd06a6 0xd4460b8da90a4e 0x375c49184fd06a6) (w 0x24ec095854d1b7e 0x24ec33788ff07ea 0x8742f24b1187ea 0x189c2b7829319c7)))) (q (q (q (w 0xb3c0ca866b0c46 0x168c2cb88c51256 0x393c6dfc63d126e 0x2c4436d8abf11c6) (w 0x23fc09583f51276 0x2c4622c8e208257 0x3862709c0c90699 0x24ec47f8665157e)) (q (w 0x16ec48d4e1987ea 0x391e6d48433126e 0x24ec3268e45125d 0x9945e34e4587ea) (w 0x18ec25e88e3123e 0x386430c861d0c7a 0x2bc47f8e471c8a 0x2f1e09583f51276))) (q (q (w 0x24ec5e38e15127d 0x12f47234e1987ea 0x136c7234e45815e 0x386431086251c8a) (w 0x2f1e0958bc7127e 0x248c6d485211b71 0x23fc5e38dd70836 0x305c4714bc78256)) (q (w 0x284a60bc66f059e 0x2afc4718a138c7a 0x3866169866e9b73 0xfd449d88ff1b72) (w 0x24ba6dccbc7118a 0x24fa722c64d0b42 0x36a43de84bd09b6 0x2974219866f11c6)))))))) (q (q (q (q (q (q (q (w 0x2bc47f8e451236 0x18845e388c50256 0x36e432589430c4a 0x2be49b83f51276) (w 0x1b6c55f8dbf11c5 0x193449788ff015e 0x2be1fa893b1b72 0x106c2a08c171b51)) (q (w 0x36e43278923015e 0x24ec47f8bc7118a 0x24aa057c12b07ea 0x387c4978d970b5a) (w 0xfbc1f9891b126e 0x24ec09580af0872 0xbdc34a40af87ea 0xfd617b82808257))) (q (q (w 0x291a3dec7f90255 0x38d42c848ff88b6 0x2afe1cf864f1a3e 0xa925e3c0d91c25) (w 0x155c55f4c1781ce 0x18ec06a8a849b73 0x384e330893a9b7f 0x249a70fc17f0ae1)) (q (w 0xe6c1e44e3582ce 0x18c20d83c49c8b 0xf6a723c1010936 0x2bc6e44e4f80c6) (w 0x39460318114815f 0x394e030806d0699 0x105a72ac0db1509 0x393c1e34e5786e6)))) (q (q (q (w 0x223467a8da917de 0x1fb2727c0af1266 0x40c52380770222 0x3140ad883a9cb3) (w 0x249c43082770166 0x1d5c25b8dd7069a 0x19747278459093a 0x2b5a059c0af0206)) (q (w 0x5a4493434d8596 0xf2c21d84391032 0x1272059cddd0166 0x36a46eb881988b2) (w 0x3724057865d0872 0x1bc1e583c70832 0x2ce05980af0206 0x40c24d83a51bd1))) (q (q (w 0x2bc32e834d1276 0x37a26e4c0b31236 0x108424f862f0b16 0x24ec0818dc9084e) (w 0x246c057865d069a 0x9d454d4dc98166 0x7840f182bb056a 0x24bc46281bb058e)) (q (w 0x2bc49985a50b7a 0x247c32284789baf 0x116424e84ad1c5a 0xd3449d8dc91b52) (w 0x36a6057865d0206 0x11e441d84e51c69 0x114c322847f01aa 0x20ec716891e9077))))) (q (q (q (q (w 0xd3449d81031b52 0x37ba41dc0af0cba 0x9dc15d4da9858e 0x24bc46281bb1ca6) (w 0x372605785a50b7a 0x116c15d81bb1ac1 0x40c32e8e5304ee 0x40c6e44ddd815e)) (q (w 0x24ec059891b1076 0x36a4057865d069a 0xd3449d80b31236 0x15b2059c0af0cba) (w 0x187431785731bee 0x121c0ab88609077 0x36a63ed89db0916 0xb2c49d82c71c49))) (q (q (w 0x36a26f7c0af1bd3 0xd4c059892306a2 0x36a632d892e8167 0x782059c0b30cc1) (w 0x3246344e258376 0x38d6031811a9c5b 0x194456b4e4f81fe 0x2bc6f780b31276)) (q (w 0x35a607f8d688167 0x375a6f7c0e7022d 0x18dc55a4dc99b92 0x194437e866a956b) (w 0x16ac49d46fd815e 0x24dc059892b0dfa 0x24ec2d988c49baf 0x375c729c2cb058e)))) (q (q (q (w 0x375e059892b015e 0x16cc49781bb1189 0x231272dc0af0b32 0x46c2d78e591bba) (w 0x2cc4958937022e 0x187c6eb89270c3a 0x19ac05782cb0206 0x377605782cb0ca2)) (q (w 0x21865018c7310c1 0xb2c72cc6510cd5 0x1fc272fc0af1cbb 0xbdc3398c1110c2) (w 0x19bc36c89371286 0x248c72f863d11c6 0xb2c566893f1bba 0x249c059892b015e))) (q (q (w 0x1dc1e548619bae 0x24ec0598de49247 0x190423c40b390c2 0x1b5c4fd486189ce) (w 0x6ec15d493f89ce 0x36c32482969287 0x377616e86a89baf 0x1974025804d1af1)) (q (w 0x2f626f2c11b1af3 0x1eaa72fc6510596 0x36a46e447ab8cba 0x151a6d4c0af0b4a) (w 0x2ab42c84dc989fa 0xaec49788c50c62 0x24ac72d85990b66 0x36a448d837306ea)))))) (q (q (q (q (q (w 0x2bc4468bd91276 0x16646ea4aad8166 0x196c49d892f1b52 0x2cc0578aad0ca2) (w 0x16cc2de8dd4955b 0xb2c163893b118a 0x2ab605980af155a 0x22b41bf8e531255)) (q (w 0x2cc44680af155a 0x22b45e3802f023a 0x2bc4468aad01fe 0x19441a64aad8166) (w 0xadc11b8bf6978f 0x6ec0f189010b1a 0x231448d86d900ee 0x1bf42d785ad124e))) (q (q (w 0x19ac30f861b0cde 0x2bc328834d1256 0x24da37ec92f126e 0xd3449586fd0b2e) (w 0xa5a1a6c0af0ca2 0x246e13786fd8c8e 0x191c0ca80c7052d 0x24be03b811a9257)) (q (w 0x28e43ee834d1c25 0x4721a6c0b508da 0x2234456802f0072 0xd3408b80b3015e) (w 0x2ab448f834f06a6 0xd3610c819c8167 0x2ce0578de90165 0x223616081951235)))) (q (q (q (w 0x64009801d0f61 0xeac697491f92ce 0x2ab632c849b093a 0x34be276807f028d) (w 0x19cc57e85371639 0x8ec2ff4da9864e 0x65413882929bab 0x384e32d82b69bd3)) (q (w 0x3782729c64d17bd 0x194c2c54de18892 0xfb425383d29cb7 0x2cf632d8b3c9cc3) (w 0x19ba731c03b0339 0x155c4804e658592 0x5a40b0880c9ccf 0x2e405f86f49cd3))) (q (q (w 0x39b62658b869cd7 0x387626d84591c39 0x39be21984390031 0x39c62d285b71349) (w 0x1a8c10e82dd0401 0x4c6894e738d4e 0x1bd47304d13935e 0x1a4c14186910046)) (q (w 0x191472b4e758502 0x195422c8d449caf 0x39de081849a9a8b 0x62a528c4e514a1) (w 0x1bc438d80f519a6 0x1a52669c7330e5e 0x2a7417f82810416 0x7e41894e7993be))))) (q (q (q (q (w 0x1142454e7b83de 0x1f6c3a789db054e 0xe5a73ec0f50fce 0x141c42b4e7f880e) (w 0x231c42b4e8193a2 0x5bc0b983f49d07 0x1d3459f89d087eb 0x3a1e4fc80f31d0b)) (q (w 0x73a744c16110ad 0x2c1c3a586e71c4e 0xb2c43e888504ae 0x5bc0b9817105a6) (w 0x1cc43e474b822e 0x389e12c8257101e 0x21f40e7872507e9 0x5c416882d31102))) (q (q (w 0x1d2c45e472582de 0x3a2444e86d91162 0x1d641a5474b816a 0x5c4583832713ba) (w 0x20244f24e8982e6 0x221458383270e9e 0x5c460d88a5178e 0x2202745c10f02e6)) (q (w 0x193474482f70922 0x1b6445e8597114a 0x19c4074e899162 0x3ec42b879b02ba) (w 0x3a2c4508e89110a 0x1b6445888bd0ce6 0x58444e4e898092 0x3a2642b8e891d17)))) (q (q (q (w 0x3a2e45c86db1d15 0x22c2744c8571d12 0x3a2a713ce891c4e 0xaa43a38a9d07ea) (w 0x5c41658885064a 0x3a24713811c9d13 0x472744c0e710ae 0x389c744888105a2)) (q (w 0x22823a5c0b50e96 0x169c2cc887d111a 0x3a260dd82b69c4f 0x3122745c0fb0f35) (w 0x3fc07d879b01ae 0x19442484e8d84de 0x3a46081849e9d1f 0x322632480e31911))) (q (q (w 0x1e6a749c5251ced 0x24ac15d80d70372 0x3a361378e8d111a 0x322a74ac1671061) (w 0x3a2a645c2c101ae 0x16644504e8b81fe 0x6e403081e1032a 0x22d406380d70f36)) (q (w 0x196c45282c11d1e 0x229474788b51c4e 0x16644524e278cb6 0x64c0368e251d2f) (w 0x389c74688a11d16 0x3a6674788b50582 0x3a6415d81bb1d2d 0x389c74688a104de))))))) (q (q (q (q (q (q (w 0x389e74788b50582 0x3a3606380d70f35 0x2ff274bc4fd0911 0xe7c61e4bfd837e) (w 0x21f42dc88b09d33 0x3a3c45a8e271d37 0x293652684889c4f 0x3a7632184e71ca9)) (q (w 0x19ba74fc59f1149 0x18cc14b4ea18db6 0x2c947468dc69d47 0x22d42d588b09d1b) (w 0x6f47464ea59d42 0x155c0f08573036e 0x167c44888a500ee 0x22840ca88b10b6e))) (q (q (w 0x190c455816d1d4a 0x22d474d8ea1116a 0x3a6c45a416d9d42 0x5b60b682d1059a) (w 0x19ba746c1991735 0x2c1c45e4e9b85a2 0x3a9e2298dfa9d4b 0x215a754c62f1625)) (q (w 0x36ac42bcda7064a 0x3a6c756c8b51d57 0x203a757ce27110a 0x198445a4eb182d2) (w 0x33ae2ab8cea9d67 0x226475ac64f0cd5 0x21f435c82cf0a0a 0x227432185a30bd2)))) (q (q (q (w 0x22920b6c8b102da 0x3acc0b68eb793c2 0x27743a787db1012 0xc9c0b98171160e) (w 0x5b645e8e27110a 0x22140b686d51d59 0x29e20b6ceaf1c4e 0x1ad2756c63d05a2)) (q (w 0x3ae61938eaf8e92 0xdea75dc3f90705 0x3a921bdc2d10c9e 0x22140b98171068a) (w 0x3ada752c63d1c4e 0xc9c35a88b10bd2 0x20241a288bd0ce6 0x389c4428ea50e9e))) (q (q (w 0xb4431e816d1172 0x2f643138dd69d4b 0x19cc28286b29d6f 0x5cc0b88b4a9d7b) (w 0x22e43398e27110a 0xdec44c850502da 0x12420b6cea5113a 0x5b60b688bd0c96)) (q (w 0x22125a5c4cb13f9 0x5b445a8e271d56 0x389e213801882db 0x1634752c4230759) (w 0x3fc03081129d57 0x1b413b879a9d7f 0x6ec75f81130576 0x2d647584ec18cb6))))) (q (q (q (q (w 0x109420c8ec11d16 0xed424183b1075a 0x2a741fa43b19d7e 0x2402758c16d1102) (w 0xe8c2c84ec19d56 0x3a5444e4ec3837a 0x199408a86d901aa 0x22c412b872500b6)) (q (w 0x18ec169864b10fa 0x22045a488bd1d66 0x39c3ee889502da 0x3ac43a38885054e) (w 0x3aca392c17302e2 0x3ac43ee87250596 0x3a567588d468e4b 0x2f62759c3f30ad9))) (q (q (w 0x2d2445e4ec58c9a 0x2f64328864b110a 0x1d1c3928e95116a 0x22040b888951d62) (w 0x3ac43a3472582da 0x5cc143485790ae 0xa1e0b6888102de 0x3a5445a82cb0cdd)) (q (w 0x3042758c857110a 0x22c433987d10fe2 0x5d40b986d9117a 0x132c3a582869d8f) (w 0xbdc2248ec7113a 0x3a5445a816d1102 0x2282143ceb10e4a 0xb2c328828715ae)))) (q (q (q (w 0x215c4428e95116a 0x1944164866a850f 0x220417b8ec68e4b 0x12fc5d3485782da) (w 0x11ac05e88309d2b 0x5b444084bf09de 0x198453f82849d63 0x5cc0b780bd14ff)) (q (w 0x3da763c16d1102 0x144c35c8a4d065a 0x1c2c33f87310bd6 0x12a41f484d70f42) (w 0x1c235846d1506 0x22240f5816f0012 0x14d450189db1152 0x5d40b987d11162))) (q (q (w 0xa1c224816d1102 0x87c2f140079d8e 0x53c31f80098802 0xbb407bc6a70d52) (w 0x19843f386ff0502 0x5b4440816f02e6 0x399c2ab8eaa83d7 0x229445081bb0cb6)) (q (w 0x2f6c44885a50b62 0x16e443e82c71d7e 0x1b5c45e8b49110a 0x20c400380b503d6) (w 0x5c475888b11d8e 0x277414388b90906 0x5d40b987d10ce2 0x1e224816d1102)))))) (q (q (q (q (q (w 0xec44528e671141 0x3a020f5c5a50b62 0x12a608983b181ce 0x7ae0f5889100ee) (w 0x7ac4428def054d 0x227445a817302e2 0x16c1a381ce83d7 0x369c15380e70226)) (q (w 0xd1e0b7817302e2 0x22440378e8b022d 0xd1c44284a90b7a 0x1f9c39486ff0502) (w 0x5cc0f5887d0cc2 0x22d40b6888102de 0x1d440741eb913a 0x73c2de82551122))) (q (q (w 0x5c41d8811500b6 0x5bc33087e70e52 0x276c45a8007113a 0xd246d3425590fa) (w 0xa0412a82c7110a 0x7ac33087e70dfe 0x5cc4ed89dd02de 0x1c44e8b4f1062)) (q (w 0x11240b68881116a 0x5bc0b98a7e800f 0x2d40f5c16d1102 0x22d46e688b5000e) (w 0x2d22003c8b51a92 0x1a043be88bd0e8e 0x5d40b981710ce2 0x229212ac16d1102)))) (q (q (q (w 0x1c31b85a91c2e 0xf0a1a3c2871172 0x2b0c1af838b0856 0x22742348a890a0a) (w 0x20c435384ef097e 0xa1414080bd05da 0x2a7451c8a411012 0xc9c3a3874d0e9e)) (q (w 0x199432588bd1692 0x5cc0b883471122 0x954003863702de 0x22e4224816d1102) (w 0x1c169887d050e 0x199a12ac0070cde 0x22141a3c6510596 0x22e4003863704aa))) (q (q (w 0x1d2c1424255850e 0x5b4440816f02e6 0x22145e388a08763 0x1ce44ee8b490b5e) (w 0x5b444081710762 0x2212254c8b1117a 0x1ce44ee8b490e4a 0x5b444081710762)) (q (w 0x1b5445e84a910fa 0x22e4003863704aa 0xb2c5664007850e 0x12a627786a684ab) (w 0xbd435384f51061 0x1d1c54e828105da 0x192c44288bd160e 0x5cc0b886210ca2))))) (q (q (q (q (w 0x19040b6888102de 0xa1c45c8007112a 0x19fe0038895145e 0x5c45838a450e8d) (w 0x5b4440816f02e6 0x1c2c72f88848e17 0x19fc36a88bd0e96 0x1c44a82871172)) (q (w 0xa1e5408280800f 0x3a0a33fc0770229 0x1c45a8dab02e6 0x1c2e20d854e82e7) (w 0x47408b806d1d15 0x1c45a81eb016a 0x22c42dc887d058e 0x5cc4428007116a))) (q (q (w 0x5ce32d8bfc800f 0xabc18d82a91109 0x314433786cd01ce 0x226432781710a4a) (w 0x7ae30e8619000e 0xabe33987fb0d25 0x2292394c38b078d 0x168c45088911b72)) (q (w 0xb2c43e85af0b76 0x193c4558bd905a6 0x1d2e45880071132 0x2fbc1e383770f35) (w 0x22941cf8db91b36 0x16ec2d1805b1122 0x95c2d781cf1142 0x5bc45581710396)))) (q (q (q (w 0x1b9c45880071132 0x193c703405b8e7e 0x7aa0b8c0071132 0x19cc44e88bd10ae) (w 0x15a434884cb08c6 0x22e42e882f70d2a 0x5c431c86371142 0x2254458817502de)) (q (w 0x27740b688810e96 0x1fec39f87b90e72 0x16e02d887d0dfe 0xfd445c416f8762) (w 0x16c0b786650c6e 0x22640b688810c9e 0x14942a4405b800e 0x5be2ab8a3c82db))) (q (q (w 0x5c61bb806f078d 0x389a0bac0fd11fd 0x291c24d8a9908b2 0x5d43cd81011856) (w 0x155c1cf858b02e2 0x1c44c88ab0cb2 0x1e02d88b51d3e 0x22d400385ab1141)) (q (w 0x16dc45a400780b6 0x22c4003889100b6 0x16e2758e4a800f 0x11f20b8c3fb0709) (w 0x15520e7c4e90c8a 0xd543b641eb86aa 0xfd61aa877a8763 0x2a12231c4011b95)))))))))) (q (q (w 0x114c70745558c76 0x1cfe3258ab48dcf 0xc623a5c6491ca9 0x19146d143198c9a) (w 0x1dee1f88d368edb 0x39823cdc64d1b65 0x191c6f4480f8b7e 0x215e166892a9063)) (q (w 0x3afa43ec2d11d6d 0x19246834881858e 0x222600a8d7e910b 0x3292448c00d1281) (w 0xc043fa489581b6 0xfeb 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,35),(4,15906668685),(5,14794586003383372529668),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(20,990895282651840645),(24,8154397711225463095432),(39,13825794191),(45,1153060607928934588),(53,112713431916677),(79,126033542186047456325828627),(87,1491011),(89,67),(123,77380587633858429953745044),(148,1013431976714674377),(149,1711436585126035509),(150,8634107674520226177159),(161,1121513419298078868),(182,1153061707440685271),(183,8523427204579471057065),(184,1026930679424852100),(185,1071983720276615343),(186,127008023060627),(197,10773348923201055662084),(206,810742502202318980),(207,1026915284316102788),(208,1026919682362613892),(209,1026919682631049348),(216,10847144907794660253702),(226,819750800968704134),(227,1035923583082487942),(228,1035927981531652230),(231,8449622212787215507604),(245,222108194734179),(246,14794766160564486242338),(265,7416419880579265437736),(274,1396146124343336982),(277,1396146124410445839),(279,990909029768831124),(281,128452426897000134244352014),(286,9076626847213997645974),(289,860283745827127432),(298,139104932864183),(317,837769598330101906),(323,544968543817842724),(328,846777897163456660),(333,9076653869361651949718),(343,1945624866401779772),(346,855785096552431766),(350,1720444885033271358),(365,130870721258093759498174490),(371,100067639189659),(372,15385134050509878386741),(385,8633927506343123763357),(387,9335106447525364908189),(394,138551150149788),(396,1121527164602957921),(408,14093884496543291498527),(412,120897230824728158263427102),(413,1121523314164293758),(416,17047216310),(418,1148554810553540792),(419,140754200461495),(422,810740302977540228),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(437,11953940561512800755716),(445,16711868597),(448,1026937276964864197),(449,954875284611965060),(450,1026932878649892996),(451,1026937276696404100),(452,1026937276964839556),(459,12027736546106405347334),(467,122060220784775),(470,963883583378350214),(471,1035941177416278150),(472,218259904036963),(473,1035945575865442438),(489,15053020595190753755202),(491,923326993851793540),(493,932334193106534532),(496,986377388634980484),(497,119860593524899),(506,224307217989731),(511,110513268105349),(520,1022576860013884418400430186569),(522,7933005284632488460420),(523,1098999269787607236),(559,981902380739747986),(561,16913375373),(567,1098995421161300116),(573,120960574849172),(576,1130537661654278292),(584,16712122549),(586,122608969900183),(589,122060220711062),(592,1013428127551529110),(593,74357461301979076122427542),(596,77380587633871626576560285),(597,126941712488478997090025498),(605,1040442027995627655),(636,12080390196),(640,1720444883154198590),(682,1121517267924459668),(696,129757741613220),(699,28318010464902690997973752619012672195767316824068),(707,1720444884831887391),(748,13429734148748914294828),(749,307042983687519092713074475052),(753,130307430383788),(754,138554371571884),(761,13503521126143398363182),(765,139654017630414),(766,131407076245678),(767,139654017433774),(778,1927607717301207090),(820,1153058410315284661),(822,26296424243129542303277076),(823,17181909176),(831,110512261218452),(837,1144052860663316666),(843,11401231821130778976294),(852,1153060608667254972),(854,1148536116574019782),(862,116558702321748),(866,139648446742625),(871,1153061708313116862),(872,9298185943824139460677),(882,14351864145614343290884),(883,1121518367436087446),(884,14499438098204019703812),(885,14647012050793696116740),(886,4612100396326377136148),(887,14352044302795457003554),(888,14942159955973048942596),(889,3318039),(890,15089733908562725355524),(891,7748447747163028619411),(892,1878069772278399068),(893,1121526064957112516),(894,8449437547608159846548),(895,3547445),(896,4612235505416387600413),(897,14499618255385133416482),(899,3252501),(900,3318037),(901,1153045214632050895),(904,139104663568468),(905,3186971),(906,3318043),(909,3252517),(912,3252519),(914,136905573720233),(915,26297162157928486757777430),(916,110514073043015),(917,124826092160020613624643610),(918,126035017979635242799349786),(919,14610298719827390726178),(920,14352044320389790793794),(921,14905446625006743552034),(922,15089914065743839068194),(923,14499618272979467206722),(925,572025880273731639),(926,12544348967910376710164),(927,140204713124024),(929,419245489656327939787882393942537349005318),(930,1013427028039884957),(932,3137847),(933,120960709206197),(935,3547447),(936,14794766178158820032578),(937,14942340130748496445506),(938,126035018123768025208995866),(939,968389382095954055),(942,3547457),(943,3252551),(944,2028429149014349121198275170451460),(945,2150183033198643116711202311913476),(946,3285317),(947,3318085),(950,1031445275242807497),(951,3318087),(954,129661795582611912733114394),(955,3318109),(956,14610298737421724516418),(957,1153060607123661005),(958,1878068121400131634),(959,1945622115810689074),(960,15053110685878018850874),(962,1099004218328064164),(963,38386973855493776128655380),(965,38388007008281438160666684),(967,314474552673922235021151223861),(969,1720444885033271351),(971,136905708183721),(973,9224493560170953719986),(974,80273342496875),(975,756685010740740136),(978,1026900988382969956),(980,900800198816596040),(981,999917329071923350),(983,14093884498192760496183),(984,954843394345042004),(985,1134987379439861884),(986,1143994578694602878),(987,80273342496880),(988,3481957),(989,3383655),(990,1927609367239819317),(991,3449191),(995,963850593599782998),(998,3481969),(999,819735405523927094),(1000,1860053722890649650),(1001,1035908187637710950),(1002,1008886589873487968),(1003,810728206269186100),(1004,657604719426961424),(1007,1697925787183448124),(1008,118209849516195),(1012,9445872477612233072813),(1013,70730683699002957085638806),(1014,69521167673649961752740008),(1015,76472860084835697019748486),(1017,92366560436254),(1018,562996688168853533),(1022,3137845),(1023,138548934582325),(1031,15053034108739421585474),(1032,1026930674324013097),(1036,1108007568822427798),(1037,125357748330537),(1048,8449455565305607004329),(1049,1031441426616492168),(1053,8449559153044570308740),(1054,1026915284316102793),(1067,1031423832416919699),(1072,1139534415078768836),(1073,80273342496798),(1086,136903493329060),(1088,100616656552071),(1090,8412674679794329624723),(1092,9187514494832574906515),(1093,73752887540551840397852820),(1094,1031424932129874068),(1095,1117012568181407864),(1096,571997214337983599796418576519),(1098,8117526758669507674244),(1110,887309742778802308),(1111,1116993323036344440),(1123,1396163716932059167),(1138,1040455772025577638),(1152,1040455772025577641),(1165,8449437548707872800916),(1166,1544768760739938326),(1167,981901280825409620),(1168,1724912745834758166),(1169,114362699776169),(1170,4686035992508094652447),(1172,9408893443614701092999),(1174,77380587633871627382128813),(1175,110513268007062),(1176,77380587633871626778149068),(1178,633901773675283912484691009733),(1180,9445872501804441968788),(1182,1116972980930379896),(1183,1148557009039925461),(1185,74357461130824696754151574),(1186,11437553330685045284895),(1252,12618036868861838114889),(1253,12618036870511105556559),(1254,126456051998774),(1255,14093884498192558907423),(1256,1540282755446382614),(1257,779213455781740692),(1258,1720444882952806462),(1259,139653278580777),(1260,108313439240333),(1261,3383639),(1262,3383607),(1263,3416445),(1264,16711999669),(1265,130857387319462),(1266,14093884496544566927422),(1267,1153061708313116883),(1268,1148544913002610895),(1269,8117549263472565567628),(1270,1860056471401062422),(1271,12655038443398636167190),(1272,1540282755446104086),(1273,1143983580423577623),(1274,9445872506202152935572),(1275,1396149973036736534),(1276,11437373172956055117855),(1277,9445881522748330311893),(1278,1531274456680013844),(1279,1148539965200285846),(1280,11274690590),(1281,3383679),(1282,3137917),(1283,38388006882168002063015965),(1284,4686035995259021262879),(1285,9335174021313602404500),(1286,12617964806318856790047),(1287,4685864854623212724255),(1288,959382182841196677),(1289,136905707921577),(1290,134702322122872),(1291,3137913),(1292,1031445275242733716),(1293,120960574963893),(1294,139104932864169),(1295,6641386378866373066792),(1296,1711436586065731629),(1297,3121473),(1298,12950091770787864870978),(1299,9445881522748867182780),(1300,1544788004811014224),(1301,1544781406935744532),(1302,140754468937959),(1303,140754200477909),(1304,101716973256744),(1305,3121461),(1306,64987179143083960426365063),(1307,2548021),(1308,3416405),(1309,1040449725181534344),(1311,9076838540038265970854),(1312,3514721),(1313,2629941),(1315,1040449725517078678),(1316,1139547611433017528),(1317,3449173),(1318,115465033918161135642271766),(1319,9187446933140509212807),(1320,9003024534998502449353),(1321,101712879058984),(1322,1121499673456427156),(1323,6863004042621361627236),(1324,9408852908469007302810),(1325,1720444884831944759),(1326,140754199945385),(1327,3137857),(1328,9408979022453115945148),(1329,1026943868463800416),(1330,14462490564662384541702),(1331,2629943),(1332,833251701023899676),(1333,81919253839900),(1334,9113790554088039424148),(1335,1387138925356941332),(1336,136905640345652),(1337,1134989028035821620),(1338,1143996227424780340),(1339,2150158270771006118241827568320546),(1340,1153058410180829368),(1341,9002857885867424587923),(1342,9002970478057333629075),(1345,544965795038658580),(1347,9408695262688423854230),(1349,7010591510957722353799),(1350,9445872513898734067869),(1351,9076901567341157204118),(1352,1139527817807241364),(1353,1031445275242733749),(1354,101708449873960),(1355,833251696594714652),(1356,112713432350856),(1357,1053947328648847525),(1358,3416373),(1359,101712006660136),(1360,101716167950390),(1361,12214607926),(1362,2793781),(1363,1535756613347213332),(1364,25692699239113973116993556),(1365,959379434061930643),(1366,8523395679379461947524),(1367,9334881264245931221140),(1368,9408893424920318804130),(1369,3514709),(1371,1153058410314768553),(1372,101166412488840),(1373,3449209),(1374,3088725),(1375,616564870247980526487073112232),(1376,544983389372448788),(1378,950360688727212182),(1379,9335052421375286984858),(1380,9408668240540568174742),(1381,15384967400829514850324),(1383,1153060607928959133),(1384,819724957545848886),(1385,631420148985217471730276384918),(1386,9445872513899069612189),(1387,136905708314808),(1388,9224371956933029240979),(1389,115465033918152339079282710),(1390,123151745278007),(1391,83021986971678),(1392,7932928714643804045462),(1393,77380661434359819607163062),(1394,1143997327339405366),(1395,1040445326731427912),(1396,37783433282875301464260644),(1397,959379434061930644),(1398,1720444885033402430),(1399,117658213949526),(1400,562996686222671901),(1401,110510986133649),(1402,1400667318371532822),(1403,122407650373614628820762655),(1404,1098996520874180756),(1405,14362091606),(1406,38388006873147058443141158),(1407,1008859098928046103),(1408,136901613240372),(1409,1121512867863625782),(1410,1720497661725851703),(1411,1396185707164614694),(1412,4899282974),(1413,15033663584),(1414,101166412439685),(1415,623997044066210344282984095880),(1416,1108007568822427783),(1417,1031448573777617060),(1418,2271904730338006202848682145497134),(1419,3449175),(1420,3137879),(1421,9445881522749001547998),(1422,38387896201690914952200230),(1423,1121496924677243028),(1424,76171329700797830322028740),(1425,9298226478423836270728),(1426,9335106447525834768546),(1427,1878069772278267964),(1428,76170960743396707854286981),(1429,1387141674270367780),(1430,13422764073),(1431,1099004218326949925),(1432,12618144956902162448454),(1433,9335151505515361181892),(1434,1139536614974398628),(1435,76473634987712128721838227),(1436,1396149973036736550),(1437,125355601207437),(1438,75566866777478066511241399),(1439,3514711),(1440,2810167),(1441,8633900483645847994530),(1442,4686035998007800537158),(1443,1711437685778645084),(1444,1396185707164639270),(1445,12544348973408069525524),(1446,76473634987712128990462130),(1447,12544222866021097578525),(1448,1396146124611698719),(1449,140754200477925),(1450,1387177408264028180),(1451,1540282755446382662),(1452,936835043887792261),(1453,1148555905367113890),(1454,1544764912113598486),(1455,140754200477877),(1456,4686036006802551136309),(1457,14020088513050473963612),(1458,12544240884268099321929),(1459,3121493),(1460,1026930674592751688),(1461,1035926878865449012),(1462,9076897086833086128283),(1463,14093884496544566927454),(1464,14020088513049064480837),(1465,139650191056927),(1466,9002857885867559002276),(1467,70730683680981960566825122),(1468,12544348966810663755796),(1469,17047216301),(1470,9445881522749001416894),(1471,75566940623001156505264275),(1472,37783433251362199170162708),(1473,37783433354950489835978772),(1474,15301419049),(1475,15385147558010427047996),(1476,9482747975546707083364),(1477,1157565308677881968),(1478,1157562001888608368),(1479,9261364506677514371220),(1480,105015575691437),(1481,9003042556543501705380),(1482,9002839869819446468756),(1483,136903627808952),(1484,8117414155483744444549),(1485,1139536614974136484),(1486,1531332180906229780),(1487,1720444882952634419),(1488,124833028428544996094173222),(1489,12544222866021097775172),(1490,75566940623001157109170323),(1491,1531332181376016466),(1492,117656267702335),(1493,1396163716931960863),(1494,9445881522749001547966),(1495,12618144956902162473030),(1496,109959686193215),(1497,17046683745),(1498,100064081469494),(1499,1031448573777313925),(1500,1540278906014556182),(1501,1711436586065690677),(1502,1121523316177813670),(1503,114859316620739711664037908),(1504,1031445275242299525),(1505,9371909852130196578344),(1506,12080021533),(1507,16711983287),(1508,14130777965448451899423),(1509,1121523316177100897),(1510,6494042135699504857224),(1511,16912449633),(1512,1135011022027194523),(1513,11275083816),(1514,13422567496),(1515,917601),(1516,136905708183736),(1517,110513268007060),(1518,136902687924372),(1519,139104933036216),(1520,77077839598069161934553250),(1521,1540298698834763846),(1522,900819988616355894),(1523,139102516822173),(1524,9076811512392852299974),(1525,572004987136565279),(1526,1108009218089869510),(1527,118210789040275),(1528,14227873876),(1529,3468402264857574031380),(1530,9076694401758298259591),(1531,139654017376430),(1532,8117414164280978415764),(1533,2576140873485644109582156943425570),(1535,1153045214564933789),(1536,569516195697485668369336287366),(1537,101166278164615),(1538,1098979476296319109),(1539,14093884498192089145375),(1540,1153060607928934601),(1541,1153045214363574429),(1542,609136019573626447386241278120),(1543,110513267908741),(1544,14020088513050473963580),(1545,9076838540034976899143),(1546,1144052858179518559),(1547,1396198901773951026),(1548,12349259909),(1549,136904701681848),(1550,846777897163456669),(1551,8523251547150365376687),(1552,1697908742404325398),(1553,1724930340168572950),(1554,1108012517093662791),(1555,126457259958313),(1556,4686035992510107934751),(1557,1108012517093875847),(1558,117112082825397),(1559,1022420481855627428),(1560,9408879935013365555335),(1561,1022418282630906004),(1562,118211795779765),(1563,1153051811836035277),(1564,1013430327111630998),(1565,1148541614467629206),(1566,1040457422433992870),(1567,15301812265),(1568,8523224525002509566087),(1569,100063075033111),(1570,628947897897719350262158770324),(1571,14020088513048594579485),(1572,8449437547608159715461),(1573,9076874545743393079471),(1574,8523251547150365401238),(1575,1040445876621869191),(1576,1148541614467727510),(1577,117659959222405),(1578,1387138925356883988),(1579,828762947891413055),(1580,9664077865),(1581,4686035992510107738141),(1582,631420148985217473379543826582),(1583,8117414159882394960005),(1584,1724930340168548374),(1585,4686035992509906411542),(1586,1711437685778513980),(1587,792725353370058887),(1588,1031441426146295955),(1589,12544348966810663952413),(1590,1108016365720871110),(1591,7748489604918071411913246125047870),(1592,9002970490149545255045),(1593,1720444885033213983),(1594,1135033560404377661),(1595,1135017067729715261),(1596,1135007169977704471),(1597,14093884498192089202719),(1598,140754200223957),(1599,136905574113464),(1600,1396163716932083743),(1601,11437801042410593493023),(1602,11437801079795666837535),(1603,7416415365433624952964),(1604,7859141737249454235781),(1605,1139511323186765957),(1606,125356406153268),(1607,139653278580857),(1608,125356540370998),(1609,1144039663100477561),(1610,125357748330526),(1611,125357748330609),(1612,1026930678418055222),(1613,138553766936697),(1614,125358553636948),(1615,15436030053),(1616,98966516506685),(1617,7859263343234412232836),(1619,109963377180735),(1620,1026930678283837492),(1621,3210003715043230998548),(1622,1139534415078654100),(1623,38386863152510234679238678),(1624,824257697989820468),(1625,9076870067985174683817),(1626,1720444882952609847),(1627,9002857885867424759941),(1628,130307430383781),(1629,1396149973036482579),(1630,136354743590953),(1631,130307430523052),(1632,136347965653055),(1633,14093884489946423025695),(1634,114362699792553),(1635,7674777890300112208007),(1636,1013430876867518665),(1637,1139527817807437981),(1638,1148536116574019785),(1639,1139527817807634633),(1640,14094708658021262041135),(1641,231979223440663917566649080893901694027242964015792132),(1642,1144034165945630846),(1643,208924121587772),(1644,14020097521898996146236),(1645,940910600596194861120471334972),(1646,208915598762076),(1647,9408965508355497582782),(1648,1720444884831576111),(1649,138554371571901),(1650,1040453574143418569),(1651,210015244607582),(1652,210015244501051),(1653,9076870067985376272585),(1654,108312969494662),(1655,8634103167071704154212),(1656,631425591586668726653887955134),(1657,1720444884026376251),(1658,579421832775745762476176982148),(1659,2271899778577775274351287710793772),(1660,981902380337037398),(1661,1445725307562344510),(1662,1531274456948449348),(1663,9335183041156771053688),(1664,1000293939048353528887267131426),(1665,1040449725382860936),(1666,73752887671172173986431108),(1668,70730204155725630730969234),(1669,4949487368146208599243965603578004),(1670,1720506457818644542),(1671,1860118046267129918),(1672,1098981675520925859),(1673,119860593524848),(1674,1445689568937787414),(1675,64382642513860942950875268),(1676,8265069197059324772488),(1677,932355637073027208),(1678,8412670171246765342852),(1679,74357461319984127709347974),(1680,8265145758252990070920),(1681,114362699792517),(1682,8412670175095459225798),(1683,77380661420849021262217422),(1684,7674750867053080666247),(1685,1144052860663341242),(1686,999917328266616967),(1687,8301958157414907936913),(1688,1720444885033402462),(1689,8117490733720443977873),(1690,139654017458350),(1692,1396146124410314774),(1693,277331515718200808123054522372),(1694,462802630415447561746729438637236268081213),(1695,1396172513025081391),(1696,16643981341),(1697,1711498158918041660),(1698,140202431144134),(1699,3407993),(1700,2793593),(1701,8449545644995674964101),(1702,75264709141078651300274302),(1703,1148554810150936802),(1704,66498779297098099254927508),(1705,9002857885867424759965),(1706,1153045214564835529),(1707,1724945734069534770),(1708,314473646016437487651898409001),(1709,14130768977492731273276),(1710,110513267835025),(1711,1544804498559189054),(1712,609136020865038158979241525385),(1713,25692699239116721896177684),(1714,1148554809546907832),(1715,6198808617041080418325),(1716,9076626847213796098183),(1717,1540298698834763798),(1718,9335047913923944972316),(1719,1108007568553951415),(1720,125355600846888),(1721,1724948484660625468),(1722,101165003055237),(1723,101165607035013),(1724,968375087236456583),(1725,7342560826347343609896),(1726,7785431311700773118084),(1728,14093884491596093440062),(1729,118209849131143),(1730,12349243527),(1731,604183654732200676539210301572),(1732,92367097503784),(1733,1153058410180960440),(1734,1860038328989687830),(1735,756691059061342248),(1736,314470925933343368481962795070),(1737,255046176938135870873455444041),(1738,1099008066954502308),(1739,1121526065091354820),(1740,1108003720128938134),(1742,131407076384942),(1743,1035923583082487959),(1744,1121527164602982497),(1745,9003042553245503996105),(1746,572025880273862718),(1748,38388006895665056579993638),(1749,2547833),(1750,554009278781251606),(1751,544969643463712790),(1752,75566940623003906559590578),(1754,1387141674270367764),(1755,1098999269652856979),(1756,616564870247994037285955223720),(1757,1098999269653364869),(1758,1121517267790217349),(1759,1121517267924459677),(1760,1720444884832075831),(1761,1396185707164639254),(1762,544986138151632964),(1763,73751743860435318383739014),(1764,123709823778911),(1766,3375225),(1767,12655038445049581330454),(1768,990909029500035205),(1769,188022327369783),(1770,139654017433777),(1771,959367887847833764),(1772,1441221703773904944),(1773,544965795038617622),(1774,9445872506202152755387),(1775,1099005318040944804),(1776,544983389372465174),(1777,1148544913740783817),(1778,968375087236563079),(1779,1071983720075550921),(1781,1013422629590696072),(1782,66498963782544987180384389),(1783,12349243415),(1784,1153060607929073821),(1785,11363577188362316300317),(1786,1040449725517054102),(1787,1067452079008948356),(1788,905324691513852052),(1789,1031441426750709908),(1790,1040449724913057928),(1791,9335178530960543547549),(1792,14647165178680061501444),(1793,1139534415078768788),(1794,1950091627557437460),(1795,136905708437673),(1796,9187577530382676279429),(1797,1153045214564835473),(1798,1108003719927685270),(1800,4949494796088970878297956299374724),(1801,8523251547150365376678),(1802,139104933036257),(1803,140754200461543),(1804,17181909161),(1805,936859236700815493),(1806,1139534415481462938),(1807,129757741613093),(1808,1108007568553951367),(1809,122608030015634),(1810,8523224525001905701000),(1812,139102651064477),(1813,1121518367436087431),(1814,125908377215123),(1815,968386633316499591),(1816,101166412382343),(1817,76775866384068991396659335),(1818,110513267851399),(1819,9076766473646993891463),(1820,9187519004481194483847),(1821,604183958513321708272353575044),(1822,9408915964909225197750),(1823,1153058409308299399),(1824,140754200461523),(1825,38387195238940657773371433),(1826,1040445877025054856),(1827,7933032307332180639879),(1828,1098998719897100436),(1830,9933226007),(1831,110513268121735),(1832,110510986133639),(1833,139104932913336),(1835,1031445275377049801),(1836,136905573728439),(1837,1148548762367180998),(1838,16712106167),(1839,16711852215),(1841,887308094182588581),(1842,140754199961769),(1843,1040457421293019305),(1844,1179745),(1845,123615801299355078483943430),(1846,15385147560759206117436),(1847,8634089656273023344775),(1848,15436030025),(1849,5192923331761572821935160869372066),(1850,284377893859581741964303672503540174658025827975970822),(1851,122060220711095),(1852,15385147558008279416877),(1853,138551150149807),(1854,13909236889828251287559),(1855,12027736547755672788998),(1858,1400671166997897238),(1859,28412966877252667945951263),(1860,74357461157846844609806505),(1862,1139536614974202029),(1863,16711606453),(1864,1108003719927611575),(1865,1148541614467629239),(1866,1531345382561980498),(1867,1540353673946349590),(1868,1040457422434017446),(1869,17181909173),(1870,1139534415213011125),(1872,139104932864184),(1873,9002961468658854166676),(1874,1076477972109123718),(1875,1031442526463664276),(1876,1031441426817818788),(1877,609136323133382041686701817990),(1878,140754200223925),(1879,1400689311288770622),(1881,9003042556543770403012),(1882,136905573982392),(1884,1400689311288770615),(1885,1067469673342738564),(1886,14093884498193632993367),(1888,4990044759108665685488665401540742),(1889,9076838540037326184583),(1890,136904701550776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752736,get4 s2752736 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752736 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33c2208c5130821 0xf7429848998ca6 0x188c2c9452d8a5a 0x9cc42b45318b1e) (w 0x164e22b88848b1f 0x364242bc0651121 0x10b420848858a0a 0xf1c01c8d1c8823)) (q (w 0x130426483d2885b 0x227600e8d089123 0x13d407084811519 0x240a744818c82) (w 0x1cbc5fd83b08013 0x1acc106823105ae 0x201c66e868f057a 0x2cfc4ef877d0eaa))) (q (q (w 0x3b404e89d10f22 0x112414e80af04da 0xb5c397409d800e 0xaf4359820d0462) (w 0x277c4038cdd0d1e 0x3d42458791167e 0x1c1438386e50722 0x2286003829d015e)) (q (w 0xaf410682d71a01 0x277c4038cdd0d1e 0x22960038791167e 0x339c347820d0e5d) (w 0x1df43e888010fe2 0x1c14f82d70666 0x30409b87749153 0x1df466e827f07a6)))) (q (q (q (w 0x1adc400880713be 0xe341c783f51152 0x1bc437a88a5090e 0xa7405780f50dd6) (w 0x4823bac0071142 0x17ac3a984ab026e 0xccc37787c10bb2 0xaf4359820d05ae)) (q (w 0x201c38a8cdd0d1e 0x2cfc58b88a513be 0x2743ba89d10f22 0x30a4224829d015e) (w 0x1c1b0836506c6 0x1bd41fa87d0813b 0xe441c780ed053e 0x280c2438489057a))) (q (q (w 0x1c14e80af13b6 0x1a4c04e846a826f 0xd9409b87f10f06 0x17ca04ec44906c6) (w 0x1cd43e483f50ba2 0xb5c199820d0c2a 0x1a4c1c6838f053e 0xaf43598ce70d1e)) (q (w 0x280c3fc84870912 0x11a43c18ab313b6 0x2760038449013a 0x2c6a09bc0070ec1) (w 0xb24333429f8dae 0x2d9c5bc46158ca2 0x1d8630786130d26 0x18d23bac99719dd))))) (q (q (q (q (w 0x354a3e4c6810cae 0x6e40f047f9859a 0x3f43da480780c2 0x16cc46f48a18202) (w 0x5400680e4914b 0x22ae1c7848a9153 0x11f4458c0e31a2d 0x3b413682a6916b)) (q (w 0x134c5b8846884db 0x30245cc9df1472 0x22f600386e50e0a 0x45a47fc0d71ae9) (w 0x2602495c0fd018e 0x21ea4a0c50b0a0e 0x25064a088690a0a 0x325c4cc85b112a9))) (q (q (w 0x1afc35d8634947b 0x145c19a8ada8d77 0x3ec3ea46bf81e6 0x20340b2882e948b) (w 0x56c0af880a82cb 0x17245f0415b82ca 0x185c163894282cb 0xbdc6d44a7f8c3e)) (q (w 0x1c2c2a44a8184ca 0x3b407a88bc8e17 0x2a2627786aa950b 0x152e21985270a95) (w 0xd2a3efc7df0cc1 0x2a3619382651a2a 0xa94151804101f1 0x14c02b849a956b)))) (q (q (q (w 0x124026849a9587 0x19641cf8bec959b 0xcd407982a896cf 0x19e428686b296e3) (w 0x2ff66d686b497c3 0xd2a652c771072d 0x4a677c7fb0eba 0x1a8a678c43d086e)) (q (w 0x2fea680c9310bbe 0x1c3a14bfb800e 0x1b9600386e48e87 0x1ba2005c0070015) (w 0x1c37a46e9800e 0x1bae00386ea8deb 0x1cca378c0070de1 0x1c39a4733800e))) (q (q (w 0x1cbe003872e8e6b 0x1c0a377c0070ddd 0x1c0f64703800e 0x29de0038a7683db) (w 0x39aa683c0071ce9 0x1c6694d09800e 0x334e17b8c64800f 0x19ac68ac64d1219)) (q (w 0x1cc4124d178e4a 0x314068893c9a6f 0x1bc439181b09aa7 0x242c2cc890c9aeb) (w 0x364637887329aff 0x1c926cdc0f10911 0x369e0818a7f94fe 0x7926d4c5571965)))))) (q (q (q (q (q (w 0x1bc438e4dad80ee 0x192c48c4db38316 0x1ae230ac6150cce 0x141435c4dcb8a26) (w 0x22bc718893c9bd3 0x26aa713cb0d1c1f 0x1f52718c64b0c9a 0x262400e80130032)) (q (w 0x395637a83d29c97 0x17c41998eaf1671 0x41424e4e61835a 0x772735c45b0cba) (w 0x2bc273ac1e3005a 0x53a740c7010c1e 0x2dda10fc21f043a 0x3a0e2988b7782f2))) (q (q (w 0x45211ec2c30479 0x28d2745c101159a 0x28d60808ac3159a 0x36ca3d5c1030f55) (w 0x2b0e14082830046 0xc42532c6e914c9 0x2dd26d9c1ef03f2 0xeac2c84e9f8582)) (q (w 0x22f2757c659037a 0x13fc3bc48bd8136 0x6cc5a14eb18a06 0x2efa5a1c2b515a6) (w 0x277c54e84d5017a 0x35c1618c48977f 0xff41f985469d6f 0x37ce17a8df29d7f)))) (q (q (q (w 0x250a763c3611ca9 0x36423d49438cb6 0xb046444ec986ea 0x3b3632d8da89d97) (w 0x32ca767c04d0759 0x18cc6164cb38cb6 0x36c6c282951b8e 0x15c2c54ed18c92)) (q (w 0x172c2e48ed38b1a 0x1de43af83969dab 0x3b5e08182ba8ebf 0x27633985050139) (w 0x3b6608d80a10239 0x279276dc1ab1671 0x19142b64edd8ce6 0x3b7e2e585c706e6))) (q (q (w 0x29da770c64f15ad 0x367c15c4ee38baa 0x36408e4d9f856e 0x3b9e06d8bda9dcb) (w 0x2132652c6f51949 0x15b2774c9b71bfe 0x7d4731c56f1cc6 0x12220fac5cb0b8e)) (q (w 0x14c6014eeb81da 0x3bb6081811a9807 0x3bbe23480251509 0x2624778c16110e5) (w 0x34406283589de7 0x295c2b74ef5822a 0x171c0ff81fb132e 0x172465941fb8b96))))) (q (q (q (q (w 0x1d3c5d041ff8b96 0x213252bc7e70fb6 0x114c430484d81a6 0x32ce562849c9743) (w 0x3ba277bc59f135d 0x173417682f505ee 0x3a543554ee98b8e 0x259c31f84490ada)) (q (w 0xbb417b8ee9136e 0x171e2e585c70b9a 0x7ea2e6c0550765 0xd2a0fdc9970c8e) (w 0x1b6c7794a439486 0x34244074e958cde 0x1a4463281af0bde 0x2ce435a8a5b0506))) (q (q (w 0x27745018a9d13be 0x9941a587590eb6 0x203e17b8673064e 0x3ba6036819303c1) (w 0xf22779c61f056d 0x16744cb4ef980ea 0x3bf617c8a769df7 0x3bfe33a84c50d1d)) (q (w 0x3c0630b86270525 0x47271bc0571c6d 0x16bc4cb4f03816a 0xb4c16888d703ea) (w 0x19cc3484f05935e 0x16bc16988d69e0f 0x26bc7828639132e 0x3cc4394f058cde)))) (q (q (q (w 0x235c0fa8efa90e7 0x18dc74a82d305a2 0x1b6c4c483191346 0x3a562e585c91e0a) (w 0x2b0a77dc25711ad 0x3b6c14182a50136 0x288460881af04ca 0x1d3c33982f71692)) (q (w 0x20044ef88090dfe 0x3bea784c3271dba 0x3bee608834b03f6 0xbb417d884d14a9) (w 0x244478488f50c4e 0x26ec32689a30ca2 0x3bc44c489af0db2 0x24cc7828e95136e))) (q (q (w 0x277c78488f51df6 0x3b7440488010eba 0x19444d18911064e 0x19cc4d789330c9a) (w 0x3bc44c486d91376 0x213674a89b71e0a 0x244477dc1a51691 0x172c2e481ff0b1a)) (q (w 0x3c2c2cb89a29e17 0x19cc60887fb0e9e 0x23d417b86d91376 0x26244d7884d0922) (w 0x3c1474a89b71de2 0x26242d788d69313 0x381c0fa4989935e 0x12444c489970c72))))))) (q (q (q (q (q (q (w 0x130c5fd41f5909a 0x126c02b8c00909b 0x11a24c4ccb3093a 0x35427d49b78892) (w 0x2482600c4790286 0x1e4c4f7892193e2 0x3bc6176834a9d2b 0x3042782c1850501)) (q (w 0x297c1a54cef99de 0xd8c2364f0d9dba 0x7ee0fd88d69e1f 0x1aca788c2670501) (w 0x3642284c5090bde 0x1f026c8c0230136 0x10fc2a34f138dde 0x1cbc0d486ea9e2b))) (q (q (w 0x19dc17886909e2f 0x3c6e3398b6e9e33 0x3c7617c82530695 0x1c7a78fc35f1581) (w 0x17a46d24f218e06 0x3c8679081b09e47 0xc8619583210e65 0x2f02792c4491171)) (q (w 0x16e40fd40df81be 0x7d44d989af0b56 0x26cc2dc89ae83f7 0x3bdc4d94bc183ea) (w 0x8141404ef783ea 0x171c0768dd91586 0x1d3c37f8a39054a 0x1f9c3ee8e7d0eba)))) (q (q (q (w 0x3b7c4b384490cc2 0x16ac2db899712a6 0x7ec47a82651266 0x244419381f51366) (w 0x235c77b89a303fe 0x3c2a2e3c9af1782 0x171c4bc86591b56 0x2f0446b8ef71346)) (q (w 0x7ec47a81f51366 0x259c4398de083f7 0x26bc2d589971dbe 0x24441ef8483075a) (w 0x26cc5e088d703fe 0x396c1c58ed503ea 0x172c0fd89bb0ca6 0x7ee2e48ef71346))) (q (q (w 0x379c4a985b7135d 0x3bdc4d181fb12f2 0x7d44d985cb0b92 0x3cc4f888c683eb) (w 0x3d437541fb8a0e 0xf7e18e872e83ff 0x7361a581cd1671 0x1c3a2e3c0d90231)) (q (w 0xe0a005cab50016 0x4f41a545c9805e 0x172e17d8c46827b 0x2df2387c0f50de9) (w 0xc846e548738dae 0x121c2078d3091af 0x1e8c26b48f58a26 0x39fc24347518ea2))))) (q (q (q (q (w 0x24ce33a87de9223 0x160c1544953898a 0x1e9c28e832717fa 0x147620686e9194a) (w 0x1e9e2df85c51775 0x2aba4b3c349173d 0x14c24bcc0d30586 0xb0c56449979a1a)) (q (w 0xd941c68e549347 0xb6616c87d0935f 0x268a4d9c1c30b21 0x170c3e849bb84de) (w 0x19ec1984aaf8b8a 0x103c33c83d28663 0x15da564c6b90d6e 0x15de0c282650302))) (q (q (w 0xb5e33d82d70d6d 0x1cc43b2838d06d5 0xfa426b87a10f46 0x1e8e3a981ea8ecb) (w 0x26d25e0c1eb0fa1 0x1de25feccd705ee 0x20fa686c4d3098a 0x20e26d5c94b09de)) (q (w 0x3c426e5c90909de 0xca43974de785e2 0x544395431f863e 0x19f43e8415182aa) (w 0xfa409b467d8e5e 0x2df272ac46b08da 0x244c2ef86571562 0x18fc34086a31166)))) (q (q (q (w 0x13bc4254e7f83ea 0xe444d74ed5930e 0x3c468449af86c2 0xd844d783d30916) (w 0xd3276fc0b90892 0xbcc1a54ef78066 0x5ec0bc82b69e17 0x60417e82889e23)) (q (w 0x3c9e13387d085fb 0x1e8424580ed0dc9 0x1d961f484d70eca 0x1ac635885e91781) (w 0x15b23d0c51710b9 0x17dc14f4bc18c52 0x3b465d4f298ca6 0x3cae2ef819c9977))) (q (q (w 0x2ca2100c1f50401 0x7d43f54b2983ea 0x2c3e0fa8b0e8fd7 0xc0a183c1f5060d) (w 0x7d4590430383ea 0x2a6e0fa8a9a9643 0x2c92558c1f51561 0x7d462e4b2583ea)) (q (w 0x2b4e0fa8ad298bb 0x62009c1f50025 0x7d400e401983ea 0x24a60fa8928803b) (w 0x33d2685c1f51a15 0x7d40964cf583ea 0x39ce0fa8e72825b 0x36e255fc1f5157d)))))) (q (q (q (q (q (w 0x7d47374db983ea 0x33c60fa8cf09cdf 0x3a0a44ec1f51139 0x7d45bb4e8383ea) (w 0x7d60fa8b4296ef 0xb623e8c26b0fa1 0x33744da42d984d6 0x2cc04d8a649687)) (q (w 0x1f4633b87d09e5b 0x1cca797c0130fad 0x743e74f318646 0x5644224f338026) (w 0x3cde36b85489e6b 0x4c79cc01d0f65 0x3cee21c84331cde 0x335621c843319a9))) (q (q (w 0x4c00e80190fa5 0x3cfe31486c89e7b 0x34247a0c2651cf9 0x7400c8f2e9e87) (w 0x5dc37e88a29e8b 0x743cf46fd82f6 0x9c45714f478026 0x1a0407b4f498c4e)) (q (w 0x29b630b8a6c81ef 0xf27a1c4491e85 0x183c1404f4b80f6 0x4c00c8f389e9b) (w 0x2b0c102834a9e73 0xbcc3994f4f8502 0xbec41a4f5185de 0x3d367a686929ea7)))) (q (q (q (w 0x20e21c8c3910915 0x5dc14b4f5582ce 0x3d2414b4f5782f6 0x56442d4f498c86) (w 0x5644364f59906a 0x231c43d4f5b908e 0x1f403f85e29ebb 0x122a2f1c14f0d56)) (q (w 0x19fa7afc0e70e52 0x3d41c84f6181ce 0x3d761328f5c9ec7 0x3da7b2c0730239) (w 0xb1c5ed40f7860e 0x3da646c89551ecf 0x377a7b5c2cd17b5 0x20d27b6c647032a))) (q (q (w 0x39c6f04f6f82b2 0x268e0dc89a29ee3 0x21727b9c15d1029 0x1b5c07b4f7581e6) (w 0x2a2e07f8a8a81ef 0x3dde06280d10fa9 0x3a7a1c8c0f10721 0x46a74fc647032a)) (q (w 0x256c586807715ca 0x3dee05f8f2c9ef3 0x45a0facab103e9 0x2af45a74f7d818a) (w 0x20d44bc88c0957b 0x6400f4f7f9186 0x1d527c0c013003a 0x9bc4d147558cea))))) (q (q (q (q (w 0x3e0e0138e549347 0xc3e2ef830f0d55 0x3e1617981870501 0x3da7c3c2771285) (w 0x6dc18340f79e52 0x18fc2ab8a610b22 0x20aa794c65309de 0x13bc07b4f8982ba)) (q (w 0x3d1e00c8f4681ef 0x250a799c0191e65 0x27cc48c4f8b84de 0x250c318890093e7) (w 0x8a611481b09f1b 0x1f4a7c7c26d1976 0x6ec7094f919202 0x3e5617582009f27))) (q (q (w 0x3b1a7cbc22d0361 0x145c42d4ec786ca 0x3e6e639885a9f33 0x3e427cec51710d5) (w 0xc0c14c4f9186ba 0x3e862f686b49f3f 0x782060c0010181 0x2fdc6d44fa3837a)) (q (w 0xd2a6d4c65b1cce 0x1bac6864ce199c2 0x11b423480b9017e 0x5ec4a188a69f4b) (w 0x39d40d181dc82f7 0x183c1a482829ceb 0x3ea603087a89f4f 0xa1414182090315)))) (q (q (q (w 0x2ce47cb86b89f57 0x3eb60698bda9f2f 0x1632755ceab0b21 0x118c01e4faf97ee) (w 0x2ac27d9c5711f63 0x195c15b81db0422 0x3ec12a87b29f6b 0x59c00f4fb781fe)) (q (w 0xad41228bf69f73 0x6ec7c6894313c6 0x13e627c88ec9f1b 0x3eee42881671319) (w 0x2e023a8c3e90ea1 0x3c425c0c67305f6 0x1b6433743438686 0x289e36a8a269f7b))) (q (q (w 0x31ca254c6db0951 0x6445cd4bc99792 0x3f0626e888e9f7f 0x3f0e21b843d111d) (w 0x26347e2c16110ed 0x3f266a088509f8f 0x269a7e5c16710a1 0x18449e4fcd8b36)) (q (w 0x14146e789d09f9f 0x3f460ac88509b9f 0x80260ec30d1839 0x2e6c1004fd38bbe) (w 0x3f5e1c5848e9fab 0x2c944188c2f1fa9 0x20c60f081e5046a 0x21e27eac19500ee)))))))) (q (q (q (q (q (q (q (w 0x2727ecc85302b2 0x2f544a5409d8996 0x3f7603087b49fb7 0x3f7e03680610f65) (w 0xc0c10082710ff1 0x3f8e1fc85e49fc3 0x3f9e2b98fe58ade 0x260c7f4c16110d9)) (q (w 0x34c18182909fd7 0xe261c483ca9fdb 0x8d421680570391 0x1dc6d681e1052e) (w 0x18f4703864d0c4e 0xf5420c83889b5b 0x59c48443899a3a 0x59c4244fef9072))) (q (q (w 0x3fce0b3883e9fe3 0xf641f985330a89 0x3fd649886a307aa 0x78a7fbcff11309) (w 0x1634755823b00c2 0x3f843fc81b70c62 0x5a441247f9861a 0x5dc31e87f89fc3)) (q (w 0x179c2c647f9831a 0x213a7fdc6b51ff3 0x2ae44184ffd82ce 0x280c4f24831832a) (w 0x3ea60368fa89fff 0x3f8a800c0451949 0x15cc2b78fe3843a 0x65431e8c330522)))) (q (q (q (w 0x15bc01c8ebaa007 0x189c14b8ebb8ae6 0x30a443a50058c46 0x192c36a8ab6a00f) (w 0x402619582bc956f 0xa44138818d0401 0x283c435500b852a 0xdbc671500d864e)) (q (w 0x3c042b9900f8ade 0x65431e866b0c46 0x3b8e2e98ee2a023 0x72027c04f012d) (w 0x2172809c4dd09da 0x3b643eb501597d6 0x283c43b5017981e 0x406e48a9019864e))) (q (q (w 0x407632586d90cc9 0xa7a80fc3831641 0x3f02810c5f50ca6 0x149c4474fc189da) (w 0x9c410050238a42 0x262c1a289c0a04b 0x136c2758f44a04f 0x40ae0c48aa8a053)) (q (w 0xe343c98b1916ad 0x39c4974b198a26 0x33861958ce0a05b 0xc9c1c58af50549) (w 0x2acc3de4af584ca 0x21e23decc6b09aa 0xeca507c327141e 0x40be1e383cb0832))))) (q (q (q (q (w 0x2eea818c5e70a61 0x2d47b450338c06 0x40d60ae88289ed3 0x15c281bc5f50759) (w 0x223a81cc19706ee 0x1bfc7a7503b8872 0x3ec481c503d8eba 0x3aaa7d8c19706ee)) (q (w 0x19442ab903f8376 0x410e1698c1aa083 0x411668483f50efd 0x3440628fdd0235) (w 0x40ba7eec2d3022e 0x3fc0cb83771c4a 0x411e03b82c7115e 0x412630b86230ae5))) (q (q (w 0x3f32825c19706ee 0x10348004fcd8376 0x112424589d1054e 0xad436189e2a003) (w 0xd62826c1bb1286 0x11246c9504f97ea 0x41465e7898e9b27 0x2d3c552caa51be5)) (q (w 0x8d40e44b4f84ca 0x8d60f281e10393 0x141c829c3251d0d 0x415e2f58a76a0ab) (w 0x29da82cc4250789 0x176282dc4d3098a 0x28a44e44f139e26 0x17ac6524a298862)))) (q (q (q (w 0x3af43008b82a0bb 0x14ec26584490ce6 0x1e0c51c8a030f5a 0x1414265844908d6) (w 0xe344d78fa48c03 0x131451c8b17090e 0x3ac07888011006 0x318c63985171412)) (q (w 0x3c6700831e81d7 0x2cfc76f83911f49 0x1d3428a850f1472 0xc944fc8e870e8e) (w 0x21dc17b84491956 0xe465528c6a863f 0x1eba18fc93b063d 0x14ea287cc65140a))) (q (q (w 0x148444745159222 0x2826328903e9223 0x1e92552ca9d1be5 0x2e0e08d8ed901fe) (w 0x28365068b41118d 0x26145a0c16110dd 0x1c863908eb098d7 0x40c2700c64d1d55)) (q (w 0x40644e24eab8716 0x280c38f8f969d63 0xd9439c86e913ba 0xc9c1328aa9050a) (w 0x2a9655287469dbf 0x24bc24190472035 0x3954013846c9f4b 0x406654e8a39050a)))))) (q (q (q (q (q (w 0x384c13a816513c5 0x141c74288c682cb 0x40c646388769d0b 0x1d8a81fc0f31d09) (w 0x11ac001905f8992 0x418651c901908da 0x130409187130e31 0x27c17982ef0316)) (q (w 0xa14235800301da 0x2a7451c90190506 0x48e2248b4f04ca 0x40aa389c4c1135d) (w 0x482f49af86d2 0x97412d8200969f 0x247648e89d0a057 0x14542a981ad0cf9))) (q (q (w 0x276c3d682a31f0a 0x1e0c51c874f0dfe 0x3e5a2a9c2650f1a 0x280c5d786b90b06) (w 0x19f65a4858393b6 0x1ba45a4871f0b05 0x1e343c181890e9e 0xc9c224846d1552)) (q (w 0x160e6e780ed01ea 0x235a2a9c55308d5 0x1d4426b85eb0eee 0x1d466f8885089af) (w 0x1dde26d84eb111d 0xe560d783950e4d 0x1c9e4c68c0912ad 0x196c4a1863118dd)))) (q (q (q (w 0xe3c15a89a70636 0x280c2438fcd0716 0xd8c236878313b6 0x3cc246bc9c50892) (w 0x283443b4c6f863a 0x13bc1838a60941b 0x3cc61968d809be3 0xa227cbc2ed029d)) (q (w 0x2a7451c8acb1f06 0x1d3c77d81e09597 0x11b4554878d02fe 0x3e0e81f887a9df7) (w 0x3f360bf835f1bbd 0x417e48682551309 0x160a831c6f507e9 0x362a832c50506c6))) (q (q (w 0x154c1e9506785a6 0x1bac1b3876b1122 0x26bc2c186e90dea 0x3d419385050892) (w 0xd121b3cdcf01da 0x141c437455385a6 0x419e83389aa8ed7 0x330a834c2651f05)) (q (w 0x318628280f318c2 0x12222bbc1830aed 0x3d41ca4b5d96ba 0x233c3268a48872b) (w 0x1c4c2364cc391a6 0x276c5598b3108d6 0x1c4e22487390e82 0x1e0c3a782d90aed))))) (q (q (q (q (w 0x2a9c23542d98f1a 0x60c83182d8954f 0x1e3437f8283050a 0xc9c76d42d984ca) (w 0x4ec3b250638e9e 0x2cfc141846b08da 0x143454e8a39013e 0x9b45ae87470e9a)) (q (w 0x994224800301da 0x362c328890c813f 0x385c486413b8cce 0x1d96021905c8ccf) (w 0x1a04365842716f9 0x3a967528d1ea0d7 0x3b1a836c43f102d 0xcd448e4ec7869e))) (q (q (w 0xbf43a1506f8a2e 0x1d0e59d8b8e85fb 0x53a59dc2170339 0x15cc2b680330d3a) (w 0x41be079906e971f 0x2d7607a81a916b9 0x2e3a838c26520dd 0x2e3e31f837701a2)) (q (w 0x18fc2b68f2b0ae5 0x266c2d689bc9e57 0xddc0cd8572a0e7 0x41de0298590a0eb) (w 0x11ac28a8d090ee1 0x30fc6b845158892 0x41e659688c89ae3 0x41ee41a85b9109d)))) (q (q (q (w 0x2702452c8a5133d 0x41fe46f907d8b72 0x420643f85b91165 0x262c841c5ab1305) (w 0x2ae603b8ab8a10b 0x17dc2c648939126 0x23dc2dc88c0a10f 0x234c2dc89a4a113)) (q (w 0xddc0cb8ddea117 0x423e8388876a11b 0x1642848c23b02e5 0x18fc4cd50939f5e) (w 0x4c00c87a8a12b 0x15945605097803a 0x167c4c950999506 0x3f34541509b9332))) (q (q (w 0x2ddc8434fcd9582 0x2cca843c6530402 0x2b245984b3386de 0x1bd439c89db1406) (w 0x99422489af050a 0x14141938caf01da 0x26142548848935f 0x28dc76d44a98c6e)) (q (w 0x2b2613283271be6 0x15ba84ec8c710c9 0x1a84fce63042e 0x3b6c69f826d063a) (w 0x1e340c081830e9e 0x994224846b154e 0x340ce40078356 0x398c107856ea143))))))) (q (q (q (q (q (q (w 0x1a0c27186aaa147 0x429e0d28eaaa14b 0x230c132903f10b5 0x230c838885aa153) (w 0x42b62da899ea157 0x14c2721c38f1c85 0xe2c58385e7034a 0x280c5988b9f0d72)) (q (w 0x1e343c1874f13b6 0x21aa857c3270a0a 0x21b2858c90920e2 0x1a0c7a350b3a0e2) (w 0x53c014834ca16b 0x42de2d7899e869b 0x1e0c501850512cd 0x26924b3c44908d6))) (q (q (w 0x269285cc59d0b5e 0x259c55350bb8b3a 0x11ac3c686ff0512 0x168c4c94aa78892) (w 0x244a85fc999217b 0x20246c050c1868e 0x168c4d55063a0c6 0x211a862c9c12187)) (q (w 0x302449850c78b5e 0x16bc4a650c98d02 0x17f45d650cb92aa 0x28b485c90be975b) (w 0x1a8c61b8930a173 0x18dc1a390a8986f 0x4336283885aa17f 0x432627786372191)))) (q (q (q (w 0x216c83882551185 0x216a864d0c911be 0xbd412a88c31956 0x42fc46790c9106a) (w 0x42d449850bf9192 0x233c2778c090e16 0x2f441a83472152 0x18dc85c88c9217e)) (q (w 0x24411c825e9813 0x41a448c50b58132 0x1ed45728f7ca173 0x42fe48c8c0f1c9e) (w 0x2662864cbb31321 0x16bc4c150bba176 0x262a868c98b219f 0x435636d90d397ae))) (q (q (w 0xd2a82bc5ed20ad 0x16bc86a50d78eb6 0x436660486db1fd6 0x20d446482cb0425) (w 0x26ba109c8cf02ce 0x160c07a83cd0aca 0x84c4618dcf06ce 0x2f0c46888c511aa)) (q (w 0x84e46f8483119e 0xb2c0b48d5d1025 0x233c10980b52152 0x1b6c36a90d91192) (w 0x192c33242139812 0xf3631b89c106cf 0x430a2b2c6851fa5 0xd9a2c1c6371c2e))))) (q (q (q (q (w 0xf361e685830c6e 0x41842358b4f08d9 0x2f1c85c45839472 0xf3436d86d51322) (w 0x13dc35143cd8426 0x1b541b349af8bba 0x18dc1e688df06cf 0x2d3e80c8746879b)) (q (w 0x6ac5ae8b3901da 0x269413283271b9e 0x14142248e172182 0x10c5324bc38166) (w 0x2cc55387870306 0x14e43e586089813 0x14e430447cb9596 0x10c59887950f9a))) (q (q (w 0x14e605984490f96 0x1d3c557857714c9 0x1e0c0c1804302c2 0x1e1c5f989670f1a) (w 0x1a9c25f846b154e 0x141422482ed05de 0x1d746ec47878166 0x11ac5f9878d1812)) (q (w 0x1e360b085050892 0xc9c07a901921ad 0x14e42f4890d04ca 0x199a29cc0b30892) (w 0x14e46e787958b46 0x1e3425f86a30b9e 0x14e612b86370f0e 0x3b45018d810ccd)))) (q (q (q (w 0x11ac5f987830692 0x112417686a7097e 0x39321a4c5050c6e 0x27440378667806e) (w 0xd7c4ed90491e56 0xd241418d630e72 0x1884311853904d2 0x2f0c5e38e170cca)) (q (w 0x14142ac86370892 0x360409188008693 0x40fc1938dcf01ea 0x385c46188d304ca) (w 0x18dc1a488d9178e 0xd2605985050ab2 0xd2c52d86710f0d 0x3b480c875b1002))) (q (q (w 0x9941938dcf01ea 0x14e605985050892 0x95c29c83471205 0x18dc1a488c912aa) (w 0x372c35343498ab2 0x14e631b86210ca2 0x3b6c5ae809f169d 0x269413283270356)) (q (w 0x1a3422489ad2182 0x1a04fc0b30c6e 0x12a429c84bf1daa 0x18dc17682f50d4e) (w 0xc9c42f40078c42 0x1d6c1a5853996e6 0x1e1e35784491596 0x168c82f826516b9)))))) (q (q (q (q (q (w 0x274401686668f1b 0xd7c4ed90491e56 0x9a41418d630e72 0x27c12b878d0f0e) (w 0x1c32884490c46 0x2cc31b86651c2e 0x417a04fc5590692 0x1d6c1a583270b46)) (q (w 0x3b412b80b31596 0x95c42f8a8d01ea 0x1c04f851710ea 0x11243328e170ca2) (w 0x2cc1a485590c6e 0x42aa003c213079a 0x1c04fc6650ca2 0x357a003c3cd0c6e))) (q (q (w 0x3dec37884890642 0x2cc05c80bf0892 0x2032134c1610a0a 0x39c08a834980ea) (w 0x1e5481f8dcf02d2 0x2d431b827f178e 0x1ae42f583968ccf 0x276c5018edb1662)) (q (w 0x34243ac877113ba 0x9941938b5d0696 0x95c3338bc70f2a 0x2cc31b844917ae) (w 0x1d245a446678a0a 0x3d442f681a70d72 0x199e3338bd48ee3 0x199c3c3cbc72151)))) (q (q (q (w 0x430483888748ccf 0x18dc3ca478d8c6e 0x261456788488f2b 0x1bc79583c120c6) (w 0xc9c65780e7022a 0x19443118e170f2a 0x12a23cac6370cca 0xa02254c2ed0b46)) (q (w 0x2a7467985778aee 0x27745018aaf0d62 0x3d43ac875b0de2 0xc9c2548a8d0696) (w 0x1e5428b885f04ca 0x1884328878d04ae 0x18dc22486651c2e 0x2fc05e80b50ab2))) (q (q (w 0x27c33380b30172 0x168c4a7409f8c6e 0x27c46484a992aa 0x84c31b80071c2e) (w 0x2f2c4d24007879a 0x1d1c4008edb0d72 0x373c5ae80ed2032 0x2f1c4898265064e)) (q (w 0x2cc28285590892 0x199e5e38aa2813f 0x17ac39a889108d5 0xbcc17781a705b2) (w 0xd2c5a48ce70d72 0x40643ad87471002 0x373c5ae906301da 0x95c3338265064e))))) (q (q (q (q (w 0x14142ac8449013e 0x3caa04fc7870166 0x11b472a835f0042 0x3b44c282d90aae) (w 0xc9c6578b5d20c6 0x11245e3890904ca 0x261c49388cf0ab2 0x1b6c04f898b1f3a)) (q (w 0x3d442f68268813f 0x2cc05c80bf0de2 0xb42b9426985e6 0x1dc413442d9805e) (w 0x2cc05c80bf0de2 0x2d7455142698a0a 0x355c67345ed8a0a 0x17b413485c50b86))) (q (q (w 0x9a6282844904fe 0x274435c8d810ec9 0x1d644ed8a031662 0x2fc22482690696) (w 0x95c28280b30172 0x2f1c3578539178e 0x27e04f8bd70f0e 0x1b6c04f8bc72161)) (q (w 0x1e10983cd000e 0x18dc70b85a311e1 0x27e00388f71182 0x1c04f86db09f1) (w 0x244c82a8874800f 0x84e2d489a4813f 0x1aa2134c3f31261 0x9fe18386a70aca)))) (q (q (q (w 0x21541e6c15910f5 0x15962dd89c08a73 0xc422f6d06b1759 0x2984680866785ba) (w 0x168446946b18d02 0x1dc646c8a2d0ecb 0x3caa134c2690d45 0x1e1e00786a38706)) (q (w 0x84a3c6c2651be5 0x1dc451682138b76 0x1e562dd90d50ee3 0x1b6c3e5cbd3119d) (w 0x21723b8c7950ee2 0x24a41d6479583f6 0x1e3b8800692cf 0x3f123b8c5f702e5))) (q (q (w 0x1fc2014a65800e 0x17741b784f70876 0x1c9c2a58910954f 0x1b5c4ab84ef0a92) (w 0x223a2a5c9c5131a 0x2df483585211bd6 0x3f42567c6530dae 0x1c53288770a96)) (q (w 0x244648885488a97 0x2e625a7c1810501 0x290c1444b5d81a2 0x236c2d789bc9733) (w 0x354c08a4bad800e 0x2f2e1d183bf1787 0xddc08a80370ae5 0x1c2c67f4bf380de))))))))) (q (q (q (q (q (q (q (q (w 0x263427787270d4e 0x162c68787829813 0x22bc1af8bcb08da 0x2f2e32d85571e56) (w 0x5fc0198f971731 0x2f2c1bb80d10ae6 0x155c31f88f909de 0x41c419689151fa2)) (q (w 0x2eb44cd88770a2e 0x26f44ab82570892 0x236c2a58fc5131a 0x236a5ccc00711f2) (w 0x26f45cc89a70b46 0x168c4d34b99800e 0x1d45cd89d8975b 0xd360a78115069a))) (q (q (w 0x2a408482d51b09 0x2e3c795834d115e 0x266c31f85571812 0x120c17681490b5e) (w 0x2d44ab89bd11b6 0x2144532898d09de 0x1c47c8b99017a 0x121c82e86b8869b)) (q (w 0x1d644ed8a031b36 0x21dc28b832d0696 0x24ec2248579069a 0x26f42a588db04ae) (w 0x23e45cc80b9017e 0x236c4de8bad000e 0x16ec4de434d800e 0xd34532c8db0a97)))) (q (q (q (w 0x117a5c7c007069b 0xa0a058c0b10972 0x1d6c5018a9d173e 0xbaa25cc34b0eb2) (w 0x2cf613a8b3d0162 0x9941938a430505 0x2f2e1d485909733 0x2922604c26f1d95)) (q (w 0x19646754caf8c9e 0x33fe1378eb699d7 0x3e2a545c2c71515 0x18e470b42c18582) (w 0x201e16388069a13 0x3eb2687c2cd1dd1 0xb4c4974d5f859a 0x366e32390749ac7))) (q (q (w 0x4da4d7c63f135d 0xb347734137869e 0x128e32c84a29b97 0x22f2659c65d1965) (w 0xd4465248bd8166 0x37ae164904c994b 0x4042726c2cd1fa9 0x1c47d84e559d42)) (q (w 0x3b2e16790029d6f 0x9fa688cd112015 0x192445a427f8c7e 0x1d8626a8760916b) (w 0x1d7a1a7c34f0ec5 0x185c802475f86a2 0x3b562df8ee28ec7 0x3e3a713c2c71c4d))))) (q (q (q (q (w 0x43c7af4ee3800a 0x3ba66e990009dcf 0x29ea28ec3510a39 0x11f27afc643061a) (w 0x190c27a82950c66 0x39527c5c30d01c2 0xc045df4e55859e 0x18dc36d8e16977f)) (q (w 0x3e5e1688e529f1f 0x20d27cec2d10e7d 0x34c5364fad82ce 0x26443628fb1861a) (w 0xb4433784910db6 0x3f5613e8b009fa7 0x3f4e0038f9d1fa5 0x2f7a800c6db10d5))) (q (q (w 0x2f7e0038651058a 0x400e0b48d5d102d 0x2c040b3883901a6 0x19ba802c90304fa) (w 0x401448486db1602 0x2fac436500584fa 0x404674d8006a017 0x3ec443585a31ff9)) (q (w 0x2fac43782d10922 0x40147cb90110db6 0x40160038fd317be 0x954808c167119d) (w 0x216a826c8c31efe 0x4014826905597d6 0x40167e9800704fa 0x262a826c4190b15)))) (q (q (q (w 0x584417505d9ffa 0x2c2c4bc906182ce 0x2a8c484506392f2 0x2c04750906320d7) (w 0x37bc6e7507584fa 0x41d45f58b08a153 0x42ae36d8e9aa0eb 0x3dfe46781671efd)) (q (w 0x15e47bf85351985 0x41d446182c504fa 0x234c2d088d89987 0x3d1a661d0751986) (w 0x41546614f7f886e 0x1c7e9900520ea 0x3f4e1698c7e9987 0x165c4d550058c6e))) (q (q (w 0x386436a8b8d1712 0x2f1c48c50758d1a 0x401416990750e7e 0xb4c66150759986) (w 0x3a847c18990a163 0x42c439f88fd04ca 0x18dc3924f83a0ea 0x200c58b8baea0eb)) (q (w 0x41d455150b98716 0x41d43928908a0eb 0x330c31b82d31d42 0x39c6b18864a0eb) (w 0x4306132906f1b9e 0x430416990010cdd 0x3e0c83a826520de 0x39c6b150019986)))))) (q (q (q (q (q (w 0x1ae44018b170912 0x287c729850516d6 0xc9c80088e705a6 0x11243468f8320ea) (w 0x2e2250fccc30396 0x3a6c72689c10b2e 0x22fc4ad90051356 0x330c50f8ab70d1a)) (q (w 0x381c7d88ffc96d7 0x3602800c2cf0c6e 0x64c7fb8d1d2172 0x381c03b8dad1f62) (w 0xb3c31b84611ca6 0x20c26d6c5050a6a 0xb3c8008dad00ee 0x253c2cb89549b5b))) (q (q (w 0x30747d887f91ca7 0xb3c2418ff3129a 0x20c42c78fa89fef 0x36b61678dad1fee) (w 0x39347d4c5971305 0x252c44f89851316 0x36b463f866f0db6 0x41d414e8b6b064e)) (q (w 0x330c31b8a1f059e 0x2dae2d689c0943f 0x36b653f80ff2081 0x27044cf85a11356) (w 0x3fde1da84831232 0x1c9468b85a11225 0x39c4e850018c6e 0x262c53f85052083)))) (q (q (q (w 0x276c36d89a51226 0x166c2d687830276 0x4ee31b84491e1e 0x262a800c2d32001) (w 0x2cc2d688f720ca 0x262a832c1cb2002 0x400414e88f7013e 0x41be85988ee813f)) (q (w 0x11248578b9d1bbd 0x1b9438c8faa973b 0x34dc3898efb06ca 0x3b7c0bf8b9d1342) (w 0x24740b480f501da 0x2cc0e5844904ca 0x21721b2c505064e 0x1c4e6d085e718c2))) (q (q (w 0x1124837836511e2 0xe0c0178efa86cb 0x11846ef8b3506be 0x1434763491d8aae) (w 0x104465d8f6316ae 0xedc39c89dd13b6 0x24740bf8aa9050a 0x261c476898504ca)) (q (w 0x27c2d083651306 0xed431b84492162 0x3e0c8329001064e 0x330c50e8cc3143e) (w 0x6543b1866a813f 0x267a1b2c2cf0c6e 0x307442743b796d6 0x79c2ed856902fe))))) (q (q (q (q (w 0x132439b87c50be6 0xe341dc860b0a76 0x14046738a5b0d72 0x1a3428281671662) (w 0x1e243dc8a0306c6 0x16b42cd8a390f5a 0x1e0c4ed8dd3064e 0x16b44c584491e1e)) (q (w 0xed41b283b70276 0x4ee55b82cf08c2 0xb3c31b8c7f1325 0xd9409d8fea86c7) (w 0x27c50e8461076a 0x3cc204fccc3143e 0x136c7fa413b8a2e 0x1d2409d438d8d06))) (q (q (w 0xbd45cc43b993f2 0xee619383b88823 0x36322b4c09f1f8d 0x3c3c46b878301ce) (w 0xdc5ed45db8892 0x269c7c68e25115e 0x255c03b89bd0b2e 0x2e3c48a8aa10bb6)) (q (w 0x27c43b89c50a2e 0x41c45508fa48bb7 0x914545460b938a 0x399c6d485f9075a) (w 0x255c2d089a71d9a 0x176c4cd89bd0c16 0x120c4e29071122a 0x27c43b8b8f11f2)))) (q (q (q (w 0x182e02a81f48bb7 0x2ac40d1803b159d 0x6ec71281e3041e 0x22dc2ac8597134e) (w 0x266c823892e8f07 0x245455080770f06 0x182c1d64783937a 0x3b347338fbf0bea)) (q (w 0x16b44d3899b0aae 0x26f43c189570b42 0x182e45b89151542 0x414c17a84fd0ea1) (w 0x15a436b860b1956 0x23e45c788770bb6 0x1aaa2b4c09f0906 0x176e25f835f1782))) (q (q (w 0xf223a8c9791f95 0x25e47e4478380c6 0x1e262b4809f122a 0x1ee62f585e91949) (w 0x1e263c4809f1d61 0x235e21c84330025 0x3db44188b350b91 0x3f122e4c557032a)) (q (w 0x2b547e4491d813e 0x24744c686d70d02 0x27e04f85690f12 0x16844cd85c9134d) (w 0x24422b4c3b50b5a 0x149c6aa45c98e16 0x1c9c2e487770f13 0x17264c686d712ae))))))) (q (q (q (q (q (q (w 0x21ea393cc250d71 0x7045de47779d0a 0x403448441c18746 0x431446f49119322) (w 0xb44854491d9f2e 0xb4405a891d2006 0x2f7c04f80071222 0x287e8318006923b)) (q (w 0xc3452a82630eed 0x24644f9816710aa 0x390c7f84777816a 0x415446149f39fe6) (w 0x2fac58488649517 0x24443bb8a8b1546 0x27c48e8007143e 0xd343a8901a8eef))) (q (q (w 0xd363bb898d138a 0xd343a8cf9d171d 0x2cf43b882008eef 0x3f12488cab10aae) (w 0x19c08a47778eee 0x155c2fa8d4e923b 0x1ddc3a8898c943f 0x1c855834d869a)) (q (w 0x1d4605e8848800f 0x2a2225bc4b7028d 0x190c004814f0e86 0x3f423a1c30d09de) (w 0x21dc1a6868115aa 0x3f423bbc007171e 0x27145f5891512f2 0x2e3c00388770eee)))) (q (q (q (w 0x27144bc901a8eef 0x1c1a687770dae 0x1e0038fc9171e 0x3cba1a6c63706cd) (w 0x149c2908929003a 0x2d45ee800686cf 0x18dc30a4777813e 0x2dac7fb497985a6)) (q (w 0x25e64bc86d512b6 0x2702544c73f12b5 0x2a2431b90670b42 0x2a26169873f05a6) (w 0x2a2436a90691321 0x25e63bb800712f2 0x217a544c7771fb5 0x1ddc00384831b5a))) (q (q (w 0x36b44844a8b90de 0x3fac5458161130a 0x1c24190d30b5a 0x434a545ca890eee) (w 0x2a2e5448a8b0b42 0x39c08980731019 0x21ac1698dcf02d2 0x27c05a800720e2)) (q (w 0x170c6ab86b49553 0x2a2a567c5c50b82 0x23ba4bcc9791552 0x16842d688f11b5a) (w 0x23ba554c8e711ee 0x16842d688f10e26 0x23f455488e111ee 0x25e447688e70e7e))))) (q (q (q (q (w 0xb4c22484830eee 0x1c4e0038a1d000e 0x269460e8fb10ff1 0xb3c24183b520ba) (w 0xed41b283630b5a 0x1c3898a8908c2 0x1dde2cd899886c7 0xc9c2248363110a)) (q (w 0xed41b283b71516 0x1c4c55b8a8908c2 0x16b44c14363800e 0xd941b1898b076f) (w 0xed4003871308c2 0xd8e0038a1d1512 0x2c9468843659f8e 0x14d42e48eb08e27))) (q (q (w 0xd8c0038aa106ca 0x1c8478aa08b93 0x7e484347f986c6 0x26bc13f85571a02) (w 0x16844cd89a70c7e 0x1a0436b89bd0b5a 0x22dc2e487f9138a 0x2f442884ef000e)) (q (w 0x9fe1b28363013e 0x3b346d485f90759 0x245430588811cce 0x16844d385ad1336) (w 0x2f6c8478957137a 0x2d4003836504fe 0xd8c47c8483013e 0x26bc29389668b93)))) (q (q (q (w 0x1a0436b80f71e52 0x266c4d385c9138a 0x255c4de85ad0b42 0x2f4428827f17b6) (w 0x27c05a848311f2 0xd941b18007116e 0x1c0e58a3081ef 0x2f6c4ab427f81ee)) (q (w 0x3dc13f89bd0ad2 0x1c04f80b508c2 0x176c235400786c6 0x1f7451c84491582) (w 0x236204fc0070cc2 0x244207bc59f0b4e 0x1a048408771164a 0x155c746864320fe))) (q (q (w 0x9fe6b880f72116 0x233c1b1c5b91315 0x15a62dc885a86cb 0x362483c45c990ea) (w 0x3dec7d345db965a 0x103c0b086b30d72 0x10c50187e70dfe 0x276c28284891662)) (q (w 0x103e22486610fb6 0x145426484c10ebd 0x103c22484890086 0x28e422485051662) (w 0x29043ed89db0fba 0x1ae228ac6610fca 0x14145988a57214e 0x182e3ed8a0313b6)))))) (q (q (q (q (q (w 0x1fe61de83ef0705 0xcb43078f7b0b05 0x15f45f086b90d66 0x2cc420789d10086) (w 0x276c3ee84490a0a 0x103e33087db1406 0x2e6c2b690a51139 0x18fc18389110bbe)) (q (w 0x160e3b886810aae 0x1ace2248abd0cc1 0x344c29084db1cfd 0x1ac45be48858dae) (w 0x16e47a3852109b6 0x1acc1b286d7110a 0x120c6f1858320f6 0x155c599908108c2))) (q (q (w 0xa746b8863f0bb6 0x422407b908b0cb6 0x339c28a46b1800e 0x19843ed8a030a0a) (w 0x2b0459782888a2b 0x1f9c37f80bd05ea 0x16e44d646b38cc2 0x16e4489489d91aa)) (q (w 0x2eaa4b3c8c31223 0xe2c3a78591034a 0x3cc3308de10fce 0x194c518c5c912f3) (w 0x3dc845855720fe 0x172252bc9671ae2 0xc9c3054a8997d6 0x35c42ab8a309517)))) (q (q (q (w 0x1c07b908b0ca6 0x1ac600386b112ce 0x19842248a8b0a29 0x3dc43f54a318166) (w 0x5cc2c882450716 0x1fae2ab865b037e 0xcb428b8727090d 0x1c9e224865b0b92)) (q (w 0x19843ed8a0313b6 0x422c2ab86b120fe 0x2a860038d7101ee 0x2a844b390710b91) (w 0x1c84486b120fe 0x2a861d183588d63 0x1184358827f14ad 0x1c9a13fc0070906))) (q (q (w 0x35c407b908b0aae 0x19843ed8a0313b6 0x259a358c00704fe 0x1c13f86b11512) (w 0x39c1c58de084ff 0x267c2cc89aa8d63 0x295e16381f48e4f 0x1ae2531ca631309)) (q (w 0x18c42f382bf0636 0xe2c07385910a62 0x276c5018b310912 0x23b2544c5050cb6) (w 0x121a554c8e11516 0x574416457d8afa 0x9947a08f4e956f 0x1f9c37f875d064e))))) (q (q (q (q (w 0x58c41b4abd8cc2 0x1c4e321871295ab 0x2c262d88599129d 0x2c244a685a51325) (w 0x228c2d888929613 0x2dae2d58874965f 0x1a9a5becc9f2135 0xf1a5c7c6290c36)) (q (w 0xdc01d8df90d62 0x38940f1820f0346 0x2df40dd8a3d00ee 0x9fc00386b1858e) (w 0x3fc1ac8f909737 0x2e6c1608c8b01f6 0x15e413f82c7165e 0x48a160c00716fa))) (q (q (w 0x40fc84c87dd1e82 0x48e13284490cc2 0x2cbe42385ab109d 0x2e6e0798b6b10d9) (w 0x2b046f0835f0e51 0xb046488b9b0e53 0x9fc0038a3d00ee 0x18c413a90868583)) (q (w 0x2e760dd8ab11c26 0x2f0645985ab1145 0x1d3c4ed8f611dd1 0x2f7e1da87e70fb6) (w 0x1ac464882650cc2 0x9fc64680b9017e 0x1c5be8579147a 0x3782358c2c1016a)))) (q (q (q (w 0xe2c7098c911736 0x2a6c11d8e8313c6 0x7e40db81e103c6 0x1ac4166871303de) (w 0x1dc16080b51782 0x9fc0038a3d16fa 0x160c1228da88477 0x6ec32d882f057e)) (q (w 0xb067338ecd0846 0x9d4142908711f9 0x133428382c104c6 0x121c0bb817f0bba) (w 0x2a246ef856d08d6 0x39c37f8a3913b6 0x1f9c3ee87db06be 0x120c3308ac11bc2))) (q (q (w 0x6ec31f844908c2 0xe2c00385571f7e 0xb0611d827f1cce 0x270228ac5151355) (w 0x14542cf89ad081e 0x141c4e8440f9ce2 0x295c28ac87501ce 0x2b2c176809f0bbe)) (q (w 0x272c1a780030002 0x224c31f89ad134a 0x276c13f82c71ce2 0x130456083e90fb6) (w 0x19843ee8a3908d6 0xa74059840f0892 0x6003823b0ab2 0x2744073830f03e9)))))))) (q (q (q (q (q (q (q (w 0x42cf88490ed6 0x18fc2ac840f0d02 0x224c059829d0476 0x276c13f82c71ce2) (w 0x11ac26684bf0fb6 0x112433087dd1472 0x167c4784001800e 0xb04000809f91ee)) (q (w 0x5ec5ce4001800e 0x1fac6f08da901ce 0x3efc733838b0af2 0xb1c11d80070aae) (w 0xb1c08b417b84fe 0xb0613f851503eb 0x167c3b5904103e9 0x9fc00080b50582))) (q (q (w 0x5ec33087db13b6 0x167c4c54001800e 0x4160c98503eb 0x1f3a000c00702f6) (w 0x30c431a8f3308ba 0x246434086531bc6 0x98c2db89031462 0x1bfc53782851226)) (q (w 0x5fc2bc86610fce 0x177413f8ddf032e 0x155c560835f0ada 0xc3e11d80070c7e) (w 0x1d3c187879511c1 0x19843ed89db0fce 0x2dfa187c0070002 0x30c479987cf08ba)))) (q (q (q (w 0x1a043298de3210e 0x28c48468b331232 0x221c48985b71206 0x155c7df85790c7e) (w 0x103e003823b04fe 0x14560f482ef1585 0xf3c260836b19f9 0x16dc28a85838f02)) (q (w 0x1da41fa82e910ea 0x2a2c1328f411e86 0x2e405f840f03f6 0x9fc0e584490d1a) (w 0x1d3c057823b0ab2 0x1f7451c87e70dfe 0x433087db13b6 0xc3e1878579000e))) (q (q (w 0x1f5c13c8ba50039 0x42345998de31862 0x239c3408653210e 0x220c55485b711fa) (w 0x198431f844911ee 0x9fc2ab8fbf0002 0x21aa13cc0070476 0x1ac6132840f918e)) (q (w 0x1d3c13c830f1212 0x1c00086610fce 0x1e042a882e884f3 0x4dc0bf83cf0ae6) (w 0x11a455e828106be 0x272c69f88911ea2 0x99428a8a390892 0x2e405f86f10ab2))))) (q (q (q (q (w 0x141433e430f8246 0xfd41748583064e 0x1ba43b4871f061e 0x2e405f8f430a2a) (w 0x1bfc3a785590246 0x276c3ee8a390fce 0x1f6c1328aaf1e82 0x273416084490cc2)) (q (w 0x2bc13c8e71013e 0x72c003868d0002 0x611d863f04fe 0x37e445485171ef1) (w 0x39c1d98885090e 0x21d421984390716 0x1dc1e583c70e52 0x11842418955058e))) (q (q (w 0x411d827f0892 0x1f6c4ed8e71053a 0x5ec560835f0cc2 0x40b43944123800e) (w 0x167c4a782c700ee 0x5ec738827f0246 0x3d9c4a74123800e 0x48c05a8f690b3e)) (q (w 0x72c003817b1ce2 0x1dbc1cb412384fe 0x121c5cf80430642 0x135c1e8850d13a2) (w 0xbb41798a611232 0x16dc0bf8289050a 0x243c25f83e91bbe 0x3f34235835f1226)))) (q (q (q (w 0x14d4224868d1582 0x1f9c37f80af0002 0x280c4ed87dd1472 0x1acc2bc86610fb6) (w 0x8ec2ab863f0246 0x321443a417b800e 0x48c33087e70e9e 0x2b442444279800e)) (q (w 0x240c48c867f01ce 0x9945ef909c8583 0x1f9c3a784490582 0x15e433087db13b6) (w 0x2e405a812304fe 0x9e42db817b017e 0x7e46f842c1800e 0xc3e4438839210e))) (q (q (w 0x9944bc8bdf10c9 0x16dc1608653061e 0x2d405c80bf04f2 0x431f86b302f6) (w 0x3efc2bc81230cc2 0x1c11d827f0aae 0x194c4bc885c8003 0x4470901511fa)) (q (w 0x1c091823b0aae 0xdac3b38c6e8003 0x9c17983e91976 0x2a0c6da846b2032) (w 0x1f9c37f874f1582 0x2abc7a087dd1472 0x112433087db04ca 0x9e60738dc282f7)))))) (q (q (q (q (q (w 0x21d2160cbdf129d 0x2fc160830f8b3e 0x231c0bd80b50172 0x39c404f89cd04ca) (w 0x19843f3874f0002 0x2bc11d855904fe 0x344a000c0070246 0x3c7c7b641238a42)) (q (w 0x9fc11d8001000e 0xb0603b895482f7 0x1bf4036806106ad 0x2d42c782cd1062) (w 0x156413f8f6d02f6 0x253a0bdc0010476 0x3934190c9550b3e 0x5ec73882cd1126))) (q (q (w 0x411d827f000e 0x1e36d8a2e8003 0x35420bdc6831261 0x3cac10d869d006e) (w 0xdcc58986650df6 0x3cac01b8cac8477 0x9fe2ab83731626 0xf4606684571521)) (q (w 0x2edc1f4c03708f5 0x24b44fd44d786fe 0x3e8228ac6410d02 0x155c589432b8656) (w 0x17741bc85748aa3 0x145c6b545838c82 0x154480467d8b0e 0x7b419c46b39412)))) (q (q (q (w 0x8de11b820083db 0xce60dd865b1d81 0x1bc62ab8197176d 0x1bf627384ef1081) (w 0x1c4e1ae83591201 0x143422786790955 0x99e13382828957 0xc6c2ca86311c25)) (q (w 0x29344ea838b0bce 0x276c5018489091a 0x99481846798cb6 0xbcc1298b988e53) (w 0x280c4ea860a8ecf 0x1232305c5050fb6 0x123607a82a7008a 0x188431486711ff5))) (q (q (w 0x11ec49a89f48c53 0x1dae27a86411522 0xf8c00c801d06ad 0x121a3c0c37f06f2) (w 0x19e21a8c35106a6 0x2e1486547958a2e 0x11541f183588fd7 0xe8c1ba836d08ae)) (q (w 0xf241e5847d0736 0x30ac0bc835a910b 0xefc31784570b22 0x221423e847b005e) (w 0x19f443348858c9a 0x224622a8780910f 0x1b5c2738a191271 0x24b642a8845107e))))) (q (q (q (q (w 0xc4249acad90039 0x93c6ba431185be 0x37645a480f504ae 0x24e63a7875d1b86) (w 0x30a227c44f0911 0x25e605986e50e0a 0x12224e5c4511dd5 0x11464bc8f2d08a2)) (q (w 0x278e19981a71671 0x21444fac5b7109d 0x282633e886293f7 0x250c07380ff15ca) (w 0x276c501828304c6 0x19843f387db0dfe 0x383c518c2c7053a 0x304c2434a4d858e))) (q (q (w 0x2a2e2db8d409513 0xa0c17e860f19c1 0x1f6c3ae86ff1406 0x1edc330803f0fce) (w 0x26f44d689c111b2 0x27ec17a8a4d1516 0x36406480b50166 0x183c19549fb81aa)) (q (w 0x280c467828305fa 0x1f9c3ed8a310dfe 0x1f5433082f5007e 0x21144c389911316) (w 0x3e3201fc0b3131a 0x3fc83d82fd858e 0x1e92195c01f10a2 0x1e7c3d4818504fe)))) (q (q (q (w 0xd2c0ac8a009463 0x3fc0e182bf0636 0xa2414182631462 0x19843f3875d0dfe) (w 0x3504500c2f50cb6 0x27ec19582f5149a 0x32406c80d5007e 0x19f4417403f816a)) (q (w 0x6ec16382bb01ce 0x16ec41a432b8cb6 0x1f6c4ed8a030656 0x2154428884f0cc2) (w 0x1f6a4fdc47d0c66 0x1ed407388630f2a 0x389c44082bb0cc2 0x196c0dd82c7161a))) (q (q (w 0x1e541da85da8f2b 0x11f422b89fb0c66 0x236a440c4e70c82 0x18cc3ca88810b76) (w 0x190423e845713f6 0x176c4de488189ce 0xed44fd87951102 0x139c23e84570c66)) (q (w 0x1b443148818c82 0xb1c6b48159023a 0x56443149fb8cb6 0x95c12c88129463) (w 0x115c4fd85da949b 0x27ec53283b50c66 0x11f431984571102 0x3e1a440c64109ce))))))) (q (q (q (q (q (w 0x262a532c2c701f6 0x22044c68a8b8b6e 0xcac4964881807e 0x380c22b86330f2a) (w 0x30aa195ca0313b6 0x42041ab47958cb6 0x18bc65681150f2a 0x4523cace0308ae)) (q (w 0x32b43ca892d805e 0x276c50487b48f2b 0x19f44324a099406 0x3fc5048ec912b6) (w 0x282650189db01ce 0x19843ed832b0f2a 0x2204701845709ce 0x3fc728432b807e))) (q (q (w 0xcac45b89570fde 0x1fca195c881007e 0xafc18d813d02b2 0x196c5188a010386) (w 0x1f9c3ae84570c66 0x56443a413d8cc2 0x27ec496813d0f2b 0x139c33087db1412)) (q (w 0x380c22b8633195a 0x642148058827b 0x18c07f81c30b2a 0x255c3f783a306da) (w 0x1154195813d116e 0x196c7018cad0c5e 0x1daa09ec881007e 0x252c58584f51432)))) (q (q (q (w 0xfc440813d0dc2 0x275454486b8807f 0x45e28a6a827b 0x115c49687d68657) (w 0x2a523b5ccad1c06 0x18cc3b58d690b72 0x196c14e832b1c06 0xfc47688f711f2)) (q (w 0x111c28b8c208657 0x32c46dd885d0cc2 0x23e4273832b01ce 0x190401f88fd11da) (w 0x20bc62a885e807f 0x1afc0ac88388657 0x1f6c4ed8a030656 0xcae33087e70dfe))) (q (q (w 0xcac42a8c551231 0xcae33087e70dfe 0x21da3b5c2651c09 0x1dac3cc88090d7e) (w 0x245453486bf85ea 0x2d406a832b138a 0x218a3b5c2d50396 0x1e663e787b5128a)) (q (w 0x4523f9c06d0229 0x1d3c3f9879900c2 0x380c22b86610fce 0x4540368fce8f33) (w 0x1dac70184570f32 0x151a3b5c03f05aa 0x1afc42844438886 0x35419589c5122a))))) (q (q (q (q (w 0x1dac08b832b816a 0x27b46e646bf807e 0x21743b5c51701e6 0x1e6647088f911fa) (w 0x42235fc03f0d7e 0xcac70184570906 0xfbc20e80188fe7 0x276c6e484889103)) (q (w 0x1222496c6610fb6 0x21dc3a68517167e 0x24b44e289150e52 0x15402985951102) (w 0x111c31784550fe6 0xcac7018cad0c4a 0x1afc07384e7007e 0x24e2195c03f0f32))) (q (q (w 0x1bfc17a8db50176 0x111e3a78dc301da 0x36d414080231271 0x370c07686ff04ca) (w 0x18a435346bf8e9e 0x211427a86bf05da 0xc9c37081a5088e 0x190405985791692)) (q (w 0x280c4c8874f1316 0x242433087e70fb6 0xfc19588ed131a 0xcae1c28860807f) (w 0x452223c64d000d 0x2145de805d00a6 0x392c10f80090752 0xd41fd8dff0faa)))) (q (q (w 0xf4423d8e490c56 0x13d40a4814f17ce 0xbb417a884501aa 0x2bfc54643a98c82) (w 0x95c1d48e5f1212 0x19044c58fd3119e 0xfc22388ed1322 0x18a60738886807f)) (w 0xbf235fc5b7128d 0x1f6c4ed8a030c52 0xbf6000896f0cc2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(3,1139547611433017557),(4,8744783632612264747156),(5,51509329287318229683920250671667920900),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(20,990895282651840645),(24,8154397711225463095432),(31,76776124638478873618284631),(39,7674773372954643406984),(45,1153060607928934588),(53,112713431916677),(78,38388006895679902000422967),(79,126455917781044),(87,1491011),(88,117661972979867),(89,67),(96,10182836931262867980295),(111,1031445275242373253),(117,172884213733421723996520405304915253436447),(120,262473513798478917671705632772),(123,11275280487),(145,9408852910117402280048),(148,1013431976714674377),(149,1711436585126035509),(150,1031448024156020871),(155,30225949719762040749342724),(157,14093884491596093382687),(158,63477573991950504935607605853692813374),(161,1121513419298078868),(168,124826092151012864009953303),(173,10470162529),(178,631419242512218195991316447394),(182,1153061707440685271),(183,8523427204579471057065),(184,1026930679424852100),(185,1071983720276615343),(186,127008023060627),(189,77380587606841232384024780),(197,10773348923201055662084),(206,810742502202318980),(207,1026915284316102788),(208,1026919682362613892),(209,1026919682631049348),(216,10847144907794660253702),(224,9187519006128850985095),(226,819750800968704134),(227,1035923583082487942),(228,1035927981732978822),(230,792375319181330021054232731685),(231,8449622212787215507604),(245,222108194734179),(246,311992928758686608703401328670),(250,123153423327328),(253,12618969115633971027999),(255,119989097627488584571437060),(256,102266259734690),(265,15435636777),(271,1067474069576982676),(274,1396146124343336982),(276,10847144917140509089798),(277,1396146124410445839),(279,990909029768831124),(281,128452426897000134244352014),(282,69520023849408354581545094),(283,860289795288826018),(285,42041886295829525999548765163201396904),(286,1107986125795221654),(289,860283745827127432),(298,139104932864183),(307,1387141674538803220),(308,77380587633871626778149073),(310,1396163716931960851),(316,1396198906136027189),(317,837769598330101906),(319,626467483794107376720407855272),(323,544968543817842724),(328,846777897163456660),(333,9076653869361651949718),(335,9408979023553500029150),(343,1945624866401779772),(346,855785096552431766),(350,1720444885033271358),(352,92917927379016),(363,1720444882952626235),(364,1099004218327507077),(365,130870721258093759498174490),(371,100067639189659),(372,15385134050509878386741),(382,628950013038414430735526994007),(385,851279847053607069),(387,1139514621251829917),(391,8121016350),(392,851279297163526299),(394,138551150149788),(396,1121527164602957921),(399,5030347102987121300250046490927157),(400,126457259958344),(405,626466576952114668314256015492),(408,1720444882952609823),(412,69823804974946435258982534),(413,1121523314164293758),(416,17047216310),(417,76775866181383915736252579),(418,1148554810553540792),(419,140754200461495),(420,110510112751632),(422,17114833145),(423,262473514794756239832910438404),(424,188022797295683),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(433,123153423269929),(434,123156577591392),(435,9408852910117267865652),(437,11953940561512800755716),(445,16711868597),(448,1026937276964864197),(449,954875284611965060),(450,1026932878649892996),(451,1026937276696404100),(452,8412670174545501552772),(454,633902076238811734666483818710),(456,4612068869479248314397),(458,3800421137435417001991),(459,12027736546106405347334),(467,122060220784775),(468,626472924034078115239857463349),(470,963883583378350214),(471,1035941177416278150),(472,218259904036963),(473,1035945575865442438),(475,1026943867926872137),(476,38387564200843728721977375),(486,17046683677),(488,139102516387987),(489,15053020595190753755202),(491,923326993851793540),(493,932334193106534532),(495,14610298722576773791788),(496,986377388634980484),(497,119860593524899),(500,990909029164556421),(506,224307217989731),(511,110513268105349),(519,11437990184798850048050),(520,4685720721842011086868),(522,7933005284632488460420),(523,1098999269787607236),(534,8412670171246765449352),(545,68010268698596799529156752),(547,1139547610426384597),(551,1540282755714834454),(552,56826403581734853093909161257746874372),(559,981902380739747986),(561,16913375373),(567,1098995421161300116),(573,120960574849172),(576,1153060607123431581),(582,103374594981762691779411975),(584,16712122549),(586,122608969900183),(589,122060220711062),(592,1013428127551529110),(593,8523395679381877997718),(596,126457259556905),(597,15495837029652341907482),(603,8228238769199542075532),(604,38386863039906499495591956),(605,1040442027995627655),(619,1031448574247477381),(636,15033860148),(640,1720444883154198590),(644,14093884496543895789647),(647,38388006895682650913603639),(650,9445881522747256512685),(654,285874654179276371324398076243527028185122953760915460),(662,139653010940118),(664,130857387475110),(668,17046929534),(677,136347495505961),(680,1040457422299799716),(681,1148554810553540777),(682,1121517267924459668),(690,139646433042473),(692,92367097831454),(696,129757741613220),(699,28320028710927873761728683886380505964400936632326),(702,12618072902607129206866),(705,9335083949870810767524),(707,1720444884831887391),(711,125906229469331),(713,1026937826452086931),(739,959367885767114885),(740,11275280414),(741,1711436586065502237),(742,1035945575865442455),(748,13429734148748914294828),(749,13423149177),(753,5132068673496403010081378001911953),(754,138554371571884),(758,77380661434359820144066734),(761,13503521126143398363182),(765,139654017630414),(766,131407076245678),(767,139654017433774),(768,38388006967742993730805780),(773,113949781466451338357882935),(778,77380440032864450028486710),(819,860291444757594268),(820,1153058410315284661),(822,26296424243129542303277076),(823,17181909176),(828,8377207150223629689048501349703702),(830,14094852773211485233174),(831,110512261218452),(837,1144052860663316666),(843,11401231821130778976294),(849,5132016674573996467982646822371460),(852,1153060608667254972),(854,1148536116574019782),(856,11437990184798850048053),(857,616563963369094323335022846103),(861,77682892848727232232439986),(862,116558702321748),(863,954873080286421076),(866,139648446742625),(871,1153061708313116862),(872,9298185943824139460677),(882,1751936540138848260),(883,1121518367436087446),(884,1769950938648330244),(885,1787965337157812228),(886,4612100396326377136148),(887,1751958533056086060),(888,1040457422299537541),(889,3318039),(890,1842008532686258180),(891,7748447747163028619411),(892,1878069772278399068),(893,1121526064957112516),(894,1139534415614607388),(895,3547445),(896,4612235505416387600413),(897,1769972931565568044),(899,3252501),(900,3318037),(901,140752589652175),(903,123615875086332472095555588),(904,139104663568468),(905,69822218352273219801628804),(906,3318043),(909,3252517),(912,89162190343223924555874370),(914,136905573720233),(915,1144040764491153529),(917,124826092160020613624643610),(918,126035017979635242799349786),(919,1783483730447679532),(920,14352044320389790793794),(921,1819512527466643500),(922,1842030525603495980),(923,14499618272979467206722),(925,572025880273731639),(926,12544348967910376710164),(927,140204713124024),(929,76472970819332340091953300),(930,1013427028039884957),(932,3137847),(933,120960709206197),(935,3547447),(936,8486204891529061244949),(937,14942340130748496445506),(938,126035128804232467466305562),(939,968389382095954055),(942,3547457),(943,262474119257666047147497807878),(944,4612068857384486019092),(945,74659618924862195027583140),(946,1035920280855846952),(947,4685981931720245878804),(949,572023678968455199),(950,1031445275242807497),(951,3318087),(952,1148544913941913775),(954,1026940575633997924),(955,125351842603081),(956,14610298737421724516418),(957,1153060607123661005),(958,1878068121400131634),(959,1945622115810689074),(960,1031444175731146949),(961,114362699792519),(962,1099004218328064164),(963,5132016674573996467982646822371475),(964,1153061707440578761),(965,38388007008281438160666684),(966,1387155418165714973),(967,314474552673922235021151223861),(969,1720444885033271351),(970,917533),(971,136905708183721),(973,9224493560170953719986),(974,80273342496875),(975,756685010740740136),(976,810717758291107892),(977,262474119626695511910847709250),(978,1026900988382969956),(979,208915598762037),(980,900800198816596040),(981,122060220833975),(983,14093884498192760496183),(984,954843394345042004),(985,1134987379439861884),(986,1143994578694602878),(987,80273342496880),(988,314470926228392185669124931588),(989,3383655),(990,4612172453921891459101),(991,3449191),(995,963850593599782998),(996,77078356151936474907336882),(997,15033761832),(998,3481969),(999,819735405523927094),(1000,15237573608719084118071),(1001,1035908187637710950),(1002,1008886589873487968),(1003,810728206269186100),(1004,657604719426961424),(1007,563017031751532604),(1008,118209849516195),(1012,9445872477612233072813),(1013,15302459433),(1014,69521167673649961752740008),(1015,76472860084835697019748486),(1018,562996688168853533),(1020,954878033323925636),(1022,3137845),(1023,138548934582325),(1027,100616656683143),(1031,314474552710761668426156384304),(1032,1026930674324013097),(1036,1108007568822427798),(1037,125357748330537),(1048,9335083926778918805640),(1049,1031441426616492168),(1053,8449559153044570308740),(1054,1026915284316102793),(1062,21104030009139818081447655068085469228),(1067,69823878703367138647023751),(1072,1139534415078768836),(1073,80273342496798),(1081,9408979023552627589310),(1086,136903493329060),(1088,1076480171736342663),(1090,616567892562502540363203944596),(1092,9187514494832574906515),(1093,73752887540551840397852820),(1094,1031424932129874068),(1095,1117012568181407864),(1096,1031441426817859781),(1097,101166412488776),(1098,8117526758669507674244),(1100,631425591586668718407550746814),(1102,11275280491),(1104,1144032512986611838),(1106,1144039660952993913),(1108,954862087519248519),(1109,12618036865013211799574),(1110,887309742778802308),(1111,1116993323036344440),(1112,7859209291242790887558),(1114,66498779337645340180627590),(1116,15385147574503101579341),(1118,1918587497101152796676),(1123,1396163716932059167),(1131,1013429776953188485),(1138,1040455772025577638),(1146,115465033918169381509677135),(1151,101167217647749),(1152,1040455772025577641),(1160,100063678742569),(1165,8449437548707872800916),(1166,82473305383045),(1167,981901280825409620),(1168,115767265224433358701256726),(1169,114362699776169),(1170,4686035992508094652447),(1172,1148541615004549255),(1173,118209849499795),(1175,110513268007062),(1176,77380587633871626778149068),(1177,563016480049553468),(1178,75566055071188231870718099),(1182,1116972980930379896),(1183,1148557009039925461),(1184,139652338819167),(1185,8523224525002509721750),(1193,563016479982395452),(1203,100066833408054),(1212,3099179116718851145732),(1220,4990042282019698116544039742619798),(1227,115460939060763134205345854),(1233,9408663735840825065607),(1239,9445872513899338244253),(1241,9076838540037124972679),(1243,1531274456680013892),(1245,1148518522441482390),(1252,12618036868861838114889),(1253,1540282755446136851),(1254,126456051998774),(1255,14093884498192558907423),(1256,1540282755446382614),(1257,779213455781740692),(1258,1720444882952806462),(1259,139653278580777),(1260,108313439240333),(1261,3383639),(1262,3383607),(1263,3416445),(1264,16711999669),(1265,11437553313092724973609),(1266,14093884496544566927422),(1267,1153061708313116883),(1268,1148544913002610895),(1269,8117549263472565567628),(1271,12655038443398636167190),(1272,1540282755446104086),(1273,569512870118211819394541477929),(1274,85770027737116),(1275,1396149973036736534),(1276,11437373172956055117855),(1278,1531274456680013844),(1279,1148539965200285846),(1281,3383679),(1282,3137917),(1283,38388006882168002063015965),(1285,9335174021313602404500),(1286,74957828426544600647655474),(1287,9297731038477850157111),(1288,959382182841196677),(1289,136905707921577),(1290,134702322122872),(1291,3137913),(1293,120960574963893),(1294,139104932864169),(1295,1148554809681158351),(1296,1711436586065731629),(1297,3121473),(1298,12950091770787864870978),(1299,9408979025203170083004),(1300,279805582297442758076450619465),(1301,1544781406935744532),(1302,140754468937959),(1303,140754200477909),(1304,80273342496797),(1305,3121461),(1306,999917328266281095),(1307,2548021),(1308,3416405),(1309,1040449725181534344),(1310,15302459513),(1311,9076838540038265970854),(1312,3514721),(1313,169878707732528),(1314,8264965586775809491040),(1315,1040449725517078678),(1316,1139547611433017528),(1317,3449173),(1318,92368641335345),(1319,9187446933140509212807),(1320,9003024534998502449353),(1321,101712879058984),(1322,1121499673456427156),(1323,9408663730893022838934),(1324,9408852908469007302810),(1325,1720444884831944759),(1326,140754199945385),(1327,3137857),(1328,9408979022453115945148),(1329,1035953273654157408),(1330,127005875314835),(1331,2629943),(1332,833251701023899676),(1333,81919253839900),(1334,1112492474403037332),(1335,1387138925356941332),(1336,136905640345652),(1337,1134989028035821620),(1338,1143996227424780340),(1339,262470492037476332793191841836),(1340,1153058410180829368),(1341,9002857885867424587923),(1342,9002970478057333629075),(1343,1121523313090568342),(1344,4686035998005652791334),(1345,544965795038658580),(1346,215421516141055859897210675204),(1347,9408695262688423854230),(1349,123153423269961),(1350,4685743240939995267094),(1351,9076901567341157204118),(1353,1031445275242733749),(1354,101708449873960),(1355,833251696594714652),(1356,112713432350856),(1357,105015844151461),(1358,3416373),(1359,101712006660136),(1360,8523301094991194112132),(1361,12214607926),(1362,1400666216913584157),(1363,9335083938325132976273),(1365,959379434061930643),(1366,8523395679379461947524),(1367,227056332455986),(1368,1148522920622260386),(1369,3514709),(1370,767606847874518221259964399634),(1371,139647641436191),(1372,110513268007075),(1373,3449209),(1375,75264155684704446714396840),(1376,544983389372448788),(1377,51177306242105847302383458256748167174),(1378,950360688727212182),(1379,9335052421375286984858),(1380,38387195184879868917915677),(1382,122060220211335),(1383,572015982051573810),(1385,77075810226508334890238102),(1386,98966515908625),(1387,136905708314808),(1388,9224371956933029240979),(1389,115465033918152339079282710),(1390,123151745278007),(1391,83021986971678),(1392,7932928714643804045462),(1393,77380661434359819607163062),(1394,1143997327339405366),(1395,1040445326731427912),(1396,37783433282875301464260644),(1397,959379434061930644),(1398,1720444885033402430),(1399,117658213949526),(1400,562996686222671901),(1401,110510986133649),(1402,60148745390680774917136406),(1403,122407650373614628820762655),(1404,1098996520874180756),(1405,14362091606),(1406,38388006873147058443141158),(1408,136901613240372),(1409,1121512867863625782),(1410,1720497661725851703),(1411,1396185707164614694),(1412,126459139653753),(1413,15033663584),(1414,101166412439685),(1415,76171514145718916993065096),(1416,1108007568822427783),(1417,1031448573777617060),(1418,2271904730338006202848682145497134),(1419,3449175),(1420,38388006850642805812437047),(1421,9445881522749001547998),(1422,38387896201690914952200230),(1423,1121496924677243028),(1424,9298258017367942070468),(1425,9298226478423836270728),(1426,1139514621721690274),(1427,1878069772278267964),(1428,9298190461723391656069),(1429,1387141674270367780),(1430,13422764073),(1431,125354795540508),(1432,12618144956902162448454),(1433,9335151505515361181897),(1434,1139536614974398628),(1435,76473634987712128721838227),(1436,1396149973036736550),(1437,851279296895164548),(1438,41543324348218522390642658449754120375),(1439,3514711),(1440,15435874401),(1441,208924121587804),(1442,4686035998007800537158),(1443,1711437685778645084),(1444,1396185707164639270),(1445,12544348973408069525524),(1446,76473634987712128990462130),(1447,11363464594523139973161),(1448,1396146124611698719),(1449,140754200477925),(1450,1387177408264028180),(1451,1540282755446382662),(1452,936835043887792261),(1453,1148555905367113890),(1454,990895282651799685),(1455,140754200477877),(1456,4686036006802551136309),(1457,14020088513050473963612),(1458,12544240884268099321929),(1459,1040455223679312073),(1460,1026930674592751688),(1461,8120999966),(1462,9076897086833086128283),(1463,14093884496544566927454),(1464,11437553330685045162015),(1465,139650191056927),(1466,9002857885867559002276),(1467,1040433780048076967),(1468,12544348966810663755796),(1469,17047216301),(1470,15436906617),(1472,4686035991410394767380),(1473,8412544060557433536612),(1475,15385147558010427047996),(1476,9482747975546707083364),(1477,1157565308677881968),(1478,1157562001888608368),(1479,1153060608063275196),(1480,105015575691437),(1481,9003042556543501705380),(1482,9002839869819446468756),(1483,136903627808952),(1484,4685743240939995267092),(1486,77077544224957611994587298),(1488,1139534415213011140),(1489,12544222866021097775172),(1491,1531332181376016466),(1492,117656267702335),(1493,1396163716931960863),(1494,1117019159479066665),(1495,12618144956902162473030),(1496,109959686193215),(1497,17046683745),(1498,100064081469494),(1499,1031448573777313925),(1500,1540278906014556182),(1501,1711436586065690677),(1502,1121523316177813670),(1503,1878069769794920477),(1505,9150292208173934755960),(1506,12080021533),(1507,16711983287),(1508,4686035992509906731039),(1509,9076838540037728813191),(1510,6494042135699504857224),(1511,16912449633),(1512,1135011022027194523),(1513,11275083816),(1514,13422567496),(1515,917601),(1516,136905708183736),(1517,110513268007060),(1518,136902687924372),(1521,1540298698834763846),(1522,900819988616355894),(1523,139102516822173),(1524,9076811512392852299974),(1525,572004987136565279),(1526,1108009218089869510),(1527,118210789040275),(1528,14227873876),(1529,9003042556543233081477),(1530,9076694401758298259591),(1531,139654017376430),(1532,8117414164280978415764),(1533,314470321470415540720478142508),(1534,208924121587765),(1535,1153045214564933789),(1536,5111783788012525185950839473799364),(1537,12349399175),(1538,1098979476296319109),(1539,14093884498192089145375),(1540,959367338091946117),(1541,1153045214363574429),(1542,609136019573626447386241278120),(1543,110513267908741),(1544,14020088513050473963580),(1546,1144052858179518559),(1547,1396198901773951026),(1548,12349259909),(1549,136904701681848),(1550,1139511872942538909),(1551,8523251547150365376687),(1553,1724930340168572950),(1555,126457259958313),(1556,4686035992510107934751),(1557,1108012517093875847),(1558,117112082825397),(1559,1022420481855627428),(1560,9408879935013365555335),(1561,1022418282630906004),(1562,118211795779765),(1563,77380587633871626778190044),(1564,1013430327111630998),(1565,1148541614467629206),(1566,1040457422433992870),(1567,15301812265),(1568,8523224525002509566087),(1569,100063075033111),(1570,628947897897719350262158770324),(1571,14020088513048594579485),(1572,8449437547608159715461),(1573,9076874545743393079471),(1574,8523251547150365401238),(1575,1040445876621869191),(1576,1148541614467727510),(1577,117659959222405),(1579,828762947891413055),(1580,9664077865),(1581,4686035992510107738141),(1582,77075810226509984157679766),(1583,8117414159882394960005),(1585,4686035992509906411542),(1586,1711437685778513980),(1587,792725353370058887),(1588,1031441426146295955),(1589,15436873830),(1590,1108016365720871110),(1591,1819512527802261548),(1592,9002970490149545255045),(1593,1720444885033213983),(1594,1135033560404377661),(1595,1135017067729715261),(1596,1135007169977704471),(1597,14093884498192089202719),(1598,140754200223957),(1599,136905574113464),(1600,1396163716932083743),(1601,11437801042410593493023),(1603,7416415365433624952964),(1604,7859141737249454235781),(1606,125356406153268),(1607,139653278580857),(1608,125356540370998),(1609,1144039663100477561),(1610,125357748330526),(1611,125357748330609),(1612,1026930678418055222),(1613,138553766936697),(1614,125358553636948),(1616,98966516506685),(1617,7859263343234412232836),(1619,109963377180735),(1620,1026930678283837492),(1621,3210003715043230998548),(1622,1139534415078654100),(1623,1139547610023649464),(1624,824257697989820468),(1625,8191322743814277611670),(1626,1720444882952609847),(1627,9002857885867424759941),(1628,130307430383781),(1629,1396163717401862163),(1630,136354743590953),(1631,130307430523052),(1632,136347965653055),(1634,114362699792553),(1635,7674777890300112208007),(1636,1013430876867518665),(1637,1139527817807437981),(1638,1148536116574019785),(1639,1139527817807634633),(1640,14094708658021262041135),(1641,1711437685778513973),(1642,9371959419221405409406),(1643,208924121587772),(1644,14020097521898996146236),(1645,940910600596194861120471334972),(1646,208915598762076),(1647,9408965508355497582782),(1648,14094753694022032130095),(1649,138554371571901),(1650,1040453574143418569),(1651,210015244607582),(1652,210015244501051),(1653,1071983720276877513),(1654,108312969494662),(1655,37783433377473434231472176),(1656,1013429776952729733),(1657,1720444884026376251),(1658,65894390187793823386845316),(1659,2271899778577775274351287710793772),(1660,981902380337037398),(1661,1445725307562344510),(1662,1531274456948449348),(1663,125906363785349),(1665,1040449725382860936),(1666,73752887671172173986431108),(1667,34714098371530974360876913147404806476809793323014),(1668,140754200355045),(1669,604183655986723406334272274580),(1670,119688268305299409180672066),(1671,99517145071749),(1673,119860593524848),(1674,1121532109115932726),(1675,9187577528182847094838),(1676,8265069197059324772488),(1677,932355637073027208),(1678,8412670171246765342852),(1679,74357461319984127709347974),(1680,8265145758252990070920),(1681,114362699792517),(1682,8412670175095459225798),(1683,77380661420849021262217422),(1684,7674750867053080666247),(1685,1144052860663341242),(1686,999917328266616967),(1687,8301958157414907936913),(1688,1720444885033402462),(1689,8117490733720443977873),(1690,139654017458350),(1692,1396146124410314774),(1693,277331515718200808123054522372),(1694,462802630415447561746729438637236268081213),(1695,1396172513025081391),(1696,16643981341),(1697,1711498158918041660),(1698,140202431144134),(1699,3407993),(1700,2793593),(1701,8449545644995674964101),(1702,75264709141078651300274302),(1703,1148554810150936802),(1705,1116979029250982008),(1706,1153045214564835529),(1708,314473646016437487651898409001),(1709,14130768977492731273276),(1710,110513267835025),(1711,110513066680477),(1712,609136020865038158979241525385),(1713,136902687924374),(1714,1148554809546907832),(1715,6198808617041080418325),(1718,9335047913923944972316),(1719,1108007568553951415),(1720,15302197369),(1721,1724948484660625468),(1722,252559716987521837668862312452),(1723,101165607035013),(1724,968375087236456583),(1725,7342560826347343609896),(1726,7785431311700773118084),(1727,1035953270835585078),(1728,14093884491596093440062),(1729,118209849131143),(1730,12349243527),(1731,604183654732200676539210301572),(1733,1153058410180960440),(1735,756691059061342248),(1736,2150098843603384418180325745795078),(1737,31133566520768538924982345),(1738,1099008066954502308),(1739,1121526065091354820),(1740,1108003720128938134),(1741,1031448572972146821),(1742,131407076384942),(1743,609136019573626447386241253544),(1744,1121527164602982497),(1745,9003042553245503996105),(1746,572025880273862718),(1747,1121523315238166697),(1749,9335047906772287815708),(1751,544969643463712790),(1752,75566940623003906559590578),(1753,103915929854108),(1754,1387141674270367764),(1755,1098999269652856979),(1756,75264155698215245596508328),(1757,1098999269653364869),(1758,1121517267790217349),(1759,1121517267924459677),(1760,1720444884832075831),(1761,1396185707164639254),(1762,544986138151632964),(1763,73751743860435318383739014),(1765,117111478722729),(1766,3375225),(1767,4685909891720541560854),(1768,990909029500035205),(1770,139654017433777),(1771,959367887847833764),(1772,1441221703773904944),(1773,544965795038617622),(1774,9445872506202152755387),(1775,1099005318040944804),(1776,544983389372465174),(1777,1148544913740783817),(1778,968375087236563079),(1779,1387177408666705956),(1780,14093884489946423287870),(1781,77682892871240829436764310),(1782,66498963782544987180384389),(1783,12349243415),(1785,1387155418031472669),(1786,1040449725517054102),(1787,1067452079008948356),(1789,1031441426750709908),(1790,1040449724913057928),(1791,9335178530960543547549),(1792,75264155684703896891342982),(1793,1139534415078768788),(1795,136905708437673),(1796,9187577530382676279429),(1797,1153045214564835473),(1798,1108003719927685270),(1800,4949494796088970878297956299374724),(1802,139104933036257),(1803,140754200461543),(1804,17181909161),(1805,936859236700815493),(1806,1139534415481462938),(1807,129757741613093),(1808,1108007568553951367),(1809,122608030015634),(1812,139102651064477),(1813,1121518367436087431),(1814,125908377215123),(1815,968386633316499591),(1816,136905774579814),(1817,76775866384068991396659335),(1818,110513267851399),(1819,1108003719927357575),(1820,9187519004481194483847),(1821,604183958513321708272353575044),(1822,9408915964909225197750),(1823,1153058409308299399),(1824,140754200461523),(1825,38387195238940657974698025),(1826,1040445877025054856),(1827,7933032307332180639879),(1829,1008926177124515936),(1831,110513268121735),(1833,126457259794504),(1834,9187509996730573037737),(1835,1031445275377049801),(1836,136905573728439),(1837,1148548762367180998),(1838,16712106167),(1839,16711852215),(1840,4686022490505305563183),(1841,73753182891143742128226472),(1842,140754199961769),(1843,1040457421293019305),(1844,1179745),(1845,122060220588179),(1846,15385147560759206117436),(1847,1013429776953188487),(1848,15436030025),(1849,633901773896676362166604251298),(1850,68915560930597689567289510),(1851,122060220711095),(1852,15385147558008279416877),(1853,138551150149807),(1854,13909236889828251287559),(1856,562997787881807901),(1859,28412966877252667945951263),(1860,74357461157846844609806505),(1861,122060220301447),(1862,1139536614974202029),(1863,16711606453),(1864,1108003719927611575),(1865,1148541614467629239),(1866,38388006882169101574660118),(1867,1540353673946349590),(1868,1040457422434017446),(1869,17181909173),(1870,1139534415213011125),(1871,1031427681043259561),(1872,139104932864184),(1873,9002961468658854166676),(1874,4990064567660894311008860789604486),(1875,1031442526463664276),(1876,1031441426817818788),(1877,127004733988935),(1878,140754200223925),(1879,1040455773166313607),(1881,9003042556543770403012),(1882,136905573982392),(1883,9298190447976543060101),(1884,1400689311288770615),(1885,73752924623208216073109653),(1886,14093884498193632993367),(1887,130307229204685),(1889,9076838540037326184583),(1890,136904701550776),(1891,262470492295739760873408970758),(1892,120960574890117),(1893,9298280535363058737300),(1895,963883583378350217),(1896,117110606332085),(1897,1108016365720846471),(1898,309519165997544756919495245870),(1899,9076766459352336187558),(1900,12349235336),(1901,11437445230550093045801),(1902,14093884498193834369086),(1904,136904567349432),(1905,93702598165064096694992915),(1906,117110337503365),(1907,103370574050975667601465426),(1908,465557787601701690339607770583649765965828),(1910,118209849516168),(1911,462799306899207946952516221462738133770261),(1912,175934544527408),(1913,9076901570639759335590),(1914,7342533810797765787782),(1915,98967322140813),(1916,114362699792529),(1918,2535563670948496279326199804018734),(1919,1711436585126027349),(1920,1112492474403037348),(1921,12349145109),(1922,11363649245956354228265),(1923,1711437685778645052),(1924,38388006967746290856157237),(1925,1441185969176182829),(1926,38388006967746290587762736),(1927,12544240880419607224340),(1928,1107989974287311011),(1929,277331515939669825596911108140),(1930,1013431976714641553),(1931,17613609726801645310645872814238875652),(1932,1711436585125765173),(1933,14093884498193834369118),(1934,1441220607819104301),(1935,887275652884635668),(1936,262474118076930293647676858374),(1937,4686036011203685048382),(1938,15385147574503235821645),(1939,15237560097920202006581),(1941,76473007717332334281031812),(1944,14093884491596093440031),(1946,123155772080159),(1947,1148557008301703388),(1948,1135026966690889852),(1949,9298172442926567202940),(1950,1035947774888738918),(1951,9445881518900173889758),(1952,13909236889828251312135),(1954,981897982156111924),(1955,981897982156013608),(1956,5192928284427612446227116366004372),(1957,59243416400319521383055493),(1958,114859316620739711664037924),(1959,435612606965043339685143058709363996901382),(1960,1819512527668027438),(1961,756690507694317608),(1962,100066027905078),(1963,1098979476296196244),(1964,11275567144),(1965,15302099044),(1966,11438125309280345579573),(1967,1139511872942481555),(1969,12617964804669790674951),(1970,101166412365969),(1973,110513066680468),(1974,1040457421158785193),(1975,92369446043679),(1977,98965710602271),(1978,810695765373911063),(1979,1008892638194090080),(1981,25691666153878105062809606),(1982,101165607075987),(1983,68010121075103512023670824),(1984,981897982155915292),(1986,1387164214124494893),(1988,138548129792031),(1989,1139527816062607517),(1991,139104932913377),(1993,8523251547150365376681),(1994,619027450555899340452879679642),(1995,139104932913333),(1996,756674562762661928),(1997,14094069146878873362472),(1999,604169449632427742867517317268),(2000,14093884496544566591535),(2001,8523224517304988532871),(2004,1026943867926929504),(2006,92369446510632),(2007,76775866384068989785850022),(2009,76170776127303093832450181),(2010,42372976196676532995588376372647837832),(2011,9187491959238963527804),(2012,702641815212294241),(2013,136354475507832),(2014,140204444491960),(2015,1139536614974136489),(2016,9150598491985956544632),(2017,9150598490336890331256),(2018,16643981409),(2019,16644833400),(2020,16644276344),(2021,136349911810145),(2024,136349911810079),(2025,136905574113449),(2026,136901614280758),(2027,12618469214426065682454),(2028,16912711804),(2029,15034024008),(2030,9372067478670937342078),(2031,1135000024628928636),(2032,126453501706337),(2033,138554371514557),(2034,76171329678278180971315364),(2035,9298258017367941808292),(2036,15301640289),(2037,15302656100),(2038,6789217066326187851933),(2039,123157517402166),(2044,1108012517094113391),(2046,10469900385),(2047,15237582629114559127614),(2050,139104932913321),(2051,4686036006254137745463),(2052,1720444885033271343),(2053,8412287309745652146231),(2055,623995532724454860717716644004),(2056,123156576927773),(2057,1013431426018943123),(2059,60755311648188494861353012),(2062,140204444647649),(2063,623995532724454866765500448900),(2064,9408979015306290381007),(2065,9408956494009484279928),(2066,815249950523097250),(2067,9187577528179961495648),(2068,9335065932723052249140),(2069,837766848812695697),(2071,8486466154740724072582),(2073,114852565098909483380678705),(2074,136349106503711),(2075,77077839584549018143350918),(2076,1062975419631083653),(2077,74961702832839809687953528),(2078,71946493676245762537683182017566621702),(2081,136904701681833),(2082,588028202835370778104799794103038349844486),(2084,135805055565988),(2085,1112515015532159109),(2086,9076870067985174896847),(2087,609126650177158998776142250116),(2088,16913268860),(2089,3468379745757912539167),(2091,2576145827664243249198766473297964),(2092,7674777890300112265352),(2093,2535563671855448907461402672087084),(2095,9335174024054931456054),(2096,1278049),(2101,15033876534),(2102,8301976196004551507984),(2104,4685864854622742945823),(2105,136354743648329),(2107,9076838540037124710535),(2109,92369446707228),(2110,139646433435689),(2111,139649252049017),(2112,11275624569),(2113,1026943868463882336),(2114,125359358943328),(2116,98967321780276),(2117,126455112474726),(2118,9003051565391755419781),(2120,1040457420286337199),(2121,9372054001961546399910),(2122,1139547061609234532),(2123,981897982156275784),(2127,73753182891143742732271784),(2128,810742502202318983),(2129,73753182891143742128267432),(2130,9335151509363181977757),(2134,1144039658133987369),(2138,7674620246167789863048),(2139,1144039658134315049),(2141,126459138932777),(2142,1035953266204901417),(2143,9371851314135160569910),(2145,1144040757645942825),(2146,139653412798505),(2147,1026906484531077148),(2148,17047486590),(2150,756658070088245288),(2151,1026943867926872105),(2152,125359358738473),(2153,1835120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752736 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ac17e85b91195 0xbf601f800112d2 0xbf4482876b10cd 0x401f896b12de) (w 0x18a631f8d9485fb 0x16c37e870b123d 0x3c1202dc2ed05ea 0x95c02d86fd9486)) (q (w 0x9941938961071a 0x2c0c68488cb12d2 0x193452486db1fa6 0x25bc4af82fd0c6e) (w 0x4241803f11d2 0xbf61328f0480b7 0x137c1c6c45508f1 0x3243db47298c82))) (q (q (w 0x27744ed81fa8ed7 0x23e42408fca83f7 0x1e6622a86348903 0x2e423f9c2f51071) (w 0x194468a488783de 0x1f9c3a7840e925b 0x1f9c3a786b0881f 0x19046dd832a9273)) (q (w 0xd6c430432b89ce 0x286c5f38310928b 0x139c530845514b2 0x39c419043118c82) (w 0x27b620e858a8643 0xcaa4fdc64b1321 0x1904134877b0c56 0x3904505432b89ce)))) (q (q (q (w 0xf8c1ad4a018c82 0x84e10984a89413 0x84c46c87651191 0x286629390209417) (w 0x1cca521ce970d99 0x248456d4a61865e 0x248619a80f313de 0x15a2544c9cb12f1)) (q (w 0xd942b4cbd702c2 0xd444e5870e9523 0x1c3e06a847a86a3 0x10ee21d84351e8d) (w 0x248a3b5c0d90ed5 0x3b40ff492386e6 0x2aa618e870283ff 0x2cca55ec4351c89))) (q (q (w 0x1dbc3914acb8c5e 0xdcc55083c68e47 0x1dbe37880771c5a 0x21b2550c5b712b5) (w 0x16dc4814ad18b32 0xfbc2b64adb9226 0x11062208aff87e6 0x1dba581c5b710c9)) (q (w 0x19825bfc55102ee 0x2b2c6674b858c16 0xf1c20c83b30032 0x190403b89230e52) (w 0x167c4274acb86e6 0x2a844e04b919092 0x27d64fa883e9543 0x2e6e5be8acb0641))))) (q (q (q (q (w 0x2dae0b08b6b1fd1 0x2dfc581cb0310e9 0x15a45cd816116d6 0x16944ad45698906) (w 0x18344e44b6b9356 0x280c4ed85870a2e 0x139c195854e8b0f 0xf2c02683c28657)) (q (w 0x160c59d86aa9393 0xf141ce80190bba 0x2a4c3eb80631cde 0xdcc39486411d92) (w 0x1db422b862f0c56 0x3dc845458389ce 0x2a4e0ac886e8e53 0x15a43584b3b9092))) (q (q (w 0xc443c08cac8d63 0x177c27386d70e16 0xf8c4a24b9f927e 0x32406c80190f02) (w 0x1b5c5cf870b0622 0x24fc2ef85dd09ce 0x120c5cd87288623 0x48e29381228bbf)) (q (w 0x30da49fc5692109 0x190401f86810dae 0x24fc2ef84e70ad2 0x18bc3128ec2928b) (w 0x1aac65c82989737 0x1fbc1668f56973f 0x36c3208e031736 0x24fc4a28a3d1ae2)))) (q (q (q (w 0x24e433047ef8bbe 0x24fe34f909e9273 0x233a4a2c09b12f1 0x15a44a585690b7a) (w 0x24241638b9c9737 0x19843f3874f0d62 0x15a444f88ed007e 0x177c3f785571f7e)) (q (w 0x20c403087d48d63 0x1bc435882cd0b1e 0x177c3f785691736 0x15a4188803e8d63) (w 0xc4635887ef0bbe 0xd6c3c081bd1795 0x32b4312845708aa 0x3d5c37885571c06))) (q (q (w 0xc4432082cd01b6 0x177c3f786b10bb6 0x2dfc13f8a908623 0x9fe18887ef0bbe) (w 0x177c5bf85831521 0x9fc13e83110fde 0x9fc4c68fc504ff 0x15a666089c48623)) (q (w 0xc442c1c64d145d 0x3b1450545df9416 0xea437e46b18622 0x23b44848265064e) (w 0x282c35882d10596 0x95c36a89911306 0xc442ef88cf1316 0x237c19388c28623)))))) (q (q (q (q (q (w 0x37fc1fc8b9e8753 0x332c23d862b0c66 0x190427a80e1061a 0xc443f58bd28bbf) (w 0xc442238a0a8623 0x1ac61958310888f 0x3f223f7c5171241 0x9fc22380db0e86)) (q (w 0x1ac436b803f0622 0xfe50583110a6a 0x62438182ef0501 0x3e140d88d750e3e) (w 0x2ce465d82a501ea 0x626132874f0dfe 0x3fb412d8bcd03b5 0x1cc008807b0326))) (q (q (w 0x40c52341b1859a 0xc46292849884b7 0x16ac4a8816f1329 0x5be4d6889d0b6e) (w 0x111e4c3816110e1 0xb246f58a8f0c29 0x16bc4ca46158376 0x23541658c1b135a)) (q (w 0x26e4487865d0c2a 0x18564bb890f0206 0x268430a816f1361 0x37320b7c90f12ee) (w 0x32cc0d285850f76 0x170c2e0838b0926 0x277c5dd44938a4a 0x132c3ef45c38fba)))) (q (q (q (w 0x1ac65dd88f28c2b 0x12623a1c9df0f4d 0x169c4d847bb88a6 0x20c648782cb153e) (w 0x3a4c4d8849318a1 0x20c422381031f7a 0x25dc48789b902de 0x1ad4196887082df)) (q (w 0x171433087db1406 0x13f435c44478b82 0x124e15a8cb30636 0x1e72418c6371cb9) (w 0x18cc13b8e371832 0xb2c081865d0572 0x277c24886b08573 0x17142df86b91002))) (q (q (w 0xae418d865d0b82 0x397215cc831136a 0xae427e849d0c3a 0x200215cc1030cba) (w 0x9bc47984930e86 0x20c44da82b90576 0x40c32e85c10596 0x124e22d8d608573)) (q (w 0x243c15c84471361 0x111e30e84988573 0x5be4bb82b902dd 0xb4415ccbc5106d) (w 0x1d0e0d38f168d63 0x1a4c09c872b0546 0x277c3ac89dd0166 0x2dc14081830302))))) (q (q (q (q (w 0x1d6c54e82650506 0x2ce23cec2570696 0x2dc3ce86770e86 0xa0c3ac89dd0166) (w 0x99414081830302 0x95c1a5875b153a 0x1e762e78bba8303 0x155c42a856f0ce6)) (q (w 0x211442388490db2 0xa0466b817f0302 0x2a7413286fd0cc6 0x277476d875b13be) (w 0x1ffc12b834b0eb2 0x214a0c0c6b110f2 0x1464683483182b2 0x370c3c980ef01d2))) (q (q (w 0x25e2074c2650ce6 0x1bac3bc8d0d098e 0x1b6442a44c78166 0x335c0748159108a) (w 0x2a744ef81811062 0x1d643ad89dd1406 0x1ffc05982570696 0xb6c2bb40e98d62)) (q (w 0x4cc0d4874f0dfe 0x4fc6328afd0ff6 0x4ce3398265016e 0xfb409a872b14ed) (w 0x31945dd84a70826 0x280c3fd87930d6a 0x1ce437f824b04a2 0x19cc09982831732)))) (q (q (q (w 0x99436c89ad1382 0x3a442789bf1316 0x3a635887ff0166 0x280c3fd90330d69) (w 0xa0c5cc87390dfe 0x3192099c67304ca 0x1046ba4135827e 0x280c6e18b491f42)) (q (w 0x4d43fd87f10e9e 0x3c2409980b70176 0x1b6446f88d90ce6 0x3a446e8835119e) (w 0x1ac43ff82d30166 0xc9480e886a81d3 0xc9443d866301d2 0x217a074c0e9064e))) (q (q (w 0x3a441c813582b2 0x56442740e98596 0x4184074418190ea 0x15de08182be85b7) (w 0x2582331c3eb0bb1 0x258c5e3872b8b36 0x1843d8894714ca 0x336a476c06d00ee)) (q (w 0x23ce3468c73140a 0x16342c580570389 0x185c3118b209243 0x2a3e26d854892f3) (w 0x1f6a548c15910cd 0x5644204a9f8b0e 0x23a400088ea9737 0x2e7e30b8ef2973b))))))) (q (q (q (q (q (q (w 0x2e9613f80010f61 0x398a5e0c3990931 0x2f025e2c56f0432 0x348c1ad4bc18a46) (w 0xe645e08d2d1cd6 0x2f2e291865d0866 0x3a425efc5231aa9 0x448f4be18cba)) (q (w 0x195414f4c1399f2 0x106400c83ae853f 0xf8c1ab8ba09843 0x33c448f8019003a) (w 0x148c70543e3887a 0x309628f8a8e9743 0xc42223c617088d 0x12cc29743118caa))) (q (q (w 0x396a259c49b093e 0xd5a297c5f5074a 0x121a61bc107020a 0x21ca62acd311d56) (w 0x1b82439c6550a4a 0x1aa635486ab0d02 0x2192630c64d18d9 0x11e21a4c11d0692)) (q (w 0x2d3a636c78109ca 0x2a242284b4f85fe 0xf4e26183d288a3 0x130e1ac835b0931) (w 0x3216193867319dd 0x35c2645c16110c5 0x241264fc5db06de 0x257a652c9070002)))) (q (q (q (w 0x330612a8cb982c2 0xbb417d8a6b0529 0x2fc44af4cc384fa 0x3306660896c9997) (w 0x16bc3618e891195 0x19bc30d861f1a9e 0x194460d89610cd6 0x33be165896f12d2)) (q (w 0x23cc4658da712b9 0x219c4b082f70b5e 0x257c12a896d1836 0x3a3c47482cb17e2) (w 0x71a677c96919de 0x23b408d4cf19806 0x19d476a48ed8596 0x359465c4d018cee))) (q (q (w 0x232c16585af12c2 0x257265cc96911da 0x225c27e85171312 0x262617b834a912f) (w 0x20243ae8257065a 0x232c74788e91e36 0x25bc44b896312d2 0xb2c67788ed1972)) (q (w 0x225e4338cc10ca2 0x2b5c4798fbd12dd 0x95c78648ed85ee 0x954476896c91e7) (w 0x25744338bf112be 0x23a44b488970206 0x225e32882cb1d1e 0x5fc307879d0ae1))))) (q (q (q (q (w 0x1e7617b82890506 0x784403806d0e25 0x1c4e53282c70376 0x23b6000827f12bd) (w 0x40ba143c2f7050d 0xb1c1b9876f1c9e 0x5f42c8476f80ee 0x19641cf8a6582f2)) (q (w 0x9fc5ce4cb99136 0x5c423d4cc191d6 0x11542748c5313d6 0x20da0b8c0ad08a6) (w 0x37dc37d4c5382b2 0x1792677c6390ae6 0x168c4594d1186de 0x1e7c55f87d31a2b))) (q (q (w 0x6c0be82d30596 0x8d2696c0170022 0x16bc43f8077147e 0x1f8477087a51166) (w 0x5f40bc81771a5a 0x193c00b80110036 0x8d403982608fc3 0x5dc00b81f103ba)) (q (w 0x228a130c1f702f2 0x1edc32785ad15ae 0x34b600d80170022 0x1ea242cc32510b1) (w 0x5c00887e11a5a 0x18e47f34d2d8036 0x7c434685af1146 0x7c6459817d02ee)))) (q (q (q (w 0x1f843d485bb1165 0x5c69682d30f3e 0x35d23f0c01b0022 0x228e020809b0046) (w 0x1f3c32882cb0685 0x7dc00b80110036 0xb4c13041fd83fa 0x7f414e857904c3)) (q (w 0x1e7a0fec8b70d5e 0x4400b81fd0b46 0x17b20fec8b30036 0x21fa1a1c64b0daa) (w 0x15e414e8d1504c2 0x16bc3cf4261916e 0x6c5e38e190f4a 0x227a2f6c0170022))) (q (q (w 0x218c2f686d902c2 0x7f43da82610f9e 0x6c0088017116e 0xb4c55c41fd9166) (w 0x5f40bc80171c02 0x385c36a909284c3 0x19340fb817d02f2 0x1e7c0f888bb0c6e)) (q (w 0x1f840fe88a704c2 0x5c008801b116e 0x1ea42db88b283e3 0x7de00d80170022) (w 0x146a0fec8590f9d 0x149414f4261944a 0x146e21e8546853f 0x1f5a2f6c32d10c5)))))) (q (q (q (q (q (w 0x77c16682491312 0x6c84080771126 0x5e40bb80170022 0xed433087e70eba) (w 0x224c16381fc8fc3 0x4400d87e12102 0x7f60fb83b5002e 0x7f445d8ba51971)) (q (w 0x229c00b80110036 0x95c64241f783ee 0x7dc2cf87b683fb 0x7c400b80110036) (w 0x218c0ae87d8802f 0x7de1c58ef883e3 0x2a094c4ed0251 0x2e13280b9017e))) (q (q (w 0x1f8608b867f05a9 0x34c2226c44d08d5 0x5dc3c24859942e 0xcbc679417d82fa) (w 0x224e274847a8f0b 0x2ef42c6901d17ed 0x153a453c64d0c72 0x193c24c48b3887a)) (q (w 0x24f42db87a8916f 0xd6c1ac88b71e2a 0xf0a50bc4ef002e 0x28962db9097087e) (w 0x125c5128e15111d 0xf5c1ed835907c2 0x1f4a24bc01706ae 0x193c32c893d0b3e)))) (q (q (q (w 0x285c24b849f1573 0x5640ae8f810fb2 0xf6c1ac83e110c6 0x125e00b835b07ae) (w 0x1ed250bc5250985 0x196432a87d31e46 0xd6445b893d0932 0x125c3d9801706b6)) (q (w 0x2894248888e916f 0x20243a78dc30fae 0x39c08187cf0f26 0x5743ec8ab9093e) (w 0x13f429287b510c6 0xf8424b87b3116e 0xf5c1ed835906ae 0x392a24bc01706b6))) (q (q (w 0xf6c1f084971916 0x1ed224bc01707ae 0x197432a87cf064e 0x125c2f687b48fb3) (w 0x22de26286928bdb 0x17b46458a171c95 0xf6c1f084970fb2 0x11fa24bc01707ae)) (q (w 0x9042ff45ed8c8a 0x2c823ecc5910b16 0x28963ba8a178c72 0xd742dc888f0b5e) (w 0xf5c1ed835707c2 0x11e255cc68d002e 0x1e925d2c63b09d2 0x21846094cf38b5e))))) (q (q (q (q (w 0xd6c1ab8ab90f66 0xf841eb83db092e 0x285c6794861802e 0xd5c1ae8c131573) (w 0xf841eb83db092e 0x1a3455c4cf3802e 0x5c1ab83d706ba 0x1ecc27a8fb89573)) (q (w 0x33cc31d84791572 0x2184725835b06ae 0x5c1f083d707b6 0x21842dc893c90c3) (w 0xd5c03b83c690c3 0x21843cf909706b2 0x5c1f083d707b6 0x2ae63268d1e90c3))) (q (q (w 0x1f4c3ba8f6d0f3d 0xf842d085ad0b76 0x5c1eb83db06ae 0x18f41a24cf390c2) (w 0x16843e94d15858a 0x2fe610b8bf88fa7 0x21822bac21f0aea 0xd5c1ae8a250b5a)) (q (w 0xf6c24b8cf90002 0x289600b83e107ae 0x1f4c696c64d0f2d 0x1f4e4308a250f62) (w 0x2e94518ca31003d 0xd5c1ad8a250f62 0x18ec6004ba5802e 0x2e941ad83570d1a)))) (q (q (q (w 0xf841eb8a250f62 0x3cac01f4ba5802e 0x1ec43e98ba50f66 0xd5c1ae8cf3144a) (w 0xf5c1ed849719f2 0x21841da801707c2 0xd742db893c86bb 0x148c71043e190c2)) (q (w 0x218628f8e208fa7 0x2a3a3ccc6870f31 0x3acc5904a258dae 0x11fa5d2c3c3151f) (w 0x35c3e34c0181b2 0x3fc4d14d37818e 0x3ec07f87c69347 0x18403687c69aa3))) (q (q (w 0x344c009835c9aab 0x148421c8e6f003a 0x1b642a4870b0a9e 0x34961cd8d2486bb) (w 0x355e54e89df1e99 0x1c8677187211395 0x358600084cb138d 0x35a63208e4108f9)) (q (w 0x222a6b5c2d11da1 0x35ac14582d10c76 0x115c6c287b48517 0x37ec2d4895a9117) (w 0x306c0cd89ab1116 0xa2e46f82d10516 0x30b42378bdb0709 0x18ec168866b0c4a)))))))) (q (q (q (q (q (q (q (w 0x29d414581950326 0xa2e4e288fd12de 0x11e46dd83730341 0xfa601d83e89117) (w 0x222c41dc3731075 0x222e1f481a10c76 0x26420fc41f011d 0x20ee41d8dfa9ad7)) (q (w 0x68446f8d092189 0x1b6c27383e904fa 0x24620d0cbb31322 0x95c4c44d759cbe) (w 0x2dcc3ad89c11b13 0xbdc595887b153a 0x35d414e81a1138e 0x6864e2817f11be))) (q (q (w 0x21544ee8c171fb9 0x2dcc59581590e72 0x397c48c826505ee 0x21ec1698ea1138e) (w 0x5844c84b7382fe 0x6844e2887b16e6 0x237a0d0c96f0516 0x2dac2de85571d5e)) (q (w 0x65c3da428b92b6 0x256c2de828b11be 0x2dce33081a08517 0x29bc3da87571231) (w 0x114c0bf8a751c5a 0x25bc7538037016a 0x1d5e5b987e70dfe 0x153426c84e51841)))) (q (q (q (w 0x3241454b738a92 0xa2e3ab81a112de 0x127c25684210f01 0x2dac32c8c17955a) (w 0x11fc23e803b1142 0x191422981a1117e 0xee145875712de 0xa2e32c8453182d)) (q (w 0x19642c584270931 0x1d5e83b8d1e884f 0x305e27984e10025 0x2fa632c83a517d1) (w 0x1b12610c2470bfd 0xec64746c589ea 0x155c472403b8342 0x28405481449aeb))) (q (q (w 0x369e258812e9b1b 0x1ed26d4c265050d 0x22944ad8e2d00c6 0x44a452c8df0b7a) (w 0x36b648c8ae5058e 0x36a447e82cd0239 0x36b66d6827f138e 0x18bc0d587571355)) (q (w 0x286c5d580550c4a 0x22b416a887b112a 0x47408a847b15ca 0x237c06a88bf09d2) (w 0x22fe27490c8912b 0x22548644ae587d2 0x19843f3874f0cbe 0x2b94452898115ca))))) (q (q (q (q (w 0x14e40d0896f0076 0x3540bf8dac912b 0x2f440a748a58a72 0x64c0c78147828e) (w 0x35413f88a50066 0xce29c88bf0a72 0x63e416815d10f5 0x25bc44a803300e6)) (q (w 0xce01d89810342 0x377a01dc51f1031 0x277c3ce41a18c72 0x1e763f387dd0dfe) (w 0x20b60f08e370469 0x11f244ac3751801 0x35444948a589c2 0x22fe16581169127))) (q (q (w 0x2c8a572c4e90a8d 0xddc81c83cb0872 0x115c067847c97a3 0x18dc84a4c018c92) (w 0x38c46a68c609b5b 0x1bc1e54d4d8aae 0x274e4e9819c9b93 0x374e39f8345131d)) (q (w 0x374c4c88ea1138d 0x377e2d488dc9ba7 0x29cc76585971339 0x377c4df83b911f6) (w 0x45c0b8847c9bd7 0x56442984e901aa 0xa746f589a91836 0x3e220b8cea112b2)))) (q (q (q (w 0x37c608e8deb80ce 0x374c0b88e5d122d 0x14d472788791d42 0x3edc6f2897f08c2) (w 0x3a8406c80c90f66 0x26742cd89a882e3 0x37de75089be9bcb 0x2e5c4bf83b910f1)) (q (w 0x26a429a8dd31bee 0x328a1dccea118fe 0x361408e847d005e 0x26a2651c4e91126) (w 0x328c7ec4dd398fe 0xee448b81711bef 0xe120b8cea11176 0x11bc6168c8917ba))) (q (q (w 0x3b2c70386250c4e 0x3a840b88a7311f6 0x168c4d4417188c2 0x23744df864d0773) (w 0x5c65ec8ea102e2 0x214c3ff80bd0971 0x32260458b5894e7 0x13ea6fcc0fd093d)) (q (w 0x4a700c3d507ba 0x2dda67accf50732 0x3efc51f87d7166e 0x155c8468eaf0cb2) (w 0x3234844809f0c7e 0xf5420e8d24947f 0x294a59bc58b0fb2 0xfc47a24b778b5e)))))) (q (q (q (q (q (w 0x239a692c4ad0836 0x3c32702c8ef0b5a 0x35cc3c94e0b864e 0x3d126b9cb011942) (w 0x2172707c43d086e 0x1d245b84e1382ba 0x23042d188f696e3 0x389668488f11c32)) (q (w 0x18e45288373142d 0x123a713c6250c46 0x15ec3be82a10f42 0x200c58b88010ce6) (w 0x1b6c47d83271dba 0xa8647b86d911fa 0x182410082211da9 0x39412c81270322))) (q (q (w 0x205425284bd0ade 0x3d145918bdb1db2 0x15042a18433087e 0xe4c1e48a990856) (w 0x184413585850716 0x17a447188830556 0x1dc7ba88050f9a 0x200c3df85a31182)) (q (w 0xc9c76e88090e9e 0xa82155c8f711f6 0x23a422482ab0b02 0x1684473904b1c4e) (w 0x188c312864f11d6 0x2304529866b0c42 0x23dc31c865f0b46 0x389436d86d911fa)))) (q (q (q (w 0xa8472e88e08543 0x3bc40a742a18c72 0x1e4404807f0eba 0x31427e81150f26) (w 0xaae1938497155a 0x2041be8575028d 0x13b415580d10727 0x23ec441803b1e8a)) (q (w 0xaae46082570aae 0x10ae1ec84ed1bd9 0xd42b78ce3029d 0x3d1459084dd19da) (w 0x3f408684970856 0x2afc68f83a50556 0x1b6447e88f71c72 0x39742ab8fd30c9a))) (q (q (w 0x306c3588b010c72 0x389436d82a111e2 0x17940f789208557 0x33b41d6856f0846) (w 0x1d5c02a8b2106ee 0xe4a252c00f0aae 0xe4e2ab84a509da 0xfe42318ce31b19)) (q (w 0x2a44e981a10ade 0x43402a83930fae 0x155c7e9864d0eae 0x306c35886391cba) (w 0x389436d82a111e2 0x1d141c143938556 0x30ac68f83bf075a 0xf2420e87d8894b))))) (q (q (q (q (w 0x1f5c0e083a31242 0x45406a80c50706 0x193436c8b21094a 0x18e472e85571fa6) (w 0xa844788c1b0d62 0xe4c1558e250db6 0x15c0f788a68383 0xdbc1fc83ad1cc6)) (q (w 0x12961ea85570c72 0x1f642528e111b2d 0x389436c81c107aa 0x155c31c8fd30c9a) (w 0x70615582a111e2 0x70406882d90229 0x155c60d86b10726 0x70631c82a111e2))) (q (q (w 0xa860e085af11dd 0x21740ac8b0d106d 0xb6601b811c8557 0xa844608a530555) (w 0x2ddc33742ab8cbe 0xaae15588f68727 0x22a252c0d10229 0x165c47b4575848e)) (q (w 0x15ee47881c111de 0x2d8a2c2ce131029 0x182633989cf140a 0x3dcc308ce0f0a9d) (w 0x314a358c8fd0db2 0x21747a286b109da 0x1ac647e85210a4e 0x3cc58b89d111d1)))) (q (q (q (w 0x35cc42e880309d2 0x1ac425f84fd0f26 0x1d1629f866f1602 0x1d1447d84e71739) (w 0x35cc33747458906 0x40a47a288fb09da 0x12b43a288eb0a46 0x1ac427e84bf0a7e)) (q (w 0x1fc45018b048e8b 0x1ac433988f716c6 0x23aa3d0c1c111de 0x29ac3eb8d7913fa) (w 0x45c08d80b5018a 0x1e844708b011962 0x23dc5b187f71496 0x23bc15582b90262))) (q (q (w 0x1e8635886730382 0x18447385bb1181 0x46c06287d71c9e 0x23846588b01022e) (w 0x315c15e47bf8556 0x1fc43eb8a031806 0x328408b8c110192 0x1efc41b84d511d2)) (q (w 0xaac4708b011962 0x23bc3d0867309fa 0x356a3d0c6b10382 0x23bc33987931942) (w 0x1e8435884fd0382 0x1e8632f8b768d63 0x23c403b8857202d 0x23042d6859711ce))))))) (q (q (q (q (q (q (w 0x23bc35887a10542 0x3d12150c8f70382 0x1c2c134877b0d06 0x1b6c3a281c10a9e) (w 0x9a61508a7111f6 0x2e7461286110b09 0xa8447d86db04d2 0x197c1c942698e8a)) (q (w 0xa860e088ef11ee 0x1f5a1c6c63b0719 0x23c21c9c10101fa 0x220c1c98aad0b2e) (w 0x1f642248fd68727 0x3b14219861b11d2 0x151c702864d18fe 0x200c3048b17097e))) (q (q (w 0x238442e8c070a2e 0xe4c47580e71962 0x1b6447e86db11f6 0xaac13482a111ee) (w 0x15ee2bd81c111de 0x1efc08b8c2914d5 0x277c6088ca105f6 0x19cc1968c7b1002)) (q (w 0x1b6c47d839311d6 0xa8447b86d911fa 0x70447782ab04d2 0x23dc5bb885d0af6) (w 0x13e432f81c111de 0x9a679f85948383 0x1bc21a905916b1 0xaae29b86b88543)))) (q (q (q (w 0x18641cc839f1a4d 0x1b64292901d088e 0x186c33543938c9e 0x39d221ac64d0632) (w 0x18e46c5457b83de 0x19146368f448c13 0x127425a86348c23 0x18d2052c0a1014a)) (q (w 0x11fc257828b0156 0x191422980a508fa 0x23da052c5570cb2 0xf0a055c8e70b6e) (w 0x27c672839f1a4a 0x323405583731cae 0x29600780a48517 0x11fe6a28b11075d))) (q (q (w 0x2aa2bac4290ae9 0x70447c46b1887e 0x1dee32e8d6e8e8b 0x274401280431179) (w 0x137456a4487890e 0x20541f884331e8a 0x1f7a358c4f90d62 0x1ac405547a18ce6)) (q (w 0x10cc5b38f448d63 0x19142ab8b208f7f 0x1ab23e6cc8d06e6 0x1ac43a2480593ce) (w 0x107420c88048d63 0x205632787ba900b 0x37ec1b9862f142d 0x2386033808e917b))))) (q (q (q (q (w 0x70447c8a3f1981 0x23be012834e91c7 0xe7c2ab82410b21 0x17ee2fd85ff0cb2) (w 0x126a478c0630789 0x1bc6be49cf873e 0xd861b08ba293a7 0x279e2a686b10a91)) (q (w 0xaea4fec3ab1be9 0x285e32e8277020a 0x314a51fc0d918e1 0xa2c3a24ad59126) (w 0x1d1606a81148517 0xd62582c6590939 0x205471586e70142 0x8c416b8efc8dcf))) (q (q (w 0x8c633986b71a62 0x11e216bc6871a4d 0x91458d4b238c76 0x2dde34086cd1ce6) (w 0x114c6de86e70aa9 0x2e7612285fe8dcf 0x10ae00780d10855 0x2e8e47380d3107d)) (q (w 0x682629c2d311b9 0x7540ec8591077e 0x1ec20eac64d0aae 0x8da3d8c0ff01f6) (w 0x26ca11bc2dd0422 0x163262bc65b0746 0xab45588c6d973a 0x9bc32d8b3d052a)))) (q (q (q (w 0xa5415886f698e3 0x91415f42b184de 0x1bde32d81bf02e6 0xafc21182dd18e1) (w 0x9bc2ab865b11ca 0x18ac0f9801b0c8e 0x2b4053845b08ae 0xb74156829498e3)) (q (w 0xa347f342ad84de 0x155c59e8c4d060a 0x115c31581f30c8e 0x1632146c0ad08b6) (w 0x29c14682ad18e2 0xa3632385570cb6 0x18d45ad8faf11c9 0x196c2ab826f051a))) (q (q (w 0x7cc0fc801b0c8e 0x31341478fe6855b 0xb9415682b10142 0x18d45b6868505c2) (w 0x155c32d81f3051a 0xa62146c64704de 0x6642b7821d018e 0x9bc2ab81bf0402)) (q (w 0xa3e146801b0c8e 0xafc31a86c71739 0x191c13780a1014e 0xa3c2c688e50846) (w 0xa62053c65b0aae 0x191c0cc856f043a 0x2ccc341801c843b 0x19844a08858855b)))))) (q (q (q (q (q (w 0x25f2158d07f06ca 0x25ac4c689c5168a 0xb96639886a85c3 0x25fa158c2b105c1) (w 0xac44e1896d1bc2 0x22d459087f90a8a 0x1a2c69583d9096a 0xeb431a82ad0dba)) (q (w 0xb140738105015a 0x8043b88c4b0dee 0x179c053888d043a 0x23942c6838b0846) (w 0x5400d828d051e 0x9bc2ab865b001e 0x3aec624400f8c8e 0x6e323819b1b36))) (q (q (w 0x16443ec81c307b5 0x155c32d801b209e 0x5c161800f04de 0x179418282008037) (w 0x3aec1be821d0532 0x66c6cd85730ade 0x5cc0bc81c306b2 0x155c32d858d0b16)) (q (w 0x29e007864704de 0x2ac40588b251f29 0x6c3e486810bee 0x191c13785571d1a) (w 0x315c1c1401b814e 0x2c842b7819b19da 0x18d422f83d90bca 0x9bc2ab865b16b6)))) (q (q (q (w 0x6e00d800f0c8e 0xe475d8c5706ad 0x155c0cc821d0ae6 0x5ce007864704de) (w 0x70c47282c317e9 0x5e613785570cb6 0x5e41ac83db0fb1 0x6c00785570cb6)) (q (w 0xeb200dccff02e6 0x239402a83591b36 0x6c0df85f90dee 0x29c007826f0aae) (w 0x2edc1ab401b802e 0xd640cd80a78ae6 0x155c2c6858b0386 0x6c00b800f0c8e))) (q (q (w 0xf843db41798cb6 0x191c053819b051b 0x87423a8572851f 0x1b1c55886350332) (w 0x15437b82bf17ee 0x155c14781c311ca 0x5c007864704de 0x6e0bc865b0036)) (q (w 0x3c0538ced1869 0x5c32385570036 0x196c1d589b2814f 0x15bc18285e482f3) (w 0xe4676837d0532 0x876323855706ae 0x15cc0cd84970f6d 0x6fc0b98201043a))))) (q (q (q (q (w 0x9bc32d859114ca 0x5e4053800f0c8e 0x17920dfc5570036 0x4c22c86350d32) (w 0x15bc75d837d0532 0x5cc1ac819b0ae6 0x3c323826f0cb6 0xe7c2ab8179014e)) (q (w 0x3e00d81bf074a 0x440bb817d1c75 0x29c0df839f001e 0x191c2ab801b02f2) (w 0x4622c8b4c801f 0x6200dc0dd0079 0x3102053c5f50f32 0x2b4c622417381fe))) (q (q (w 0xa320bbc26f172a 0x2332065c0cb01ba 0x21aa0dfc8cb0002 0x56c10ec82102ba) (w 0x2bc405e876082b7 0xab63c0856c851f 0x213c4bd84490721 0x255a158c969137e)) (q (w 0x176c46d82bf8a96 0xc1681a887685c3 0xd9652b8191100d 0x25f2156c6450559) (w 0x365a23ac96b0002 0x1d52200c40107f6 0x3c9a225c44b098a 0x1cdc381835306aa)))) (q (q (q (w 0xfb410385f30f8a 0x104c25382270c0a 0xd2c6328bbb19ae 0x1d6c3fd86b70d6a) (w 0x1ce454e86ff1406 0xd4e17b86730d1a 0x180c20984a71629 0xd2c35b86b5044e)) (q (w 0x1f6c50187e70eba 0x2eec1f6868d19ae 0x277c17b8c650ce6 0x3641ed42278fba) (w 0x13947a343558192 0x9d454d44b589b2 0x250c15a81e30be7 0x17e638982c700ee))) (q (q (w 0xf1a342cdc90339 0x17e234cc35906ae 0x1c8c11445f98376 0x9cc1f04397872e) (w 0xa44323819b052a 0x1bde3228db08d8f 0x8a61528229054d 0x1a42381c45b0fad)) (q (w 0x81e17c834b040e 0x319217cc51f0a99 0xc9c17d834b1446 0xd1e31d83468e47) (w 0x353239bc1031aa1 0x192453e47558af2 0x1dc62908a248ec3 0x28023ccc63f1665))))))))) (q (q (q (q (q (q (q (q (w 0x19742bb47b78db6 0x5c631d81708aef 0x37e23e2c45910c1 0x114c2f647c988b6) (w 0x1fe629588048bdb 0x2212402cb611e11 0x10dc1f148078c76 0x109e1d2842687c7)) (q (w 0xa3a3dfc4390f7d 0x1141cb428f8602 0xe5e5bf8aca808b 0x229a34dc69b127d) (w 0x3d5c0bb48598aae 0x8ee31c823a82ef 0x2cda430c07117a1 0x2cc00548858c9a))) (q (q (w 0x8c667382308017 0x26404882390115 0x26046ec8906911b 0x25642d289a8914f) (w 0x23961b783ca916b 0x6ec6438d0f1919 0x21ba49fc0770bf2 0x16644ce494395a2)) (q (w 0x169448649b39352 0x16e44df4a019206 0x167c4d44a2591ba 0x1e7678f879c94af) (w 0x1d7c38380050181 0x134c26a84c51a1a 0x10345d2835f08d2 0x46f089d10716)))) (q (q (q (w 0x1f7451c83b50892 0x2cc33087db13b6 0x4de1f581368183 0x227406080f30b91) (w 0x191c0008a2501ee 0x422400789670aae 0x2d5a060c7291ae2 0x2e94094838b09fa)) (q (w 0x2de41af907b1642 0x422432380c11582 0x276c3ee8a390892 0x451286610fb6) (w 0x3066b887290aae 0x387a07bc79d0cc1 0x119c0958d570b9e 0x119e17b89df06be))) (q (q (w 0x3bdc0a38217029d 0x118c10f81468b93 0x51e4ec81468e0f 0xef408a8c870ead) (w 0x7414643c18782 0x1b746f189290a42 0x185c1e0854f0a8e 0x15c42b78c9f06ee)) (q (w 0x11a425f85c90e0e 0x41ec07b80b508ce 0x155c060827d0fea 0x11246b88729144a) (w 0x19843ee8a39002e 0x1b4a060c65f0002 0xa3461888870bfa 0x7bc30b8619126a))))) (q (q (q (q (w 0x32047a0851c8783 0x273428ec0b9017e 0x1f9c3a78449013e 0x1f6c4ed89d11406) (w 0x6441e08d948bfb 0x147464843c19d6e 0x1b742fe83c1191a 0x10fc3838549028e)) (q (w 0x2a6425f84a70866 0x13f45608469198a 0x37844e8835f0716 0x19fc16380e71dce) (w 0xed4224853517b6 0x1f7451c87e70e9e 0x19843ed8a0313b6 0x357c03b865f0002))) (q (q (w 0x295c4df41478182 0x27c5be80f70783 0xa341af83c70746 0x2d406280d11582) (w 0x1dc0008d5f028e 0x2d47b541478182 0xf043fa873d013e 0x1f7451c84491722)) (q (w 0x51c06080010cc2 0x19fc1af8ee68a3b 0x135405a846917b6 0x1f7451c84490e7a) (w 0x30433087db13b6 0x366c7d18cf28bfb 0x1b4e16681950b1e 0x155c03b8837109e)))) (q (q (q (w 0x23ec36989be8ebf 0x1dc000875f0bfa 0x14742ab81470182 0x245c0bf87128da7) (w 0x1ffc05e8db50512 0x994774428990a6 0x2f6c33f8a9701ce 0x3dc05a80b9017e)) (q (w 0xed43698289177e 0x1bfc3a787dd002e 0x19843ed89db0fce 0x51c06081cb0002) (w 0x2cba060c51d0af2 0x51c0608c9b0bfa 0x337447740c18002 0x21e207bc46908d6))) (q (q (w 0x33f20a3c8fb20e2 0x13144a98eff1a7a 0x277c51c8449079e 0x21ba144c6610fba) (w 0x2e1c3ee43cf8b4e 0x17f65018f9a8a3b 0x21e22bec57d1a61 0x1b4e48b867f8fde)) (q (w 0x3da3afc0171561 0x158467e479d9e4a 0x28e42628eff0512 0xa2633087dd13be) (w 0x21223fac15d1049 0x26fa41bc83f0b4a 0x3db244ec9590b6e 0x1f740558a39174e)))))) (q (q (q (q (q (w 0x197c1708661051e 0x23be26a8321147a 0x399c19c805506c9 0x3cc58143658aae) (w 0x2b6c1c58de11253 0xb8451e832106ca 0x30432f8483002e 0x254e009828c926b)) (q (w 0x191c0ca80cb1f3d 0xb8413182650156 0xa9a4b3ca3d0cbe 0x6f40db89671252) (w 0x2b6c49a8591034a 0x1f9c4fa874f06ca 0x194c44e866111de 0xb8451e83210aae))) (q (q (w 0x197c0008483002e 0x12aa1b2c0c10892 0x1d4c68681218242 0xcbc0f583b10e2a) (w 0x259c55782a30efa 0x11240d281b704da 0x19cc2bc8559002e 0x27d455d87db0fba)) (q (w 0x2bc33087e70e9e 0x120c19c8adb1852 0x28f42ab865f05c2 0x7ae000889d0642) (w 0x12ae55787a30ef9 0x191c7b681951fc9 0x9944b380ab03de 0x7ac62a850d0956)))) (q (q (q (w 0x120c19c80af15b6 0x155c2ac82e1002e 0x27d41908579147a 0x1f74792865f11de) (w 0x276c50188f50ce6 0x444e86610fb6 0x145c58141eb8892 0x280c0f581bd18aa)) (q (w 0x2a8433087db13b6 0x41708321113a 0x3041b284490cbe 0x3c1c1058b2a8183) (w 0x277c3f386ff05fe 0x2f843e741eb8fba 0x284a105c35906b6 0x44b042ff8c9e))) (q (q (w 0x2f7406a8b3a8673 0xc340a74365929e 0x19cc5b144ab89de 0x1e8e1bb85728efb) (w 0x1f3e07e81010fa9 0x19ac4a681950ec5 0x253c4aa82d10b2e 0x23be473863d1fa6)) (q (w 0x3b2c47ac5971299 0x3f4c4a788ef01b6 0x239c31e86db12aa 0x4740168cf291df) (w 0x29ec5d182911b0a 0x18f417682fb18ee 0x1b6c4ac88e705a2 0x2ec41a5492992aa))))) (q (q (q (q (w 0x2da434887fb0eba 0x24d633982d11836 0x24d44a78bb11e19 0x23bc46482571252) (w 0x256c36d895912aa 0x239c168863d068a 0x23be47382d10cde 0x3882494c5251e6d)) (q (w 0x36da49ac6550a4a 0x16047744967819a 0x295e1678c7e93b3 0x3cf2532c5971215) (w 0x2e842a78a7d887a 0x3544b14a979816 0x1b6c54b89750002 0x9fc4b14a9789de))) (q (q (w 0x302c1f14a9b8002 0x258a1f1c4ef0a9e 0x2abe54d89751c52 0x1b6c21f8321134d) (w 0x13bc28f8c0b0a8e 0x29f2560c00112ea 0x2a9c5be4a7d886e 0x3cf436d89a70642)) (q (w 0x29f42a3854f0a46 0x44ba84ef1582 0x10dc291854694fb 0x1b6c55789a6954f) (w 0x35a21f1ca7d07c6 0x9fc4d386db152e 0x29f44b183e312ea 0x57443743e389de)))) (q (q (q (w 0xf8e1f18825904a 0x102620584091a61 0x97a0f5c1eb0cc1 0x21e2205c1f303f2) (w 0x29f613280e71a72 0x19a60e08a710cd1 0x20c254bc4e91061 0x20c2557c3ef1126)) (q (w 0x3ce422a847d01aa 0x2abc43c863b0e16 0x3f6254bc879152e 0xfc43fc8f3917fe) (w 0x149436c85490a9a 0x2b063fc854c955f 0x2b2e2a483f10a99 0x22ae2248a2b1155))) (q (q (w 0x25fc43c8c1520a5 0x3f7c7db80fd122e 0x1b6408e8b0d1457 0x2f44298c531c32) (w 0x18ec4b68a71016a 0x1b45154ad191ba 0xb4c70c811d0db2 0x28ae31d896d14e2)) (q (w 0x25644b688ab12fd 0x28ae51588dc9157 0xdc81781030469 0x10b402a87b30072) (w 0x20b2578c10b0142 0x40c0808497006e 0x26fc57886d11156 0x187430b8c530216))))))) (q (q (q (q (q (q (w 0x237431d896d0c72 0x28ac050857915a2 0x3e4c36c8c6c8143 0x1b4673282c90376) (w 0x1eca416c4491e1d 0x256403b88571db2 0xa0c3ff8b0d105a 0x29f43a38a9d1472)) (q (w 0x29c432f8a1504ca 0x18ec4b68639133a 0x1acc1cd86d0905b 0x25fc41689171202) (w 0x1ace30f861b0c2e 0x2c3454e87ff0505 0x1ecc1328a7d0e8e 0x40c08080fd122e))) (q (q (w 0x2844d48c530d66 0x28646e8a7115a2 0x306424b8f7d1061 0x27f462989bf0d67) (w 0x1b46050861d10f2 0x26a4416c597137d 0x18e44ce86d11157 0x28ae1c483b28da3)) (q (w 0x29f631c882d1339 0x3ef44e38af51109 0x112453886390c36 0x29fc48b863b12da) (w 0x16b44df4ad192fe 0x2bc64ac8639133a 0x26a45788c5315a1 0x237405086d114fa)))) (q (q (q (w 0x26a471c86b28143 0x39c43c89bf105a 0x31e453f88aa8d67 0x2674359897f01ce) (w 0x284629861b0c72 0x396463c40a191ba 0x4ea359c97f0142 0x26a443c8c151846)) (q (w 0x154c7e989bf138e 0x1acc4bf80a111ba 0x28475a817112da 0x13942a7413b98a6) (w 0x19a4743896d152e 0x148443c8f39064a 0x13f432586d90a4e 0xe2c63083848aa7))) (q (q (w 0x179c247807b07f6 0x1ae44ea814f1056 0x35444984e902ba 0x1d3c17687ff1012) (w 0x95c6408a8d13de 0x5c416889bf11f6 0x25b21c2c3270276 0x377c4d4838517d6)) (q (w 0x4ec0e5887918f2 0x271c27e83b5053a 0x95c37e43858aa6 0x994193813b137e) (w 0xd1450789c68aa7 0x5c44b6865f142a 0x377c4d446b385a2 0x3a42a9899d1a12))))) (q (q (q (q (w 0x4ec0e585350ffe 0x37922a9c2d111f6 0x106420e856f0b16 0x18bc22a8f390e0e) (w 0x17242a383ef0c4a 0x354274889308fa 0x4ec0e582d10aa6 0x154e4b6863b070a)) (q (w 0x5c20a3c6b3028d 0x51e0a3896d0aa6 0x154e2c685e71b81 0x28e45b284bf0a91) (w 0x271c36c83850e8e 0x21e21c2c449028e 0x1b6432586691902 0xe161c28147138e))) (q (q (w 0x267468485a91351 0x271c36c813b070a 0x139479c4385828e 0x15342a785270a42) (w 0x13b442946b3952e 0x2a7479d8df30a9e 0x32041c2874712b2 0x19a4165891704ca)) (q (w 0x3ce4557897f0c96 0x25b433785270a42 0x20ac0b188528cd3 0x256479d843f17fe) (w 0xb2c48b854d070a 0xe16557897f0cde 0x11841c2866910f1 0xe14359896c870b)))) (q (q (q (w 0xb2c0a38916870b 0x26a471f8ab88cd3 0x186c31c899d0b3a 0x3cc44df46b38396) (w 0x1acc70b86d19352 0x3054224848f0716 0x2cfc334895918f2 0x27e43a788090e9a)) (q (w 0x4ec16888fb12fe 0x21e41c289c7066a 0x19a633782cb122e 0x19a44b685830da1) (w 0x30544fc874f1012 0xe144e3833512fe 0x23ec165891710f2 0x31f42c1c66f05a2))) (q (q (w 0x3ce427688308cd3 0x21e42a682f90a46 0x3e2217cc54f0b06 0x152428f8f39087a) (w 0xbe42c188790e16 0x214c55282a48d67 0x99440c8c0b01ce 0x3ce421b8f888da3)) (q (w 0x1acc29e83f10da2 0x193c334896d05f2 0x245c47d83350b06 0x21e433782cb05a2) (w 0x3e2217cc385138e 0x1ecc17687ff16ba 0x39c08080fd151a 0x26fc2dd8958866b)))))) (q (q (q (q (q (w 0x10fc7c443858276 0x374a1c2c879070a 0xb444df813b0b46 0x37c229ec1c114e2) (w 0x30541968a7301a2 0xb2c0818fb710f2 0x26fc12b86d9138e 0x160e29e813b05f2)) (q (w 0x57424781f71055 0x25644bf8879182a 0xe144bf8449028e 0x245c6e1874d167e) (w 0x1b644e3853d0b06 0x4ba334c2f901ce 0x1ec85a814503e6 0x34441584dd00ce))) (q (q (w 0x21e43d9815d066a 0x1ffc334810101fa 0x160c48b8a8d05da 0x271c0e580e70a7a) (w 0xbe44df82570db2 0x1e6a097c3850276 0xb7c17383870d16 0x1fc697814f0806)) (q (w 0x314523870700f2 0x14fc2d18a731352 0x383424e8f3909fa 0x95c0e587b308b6) (w 0x9f41c284610276 0x1b644e38327053a 0x4bc01d82f9137e 0x1747c440798c9e)))) (q (q (q (w 0xb7c6f5807885bf 0x18bc4fe407990f2 0x1ecc1dc83359c72 0x45407480c501a2) (w 0x26fc097813b0236 0x1e603c853505f2 0x1eca1c3c06f0949 0x4541e480c50746)) (q (w 0x16bc4ce44a5870e 0x160e4df853d8276 0xe6c0d090130b91 0x4443d98ab9077e) (w 0x3a45f984a500c6 0x160c31c8ad70aae 0xe1409d81cb0c9a 0x256414e827d025e))) (q (q (w 0x271c03c897f028e 0xee429a82f90db2 0x14f203cc9bf0276 0x1e448b89bf178e) (w 0x1ecc16f887880f3 0x46c08b8c19018e 0x1e40e082df85a2 0x3cec4034079825e)) (q (w 0x51c2ce89591352 0x11542b7897f133a 0x1c1c2e485550c5e 0x245c06a84e908fa) (w 0x5c416582d101d2 0x271c03c896d0c76 0x72c29a82f90db2 0xeb43ec40798276))))) (q (q (q (q (w 0x4ee1bf85ec825f 0x1db2094c12919e9 0x7320a3c45509b2 0x270a0b8c74f0eba) (w 0x1c820e6c0790182 0x37842c0804506c2 0x1124076826d1976 0xf54006901e808b)) (q (w 0x3b62ab87d91a3e 0x4142136c3ad1a3d 0xb1433541cd839a 0xbe632586de858b) (w 0xd8651f86331809 0xe1608080fd0f65 0xeb622a84d91435 0x36c32488bb1bed))) (q (q (w 0x270c1668a248773 0x2f3c4c783b900f2 0x12960fd8dcc8773 0x413a1b0c64906c1) (w 0x14f613780d7018e 0x3f7a2c0c61d1d45 0x7344bf811d1256 0x160e16683b912da)) (q (w 0xb3406b83850235 0x25fc2c180c71fbe 0x160e1dc896d039a 0x2b822f6c1011c69) (w 0x116c628466984de 0x160c512468b81fa 0x160c16f89c28b07 0x23fc0af882a85bf)))) (q (q (q (w 0x263c16f838510f2 0x160c4e1807905a2 0xee44b681cd12fe 0xb7e06a811c82bf) (w 0x3d121c2c5052011 0x2fb21dcc7c5074e 0xa321d7cf45075e 0x46c6078ed900aa)) (q (w 0x276c5dc82a48b07 0x135439146b393ba 0x10dc3e283ae8da3 0xf2a1d7ce0f087a) (w 0x15c2390c37700e2 0x1d477a472387e6 0x222c75447b38742 0xfcc34247ff9646))) (q (q (w 0x6846cb8b210436 0x20ae26589b68d0b 0x1eb63d6860d164d 0x2c605882e70c69) (w 0x39da31ac6451b29 0x23da416c3a50a46 0x20c60e088f90b72 0x32c40cb893f1951)) (q (w 0x220c38981c111f2 0x2aa389c8311182 0x20c446087130bf2 0x17e60e088f91106) (w 0x72c389c29d1529 0x23e42fc809e9063 0x34448e45f98382 0x1aae30f86aa90a7)))))))) (q (q (q (q (q (q (w 0x220e0e0809f11f1 0x133c29d83e70d1d 0x222e19186ee87cf 0x279a39dc5050e75) (w 0xd9c27c48ab8a4a 0x11f43228c8c86cf 0x30447486b108aa 0x13e40e088f911d6)) (q (w 0x10cc2db88e69177 0x11ec1f788bb1e8a 0x13e447580c111d2 0x1ac40e088f911ee) (w 0x1ac406a82b88d63 0x23e447580c111d2 0xae2358c4f90382 0x2ac47c48bb95ca))) (q (q (w 0x2b5447448c18382 0x23e427c88eb0182 0xd9c42e836d0382 0x23ac06088e91182) (w 0x22ec27c81c111f2 0x13e447580c111d2 0x23f435881c111f2 0x13e43df80aa86cf)) (q (w 0x1ac60e088f906ce 0x195427c843f075d 0x1ac42c288fd06ce 0xb5e1ee82d6875f) (w 0xf4317856f0701 0x1ab42238d230bca 0x109416a825d03ae 0x1ec5ac811d0132)))) (q (q (q (w 0x3d143eb806701a2 0xae427684dd0772 0x704145868b0a8e 0x195427c85250bf2) (w 0xebc34688fd06ce 0x1b5c455403d8b0a 0x13e41b3803d11f6 0x238c055403d91fa)) (q (w 0x75e0e088f911f6 0x13e421c836d0785 0x2ac0eb868d0f9a 0x2f020ebc1c111f2) (w 0x1efc3ec87210e06 0x30447586591d5e 0x32342ab81d711d2 0x70447c90890156))) (q (q (w 0x220c01e86af09f2 0x184422b87d6807b 0x30447486f1028e 0xe7c1cd83a311d6) (w 0x23e484480ab191a 0x27c01e84f90382 0xaf201ec1c111f2 0x19843ed8a0302ae)) (q (w 0x22e453b409f865a 0xaa4309826b045a 0x1d3c6d2809f054a 0x19cc3f3875d040e) (w 0x144428c87dd13be 0x19843ed8a03057a 0x106467c409f865a 0xc046da40ab87e6))))) (q (q (q (q (w 0x2d45ed4157817a 0x1f143e980188383 0x194c34386cc83af 0x9ac197872c8517) (w 0xb0c0bb426b8cf6 0xf7a154c61d0c4a 0x1c240618cbb0646 0x8c0c5871d0e36)) (q (w 0xcbe24684508573 0x2caa19cc27f0671 0xa320b8c6ff02e2 0x4044fe436793fa) (w 0x9bc1618dd68737 0x25fc0e6896c875f 0xf7e265846a8773 0x33ba212c6730f15))) (q (q (w 0xdcc6fd8b13006e 0x13e630d8abe88d7 0x17c40d68cd10465 0x25a2115c3330456) (w 0x144613f82338002 0x1a1c2948ad90829 0xbc433b87de8b0b 0x1146011845085e3)) (q (w 0xa321f5c3eb1a75 0x17c60ba839f11e2 0xe1c08a80630519 0x195429488188bf3) (w 0x19ee062828c8c23 0x36c117c4e5045d 0x24ac2f6828c8d63 0x371c57c46f187fe)))) (q (q (q (w 0x116c3f647038c92 0x3064146827702ea 0x1c2608185ed125e 0xa3238ec511137d) (w 0x25ba390c107020a 0x21023c5c9810182 0x247a3dfc8430182 0xf0a3e6ccf90182)) (q (w 0x41c0828c3706b2 0x2fbc01d8cf48fa7 0x258a082c65d020a 0xf6a3ebc9750182) (w 0x2a6c4ba402b8056 0x217647689708fdb 0x2132441c33912e5 0xde42f2484d899e))) (q (q (w 0x155c31c81a10ade 0x17242b748ab833a 0x22e627480d50e0e 0x34d40e2878301d9) (w 0x1934490885917ee 0x342436c85570c72 0xf642998ebe81db 0x7bc73185e507aa)) (q (w 0x1b6407488b901da 0x155c31c906b0a6a 0x3f548218c1b1a12 0x16ec48945339836) (w 0x14cc6dc89031186 0x288c5dd4533a086 0x1b6c83547839312 0x398a299c5331a12)))))) (q (q (q (q (q (w 0x365a42cc5ff03de 0x135c594837f07fa 0x179473148bb8aae 0x14ce5e385329183) (w 0x6741ea800d025d 0x365c0d08b210436 0x4be2ab86390c9a 0x4a471c6db1849)) (q (w 0x1e44c7437d86fa 0x398c1fc88c091cf 0x23ae000897091d3 0xb92476ca331775) (w 0x1b0c33742e59406 0x24042c68423173a 0xb24326861b173e 0x41ac361c7250376))) (q (q (w 0x280c639885e91e3 0xbdc4838cd90fe2 0x221401e8919073e 0x1e5c2488fbd0c36) (w 0x3e3c48b82d31fa6 0x244c299890b0c9a 0x242a478c8f10d86 0x244c478853317ca)) (q (w 0x259c1f046c38d86 0x16bc48948f19ba2 0x14cc48586c31186 0x127c0878d2091ef) (w 0x2afc1cf862f0932 0x13e463f48f98c9a 0x23ee0ae881689f3 0x3dba47ec0d51945)))) (q (q (q (w 0xcd460c820b1efa 0x1b0c00b810310b6 0x1fc2105c8f70596 0x237a19accd90bfa) (w 0x82c46683351f7a 0x82e47b82cb0d86 0x82a19ac15d10b5 0x3012105c2f70b5e)) (q (w 0x18f46c3803d0c7a 0xf822fec03d04de 0x17f406b80c702e6 0x82c01e8b0104de) (w 0x82e47b86c30a66 0x310460c8f7d07c1 0x318c43645fd8596 0x35e43d2490181ce))) (q (q (w 0x211c7be842b0236 0x21b401d877502b2 0xb2c326882d0206 0xf8407d85fc8eeb) (w 0x31fc30f8c0f1c9e 0x316c43645fd8596 0x1b644cf85fd108e 0x1dd44b987eb0cde)) (q (w 0x14cc7ad45fd8596 0xb2c00b863b11fa 0x17f444b477591ee 0x14cc10588d10eea) (w 0x210a105c6c311ee 0x1e22fec8410002 0x82e47b820b04aa 0x160a3bac7eb11b1))))) (q (q (q (q (w 0x574427882700ea 0x22144e0887518b6 0x31fc337861b0db2 0x95403c89690596) (w 0x291c69187d28f4b 0x2214689862f0872 0xe7c5b383931796 0x5c3ba87a512f6)) (q (w 0x1b0c299820b1cbe 0xcf460f420b91ee 0x1dd610590d28727 0x22121b3c72106cd) (w 0x111c33786c1073e 0x31fc1cf84350c36 0x274402187b8886b 0x1e962828baf1d7a))) (q (q (w 0x361407d806707c1 0xf8606a88bf023a 0x14cc3ba85af1fd1 0x233a3dcc6c317a6) (w 0x14cc3618775219e 0x512105c7b90416 0x137400945339b4e 0x5a440b46c389da)) (q (w 0x10e0218f7a8eeb 0x267a162c63d0589 0x27043dcc5ad2086 0x160c21647d392b6) (w 0xb4c03b8bdb1836 0x734230839110aa 0x1f4c13284490002 0x284c4c0803d0416)))) (q (q (w 0x34d41e443918c9a 0x2ae4120804b0fa7 0x155c105829d177a 0x1fae1328b548483) (w 0x20b60008b4b0399 0x221639c89dd1eb9 0x3b40f788e9025d 0x155c31c820b053a)) (q (w 0x22fe1c18cee825f 0x6842b781ef1a21 0x5fc31c855701da 0xa747828281133e) (w 0x2214105826511be 0x82c01e898105ee 0x1db 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(3,1139547611433017557),(4,8744783632612264747156),(5,6287759928510736227634059071889414),(7,127008962437301),(8,76473634987712128990503090),(9,119860593524869),(11,163),(12,119860593524871),(13,59244043621148172366184581),(14,119860593524883),(15,702641815212294172),(20,990895282651840645),(21,7637681711578803675270),(24,8154397711225463095432),(25,139649050722388),(29,1108009218089869462),(30,1474612),(31,9335079439123485098071),(33,25692293347692855668432917),(34,31243389046602041788113370570550386203293647175699),(39,7674773372954643406984),(45,9372085527155850346583),(53,112713431916677),(60,138555177050236),(78,38388006895679902000422967),(79,314474553374939041117973700639),(80,9298280544162104180776),(82,69823915677937124003561619),(83,42374132442593672772134381995492262023),(85,8744738593318865789014),(87,1491011),(88,5071211541165059901782640270147739),(89,67),(96,123703179010133),(101,99516339626118),(111,1031445275242373253),(116,9482761497894420971616),(117,172884213733421723996520405304915253436447),(118,2832537686216152607507860414324875810615312509),(120,262473513798478917671705632772),(123,517285692445196139661858342065528107532360),(130,68010010372119423368839315),(144,69790189732680891728546416555546869778),(145,1148541615004549232),(148,557140121105158536195325837469),(149,1711436585126035509),(150,1031448024156020871),(151,345768760524432692555506023980515762536616),(153,314474553079592963810383011860),(154,12214255645),(155,32946918257610494450909188),(157,1031442526463230085),(158,63477573991950504935607605853692813374),(161,1121513419298078868),(163,1031448024424554697),(168,124826092151012864009953303),(171,11363757346091440709661),(173,15033663632),(175,16912916604),(178,631419242512218195991316447394),(182,1153061707440685271),(183,7181353014),(184,15975159623998408925225),(185,1040432681274720391),(186,127008023060627),(187,74357940746170613403664532),(188,1040455773166428295),(189,77380587606841232384024780),(190,134155788198051),(192,1278064),(196,589386673847065438610858651662851745628200),(197,10773348923201055662084),(199,17046831230),(206,810742502202318980),(207,1026915284316102788),(208,1121523316177797284),(209,1026919682631049348),(216,815244451823886469),(223,1139528367697362984),(224,110513268006933),(226,819750800968704134),(227,1035923583082487942),(228,1035927981732978822),(230,138546787311701),(231,8449622212787215507604),(234,75264155698207547941265545),(235,9076811512392852275335),(245,4686036011199792324653),(246,311992928758686608703401328670),(248,80274013601924),(250,123153423327328),(251,114362699358279),(253,1860039978256883743),(254,38388006967745190941876265),(255,14647106643980540108804),(256,102266259734690),(259,14020966716627682312237),(261,16711999542),(265,15436677161),(270,15033565280),(271,1067474069576982676),(274,1396146124343336982),(275,113945944534679554886189109),(276,767611684168060962188527058950),(277,1052364497245899770231578312751),(279,1013427027905683604),(280,7748194943147316844747545991725117),(281,139102448910423),(282,69520023849408354581545094),(283,105016045478050),(285,5132066198220824269651634822742184),(286,1107986125795221654),(288,628948804407828314969540706472),(289,860283745827127432),(298,139104932864183),(301,1040449725517078711),(304,2150173131189928875084353894891550),(307,1387141674538803220),(308,633902378211985201343145492646),(309,15385156547615750807578),(310,4990044759108665712519609887031430),(316,1396198906136027189),(317,837769598330101906),(319,139102516093015),(323,563016477431971876),(324,37783396479476191304785992),(325,9445881510652762874046),(326,9798992004),(327,68725181423645),(328,846777897163456660),(333,9076653869361651949718),(335,1148557009174143191),(336,7637857377803532640389),(340,950360138837049492),(341,14093884489946423337022),(342,8707894651365021622478),(343,1945624866401779772),(344,76170222797034076120719410),(346,855785096552431766),(348,421967749281364232151374739157195912609813),(350,1720444885033271358),(351,136352864600105),(352,92917927379016),(354,136905707937973),(363,9445881518899636977883),(364,101166143832197),(365,1157563659410940060),(367,117110337675400),(368,16644636840),(370,15238019481027998384215),(371,100067639189659),(372,15385134050509878386741),(376,563016480049291317),(380,1157563659411448032),(382,11363649245956488470569),(383,136903627546793),(385,851279847053607069),(386,16644178040),(387,1139514621251829917),(391,8121016350),(392,1148541614467727558),(394,138551150149788),(396,1121527164602957921),(399,5030347102987121300250046490927157),(400,15436677241),(405,9445872501804441968840),(407,465557787439442413207535740460915486793732),(408,1720444882952609823),(410,11274616849),(412,1139536058171293783),(413,1121523314164293758),(416,17047216310),(417,9408979025202230313134),(418,1148554810553540792),(419,140754200207543),(420,828743700128710672),(422,17114833145),(423,262473514794756239832910438404),(424,123625283051928447866822660),(425,11400659863431501299765),(426,959380530956247174),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,1148554809278431433),(432,959367887847497861),(433,123153423269929),(434,9187514493730982510664),(435,8523364151434700537988),(437,11953940561512800755716),(445,16711868597),(446,1031444175261311109),(448,1026937276964864197),(449,954875284611965060),(450,14093884498192760496175),(451,110511455912069),(452,8412670174545501552772),(454,1121517268192895172),(456,76775977064526832959733845),(457,9408879910273146044591),(458,3800421137435417001991),(459,9335083943273740968105),(461,127008023134343),(467,122060220784775),(468,1144014372185038888),(470,123709756711093),(471,117110270763172),(472,218259904036963),(473,1035945575865442438),(475,1026943867926872137),(476,138552828133500),(480,138553901154425),(486,17046683677),(487,126451957702686),(488,139102516387987),(489,1010196854899879905402200621122),(491,923326993851793540),(493,932334193106534532),(495,12544348973407935283220),(496,75263491412749013681840241),(497,1139537164662710374),(499,114860939934234693262360653),(500,120960574595205),(501,33853944789817235360546820),(506,224307217989731),(511,110513268105349),(512,1121523316177870989),(516,1720444885033164879),(517,12550807720),(519,13909853890675929964594),(520,4685720721842011086868),(522,7933005284632488460420),(523,1098999269787607236),(527,7711671364700213444744),(530,4686036004055584063548),(531,1040455773166649551),(533,123708816728197),(534,8412670171246765449352),(538,616563963442885809827766272097),(541,8043721778971679006760),(544,73752924623214813747200200),(545,68010268698596799529156752),(547,134705074331846),(549,15385147559110341468186),(550,1531274456545263635),(551,1540282755714834454),(552,6936816843473492732753889496047622),(559,981902380739747986),(561,16913375373),(563,126038965866607537734197269),(565,616563358906180017919574311080),(567,1098995421161300116),(570,1139547059529613432),(573,120960574849172),(575,631423777459952433327421112520),(576,77380587624847377844412468),(579,6936816843473529828925462234234901),(582,103374594981762691779411975),(584,16712122549),(585,609136020865038153478327918729),(586,122608969900183),(587,968354193227153521),(589,122060220711062),(592,1013428127551529110),(593,8523395679381877997718),(594,544988887064698911),(596,126457259556905),(597,9335065910729531097228),(601,76775866352537745550262422),(602,8302030245798761267240),(603,8228238769199542075532),(604,38386863039906499495591956),(605,1040442027995627655),(609,74357129229031411410845828),(611,2535563671855190644012429787316228),(619,1031448574247477381),(636,75264155635157153091076264),(640,1720444883154198590),(644,14093884496543895789647),(647,38388006895682650913603639),(648,139096342003799),(650,9445881522747256512685),(653,1013431976714674321),(654,13909408032113662918716),(662,139653010940118),(663,1148544913740849359),(664,130857387475110),(665,66800088347235828980924556),(668,17046929534),(670,74356280539203979544117397),(677,136347495505961),(680,1040457422299799716),(681,945860547475350496554762846263),(682,1121517267924459668),(690,139646433042473),(692,139654620708927),(696,129757741613220),(698,16040190086),(699,968378385771675814),(701,68915560930597689768616102),(702,945889557857643582124173484114),(704,950360688592978068),(705,905332938857750664),(706,5172559208745083154613084496306308),(707,15237582618667453587487),(711,125906229469331),(713,1026937826452086931),(737,1697925787183579189),(739,959367885767114885),(740,76170444013854373186871444),(741,1711436586065502237),(742,1035945575865442455),(748,13429734148748914294828),(749,13423149177),(751,1139536064345972893),(753,5132068673496403010081378001911953),(754,138554371571884),(758,118210990375047),(760,8523364150336397279364),(761,860288146155643045),(764,905309846831792274),(765,9372022475663905243337),(766,1139528367697264668),(767,139654017433774),(768,38388006967742993730805780),(772,1153058409308528824),(773,113949781466451338357882935),(776,140202431144086),(778,4612235524108890841148),(788,1139540463600836772),(794,1062976521022120100),(817,13429734148748914237484),(819,860291444757594268),(820,7932928714644005372054),(822,26296424243129542303277076),(823,17181909176),(828,8377207150223629689048501349703702),(829,86321663099012),(830,14094852773211485233174),(831,1134976933407940663),(834,41875732791400722349380514038846750888),(837,140202833797267),(843,11401231821130778976294),(844,7416320781044350500996),(845,77682818994189793674821800),(849,5132016674573996467982646822371460),(852,76473708774693921722433724),(853,9335178530961013309619),(854,1148536116574019782),(856,1013427027905683637),(857,15237402456538739040278),(861,77682892848727232232439986),(862,116558702321748),(863,954873080286421076),(865,1013431426018943109),(866,9372085521660507045985),(867,69217939977471082215030897),(871,1153061708313116862),(872,4686035991408582983709),(873,1135007170179334231),(882,1751936540138848260),(883,9187478468785342161058),(884,1769950938648330244),(885,1787965337157812228),(886,4612100396326377136148),(887,1751958533056086060),(888,118210990375093),(889,3318039),(890,1842008532686258180),(891,75566940564456010818404530),(892,1878069772278399068),(893,1121526064957112516),(894,30527664611779644701933609),(895,3547445),(896,4612235505416387600413),(897,64987621964039615572770950),(899,9298226487219660759188),(900,118210990375095),(901,140752589652175),(903,120960574849181),(904,139104663568468),(905,101717106917416),(906,3318043),(909,3252517),(910,68177842012247),(912,118209782145156),(913,1031439227391869092),(914,136905573720233),(915,1144040764491153529),(916,15436415097),(917,1026937270185918537),(918,126035017979635242799349786),(919,1783483730447679532),(920,14352044320389790793794),(921,1819512527466643500),(922,1842030525603495980),(923,100615448461398),(925,4686036011202611175479),(926,12544348967910376710164),(927,140204713124024),(929,2150098843603716459575852614696964),(930,117108525678728),(932,3137847),(933,120960709206197),(935,3547447),(936,8486204891529061244949),(937,14942340130748496445506),(938,1121527164602982526),(939,74357461319984127709347991),(942,3547457),(943,140200551833772),(944,959370087072440467),(945,74659618924862195027583140),(946,1035920280855846952),(947,4685981931720245878804),(949,117107988676720),(950,1031445275242807497),(951,69218899338778301770834082),(952,140204712927451),(954,100065222598710),(955,125351842603081),(956,14610298737421724516418),(957,122060220809399),(958,14020097521898996146268),(959,1945622115810689074),(960,1031444175731146949),(961,4612235516959716188208),(962,1720444884026351671),(963,5132016674573996467982646822371475),(964,1153061707440578761),(965,9371959417022582866041),(966,1387155418165714973),(967,314474552673922235021151223861),(969,1720444885033271351),(970,917533),(971,136905708183721),(972,1139536614974398665),(973,9224493560170953719986),(974,38094624027329168798692464821819042187176074395720),(975,756685010740740136),(976,572025880273715260),(977,9003042556543233196165),(978,520008283728189316154919991141070002077700),(979,208915598762037),(980,900800198816596040),(981,122060220833975),(982,1589839394113216572),(983,14093884498192760496183),(984,954863736451006548),(985,64987179291709346206105745),(986,1143994578694602878),(987,1139547610023633044),(988,76775977064502091062321225),(989,1108007568553976006),(990,4612172453921891459101),(991,8301998720048258031644),(994,1108009218089869447),(995,963850593599782998),(996,135254360244371),(997,15033761832),(998,68010121097625910757654649),(999,1008924524165496928),(1000,15237573608719084118071),(1001,9372022460269601341576),(1002,1008886589873487968),(1003,8486515701484524347494),(1004,9372054001961546662086),(1007,563017031751532604),(1008,9150490384152678023316),(1012,9445872477612233072813),(1013,1387177408398270484),(1014,1139537163924217958),(1015,69824827285535),(1017,819740898182479925),(1018,126453501706271),(1020,1153061706769506511),(1022,3137845),(1023,616563358684819084086921822376),(1026,4686036006804967055413),(1027,75264155657681749908463764),(1031,314474552710761668426156384304),(1032,1026930674324013097),(1034,1121518367436087494),(1036,1108007568822427798),(1037,125357748330537),(1042,15436218470),(1045,12544348973408069525572),(1046,1531277205459083284),(1048,101717107875892),(1049,1031441426616492168),(1051,1035937875927965724),(1053,69218862391235412944388228),(1054,1026915284316102793),(1062,2576175538225075449395465035399212),(1065,86321730297989),(1067,69823878703367138647023751),(1068,5152336226308721169882210004009128),(1070,1139533865389334624),(1072,76170776257927826407497861),(1073,80273342496798),(1081,1148557008301646014),(1086,136903493329060),(1088,1076480171736342663),(1089,1139536064412590180),(1091,12819284141),(1092,9187514494832574906515),(1093,14352044305545041469484),(1094,7674773355910401163398),(1095,1117012568181407864),(1096,1031441426817859781),(1097,123709353918621),(1098,1098995421161267333),(1099,136903426236500),(1100,631425591586668718407550746814),(1102,138551887888505),(1104,1144032512986611838),(1105,252559716987521837670137520149),(1106,9002997513400737833108),(1107,96723437479030160015982640),(1108,954862087519248519),(1109,5111783784083700717107889122377860),(1110,887309742778802308),(1111,1116993323036344440),(1112,7859209291242790887558),(1113,1153045214430601361),(1114,1135033563357347961),(1115,14020088513048997437500),(1116,5111771404078734327094721293648029),(1117,9298280536465791950981),(1118,76171514145711771711250580),(1119,5050887036159389786286857817227396),(1120,623995532724454862365843095720),(1123,1396163716932059167),(1131,1013429776953188485),(1136,792713258540826757),(1137,1139547610023682263),(1138,1031438677636096136),(1139,138555176222816),(1141,1139533865389129813),(1142,1391681012522385461),(1143,1121520015695740980),(1144,73752592523262043945484401),(1145,38388006967746290587762729),(1146,1026930673787396168),(1148,5050891987315194684946039998578832),(1149,100065222246431),(1150,9003024534996757266589),(1151,101167217647749),(1152,68914343206770002107228242),(1160,100063678742569),(1165,8449437548707872800916),(1169,1031441426616492201),(1170,4686035992508094652447),(1172,1148557008301686999),(1173,118209849499795),(1174,136905774383158),(1176,77380587633871626778149068),(1177,563016480049553468),(1178,1148541614467727495),(1180,8264686333359188009013),(1182,1116972980930379896),(1184,139652338819167),(1185,126459139006494),(1186,3099179117818564100100),(1193,981897982155833478),(1203,1098999269652930707),(1212,1135042911152996548),(1220,1441220604396478512),(1227,115460939060763134205345854),(1233,1148518522441506951),(1239,9445872513899338244253),(1241,1135033565236396153),(1245,1148518522441482390),(1252,114362699776135),(1253,1540282755446136851),(1254,126456051998774),(1255,1040453574143320214),(1256,1540282755446382614),(1257,950370033166598281),(1259,139653278580777),(1260,3813849393540797158159399038710991291710324740),(1261,3383639),(1262,3383607),(1263,3416445),(1264,16711999669),(1265,11437553313092724973609),(1266,14093884496544566927422),(1268,1148544913002610895),(1269,8117549263472565567628),(1270,9076838540037863366854),(1271,12655038443398636167190),(1272,1540282755446104086),(1273,569512870118211819394541477929),(1274,109961632751644),(1275,1396149973036736534),(1276,11437373172956055117855),(1277,1121532111934701664),(1278,1040449725516660871),(1279,1148539965200285846),(1280,1035937877672796214),(1281,3383679),(1282,3137917),(1283,38388006882168002063015965),(1284,65894242622850078675615876),(1285,15436677288),(1286,74957828426544600647655474),(1288,959382182841196677),(1291,968375087236694163),(1292,1148557008704381135),(1293,120960574963893),(1294,139104932864169),(1295,1148554809681158351),(1296,1711436586065731629),(1297,3121473),(1299,9408979025203170083004),(1300,279805582297442758076450619465),(1301,4665518774183152005116071129432196),(1302,140754468937959),(1303,140754200477909),(1304,85771705958532),(1305,3121461),(1306,999917328266281095),(1307,2548021),(1308,3416405),(1309,1040449725181534344),(1310,15302459513),(1312,3514721),(1313,6937217986827230880150140731670550),(1314,8264965586775809491040),(1315,1040449725517078678),(1316,1139547611433017528),(1317,3449173),(1318,92368641335345),(1319,9187446933140509212807),(1320,9003024534998502449353),(1321,101712879058984),(1322,1121499673456427156),(1323,1121530463137472681),(1324,9408852908469007302810),(1325,1720444884831944759),(1326,140754199945385),(1327,3137857),(1328,122106193731488467680346156),(1329,1035953273654157408),(1330,1026920778182746166),(1331,2629943),(1332,833251701023899676),(1333,81919253839900),(1334,1112492474403037332),(1335,1387138925356941332),(1338,1143996227424780340),(1339,262470492037476332793191841836),(1340,1153058410180829368),(1341,9002857885867424587923),(1344,4686035998005652791334),(1345,544965795038658580),(1346,215421516141055859897210675204),(1347,9408695262688423854230),(1348,6936816843473492813817582807203844),(1349,123153423269961),(1350,4685743240939995267094),(1351,9298258017367942111428),(1352,14227767325),(1353,15435874333),(1356,112713432350856),(1358,3416373),(1359,13909417045360365871135),(1360,139651399532665),(1361,12214607926),(1363,1013430876867518609),(1364,14499618258134516482092),(1365,959379434061930643),(1366,8523395679379461947524),(1368,1148522920622260386),(1369,3514709),(1370,767606847874518221259964399634),(1371,139647641436191),(1372,75264155684695099590377606),(1373,3449209),(1374,1040445326866129032),(1375,75264155684704446714396840),(1376,9445881507354227957967),(1377,51177306242105847302383458256748167174),(1378,950360688727212182),(1379,9335052421375286984858),(1380,38387195184879868917915677),(1381,140752589668557),(1382,122060220211335),(1383,572015982051573810),(1385,77075810226508334890238102),(1387,136905708314808),(1389,109963377582134),(1390,123151745278007),(1391,83021986971678),(1393,77380661434359819607163062),(1394,1013431976244936861),(1395,1040445326731427912),(1396,37783433282875301464260644),(1397,959379434061930644),(1398,1720444885033402430),(1399,117658213949526),(1401,110510986133649),(1403,122407650373614628820762655),(1405,14362091606),(1406,38388006873147058443141158),(1407,1099004218328096973),(1408,136901613240372),(1409,13422764062),(1410,1040453574143393942),(1411,1396185707164614694),(1412,126459139653753),(1413,15033663584),(1415,76171514145718916993065096),(1416,1108007568822427783),(1417,1031448573777617060),(1418,2271904730338006202848682145497134),(1419,3449175),(1420,38388006850642805812437047),(1421,9445881522749001547998),(1422,38387896201690914952200230),(1423,1121496924677243028),(1424,9298258017367942070468),(1425,1121517267790217412),(1426,1139514621721690274),(1429,1387141674270367780),(1430,13422764073),(1431,125354795540508),(1432,12618144956902162448454),(1434,1139536614974398628),(1436,1396149973036736550),(1439,3514711),(1440,15435874401),(1441,208924121587804),(1443,1711437685778645084),(1444,1396185707164639270),(1445,12544348973408069525524),(1447,11363757328498919055401),(1448,1396146124611698719),(1449,140754200477925),(1454,990895282651799685),(1455,140754200477877),(1459,1040455223679312073),(1461,1144040762612105337),(1463,14093884496544566927454),(1464,14130777965446639697951),(1465,77379738971042149819809991),(1466,9002857885867559002276),(1467,633902378470275654318923940002),(1469,17047216301),(1470,15436906617),(1472,4686035991410394767380),(1473,8412544060557433536612),(1474,69820152100728444130148407),(1475,15385147558010427047996),(1476,9482747975546707083364),(1477,1157565308677881968),(1478,1157562001888608368),(1479,1153060608063275196),(1480,126454307168284),(1481,9003042556543501705380),(1482,9002839869819446468756),(1483,136903627808952),(1484,4685743240939995267092),(1485,116558702215199),(1486,139654017433791),(1488,1153045214095073425),(1492,117656267702335),(1493,1396163716931960863),(1494,1117019159479066665),(1497,17046683745),(1498,100064081469494),(1499,1031448573777313925),(1501,1711436586065690677),(1502,1121523316177813670),(1504,9076811512392852299977),(1505,9150292208173934755960),(1506,73753182891143742128193677),(1507,16711983287),(1508,4686035992509906731039),(1510,6494042135699504857224),(1511,16912449633),(1513,11275083816),(1514,13422567496),(1515,917601),(1516,136905708183736),(1518,136902687924372),(1519,1153045214095073481),(1521,1540298698834763846),(1523,139102516822173),(1524,1040455223410835663),(1527,118210789040275),(1528,14227873876),(1530,9076694401758298259591),(1531,139654017376430),(1532,990887036851560596),(1533,314470321470415540720478142508),(1534,208924121587765),(1535,1153045214564933789),(1536,120960574726291),(1537,12349399175),(1538,1098979476296319109),(1539,14093884498192089145375),(1540,959367338091946117),(1541,1153045214363574429),(1542,609136019573626447386241278120),(1543,110513267908741),(1544,14020088513050473963580),(1545,9335034403677772824780),(1547,995412629462950021),(1548,12349259909),(1549,136904701681848),(1550,1139511872942538909),(1552,139654017433743),(1554,1153060607929049303),(1555,126457259958313),(1557,1108012517093875847),(1558,117112082825397),(1559,1022420481855627428),(1561,1022418282630906004),(1562,118211795779765),(1564,1013430327111630998),(1565,1148541614467629206),(1566,1040457422433992870),(1567,15301812265),(1569,100063075033111),(1570,628947897897719350262158770324),(1571,14020088513048594579485),(1575,1040445876621869191),(1576,1148541614467727510),(1577,1135044007711178792),(1580,9664077865),(1581,4686035992510107738141),(1582,77075810226509984157679766),(1583,8117414159882394960005),(1585,4686035992509906411542),(1586,1711437685778513980),(1587,792725353370058887),(1588,1031441426146295955),(1589,15436873830),(1591,1819512527802261548),(1593,1720444885033213983),(1594,1135033560404377661),(1597,14093884498192089202719),(1599,136905574113464),(1600,1396163716932083743),(1601,11437801042410593493023),(1602,38388006967745190941876272),(1603,7416415365433624952964),(1604,62871743462231741977116805),(1605,80273342496865),(1607,139653278580857),(1608,125356540370998),(1609,1144039663100477561),(1610,125357748330526),(1611,125357748330609),(1612,1026930678418055222),(1613,138553766936697),(1614,125358553636948),(1616,98966516506685),(1618,1139528367697477686),(1619,109963377180735),(1621,3210003715043230998548),(1622,1139534415078654100),(1623,1139547610023649464),(1625,8191322743814277611670),(1626,1720444882952609847),(1627,9002857885867424759941),(1628,127007083225174),(1629,1396163717401862163),(1630,136354743590953),(1631,130307430523052),(1633,73751264213560902250299453),(1634,114362699792553),(1635,7674777890300112208007),(1636,1013430876867518665),(1637,15034122324),(1638,1148536116574019785),(1639,1139527817807634633),(1641,1711437685778513973),(1642,9371959419221405409406),(1643,208924121587772),(1644,14020097521898996146236),(1645,940910600596194861120471334972),(1647,9408965508355497582782),(1648,14094753694022032130095),(1649,138554371571901),(1650,1040453574143418569),(1652,210015244501051),(1653,1071983720276877513),(1656,1035929081043288231),(1658,8043748802220925706402),(1659,2271899778577775274351287710793772),(1661,1445725307562344510),(1663,125906363785349),(1664,37783470270965980770877486),(1665,1040449725382860936),(1666,73752887671172173986431108),(1667,34714098371530974360876913147404806476809793323014),(1668,140754200355045),(1669,604183655986723406334272274580),(1673,119860593524848),(1674,1148554809278128309),(1675,9187577528182847094838),(1676,8265069197059324772488),(1677,932355637073027208),(1678,8412670171246765342852),(1679,74357461319984127709347974),(1681,114362699792517),(1683,77380661420849021262217422),(1684,7674750867053080666247),(1685,1144052860663341242),(1686,136904701550761),(1689,8117490733720443977873),(1691,963869836059918422),(1695,1396172513025081391),(1696,16643981341),(1697,1711498158918041660),(1698,140202431144134),(1699,3407993),(1700,2793593),(1701,8449545644995674964101),(1703,1148554810150936802),(1705,1116979029250982008),(1706,963863238788849750),(1707,15385147558008749203492),(1708,314473646016437487651898409001),(1710,110513267835025),(1711,110513066680477),(1712,9371513496330056687701),(1713,136902687924374),(1714,1148554809546907832),(1715,6198808617041080418325),(1716,9445872513348978516116),(1717,932341889620869256),(1718,9335047913923944972316),(1720,15302197369),(1722,1040457421293019302),(1723,101165607035013),(1724,968375087236456583),(1725,7342560826347343609896),(1727,1035953270835585078),(1728,14093884491596093440062),(1729,118209849131143),(1730,12349243527),(1732,11806479219254102499369),(1734,846763051743076492),(1735,756691059061342248),(1736,2150098843603384418180325745795078),(1737,31133566520768538924982345),(1739,1121526065091354820),(1740,1108003720128938134),(1741,1031448572972146821),(1742,131407076384942),(1743,609136019573626447386241253544),(1744,1121527164602982497),(1745,9003042553245503996105),(1746,572025880273862718),(1747,121508518387858),(1748,563016477566214180),(1749,9335047906772287815708),(1750,139104663568484),(1751,544969643463712790),(1753,103915929854108),(1754,1387141674270367764),(1756,75264155698215245596508328),(1757,1098999269653364869),(1758,1121517267790217349),(1759,1121517267924459677),(1760,1720444884832075831),(1761,1396185707164639254),(1762,544986138151632964),(1765,117111478722729),(1767,4685909891720541560854),(1768,990909029500035205),(1770,139654017433777),(1771,959367887847833764),(1772,1441221703773904944),(1773,544965795038617622),(1774,9445872506202152755387),(1776,544983389372465174),(1777,1148544913740783817),(1779,1387177408666705956),(1780,14093884489946423287870),(1783,12349243415),(1785,1387155418031472669),(1789,1031441426750709908),(1790,1040449724913057928),(1791,9335178530960543547549),(1792,1135030266232430748),(1793,1139534415078768788),(1795,136905708437673),(1796,9187577530382676279429),(1797,38388006967746290453504048),(1798,1108003719927685270),(1802,139104933036257),(1803,140754200461543),(1804,17181909161),(1805,936859236700815493),(1806,1139534415481462938),(1808,1108007568553951367),(1809,122608030015634),(1811,76171514226785362506326217),(1812,139102651064477),(1814,125908377215123),(1815,968386633316499591),(1817,76775866384068991396659335),(1822,9408915964909225197750),(1825,38387195238940657974698025),(1827,7933032307332180639879),(1829,1008926177124515936),(1831,110513268121735),(1833,126457259794504),(1834,9187509996730573037737),(1838,16712106167),(1839,16711852215),(1840,4686022490505305563183),(1842,140754199961769),(1844,1179745),(1846,15385147560759206117436),(1847,1013429776953188487),(1852,15385147558008279416877),(1853,138551150149807),(1854,13909236889828251287559),(1856,562997787881807901),(1861,122060220301447),(1865,1148541614467629239),(1866,38388006882169101574660118),(1868,1040457422434017446),(1869,17181909173),(1870,1139534415213011125),(1871,1031427681043259561),(1872,139104932864184),(1874,4990064567660894311008860789604486),(1878,140754200223925),(1879,1040455773166313607),(1884,1400689311288770615),(1885,73752924623208216073109653),(1886,14093884498193632993367),(1891,262470492295739760873408970758),(1892,120960574890117),(1895,963883583378350217),(1897,1108016365720846471),(1899,9076766459352336187558),(1900,12349235336),(1902,14093884498193834369086),(1904,136904567349432),(1906,117110337503365),(1910,118209849516168),(1911,462799306899207946952516221462738133770261),(1914,7342533810797765787782),(1915,98967322140813),(1916,114362699792529),(1920,1112492474403037348),(1921,12349145109),(1922,11363649245956354228265),(1925,1441185969176182829),(1927,12544240880419607224340),(1928,1107989974287311011),(1929,277331515939669825596911108140),(1930,1013431976714641553),(1932,1711436585125765173),(1933,14093884498193834369118),(1934,1441220607819104301),(1936,262474118076930293647676858374),(1937,4686036011203685048382),(1938,15385147574503235821645),(1946,123155772080159),(1948,1135026966690889852),(1950,1035947774888738918),(1952,13909236889828251312135),(1955,981897982156013608),(1956,5192928284427612446227116366004372),(1957,59243416400319521383055493),(1959,435612606965043339685143058709363996901382),(1960,1819512527668027438),(1961,756690507694317608),(1962,100066027905078),(1964,11275567144),(1965,15302099044),(1967,1139511872942481555),(1969,12617964804669790674951),(1970,101166412365969),(1975,92369446043679),(1979,1008892638194090080),(1982,101165607075987),(1983,68010121075103512023670824),(1986,1387164214124494893),(1989,1139527816062607517),(1991,139104932913377),(1995,139104932913333),(1996,756674562762661928),(2000,14093884496544566591535),(2004,1026943867926929504),(2006,92369446510632),(2009,76170776127303093832450181),(2010,42372976196676532995588376372647837832),(2013,136354475507832),(2014,140204444491960),(2016,9150598491985956544632),(2017,9150598490336890331256),(2018,16643981409),(2019,16644833400),(2020,16644276344),(2021,136349911810145),(2024,136349911810079),(2025,136905574113449),(2029,15034024008),(2032,126453501706337),(2033,138554371514557),(2036,15301640289),(2037,15302656100),(2038,6789217066326187851933),(2039,123157517402166),(2044,1108012517094113391),(2046,10469900385),(2047,15237582629114559127614),(2050,139104932913321),(2051,4686036006254137745463),(2053,8412287309745652146231),(2055,623995532724454860717716644004),(2056,123156576927773),(2057,1013431426018943123),(2062,140204444647649),(2063,623995532724454866765500448900),(2065,9408956494009484279928),(2066,815249950523097250),(2067,9187577528179961495648),(2069,837766848812695697),(2071,8486466154740724072582),(2074,136349106503711),(2075,77077839584549018143350918),(2077,74961702832839809687953528),(2078,71946493676245762537683182017566621702),(2081,136904701681833),(2082,588028202835370778104799794103038349844486),(2084,135805055565988),(2086,9076870067985174896847),(2088,16913268860),(2091,2576145827664243249198766473297964),(2093,2535563671855448907461402672087084),(2095,9335174024054931456054),(2096,1278049),(2101,15033876534),(2102,8301976196004551507984),(2105,136354743648329),(2110,139646433435689),(2113,1026943868463882336),(2114,125359358943328),(2120,1040457420286337199),(2121,9372054001961546399910),(2128,810742502202318983),(2129,73753182891143742128267432),(2130,9335151509363181977757),(2134,1144039658133987369),(2138,7674620246167789863048),(2139,1144039658134315049),(2141,126459138932777),(2142,1035953266204901417),(2143,9371851314135160569910),(2145,1144040757645942825),(2147,1026906484531077148),(2148,17047486590),(2150,756658070088245288),(2151,1026943867926872105),(2152,125359358738473),(2153,1835120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752736 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b44ad812f2159 0x237c4f08bb31322 0x260400081cd0722 0x15944ad40ed88c2) (w 0x237c3dc895a825f 0x295a097c9c1025e 0xb4c21a43918c7a 0x10d6076812f08c2)) (q (w 0x26445b38cd51989 0x3b4097839f086a 0x150469188a0886b 0x1264523861b1c2e) (w 0xa7421a8abf0c5e 0x4bc1cf864d0416 0x1f4a21ad0c901da 0x36e474c81d5036e))) (q (q (w 0xe7c21a875515ae 0xa7432680ed025e 0x1e5c4b740ed8416 0x275a097c64d01da) (w 0x3b44b780330aa2 0xd6a0eac12f11be 0x10d608a885300ba 0x18ec168858108f9)) (q (w 0x113e27f844e8acb 0x3b44b780330ac9 0x1596076827d14ea 0x342400388b901d1) (w 0x72c85b85571836 0x43244e085350c9a 0x1594076896f0c76 0x15943cb88de8acb)))) (q (q (q (w 0x1596076896f0c9a 0x159429a86c50dbd 0x342a362c0ed12de 0x26423dcc4d917d2) (w 0x11cc23b87b90d8a 0x25bc2b2863b03aa 0x3a408e46c581da 0xfc36f853509d2)) (q (w 0xbc3628981025e 0x11cc0ea863b1a0a 0x3b44b7856508ee 0x54168827a807f) (w 0x82c14e864d1a3e 0x2fdc695879b0f2e 0x1a742f281ef03e6 0x155c3aa8c1b0ade))) (q (q (w 0x18ec019864d007e 0xfdc076896f08e6 0xb4401e403f8aca 0x18ec01f8e16825f) (w 0x105a01fc0ed12de 0x3a6c01e41d58c76 0x3f4c85b88de87ef 0x6844b7863b1382)) (q (w 0xfe0768033007e 0xf22076c79712d1 0x11ce1e385311102 0x272c23480250f49) (w 0x1fdc4ed8a031496 0x88c0c444698fe2 0x69450185528447 0x19cc6328afd0fe2))))) (q (q (q (q (w 0x9647b2881c88ef 0x3b40998c85016a 0x306c4b0820b064e 0x193416982f70f2e) (w 0x154e0b4881c81db 0xfc70c86d91995 0x3b6326879701da 0x3b607683910079)) (q (w 0x34b44b68a491995 0x3b6169864d01da 0x180422484cb08d1 0x2702234c09d0a0a) (w 0x82c70c86d9200e 0x200467081888acb 0x2bc174877f0eb6 0xbdc2248265053a))) (q (q (w 0x2caa300c3270ce6 0x18042ae855b11da 0x3b22adc2f70ce6 0x15764c5897b0aca) (w 0x1ef44228f7717b9 0x252c1c8803d10ae 0xb4c2ac85d10b5a 0x260a2b2c0ed0892)) (q (w 0x25c416985651836 0x11dc01f45658aba 0x19bc63f86d90c36 0xbdc10582650c9a) (w 0x180636c8e1888ef 0xfc1938acf0ab5 0x72c2bc84490c02 0xf4105826501da)))) (q (q (q (w 0x2d47b2881e8ab7 0xc9c642813304b2 0xb4c70c86d9007e 0x15942ad82f70416) (w 0x24022adc03d0aba 0x2d416981171836 0x1b16076803f0892 0x4ca3aad04312e5)) (q (w 0xfc362877f864e 0x1d5401e82f70416 0x15742b2855b0c02 0x239a2adc64d0922) (w 0x21922adc55b200a 0x2d443685ad17ba 0x132c17b81610dda 0xe4401e8c1b17ae))) (q (q (w 0xb4c63f86370772 0x156e2ad80ed08c2 0x2a2aec1670bf9 0x2d24142800b8082) (w 0xc9c3a786ff1b86 0x4434456584ca 0x373c7778b4a8bfb 0x143c40082f71472)) (q (w 0x112414e80af0f5e 0x1d246e1450f8996 0x127c27e80e70d72 0x370a362c3270932) (w 0x31943fd874f0016 0xbdc1938a8102c2 0xa9400582a28eab 0x694251400b84ca)))))) (q (q (q (q (q (w 0x128e6e18b4901ce 0xa3403682d903c1 0x126424e833b01fa 0x193401f8d4f0d82) (w 0x3abc169866f0c3a 0x15ea16ccfd30c36 0xcee5fb8dd50b12 0x370430184131629)) (q (w 0x335c5dd834b19c2 0x1d3c4ef87591012 0x2d2458e874713ba 0x131419d858d034a) (w 0xbdc23b867309a6 0x15e43ec86df0142 0x72c14e80af0c9a 0x186c60d803d04ca))) (q (q (w 0xc9c357866f0c6e 0x187421382d90416 0xe441698fd30c36 0xa32076c55b01da) (w 0x23ac4af42d98202 0x82c193803e8677 0x216c2d788748723 0x3424192842790da)) (q (w 0xe4456e820b0db2 0x433a1c8c0ed0416 0x11de467898b1836 0x252a2add0d1119d) (w 0x25c46dc857b8b76 0x26243ac89dd1902 0x156c1a688e710d6 0x95c23b82d1007a)))) (q (q (q (w 0x82c467829d1316 0xf223bc0ed0722 0x1b7c32682f716be 0x260a2adc68d08ee) (w 0x1b7c2ad8c851a12 0x82c07688cf04ae 0x156e23b803f0d1a 0x79c12586fd0bb1)) (q (w 0x104c3a98b150f86 0x1e4c35a84a707da 0x202463281e78d22 0xf413281710ff6) (w 0x2bc32685790922 0x233c4c38391053a 0xfc339820b01da 0xf21f6c55b08ee))) (q (q (w 0xfb417b84a78922 0x1543ab43ed8c9a 0xd4042835b086a 0x37fc1fc814f043e) (w 0x2f9c23d862b0c5e 0x211406a84f512ce 0x257c248803d05ea 0x82c14e864d0002)) (q (w 0x42d2042c2ed0c6e 0x369c0f9840b083e 0x138c27b81451c96 0x5744108b5d00f6) (w 0x43c3e780fd10d6 0x365c4c1421f821a 0x45434e802f0b6a 0xe1c06880291296))))) (q (q (q (q (w 0xa7447c857a8053 0x25c44c588cf0416 0xbc03a857a805f 0x38ca017c98b119e) (w 0x3ddc4fe83ab0c5e 0xa4556802f022a 0xf417a8845043e 0x19342488e170cd6)) (q (w 0x2144b882ed0c6e 0x98c7044029919e 0x1f3c6e182a5007a 0x17746cb402f81ce) (w 0x2064556837d1c96 0x1a6c251802f074a 0x19341bd8665007a 0xbe2ab86370416))) (q (q (w 0x2160d28ff90d71 0x87e326849100b5 0xf427e80851691 0x87c4b8837b005e) (w 0x277401f864d0aae 0x95c1a587591406 0x82c46780291316 0x239c467898b219e)) (q (w 0x5c076847707da 0x32044bd40298722 0x27742a48525084e 0x1b644cc82fd0e72) (w 0x335c0f3402f8416 0x5c43fd880918ca 0x99414e80af0ce6 0x1064134408585ee)))) (q (q (q (w 0xec15841e78bea 0x79c6898bff09b2 0x25ea0f3c54d1596 0x39c0f385251886) (w 0x277459c82a5034a 0xbc4cc82fd0e72 0xbdc132829d0c9a 0x239c042803f0db2)) (q (w 0x82c1c880ed1f1e 0x1b6468480290af2 0x82c2bc8085007e 0xe440148f8f11ce) (w 0x2ab2017c0ed11b2 0x57441341e785b2 0x193401784a6843f 0x1d3c13c8116805f))) (q (q (w 0x2d43398c110ff6 0x341a134c2f70266 0x37045a485eb0352 0x9e64ee8a9d0f26) (w 0x1d6c3fd88090136 0x36240b88a8d0eb2 0x9a44ca88d104ae 0xf413282f70266)) (q (w 0xa740578c1b13c2 0x239c339820b005e 0x3b41c880291f1e 0x26c2df827884d3) (w 0x1d643ad87fb1012 0x36240b88a8d0f06 0x19cc14e80af04ae 0x9e617b813304ca))))))) (q (q (q (q (q (q (w 0x34242b785c901d1 0x12fc46886390aae 0x2eec3498cd90b9e 0xb4401e82f70ce6) (w 0x3e8445142b191ce 0x280c6e18b490502 0x1fec3f8874f0dfe 0x4cc05a82790562)) (q (w 0xb4401e826505ee 0x2bc2bc867304d2 0x239c017820b053a 0x3b41c880291f1e) (w 0x1b0c6b388ca84d3 0x2e842a4879f096a 0x2d4292868b1d16 0x1bfc0c48283119a))) (q (q (w 0x1e0c3fd8a4d049e 0x99414e80af1822 0x9e62e888d505ee 0xa0c12780411b21) (w 0x3c7459c82a50502 0x1d743a786ff0696 0xbdc132829d015e 0x16b41ae88c88563)) (q (w 0xac43fd812b097e 0x23442e882790cee 0xf4684857911aa 0x82c32686d916be) (w 0xa9404d874284f3 0xa7405786771672 0x119406142b184ca 0x1cb438287d10272)))) (q (q (q (w 0x1bd43a186e507ea 0x2ce415281a90136 0x60c158829d015e 0x2d3c17b82830502) (w 0x1a4c4ee8265153a 0xa0414181830562 0x277454e89df169e 0x16bc3ac875b132a)) (q (w 0x99417b82791b12 0x1b646848b5f007a 0x239c0178269007e 0x82c32685791f1e) (w 0xa601480ed0722 0x36f4064839b06ad 0xbe229855503aa 0x1a1209cc7030079))) (q (q (w 0x155c31c864d0922 0x9ea13cc37304d3 0x178485042b183e6 0x684590826d0922) (w 0x18e42ab8a1f1b2e 0xb66105829d0c9a 0x13e447c80751bf9 0x14d4076820b053a)) (q (w 0x3f455642fd8052 0x178485141e783ce 0x2e4a1c8d0b50132 0x43c24f43ed8332) (w 0x2afc1cf8a3b0c5e 0x43e105829d0c9a 0xfd626584690ef9 0x428a205c4551149))))) (q (q (q (q (w 0xc9c0424215842a 0x12442318bc4810b 0x107e2ab86390c9a 0x22ac158c2b1014d) (w 0xe0c43e8a2f0dbe 0x82c14e864d0342 0x155c31c853501da 0x68600a80291b42)) (q (w 0xfc39c8a030f5d 0x29c13282f70502 0x66413d803d117e 0x82c14e864d03e6) (w 0x36842ab863901da 0x29e0bf80150052 0x6741688bd9203d 0x3b432681a1014e))) (q (q (w 0x29e2ab86390d1a 0x6662fb90250d75 0x353a0d0cc2b189d 0x82c14e864d1d4a) (w 0x109e52a803c8707 0xe8c5de8c671a31 0x10d62ab864d1856 0xef41df80931cd1)) (q (w 0x85421a8ab90aea 0x287c134836f1182 0x385c20f84910dbe 0x3b4105829d0c9a) (w 0x155c31c868d0a6a 0x39a2049c0291b42 0x110420080ed0722 0xa429a863907aa)))) (q (q (q (w 0xfb40cc42158aae 0x18245ec86df08be 0x29c1ec821505a2 0x3a9400a800d1856) (w 0x82c14e864d0126 0x1a3400b853501da 0xa46d085570c72 0xa2049c0291fd2)) (q (w 0x24e049886902c2 0x29e5eb85af17a5 0x24a0ccc5bb10c9 0x24e0768029014e) (w 0x34c47f8d85092d 0x3222053c2d11256 0x1b0422081e7001a 0x342436f8a1f0bee))) (q (q (w 0x18e42ab8da11b72 0x20bc73485af10da 0x82c14e887510b6 0x1a3400b853501da) (w 0x24e01481670126 0x24a042c68d0109 0x2672049c02902c2 0x2e2a10ac093069a)) (q (w 0xd344ac8c530b76 0x8546dc8c1b1a12 0x24c076820b053a 0xde400a82b0842b) (w 0x22ec16c83831156 0x12441a683b904f2 0x3b4105829d0c9a 0x36842ab86390126)))))) (q (q (q (q (q (w 0x2e2451642698052 0x24c10a8269133a 0x5840cc42158d5e 0xa40768bd30052) (w 0xa20ccc02917ae 0x124442c42699fd2 0x9e62ab86390c9a 0x8ee79c823b1825)) (q (w 0x108c11d87990dbd 0x36846dc8d090482 0x82c14e864d0aae 0x24c014853501da) (w 0x664326849104d2 0x1154235423b842a 0x14d42968ac68563 0x82c14e86830162))) (q (q (w 0x385c1ee82790d3a 0x124415883b90c72 0x24c326823b0aae 0x9a46d080ed042a) (w 0x5342ae42d18052 0xd6c3d180371dee 0x2c434e82d108ba 0xee434182790d36)) (q (w 0x90424883a30562 0x5c14e864d1c2e 0x854105809301da 0x155c31c823b07ba) (w 0x2c601482691b42 0x11540fc827b0f35 0xa7434186a30bfe 0x155c1ec83dd0416)))) (q (q (q (w 0x53433f897e829b 0x85401f80930922 0x3400a80291b42 0x9a42ab80b104da) (w 0xa74076823b07ba 0x9ea058c64d0416 0x1a740fc802f0f0e 0x193413c80110bfe)) (q (w 0xf641ee8215002e 0x36842ab86390476 0x82c14e8db90052 0x2c4684837b01da) (w 0x9a468486df04d2 0xbe0148535042a 0x2c60498bcf0051 0x2dda0a6c4f713d5))) (q (q (w 0x29c01e42158daa 0x8ee27a8842814f 0x90646685af12f5 0xc62134c5af005d) (w 0xdb44038019083a 0x35420588f10c5e 0xa427a8be70e1e 0x9a47d681990c76)) (q (w 0xa45eb80ed0052 0x23742d789be84d3 0xbc04980ed04d2 0xa0451b8dc28127) (w 0x178c08a82ed01ce 0x138c341826500ea 0x904000855284d3 0xbc014853511f2))))) (q (q (q (q (w 0xa74326866b0126 0x66431b80ed0416 0x415c4b4426d8162 0x46f483e512ca) (w 0xa7405782411826 0x3472120c3270a02 0x9041cf810f0026 0x20247c28b2b05de)) (q (w 0x370c3a3874f153a 0xa4134811501ce 0xbc13280930ab2 0x1d455e834d007e) (w 0x2c431b866b04da 0x3b410581990c9a 0x10b41d18ef4807f 0x12da120c075021a))) (q (q (w 0x3d1c01a849909c6 0x43c17e862f1a3a 0x6140df8abf073e 0x156400b8241007e) (w 0x1d455e8093005e 0x2c431b866b04da 0x3b4105829d0c9a 0xa601490610332)) (q (w 0x2c40148f970079 0xbe46b8d228053 0x37542ff82470129 0xe8c61583c6806b) (w 0x24e0098a08807f 0x11ca058cf5311b9 0x21aa024c04900a6 0x644a940ed8fde)))) (q (q (q (w 0x13b480984dd021f 0x43e00e810e830b 0x6664598c0b1742 0x6fe2fa852b1635) (w 0x43a049c0190125 0x43a105c4e309ee 0x424a120c4df09e2 0x15e40d28f210442)) (q (w 0x19cc75c8dc2848f 0x9b64ef8cd884d3 0x1dfa13cc439021d 0x1e240c2427b85ee) (w 0x2532158c6d906ba 0x2f1c47a42d1978e 0xb66014894f12aa 0x256c0148805129d))) (q (q (w 0xb6448188ef0c02 0xb3c01e42d992aa 0x1db4317856c85fb 0x12fc26a890506e6) (w 0x277c5dd86930b9e 0x24643398b6f1002 0x243448988390fe6 0x18e472a8bc7007a)) (q (w 0xbec66c43198052 0x311c66d435d9216 0xb145ec803d0602 0x19cc1ae86510592) (w 0x4ac26a896e86bb 0xb142e88bd9007a 0x24644cf86510592 0x165c4cf435d86ba)))))))) (q (q (q (q (q (q (q (w 0xeca1c1c0291356 0xf245fa84210e12 0x1c942a0861f00ee 0x243449682c91cca) (w 0x1fc450183831e36 0x1e416c831906ba 0xd76014860109fa 0x25a4503832d10e9)) (q (w 0xb241628bd9007a 0xd7448989c10ca2 0xb2603c84fd0c02 0x3c6c1aeca0519b1) (w 0x19441628ca10707 0x213c424884710aa 0xa418c82c91072 0x1e416c84fd0c02))) (q (q (w 0x281c1b289628593 0xa440283271092 0x173218cc079007a 0x286c6628d630712) (w 0x3954014807707fe 0xb3c335862505fe 0x29742a0853f0c7a 0xb6427e83190723)) (q (w 0x180429c82c900f2 0x319409f82828633 0xf21dec2fb04ca 0x1bfc4ef83bd0722) (w 0x213c3c988091002 0xb6416483191382 0xb2603c84fd0c02 0x38642c185411989)))) (q (q (q (w 0xb244aa82c105a6 0x2004136894c8583 0x256c4818f1b178e 0x13f43008029129e) (w 0x1dc2c18cc484db 0xb4c337854105b3 0xb2403c826d0633 0x357c477426d8582)) (q (w 0x299468b4391807a 0xb3c31e8e550e4a 0xb3c3928902859f 0x9b417b803d0c7a) (w 0xb22136c2c100f2 0x201447742c98632 0x9b4164894f12b6 0x180401480790582))) (q (q (w 0xa4729426d943a 0x255440280788583 0x253c16988ef1d42 0x240c300895b0052) (w 0xb06160894d178e 0x2014164cdcb0079 0x165c31d87251216 0xb3e160802906ca)) (q (w 0xb3c71382d315ad 0x239a167c2c10d1a 0xb3e29a82cf143a 0x316c4238c0f1705) (w 0x1874436877b12e6 0xb4c48589610e4a 0x10fc47d431980ee 0x3b6407282d910be))))) (q (q (q (q (w 0x218403b82d317ba 0x9f42cb8319178e 0xc6216cc2d300f2 0xb6401e8e550b2e) (w 0x172c42342d980f2 0x39544ef859712c2 0x370401e83911002 0x9b42f482d9100a)) (q (w 0xb6603c86730582 0x21244ba8c5b10dd 0xa401e839105fe 0x2434655897485ff) (w 0x10b46438ee110de 0x160c5ee8c0f1ac6 0xa416981c100ee 0x2434384902e8383))) (q (q (w 0x39c0728dc30072 0x2f746b18ed91152 0x9f403b82d30052 0x135463287fb0e9e) (w 0xbfc17b81c11092 0x287403c82d912c6 0xb0400b8029059e 0x1d3c64082c881cb)) (q (w 0x25ec43a8c071012 0x1e472f8b971226 0x130a0e0c2d31d42 0x1c242f68235006e) (w 0x3b645ee80290c9e 0x320a01bc2d300ee 0xe44607874f190e 0x316c639884f1012)))) (q (q (q (w 0xb4c750807900ee 0x25ec6b181c112d2 0x21d413682c1006e 0x40ba072c01701ca) (w 0x10fc55b40398072 0x1ed402a887b198a 0xb4c03b8ed91ac6 0x70400680388383)) (q (w 0x39403b8bdd006e 0x9b43008029002e 0x13a44b340378582 0x193c22c86c48073) (w 0x233c80e88de81cb 0x8d618e888a8383 0x1244817800d1075 0xa40a1862513a6))) (q (q (w 0x7320a1ce2d06e6 0x282a136c0010e7a 0xb261da82c18052 0x11e2167c4f51ba1) (w 0xbfe25a82d98f02 0xc660148b731029 0xd9632784531781 0x349a0bdc3d902f5)) (q (w 0x187430c8ccd0a4a 0x5ee26f817a8723 0x2c6a1dfcda31261 0x195429586ad0846) (w 0x2b0c2eb877887ab 0x2dc05d8e7d0dd6 0x36d434a860d0cea 0x9941808e790fbe)))))) (q (q (q (q (q (w 0x1f744ef87e70dfe 0x1f7c2038be2816f 0x1f6c4ed8301016e 0xfb607389f68177) (w 0x3da200c0d515d5 0x28e4792868f0ac2 0xa9a07bc44913be 0x9407b860f13b2)) (q (w 0x20ac41680451bc2 0x28e43f3874f0996 0x19843ed89db0fba 0x3de65b803c808b) (w 0x10e421981471e8d 0xa9e46d82e11ae2 0x54c204844b14ed 0x14ec1f3820d066e))) (q (q (w 0x19cc5a382bd0fbe 0x29043ee89df0996 0x1f6c50183310fca 0x6720a9c50b0cc2) (w 0x1784272879f1802 0xf2c2b68b21005a 0x19141b985510aae 0x236c6b88729054e)) (q (w 0xcc61cc8e46841b 0x236a19bcb67005d 0x35ea1ccc8d30052 0x18bc1e183cb09ae) (w 0x19141b9847908ae 0x151c2058f7e880f 0x224c27480d506f2 0x5740ac8813106a)))) (q (q (q (w 0x10264658645119e 0x233a106c20d05c1 0x38401e441f82c2 0x1a3405882f701c3) (w 0x10d636c8b5e8843 0x1bb2069c0d30079 0x14a423f444185ee 0x9cc01e43dd87ba)) (q (w 0x26d413f896484e7 0xc26184803c8897 0xf20c6c18d0079 0xa5c01e42938526) (w 0xa6e14d803c852f 0xf214ac2950079 0xa6401e40db81b6 0xa46148803c8533))) (q (q (w 0xf206ec0dd0079 0x33c01e40c7818e 0x35e06b803c819f 0xf2071c0e30079) (w 0x190c01e445d8c7a 0x118e324803c88bf 0xf2234c6470079 0x64c01e42cd859a)) (q (w 0xb0e161803c8327 0xf2137c26f0079 0x65401e427184e2 0x66e0cd803c832b) (w 0x67216ac27d05a9 0x9f40d1419d84fa 0xc5613e83148347 0xf2189c27d0625))))) (q (q (q (q (w 0xc2c01e430d861a 0x11ae50d803c8617 0xf2239cb750079 0xc0c01e4477961e) (w 0x11fe58f803c8607 0xf2173c27d05cd 0x30d401e4491985a 0x12d63f4803c892f)) (q (w 0xf225bcb950079 0x311401e44c3964a 0x138e62e803c89bf 0xf227bcc050079) (w 0x30cc01e44f9985e 0x15362c9803c8a03 0xf22a8ca110079 0x3ab401e43ff87fe))) (q (q (w 0x156e74e803c8aa7 0x39ea2aecdd70079 0x246c01e456184fa 0x15ee3a5803c8aeb) (w 0xf22c4c58f0079 0x23fc01e458f90fa 0x16d6458803c8b27 0xf22e4cc090079)) (q (w 0x8f401e45cd9e02 0x176667f803c847b 0xf22f1c27d1b65 0x3a7c01e45ff9376) (w 0x180e536803c8c03 0xf2304cfed0079 0x3d2401e461f8ec6 0x190e60e803c8c7b)))) (q (q (q (w 0xf2323ca7b0079 0x3d7c01e46499f16 0x19de6cd803c8c9b 0x16a333c27d0ccd) (w 0x6c401e405b84fa 0x19fe661803c8363 0x1f822efc5df0079 0xdec01e468384fa)) (q (w 0x1a164d1803c86f7 0xf2347c7610079 0x5dc01e46919a2a 0x6e00d803c82ef) (w 0xf2065c0cb0079 0x3c01e46958d8e 0x1a6e13e8706801f 0xf21d6c3ad0079))) (q (q (w 0x19a401e44ab8956 0x57e0af803c8cd3 0xf213ec27d0ffd 0x14f401e45818b02) (w 0xd861b0803c8a7b 0xf21d7c3af0079 0x1bc401e42c5858a 0x1ab669b803c8d47)) (q (w 0xf2154c2a90079 0x10d401e46b18d62 0x25ac0148962807b 0x1aee2ab87a2886b) (w 0x1ad415e841304c1 0x60c54142618ce6 0x3447a54183817e 0x1384279810e8827))))))) (q (q (q (q (q (q (w 0x134405b866089e7 0x140c05d853a816f 0x1f942e28a41016e 0x2bc26886610fbe) (w 0x219a05bc301053a 0x44ba40bb8bfa 0x10cc13c45fd886a 0x302c81d854e84f3)) (q (w 0xb6235acbdf1f82 0x17c216cc4530c8a 0x378a2f8c39f1c36 0xe7c32c84990c5e) (w 0x1b162298ccc8d83 0x3662363c01707ad 0xd62372c3a11a52 0x1bb676480c9002e))) (q (q (w 0x1b9476480c90d8d 0xdb41178a510c2e 0x62117c4530872 0x661d084a11872) (w 0xd5c6cc810b078d 0x8bc22981d70dda 0x42e00b80c91d92 0x11e41ab81010031)) (q (w 0x32400b810b0c2e 0x42e11784531d92 0xdd41abc01706ad 0x11f430b81d708f6) (w 0x75e11784530216 0x147c40c80a90979 0x18645e081d7003a 0x8bc085847d0c2e)))) (q (q (q (w 0x3f4250410b88a6 0x42c27284d9003a 0x75e5be89a6803b 0x37ec1e28acd06a9) (w 0x26f42cb899b06e6 0xaa117c01708a6 0xdcc6fd83c5159a 0x2df4117402b88a6)) (q (w 0xac0eb80170056 0x33d41b2852317d2 0x114c00b810f04f2 0x7408584e509b2) (w 0x136c2758cf4803b 0x35c16682908057 0x75e11386608217 0x33aa0e6c0010399))) (q (q (w 0x2e742ca422f8bf6 0x1dec08182a886ab 0x185c313829686cb 0xdd61808c4686db) (w 0x214221cc5251581 0x17ac26345958f7e 0x14ce299814e8bd7 0xf5e06880c507ad)) (q (w 0x50a30bc637144d 0x59c42180d517ba 0x25fa313c95d1136 0x8ee17b82f50476) (w 0x1bec34e83fd1179 0x11ec312862f0cca 0x25741b9863b1bf6 0x241a1fec95d01b6))))) (q (q (q (q (w 0x1fec37f8db51cba 0x12fc2e7823b0256 0x18bc23c869d12fe 0x18ec82486651626) (w 0x8ee4ae83730ae2 0xf2c313854312e1 0xdcc33586650222 0x2ac37d411192ba)) (q (w 0x76431783cb078e 0x44413e838d1646 0xdcc33580b50476 0x381c0a140ab92ba) (w 0xff44ae889b0156 0x44631c901c8157 0x1ce44ee8b5110d1 0x25d42ce88cc8287))) (q (q (w 0xda11dc9730052 0x25d44b9823b0b36 0x25ea11dc97d0052 0x1944162427d8b42) (w 0xd761ae8edc858b 0x25d446685a312f5 0x11da1c6c97d0052 0x25fc40285891aaa)) (q (w 0x19ac48386db0c46 0x2f1c4bd89810cde 0x18e41c682d31aca 0x25f401489750476) (w 0x132c3aa84408477 0x8ec57d8970871b 0xbdc2338e6c8477 0xa521fec4cb0882)))) (q (q (q (w 0xa52233c30d01a6 0x34c08e447784e6 0x44c06988428a87 0x21a42c48d5502b2) (w 0x1ab42ba81088c4f 0x42402981e08213 0x6542c48d550c4e 0x23342dc897a8213)) (q (w 0x45a084c23b0212 0x13443ef458981a6 0x189e06a8dfa89a3 0x38b400b89d31065) (w 0x13ee1f884fa8ccb 0xf1c1f984190125 0x18bc1b986450ada 0x38b400b89d308aa))) (q (q (w 0x331c08740938cca 0xdcc0a384e51cde 0x38b414680630eda 0x51e3228093112a) (w 0xf1412084ad09f5 0x4041d083310936 0x644043433180c6 0xbac81581df011e)) (q (w 0x1b8c18a82d70682 0x12b425884af0c62 0x14422289791642 0x38041f884fb00ae) (w 0x1dbc1cb8923078e 0x124400b865f0e52 0x51c19880630976 0x191444a8e2d051a)))))) (q (q (q (q (q (w 0xdcc04986270eda 0xb5e5a98fba810f 0xb6e16b82db1f75 0xb6c56b86e305ad) (w 0x51c20c824112f2 0xfc404383730c4e 0x18c1e380930eda 0x191444a8e2d051a)) (q (w 0x18c1e583730126 0x22541b98e2d051a 0x25f2043c0930c8a 0x24e32284610156) (w 0x2ae4ef8d430ae1 0x4042066c0cd18d1 0x742ed42d78a6a 0xa9c1b989c885b7))) (q (q (w 0x197c10685db1ae2 0x1f2c16d88cd04fe 0x216c003841e841b 0x1e10688db0c9e) (w 0xc62153c1011c19 0x7446f85250db2 0x83446d8bd3119e 0x2344210835c85b7)) (q (w 0x216c17f8d0b065a 0xa446985230a3e 0xb6c00e88dd08a6 0x1c5e988cf11b2) (w 0xb6e10688db0c76 0xb6c37384e901d1 0x2f4c4678a2f0cd6 0x18ec43f864f000e)))) (q (q (q (w 0x1512003c20d11b6 0x165c46842db84f2 0x234c23088d90812 0x83446d85350052) (w 0x852175c7cb10b6 0x59c6b642158c96 0xc5613c854e85ff 0x18ec36d84e702f6)) (q (w 0x5ee043820d11b6 0xbac00386af0a59 0x1b541fb431982f6 0x83446d831911be) (w 0x178c33383428663 0x185c28a8d6901aa 0x237c36a833105fe 0xa40bd88cf0632))) (q (q (w 0x1d920bdc20d11b6 0x232410688db0052 0x11420bdc8d902f6 0x27e46da8281077a) (w 0x1d3c37f89df162e 0x20244008803035e 0xea433982bd163a 0x1c466846111be)) (q (w 0xa446982eb09fa 0x237410688db05ee 0x4074461826502f6 0x233c31d834707ee) (w 0x1e10688db17a6 0x101a0bdccbb2079 0x233c003853f0a82 0x2362003c2eb17a6))))) (q (q (q (q (w 0x236c01488d30b2e 0x168446442bd841a 0x236415e88d1000e 0x83446d802911a6) (w 0x8362bc8a0a800f 0x294c0698d5d1499 0x2f1c46188051c16 0x319426a88350cbe)) (q (w 0x232c78d880113be 0x1a52106c20d000e 0xbdc52980d31b0a 0x834058c2ed0162) (w 0x8362cf88db0d1a 0x3be2133c2ef04cd 0x20d43d980e50876 0x370c3c6881301ce))) (q (q (w 0x20243a786ff02d2 0xdec46183a91b02 0x3b8470a88cf0596 0x167c46d864f1416) (w 0x8340e688dd119a 0x1c465887f0bd2 0x39646c86af0af2 0x3c541ee8aa71e8d)) (q (w 0x204c28d85250caa 0x29dc82d8932841b 0x149419a820c857b 0x237c5e988cf0af2) (w 0xb2446d420d81ca 0xb2600388cb0182 0x2334060811111b5 0x237c5e988cf041a)))) (q (q (q (w 0x39600388cb01ca 0x2caa106c3fd1a8d 0xa417042eb840a 0xf7a17fc0e511a6) (w 0xff44ed882b090e 0xb5c3ee87db1472 0x112406088cf0cc2 0xa446d88cd039a)) (q (w 0x41216bc0071196 0xf0c3cf8d1f06de 0x2d9c13c802f0342 0xe7c32c855710fe) (w 0x545f78d1e820b 0x1c8c22240158cb2 0xf1c21d841d005a 0x68218cc3771a46))) (q (q (w 0xc643cf803f1102 0x33ac32c8557002a 0x1f2a00ac105073e 0x234c17f82d7020a) (w 0x116424c40e581ca 0x541cf865909fa 0x5601482e101ca 0x1d9204fc09f10b5)) (q (w 0x204a00ac8d9002a 0x142c4678f1502ba 0x2324072885b09fa 0x2f4c0e04105802a) (w 0xf2c57f8cf485af 0x18742b9802d078e 0x21fc1bb84590c5e 0xe84080849a85ff))))))))) (q (q (q (q (q (q (q (q (w 0x21fc22d82ff06b6 0x19da17fc0e509fa 0x12f40a082990c62 0x6c0408f470d0e) (w 0x39427e84690336 0x33340688daf06ee 0x3f43cf806f01ce 0xc9432a8e2113fe)) (q (w 0x39427e877b1186 0xbfc08288df10b6 0xb5a00dc85b1ede 0x41400d88db0c72) (w 0x6c00a88c88037 0x30486688ce802b 0x232c00a88cd01ca 0x444467401b800e))) (q (q (w 0x6e00d88db17a6 0x233400d8f9911bd 0x73200ac0e5002a 0x3a040e6401b98b6) (w 0xd9404f88c28103 0x231446a87a105ee 0x5425f80071196 0xb0446d409f8a46)) (q (w 0x148c1d38d8f013e 0x13747a384ef11ba 0x27e7ac801509da 0x3d1c21c86d905c1) (w 0x237c00a84ed09ba 0x3d6416488cd013e 0x1044fb409f9192 0x27c3e540419672)))) (q (q (q (w 0x39628781cc813f 0x20044ef80b118c9 0x400a84bf16de 0x704339802911a6) (w 0x233c06088db0c72 0x1c46581cd17a6 0x28e44ef879c8163 0xea2082c1cd0892)) (q (w 0x41440089e5178e 0xed400a84bf0ab2 0x234c0e68673203a 0x2c4289850d0052) (w 0x236c31c809f0382 0x233c00388cb0182 0x3852003c8d917a6 0x13747a340b18c9e))) (q (q (w 0x2f4c467801509da 0x1e7c1bb8e1a820b 0x33d421984a101fa 0x3d6427684dd020a) (w 0x233c00388cd025a 0x21fc00a809f17a6 0x39b42b38d56800f 0x277c26582f70256)) (q (w 0x35c42cb8398802b 0x1e46c800711a2 0x2a144e885030089 0x28e441687db13b6) (w 0x1160e686610fba 0x149436b877105b5 0x38741738010813f 0x223c0148f3c8023))))) (q (q (q (q (w 0x50628f888e820b 0x21da0cdc41d2099 0x56405d41c18fde 0xb260208f208583) (w 0x27dc38f83231551 0x994002809b0452 0x26e2db8510800b 0xfa423d88ad0551)) (q (w 0x8a61d780db08d6 0xaa63528cbf0d4d 0xb5e66c8a0518e5 0x1a094c1290935) (w 0x19d445b42db8c02 0xbfe193822685c3 0x7ac53043198cc2 0x44c043318666))) (q (q (w 0x58405d433392de 0x163481b8590866b 0xd0e1fe896e8683 0x198430686f90fb9) (w 0x30448343479b8a 0xc421aec909120a 0x16844d34311873e 0x112417b80ea86cb)) (q (w 0x131c1ca83b081d7 0x319417087790abe 0x3c941748b2b1776 0xbdc3398a9d13be) (w 0x2e405f82650892 0x10bc04683ba85c3 0x1c5c3bc8ec702d6 0x296c0ff850d090a)))) (q (q (q (w 0x20041a58dc31ec6 0x1d6c3a387730f22 0xbdc05f80b905c2 0x3ac33987010892) (w 0x198a046cb19013a 0x3c3c2368bbb040e 0x2acc3ad87fb0f82 0x1d0454e86ff0e62)) (q (w 0x36d409984c509a6 0x19cc58c808d0882 0x207a046c44905ee 0x8ea04ec81d0002) (w 0x147433041338cbe 0x7fe0f2800682d7 0x81e1fc83f30789 0xb8630d86310529))) (q (q (w 0x309a0cac195000d 0xa52174c81b187a 0xa5a1cac61d0c66 0x1a621cbc0c704e6) (w 0x31c23b43999972 0xea62c98828874f 0xec607e81011279 0x4640268395093d)) (q (w 0x20ac0e643958202 0x474016828c8777 0x2dac4e2402d9b0a 0x18603080068787) (w 0xdd21e2c26f02e5 0x3f444443758ce6 0x168448643df8052 0x242c043890287d3)))))) (q (q (q (q (q (w 0xdc2d7800687e3 0x7860f08006806f 0xe6624181750731 0x88e3a782231671) (w 0x138a203ca991c95 0x2512204c1030586 0x36bc02084198046 0x10860148974883f)) (q (w 0x10be2d085b7134d 0x3c4415b81b30605 0x238221cc83104de 0x3ec11f886300f6) (w 0x10e460682b701fe 0xc0c3af84e3047f 0xb0c32b826f0612 0x21b42d883488877))) (q (q (w 0x9bc21d829508d2 0x10ee069880d0586 0x5dc1818ab1047d 0x21dc22e8427096e) (w 0x20bc40680d30876 0x5c32b826f0586 0x8fe0b3816102d2 0xc2403e8d8d0a65)) (q (w 0x6340f2407d83e6 0x79603982c304ba 0x564184c59310c5 0x79427180fb0d0a) (w 0x1652213c0170586 0x6c40c9884508fe 0x109c14680d70b92 0x79420484e301f6)))) (q (q (q (w 0x1a14161823f002e 0x10e42ca815a8363 0x11fc7da81030566 0x1724036810b0226) (w 0x195c13780d70326 0x31c08b410b8586 0xb0c08581f101f6 0x564406410b8d0a)) (q (w 0x6c4085815b82c6 0x33c42ff410b802e 0xb0c32b81b1847a 0x3fc07d830883cb) (w 0x58c0ac880d03ca 0x21b20f8c10b0586 0x218c2ec82b38b3a 0x21bc0f280ff01f6))) (q (q (w 0xea449e41e5800e 0x22b444987b08613 0xea607d80ff003e 0xea42c983611039) (w 0x10261618a6b023a 0x30440f85930f8d 0xb0c34883090812 0x102607d80ff0206)) (q (w 0x7c40f2815d002e 0x2f346cf44278216 0x19c5588c0d056e 0x1f54069807b00fa) (w 0x3ec21388451042 0x5c32b826f01fe 0x7c40f2815d0586 0x42c0d8823f0216))))) (q (q (q (q (w 0x53a03ec6570586 0xb430440cb8196 0x5c16180d30726 0x42e07d807d04de) (w 0x6c60ac815d0811 0x218c0b185931019 0x5c0d841e5905e 0xb0c0b980fb03ca)) (q (w 0x6c603e826f0216 0x6c40f2d0611615 0x39a410e410b8216 0x7c616185888363) (w 0x87606b80c71461 0xb0c0b981f1022e 0x1f6137807d0216 0x42e43380c110d1))) (q (q (w 0x218c0b180671019 0x19c4054173905e 0x5cc0ac815d003e 0x45c6c2811d01f6) (w 0x19440ad8594803f 0x46c15d866900ba 0x36c10e80ff1806 0x7e161826f003e)) (q (w 0x207c41480c11039 0x56e2248b8080bb 0x18245bd81d11079 0x8f414d82bb08d2) (w 0x5c161826f09be 0x7c400f417381a6 0x21dc0ae830883a3 0x117427b828c83e3)))) (q (q (q (w 0xea210ec2c304de 0x42a11ec7370182 0x19c1b0805d02ba 0x3ec10e81f1047a) (w 0xb0c0e8810301fe 0x47400f8131002e 0x7e161801f01a6 0x6c2085cc8b0fa9)) (q (w 0x3fc07d810b0b26 0x137a085c01f0586 0x57a098c45d0ca2 0x257c19d897102b6) (w 0x74600f886a82b7 0x45a0f8c0d320c1 0x7440f882c30216 0x261454f897083a3))) (q (q (w 0x196c32e894b0cc2 0x4c40b98075131a 0x21144c880d30226 0x7440ac81610362) (w 0x1f4161801f0216 0x14a4295810e803f 0x42e1ec814c80fb 0x282098c1cd0895)) (q (w 0x1fb42fe40a18c6e 0x5ce16183c4829b 0x6fa0e8c02920bd 0x19541ee41bf8ca6) (w 0x8762748f1483e3 0x104a11ec52b0d81 0x18dc10a423f80ce 0xa6e22f8466842b))))))) (q (q (q (q (q (q (w 0x14f2184c78f0399 0xb2c1f0433b8586 0xe4e1fa81cc86c3 0x3c4a0f3c01703cd) (w 0xa444c43a98b7e 0xf660148568878b 0x7321eec2f70cfd 0x16fc67b42898512)) (q (w 0xd06329834087c3 0x19bc169c2d3000d 0x97612e800687eb 0x1a0c6c18d000d) (w 0x1cc00341d383a6 0x1de03b800680e7 0x1a036c06d000d 0x17c003406980d2))) (q (q (w 0x196032800680bf 0x1a0c9c193000d 0x6cc00342c7858e 0x6d60da80068367) (w 0x1a0dbc1b7000d 0x6ec00341bd837a 0x6460c880068377 0x1a0cbc197000d)) (q (w 0x764003407180e2 0x6e60dc800683b3 0x1a166c2cd000d 0x77400342fd85fa) (w 0x76e0ed800683bb 0x1a0f1c1e3000d 0x72c0e2400783be 0x71e0e581c6838b)))) (q (q (q (w 0x6720cfc1cb033d 0x72c12f419d8396 0x72e0e582d483bf 0x97e23481950ae5) (w 0x15cc10dc21b0339 0x15b216ac6390df6 0x19aa10dc5730436 0x18e4327840985a6)) (q (w 0xb561bd82d50827 0x1ea4213c077078d 0x170a1abc35906ae 0xd6614386610c1e) (w 0xb1c0368a170519 0x10ee03b81e28873 0x1116163807703c1 0x112e32e82c71dad))) (q (q (w 0x1ec11f810b0701 0x62a1c0c3b101fa 0x1bbc07c87190006 0x3d4417782f30de6) (w 0xa940d78283050a 0x1d3c13282a30016 0x132c09540038dfe 0x65c1bb8fb281f3)) (q (w 0x5062918140850b 0x1894049827d1291 0x25f4014897508f2 0x24e322837909ca) (w 0x9f64bd85b71291 0x135c57f835b1392 0xde423c862f08ae 0x105c049864502fa))))) (q (q (q (q (w 0x24e27283790c8a 0x5f60f68af70e65 0x11e04c80470129 0x3b6408d80ff0519) (w 0xc6c318813c812b 0x19e407382b50576 0x280c4ed865b0376 0x254030828c827b)) (q (w 0x105e13f89468547 0x46a228c4d9021d 0x35e433d445580e6 0x115e081811b022e) (w 0x27b42a344679832 0x684691828c88db 0x33ac2ab85fb083a 0x374220ec39f0cb2))) (q (q (w 0x13842c24477982e 0x11ee36284771a8a 0x11fe07f80fb0519 0x285c543833d038d) (w 0x18c146817504ee 0x40c08c806f00ee 0x8f46a28406838f 0x167c03b8985073e)) (q (w 0x6ec22542778b72 0x101e2db894a867b 0xc945a88a671b11 0x263c0d5886b0897) (w 0x2f1c36a89091316 0x26143258b5306f6 0x260a242c98d0052 0xa44c284850b3a)))) (q (q (q (w 0x293c7bb4485931a 0x19414644878232 0x18bc2b7406580e2 0x3a2257c47d0d36) (w 0x192c56b8b53069a 0xd361698ad681d3 0x6f429844b78c96 0x64c1d744bd8746)) (q (w 0x131e036811c875f 0x1b42e344d7851a 0x155c0cb8bb689b3 0x137e17e866a89bb) (w 0x40c12d81bb1589 0x5d420e425b858e 0x125a271c98509c3 0x3b9404a449786fe))) (q (q (w 0x13ee0ca858e89db 0x142e06b81930521 0x137a286c6a108d5 0x5fc00344df88ba) (w 0x18bc10d450f834a 0x10e60dd84388437 0x15341398195052d 0x252a289c463059a)) (q (w 0x262c01489850b42 0x3b607689908a2b 0x56c422451b896e 0x7820adc0b501a6) (w 0x78a0e4c1ff0392 0xaee15a82bb0be6 0x9d415a81b30401 0x73213acad31562)))))) (q (q (q (q (q (w 0x262a046c327011a 0x40bc1bb89830b2e 0xa44c28483001a 0x347228ec51500ee) (w 0x2f1c0dc8e5f1456 0x722296c0770052 0xa40f0852d1806 0x27ea299c07705a6)) (q (w 0x83c0d184df02b6 0x15c02a81e30232 0xa468e83890766 0x15e299807705a6) (w 0x15c5ec864b01d9 0x147416989090a36 0xaea02bc4830a2a 0x15c3288c870a5a))) (q (q (w 0x145403b851d0a66 0x15e241889f05a6 0x15c076c5a31315 0x1f6a02bc029130a) (w 0x21744c7866105ca 0x56e02b898d0906 0xb3432982e10b21 0x6b40d3838b130a)) (q (w 0x3cc5d586b3034a 0x1f9c3ed874f10d6 0x56c4c883230cc2 0x42120d1c057131a) (w 0xb0c137829508d2 0x44a0d3c057131a 0x208407382cd00e6 0xd2c0b182250496)))) (q (q (q (w 0x2422089c75d0e9e 0x9b20b1c1a70346 0x34c4af88451a92 0x15c4c680b501b6) (w 0x198408987e68347 0x211400f89090646 0x68c0b182ed0606 0x15c4c68221113e)) (q (w 0x34fc1118f4e8227 0x5c4020834b1976 0x1d3c3ae832304ca 0x6ec0f141638dfe) (w 0x6e45228274834f 0x7fc0f18191032e 0x69c4c285991306 0x924126882100e6))) (q (q (w 0x21aa0d3c2c7113e 0x69c0d6c34b0652 0x19843f3875d05ee 0x69c12581ac834f) (w 0x1f9c3ae81631212 0x249c089866105ee 0x120c42e898f130e 0x56c4c88057131a)) (q (w 0x69e043894a8227 0x9e013802514dd 0x6b6245840d0911 0x88e02b83631319) (w 0x5f40f6815513e1 0x1f6c4ed875d1312 0x1bfc6f382871b52 0x17542e986610fce))))) (q (q (q (q (w 0x6ec6ba415586b2 0xd64303815482fb 0x44c0ad8987124e 0x120c42e898f1316) (w 0x7fa089c057131a 0x1cc1248909058e 0x5564c582591042 0x1c6411a804102f5)) (q (w 0x9943f580230316 0x261c493820502aa 0x1f9c37f874f05ee 0x120c42e898f0cc2) (w 0x44c0bf8057131a 0x24e44c641558446 0x39c521417b80ae 0x288413a86710c1a))) (q (q (w 0x3c20f6c6570406 0x3ec3ea886b0042 0x1b2a078c98701fe 0x18b40dd86cd1b3a) (w 0x9d454382b503de 0x195c16381ed01e2 0x262418d817b1212 0x276c111811302aa)) (q (w 0x1f743ed875d13be 0x264444f86610fce 0x1b8c4c5898f02b6 0x15c241898d10ba) (w 0x98c207866081e3 0xb342ba82971212 0x68c02b898d032a 0x16e44c180f108d2)))) (q (q (q (w 0x16ac02b898d1316 0x15e02b898d1316 0x772078c2bb03c1 0x2c8a07fc2b7046e) (w 0x44e31d83730436 0x261453185a5034d 0x26cc04388b482ab 0x221c16e82a882b7)) (q (w 0x352c146417b867e 0x68e22d8a3513a6 0x69e27584db021d 0x4c57183f31bb9) (w 0x79c3bd8c250a8a 0x69c5bb861d10e6 0x149400b8655037e 0x3a4c0d1817a8027))) (q (q (w 0xf543fc82450d02 0x111c14f81a70852 0x5c04f802b0a4a 0x6445c9402b90e6) (w 0x1a2408785f70402 0x1b3414586cf0c32 0x114204fc557002e 0x5ee2da847d08de)) (q (w 0x43a0c8c527021d 0x1b414641a38a42 0x63423941a780c2 0x3ec0638176837f) (w 0xb3427b82a2818f 0x64c14b417784de 0x6e4083866883bb 0xc2c0df41078e26)))))))) (q (q (q (q (q (q (w 0x25c20dcc45f0e26 0x31c0bb41bf80ae 0x5de163865708d2 0x4220f6c2c71dd9) (w 0x18408d4109859a 0x43a101c28d0202 0x11c04b807f0112 0x10f421b810e812f)) (q (w 0x16944a44097812e 0x3b642f68c8a840b 0x7b4835421b981e 0x1aa2111c32100ee) (w 0x1874087820b040e 0xbb424d849f0a56 0x3446da8611082a 0x197c05a810d018a))) (q (q (w 0x376a103c655002e 0x197c341886f01ce 0x376c43a420b853a 0x82c341859f01ce) (w 0xa7432f821b040e 0xf0433087e70dfe 0x2e445be8077041a 0x19843f386ff0f1a)) (q (w 0x82e13b898a840f 0x81e1908223040e 0xa12015c6d70055 0xa3c1ab8b9101a2) (w 0xac5be83c1025a 0x1a2c03b8017076a 0x25a2103c321040e 0x88e4b1821b8b3e)))) (q (q (q (w 0x8340e64207840e 0x26a2112c98b12f6 0x167c4c2814d041a 0x8961038b7d044a) (w 0x1dc1638c0f0129 0x8de0ac8594812b 0x304122c59f12f5 0x81e10382250fae)) (q (w 0x1f9c3a78c8110cd 0x1f7429b8e78844b 0x9362eb812a8497 0x254136ca910b29) (w 0x92c19742758cbe 0x1f6c4ed874f0572 0x1fac6d4802304ca 0x92e33087e70dfe))) (q (q (w 0x88a112c2250cc1 0x14a40874207840e 0x3dc0d984c28447 0x2b4c3af8721056e) (w 0x195413787130372 0x64c14640f788be 0xb3408080fd0392 0x71c19d842c8373)) (q (w 0x1c4c32a807702ee 0xb340dc811a82ef 0x6cc18141b980ee 0x9bc0ca82db01fe) (w 0x5dc0dc40ff8e26 0x5de1038321002e 0x18240f081b50391 0x1fb20d9c077059a))))) (q (q (q (q (w 0x6ca0dcc001048a 0x6ce5be8195002e 0x5c0d9865701fd 0xd7c05540ff96fa) (w 0xbec330816b0fba 0xee407f8b9109aa 0xc845be81950372 0x25ca055c177040e)) (q (w 0x9402240ff8b32 0x5de14483bb105a 0x6ce03b82cd0a85 0x219c5cd82070642) (w 0x58458140ab8156 0x71c545894a838f 0x8340e68afa838f 0xb1c21c80f0840f))) (q (q (w 0x155c0bc81bb0206 0x15416380f082f3 0x155c6ba83411856 0x15ca122c1bb0ca6) (w 0x3144308861d06fa 0x4e36b801284ef 0x9dc0738ca713ed 0x1f9c0f3874f032e)) (q (w 0x149456d85b70cc2 0x2ac2ab852f038e 0x27dc1928874850f 0x65c13b874f01ce) (w 0x244c33081e70fce 0x2ac2ab852f050e 0x9f451e81c70a4a 0x32ca13bc1c70182)))) (q (q (q (w 0x6ec2928103058e 0x9f40e382770156 0xe620e3c1c70182 0xe7c03b842706ee) (w 0x1aea13bce99037a 0x2a64087427d832e 0xe7c03b8d45047a 0xa5605581c7050f)) (q (w 0x81e14a8207037d 0x3d0405c80bf026d 0x112441683bb01f2 0x277c51c8973039a) (w 0x1c744bd41378fba 0x324409b85ab002a 0x6fc10386610fba 0x4de14a81c7076a))) (q (q (w 0x78c107875f02c9 0x6ec03b82c7088a 0x2ac0e3813702cb 0x1241ad4137802e) (w 0xc4461d802f08b6 0x1f32024cb67073e 0x1f32103c7710f32 0x2b4054836f14b2)) (q (w 0x1a6c08a828d0ae2 0x2d40bf8185050a 0x37cc3f582810f7e 0x5941ae826500ee) (w 0x81c1dc82f70a6a 0x4dc02485571bc6 0x2a600b80ab038e 0x5c0ac8ef50f7d)))))) (q (q (q (q (q (w 0x12403b80c110d2 0x2b605583a3002e 0x65c7d9810d03c1 0x27dc1928adf06ee) (w 0x1ce44ee80ad01ce 0x194c2c883a30152 0x5941ae80770182 0x155c6f182070a6a)) (q (w 0x2ac09b80170092 0x50c05440ad838e 0x30405681a5037a 0x12429a816506ba) (w 0x5c05581c7026e 0x2b62d589728153 0x71c024897b0152 0x4dc06080170156))) (q (q (w 0x3aec34f82908153 0x117c2ab81950ade 0x8042fb8ed2826f 0xb84138818d051a) (w 0xa6c32686430a16 0xb34329830d01a6 0x57c07b8fef0287 0x3de05480ab002e)) (q (w 0xa420c6c26f0679 0x15cc75d83f919c6 0x155c0ca84690ade 0xb340c68c99038f) (w 0x3dc05480ab0d1a 0x173c1af834681ef 0x654234856f0ae6 0xa1c07b418d8aae)))) (q (q (q (w 0x88c31e40f78156 0x4dc2978ebb166a 0x4de22f8557032a 0x28f2103c2710525) (w 0xb34143815f026e 0x3dc14e80a90156 0x6341438a3c826f 0x4dc26580a90156)) (q (w 0x14a419f828a841f 0x179408781ef03e6 0x15bc12f852f07f2 0x2ac2ab819508d2) (w 0x1a34371829d0152 0xedc07b865f026e 0xa1c107898b1296 0x50c57740f78156))) (q (q (w 0x2ac00b81cd0772 0x28f209bc0f70152 0x32420a1c4cb031a 0x113c02241ef831a) (w 0x20b40128167150a 0x5da107c9730776 0x2d0c51c897b02ce 0x1a3426587dd13be)) (q (w 0x276c5a1820f0b56 0x1f743ed8a3913be 0x132c346818d0cc2 0x59405781ef076a) (w 0x5c09b84cb0286 0x6fc07b80a90156 0xcd41dc40f781ee 0x79c06b84c6826f))))) (q (q (q (w 0x2a40558525059a 0x2a4084414381ee 0x25ec05680f70182 0x2a607b80c10286) (w 0x8d438240ad9996 0x1f9c3a780c3083e 0x61c00280230cc2 0x13402a80f0800b)) (q (w 0x194c2ab8d750682 0x59435f40c38376 0x2ac0548969002e 0x5c02486be81e3) (w 0x3de05680a90156 0x25a407b822512b9 0x3c605480f1120a 0x3de4a385b712d1))) (q (w 0x2ac05680170092 0x2a407b41438152 0x197c0d9826c81ef 0x50c05680f101ee) (w 0x2b62dc80a98152 0x2a41b1816110ea 0x3de2d389a481e3 0xa1c0a90b72)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,4828255632321293287693527225937042374251577374),(2,3456780220052176321173337799168462800896098325),(3,792724804889280552),(4,8744783632612264747156),(5,767548819398283230912360726549),(7,127008962437172),(8,5132058769976014962597928430387253),(9,1148557008704381143),(10,15385147562959034818613),(11,163),(12,8302003219252859027591),(13,572004987136368669),(14,123709488275657),(15,1499188),(19,1387146622072692741),(20,2040039),(21,1148557008301646025),(22,101166143930514),(23,1013429776416292997),(24,8154397711225463095432),(25,139649050722388),(26,9372022464118428672140),(27,1121520009857507400),(28,1099002018432000147),(29,1108009218089869462),(30,1148554810687758388),(31,9076838540037326405767),(32,1396149973036736519),(33,25692293347692855668432917),(34,11053788203854989386998679155318668750030037549060),(35,936845489248239751),(36,9408879932815282086050),(39,7674773372954643406984),(43,15033172055),(45,9372085527150213128245),(46,9150598488138068394000),(47,79723788034088),(48,9195020328),(50,110510717607976),(52,79723788017704),(53,112713431916677),(54,9195003944),(56,110510113595432),(57,9731907624),(59,13490004008),(60,138555177050236),(62,140202699579596),(64,47834460495901),(66,38388006963242140734758953),(67,15369674953),(70,314468809722822692427899789365),(73,1031448024021835862),(74,110513200799784),(75,68010120926458884253614215),(77,139096341798985),(78,1139528367697166352),(79,5192928282312324505978817224359976),(80,1121531012490166312),(82,69823915677937124003561619),(83,9187446908948635852852),(84,140201960611880),(85,1148544363044741160),(86,140201960611953),(87,1491011),(88,139104932864215),(89,67),(91,309521583406448604964677025821),(93,139102583947294),(96,123703179010133),(97,631419243951199351076136869928),(99,9076897063741529677876),(101,8117414155483207483444),(102,1031441426146369683),(103,117107988783156),(105,10537312308),(107,10000310324),(109,14295408692),(110,86321663090740),(111,1031445275242373253),(112,117108525670452),(113,117107988668468),(114,4685909891720541560860),(116,1148554809546342496),(117,2576175536713327825012629216600095),(118,123152215310377),(120,140202766663801),(123,126451958284329),(124,14020088505352818696245),(127,1026938370905661526),(130,981897982155620454),(131,968374534258720808),(132,1031441968183803944),(133,9334975825542240157836),(135,14631420108),(136,140204444524769),(137,616563358684819084082625814569),(144,69790189732680891728546416555546869778),(145,1148541615004549232),(148,557140121105158536192842768534),(149,1711436585126035509),(150,1031448024156020871),(151,16711622708),(152,68177841971287),(153,16711860310),(154,12214255645),(155,117661972267105),(156,64987621964039613358063668),(157,1031442526463230085),(158,1022608294705032899583736995880),(160,9150598493086072537208),(161,140203169316985),(163,125909182619849),(166,1139537163924963430),(168,124826092151012864009953303),(169,314474553374939047716318625823),(170,1035951073892704352),(171,11363757346091440709661),(173,1135033564229763193),(175,16912449588),(177,1072088113765389845125679980591),(181,4612231004565539422268),(182,1153061707440685271),(183,7181353014),(184,15975159623998408925225),(185,127005875036212),(186,127008023060627),(188,9076838541687533264936),(189,4949465080691734459407731002490932),(190,1040457421293019176),(192,1278064),(193,4464494902046164852741),(194,123709890871453),(196,589386673847065438610858651662851745628200),(197,10773348923201055662084),(198,571997513765249629089186611240),(199,17046831230),(200,1148541615004664012),(201,90718635196456),(202,125905154768936),(203,125905155432488),(204,9445746396616157536401),(205,1108012517094465743),(206,774709854475821097),(207,1026915284114505769),(208,9076838540037796208775),(209,1148541615004565708),(211,9799016488),(214,1540278906820091926),(216,1835152),(217,110511455109160),(218,96218475716648),(219,127005338427432),(220,1139537163924217941),(221,127005875298344),(222,127004801294376),(223,15034138720),(224,1116962534630023223),(226,819750800901324841),(227,623991603715478062227486310440),(228,69520023849405603923410984),(229,1116994424627699753),(230,8322211925),(231,8449622212787215507604),(232,1139547601768284214),(233,101716705206312),(234,1121517267924459716),(235,38388007003774538119364661),(236,101715899654184),(237,6789194543930004275240),(238,73751264200033611230380072),(239,97318457409577),(240,828753601908244520),(241,828759099600601128),(242,1835164),(243,127008492937348),(245,4686036011199792324653),(246,118209782022184),(248,1148544363515273416),(250,123153423327328),(251,114362699358279),(253,1860039978256883743),(254,38388006967745190941876265),(255,828759099466383400),(256,102266259734690),(257,968375084753387560),(258,963880279541080150),(259,9002857887516893413428),(261,9408848402119392174176),(262,8449171802239359688757),(265,15436677161),(266,9408979025201693687970),(269,116556353560660),(270,8302034749398053003409),(271,9664593951),(275,113945944534679554886189109),(276,990909028292116532),(277,1052364497245899770231578312751),(279,9371986446866886279369),(280,7748194943147316844747545991725117),(281,139102448910423),(283,9150598488138068492319),(285,14362280022),(286,1148544913002586313),(287,882795697455374469),(288,139103053717710),(289,860283745827127432),(290,77077544427636639535652904),(291,42207978910930183645245055336236507142),(293,1393961289188053105859464005609480861214031900),(294,14020088501504192389173),(298,139104932864183),(301,1040449724912951336),(302,97318390079528),(304,519972560685190730473846523740230540312606),(307,169328750534676),(308,4686036005152478371862),(309,15385156547615750807578),(311,12282388532),(312,12550823988),(313,12013690932),(314,557137703032095317756838838312),(315,1040457422434017320),(316,123709689569481),(317,4686036006801745813524),(318,9003051565391755124776),(319,139102516093015),(322,76170776149812295070949416),(324,4464616519029595217992),(326,9798992004),(327,68725181423645),(328,846777896022474804),(331,9002839868169239298100),(332,9002857882567748780084),(336,7637857377803532640389),(339,1108003719927685255),(341,14093884489946423337022),(342,8707894651365021622478),(343,1945624866401779772),(344,1148554809278275741),(345,125351238115358),(350,170161290184051369954878238237849739968556),(351,136352864600105),(352,139102583947293),(353,12416639028),(354,16711606324),(355,12416639016),(356,421967749321867146498696024031951474458663),(358,12415565864),(359,1139527817203261573),(360,1121506270659772488),(361,16711622696),(362,9187509997281268498564),(363,38388006967745192753856543),(364,8449599697538193727694),(367,117110337675400),(371,100067571884085),(372,7933000780483373506601),(373,11363464595622852960301),(376,563016480049291317),(380,1157563659411448032),(382,136901613223976),(383,113945944534679554886131765),(385,851275997957562420),(386,16644178040),(387,1139514621251829917),(388,38387158345452511361024053),(390,139100905775156),(391,8121016350),(393,1135011022429847605),(394,1153045214430707913),(396,38388007003774538119307317),(399,5030347102987121300250046490927157),(400,15436677241),(405,9445872501804441968840),(408,1000293939749591038855433609269),(409,1144053407936053374),(410,139102583947361),(411,8523409190180961697925),(412,1139536058171293783),(417,1032518768003116296376062582837),(418,1148554810553540792),(420,828743700128710672),(422,136905708314664),(423,262473514794756239832910438404),(424,123625283051928447866822660),(425,11400659863431501299765),(426,628947897418293168175584895142),(430,7896161326732369723446),(432,9187437916043837841521),(434,1117019159479066697),(435,8523364151434700537988),(437,11953940561512800755716),(438,1112490274037334068),(442,14020097521897116704797),(445,16711868468),(448,2821381865609468521241940515221412278843875448),(449,38388006967746293205286972),(450,14093884498192760496175),(451,110511455912069),(454,38388006895679352244461621),(456,633902378212016725990982738121),(457,38387564191842029173121079),(458,74356870853029284300251188),(459,1098979475155214388),(460,8523364146483743998084),(461,127008023134343),(467,1098981675520647220),(468,33853944789819433645621292),(470,123709756710964),(471,959367334869762088),(472,1117010915222388856),(476,138552828133500),(478,114859316629765052525092893),(479,5192923331761572758880919070802121),(481,1144050660230627454),(482,77078319285472674971369662),(486,17046683677),(487,126451957702686),(488,139102516387987),(489,1010196854899879905402200621122),(491,923326994590113926),(492,139653479858239),(493,932334193106534532),(494,9002839868166621528125),(495,136903627702419),(496,277331515718263861816842534956),(497,1139537164662710374),(499,114860939934234693262360653),(500,1035927977437241398),(501,33853944789817235360546820),(502,1396198901773951029),(504,959366782899519542),(506,17181909032),(507,17181909044),(510,15385615950514420883509),(511,110513267712052),(512,117111747322013),(515,1008916275814867040),(516,136905708437544),(517,1098998719897116820),(520,4685720721842011086868),(521,136904567349288),(522,7933005284632488460420),(523,9334953287748799856712),(524,3099219652964123844614),(526,9371986446866886238354),(527,6287846584011254749349645186727957),(528,136903559790678),(530,4686036004055584063548),(533,123708816728197),(535,136354877808713),(538,116556286443604),(540,8523364136588206456872),(541,905324691983745064),(544,563000536660877332),(545,68010268698596799529156752),(549,37783101074844939383521311),(550,1531274456545263635),(554,101165137272872),(555,968375087236620420),(558,16712114228),(559,16980549684),(561,16443416628),(563,968375087236620438),(564,16443547700),(565,120960574963764),(566,609136323133431593378640421062),(567,1098995421161300116),(570,1139547059529613432),(571,959379983817744517),(573,77077101642727926034350237),(575,12282159236),(576,77380587624847377844412468),(578,9408848402113956151337),(579,5050874653434045010078622924472416),(582,103374594981762691779411975),(584,117112082825268),(585,609136020865038153478327918729),(586,122608969900183),(587,1031442526463107124),(589,122060220711062),(592,1013428127551529110),(593,767592648014341266779396300853),(594,544988887064698911),(595,16712122420),(596,126457259556905),(597,9335065897534787518516),(599,5111771404078512912095701672034357),(601,76775866352537745550262422),(602,9445872477611964604468),(603,140204444524584),(604,38386863039906499495591956),(605,1040442027995627655),(606,1071983718397173800),(609,1139514621251829812),(616,4612235524108890636317),(619,828743705095618600),(620,959367885767090216),(622,1040457422299242536),(623,136905706864680),(624,1144041314314805449),(625,76775239163239239089176672),(630,117110337888392),(633,121510330744989),(636,1022420481855488052),(637,1121522215591247912),(640,1022418281489924148),(644,14093884496543895789647),(645,846777893941313576),(646,9482765981704517034036),(647,792708303892570149),(648,139096342003799),(649,7859213776699468972072),(663,1148544913740849359),(664,130857387475110),(668,17046929534),(673,101165606961204),(677,136347495505961),(678,1026937826451808308),(680,959382182840803380),(681,140754200223796),(682,1121517267924459668),(685,1139534415213010996),(686,959367887646392372),(688,138551150108725),(690,1072094460589134899425434697758),(699,968378385771675814),(701,120960709206068),(702,945889557857643582124173484114),(704,950360687451996212),(705,905332938857750664),(707,15237582618667453587487),(711,136903493189684),(713,101164801630260),(714,9150598488138068492316),(741,1711436586065502237),(742,1112492474402897972),(751,1139536064345776180),(757,172884213875458018691234191358222999273476),(758,118210990375047),(760,1040449725382860996),(764,905309846831792274),(769,1112492474402766900),(772,6789185535631103860788),(773,113949781466451338357882935),(776,140202431144086),(778,4612235524108890841148),(783,74659618924862195027443764),(788,1139540463600836772),(794,1062976521022120100),(801,1139511871801630772),(803,9002857885865813893172),(804,1139527816062410804),(806,1139511871331786804),(820,7932928714642998607924),(822,26296424243129542303277076),(823,17181909176),(829,86321663099012),(830,14094852773211485233174),(833,9150490384150664740917),(837,140202833797267),(839,959370087072161844),(843,11401231821130778976294),(845,9298226487218117181493),(849,118210990374964),(853,9335178530961013309619),(856,1013427027905683508),(858,77380403053824954267312248),(862,116558702321748),(865,1013431426018943109),(866,1148536116775346377),(872,4686035991408582983709),(873,1135007170179334231),(883,9187478468785342161058),(884,1769950938648330244),(885,1787965337157812228),(891,75566940564456010818404530),(895,3547445),(900,118210990375095),(901,140752589652175),(904,139104663568468),(905,101717106917416),(906,3318043),(909,3252517),(912,118209782145156),(915,1144040764491153529),(917,1026937270185918537),(919,1783483730447679532),(922,1842030525603495980),(925,4686036011202611175479),(927,140204713124024),(930,117108525678728),(932,3137847),(935,3547447),(936,8486204891529061244949),(937,14942340130748496445506),(942,3547457),(947,4685981931720245878804),(949,117107988676720),(954,100065222598710),(955,125351842603081),(957,122060220809399),(960,1031444175731146949),(962,1720444884026351671),(965,9371959417022582866041),(966,1387155418165714973),(970,917533),(972,1139536614974398665),(979,208915598762037),(981,122060220833975),(982,1589839394113216572),(985,64987179291709346206105745),(987,1139547610023633044),(989,1108007568553976006),(991,8301998720048258031644),(994,1108009218089869447),(996,135254360244371),(999,1008924524165496928),(1003,8486515701484524347494),(1004,9372054001961546662086),(1007,563017031751532604),(1013,1387177408398270484),(1014,1139537163924217958),(1015,69824827285535),(1018,126453501706271),(1022,3137845),(1026,4686036006804967055413),(1031,314474552710761668426156384304),(1032,1026930674324013097),(1037,125357748330537),(1042,15436218470),(1046,1531277205459083284),(1051,1035937875927965724),(1062,2576175538225075449395465035399212),(1065,86321730297989),(1070,1139533865389334624),(1089,1139536064412590180),(1094,7674773355910401163398),(1095,1117012568181407864),(1096,1031441426817859781),(1097,123709353918621),(1099,136903426236500),(1102,138551887888505),(1107,96723437479030160015982640),(1111,1116993323036344440),(1114,1135033563357347961),(1123,1396163716932059167),(1137,1139547610023682263),(1138,1031438677636096136),(1139,138555176222816),(1143,1121520015695740980),(1145,38388006967746290587762729),(1146,1026930673787396168),(1150,9003024534996757266589),(1160,100063678742569),(1170,4686035992508094652447),(1172,1148557008301686999),(1178,1148541614467727495),(1182,1116972980930379896),(1184,139652338819167),(1185,126459139006494),(1203,1098999269652930707),(1220,1441220604396478512),(1227,115460939060763134205345854),(1239,9445872513899338244253),(1253,1540282755446136851),(1254,126456051998774),(1255,1040453574143320214),(1256,1540282755446382614),(1261,3383639),(1262,3383607),(1263,3416445),(1265,11437553313092724973609),(1268,1148544913002610895),(1271,12655038443398636167190),(1273,569512870118211819394541477929),(1274,109961632751644),(1275,1396149973036736534),(1279,1148539965200285846),(1280,1035937877672796214),(1281,3383679),(1282,3137917),(1286,74957828426544600647655474),(1291,968375087236694163),(1292,1148557008704381135),(1297,3121473),(1300,279805582297442758076450619465),(1303,140754200477909),(1305,3121461),(1308,3416405),(1310,15302459513),(1312,3514721),(1324,9408852908469007302810),(1327,3137857),(1331,2629943),(1332,833251701023899676),(1338,1143996227424780340),(1339,262470492037476332793191841836),(1340,1153058410180829368),(1344,4686035998005652791334),(1348,6936816843473492813817582807203844),(1349,123153423269961),(1350,4685743240939995267094),(1351,9298258017367942111428),(1352,14227767325),(1353,15435874333),(1356,112713432350856),(1358,3416373),(1360,139651399532665),(1361,12214607926),(1363,1013430876867518609),(1365,959379434061930643),(1370,767606847874518221259964399634),(1373,3449209),(1374,1040445326866129032),(1379,9335052421375286984858),(1380,38387195184879868917915677),(1387,136905708314808),(1389,109963377582134),(1394,1013431976244936861),(1395,1040445326731427912),(1396,37783433282875301464260644),(1398,1720444885033402430),(1401,110510986133649),(1405,14362091606),(1406,38388006873147058443141158),(1407,1099004218328096973),(1408,136901613240372),(1409,13422764062),(1410,1040453574143393942),(1411,1396185707164614694),(1412,126459139653753),(1413,15033663584),(1416,1108007568822427783),(1422,38387896201690914952200230),(1424,9298258017367942070468),(1425,1121517267790217412),(1429,1387141674270367780),(1430,13422764073),(1431,125354795540508),(1432,12618144956902162448454),(1434,1139536614974398628),(1439,3514711),(1440,15435874401),(1444,1396185707164639270),(1447,11363757328498919055401),(1449,140754200477925),(1454,990895282651799685),(1459,1040455223679312073),(1464,14130777965446639697951),(1470,15436906617),(1474,69820152100728444130148407),(1475,15385147558010427047996),(1478,1157562001888608368),(1479,1153060608063275196),(1484,4685743240939995267092),(1488,1153045214095073425),(1492,117656267702335),(1494,1117019159479066665),(1497,17046683745),(1498,100064081469494),(1501,1711436586065690677),(1504,9076811512392852299977),(1505,9150292208173934755960),(1507,16711983287),(1508,4686035992509906731039),(1511,16912449633),(1514,13422567496),(1515,917601),(1516,136905708183736),(1523,139102516822173),(1524,1040455223410835663),(1528,14227873876),(1532,990887036851560596),(1533,314470321470415540720478142508),(1534,208924121587765),(1541,1153045214363574429),(1543,110513267908741),(1548,12349259909),(1552,139654017433743),(1555,126457259958313),(1567,15301812265),(1580,9664077865),(1583,8117414159882394960005),(1585,4686035992509906411542),(1586,1711437685778513980),(1589,15436873830),(1591,1819512527802261548),(1593,1720444885033213983),(1594,1135033560404377661),(1597,14093884498192089202719),(1600,1396163716932083743),(1601,11437801042410593493023),(1607,139653278580857),(1608,125356540370998),(1609,1144039663100477561),(1610,125357748330526),(1611,125357748330609),(1613,138553766936697),(1614,125358553636948),(1618,1139528367697477686),(1621,3210003715043230998548),(1622,1139534415078654100),(1623,1139547610023649464),(1626,1720444882952609847),(1630,136354743590953),(1636,1013430876867518665),(1639,1139527817807634633),(1641,1711437685778513973),(1647,9408965508355497582782),(1650,1040453574143418569),(1652,210015244501051),(1653,1071983720276877513),(1658,8043748802220925706402),(1661,1445725307562344510),(1664,37783470270965980770877486),(1665,1040449725382860936),(1677,932355637073027208),(1678,8412670171246765342852),(1689,8117490733720443977873),(1695,1396172513025081391),(1696,16643981341),(1698,140202431144134),(1705,1116979029250982008),(1708,314473646016437487651898409001),(1712,9371513496330056687701),(1714,1148554809546907832),(1716,9445872513348978516116),(1717,932341889620869256),(1723,101165607035013),(1727,1035953270835585078),(1729,118209849131143),(1730,12349243527),(1732,11806479219254102499369),(1737,31133566520768538924982345),(1746,572025880273862718),(1747,121508518387858),(1748,563016477566214180),(1749,9335047906772287815708),(1750,139104663568484),(1751,544969643463712790),(1754,1387141674270367764),(1757,1098999269653364869),(1758,1121517267790217349),(1759,1121517267924459677),(1760,1720444884832075831),(1761,1396185707164639254),(1762,544986138151632964),(1768,990909029500035205),(1770,139654017433777),(1772,1441221703773904944),(1777,1148544913740783817),(1783,12349243415),(1793,1139534415078768788),(1797,38388006967746290453504048),(1806,1139534415481462938),(1808,1108007568553951367),(1809,122608030015634),(1812,139102651064477),(1815,968386633316499591),(1822,9408915964909225197750),(1825,38387195238940657974698025),(1831,110513268121735),(1838,16712106167),(1839,16711852215),(1840,4686022490505305563183),(1852,15385147558008279416877),(1866,38388006882169101574660118),(1868,1040457422434017446),(1872,139104932864184),(1885,73752924623208216073109653),(1886,14093884498193632993367),(1895,963883583378350217),(1900,12349235336),(1902,14093884498193834369086),(1904,136904567349432),(1916,114362699792529),(1921,12349145109),(1922,11363649245956354228265),(1925,1441185969176182829),(1930,1013431976714641553),(1932,1711436585125765173),(1937,4686036011203685048382),(1946,123155772080159),(1952,13909236889828251312135),(1962,100066027905078),(1965,15302099044),(1982,101165607075987),(1986,1387164214124494893),(2004,1026943867926929504),(2014,140204444491960),(2016,9150598491985956544632),(2017,9150598490336890331256),(2018,16643981409),(2019,16644833400),(2020,16644276344),(2021,136349911810145),(2024,136349911810079),(2029,15034024008),(2032,126453501706337),(2033,138554371514557),(2036,15301640289),(2037,15302656100),(2046,10469900385),(2047,15237582629114559127614),(2053,8412287309745652146231),(2055,623995532724454860717716644004),(2062,140204444647649),(2065,9408956494009484279928),(2067,9187577528179961495648),(2071,8486466154740724072582),(2074,136349106503711),(2078,71946493676245762537683182017566621702),(2082,588028202835370778104799794103038349844486),(2084,135805055565988),(2088,16913268860),(2096,1278049),(2101,15033876534),(2102,8301976196004551507984),(2105,136354743648329),(2110,139646433435689),(2113,1026943868463882336),(2114,125359358943328),(2120,1040457420286337199),(2121,9372054001961546399910),(2130,9335151509363181977757),(2141,126459138932777),(2142,1035953266204901417),(2143,9371851314135160569910),(2145,1144040757645942825),(2147,1026906484531077148),(2153,1835120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752736 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11320b2c161079d 0xbc439741778172 0x61e05981770dd6 0x2a400b80491659) (w 0x1e620a1c14301e2 0x83461f41ef8aae 0x25ec06081cd1316 0x50e0548143015a)) (q (w 0x37606e8c5f0531 0x9c41e28e3d0d91 0xb8c66f420f8c5a 0x1b0c6d385f50d12) (w 0x3429280cb028a 0x2fa4087400d80f6 0x337a065c62b0d0e 0x3418185f70486))) (q (q (w 0x1a2c292806700f6 0x3621580cb01ae 0x4a2033c23903bd 0x242065c5250c22) (w 0x13e475d406780ce 0x35141b8810e81af 0xe7c11e85f103ce 0x21d4006821e8253)) (q (w 0x3dc29281e7002e 0x2a40a180ad01e2 0x1da2006c0ad0302 0xdac28181ad06a2) (w 0x2c8401283e5069e 0x28e44ed835f105a 0xa243ee87db1b8a 0x155c00786611226)))) (q (q (q (w 0x30fc26589a508d2 0x262c2d385bd0b66 0x3040e684490002 0x3405689ad12f6) (w 0x25a2006c0a90286 0x3600680a90b72 0x155c01f85f70389 0x19541b78ceb1d32)) (q (w 0x966c4801e801f 0xfe73c83eb01f1 0x2ba2054c5a718d5 0xbdc0b840ad85ee) (w 0x1a841ca813881e3 0x36a207bc57b01b6 0x21c5be40f9883e 0x1faa09cc00d0642))) (q (q (w 0x1a414640f981f2 0x564424405f80be 0x9bc38981dc80d3 0x9046dd41438e42) (w 0x190422981e713d2 0xab20d6c00d0272 0xb9c563810f0bba 0x155c34082410dee)) (q (w 0x27dc07389fe838b 0x3422987e70e9e 0x1b8c04f86610636 0x28f42ab852f038a) (w 0x114c32a865f15b6 0x27e006813919ca 0x137408780a50519 0x24d45f48a3d0126))))) (q (q (q (q (w 0x33942298483013e 0x1eac00b800d0272 0x64c2ae4093801a 0x195410782cd03ce) (w 0x197c371800d0272 0x23a04fc1ad0126 0x38c0a1408f84ba 0x41c50b8669051a)) (q (w 0x29623181bb0e26 0x24d43dd8be902f5 0x5c23184530caa 0x4e404980a5013e) (w 0x2aac67a4093801a 0x1b1423b847b082a 0x27e24c81e5002e 0x3c62052c30109a1))) (q (q (w 0x24a083c1e907c2 0x4ec40841438b7a 0x388407e828d01b2 0x114c32a8143093a) (w 0x195404f8093001a 0x206a04fc00d08a6 0x1a2c14680d90276 0x7422989350126)) (q (w 0x28f2049c00d013e 0x1904278847906f2 0x342299051001a 0x14ac294810f0a4a) (w 0xa3204fc3b50126 0xc9458140d981b2 0x59c3a786ff01f2 0xed423086610fce)))) (q (q (q (w 0x149404f906b1516 0xd9a04fc00d0126 0x40c0dd84d9142e 0x342298139058e) (w 0x36c237409f813e 0x27c09cc46308a6 0x24c2958529021e 0x2f5204fc5bd001a)) (q (w 0x43c00690610802 0x27c049852b0a52 0x4ec105894a8277 0x24e0498525013e) (w 0x17142e08dc102dd 0x11c401386e8813f 0x10455a800b0e1a 0x9e0bb82650166))) (q (q (w 0x3254437865902f1 0x58443285a510be 0x50e0498aa08277 0x22745c78659048d) (w 0x24c32f86e10642 0x36d410482ed05de 0x9c0058565097e 0xe340b08b490082)) (q (w 0x120c0a1809f064e 0x1f9c37f874f0a6a 0x1f6c50187dd1472 0x4ee5f8813b0cc2) (w 0x50e5a78f050751 0x2a0b7c02910dd 0x18b4355417794ce 0x193c31b840882f7)))))) (q (q (q (q (q (w 0x346c08741ad9f8a 0x41820e2c01719ea 0x2fc20eec4bf1b7e 0x7767e281dd0996) (w 0x2d020d6c1ad179e 0x26bc03e41e58052 0x5c34082150daa 0x7a6165846680fb)) (q (w 0x25b2104c1e51f89 0x16744cc420b9b7e 0x12fc714820a841f 0x3f140ee906117e2) (w 0x7a608181e88417 0x168c4e0807d041d 0x3c2a03ecbcf097e 0x32d435c8bfb04a2))) (q (q (w 0x1d3c3ac88090a6e 0x6ac1938b4913ba 0x1f42d181e91226 0x1f605984c90982) (w 0x1f410ac5a3109d 0x2f1c436407d899a 0x6b403e820a8447 0x1f61048fc503ba)) (q (w 0x25a20d6c3e31309 0xa40d68dbf0b46 0x36fc657895e83bb 0x1f425f81dd05a6) (w 0x5b636c816c83bb 0x257c482880512de 0x36fc44b843512d2 0x1f425f81dd11ce)))) (q (q (q (w 0xa42d181ac83bb 0x18dc32784091316 0x262a104c0b100fa 0x7a448481ab0896) (w 0x82e014898510d6 0x104c4c1859b1295 0x1f3a112c029130a 0x89403b8487181e)) (q (w 0x824473820b05a6 0xc946ac420b80fa 0x896489887504ca 0x95c4798e0b1769) (w 0x29dc2ce8106846b 0x5c428c82510ff6 0x894192880f1cc2 0x8d44d6891310ea))) (q (q (w 0x4112083c67305ee 0x5c45cc81a908ca 0x95c19682650896 0x2694437890d0b5e) (w 0xbdc0148673020e 0x7a405984d3098a 0x5c60d5844a820f 0x26ac43d89c11232)) (q (w 0x12fc0f4810702da 0x82447381dd0052 0xa32083c20b00fa 0x1dc60785ed1db2) (w 0x404068828c8353 0xf7c0d3811b023a 0x41e08382d30352 0x75400e87810655))))) (q (q (q (q (w 0x77636d870b11c6 0x83a0f4c5a30869 0x754291851f0f02 0x168c00b89690dce) (w 0x147c3c089928413 0x1b9c0ea85af0a46 0xa41048963134a 0x360a0eac0171616)) (q (w 0x1554064876b034e 0x80a104c2d312d2 0x114c2aa8dbd0192 0x20144b7420385a6) (w 0x80c21a8897120a 0xb4c65788e70412 0x756585816d03aa 0x102401480ed1309))) (q (q (w 0x211426a88e70c6e 0x2ed425c40ed8c9e 0x244c12b854909fa 0x85405e82f51592) (w 0x852101c6db04aa 0x12fc10188e709aa 0x744473420381da 0x95c26a82f51732)) (q (w 0x80c4d288490ea2 0x1a5c3c641d18052 0x239c12a89190356 0x74442a89ab09aa) (w 0x12fc076816d0052 0x211c2d0803682db 0x239c26a8849109e 0x5b41698413195e)))) (q (q (q (w 0xa408381d501da 0xa32076c07d097e 0x17c6b5809700f6 0x26403f810e812f) (w 0x17e02f8fc3012e 0x2bcc04bc5bb12ad 0xcb427e84b9016a 0x10ac1d889c510ee)) (q (w 0x1f44c685250282 0x41e07689bd04ae 0x7cc0fc81df008d 0x53c0518e231aa6) (w 0x12fc08382ed0296 0x50403f851f1f86 0x11e076807d131a 0x14c4051c42f12ad))) (q (q (w 0x22340e980511df2 0x1cc08d80990122 0x3f0c03f8035008e 0x26f4292851f0a46) (w 0x26340a0842b0762 0x115a01ac0ed00fa 0xd481a4047858e 0x79a01ac0ed10ee)) (q (w 0x72c2d189a71aee 0x26f47e184590ef6 0xd42a38877206a 0x12fc03e80ed131a) (w 0x26f40f3842e80a3 0xe042ac818a8123 0x2cac397817f0e36 0x1d1c1298a9d04d6))))))) (q (q (q (q (q (q (w 0xc1c6e18a8d0442 0x214c5ae80e705da 0x2454048802101a2 0x255c70e81ed023e) (w 0x26c478a8fc300e6 0x1b747148547137a 0x8600b85490d5e 0xb1c0818c19008d)) (q (w 0x21dc0109034808f 0x263402884bf006a 0x23a010c0ed00fa 0x1ec2b083130116) (w 0x1f1409381e716ba 0x3f0c22c8a5903e2 0x19542a38f15154e 0x22e34581a71252))) (q (q (w 0x14401089c5206a 0x263425f8877006a 0x3b47e4807d01da 0x147c29182d88043) (w 0x14603683b0806b 0x1f6250803b021d 0x802038c0710509 0x5c261408f802e)) (q (w 0x34600b83da8123 0x1eca076c0170c11 0x5c1eb4107802e 0x49e00b88fc823f) (w 0x8a20a5c0170829 0x5c024414f802e 0x5e00b80ca8093 0x69a065c39f066d)))) (q (q (q (w 0x5b608d8117018a 0x255c4d385a11379 0x52c54c80188317 0xe1c34180c51aa6) (w 0x3f1c0c5809500ee 0x3c5481a40199f92 0x641d8842b0282 0x21dc35a86dd09de)) (q (w 0x667e48fc70316 0x43403885971335 0x6401580170762 0x62c4d381a9137a) (w 0x26f200bcfc91f8e 0x5e00b89a70b46 0x11f400cc64520e5 0x25ac27480d508a6))) (q (q (w 0x1c67e38fc912ae 0x19641d2852308d9 0x5b40ec8bc28283 0xeac2158b350762) (w 0x440a087d9111e 0x19644cd8dad0aae 0x4c7e484ef008e 0x16b44ab4013802e)) (q (w 0x4e7e389bd0026 0x1d3c81e80ef0549 0xc941328c650ff6 0x22c22140ef85ee) (w 0x14bc0f38fc10856 0x155c07789c50a4a 0x245449d80211336 0x3f2400b804710ee))))) (q (q (q (q (w 0x110405c85ad1f8e 0x255c01080131386 0x26f404b8071137a 0x31945118d888027) (w 0x15da038c2f7065a 0x70c319862f06aa 0x3146a983670756 0x2d9c13c408b8cb2)) (q (w 0xf2443b8161131a 0x5c009839f00ee 0x17b404581ca812f 0x10ac1fd893d0216) (w 0x1b742778cc9111e 0x3f2435a809702ea 0x3f1c5b382790be2 0x4a2045c013002e))) (q (q (w 0x2d9c13c808b0a4a 0x4e00980171f8e 0x168400bc5ad1325 0x25e2028d008117) (w 0x148c01a84e5021d 0x26ac038886e806b 0x3be44b890480e3 0xa404587771349)) (q (w 0x23d2045c0130826 0xa44a789550826 0x342045c0130116 0xa410940d1854e) (w 0x4a627381dc8217 0xa4094807100f1 0xbdc07882ae80e3 0x1d4420840f1864e)))) (q (q (q (w 0x3c44d483e31092 0xa44d5807112c6 0x42c045407184ae 0x28cc0ab408b8026) (w 0xe4453c410b86ea 0x4a632780290db2 0x31941968fff0fe1 0x264c4cf886d0ce6)) (q (w 0x52e17b8029006e 0x1dec24e83ed1225 0x1d3c50186b709fa 0x319419687fb0fe2) (w 0x52c4e088750ce6 0xed436f80a105ee 0x18dc30e866f0826 0x28632782d30cd6))) (q (q (w 0x55e7f485971681 0x434c0ab8fa91309 0x104c16980a10252 0x41c24f40a18052) (w 0x51425881c4820f 0xa3403d806b16ba 0x41c07e8101021a 0x1ac16a407b8c9e)) (q (w 0x18bc22c81c506de 0x1ae03a8ee100f6 0x5845cc81770695 0x1ac7f0407b864e) (w 0x1ec17682f51092 0x258c12b8071130a 0x120c4d289ab121a 0x2f1c04380a10052)))))) (q (q (q (q (q (w 0x26fc05890d280d7 0x3c4489407b8b46 0x1ac03d85a31382 0x2d02035cbc70142) (w 0x2f5c01480a10b46 0x2840358111090a 0x1ae01080130116 0x2694050807118d5)) (q (w 0xb2c38440718052 0x1c60148071121a 0x4c04580a10b46 0x1674050407b8042) (w 0x1c403d820e820f 0x84009808b0142 0x16bc4c9407180d6 0xaca03dc029134a))) (q (q (w 0x436050807b02c2 0x260c0b8802b11cd 0x1ec2ce807b10da 0x260c1658fbc8057) (w 0x43401585af1216 0x41c4cc402b8142 0x1ac038807b0056 0x4c010808b0142)) (q (w 0x243404289a88027 0x20c2f084028043 0x96402f88288057 0x163202fc9bd0492) (w 0x28a2035c5570376 0x1c6218853b0f5a 0x1ee1c2874913c5 0x20e4e281c112f9)))) (q (q (q (w 0x92045c2c70279 0x362012c67319f6 0x30c83940a18192 0x30e4de8957085e) (w 0x277c5c38015007d 0x132c22080bf05ee 0xfe16384ec802b 0x20c48a40d980ee)) (q (w 0xfbc81140838026 0x17a083c5490a9e 0x262400c80390816 0x1d6408386d71386) (w 0x21dc640832513ba 0x13a444980d50106 0x3f24009891512fa 0x664ab8fc5131a))) (q (q (w 0x644b5831f0399 0x24544be89b112ae 0x87481a40198026 0x3f144c684012046) (w 0xe433e89c48073 0x1d343a78b3f1012 0x1d1407388771902 0xe6009897d12d6)) (q (w 0x61409580970d25 0x1fc8118f15097e 0x92412789c50132 0x20a44c48c73087e) (w 0x5744ef87591012 0xc943a389dd0e9e 0x73417b88771902 0x3f2400c80770072))))) (q (q (q (q (w 0x4c4be893b137a 0x6648a8fc5131a 0x5b427680fb034d 0x64163896b1f92) (w 0x266c1c5817c8073 0x21dc16b8bc906ca 0xbdc2248019138a 0x30c009897d039a)) (q (w 0xb1c00989570072 0x3f2201cc9bd0032 0x6600c8039012a 0x69c06480fb022d) (w 0x255c2a580188073 0xd2c52f8aec80bf 0x1c440e581268107 0x25f44e181cd08ea))) (q (q (w 0x647e2898d0026 0x35445785f8812f 0x25c23a82cf07a2 0x25e02f80131386) (w 0x249448a832d0049 0x3f2404b88770a2e 0x25f44e28019137a 0x3c0c65540258026)) (q (w 0x4c4be89150396 0x3f2404b82f70032 0x21dc02f830500ea 0x354c0448030812f) (w 0x22bc1bb82a08063 0x10fc0c28031022a 0x19c04c403180ea 0x408c03f836f0056)))) (q (q (q (w 0x1d404b80311e2a 0x16bc4cd8305087e 0x17c00c89bd1f92 0x660128fc5131a) (w 0x960099061037d 0x18843128ccf077d 0x264a015c637145e 0xa45494031810e)) (q (w 0x19e1698ea080bf 0x6401488e70426 0x201409a407f8a6a 0xd1443d405f80be) (w 0x18ec02f815905a6 0x564040886680bf 0x4fc13d405f80be 0x84c02f408181e2))) (q (q (w 0x9400c802900fe 0x5a02fc0130476 0x1fe00c8029178e 0x208c039c07309d9) (w 0x1fa044c86d02ba 0xdc168407f8b42 0x9402f801900fe 0x19c00c405f8f2a)) (q (w 0x1b6c273802a80ff 0xac2d1814c8057 0x239c014801300fe 0x17c00c80250a6a) (w 0x1fc015896880ff 0x4c47381330002 0x9400c805f0a6a 0x242c402899e8057)))))))) (q (q (q (q (q (q (q (w 0xdc018814700ff 0xed4014863b203a 0xac02f8019004a 0x266009823a812f) (w 0xb4c6b2810b1355 0xa448689631326 0x407440283cc8187 0x6c42f40c98c72)) (q (w 0x40740648919120a 0xed401b80c30c72 0x3ee36c83f48193 0xdc06180c900fe) (w 0x9400c80970132 0x1e54015805f076a 0x225c26a814a80ff 0x1b645e38e5f076a))) (q (q (w 0x25e00c82cb0cde 0x25a44e0801b10e9 0x19bc36c809712f6 0x4c03f82cb1cbe) (w 0xac012801900be 0x242c0b8886c80ff 0x6401485af0062 0x6401481472176)) (q (w 0x1fc015805f004a 0x243404089aa80bf 0x2d4c85e40818b46 0x16bc040864b0db2) (w 0x2662040c0190052 0x2b242ce89c101d2 0x2044d2891312d2 0x6429a802900be)))) (q (q (q (w 0xae03f802b004a 0x642d781590445 0xae3ca807f0056 0x14d44738a691d41) (w 0xa410a884880bf 0xac012801900be 0x201407d885480bf 0x1fe0148849109e)) (q (w 0x21245e3859b108d 0xdc42340818052 0x1944165808115ae 0x17c00c807f1072) (w 0x1fe015884f004a 0x212441c8171105d 0x213c02f807f0052 0x20ba040c0190056))) (q (q (w 0x359442a88f3065a 0x213c86382f70596 0x9404080291092 0x64015807f00be) (w 0x2c8c3178a8e804b 0xae31d83730796 0xb4c06a81a70239 0x6401283d100bf)) (q (w 0x1fe00981bf179e 0x62040cdd10225 0x168c00981bf03ca 0x7345f8407f80fe) (w 0x257c00c80130266 0x6409981cd00fe 0x21c107407f8026 0x39744898e4312aa))))) (q (q (q (q (w 0xf446b48b8d00be 0x25a431b84f501aa 0x1fc4d2898b137e 0x4cc0e680250052) (w 0x1eda03fc0130032 0x19a04bc07901aa 0x6b404b89690b46 0x73403f853500f2)) (q (w 0x6401480130266 0xe742794079804a 0x19401583c7205e 0xae0148373019a) (w 0x1964ad84b71299 0x640b785a110c9 0x4c11d81bf0a0e 0x18ec4b3805e80ff))) (q (q (w 0xbdc0f28071097e 0x8ec012801917aa 0x1fc00981bf00f2 0x2f64325887a80bf) (w 0x141c282807185a6 0x64009823b037e 0x3fa41c1807080ff 0x1fc17b868d0056)) (q (w 0x4c0df805f03ca 0x58403c8019004a 0x84c015c013037e 0x21b202fc0190052) (w 0x16bc0188171010e 0xa402f802b00f2 0xd840d840318032 0xed42d7803107e2)))) (q (q (q (w 0x9400c802b00be 0xae00981bf17ae 0xc631d82d3024d 0x17e01580250032) (w 0x37c2b78bf90339 0x18ec274847d0c5e 0x1a3406a869b217a 0x17c01485af09d2)) (q (w 0x94015801900f2 0x25542d4805e80e3 0x1c400c8029134a 0x1fe641887480bf) (w 0x17c0188081041d 0xac2748071134a 0xae01280190052 0x1b7c25b859710d9))) (q (q (w 0x1e40f2868d07ea 0x58400981bf0032 0x7942d18013037e 0x434c00c8013037e) (w 0x25bc25b872a80bf 0x225c4a38905100a 0xac00c802912c6 0x318c437407180f2)) (q (w 0x5a040c0e70892 0x5b404089ab096e 0x5e014894f05a6 0x168401b82d11205) (w 0x2640388017100a 0x64012807900be 0x1c42d080168103 0x6401280790132)))))) (q (q (q (q (q (w 0x5c01b8064802f 0x5e02f80190102 0x243408e80b504f5 0xa404a82d300ee) (w 0x57483683c8806f 0x217c16980770b06 0xde04a8037100a 0x2d443d8cab217d)) (q (w 0xb4c03b82b1023a 0x6404c8017006e 0x1e417b805f004a 0x640148213002f) (w 0x258c40280ee806f 0x3d42f540658052 0x134c05c80bf0106 0x3c413d8327151a))) (q (q (w 0x26844c98bc7121a 0x16bc12b82f70052 0x430a032c0650b46 0xdc11d80650562) (w 0x640148013002e 0x17c0158079004a 0x26645e38912802f 0x26b449b859b011a)) (q (w 0x21d201bc029134a 0x47419380b50cda 0x255404a80771226 0x255201bc2d3006e) (w 0x270415884b70eee 0xde01489a5006e 0x24dc4aa80eb10e9 0x11fc7be4065935a)))) (q (q (q (w 0xb2c7278c0f051a 0x316427e8f1480e3 0xc9c40784bf163a 0x244c13280f10356) (w 0x2694339806500e2 0xbdc01b89370052 0x4c4bd802b12d2 0x640128079002e)) (q (w 0x16a44aa406580be 0xdc03289c10562 0x26944bd896905ee 0x1e4015805f002e) (w 0x640148013004a 0x258c72180ee8027 0x59c07240178052 0x9603b811c8033))) (q (q (w 0x26a2015c65b00d5 0x66c08740378fda 0x18fc2ab801115fe 0x26ac049897480bf) (w 0x1ae28f810e80cb 0x1c6434809310f5 0x1e64b880931321 0x20617982eb1bb1)) (q (w 0x2122041c5a50025 0x2d22046c9a9035a 0x340a04bc3270592 0x25ca04ccb6704f2) (w 0x270205cc99f0126 0x25a205fc97b0126 0x2412061c955003a 0x265a064c96102fa))))) (q (q (q (q (w 0x2d2425181a509fa 0x280c3f3874f064e 0x7344a340cd8fb6 0x4c44bb40df9292) (w 0x3a6006833281cb 0x2522075c15512bd 0x24c4ad40ef882e 0x344b740f19292)) (q (w 0x41e26783d281f7 0x332085c4cb19a5 0x15f2066c661073e 0x2f02086c1cd0892) (w 0x1964117841d08b6 0x44e51e80128223 0x2694089825b12f5 0x196c0bc897a823b))) (q (q (w 0x40c22a88248253 0xb1c08e812912ea 0x2df412d8972823b 0x4a600985ab192e) (w 0x1dc0068dd503c5 0x108c0df8949028e 0x6ec015817d02f2 0x4ae16380130cb6)) (q (w 0xec03e827911c9 0xc84081865d00ee 0x4a4095898512ea 0xee009811d0b6e) (w 0x2d9c00e802f1a39 0x1dc4bd898b073e 0xbe0598318803b 0x76009801d1479)))) (q (q (q (w 0x269208ec02f0025 0x147c01a401d803a 0x1e1201ac4dd03ce 0x694123858d0bce) (w 0x280c0408b490082 0x1f6c3ae874f0dfe 0x244c33083270fce 0x24c2ab89ad017e)) (q (w 0xec4bd86590026 0x2a4c046401d803a 0x74032890d023a 0x26200ec03b0026) (w 0x42144b9809980ee 0x4a600985ab192e 0x21c006802f0f15 0x1e1404b402f8026))) (q (q (w 0x2774501824f0c0a 0xbd439c87671732 0xf2205ec78d017a 0x162095cae70866) (w 0xa341d184bd1842 0x39c1c38683018a 0x197c5a48dc3034a 0x13a02cc0770026)) (q (w 0x92404e8007087e 0x2cac453815d02fe 0x4c0068077120e 0x522027c0870176) (w 0x1a04ec0c5024a 0x12f425d8dd50ad6 0x9f41464007837a 0xbb4852809d000e))))))) (q (q (q (q (q (q (w 0x277454e8759009e 0x4ac08780590e8e 0x7bc05e884309de 0x1e2c017897f0c7e) (w 0x21c03b800d12ba 0x25dc0df8949120e 0x4a400985b70076 0x7640b64007803a)) (q (w 0x125459a811f022a 0x5043ec810f0756 0x4402f8dab0a8e 0x27d408e89590c7e) (w 0x2a8432c8557017a 0x251c56d89510126 0x16dc13b894b006a 0xec09480070026))) (q (q (w 0x4740464007803a 0x243403289a1017a 0xc8404389630076 0x4c00e85ab1326) (w 0x2ea41134007800e 0x57443a40118166 0x244c1638073104e 0xbe0ae805c803b)) (q (w 0x15c060801d12d1 0x62200ec013000e 0x158c5dd87fb02c6 0xbdc059886d10e2) (w 0xa7408e86d2806b 0x74003801304fe 0x47402d83b88077 0xec35780070906)))) (q (q (q (w 0xb1c044401d803a 0xee0098c910b56 0xbdc1a980351655 0xc9c0038673124a) (w 0x4c13f803b1936 0x30464e801d000e 0x76009800700ae 0x100441381231e29)) (q (w 0x564597815d09d2 0x3ec4e08a3d10ea 0x1c02b80c1003a 0x1d3c03f40358026) (w 0x3244009403b8fce 0x3c5455e81a2809f 0x57427484011046 0x1dc4368159165e))) (q (q (w 0x3ec51e85ab191e 0x7401a80130182 0x78a00ec00700ae 0x424c2118ecf2122) (w 0x196c0dd802b02fa 0xd61228557058e 0x16601a8adb0025 0x1c241801d010e)) (q (w 0x4c01d866080bf 0xee2418087006a 0x7401d85b70025 0x5fc257403b800e) (w 0x2d454e84e91656 0x5646558747107e 0xbdc01d88651902 0x4c322808704fe))))) (q (q (q (q (w 0x17c0038057003a 0x21c009827f113a 0x164201dc007003a 0x10ea02ac1bd00aa) (w 0xac21180351baa 0xd7406482c70376 0xae009800d0ab2 0x198402d82270771)) (q (w 0x344b780b3064e 0x30400e803b0056 0x1c24180570026 0xb1c0398824803b) (w 0x7402b84830fae 0x21ba015c013000e 0x1d3c015890d1902 0x4c00e86610fce))) (q (q (w 0x10e408c401d800e 0x28455182c70206 0xae57d84530736 0x7201ac16100e1) (w 0x72015c5790056 0x16201dc5791546 0xae089802b0906 0xac03b803f0075)) (q (w 0x7ec05b824a8057 0x1400986610fb6 0x1d3c6d480b70fd6 0x7433087e70dfe) (w 0x2ff443c80058026 0x1f743ed89df03f6 0x15e400e866104fe 0xee015801308c2)))) (q (q (q (w 0x1c401fc1610039 0x4c2bc803b00b3 0xa0420c82828077 0x25042298b0480b7) (w 0x25c11686b909fa 0x10404f805b05de 0x280c0b38081160e 0x39c3ae874f0dfe)) (q (w 0x19846d787e70fb6 0x9942308579003a 0xac19386af0026 0xec1938b850076) (w 0xac0098579003a 0x99407a805a8057 0x1d3c2468a888077 0xa0401187db13b6))) (q (q (w 0x1f9c37f82650506 0x25ba011c0130cc2 0x1f74132800d002a 0x323a00ac0130cc2) (w 0x4c006896f07fa 0x19843ee80b305fe 0x8b415540418026 0x2c0138267012e)) (q (w 0x204583860b12ba 0x394199803f064e 0x28e450180410772 0x1f6c3ae874f0dfe) (w 0x7433087e70fba 0x994015800d0af2 0x120c02c400b8026 0x9e00985790016)))))) (q (q (q (q (q (w 0xac00580cd0275 0x9c0098579003a 0x9e08589048017 0x1f743ed89df0116) (w 0x74282802b0016 0xfe00986610af2 0x2eca008c0110cc1 0xac2bc801d001a)) (q (w 0xfc1dc40418026 0xee400880410056 0x104009802b0af2 0xac2bc801d066a) (w 0x20b402189d08023 0x1f743ed8a3913b6 0x2cc009866102a6 0x243c1dc803f8a0a))) (q (q (w 0x10665289050612 0x4409d825b1545 0x15e400e802b0016 0x41c126400b8026) (w 0x140c27f87350ea6 0x3e4011831d18de 0x34fc1258f8505ee 0x1bfc3a782650166)) (q (w 0x19843ee89df0fce 0x2ff40028013016e 0x9fc33087dd13be 0x99446384610026) (w 0x4c33087e70e9e 0x4c13f800b116a 0x320404188648023 0x19843f3874f003a)))) (q (q (q (w 0x3c2008c0110026 0x2c00880650106 0x268400240118026 0x2df2002c00b1352) (w 0x4c00880870016 0xae01c84ec8023 0xe60058b410039 0xe400985a517a9)) (q (w 0xae163802a8073 0x44009800b1402 0x21c008804e8087 0x36402140118086) (w 0x1cec50040118022 0x10e00880130016 0x4c49285a510c9 0x20c481404f803a))) (q (q (w 0x44021801d009e 0x4c13f80110da6 0x8c438a81208087 0x32d41988509109a) (w 0x24940f589cb0046 0x1adc75e80b3000a 0x1628286730026 0x10c04389251285)) (q (w 0x35fc009800b0022 0x10c04380130016 0x4c13f800b02b6 0x21c07f40118056) (w 0x25d400980831292 0x9a008c0110016 0xea011c0130e76 0x3046e183bd05ee))))) (q (q (q (q (w 0xf0c01181bf06ba 0x1bfc3a7865f0156 0x19843ee89df0fce 0x8e009800b0022) (w 0x4c01b85a501bd 0x8e00580110046 0x7342cf8015037d 0x25bc3c589ab1232)) (q (w 0x4c00580110156 0x243200ac023076a 0x2412011c0b305fe 0xf9c011810d000a) (w 0x276c5018a410f4e 0x1f6c3f28abb13be 0x141405286610fba 0x1a3400980110016))) (q (q (w 0x219a002c0150ce6 0x6fc1ae80c1124a 0x4c00a8011000a 0xdc0e6821a800b) (w 0x44009800b000a 0x6fc1068726800b 0x2ac4b7878b039a 0x56009800b0022)) (q (w 0x219a013c03f0611 0x4c17b81610c2a 0xae00a86730022 0x1efa01dc083128d) (w 0x9d401d403f9522 0xac00e81bf0182 0x7600280110026 0x2ea015c011026e)))) (q (q (q (w 0x251c33087db0b0e 0x7340058037002a 0x4c008801d0772 0x25416087be802b) (w 0xee4015885d002a 0x140088013003a 0x9840a88dc2800b 0x17bc3a78a03057a)) (q (w 0x1f9c3ed84d3098a 0x19840f587df1b4a 0x19cc73082650166 0xc9c17b8013071a) (w 0x2b42878afc802b 0x7617b82650ce6 0x26044ba89770029 0x2574009800b0156))) (q (q (w 0x812015c0050022 0x25d41478843012a 0x444ae802b120e 0xae00280130016) (w 0x144ae800b0371 0x4c01580110772 0x21c5f38846800b 0x2c009845302b6)) (q (w 0x38a44ac4011800a 0x2c009813b106e 0x27c001402b800a 0x1f8c3a78a030456) (w 0x219c33087e70fb6 0x16642d2802b0022 0x58419382650026 0x21bc002848302ce))))))))) (q (q (q (q (q (q (q (q (w 0x1a001c00b02c2 0x14241801303ea 0xe1c33d86828023 0x87a015c0130cbe) (w 0xa341bb8197047e 0x2df4096802b01fa 0x213c00980050016 0x4c003859f0022)) (q (w 0x255400180050906 0xc003859f0b4a 0x56400980050906 0x4c18780068023) (w 0x44015c0050906 0x2c00989cd0006 0x2bb43fe805a8007 0xbdc0d7857f04d2))) (q (q (w 0x1982008c32704ca 0x2a040b380110046 0x2c0028483071a 0x52008c0030026) (w 0x4c00580eb130e 0x8e0028483000e 0xc5201bc0c30009 0x24c32f86dd1816)) (q (w 0xee3468013000a 0x12fc01d884b0029 0xdc4078249003a 0x167c05980770046) (w 0x120c00980070b4a 0x3540e7401d800a 0x544a3402388a6 0x20dc4a589510046)))) (q (q (q (w 0x1694005801d1612 0x142418013000e 0xc008802b02b2 0xe009800b139a) (w 0xc4d5859f017d 0x1404984830016 0x1dc0f640038026 0xa003c0050006)) (q (w 0x69a008c005008e 0x40c32e800b0926 0x2e0f680050006 0x4479a80050006) (w 0x21aa008c0070072 0x2c00880070072 0xe00380050006 0x134031804b05d1))) (q (q (w 0x31aa002c0030026 0xf2420d84b30cb2 0x169c04983a10936 0x1408080030026) (w 0x1e0098003165a 0x2e08080050235 0x169c2dc80211355 0x3faa008c0030026)) (q (w 0x31ac1cf83c706ee 0xc00985a70b66 0x4c00185bd1fb6 0xa340ba8c6a802b) (w 0xc00985a700de 0x4c2de8fdb003b 0x5d414640218006 0xe647ed402380de))))) (q (q (q (q (w 0x16f40108c6b002a 0x197c0e5800b0b4e 0xe6200ac0030026 0x6b403440218196) (w 0x4c2d3886f0022 0x8c01040118006 0x14d40088b2d0043 0x72c0058093002a)) (q (w 0x2e00180130cbe 0x4600180a90025 0x273c1e4841b0965 0x1c00e8011073e) (w 0x38ba003c0130126 0x844d24005800a 0x169c2dc807d000a 0x40c32e80030026))) (q (q (w 0x2cb4081865d000e 0x1600580030026 0x2244701400792f6 0x21c596400b995a) (w 0x30fc00180130023 0x1a00ac0030026 0x16e400283b90a22 0x1e00a80030026)) (q (w 0x1f7400ec3fd12b9 0x1400980150cc2 0x16e404280408043 0x4c00a80030b4e) (w 0xd0c0038021000a 0x5400686610fba 0x1e2a010c0070026 0x840df835d010a)))) (q (q (q (w 0x169c2dc8005000e 0x4c00a800d0006 0x132c51c81868043 0x3d040df87dd00f6) (w 0x60c1dc866103d6 0x267c48584490182 0x25844ca888312e6 0x3400185b30042)) (q (w 0x860028013002a 0x8e1dc85b90a21 0x19843ee801d000d 0x760028013002a) (w 0xbdc5dd8ce90285 0x162c1c58b310c26 0x155c32d83e70bce 0x19cc28283851d7a))) (q (q (w 0x169c2dc896f12c6 0x1f9c37f80070042 0x280c4ed87dd13be 0x19843f28a410fb6) (w 0x4c00a800d0006 0x19843ee83fd003a 0x75a00ec0070026 0x343c580b3065a)) (q (w 0x5400e81bf000e 0xc00985a7000a 0x25a2003c00510d2 0x6fc2dc80070182) (w 0x4c0028015003a 0x9c0df40078006 0x25cc4cf83b90182 0x1c4b089951106)))))) (q (q (q (q (q (w 0x540068021053a 0xc00285b30b4e 0xdb406840038026 0x36c0ca82cd0a26) (w 0xc24b8453010e 0xe943e4828c800b 0x309a003c6590736 0x9040038005010e)) (q (w 0x114c24b815f0af6 0x193c07b40078006 0x4e0018553025e 0x156c4c68e291f95) (w 0x57c00380030026 0x16f407740078006 0x57c13f810908c2 0x4e0018007010e))) (q (q (w 0x3f2a00ac00309f5 0xc16681950c86 0x2634273846a803b 0xb342c08015003a) (w 0x7600180db032a 0x1abc29a86e10901 0x1fbc43740218006 0xb12013c4a91c86)) (q (w 0xfa4489402b8006 0xa4013802b07e2 0x7404385590042 0x160428682908043) (w 0x4bc1fb873f0066 0x36c23080211f8a 0x269a010c0030476 0x1fbc4e285a91432)))) (q (q (q (w 0x53c4ab891510ee 0x6fc27387b70016 0x21c06d801d0042 0x1c00980030476) (w 0x7a003c00302be 0x12b4588400b8006 0xdb41cb810f051a 0xb34002857b092e)) (q (w 0xc084400581b6 0x65423480048027 0x1600181390006 0x1840ed80530231) (w 0xc5c1bf8211051a 0x49c1cb849104e2 0xb341488581052e 0x1c346846901b6))) (q (q (w 0xafa00ec003032a 0x21da008c0870022 0x15ca00fc7ef0e76 0x1a3423486351fc6) (w 0x1e0018195000e 0xa4400380870641 0xb3406d81950a02 0x740df8fc50006)) (q (w 0xa5a002c011000a 0x3c8a003c273019e 0xc0034011864e 0x76001837a800f) (w 0x3a5200ac0150009 0xc9c070812f1bde 0xa44f980030a0a 0xa404382128043))))) (q (q (q (q (w 0xb32002c015000a 0x1b40e440158006 0xc3514027851a 0x244103808e8057) (w 0x7fc0f084b5036a 0x24201bc00300c2 0x1b428581e1036e 0xe5c01b828d004e)) (q (w 0x11a40af80378006 0x14d43708015032a 0xc847e540398006 0x1840f081b501da) (w 0x6542348397004e 0xc002868d038e 0x4c00a802b0072 0x140068fc48057))) (q (q (w 0x13840b2402b8056 0x2bec0158005001a 0xee0028bf08073 0xae01580391659) (w 0x3c1cf8d450209 0x2eb2007c9a7047a 0xe64de86af09c2 0x782015c02b1f89)) (q (w 0x1cec7aa4041836a 0x73432186bc8087 0x65424180050772 0x782023c003059a) (w 0x1dc4e680ed036e 0x11c39d8adb0086 0x10e00182cd032a 0x57c2cf818d1355)))) (q (q (q (w 0x3a44b789c11ac2 0x1400684830086 0x1cec01140438006 0x244483e8483000a) (w 0x14006802b0086 0x8cc09940239f8a 0xbf40af80051dc2 0xdec11d402b8006)) (q (w 0x34c0164043839a 0xa32016c0030c86 0xc0698d850b26 0x11a406b8290808f) (w 0x2b5a025c003000a 0x10a026c66f05f2 0x132021c0030cbe 0x10c3468003025e))) (q (q (w 0x8e01d80230a6a 0x25a201dc1cd0265 0xc14b4043800a 0x13e0018298809b) (w 0x38a029c0030521 0xc22e40598006 0x17e001845e80b7 0x11a2031c00308c5)) (q (w 0xc13740658006 0x1be001830c80d3 0x2c02038c00308d5 0xc25340738006) (w 0x1f6001809080f7 0x153203fc0030a01 0xc2a840818006 0x21600183fe8107))))))) (q (q (q (q (q (q (w 0x163a043c0030aa5 0xc2e640898006 0x23e00186028117 0x191a048c0030c3d) (w 0xc32640938006 0x25e00183f6812b 0x177a04ec00314e9 0xc347409f8006)) (q (w 0x29600188ee8143 0x57a054c0030955 0xc2c040ab8006 0x2ce00186b0815b) (w 0x156a05ac0030c91 0xc1d640b78006 0x29e00180a68177 0xf205ec0030585))) (q (q (w 0xc097403d8006 0x30e00180d2817f 0xdb2062c00301b5 0xc0ca40c98006) (w 0x33600183a68197 0x5ca022c0030089 0xc0c940cf8006 0x34e001839681a3)) (q (w 0x6ca06ac0030a15 0xc2a140d78006 0x31e00180c681b3 0xeba06dc00309bd) (w 0xc0e340df8006 0xe00180dc81c3 0x54069812d004d 0x10206ec0cb00ca)))) (q (q (q (w 0x12c013807d00c2 0x32c032801501a6 0x10606e8320804f 0x4c4c5807d937a) (w 0x7342bc80230056 0x169c4c6402b8086 0x169c05889bc81a7 0x8c015898b12f6)) (q (w 0xae02181cd0156 0x34a071c64b0079 0x2dc463d40d3803a 0x15e4209807c81cb) (w 0x412203ec0231316 0x244073c08b201e 0x14032807b0c46 0x4a074c0150196))) (q (q (w 0x3a44de80c100fa 0x262c015868d0086 0x39443a407d8046 0x409c193801d12f6) (w 0x6ac2d389bd017e 0x8c032802b00fa 0x1f6011898a8057 0x18a401b869f0095)) (q (w 0x12e03280cb002a 0x2d74699806b03cd 0x209c035caa70186 0x13bc037887502ba) (w 0x1f4060897b0302 0x269401489bd0086 0x5407040e58056 0x39459680e1800a))))) (q (q (q (q (w 0x34060897b0222 0x1f44d28029137a 0x244c00280430056 0x104c37080368057) (w 0x1abc03280cb002a 0x252c06984e2806f 0x2ac01b85bb0046 0x101a01bc02b0d5e)) (q (w 0x36944c285e719d6 0x1b7c043898d1e46 0xac19380370d1a 0x6fa01bc0230d5e) (w 0x10401bc0370046 0x10e088804a8083 0x9a025c0dd006d 0x1abc055804301ba))) (q (q (w 0x104c0514027806e 0x106015804b0082 0x1a34020811101c1 0x9e01b86af004e) (w 0x8c2d381590119 0xf3c0134041804e 0x2c401c40418082 0x10e05289568073)) (q (w 0xdc01585bb0072 0xe602080ab004e 0xaa020c8e71385 0x1f6013804b8b72) (w 0x1bc0ae806b1051 0x21dc7e8802909de 0xe401480ab00fa 0x744d34039806e)))) (q (q (q (w 0x9c01585a300fa 0x2e847e0819880d7 0x1a3435786dd206a 0x21dc12b86d110a2) (w 0x1f421a806b0052 0xdc01380050b46 0xfa013c02b0072 0xe6002894701ae)) (q (w 0xdc01c80c10025 0x1b6c8074039804e 0x19bc31190490116 0x251c4b582d3069a) (w 0xfe065800500ca 0xb4c1a6862301cd 0x8da035c0cb00ca 0x1ac03ec87701ae))) (q (q (w 0x1411d80430002 0xdc01c803f004e 0xee401d84748073 0x21e0258038807f) (w 0x25f2045c00503d1 0x10fc0fb408d8842 0x145c02e89ef091e 0x21dc19380f302ba)) (q (w 0x168c0468449000a 0x9c01c80870116 0x1fd202ec02b006e 0x2fc06c886f00ea) (w 0x17401488490052 0xfc2d182570da2 0xac00280390116 0x253a02ec027010e)))))) (q (q (q (q (q (w 0x168c02e89570052 0xe601580870072 0x26c2cf80e10fad 0xed401b802b000a) (w 0xde01380130072 0xdc23a80e1085d 0xed4013802b000a 0x24403d40278072)) (q (w 0x14065802705a6 0xac2dd8039076a 0x197c0f440278072 0xe607d896a806f) (w 0x3c402ec11101b9 0x1ee0098005001a 0x37203cc0791319 0x1ec4ab89c50092))) (q (q (w 0x9c01180790026 0x3406089908027 0x255c241807c8093 0x9c01c8049131a) (w 0x4e00980050046 0x1ee00985b70055 0x30c06c8051022d 0x25f4028cfc9002a)) (q (w 0x98c506407b80f6 0x32c03280c3009a 0x3844d3838f002a 0x1652000c3b50002) (w 0x120c000804d9a82 0x1ec024898d0026 0x9c00280230072 0xd1419980e88003)))) (q (q (q (w 0x140328413037e 0x9c00082d30046 0x4e02b80788003 0x3a025c04b0001) (w 0x12c4e289570b46 0x16ec000802b004e 0x1e2a007c0010056 0x4c007897d001a)) (q (w 0x3e00280270046 0x22341e583fb2045 0x10fc03a8f150342 0x21dc0178de30ca6) (w 0x6142ab80050906 0x269c02685571bc6 0x1244e289570b46 0x4c00784830072))) (q (q (w 0xac0028023004e 0x16ec000400f8002 0x2082007c00f0056 0x5640ae8845014e) (w 0x21ac015800f0046 0x29c0c7402f8046 0x3c013802b0a72 0x3c017864f007a)) (q (w 0x9c861802a805f 0x38c000800f0052 0xbc0078023037e 0x2454006805c8003) (w 0x401189090826 0x104c48a8adb000a 0x16e448a400f8002 0x4007802b003a))))) (q (q (q (q (w 0x1ac2d08902801f 0xa44868ca50056 0x14007835d122a 0x11a013c0010046) (w 0x20e440b82ed0126 0x246400d815d046a 0xac03280731aca 0x2434482803f120e)) (q (w 0x3c1ae89150052 0x8c4848027000a 0x6005800110be 0x45c08080fd09ad) (w 0x420a002c015018a 0x16ac436400f8002 0x3c869800102c2 0x14a007cfc721a6))) (q (q (w 0x284146805901a2 0x4cc00e800e8047 0x2c42f400f801e 0x1cec055402782c2) (w 0x44cd83390057 0x26f4288802a805f 0x2c48a402b801e 0xfe005890a807b)) (q (w 0x196c06f80c70519 0x544c9890b019e 0xfa025c00100c6 0x2c489404d8002) (w 0xae015802680a7 0x189404786a100e1 0x3ff202ccbd9012e 0xac16980ab016a)))) (q (q (q (w 0x120c015803b12d2 0x1b7c04b405d801e 0x174346802b0d5e 0x19600c884080bb) (w 0x242c4868d931205 0x702035c00b0002 0x9fc01e800f04fe 0x7345f8800f0156)) (q (w 0x404f4071801e 0x2f6203ac0ab1ffa 0x67a03cc0bf011e 0x1e431282170106) (w 0x31405f8bd90112 0x1e6015805d0002 0x1dd2010c021001d 0x2040058f55008e))) (q (q (w 0x1e401080730002 0x8603a802b00ba 0x11e241803b12d1 0x2fc3f780c30691) (w 0x59c1da816900ca 0x3c0158021004e 0x5e00b894680cb 0x5c265801900d5)) (q (w 0x3c282804700ca 0x84015802900ba 0x8c03082de802f 0x59c212885105da) (w 0x542e8873b064e 0x5c0078505005e 0x167c025402180e2 0xf2011c0011336)))))))) (q (q (q (q (q (q (w 0x5c011802b8b56 0x7c00740218042 0xf74212401f80e2 0x269c05e806907b2) (w 0x18c23086af122a 0x1342ce85d10b56 0x3c010801f0a0a 0x25aa00fc071002e)) (q (w 0xe4c01740218e76 0x401f80218042 0x1c400f80210056 0x16200fc017001e) (w 0x7c05580bf018a 0x1b7c04b801e8043 0x8635780210d1a 0xec21a859712c1))) (q (q (w 0x120c00b801f0cbe 0x8e0008021001e 0x1a3436f83f5003d 0xda011c6af0046) (w 0x7c00b800f0032 0x5e01380230042 0x3e00b8057001d 0x266200bc159108d)) (q (w 0x49c7ad40198002 0x40078063002a 0x213c06b8a3c803f 0x16cc000887502b2) (w 0x744de40198032 0x49a00cc0190476 0x540078fc900c6 0x8e10c819e8043)))) (q (q (q (w 0x21ba00cc7ef0031 0x31401240278b36 0x14c00c8874804b 0xc011804e8033) (w 0x30c054800902f6 0x13bc037805f002a 0xe00080ab001e 0x2ac00180950059)) (q (w 0x211c2d588508007 0x56400080190006 0x21b42d588768007 0xe00080030032) (w 0x2606b80991091 0x22011c6b510a1 0x3c01180110b72 0x1abc00c868d0dba))) (q (q (w 0x16e404c8b7c8013 0x46000800f0032 0x444cd81fd00a1 0x400c800905f6) (w 0x25cc2d5823a8013 0x400c80030012 0x242c2d589148007 0xe00180010032)) (q (w 0x260008c970031 0x3c00490730085 0xe00580030002 0xc32f801d0475) (w 0x3b7450285ca8007 0x211c4c98961064e 0x433980191216 0x462d580188013))))) (q (q (q (q (w 0x3c060801f12c1 0x16e400880010006 0xbb416b40118032 0x264c2d180188047) (w 0x4008899b0052 0x3f2200fc01f0057 0x4400a8ea1016a 0xb5c437402d801e)) (q (w 0x64014803118ea 0x3c29a80410006 0x44010402f8022 0x842cb802e8043) (w 0x86016801f0032 0x4443b87ef0005 0x82016c011122a 0x7e00f80190b5e))) (q (q (w 0x734020806712d5 0x44001800f0a6a 0xc80589608043 0x8c013402f8002) (w 0x10c036828d019a 0x30c06b80d91b0a 0x540018019001e 0x16c01480210022)) (q (w 0x242a008c02f001f 0xb400f8011001e 0x165c00c400f8002 0x212400d886e8023) (w 0xa4001801112c6 0xb4014800f0012 0xaa001c01f0042 0x2c00c80030b5e)))) (q (q (q (w 0x260c09380168007 0x267c0068063094a 0xc00080150172 0x242c000899b10da) (w 0x3e2cc80098002 0x92008c5b101e1 0x35c7e44017802a 0x2200dc00f0033)) (q (w 0x3c00d89570b36 0xd400940098016 0xc4c08039016e 0xe7c0428d1c801f) (w 0x1184649800100ee 0x260400489ab001e 0x3e0008003002a 0x3541af82ed02d5))) (q (q (w 0x4c68e83c70996 0xe404c8077073e 0x1400880030002 0x244d5800f138e) (w 0xc00a8981133e 0x15414640058002 0x5403b80830232 0x324056807f1926)) (q (w 0xcc04e8063000e 0x5400489ab0072 0x112003c0010006 0x59c1448dc506d2) (w 0x1242d585b11ac2 0x267c4dc84610892 0x1400380010006 0x1600180af1232)))))) (q (q (q (w 0x1600280170019 0x1600280011479 0x41cc4ab40078032 0x2c0008005000e) (w 0x26ac2cb89c0800b 0xc4cf80050052 0x192c06d40078002 0x2702002c005000e)) (q (w 0x64457240078006 0x255405d80b304f2 0x25a400390d30302 0x38c2de89bc800f) (w 0x1c00280031382 0xa44c94007a1a6 0x1465e85af0b46 0x118400380098002))) (q (w 0x27142d9899e800f 0x600080050006 0x1c00680091379 0x1600e80018002) (w 0x15c0b0800910e9 0x14000865f0476 0xb 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,248),(1,127),(2,224),(4,113),(113,17114800353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2752736 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (w 0x38c00180091381 0x50002 0x0 0x0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h58 h59 h64 h76 h79 h108 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752736 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1941 101),Z2862⟩,⟨⟨Z291,Z3983,Z291,Z291⟩,(R (R Z1310 u28 28) u58 58),(R Z2169 u108 108),(R u121 Z3132 121)⟩,⟨⟨(R u76 Z547 76),Z4052,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1519,Z2385,Z3341⟩,⟨⟨Z894,Z4132,Z894,Z894⟩,Z1759,(R u52 Z2604 52),Z3680⟩⟩,⟨⟨⟨Z35,Z3909,Z35,Z35⟩,Z1129,(R u101 Z1995 101),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z434 65),Z4001,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1355,(R Z2221 u108 108),Z3200⟩,⟨⟨(R Z639 u5 5),Z4082,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u32 Z1557 32),Z2411,Z3501⟩,⟨⟨Z933,Z4148,Z933,Z933⟩,Z1800,(R u52 Z2653 52),Z3742⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3950,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1168 85),(R Z2058 u120 120),(R u121 Z2978 121)⟩,⟨⟨(R Z480 u12 12),Z4017,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1422,Z2330,Z3245⟩,⟨⟨Z705,Z4100,Z705,Z705⟩,(R (R Z1602 u79 79) u96 96),Z2469,Z3569⟩,⟨⟨Z981,(R Z4164 u120 120),Z981,Z981⟩,Z1857,(R u37 (R u21 Z2716 21) 37),Z3810⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z3967 u79 79),(R u76 Z175 76),(R u76 Z175 76)⟩,(R (R Z1232 u96 96) u120 120),Z2117,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z504,Z4034,Z504,Z504⟩,(R u85 Z1482 85),Z2362,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z4116,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,Z1723,(R u52 Z2553 52),Z3632⟩,⟨(R Z1039 u116 116),(R u101 Z1898 101),Z2798,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R Z2883 u64 64)⟩,⟨⟨Z333,Z3989,Z333,Z333⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨⟨(R Z564 u79 79),Z4056,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1543,Z2390,Z3418⟩,⟨⟨Z903,Z4136,Z903,Z903⟩,Z1763,Z2639,Z3712⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3915,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),(R u101 Z2000 101),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z443 65),Z4005,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2284 37),Z3208⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4086,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R u32 Z1561 32),Z2420,Z3515⟩,⟨⟨Z944,Z4152,Z944,Z944⟩,Z1810,(R u52 Z2657 52),Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1182,(R u57 Z2067 57),(R u121 Z2982 121)⟩,⟨⟨(R u76 Z489 76),Z4022,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1429,Z2340,Z3258⟩,⟨⟨(R Z720 u80 80),Z4104,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u32 (R u16 Z1609 16) 32),(R (R Z2484 u80 80) u108 108),Z3575⟩,⟨Z988,(R (R Z1869 u108 108) u116 116),(R u101 (R u85 Z2742 85) 101),Z3825⟩⟩,⟨⟨⟨Z179,(R Z3971 u79 79),Z179,Z179⟩,(R u57 Z1245 57),(R (R Z2138 u44 44) u58 58),(R Z3101 u108 108)⟩,⟨⟨Z524,Z4039,Z524,Z524⟩,(R u85 Z1493 85),Z2368,Z3319⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R Z4120 u120 120),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,Z1732,(R Z2566 u58 58),Z3641⟩,⟨(R u21 Z1046 21),(R u37 Z1910 37),Z2811,Z3865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3899,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1104 85),(R u37 Z1971 37),(R u57 Z2927 57)⟩,⟨⟨(R Z401 u80 80),Z3993,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1335,Z2207,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u76 Z605 76),Z4060,(R u76 Z605 76),(R u76 Z605 76)⟩,(R Z1547 u96 96),Z2398,Z3428⟩,⟨⟨Z922,Z4140,Z922,Z922⟩,Z1774,(R Z2644 u116 116),Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3941,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1144 21),Z2028,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z450 65),(R Z4009 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1375,(R u101 Z2311 101),Z3225⟩,⟨⟨Z671,Z4090,Z671,Z671⟩,Z1569,(R Z2433 u79 79),Z3522⟩,⟨⟨Z959,Z4156,Z959,Z959⟩,Z1815,(R u52 Z2661 52),Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3958,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1193 32),(R u57 Z2080 57),(R u121 Z3029 121)⟩,⟨⟨(R u76 Z496 76),Z4026,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u76 Z1436 76),Z2345,Z3262⟩,⟨⟨(R u16 Z725 16),Z4108,(R u16 Z725 16),(R u16 Z725 16)⟩,(R u37 (R u1 Z1672 1) 37),Z2488,Z3589⟩,⟨Z1018,(R u37 Z1879 37),Z2764,Z3833⟩⟩,⟨⟨⟨Z183,(R Z3975 u79 79),Z183,Z183⟩,(R u121 Z1268 121),(R (R Z2143 u44 44) u58 58),Z3105⟩,⟨⟨Z530,Z4043,Z530,Z530⟩,Z1507,Z2372,Z3325⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4124,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1751,(R Z2590 u116 116),Z3651⟩,⟨(R u85 Z1061 85),(R u101 Z1933 101),Z2824,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3904,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),(R u101 Z1985 101),(R u121 Z2931 121)⟩,⟨⟨(R Z405 u80 80),Z3997,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1339,(R Z2217 u108 108),Z3193⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4064,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,(R Z1552 u96 96),Z2402,Z3488⟩,⟨⟨Z927,(R Z4144 u120 120),Z927,Z927⟩,Z1796,(R u52 Z2649 52),Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3945,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1158 85),Z2048,(R u121 Z2974 121)⟩,⟨⟨Z469,Z4013,Z469,Z469⟩,Z1390,(R u101 Z2320 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z678,(R Z4096 u120 120),Z678,Z678⟩,Z1579,(R u16 Z2450 16),Z3563⟩,⟨⟨Z970,Z4160,Z970,Z970⟩,(R u52 Z1824 52),(R u52 Z2665 52),Z3780⟩⟩,⟨⟨⟨Z139,(R Z3962 u79 79),Z139,Z139⟩,(R u32 Z1202 32),(R u121 Z2102 121),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z500 76),(R Z4030 u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,(R u21 Z1456 21),Z2356,Z3296⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z4112,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,(R u101 (R u65 Z1698 65) 101),Z2541,Z3614⟩,⟨Z1029,(R u101 Z1891 101),Z2776,Z3854⟩⟩,⟨⟨⟨Z190,(R Z3979 u79 79),Z190,Z190⟩,(R u121 Z1280 121),(R Z2164 u108 108),(R u57 Z3117 57)⟩,⟨⟨(R Z534 u12 12),Z4047,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u32 Z1515 32),Z2376,Z3331⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4128,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1755,Z2594,Z3665⟩,⟨(R u85 Z1066 85),(R u101 Z1937 101),Z2851,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1076,Z1957,Z2863⟩,⟨⟨Z293,Z3984,Z293,Z293⟩,(R (R Z1311 u28 28) u58 58),Z2170,(R u121 Z3137 121)⟩,⟨⟨(R u76 Z548 76),Z4053,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1532,Z2387,Z3403⟩,⟨⟨Z897,Z4133,Z897,Z897⟩,Z1760,Z2613,Z3707⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3910,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z437 65),Z4002,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1363 u28 28) u59 59),Z2222,Z3205⟩,⟨⟨(R Z642 u5 5),Z4083,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u32 Z1558 32),Z2413,Z3505⟩,⟨⟨Z934,Z4149,Z934,Z934⟩,Z1801,(R u52 Z2654 52),Z3746⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3951,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1169 85),(R Z2060 u120 120),(R u121 Z2979 121)⟩,⟨⟨(R Z481 u12 12),Z4018,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u76 Z1423 76),Z2332,Z3246⟩,⟨⟨Z715,Z4101,Z715,Z715⟩,(R (R Z1603 u79 79) u96 96),Z2475,Z3570⟩,⟨⟨Z982,Z4165,Z982,Z982⟩,(R (R Z1865 u108 108) u116 116),(R u37 (R u21 Z2719 21) 37),Z3816⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z3968 u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,Z1235,Z2122,Z3091⟩,⟨⟨Z505,Z4036,Z505,Z505⟩,(R u85 Z1487 85),Z2365,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4117,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,Z1726,(R u52 Z2554 52),Z3635⟩,⟨(R Z1040 u116 116),(R u101 (R Z1904 u69 69) 101),(R Z2802 u120 120),Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1083 21),(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3990,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1319,(R (R Z2194 u44 44) u59 59),Z3155⟩,⟨⟨(R u76 Z593 76),Z4057,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1544,Z2392,Z3422⟩,⟨⟨Z906,(R Z4137 u120 120),Z906,Z906⟩,Z1765,(R Z2641 u116 116),Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3916,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1141 21),Z2011,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z446 65),Z4006,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1367 u59 59),Z2299,Z3209⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4087,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u32 Z1562 32),Z2425,Z3517⟩,⟨⟨Z945,Z4153,Z945,Z945⟩,Z1811,(R u52 Z2658 52),Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3955,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1187 32),(R u57 Z2070 57),(R u121 Z3026 121)⟩,⟨⟨Z491,Z4023,Z491,Z491⟩,(R u76 Z1430 76),Z2341,Z3259⟩,⟨⟨(R Z721 u80 80),Z4105,(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2485 u80 80),Z3577⟩,⟨Z989,(R (R Z1870 u108 108) u116 116),(R u101 (R u85 Z2745 85) 101),Z3827⟩⟩,⟨⟨⟨Z180,(R Z3972 u79 79),Z180,Z180⟩,(R u57 Z1248 57),(R (R Z2140 u44 44) u58 58),(R (R Z3102 u108 108) u116 116)⟩,⟨⟨Z525,Z4040,Z525,Z525⟩,Z1496,Z2369,Z3321⟩,⟨⟨(R u16 (R Z799 u12 12) 16),Z4121,(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,Z1735,Z2586,Z3644⟩,⟨(R u21 Z1053 21),(R u37 Z1911 37),Z2814,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3900,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1105 85),(R u37 Z1972 37),(R u57 Z2928 57)⟩,⟨⟨Z402,Z3994,Z402,Z402⟩,Z1336,Z2211,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4061 u120 120),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,(R Z1548 u96 96),Z2399,Z3441⟩,⟨⟨Z923,Z4141,Z923,Z923⟩,Z1782,(R Z2645 u116 116),Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3942,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1154,Z2042,(R u121 Z2944 121)⟩,⟨⟨Z455,(R Z4010 u120 120),Z455,Z455⟩,Z1384,(R u101 Z2313 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u16 Z672 16),Z4092,(R u16 Z672 16),(R u16 Z672 16)⟩,Z1571,(R Z2434 u79 79),Z3524⟩,⟨⟨Z967,Z4157,Z967,Z967⟩,Z1817,(R u52 Z2662 52),Z3769⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3959,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1197 32),(R u121 Z2093 121),(R u121 Z3036 121)⟩,⟨⟨(R u76 Z497 76),Z4027,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u76 Z1440 76),Z2346,Z3263⟩,⟨⟨(R u16 Z727 16),Z4109,(R u16 Z727 16),(R u16 Z727 16)⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3591⟩,⟨Z1020,(R u37 (R Z1888 u5 5) 37),Z2767,Z3835⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z3976 u79 79),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u121 Z1271 121),Z2148,(R u57 Z3106 57)⟩,⟨⟨Z531,Z4044,Z531,Z531⟩,(R u32 Z1511 32),Z2373,Z3326⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4125,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1752,(R Z2591 u116 116),Z3653⟩,⟨(R u85 Z1062 85),(R u101 Z1934 101),Z2829,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3905,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1109 85),(R u101 Z1986 101),(R u121 Z2932 121)⟩,⟨⟨(R u1 Z408 1),Z3998,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1340,(R Z2218 u108 108),Z3197⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z4079,(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,Z1553,Z2404,Z3491⟩,⟨⟨Z929,Z4145,Z929,Z929⟩,Z1797,(R u52 Z2650 52),Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1159 85),Z2050,(R u121 Z2975 121)⟩,⟨⟨Z476,Z4014,Z476,Z476⟩,Z1391,(R u101 Z2322 101),Z3239⟩,⟨⟨Z681,Z4097,Z681,Z681⟩,Z1592,(R (R Z2456 u44 44) u64 64),Z3564⟩,⟨⟨Z971,Z4161,Z971,Z971⟩,(R Z1840 u44 44),(R u52 Z2666 52),Z3784⟩⟩,⟨⟨⟨Z141,(R Z3963 u79 79),Z141,Z141⟩,Z1214,(R u121 Z2106 121),(R u121 Z3040 121)⟩,⟨⟨(R u76 Z501 76),Z4031,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1470,Z2358,Z3302⟩,⟨⟨(R u16 Z781 16),Z4113,(R u16 Z781 16),(R u16 Z781 16)⟩,(R u101 (R u65 Z1703 65) 101),(R u52 Z2542 52),Z3615⟩,⟨Z1036,(R u101 Z1894 101),Z2777,Z3858⟩⟩,⟨⟨⟨Z284,(R Z3980 u79 79),Z284,Z284⟩,Z1282,(R Z2165 u108 108),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z541 76),Z4048,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u32 Z1516 32),Z2379,Z3333⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4129 u120 120),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1756,(R u52 Z2598 52),Z3666⟩,⟨(R u85 Z1068 85),(R u101 Z1938 101),(R Z2853 u120 120),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1077 21),Z1958,(R u52 Z2866 52)⟩,⟨⟨(R Z296 u69 69),Z3985,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1312 u28 28) u58 58),Z2188,(R u121 Z3138 121)⟩,⟨⟨Z554,Z4054,Z554,Z554⟩,Z1533,Z2388,Z3412⟩,⟨⟨Z898,Z4134,Z898,Z898⟩,Z1761,(R Z2620 u59 59),Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3911,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z440 65),Z4003,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1364 u28 28) u59 59),Z2276,Z3206⟩,⟨⟨Z651,Z4084,Z651,Z651⟩,(R u32 Z1559 32),Z2414,Z3509⟩,⟨⟨Z936,(R Z4150 u120 120),Z936,Z936⟩,Z1808,(R u52 Z2655 52),Z3747⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3952,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),(R Z2061 u120 120),(R u121 Z2980 121)⟩,⟨⟨(R u76 Z486 76),Z4020,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1424,Z2335,Z3247⟩,⟨⟨(R Z718 u80 80),Z4102,(R Z718 u80 80),(R Z718 u80 80)⟩,(R (R Z1604 u79 79) u96 96),(R Z2482 u108 108),Z3572⟩,⟨⟨Z983,Z4166,Z983,Z983⟩,(R Z1866 u108 108),(R u37 (R u21 Z2720 21) 37),Z3820⟩⟩,⟨⟨⟨Z177,(R Z3969 u79 79),Z177,Z177⟩,(R u57 Z1239 57),Z2124,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z510,Z4037,Z510,Z510⟩,(R u85 Z1488 85),Z2366,Z3317⟩,⟨⟨(R u16 Z792 16),Z4118,(R u16 Z792 16),(R u16 Z792 16)⟩,Z1727,(R u52 Z2557 52),Z3637⟩,⟨(R Z1041 u116 116),Z1905,(R Z2803 u120 120),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3897 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1085 21),(R u37 Z1969 37),(R u57 Z2924 57)⟩,⟨⟨(R u16 Z370 16),Z3991,(R u16 Z370 16),(R u16 Z370 16)⟩,Z1325,(R (R Z2195 u44 44) u59 59),Z3158⟩,⟨⟨(R u76 Z594 76),Z4058,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1545,Z2394,Z3424⟩,⟨⟨Z920,Z4138,Z920,Z920⟩,Z1770,(R Z2642 u116 116),Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3917,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),Z2017,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z447 65),Z4007,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1372,(R u101 Z2304 101),Z3210⟩,⟨⟨(R Z669 u69 69),Z4088,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 Z1563 32),(R Z2431 u79 79),Z3519⟩,⟨⟨Z954,(R Z4154 u120 120),Z954,Z954⟩,Z1813,(R u52 Z2659 52),Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3956,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1190 32),(R u57 Z2074 57),(R u121 Z3027 121)⟩,⟨⟨Z492,Z4024,Z492,Z492⟩,(R u76 Z1434 76),Z2342,Z3260⟩,⟨⟨Z722,Z4106,Z722,Z722⟩,Z1659,(R (R Z2486 u80 80) u108 108),Z3578⟩,⟨Z990,(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101),Z3829⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z3973 u79 79),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u57 Z1251 57),(R (R Z2141 u44 44) u58 58),(R (R Z3103 u108 108) u116 116)⟩,⟨⟨Z528,Z4041,Z528,Z528⟩,Z1500,Z2370,Z3322⟩,⟨⟨Z830,Z4122,Z830,Z830⟩,Z1749,(R Z2588 u116 116),Z3645⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1913 37),Z2815,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3901,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),(R u37 Z1974 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z403 u80 80),Z3995,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1337,Z2214,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4062,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,(R Z1549 u96 96),Z2400,Z3447⟩,⟨⟨Z924,Z4142,Z924,Z924⟩,Z1785,Z2646,Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3943,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1156 85),Z2044,(R u121 Z2945 121)⟩,⟨⟨Z459,Z4011,Z459,Z459⟩,Z1388,(R u101 Z2316 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u16 Z675 16),Z4093,(R u16 Z675 16),(R u16 Z675 16)⟩,Z1572,Z2435,Z3525⟩,⟨⟨Z968,Z4158,Z968,Z968⟩,Z1818,(R u52 Z2663 52),Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3960,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1199 32),(R u121 Z2096 121),(R u121 Z3037 121)⟩,⟨⟨(R u76 Z498 76),Z4028,(R u76 Z498 76),(R u76 Z498 76)⟩,(R Z1442 u96 96),Z2348,Z3291⟩,⟨⟨(R u16 Z730 16),(R Z4110 u120 120),(R u16 Z730 16),(R u16 Z730 16)⟩,(R u37 (R u1 Z1678 1) 37),Z2511,Z3596⟩,⟨Z1023,(R u101 Z1889 101),Z2768,Z3840⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z3977 u79 79) u120 120),(R u76 Z185 76),(R u76 Z185 76)⟩,(R u121 Z1274 121),Z2152,(R u57 Z3111 57)⟩,⟨⟨Z532,Z4045,Z532,Z532⟩,(R u32 Z1512 32),Z2374,Z3327⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4126,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1753,Z2592,Z3661⟩,⟨(R u85 Z1064 85),(R u101 Z1935 101),Z2849,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3907,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u121 Z2933 121)⟩,⟨⟨(R u1 Z411 1),Z3999,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1341,(R Z2219 u108 108),Z3198⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z4080,(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,(R u32 Z1554 32),Z2406,Z3495⟩,⟨⟨Z930,Z4146,Z930,Z930⟩,Z1798,(R u52 Z2651 52),Z3737⟩⟩,⟨⟨⟨Z87,Z3948,Z87,Z87⟩,(R u85 Z1166 85),Z2052,(R u121 Z2976 121)⟩,⟨⟨Z478,Z4015,Z478,Z478⟩,Z1392,Z2325,Z3240⟩,⟨⟨(R u16 Z683 16),Z4098,(R u16 Z683 16),(R u16 Z683 16)⟩,Z1597,Z2463,Z3566⟩,⟨⟨Z972,(R Z4162 u120 120),Z972,Z972⟩,Z1845,(R u52 Z2667 52),Z3786⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z3964 u79 79),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1220,(R u121 Z2109 121),(R u121 Z3041 121)⟩,⟨⟨Z502,Z4032,Z502,Z502⟩,(R u85 Z1475 85),Z2359,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z4114,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,(R u101 (R u65 Z1704 65) 101),(R u52 Z2545 52),Z3619⟩,⟨(R Z1037 u116 116),(R u101 Z1895 101),Z2796,Z3859⟩⟩,⟨⟨⟨Z287,Z3981,Z287,Z287⟩,Z1288,(R Z2166 u108 108),(R u57 Z3124 57)⟩,⟨⟨(R u76 Z542 76),Z4049,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1517,Z2382,Z3337⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4130,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1757,(R u52 Z2600 52),Z3668⟩,⟨(R u85 Z1069 85),(R u101 Z1939 101),(R Z2855 u120 120),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3885,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u52 Z2872 52)⟩,⟨⟨(R Z298 u69 69),Z3986,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1313 u58 58),(R (R Z2191 u44 44) u59 59),(R u121 Z3143 121)⟩,⟨⟨Z558,Z4055,Z558,Z558⟩,Z1536,Z2389,Z3415⟩,⟨⟨Z901,Z4135,Z901,Z901⟩,Z1762,Z2636,Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3914 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z441 65),Z4004,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2278 37),Z3207⟩,⟨⟨Z654,Z4085,Z654,Z654⟩,(R u32 Z1560 32),Z2416,Z3512⟩,⟨⟨Z941,Z4151,Z941,Z941⟩,Z1809,(R u52 Z2656 52),Z3752⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3953,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1171 85),Z2064,(R u121 Z2981 121)⟩,⟨⟨(R u76 Z488 76),Z4021,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u76 Z1428 76),Z2339,Z3252⟩,⟨⟨(R Z719 u80 80),Z4103,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u32 Z1608 32),(R (R Z2483 u80 80) u108 108),Z3574⟩,⟨⟨Z985,Z4167,Z985,Z985⟩,(R (R Z1868 u108 108) u116 116),(R u101 (R u85 Z2736 85) 101),Z3823⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z3970 u79 79),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 Z1242 57),Z2135,(R Z3100 u116 116)⟩,⟨⟨Z512,Z4038,Z512,Z512⟩,(R u85 Z1490 85),Z2367,Z3318⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z4119,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,Z1729,Z2560,Z3639⟩,⟨(R u21 Z1044 21),(R u37 Z1908 37),Z2806,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3898,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),(R u37 Z1970 37),(R u57 Z2925 57)⟩,⟨⟨(R Z400 u80 80),Z3992,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1328,(R Z2196 u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u76 Z599 76),Z4059,(R u76 Z599 76),(R u76 Z599 76)⟩,Z1546,Z2395,Z3427⟩,⟨⟨Z921,Z4139,Z921,Z921⟩,Z1773,(R Z2643 u116 116),Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3940 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1143 21),Z2024,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z449 65),Z4008,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1373,(R u101 Z2310 101),Z3211⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4089,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1566,(R Z2432 u79 79),Z3521⟩,⟨⟨Z956,(R Z4155 u120 120),Z956,Z956⟩,Z1814,(R u52 Z2660 52),Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3957 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1191 32),(R u57 Z2076 57),(R u121 Z3028 121)⟩,⟨⟨Z495,Z4025,Z495,Z495⟩,Z1435,Z2343,Z3261⟩,⟨⟨(R Z723 u80 80),Z4107,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2487 u80 80) u108 108),Z3579⟩,⟨(R Z1010 u28 28),(R u37 Z1875 37),Z2753,Z3830⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z3974 u79 79),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u121 Z1265 121),(R Z2142 u58 58),(R (R Z3104 u108 108) u116 116)⟩,⟨⟨Z529,Z4042,Z529,Z529⟩,(R u32 Z1501 32),Z2371,Z3323⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4123,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1750,(R Z2589 u116 116),Z3649⟩,⟨(R u85 Z1060 85),(R u101 Z1932 101),Z2823,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3902,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1107 85),Z1983,(R u121 Z2930 121)⟩,⟨⟨(R Z404 u80 80),Z3996,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1338,Z2215,Z3187⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4063,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,(R Z1550 u96 96),Z2401,Z3471⟩,⟨⟨Z925,Z4143,Z925,Z925⟩,Z1788,(R u52 Z2648 52),Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3944,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1157 85),Z2046,(R u121 Z2973 121)⟩,⟨⟨Z465,Z4012,Z465,Z465⟩,Z1389,(R u101 Z2317 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z677,(R Z4095 u120 120),Z677,Z677⟩,Z1573,(R u16 Z2439 16),Z3540⟩,⟨⟨Z969,Z4159,Z969,Z969⟩,(R u52 Z1821 52),(R u52 Z2664 52),Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3961 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1200 32),(R u121 Z2100 121),(R u121 Z3038 121)⟩,⟨⟨(R u76 Z499 76),Z4029,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u21 Z1449 21),Z2353,Z3293⟩,⟨⟨(R u16 Z731 16),Z4111,(R u16 Z731 16),(R u16 Z731 16)⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3610⟩,⟨Z1026,(R u101 Z1890 101),Z2770,Z3841⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z3978 u79 79),(R u76 Z187 76),(R u76 Z187 76)⟩,(R u121 Z1277 121),Z2161,(R u57 Z3112 57)⟩,⟨⟨(R Z533 u12 12),(R Z4046 u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,(R u32 Z1513 32),Z2375,Z3328⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4127,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1754,(R Z2593 u116 116),Z3663⟩,⟨(R u85 Z1065 85),(R u101 Z1936 101),Z2850,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1112 85),(R u101 Z1988 101),(R u121 Z2934 121)⟩,⟨⟨Z429,Z4000,Z429,Z429⟩,Z1353,(R Z2220 u108 108),Z3199⟩,⟨⟨Z618,Z4081,Z618,Z618⟩,(R u32 Z1556 32),Z2409,Z3500⟩,⟨⟨Z932,Z4147,Z932,Z932⟩,Z1799,(R u52 Z2652 52),Z3739⟩⟩,⟨⟨⟨Z88,Z3949,Z88,Z88⟩,(R u85 Z1167 85),Z2055,(R u121 Z2977 121)⟩,⟨⟨Z479,Z4016,Z479,Z479⟩,Z1393,Z2329,Z3242⟩,⟨⟨(R u16 Z684 16),Z4099,(R u16 Z684 16),(R u16 Z684 16)⟩,(R (R Z1600 u79 79) u96 96),Z2464,Z3568⟩,⟨⟨Z980,(R Z4163 u120 120),Z980,Z980⟩,Z1848,(R u37 (R u21 Z2710 21) 37),Z3787⟩⟩,⟨⟨⟨Z173,(R Z3965 u79 79),Z173,Z173⟩,(R (R Z1230 u96 96) u120 120),Z2112,Z3052⟩,⟨⟨Z503,Z4033,Z503,Z503⟩,(R u85 Z1481 85),Z2361,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R u16 Z786 16),Z4115,(R u16 Z786 16),(R u16 Z786 16)⟩,Z1712,Z2548,Z3620⟩,⟨(R Z1038 u116 116),(R u101 Z1896 101),Z2797,Z3860⟩⟩,⟨⟨⟨Z288,Z3982,Z288,Z288⟩,Z1294,(R Z2167 u108 108),Z3129⟩,⟨⟨(R u76 Z546 76),Z4051,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1518,Z2383,Z3339⟩,⟨⟨Z883,Z4131,Z883,Z883⟩,Z1758,(R u52 Z2601 52),Z3670⟩,⟨(R u85 Z1073 85),(R u101 Z1940 101),(R Z2856 u120 120),Z3881⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
