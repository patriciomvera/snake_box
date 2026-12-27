import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2349960 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 16040714439) (lf 3424599) (lf 141838207991812)) (node (lf 47832446984199) (lf 123710025162959) (lf 117658213859356) (lf 47832446984199)) (node (lf 1368103) (lf 13503521126143398363182) (lf 1368103) (lf 1368103)) (node (lf 105015777091751) (lf 3350935) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 7231862348606289805445) (lf 6241689621) (lf 3359079) (lf 7231862348606289805445)) (node (lf 118209782145159) (lf 9445746397716005191840) (lf 1835104) (lf 118209782145159)) (node (lf 10920940892388331929636) (lf 9445818464107210014928) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8523341883) (lf 3490077) (lf 8523341883) (lf 8523341883))) (node (node (lf 84122371432583) (lf 118761685827734) (lf 3449251) (lf 84122371432583)) (node (lf 981886983818403986) (lf 13208364209916567371846) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228259887) (lf 1007707) (lf 4228259887) (lf 4228259887)) (node (lf 1613893) (lf 3408183) (lf 1613893) (lf 1613893))) (node (node (lf 172051) (lf 6510321693) (lf 1179664) (lf 172051)) (node (lf 2214797329) (lf 7584161833) (lf 2214797329) (lf 2214797329)) (node (lf 7583703057) (lf 140754603065566) (lf 7583703057) (lf 7583703057)) (node (lf 14631420108) (lf 3293511) (lf 14631420108) (lf 14631420108)))) (node (node (node (lf 9798992004) (lf 62128917192721) (lf 3318163) (lf 9798992004)) (node (lf 118207768879251) (lf 15101321423) (lf 100066832859176) (lf 118207768879251)) (node (lf 56627600613383) (lf 140203773452495) (lf 56627600613383) (lf 56627600613383)) (node (lf 104465954168998) (lf 3547567) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 4764917767) (lf 1531274456344330260) (lf 3539303) (lf 4764917767)) (node (lf 1261025489527685140) (lf 843875) (lf 123159664394326) (lf 1261025489527685140)) (node (lf 8560118009301034123400) (lf 1007699) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 69823216705591) (lf 3457321) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 92919001391241) (lf 14564384921) (lf 3391869) (lf 92919001391241)) (node (lf 8117288054694580748428) (lf 131407277777095) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11879702695) (lf 208915397443676) (lf 11879702695) (lf 11879702695)) (node (lf 56630687948871) (lf 3522871) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 237589) (lf 123709890863261) (lf 85772107743256) (lf 237589)) (node (lf 10805780625) (lf 1941613) (lf 10805780625) (lf 10805780625)) (node (lf 417811) (lf 17249067249) (lf 417811) (lf 417811)) (node (lf 7315496973) (lf 3293515) (lf 7315496973) (lf 7315496973)))) (node (node (node (lf 4630585349) (lf 123709085573265) (lf 3490145) (lf 4630585349)) (node (lf 100615582834823) (lf 17114587351) (lf 139649252048936) (lf 100615582834823)) (node (lf 127005875314855) (lf 1974385) (lf 127005875314855) (lf 127005875314855)) (node (lf 12416639145) (lf 3277079) (lf 12416639145) (lf 12416639145))) (node (node (lf 13355786375) (lf 1540282755446358038) (lf 3375473) (lf 13355786375)) (node (lf 7969714099905612644488) (lf 7046996005) (lf 139653010145376) (lf 7969714099905612644488)) (node (lf 1433773) (lf 679987) (lf 1433773) (lf 1433773)) (node (lf 12819292335) (lf 3326251) (lf 12819292335) (lf 12819292335))) (node (node (lf 112710479093893) (lf 6376087635) (lf 3506557) (lf 112710479093893)) (node (lf 14966546575) (lf 130857454854310) (lf 14966546575) (lf 14966546575)) (node (lf 16040452263) (lf 25502253148) (lf 16040452263) (lf 16040452263)) (node (lf 1468229558850871302) (lf 3408193) (lf 1468229558850871302) (lf 1468229558850871302))) (node (node (lf 85771907383428) (lf 69825498701911) (lf 117657945423896) (lf 85771907383428)) (node (lf 123705863938201) (lf 892973) (lf 123705863938201) (lf 123705863938201)) (node (lf 20669939732) (lf 141304291786976) (lf 20669939732) (lf 20669939732)) (node (lf 5436465223) (lf 3342673) (lf 5436465223) (lf 5436465223)))) (node (node (node (lf 11074084997) (lf 132506252353681) (lf 3391845) (lf 11074084997)) (node (lf 14429642899) (lf 1585320401457348640) (lf 126456051843126) (lf 14429642899)) (node (lf 1035923583082487942) (lf 13577312605488242360368) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11585104751532957909018) (lf 3522841) (lf 11585104751532957909018) (lf 11585104751532957909018))) (node (node (lf 13356032135) (lf 119311441649815) (lf 3359091) (lf 13356032135)) (node (lf 7969822190145161560200) (lf 1603338648525766692) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7315267629) (lf 1908921) (lf 7315267629) (lf 7315267629)) (node (lf 21475344432) (lf 3473717) (lf 21475344432) (lf 21475344432))) (node (node (lf 7674638256168252850316) (lf 6510321755) (lf 3408255) (lf 7674638256168252850316)) (node (lf 1318945) (lf 1908841) (lf 1318945) (lf 1318945)) (node (lf 7583703087) (lf 1720444884831944766) (lf 7583703087) (lf 7583703087)) (node (lf 126457663250566) (lf 3547567) (lf 126457663250566) (lf 126457663250566))) (node (node (lf 30238247673863) (lf 12913288357932669026382) (lf 139648178307096) (lf 30238247673863)) (node (lf 335909) (lf 69826572574767) (lf 335909) (lf 335909)) (node (lf 1499191) (lf 3252619) (lf 1499191) (lf 1499191)) (node (lf 7449862223) (lf 3473749) (lf 7449862223) (lf 7449862223))))) (node (node (node (node (lf 1106053) (lf 13893165199) (lf 3490135) (lf 1106053)) (node (lf 10256632912558071889926) (lf 140202833862871) (lf 123155772080156) (lf 10256632912558071889926)) (node (lf 56628003282983) (lf 140203907735783) (lf 56628003282983) (lf 56628003282983)) (node (lf 105015777091735) (lf 3416479) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 2617319431) (lf 186923151409220) (lf 3408231) (lf 2617319431)) (node (lf 7896026202252887867526) (lf 9445746397716005126304) (lf 1884262) (lf 7896026202252887867526)) (node (lf 101716705222823) (lf 9445818464107210014896) (lf 101716705222823) (lf 101716705222823)) (node (lf 4228309039) (lf 3522845) (lf 4228309039) (lf 4228309039))) (node (node (lf 92919001325703) (lf 122060220711062) (lf 3187075) (lf 92919001325703)) (node (lf 10478164982626875818004) (lf 13208364209916567371814) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7449485359) (lf 1007675) (lf 7449485359) (lf 7449485359)) (node (lf 630853) (lf 3424567) (lf 630853) (lf 630853))) (node (node (lf 1946361877) (lf 761933) (lf 117657408552976) (lf 1946361877)) (node (lf 6509830161) (lf 16175145191) (lf 6509830161) (lf 6509830161)) (node (lf 132503030800529) (lf 140754603065534) (lf 132503030800529) (lf 132503030800529)) (node (lf 1679437) (lf 3342663) (lf 1679437) (lf 1679437)))) (node (node (node (lf 1089541) (lf 12396644407632502292496) (lf 3375457) (lf 1089541)) (node (lf 10268893319) (lf 17114603743) (lf 1376296) (lf 10268893319)) (node (lf 56628540137479) (lf 1080995317645164718) (lf 56628540137479) (lf 56628540137479)) (node (lf 104465954168982) (lf 3383707) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 4765048839) (lf 186923151294484) (lf 3211631) (lf 4765048839)) (node (lf 1261021641035644936) (lf 7315726435) (lf 131955757547606) (lf 1261021641035644936)) (node (lf 8560118009301034107016) (lf 1007667) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 69823216672815) (lf 3195179) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 9887797121270329483268) (lf 15101272217) (lf 3416479) (lf 9887797121270329483268)) (node (lf 14966595735) (lf 128108608413863) (lf 14966595735) (lf 14966595735)) (node (lf 16040468655) (lf 25502367852) (lf 16040468655) (lf 16040468655)) (node (lf 47834057990151) (lf 3359035) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 172037) (lf 1826911) (lf 92369177608216) (lf 172037)) (node (lf 15100813465) (lf 925805) (lf 15100813465) (lf 15100813465)) (node (lf 3691405331) (lf 17249067233) (lf 3691405331) (lf 3691405331)) (node (lf 14832771277) (lf 3342667) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 2483134469) (lf 132506252353741) (lf 3514795) (lf 2483134469)) (node (lf 118207768879239) (lf 1843297) (lf 1490998) (lf 118207768879239)) (node (lf 127004935774343) (lf 62129856946225) (lf 127004935774343) (lf 127004935774343)) (node (lf 12416639129) (lf 3375385) (lf 12416639129) (lf 12416639129))) (node (node (lf 13355835527) (lf 1540278906820018198) (lf 3408241) (lf 13355835527)) (node (lf 7969822190145161576596) (lf 7315431461) (lf 131956831289446) (lf 7969822190145161576596)) (node (lf 12483674284) (lf 1666398938913718322) (lf 12483674284) (lf 12483674284)) (node (lf 17114325175) (lf 3375413) (lf 17114325175) (lf 17114325175))) (node (node (lf 9731956871) (lf 6376087579) (lf 3539325) (lf 9731956871)) (node (lf 14966513807) (lf 1071984270166769830) (lf 14966513807) (lf 14966513807)) (node (lf 16040583343) (lf 2089087) (lf 16040583343) (lf 16040583343)) (node (lf 127008023109831) (lf 3440961) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1237015) (lf 69825364451415) (lf 123155503644696) (lf 1237015)) (node (lf 123705863938193) (lf 15906472108) (lf 123705863938193) (lf 123705863938193)) (node (lf 169328146415636) (lf 3195139) (lf 169328146415636) (lf 169328146415636)) (node (lf 7449747535) (lf 3375445) (lf 7449747535) (lf 7449747535)))) (node (node (node (lf 10000375941) (lf 712787) (lf 3424613) (lf 10000375941)) (node (lf 118209782145171) (lf 1585320401323032608) (lf 131953610063926) (lf 118209782145171)) (node (lf 1384489) (lf 13577312604388730732592) (lf 1384489) (lf 1384489)) (node (lf 12819325083) (lf 3244315) (lf 12819325083) (lf 12819325083))) (node (node (lf 22541666164743) (lf 122060287959238) (lf 3391859) (lf 22541666164743)) (node (lf 1270064576834265106) (lf 1892455) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 7315234829) (lf 1777849) (lf 7315234829) (lf 7315234829)) (node (lf 21475344416) (lf 3506485) (lf 21475344416) (lf 21475344416))) (node (node (lf 7674638256168252850312) (lf 761947) (lf 3441023) (lf 7674638256168252850312)) (node (lf 2214830105) (lf 7584161895) (lf 2214830105) (lf 2214830105)) (node (lf 7583703085) (lf 1720444884026638398) (lf 7583703085) (lf 7583703085)) (node (lf 181425459019852) (lf 3162439) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 47830433718279) (lf 123710025195735) (lf 92369446043676) (lf 47830433718279)) (node (lf 368677) (lf 62129856700463) (lf 368677) (lf 368677)) (node (lf 1396149973036711974) (lf 3260675) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 14027448519) (lf 3490133) (lf 14027448519) (lf 14027448519))))) (node (node (node (node (lf 1204357) (lf 16040845519) (lf 3539287) (lf 1204357)) (node (lf 10256777027746147745798) (lf 15101321431) (lf 131951865233436) (lf 10256777027746147745798)) (node (lf 30239321546759) (lf 132507192058063) (lf 30239321546759) (lf 30239321546759)) (node (lf 101717107859607) (lf 3449251) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 4764803079) (lf 186923151409172) (lf 3424615) (lf 4764803079)) (node (lf 1253401) (lf 9445746397715736690848) (lf 1966192) (lf 1253401)) (node (lf 8560118009301034123428) (lf 9445818464106941382832) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8523341879) (lf 3309863) (lf 8523341879) (lf 8523341879))) (node (node (lf 84122371432581) (lf 15101272279) (lf 3219847) (lf 84122371432581)) (node (lf 10478164982626875768844) (lf 13208337187768711561254) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 7449468967) (lf 8523833435) (lf 7449468967) (lf 7449468967)) (node (lf 565253) (lf 3473719) (lf 565253) (lf 565253))) (node (node (lf 204821) (lf 761885) (lf 131951059927056) (lf 204821)) (node (lf 10805813401) (lf 15638257833) (lf 10805813401) (lf 10805813401)) (node (lf 450611) (lf 140754602934462) (lf 450611) (lf 450611)) (node (lf 7315529805) (lf 3195211) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 872488965) (lf 12396716465226540220432) (lf 3408225) (lf 872488965)) (node (lf 12282175639) (lf 14967070935) (lf 117659019165736) (lf 12282175639)) (node (lf 10847144907794660253702) (lf 1144046262788145326) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 101167352037526) (lf 3244301) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10134560903) (lf 1761367) (lf 3285391) (lf 10134560903)) (node (lf 1261025489527668744) (lf 7047241765) (lf 139652339056726) (lf 1261025489527668744)) (node (lf 483375) (lf 811091) (lf 483375) (lf 483375)) (node (lf 11732696719070832541742) (lf 3244331) (lf 11732696719070832541742) (lf 11732696719070832541742))) (node (node (lf 86321394720901) (lf 123159866687640) (lf 3441021) (lf 86321394720901)) (node (lf 14966841505) (lf 131407143297191) (lf 14966841505) (lf 14966841505)) (node (lf 12819226791) (lf 25502367836) (lf 12819226791) (lf 12819226791)) (node (lf 56630687883271) (lf 3211583) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 86321931657363) (lf 53332690034775) (lf 100065759117336) (lf 86321931657363)) (node (lf 15100813457) (lf 7584194605) (lf 15100813457) (lf 15100813457)) (node (lf 3422855189) (lf 141304358904033) (lf 3422855189) (lf 3422855189)) (node (lf 15906513101) (lf 3178833) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 4630814725) (lf 123709085556881) (lf 3539297) (lf 4630814725)) (node (lf 118209782161559) (lf 53332690051105) (lf 117659958689846) (lf 118209782161559)) (node (lf 127005875298439) (lf 13577312605488510992464) (lf 127005875298439) (lf 127005875298439)) (node (lf 12416524441) (lf 3408153) (lf 12416524441) (lf 12416524441))) (node (node (lf 11208417415) (lf 1540282755446259734) (lf 3457393) (lf 11208417415)) (node (lf 7969822186296669536392) (lf 1603340847951921220) (lf 139654083887216) (lf 7969822186296669536392)) (node (lf 1417261) (lf 2105561) (lf 1417261) (lf 1417261)) (node (lf 1144019321196298414) (lf 3391797) (lf 1144019321196298414) (lf 1144019321196298414))) (node (node (lf 7674566190327676371080) (lf 122060556427418) (lf 3359103) (lf 7674566190327676371080)) (node (lf 999887088542466190) (lf 127558852591782) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1450033) (lf 1720444884832075870) (lf 1450033) (lf 1450033)) (node (lf 127008023044231) (lf 3506497) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 30238247673875) (lf 69825364418639) (lf 126454038577176) (lf 30238247673875)) (node (lf 123705863905425) (lf 1957999) (lf 123705863905425) (lf 123705863905425)) (node (lf 169328146415636) (lf 3219847) (lf 169328146415636) (lf 169328146415636)) (node (lf 6375989319) (lf 3391829) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 11074183301) (lf 745555) (lf 3457381) (lf 11074183301)) (node (lf 12282159239) (lf 9445746397716005191888) (lf 139650191573046) (lf 12282159239)) (node (lf 26940786663461) (lf 132507192107185) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564735) (lf 3277083) (lf 1564735) (lf 1564735))) (node (node (lf 22541666164741) (lf 999917878962077846) (lf 3539315) (lf 22541666164741)) (node (lf 10537361555) (lf 61029942616135) (lf 10537361555) (lf 10537361555)) (node (lf 15906250925) (lf 140753059381432) (lf 15906250925) (lf 15906250925)) (node (lf 175926021586976) (lf 3522869) (lf 175926021586976) (lf 175926021586976))) (node (node (lf 84672462880915) (lf 794717) (lf 3539327) (lf 84672462880915)) (node (lf 53328528777241) (lf 7047274537) (lf 53328528777241) (lf 53328528777241)) (node (lf 3288670225) (lf 141304358887647) (lf 3288670225) (lf 3288670225)) (node (lf 1695949) (lf 3211591) (lf 1695949) (lf 1695949))) (node (node (lf 47832447000599) (lf 140202833862875) (lf 100066027552796) (lf 47832447000599)) (node (lf 303109) (lf 69826438291535) (lf 303109) (lf 303109)) (node (lf 1396149973036711958) (lf 3293443) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 14966989007) (lf 3359063) (lf 14966989007) (lf 14966989007))))) (node (node (node (node (lf 1204359) (lf 62128917192781) (lf 3211615) (lf 1204359)) (node (lf 10268893331) (lf 140202833862863) (lf 139648446742556) (lf 10268893331)) (node (lf 56628540153895) (lf 140203907735759) (lf 56628540153895) (lf 56628540153895)) (node (lf 855785096552431766) (lf 3514795) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 2617434119) (lf 186922480205844) (lf 3457383) (lf 2617434119)) (node (lf 18143619768329) (lf 9445746396616225063072) (lf 2080894) (lf 18143619768329)) (node (lf 8560118005452542083208) (lf 1007715) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8523341871) (lf 3408169) (lf 8523341871) (lf 8523341871))) (node (node (lf 92919001325701) (lf 123709622509721) (lf 3375485) (lf 92919001325701)) (node (lf 88521223348365) (lf 13208364209916567142438) (lf 88521223348365) (lf 88521223348365)) (node (lf 7449600047) (lf 8255283293) (lf 7449600047) (lf 7449600047)) (node (lf 1630279) (lf 3506487) (lf 1630279) (lf 1630279))) (node (node (lf 1946329093) (lf 123709890977949) (lf 139647641436176) (lf 1946329093)) (node (lf 15100813469) (lf 16175145129) (lf 15100813469) (lf 15100813469)) (node (lf 483379) (lf 1153061708313116862) (lf 483379) (lf 483379)) (node (lf 7315628109) (lf 3244363) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 2483101701) (lf 132506252353743) (lf 3473761) (lf 2483101701)) (node (lf 14429659287) (lf 140202699579599) (lf 131952670539816) (lf 14429659287)) (node (lf 127005338443943) (lf 1144045712428351662) (lf 127005338443943) (lf 127005338443943)) (node (lf 104465886920854) (lf 3211543) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 11208302727) (lf 1540282755446358086) (lf 3342703) (lf 11208302727)) (node (lf 6789122479188201341064) (lf 7315677221) (lf 131956428636256) (lf 6789122479188201341064)) (node (lf 163831125229612) (lf 811059) (lf 163831125229612) (lf 163831125229612)) (node (lf 12819325111) (lf 3309867) (lf 12819325111) (lf 12819325111))) (node (node (lf 112710479126669) (lf 6376104027) (lf 3473789) (lf 112710479126669)) (node (lf 14966546583) (lf 130857454854342) (lf 14966546583) (lf 14966546583)) (node (lf 11745419407) (lf 208915397443676) (lf 11745419407) (lf 11745419407)) (node (lf 1468220762757849094) (lf 3375425) (lf 1468220762757849094) (lf 1468220762757849094))) (node (node (lf 86321931657349) (lf 53332690001999) (lf 1245208) (lf 86321931657349)) (node (lf 88521223381137) (lf 893005) (lf 88521223381137) (lf 88521223381137)) (node (lf 20669939748) (lf 17248952545) (lf 20669939748) (lf 20669939748)) (node (lf 8707854109071898083468) (lf 3244369) (lf 8707854109071898083468) (lf 8707854109071898083468)))) (node (node (node (lf 10000343173) (lf 132505178579089) (lf 3375461) (lf 10000343173)) (node (lf 12282159251) (lf 1585320401457348688) (lf 123157516910646) (lf 12282159251)) (node (lf 819750800968704134) (lf 13577312605488510992432) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 4228341787) (lf 3490073) (lf 4228341787) (lf 4228341787))) (node (node (lf 13355901063) (lf 122610110881991) (lf 3482023) (lf 13355901063)) (node (lf 7969822190145161576584) (lf 1603340847951921188) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3288703013) (lf 2105529) (lf 3288703013) (lf 3288703013)) (node (lf 175926021586976) (lf 3424565) (lf 175926021586976) (lf 175926021586976))) (node (node (lf 7674638247921714299016) (lf 1810525) (lf 3383707) (lf 7674638247921714299016)) (node (lf 999903581619536014) (lf 130857387475110) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 3288719401) (lf 1720444884832075838) (lf 3288719401) (lf 3288719401)) (node (lf 117661570228358) (lf 3522881) (lf 117661570228358) (lf 117661570228358))) (node (node (lf 47830433718291) (lf 12913153249393756520526) (lf 131951596797976) (lf 47830433718291)) (node (lf 1351717) (lf 69826572574823) (lf 1351717) (lf 1351717)) (node (lf 20669825044) (lf 3227907) (lf 20669825044) (lf 20669825044)) (node (lf 7449731143) (lf 3424597) (lf 7449731143) (lf 7449731143)))) (node (node (node (lf 13221666949) (lf 679955) (lf 3539301) (lf 13221666949)) (node (lf 14429905047) (lf 8302034753247350751392) (lf 1753174) (lf 14429905047)) (node (lf 22542605918217) (lf 141303419363505) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228341815) (lf 3391773) (lf 4228341815) (lf 4228341815))) (node (node (lf 22541666230281) (lf 122060287959190) (lf 3252619) (lf 22541666230281)) (node (lf 14698127515) (lf 57731273252903) (lf 14698127515) (lf 14698127515)) (node (lf 3288719399) (lf 1040507) (lf 3288719399) (lf 3288719399)) (node (lf 21475229728) (lf 3359031) (lf 21475229728) (lf 21475229728))) (node (node (lf 1220629) (lf 6510321693) (lf 92368640737296) (lf 1220629)) (node (lf 6509830173) (lf 62129454243881) (lf 6509830173) (lf 6509830173)) (node (lf 7583703081) (lf 141304358887615) (lf 7583703081) (lf 7583703081)) (node (lf 1794255) (lf 3227975) (lf 1794255) (lf 1794255))) (node (node (lf 47832446984211) (lf 15101321435) (lf 1277980) (lf 47832446984211)) (node (lf 11544076420) (lf 69826438291503) (lf 11544076420) (lf 11544076420)) (node (lf 1396146124410372118) (lf 3326211) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 14966972615) (lf 3408215) (lf 14966972615) (lf 14966972615))))))
set_option maxRecDepth 65536 in
private def p2349960 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12de0e4826f045d 0x8c225cc33f06b1 0xca41ac44bb8436 0x10662258418897b) (w 0x12fe0b2806502e1 0xff2147c28f0475 0x115c1df44c188ae 0x131622584488987)) (q (w 0xbdc1ab44c7881a 0xa2413f81e08993 0x133610d82248997 0x1152267c08f047d) (w 0x134e22384d188ae 0x1356043808b0011 0x131421944d7809a 0x5c226cc3150692))) (q (q (w 0xaa416044db80c6 0x11bc12584a089bb 0x1034225839e89bf 0xff422b83f2873f) (w 0x138e22583d089c3 0x102a272c44507c9 0x10e4199440b88ae 0x11041db44398716)) (q (w 0x13a626183b289cf 0xfd2275c1b30315 0x102c1fe44ed8896 0xf5420984108817) (w 0x13c627183b489df 0x8fa279c44107ed 0xca41aa44f5850a 0x13e60d2835889ef)))) (q (q (q (w 0xf3a041c38f0105 0x139c0bb438f8986 0x65423d43d387a6 0x13f60b2817289f7) (w 0xe8227fc4570861 0x10241f443a1870e 0x140609781db075e 0xec609783810761)) (q (w 0x133a281c4bd045d 0x112c1da45058522 0xfec20983ba8a0f 0x142e124849e8a13) (w 0xfe620e843707f1 0x6fa286c2b9044e 0x104c1fd450f89e2 0x144e142823c8a23))) (q (q (w 0x89a210c4570841 0xebc09745158662 0x115627f8454875f 0x13fe04980890011) (w 0x11321c7c38f0375 0x110422644e789ce 0x146627881708a2f 0xe1419f844d0699)) (q (w 0x5bc1b183b7095a 0x45c07c8165029a 0x64c19b848d092a 0x35a246c25d032a) (w 0x134c27c44ad811e 0x130c223451b867e 0xcfc0d2834d02f6 0x147e0d2817a8a3b))))) (q (q (q (q (w 0x1bc290c06d0011 0x6941c7817a8a47 0x138e2718448871f 0x4841da844b074d) (w 0x3e40af82e102de 0x149603780b8874f 0xc040ed84e50855 0x116c20185028857)) (q (w 0xf0c1e38385070e 0x140e0d2827102f6 0x8bc22d84410801 0xcac19884f90803) (w 0xf0a281c2710a06 0x5ec1e1c45b0882 0x10fc1bb452786b2 0x14ae00083ad0a53))) (q (q (w 0x76c000852907cd 0xdcc1ba80828a53 0x131c1a640838002 0x14b604b800886eb) (w 0x8ba297c16502dd 0xcbc0bd453184e2 0x14d60b2817a8a67 0x35c06a819b0369)) (q (w 0xdfe1c0837e836b 0x100a1c0c4c1088d 0x4821e3c3c70826 0xd32090c2e101f2) (w 0xe2e1fe838b088e 0x97419f821b045e 0x100e0d2853487fb 0x89229bc1a50a4d)))) (q (q (q (w 0xa6a12fc25f00d2 0x86c11744c7898e 0x5c427881ba8a73 0x14f61ba82988a77) (w 0xc820c0c18106c5 0xa6209ec325027a 0x8dc1b0453f8816 0xa441b04237867a)) (q (w 0xc8409e82f28a83 0xd840ff81d6827b 0x52409181168a87 0x936126833c8247) (w 0x8d41e3c3c702fd 0x126a11ac07d02ca 0x140c24945458a06 0xe62281c101038e))) (q (q (w 0x13cc22643998712 0xd3419482248a8f 0xe141c3844d07f6 0x21c3c3b70776) (w 0x5da1bbc37906ee 0xde612e838701f2 0xe161c283f70449 0xd340b8844d0662)) (q (w 0x138429843b7870e 0xbca270c21b044a 0x7b6191832503da 0x1292179c27107f9) (w 0x1941db432385d6 0xec61d8842e87fb 0x13f21e4c3890791 0xe241de442f80ca)))))) (q (q (q (q (q (w 0x13f6295812e8713 0xcac1c3c38702e1 0xff61fe80650a57 0xff4237454984ba) (w 0xeb4097454b84ba 0xd242a38224875b 0xf9e1f381da8a9b 0xd32271c4e306a1)) (q (w 0xfd422482230652 0x10dc21a43f58706 0xa6c18d840f086b 0x4860af8120881f) (w 0x11822a7c4e90a3d 0x13041d945518412 0x155606e82988aa7 0x14c21e3c3c70465))) (q (q (w 0xec2298c2710a7e 0xd640a383010342 0x9c424f414786aa 0x14fe19b818a86b3) (w 0x5c42abc32b0699 0xe0c1da84490ab3 0x11441dd85588707 0x15660228054876b)) (q (w 0x124c29bc1650a6d 0xf1420184928ab7 0x157609083a9086e 0x157424d8165071d) (w 0x1514255455d81b2 0x12426b80548a8b 0x38c2408463036a 0x12402d41b581be)))) (q (q (q (w 0x6f40aa816108c6 0x3641c741b5836a 0xefc22b83cf036a 0x12540b281a50806) (w 0x80c0fd81ff0a06 0x15141a9803903ae 0x2ca0dac101038e 0xe1a0dec52301ca)) (q (w 0x6f4243438780d2 0x17c06c80b2877f 0xe1c1df84e10a62 0x71c08083c700e6) (w 0x86c12e81650072 0x152c24f8335066e 0x121e1c38486892b 0x9740b281010a6e))) (q (q (w 0xe419b8335037a 0x135c19f848689af 0x23c11f81bd04d6 0x59419a83370072) (w 0x124c2a5849504ba 0x2cc02f8224890f 0x67413580cd097a 0x120403483b6892b)) (q (w 0x11641fb8495047e 0x1124226844b0882 0xfde12e82f3069a 0xefc248806906f1) (w 0xcd40e381bd07ee 0x9741c341bd866e 0x6f4195833f077e 0xcd419b808d0a7e))))) (q (q (q (q (w 0xcd61758348837b 0xe424381110379 0x59428e41bd8a96 0xc061d88300866f) (w 0x1a41fd84130769 0x1394203425f84be 0x1342ac437983b6 0xed607184608763)) (q (w 0x2426a80bd01a9 0x7fc0fd82030762 0xed40eb847f017b 0x37c06c854b0072) (w 0x86c12e825e8763 0x11fc01c80bc84bf 0xe40eb80e904be 0x6fa05ec54b093e))) (q (q (w 0xa6c208841307aa 0x97423081610412 0x5740df425f894a 0xec405e825e876b) (w 0x13aa05ec1bd06d2 0x10dc227425f811a 0x48419583a90696 0x1412090c2eb074e)) (q (w 0x6f405e83a98492 0x114419a40bd8a96 0xe40da8116837b 0x7ec1b0813d094e) (w 0x9240eb81dd03fe 0xe408b8195067a 0x2f42a582cd0596 0x71c179850a836b)))) (q (q (q (w 0xc5a1dfc4a70763 0x62a1eac35508aa 0xd841df43f7811a 0xcf412481d703fe) (w 0xb3416580390326 0x13e21dfc0bd0a96 0x104613883fb867e 0x15742ad826b0959)) (q (w 0xcdc2444449867e 0x7b4179848d0892 0x71c08083b1067a 0xe40a6825d029e) (w 0x6d40988149021e 0xb342a580bd077e 0x48425a414f8596 0xd8c0a7849103da))) (q (q (w 0x4c40a4814d021e 0x40405e83bf036a 0x12d205ec2cd0596 0x59409883a703da) (w 0x48c24e81170922 0x92c19e8193032a 0x150a087c1010962 0x65408b4121846e)) (q (w 0xd8c0a681210326 0xd82087c039021e 0x12a208bc2cd0516 0x45c2398497046a) (w 0x71c080836104d6 0xb342a082cd017a 0xe409082cd0302 0x43c25382cd0596))))))) (q (q (q (q (q (q (w 0x43e16582cd017a 0x43c253836b0941 0x36c0df410f817a 0x4861328386822f) (w 0xeda091c19307ed 0xcbc15b414984ca 0xef420d8173029f 0x114c22683d90882)) (q (w 0x6d617b83548303 0x116a0f6c2650449 0x145c20d42358882 0xb2e13d823a846f) (w 0x1182197c09b0011 0xa2c1b24337807e 0xdc01c818c86c7 0xe1e100830c8073))) (q (q (w 0xbfe17e82ff0a01 0x2da196c32d0589 0x151c1a743a7805e 0x8a60e182ef0452) (w 0xad21d8c4410835 0x8d421243bd87f2 0xefe21b8426846b 0xa921fbc20f0549)) (q (w 0x9a415343f9850a 0x9ec13382a08837 0x1126175834a884f 0x2ca20ec4370839) (w 0xcf221bc0b7002e 0x62a239c36f05c6 0x8ca240c19d00e6 0xdfc000432d865a)))) (q (q (q (w 0x121e08a818c86ff 0xb0a246c1510311 0xa0c11f44918552 0x4040ce8186892b) (w 0x57c0ae8464895b 0xf5e1ec83d682bb 0x1092232c33f0699 0x1a40f644258882)) (q (w 0x52603481488883 0x2114c2630451 0xdcc000437d86fa 0x61bd800086e7) (w 0x662097c3ab025d 0xf940ed41998796 0xeae1f481da86f7 0xcca0edc3eb03b5))) (q (q (w 0x10f419943cb8876 0x66622b81988667 0xe5a1e5c44b0795 0xf641d143978826) (w 0xf6622183da8747 0x4ba1b9c44506e5 0x11141bd412f888a 0xf6e21f83de86f7)) (q (w 0xf82000c42d0001 0x10241be43df8812 0xeae20483aa86fb 0xf860b4816709f9) (w 0xe241d8814f02dd 0xbac1a58453089a 0xb520a7c0f905c2 0x107415b43e58222))))) (q (q (q (q (w 0x53c0b783270772 0xb8617580f905c2 0xb821f4c50f02dd 0x14a20a7c14f0656) (w 0x5c2170c21f043a 0xfae28384ed0a2a 0x13f21dbc52b076d 0xdda081c1030212)) (q (w 0xf340d6410980ea 0x26402e412f825e 0x2660b5817c80bb 0xb020b5c1070589) (w 0x5fa0d6c2a905ee 0x1e40844105820a 0xf3619f84488213 0xcba204c3430699))) (q (q (w 0x50c1ab40a18142 0x70c17041438282 0x10e2170c2250456 0xd42157c347055e) (w 0xfbc10641398272 0x7960f28500865f 0x8f211bc2370569 0xc0c1b04413838e)) (q (w 0x10ee19f853c885b 0xa62214c3c90851 0x98414c443d89de 0xf3c261817c887f) (w 0xbb427181be8887 0xd840a9830a85db 0xcfc1aa430b86ca 0xc1e183813c888b)))) (q (q (q (w 0xb02225c02b039d 0xb420f9c1f303e2 0x115e1a982cf021e 0xb26164820103b1) (w 0xf5617b833f07a9 0x13d225ec2570541 0x2d226ac247011e 0xd42017c18d005e)) (q (w 0x8c211bc2eb046e 0x902205c2990816 0x82418d44d7812a 0x584104840e8637) (w 0x8fc0ff81d88413 0x22c05b440f8482 0x138e02080e909c3 0x2e2272c2f706b5))) (q (q (w 0x102a016c0b3005a 0xd42205c53d0652 0x2f416844c7898e 0x54c24644ef859e) (w 0x6d422a8314891b 0x8d41ab445585ee 0x13e61de8226846b 0x13f615482db056d)) (q (w 0x32606580cf0191 0x892065c139037d 0x8ca067c24f04a2 0x11c292413980fa) (w 0x140e284817084a3 0xd9a282c20f03c1 0x1a40b84367850e 0x8fc0ff82408a1f)))))) (q (q (q (q (q (w 0x10e41d981708a2b 0x13d612284f48a2f 0x148e0748049015d 0xd5a292c4430375) (w 0xdc11f452b834a 0x3c415045318476 0x14fe07382a08a6f 0x15060b281a502f9)) (q (w 0x2a22a1c1650795 0x140c113454581b6 0x3dc283816e8a07 0x156e22883508ab3) (w 0xba2aec0df0375 0x4440c6402f8122 0x157e07580b28123 0xc1a018c03109ad))) (q (q (w 0xc1e1b681dd041e 0x149a26bc06f0011 0xcfc1c7851d052a 0x52c1864295834a) (w 0x79c12781da8297 0x6a40d585008ac3 0x184035837e8353 0xfd612e83f48357)) (q (w 0x5c2060c19b0181 0x30406a419b87c2 0x254123823c8183 0xf860f881d081ab) (w 0x15e02d80c700ad 0xd5202dc4f70461 0x1332063c33f04e2 0x8040eb44cd84ba)))) (q (q (q (w 0xc0c22b44f785a2 0x1596125833c8ac7 0x158a0fec1fd054d 0x114c1a6456385c6) (w 0xb6c0d64567867e 0x15a6003840e835b 0x11ba176c15b05d9 0xa1c1b04337866e)) (q (w 0x151c0f6456b8612 0x7b61958331069a 0x1c2299c5330585 0x14a2003c0070006) (w 0x101c13c40718392 0x21c004427986f6 0xa560b2829486f7 0xa8a0fec1fd0541))) (q (q (w 0x6e2203c21304d2 0x110e0d281650886 0x5f40bd80270109 0xd141398354810b) (w 0xd161f181d082f7 0x9ce13982750a01 0xf8e22983d70371 0x85610a821103c1)) (q (w 0x4361be83a50219 0x10fa1d2c0650a75 0x26c11f443f81be 0x15b607c81728a53) (w 0x6609480190249 0x44e08981d505a9 0x4a6137826d07cd 0x15be0b2807d02f9))))) (q (q (q (q (w 0x15c61f383db03a1 0x13222b9c1070a69 0x104c16344c9867e 0xd161bf8344858f) (w 0xcc60bf83310271 0xc8201ac035074d 0x9140eb43218432 0x104e27881b8874f)) (q (w 0x40e0b381690205 0xcb60e680810659 0x8f21b1c1b306c5 0x184041423d811e) (w 0x116426283cc8107 0x13c60d284c9079b 0x11222bac21b0445 0x15de19f8423098a))) (q (q (w 0x5ba21ec43d037d 0xf8c224457981f2 0xce01981d887c7 0x15ee03b807b06fd) (w 0x15522bec33f0369 0x8c198455584c2 0xeba011c07d004a 0xb0a0d0c1a70342)) (q (w 0xbdc0da8331864e 0x15fe0408376836b 0x4760dc811d0a69 0xe42196c10b0659) (w 0xdda042c0850002 0x1ec055439180d6 0x734119403b8076 0x2b22c0c57b06fe)))) (q (q (q (w 0x3ec0bb458381b6 0x161e03984ea8b0b 0x6d60da84ad09c9 0x7de0f881f70629) (w 0xf9a041c06b0105 0x26218ac26304b6 0x7d42b8409980fe 0x12b61bd80b287cf)) (q (w 0x9e20d1c1a3075d 0x41c1f341a98352 0xade15482b6875f 0x82236c06508d9) (w 0xcac0b74021809a 0x1a423f404d869a 0x394075848289cb 0x162e02480b88b13))) (q (q (w 0x93c12e826304f1 0x6c40d781328b1b 0x6be10083608267 0x11ba0d8c0fb02dd) (w 0x50c0dc458f80ca 0xbe617c83168287 0x4922c8c1f70689 0x157a07fc01901fe)) (q (w 0x4cc0c5455f811a 0xb9427b82d48b27 0x3c412580b289ef 0x165e1b7833c8b2b) (w 0xb41bd459985ce 0x76c196837e8b37 0xac1a2437f896e 0x99c13481e0868b)))))))) (q (q (q (q (q (q (q (w 0xef61de82228b3b 0xef428883270379 0x2aa0dec2eb0446 0x11441a440238046) (w 0x88c1de8511064e 0x16621a4c2ef0386 0x5b415c43bd8496 0x13b420c83cb044e)) (q (w 0x9d42c0856082db 0x3f415784bb02d2 0x143427c83ff07e6 0xcfc10d816d044e) (w 0xd2a0b6c0650552 0xe2426281770566 0x15c2157c40507fe 0x12ec1198275004a))) (q (q (w 0x86c1ca83ff0156 0x50e0d38142804b 0x110413285110ab5 0x12ec0fb858c834f) (w 0xee426084350466 0x164215cc1710766 0xaa4015806100d6 0x10d40bf81710466)) (q (w 0xf241c484c10872 0x11242298447089e 0xf2e0b282eb0436 0x8cc25d81f70351) (w 0x10cc0d4c17d0362 0x10641e483890982 0xad4131841f082e 0x594175821b046e)))) (q (q (q (w 0xad61e58341064e 0xe2426084350351 0x114c223844f0792 0x9e20d4c1650436) (w 0x10d411984bb03ee 0xecc1dc81f78982 0x6a41a8822102e2 0xf2c1a082b50386)) (q (w 0x6a60b282eb0436 0x86c22381f7089d 0xd2c19582b883ef 0x98c032821b03ee) (w 0xc5a110c3fd04b6 0x15ec0ac81db05f6 0x10d407e80fb0336 0x114c22781810712))) (q (q (w 0x17c2af41db80f6 0x92c2cd8594856b 0x2402184e08573 0xae612882b900da) (w 0xa4c0a48589090a 0x157c24942fb8496 0x2cc03983cb0496 0x69c12582930b12)) (q (w 0xbe20d3c21b05d6 0x72c11742f982b2 0xbe40cd82730a02 0x129c0cdc17102ce) (w 0x6042c2825b01fa 0x69c02f83b70452 0x113c1c484c1086a 0xbac2248453088e))))) (q (q (q (q (w 0x129a0d3c21b05f6 0x69e0d381cb867e 0x8a41f5816d0049 0x9612d821b067e) (w 0x4320b6c36f0949 0x9ce28f84f10102 0x66c23c81db03ed 0x89c2c2825b038a)) (q (w 0x10d42c7854d0452 0x113c1c484c109e6 0x11242298447089a 0x72c0fbc2eb0436) (w 0xdac14981a702da 0x13a42b7416d86de 0x126c0e5c1a5097e 0xf2a113c4b508ee))) (q (q (w 0x1ac236816504e6 0x114c1e4811b00c2 0x1124227843505f2 0x66a139c2eb067e) (w 0x6042c2825b01fa 0x10d413983b70452 0x111c22783890982 0x86c19f844908a6)) (q (w 0x1f40d4427385d6 0x89c139849d08f2 0xa4c0b68191032a 0xae20b6c36f06d6) (w 0xc4c1a5422781e2 0xbe608884f68573 0x3c1f583950155 0xacc1a8400f802a)))) (q (q (q (w 0x141c26283f502de 0x83200ac16504ba 0xa5c1f8820d81c6 0x12dc13681ab0532) (w 0x18410d837f065a 0x7d41a241ab80d6 0x86c11984bb02fe 0x14e41f0829685f7)) (q (w 0xe0425d43278252 0x1564095432d88ca 0x110c0be81550782 0x240b281a5008e) (w 0xcb2095c4970962 0xbea196c25d04e2 0x108c1db81ab00c2 0x5941e083ff081a))) (q (q (w 0x12741a480150016 0x97410d832d0012 0x23404580870256 0x65418882e706d2) (w 0x6a4257400b80e6 0x59417d4087892e 0xddc0e684930257 0x12ec112812900c2)) (q (w 0xf2426084f30466 0x7142298447089a 0x129417581bd06a2 0x1cc10d825d0692) (w 0xd4c0468087037b 0x5b4039800b06e2 0x113404183848017 0x86c17984650052)))))) (q (q (q (q (q (w 0x119428d802984ba 0x2942538271065a 0x20e0b684a104ba 0x1182043c0e30411) (w 0x89402f80870a46 0xbac1a8844d09e6 0x9740ca821b094a 0x20c1b484a10413)) (q (w 0x1282005c16d0016 0x8d4248408382da 0x7d42c6416d85fe 0xa6014832c846b) (w 0x2e005854b0105 0xd42041c5090a1d 0xbee132850f09ce 0x594041c0830881))) (q (q (w 0xcb614584bc85ff 0xd1623284d30821 0xdcc1bb83dd064d 0x108c0d5812b0102) (w 0xd241e083ff081a 0x1ac030821b002a 0x66a00ac25d076e 0xabc1c4843501f6)) (q (w 0x94229844f0302 0x19410d82eb0892 0xff412d8263067e 0x11240ed8181001e) (w 0x98c19f806505d6 0xbe2007c3fd04b6 0x5a41bb40fb813a 0x7240e68517062a)))) (q (q (q (w 0xabc25182330552 0x27401282f9038a 0x19410d822d00e6 0x5b2012c3fd067e) (w 0x4d4154851702ce 0x4040ce81330946 0x940c6818b0122 0xcfc11483fd04b6)) (q (w 0x166426f80650436 0x9625382930322 0x124a095c1950779 0x4ac23781338396) (w 0x33c13c4167804a 0x144409c84bb03ea 0xecc1dd81c30982 0x59403e84bf0a06))) (q (q (w 0x59c23c849d00ca 0x4ac149821b004a 0x33e095846e804b 0x4e425d82350449) (w 0xecc1dd84c10a22 0x124c03e84bf02cf 0x1941b183530436 0x9601280cf0016)) (q (w 0x11dc23c833f03ed 0x940c88293034e 0x64412f846e819f 0x6540d340cf819e) (w 0x11dc139847882db 0x1cc0d4416d82da 0x124c252847f0b2a 0x654034805f0526))))) (q (q (q (q (w 0xedc2c4832c8303 0xa4c10d849305fe 0xd4c005824b0302 0x94067816d08de) (w 0x8842c384a68017 0xa4c2528323001e 0x3e0058191004a 0x124a067c28b0a7d)) (q (w 0x9cc175822100fa 0x5b60528293094a 0x59e03e821b02cd 0x2c012800f02d9) (w 0x3e0d981228017 0x11bc014825f094d 0x2c0c881790942 0xa62a484a0804b))) (q (q (w 0x822012c00b004a 0x11bc00a8311037a 0x12fa00ac4a10926 0x152424b81cb02ce) (w 0x94005801500ca 0x560e680708017 0x9608581cd078d 0x68a038c1610635)) (q (w 0x84c0f0410b833e 0x5b60c8809082cf 0x920bcc24b0549 0x7ec15140258102) (w 0xe240bb418183fe 0xfac15881768337 0x67e20283ff0712 0xa9a0d1c2dd056d)))) (q (q (q (w 0x143a0d3c24b01e2 0x104c0b841a982ca 0x7b20d5c165034a 0x3bc05c41b384ca) (w 0x72e16d800a837b 0x15920edc2d90015 0x5416241ed832a 0x11602280b083ef)) (q (w 0x132a058c2110545 0x8ba0ffc2a10426 0x3c40034209857a 0x88624080a88423) (w 0x152114c0fb02d9 0x204082405380a6 0x416209857880ab 0xd9211ac1650af1))) (q (q (w 0xb7c251425f84fa 0x56c0854273894a 0x2ba0adc1bf0376 0x83414b42a78082) (w 0xeac0ad420d8532 0x1fe03f857e855f 0x129a04ec09d031d 0x45404e42b7834a)) (q (w 0x43407e816e813b 0x14d404c817d0102 0x2060b283c90712 0xa0c19e818306c9) (w 0x14c41644099848a 0xdac19e83610476 0xd6a07ec2450506 0x61c11f819d04d6))))))) (q (q (q (q (q (q (w 0xaf6130853c830f 0xddc18a42c581ba 0x114c15c83568593 0x6ac1d9838909a2) (w 0x6ae19f816502e2 0x75a025c1e90095 0x63418282390072 0xd3a0f4c2d105aa)) (q (w 0x1a4132817109ce 0xbe629881d88573 0xf8a18dc1fb03c1 0x11ca193c1a5067e) (w 0x84401a432d8496 0x6340a68119005e 0x64c125812b0316 0xd61b58362805f))) (q (q (w 0x166208cc0e10769 0xde413b414d848a 0x18403580848423 0x1841c8408582ca) (w 0xb0c22582c084ef 0xd262a981388583 0x6fa0f5c1eb0541 0x75a1a7c16101c2)) (q (w 0x23c28941818302 0x5942924361848e 0xb3c0a8830c86e7 0xdac067415185aa) (w 0xdde13d8530819f 0x12fa1bcc36d0859 0x1321a4c21b0692 0x155c2bc404d898a)))) (q (q (q (w 0xed21bfc507098a 0x141c026438181c6 0xb3c102823a809b 0x9ee13d823e840b) (w 0xa76107836f0539 0x59406d80630a75 0x26604c8494870b 0x10ea1c8c0890481)) (q (w 0xc1c0ec43b584e2 0xce411d842d0a62 0x6b62bb81ac860f 0xce61e484250a65) (w 0xa5e12e8375052d 0xd5c22e833908b5 0x3fe09880fe8673 0x133a098c09f0485))) (q (q (w 0x10402942438492 0x14e0ea82408083 0x137204dc09b0319 0xaf20c6c57705b6) (w 0x54c18641d5867e 0x73c1ec83ec82a7 0xac0f881610416 0xb0c0c6845507aa)) (q (w 0xaa417b82db0aee 0xeaa015c2eb067e 0xd3413a81a103ce 0x5ec22283570696) (w 0xecc1c484d108a6 0x27c11f417b867e 0x48403481b2831b 0x12ac10d808280d3))))) (q (q (q (q (w 0x5040f241b3890a 0x10240df81bb06a2 0x22c15340cb8196 0x12e09d804a8117) (w 0x81209dc28d0485 0xdac183414183a6 0x73e1048444837f 0xcd20f2c28b06f1)) (q (w 0x99c29b4205867e 0x64c196802e8413 0x98c12d83ae805f 0x1540bf81390462) (w 0x13b426184c1044a 0x1f410d83950726 0xb8202ac06502ca 0xeec1ed8511062a))) (q (q (w 0x47c0fa842f03a2 0x5fc09c8231020e 0x59410d84c30982 0x154055803d0076) (w 0x15b201dc06500fa 0x594032803b0766 0x4e41f382308077 0xafc005403d80fa)) (q (w 0x47e1b5836480ab 0xd8c249803b0915 0xfe201dc4a706da 0x26209cc28503d6) (w 0x8ea04cc36b048a 0x3d42c541d185f2 0x8c604780b68417 0x90e16882f50a55)))) (q (q (q (w 0x4e609c831b07f1 0x2fe05f826704a9 0x4761e483d70239 0x13ba0f4c11103d1) (w 0x3a404542558606 0x99e073841a8117 0x15d2146c2010279 0x1bc02242a784ba)) (q (w 0x984065829a808b 0x80c019406f81be 0x32e14383f68067 0x4761c4811d0a5d) (w 0xed2029c0530011 0x9fc05f420384ba 0xa1e03f8232817f 0x5da0cdc0f90335))) (q (q (w 0x90214dc34b09ce 0xcfc14d42bd830a 0xd2a14dc4a700ca 0x8041d342bf8656) (w 0x75e00181d68587 0xcf2170c4e70695 0x3ec0a9823906be 0xf9416880910402)) (q (w 0x4440c882e50312 0x74c14740918926 0x4460a7848a81f7 0x2460a780910915) (w 0x12920a9c2bf02e1 0x28402940918122 0xe4405e809a80a7 0x254124823e8137)))))) (q (q (q (q (q (w 0x28406681228143 0x25404d8053086e 0xf4c08c40538492 0x83c09e409b80ca) (w 0xb3c050c3a703ba 0x244239836f05c6 0x4660a4847e819b 0x101c13480510191)) (q (w 0x14605f80e703c2 0x11c2064c33f0231 0x130426880ab00b6 0xcdc22984470732) (w 0xba418e80570696 0x9a40f7826b01a6 0x7c00b8213080e 0x1440f0805f0036))) (q (q (w 0xc1406480bf01ce 0x11cc12280cd05ea 0xcfc0018073065a 0x28200bc09106de) (w 0xe2a00dc36f0586 0x71c0c0823304ae 0x39c24f821b05aa 0x61419f800300e6)) (q (w 0x244171836f002e 0x5e24980c9013e 0xb54182809f03ad 0x244171818505a2) (w 0x914114848a803f 0x24400b801f08e6 0x95c29f847c803f 0x91414283b70292)))) (q (q (q (w 0x122409580a308da 0xdbc00b833f003e 0xe00180050122 0xc002c563094d) (w 0xdc00d40038122 0xc04e8008802f 0x14b200dc0970306 0x11cc00b82d5022a)) (q (w 0xb8c00184930036 0x1172001c4a10122 0x62c0ce83570336 0x33417a8065067e) (w 0xc2b184a7090e 0x11cc26f80910942 0x5b424584a10122 0xec04840178006))) (q (q (w 0x118417a83208037 0x26c17482f102f6 0xd4c07c829b02ee 0x194245849f0036) (w 0x24417184a106de 0xc27a80170322 0xc017846f0942 0xe24980910942)) (q (w 0x124c0c881e90679 0x116200bc09105c6 0x93200dc0c7009a 0x24417180030526) (w 0x6e07c801a803f 0x97424584a70a16 0x158c00b833d003e 0xb8c00184ef05ea))))) (q (q (q (q (w 0x6c238401f8122 0x152423c819308d6 0x124c00f819304ba 0x13bc17a8563002e) (w 0x5e04882e30006 0xc19e82490a95 0x6e00b809105c6 0x124c00180bd0579)) (q (w 0x1194269835a803f 0x9ac0ce825d094e 0x7c04f823f031e 0x158c249801b0676) (w 0xb8c00184ef05ea 0xb4a00bc0170122 0xa00dc30503a6 0x127c249819300a6))) (q (q (w 0x51a00fc0030a96 0x4d41bf81f108b2 0x97417982970916 0x64c046816d0b26) (w 0x124c18882bb08de 0xcfc048801f04e2 0x129c00185490006 0xe048801706d2)) (q (w 0x13041cb80230079 0xeec131825b0986 0x19425f83fd0766 0x5c200bc21b00fa) (w 0x158c252401f82ca 0xb412884ac8047 0x6e409f8080805b 0x4042688242805f)))) (q (q (q (w 0xcfc232851d088e 0xee17f8002806f 0x11c425581950659 0xcb41138484807b) (w 0x202028c1950496 0xccc1e884590286 0xcfc10d81650a86 0xb842974053834a)) (q (w 0xcfc02982ad0556 0x2c0f284a700a7 0xaec01d805108ee 0xf410d80030236) (w 0xf6029800a8077 0x129c001811b0576 0xec25484af0ac6 0xdac01b84a68077))) (q (q (w 0xc0b282e5067a 0x15ac2ce80ce80a3 0x129a029c36b09be 0xaec029803d807a) (w 0x118a029c0030236 0x6ac0b0805f0416 0xdac25381a5064e 0x11c40ca81ed0496)) (q (w 0xf202bc00305ca 0x14c23481ed06d6 0xaec17582fb00ae 0xec25082e50236) (w 0x6aa01dc00302ca 0x394016403d834a 0x4841db805f08fe 0xc12e8165032a))))))))) (q (q (q (q (q (q (q (w 0xbac1a8402d8076 0xac4111405384ba 0xe24279816f0016 0x8c0298453089a) (w 0x9740b28345094e 0xec011c21b0006 0x212016c02d0a16 0x15042018173004e)) (q (w 0x5940d283c90712 0xb40118470804f 0xf0c2a040238076 0x904135807306b6) (w 0x1172016c1a50476 0x3641f44027804e 0x55407b801d0172 0x240238019024e))) (q (q (w 0x8ec11f810f0112 0x594253845706ba 0x9240ca833d0006 0x3fa00ec2e50226) (w 0xee1c3814b059a 0x14ac18981f90855 0x11741a581b90286 0x130c1e484c5079e)) (q (w 0x40420185270782 0x98c12d803b05a2 0x5441b88051067e 0xb9419e81650576) (w 0xee00181a506a6 0x9ac12884ff047d 0xe3c293848301b2 0xb440808121067e)))) (q (q (q (w 0xb940ca816509de 0xc00e81a50492 0x9ac013835a80a3 0x3dc0048089047e) (w 0xb416681250032 0xdbc02882f5063e 0x50400e81a50076 0x654124833d0226)) (q (w 0x8b4172800308de 0xadc00140198046 0x92c0f58178803b 0x9e18483668047) (w 0xa2c075802303c1 0x6741b5825f004e 0x76237801d0942 0x7e421581570209))) (q (q (w 0xfec1ab824f03ce 0x114c22e84650696 0x5740db4027823a 0x9a016c0d901ea) (w 0x662013c165067e 0x7e4180842b04a6 0xc240fd82d68077 0x82413d81b280a3)) (q (w 0x5e4011805103c2 0x5f408080730516 0x130c1e8802d0a6a 0x59411a83b30a0e) (w 0x9c253856306d6 0x92c15d8003003a 0x69a00ec46f0942 0x95c27d80f103fe))))) (q (q (q (q (w 0x158c253803704ca 0x123c171832d06de 0x92c0018165003a 0x44400c846f0942) (w 0x3a4020401d8032 0xb60d280268047 0xc0d28255094d 0x1292020c2e3003a)) (q (w 0x4442478051829e 0x15e18880538032 0x9c22e83d7005d 0xaec0028411052a) (w 0x15c24f801d0006 0x172002c0530082 0x16400480d100da 0x85c027823f0046))) (q (q (w 0x4ec04781e1008a 0x117c23d801b0492 0xa54013810108d6 0xb8c18880050576) (w 0x6ec07180d90aba 0x10400e81b902aa 0x8e001801900a6 0xea017c56300a5)) (q (w 0xd5c0d881e3028a 0x134428381e10972 0xf3c1e8801b0276 0x9c011810108d6) (w 0xbc253833f052a 0xc00c82bb02ca 0xb8c1888005003a 0xa92002c0530082)))) (q (q (q (w 0x660798427042a 0x160a00dc1f90421 0x136c1dd839700c6 0x76002800302ca) (w 0x65c01f810d0a69 0xe6c05d804b025a 0x42406180c5071a 0x130c0318079014e)) (q (w 0x136c1dd83a10766 0x4415c854502ca 0x8ac194821d043e 0x18c15d82650106) (w 0x136c1dd8511072e 0x74002800302ca 0x762a480048023 0xdcc12b80d90541))) (q (q (w 0x1cc0b281a5006e 0xb8c1b78285047e 0x1292011c2450006 0x8c0d280650356) (w 0xe92011c0050006 0xd94150819d01b2 0xdac14180fb0b3a 0xc0b28023094e)) (q (w 0x128423f8245000a 0x4624f8011003a 0x1400182bb002d 0x1540bf40038022) (w 0xd241d984c3002e 0x1603e8165097e 0xa2c24f8245037d 0x11bc0c88493000a)))))) (q (q (q (q (q (w 0x124a008c36b03da 0x137c24f8005006a 0xa4c008814d0b32 0x2640e5849e8023) (w 0x4425280030946 0x914002849e803b 0x7b4237801d0926 0x6bc185402386d6)) (q (w 0x1424f82830476 0x11bc00e84930046 0x441b581ed0006 0x3f4005849e8023) (w 0x7600882d90322 0x47a008c1db0021 0x3841d240238506 0xe1423f801908c2))) (q (q (w 0x594141824506d6 0x6426a846e8033 0x8c0ce801d0926 0x15f2008c011093e) (w 0x128c2538019879a 0x129413580110006 0x14142849e803b 0x11bc2cc81910926)) (q (w 0xfaa011c01d0256 0x73c00a8459038a 0x67c12d8169045e 0x1941fe82a90a2e) (w 0xa2413f81e103c6 0x127c10d800b067e 0x129c2378023048a 0x9ac00e812b0946)))) (q (q (q (w 0x141200ac0110006 0x39c05f82a3080e 0x1a41fe847f04ae 0xa4c26f801506de) (w 0xc0e584a2803b 0x127c00e8023894a 0x1664011401d848a 0x142494023803a)) (q (w 0x682002c0230322 0x13f418b83df026e 0xec421a82c10992 0x113422781f309a2) (w 0xaa410284d9088e 0xb6c17582f70aee 0xf6c18a4023867e 0x98c01581f50582))) (q (q (w 0x6b417b82db0046 0xa4c1b784a50aee 0x9e00184a30552 0x98c00c81f50421) (w 0x129401181ad04b6 0x129c00184a30526 0xa3200cc0050022 0x8ec0e881dd041e)) (q (w 0x127c013801905ce 0x129c00a8003000a 0x6b2002c01d0022 0x128c24f823b038e) (w 0x129416d800b0006 0x54002846f0256 0x4425380030946 0xb6c11b4005803a))))) (q (q (q (q (w 0xa0414e400b8552 0xd0412c853c8023 0x6610384c6802b 0x1e403a800d06f9) (w 0x56c05480ad018a 0x36c1eb83990746 0x5640cb812e801b 0xbb400681170376)) (q (w 0x36c1d180c307ae 0xd5c00d84b8801b 0xa4411e401b867e 0x141c2628152803b) (w 0xae0838294804f 0xf1419c83bf0661 0xbe0d2840305ee 0x30a01bc2610705))) (q (q (w 0x76201dc299073e 0x77c12282cb06ee 0xacc026403f8006 0x131412e835107ea) (w 0x11614480b08083 0x122a025c42902d5 0x2242b440438086 0x442026c2490006)) (q (w 0x134400d4005800a 0x11607680448037 0xcf4027c1950915 0x156173848a80a7) (w 0x122a02bc1910915 0x124245405982c6 0x11e023848a8093 0x13c02a824b0b2d)))) (q (q (q (w 0x17612e835080b7 0x42034c51902b5 0xc42904011848a 0x10dc04a80b70166) (w 0x90401c81d88063 0x145400180950326 0x1541b480528073 0x9ac08082c680a7)) (q (w 0x108426881b5030e 0x12c2b9406d85ee 0x5a408181f68097 0xbc412d83470a2e) (w 0x107428881a3044a 0xecc1dc83bb0842 0x14340bb81c3038a 0x86c15482dd01f2))) (q (q (w 0xb7c083802e80e7 0x10c0238008805f 0x11e07282308087 0xc612481930061) (w 0x99a03ac0030945 0xdbc01f81e10426 0x1e612280118022 0xeca040c25d0941)) (q (w 0x95c008401b8036 0x460408051048a 0x14612282850319 0x126c0d2801b097d) (w 0x13c4249401b88ee 0x14403c822d0036 0x1264032803c8037 0x14400d84750966))))))) (q (q (q (q (q (q (w 0x85200dc0790006 0xf441a78467007e 0xa7c24e84bf0a0e 0x39c25a847900a2) (w 0x1e412280cf050a 0x24c26b401b8036 0x13402180b70172 0x4400d80f1009e)) (q (w 0x96c1318081048a 0x11fa008c25d04ae 0xc3a008c01104ca 0xcc098401b891a) (w 0x1b4218403d81ae 0xf201fc2f70632 0x25413d80eb0182 0x35401982470a52))) (q (q (w 0x11bc00883fc8067 0x128c1168022807b 0x8e25384a50006 0x6f2028c09509d5) (w 0x6a400f847f00be 0x1b4028849280db 0xe2421a807108c2 0x14229844f0942)) (q (w 0xb6c011832306a2 0x13c02184a3094a 0x13412480030022 0x4e41b04023807a) (w 0x69408e856680a3 0x146075805080db 0xa1407580310065 0x22018c0950006)))) (q (q (q (w 0x2607484e3086e 0xc425040338aa2 0x2540c9803f0066 0x924253802f0926) (w 0xc2518273009a 0x8c1d484a502be 0x1c05a4023807a 0x10c0478047081e)) (q (w 0x1341248003009e 0x124c015802c800f 0xae0038311094e 0xf5c1c0800908c1) (w 0x134124846508a6 0xac2538193011e 0xdbc0284007800e 0x1c250813b0492))) (q (q (w 0x71c0ce804a800f 0xb74148801d06ca 0x1c02983690552 0x1e24980750492) (w 0x1c12480950071 0x1e0088023007a 0x72426082790975 0x2625f83490766)) (q (w 0x42a008c40106a9 0x1fc28383730362 0xabc09483ab07a2 0x9bc136816501be) (w 0xeac0338068803b 0x9bc1368165003a 0x56403f83ac803b 0x14f421e840b0686))))) (q (q (q (q (w 0x754253402385da 0xd64253402b88fe 0x11fc06f80070056 0x6400e402b8942) (w 0x37c25282610646 0x103403380368033 0x127c00c843f0046 0x1c06f84a504c2)) (q (w 0x114c037401988fe 0xdc00683d1081a 0x9841a9826d04de 0x2006c063094a) (w 0xe740ba80c50026 0x1ec05d83890746 0x1054195834300ee 0x54162840b0076))) (q (q (w 0x18c06e800d0aaa 0x984003849f08de 0x11fc00c8493001e 0x127a000c4a10056) (w 0x14000400d800e 0x841bd4001894a 0x17c07b80af0116 0x12407784cd09fa)) (q (w 0x70423084f30762 0x13c0058087089a 0xb6c237825d00ba 0x1284000807505d6) (w 0x53c0038029093e 0x2603e80088003 0x129a000c0010949 0x14000400b806a)))) (q (q (q (w 0x96c13180088003 0x4252400587fa 0x41c2a7801e8003 0x15c126400982ca) (w 0x56099800c8027 0x124c2a48005002d 0x6ea002c015001a 0x561e883950442)) (q (w 0xfac01382b302ed 0x15c03280150a0e 0x1540094015800a 0x11400d83248027) (w 0x4c230821900b2 0x1c1a983fd04ae 0x15402b80a50006 0x5407080050002))) (q (q (w 0x540058012802b 0x40528007000a 0x141b78028800b 0x72400840058002) (w 0x1ca005c27505fa 0x3403a800500ca 0x7f40b3400588de 0x9f4125836f034e)) (q (w 0x3c4125836f0542 0x3607880cb0b3a 0x461f781290419 0xbbc153854700b9) (w 0x9dc19740138386 0x73414b83b701c6 0xbcc138800b0406 0x97410d8311067e)))))) (q (q (q (w 0x127c00084a10026 0x5603a84a7000e 0x3c0e682870925 0x1ac25b801104ee) (w 0x1041db83ff081a 0x4c12e821b0622 0x400a84a30942 0x1c24f8003000a)) (q (w 0x18403582c88007 0x594004806d004a 0xc000800500b6 0x127c19f821b0016) (w 0xad40394009800e 0x129c00484930326 0x4002805b0496 0x1d4003849f0006))) (w 0x92c1b7800c8013 0x16c27280728017 0x2c03a8007093e 0x400280030012)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2349960 : (runProg 5 (evenMask 217) (s2349960,get4 s2349960 0) p2349960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h32 h36 h44 h58 h59 h64 h79 h100 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u26 := (R (R (R Z4038 u36 36) u90 90) u100 100)
  have u42 := (R (R (R Z4103 u36 36) u100 100) u106 106)
  have u50 := (R (R (R Z4106 u36 36) u100 100) u114 114)
  have u62 := (R (R (R Z4112 u36 36) u100 100) u126 126)
  have u30 := (R u62 (R u32 (R u26 Z1513 26) 32) 62)
  have good : Claims4 f s2349960 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u101 Z1996 101),Z3719,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z532,Z2413,Z3951,Z532⟩,⟨Z936,(R Z2829 u53 53),Z936,Z936⟩,⟨Z1372,Z3328,Z1372,Z1372⟩⟩,⟨⟨Z87,(R u42 Z2135 42),Z3784,Z87⟩,⟨Z558,Z2484,(R (R Z4105 u36 36) u100 100),Z558⟩,⟨(R Z1011 u28 28),Z2906,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u32 Z1557 32),Z3456,(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨Z172,(R (R Z2220 u105 105) u123 123),Z3861,Z172⟩,⟨(R Z669 u69 69),(R Z2615 u59 59),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u21 Z1131 21),(R u62 (R u57 Z3111 57) 62),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1712,Z3574,Z1712,Z1712⟩⟩,⟨⟨(R u42 (R u26 Z469 26) 42),(R u62 Z2345 62),(R (R Z3906 u36 36) u100 100),(R u42 (R u26 Z469 26) 42)⟩,⟨(R u32 Z794 32),(R u50 Z2660 50),(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R u32 Z1202 32),(R (R Z3258 u123 123) u125 125),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3649,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2031,Z3756,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z542,(R u79 Z2417 79),Z4018,Z542⟩,⟨Z946,Z2849,Z946,Z946⟩,⟨(R (R Z1389 u89 89) u123 123),Z3339,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z103 1),(R (R u42 Z2142 42) u58 58),Z3792,(R u1 Z103 1)⟩,⟨(R (R Z588 u28 28) u44 44),(R u57 (R u50 Z2490 50) 57),Z4124,(R (R Z588 u28 28) u44 44)⟩,⟨Z1040,(R u57 Z2924 57),Z1040,Z1040⟩,⟨Z1566,Z3512,Z1566,Z1566⟩⟩,⟨⟨Z184,(R u124 Z2259 124),Z3874,Z184⟩,⟨Z719,Z2626,Z719,Z719⟩,⟨(R u85 Z1156 85),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1782,Z3579,Z1782,Z1782⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z2370,Z3918,(R u42 (R u26 Z478 26) 42)⟩,⟨(R u79 Z808 79),Z2753,(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u124 Z3295 124),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u37 Z1915 37),Z3668,(R u37 Z1915 37),(R u37 Z1915 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2046,Z3762,(R u1 Z39 1)⟩,⟨Z546,(R u79 Z2427 79),Z4033,Z546⟩,⟨Z971,Z2859,Z971,Z971⟩,⟨(R u124 Z1429 124),Z3427,(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z2193 u44 44) u59 59),Z3826,(R u65 Z118 65)⟩,⟨Z613,(R u50 Z2557 50),Z4140,Z613⟩,⟨(R u85 Z1060 85),(R u57 Z2928 57),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u79 Z1596 79),Z3525,(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩,⟨⟨Z291,(R u37 Z2287 37),Z3878,Z291⟩,⟨(R u79 Z765 79),(R (R Z2642 u113 113) u123 123),(R u79 Z765 79),(R u79 Z765 79)⟩,⟨(R u85 Z1168 85),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R (R Z1788 u33 33) u36 36),Z3615,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z2388,Z3930,(R (R Z510 u90 90) u106 106)⟩,⟨Z816,(R u62 (R u50 Z2771 50) 62),Z816,Z816⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z3314 u96 96) u126 126),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u37 Z1959 37),Z3696,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2057,Z3776,(R u65 Z64 65)⟩,⟨(R u79 Z551 79),(R (R Z2458 u44 44) u64 64),Z4058,(R u79 Z551 79)⟩,⟨(R Z985 u81 81),(R Z2884 u64 64),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1470 u30 30),Z3439,(R Z1470 u30 30),(R Z1470 u30 30)⟩⟩,⟨⟨(R u65 Z130 65),Z2205,Z3833,(R u65 Z130 65)⟩,⟨Z617,(R (R u50 Z2565 50) u58 58),Z617,Z617⟩,⟨(R u21 Z1080 21),(R u124 (R u122 Z3093 122) 124),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z3568,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩⟩,⟨⟨Z403,(R u62 Z2332 62),Z3882,Z403⟩,⟨Z777,Z2647,Z777,Z777⟩,⟨(R u32 Z1191 32),(R (R Z3234 u59 59) u64 64),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z1814 u97 97) u100 100),Z3620,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩⟩,⟨⟨Z520,(R Z2406 u15 15),Z3939,Z520⟩,⟨(R u50 (R u26 Z898 26) 50),Z2815,(R u50 (R u26 Z898 26) 50),(R u50 (R u26 Z898 26) 50)⟩,⟨Z1341,Z3322,Z1341,Z1341⟩,⟨(R u37 Z1972 37),Z3712,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1997 101),Z3722,(R u65 Z19 65)⟩,⟨(R Z533 u15 15),Z2414,Z3952,(R Z533 u15 15)⟩,⟨Z943,Z2837,Z943,Z943⟩,⟨Z1373,Z3331,Z1373,Z1373⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3786,(R u1 Z91 1)⟩,⟨Z562,Z2485,(R (R Z4107 u36 36) u100 100),Z562⟩,⟨Z1020,Z2907,Z1020,Z1020⟩,⟨(R u32 Z1558 32),Z3458,(R u32 Z1558 32),(R u32 Z1558 32)⟩⟩,⟨⟨Z175,(R (R Z2222 u105 105) u123 123),Z3866,Z175⟩,⟨(R Z694 u30 30),(R Z2616 u59 59),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u21 Z1133 21),(R u62 (R u57 Z3112 57) 62),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u50 (R u42 Z1729 42) 50),Z3575,(R u50 (R u42 Z1729 42) 50),(R u50 (R u42 Z1729 42) 50)⟩⟩,⟨⟨(R u26 Z471 26),(R u62 (R u42 Z2346 42) 62),Z3908,(R u26 Z471 26)⟩,⟨(R u32 Z797 32),(R u124 Z2678 124),(R u32 Z797 32),(R u32 Z797 32)⟩,⟨Z1227,(R (R Z3259 u123 123) u125 125),Z1227,Z1227⟩,⟨Z1905,Z3651,Z1905,Z1905⟩⟩⟩,⟨⟨⟨Z35,(R Z2033 u36 36),Z3758,Z35⟩,⟨(R u79 Z543 79),(R u79 Z2418 79),(R (R Z4022 u36 36) u100 100),(R u79 Z543 79)⟩,⟨Z956,(R Z2855 u117 117),Z956,Z956⟩,⟨(R (R Z1390 u89 89) u123 123),Z3341,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3820,(R u1 Z104 1)⟩,⟨(R (R Z589 u28 28) u44 44),(R u50 Z2542 50),Z4129,(R (R Z589 u28 28) u44 44)⟩,⟨Z1041,(R u57 Z2925 57),Z1041,Z1041⟩,⟨Z1571,Z3519,Z1571,Z1571⟩⟩,⟨⟨(R Z270 u5 5),(R u124 Z2268 124),Z3875,(R Z270 u5 5)⟩,⟨(R u79 Z757 79),Z2630,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u85 Z1159 85),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1783,Z3589,Z1783,Z1783⟩⟩,⟨⟨(R u42 (R u26 Z479 26) 42),Z2382,Z3922,(R u42 (R u26 Z479 26) 42)⟩,⟨(R u79 Z810 79),(R u62 (R u50 Z2764 50) 62),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R u57 Z1251 57),(R u124 Z3296 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u101 Z1933 101),Z3670,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2051,Z3763,(R u1 Z41 1)⟩,⟨Z547,Z2435,(R (R Z4053 u36 36) u100 100),Z547⟩,⟨Z972,Z2863,Z972,Z972⟩,⟨(R u124 Z1430 124),Z3432,(R u124 Z1430 124),(R u124 Z1430 124)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z2194 u44 44) u59 59),Z3827,(R u65 Z127 65)⟩,⟨Z614,(R u50 Z2560 50),Z4150,Z614⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u79 Z1598 79),Z3563,(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩,⟨⟨(R u79 Z331 79),(R u37 Z2291 37),Z3879,(R u79 Z331 79)⟩,⟨(R u79 Z768 79),(R Z2643 u113 113),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u85 Z1170 85),Z3211,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1808,Z3616,Z1808,Z1808⟩⟩,⟨⟨Z512,Z2394,Z3931,Z512⟩,⟨Z818,(R (R (R Z2804 u114 114) u117 117) u126 126),Z818,Z818⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z3319,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u37 Z1961 37),Z3707,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 (R u42 Z2067 42) 57),Z3778,(R u65 Z66 65)⟩,⟨Z554,(R (R Z2461 u44 44) u64 64),Z4061,Z554⟩,⟨Z989,(R Z2885 u64 64),Z989,Z989⟩,⟨(R u85 Z1487 85),Z3445,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z149,(R (R Z2217 u105 105) u123 123),Z3835,Z149⟩,⟨(R (R Z644 u5 5) u15 15),Z2594,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1086 21),(R u124 (R u122 Z3094 122) 124),(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z3569,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩⟩,⟨⟨Z404,(R u62 (R u42 Z2335 42) 62),Z3883,Z404⟩,⟨(R u32 Z789 32),(R u50 Z2648 50),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u32 Z1197 32),(R (R Z3236 u59 59) u64 64),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3642,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨Z521,Z2409,Z3943,Z521⟩,⟨(R u50 (R u26 Z901 26) 50),Z2816,(R u50 (R u26 Z901 26) 50),(R u50 (R u26 Z901 26) 50)⟩,⟨(R (R Z1363 u28 28) u59 59),Z3323,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R u101 Z1985 101),Z3713,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 Z1998 101),Z3724,(R u65 Z21 65)⟩,⟨(R Z534 u15 15),(R u79 Z2415 79),Z3957,(R Z534 u15 15)⟩,⟨Z944,Z2838,Z944,Z944⟩,⟨Z1375,Z3333,Z1375,Z1375⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3787,(R u1 Z92 1)⟩,⟨Z565,Z2486,(R (R Z4110 u36 36) u100 100),Z565⟩,⟨Z1037,Z2910,Z1037,Z1037⟩,⟨(R u32 Z1560 32),Z3505,(R u32 Z1560 32),(R u32 Z1560 32)⟩⟩,⟨⟨Z178,(R u124 Z2255 124),Z3868,Z178⟩,⟨(R Z697 u30 30),(R Z2618 u59 59),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u21 Z1142 21),(R u57 Z3117 57),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u50 (R u42 Z1732 42) 50),Z3577,(R u50 (R u42 Z1732 42) 50),(R u50 (R u42 Z1732 42) 50)⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R u62 (R u42 Z2348 42) 62),Z3914,(R u42 (R u26 Z475 26) 42)⟩,⟨(R u79 Z804 79),(R u124 Z2682 124),(R u79 Z804 79),(R u79 Z804 79)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z3260 u123 123) u125 125),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u37 Z1908 37),Z3663,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z2034 u36 36),Z3759,(R u1 Z36 1)⟩,⟨(R u79 Z544 79),(R u79 Z2421 79),Z4024,(R u79 Z544 79)⟩,⟨(R Z959 u17 17),(R Z2856 u117 117),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R (R Z1391 u89 89) u123 123),Z3375,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z116 65),Z2170,Z3823,(R u65 Z116 65)⟩,⟨(R (R Z591 u28 28) u44 44),(R u50 Z2545 50),Z4132,(R (R Z591 u28 28) u44 44)⟩,⟨(R u21 Z1050 21),(R u57 Z2926 57),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R Z1579 u15 15),Z3521,(R Z1579 u15 15),(R Z1579 u15 15)⟩⟩,⟨⟨Z284,(R (R Z2271 u100 100) u106 106),Z3876,Z284⟩,⟨(R u79 Z760 79),Z2639,(R u79 Z760 79),(R u79 Z760 79)⟩,⟨(R u85 Z1166 85),(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1785,Z3608,Z1785,Z1785⟩⟩,⟨⟨Z486,Z2383,Z3924,Z486⟩,⟨(R u79 Z812 79),(R u62 Z2768 62),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R u26 Z1296 26),Z3298,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u101 Z1934 101),Z3689,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2052,Z3764,(R u1 Z45 1)⟩,⟨Z548,Z2439,Z4055,Z548⟩,⟨Z982,(R Z2880 u64 64),Z982,Z982⟩,⟨(R u124 Z1440 124),Z3433,(R u124 Z1440 124),(R u124 Z1440 124)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z2195 u44 44) u59 59),Z3829,(R u65 Z128 65)⟩,⟨Z615,(R (R u50 Z2562 50) u58 58),Z4164,Z615⟩,⟨Z1076,(R u124 (R u122 Z3090 122) 124),Z1076,Z1076⟩,⟨(R Z1601 u96 96),Z3564,(R Z1601 u96 96),(R Z1601 u96 96)⟩⟩,⟨⟨Z401,(R (R Z2325 u105 105) u125 125),Z3880,Z401⟩,⟨(R u79 Z772 79),(R (R Z2644 u113 113) u123 123),(R u79 Z772 79),(R u79 Z772 79)⟩,⟨Z1182,(R (R Z3232 u59 59) u64 64),Z1182,Z1182⟩,⟨Z1811,Z3618,Z1811,Z1811⟩⟩,⟨⟨Z515,Z2399,Z3933,Z515⟩,⟨Z821,Z2806,Z821,Z821⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),Z3320,(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R u37 Z1969 37),Z3708,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 (R u42 Z2070 42) 57),Z3780,(R u65 Z69 65)⟩,⟨(R u79 Z555 79),Z2482,Z4064,(R u79 Z555 79)⟩,⟨Z990,Z2889,Z990,Z990⟩,⟨Z1553,Z3446,Z1553,Z1553⟩⟩,⟨⟨Z155,(R Z2218 u105 105),Z3841,Z155⟩,⟨(R u79 Z645 79),Z2600,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u85 Z1106 85),(R u124 (R Z3103 u123 123) 124),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z3570,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u62 (R u42 Z2341 42) 62),Z3886,(R (R Z455 u89 89) u105 105)⟩,⟨Z790,(R u50 Z2651 50),Z790,Z790⟩,⟨(R u32 Z1199 32),Z3245,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u101 Z1889 101),Z3644,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z522,Z2411,Z3945,Z522⟩,⟨(R u50 (R u26 Z903 26) 50),Z2823,(R u50 (R u26 Z903 26) 50),(R u50 (R u26 Z903 26) 50)⟩,⟨(R (R Z1364 u28 28) u59 59),Z3325,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u101 Z1986 101),Z3716,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2025,Z3752,(R u65 Z25 65)⟩,⟨(R u79 Z539 79),Z2416,Z3960,(R u79 Z539 79)⟩,⟨Z945,Z2840,Z945,Z945⟩,⟨(R Z1388 u89 89),Z3337,(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3789,(R u1 Z102 1)⟩,⟨Z570,Z2487,(R (R Z4113 u36 36) u100 100),Z570⟩,⟨Z1039,(R u57 Z2923 57),Z1039,Z1039⟩,⟨(R u32 Z1562 32),Z3509,(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩,⟨⟨Z181,Z2256,Z3873,Z181⟩,⟨Z708,(R Z2619 u59 59),Z708,Z708⟩,⟨(R u21 Z1144 21),(R u62 Z3166 62),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1765,Z3578,Z1765,Z1765⟩⟩,⟨⟨(R u26 Z476 26),Z2359,Z3917,(R u26 Z476 26)⟩,⟨(R u79 Z807 79),(R u124 Z2691 124),(R u79 Z807 79),(R u79 Z807 79)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z3261 u125 125),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u37 Z1913 37),Z3665,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2045,Z3761,(R u1 Z38 1)⟩,⟨(R u79 Z545 79),Z2425,Z4030,(R u79 Z545 79)⟩,⟨Z969,(R Z2858 u117 117),Z969,Z969⟩,⟨(R (R Z1393 u89 89) u123 123),Z3424,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z2191 u44 44) u59 59),Z3825,(R u65 Z117 65)⟩,⟨Z612,(R u50 Z2548 50),Z4137,Z612⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2927 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u79 Z1591 79),Z3524,(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩,⟨⟨Z288,(R u37 Z2278 37),Z3877,Z288⟩,⟨(R u79 Z763 79),(R (R Z2641 u113 113) u123 123),(R u79 Z763 79),(R u79 Z763 79)⟩,⟨(R u85 Z1167 85),(R u62 (R (R Z3183 u30 30) u58 58) 62),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R (R Z1787 u33 33) u36 36),Z3614,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩⟩,⟨⟨Z496,Z2387,(R (R Z3928 u36 36) u100 100),Z496⟩,⟨Z814,(R u62 (R u50 Z2770 50) 62),Z814,Z814⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u124 Z3307 124),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z1957,Z3691,Z1957,Z1957⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2053,Z3775,(R u65 Z63 65)⟩,⟨(R u79 Z550 79),(R (R Z2456 u44 44) u64 64),Z4056,(R u79 Z550 79)⟩,⟨(R Z983 u81 81),(R Z2881 u64 64),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u21 Z1461 21),Z3437,(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩,⟨⟨(R u65 Z129 65),Z2201,Z3830,(R u65 Z129 65)⟩,⟨Z616,(R (R u50 Z2563 50) u58 58),Z616,Z616⟩,⟨(R u21 Z1077 21),(R u124 (R u122 Z3091 122) 124),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u32 (R (R Z1627 u28 28) u30 30) 32),Z3566,(R u32 (R (R Z1627 u28 28) u30 30) 32),(R u32 (R (R Z1627 u28 28) u30 30) 32)⟩⟩,⟨⟨Z402,Z2329,Z3881,Z402⟩,⟨(R u79 Z775 79),(R (R Z2646 u113 113) u123 123),(R u79 Z775 79),(R u79 Z775 79)⟩,⟨(R u32 Z1187 32),(R (R Z3233 u59 59) u64 64),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z1813 u97 97) u100 100),Z3619,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩⟩,⟨⟨Z516,(R Z2404 u15 15),Z3936,Z516⟩,⟨Z883,Z2811,Z883,Z883⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z3321,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u37 Z1970 37),Z3710,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u57 (R u42 Z2074 42) 57),Z3783,(R u65 Z70 65)⟩,⟨(R u79 Z557 79),Z2483,(R (R Z4104 u36 36) u100 100),(R u79 Z557 79)⟩,⟨Z992,Z2894,Z992,Z992⟩,⟨(R u32 Z1554 32),Z3452,(R u32 Z1554 32),(R u32 Z1554 32)⟩⟩,⟨⟨Z158,(R (R Z2219 u105 105) u123 123),Z3854,Z158⟩,⟨(R u79 Z648 79),Z2604,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u21 Z1130 21),(R u62 (R u57 Z3106 57) 62),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z3572,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩⟩,⟨⟨Z459,(R u42 Z2342 42),Z3900,Z459⟩,⟨(R u32 Z793 32),Z2654,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R u32 Z1200 32),Z3246,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u101 Z1895 101),Z3645,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z528,(R u79 Z2412 79),(R (R Z3949 u36 36) u100 100),Z528⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),Z2824,(R (R (R Z934 u81 81) u90 90) u114 114),(R (R (R Z934 u81 81) u90 90) u114 114)⟩,⟨(R (R Z1365 u28 28) u59 59),Z3327,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u101 Z1995 101),Z3718,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2349960 ok2349960)
