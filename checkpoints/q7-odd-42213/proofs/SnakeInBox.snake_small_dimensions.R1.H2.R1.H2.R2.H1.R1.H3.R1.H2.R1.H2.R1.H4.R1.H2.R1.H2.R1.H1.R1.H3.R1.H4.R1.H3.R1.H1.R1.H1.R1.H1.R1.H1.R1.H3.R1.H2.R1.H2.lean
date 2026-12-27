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
private def s2711946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342715) (lf 57349) (lf 57349)) (lf 95119098552453) (lf 6241787981) (lf 132507057823949)) (node (node (lf 9887797121271134789636) (lf 116560447045686) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315234853) (lf 50583239802948) (lf 1876149)) (node (lf 86321931657349) (lf 32988906012708) (lf 123709890928797) (lf 3260675)) (node (lf 33537051025429) (lf 68723570810909) (lf 486445941139456068) (lf 3162431))) (node (node (node (lf 10000343173) (lf 85772107743256) (lf 10000343173) (lf 10000343173)) (lf 56628540137479) (lf 5436465223) (lf 69826438291535)) (node (node (lf 1187857) (lf 2064508) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 122060287959190) (lf 68727732019293)) (node (lf 47832446984211) (lf 105015777091735) (lf 69825364418639) (lf 3293461)) (node (lf 10805797015) (lf 8523341871) (lf 495453140528185382) (lf 3342663))) (node (node (node (lf 4765048839) (lf 100066027552796) (lf 4765048839) (lf 4765048839)) (lf 26940786663461) (lf 13893165199) (lf 1144046262788145326)) (node (node (lf 5570207763) (lf 139652339056726) (lf 5570207763) (lf 5570207763)) (lf 26941189333009) (lf 6241869907) (lf 69827176546398)) (node (lf 118209782145171) (lf 136901614182553) (lf 140202699579599) (lf 3326241)) (node (lf 2214830105) (lf 4161241136) (lf 66527500754985) (lf 3277149))) (node (node (node (lf 9739988966106397196292) (lf 125355600674856) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8560081976655523119240) (lf 123709085573265) (lf 9445818463007429755056)) (node (node (lf 46731190542357) (lf 136355548954736) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833321) (lf 68725987057693) (lf 141304358969569)) (node (lf 6789122479188201341064) (lf 104466222637210) (lf 8302034753247350751392) (lf 3260715)) (node (lf 123705863938201) (lf 1468220762757849094) (lf 1117024664621465828) (lf 3178861)))) (node (node (node (node (lf 1106053) (lf 98965710602256) (lf 1106053) (lf 1106053)) (lf 125905424130181) (lf 5167947789) (lf 132507057627309)) (node (node (lf 112710479126669) (lf 126456051843126) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 50583239688212) (lf 17249018041)) (node (lf 117108257235077) (lf 103916265447589) (lf 121510330736797) (lf 3350935)) (node (lf 51131384602653) (lf 139100906021045) (lf 486445941139210276) (lf 3350935))) (node (node (node (lf 11074117765) (lf 1245208) (lf 11074117765) (lf 11074117765)) (lf 10847144912193109417990) (lf 7449731143) (lf 13503521126143398363182)) (node (node (lf 2951623176328392572936) (lf 125358553464916) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11879702695) (lf 119311441764505) (lf 68727664902236)) (node (lf 10256777044238822162438) (lf 104465954168982) (lf 123710025195735) (lf 3277079)) (node (lf 10403111055) (lf 12819325111) (lf 131407143297191) (lf 3260747))) (node (node (node (lf 11208351879) (lf 123155772080156) (lf 11208351879) (lf 11208351879)) (lf 26940786647049) (lf 1712209) (lf 62129722499121)) (node (node (lf 3025491222364862709779) (lf 136354475212896) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 26941055115281) (lf 4501428942933745877018) (lf 141304358887647)) (node (lf 118209782145159) (lf 1116994424494424216) (lf 1843297) (lf 3260709)) (node (lf 2214797329) (lf 1613893) (lf 66528037642281) (lf 3211615))) (node (node (node (lf 92918464454791) (lf 139649252048936) (lf 92918464454791) (lf 92918464454791)) (lf 385069) (lf 132505178579089) (lf 811091)) (node (node (lf 29139004465157) (lf 139654620758136) (lf 29139004465157) (lf 29139004465157)) (lf 1080961229026328720) (lf 105180088500219139439820828) (lf 141304224686305)) (node (lf 7969822190145161576584) (lf 8389107771) (lf 9445746396616225063072) (lf 3211569)) (node (lf 29140078370853) (lf 127008023044231) (lf 1941613) (lf 3342701)))) (node (node (node (node (lf 1409359877) (lf 117657408552976) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 14832771277) (lf 1135039063399170220)) (node (node (lf 1216014783430647814) (lf 139650191573046) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 15906218125) (lf 51682885648454) (lf 8523849851)) (node (lf 117110136348821) (lf 34638307680279) (lf 9298154428528259072156) (lf 3293449)) (node (lf 86322065875085) (lf 139100905971869) (lf 57731273252903) (lf 3260741))) (node (node (node (lf 7231862348606289805445) (lf 125354526933016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875314855) (lf 7449731087) (lf 132507192058063)) (node (node (lf 6493974569610265067656) (lf 138552693194836) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745419407) (lf 136904298930389) (lf 68726725247036)) (node (lf 10268893319) (lf 101717107974297) (lf 140202833862871) (lf 3195163)) (node (lf 14966841499) (lf 140200551833775) (lf 127558852591782) (lf 3244369))) (node (node (node (lf 13356032135) (lf 136349911810076) (lf 13356032135) (lf 13356032135)) (lf 468400752277356552) (lf 62128917192781) (lf 508966138500743216)) (node (node (lf 15944596496403) (lf 131956697071716) (lf 15944596496403) (lf 15944596496403)) (lf 3288670225) (lf 68725987057755) (lf 140754603065534)) (node (lf 18143619768329) (lf 8254890043) (lf 53332555735073) (lf 3211559)) (node (lf 10625756950164750401552) (lf 1459221259950268420) (lf 128108608659625) (lf 3318163))) (node (node (node (lf 92919001325701) (lf 117659824472116) (lf 92919001325701) (lf 92919001325701)) (lf 1433773) (lf 5839167571) (lf 2072825)) (node (lf 83417800140907063963435012) (lf 3959873587) (lf 105181121531399715324264476) (lf 1157564758855909600)) (node (lf 1270064576834273307) (lf 4094074925) (lf 57731139264581) (lf 3277107)) (node (lf 55528088969221) (lf 745549) (lf 68727060930637) (lf 3285391)))) (node (node (node (node (lf 2483200005) (lf 131951059927056) (lf 2483200005) (lf 2483200005)) (lf 30239321546759) (lf 15906611405) (lf 62129856897103)) (node (node (lf 11745239183) (lf 1867876) (lf 11745239183) (lf 11745239183)) (lf 4228259887) (lf 122610110881991) (lf 8523833403)) (node (lf 47830433718291) (lf 34088551858198) (lf 53332690001999) (lf 3293455)) (node (lf 8117288054694580748428) (lf 4228341815) (lf 61029808136231) (lf 3211591))) (node (node (node (lf 4764803079) (lf 138548666662936) (lf 4764803079) (lf 4764803079)) (lf 819750800968704134) (lf 16040730831) (lf 140203773452495)) (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452239) (lf 1117012018962530456) (lf 69827243663455)) (node (lf 118207768879239) (lf 136901614297241) (lf 17114603743) (lf 3178785)) (node (lf 999903581619568782) (lf 4228358177) (lf 66527500755045) (lf 3162451))) (node (node (node (lf 22541666164743) (lf 100066832859176) (lf 22541666164743) (lf 22541666164743)) (lf 128105521225897) (lf 12396716473473078771788) (lf 9445818464107210014896)) (node (node (lf 46731190509587) (lf 131956831289446) (lf 46731190509587) (lf 46731190509587)) (lf 97318524493969) (lf 68725987057749) (lf 141304359002361)) (node (lf 17593863946248) (lf 4501284810151336230938) (lf 53332488618016) (lf 3326247)) (node (lf 10805780625) (lf 1630279) (lf 136905372803301) (lf 3228003))) (node (node (node (lf 756688309946753156) (lf 131953475846196) (lf 756688309946753156) (lf 756688309946753156)) (lf 4094042157) (lf 5839151123) (lf 2072805)) (node (lf 99516071190675) (lf 1482805) (lf 121510733455517) (lf 3195139)) (node (lf 14698127515) (lf 8389107757) (lf 55531981545509) (lf 3195197)) (node (lf 10773132750418941878276) (lf 1794255) (lf 13429734148748914294828) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 83572547584016) (lf 155653) (lf 155653)) (lf 125905692598437) (lf 7315529805) (lf 132507057823917)) (node (node (lf 86321394720901) (lf 117659958689846) (lf 86321394720901) (lf 86321394720901)) (lf 7315365933) (lf 50583239802900) (lf 1745077)) (node (lf 99516339658901) (lf 32988906012692) (lf 139103322218701) (lf 3293443)) (node (lf 51131384569883) (lf 68723570745373) (lf 486445941139456036) (lf 3211583))) (node (node (node (lf 11074084997) (lf 92369177608216) (lf 11074084997) (lf 11074084997)) (lf 10846928735012546469894) (lf 6376005711) (lf 69826438291503)) (node (node (lf 26940249612297) (lf 2080894) (lf 26940249612297) (lf 26940249612297)) (lf 4228243471) (lf 118761685827734) (lf 68727732019261)) (node (lf 47832446984199) (lf 101717107859607) (lf 12913153249393756520526) (lf 3326229)) (node (lf 12819112087) (lf 69823216705591) (lf 131407277777095) (lf 3162443))) (node (node (node (lf 10134560903) (lf 1277980) (lf 10134560903) (lf 10134560903)) (lf 22542605918217) (lf 16040845519) (lf 1974385)) (node (node (lf 1812127763) (lf 125359358771296) (lf 1812127763) (lf 1812127763)) (lf 3288719377) (lf 8255152219) (lf 69827176546366)) (node (lf 12282159239) (lf 1116994424628740264) (lf 14967038159) (lf 3178789)) (node (lf 53328528777241) (lf 4161241120) (lf 66528037642341) (lf 3293533))) (node (node (node (lf 9740061023700435124228) (lf 126455112319016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8560118005452542083208) (lf 132505178595473) (lf 1007715)) (node (node (lf 29138736029701) (lf 138554572243056) (lf 29138736029701) (lf 29138736029701)) (lf 132503030833297) (lf 68725718556749) (lf 141304358904033)) (node (lf 7969714099905612644488) (lf 1548349) (lf 9445746397716005191840) (lf 3309867)) (node (lf 123705863938193) (lf 1468229558850871302) (lf 1117020816129425576) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 7315628109) (lf 139104127393965)) (node (node (lf 95118293049477) (lf 131953610063926) (lf 95118293049477) (lf 95118293049477)) (lf 11611185293) (lf 990910679573102740) (lf 16712016057)) (node (lf 117110136316053) (lf 846777897163456660) (lf 139103053717661) (lf 3178761)) (node (lf 51131384569877) (lf 139100906021021) (lf 1062977070777794724) (lf 3178821))) (node (node (node (lf 13221601413) (lf 116558433779736) (lf 13221601413) (lf 13221601413)) (lf 100617059377319) (lf 5302181903) (lf 13503584177088541343790)) (node (node (lf 2951695233922430500872) (lf 126458065109076) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11879702671) (lf 136904298930391) (lf 68727664902204)) (node (lf 10268893331) (lf 101167352037526) (lf 140202833862875) (lf 3293463)) (node (lf 14966546583) (lf 140200551866551) (lf 130857454854342) (lf 3293515))) (node (node (node (lf 13355835527) (lf 125354795368476) (lf 13355835527) (lf 13355835527)) (lf 468400752277372964) (lf 62128917192783) (lf 508967238281003088)) (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (lf 62125695672361) (lf 122060556427418) (lf 141304358887615)) (node (lf 1253401) (lf 1531963) (lf 53332690051153) (lf 3309861)) (node (lf 53328528744465) (lf 55531042086981) (lf 108807751488355205487820840) (lf 3244383))) (node (node (node (lf 92919001325703) (lf 100067638165556) (lf 92919001325703) (lf 92919001325703)) (lf 483373) (lf 132506252353681) (lf 811059)) (node (node (lf 46731190509573) (lf 139654889193596) (lf 46731190509573) (lf 46731190509573)) (lf 3691421747) (lf 105181121531399715726983196) (lf 141303956250849)) (node (lf 7969822190145161560200) (lf 33539064504349) (lf 6913040483) (lf 3309873)) (node (lf 55528357437477) (lf 117661570228358) (lf 68727060930661) (lf 3211631)))) (node (node (node (node (lf 2483101701) (lf 123154966773776) (lf 2483101701) (lf 2483101701)) (lf 30239724216359) (lf 15906513101) (lf 1135037413527748780)) (node (node (lf 9731956871) (lf 1736788) (lf 9731956871) (lf 9731956871)) (lf 8707709976289488437388) (lf 51682885648406) (lf 8389615707)) (node (lf 7822230220957683957892) (lf 30239992635415) (lf 1826911) (lf 3326217)) (node (lf 103914386186381) (lf 139100905906333) (lf 61029808365639) (lf 3293509))) (node (node (node (lf 1105927) (lf 126454038577176) (lf 1105927) (lf 1105927)) (lf 127004935774343) (lf 4058707078566841466894) (lf 132507192058031)) (node (node (lf 7674566190327676371080) (lf 139652204838996) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452263) (lf 123709622493337) (lf 17249050845)) (node (lf 12282175639) (lf 136901614297269) (lf 15101321431) (lf 3244315)) (node (lf 855771900466610318) (lf 17114325175) (lf 130857387475110) (lf 3260753))) (node (node (node (lf 7305658333200028598407) (lf 138548935098396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121808009) (lf 53331750395921) (lf 132507192107217)) (node (node (lf 29138736029715) (lf 136354743648356) (lf 29138736029715) (lf 29138736029715)) (lf 7583703081) (lf 68725718605909) (lf 140754602934462)) (node (lf 18143619751945) (lf 4228341811) (lf 53332622934096) (lf 3227943)) (node (lf 10805813401) (lf 125908377247941) (lf 136905372803303) (lf 3342687))) (node (node (node (lf 92919001391241) (lf 123157382692916) (lf 92919001391241) (lf 92919001391241)) (lf 12483674284) (lf 6107603027) (lf 2040037)) (node (lf 83418980732527781374738436) (lf 3691405331) (lf 123709890978005) (lf 1157563659344281824)) (node (lf 1270064576834265106) (lf 4094074909) (lf 57731139264549) (lf 3309875)) (node (lf 29140078338053) (lf 745551) (lf 68727060930605) (lf 3309935)))) (node (node (node (node (lf 4630683653) (lf 136349106503696) (lf 4630683653) (lf 4630683653)) (lf 56628540153895) (lf 15906480269) (lf 62129856897071)) (node (node (lf 13892722831) (lf 1884262) (lf 13892722831) (lf 13892722831)) (lf 7449485359) (lf 119311441649815) (lf 8255135803)) (node (lf 30238247673863) (lf 30239925518358) (lf 69825498701911) (lf 3178773)) (node (lf 8117414157133615939732) (lf 8523341883) (lf 495453140528414790) (lf 3227975))) (node (node (node (lf 4764852231) (lf 139648178307096) (lf 4764852231) (lf 4764852231)) (lf 1035923583082487942) (lf 14027448463) (lf 140203773452463)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 8781505959783715618958) (lf 1117015867454570648) (lf 69827243663423)) (node (lf 118209782161559) (lf 101716973658265) (lf 140202699612375) (lf 3211553)) (node (lf 999903581619536014) (lf 4228259873) (lf 57731273498665) (lf 3178845))) (node (node (node (lf 13745036271621) (lf 1376296) (lf 13745036271621) (lf 13745036271621)) (lf 128105521160329) (lf 12396644407632502292496) (lf 8892402629997261095088)) (node (node (lf 46732801122323) (lf 136354877866086) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 53332555767837) (lf 141304359002353)) (node (lf 17593863929864) (lf 12819341499) (lf 141302345441489) (lf 3162411)) (node (lf 15100813465) (lf 56630687948871) (lf 132506789388457) (lf 3309923))) (node (node (node (lf 1155085) (lf 138550545711156) (lf 1155085) (lf 1155085)) (lf 7315267629) (lf 12470404365078758055954) (lf 2072789)) (node (lf 117108257235091) (lf 33538661834773) (lf 139103053766813) (lf 3219847)) (node (lf 12550627475) (lf 8389107741) (lf 59930430971973) (lf 3277117)) (node (lf 10773348923201055662084) (lf 14631420108) (lf 13429788193594314162220) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 85771570872336) (lf 155655) (lf 155655)) (lf 99517145063557) (lf 6241755205) (lf 139104396091597)) (node (node (lf 95117487743109) (lf 123157516910646) (lf 95117487743109) (lf 95117487743109)) (lf 3984766962290204639244) (lf 46734747664404) (lf 2039929)) (node (lf 117108525703317) (lf 29140413874196) (lf 123709890863261) (lf 3318163)) (node (lf 33537319477269) (lf 95509714816837451367415836) (lf 468429893160960036) (lf 3277119))) (node (node (node (lf 13221568645) (lf 98966247473176) (lf 13221568645) (lf 13221568645)) (lf 10847144907794660253702) (lf 7449747535) (lf 61029808201775)) (node (node (lf 44533509398537) (lf 117661971955796) (lf 44533509398537) (lf 44533509398537)) (lf 7449600047) (lf 122060220711062) (lf 68727731888189)) (node (lf 10256632912558071889926) (lf 855785096552431766) (lf 12913288357932669026382) (lf 3211543)) (node (lf 14966595735) (lf 69823216672815) (lf 131407277777063) (lf 3195211))) (node (node (node (lf 11208302727) (lf 116558702215196) (lf 11208302727) (lf 11208302727)) (lf 57727112241189) (lf 16040714383) (lf 62129856946257)) (node (node (lf 3422740499) (lf 126458870415456) (lf 3422740499) (lf 3422740499)) (lf 7583703087) (lf 6376087635) (lf 69827176415294)) (node (lf 14429642887) (lf 1116994424628740248) (lf 17114587351) (lf 3195173)) (node (lf 2214830097) (lf 4161142816) (lf 62129454227497) (lf 3342685))) (node (node (node (lf 9740061028098481635332) (lf 131952670539816) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 8560118009301034123400) (lf 132506252353741) (lf 1007699)) (node (node (lf 46730922074117) (lf 139654083887216) (lf 46730922074117) (lf 46730922074117)) (lf 132503030800529) (lf 51132995575837) (lf 141304224751857)) (node (lf 7969822190145161576596) (lf 4094124085) (lf 9445746397716005126304) (lf 3326251)) (node (lf 123705863905425) (lf 127008023109831) (lf 1117024664621465768) (lf 3244397)))) (node (node (node (node (lf 9798992004) (lf 1179664) (lf 9798992004) (lf 9798992004)) (lf 1026915284316102788) (lf 6241755149) (lf 1135039063399366828)) (node (node (lf 112710479093893) (lf 136351656640566) (lf 112710479093893) (lf 112710479093893)) (lf 12684992653) (lf 1761367) (lf 141303956185305)) (node (lf 99516339626117) (lf 1499191) (lf 139103053652125) (lf 3211529)) (node (lf 2213753419977885646860) (lf 103915996946589) (lf 1892455) (lf 3195205))) (node (node (node (lf 11074183301) (lf 117657945423896) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 7449862223) (lf 13503584176538181550126)) (node (node (lf 2951695242168969052172) (lf 131955623329876) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 16040468655) (lf 123709622509721) (lf 68727664771132)) (node (lf 100615582834835) (lf 104465886920854) (lf 15101321435) (lf 3326231)) (node (lf 12819062927) (lf 17114325179) (lf 130857454854310) (lf 3342667))) (node (node (node (lf 11208417415) (lf 126454307012636) (lf 11208417415) (lf 11208417415)) (lf 468396903785332744) (lf 53331750412305) (lf 508967238281003056)) (node (node (lf 84672462880915) (lf 139653010145376) (lf 84672462880915) (lf 84672462880915)) (lf 3288702993) (lf 1810525) (lf 140203773386943)) (node (lf 18143619768341) (lf 4228358203) (lf 53332690051105) (lf 3326245)) (node (lf 6509830169) (lf 55531042021381) (lf 132506789404901) (lf 3277151))) (node (node (node (lf 84122371432581) (lf 1474612) (lf 84122371432581) (lf 84122371432581)) (lf 483375) (lf 1080987069898670284) (lf 679987)) (node (lf 46732801187861) (lf 3959857203) (lf 105181121531399715726917660) (lf 1157564759124410608)) (node (lf 1270046982634954770) (lf 68723570860085) (lf 194620404039779) (lf 3195187)) (node (lf 29139809902597) (lf 126457663250566) (lf 62129722662989) (lf 3244399)))) (node (node (node (node (lf 4630585349) (lf 125353990062096) (lf 4630585349) (lf 4630585349)) (lf 25841275035655) (lf 14832738501) (lf 1957999)) (node (node (lf 96216999387271) (lf 1753174) (lf 96216999387271) (lf 96216999387271)) (lf 1433647) (lf 47834259308566) (lf 8389615675)) (node (lf 1237015) (lf 34638307581975) (lf 53332690034775) (lf 3244301)) (node (lf 103914386137229) (lf 1135011022429913260) (lf 61029808365607) (lf 3342661))) (node (node (node (lf 1543577607) (lf 131951596797976) (lf 1543577607) (lf 1543577607)) (lf 127005875364007) (lf 14027448519) (lf 140203907735759)) (node (node (lf 7674638256168252850316) (lf 123159664394326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226767) (lf 136904298930329) (lf 1153060608667254972)) (node (lf 14429659287) (lf 101717107875993) (lf 140202833862863) (lf 3293467)) (node (lf 999887088542466190) (lf 17114325167) (lf 1908841) (lf 3293521))) (node (node (node (lf 1122313) (lf 139648446742556) (lf 1122313) (lf 1122313)) (lf 128105521160357) (lf 62127843418129) (lf 141303419363505)) (node (node (lf 46730922074131) (lf 138553766936676) (lf 46730922074131) (lf 46730922074131)) (lf 7583703057) (lf 51133398294557) (lf 1153061708313116862)) (node (lf 17593863946260) (lf 4228341787) (lf 53332622934048) (lf 3260711)) (node (lf 10805813393) (lf 117111747289221) (lf 132506789404841) (lf 3162467))) (node (node (node (lf 756688309476966532) (lf 125356405981236) (lf 756688309476966532) (lf 756688309476966532)) (lf 1417261) (lf 5704933395) (lf 2040021)) (node (lf 83418980840616371454885892) (lf 3959840787) (lf 139103322218715) (lf 3162371)) (node (lf 10537361555) (lf 8389107765) (lf 59930162520133) (lf 3326259)) (node (lf 55528894341157) (lf 181425459019852) (lf 68726792429645) (lf 3342703)))) (node (node (node (node (lf 4630814725) (lf 138548129792016) (lf 4630814725) (lf 4630814725)) (lf 56627600613383) (lf 8707854109071898083468) (lf 69826572574799)) (node (node (lf 13892968591) (lf 1966192) (lf 13892968591) (lf 13892968591)) (lf 4228243495) (lf 122060287959238) (lf 13946306041455445753914)) (node (lf 47830433718279) (lf 34088551759894) (lf 69825498701903) (lf 3227925)) (node (lf 8117414157133615939724) (lf 4228309039) (lf 495453140528414758) (lf 3260743))) (node (node (node (lf 2617434119) (lf 92369446043676) (lf 2617434119) (lf 2617434119)) (lf 1035927981531652230) (lf 14966972615) (lf 140203773255855)) (node (node (lf 1543675923) (lf 136353804124246) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 1117015867454554264) (lf 69827243532351)) (node (lf 12282159251) (lf 136901614280873) (lf 14967070935) (lf 3244321)) (node (lf 1318945) (lf 4094042145) (lf 66528037642343) (lf 3195229))) (node (node (node (lf 22541666164741) (lf 116559507521576) (lf 22541666164741) (lf 22541666164741)) (lf 6789194545579406164104) (lf 12396716465226540220432) (lf 9445818464107209818288)) (node (node (lf 15944596496389) (lf 138553901154406) (lf 15944596496389) (lf 15944596496389)) (lf 132503030849681) (lf 68725987057741) (lf 141304359002337)) (node (lf 119307280490633) (lf 12685107355) (lf 141302345441441) (lf 3195179)) (node (lf 15100813457) (lf 56630151012359) (lf 136904835899561) (lf 3342691))) (node (node (node (lf 9887797112474236461060) (lf 139650057355316) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4094009381) (lf 1744981) (lf 2072757)) (node (lf 99516339626131) (lf 29140480991253) (lf 123709890928845) (lf 3227907)) (node (lf 1286173) (lf 33538661785629) (lf 57731139018789) (lf 3309885)) (node (lf 10773348927599370608644) (lf 1679437) (lf 13429788191944442740780) (lf 3277179))))) (node (node (node (node (node (lf 141838207991812) (lf 92368640737296) (lf 141838207991812) (lf 141838207991812)) (lf 125906229469349) (lf 7315497029) (lf 139104396091565)) (node (node (lf 95118293082253) (lf 125356540198966) (lf 95118293082253) (lf 95118293082253)) (lf 11879686309) (lf 414377900465750036) (lf 17249018073)) (node (lf 99516071190661) (lf 32988905898004) (lf 139103322218653) (lf 3326211)) (node (lf 51129505521685) (lf 103916399665309) (lf 486444291670442020) (lf 3326271))) (node (node (node (lf 10000375941) (lf 100065759117336) (lf 10000375941) (lf 10000375941)) (lf 10847144912192706764806) (lf 6375989319) (lf 13503584177088541540430)) (node (node (lf 1771031555610981269512) (lf 123159530176596) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 4058562945784431820814) (lf 123709622509781) (lf 68726792364093)) (node (lf 10256777027746147745798) (lf 104465954168998) (lf 12913288357382577635406) (lf 3227927)) (node (lf 14966841505) (lf 11732696719070832541742) (lf 128108608413863) (lf 3244363))) (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (lf 26940786663433) (lf 8781650092566125265038) (lf 62129856946225)) (node (node (lf 5570224147) (lf 131956428636256) (lf 5570224147) (lf 5570224147)) (lf 3288703017) (lf 8255168603) (lf 69826371108926)) (node (lf 14429905047) (lf 1116994424628641944) (lf 17114587343) (lf 3227941)) (node (lf 6509830173) (lf 4026925088) (lf 66527500738601) (lf 3162463))) (node (node (node (lf 84122371432583) (lf 138549740404776) (lf 84122371432583) (lf 84122371432583)) (lf 8560118009301034107016) (lf 123709085556881) (lf 1007667)) (node (node (lf 46732801155093) (lf 138555109113976) (lf 46732801155093) (lf 46732801155093)) (lf 1080961229026328744) (lf 68725718556701) (lf 141304224751841)) (node (lf 7969822186296669536392) (lf 4094124061) (lf 9445746397715736690848) (lf 3178801)) (node (lf 1351717) (lf 118211393151111) (lf 1117024664621449384) (lf 3309933)))) (node (node (node (node (lf 1089541) (lf 116557896908816) (lf 1089541) (lf 1089541)) (lf 1026919682631049348) (lf 14027432133) (lf 1080994217999302828)) (node (node (lf 112711552966797) (lf 138550679928886) (lf 112711552966797) (lf 112711552966797)) (lf 15906349229) (lf 52232641372183) (lf 1153058409375531192)) (node (lf 117108525670533) (lf 34638307680295) (lf 9298167940976811344076) (lf 3227913)) (node (lf 3394471143134332141580) (lf 139100905971885) (lf 61029942616135) (lf 3227973))) (node (node (node (lf 13221666949) (lf 123155503644696) (lf 13221666949) (lf 13221666949)) (lf 100616656707719) (lf 6375989263) (lf 140203907735783)) (node (node (lf 97316511015053) (lf 136353669906516) (lf 97316511015053) (lf 97316511015053)) (lf 12819226791) (lf 136903762043033) (lf 563017030879117372)) (node (lf 118207768879251) (lf 101717107974313) (lf 123710025162959) (lf 3162395)) (node (lf 14966546575) (lf 12819292335) (lf 1071984270166769830) (lf 3211601))) (node (node (node (lf 13355901063) (lf 131951865233436) (lf 13355901063) (lf 13355901063)) (lf 468400752277372936) (lf 62127843434513) (lf 508967238012370992)) (node (node (lf 1220629) (lf 126459138850916) (lf 1220629) (lf 1220629)) (lf 7583703085) (lf 53332555817045) (lf 140754603065566)) (node (lf 13745439023113) (lf 4094124083) (lf 53332689952801) (lf 3162407)) (node (lf 6509830161) (lf 1459212463857246212) (lf 136904835916005) (lf 3293535))) (node (node (node (lf 92918464454789) (lf 116560312827956) (lf 92918464454789) (lf 92918464454789)) (lf 163831125229612) (lf 1080978823360118928) (lf 67076786634802)) (node (lf 46732801122309) (lf 3557187603) (lf 105181121517887267174711324) (lf 1157564759124410592)) (node (lf 1270064574820999186) (lf 68723570860061) (lf 1876069) (lf 3227955)) (node (lf 55528894308389) (lf 647245) (lf 62129722662957) (lf 3260783)))) (node (node (node (node (lf 4630618117) (lf 126453501706256) (lf 4630618117) (lf 4630618117)) (lf 56628003282983) (lf 13758931085) (lf 69826572574823)) (node (node (lf 113809185431687) (lf 1835104) (lf 113809185431687) (lf 113809185431687)) (lf 3288719399) (lf 51682885550102) (lf 8523833435)) (node (lf 30238247673875) (lf 34088551858214) (lf 69825498701915) (lf 3293453)) (node (lf 6936696433977169445004) (lf 1564735) (lf 56631493189671) (lf 3162439))) (node (node (node (lf 2617319431) (lf 136349643374616) (lf 2617319431) (lf 2617319431)) (lf 127005875298439) (lf 14966989007) (lf 140203907735727)) (node (node (lf 7674638256168252850312) (lf 125358687682646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040583343) (lf 1117015867454570708) (lf 2089087)) (node (lf 100615582834823) (lf 136901614297257) (lf 15101321423) (lf 3326235)) (node (lf 999903581619568790) (lf 4228358193) (lf 62129454243941) (lf 3342673))) (node (node (node (lf 13745036271623) (lf 98967321215016) (lf 13745036271623) (lf 13745036271623)) (lf 128104447385737) (lf 62128917192721) (lf 9445818464107210014928)) (node (node (lf 29139004465171) (lf 139653278580836) (lf 29139004465171) (lf 29139004465171)) (lf 91882494582086001678942224) (lf 53332555767885) (lf 140203706269886)) (node (lf 13745371906056) (lf 8254906427) (lf 53332622835744) (lf 3309863)) (node (lf 15100813469) (lf 116561924366468) (lf 136904835915945) (lf 3195235))) (node (node (node (lf 756688309946753158) (lf 126455917625396) (lf 756688309946753158) (lf 756688309946753158)) (lf 3288703013) (lf 6107619411) (lf 2039989)) (node (lf 86321931657363) (lf 11289668611578937106450) (lf 123709890977949) (lf 3187075)) (node (lf 12550643867) (lf 4094009373) (lf 59930162520101) (lf 3178813)) (node (lf 55528894275589) (lf 1695949) (lf 68726792429613) (lf 3252619)))) (node (node (node (node (lf 9463472261) (lf 139647641436176) (lf 9463472261) (lf 9463472261)) (lf 56628540203047) (lf 1695823) (lf 69826572574767)) (node (node (lf 927837190414786694) (lf 2031736) (lf 927837190414786694) (lf 927837190414786694)) (lf 3154436111) (lf 999917878962077846) (lf 2072701)) (node (lf 47832447000599) (lf 105015777091751) (lf 69825364451415) (lf 3277077)) (node (lf 8117414157133615890572) (lf 8523341879) (lf 468430992672604198) (lf 3293511))) (node (node (node (lf 4764917767) (lf 98966515908636) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 16040714439) (lf 1080995317645164718)) (node (node (lf 3422724115) (lf 138552827412566) (lf 3422724115) (lf 3422724115)) (lf 3288719401) (lf 6376104027) (lf 69826438225983)) (node (lf 14429642899) (lf 136901614280857) (lf 17114587355) (lf 3293473)) (node (lf 18143888220177) (lf 34088887386144) (lf 62129454243881) (lf 3244381))) (node (node (node (lf 22541666230281) (lf 123156577386536) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034123428) (lf 132506252353743) (lf 9445818464106941382832)) (node (node (lf 29139004497941) (lf 139653412798566) (lf 29139004497941) (lf 29139004497941)) (lf 97318390276241) (lf 53332555702301) (lf 141304358969585)) (node (lf 119309428007061) (lf 12819325083) (lf 9445746397716005191888) (lf 3244331)) (node (lf 88521223381137) (lf 56630687883271) (lf 136905372803241) (lf 3211625))) (node (node (node (lf 9887797121270329483268) (lf 1490998) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3020201997) (lf 51132995510293) (lf 1876181)) (node (lf 117108525670547) (lf 33538661720085) (lf 139103322218709) (lf 3252619)) (node (lf 18143888236565) (lf 68723570810925) (lf 59930162274341) (lf 3326269)) (node (lf 99517413531813) (lf 5436448837) (lf 139104396091621) (lf 3309947))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b61ed85190921 0x23be44485bd1115 0x19c478c06d0019 0x82c1c6830a91e7) (w 0x81418548f5821a 0x1a4436248f7821a 0x23ee238849291f3 0x1aa447ec6650901)) (q (w 0x240633286c491ff 0xbac481c0e70605 0x241e2a0849c920b 0x242602c805d000d) (w 0x552485c2b9013d 0x185c361490d823e 0x14dc29683fa921f 0x244e33684929223))) (q (q (w 0xc6248ac0ff0019 0x11c4241491785d6 0x246e09a84a09233 0x247607c81070019) (w 0x247e0ba80fd032d 0x248609581310019 0x8f2491c0df0605 0x1d5211ec2af063e)) (q (w 0x19f447347558fe2 0x76c0b449258cee 0x24a62b5859a924f 0x24ae44f84b5112d) (w 0x18dc15d492d9052 0x24c63fd87a4925f 0x224a499c3b504e5 0x193a49ac8970966)))) (q (q (q (w 0x12b444a49378b7a 0xecc1924939912e 0x24f61d983289277 0x1b0249fc5330941) (w 0x250e24889418cca 0x1b124a2c1ff04e5 0x16e44614947873e 0x1cc63fd87309293)) (q (w 0x20f24a5c7250249 0x21124a6c8510682 0x49a4a7c83f0216 0xa7c18b49518e4a) (w 0x74c0da429f8546 0x254e17583048547 0x21b24aac6d91145 0x255e449810b8216))) (q (q (w 0x1caa4acc5ff0d69 0x19ec43747058e0a 0x1f443d5472b8cfa 0x256e13783f50ec6) (w 0x21b24aec22f0655 0x258644f895f8cee 0x10c621584311285 0x1d9613787090ec9)) (q (w 0x16124a1c22f0649 0xe5c1e249638cd6 0x259e2a2891a92cb 0x1c9a4b4c1d302c5) (w 0x41443747278fee 0xfea4a7c94f0206 0x21aa4b5c4f90a12 0x21624b6c857066a))))) (q (q (q (q (w 0x25b64b6833b0662 0x25be41e83351081 0x1ad2396c7090e59 0x25ce28689718c0a) (w 0x227c4bac4af1129 0x20d42e1883092ef 0x25ee1d5827292f3 0x12124bec5e90d69)) (q (w 0x1a5c362497f88e2 0x260e281855e9303 0x12124c2c4fb07f5 0x1d8c13749878cda) (w 0x76c29c85668ec7 0x262e0bc81b49313 0x324c6c9010925 0x324c7c139025e))) (q (q (w 0x22524c8c137025a 0x1514451499387ca 0x265e33a8892932b 0x324ccc4e10d59) (w 0xc0207dc10901f6 0x2676175899b86ea 0x1a44356499f83de 0x20ac19f886e9343)) (q (w 0x268e1cf8316867f 0x4044d2c0f70019 0x26a61ba89a0934f 0x5aa4d5c1ef0601) (w 0x19b418149ad8202 0xfd449887ea935f 0x251a4d9c6291363 0x26d628d89a30cce)))) (q (q (q (w 0x1d7c4dbc7f70df9 0xe3c13949b9800e 0x26dc3d343898712 0x18a21c7c3f5000e) (w 0x9324dbc6c10742 0x1bec4a549bb803a 0x3237dc0070df2 0xbac180494b827a)) (q (w 0x26fe3fb87a6937b 0x12424e0c6630b05 0x13ec26549c38a36 0xe7c1e249c582f2) (w 0x27263358316938f 0x9ca4e5c2eb062d 0x26121c5c38b0726 0x7bc2c249858a1a))) (q (q (w 0x1c1e3848706939b 0x1c2624086690b01 0x273e08680fd0019 0x92a4e8c6290d85) (w 0x27562e289d383de 0x1aa24ebc4710921 0xe7c4e549d98d22 0x136c076848293b7)) (q (w 0x277e1ba890493bb 0x222a4f0c1cd0aa9 0xfea4f1c8870bd6 0x197c32c84350c12) (w 0xc7e18f86d08c13 0xa2632f82890cad 0x126634784990d9d 0x22924f2c5450d9d)))))) (q (q (q (q (q (w 0xa2430949e78cea 0x10f41f549e98cae 0x125a4f6c6cf13d7 0x26d443f49ef823e) (w 0x17cc35549f18422 0x1aaa4fac37513e7 0x14f425049f78c8e 0x27ee22b855693f3)) (q (w 0x1a4fec0e1107d 0x120a4ffc6ff0dfa 0x1ab2500c3050cda 0x104c3094a0386ea) (w 0x56a502c6590cbe 0x5dc0db4a07839a 0x275e28d89d69413 0x282e44c85eb1139))) (q (q (w 0x1aa2506c7650fe9 0x8c442d4a0f880e 0x21b2509c87f1423 0x8b41394a1581ce) (w 0x28660738952942f 0x226250dc17704e5 0x26e41374a1d879a 0x287e33383029373)) (q (w 0x2886501837501ce 0x28844144a2389b2 0x1d7c1374a2589b2 0x289e1cb86d68ebf) (w 0x28a624186650d51 0xfd2515c6630b01 0x28944af47a78f4e 0xe341c38272945b)))) (q (q (q (w 0x28be33286ac870f 0x19c44504a318902 0x28d60bc84ca9467 0xb4c4ea4a378a7e) (w 0x28e6073830493ab 0x27f251dc6e51139 0x21c14949fd81ce 0x1bdc3858062947b)) (q (w 0x203251fc0070dea 0x20c0cf4a4188ae 0xd860bb83609487 0x1bf637f86fd1211) (w 0x28ca37fc3330651 0x199c3624909945a 0x1202522c9a3145b 0x1bd40034a4789ae))) (q (q (w 0x7340ac46f58dee 0x292626d84828def 0x1b5a525c4db0aa9 0x46c0ac4a4d8766) (w 0x29460bc83fa949f 0xa94314839b1419 0xc6a529c6c10d8a 0x24244494a5585d6)) (q (w 0x1254336831a9213 0x29661ba86aa94af 0x66a52dc0e302b5 0x19d44844a5d82ea) (w 0x297e04380b49213 0xc0c530c6670d59 0x1cbe3fc872e94c7 0x2d2532c26710b5))))) (q (q (q (q (w 0x5d40664a6785c6 0x1b5a535c0ff14d3 0xdec3584a6d875a 0x29c603680b294df) (w 0x29ce4ea89db1115 0x29ce53989db110d 0x8444f889db1105 0x269c0e9816493e3)) (q (w 0x29de076830294eb 0x29d442a4a798702 0x45453c89c314f7 0xbac02883d9092a) (w 0x2254343868908e2 0x26d253eca331212 0x229445989b58422 0x22ca53eca7d0cea))) (q (q (w 0x29fe33a821113b6 0x251c540ca7910a9 0x1a243438a7505d6 0x1a445404a8380a2) (w 0x128453a85131506 0x1a1c3448051026a 0x242453e8a7f05d6 0x1ab253ec87f1466)) (q (w 0x2a061ba8a7f89b2 0x2a041ba89991089 0x1a24343867514ea 0x22cc53c8a7a94eb) (w 0x4cc53a86670d22 0x1a1e34386890cea 0x29f2344c5eb0d51 0x28cc48480510d0e)))) (q (q (q (w 0x29d650686288d0f 0x24c61fa89310f91 0x20c5384a7b8a4e 0xe561ae839494fb) (w 0x5d4540c0710019 0x2a16158809e9507 0x6d2543c1cf1019 0x29f4006892102ea)) (q (w 0x29f621e84350882 0x14454383eb1086 0x2a1e0e381bd1212 0x29f2544c47113b9) (w 0x764544884300a2 0x242444a805107d6 0x2a2e22b85589513 0x227451984d9101a))) (q (q (w 0x2a3e16883c6951b 0x1b7c5438a891519 0x11041f54a878d0e 0x19942484a8980a2) (w 0x211453e880e951b 0x29f60de81c7039e 0x76440782d5078d 0x6ec08a8a569523)) (q (w 0x29f44e583971522 0x84433a88ad07d6 0x2a241ba805107b2 0x2a1c34386df1212) (w 0x4cc49e4a579466 0x242433a888114fb 0x2a2419c887e9513 0x2a1c343890914ae))))))) (q (q (q (q (q (q (w 0x1444f58a8713ce 0x279c257896693cf 0x1a1e4af89090d0e 0xf644eb89f110e1) (w 0x27c445948719146 0x10f4367887110de 0x19d434784af07d6 0x14411c83410cee)) (q (w 0x1a1c48485a90b4e 0x1a144eb897690df 0xca2438c8a307b2 0x21c444949778266) (w 0x12bc1f5843d0d9e 0x14419c86750d1e 0x1a1c48485a90b4e 0x279e348894690e3))) (q (q (w 0x26d444049eb8a36 0x275445649b58cea 0xcfc3398a051152 0x26d445284af0d1e) (w 0x19d434f814b0422 0xcfe33a885d1166 0x215a4daca7310d9 0x19cc50289b51352)) (q (w 0x136434f82110cee 0x8b415786d1067e 0x21c443782710552 0x169c2d489090d0e) (w 0x2754472433f9466 0x19cc43e8a0511ae 0xcfc434869f0cee 0xaa4157822d0da2)))) (q (q (q (w 0x1a1c438886f04e2 0x16a42d382111466 0x1a1e17589aa867f 0x21a4475899f11ad) (w 0x19c4339887d1122 0x1a3c33b83390682 0x27b2437c8cd096a 0xd0411c44998932)) (q (w 0x1b4415784990672 0x1b3a437c05110de 0x24262d488718a72 0x20bc44289ef1169) (w 0xf6436785131212 0x16a44f285a9067e 0x14424c85a9063e 0x21bc45185a90b4e))) (q (q (w 0xc7e2d385a9067e 0x6ec0db844114a1 0x199424244999222 0x24261e4848a90df) (w 0xc7c45186e1112d 0xce44bb431f867e 0x267e27386ac92ef 0x19ac2c149b58702)) (q (w 0x104c32c49ed860a 0x38442049ef8cbe 0x295e273891893e3 0x2740dc4a7381c2) (w 0x2a1e30b86c0813b 0x67a544c4e70905 0x14bc24e4a91810e 0x2a56294849c9527))))) (q (q (q (q (w 0x198254bc1410019 0x20322d2c65d0b4a 0x14e43694a9980be 0x1e363fd878c9537) (w 0x2a7602780510655 0x190254fc1e70615 0x188c4ad4aa1887e 0x19a42cf4aa38c42)) (q (w 0x2a9e0228168954b 0x121a554c6630b35 0x117c2b344878796 0x117c29785669557) (w 0x2abe2828568955b 0x592558c5eb0d55 0x1a3a559c1690042 0xc2a55ac6eb0ba6))) (q (q (w 0x2a9424a4ab78206 0x2ae625384a0954b 0x8601080230615 0x226a55dc1770335) (w 0x1c1c0034abd8b82 0x17242e388d08e0f 0x2b0611b832a957f 0x25ea561c0990375)) (q (w 0x139c358497b8762 0x2b1e2248566958b 0xcaa564c2b3064d 0x1672565c329055e) (w 0x14c42504acd8ad6 0x8441cb8324959f 0xd8c54f4ad18d8e 0x2b4e30a86d6953f)))) (q (q (q (w 0x2b5616982d11031 0xebc19282b10375 0x2b664bd832895af 0xb9a56dc56b0b3d) (w 0x1240584287850e 0x144c2b142e7808a 0x2b7e1e4803095bb 0x1b0a570c0ed1511)) (q (w 0xdec4204ae38d22 0xdec4264ae5911e 0xdec4214ae791ba 0x1b4a575c8a115d3) (w 0x26fc3c74aed872e 0x17c44dfc3d107ea 0x172444e4aef8bd6 0x29b449986d295e3))) (q (q (w 0xeb43694af38c5e 0xa2c1064af584e6 0x1114485420d8052 0x242e0248a848517) (w 0x1262542c33114f9 0x138c243449983ae 0x10c62908430890f 0x1a381c703000d)) (q (w 0x1c0400346f98df2 0x1c063ad826e800f 0x9ba3adc75d04dd 0x1dbc17b426f8ec2) (w 0x1d863b882f68ebb 0xbda3b6c76d05ed 0x1dd417b476f8ee6 0x1dc63d183f485ef)))))) (q (q (q (q (q (w 0xfd23b9c7a507e9 0x1eac1fa47758f52 0xfd63d683f48f47 0x15b223dc7b908f5) (w 0x1f742b647a58fb2 0x1eae3eb856c8f53 0x15b23d6c7db0ad9 0x1ff434e456d8faa)) (q (w 0x1f56400869c8f73 0x1e0234ec7ff0d39 0x1fe43a747818ff2 0x1e5e3fc87968e9f) (w 0x1c023e3c7f90f8d 0x1fe43b847018ff2 0x11ee3fc847a8ee3 0x1d122b6c7f90ad9))) (q (q (w 0x1fec3bc47458ff6 0x1ef63fd87bc8ef3 0x1be23ebc7fb0fc5 0x1fec3ad46f98ff6) (w 0x1db63fd876c8eb7 0x1eaa3b9c7fb0ee5 0x1fdc38747ab8ff6 0x1c763fb871c8e1f)) (q (w 0x1d4a3a3c7f70e8d 0x1fdc3c747538fee 0x1e6e3fb879a8f1f 0x1e923aec7f70eb9) (w 0x1fc43a447a58fee 0x1f663f887ee8e93 0x1e723c8c7f10f21 0x1fc43d9479d8fe2)))) (q (q (q (w 0x1e3f880068f67 0x1dd2137c7f104dd 0x1f4438847758fe2 0x1c5e3e887168e23) (w 0x1c8238cc7d10e31 0x1f4439a47218fa2 0x1cfe3e8873e8e6b 0x1e7a3c9c7d10f25)) (q (w 0x1f443da479f8fa2 0x1f0e3e887c28f6b 0x1c0a3e7c7d10f9d 0x1f443d147038fa2) (w 0x1e1e3c487868f47 0x1cda3a6c7890e99 0x1e243ac47378f12 0x1c4e3c487128eb3))) (q (q (w 0x1dfa391c7890e45 0x1e243a0477f8f12 0xbde3c482f68e83 0x27b23c4c66b0609) (w 0x7bc2c447d183de 0x7bc4b183008fb7 0xdcc1ba88528fbb 0x1fbe2e388988fc7)) (q (w 0x1fc617782ed1371 0x1fde183830303da 0x2b323fcc2310b61 0xc0a3fdc61715a2) (w 0xdcc1e347fd85d6 0x9ec203895a8fff 0xf12400c5830b0a 0x170c445496385aa))))) (q (q (q (q (w 0x170c44c49ed910e 0x22a42e188ac95a3 0x2be622f855e95ef 0x199c4d54afb8a6a) (w 0xb9c1954afd9562 0x1a644a342e78292 0x7c43c583ce95ff 0x2c062c185810ee2)) (q (w 0x836185820d033d 0x2c0e2c186630d51 0x2c1623a8473071d 0x2c12583c4510ab1) (w 0x144c2524b0980b2 0x2c364c383029617 0x2c3e10b821d1371 0x27fa588c6150c99))) (q (q (w 0x86c2ce4b13822e 0x260628b8980962b 0x2c5e225845107e9 0x56a58cc0c302dd) (w 0x86c5664b1b81ba 0x1c3948128963b 0x1d6c3c183a6963f 0x56418a824e9643)) (q (w 0x2c9617889b89647 0x2712593c2d3078d 0x4fc06649c58a7a 0x2cae07e81751653) (w 0x2c7a596c083001a 0x93c07280d5007a 0x2c22597c15b02b2 0x3840ad848300ba)))) (q (q (q (w 0x25c1fd4b0989b6 0x1e8c3f385fc812f 0x86458284809663 0x94412781f10afe) (w 0x35408d87069667 0x2cd60ad815901ca 0x2cde08b80d502a9 0x2cd402e80590e0d)) (q (w 0xbcc18c4b39966e 0x234a59ec1171677 0x120259fc5c90b8a 0x145c2aa4b41899e) (w 0x8a41254b43899e 0x15143694b458af2 0x2d26266897c968f 0xc625a5c5790cdd))) (q (q (w 0x15d43374b4d8cda 0xe14137877a969f 0x2c1e26b8b0696a3 0xf3a5a9c0070e3d) (w 0x2d562c0858303e2 0x2d5e08b80d102a9 0xe7459186fd0ebd 0xddc1e283990dfb)) (q (w 0x167a5abcb57078e 0x3443814b598436 0x15ac30b859a96b7 0x2c24225855896bb) (w 0x19425afcb0709b6 0x199c18b4b618afe 0x24c04380b096c7 0x2d9e216864a96cb)))))))) (q (q (q (q (q (q (q (w 0x1562589c11b1625 0x1a445584b6989b2 0xd443b28b1696d7 0x1ac435485590d26) (w 0x17ac26c8b0296db 0x82c20c829296df 0x9cc1fd810d033e 0x5e40bb800d165a)) (q (w 0x6dc049809b0132 0x1d8a596cb2b0376 0x92c337821305e2 0x1204381857f0aea) (w 0x11cc263805d00b2 0x15642258b171666 0x2cce2f78b070aaa 0xfd4327842d0aad))) (q (q (w 0x1a4c5804b71962e 0x82c0184b018cc6 0x9cc06783c90106 0x5dc2418481001a) (w 0x6dc58280930132 0x15402e80590376 0x2cbc595814703aa 0x144c22b844b103a)) (q (w 0x2dce44785550ab2 0x92c2c1856b0451 0x16413485ef03d6 0x1d643bf8b2f070a) (w 0xbe45b984cf16e2 0x1dfe5af8853160e 0x133c36a8b331621 0x2ce44758b710a8a)))) (q (q (q (w 0xd343bf839f166e 0xf1c1e28b07072e 0x2db23bfc8d5039a 0x7ac32683c5054a) (w 0x2c4626c8b6f0bd6 0xa1c00680cf15bd 0xaac04984830902 0x2cb40dd8b05015e)) (q (w 0x75402a805d00b2 0x221c5978b2b028e 0x15542898643047e 0x2c244258457102a) (w 0xd8c2ac84510896 0x2be1e28397078e 0xde40578b370df9 0x2c441e383c506d2))) (q (q (w 0x2be3bf84d9039a 0x1d945b684d116e1 0xda41bc8451054a 0xf1c1e286510c9a) (w 0x22c445485eb039a 0x152416986f3015e 0x2be59f867d0c86 0x9442c4805d079d)) (q (w 0x1d941a688f8850f 0xa941e246fd8c5a 0x15ac14381eb0dfa 0x1dcc3c587eb16aa) (w 0x15442a58b710ee2 0x2c0455886a909a2 0x1944326844b08a2 0x150c24f46fd8bd6))))) (q (q (q (q (w 0x2b7e34a86ac8eff 0x1bf444c4b0186de 0x2bc23e82d31142 0x2c42057cb3f0cfa) (w 0x22fc16986fd039a 0x19f459f80af116e 0x4fc0a2800c815f 0x1bf60a48a96827f)) (q (w 0x2a5e14c829b0d85 0x2c4614c829b0d8d 0x932596c7730f5d 0x2cbe02c8159007a) (w 0x1b4a596cb2d08b9 0x2cde36d8b338766 0x2ce63b887e10bf5 0x2d8c54b4b5584f6))) (q (q (w 0x16225afc299052e 0x9ec2fd4b638036 0xf3c383879496db 0x1b3a5b8c01b16df) (w 0x91c18d4b738db6 0x6c0ad4b7582b2 0xd4c3ae875e96ef 0x2dee335859e96f3)) (q (w 0xc725bec67d1141 0x19ba5bfc299052e 0x9e43584b818ad6 0x1c225c2c5f71707) (w 0x11725c3c5f50796 0x2b7a5c4c7630f6a 0x28ac3544b8b86d2 0x2e225c6c5f507fe)))) (q (q (q (w 0x2e2c2ac8b8d0846 0x2e160e68b85057e 0x2e125a9cb5301e9 0x27845be80af05a2) (w 0x2e2601f859e970b 0x2e3e14d82971599 0x2e4602e80e502b5 0x2c125c9c56b0b05)) (q (w 0x2e5624184890796 0x109c5cbc42d0b35 0x2dde02e8b769733 0x2d1a5c4c03d1711) (w 0x15144754b9b8766 0x2e7e2b58580973b 0x11725b1c1f116c5 0x16225d0c3f307e2))) (q (q (w 0x2d525d1c4050816 0x1fac4e84ba58816 0x198c4ad87730736 0x27465d185831726) (w 0x2e9e5b687650fd1 0x2ea61cd86990d89 0x16025d5c47f16e1 0x1a0c4584bad8816)) (q (w 0x1e3c3df84ee975f 0x11fc5d583cf01a2 0xbcc5d5858481a3 0x2cbc5ba81550cd6) (w 0x15ac5c44b759746 0x2d1e36d8b469757 0x1b025d8c3990ebd 0x2ece28e8557084a)))))) (q (q (q (q (q (w 0x2ed62fb82790d55 0x2f407a87710e35 0x9240f8815902b6 0x2ee61cd83c2976f) (w 0x2edc4e8895b0d4e 0x136417c81cd1766 0x2a5c27084d109ba 0x19ba4e8c691176a)) (q (w 0x2ede3508bb58aee 0x22425ddca2b0d55 0x16a44554bbd8a8a 0xcb434186d7094a) (w 0x2eda5dfc8a310fe 0xda41e18bbb06a6 0x136426e83cf0e02 0x1c6c38f847b0f22))) (q (q (w 0x5640ad80bd01ea 0x9240f881cd057e 0x138426882f904ee 0x2f45a940f589b2) (w 0x2f0611b889a88f7 0xda41e18397177d 0xf0c3538588977f 0x1e0c3c583a7079e)) (q (w 0xcb25e1c75b0e02 0x237c37784490b4a 0x2ef42a2855711ca 0x1a7c2a48bbf0a26) (w 0x16961b483c3072e 0x1a5435585e91702 0x31c0628bc306d2 0x136426e80af163e)))) (q (q (q (w 0x2efe08a81cd165e 0x8a43ab87050251 0x2ddc12685850ad6 0x2cbc5df800300ba) (w 0x17a42d24bbf839a 0xda434a81470d56 0x169626c84dd1786 0x2f0c2d286951701)) (q (w 0x2d4c06080bf10fe 0x2efc0ac815500ba 0x138426e80af05f2 0x3060e68b2f09b2) (w 0x91c3358399062d 0x1c0c0ad85850ec6 0xb1c15f847b16de 0x1a9c1e14247822e))) (q (q (w 0x2ddc1268589062a 0x3045ba824700ba 0x73415f82c7165e 0x274426e82bd05f2) (w 0x2df407a84d909c2 0x30644c80af170a 0x93207ac059149d 0x31c24142478032)) (q (w 0x101c1fa447b81aa 0x274613d8b828b4b 0x1d6c3c18bb3074d 0xf141a68a4f92b6) (w 0x18bc3794b2f878e 0x8ec5b7c6d30dae 0x228c43f832d1782 0x144c53d842715b6))))) (q (q (q (q (w 0x8ec31786d696eb 0x151443f832d1782 0x2e0e34188b296ef 0x2b6c5c18b771139) (w 0x2dd42ab8b2d0842 0xa74127805f16eb 0x45459782950742 0xf141cb823f0a92)) (q (w 0xa740a38b74965f 0x21fc52782950742 0x1524597815900be 0xf141a68397047e) (w 0x1a941e383790d3e 0x293e1e384dd09a2 0x2cbe0f8805d04a1 0x2dd625f8ba10aad))) (q (q (w 0xfbc20085270aad 0x1ecc3e18b7509de 0x1ddc3bd877d0f8e 0x293c5be44ef870a) (w 0x45c121831a8a4f 0x1e2c381828705e6 0xde459787010ec6 0x3423bbc4dd0d4e)) (q (w 0x1e340aa87af16ea 0x16245d18287062a 0x2cbc0f582830496 0x2d5c27740d181ea) (w 0xe7c02f877701a2 0x149c07a8b23073a 0xf1c1e2834d05f2 0xa1e26c8b7c81a3)))) (q (q (q (w 0x34605780c101a2 0x342277c67d175d 0x51c19640d1839a 0x3544ff87b08a4f) (w 0x16402f8b9508ba 0xffc20187088eef 0x131c2bf86a88e13 0x27fc58287a70902)) (q (w 0x944127847b007a 0x108c5c8877702b2 0xa740f58b5088f7 0xf14128824f069a) (w 0x11ec3bb8b09078e 0x15642aa87090846 0x244053447b9722 0x29e2bf86b08123))) (q (q (w 0x2dda3bbc51d0d89 0x2e0c44e887f028e 0xe841ce829d159a 0xe5c3ad8295054a) (w 0xf1c1e28b8b06f2 0x11743d780c1047e 0x15642aa8423171a 0x1dee02f80af01a2)) (q (w 0xa743af87270251 0xf41e28b8b1646 0x5640ad80bd049e 0x3043bd825103d6) (w 0x1b0a277c4ef01a2 0x18d4367477b8d32 0x2bc17c847a8f63 0x2be27780d10182))))))) (q (q (q (q (q (q (w 0x30604d84630169 0x118c31883e5088d 0x2ba068c5430136 0x23fa057c899039a) (w 0x17e2223c3ff0806 0x26e223dc7a30fce 0x100c4ad44ef86f2 0x22543f780ae8f67)) (q (w 0x1f1e1b48bb8815f 0x293e15f82c70ec5 0x16b2584c3a10789 0x227a5abc633046a) (w 0xe9c1e140af815e 0x2dde4bd86d296eb 0x13225c1cba912b5 0x11cc24041818302))) (q (q (w 0x2c74214859e970b 0x2e3610d856b0b76 0x2e8608a83d9093d 0x2bd25d7c62f0d9d) (w 0x2ee636986cf056e 0x1e8a057c677015d 0x1e9a5dfc51d0a2e 0x2d025e0c51d0a2e)) (q (w 0x51c49e4b4188e6 0x2c8e59183c49787 0x15625e2c4d90aa9 0x13842aa4bc788a6) (w 0x4541ec84a49793 0x2f3616e80b49797 0x67a5e7c6930d51 0xadc31f4bd18a1a)))) (q (q (q (w 0x1b025e9c6d30d9e 0x18d44f44bd58d22 0x2f66044819e97af 0x2f6e16e80990169) (w 0xf125eec57b0901 0xb6c1394bdf971e 0x196c5368be185c2 0x2e665cc855697c7)) (q (w 0xf825f1c62f17c5 0x1e4c3f34be58082 0x6c5f3c5f907a2 0x23fa5f4c4830506) (w 0xc5a47fc5f50796 0xc6a5f5c39d043e 0x1c0c5898bed8442 0x166a5f7c7630ebe))) (q (q (w 0x2e645f8c4250842 0x2f8e2ea8be29733 0x2fce05b801f0169 0xc9a5fac2cd078d) (w 0x14ec24e4bf78456 0x2fee14081f897f3 0x2ff61e680e50911 0x1adc2d5831f0b59)) (q (w 0x168c21f83ec97ff 0x13f427983fa9803 0x1c043f085f89807 0x301e0e38a4a980b) (w 0x6dc0da82b5013d 0x30261fc852d013f 0x1932605c61717a9 0x1140064c0d8bd6))))) (q (q (q (q (w 0x30460ba800c981f 0xfb2609c4cd0ac5 0x128c2978c15808e 0x4d449f4c178942) (w 0x1140b34c19895a 0x17ac3584c1b8656 0x4ec2504c1d86ea 0x3086036816a983f)) (q (w 0x303e5598c0f02d1 0x128c250843d07d9 0x309609881689847 0x5aa613c6170d8d) (w 0xf42614c1650086 0xf8a615c6f50f16 0xcfc2d64c2d8852 0x1b40b0433f8b56))) (q (q (w 0xadc5644c2f8202 0x30c60a1800c9593 0x13411d4c33827a 0x173e2e7833e986b) (w 0x10ca61bc61d0d81 0x52425144318862 0x30e60a1832a8867 0x66261dc2d50c9d)) (q (w 0xf1a0d2c1a50356 0x2c920d5c37913a2 0xc7418c8b3d043e 0x12fc2628482964b) (w 0x30f608f8494898b 0x26b261fc37515f9 0x7340aa49ad80e2 0x38426d84889883)))) (q (q (q (w 0x27de4fb86c29887 0x6ea622c51b180d 0x1ee2623c6d50572 0x11ac2b24c4984de) (w 0x2682626c6e91897 0x259a627c37b09ce 0x117c1fd4c518952 0x315629a86d498a7)) (q (w 0x315e31a85470da9 0x10f6250843d0945 0x58249fc4ab127d 0xf0a62cc1d900e6) (w 0xb441e24c5b86ea 0x317e1cf86c298bb 0x318624e804f0941 0xc62631c1d70ac5))) (q (q (w 0x319e1758c65873e 0xc62634c3730605 0xbac3374c6b8cce 0x4bc07c80cc98db) (w 0x31c6298855e98df 0x132a308c2910c21 0xe7c1e04c738a52 0x31de29584ca98eb)) (q (w 0x15824f9c37913e5 0x319a63cc50503ae 0xb4c3274c7b823e 0x31fe1ba86b098fb) (w 0x320623480890171 0x162a4acc39112b1 0x8fc2f14c8383ce 0x32160e383c28bc7)))))) (q (q (q (q (q (w 0x4d40b14c87872e 0x322e1f6849c9913 0xcb2646c4d90901 0x4dc60d4c8f872e) (w 0x32460f081649837 0xcb2649c5e90ca1 0x1441f64c958766 0x3266118832a992f)) (q (w 0x58264dc1db02c9 0x1d4c1144c9d83c2 0xfdc22f8bd6993f 0x244c18d4bd78dc6) (w 0xe1c1d683609943 0xb8c16e836184e6 0x3296080800c9947 0xc6c1cc80bd1371))) (q (q (w 0x1902653c31717d6 0xb6c32c42ad855a 0x32a635a838b0c66 0xfd2655c4710929) (w 0x256a656c40b097e 0x88a657c3a3074a 0x32c62cd859f0542 0x1c1a659c1510aad)) (q (w 0x28c265ac0db01de 0x13d46394cb789b2 0x32e64bd86d098e7 0x97265dc35b04e5) (w 0xc0a00fc029003e 0x4c44b440298fe2 0x1a441c0899884bb 0x25a61bf86ac8fe3)))) (q (q (q (w 0x1bea4ccc4b702c9 0xc1c17582ef003a 0x1fe265ec47f0606 0xa046024cbf8ba2) (w 0x1ab4355840b176e 0x32d426387d49983 0x165c337830311f6 0xa043584cc388e2)) (q (w 0xfd43b184e3198b 0x3bc06d8cb50e06 0x109c66183030602 0x32ac2cb866f098e) (w 0x3122661c8fb08e2 0x131c661837106ea 0x32ac23885970cde 0x111431f4c4991f6))) (q (q (w 0x3314180463f8572 0x10424a4cc386fe 0xf8a663c1230636 0x146c4c64cc98842) (w 0x1e8c34e498d873e 0x25de1cb89769997 0x2572666c4cd1341 0xdec1e14ccf8292)) (q (w 0xc92669c1c119a3 0x124a66ac22b075e 0x1ed43f949419282 0x1b045d9862908ba) (w 0x7342ab85550802 0x17c0ad4cd78a36 0xd1e11f834699b3 0x246266dc62f0da1))))) (q (q (q (q (w 0x17e43554cdd89b2 0x16b421f83ea99bf 0x4dc035816099c3 0x339667087f899c7) (w 0x1a3a673c62f17fd 0xd8c4be4ce9896a 0x106c148860e92fb 0x242606789088c1f)) (q (w 0x19ba21bc4370ad1 0x146c4f04ceb8d2e 0x33b60a181ba93c3 0x339a677c4490aad) (w 0xd8c5a44ce78ba6 0x33c630386b49693 0x7960f2846b0acd 0x1842679c5e90cad))) (q (q (w 0x1b6c66d46118836 0x2bee3718afa99eb 0x2eaa56dc5b915b5 0xcd46714bab8b72) (w 0x2d762db8b5c99c7 0x23fa67bc5b91725 0x2c61148ff89c6 0x32a62ea8ca899f3)) (q (w 0x1de03b800900f1 0x2e1a03cc5bb1639 0x10043844b1d89c6 0x111e27184468e13) (w 0x2e1e2e085c7119d 0xfd267dc1ef12a5 0x273267ec4cf09ae 0x3745ad49cd8ad6)))) (q (q (q (w 0x2566283895881bb 0x20a25adcabd10b5 0x183c0cf4cff9532 0x14d4367460f8d6a) (w 0x2e244dc4d018c72 0xc0414c834d017a 0x272c18d824b060a 0xc02681c21b05d6)) (q (w 0xbac681824b04f2 0x441824d038436 0x18aa681c2eb1a06 0x34163f6875f0bde) (w 0x932683c1f70609 0x1b3a684c21d00b2 0x1b8c6254d0b8dba 0x11e408c84949897))) (q (q (w 0x343e25c85629a1b 0x34461a6834f062d 0xa644e4c9c90b39 0x47c0ab4d138536) (w 0x13d428183fa9a2b 0x14c425681e49a2f 0x223c54288ea83cb 0x124a68cc87b1072)) (q (w 0x8bc1314d1b8232 0x240894d1d80d6 0xf6c1c741138016 0x23ec24881191a3f) (w 0x1dcc3e485249a43 0x34962f685809a47 0x349e1fa84d30901 0xc6a694c7071856))))))))) (q (q (q (q (q (q (q (q (w 0x1202695c12105e6 0x13ba696c4e3141e 0x120c24086ad0036 0x1bd438d80f089df) (w 0x34c619d89989a5f 0x7f2699c27703f9 0x41c6104d358e86 0x4bc07c81649843)) (q (w 0x328608f8ca09a6f 0x1b5a69ccad11139 0x27045584d3b8c76 0x34fe095800c9a7b) (w 0x158a6a0c4571139 0x48c6974437886e 0x12926a1c11f0242 0x14142b24d458a62))) (q (q (w 0xa843274d4788ca 0x199461b4d49852e 0x352e07387d0986f 0x192c327827b1661) (w 0x353e1bc86ac9a9b 0x2725fac1c917e9 0xa3465d409d876a 0xa8c0cc819b056a)) (q (w 0xf4093428d836e 0x127a151c319062e 0x127a15ac04d00a2 0x256a65dc043008e) (w 0x16142c184070bde 0x1a5c28f86c09aa3 0x355663586c29aa7 0x256a6abc7a107c5)))) (q (q (q (w 0x240a6acc51f0a42 0x11841fd4d5b85da 0x1b745994d5d88ce 0x155c20085549abf) (w 0x175c2ee88ce9ac3 0x1c0c3ab82249ac7 0x20e419a888e9acb 0x2cb4166895a9acf)) (q (w 0x8c42e885ac859b 0x35ae65a83f49ad3 0x27342c184070bf5 0x1c2a6b6c1ef0ad6) (w 0x1c0c3a54d6f8dea 0x1cc0b44d7183f6 0x1d4c1114d7383be 0x14843634d758ebe))) (q (q (w 0x2e542618cca9aef 0x146c3634b958cde 0xe3a3dcc66f0f72 0xe645274ccb8842) (w 0x2f226bcc3c3078e 0x19ac2ce4d7b838e 0x7bc1824d7d8636 0x994011825e9aff)) (q (w 0x39c06f88449b03 0xa44147819e9b07 0x2b2e1988aca851f 0x32ee09c8cbb02c5) (w 0x36163b887bb09d1 0xc0418180191ae1 0x2b8c15089ca9b0f 0x138c2698caf12b6))))) (q (q (q (q (w 0x192a6c4c37f06da 0x362e30e86c10846 0x47400982770051 0x36360aa815b060e) (w 0x363e11983e90b61 0x1e9a6c8c0bd1a5d 0x18a26c9c5190a2a 0x3b45314d958536)) (q (w 0x25ec36b4d9789ce 0x29de1b98a769b33 0x366e175811f0631 0xf8a6cec5cd0b59) (w 0xcaa6cfc7a70f36 0x32c0b54da18276 0x86c4e540cb82d2 0x3696348890e9b47))) (q (q (w 0x256a6d3c0e702ad 0x86c6504da98be6 0x36ae10d824e9943 0x30d61938c350651) (w 0x256a084c10902d5 0xf642d74dad897e 0x355e3838d569b5f 0x36c618d866d1879)) (q (w 0x124a6d9c10102c1 0x4dc1f54db58242 0x1360268aa69b6f 0x1252553c13b02d1) (w 0x108c1c74db98df6 0x47c5a68c3c9b77 0x36f625583ea969b 0xc926dfc133124d)))) (q (q (q (w 0x370e19a8dc18266 0x2b6c6e2c48f0639 0x9f414185829b8f 0x372e09a81609b93) (w 0x37361b283710ec9 0x373e17682ef161d 0x2dee10d8b7b1345 0xda46e8c37912b5)) (q (w 0x254637c89509ba7 0x35bc0304dd585e6 0xf7c0918aa49adf 0x375e13e83c6954b) (w 0x1d7a6ecc1cd0789 0x134c3544ddb8e8e 0xecc54d4ddd8d26 0x86c6e38ca09537))) (q (q (w 0x128c60a81629943 0x371e06d86fa982b 0xe7c5bd8dc51489 0x186c4ad4dc58436) (w 0x378634886aa9bbf 0x2a8a6f1c39f1b49 0x11c42404de589a2 0x37a602583ec9bcf)) (q (w 0x37ae07180d317dd 0x1b026f6c2ed0601 0x15826f7c51d0c42 0x1c0a6f8c533094e) (w 0x14046f84df39756 0x37d62698b849be3 0x9426fbc5990499 0x32c26fcc1eb058e)))))) (q (q (q (q (q (w 0x15ac5d5848f023e 0x29ae09e8a6a9bf7 0x37f608c80d502ad 0x37fe0f883cd0b09) (w 0x874700c3df15b5 0x38160738b0c9c07 0x19ba703c39b0ef5 0x30dc2484e098eba)) (q (w 0x8644ff4c378842 0xb4c3284e0b8ebe 0x383e16983c09c1b 0x384634984bf0d51) (w 0x384e47d814d1231 0x15542ab84d1162d 0x46408e87069c2b 0x1a541b686aa9c2f))) (q (q (w 0x386e2bf83009c33 0x256a70ec32f0651 0xb3c1e04e1f84f2 0x25fa711c3791c43) (w 0x73462d4e258792 0x47400a87069c4f 0xd62714c15b0232 0xdc6d84e2b82de)) (q (w 0x5c26d8c11f0072 0x1d6c3a8417186aa 0x38be20086509c5b 0x192a718c3970785) (w 0x38ce2f886a90802 0x89271ac5eb0c95 0x51c55c4e2d9c5a 0xe841cd87629c6f)))) (q (q (q (w 0x185c554890e9c73 0x38ee5d58caa9553 0xfd271ec4711a59 0x84418e4e3f8852) (w 0x390e0818d309c83 0x2a1c722c6630b39 0x86c6954a878c2e 0x39260388db29c8f)) (q (w 0x272a5e3c4dd178d 0x39361e08e4b8482 0x2a92727c4b702d1 0xa942ce4aa58442) (w 0x15145b74e51853a 0xa8c00387289ca7 0x15ac681824c9cab 0x73c62e4d0383de))) (q (q (w 0x29dc33689dc98bb 0x395e26c89a093bb 0x27fa12ec4b704b9 0x10a43274e5981de) (w 0x1e6466483e31cb7 0x124408c811d0df2 0x55a72ec47111f6 0x93a72fc059023a)) (q (w 0xf8c01c8e618082 0x1e6470b84951cc7 0x396a732c77307ea 0x108c3274e678842) (w 0x13147328e69885a 0x1b1c30f8b509cd7 0x397441d8ba911f2 0x187c6ac4e6d8782))))) (q (q (q (q (w 0x20ec2768ae306d2 0x39a43b88e650f76 0x12142028e6d098a 0xb4c1e084710906) (w 0x39be0e489629cdb 0x38e2738c093100d 0x3642739c3c706ee 0x23ec2488e75807e)) (q (w 0x17bc6ac4e7788e2 0x1afc327864d0e12 0x32aa73cc39b0742 0x1e6c0788e63017a) (w 0x39ee1fa87a70e46 0x39f600881f104a1 0x12142028e6b1cb9 0x2d1272ec4710906))) (q (q (w 0x1a5c6a9866f0c3e 0x1be43b98759018a 0xfc73187990f42 0x2d1461b8e5a968b) (w 0x14e46af4b458922 0x1dcc2698839186f 0x20ec7338e630f32 0x101447d8491168a)) (q (w 0x12141e68e5d0906 0x388c7364e5b88e2 0xf3472e883b1cf2 0x39a43b887bb09da) (w 0x1314242840505a6 0x1492733c4710906 0x1dd43e68e670d6e 0x20bc72d84c51cd2)))) (q (q (q (w 0x120c20282d31cba 0x396e2388485079a 0xf02733cd9f0929 0x267a0c2c3c5030a) (w 0x109c24a499f86f6 0x1b4a736c8fb1cd7 0x9f43b14e798dba 0x944381829d069a)) (q (w 0x4741e283c7049e 0x7f273fc14d029e 0x93c12581531bae 0x3a0661584809baf) (w 0x24dc3268403195a 0x1c1c3a58dd70b32 0x125473483df0e06 0x3942388e7f11f6))) (q (q (w 0x125249bc2d301aa 0x3a0e70b870707be 0x3a1622385f10ca1 0xfd41e884bf1709) (w 0xd46554e878f2a 0x87610e83df049e 0x6ec02482b10475 0xac60eb8c950766)) (q (w 0x26fc3c98e391aed 0xd3c1e04e8987a2 0x1602745c76f06a6 0x1e9c1e58481195a) (w 0x23ec24a8427098e 0x35407284711cfe 0x1c0c4ff8e8b0cde 0x35407284711d06))))))) (q (q (q (q (q (q (w 0x33da746c56b043a 0xe140fc866f0d46 0x37243a5877d1d16 0xf141e38703069a) (w 0x1a8e2b5814d1756 0x2eb61e58bad0901 0x3a3e4208c9510a9 0x2b3456d84290c55)) (q (w 0x1fd45b68cf70482 0x2ea2748cb8f0fd2 0x18843b183f50a3e 0x2db467b8241159a) (w 0x3a0c38187e91d22 0x3a4e70182bf058e 0x1e9c1e1814d1cd9 0xda433784d306a6))) (q (q (w 0x27fc3b186951716 0x35407284710e06 0x1e541e88d269cdb 0x3a56261866e9a4f) (w 0x1c0c3e28e8b09da 0xf6c5cb4e979d06 0x11c474183f51a42 0x256c2fb8cf6972f)) (q (w 0x2a8a121c2170486 0x90c566824b03d6 0x15ac348866f05ea 0x23ec24a84271a46) (w 0x134c5cb81191bfa 0x90e701856b08e2 0x2f52158c5390561 0x14842488e998852)))) (q (q (q (w 0x38ee1ef8e3a9d37 0x33da74ec1c900c5 0x924262842716aa 0x4646fe88fb092a) (w 0xf3424184051d26 0x19ba74fc471090a 0x33dc40086a105ea 0x23ec24a8249084e)) (q (w 0x134c5cb81191bfa 0x10142b58e031d3e 0x11c424283cd0906 0x135474b4249857e) (w 0x13b274bc471172e 0x70474fc7750f82 0x23ec0aa8e69098a 0x13b2750ce970232))) (q (q (w 0x124470b84c50f8a 0x120c2428405092a 0xfcc2764ea388e2 0xa7435283c09d4b) (w 0x1d4474582290cde 0x4742bc86f90e06 0x37f40ab824f04a2 0xf8a753c3cd08e2)) (q (w 0x1aaa754c4ed07e6 0x8a434a824d0afe 0x1be438187510ec6 0x55c0ad811d077a) (w 0xafc16383cd1bfa 0x1f147548ea29d57 0x47470b81c10f42 0x1214202815702b6))))) (q (q (q (q (w 0x3a5a754c4710906 0x121420282f91bfa 0x15a26fec4710906 0x3a5e54c846b03ba) (w 0x90c45086e91bfa 0x101426686430492 0x123425c83cd0906 0x225c23e814b0d0a)) (q (w 0x380c2b58471090a 0xb4c1218ea09bfb 0x15ac7018dfd113a 0xf34241840505f2) (w 0x3a5a121c471090a 0x13344508ea90dd2 0x37f644b84710906 0x14e42488e991145))) (q (q (w 0x2a6423585610a26 0x13342388e651d4e 0x2a6626983cd080a 0x14b429b808907f5) (w 0x11ac2b080b91ccb 0xb44755880d00aa 0x210c0eb8a99057a 0x120c2668dfd14ae)) (q (w 0x1a1424684b9079a 0x121444b847d0296 0xb4c72e4a9988e2 0xbe41218a99113a) (w 0x90e2388485079a 0xe9c331856b19ad 0xd341c282691b92 0x2a660e68dd9078e)))) (q (q (q (w 0x155c66bccc90921 0x101454c82491b26 0x17c24184db09b2 0x385c3d089ff02b6) (w 0x1c0c3be86f90f06 0x7340aa811d0232 0x17e2388485079a 0xb4c72e88ed19f9)) (q (w 0x7340aa8e1700be 0x11c424283cd0906 0x90e17c824300bf 0x55408c811d172d) (w 0x121420281c109aa 0x312a124c4710906 0x90c42d4a998a72 0xafc7368e928487))) (q (q (w 0x2eb474682d3058e 0x2e5e238856b1c06 0x90c06a80e505f2 0x125402c8e609bfb) (w 0x398a72ece170e0e 0x11c447d8495084e 0x11c472e87a11cfe 0x2372730c0d501ca)) (q (w 0x1b8c36a4e8d8cfa 0x18bc29c8e938766 0x33d274bc88f11d6 0x19f474b4e998766) (w 0x3a644624e979d1a 0x3a5c44288cb119a 0x3a663af8ba91d2f 0x1484750cd950ef5)))))) (q (q (q (q (q (w 0x3a5c753c75f1c72 0x27fc38187f51d32 0x190c06a80e50e0e 0x1d7a74cc2bf058e) (w 0x1b0a750c7ed1d42 0xfd46ca8bad0cc6 0x2eb43b94ea98fea 0x18a41ac87eb0cd6)) (q (w 0x1d940b7877b0d32 0x147c0b7cea90e6e 0x109c1dd83bd1d2e 0x16447d849502b2) (w 0x3842388e99023a 0xafc163864301aa 0xda43554e979cc2 0x1d7c12686630aee))) (q (q (w 0x1be43a882291cda 0x3940a7811d13fe 0x3a6615f82c701aa 0x1e9c3af84d31715) (w 0x134c34986ac9d53 0x5be0b78d229d57 0x5641dd83bd1d56 0x109c6ab8ead80b2)) (q (w 0x2c7474c88fb092a 0x39407084711d2e 0xafc163864301aa 0x2c7474c4e979cc2) (w 0x239429c8d5f11c6 0xb4c5d488c71116 0x4743818e7f149e 0x3abe06a80e511f6)))) (q (q (q (w 0x3984169867d11c5 0x3ac61218dfd1d2e 0x3540728e991cfd 0x3ab44ff4e99963a) (w 0xb4c16382bf1d52 0x3a6424a84271cc2 0x3942388eb1163a 0x3a5c0708eaf01aa)) (q (w 0x2e5a6fec2431bfa 0x1e9a5cbc0d501ca 0x35842aa8421099e 0x398623885570922) (w 0x364c67e87090ab1 0x385c4ff8e610a32 0x355a74bc1cd023a 0x12540ac851900b2))) (q (q (w 0x7342388e9711f6 0x39417c8dfd172e 0x90e42d824301aa 0x12025cbc5f70d55) (w 0x34ac1c74dfd8796 0xf346d88d9f0436 0x121468a84c5080a 0x11c461e84270906)) (q (w 0x33da74bc11f11f6 0xe7c682875f03d6 0x1e44ff8399073a 0x355a650ce031942) (w 0x341606a80e5084e 0x16418e83bb049d 0x328468280f50432 0x109c74b80e501aa))))) (q (q (q (q (w 0x47c47d8471187a 0x34161ce8b249943 0x90e1218ca110b5 0x8a21a9c3530edd) (w 0x32861268251052e 0x3a8c3dd84270ee1 0x121420284c509da 0x33f274cc4710906)) (q (w 0x14640aa8ea39c2e 0x3aa623884830a9a 0x385c383805902ad 0x125400283e29d5b) (w 0x1dcc70b8ead0f32 0x1041264eaf87ea 0x47402c84951d63 0x6fc0b880c89d67))) (q (q (w 0x1c1c0318b3d05e6 0x36c41fa87370e26 0x34542628405079a 0x109c2418485121a) (w 0x47c47d8471187a 0x24363dd84ec837f 0x47475ac1191855 0x256275cc4051d6f)) (q (w 0x235c46688e50dd2 0x221a472ce8f192a 0x239647289598cf2 0x166416983bb0d8e) (w 0x9440e681c10422 0x5400e8b91049a 0xb1c3af4ebb9856 0x328412882970ea6)))) (q (q (q (w 0x3ae400a801d049a 0x3af608e811f1752 0xf8c1f981c109d9 0x1d443ab87bd0f3e) (w 0x745c88ca1039a 0x1a7c75d8eb9002a 0x47c08a84710922 0x3aee202811d0232)) (q (w 0x1f8466fc69519bd 0x134c3b8895b1d7f 0x223c64a88ea9d83 0xeec3638ec11d87) (w 0x85c2cc82d3058e 0x93412883bd0422 0x30ac00a801d1722 0x1aaa762c40507b6))) (q (q (w 0xfcc2768ec78d2a 0x1e7c2fc83e30eb6 0xb4c16387bd0fae 0xef414b87510eae) (w 0x328412881cd0382 0x5400e8b91049a 0x101475d8ec51d72 0x11c42488483090a)) (q (w 0x47408c811f022a 0x9a411447bd91f6 0x328469981fd049e 0x2ea45278e7e9d77) (w 0x3b1608c811d0e06 0x9a413e83a7077d 0x3b2669981fd04d6 0xda434a84e30d59)))))))) (q (q (q (q (q (q (q (w 0x293c4728ec31cda 0x84410b8597058e 0x3b14764824d04a2 0x1d2c75d8e61126e) (w 0x1c0c4ff87510f06 0x3940a6814f0df2 0x90c17c87bd01c2 0x47408c811f022a)) (q (w 0x1ef6238849111f6 0xb4c47285210ee1 0x153434f84ed0f76 0x1dec2ca866e9d93) (w 0x3b044864595869e 0x2c641ac4ecb8ee2 0x17e43f0872f0e02 0x3b0c33586630d56))) (q (q (w 0x3b2c21685210b36 0xef416982c70776 0x153424781151d92 0x47c0e082970422) (w 0x5400e8251049a 0x397c2028eb51722 0x120c1218485098a 0x3b0a764c7bd08e2)) (q (w 0x1d6c76381c111ca 0xef416982c70bf2 0x1d443eb87730a42 0x47c08a8ec91942) (w 0xa5c1088b910a9a 0x5400e8251049a 0x397c24184051d6a 0x121412187bd098a)))) (q (q (q (w 0x1744df48e588e2 0x239424a8157084e 0x120c24284c5080a 0x23963de824308e2) (w 0xb1c66fc36919bd 0x13b449b8e7f149e 0x1f9c4ff80e11b26 0x1d2c75d86f50f76)) (q (w 0x35437c87510e06 0xbe408f811d01ca 0xf0a49bc14f097e 0x9341cd86990b2a) (w 0x149473f8d33149e 0x24dc1f784d70b2b 0x1f240a687bd097e 0x1c0c3a58ebb08e2))) (q (q (w 0x53c06a86f90ea2 0x47c08e88e501ca 0x165249bc2f90486 0x1d2c75d87c9029a) (w 0x53c37c87510e06 0x156417c811f023a 0x3adc1f783f107fe 0x90c23889370902)) (q (w 0x53406a80e50f7a 0x34cc759414f91ca 0x16563a68e5d0e0e 0x93434c85990d85) (w 0x1d2c6998a4f0776 0x9f435e83c0926f 0x3a2c2cb81fd0cde 0x1d2c49b824f04a2))))) (q (q (q (q (w 0x24de21387031aae 0xeec16987471d41 0x398c13b82bf1a66 0x56449b83df1d66) (w 0x16543d08495084e 0x164c1a7866e926f 0x38e434c877b0786 0x19ba72ec2c7149e)) (q (w 0x375c74586bd0b2e 0x355c3a58e5d078a 0x24dc02c81530e06 0x16543e98525126f) (w 0xbe412180e501aa 0x11c40a78495084e 0x33f447287bd097e 0x16543de8495084e))) (q (q (w 0x239407280d5029e 0x375e23882f90486 0x371418e82191aad 0x14946eb8e5d873e) (w 0x1ef424a8427097e 0x3540a785950fa6 0xbe412188e501ca 0x3542ca8cfd08e2)) (q (w 0xbe412188e501ca 0x11c40a78495084e 0xfc47434dd78f7a 0x109c49b4e7f8a4a) (w 0x11c407280d5092a 0x1f4c24a84271cfe 0x11c407280d50b2a 0x12542138e5c926f)))) (q (q (q (w 0x24dc73f8e5d88e2 0x1f4c3de8495084e 0x39406a814f0b2a 0x11c417c824311ca) (w 0x36ac699824c829f 0x1c0c6ab874b0436 0x15641ff83d08f7b 0x16543ca814f039a)) (q (w 0x90c47280e501aa 0x11c46eb848105f2 0x934699824e829f 0x23962028c2a8487) (w 0x30aa0a7c14f10b5 0x544df4937802a 0x375e24a8157084e 0x153473fc01502b5))) (q (q (w 0x11c424284831d52 0x23ec2628dd69d43 0x11c42418485080a 0x35542cc831c9d53) (w 0x354c2cc89d29d67 0x3ade5d48a4f0ede 0x7bc18383711ad9 0x3b0e49e887c9adb)) (q (w 0x35b41b88b0f13a9 0x35b60f7830705da 0x3adc6b68ec310d5 0x130c6ab856b0cde) (w 0x35b638184ed07e6 0x7bc75bc6a7060d 0x14e46874d4b9a96 0x2f5443c887d0dc6)))))) (q (q (q (q (q (w 0x34840eb84291cb6 0x352c435887307ea 0x11f43428d6d09a6 0x47c08a814b091a) (w 0x121420284cd023a 0x3ab43f487c50906 0x23ec08c84710922 0x121447d8eb902fa)) (q (w 0xf1272dc4710906 0x39ce5d48a4f1ce6 0x21ec4398c3710f9 0xdcc1834ec990d6) (w 0x7047398ec903de 0x101408f81151ada 0x1f1408e87030906 0x4642488ead0fd2))) (q (q (w 0x35b6238848511f6 0x35b452b8d4b107d 0x3ae472d84710906 0x11c4241848511f6) (w 0x3af42cc86c69adb 0xeec1de83071d92 0x120c47d811f0922 0x21e272dc471090a)) (q (w 0x21f443988091532 0xeec1de88f9060e 0x6f472d81c905a6 0x745c8824d04a2) (w 0x13346b683cd002a 0x35b62388483090a 0x3944358ec51d85 0x4541a48d6d01ce)))) (q (q (q (w 0x52c0a788fb023e 0x10a44ad4d6d8d0a 0xf6c4ad4e5b97aa 0x3abc2b582489d5b) (w 0x13147648e990a42 0x11c42428483080a 0xdcc74c42499d2e 0x92612481ef060e)) (q (w 0x3a5e72f8eb51bad 0x121420284c50492 0x21b2124c4710906 0x92423884831a96) (w 0x3a5a124c14f1ada 0x120c2428405098a 0x9266b6824908e2 0x343a6a5c7030edd))) (q (q (w 0x38f41fa4e9783ae 0x3abe28f85210d22 0x924073814f10d9 0x21f42908eca8493) (w 0x70416382d3077a 0x21ac0a583491276 0x35b45c88d15098a 0x4541e68483080a)) (q (w 0x94414b821102ae 0x394242801d049a 0x174342814f08e2 0xef41834d6d8492) (w 0x121400e82511ada 0x924072805d1722 0x17c75c424988e2 0x120c24288fb023e))))) (q (q (q (q (w 0x7345c8405f88e2 0xf2c523405f80be 0x27fc0a68e60948f 0x46408e805f01ca) (w 0x32cc650405f91f6 0x33f43a88d210842 0xf340f78e170df2 0x23ec08e8119023e)) (q (w 0x135c26784850922 0x32ce23880e70906 0x32cc503c937140d 0x39c241848509ae) (w 0x23ec08c811d00be 0x16437b405f88e2 0x364c1fa89ff1c2e 0x35407285150a32))) (q (q (w 0x11c4523805f1d42 0x291e0e685588def 0xfd467e848107fe 0x39406a86f70b2a) (w 0x145428c84711d42 0x3a822cac24900be 0x92402f859501ce 0xdc40fa830680bf)) (q (w 0x1b1c2618e3e8493 0x16563818e390d8a 0x39c1e682491c2e 0x1bde08e8119080a) (w 0x28e418383b91459 0x24dc0ad8eb9003a 0xd2449e88690dee 0x39c2418485080a)))) (q (q (q (w 0x454238849110ae 0x47c42c811d0232 0x1a140a5814f11f6 0xa9472d4cb380be) (w 0x3a726b6cbd511f2 0x12540ab81550072 0x24f271fc7131c2e 0x12544348e5b822a)) (q (w 0x38fc1fa84270a42 0x10141e681bf10b2 0x13142388483090a 0x1a140a583491966) (w 0x17c0a7885701ce 0x7041ba84ec9d3b 0x5400e8a5b060e 0xfd43b88e170f76))) (q (q (w 0x216449e88690a42 0x3a747548115023e 0x120c24284050692 0x39c65984c508e2) (w 0x52c0a7805f10ae 0x3a745034cb38d0a 0x3a8447d8119023a 0x120c24284051966)) (q (w 0x53c02f885701ce 0x2d14314414f88e2 0xf8c3cf87f3149e 0x1bec062866f0ad6) (w 0x1b146a989470742 0xfcc248803f1752 0x23ec0a784710986 0x38e2314c3cd080a))))))) (q (q (q (q (q (q (w 0x62403083c11bf2 0x1c4c5278e73038a 0x251e5d483f50f46 0x2e5a503c67d1071) (w 0x1a446b68b4586f2 0x12444128ba9140e 0x11c42418485080a 0x1dc44a3890c972f)) (q (w 0x251e1988328921b 0x35dc1cb839f10fe 0x4540a7890d0852 0x11c4248803f080a) (w 0xf8a486c3cd11f6 0x1e6c0628b819702 0x10a41fa87a70e0e 0x32ce01f8bd50d22))) (q (q (w 0x2e5c659890d10d9 0x120c202814f0c52 0x12141e688fb0922 0x281c412462988e2) (w 0x3a2c1698e90921b 0x19bc06287030e0e 0xe141e04b978ad6 0x9b4134829d070b)) (q (w 0x184168824b0452 0x1d6438985791942 0x1e643d0866f0ef2 0x2e5c6ab83e3018a) (w 0x1de62028491007e 0x293c12581eb0709 0x86c337831105e2 0x1c0c6ab877d0ad6)))) (q (q (q (w 0x124401f87790242 0xfcc26184d509a6 0xf3447d814f08e2 0x1de661b8826870b) (w 0x20a23bec6e31a1d 0x30dc4514b97829e 0x2a144664e8b90fe 0xcc456c4e91910a)) (q (w 0x21c631788709d3b 0x3ad636e889b113a 0x21fa75ccb7d10d9 0xe341064ebd950a) (w 0xcc474e81e10206 0x454451887f1086 0x226a74ec56f099a 0x228c44e86e310e2))) (q (q (w 0x10a41ed8e3510e3 0x48438383f50842 0x124401f84051d3a 0x21b41e688fb08e2) (w 0x3ae452b8897070a 0x12142418629172e 0x164c337438588e2 0xfcc2618d5307c6)) (q (w 0x3aec0e280608c53 0x26fc27683db1ce6 0x1d3438987bf0c52 0x1e4c3c7874f0f2e) (w 0xf44062878b0f2a 0x124401f84051856 0x3a760908c2a9ce7 0x124401f84051ce6))))) (q (q (q (q (w 0x367a739c8fb08e2 0x26fc00a801d1bee 0x37de2698bd50852 0x1d7411486291d59) (w 0x3ab63ad87510ebe 0xe7c6e28c2d0d8d 0xb1c527879f1d5a 0x94412682971752)) (q (w 0x39cc0018015003a 0x11c4248803f080a 0xfc2028df711f6 0x30b647d84710922) (w 0x30ac0908e8b1a31 0x22126fbc405007e 0x37dc7484e73950a 0x101461581211d92))) (q (q (w 0xcc41954df7807e 0x3ab64ac888e9d23 0x19e443a4ebb9d22 0x1c140924ec390f6) (w 0x84408a8eba9d8b 0xb4c75a4ebb849a 0x86c44b88a31142 0x9441268ec31d76)) (q (w 0x23ec6fb8015003a 0x37de61684710922 0xa7475ac1fd0495 0x293c1e083a704d2) (w 0x1d3433786950d4a 0x1e543c987810ada 0xf441ed80c50f16 0xfc20289bf1856)))) (q (q (q (w 0x256c1b48eca8f03 0xda47634ebb89a6 0x1f5c66f875a9d97 0xf6c65087510faf) (w 0xa5c16382d31d76 0x5400e8251049a 0x11c43c08cdf880a 0x30aa3c0c4d3007e)) (q (w 0x26ee49b821b1376 0x31f4766c871112d 0x26ec6cf84210852 0x295c26987810242) (w 0x12142028c2d1bee 0x11c4248803f0906 0x53c1c2882911f6 0x16563838594870b))) (q (q (w 0x1e061ed821712b5 0x92a4ddcc9f0ebd 0x3462616c75f03d6 0x9042c14c9f8cfa) (w 0xbc41ac83170cc6 0x37de52783bb077a 0x1d8c1e083510cdd 0x84c18a83130af2)) (q (w 0x17ec6fb824f04a2 0xc0924df79bf2 0x101467e89bf0e5a 0xa1c4364ecf899e) (w 0xa1e2388483070a 0x3ac26a84e5071d 0x91e0088246870b 0xe3e008801904a1)))))) (q (q (q (q (q (w 0xb4c1638a0d1b29 0xa841c28e77071e 0xe7c3638a450852 0x124401f80bd1b8a) (w 0x3b465d488fb08e2 0xe3c762cec5149d 0x3b4e37d803f017a 0x2f40a78ba91da2)) (q (w 0x11c4248803f050e 0x19c0294ed591f6 0xa3c32e4ed78126 0x1b8c19686cd12f6) (w 0x20d423581e31896 0x20ec41388211006 0x84474846cd905e 0xb4c10886cd10fe))) (q (q (w 0xe3c12682bd05a2 0x33c73b80110032 0x1b3647d8115099a 0x1b3476cc0eb0df5) (w 0x11c4248803f017a 0x76c54c46cd91f6 0x3b6e4248805109e 0x200c41a81e31531)) (q (w 0x3b76417883b1042 0x78444e8a991019 0x228c76d88971533 0xe3c16882d31dba) (w 0x35e276dc4cd1cee 0x1c0c76ec18b030e 0xf6c3d44edf81d6 0x19bc1c2875f03d6)))) (q (q (q (w 0xc4418a869d0496 0x11c41df8399073a 0x139c26a818b030e 0x3ac38189ff0e0e) (w 0x3b7a0c5c03f017a 0x11c4248803f017a 0x3b543668edb11f6 0x192a188c287029e)) (q (w 0x1bea1dfc4210852 0x3b5624884d5807e 0xc1a160c2c10ebd 0x28b276fc1e906e2) (w 0xc141838251076e 0x32770c015003a 0x3bc6e34ee38116 0x101477085949b8f))) (q (q (w 0x31d22cac4851dbe 0x1c0c3af8a4f06e2 0xfc7694ee193fe 0x355a769cba9017a) (w 0x12042148ee58036 0xe7c6e28ed10d8e 0x53c14380bd1da6 0x23ec2388491007e)) (q (w 0x3b4e13d82509da3 0x1b1c34b84291d3d 0x1e4c1e84ee78d8a 0x29dc7738e391dd3) (w 0x254c0f78c2a9dd7 0x23ec248803f0242 0x11c42418485080a 0x276c1098ee09ddb))))) (q (q (q (q (w 0x11c4248803f1752 0x3b4406d80ef11f6 0xc1c14185fa9dc3 0x3bb2777c1ef0fa2) (w 0x3b52776c95303da 0x1f7276ac8fb08e2 0x1f6e24087db1692 0x3b525a4c61f0d8d)) (q (w 0x7bc1e6830505de 0x1242778c471090a 0x120c24284051dd6 0xdb46b64eeb88e2) (w 0xbbc1818eeb09a6 0x7b40f781e91daa 0x120c24284050922 0xbbc2ca4d6d88e2))) (q (q (w 0xfc6b68595860a 0x11c424188fb0922 0x3b5601f8dc69adb 0x23ec23884911ada) (w 0x35b47708eec9adb 0x14a6b6c14f1da2 0x2f476c4ee18126 0xd4c21487a29db3)) (q (w 0xd4e3338a2d0d82 0x26fa775c7531941 0xd343624ef391da 0x133c6cf4ef58d32) (w 0x10a47444ef789ae 0x7b40f48ef31dee 0x121447d8491007e 0x120c77884d7099e)))) (w 0xfc241859508e2 0x371c47d84710922 0x23ec2388491007e 0xb2b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(15,6789194545579405975685),(16,846777897163235461),(20,18135842856281024290144260),(38,7969822193993922060423),(47,50779349004302458756079641),(59,92369178460297),(60,495452590638030889),(72,5476443726140886613743508215889926),(75,981896878684758151),(78,9408839390520346411162),(79,67102983767830900373586054),(83,4612140932571918204965),(87,8412530502476195242009),(96,8892262985418631422092),(101,7969822190145161552008),(104,1085494518219399313),(110,1823973793681547270),(122,247720521641435143),(125,117108257235078),(132,65289853400915678338285701),(133,117108257234996),(137,954862087519248519),(159,14429642884),(167,6198651001501764984857),(183,377482041581333524600882710515238298505158746646707018269893314445330),(184,1270064577169817627),(192,302085782737004513073710735381),(194,34088081924117),(197,1405088520426108599423982874018028709874950165),(210,8228238735114278961292),(213,68725651120160),(223,30528587061574419704127508),(242,77380661380305078736593041),(262,4624934140076169162931527503552660),(270,31435871731119442756968455),(286,1035932930072174726),(289,722988418703555085364703068164),(291,468396903785209861),(292,55528894341140),(302,5030592243528567591521250893168775),(311,220455974060076),(323,3407744426338527382975780057587732),(324,9445818464106941382829),(325,131401304367238),(326,549711874266452900061037904020),(327,8744747577974843482260),(335,30239925592079),(337,84023517582450822507331602),(342,1144046262788145329),(344,77077507516117049029140630),(346,999917878961823879),(352,14610082542097340375057),(358,277325772619590373231051546670),(371,532369834232716843631435153543),(379,15089697890763104739346),(392,246392349893100013368525753643219890372649),(399,1121523314164293758),(415,1121527164670107745),(419,1116994424628510761),(425,2576098779594782961546606078746642),(432,1148517422460141725),(450,28110661603829374198628358),(451,103915996954781),(452,139100905971886),(453,139100905914525),(455,468400752277233669),(458,1135011022027194523),(479,508966138500735047),(506,224306412503116),(536,38387453479846891496267846),(537,972895730301067399),(539,9445746396616225054880),(542,118761685901462),(547,68725181653069),(573,33853944789827131569438764),(579,4612140928724500062228),(588,8301953676907440742550),(610,52232909922324),(618,2619680866042317520900),(631,2535603285634474602736541807820806),(659,118210252169382),(694,213861857525859),(714,21103604043873099844313049196279439384),(722,1837528577391312965),(743,1121527164602982497),(753,1117020816129425449),(772,633898146676441616215547707565),(775,5192923328738667914020240177209492),(776,138554573168781),(788,6612379995671306050116424070217734),(799,131957436235919),(835,454896551404675113),(836,563017031214735452),(846,14905536733288342437946),(849,741805673227817892935831497199108707972097959504237445124),(870,16534642360826763973273707099429677798829517373461),(890,213856219611140),(891,172880225806060309890126654625872573833239),(892,216055242866692),(893,1992356458997280194564),(894,118209782145156),(895,1121500773102297238),(896,213858904293420),(897,222652312633348),(898,3318039),(899,224851335888900),(900,468429892288651341),(903,3252489),(904,3318025),(905,3350793),(907,3318029),(908,3318031),(910,3252501),(912,3318037),(913,3350805),(915,3252503),(917,16979230772),(918,3350807),(919,3186971),(920,3219739),(922,3318043),(923,3350811),(927,3318049),(928,3350817),(930,3219749),(931,3252517),(932,3285285),(934,3350821),(935,3186983),(937,3252519),(938,3285287),(940,3350823),(941,216057927548972),(942,14646976032994075500562),(943,217707194990636),(944,14757656497436332810258),(945,222105241501740),(946,224854020571180),(950,14499402080404399087634),(951,14905230450026009223186),(952,213861052039244),(953,216060075294796),(954,220458121805900),(955,572024229395554366),(956,9408979012002855174168),(957,69826370846779),(958,42374172999981008267325882664245002392),(959,972895730905170070),(960,2089311044680134223620899460161575),(963,3350847),(964,54429382639636),(966,3219781),(967,3252549),(968,3285317),(969,3318085),(971,3187015),(973,3252551),(974,3285319),(975,3318087),(977,222657145061452),(978,218259904036963),(979,217709342736460),(980,224307217989731),(981,216060880781411),(982,222108194734179),(984,1153061708514443471),(985,32946549363266367393218604),(986,3318097),(988,544472392338743929706584993514618278592562),(990,141574081571261465444232617089088165560324),(993,3318109),(995,69827377455136),(999,3318111),(1000,3984965149811403989012),(1002,15053110685878018850874),(1003,118781573967613882750320684),(1004,3285359),(1005,5192923287630503966083896024932393),(1006,3837377668281373466665),(1009,138548934582325),(1015,125352446599209),(1016,572025878662783005),(1019,18135842856281025699545094),(1020,1044962120432017577),(1021,3732416498465690024694163004235870),(1022,32989040254996),(1023,29140279623709),(1024,2109620692289712716710386317246500),(1079,67625669918740),(1080,123703514759270),(1138,3689767687441614946308),(1142,463924093772251215),(1143,8855473083358559150134),(1144,689131017068421254),(1145,84122438606985),(1146,828761848849604741),(1147,6936804533563372576901),(1148,69827377741886),(1149,51682885672982),(1150,67626139820100),(1151,68726255427661),(1152,69825297276990),(1153,382838957232504857),(1154,382838957366747161),(1155,1148536666665377990),(1156,990910679572062229),(1157,113260906021007),(1158,83571205636120),(1159,572024230469492798),(1160,15101321420),(1161,51682885394454),(1162,959353042293014660),(1163,34088551882774),(1164,50583374045204),(1165,122060287959193),(1166,99516071190662),(1167,6936791011218812985484),(1168,10268893316),(1169,270245118056046617),(1170,12147720312),(1171,8302007711854148894856),(1172,495453140528439366),(1173,119307280253024),(1174,119305065463832),(1175,77077913186856835860447374),(1176,192970331111500),(1177,140200551858348),(1178,119307280056404),(1179,3689691126247949672454),(1180,119307280056406),(1181,1148519072331514006),(1182,140200082071702),(1183,136904298913942),(1184,572017632124526614),(1185,7010591510957722353799),(1186,837769048171552933),(1187,855784546662293654),(1188,8412724170455587283040),(1189,100615448477828),(1190,6825997952935096811548),(1191,689132662241525788),(1192,3172948079714691497988),(1193,30240126828564),(1194,141304224751742),(1195,84122639433780),(1196,139100435546166),(1197,3320765255823988736044),(1198,828762948092739719),(1199,2039860),(1200,983092),(1201,62126567981073),(1202,12818186272),(1203,140202229817497),(1204,563017029805056045),(1205,121510330744989),(1206,833250047327371304),(1207,6825997952930667626524),(1208,9445872508950931939516),(1209,9445872508949925167261),(1210,136903761535062),(1211,136901479833663),(1212,8855464059666629992472),(1213,140200551833772),(1214,1153060607592603709),(1215,47834460618772),(1216,69825498669118),(1217,77380587521269540660576461),(1218,139103053660317),(1219,46733808001044),(1220,9445881507353825247385),(1221,8191340745016902598798),(1222,572010484828921878),(1223,118207768879236),(1224,100615582834820),(1225,127007486173270),(1226,14967038078),(1227,2039892),(1228,5030592243528567713122289458528404),(1229,68723033915428),(1230,68723168157732),(1231,68727664713757),(1232,69827377725500),(1233,69822679760934),(1234,707149264137011332),(1235,86321931657350),(1236,69827377725493),(1237,454896551270432809),(1238,65288783422205409042309253),(1239,45633759518740),(1240,201766424133708),(1241,33854018585810625662386222),(1242,563017029335293981),(1243,906210496653181138927253831743),(1244,2140029502323630850052),(1245,30829748465705265861550086),(1246,32989040255012),(1247,3689754181594427990020),(1248,554002134774620196),(1249,572010484829143110),(1250,139102919516317),(1251,69822679744544),(1252,4058752127206357917734),(1253,34088551882790),(1254,3837386693623106936873),(1255,99516339626118),(1256,68725651152941),(1257,3837377660034230853670),(1258,508962286787174438),(1259,572010484829167686),(1260,69827377856604),(1261,69822679785510),(1262,53332018634781),(1263,562996686356914201),(1264,572010485164728345),(1265,8855464076159572877366),(1266,140754603065559),(1267,69827377741879),(1268,633901471333153050184327495884),(1269,572025878663061559),(1270,8855464076159304409142),(1271,9445818464106941358256),(1272,6715317451105014849557),(1273,68727664943149),(1274,563017031214342189),(1275,38388007008284184792236081),(1276,120411020517526),(1277,508960090515308561),(1278,810733700538114069),(1279,218254266122244),(1280,414377898519330836),(1281,68727664771125),(1282,633901471333153050184327233708),(1283,99516003876888),(1284,8191210155471317213334),(1285,131956697178221),(1286,201764276387884),(1287,563017029805252677),(1288,127005875298344),(1289,127004800630824),(1290,98961750958101),(1291,1040433780048076967),(1292,382836208453320729),(1293,95669055627419),(1294,125350030385157),(1295,67623992074260),(1296,563000536660877337),(1297,563003285439946777),(1298,684615869347307573),(1299,140203706269759),(1300,563009333223923732),(1301,554002134774620228),(1302,69825297104947),(1303,68725651431484),(1304,563000536661000252),(1305,2039932),(1306,122060556427421),(1307,140202498285725),(1308,382835108740366361),(1309,141304224751728),(1310,71333560125763489279221905),(1311,1475820599486753849348),(1312,79172421296209),(1313,66497856775238581375606917),(1314,572008833883758630),(1315,53332488618009),(1316,436895898602283028),(1317,436900846605959197),(1318,140203706269879),(1319,222105241526313),(1320,113263389155483),(1321,38387896282777701094899756),(1322,30240126844950),(1323,562997787881611284),(1324,68727664902197),(1325,238708374114467845),(1326,8117414157133615890579),(1327,62870636653085369849487502),(1328,68725651243059),(1329,563000534983155732),(1330,8560118009300698333224),(1331,72845455256526777146785932),(1332,86321730322579),(1333,117110270566547),(1334,140203706269883),(1335,68726725247005),(1336,62870046267194771252543621),(1337,562997787881611289),(1338,33854018585804027250196524),(1339,46732801359901),(1340,562996686222671901),(1341,4649007398023202455628),(1342,140200082071705),(1343,563017030140862524),(1344,761192459464155270),(1345,6235706647277745545350),(1346,140200014946457),(1347,4685981958661636603942),(1348,562996688168656916),(1349,508960090381090833),(1350,67626274054214),(1351,32988100558865),(1352,66497856833787026402869393),(1353,1013428677844263110),(1354,1013430327178879174),(1355,69827176046639),(1356,77077323026144019138609168),(1357,140754602959031),(1358,109413756493959),(1359,828761847171096613),(1360,1144046262788087982),(1361,38387490413869084560539692),(1362,468430991934283783),(1363,65289927187904618030112904),(1364,4685981958661636407358),(1365,77380144799411771631329440),(1366,77380144799408473029337248),(1367,77379554463061318959366301),(1368,563017031214735420),(1369,7969822190145161576581),(1370,9187564043226247266488),(1371,6936804533563037032601),(1372,1013431976379195542),(1373,8117414171977224265876),(1374,126451958226985),(1375,1080989263015518249),(1376,1040432681274491015),(1377,8191210148874247389329),(1378,563009332753956893),(1379,9445746397715736297553),(1380,131403989049519),(1381,824258249356419222),(1382,495453140528439334),(1383,1148541614534877334),(1384,125352446664809),(1385,140202632265839),(1386,131951059410985),(1387,8191183131675536392342),(1388,1148519072331563158),(1389,544992186539229222),(1390,9445746396616224669791),(1391,68725651243067),(1392,562996688168853533),(1393,69827377872958),(1394,1135007172124975158),(1395,1135033560404377661),(1396,10470006845),(1397,16912711741),(1398,140754602934335),(1399,37783101318059662709923844),(1400,131949516365865),(1401,9445881516150925017260),(1402,1153061707238981804),(1403,8855464092651978825812),(1404,77380144799411771899838671),(1405,9408924968811891458255),(1406,4612194980714644938793),(1407,69825297080375),(1408,68725651234845),(1409,4612172464368527310884),(1410,3136320334185749331972),(1411,508960089911697440),(1412,69822209974304),(1413,118210788769887),(1414,382843355748802580),(1415,31131979875570177766735876),(1416,69825296998447),(1417,1787959290313760772),(1418,4058752127208773836841),(1419,1837530776884428881),(1420,1270064574820999191),(1421,144131132672245765),(1422,563007134804648013),(1423,3173083187703512612868),(1424,4648863265240792809516),(1425,31434100668023790842880008),(1426,255034388472332383618454306820),(1427,62126433837088),(1428,118207835963539),(1429,118209647976595),(1430,4132476041012858945552),(1431,3837377657284981891077),(1432,37480722248671019093557292),(1433,140754602934455),(1434,15089819488501457166344),(1435,1148557009375445175),(1436,37480832969667857997201452),(1437,34088551628819),(1438,34088551653395),(1439,1117018059497611305),(1440,53332421550148),(1441,572010485097603104),(1442,68727664844845),(1443,1148557009375387838),(1444,572019281391763503),(1445,4501460462632102674469),(1446,391851654649405465),(1447,4501496501875354673202),(1448,37478951172067865758367772),(1449,25389360799403214108672004),(1450,37480832969667857997201457),(1451,1085495069048758447),(1452,3837386691973973729321),(1453,126455112474729),(1454,572019281996062790),(1455,69822679752751),(1456,34155991781788153232621605),(1457,3984965149810598518789),(1458,53199119357155448965890183),(1459,4169450606599095320655),(1460,563003285440167968),(1461,572025879736918076),(1462,13429788193594314162225),(1463,77078319276465475716628670),(1464,3099395315889445421062),(1465,1148557009375576286),(1466,96114251509117461299839008),(1467,1153061707239055532),(1468,19042574141505591390339090),(1469,4685941425713019543593),(1470,1482876),(1471,30239858483222),(1472,807173781578177826368549961734),(1473,38386863166017186210103340),(1474,50583642480708),(1475,1035953266741813289),(1476,468430992672219143),(1477,8389361723),(1478,463926292258414633),(1479,468430992873758767),(1480,382828510462550021),(1481,486445941273698340),(1482,11510708177673530382704159784512483238466725920772),(1483,6198790622437203173461),(1484,3837386691975785865248),(1485,140754602877111),(1486,1135029716073300092),(1487,486445941273698372),(1488,999917878961037335),(1489,468429892825489444),(1490,37480832969669508069965873),(1491,307042983687456031321362907180),(1492,8523595835),(1493,544992186538844167),(1494,3837377684775725842509),(1495,1153061708514517214),(1496,1783460090746355756),(1497,572024229395554336),(1498,4501496501875354517541),(1499,37782953708079925550268453),(1500,140754602934444),(1501,4612172464368527114300),(1502,1004420926618452022),(1503,1824027674583752780),(1504,1783495277937418316),(1505,140202162454711),(1506,563003286044188704),(1507,563003284902903825),(1508,563003286043754525),(1509,122060219670551),(1510,72845455265533976401526924),(1511,68726725247067),(1512,76472122102460217629507724),(1513,9445881515601102094542),(1514,69827377872990),(1515,77078319244940828349309135),(1516,66498484090639526938181777),(1517,8892267488468502978700),(1518,4021863141561068068946),(1519,3837386693622704234528),(1520,132503634845865),(1521,77077913394052658443714729),(1522,1468220762757849127),(1523,33853944789819434383802372),(1524,2271899776764091374508365482336317),(1525,56628540227631),(1526,463901001544548359),(1527,2089231806845254059076751080964100),(1528,468430992672694351),(1529,7674638256168252850309),(1530,32988368936977),(1531,855785096552505513),(1532,1148538315999994054),(1533,10773389459995748507652),(1534,454914145603756037),(1535,1148554810150944999),(1536,131407277514886),(1537,123709890928846),(1538,33853944789819433645621292),(1539,53332622876701),(1540,68010157747887788702957702),(1541,572025879736934494),(1542,4612194985665400447024),(1543,65288783413198209519108242),(1544,86322065752196),(1545,9445746397715736297565),(1546,569517707998561897618575900820),(1547,8486515702584237539465),(1548,15101255833),(1549,7969822202789545279623),(1550,563012082607030325),(1551,999917878961954969),(1552,65288783476248604302254213),(1553,1035946675980648582),(1554,7969822190145161461895),(1555,572019281996005438),(1556,7969822190145161560199),(1557,3689691126247949647876),(1558,980479946911834696137732071462),(1559,55616491367525793297211525),(1560,100615448576132),(1561,12282159236),(1562,8486358059002946240680),(1563,140204712927415),(1564,101167352037511),(1565,508967238012370961),(1566,391858252256043033),(1567,563012082606710825),(1568,53327991848980),(1569,436895897662758937),(1570,572010484829167645),(1571,77380661294717441678770326),(1572,171519428503378819233158244680865000112134),(1573,77077913344508114605703313),(1574,76473450434700800018350225),(1575,69827377668125),(1576,140202162692249),(1577,1085491219885859020),(1578,9445881514501254799550),(1579,1153061708514320574),(1580,6789163011584847675537),(1581,68723637919776),(1582,53330475032593),(1583,69827176546359),(1584,122060287959175),(1585,9445746397716005191837),(1586,69822679760918),(1587,69822679785494),(1588,29140413816852),(1589,67624126308374),(1590,549493036112338997),(1591,968373436022988947),(1592,77380661308244735987212496),(1593,1139534415481462938),(1594,69823015346224),(1595,1148541614803345562),(1596,8302034751047790600349),(1597,572004985123282969),(1598,508967238012370985),(1599,68726725247029),(1600,72845344589573134576918664),(1601,1062977070777794597),(1602,53330475188253),(1603,105009870503965),(1604,7969961801733610045576),(1605,8486502191785355886726),(1606,563003285440184388),(1607,100616455241791),(1608,68010047175511386971357332),(1609,1067415241073754160),(1610,140200014823574),(1611,126457663250599),(1612,1040432681274646678),(1613,8302007711854148894868),(1614,68008866462291280396451976),(1615,6678288876409251594264),(1616,727940178934492589958258294790),(1617,9408924944619749482641),(1618,707149264137109638),(1619,255032272667680624427061526532),(1620,633901773564598946092073427101),(1621,47834460635158),(1622,1837528577726980174),(1623,38386715538020300621275180),(1624,727940178971584252433408524294),(1625,21104029984378296954341960026960355332),(1626,1842018980395655174),(1627,563003285440069692),(1628,1153061708312797356),(1629,67103352950413652806238343),(1630,230282539526668469289428901894),(1631,1040457421293019305),(1632,2535603291678992921266053890555941),(1633,563000534513369133),(1634,563000534983090213),(1635,391858251249369095),(1636,1468229559052197894),(1637,27203819656181702929203204),(1638,121504558719036),(1639,968375087236718727),(1640,68723637747741),(1641,68723637723161),(1642,828762948495548566),(1643,98531217857769513719308294),(1644,184665178586120209),(1645,1153061708514517182),(1646,563003285574426644),(1647,93545605664988381443473181798442994119625301590851589),(1648,8560329699376254730374),(1649,6752269527285920596103),(1650,70126220897281482859790470),(1651,140204444623079),(1652,9445854489604955504793),(1653,572011034853392434),(1654,8191210153272293834887),(1655,114905475432480),(1656,9445872508950931800237),(1657,9445818464106941382765),(1658,1148557009375518910),(1659,544994935452770340),(1660,1035946675980648595),(1661,454893802491289620),(1662,1837521980522930254),(1663,83572547723273),(1664,1153061707843379407),(1665,31435871794153345201283110),(1666,255032272557000152838045745156),(1667,454892702778163205),(1668,3837386660635610390535),(1669,1148557009174143198),(1670,47833453633555),(1671,5192910944804581875748044407046296),(1672,33539064520742),(1673,3837386668333064380454),(1674,391843405828882440),(1675,139103322218702),(1676,9297726534876007923736),(1677,423386199231766547),(1678,70124486763719268796407943),(1679,255042852133805447216663412740),(1680,17115717215089039464917264092310323204),(1681,4649011904371877331020),(1682,4169432590551519699012),(1683,1010196854678464927274843602948),(1684,2535548814157015163209898149330948),(1685,47832447107091),(1686,563017029335531597),(1687,15717068780756244143063044),(1688,41210611658986026595257867047145750676),(1689,10773348927599706152964),(1690,14315123789751604518916),(1691,65289927187903518518485139),(1692,131956697145449),(1693,1148544913472209071),(1694,37783101313563761207377956),(1695,84122774061188),(1696,131947905556497),(1697,26296165952668867930267652),(1698,1148541614467629206),(1699,77380144799411770892746909),(1700,508963937866604583),(1701,17531416866987303042596868),(1702,2515298598550983041090666382344268),(1703,68727664771117),(1704,2292169807269803029477903456124964),(1705,69826371084375),(1706,572017629976780822),(1707,3763487110841554223108),(1708,38386900045993434027507756),(1709,382838957635182617),(1710,123709689569425),(1711,1148557008301703351),(1712,53332622811168),(1713,1121524411662123108),(1714,30829305680793252013326340),(1715,9297992271997732044824),(1716,1071983720276615337),(1717,27203967239144242988359686),(1718,3407759286757302516320073828442153),(1719,885524789128048197636),(1720,30224768984008543076139012),(1721,65288783422203759506407569),(1722,17531416839961858464342022),(1723,572017631654699070),(1724,1819487238497837088),(1725,68725987065885),(1726,4058752127205888016406),(1727,454892702778335252),(1728,8560118009301034123397),(1729,954848886466486293),(1730,29017651170518961356374044),(1731,247606143699950350403966746630),(1732,314474552341826793549437788213),(1733,4686022496006420889679),(1734,215419702678525960755936960532),(1735,1044962121572753543),(1736,15717068780757343856017412),(1737,1783478785128718412),(1738,13503521126143398363185),(1739,562996686692458525),(1740,1148548761762848940),(1741,391847256133115929),(1742,1085498367584018598),(1743,3763541157889266212870),(1744,968375087236694169),(1745,463904850171043881),(1746,572025879736934462),(1747,382835107062530056),(1748,309519165997544756920166334510),(1749,3837386668332997222408),(1750,28715419661567709145317420),(1751,1071984270166507591),(1752,391843405828792327),(1753,55616491367525793297137797),(1754,423386199232012307),(1755,7896134314484615553175),(1756,215426352397745645625091866628),(1757,28715308994614063085436932),(1758,9187491977934352736390),(1759,8302007711856162185352),(1760,855785096552431769),(1761,855784545857093785),(1762,4685941425714160394281),(1763,25691666153874806527926278),(1764,468429893160902701),(1765,7932928701997742456968),(1766,224854221955118),(1767,31131795439656287464644612),(1768,37782252628212985899728942),(1769,4612091385279905505326),(1770,25993934493259411985842180),(1771,16617276999079299553541270503644381204),(1772,53330475089945),(1773,161082346160172),(1774,68726725238869),(1775,279808000370424894123485380652),(1776,69827377856572),(1777,572025879736934455),(1778,2576175538225075449395465706487852),(1779,50583374045252),(1780,126457663250575),(1781,2089231806845364757556692634509333),(1782,32989308690468),(1783,572024229798355023),(1784,8302003224201131196573),(1785,122408203811973330150506500),(1786,68725584339012),(1787,2476785182504309153442011717087247367803466056263293657096),(1788,468429889603969032),(1789,48851583274180361919220573648344784919),(1790,454914145604223053),(1791,3837377684775725506565),(1792,4464575992130506637319),(1793,4464575992130506661895),(1794,382843355748802585),(1795,8523726907),(1796,982961267046021349965711179794),(1797,143617668984422448746939432964),(1798,508966138500743209),(1799,62126568210473),(1800,68726725271643),(1801,3468402264857574121497),(1802,15053106176229332729888),(1803,1842020078028251140),(1804,68726724976693),(1805,4021845109568224796722),(1806,855784546662424726),(1807,27203708975711765798461486),(1808,62126568210477),(1809,68727060545581),(1810,108307734503444),(1811,563003283896442905),(1812,123615875099830626728206356),(1813,5719941592802475300182913255178258),(1814,30829748429675369062522886),(1815,4169450606598961078320),(1816,12818284576),(1817,4612235519711716900941),(1818,4612194985665400447056),(1819,1013431976379195575),(1820,222109872152620),(1821,4464575992130507022343),(1822,563017029469773901),(1823,123615875158381819930509316),(1824,91813382119446),(1825,41210611658986026595257867047414210710),(1826,554003234286264358),(1827,463918594066292755),(1828,55616823422432118175875205),(1829,2287643992259836583973),(1830,2287666511357753499685),(1831,5030592243528567713122289458528392),(1832,468430992672546863),(1833,77078319276465475716571326),(1834,212944427136656475319624056836),(1835,572025878663045180),(1836,14647097629632178044934),(1837,140200082071575),(1838,21103604038919223993065111063061741572),(1839,391835709247488007),(1840,14610258207224705490976),(1841,98531291680769657035685929),(1842,1013432522242138253),(1843,252566972055261712116812529670),(1844,508963938873499696),(1845,427889798859579414),(1846,20771175325707727691258799827561127942),(1847,62126567923729),(1848,756683361539653648),(1849,9408848383424473071670),(1850,21460351885657318893985796),(1851,232759024658408804971605827588),(1852,1148557008301703358),(1853,77831357261185869416809557764097539168355846354804740),(1854,3837377657284981858309),(1855,310765968152494085),(1856,247615816287243020933561106436),(1857,123616465476733266517180420),(1858,4612194982365590298672),(1859,123314123377395616809844740),(1861,139103321440310),(1862,126455984914534),(1863,6125021676485269176348),(1864,824258248752439446),(1865,9408924975959052632247),(1866,441403896880578610),(1867,5192910944804581875748044407021720),(1868,2515256504055548257719871319736324),(1869,572025877991931983),(1870,247614304797868550980628430852),(1871,37480242601799905253621788),(1872,3579096240098713477140),(1873,240188478356786131135161884676),(1874,105181121531399714988720156),(1875,549962109153704295852698478704189940023340),(1876,3689740674640413638676),(1877,68725584339004),(1878,100063880446006),(1879,15053115190025522962517),(1880,3837242545447534395399),(1881,4685936904520669257750),(1882,5922721126019523290836145675747332),(1883,4612176961917619044372),(1884,1015860),(1885,170159794680888893517279396277448190820380),(1886,140199880499254),(1887,960679253549839124742575448108),(1888,20771459311631038019889377604188618796),(1889,98964368818228),(1890,143617366863634489386098376710),(1891,68726724984891),(1892,6641395388264651079732),(1893,8389492795),(1894,69276749578336),(1895,16617317571325542482079106699482030086),(1896,3407759286757302507309026148515881),(1897,4021858607171692167176),(1898,25692293347692855265779733),(1899,7305658334849832984711),(1900,25691666045788415471034374),(1901,1405088520924711094522429326717125724339372053),(1902,14905388076561984626709),(1903,29140078370836),(1904,7305658333200229924999),(1905,779209056996925574),(1906,30830486412042050748956678),(1907,2576173057811192995662985037332508),(1908,1824012829767278596),(1909,982955827027280926587477884934),(1910,28412966877248819520938004),(1911,7383104138712711135507270292807700),(1914,69825297096763),(1915,30831187487404843432730630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711946,get4 s2711946 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711946 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x368c36384291aad 0x48477680ef073e 0xfc0a78ed10b2a 0x35b447d84710922) (w 0x35b621085568b2b 0x17362e6862f0b55 0x221c4618c3711ad 0xfc0f686fa9d13)) (q (w 0x5476282509da3 0x3b4418282ed09aa 0x124424284d5807e 0x3a22762c8fb08e2) (w 0x7bc744c8a10cf2 0x1e441e84ed186ea 0x3bb620284ed0f82 0x3bc63af878f07a1))) (q (q (w 0x15b2779c7a30f59 0xf444df878b07b6 0x101477686a50cde 0xc1476883029df3) (w 0x53c1438ec505de 0x134c3d34ec58b2a 0xb241604ed189c6 0x225c28388428583)) (q (w 0xa5c6b7824c8593 0x3bee4ff875f0582 0x3b0a6f6c36d1bd9 0xdbc35743118622) (w 0xfbc752436f8d2a 0x2c3c77d824a9d4b 0x3b140a78ed49dfb 0x3bfe47d84710922)))) (q (q (q (w 0xfc780c0bd0df5 0x3c0e47d84710922 0x6c24086cd10d9 0x3b142ca814f1e06) (w 0x1d7a366ceff08e2 0x1212762c24b0426 0x329a472c48311ca 0x3a947404eff8436)) (q (w 0xd443ea4e8187de 0x7b44a944c38986 0x33ec4724f0381de 0x3b12782cf0308e2) (w 0xc041b88365149e 0x1f147404f0785d6 0x7a477f4e818e0e 0x3b47408d5705d6))) (q (q (w 0x344477d4f0988e2 0x3c24125830104f2 0xbac7408d570436 0x3c1a784c0ed08e2) (w 0x1c0c7848f0b83de 0xe743af4f0993fe 0xb4433783c106ae 0x35e477f81d10f5a)) (q (w 0xbac783837503d2 0x101c3584f0d8e7a 0x27fc7688d290902 0x1c0c2388f0c9e1f) (w 0x3c2478580ed13fe 0x3c0c4ff87031e0a 0x3c260918121029e 0x5cc6b781c5031d))))) (q (q (q (q (w 0x30ac1f783f10f7a 0x1ccc238818b0902 0x3c2e091812113fe 0x3c4618b83570cdd) (w 0x3c2a789c3150781 0x92c3af840904fa 0xc541ce83991856 0x11c40c581850902)) (q (w 0x1244091812113fe 0x62e47d8e7708e2 0x1ef424083ef1855 0x4841688d6f0622) (w 0x3c24143818b0246 0x1b3447d84710922 0x63a0c5c14f0b2a 0xbc4688831706aa))) (q (q (w 0x86c6b780a30582 0xfbc2048d570f7a 0x28e4ff847f1856 0x11c475586930301) (w 0xe0c75a418189ce 0xfbc7318f0f0436 0x139c2408c2b0146 0x3c241438e770316)) (q (w 0x1c1c3d084710922 0x53c09087030e96 0x28e36688fb0246 0xc541ce83991859) (w 0x28c0c5c9ff030a 0x124478482871cee 0x23ec090812308e2 0x37da0c7c14f0d9a)))) (q (q (q (w 0xe641b383c302fe 0xb441698a4f1ade 0xf2c38387e90e06 0x3c241438e770146) (w 0x48409184710922 0x63c0a786cd11f6 0x5fc76e848082ff 0x3c241438e770e06)) (q (w 0x48409184710922 0x5fe0a786cd11f6 0x23ec09081230315 0x199c354418b9cee) (w 0x2c04527818a831f 0x1c0c051817f09ce 0x48c090814f1cee 0x11c42488f09050e))) (q (q (w 0x3b6a051c6cd11f6 0x6c24080eb029e 0x124478482870146 0x11c4366859511f6) (w 0xee42b687b88147 0x155c3c5879106ca 0x108421483d10606 0x3b3c00182ef11da)) (q (w 0x11c4248803f09aa 0x11fc26b84cf11f6 0xfc0908f0482ff 0x11c424888fb02fe) (w 0xbfc789417f88fe 0x1bec6b78f07049e 0x1c0c4ff8e61039e 0x124401f80bd01de)))))) (q (q (q (q (q (w 0x1bea0c5c8fb08e2 0xd941dd83011c96 0x27fc5278e6105da 0xfc05e80ef0e06) (w 0x23ec0c584710922 0x5fe238817f090a 0x3bc61583ff0aa5 0x5fc2418481017a)) (q (w 0x23ec2388491007e 0x349a0bfc14f0146 0x3bc65a842107fe 0x136424184810aa6) (w 0x23ec248803f02fe 0x3b0a0bfc0a308e2 0x5fc05184d916fa 0x6c0e38e768317))) (q (q (w 0xb0623884810aaa 0x6c73a4311829e 0x11c447d84810922 0xa1c0c5831086ab) (w 0x3bba0bfc0a302fe 0x1fa44e98cc91a92 0x3bf43b18efb0f42 0xbbc17687070e06)) (q (w 0x135c26c83cd0506 0x12143e88305060e 0x1bea0c5c1ef0906 0xfc38189ff1e0e) (w 0x36c47d84710922 0x23ec01f818b01de 0x53c05181ef0922 0x155a0c5c17f08e2)))) (q (q (q (w 0xc5458c8359077a 0x1f84397874f0452 0x2d545b68ba70842 0xb4c13d8297007e) (w 0x93433586630ad6 0x6473e8dff16c6 0x135c26d8e770022 0x5fc051814f099e)) (q (w 0x124447d818b050e 0xc4405144d588e2 0xc460c5828709aa 0x154c1e681811995) (w 0x136447f848106aa 0x2f4248803f0622 0x28c0a7847111f6 0x28e0c5828702fe))) (q (q (w 0x5fe36e86db118d 0x23420c0c2ed149d 0x62e33c8887166e 0x21fa024c0490475) (w 0x111436b42879666 0x144c0c543118376 0x165604d83fa89ab 0x228c05184d51141)) (q (w 0x14643e18ea489ab 0x17ec59c83730fce 0x131476f83071746 0x7bc23884830fa2) (w 0x1b3659988848bf7 0xa1a397c0391d61 0x2222143c17f0a26 0x27fc7018b33175e))))) (q (q (q (q (w 0x1b6c3ed83cb1b26 0x67a3c8c51308e2 0x9cc1fd850d011e 0x18fc31d84450716) (w 0x6ec36b817902ee 0x4cc1d981d3036e 0x1e4441a888b109e 0x3b40678513050e)) (q (w 0x932143c0db01de 0xa1c4504791806a 0xa1e0a780a30bf6 0x1cbc24a803d0f21) (w 0x135414388a28e5f 0x29dc0c083c0850f 0x38e43e084ed06e6 0x7420c0c7a30eea))) (q (q (w 0x38e41e083c305a2 0x226226ac1e905fe 0x1e4645087758cf2 0x1c1c1fa8ba31bf9) (w 0x17ec39780ef01b6 0x147c290879103de 0xa1e0518471050e 0x1f242a581810a49)) (q (w 0x101459887730ca2 0x120c24284c51dbe 0x19420c0c2d31cd2 0x102c71745fb880e) (w 0x1de441d47919d3e 0x1b3636688cc8ef3 0x1e4673484bf0f21 0x17ee58b85fb07e9)))) (q (q (q (w 0x153c32884071661 0x1cbc0f482ff078e 0xb4c73485fb196a 0x1ee628a84710302) (w 0x32d41e382ff0e5d 0x1ee42408cfd0a9a 0x11c40c082d31cd2 0x2cc41b883c08f73)) (q (w 0x31f432886bf080e 0x1cba3dec2d31cd2 0x1e8c3a08cb509aa 0x147c3de83ff07ea) (w 0x1ee43c88e890902 0xb4c734818101da 0xa1c051814f08e2 0x7a41be83068303))) (q (q (w 0x32b417787068e83 0x12143e88305079a 0x36e23dec1ef0906 0xf3417787c1884e) (w 0x11c424283050f7a 0xbb477e47bd83de 0x131c33785ef0fa3 0x355c1fa856b19ee)) (q (w 0xf2c37d8495084e 0x1ef465a80db01de 0x1f6e23881ef0e5e 0x2e8c25f8d9309d9) (w 0x27fc3e287db0902 0x3b407780db196a 0x6040f7872f0f7a 0x28c0a78471050e))))))) (q (q (q (q (q (q (w 0x32609080c88303 0x331c781818311ca 0x11c424182eb0606 0x1f6e28c89be850f) (w 0x131420282871dda 0x11c47818483090a 0x1f4c7408524850f 0x1ea433784d5098e)) (q (w 0x3b478381e91dfe 0x1ce44ff8703196a 0x331c14380db0dea 0x1356781847105d6) (w 0x1ea433783570fa9 0xd5e17589cb0b42 0x53c0c084d50145 0xc5412083c089ab))) (q (q (w 0xf8c313849506ae 0x3c1c0f482ff1dfe 0x1fd43d087030f72 0x32d428c85150a36) (w 0x3c0c14380db13fe 0x135423882eb198e 0x3c1a120c1810146 0x254c06d870313fe)) (q (w 0x3c0c663824103de 0x606238818105d6 0x9061fa8e690bf1 0x1bd438382bf0fc2) (w 0xc1c0f68edf0fee 0x1c02143c30305de 0x17e412787e1057e 0x125463e8035007a)))) (q (q (q (w 0x26fc2138423085a 0xbb4355828706af 0xc1c18181ed0cce 0x131427183751dbe) (w 0xa1e2388483090a 0x11fc35784071855 0xbf439782fb0cce 0x135606d80ef08e2)) (q (w 0x1cbc4ff87c11da1 0x1ce606d80ef08e2 0x11c417e84d50902 0x101c12042fd850e) (w 0x293c7558cc30d62 0x9063f483751716 0x367226ac4c70cdd 0x1c0c12047b98c5e))) (q (q (w 0xbf406d80ef196a 0xd5a3e0c28708fe 0x2e2c75586b1080e 0x7a417f835788e2) (w 0x11c423f87c10e5e 0x28c0c0828701de 0x49424a47c1829e 0xfd439488ed884e)) (q (w 0x3bc2388cb5000e 0xb4c760400781b6 0x1492598c4e3057e 0x1f2459883c11c72) (w 0x12fc26c87a30ee6 0x7445ba4b3189c6 0x1d8c137873f0f0a 0x17e43d287e48f0b))))) (q (q (q (q (w 0x1a54763866f166f 0x168416882bf0f0a 0x31f401a803d049e 0x108c2168521092a) (w 0x13642388b31084e 0x2cdc3554b3189c6 0x2cc40034b378cde 0x138c39c81e905fe)) (q (w 0xbf43e08481097e 0x2b84051814f050e 0x1f42143c4710302 0x15ac67b866f0bee) (w 0xfcc26384951aae 0x3bc06d80070df6 0x7bc58e872f0f7a 0x28c0a78471050e))) (q (q (w 0x3a7424a42878302 0xc0c26c84e31df2 0x2b842418485098a 0x11c41758cc71e06) (w 0x1ce610d85a085fb 0x1c0c57084d91e19 0x331c17e80db13fe 0x1ef6781847105d6)) (q (w 0x1c0c3de82410901 0x53c17e80db196a 0x331c78181810146 0x906143847105d6) (w 0x84c4e982991395 0xdb41bf87030ec6 0x7bc4a9830101b6 0xbac7818cc70482)))) (q (q (q (w 0x6062388181050e 0x3282120cd0f105d 0x4dc00642878eaa 0xf443c9874a85fb) (w 0xd401e82430eab 0x1e4e0008427092a 0x2b4a3dec001137e 0x39cc41747c18766)) (q (w 0x2cc600d89be8fa3 0x230a1c2c0d90709 0x19f44364b398cf2 0x2db60c08eb896ab) (w 0x2cea5bac6bd0cdd 0xbcc5ba8b3b8242 0xf8c189849496eb 0x1c1c00e8015049a))) (q (q (w 0x11c43d68b750cde 0x541264c2d8a42 0x332e6958707003a 0xb4c1c781851a5d) (w 0x125401c82429a4f 0x1d1437c81230432 0xe7c59d8e5c9a93 0xafc1638ea69b3b)) (q (w 0x349c4ff8703030a 0x1fac6ce81231a86 0x2cec238801b1a92 0x19ba693cdc5073e) (w 0x1a7c5b64db985e2 0xbc47884df7847e 0x34ac12380f09bfb 0xfd41ff85589c07)))))) (q (q (q (q (q (w 0x6c6978707038e 0x1c7c3a481fc9c5f 0x397614081fc9c97 0x15b4337834f0ec1) (w 0x3aac72e87430e92 0x2db459884c71c22 0x1e4c39780050036 0x11c411f80a30302)) (q (w 0x1e2c2b6866e8ec3 0x131c69483d1017e 0x2db405184711662 0x15b63b0801b047e) (w 0x1d842b68f011cd5 0x8fc02f801b0146 0xd4121456d88e2 0x398c3b0c495007a))) (q (q (w 0x1252694c72f1a66 0x1e746948f0107c6 0x14943e487cd0e8a 0xfbc1f8840713b2) (w 0x28c02f84710ada 0x11fc11f8b6d0302 0x109c3b0456d8036 0x1c6c38f87710e92)) (q (w 0x1d86002800101e2 0x12543cec4271b3d 0x1c144764b6d9e02 0x32843a887570ee6) (w 0x2db400180110032 0x34fc0b248ed8ec2 0x1b0c1658d9496db 0xbc4187838f1ab2)))) (q (q (q (w 0x1fcc5ba866f1a5e 0x1e8c3d282190426 0x138c76887231c06 0x11c4757869109ce) (w 0x28c25f805f0302 0x1a546dc42cb847e 0x8743a48d32861f 0x3c4697871f0e5e)) (q (w 0x8fc02f818108e2 0x1e4c7808494843b 0x30b238fc3ef084e 0x1d26665879b0436) (w 0x1e4e43987d11199 0x3b443d187bd0e91 0x147c0c084711d5e 0x1a4411f80a30a42))) (q (q (w 0x2a1442a474989c6 0x85c73147d19082 0x1c2c3ad87970fe7 0x3c0403084950e1a) (w 0x2dd6397824b04a2 0x18424a87f3049d 0x1c840788005017a 0x1d2c3cb87010e22)) (q (w 0xef45ba81fd0e86 0x1ac40e381cf06f2 0x2cc41ff84070ab2 0x145428c818100be) (w 0x8fc26c8b8b0146 0x1e5e2388c8d0036 0xdec71781ab06ad 0x17c0c080d9038e))))) (q (q (q (q (w 0x136405185150a32 0x11c4646801b047e 0x1fce723821c86af 0x2cec18e82191c5d) (w 0x1f6e28a87da96eb 0x101c2ac83b90d61 0x350c5ba87db07fe 0x323400d879706ae)) (q (w 0x11c428c851509b2 0x8fc02f81810146 0x101c3de8c2a86af 0xdec2408eab0d62) (w 0x11c406c80eb09ce 0x1e5e11f81810146 0x1d6c0fe82170495 0x1d1452786b106f2))) (q (q (w 0x348c3e487cf080e 0x604051856d0a4a 0x120400d8b8b06ae 0x3c23edc471047e) (w 0x2dd6002872f1c96 0x1d9472e82bf0495 0x19bc74385970e9a 0x2f405f8d4f092a)) (q (w 0x8741f884c71c22 0x604051856d0fb6 0x6c5c5879706ae 0x1c7c238823f0902) (w 0x17c23884810036 0x15b611f81810146 0x125438fc4271a45 0x6042388d910fb7)))) (q (q (q (w 0x28c25f835700be 0x1c92616c4e3047e 0x12543ebc1250fae 0xb1c1698ebb084e) (w 0x30b4001838f057e 0x15b425f84e30ec2 0x17c0c080a308e2 0x15b63cb8357047e)) (q (w 0x39740c283150495 0x1c0c24a8743149e 0x149466384270dea 0x1ab435887c90cce) (w 0x2c041bd8d491d56 0x11c406c80eb09ce 0xd5c11f81810146 0x135429247c98ada))) (q (q (w 0x9bc3af87cd0f4a 0x34bc05f8d2b0426 0x350c24a842716ea 0x1ac42038d2284df) (w 0xd5c13783791d56 0x125421387f31716 0x604240801b1a86 0x11c42b6805f0f92)) (q (w 0x1f6a137c23f0146 0xd5c0c084711a86 0x28c25f87c90ada 0x135613784e3047e) (w 0x1a943af87a50cdd 0x1cfc52747f386d2 0x2cdc1e1869503a2 0xc4e18983150fe6)))))))) (q (q (q (q (q (q (q (w 0x86c75d8427092a 0xafc16382d105a6 0x138c26a838f048e 0x28c23887c904de) (w 0x15b41ab823f00be 0x27cc660824a84df 0xe6c71c82d106f2 0x90c57180610742)) (q (w 0x125433785970b26 0x1d8410e8d91017e 0x38f447685210f46 0x60428f87970d22) (w 0x3abc389874d08e2 0x8fc051805f04de 0xb1c1698eba843b 0x120410e838f057e))) (q (q (w 0x147c1ab84711662 0x1a4471e80a30a42 0x8763cb823f04de 0x349c6e282cb0901) (w 0x11c41378521043a 0x8fc0c080a300be 0x19bc77487ac843b 0x85c77842438d4a)) (q (w 0x1bec06282430b42 0x348c213842d092a 0x90e1bc83690f7a 0x9be15f82d10f09) (w 0x7f6125875503f9 0xf040fe829d1375 0x7f659b869504de 0x1aaa165c1d1078d)))) (q (q (q (w 0x7f42cd866317ce 0x1e0c3c683d083fb 0x9a416383c1074e 0x1bec06281fd04d6) (w 0x108c216849518fa 0x90c3de8d23084e 0x1314242805f0302 0x138c52b8cdd0146)) (q (w 0x8fc238821d0906 0xb1c16987d683fb 0x337c1288495057e 0x3374001801d002a) (w 0x138c24287bd14ae 0x60410e84c50906 0x11c411f805f0146 0x7f429089be8487))) (q (q (w 0x28c26284850486 0x11c410e848309c6 0xe743b141fd847e 0x6043de88e48487) (w 0x348c21384950242 0x337426284850e92 0x28c10e848309c6 0xd5e0fe8471047e)) (q (w 0xafc16382d10625 0x7400a8251049a 0x125439c8c7d06ae 0x348c2138423085a) (w 0x337426284850e92 0x11c424184e314ae 0x17c051821d03fa 0x2cc424041fd847e))))) (q (q (q (q (w 0x37dc450421d8906 0xd424a41fd83fa 0x2a7c3584313849e 0xbdc5a743579606) (w 0x2e3c12542f793b2 0x367c4ad84d58f02 0x1cbc6c88495084e 0x1ac434a857f0bee)) (q (w 0x6040518eab0d5a 0xf3458e823f00be 0x15b60fe84710902 0x1cbc33780bf1a5d) (w 0x131c708857f0aea 0x1cfe01a824e8b43 0xa745714749807a 0x1a4454b824b0542))) (q (q (w 0x37fc2b58ca08ec3 0x3c400080110032 0xbd426a87628f03 0x160c35085f70cde) (w 0x1a845a744d58ad6 0xa9462e80608f07 0x1410b8acd049e 0xde40788e7b0eca)) (q (w 0x15b4387871d149e 0xfd43d18b8b079a 0x13646468cdd1b26 0x28c23885190a2a) (w 0x7f458e805f0302 0x2f43ed470f847e 0x109c10a83128f0b 0x1c843b88701149e)))) (q (q (q (w 0x8560788d2f0e36 0x1e143488b4f13b1 0xde42d08215017e 0x12045c5856d079a) (w 0x28c02f84711232 0x8fc0fe8b1d0302 0x12fc69143138e1e 0x20ec64a88268adb)) (q (w 0x834198887e8b43 0x21b42d087d10206 0xa741e2820d837a 0x293c3b1824b0422) (w 0x83405645a1847e 0x92c128821100c2 0x18477540ad847e 0x2b415f82d10ebe))) (q (q (w 0x168438887170102 0x1aac1b1836906f2 0xf342b785830cc6 0x20d437182408103) (w 0x1b8c59940ad9076 0x2b44a3887d10f2 0xf1c1cb81bd10fe 0x1a54352826f0782)) (q (w 0x2040f585790cde 0x45406287831252 0x10b424a8e350f26 0x15b42138423085e) (w 0x11c4246847d000a 0x144c0c0805f0d0a 0x1c3c11f8b1d0146 0x2060fe8313099a)))))) (q (q (q (q (q (w 0x1d7a106cec704dd 0x8341b486a51c12 0x93c2bc857f057e 0xf401a872f1bf2) (w 0x348c21384950df6 0x60423883cd0102 0x1c3c0fe8b1d00be 0x8fc0518313097e)) (q (w 0x13545db85808103 0x12fc3c2420d8ad6 0x1c743a9878084df 0x4414387288adb) (w 0xa1e3978d2f024a 0x2edc0e88b790785 0xda41278bbb05a2 0x85401e803504da))) (q (q (w 0xa1c00c81eb1a5e 0x109c21684951252 0x9bc2b6873d1da2 0x6042388081090a) (w 0x1c3c0fe8b1d00be 0x8fc0518313097e 0x1e8c26a8d9e8103 0x374c355426f800a)) (q (w 0x9bc24a80c50f06 0x399a137c6910ec2 0x1b0c17a80c51546 0x7ac2bc8e390cde) (w 0x1e8c348847104de 0x12fc0fe8b1d0a42 0x9be002823f0146 0x2fc24a820d1b3d)))) (q (q (q (w 0x141378485017a 0x2c7429087a308e2 0x20418984bf03fa 0x1d72106c23f0146) (w 0x15fc33786ab06d2 0xf344ff872f0af2 0x1e9c106856d090a 0x12fc04085210d22)) (q (w 0x60405184710626 0x8fc0fe8b1d00be 0x92c14e875e8103 0x1cbc77d89ff030a) (w 0x364075857f0bee 0x2c0452b84810d62 0x11c404084e706f6 0x20611f81fd00be))) (q (q (w 0x1e72106ccaf1a45 0x48469584950436 0x20458e8471000a 0x8fc05184bf03fa) (w 0x11c4106816e84df 0x20458e823f0146 0x3bec762416f83fa 0x15d42fb830f041b)) (q (w 0x27fc106428793fe 0x198c1c186ae841b 0xa1c1b78583041a 0x3ac1bd80a70e5e) (w 0x120c240831301b2 0x20411f805f08e2 0x1cbc14340a783fa 0xde410642878afe))))) (q (q (q (q (w 0x160c33186ab06d2 0xe74153420d8e5e 0x293c217842d0426 0x27fc3818ed10ebe) (w 0x48c6ce87da85eb 0x7ac2bc830f05ea 0x11c41e68287041a 0x7f40408b1d00be)) (q (w 0x8fc05184bf09b2 0x1d6a106c0a704de 0x74439d87311c56 0x109c24a83150786) (w 0x91c15f82d102de 0x19ac2b58d2f1cfa 0x17c0c085850e5e 0x8fc05184bf09b2))) (q (q (w 0x834242826f09ce 0x17dc350808108e2 0x29c35381fd0bd6 0x2edc178821482df) (w 0x17c2fb816f0032 0x28c25f8b1d0302 0x29c13784e7047e 0x204238820d090a)) (q (w 0xde410a408183fa 0x2045dd8b6306d2 0x139c137820d090a 0x17c23880a7097e) (w 0x2c7411f81810146 0x6044368b7d03fa 0x3a0c1fa405f847e 0x120c24080d50796)))) (q (q (q (w 0x24a2040c47117fa 0xf2c6918427085a 0x88a051c4710902 0x1c0c6a5875704da) (w 0x15ac494859d07be 0xa847008d4a814f 0x1fd4053862b04da 0x2ff424180bf1d06)) (q (w 0x15ac02f84710cde 0x3641ef89fe814f 0x120c3d3849501d6 0x35aa0b7c471163a) (w 0x337417583cb198e 0x11c441c8825191a 0x7f607384828303 0xd5a106c87d1076))) (q (q (w 0xbac66342158bd6 0x348c2118b668447 0x32d2137c5eb1c22 0x330c6c342878446) (w 0x80c301858a85eb 0xfc429243138bb6 0x194c307431587de 0x159435a86791a16)) (q (w 0x17a45f1888886af 0x209c4438b030102 0x209a1b7cb97111e 0x15b643584d581ce) (w 0x20c42d0ce3b1065 0x2dbc43680e7196a 0x35474146538d0a 0x1a86238882510ee))))))) (q (q (q (q (q (q (w 0x27fa143c471050d 0x35458981591b62 0x15b414388250d4b 0x27fc0918b7e8d5f) (w 0x1c3e1ce8b3b078a 0x228438bc1ab0ec5 0x18dc139834b0e53 0xd2e34286f30dae)) (q (w 0x9e466382f10ec9 0x2cec1e283c313fe 0x1e8c387834b072e 0xffc2a78d9307ea) (w 0x145428c85490a26 0x20a21a5c4710902 0x2b344df4731948e 0x8c436b86151136))) (q (q (w 0x25ec3b0c3270422 0x11241ff834b06de 0x1a040f381ff0e62 0x145428c85130616) (w 0x11c4240801b019e 0x1a145cb86f31232 0x1abc1fa434b8a92 0x14641ff854f1b26)) (q (w 0xbd21b7c01b0a2a 0xdd411180db05d6 0x291c41c8181104a 0x146402f856d06de) (w 0x11c424089190a2a 0x26fc2b786528303 0x1cc41ff83f50036 0x146428981810766)))) (q (q (q (w 0x246423884810a2a 0xe6439442f58a92 0x246400d870f0786 0x11c424083ff0f46) (w 0x38c41ff876086df 0x153c6c9836f10fe 0xd2c398836307fe 0x145428c851305ea)) (q (w 0x246423884810036 0x2e2c38b42f5972e 0xd2c35288388697 0x364c3d1887f0e1e) (w 0x145428c83ff0a9e 0x1cc423884810036 0xdbe5cb8919065e 0x26fa329c5130ca5))) (q (q (w 0xffc1fa86530ade 0x120400d85150a32 0xd1448c83b308e2 0xbd4342854906de) (w 0x1c3c1a542f58e62 0x194e433885906df 0x1a96387834b1141 0x2a14357c01b10fe)) (q (w 0xffc2a78d930f46 0x120448c85150a32 0x308238bc2f508e2 0x4ac098800d096e) (w 0x1ac2394c8071332 0x19bc34e87318bee 0x8942cb87631662 0x34ac1ce83990772))))) (q (q (q (q (w 0x3c400282f31676 0x364c3d1871d0ea6 0x71c00d85150a32 0x1e061e588988ec3) (w 0x1e0e10280830061 0x12543c087611d79 0x1ca43408d31022a 0x1c5c2ac81bd039e)) (q (w 0x17c246847d05f2 0x24642388481019e 0xbd40a585490d0a 0x1ca62bf81fa8e2f) (w 0x364c1808cc30e8e 0x1ac435684070cce 0x1e16433885706ea 0xd2c1e382990785))) (q (q (w 0x223c3cec3750f2f 0xd2c43d47bd90d6 0x6c3de82870e1e 0xd2e48c84710902) (w 0x364c1fa87a314fa 0x145428c83ff0a9e 0x5aa2a7c4710902 0x11f44058073096e)) (q (w 0x1d8424a470f819e 0x1ef614387619a86 0x1a1424683f50e1e 0x6c28a85190a92) (w 0x6f40a584710902 0x223a387c1cf038e 0x31aa3e4c86b18fe 0x1f5e71e86b10772)))) (q (q (q (w 0x101c00d887b1a86 0x22823edc4710902 0x1f243f9c7db18fe 0x6c3c2870f080e) (w 0x29f40e384710902 0x17c38b854f0ab2 0x1d8238bc2f51232 0x1e8c3298761838e)) (q (w 0x6c28a85191b26 0xee46a18c6a8ca7 0x38f42ac86b1038e 0x194e32983ff080e) (w 0xcec198896d10ce 0x11c4240801b05f2 0x15fc2fc48ed8296 0x1ab43338cc30602))) (q (q (w 0x25b46b387c906ea 0x71c3de83350296 0xfd43d187e70696 0x52c28a85191b26) (w 0x6c4768785066a 0x17c23884811232 0x1f240e387f2953f 0x1fce1ff84070ab2)) (q (w 0x23b43c28335153e 0x1bcc32182f50e2e 0x6c2a4805f0d0a 0xbd648c84710902) (w 0x2e5c53e865310b1 0x6c02f814f10ce 0x53e48c84710902 0x56438380390929)))))) (q (q (q (q (q (w 0x11c40e680d51c2e 0x1c5e3b0836e8ca7 0x1e8c3298839104e 0x145428c8d9307ea) (w 0x2c0e23884810036 0xffc52386811061 0x2ccc5814b318796 0x1204289805f1662)) (q (w 0xbe417a891908e2 0x11c435784809663 0x1e0c00646af9232 0x202c095813100e6) (w 0x71c0e78d310fa2 0x123423e86af037a 0x246406785490d0a 0x1abe23884810792))) (q (q (w 0x11c4240801b0d49 0x1e8c35787611232 0x145428c805f1b26 0x246423884810036) (w 0x2cc40a582f9029e 0x1abe34088868d4b 0x11c424084070fad 0x45435788a10ec3)) (q (w 0xffc2ac81bd1a62 0x123423e86a50796 0x246406785490d0a 0xbe40a784710902) (w 0x53e5988a851662 0x7ec352c6670601 0xdd42f585f30d5a 0x21ac44787c91116)))) (q (q (q (w 0x1c3c3c247838f7a 0x1c3e23884810036 0x3b941ce83991891 0x45424a89170636) (w 0xbac63f881d18b2 0x1f243ed80db0446 0x71c0e7870f080e 0x14640c0854f0ab2)) (q (w 0x6c0a78785019e 0x17c23884811232 0x53e17a85131666 0x209c0e38d430ec1) (w 0xffc52385591072 0x17c17c88ed1606 0x246423884810036 0x190c0e387828a9f))) (q (q (w 0x1e8c54f87470696 0x146402f8d9307ea 0x11c4240801b0a2a 0x153c0c0814b1232) (w 0x11c4240854f0fe6 0x2e5a0c0c14f1232 0x20921a5c331065e 0xfd22a7c8391406)) (q (w 0x6c523865307fe 0x1c3e48c84710902 0x14646c987a30e2d 0x235a38bc01b0a2a) (w 0xbe438b83cb0d02 0x1c5e47584710902 0x21f414385a518fd 0x60447588910e2e))))) (q (q (q (q (w 0x11c4240891900be 0x60628c85150e1e 0x3640b78bab1c5d 0x32640e988df10aa) (w 0x1a0409988d71a62 0x34640a788691076 0x123423e82f90696 0x33c2a4805f0d0a)) (q (w 0x1c3c23884811232 0x60418685190a2a 0x31640e7881e8b4b 0x23ac43e81330f3a) (w 0x1c3c067814f1076 0x1e140c085190a2a 0x120448c801b0b4a 0x1b4a38bc05f08e2))) (q (q (w 0x144c41d83b305ea 0x60428c85150e1e 0x1e8c2038c7e85eb 0x53c38b88eb10fa) (w 0x16943c282f5066a 0x2464240801b0302 0x17c23885190a2a 0x60661e8828829f)) (q (w 0x53c691842710fe 0x2bcc44442f588e2 0x278c10a80a70dc6 0xbe444288270d5e) (w 0xd8c18581ff040e 0x2e5c48c80cf0d5a 0x13bc6828d568b4b 0x12546a78b8b1b62)))) (q (q (q (w 0x2c946ab471788e2 0x5641dc831d0082 0x20a406a87178e2e 0xdec2d28d43092a) (w 0x144c70886ad1a9e 0x120400d82f9029e 0x131c1f9891908e2 0x216a17ac8a105ea)) (q (w 0x1cc40645a580be 0x16940de878382c2 0xdec3818797038a 0x45405e8d430246) (w 0x33c17c8427092a 0x246423884810036 0x1c041ce831c8f0b 0x3c4697871b0082))) (q (q (w 0x165c3b287a88f2f 0x34ac337839d0aea 0x1e5c3cec0bf1676 0x353c1bd8d43092a) (w 0x348c2638e111d56 0x53c5c5887f0f0a 0x11c4240801b05f2 0x22843c2c14b1232)) (q (w 0x1f3c1b742f585ea 0x350c29287610f96 0xfbc00d86b106f6 0x11c4240840707e2) (w 0xbe435788a106df 0x1d8623884810796 0x131c7558d4f0e2d 0x30f408f84271a46))))))))) (q (q (q (q (q (q (q (q (w 0x22443c2883b01aa 0x53c3b082f511d6 0x246423884810036 0x11c4213818085eb) (w 0x1e7438b87968ec3 0x353c1bd8d43092a 0x348c2638e111d56 0xbe40a7887f0ec2)) (q (w 0x246423884810036 0xcec2d247179716 0x21fa17ac2f50e2e 0xbe40a782f506de) (w 0x222217ac8a11232 0x10b42c5859b0ba2 0x15fc6918887084e 0x199c331830103ce))) (q (q (w 0xdd42f486ad1d56 0x17c42c886b0f92 0xbd424083c9029e 0x15fc6c3471788e2) (w 0x31fc1ba8cc30602 0x120c06d822305d6 0x21b43b0c4710902 0x1c5e17a805f0e2e)) (q (w 0x101c3e48c7f06dd 0x1204241814f0e2e 0xf0217ac47105ea 0xdbe1808d8704ee) (w 0xe7438bc5970449 0x1e1624783190636 0x1e5e1b283710ec5 0x237a17ac2f51141)))) (q (q (q (w 0x1e541e880a3127a 0x125408a8e171932 0x6c0a78d23084e 0xd2c48c84710902) (w 0x192c46840a385ea 0x2ddc6cc86e30c2a 0x1ac41b1830b03fe 0xffc20388d71186)) (q (w 0x1a0441480a30796 0x33c0a78513172e 0xd2c23884811232 0x2a1443440a385ea) (w 0x2dda3cec2f500be 0x784671800d11ea 0x33c07888430176 0x226a3dec14b05f2))) (q (q (w 0x1b8c3de816f175e 0xfd43918897113a 0x53c2898427091e 0x28c3ce84810036) (w 0x33c1a5821508e2 0x226a0b7c2f51232 0x3264748821115b6 0x1e740b78495022a)) (q (w 0xbd41a584710146 0x2a1446b416f9146 0x28c17a868102de 0x5be34088988147) (w 0x1204051879d8796 0xef415340a388e2 0xe401d81590772 0x1d7c24a86270082))))) (q (q (q (q (w 0x352c3ae811d0fda 0x85405385750cde 0x120400d8b8b019e 0x353c35682f908e2) (w 0x24f2053c91901aa 0x81405388d71866 0xc2c1868b971052 0xd2c35683630d02)) (q (w 0x228a053c919019e 0x131c70880a7150a 0x28e17a80a307e6 0x29e41780e710e5) (w 0x199c63f83751c35 0xcb2313c54f104a 0x45443b83b30462 0x109c21684951252))) (q (q (w 0xf2c31380e71a46 0x2e5c48c8481029e 0xbd423880a3041a 0x162c2e888328f7b) (w 0x109c21681e70b36 0xdd469185e90602 0x20c4333866318fe 0xf240a7854f104a)) (q (w 0x2e5c05184710902 0x47461547c98f7a 0x3546918427092a 0x120400d814f0f92) (w 0x1f263de891908e2 0x1a843e8c7d30629 0x1f42350c3d9197e 0x21d435084951c2e)))) (q (q (q (w 0x1f242038c7f104a 0x6c17a814f0f7a 0x28c48c84710902 0x28542a7414f972e) (w 0x28c48c814f098e 0x1a8635286ac829f 0x31fc1ba87bd8afe 0x29f443e47c990da)) (q (w 0x53c2d283350146 0x1d540fd414f85ea 0x1ab43338cc30602 0x53c63f8375080e) (w 0x120400d80a30f92 0x28e02f84711232 0x8ac006838711ed 0x24f41938143027a))) (q (q (w 0xbd6429814f8766 0x1c3a051c0a31141 0x28a387c5190a2a 0x72440247c98cfa) (w 0x176c2ff858a8fa3 0xe6434e866e8bb7 0x2fc59d84950f0a 0x17fe0788d43000a)) (q (w 0x16123c2c6790145 0x18fc0dd47d78ad6 0x1fce1da8c468fb7 0x21e2476c70f1051) (w 0x2092501c83501ce 0x27f64fe882101da 0x11f428386dd1d2d 0x27f42898685091a)))))) (q (q (q (q (q (w 0x39c4184a15814e 0x23b450a4a4790ea 0x11c43e48483041a 0xed469d48ed8146) (w 0x5d47718272942b 0x2a7e0cf819b02ee 0x20c0ba825d0019 0x9760e9819f0336)) (q (w 0x1c743a982870bfd 0x11c46c987a307ea 0x5f43c085150a32 0x120400d869f00be) (w 0x21fc0a584710906 0x21b23c0c0a311da 0x12041e583f5050e 0x146423887c90906))) (q (q (w 0x27744254af38a2a 0x21fc3c08af310ea 0x210a3c0c7850f92 0x37f43af478593ba) (w 0xb141678575044a 0x10b4734864b1252 0x193243ac4270846 0xe7416289cb0542)) (q (w 0xc041b283710ebe 0x131c33785750af2 0x21d617588751a46 0x109c21689290449) (w 0x1a74691826d1bfa 0x9b63ab866f098e 0x5fc44b82c906ad 0x15e4180836310ea)))) (q (q (q (w 0x1a7c289805f04da 0x27fc0be80cf0146 0x1d5c14387d3062a 0x120400d82230e06) (w 0x74c238848301b6 0x23b43c0887f05d6 0x1e543e9831507a2 0x120400d886d050e)) (q (w 0x1e0423887c90906 0x3b4421426d90fe 0x9b4263c86d062b 0x9b623887c90906) (w 0x18b234ec6150da9 0x2bd23c0c64b058a 0x76c42448758fe6 0x9b445148ed83a6))) (q (q (w 0x9cc04783fa84db 0x67c0cd817702f2 0x285431c838b130a 0xc344b68a7c95e7) (w 0x2c0e19a8a7c92db 0x2c9659986db10ca 0x1c3c414851300be 0x74c0ec88049663)) (q (w 0x6f42ac8457166f 0xfec0418bd0969f 0xae4145800d0716 0xff4003428b888a) (w 0x5e4145803307f6 0x1114067830d02ea 0xae64b78a7c800f 0x6dc0dd86d7000e))))) (q (q (q (q (w 0xc3428981330766 0x2d3c003c0ed0a2a 0x20a4598896d01da 0x111602f870f1232) (w 0x141c4bd838b19e1 0x120c4fe80a71406 0x11c40bf86d30762 0xd5c0f188088e1f)) (q (w 0x141c412838b1cde 0x258c401496d8dba 0xe2c1ab81bd03c6 0xe5c1d8896d01ce) (w 0x29c28386dd0da6 0x1c3c48c80cf13fa 0x17c581885e8763 0x144c22283b1186e))) (q (q (w 0xec613687c90146 0x111609981d31331 0xa32387c3350a92 0x25b609981611506) (w 0x23340f0850719c6 0x33c07688550e1e 0x83443e83350906 0x1f2413683b110d2)) (q (w 0x11c4246847d0146 0x28e289805f0d0a 0x20a4106c0e50ca5 0x9b6051851919fa) (w 0x4c4006800f0bfd 0x223c0e98d310256 0x1a14246886710a6 0x20f21d8c14b019e)))) (q (q (q (w 0x3c00645ff83a6 0x9b433e83b08ca7 0x152402f847108fa 0x12fc3d184db09b2) (w 0x33f4391875909ae 0x20e2136c5190146 0x28c26c867d1d42 0xaac485801e8763)) (q (w 0x20c1da809d0372 0x23dc01883870326 0x4c40068071040a 0x40c0e98d310256) (w 0x19f443388530676 0x9b424283c90762 0x1a14238848d08fa 0x13642a4851300be))) (q (q (w 0xbd200fc0a309b6 0x136c26c8b970cfa 0x327a04ec34b0146 0xc3404e826d8296) (w 0x7e05184d9003e 0x208204ec4711879 0x1aba155c841187a 0x75c3be888b04de)) (q (w 0x6042898685110a 0x11f469184270556 0x12fc2668471091a 0x1e420c0c0a309c6) (w 0x1f6474188e30f02 0x75c3e687d30efa 0x144c342848d0a4a 0x214c4658839099a))))))) (q (q (q (q (q (q (w 0x12fc74f84010816 0x101424280e501aa 0x20e404e84271d3e 0x11c423e8181111e) (w 0x2720c0c0a3097e 0x139444788390e3e 0x28c25f818109ce 0x2df20c0c01f0cfa)) (q (w 0x28c25f8d2309c6 0x5d404f42ab803e 0x1c4039806b001a 0x40c2d2833b02c2) (w 0x32ac08a841f11da 0xaac4218513084e 0x2df204fc181003e 0x27e051809f09ce))) (q (q (w 0x32aa0c0c5eb0b11 0x24f408a8d23084e 0xd2c05184e3097e 0x219a00fc09f003e) (w 0x214a155c05f0cfa 0x396c0aa42f58cfa 0x53c17a80e10382 0x9b4155834b121a)) (q (w 0x7e04f830d003e 0x12fc26c84e31a45 0x27e04e84270146 0xd5a00fc01f10d9) (w 0x18fa0a7c6dd0716 0x15c0ac426d8462 0x4de09b89428557 0xbd605184d9112d)))) (q (q (q (w 0xbe42b68ea1104d 0x2cec0b880c886af 0xc14242801d13fe 0x11c411182eb050e) (w 0x185461d41718e6e 0x1b6c40186d7106a 0x20e459983b303aa 0xec2357c0e70763)) (q (w 0x152c28986af1d42 0x146467e817106ae 0x12fc26d84d71b26 0x35321d8c01f0146) (w 0x20d430a8af30b42 0x2ccc1d986db0dae 0x33c0738cb51072 0x5c41ab854b0a26))) (q (q (w 0x135c6c9851919fa 0x7c05184bf09b6 0xbb46a843b18762 0x15fc2ba82c5060a) (w 0x20d46a6864b0c9e 0xecc36b86db0c2a 0x121475088391666 0x168628c851308e2)) (q (w 0xd5c2d083b113f9 0x135c6c98cfd02e2 0x12fc28c84db0a96 0xd5e00f82f90146) (w 0x6fe0df811f1d51 0x232c74c83cd1671 0x36321d8c471090a 0x7041b987ff058a))))) (q (q (q (q (w 0x232c28986cd02fe 0x20bc05381bf0762 0x7c17c805f06ae 0xe2c54f417f85ea) (w 0x222471d895886af 0x21040e98357142a 0xe9a1abc033111e 0xf1c327834d054a)) (q (w 0x29f21d8c2d512c6 0x16860a588671ace 0xd5c02f81d3000e 0x1e9c0b880cf196a) (w 0x52c28c8cfd09ae 0xbd40bf84db097e 0x144c05184cd003e 0x33c65a83570572))) (q (q (w 0xbd4266851300be 0x33f426b87a702e2 0x7c26d817f0a32 0x2e52003c0a3097e) (w 0xc0c2b582b986ca 0x27fc5d782ef1112 0x62c44583cd0db6 0xc0a0c5c88f090a)) (q (w 0x15ac4ff82ef0572 0xe9a15cc485079a 0xd8c1e1830305da 0xae46a6861b04ba) (w 0x1a14238848d08fa 0x28c25f87a7099a 0x97602f885900e6 0x67c0cd80871435)))) (q (q (q (w 0x222450a83a78716 0x202c42081d304ba 0x1334003818b0762 0xbd444784710a26) (w 0x5c42a5854d0f0e 0x146467e84d70f4e 0x12fc00f84db02fe 0xb7c058425d8146)) (q (w 0x5dc0c883b504e6 0x4c404981b50376 0x97407b8101001a 0x62c1d8880b00e6) (w 0x15342a5851308e2 0x21040e980070f0e 0x5c417a805f10b2 0x146467e84d70f4e))) (q (q (w 0x28c25f84db02fe 0x269c1ab4007803e 0x144c42080070066 0x1e9c0b882f5099a) (w 0x5fc28c8cfd09ae 0x28c25f801f09b6 0x5e4738828a800f 0x6ec36b83b102ea)) (q (w 0x4cc1d98b25051a 0x152c2668b030bfe 0x1c2d087870a9a 0x33f426b87a702e2) (w 0x12fc00f84db0a32 0x144c17a817f0146 0xec4403418b80be 0x1b6c0dd88650126)))))) (q (q (q (q (q (w 0x344c88b330766 0x9b436b41918bfe 0xecc36d893b0376 0xcd4599813303a6) (w 0x62c07b81010322 0x1e1c2a6854b0b42 0x1e9c0b8805f000e 0x12fc28c8cfd09ae)) (q (w 0xbd40bf80a309b6 0x35320c5c01f0a26 0x8c430a884d159a 0x24ec36b884f0422) (w 0x2ccc09983b30db6 0x62c41e885312de 0x33f43d38171000e 0x146426d854b09ae))) (q (q (w 0x28c25f851300be 0x1e0bf82f5003e 0x217c0bf8b031109 0x12120bfc00700be) (w 0x149420287d3196a 0x1efa0c5c4bf1a46 0x62c75287c502e2 0x5c62388223097e)) (q (w 0x1c0bf82eb14ee 0x1e00f80a305ea 0x23c0378d5d0171 0x264139800d07f6) (w 0x5dc0ba81790126 0x6ec0db82bd1006 0x2b41d98e6905aa 0x5fe20f85490a26)))) (q (q (q (w 0xa040c5c74303f5 0x7435586f50afe 0x381418183070cce 0x17c073811d0232) (w 0x209c0eb817e8323 0x32ac08a81911042 0x11f4691842706ea 0x12fc2668685091a)) (q (w 0x2e5c0038549003e 0x20e20bfc0a309c6 0x89c153425d8ef2 0xee41b8874f0e02) (w 0x1eec176859b077a 0xc1c213842f085a 0x13b40ad83050f12 0x5400e80011d3e))) (q (q (w 0x39c2428e99080a 0x17c238817f04ba 0x152400f80a3097e 0xb0c3ff417f800e) (w 0x9fc014807f044f 0x1c543998173031a 0x356c183801d13fe 0x47408c83730382)) (q (w 0x12146918427092a 0x152425f847104ba 0x139c00f80ed000e 0x1fe051817f09ca) (w 0x45442d83351279 0x11c46918427092a 0x1fc2a484bf00be 0x28c271887f000e))))) (q (q (q (q (w 0x5cc61b85a082e7 0x1c03f805f10fe 0x5ce06d8d8680ff 0x9bc73482cf1b0d) (w 0x75c056417f86ea 0x1a14246847d1042 0x5fc04f84cd0a26 0x348c21384950242)) (q (w 0xbac05184e3097e 0x152403f84710446 0x63602f801f000e 0x2aa136cbb71775) (w 0x9b46c3827f04ee 0x5fc0c688431532 0x3bc37a870b00ca 0x1ff41808cbd0242))) (q (q (w 0x108c2178375092a 0x138c04f8d23084e 0x28c25f84cd00be 0x11c411180070a92) (w 0x27e00f807f05d6 0x5c20bfc7170cdd 0x1c2a480a3013e 0x7ea003c01f00fe)) (q (w 0x1f543a1866f0af2 0xdf406487070dea 0x121400e836b0306 0x3b427389530606) (w 0x1fc11182eb000e 0x12fc02f8471003e 0xea413940078146 0x15ac658401f875e)))) (q (q (q (w 0x1e00388a280ff 0x6c01f8e130df5 0x2f424084910aaa 0x27e23888fb1232) (w 0x83470b8e7f0909 0x108467e40a388e2 0x734064c0a30aae 0x136447d8491121a)) (q (w 0x27e0038471013e 0x124401f8dc71231 0x7f20b8c8fb08e2 0x124441481cd0192) (w 0x1c238809f11f6 0x32608f88fa813f 0x60e23882c10905 0x27c0c6c0c91051))) (q (q (w 0x10fc367409f800e 0x15e4261866e841b 0x74472826f8e0e 0xbac3fe848512a6) (w 0xc0c683826e8517 0xa12137c485060a 0xdc42f781f5059e 0x1f4337869b0ebe)) (q (w 0x1c5422e8beb0ad6 0x1edc6ab83f505d6 0x10840b889ff1856 0x2f400d8cb507fe) (w 0x12040c181c7039e 0xfc2aa89190aa6 0x1f647d84710922 0x21ec0b8c1d31c85)))))))) (q (q (q (q (w 0x454246886710a6 0xa162a383fa8307 0x5c2153c67d10ad 0xa9c43685490d0a) (w 0x136c34285490306 0x52c03e805f09b2 0x27c00388fb022a 0x2022153c47d091a)) (q (w 0x14fc14242c18126 0xa9c33e883e850b 0x17c342847d0306 0x136c26c88fb0a92) (w 0x1c04f814b00fa 0x1f426c88a08307 0xa9e04f814b000e 0x124217ac1cf13f5))) (q (q (w 0xdae23883579daa 0x398421082b91b3d 0x203444c81cf0aae 0xcd425b8d730cf2) (w 0x123423e836b10fe 0x4540a585490d0a 0xae62388491007e 0x12dc406807302c5)) (q (w 0x27fc73081bd039e 0x48414580cf01de 0x1a14246847d0572 0x136426781150a92) (w 0x124447d803f09ae 0x1c03e818308e2 0x1694153809f0296 0x52c03e84db1086)))) (w 0x3ec007013e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,4649124499310699536469),(15,12819292332),(16,846777897163235461),(20,18135842856281024290144260),(36,1035923583082487951),(38,7969822193993922060423),(47,544992735355641897),(59,92369178460297),(60,495452590638030889),(62,4649124499310833754197),(63,727940178971597763232290635782),(64,255046176864339887379362463769),(72,5476443726140886613743508215889926),(75,981896878684758151),(78,391859901523484697),(81,123616244115806031739822103),(83,8264952076524132671509),(86,2765598695638565657214180729754052746445324312),(87,8412530502476195242009),(96,8892262985418631422092),(100,423386199433338905),(101,7969822190145161552008),(104,1085494518219399313),(110,1823973793681547270),(122,247720521641435143),(125,117108257235078),(132,65289853400915678338285701),(133,117108257234996),(137,954862087519248519),(155,7010591510957722378375),(159,14429642884),(167,5172640914601323059104852424761492),(183,1482852),(184,5030592243528567699616438647201942),(185,2028451428307688431336882121646086),(191,5963330505628775702391204922843142),(192,4612194982366663966756),(194,34088081924117),(197,14315123785353289572356),(198,684598826245988407),(199,68726725247027),(200,2535600813381247291308073235456023),(210,8228238735114278961292),(213,68725651120160),(223,3210116305033042796564),(242,77380661380305078736593041),(254,414377900465627161),(262,1153061707239252167),(266,455616643811156761033868877916),(270,30226540096645993136242764),(273,391858251249393671),(275,238716620921610257),(286,1035932930072174726),(288,42540326452410889806135926146932146200),(289,1819488887966720044),(291,468396903785209861),(292,55528894341140),(302,8301719449590213034008),(310,2535558722513438571090238933188645),(311,171522918010841304290395776262076853534726),(322,17114587340),(323,15089828512194930057237),(324,9445818464106941382829),(326,549711874266452900061037904020),(327,8744747577974843482260),(335,30239925592079),(337,84023517582450822507331602),(341,144128933447737351),(342,1144046262788145329),(344,77077507516117049029140630),(346,999917878961823879),(352,810726557068197904),(356,139103052759068),(357,87046201057357820613296144),(358,277325772619590373231051546670),(371,532369834232716843631435153543),(378,62128917299217),(379,4560675277313570407386146054045632500519567378),(382,824242854582960260),(391,563003834994483255),(392,9408839390521353044118),(393,1085493417432424617),(394,85767611654165),(399,1121523314164293758),(415,1121527164670107745),(419,1116994424628510761),(421,55919571480725637013626965),(425,2576098779594782961546606078746642),(426,232760535889618931535023636501),(427,1906761930002791852081350944415765),(432,1148517422460141725),(439,247606748421128088847904817158),(450,3431477246561202905094),(451,103915996954781),(452,139100905971886),(453,139100905914525),(455,468400752277233669),(458,1135011022027194523),(467,76472675441732034132869265),(479,508966138500735047),(506,224306412503116),(536,38387453479846891496267846),(537,972895730301067399),(539,9445746396616225054880),(542,118761685901462),(546,5030592243528567713134934110707860),(547,68725181653069),(573,33853944789827131569438764),(579,4612140928724500062228),(588,8301953676907440742550),(610,52232909922324),(611,98966516178965),(618,6715299436706505596949),(631,2535603285634474602736541807820806),(659,118210252169382),(679,9297969744653612449816),(694,6715425574331791884309),(714,119860458823823),(720,77078318983688612271800360),(722,756671264831758421),(742,1148550411634647238),(743,1121527164602982497),(749,9335137994714465509540),(753,1117020816129425449),(765,1010193228048634083570570797104),(772,633898146676441616215547707565),(775,5192923328738667914020240177209492),(776,138554573168781),(787,623976187070087520754657173528),(788,6612379995671306050116424070217734),(799,131957436235919),(809,9798991877),(835,454896551404675113),(836,563017031214735452),(846,1153061707239112815),(848,563000534983155748),(849,741805673227817892935831497199108707972097959504237445124),(850,67623992074276),(890,213856219611140),(891,172880225806060309890126654625872573833239),(892,216055242866692),(894,118209782145156),(895,1121500773102297238),(896,213858904293420),(897,222652312633348),(898,3318039),(899,224851335888900),(900,468429892288651341),(904,3318025),(905,3350793),(908,3318031),(910,3252501),(912,3318037),(913,3350805),(915,3252503),(916,88255606532848564664836100),(917,16979230772),(918,3350807),(919,3837314625581896466439),(920,563005484933021741),(922,3318043),(923,3350811),(924,4058752127206894788649),(927,3837138962656239214599),(928,238715522013962260),(930,3219749),(931,3252517),(932,468400752277250055),(934,3350821),(937,3252519),(938,1319609671501783044),(940,3350823),(941,216057927548972),(942,14646976032994075500562),(943,217707194990636),(944,37782326455726624783900712),(945,222105241501740),(946,224854020571180),(950,14499402080404399087634),(951,14905230450026009223186),(952,213861052039244),(953,216060075294796),(954,2072676),(955,572024229395554366),(957,69826370846779),(958,42374172999981008267325882664245002392),(959,972895730905170070),(961,55616823422429918951276560),(962,85768417222709),(966,3219781),(967,3252549),(968,307043285734533586578026397724),(969,8264708851355110244376),(971,222105442885678),(973,3252551),(974,99511507198021),(975,3318087),(977,222657145061452),(978,218259904036963),(979,217709342736460),(980,224307217989731),(981,216060880781411),(982,222108194734179),(984,1153061708514443471),(985,32946549363266367393218604),(986,3318097),(988,1148550411634647206),(990,37782953708079374922121269),(992,140202632208495),(993,3318109),(995,69827377455136),(999,3318111),(1000,702640708921819161),(1003,468430992873914404),(1005,72544367756494956485935254),(1006,3837377668281373466665),(1009,138548934582325),(1015,125352446599209),(1016,572025878662783005),(1017,9445881505701805949078),(1019,18135842856281025699545094),(1020,1044962120432017577),(1021,3732416498465690024694163004235870),(1022,32989040254996),(1024,2109620692289712716710386317246500),(1079,67625669918740),(1080,123703514759270),(1082,9445881505701604622486),(1138,30226281806164425760096260),(1142,88520954478620),(1143,8855473083358559150134),(1144,689131017068421254),(1145,84122438606985),(1146,828761848849604741),(1147,6936804533563372576901),(1148,69827377741886),(1149,51682885672982),(1150,67626139820100),(1151,68726255427661),(1152,69825297276990),(1153,382838957232504857),(1154,382838957366747161),(1155,1148536666665377990),(1156,990910679572062229),(1159,572024230469492798),(1160,15101321420),(1161,51682885394454),(1162,959353042293014660),(1163,34088551882774),(1164,50583374045204),(1165,122060287959193),(1166,99516071190662),(1167,6936791011218812985484),(1168,10268893316),(1169,270245118056046617),(1170,12147720312),(1171,8302007711854148894856),(1172,495453140528439366),(1173,119307280253024),(1174,119305065463832),(1175,77077913186856835860447374),(1176,192970331111500),(1177,140200551858348),(1178,119307280056404),(1179,3689691126247949672454),(1180,119307280056406),(1181,1148519072331514006),(1182,140200082071702),(1183,136904298913942),(1184,572017632124526614),(1186,837769048171552933),(1187,855784546662293654),(1188,8412724170455587283040),(1189,100615448477828),(1190,6825997952935096811548),(1191,689132662241525788),(1192,3172948079714691497988),(1193,30240126828564),(1194,141304224751742),(1195,84122639433780),(1197,3320765255823988736044),(1198,828762948092739719),(1199,2039860),(1200,983092),(1201,62126567981073),(1202,12818186272),(1203,140202229817497),(1204,563017029805056045),(1205,121510330744989),(1206,36890539468761467889561383941822382214),(1208,9445872508950931939516),(1209,9445872508949925167261),(1210,136903761535062),(1211,136901479833663),(1212,8855464059666629992472),(1213,140200551833772),(1214,1153060607592603709),(1215,47834460618772),(1216,69825498669118),(1217,77380587521269540660576461),(1218,139103053660317),(1219,46733808001044),(1220,9445881507353825247385),(1221,8191340745016902598798),(1222,572010484828921878),(1223,118207768879236),(1225,127007486173270),(1226,14967038078),(1227,2039892),(1228,5030592243528567713122289458528404),(1229,68723033915428),(1230,68723168157732),(1231,68727664713757),(1232,69827377725500),(1233,69822679760934),(1234,707149264137011332),(1235,86321931657350),(1236,69827377725493),(1237,454896551270432809),(1238,65288783422205409042309253),(1239,45633759518740),(1240,201766424133708),(1241,33854018585810625662386222),(1242,563017029335293981),(1243,906210496653181138927253831743),(1244,2140029502323630850052),(1245,30829748465705265861550086),(1246,32989040255012),(1247,3689754181594427990020),(1248,554002134774620196),(1249,572010484829143110),(1250,139102919516317),(1251,69822679744544),(1252,4058752127206357917734),(1253,34088551882790),(1254,3837386693623106936873),(1255,99516339626118),(1256,68725651152941),(1257,3837377660034230853670),(1258,508962286787174438),(1259,572010484829167686),(1260,69827377856604),(1261,69822679785510),(1262,53332018634781),(1263,562996686356914201),(1264,572010485164728345),(1265,8855464076159572877366),(1266,140754603065559),(1267,69827377741879),(1268,633901471333153050184327495884),(1269,572025878663061559),(1270,8855464076159304409142),(1271,9445818464106941358256),(1272,6715317451105014849557),(1273,68727664943149),(1274,563017031214342189),(1275,38388007008284184792236081),(1276,120411020517526),(1277,508960090515308561),(1279,218254266122244),(1280,414377898519330836),(1281,8855247886883912065045),(1282,633901471333153050184327233708),(1283,99516003876888),(1284,8191210155471317213334),(1285,131956697178221),(1286,201764276387884),(1287,563017029805252677),(1288,127005875298344),(1289,127004800630824),(1290,140203236507823),(1291,1040433780048076967),(1292,382836208453320729),(1294,125350030385157),(1295,67623992074260),(1296,563000536660877337),(1297,563003285439946777),(1298,684615869347307573),(1299,140203706269759),(1300,563009333223923732),(1301,554002134774620228),(1302,69825297104947),(1303,68725651431484),(1304,563000536661000252),(1305,2039932),(1306,122060556427421),(1307,140202498285725),(1308,382835108740366361),(1309,141304224751728),(1310,71333560125763489279221905),(1311,1475820599486753849348),(1312,79172421296209),(1313,66497856775238581375606917),(1314,572008833883758630),(1315,8412526029114077519893),(1316,436895898602283028),(1317,436900846605959197),(1318,140203706269879),(1319,222105241526313),(1320,113263389155483),(1321,38387896282777701094899756),(1322,30240126844950),(1323,562997787881611284),(1324,68727664902197),(1325,238708374114467845),(1326,8117414157133615890579),(1327,62870636653085369849487502),(1328,68725651243059),(1329,563000534983155732),(1330,8560118009300698333224),(1331,72845455256526777146785932),(1332,86321730322579),(1333,117110270566547),(1334,140203706269883),(1335,68726725247005),(1336,62870046267194771252543621),(1337,562997787881611289),(1338,33854018585804027250196524),(1339,46732801359901),(1340,562996686222671901),(1341,4649007398023202455628),(1342,140200082071705),(1343,563017030140862524),(1344,761192459464155270),(1346,140200014946457),(1347,4685981958661636603942),(1348,562996688168656916),(1349,508960090381090833),(1350,67626274054214),(1351,32988100558865),(1352,66497856833787026402869393),(1353,1013428677844263110),(1354,1013430327178879174),(1355,69827176046639),(1357,140754602959031),(1358,109413756493959),(1360,1144046262788087982),(1361,38387490413869084560539692),(1362,468430991934283783),(1363,65289927187904618030112904),(1364,4685981958661636407358),(1365,77380144799411771631329440),(1366,77380144799408473029337248),(1367,77379554463061318959366301),(1368,563017031214735420),(1369,7969822190145161576581),(1370,9187564043226247266488),(1371,6936804533563037032601),(1372,1013431976379195542),(1373,8117414171977224265876),(1374,126451958226985),(1375,1080989263015518249),(1376,1040432681274491015),(1377,8191210148874247389329),(1378,563009332753956893),(1379,9445746397715736297553),(1380,131403989049519),(1381,824258249356419222),(1382,495453140528439334),(1383,1148541614534877334),(1384,125352446664809),(1385,140202632265839),(1386,131951059410985),(1387,8191183131675536392342),(1388,1148519072331563158),(1389,544992186539229222),(1390,9445746396616224669791),(1391,68725651243067),(1392,562996688168853533),(1393,69827377872958),(1394,1135007172124975158),(1395,1135033560404377661),(1396,10470006845),(1397,16912711741),(1398,140754602934335),(1399,37783101318059662709923844),(1400,131949516365865),(1402,1153061707238981804),(1403,8855464092651978825812),(1404,77380144799411771899838671),(1405,9408924968811891458255),(1406,4612194980714644938793),(1407,69825297080375),(1408,68725651234845),(1410,3136320334185749331972),(1411,508960089911697440),(1412,69822209974304),(1413,118210788769887),(1414,382843355748802580),(1415,31131979875570177766735876),(1416,69825296998447),(1417,1787959290313760772),(1418,4058752127208773836841),(1419,1837530776884428881),(1420,1270064574820999191),(1421,144131132672245765),(1422,563007134804648013),(1423,3173083187703512612868),(1424,4648863265240792809516),(1425,31434100668023790842880008),(1427,62126433837088),(1428,118207835963539),(1429,118209647976595),(1430,4132476041012858945552),(1431,3837377657284981891077),(1433,140754602934455),(1434,15089819488501457166344),(1435,88520953921552),(1437,47832917008403),(1438,34088551653395),(1439,1117018059497611305),(1440,53332421550148),(1441,572010485097603104),(1442,68727664844845),(1443,1148557009375387838),(1444,572019281391763503),(1445,4501460462632102674469),(1446,391851654649405465),(1448,37478951172067865758367772),(1449,25389360799403214108672004),(1450,2072628),(1451,1085495069048758447),(1452,3837386691973973729321),(1453,126455112474729),(1454,572019281996062790),(1455,69822679752751),(1456,34155991781788153232621605),(1458,53199119357155448965890183),(1460,563003285440167968),(1461,572025879736918076),(1462,65288783381669163501142148),(1463,77078319276465475716628670),(1464,3099395315889445421062),(1465,1148557009375576286),(1467,1153061707239055532),(1469,4685941425713019543593),(1470,1482876),(1471,30239858483222),(1472,807173781578177826368549961734),(1473,38386863166017186210103340),(1474,50583642480708),(1475,1035953266741813289),(1476,468430992672219143),(1477,8389361723),(1478,463926292258414633),(1480,382828510462550021),(1481,486445941273698340),(1484,3837386691975785865248),(1485,140754602877111),(1486,1135029716073300092),(1487,486445941273698372),(1488,999917878961037335),(1489,468429892825489444),(1490,37480832969669508069965873),(1491,307042983687456031321362907180),(1492,8523595835),(1493,544992186538844167),(1494,3837377684775725842509),(1495,1153061708514517214),(1496,1783460090746355756),(1497,572024229395554336),(1498,4501496501875354517541),(1500,140754602934444),(1501,4612172464368527114300),(1502,1004420926618452022),(1503,1824027674583752780),(1504,1783495277937418316),(1505,140202162454711),(1506,563003286044188704),(1507,563003284902903825),(1508,563003286043754525),(1509,122060219670551),(1510,72845455265533976401526924),(1511,68726725247067),(1513,9445881515601102094542),(1514,69827377872990),(1515,77078319244940828349309135),(1516,66498484090639526938181777),(1517,8892267488468502978700),(1518,4021863141561068068946),(1519,3837386693622704234528),(1520,132503634845865),(1522,1468220762757849127),(1523,33853944789819434383802372),(1524,2271899776764091374508365482336317),(1525,56628540227631),(1526,463901001544548359),(1527,2089231806845254059076751080964100),(1528,468430992672694351),(1529,7674638256168252850309),(1530,32988368936977),(1531,855785096552505513),(1532,1148538315999994054),(1533,10773389459995748507652),(1535,1148554810150944999),(1536,131407277514886),(1537,123709890928846),(1538,33853944789819433645621292),(1539,53332622876701),(1540,68010157747887788702957702),(1541,572025879736934494),(1542,4612194985665400447024),(1543,65288783413198209519108242),(1544,86322065752196),(1545,9445746397715736297565),(1546,569517707998561897618575900820),(1547,8486515702584237539465),(1548,15101255833),(1549,7969822202789545279623),(1550,563012082607030325),(1551,999917878961954969),(1553,1035946675980648582),(1554,7969822190145161461895),(1555,572019281996005438),(1556,7969822190145161560199),(1557,3689691126247949647876),(1559,55616491367525793297211525),(1560,100615448576132),(1561,12282159236),(1562,8486358059002946240680),(1563,140204712927415),(1564,101167352037511),(1566,391858252256043033),(1567,563012082606710825),(1568,53327991848980),(1569,436895897662758937),(1570,572010484829167645),(1573,77077913344508114605703313),(1574,76473450434700800018350225),(1575,69827377668125),(1576,140202162692249),(1577,1085491219885859020),(1578,9445881514501254799550),(1579,1153061708514320574),(1580,6789163011584847675537),(1581,68723637919776),(1582,53330475032593),(1583,69827176546359),(1584,122060287959175),(1585,9445746397716005191837),(1586,69822679760918),(1587,69822679785494),(1588,29140413816852),(1590,549493036112338997),(1591,968373436022988947),(1592,77380661308244735987212496),(1593,1139534415481462938),(1594,69823015346224),(1595,1148541614803345562),(1596,8302034751047790600349),(1597,572004985123282969),(1598,508967238012370985),(1599,68726725247029),(1600,72845344589573134576918664),(1601,1062977070777794597),(1602,53330475188253),(1603,105009870503965),(1604,7969961801733610045576),(1605,8486502191785355886726),(1607,100616455241791),(1608,68010047175511386971357332),(1609,1067415241073754160),(1610,140200014823574),(1611,126457663250599),(1612,1040432681274646678),(1613,8302007711854148894868),(1614,68008866462291280396451976),(1617,9408924944619749482641),(1618,707149264137109638),(1619,255032272667680624427061526532),(1620,633901773564598946092073427101),(1621,47834460635158),(1622,1837528577726980174),(1623,38386715538020300621275180),(1624,727940178971584252433408524294),(1625,21104029984378296954341960026960355332),(1626,1842018980395655174),(1627,563003285440069692),(1628,1153061708312797356),(1629,67103352950413652806238343),(1630,230282539526668469289428901894),(1631,1040457421293019305),(1633,563000534513369133),(1634,563000534983090213),(1635,391858251249369095),(1636,1468229559052197894),(1638,121504558719036),(1639,968375087236718727),(1640,68723637747741),(1641,68723637723161),(1642,828762948495548566),(1643,98531217857769513719308294),(1644,184665178586120209),(1645,1153061708514517182),(1646,563003285574426644),(1648,8560329699376254730374),(1649,6752269527285920596103),(1650,70126220897281482859790470),(1651,140204444623079),(1652,9445854489604955504793),(1653,572011034853392434),(1654,8191210153272293834887),(1655,114905475432480),(1656,9445872508950931800237),(1657,9445818464106941382765),(1658,1148557009375518910),(1659,544994935452770340),(1660,1035946675980648595),(1661,454893802491289620),(1662,1837521980522930254),(1663,83572547723273),(1664,1153061707843379407),(1665,31435871794153345201283110),(1667,454892702778163205),(1668,3837386660635610390535),(1669,1148557009174143198),(1670,47833453633555),(1671,5192910944804581875748044407046296),(1672,33539064520742),(1673,3837386668333064380454),(1674,391843405828882440),(1675,139103322218702),(1677,423386199231766547),(1678,70124486763719268796407943),(1679,255042852133805447216663412740),(1680,17115717215089039464917264092310323204),(1682,4169432590551519699012),(1685,47832447107091),(1686,563017029335531597),(1690,14315123789751604518916),(1691,65289927187903518518485139),(1692,131956697145449),(1694,37783101313563761207377956),(1695,84122774061188),(1696,131947905556497),(1697,26296165952668867930267652),(1698,1148541614467629206),(1699,77380144799411770892746909),(1701,17531416866987303042596868),(1703,68727664771117),(1705,69826371084375),(1706,572017629976780822),(1707,3763487110841554223108),(1708,38386900045993434027507756),(1709,382838957635182617),(1710,123709689569425),(1711,1148557008301703351),(1712,53332622811168),(1713,1121524411662123108),(1714,30829305680793252013326340),(1716,1071983720276615337),(1718,436900846203625504),(1719,885524789128048197636),(1720,30224768984008543076139012),(1721,65288783422203759506407569),(1722,17531416839961858464342022),(1723,572017631654699070),(1724,1819487238497837088),(1725,68725987065885),(1726,4058752127205888016406),(1727,454892702778335252),(1728,8560118009301034123397),(1729,954848886466486293),(1730,29017651170518961356374044),(1731,247606143699950350403966746630),(1732,314474552341826793549437788213),(1733,4686022496006420889679),(1735,1044962121572753543),(1736,15717068780757343856017412),(1738,13503521126143398363185),(1739,562996686692458525),(1741,391847256133115929),(1743,3763541157889266212870),(1744,968375087236694169),(1745,463904850171043881),(1746,572025879736934462),(1747,382835107062530056),(1748,309519165997544756920166334510),(1749,3837386668332997222408),(1750,28715419661567709145317420),(1751,1071984270166507591),(1752,391843405828792327),(1753,55616491367525793297137797),(1754,423386199232012307),(1755,7896134314484615553175),(1757,28715308994614063085436932),(1758,9187491977934352736390),(1759,8302007711856162185352),(1760,855785096552431769),(1761,855784545857093785),(1762,4685941425714160394281),(1763,25691666153874806527926278),(1764,468429893160902701),(1765,7932928701997742456968),(1766,224854221955118),(1767,31131795439656287464644612),(1768,37782252628212985899728942),(1769,4612091385279905505326),(1770,25993934493259411985842180),(1771,16617276999079299553541270503644381204),(1772,53330475089945),(1773,161082346160172),(1774,68726725238869),(1775,279808000370424894123485380652),(1776,69827377856572),(1777,572025879736934455),(1778,2576175538225075449395465706487852),(1779,50583374045252),(1780,126457663250575),(1781,2089231806845364757556692634509333),(1782,68723436593188),(1783,572024229798355023),(1784,8302003224201131196573),(1785,122408203811973330150506500),(1786,68725584339012),(1789,48851583274180361919220573648344784919),(1790,441397847418920998),(1791,3837377684775725506565),(1794,382843355748802585),(1795,8523726907),(1797,143617668984422448746939432964),(1798,508966138500743209),(1799,62126568210473),(1800,68726725271643),(1801,3468402264857574121497),(1802,15053106176229332729888),(1803,1842020078028251140),(1804,68726724976693),(1806,855784546662424726),(1807,27203708975711765798461486),(1808,62126568210477),(1809,68727060545581),(1810,108307734503444),(1811,563003283896442905),(1812,123615875099830626728206356),(1814,30829748429675369062522886),(1817,4612235519711716900941),(1818,4612194985665400447056),(1819,1013431976379195575),(1820,222109872152620),(1821,4464575992130507022343),(1822,563017029469773901),(1823,123615875158381819930509316),(1824,91813382119446),(1826,554003234286264358),(1828,55616823422432118175875205),(1830,2287666511357753499685),(1831,5030592243528567713122289458528392),(1832,468430992672546863),(1833,77078319276465475716571326),(1834,212944427136656475319624056836),(1835,572025878663045180),(1836,14647097629632178044934),(1838,10773389486384832880644),(1839,391835709247488007),(1842,1013432522242138253),(1844,508963938873499696),(1846,20771175325707727691258799827561127942),(1847,62126567923729),(1852,1148557008301703358),(1855,310765968152494085),(1857,123616465476733266517180420),(1858,4612194982365590298672),(1861,139103321440310),(1862,126455984914534),(1863,6125021676485269176348),(1865,9408924975959052632247),(1866,441403896880578610),(1867,5192910944804581875748044407021720),(1869,572025877991931983),(1871,37480242601799905253621788),(1873,240188478356786131135161884676),(1874,12839492374438441771036),(1877,68725584339004),(1878,100063880446006),(1879,15053115190025522962517),(1881,4685936904520669257750),(1882,5922721126019523290836145675747332),(1883,4612176961917619044372),(1884,1015860),(1885,170159794680888893517279396277448190820380),(1886,140199880499254),(1887,960679253549839124742575448108),(1892,6641395388264651079732),(1893,8389492795),(1894,69276749578336),(1896,1783494178157273166),(1897,4021858607171692167176),(1899,7305658334849832984711),(1900,25691666045788415471034374),(1903,29140078370836),(1904,7305658333200229924999),(1907,2576173057811192995662985037332508),(1908,1824012829767278596),(1913,3763586205431351590988),(1914,69825297096763),(1915,30831187487404843432730630),(1920,1992356458997481521156),(1921,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711946 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27e43986811185 0xa320c1c9f1104d 0xb14736428b82ea 0x192c32787ad0be6) (w 0xfd421084291c6a 0x39470b87031a42 0x4642388491007e 0x10a471a428d91f6)) (q (w 0x34843d083f51992 0x23ec01f83cd1c2e 0x21fa153c4710922 0xae647d8115127a) (w 0xae21b5c9cf1041 0x1a4c26442b9800e 0xb14742828c86fb 0xdf470981ab0ebe))) (q (q (w 0x3944ff873302da 0x3845c58491007e 0x11c447d81190906 0xea61a5887e86fb) (w 0xdf443c86e30da5 0x724160437d8a72 0x24dc007815b001a 0xa3424282a711ca)) (q (w 0x6dc3be817510f2 0x134c41f81d70376 0xdf426684e709c6 0x46476485390766) (w 0xea4412834510e6 0x23ec08a8491007e 0x11c4246847d0572 0x63403e80070d0a)))) (q (q (q (w 0x52c76c418d800e 0xc5a146c4710906 0xa341ce8185052e 0x199c61585f70ebe) (w 0x27fc35886ad080e 0x2f41aa80eb06f6 0x52c24184811716 0x23ec2388491007e)) (q (w 0x217c0b88848830b 0x5c6342848d08fa 0x45400685390515 0x4540b0806b00e2) (w 0xa3627384cd1086 0x169414681031085 0x2592146c4e711da 0xcec42d42a7857a))) (q (q (w 0x45402f8171051a 0x21b40c284e711f6 0x1b7437188e282e3 0x6340b88b7c830b) (w 0x5c6436800700fa 0x23920c6c3750321 0x1f444b4191803a 0xae64d38998851b)) (q (w 0x2392160c14b1b8d 0xbbc00e86ab0afe 0xc0c18384850cce 0x2ac165435588e2) (w 0x361c032827f04ee 0x3b4413684210856 0xbac3b08301197a 0x27fc386873b0582))))) (q (q (q (q (w 0xd5405e80ef0df2 0x17c2388ae106ea 0xc0213fc03f0296 0x1d8a160c37103ea) (w 0xf42165cd8706ca 0x12043138c7f080e 0xdf634f82f908e2 0xdd40c68dc706a9)) (q (w 0x39c6e3418d807e 0x1244215c03f0763 0x1c47d8471085f 0x19e441844c382e2) (w 0x139641c848304de 0x12440c6825d0519 0x5c4238800711f6 0x123474b884084bb))) (q (q (w 0x149629c86dd0d0a 0x1c343b1822700c5 0x24dc37c87030492 0xbb4183815b003a) (w 0x149453b83730382 0xfc02f847d111e 0x10142668491031a 0x46423884850906)) (q (w 0x30dc450422791f6 0x23ec2388491031a 0xa34261825d044e 0xefa0c6c00702e2) (w 0x9b405681fb0be6 0xc04266847f1da2 0x123423e837506fa 0x14e403e805f0d0a)))) (q (q (q (w 0xbac53b882103ae 0x1e544ff80c9051a 0x3bc37a8743196a 0x4842388491007e) (w 0x1c0b888fb031a 0x141c3f9814e815b 0x2b441c86dd029f 0x75c29c8115019e)) (q (w 0xa341758a771042 0x634064817111f6 0xdd427240ad800e 0xbac09080ad0606) (w 0x124401f818d0192 0x5c4003847111f6 0x32605581d0815b 0x228436e8539029d))) (q (q (w 0x23b4067811504fe 0x23ec14684710922 0x1f40b880ed000e 0x5c40768843015a) (w 0x6361b98cbc829f 0x17c74585a1111d 0x1c47d849104fe 0x11c403e828d015a)) (q (w 0xdc46b8422782e2 0x254c181826f003a 0x121411382eb0242 0xfc13f814f0906) (w 0x5c405688fb0922 0x1c02f847100fa 0x1f626d8854800f 0x7342aa80a319f9)))))) (q (q (q (q (q (w 0x1e00388a28147 0x2b61ce82c50789 0x53e1c58abb04e5 0x3aba0b8c29d0449) (w 0x17c0df42279c2e 0x1af41d2817e837f 0x5820bfc3190636 0xa2a098c06b0262)) (q (w 0xa84112425d8256 0xe7c6aa831d0b32 0x1d5c3cf83e284db 0xa84020826f844a) (w 0x12546aa831d0b32 0x1c1cf852108e2 0xa84137427f80be 0x1b1c52284290b32))) (q (q (w 0x124401f805f073e 0x9be00388fb08e2 0x23d41c3801f17ed 0xf3471f428b91ee) (w 0xa3602f847108fe 0x161407285f703f1 0x15ac14684850b02 0x30cc64c88c50102)) (q (w 0x3abc424874d0516 0x147c02f847114e6 0x169404f834b0a42 0x19f446580070a36) (w 0x9b21bec0070a36 0x39402086f90ea2 0x6fc04e8b3d063a 0xdf4442839f023e)))) (q (q (q (w 0x1c28d805f105e 0x354072870684db 0x24641468dd686fb 0x38f42388eaf0a3e) (w 0xbda146c0070d22 0x39423f89bf1716 0x148428f828d01aa 0x1a4471e84711d5e)) (q (w 0x2fc3b742f7800e 0x2e2c4ec85750cde 0x1a4400d847f137e 0xa2c41043bf8f46) (w 0xa2c42144c3801a 0xefc24084e7001a 0xa2e290851f08e2 0x121452b82f70985))) (q (q (w 0x38f423885a50516 0x50c09e80070d22 0x139643f834b10fe 0x16142c0801917f5) (w 0x149641888330ad6 0x75c0cd8ad7070d 0xf7c145884d02ea 0x139c292837d0066)) (q (w 0x11c41df8481099a 0x148428f851300be 0x1d343488e3d04da 0x326434080071d5e) (w 0x130a145c5a50696 0xf7c38380bb12ba 0x1a044188833079a 0x121452b82f71932))))) (q (q (q (q (w 0x125475785a50516 0xd2c272800708e2 0x3264746428b90fe 0x130e33e88d485ef) (w 0x39fa145c28b16f9 0xfd474f8e3f0382 0x139648c8485080a 0x3abc1df874d0a49)) (q (w 0x148428f805f08e2 0x149600386911c7a 0x1c29280e5044d 0xa2c08a8c990d02) (w 0x14962d2887f0696 0x20c44198bab00fd 0xc2c0bb894480ff 0x75c56b83870336))) (q (q (w 0xf342c2c6811096 0x3abc3ac807f044e 0x24642428a57099a 0x144c02f84710a4a) (w 0x1a04247826d000e 0xd2c14581151932 0x1db203fc5a510fe 0x1ae433783c3069e)) (q (w 0x24a42b587510d7e 0x5342618e8d1bf6 0x464247805f08e2 0x326403f8a0709ca) (w 0x45443f834b0d02 0x169402f84710516 0x1c290851f0a36 0x36943118eba80ff)))) (q (q (q (w 0x9fc08f8828844f 0x8bc61c407f80fe 0x9b6413836b0696 0xa2e238828d0909) (w 0x385c146c6811439 0xfd452b826d0516 0x148428f8919080a 0x1c23880cf090a)) (q (w 0x704714815484db 0x146c1368e9f1052 0x147c48c840507ea 0x11c406784850a42) (w 0x6fc414426d800e 0x169403f80cf04da 0x6fe30f86c280ff 0x1a4471e8471077d))) (q (q (w 0x1405f8b8084db 0x643eb83e2817f 0x226405f80f10002 0x326205fc14b0d02) (w 0x2fc24a428b8266 0x14843b987990d22 0x407840bf8a3e 0x139c05f80bd024a)) (q (w 0x147c238826d0902 0x1c8c3488e3d0a42 0x1fc0a58eaf0e5a 0x4cc2c240bf800e) (w 0x226a04fc33b013e 0x582136c33b0516 0x2ec099833b1502 0xf3413683df0e0e))))))) (q (q (q (q (q (q (w 0x125443f8ce3013e 0x3204fc8ed08e2 0xa2e035884304ba 0x27c08a816100e2) (w 0x121452b84cd11da 0x11c475780bf1232 0xcec003851b0a26 0x370a04fc07f0b4a)) (q (w 0x27c5be40bf803e 0xd3e52b8842813f 0xefe11985d104c5 0x33c081834f16f9) (w 0x58204fc07f013e 0x120447684cd0516 0xcec238801b01d6 0x1e74240428b801e))) (q (q (w 0x1c1c6a183f5070a 0x48c08a84710516 0xfd414687068517 0xa2c48c8485080a) (w 0x169428d851308e2 0x9fc091839f1676 0x147c290807f013e 0x2aa444d428b800e)) (q (w 0x81c2ed83bf113a 0x1ac1e488a1143a 0x210c273833b001a 0x121420283f50e0e) (w 0x40c07c81071232 0x123c091828b019e 0x27c1cf827f1676 0x11c428f852100fe)))) (q (q (q (w 0x13ba03fc5a5000e 0x4941d087271da2 0xfc5d4869111f2 0x1c47d84710922) (w 0x9b445083db013f 0x11c4248887f0cfa 0x169447d80bd0296 0x134c659420780fe)) (q (w 0x12440b783cd16fa 0x2464242840508e2 0x1fc47d8471040e 0x39470b416f800e) (w 0x38f404f84d307ea 0x121405e84810d22 0x10a400388fb08e2 0x1c238849117aa))) (q (q (w 0x18a45d28580813f 0xf6c35187fb0ad6 0x3a346a584c30f42 0x326407280e106fa) (w 0x2ea402f8681140e 0x1204248803f022a 0x23ec2388485017a 0x9b62b58bac840f)) (q (w 0x81a13fc67d111d 0x5bc2d2827f0696 0x27e03f809f000e 0x81e05e847f09dd) (w 0x164c33780c506a5 0x81c48c84d31b3e 0x2f5471e83a10852 0xfc5d4869111f2))))) (q (q (q (q (w 0x1c47d84710922 0x15ac6758080840f 0x1a0417b84c307b6 0x454780827f08e2) (w 0x6c23f83a9007e 0x1c47d84710922 0x169405e801b1a96 0x11c4248803f1752)) (q (w 0x27c103800711f6 0x45417b408180fe 0xf34261427f91f6 0x34843d086288517) (w 0x9fc1458e3f1a96 0x169402f8681140e 0x11c4248803f1752 0x1fc103816f11f6))) (q (q (w 0x1c0408919080a 0x2061d4887f013e 0x23ec04081191051 0x1fc137807f02de) (w 0x2a846b4407f90da 0x7346b64081997e 0x27e23884910146 0x338c19a896d1085)) (q (w 0x33c07688ed0147 0x1fc238848502df 0x1c266851b0a26 0x3b44768160840f) (w 0x81c240427f819e 0x191c1e0420788e2 0x1aac4fa8e390d86 0x2b8a145c69106ea)))) (q (q (q (w 0x36541e0428d9c72 0x39c41442f78d86 0x81c03f8471090a 0x117c2b2420790fe) (w 0x216a1a7c6e90697 0x9ca103c05f040e 0x89a1a9c01f1412 0xbdc35583070afe)) (q (w 0x9d41ba828b0d86 0x4dc11780bf072e 0x28c08080f7001a 0x133434884e71086) (w 0x76c19a840508fe 0x27fc71d889a8147 0xbbc00e8c99137e 0x1fc1b98a77060e))) (q (q (w 0x3a7c20287a708fe 0x144c03f81330146 0x1fac3d183350a36 0x81c29084050ee6) (w 0xf02051c0070a3e 0x38e46ac8227952e 0x26a400343858492 0xb240b743a980fe)) (q (w 0xea4450891901da 0x1c28d851300fe 0xdd41aa40a38146 0x266406789a70066) (w 0x11f457088ed1092 0x1fc3428471091a 0x146c0518133066a 0x38ec462416f800e)))))) (q (q (q (q (q (w 0x7464c8707137e 0xdcc53b830705de 0x1fc099833507ea 0x147c23f84051d3e) (w 0xd56003851b0a42 0x33c07688ed1331 0x4cc0b783551232 0x123423e83350146)) (q (w 0x1c28d807f0d0a 0xa042fc40a3840e 0xa2c35583070afe 0x1f9c03f847f06ea) (w 0x14843488e3d0f46 0x5be10380070a3e 0x1ca2051c0a310fd 0x1aac1838281003a))) (q (q (w 0x187c326435586ea 0x5bc0fe854e8753 0x1a4434f80a305f2 0x5be238807f000e) (w 0xbb400e838507a1 0xdcc53b83070cce 0x1e2c3d1847f00fe 0x147c29084050ee2)) (q (w 0x146c2028e9f000e 0xe1600385210a3e 0x20a20b7c16f040e 0x28c0b7847103fa) (w 0x28e02f885b00fe 0x36c07789ff1da1 0xd520b7c4850902 0x1a4423f8ed10e8e)))) (q (q (q (w 0xfc5ea842902de 0x26e2103c4710922 0x25a477a80db01de 0xa9410389a10906) (w 0x23ec2488bd5007e 0x17c238869111f2 0x81e051807f000e 0x11c447d842f0909)) (q (w 0x18a21aac0a300fe 0x1e7c3d1812505de 0x226c71c83db0e0a 0xc9465e823106e2) (w 0x10140c68ee7072e 0x45419a814b0a92 0x23ec2388491007e 0x81c051807f000e))) (q (q (w 0xee4183412586aa 0x24dc472815b003a 0x11fc23886f70232 0x24421dfc03f080a) (w 0x75c1b1824112e6 0x20d44108cbd0dd2 0x11f477383bf1072 0x10142668685091a)) (q (w 0x28b2120c03f0a92 0xfc53b818d077e 0x2a1c75283e2885f 0x38e46ba879f0f86) (w 0xe841df8cbd06e2 0x2ea42178ee70482 0x101403f800700be 0x11c4248803f0a92))))) (q (q (q (q (w 0xd5410380a311f6 0x83c12f4125824a 0x2a8c36342419b02 0xdc465e425f9c72) (w 0x97e20287a304be 0xe5c0e981370571 0x11f426788491dce 0x4de19a8685091a)) (q (w 0x97e01f83db04bd 0xee411885571189 0x199c1cb8303064a 0x108421486c10d8e) (w 0x63409b825f1b3e 0x52c202847f1752 0x4de01f8115066a 0x12420c6c06b0019))) (q (q (w 0x1c23888fb026e 0xd5410380a300fe 0xefc7734137824a 0x32f215cc405105e) (w 0x10a42ab86c70772 0x27c12f8d9f0842 0x2ea421782b9099e 0x11c4248803f080a)) (q (w 0x4dc03f820711f6 0x1c0518355024a 0xd5c47d409f90fe 0x11c424181fd0146) (w 0x27e2d2807f013e 0xc14181827d03f5 0x19bc2cb83e28147 0xc643ab86bd0f3e)))) (q (q (q (w 0x1484247817f0636 0xa7c06483c4824b 0xb2a064c39f16be 0x9b409bc36f06e2) (w 0x1d4403280c9044a 0x1004206873d0e16 0x27fc37a86f90e06 0x12140b780ef1d3e)) (q (w 0xbac53b839f13b6 0xe146c48cbc82df 0x484290851f02de 0xbac1118125092a) (w 0x11c403f805f000e 0x146c092809d013e 0x11c411182eb00be 0x9bc04f807f000e))) (q (q (w 0x32409b409d813e 0x10241ff82eb073e 0x14841fa80650796 0x1c02f851b0a3e) (w 0xa1c076848103fa 0x1c2c4ff873d0e06 0x36c11180ef0dea 0x27c238809d0906)) (q (w 0x1e04f826f00fe 0x21ca02fc1331935 0xca2032c8c90cee 0x33842d8407f803e) (w 0x12d40b2409d8bae 0x1c44f409f83c2 0x49643686770193 0x6e209bc4051d3d)))))))) (q (q (q (q (q (q (q (w 0x18cc2d6416f8c7e 0x7f607e8a6882ff 0x2d92103c4130ac9 0xe4455b425f80d2) (w 0x9be375868e84db 0x30a469f429f8bbe 0xb2e0988b6c8573 0x2ffa1aaca2b0d11)) (q (w 0x1ac21abc5d70c76 0x26b469f438595d6 0x78404f8c290723 0x40c1c3830a877f) (w 0x10360e4880c8813 0x355a217ca970751 0xe8447c448f8082 0x97e16f825e8987))) (q (q (w 0xfea272c5f11b51 0x1932277c4f70a0a 0x1b5a292c651084a 0x12d414f454f8c7a) (w 0x168631c8d0a8b0b 0x1602113c3a1044d 0xdd455886630bd6 0x31fc23f83028b4b)) (q (w 0x17ac1ba85a50bb7 0x287c52c45a585d6 0x39c2ffc3750bdf 0x33c02f4627824a) (w 0x12d415c809e8c53 0x340358c248573 0xae64d682b901ee 0x15244da88ed109e)))) (q (q (q (w 0xb141d44633896a 0xdd455886328753 0x1a444514633824a 0x2272319c6330c7b) (w 0xdd4558469b8dd6 0x1b8434d863d024a 0x20d4482888a8c7b 0x4941ba8b6a8d37)) (q (w 0xae60f082b88d47 0x18f6064863d1141 0x249a357c6150b5d 0xb2c09980f7031a) (w 0x212c25a81e1135a 0x12d41c8418d989e 0x33c523809f0262 0x18f444c409f83ae))) (q (q (w 0xe4631c83ea8597 0x18f60dd863f0dad 0xdba04ec2310139 0x15b4175839f0246) (w 0xdbe1ba82f901b6 0x2c322b6c3750ff9 0x19cc165463f803a 0x15fc63f42cb8192)) (q (w 0x13641ba8cb70602 0x73c22e46b985d6 0xc6c213848e8d7b 0x123e238849511f6) (w 0x1b364428c671199 0x395c46b86b91121 0x1b7c09986cd06ea 0x231a366c115024a))))) (q (q (q (q (w 0x1bde44288c30b4a 0x49426c8c1d1139 0x4cc37b88990df7 0x49406482cb0d9a) (w 0x1bde26c89a88d9b 0xdd4387ce571145 0x1c561658897024a 0x20546a081cf0ab1)) (q (w 0x1bec53180cf18b2 0x13641a0812506ea 0x1b3438a86df112e 0x225a366c0c90596) (w 0x2a8c56642cb8596 0xb2c51281248df7 0x2a7400642cb8d9a 0xb2e16588a08d9b))) (q (q (w 0x167a13fc05504fd 0x74c7244715806e 0x32433982ca8e2f 0x138c269895a8597) (w 0x15e62bc84848e3f 0x304a394c3ad1411 0x335c2a947338a72 0x1d3e1d7832c8e7b)) (q (w 0x15a2040c2310102 0x1c496476188ca 0x1dbe0a1809c8edb 0x19bc76882ef13fd) (w 0x12542b583db07be 0x2c3404e8a1d1136 0x11c424681150286 0xdd444c869101ce)))) (q (q (q (w 0x1bea04ec1251442 0x9d42b5866f05da 0x3264108801f1136 0x134c04e832b0652) (w 0x1a4444c84871442 0xa7c3b680e708e2 0x3242a48673066e 0x161204ec8a3024a)) (q (w 0x31ec43f44878682 0x32424381251052 0x277c4484585813a 0x49404e85851076) (w 0x20a204ec0c9090e 0x21fa2c2c0c9090e 0x49454d8375120a 0x27604e85850596))) (q (q (w 0x22822c2c1d71041 0x1a8c41d409d813a 0x235a37dc633106a 0xcdc37d8831031a) (w 0x6360648673013a 0x32419b8a7d1051 0x378c6b1418d831a 0x18cc46888d7110e)) (q (w 0xd0425a868f0bba 0xdba2eec0c90596 0x20ec4138c670d46 0x15b4092823f106a) (w 0xdbe09285dd104e 0x169643f85a51139 0xbe42d2809f1095 0x27e09280ed0682)))))) (q (q (q (q (q (w 0x2b8453188ed0e65 0x27c1ba854908e2 0x32416584b50ce6 0x6341b78829024a) (w 0x189a04fc8a1013a 0x324339809d1416 0x14e4631409d813e 0x27604e88a0813f)) (q (w 0x20a437b8a7d1145 0x32419b8125112e 0x288c44b418d813a 0x2740c681250597) (w 0x225c35c887e831b 0x19cc418436f824a 0x177633988988b4b 0x63404e80c906de))) (q (q (w 0xf7c68f409d9142 0xdbe11089b8831b 0x193a313c3d90d5d 0x73c4b1463388ae) (w 0x1abe6ed81fa8d47 0x121424183cd1d45 0x155a35cc0e708e2 0x1ae60e686b90896)) (q (w 0x552121c3990485 0x39c0e6851b0d72 0x1bee00f832c8d73 0x117c399c46507f5) (w 0x2c340c883068edb 0x1de600983068323 0x27406486e7112d 0x27428d89548efb)))) (q (q (q (w 0x3223c0c0c90efa 0x32623c3c09d1476 0x23ea3c4c89b066e 0x1e24064479d8f02) (w 0x185c4bb86c68f13 0x20a406487810f12 0x324372889d10fe 0x228c3ce8115013a)) (q (w 0x1e26064809d0db2 0xb641078aa10b9d 0x994131805305be 0xe7c61340538466) (w 0x226c0498052841f 0x1a341078717001a 0x203407b80731ae6 0x1a8c59b87831086))) (q (q (w 0x1b6417c83410f0e 0x1e0404e80c90dca 0x1df4622879d022a 0x20a43c4839f024a) (w 0x32404e86d91146 0x121473f88e480a7 0x4743c384710d72 0x39c0e681550232)) (q (w 0x228c092877d00a6 0x14e064809d0db2 0x322092c4b50acd 0xfea04ec09d0ce2) (w 0xe7c6d140c98a1a 0x72e0e58cd8841f 0xfd22e7c7410fed 0x32d43d0468d8a3e))))) (q (q (q (q (w 0x1ae623884830e7a 0x1b6642f85c71185 0x16b2372caf110b5 0x171c41847178c76) (w 0x218c2e488d88e7b 0x254c2be897e8e83 0x1e06073877d800e 0x1c5e1398a170e2d)) (q (w 0x32e23c1c671113d 0x1e1e1c583930c6e 0x1823c4c5bb1725 0x704424479d839e) (w 0x1efe10886268f77 0x15a23e4c3ad1265 0x7c0dd47cd91da 0x1f5e09981688fab))) (q (q (w 0x1c0c3cb47d98672 0x1ffe02c81588ff7 0x15a2404c2ed12b5 0x1ad2412c4b503c2) (w 0x182e1c582730c16 0x29da3a7c2350e9d 0x1afc327483f85d6 0x2166162879690af)) (q (w 0x2932433c6191bbd 0x1f6e1d981330fb6 0x290a434c1e90601 0x12a460f48798202) (w 0x242e1978c9890fb 0x2732486c3351a39 0x1b8c0f249198b76 0x249e0eb8df083cb)))) (q (q (q (w 0x36aa499c27b174d 0x1b6c3c349438b82 0x251610f8d128f0f 0x97a49bc039126d) (w 0xe046cb425f83aa 0x97607b825c92ab 0x2b7210ac5c30429 0x16dc04e4959837a)) (q (w 0x258e2da809c92bb 0xd4a4b2c34119d1 0x92a4b6c01f1586 0x2834316496f8b7e) (w 0x25de0bc81b68c5b 0x20824c8c1ed0609 0x153a4ccc1c7039a 0x58a2a7c547076a))) (q (q (w 0xbc43af49cd80da 0x27f6230856493e3 0x281e2b184651221 0x216a487ce45121d) (w 0x16e44314a098fde 0x2312430cb8710c2 0x208a42fc85f0b82 0x1704432473d8e7a)) (q (w 0x28240034a178b7a 0xee450f4a1b8f06 0x1b0436383b1143f 0xfc21084290aae) (w 0x11c428d84931386 0xfc77b86b88763 0x270c1d884710926 0x1b1a1d8c4710a36))))))) (q (q (q (q (q (q (w 0x146c4e18a450f7e 0x286a3dfc39f0d73 0x1efc1d84a1b8cf2 0xec600385b508e2) (w 0x14fc5f086090e2d 0x18bc5d783ad0b56 0x16d445186db19ea 0x289650d8783000e)) (q (w 0x1fe408a83d91955 0x1c2da82310df6 0x235c2dc88de9457 0x237e2dc889a91af) (w 0x226451dc783000e 0xcd456c4a25944a 0x25264a488c49487 0x291e2c683b1112d))) (q (q (w 0x21cc4e183d90b61 0x8c400385b508e2 0x32b42c34a47948e 0xfd433183cb0902) (w 0x1b1c6bb86c305fe 0x2d7c1508c751aa6 0x2cec0778cb51aca 0xe7c4ed877d0446)) (q (w 0x163423883b1110a 0x21ac3df887285ff 0x230c3df88868763 0x16d423883b105fe) (w 0x286c11f8a47000e 0x28aa17fc783144a 0xc1c1b186b50c0e 0x25fc241857d099a)))) (q (q (q (w 0x1e0c50d800708e2 0x32a430380be8763 0x39c26382c91052 0x1ba42a483b101da) (w 0xbfc4368a1b0462 0xa54303814e817f 0x35940ed82c91952 0x33c07680ef098e)) (q (w 0x1df41118b3b1052 0x21fc1cf878113b6 0x163450d823f08e2 0x2fc17f86e90a92) (w 0x2fe4368783144a 0x22620a7c3351931 0x19e444c8a3b017e 0xbfe2c78490817f))) (q (q (w 0x226205fc67d017d 0x34e400343b191be 0x2fe33c80bf0f06 0x44a263c5bd1135) (w 0x131c44e411383c2 0x161e4cb889e898f 0xf0a2c7c11d0925 0xdc114467d9c72)) (q (w 0x1df623085608453 0xf123c0c3970651 0x1efe71c83c310b2 0x19ec42cc0bf1125) (w 0x20c087819e90d7 0x6a46ae80b290e7 0x26c0dd41a982f2 0x1942512c5371437))))) (q (q (q (q (w 0x3392515c28104ee 0xb3c71c4a3b8462 0x160e4998582948f 0x6a2499c67b1125) (w 0x1d8a0d4c08303ae 0xf1a52bc36706ee 0x1322523c3c3148e 0x29ce28f84770d2e)) (q (w 0x1efc52382690f2d 0x1efe0348ee084d3 0x16ca523c2ed0605 0x125c4a083d90c2a) (w 0x18546d78b4c8b67 0x47c720811f1aaa 0x9f41a68e2c9283 0x34543fe829d1b62))) (q (q (w 0xbac4a98d9b0636 0x3fc52e4a81823e 0xc1c13b83c681ff 0x240435c4a5d86e2) (w 0x10424b46b98a36 0xfea541c1230636 0x7341e143d387a6 0x1ffe08e87fe950f)) (q (w 0x293a4c6c11f1319 0x2a661e383c30736 0x124a54fc78712e5 0x2ade28f8aa988ee) (w 0x1bd637a871b01e5 0xe9a55dc4791b69 0x11e424943a783aa 0x272a561c6f51e02)))) (q (q (q (w 0x1c0a1d2c3a50426 0x24c0594acd81ae 0x1f7448483068167 0xc1c1778b709213) (w 0x24ee099893a95bb 0x33da497c099125d 0x14ac5d74af383ce 0x2c9629586d29607)) (q (w 0x340a2d0c5350b41 0x295c6bc4b318436 0x137e26f85589673 0xe745a7c2bf0789) (w 0x2e343154b399672 0x2d3a5b1c7eb00f2 0x33bc32e4b4f8742 0xb7616e827296cb))) (q (q (w 0x1bd2114c2290495 0x86c6be4abb9576 0x2dc61528b2096cf 0xf1c1e182cf0485) (w 0x114622884de96eb 0x7bc4d58add0fb9 0x2b7602e8e1689bf 0x296a58dc05d1635)) (q (w 0x24c6764b7980ba 0x2e0623183fa96fb 0x1af62aa86bd0aa5 0x1244249803f1b3d) (w 0x2e4e062866e971f 0x1ff25cac1cd1051 0x21b20c4c189030e 0x2b452b4b979d7a)))))) (q (q (q (q (q (w 0xc0a5bac7a316ea 0x1a0443648099012 0x2e9e1cc875a974b 0x2dd25d6cc5707f5) (w 0xdcc1e1445188a2 0x38c0698706976f 0x1d5e3cf875697a3 0x162600980150b11)) (q (w 0x2f8633c858d0761 0x35c25f1c6790761 0x297418382ef023a 0xdcc06f830302aa) (w 0x1de63bc815a97ef 0x2fde1b980df17ee 0x374381811902a9 0xf0c1e3839b149e))) (q (q (w 0x37452b4bfb8382 0x304e3358e5097fb 0x228a60ec1430659 0x3acc5a64c21873e) (w 0x2ede0e08bb6969b 0xf7e08e83df092d 0x2fda24bc4791a35 0xe7c4a04bf78382)) (q (w 0x30960e088429283 0xc9a60ec2371839 0x1bd2613c231065e 0x20c00646f5817a) (w 0x73c4024c2d8286 0x1b469f4c39838e 0x31160f185649877 0x14c434783210da5)))) (q (q (q (w 0x325c1924c478956 0x12746308c009893 0x14c4370868f0d9e 0x129c24e4c018956) (w 0x26be4d7848298b3 0x382a631c0e702a9 0x17a452c4c6b8426 0x1df629b877c991b)) (q (w 0x124264dc4070bf1 0x2fc65f884230cd2 0x17162f585c50c99 0x38c6358b130635) (w 0x2f4a64fc2eb01a6 0x128444a4ca18dba 0x158c43584cb0342 0x31841f641a189ea))) (q (q (w 0x19b4177819089eb 0x32a6028832c8323 0x1592659ce450d85 0x14a40d04cb98a66) (w 0x147430e86c68343 0x28de27c8a36997b 0x330631c83e50b55 0x189e5ea86270921)) (q (w 0x460ac801102a9 0x33261bc83691ab1 0x332e0d58b8b0ebd 0x203266bc5311cf1) (w 0x5ac0b28c291876 0x173402887b89877 0x17361bf886880a3 0xfd2434cabb1585))))) (q (q (q (q (w 0x545824abb89a2 0x56c2448483006a 0xe42cf4ac382aa 0x33665d58159006e) (w 0x337e16182c51659 0xf12066c1410199 0xdc4dc4b7f96fe 0xc74008815905e2)) (q (w 0x4659e8b7f0632 0x2dfe44180bf1101 0x17f63b287e90bf9 0x2ad24a3c133128d) (w 0x44c0264ce1896a 0xcac157823b1836 0xce425a84870652 0x44e1ba83c0809b))) (q (q (w 0x2a3a60dc6e11535 0x12ac14f4ce38392 0x199c646858a99cb 0xdd4183830303ce) (w 0x2fc33d88a699d3 0x33b66fe875a99d7 0x33be1f08b050f32 0x7ac3c4827b0495)) (q (w 0xc6c178875a99ef 0x33bc3158b890fd6 0x102c6c24cef800e 0x24c649885229a07) (w 0x1ac2682c5311a15 0xf242bf848b099a 0x36c0778e549a27 0x109c4ad4d1585d6)))) (q (q (q (w 0x346e06d8e589a33 0xfb268ec4750905 0x28bc2414d1f886a 0x348e1d1877a9a43) (w 0x2f962ce8be50b35 0x2ae25e7c4d1179d 0x10442b14ab98a62 0x14a427985629a4f)) (q (w 0x139c5178a8889e7 0x34a60a38c949513 0x34be16a81c9078d 0x1a441cf89f718e9) (w 0x11dc28f858e93ef 0x37c06984e90e06 0x163e3e180e301ce 0x25b2698c03702ad))) (q (q (w 0x15142524d33828e 0x35407287029a77 0x16ac15986409a7f 0x21c0cb4d498b62) (w 0xdfc0fa86a49a97 0x1b8404f4d4d93ea 0xe0406f8a62813f 0x354e0f3899a9aa3)) (q (w 0x2eba294c52918c1 0x18745ea4d558dc6 0x40c64e4d579cd2 0x15ac7288bde993b) (w 0x298653089aa97bf 0x1562547c1cf151d 0x86c52a4d6389ba 0x2e421d80b09acf))))))))) (q (q (q (q (q (q (q (q (w 0x25be169896e8877 0x2ac26b5c2d30225 0x110c24e4d6d8cce 0x110c24f4d718b56) (w 0xf945494443887e 0x1d8627e8760893f 0xa0e141827b078d 0xe0e1c185f30d61)) (q (w 0x1da408e82ab05ad 0xa643b1875b0e06 0x1172155c3c70786 0x11762ac85550846) (w 0x67a12ec1d304b9 0x1a3a1cac199072a 0x157a2ecc6eb0bb2 0x23aa549c45f0dd6))) (q (q (w 0x248a6b9c3750cf6 0xe7c1e1492385d6 0x311c5674d7786f6 0x13642238558988f) (w 0x1d6c39d81d09af3 0x31845eb83ec83a3 0x1a2e345849d175e 0x110e22181a30acd)) (q (w 0x128239dc46917b5 0x14cc2b1413f827e 0x333666685649afb 0x31aa219c3e90865) (w 0x9c41204d8d85e2 0x2fe627a8bf88483 0x1b5a6c9c1470949 0x10d4483416f82de)))) (q (q (q (w 0x365e257891a920f 0x32825f6cb8917d9 0x15045b94ca18a62 0x26dc36245418c6a) (w 0x19e03380b2936f 0x34ca6ccc1cd078d 0xfa42514d3383aa 0x36a60a0832a9b3b)) (q (w 0x2ca248ac10f1229 0x3bd46e8417b82f6 0x1a443628bd5054a 0x13e627c8a34854b) (w 0xf1251ac39f150d 0xe7c0088a3504f2 0x24c05a4dab839a 0x36c613c80109b5f))) (q (q (w 0xf4e1e986010839 0x3172300c1e30ac1 0xadc3204db5873e 0xac20b83d6856f) (w 0x210c08188288057 0x10845f8441790da 0x27cc33385cc8c83 0x38c009895297e3)) (q (w 0x51c2504a5b94b6 0x370e00a83ce9b73 0x13ae27883f109d5 0x256a278c37b1089) (w 0x36a40064dc79af2 0x375e00388949ba3 0x20b26efc1491581 0x22526f8c82b017e))))) (q (q (q (q (w 0x37e64498df7817e 0x37ee67f8ad5049d 0x3252372c6e5113d 0x24326fec04f046e) (w 0x24362e88a430406 0x22f645780bf1179 0x191c21684bf1365 0xf0436286c30536)) (q (w 0x26843488a590816 0xa643d949b386ea 0x2e2c1e383c30d62 0x1d5c0b847b38356) (w 0x199c4d1475787c6 0xbdc20589b09487 0x12fc34889a10d56 0x23e421686910d5a))) (q (q (w 0x11ac62242f795c6 0x31160f18c4a9363 0x5c618c81710635 0x28366ca8b5f1419) (w 0xde41e0827b0d55 0x76c25a87d89897 0x38060bb81b88fb3 0x38da3a0ca170e81)) (q (w 0x14f46cb4a178a66 0x21e60ef88788a7b 0x182a512c1dd1449 0x151c188460b8a1a) (w 0x35c61f28d708623 0x25b23abc0410ead 0x16ec67b496d83aa 0x305621e8c1499ef)))) (q (q (q (w 0xb32598c5bb1661 0x16e466c42cd99be 0x1a2e370868a99b3 0x32aa228c1c708a1) (w 0x120c2028157126e 0x2a0249bc97f08e2 0xbac18d8953048a 0x91608f800701ce)) (q (w 0x39c66fce2519d1 0x337a674c0070b6a 0x320a66fc0070b6a 0x11fc63f86a10bd2) (w 0xe52641c3750792 0x2e12147c611051e 0x134c7558ddd17d2 0x2c0a1f8c47107e2))) (q (q (w 0x332475f46118dc6 0xa3431187711546 0xbfc5ea428d8f46 0x2c0e1bc8bf485ff) (w 0x37741f8857b1709 0x38e25c2c00709a6 0x1a444d98a590bee 0x2fd629c8d5497d3)) (q (w 0x2f7610e8bdd13b1 0x385c1be83cd12fd 0x1db41444d55823a 0x1b8c2da862f0c22) (w 0x99c11e86d28edb 0xfec012852b04c2 0x117c23283d70012 0x180c18982030cc2)))))) (q (q (q (q (q (w 0x1db45ad83b105c2 0x11f43e486e30b6a 0x14e437186d3000e 0x3b40f38a00804b) (w 0x141420c88430b16 0x1a0443685b5099a 0x37f451d42039a72 0x2b84450423d997e)) (q (w 0x354c2c542679086 0xa3c0678cde8627 0x91441481e10406 0x21fc133858d1142) (w 0x1a0443685b5047a 0x1a143728d39098e 0x1c05f8471004a 0x21b41758313091a))) (q (q (w 0x21fc05f88a10d02 0x1b9469c84c7047a 0x9424685b50d0a 0x78425c4203800e) (w 0x5ca122c5650abe 0xe3443682eb0446 0xd8c1ae871704ea 0x210c0eb8199033e)) (q (w 0x25fc067848109ce 0x1a1437285b508e2 0x131c69c856f15e2 0x9443f80bf1142) (w 0xf240158415000e 0x131c11e847d0406 0x9434286e51a72 0xae24680070b6a)))) (q (q (q (w 0x5ce69c89551749 0xfec0bc84f718ed 0x12441ec85ab0c72 0xac45081731086) (w 0x2fc23885b5098e 0x11ba101c007004a 0x1b2c2b1824503c6 0xfec25c84f7065a)) (q (w 0x28ec027843f121a 0x8f665f82311ad2 0xfac1fd804b1315 0x9164e58ba48097) (w 0x12c31c85ad0422 0x4540eb8499072e 0x8f443f83d91956 0x144c45081731086))) (q (q (w 0x34e4263802b0406 0x11f405f85b50dca 0x1c0128685091a 0x6dc1cb82448097) (w 0x2e92122cd3914a2 0x912133cd3905d6 0x99c18d81d7022a 0x16c42d582110c72)) (q (w 0x210c11e887f0096 0xac101851302e6 0x1b9469c84c71142 0x2fc23e848d004a) (w 0x9600385b50d0a 0x1e8c768816d14e5 0xe8c3d687a50e6a 0x34ac13383170cde))))) (q (q (q (q (w 0x16342b784710422 0x123451d887f0d22 0x34e42da86850dca 0x1c05f88a1098e) (w 0x12e779866e8057 0xac313851f04ce 0x16d42468a3b10fe 0x163469c856f0dca)) (q (w 0x38f43428173098e 0x2fc4508e9b0d22 0x202015c471000e 0x12c175887f0286) (w 0x189c28f868110da 0x38f474d802b0466 0x228c2b7858d0d22 0x1b9469c84c71142))) (q (q (w 0x16d42388685017e 0x2fc450402b800e 0x2fc66f88a08103 0x1a344db416d974a) (w 0x5b465a81738fea 0x1a4471e8e9b174a 0x94015864308e2 0x2fc45080330b1a)) (q (w 0x21b20b6c0251146 0x32d409882038676 0x4c65048033019e 0x28742b88b9313fd) (w 0x20a40eb813112fe 0x32ac2738d551086 0x367c5ee87a707ea 0x189c74d851f1132)))) (q (q (q (w 0x228c11986911c7a 0xcc0b68a091142 0x1c2da8471017e 0x32aa098c58d004a) (w 0x1e9c6cf89ff018a 0x20a40a7887e82db 0x282408a811d0246 0x2ac1de80a8829f)) (q (w 0x21e40cf880d00f6 0x20a412e800d0202 0x32ac01d803902ae 0x19bc1b1816d029e) (w 0x28742bd85711bc2 0x133444c858d12fe 0x11645ee84e71086 0x38f45c287730f5e))) (q (q (w 0x228474d86430d22 0xee23880bf000e 0x40028be901e1 0x1fe44a0887e80f7) (w 0x53c65583d900f6 0x1e8c44c8a090b6a 0x75c01d87710e36 0x144c5ee84e71086)) (q (w 0x1a4471e858d171e 0x228474d8643170a 0x1c4518471017e 0x1524012802b0262) (w 0x2a612e865280f7 0xdf465588291b22 0xec03d8d9f196a 0x139c289884303ae))))))) (q (q (q (q (q (q (w 0x2f745c783f5099a 0xac3218549170a 0x1a4471e81310b1a 0x228401288a31d36) (w 0xee23880bf000e 0x2d5c03dc27506a5 0x378443f85f90266 0x3c447682fb18da)) (q (w 0x25fc33587e11086 0x1dc439184e70a26 0x8745c789bf0096 0x1a4474d8e3d02e6) (w 0x152445183f11052 0x190c00385b508e2 0x15bc2c680250056 0x2ae00080050076))) (q (q (w 0x47449b80e71749 0xec2b780050156 0xdf466f8ba48157 0x1a4474d8e3d07ea) (w 0x190c23888a307e2 0xec2b780250056 0x2a4421414f8156 0x1334273851302da)) (q (w 0x38f45ee8b8f0096 0xfc441486911d36 0x1c055814f1146 0x94015864308e2) (w 0xec2b781310b1a 0x21b201dc0bf1142 0x22841d8868119d2 0x12e003803b017e)))) (q (q (q (w 0x4cc66a807b0519 0x75c2898b5b066a 0x139c421889b05fe 0x3a6c3488e3d17ba) (w 0xac32188df07e2 0x228423880251146 0x20a4003803b017e 0x3624181404b8096)) (q (w 0x11c474d82eb050e 0xfd4025887f174a 0x38f474d83f117ba 0x228c46f88a10d22) (w 0xac321803b0762 0x1c05f8471004a 0x230c48c88c4804b 0x1a4c25f86ac8057))) (q (q (w 0x12e298849c8077 0x1ee45b80bf1151 0x27a054c6910d11 0x132055c5010962) (w 0x3182026c33919c2 0x164424741318a62 0x5b637086d2829f 0x2f320b9c6e31535)) (q (w 0x19ec455423d88d6 0x17f43254245817e 0xa1e262893084cf 0x1b9c28381d71af9) (w 0x108c5ea428d8956 0x7343ce428f884a 0x14fc0e9897685f7 0x1b842558c468627))))) (q (q (q (q (w 0x158c20885668677 0xf5e27a849c86bb 0x132a1f5ca17111d 0x1d5a1f8c17909ee) (w 0x34ac59d8cab0b22 0x5ba090c0070242 0x18bc19f416f82f2 0x105629f86d2867f)) (q (w 0x1096256812f159d 0x1c0c06e811702a9 0x11660e08b1b1672 0x16c16b8cbd08a1) (w 0x1c0c06e876702b6 0x26045af8a570e02 0xddc08d8117138e 0x73451a8dab06ce))) (q (q (w 0x296c3fd40dd873e 0x1fb41698d9488a3 0x123e08d8b131aca 0x3c00683e90949) (w 0x381c3bb8513091e 0x2cac1a88d1115fe 0xe7c59e885316a2 0x21ec08a88dd04f2)) (q (w 0x37622c80dc891f 0x36ac08d8451091e 0xe7c59e8a35117e 0x26340e689c716be) (w 0x36ac08d80dc88b3 0x123e4c983fa81bb 0x1fd46ca8b070e55 0x8943a887590ee6)))) (q (q (q (w 0xd446888e070eee 0x9e44c0845916a2 0x2d7c6d5811b08a2 0x28d41cf8b3d138e) (w 0x12662c680dd039a 0x256c27284dd0d51 0x2b8c1b48777141a 0x163424c84cb8d22)) (q (w 0x9e41cf898116be 0x126651a81cd138e 0xe7c4c08b5f0995 0x1efc40b44cb84f2) (w 0x36541fd82d507ce 0x343b987f507fa 0x89400787510eb2 0x381c3bb82111aca))) (q (q (w 0x2d444e283511a22 0x218c59584cb08b2 0x263445c8877109a 0x114408a82791302) (w 0x271c5af8dab0236 0x73451a839f167a 0xa8a007c49901ba 0x11d41fa8caf0e5a)) (q (w 0x56a06ec66d08e6 0xf1a1f3c15515ba 0x358a228c2c706f2 0x146428a83f5162e) (w 0x106c30944599c2a 0x37246f042918522 0x146c261441b8bee 0x130e0e68b688933)))))) (q (q (q (q (q (w 0x30d2265c3d50915 0xb8c16e44f59592 0x15c60eb8aae85bb 0x1d8a2c5c43f13d1) (w 0xfe428745919a7e 0x13646f345fd87ee 0x194e1cf8c848c4f 0x1fa41fa85f91bb9)) (q (w 0x1a061418de08cc3 0x1b5a344c08714cd 0x2732346c4a50b52 0x1ecc2ac41018202) (w 0x1c5e569859a8dcb 0x13742a984030d51 0xc6c5e5859e8e57 0x1c0239ac66d0cd2))) (q (q (w 0x741284757873a 0x2e8418e4759802a 0xe7c10d85c116f6 0x185467989d88edb) (w 0x180628086008ee3 0x26e23b9c3f917a5 0x11046f440d981b2 0x1e7629a8aaa8883)) (q (w 0x22e21a5c5350695 0x109c2cd453599ea 0x10162028a0e8f4b 0xe7c10d8a430d85) (w 0x1ebe08b8bee8f5b 0x13ca3d9c24716a5 0xe8c1ac44f3894e 0x22c21acc69905e2)))) (q (q (q (w 0x64c5ed43a389b6 0x1a6604c81d50372 0x260a3dfc62f1d25 0x1cc1a147ed8dd2) (w 0x2ec2431c16302ca 0x1c840798b3b073a 0x640fd874b0e8e 0x1d2e54188688e43)) (q (w 0x21a64938a371ab9 0x2e3a43bce4d1379 0x181420e48799d36 0x13f4265487b88d2) (w 0x243609c8d9c89fb 0x21e248cc2f31b19 0x14ec3b948798a36 0x24de26c84828ee7))) (q (q (w 0xfc24a0c51b1789 0x296c58943f18a5a 0x19ec05f88ac92ff 0x262e2038be69307) (w 0x1a84358898d8afe 0x199407784811986 0xbac26c8a7f14c6 0xc6c14e836e9327)) (q (w 0x36ea1b7c2eb122e 0x11cc00a83ff0236 0x5542ac815b08ea 0x3845248c431496) (w 0x15620e1c1c309b6 0x1d0400349b78846 0x26e60e588188e83 0x184a504c53116ed))))) (q (q (q (q (w 0x39c50044198832 0x230401288b28c27 0x211c01288449403 0x1140218324941b) (w 0x22e401288aa941f 0x28ee1408306946b 0x290e26c84e11089 0x22d2122c2451171)) (q (w 0x13746f24a4999d6 0x299e06a8c2a94af 0x2a62539c3651ab5 0x2252541cb4f0f2e) (w 0x39c66e4a9990d6 0x25de29f89769537 0xe52555c43f1b79 0x1b2c3474aaf83ae))) (q (q (w 0x10fc3b782b70936 0xc9c3fc85ad1932 0x8c611883370bae 0x3fe43980ff0019) (w 0x9a2118c23110fd 0x119c2b442b7977e 0x15a661f885a8937 0x8c661f823110b5)) (q (w 0x257a365c3790ec9 0x8c633988990462 0x28ca3b7c0e71125 0x2fc42342318462) (w 0x7bc4844873908a 0x24242668a609213 0x8c6118889c9213 0x34f2057c0af10d9)))) (q (q (q (w 0x117c4f44ac98bd6 0x16ac4f4cdbd07ee 0x2ad437585d30ce6 0x26d442145ab8462) (w 0x141404681a4936b 0xfc40eb83fb1a8e 0x21b434889b495bb 0x1414646841c936b)) (q (w 0xfec013802f08ca 0x224c4da83f115ba 0x2433a85ab0c62 0x19dc43686910d3e) (w 0x27a2004c2310dd6 0x1252013c6eb1556 0x225423885b107b2 0x2419181151126))) (q (q (w 0x51c11885d30cea 0x228a004ca3310fe 0x8c4004802f99ce 0x9e02780268013) (w 0xc840048c1d0019 0x8dc4a54323827a 0x19c455a80270b62 0x19cc004887f0646)) (q (w 0x2644b82310ba6 0x1a4419483970d85 0x2b042d586151142 0x2467388a30ce2) (w 0xc1a013c231112e 0x216c2ee823783de 0x2a6407388a106ea 0x19dc43686751126)))))))) (q (q (q (q (q (q (q (w 0x2449f8027066e 0x240268829112e 0x8c444b86770cea 0x9e1c3819e8013) (w 0x228a004c00910fd 0x1c3c449404d9342 0x19d433b886d06ea 0x2284118800919ce)) (q (w 0x2a6445040098ce2 0x18c41f285ae8463 0x16ae51180ae8647 0x16be05f89df1141) (w 0x256a2e2c2d30b89 0x33744504447888e 0x14545544631817e 0xd562f583548e1f))) (q (q (w 0x132e1fd896b0995 0x2272435c86b1141 0x26b45b6493f99ce 0x151409f494b9852) (w 0x48c00c8702935b 0xc0418182c10486 0xbac4e5831b1a56 0x22ec1a08ce0936b)) (q (w 0xae442749e9905a 0xae61a084b519c2 0x2a66348847118d9 0xdd454c85731379) (w 0x1f7c3d58c6c8ae7 0x1a442e5c5730b96 0x20d404e8bf51146 0x16343428ae10572)))) (q (q (q (w 0x2433b886d047e 0xae64f4899708e2 0x163434285cb0139 0x1a442388009047e) (w 0x257c4638ce71146 0xae64cb82b9116a 0x24b468084ef013d 0x2722e5c6850dc2)) (q (w 0x172c2b9c8a30ae6 0x172e4368009132e 0x25943708b6b1145 0x1eae1ba85d7105a) (w 0x20844b286e10ae5 0x175c53b87ab0b96 0xbac15c8897132e 0x212a15cc86d0012))) (q (q (w 0xd041df45738ce6 0x3b42b985a5019e 0x16921dfc99710da 0x243fe83bf096a) (w 0x225c15c886d06ea 0x252a15cca330cee 0x298c067884303a6 0xbac1a0837514f2)) (q (w 0x19dc436800909b2 0xae44cb86711142 0x28c46418898877f 0x17ac26c837514c6) (w 0x24fc1ba84d90d62 0x175c1ba89a11146 0x15ce4af899709b2 0xf468a45a58572))))) (q (q (q (q (w 0x319c4ed83050b97 0xefa3d5c2eb073e 0x169445080bf12ea 0x15cc41c43bf932e) (w 0x265c23e83bf1be2 0x144c36342b98572 0x15ce1cf849d077f 0xbac18c85cb062d)) (q (w 0x77c3f183008b4b 0x80401682e902d6 0x1c46c0826303ce 0x128418f812f001a) (w 0x2ffc1ab86c9093a 0x2417588a319ce 0x12bc1a0868f0ce2 0x902016c5d71b1e))) (q (q (w 0x80655082ad0b52 0x9062d6821113b5 0x19cc4368d490402 0x80600486b70bae) (w 0x902131c98f0941 0x906004802d0bae 0x3409783bf0941 0x19542b985a91b02)) (q (w 0xe7c10082410c2a 0x1a3c6c78d71005a 0x21b44148341095e 0xae42eb80090cee) (w 0x8061bd8584805b 0x9061cf839d0c59 0xab618c89190639 0x49215ccc210011)))) (q (q (q (w 0x3152092c4b51a4e 0x4941fd42e98c72 0x2c94174853903b6 0xae444b83970dc2) (w 0xdd443b41259052 0x49433888a10573 0x281c41242e98012 0x139c266894d03c2)) (q (w 0x19d4451885d1342 0x219467086eb19ce 0x12d4342837505d2 0x20a444b86711142) (w 0x216a174c95f005a 0xba433b886d1ad6 0xb409286711142 0xba6341886c824b))) (q (q (w 0x2b2218fc1350efd 0xd5e2f58bbb1a26 0xae2033c1d900cd 0xcfc45143bf873e) (w 0x174c0928009073e 0x15ce0e98842867f 0x21942c2cc3f1139 0xb433b886d0ad2)) (q (w 0x270452c45698bba 0x175e26c88928b97 0x49400489eb005d 0x2ca2017c569112a) (w 0x2d400681af01ee 0x11a404484a100ce 0x14f409a83fb0202 0x201c41e8323095e)))))) (q (q (q (q (q (w 0x276c15c82111046 0x6f464285d3005e 0xf0415e83c3039e 0x19dc4368375024a) (w 0x240168569067e 0xbe6738568805b 0x28cc017802d1145 0xbe1f2831e805b)) (q (w 0x210a080cdb5101d 0x21644504125838e 0x2641da81b8835f 0xd841c38d4a863f) (w 0xc8e07e8175063e 0xc7c0cb808706c1 0x14f61bd8846867f 0x11ba24dc1e30935))) (q (q (w 0x15a652881990106 0x24c22e9c6971261 0x37dc4504639885a 0x1a0e6a088188cab) (w 0xc6415685f3031d 0x1dfe30e84e48d93 0x248a3efce2d1345 0xd94716480786e6)) (q (w 0xdd448188929047 0x244af82eb107b 0x19d433888a1005a 0x1ff464f875e8013) (w 0x224a016c2eb0b9a 0x19dc43686750b5e 0x12ac339868a90b3 0x216434f8539112a)))) (q (q (q (w 0xcdc43f86711142 0x1a2e37089651052 0x225442c8c1b10fd 0x1a2c672829f125a) (w 0x2252345c5490d0a 0x19cc19d889912ba 0x19d444980091136 0x225219dc68b113a)) (q (w 0x19d444984ab0b5e 0x2594414833b10fe 0x2166370867710da 0x14c424e820d17a5) (w 0x21fc42c85af112a 0x2441488930676 0x19dc436867512ca 0x224a19dc68b0dc2))) (q (q (w 0x300433a8895013a 0x19de19d85b5066e 0x1a2e19d8963132d 0x20f20b6c53102d9) (w 0xbac40388430156 0x341448384428157 0x20a2221c5311942 0x110c45080ab1832)) (q (w 0x19dc43f85df0012 0x2254255895f02da 0x2ae370833b0d16 0x14c424e820d07ad) (w 0x26840c3830282db 0x61e1bd82eb1aee 0x2444d8c0b1145 0x227445085130156))))) (q (q (q (q (w 0xcee2ed8bba841b 0x832221c5331129 0x16bc221420d8ce2 0xcdc19e887f10da) (w 0x8342438829053e 0x2282106c6751126 0x2fc238809d05fe 0x224c10684ab112a)) (q (w 0x144c44d88a30cea 0x314a106c0ab0012 0x75c1f885651a8e 0x25545108843099a) (w 0x24b410686eb12c2 0x2fc45085490d0a 0x12c444984ab112a 0x2742db85dc85ff))) (q (q (w 0x227444980091136 0x12c444a82ff013b 0xa7c04e42ff8956 0x16bc436409d85fe) (w 0x27419b833d10fe 0x1e6c768409d9126 0x2a4605842717ca 0x22845ae86170b6e)) (q (w 0x15ac37586e7113a 0x24c214fc0091136 0x134c2718c0b084e 0x28cc44e80a916ba) (w 0x228c004889b0a92 0xcde449809d0156 0xf5c1fb845f0b15 0xcdc2ef8671093a)))) (q (q (q (w 0x2404e8895053e 0xbfc05588a3041a 0x2d7204ec56f1126 0x226c44a849d07b2) (w 0x784288429f8012 0xfe41fb855f0ace 0x2b1c30b864a866f 0x282c14f81db00a6)) (q (w 0x19c444e88a10b6e 0x15bc04e8829090e 0x228c004889b041a 0x177444982ff0156) (w 0x19ec45040538cea 0x17ac6b6833a813b 0x222c697880a8157 0xa7e0e087d0841b))) (q (q (w 0x1d5a17fc21b12dd 0xb745f9433b8732 0x361c2fa87a685bb 0x35c0748cc713fe) (w 0x1ff435886650d26 0xbac1c08cc30d5a 0x1ab42108a8c867b 0x8721c0c381067a)) (q (w 0x11c471e86a90af6 0x199c0a7831a843b 0x484655801b043a 0x136400386270c62) (w 0x53e2a38a1a8243 0x87610f82210b21 0x19ac33485791471 0x11c68f421f81ce))))))) (q (q (q (q (q (w 0x11040438a5f0162 0x10863408e3887ef 0x1fb2221c52f1525 0x15145dc448788ca) (w 0x40e081886c893b 0x21b2258c37514c5 0x7644e645118dfe 0x315c20a83fa8af3)) (q (w 0xfe429d8bf88b17 0xa6452e88088b23 0x15522dbc3c3078e 0x303c19245db89a2) (w 0x9e08880268c97 0xf12088c3b30829 0x37c52e441590ae 0x9dc35246778382))) (q (q (w 0xdc414183c714b2 0xe361c6886c8507 0x21b2105c20b10d9 0x23d443641ff83fe) (w 0xcce199886c8d03 0x21b2185c30b10d9 0x23dc436468b923e 0x436086886c8d4b)) (q (w 0x21b207ec0fd10d9 0x41c43640f981f2 0x816102886c820f 0x21b2197c32f10d9) (w 0xbe41a443318662 0xd1617c83448693 0x21b21a1c2f90685 0x249443643098612)))) (q (q (q (w 0xe1e1c3886c8dcf 0x21b2010c02110d9 0xe2443646ff950a 0x1d5e595886c8713) (w 0x21b23d3cc6f10d9 0x328c43647d1923a 0x202669b886c8fdb 0x21b241ecacb10d9)) (q (w 0x85443648579c3a 0x29e17c80a6842b 0x21b21b5c36b10d9 0xd8443648599216) (w 0x217617c8a0286c3 0x21b20fec1fd10d9 0x9b443644098812 0x2196613886c84db))) (q (q (w 0x21b247ac94710d9 0xbe41ca48f7993a 0x240e4e7886c872b 0x2aba431c2f910c5) (w 0xc8c43642f985f2 0xcfe19f886c8647 0x341a013c02710d9 0x28e21e6c3cd130e)) (q (w 0x5400984850cda 0x21b62568590802b 0x1a44361863911f1 0x242e3ac8aee8c73) (w 0x18fe077863f060d 0x387a48cc0e31321 0x1934708834d152e 0x2f545718de11b16))))) (q (q (q (w 0xcf21a6c6911c66 0xe042a9433d89c2 0xcf6270833d0a32 0x1c7c4ad83cb06a9) (w 0xd821aac5eb1bba 0x1b2a1c0c3871522 0xc7c1c346cb86d2 0x376c72e431f867e)) (q (w 0x311219fc5eb0be6 0xca22f9c52b09ee 0x1f8c3fe491d8662 0x248e0eb8d46923f) (w 0x249618b866b16b1 0x22fa367c53b0d9d 0xfae45888cb07d6 0x2542458cba5015d))) (q (q (w 0x19b423a831b17da 0x249610d8924925b 0x24941cb869d0e71 0x1ce650688508d3b) (w 0x5940b480f711e5 0x24fe0f48ed29263 0x120c244840701b9 0x17e620585f881bb)) (w 0x251e1ba86ad14b2 0x4a5cbb312b5 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,66527433515093),(4,2040039),(7,4685932415214223163417),(8,2287643987310893277206),(10,3136185197056112009221),(15,12819292332),(16,846777894210412596),(18,123703179010133),(19,66498779175494311507755060),(20,18135842856281024290144260),(21,69521647351997886754103337),(22,309503145848709327832360493081),(23,1040450275608486041),(29,68725852823612),(36,1035923583082487951),(37,1148541614534877382),(38,139646366089276),(40,1148550411634647175),(41,16711950505),(47,8302007711856162185364),(50,123153356161076),(51,936832844864520327),(59,92369178460297),(60,495452590638030889),(61,1139536064413335652),(62,9371648620262064889941),(63,101167352086678),(64,8322211925),(72,5476443726140886613743508215889926),(75,981896878684758151),(78,1745020),(79,9408960997608910422173),(81,88255274419400942389723140),(83,8264825944947502260245),(84,572025879736918108),(85,37783101295547712356712501),(86,62126098341920),(87,8412152194057900466201),(89,7674566190327542120583),(95,16979255381),(96,8892262985418631422092),(100,1139532216391024797),(101,7969822190145161552008),(102,968374535534575763),(104,1085494518219399313),(108,210467337800197687965095346180),(110,21103705443539299784353635982117109780),(122,247720521641435143),(124,84122639949876),(125,117108257235078),(126,86321663205428),(127,66498779238544706290983046),(128,64078381673879059237888041),(129,86321931657268),(131,84122639835188),(132,65289853400915678338285701),(133,117108257234996),(134,86321663090740),(136,140754602909879),(137,68723637919792),(144,20771641845888924028664703099580252182),(146,10469777441),(152,1148541614534877319),(155,37480242601799905253564444),(159,122060287959172),(167,9408771827179080302737),(182,9445881510103208362199),(183,631421964071223011381980954781),(184,88859811125191751070040070),(185,140203907621047),(189,118210050556051),(191,1085495069048692902),(192,4612194982366663966756),(193,6715317487940734992405),(194,1157565307067269232),(195,572025875844210717),(196,418865005472260125),(197,14315123785353289572356),(198,31133160660864922755940356),(199,68726725247027),(200,30226281707103378114510854),(208,9445872500154771898583),(210,8228238735114278961292),(212,68007870329103000978653317),(213,68725651120160),(215,14228095063),(223,572024230469156911),(225,436895896790343705),(229,436871705521192977),(232,237702018664476056212369244176),(242,9408924968811555397777),(254,86321730314292),(255,95119098552372),(256,8301759996280577695768),(257,101716168220724),(258,92919806599220),(259,77379997225459182223335584),(261,95118829854772),(262,8855256889681630380057),(263,572013781216305193),(266,455606669324576698553827295284),(270,255041339906525182220868722709),(271,454917993894682649),(273,391858251249393671),(275,69827176136751),(276,5963285945831363328468749115490313),(280,1753212),(283,454896551270359060),(286,72846082454832482526281868),(288,33551454981412405790564396),(289,222105577119788),(290,139103657705574),(291,468396903785209861),(292,55528894341140),(302,999920074092650643),(303,779215654804922503),(305,999917878961709188),(307,20605326119329653072569700807524859948),(308,1819524076029780000),(310,9334881253798960111668),(311,9187564043776003080376),(319,455608181404075815138704400393),(321,68723033874464),(322,17114587340),(323,29017724939481407440912404),(324,9445818464106941382829),(325,1819524076835577909),(326,1139547610023649437),(327,69827377635407),(328,138554371768461),(335,85771570913305),(337,84023517582450822507331602),(338,38388006882170751916015677),(339,12819243040),(341,18610956659194675678103867431114129412),(342,2287643987311497232388),(344,77077507516117049029140630),(346,999917878961823879),(347,38387564173826530413551648),(348,562984041973194793),(352,55528894382125),(356,139103052759068),(357,1008875041712414745),(358,33853243727977340482306097),(366,72845455315073572302602373),(371,532369834232716843631435153543),(372,1744948),(378,62128917299217),(379,4686036006255144190012),(380,623989789994527079329942306869),(381,9740317738225044078596),(382,824242854582960260),(383,508963386433019940),(388,103916265316404),(389,846777896022474804),(391,563003834994483255),(392,1148531717184946326),(393,9408825870374407446678),(394,85767611654165),(399,631416521322197805518631870516),(401,77077212075463598836686900),(407,101717107875892),(408,101717107744820),(409,136901614297140),(411,5192920848324896140774745310879897),(413,213859239911468),(414,37782510923150869070675997),(415,309519165997400627436425879556),(417,1116994424628641845),(418,1116994424628510773),(419,1116994424628510761),(420,1116994423688986677),(421,77380661380305079072579744),(422,4686036006805437251688),(423,76473450434700800018735264),(425,67102135280663800793243798),(426,2535581006341135234067634657280044),(427,534854477731978015660810477628),(428,571990141984759834),(430,9445746397715736666272),(432,1148513574035103796),(437,5608481308422950846488),(439,255033179546553311831286497284),(446,1842018978516606982),(448,631415917375810344716061515828),(449,563012082002665501),(450,1134992876393824348),(451,103915527053364),(452,139100905914420),(453,139100905914525),(454,103915459944500),(455,468400752277233669),(456,9408915964910768808070),(458,623988277066311086771828523061),(465,9298113844446847803421),(466,571987392802971689),(467,9335043388883103547537),(468,572019282331631663),(472,126459139006569),(479,572025875844210729),(486,454910295165534213),(489,4888627757517009094939016997478540),(491,1035949974583173326),(495,463922444504342535),(499,15089828488004130512916),(501,9297717512285738139702),(504,15101288605),(506,224306412503116),(507,69520577224711166858862737),(514,68727664648261),(516,6789185535630768283700),(518,9663946777),(522,38387564205351728073539616),(523,81917106159640),(524,1135037413527888044),(525,4686036001857030864941),(528,14905541237433698844704),(530,1148541614467260563),(533,3136266277794537988117),(535,4686022496006420889647),(536,38387453479846891496267846),(537,1040450275608289415),(539,9445746396616225054880),(541,7637744768020833730696),(542,118761685901462),(544,15436669071),(545,75264524615085071064031439),(546,5030592243528567713134934110707860),(547,309512213788597724866498904108),(552,68722496970784),(556,15053106176229332672544),(558,101553901355201108105232400),(573,33853944789827131569438764),(579,9335137992517187469517),(583,1040451374381850710),(587,51682885181459),(588,572025878663061551),(589,77379554481080115515334801),(590,140754602877100),(591,1040455223477985487),(600,68725651185684),(609,563003285440167961),(610,52232909922324),(611,131956831363177),(613,65894427121817113412665477),(618,6715299436706505596949),(623,257522056647699677509469937670),(626,37783101318059662709833774),(629,12839492374438441811996),(631,123709890871453),(632,954848891298807869),(633,9445746396066402181280),(634,8818579599613415055528),(636,122060489269405),(638,8302007727800557142149),(648,1121500773102043188),(658,508966138500735024),(659,118210252169382),(660,1013430327178879111),(666,77078356138419077612617814),(670,963856090553565245),(672,1148557009375387855),(679,17114456239),(692,4868323061667661521313334088073349),(694,68723168157716),(696,9445746394416664912029),(697,10805780508),(700,7969682573058819367045),(705,20605305822063862181305002000046735396),(706,1080932636824084521),(707,983124),(708,486445941138726917),(709,1153061708514295998),(711,8214690355266556165292223898001429),(712,1148544363515281623),(714,119860458823823),(720,1148557008704381135),(722,25995041347460474903658517),(725,68913383840948738905677849),(727,391859900516835353),(729,8523143429417253658646),(731,27203708975711215706963988),(738,563012083211083817),(741,4612172464368526991396),(742,562979093835259945),(743,18135842856279375626797062),(745,38387933104204405648506956),(747,116556621946973),(748,9187564042126735638712),(749,563003286044237856),(750,2039908),(753,1117020816129425449),(759,563009331076177940),(761,9408924968811823866001),(764,13429734148748914434092),(765,1010193228048634083570570797104),(766,1135030266232471759),(767,68726724927508),(768,68010268680586249578455185),(772,633898146676441616215547707565),(773,9445872489157440684189),(775,5192923328738667914020240177209492),(776,1148550411634614491),(777,414377898519330841),(787,563003285574426692),(788,8302007711856162185237),(790,38085258954455229361668140),(792,53332153114644),(793,4169459613798484017169),(796,38388006891177951707627582),(798,77077876473537963310186646),(799,46733271146501),(800,468430991934496847),(805,534847527736942039470343110802),(809,572010483016982557),(810,14362312789),(816,1010196855121254340687550840876),(827,29140078272537),(830,1819524072472936480),(832,828757449729155124),(833,1080943082923106385),(835,454896551404675113),(836,72845455256526777952116878),(837,6936696433976699617332),(838,77077544396111991228653718),(844,596754201993243226928542097553),(845,72542264476329302475374645),(846,633902377325937933076073472041),(848,563000534983155748),(849,62128917037073),(850,6936804526965497307188),(855,30225285519868054475153412),(860,70126220505421030774784055),(862,101553901355202208690978892),(868,309519165370229344977742381060),(869,224858516987950),(870,896317493198602372),(871,1153061708313092311),(876,8412724196295184293984),(882,37782510945688110338900000),(883,8322482228),(890,25388475337674377253666820),(891,572025878663045173),(892,216055242866692),(893,100616858026134),(894,118209782145156),(895,140200014716980),(896,213858904293420),(897,222652312633348),(898,3318039),(899,224851335888900),(900,468429892288651341),(903,53332421566486),(904,3318025),(905,3350793),(906,3837386691973973352455),(907,77077212210542447646490694),(908,3318031),(910,3252501),(911,37782363340203724858834988),(912,16617114724937517060081701812950990869),(913,3350805),(915,3252503),(916,9408839379524223475862),(917,563017030140936269),(918,3350807),(919,3837314625581896466439),(920,563005484933021741),(921,1085491219885859022),(922,67103315556994605969236006),(923,3350811),(924,9150598488138068492316),(925,8892253977669620867212),(926,8412471985919958523928),(927,3837138962656239214599),(928,8855473075661977608277),(930,3219749),(931,3252517),(932,468400752277250055),(933,1906761929699564254969570930106372),(934,3350821),(935,127005875363990),(937,3252519),(938,1319609671501783044),(939,118208037281844),(940,468412297619251205),(941,216057927548972),(942,14646976032994075500562),(943,217707194990636),(944,77380144799408472895103136),(945,222105241501740),(946,224854020571180),(950,549710667369640007405794680873),(951,116551789518869),(952,633898146454972550907230543964),(953,9445881515601102069975),(954,2072676),(955,572024229395554366),(956,2213847997219260760069),(957,69826370846779),(958,8302025743848468381841),(959,314474553079813667132507897902),(960,101167351906367),(961,2072696),(962,85768417222709),(963,9408979020801432281245),(964,486445391383175204),(966,3219781),(967,3252549),(968,307043285734533586578026397724),(969,8264708851355110244376),(971,222105442885678),(973,3252551),(974,77380661380305078804144288),(975,3318087),(977,222657145061452),(978,4058752127208774164559),(979,968358592548855860),(980,224307217989731),(981,38386567995581362793119768),(982,572017632728244265),(983,2089231806845254059076751081005060),(984,1153061708514443471),(985,2109578588423922127133101053329414),(986,3318097),(988,1148550411634647206),(989,1008892084880678937),(990,37782953708079374922121269),(991,9408924972110761935031),(992,140202632208495),(993,3318109),(995,69827377455136),(996,17114325164),(998,633893310309008307950621294620),(999,3318111),(1000,84122639843380),(1002,8191178622027588354190),(1003,7969822202790015082632),(1004,1121520014555553928),(1005,77077876473537962840424601),(1006,3837377668281373466665),(1007,2576118576963230112882884507664390),(1009,138548934582325),(1014,9408924942419383951412),(1015,125352446599209),(1016,572025878662783005),(1017,9445881505701805949078),(1019,18135842856281025699545094),(1020,1044962120432017577),(1021,2250741493062791380996),(1022,32989040254996),(1023,391835709717291015),(1024,2109620692289712716710386317246500),(1027,30240126771225),(1028,65289927187891973176582196),(1041,252558206088528760762347610118),(1042,77380439947315850935247001),(1054,824254949345116212),(1055,46732935602205),(1067,855784545856962612),(1068,1040432130579152948),(1070,8855121764102300934165),(1071,8486511172590022500448),(1072,1035953269896061033),(1073,5030572426814613989120105539313717),(1074,1040435979809529908),(1075,34156250045217882449068076),(1076,9408852905719825146001),(1077,1015895),(1078,9408875429215923265689),(1079,67625669918740),(1080,123703514759270),(1081,1139528367697264668),(1082,9445881505701604622486),(1083,279256165937225769),(1084,314474552673922236670552981580),(1085,76473450412173454421926028),(1086,999917329071923353),(1112,436896446344929305),(1118,1139547059529613432),(1131,9371981942711529709673),(1135,126451958227045),(1138,30226281806164425760096260),(1142,88520954478620),(1143,8855473083358559150134),(1144,689131017068421254),(1145,84122438606985),(1146,104465886814260),(1147,68008866462291280396353588),(1148,69827377741886),(1149,51682885672982),(1150,67626139820100),(1151,68726255427661),(1152,69825297276990),(1153,86321663098932),(1154,382838957366747161),(1155,1148536666665394383),(1156,534854476883333206077973372969),(1157,2535581007852403211568362258038825),(1158,1040450275608043655),(1159,38387564232378275183706150),(1160,15101321420),(1161,51682885394454),(1162,117108525670534),(1163,34088551882774),(1164,238718270792998917),(1165,122060287959193),(1166,855784544783220788),(1167,1134992871695753236),(1168,10268893316),(1169,9445818456959444689053),(1170,3837386676580274069545),(1171,1013428127954239645),(1172,495453140528439366),(1173,119307280253024),(1174,17282053276055325211179728296827092996),(1175,77077913186856835860447377),(1176,65288783381671362860073105),(1177,2072660),(1178,119307280056404),(1179,563003285440184340),(1180,119307280056406),(1181,1148519072331514009),(1182,140200082071702),(1183,4021858611570007154696),(1184,4686035998007800537120),(1185,4464575966839121977352),(1186,468430989786751023),(1187,110016861820450416187842604),(1188,8486529217774857560160),(1189,2576168106353119658521862110281760),(1191,689132662241525788),(1192,3172948079714691497988),(1193,30240126828564),(1194,68725181423645),(1195,84122639433780),(1196,9445746396616224137249),(1197,3320765255823988736044),(1199,2039860),(1203,140202229817497),(1204,563017029805056045),(1205,121510330744989),(1206,8191178622027387027601),(1208,9445872508950931939516),(1209,9445872508949925167261),(1211,9408825870374608806038),(1212,8855464059666629992472),(1213,140200551833772),(1214,1153060607592603709),(1215,14646962521644095184919),(1216,69825498669118),(1217,139104327958615),(1218,139103053660317),(1220,9445881507353825247385),(1221,4132561619850535206916),(1222,4132561602806427197444),(1225,37783064370525569775231029),(1226,14967038078),(1227,2039892),(1228,85772108308513),(1229,68723033915428),(1230,68723168157732),(1231,68727664713757),(1232,69827377725500),(1233,69822679760934),(1234,707149264137011332),(1235,86321931657350),(1236,69827377725493),(1237,454896551270432809),(1238,140202229817476),(1239,414377898989232148),(1240,77380144799411771899355281),(1241,572025878998401077),(1242,3726634149045950914598),(1243,436901396831920160),(1244,72540862343627466164346900),(1245,30829748465705265861550086),(1246,32989040255012),(1247,3689754181594427990020),(1249,572010484829143110),(1250,139102919516317),(1251,69822679744544),(1252,4058752127206357917734),(1253,34088551882790),(1256,68725651152941),(1257,3837377660034230853670),(1258,508962286787174438),(1259,572010484829167686),(1260,69827377856604),(1261,69822679785510),(1262,53332018634781),(1263,562996686356914201),(1264,572010485164728345),(1265,8855464076159572877366),(1266,140754603065559),(1267,69827377741879),(1269,572025878663061559),(1270,8855464076159304409142),(1271,9445818464106941358256),(1272,1783455692431409196),(1273,68727664943149),(1274,563017031214342189),(1275,572025879736582199),(1276,120411020517526),(1277,508960090515308561),(1278,77379554490089513927573649),(1279,218254266122244),(1280,9371959417022582866041),(1282,633901471333153050184327233708),(1284,9445881507353757933740),(1285,131956697178221),(1286,8301998720048258031644),(1287,855785096552194183),(1288,127005875298344),(1289,127004800630824),(1290,140203236507823),(1291,123709488275639),(1292,382836208453320729),(1294,125350030385157),(1295,553977392339886100),(1296,563000536660877337),(1297,563003285439946777),(1298,1013423728363749521),(1299,140203706269759),(1300,563009333223923732),(1301,508963937866588197),(1302,69825297104947),(1303,68725651431484),(1305,2039932),(1306,8486515701484524347494),(1307,140202431127709),(1308,382835108740366361),(1309,490925348289355796),(1310,71333560125763489279221905),(1311,1475820599486753849348),(1312,79172421296209),(1313,954848891298914397),(1314,572008833883758630),(1315,32989308690452),(1316,139103255052384),(1317,436900846605959197),(1318,140203706269879),(1319,222105241526313),(1321,38387896282777701094899756),(1322,30240126844950),(1323,314474553005990655443782287404),(1324,68727664902197),(1325,247727118711201797),(1326,29140078297108),(1328,4612140932571314167849),(1329,563000534983155732),(1330,8560118009300698333224),(1331,247613700334958727173232443396),(1332,86321730322579),(1333,117110270566547),(1334,140203706269883),(1335,68726725247005),(1336,62870046267194771252543621),(1337,46733204037657),(1338,33854018585804027250196524),(1341,4649007398023202455628),(1342,140200082071705),(1343,563017030140862524),(1344,30830818381368988665061396),(1345,1819524072003149856),(1347,53330475188249),(1348,562996686692261908),(1349,508960090381090833),(1351,53330340814865),(1353,75264524615086170844102863),(1354,1013430327178879174),(1355,69827176046639),(1357,4612122915425703338009),(1358,109413756493959),(1359,77380661434357069687218333),(1361,38387490413869084560539692),(1362,468430991934283783),(1363,65289927187904618030112904),(1366,77380144799408473029337248),(1368,563017031214735420),(1369,7969822190145161576581),(1371,69825095983126),(1372,1148541614467752086),(1373,15053106167432971141196),(1374,126451958226985),(1375,1080989263015518249),(1376,1040432681274491015),(1377,27808430148951556166459412),(1378,563009332753956893),(1380,4612194982366663901220),(1382,14942101406429315383300),(1383,1148541614534877334),(1384,125352446664809),(1385,140202632265839),(1386,131951059410985),(1387,8191183131675536392342),(1388,1148519072331563158),(1389,544992186539229222),(1391,68725651243067),(1393,69827377872958),(1394,1135007172124975158),(1395,1135033560404377661),(1396,10470006845),(1397,16912711741),(1398,140754602934335),(1399,37783101318059662709923844),(1401,743160466218213477),(1402,1153061707238981804),(1403,8855464092651978825812),(1404,77380144799411771899838671),(1405,9408924968811891458255),(1406,4612194980714644938793),(1407,69825297080375),(1408,68725651234845),(1409,68722496839697),(1410,3136320334185749331972),(1411,508960089911697440),(1412,69822209974304),(1413,118210788769887),(1414,382843355748802580),(1415,31131979875570177766735876),(1416,69825296998447),(1417,1787959290313760772),(1418,4058752127208773836841),(1419,1837530776884428881),(1420,1270064574820999191),(1421,184665178854596613),(1422,563007134804648013),(1423,3173083187703512612868),(1424,4648863265240792809516),(1425,31434100668023790842880008),(1427,62126433837088),(1430,4132476041012858945552),(1431,3837377657284981891077),(1432,463926290647785513),(1433,140754602934455),(1434,15089819488501457166344),(1435,88520953921552),(1438,34088551653395),(1439,1117018059497611305),(1440,53332421550148),(1441,572010485097603104),(1442,68727664844845),(1443,1148557009375387838),(1444,572019281391763503),(1445,4501460462632102674469),(1446,38387195193890916597440534),(1447,69822142816288),(1448,37478951172067865758367772),(1450,2072628),(1455,69822679752751),(1456,34155991781788153232621605),(1457,970583076095590595141503926313),(1458,633898146676459607517467230240),(1459,4058752127205888040982),(1460,563003285440167968),(1461,572025879736918076),(1463,77078319276465475716628670),(1464,4649079440771954163756),(1465,1148557009375576286),(1466,34155475169369097972744221),(1467,1153061707239055532),(1468,238713322386694149),(1469,4685941425713019543593),(1470,8191210153272293859463),(1471,1139528367697477686),(1472,1085487370991141009),(1473,38386863166017186210103340),(1474,4612231015561058508885),(1475,1035953266741813289),(1476,468430992672219143),(1477,8389361723),(1478,463926292258414633),(1480,382828510462550021),(1482,10201341985),(1483,140198000640052),(1484,3837386691975785865248),(1485,140754602877111),(1486,1135029716073300092),(1487,486445941273698372),(1489,468429892825489444),(1490,1876020),(1491,1769949291864244268),(1492,8523595835),(1493,544992186538844167),(1494,9445881516150052454590),(1495,1153061708514517214),(1497,572024229395554336),(1498,4501496501875354517541),(1499,34088417468441),(1502,1004420926618452022),(1503,1824027674583752780),(1504,1783495277937418316),(1505,140202162454711),(1506,563003286044188704),(1507,563003284902903825),(1508,563003286043754525),(1511,68726725288027),(1512,1842001386330562566),(1513,9445881515601102094542),(1514,69827377872990),(1515,77078319244940828349309135),(1516,66498484090639526938181777),(1517,8892267488468502978700),(1519,468430992873742368),(1520,139096341946471),(1521,139103656943721),(1522,98531513050719486512644174),(1525,56628540227631),(1526,3837386691972967055367),(1527,2089231806845254059076751080964100),(1528,563012079385419817),(1529,7674638256168252850309),(1531,3689740657049234284569),(1533,314463066328857160383392169988),(1534,2250709958520020836358),(1537,123709890928846),(1538,33853944789819433645621292),(1539,53332622876701),(1540,68010157747887788702957702),(1541,572025879736934494),(1542,4612194985665400447024),(1544,86322065752196),(1545,468430990323638319),(1546,69521204589642911155667092),(1547,8486515702584237539465),(1548,15101255833),(1550,127006345191559),(1551,999917878961954969),(1553,1035946675980648582),(1554,10469253145),(1558,6752215479142120038541),(1559,55616491367525793297211525),(1560,100615448576132),(1561,12282159236),(1563,140204712927415),(1564,85771571437601),(1565,7969822190145161560080),(1566,391858252256043033),(1568,53327991848980),(1570,77077913344508114605678737),(1572,69520835582720337681768598),(1573,68727664525357),(1574,76473450434700800018350225),(1575,69827377668125),(1576,140202162692249),(1580,1013431976379195590),(1581,68723637919776),(1582,53330475032593),(1583,69827176546359),(1585,382835107532316694),(1586,69822679760918),(1587,69822679785494),(1588,29140413816852),(1589,17531453724441157293981700),(1592,77380661308244735987212496),(1593,1139534415481462938),(1594,69823015346224),(1596,8302034751047790600349),(1597,572004985123282969),(1598,508967238012370985),(1599,68726725247029),(1600,72845344589573134576918664),(1601,70126146709430938404036629),(1603,105009870503965),(1604,7969961801733610045576),(1605,8486502191785355886726),(1607,100616455241791),(1608,68010047175511386971357332),(1609,1067415241073754160),(1610,140200014823574),(1611,126457663250599),(1613,13429734148748914237484),(1616,77078356133924276428005582),(1618,707149264137109638),(1619,255032272667680624427061526532),(1620,896320791733518471),(1621,47834460635158),(1622,1837528577726980174),(1624,727940178971584252433408524294),(1625,4685968447862754230310),(1627,563003285440069692),(1628,9445746396616157954208),(1629,67103352950413652806238343),(1630,572019281593229374),(1632,1148545463832207567),(1633,563000534513369133),(1634,563000534983090213),(1635,391858251249369095),(1636,38388006886672702141603886),(1637,1783494178089844768),(1638,633893310382759229058416877628),(1639,968375087236718727),(1640,68723637747741),(1641,68723637723161),(1643,1148557008301646014),(1644,36573806527539157284364295),(1645,1153061708514517182),(1649,32988100501521),(1654,118780577708301172588511270),(1655,6328060360930043518645164202552585937837982801384810601562116),(1656,9445872508950931800237),(1658,1148557009375518910),(1659,463926289976598566),(1660,1035946675980648595),(1661,454893802491289620),(1662,1837521980522930254),(1663,83572547723273),(1665,32946770778245046251143196),(1666,1148557009174143191),(1668,3837386660635610390535),(1669,1148557009174143198),(1670,47833453633555),(1671,5192910944804581875748044407046296),(1672,33539064520742),(1675,139103322218702),(1676,28715308972093318854197292),(1677,1787975784867209222),(1678,50583239294995),(1680,563000536660934676),(1681,69826370822199),(1682,4169432590551519699012),(1684,140202162446502),(1686,563017029335531597),(1687,62126433706001),(1688,175654130839355399),(1689,8191322743263783526545),(1690,14315123789751604518916),(1692,131956697145449),(1693,140202162569366),(1695,1824004580007124998),(1697,26296165952668867930267652),(1698,1148541614467629206),(1699,77380144799411770892746909),(1702,563012082606710829),(1703,68727664771117),(1704,563000534513197081),(1707,4686036006805034360880),(1708,38386900045993434027507756),(1709,382838957635182617),(1710,123709689569425),(1711,1148557008301703351),(1712,53332622811168),(1714,30829305680793252013326340),(1715,463901001746030614),(1717,563012079989465129),(1719,885524789128048197636),(1721,1144031411796680757),(1722,17531416839961858464342022),(1724,563003285440143392),(1725,68725987065885),(1727,454892702778335252),(1729,954848886466486293),(1730,29017651170518961356374044),(1731,247606143699950350403966746630),(1733,4686022496006420889679),(1736,15717068780757343856017412),(1737,122060220711095),(1740,53330340872217),(1741,391847256133115929),(1744,968375087236694169),(1745,463904850171043881),(1746,572025879736934462),(1747,382835107062530056),(1748,968375087236694163),(1750,28715419661567709145317420),(1751,7674638256168252833927),(1752,18740600954528664461189142),(1753,55616491367525793297137797),(1754,572010482681323537),(1755,7896134314484615553175),(1756,122060287959223),(1759,8302007711856162185352),(1760,855785096552431769),(1761,1459212463857246217),(1762,4685941425714160394281),(1763,2535541388028047405901083754987552),(1765,7932928701997742456968),(1766,224854221955118),(1767,31131795439656287464644612),(1768,7932928714642998476932),(1769,4612091385279905505326),(1770,25993934493259411985842180),(1771,117655865196629),(1772,53330475089945),(1774,68726725238869),(1775,1040449723772100743),(1776,69827377856572),(1777,572025879736934455),(1781,2089231806845364757556692634509333),(1782,68723436593188),(1783,572024229798355023),(1784,1139528367697231896),(1785,122408203811973330150506500),(1786,68725584339012),(1788,16980295892),(1789,8855121781695761948710),(1791,3837377684775725506565),(1792,8191210155471317213326),(1794,382843355748802585),(1795,8523726907),(1798,508966138500743209),(1799,62126568210473),(1800,68726725271643),(1803,1842020078028251140),(1804,68726724976693),(1808,62126568210477),(1809,68727060545581),(1811,563003283896442905),(1814,30829748429675369062522886),(1817,4612235519711716900941),(1820,222109872152620),(1826,554003234286264358),(1831,5030592243528567713122289458528392),(1832,468430992672546863),(1833,77078319276465475716571326),(1834,212944427136656475319624056836),(1839,391835709247488007),(1842,1013432522242138253),(1844,508963938873499696),(1847,62126567923729),(1857,123616465476733266517180420),(1861,139103321440310),(1863,6125021676485269176348),(1866,441403896880578610),(1869,572025877991931983),(1874,12839492374438441771036),(1877,68725584339004),(1878,100063880446006),(1882,5922721126019523290836145675747332),(1883,4612176961917619044372),(1884,1015860),(1893,8389492795),(1894,69276749578336),(1899,7305658334849832984711),(1903,29140078370836),(1904,7305658333200229924999),(1908,1824012829767278596),(1921,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2711946 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25624a6c05904a1 0xcec0c54959899a 0x3bc2d289bd0317 0xdd46418cb692bb) (w 0x1aba4b0c4d90962 0x330c35886950bd6 0xbcc09349638d5a 0x24944d1831d007e)) (q (w 0x29d4393821b0b82 0x17e24b2c39f0ebe 0x9ac6f68e1903de 0x17e60278ca884d7) (w 0x270a152c72b0549 0x1ffc5e845998b32 0x351c2c543e787ce 0x162e0eb85390dc6))) (q (q (w 0xfea210c4210785 0x19c00647618ec2 0x1fb404180c092df 0x9ec3e3894a92eb) (w 0x89c1e384dd09a2 0xdd44d08a59039a 0x145c2ed427b8d22 0x252e2848bd88bb7)) (q (w 0xb3c18082810c99 0x1046ba42cf86e2 0x263e1b28a46930f 0x67a4c8c3a11691) (w 0x26f24e0c083021a 0x108c33049c384ee 0x273e2568c1e939b 0x27a60738eb70c25)))) (q (q (q (w 0xfb22d2c0e70b49 0x12ac294ca950a52 0x3b607689ae9407 0x1d6c331879917c9) (w 0x39123bdc77b0d86 0x280a3ccca97052e 0x245a501c00907f2 0x2572503c9cb007a)) (q (w 0xdd425882eb1986 0x286e3338cc292bb 0xffe24483ff1585 0x32da518c9eb0101) (w 0x13641ba8c7f0f7a 0x29463158be48f7b 0x38e46e682c31bb1 0xf342db803500c6))) (q (q (w 0x39c631815b0492 0xf32161c1cd1686 0x1a9c24443cd81de 0x23ec28c81208b6f) (w 0x48604086311a86 0x27f24b8c50312e1 0x81c35a45378a6e 0x281c71642078a06)) (q (w 0x27f65038d648a07 0x245c3a8839d174d 0xbac00280bd02e2 0x81e10383fa82e3) (w 0x297e5bc87031505 0x216c03780690019 0xaf416980b114ef 0x381c1d08d588163))))) (q (q (q (q (w 0x185c6d28c0b1c66 0x10c253cc69113e6 0xa3e14786210a42 0x2aa218c617121d) (w 0x1042cd40ab86ea 0x1d7c3318e451a36 0xdd45c586ad14c6 0x243e26c8a288083)) (q (w 0x214a514c39f1365 0x23021d1ca430746 0x16c2521c8b3017e 0x149a1c8c5ad0722) (w 0x944414a85803e 0x56a546c8851102 0x342452f4a9180ba 0x4a40018062952b))) (q (q (w 0x1b2c54b8b0880c7 0x176c3d183f50842 0x108634881cf178e 0x210a341ca410d05) (w 0x20f2520c89309b6 0x11c2514a978276 0x189e3138080808f 0x3661c18b0101b1)) (q (w 0x1a1c1c5c9000d 0x16f40034a998b82 0x1ae035885a9543 0x12bc004812f19f1) (w 0x14c57e885a825f 0x180e301865c80a7 0x27ba32ecc8107f5 0x172a153c6d1054e)))) (q (q (q (w 0xb1c3b245cb83de 0x37341e183c70736 0x24c6084aa9969e 0x29d2555c1bb036e) (w 0x2ad662f8aaf885a 0x174a563c667145a 0x8a412844038806 0x19dc14c80288453)) (q (w 0x5541e380350786 0x174e06f837302b6 0x1bd2070c0e11511 0x245c50386778032) (w 0x226c550889e8deb 0x8ac1c34acb912a 0x8ea115c32f064e 0x34cc0dd82710126))) (q (q (w 0x1bca56ec3b30a8a 0xaa405a86d108d2 0x142401380990566 0xace25d84ca816b) (w 0x6962a3896b0349 0x1222a3c6ff1051 0xecc0dd88570132 0xc3414f8e8f0a72)) (q (w 0x151c0e086b7037a 0xa7e481819e8093 0x24f2024c2b10091 0x229a024c049065e) (w 0x217c0448007016a 0x23241fd88b51492 0x14440a7885715ba 0x204c1d98c9512ee)))))) (q (q (q (q (q (w 0x7240de80491092 0x1262a381c1039a 0xcbc11586a50019 0x1d0444f40b58766) (w 0x67c2808893112a 0x153c1b083870116 0x8ae0de858b021a 0xf5420e867f0c19)) (q (w 0xac60468c790972 0x119c20780770061 0xc24046810d0562 0x13bc046819f071a) (w 0x30dc199822b07f6 0x162c0b7810d016a 0x51c0a1813d001a 0x73402488970a72))) (q (q (w 0xecc0de85470296 0x1dc27a8a4c80ef 0xecc0a1813d016a 0x73402488970a72) (w 0x151c0e088430a8e 0x3b2c5b885c48093 0xb4c56481eb0782 0x20d441085eb06f6)) (q (w 0x20dc41889791142 0x2e9435b830d184a 0x2461b85390f7e 0x1241d9886510b6) (w 0x216c3e085c480ef 0x179c11a8390811b 0x22a40418501004e 0x2e94012808d102a)))) (q (q (q (w 0x14e43df88650012 0x2444f83b3183a 0x140450a8026816b 0x20640128083115a) (w 0x2d429c800911c2 0x30dc45085390f7e 0x1dc41481c9112a 0x30740a3813d001a)) (q (w 0x1240de81330766 0x229c0d28b6e804f 0x292436c810d000e 0x232445a8c330106) (w 0x240e481cd1026 0xecc4328147174a 0xaca05ac049004e 0x2284046883512ea))) (q (q (w 0x20c33d8a37034a 0x73c00388031056 0x341b587930e7a 0x2d441b8831105a) (w 0xecc60e813d10ca 0x2435b81bd061a 0x9c0a38049174a 0xc2046c6ff02fa)) (q (w 0x29c403683fb081e 0x1eec41740318416 0x23437f80b59332 0x1dc05a4027804e) (w 0x67c18884ee80ef 0x240c0ba800d0116 0x14e40db8353070e 0x22e1d98c1d0e9e))))) (q (q (q (q (w 0x1dc0248027037a 0x1c729882c811b 0xfec4c285091056 0x73c401814f0702) (w 0x20dc417836b0e7a 0x6f44bb817d0012 0x2dbc2a28894816b 0x252c28688a7000e)) (q (w 0x1a2c006810d1382 0x53c04386d907f6 0x7240e688131192 0x25dc1b08387016a) (w 0x2341d98c1d0e9e 0x2e9400481bd00ee 0x1bfc024802710b2 0x206c012880e804f))) (q (q (w 0x11419540499022 0x236198813300ef 0x2d62a480251271 0x23a445e8c4f11cd) (w 0x42c39c8957016a 0x2340b081690fb2 0xcc401381bd1832 0x2d4495408d8266)) (q (w 0x17c25988930a92 0x236198808d0fa2 0x1dc006868100fd 0xcc409988f714d2) (w 0x212203fc08d0206 0x102461c8813038a 0x5840368023107a 0x1fc19881bd020e)))) (q (q (q (w 0x29a400640238266 0x1fc44b406d80ee 0x71c0a5841680ef 0x1b4092807680ff) (w 0x6f403b807f02c2 0x8e01181330662 0x20c01081a9032d 0x2ac45ed88ba8043)) (q (w 0xca40108363070e 0x22dc450801f0d22 0x2e945aa86810106 0x114059406d821a) (w 0x21c0fe8045801a 0x30cc194832b003e 0x1b6449802500da 0x14b42b18b550dd9))) (q (q (w 0x11ac1fd84ef0972 0x124036846108ce 0x72434281bd1402 0xba401380231052) (w 0x1a043668d928093 0x14cc3ab8329003e 0x204a024c049028e 0x20ba036c803039a)) (q (w 0x231a03bc1c9039e 0x218446282e30862 0x346ef8ccf05ce 0x21c41481cd119a) (w 0xe5c00f8681174a 0x1d5c19583290422 0x1b401381bd028e 0x1fe011804900ee))))))) (q (q (q (q (q (q (w 0x1c12f8ac110bd 0x1a0445381fd001a 0x236194801f05d2 0x252436c83d90ff1) (w 0x2d60038cab0b6a 0x2e9405a82e9114d 0x73445a808d022a 0x1dc036807f1052)) (q (w 0x20da024c0230092 0x12403281cd12be 0x13bc2b440658046 0x2fcc11e846108ce) (w 0x3404c810d0106 0xc9c09e81430552 0x434010407f875e 0x6f403f83871866))) (q (q (w 0x8c414402180ca 0x84041c40d00ff 0x244404480b28043 0x1a2400f896d141e) (w 0x32046c46b0126 0xca400f868103fa 0x1b9a046c08d016b 0x2c442d85bb181a)) (q (w 0x2e94043825f11a6 0x236c30b8329003e 0x2d40058ac10126 0x257c474808d11c2) (w 0x12403280210106 0x20a46128027037a 0x309403f40218046 0x19601288948093)))) (q (q (q (w 0x43469980870331 0x13dc0bc800d1812 0x2362998757028e 0x24c03a84ef1381) (w 0xe3434480b90182 0x34cc043846b05c6 0x724011880d0a66 0x8419781bd0092)) (q (w 0xe344e0407580fe 0x112058caab12da 0x2245ed83871382 0x289427780b11222) (w 0x672022c46b065a 0x1a2406081ad09de 0x7c1c3808705c6 0x112058c46b075e))) (q (q (w 0x11605889c11866 0x1a6404c8e650479 0x3062358387016b 0x26c6198e0105b9) (w 0x14142778911144a 0x3f40cd410d88d6 0x434022c04502ea 0x2c640d80b10182)) (q (w 0x3060a18a2507f5 0xe341c3801f0169 0xc840da40b588d6 0xb7400640fd8372) (w 0x7c0ba81770182 0xfec04d868901fa 0x1ab41dc88f90a26 0x14044508a010d22))))) (q (q (q (q (w 0x11426684f70a0a 0x2c45aa846b016a 0xccc024807f0392 0x9c03a81bd0042) (w 0x24c04640458106 0x5e42968d0f01fa 0x32e425c40758666 0x1d41fd849b08ce)) (q (w 0x227203ac33309de 0x133444c88a10152 0x1d429b8ba51146 0x1bb40248023037a) (w 0xccc5aa8045004e 0x72440682e90042 0x1914571402180fe 0x333426683b913b2))) (q (q (w 0x8e0de84490aca 0x1fc0e68021112d 0x9e37489708043 0x3612022c67b16fd) (w 0x1b8c63840498802 0x2ecc2ed8b8280eb 0x20e09a8d3a80ff 0x30ba036c07700d9)) (q (w 0x1b8c1a5407783be 0x2c609e8a68811b 0x20205aca9b0101 0x43c26540c19282) (w 0x4360ee877c81fb 0x202087c00917a5 0x1b8c504413d978a 0x5be0048b6e8287)))) (q (q (q (w 0x3fa0bacb850101 0xa6c3cc40ff83aa 0x65e30f877e82ef 0x89a0cdc1df1261) (w 0x75418f41a58d22 0x6de0ea8380836b 0x520dcc3db051d 0x15ac66c401581ca)) (q (w 0x7f61a0885a838b 0x177c42d42278d1e 0x8d616f885a8457 0x216a11ec2e110b5) (w 0x174442d41ff83fe 0xa3e2ea885a84bf 0x216a154c2e510b5 0xb6442d42b185b6))) (q (q (w 0x96612c885a8567 0x216a129c25310b5 0x1c442d407380e6 0x1be037885a80e3) (w 0x216a034c06910b5 0xcd442d4205840a 0xb6e197885a85b3 0x216a12dc25b10b5)) (q (w 0x8b442d425584aa 0x8ce119885a845b 0x216a104c20910b5 0x8bc42d425784ae) (w 0x80e101885a845f 0x216a132c26510b5 0x8fc11c426184c2 0x8ee11f823a8473)))))) (q (q (q (q (q (w 0xd2216ec23f0bc9 0x8fc1a142df847e 0xf146d883c2847f 0xb8e178896485c3) (w 0xb961bf893f1bc1 0x8e2173c3751211 0x12d41374309855e 0x3812137c1fd0456)) (q (w 0x39c4f4857f0b6e 0x724581867c863f 0x137c336872e8643 0x1ffc52f432f8602) (w 0x293c1358cca8667 0x1fdc069870313fe 0xf9c3ff8b790fd2 0xa84563433586ea))) (q (q (w 0xd0618c831d05e2 0x1564211803b0dc9 0x2f3c4ec8a7a8077 0x2f7c4ff8cca8687) (w 0x2d141a04349838a 0xd06348839f18be 0x38c0ab80130609 0x284414782608697)) (q (w 0x1c46e8436b8552 0xdc6d3438185b2 0xb646d043d59756 0xf9e37e84a487b7) (w 0x21411a806f0171 0xdcc3bc85d2810b 0x1c0a200c1c101be 0x33f2206cd3f1a3a)))) (q (q (q (w 0x10762ac85570a3a 0xac611e82b104e5 0x49c3a1800303f5 0xd941b887050e02) (w 0x88418183050f2e 0xbac18b85a50632 0x4d42a2863c8443 0x136463f431983a6)) (q (w 0x126e36d8a9e88cf 0x2292221c4ab0885 0x165c52a44b98a66 0x132e334811f187a) (w 0x32e06582fd02d1 0x28442d981150655 0x137e035800c85fb 0xc0c27ac01903f5))) (q (q (w 0x1d6c1b682ed1bda 0x10f462444f78e8a 0xdc471045118946 0x34c17783048a5b) (w 0xe401f81568a6f 0xfe2e382e68073 0xfb2173ca1107b5 0x4ec19c84a3153a)) (q (w 0x8ea1f6c43d0012 0x18641aa42b5856a 0x17ac3c4859d03d6 0xe742df821b0ad6) (w 0x3b2c1aa41eb8732 0x4ec288454f8bd6 0x15a61cb816e8a23 0x89e11586df044d))))) (q (q (q (q (w 0x8ae3fe80cf06ad 0xc2a065c1090195 0x11a083c107040a 0x28441c040438086) (w 0xca4157823a808f 0x3ea084c1411b52 0x5940b4814180d6 0xabe11e8a648477)) (q (w 0xe061cf89f705ed 0x996508828f04c9 0x254a2c5c5c713a5 0x291a2cbc01d0036) (w 0x109c24945b386da 0x97c2d84493892a 0xda40e844959422 0x188c57141d186f6))) (q (q (w 0x7b412845b78742 0x394468c45bb80ba 0x2a8c361892917aa 0x5fa2dfc6910ad6) (w 0x27220bfc28f045a 0x245c74545c58436 0x24a41ec8d45022a 0x335c1cb88991136)) (q (w 0x17461d88d050c2a 0x2dda297c52f15f1 0x2bec39945d399e2 0x1d6256886d00ea) (w 0x175642987e301d9 0x322a19bc45f066d 0x10fc098c5310262 0x14c42538c590daa)))) (q (q (q (w 0x197c30185e28bb7 0x35122efc45f0c6a 0x1a7418e83d9022a 0x1d822f1c5310436) (w 0x13ce2538aad09e6 0x322f2c5450fb5 0x179e035807180e2 0x180e43f82d91785)) (q (w 0x180c02282d914f9 0x18f2301c6850de6 0x1282306c5450766 0x197e25e86458a8a) (w 0x180c43f81470d0a 0x180e34286f31bf2 0xb6c11781490655 0x131c6eb88928293))) (q (q (w 0x220400388828cfb 0x21fc3018b9a8d1f 0x1a6600388928c07 0xf0a301c6030cf9) (w 0x14b44e58a071046 0x21340568319072e 0x1784130452d91b2 0x15bc0f3807304c3)) (q (w 0x8444a982bd101a 0x16941e286a30442 0x210c18c83971396 0x1a142968beb113a) (w 0x277424682eb0296 0x8d42b782608a5b 0x20345f5822100e6 0x8444a981e71136)))))))) (q (q (q (q (q (q (q (w 0xe5c3e489cb0b4a 0x14b40de81cf0c7a 0x52c34281350a8a 0x180c449848d05d6) (w 0x9861cb85a48443 0x14b63de84d912b9 0x225a2f0c14b1142 0x582110c67d0442)) (q (w 0x1cc0ec837b082e 0x15642aa86830076 0x102233ec2030296 0x1fcc421840983fe) (w 0x19f40de81c710ea 0x228426c8995026a 0x1c44a8b550de6 0x80c26386b70d0a))) (q (q (w 0x88644b82211126 0x296c63183710f5d 0x2fac48281cd14e6 0x19f6175889b1052) (w 0x225c30182211126 0x3941e88df48d3b 0x1e3c5618a7b0a9e 0x130c66581ab0846)) (q (w 0x2d5445084d9178a 0x20a40e68b07015a 0x1a7435b8007113a 0x224c26386030442) (w 0x325c5854221912e 0x1ad426683db0aaa 0xca41cb83c306c6 0xb6409d8ad90c0e)))) (q (q (q (w 0x225443f85410db6 0xec2aa454f800e 0x2284301c37509b2 0x8845cb854f0d3b) (w 0x1b6c5cd887e8a9f 0xb6403987d68d4b 0x1a9425b80451022 0x12de0e781bd0d0a)) (q (w 0x2e741fb807707cd 0x8f435b8853103a 0xf9e16c813b15b2 0x7ee0fd87470fc9) (w 0x18fc3508cb71936 0xdd423387bd09b2 0x4ec56c827507ce 0x21fc6eb82d90c86))) (q (q (w 0x73c0e384b7172e 0x884003854f037a 0x2f8c4b088a087cf 0x12de1d88ba50b6a) (w 0xe4c24e43e787ce 0x210c4e283fb12e6 0x225441f86db0a82 0x19722a7cb55000e)) (q (w 0x58232ec2a900e6 0x74c3ab86a589be 0x225442184171242 0xec1b1837b020e) (w 0x80c45084d90aaa 0x52c110854f0d3a 0x19722a7c00707ce 0x210c4068541138a))))) (q (q (q (q (w 0x6f40038221112a 0x19762a781c7039e 0x197400385e107cd 0x20340398dca87cf) (w 0x2254101814b082e 0x6f40e781c707ce 0xf9e25b80070a9e 0xfec43f849b1085)) (q (w 0x16462a085910a9f 0x126c1d981111759 0x1b6c2c8804510e6 0x12f411089dd0cfa) (w 0x16465aa83e70d0a 0x1eba2f0c1470c89 0x84413464594ba 0xd244c5465d839a))) (q (q (w 0x37d46ee80d501ca 0x226c4148a7b1586 0x6ac2ac85550846 0x136400386431af2) (w 0x164435b88a1172a 0x1b4a06ac3e70442 0x2f8c45042218a26 0x35625b80d487cf)) (q (w 0x224a25bc4c11d29 0x37cc1b740d581aa 0xf0c1cc82430316 0xdbe4ce83750506) (w 0x223a06ac0d5112d 0x2622260c531139e 0x164636e8ca1120e 0x1642260c4ad0982)))) (q (q (q (w 0xb645534591895a 0x1ff40678c888d3b 0x1592366c5e7095a 0x328468285070872) (w 0x214a21cc5310dba 0x12a2b2c8390802 0x341421f85491272 0x9444a88a11942)) (q (w 0x20340f184388097 0x20a45db8e6f1086 0x335c1cb889d0096 0x12e01288951142) (w 0x179c34e86cd10fd 0x152449c842503c2 0x25544218025112a 0xf742cd469d86ea))) (q (q (w 0x2bbc335819110ce 0xc0c18384e30502 0x29cc5108e050bfe 0x18fc34e882901ce) (w 0xdd4755889d0156 0x219a055c89b098e 0x12a020c0410be2 0x2282025c0d50156)) (q (w 0x1c40b540ab8b22 0x12b408181e11976 0x22404b40718406 0x25e6ae8daf016e) (w 0x9ca0c8c5310c79 0x36bc05b8087012a 0xfe43b985290ab6 0x6a204ac069012e)))))) (q (q (q (q (q (w 0x51400681b500de 0x36204bc7570a62 0x199c3318beb17da 0x5140c840d981d6) (w 0x6a648181d701d7 0x75c0d480970321 0x13bc23080848353 0xa7e043829f001a)) (q (w 0xeb414f82350129 0x75c3ab81a90f92 0x53410e831c812b 0xa7e60c8894843b) (w 0x2540d4838d0f91 0x203445080e11086 0xa7c4148d2f16aa 0x9444a889d0096))) (q (q (w 0x1c457441a981aa 0x1c629884250156 0x282c44c8af30615 0x2e944508aeb1206) (w 0x21fc5aa814905b6 0x226c1b18025112a 0x203402b8d3e8157 0x45404b815902aa)) (q (w 0x90c07581911206 0x9444a83970772 0x254406405783ae 0x2bac1bc80571cde) (w 0x20a40558b551142 0x22540d4836300e2 0x354012804b113a 0x19e42e8404b9126)))) (q (q (q (w 0x225406a86b71142 0x1ad202bc0d5004a 0x1b8c2a086071a2e 0x9cc1af8c7280e3) (w 0x9c038863707f6 0x9e66b8d050a82 0xd741fd40719142 0x12b4436833703c2)) (q (w 0x251a04ac5310dc6 0xc54181409783f6 0xbac4828829012a 0x17fc18f898a812b) (w 0x20a40738e050c7e 0x21fc0a189cf04ea 0x12c3218531012a 0x15c1ba869f01aa))) (q (q (w 0x15e06a8025112a 0x3ae204acb55111d 0x2b94544405780ae 0x3ae34f80ab9082) (w 0x1b8c25683370261 0x1a7c06a85310096 0x1ec41fd41a980ae 0x248c14fc3f103f7)) (q (w 0x210a19bc5310dc6 0x20a419b8aeb01c2 0x15c34f80d50096 0x35401288950352) (w 0x80c20483608097 0x12e025889280af 0x3563de8961110d 0x28a0d4c2d50c65))))) (q (q (q (q (w 0x121426b801d0eaa 0x13ec2e9438d8906 0x126c3c383fb0a76 0x5521d6c6db0a82) (w 0x150468b43dd92fe 0x10263798b9a87f3 0x10962d98c050bfd 0x2c8434a80971bd9)) (q (w 0xb5c5e3842501c6 0xf0c14c84f70ed2 0xdd40e682831b32 0x1e7c3fa8a5088c3) (w 0x2f7c5cc87971b9a 0x19e445b44838ad6 0xdd404088a109ef 0x228461b868e89f7))) (q (q (w 0xc4c0a783fa8a53 0x1534661414f83b2 0x17d463f43138506 0xc0c6098b208a77) (w 0xc4c3a5455b8b66 0x267400c82eb0e42 0xdec07043138ada 0xabe0ff82ae81c3)) (q (w 0x34922c8c1cf1515 0x36454445d18796 0x366273899f06f6 0x377429284470ca1) (w 0x2540c180aa888f 0x1ce429e8ac4812b 0x28bc49b40ab8d0a 0x23bc347452589b2)))) (q (q (q (w 0x231455088b48ba7 0x179c6d9800c8c67 0x1acc041825d07d2 0x1bcc0e98545026a) (w 0x225c3c286378d0a 0xa4c209846c8d3b 0xa4e04380b90876 0x155c73483990481)) (q (w 0x73c16a86a30352 0xa4c341889d101a 0xe2c394827304ea 0x210c2a2813503a6) (w 0x16344ee8545142a 0x1a7412a825b112e 0x9062da86850de6 0x9564f285a30105))) (q (q (w 0x18dc42142418482 0x96412a89dd1052 0x21fc44b88290482 0x95633c88a08483) (w 0x57c4b3425992c2 0x182c047869d033e 0xe2c4e2898507f6 0x4d40e9872904e6)) (q (w 0x33042a28a151052 0x277429688431142 0x90443f804b091a 0x12820afc8970096) (w 0x39c6208241822a 0x52c25e854504b7 0x57e0af88970d0a 0x12c12f89610ca9))))))) (q (q (q (q (q (q (w 0x34e46eb429382be 0x57e0af88970526 0x34a2149c2e71051 0x10ee02584139422) (w 0xb64414446d82be 0x16c41c8804f0656 0x24ea027ca1104be 0x34e4003882d05b2)) (q (w 0x8c2027ca11009e 0x11b402788971446 0x2b3a027c04b02be 0x15244148939026a) (w 0x81a0afc04f004a 0x1b742d083f103ae 0x20fc1b188a11086 0x14c443f890513be))) (q (q (w 0x2254027804b02be 0x225421d804f004a 0x1d7a027c04f004a 0x1b6c4f2415f87ba) (w 0x12c31788a1040f 0xf7629688968723 0xe441ee829310fd 0xa4e246804b009e)) (q (w 0x81c4658b9d04b5 0x12f4165862f0d6e 0x13c34282930296 0xac413242078096) (w 0xc9c09683ab0bce 0x20a450882d90656 0x19540258a2310fe 0x19541ba88971326)))) (q (q (q (w 0x4b6103804f0c86 0x81e3718531175d 0x12c027812d00ca 0x5ac09585e6809f) (w 0x4b60278eb88257 0x2dd212dca110b59 0x2c1c26d8c07136e 0x90c05283c48527)) (q (w 0x11341fa87a3166a 0x8d405c40a5839a 0x29205cc1d5010e 0x77c6e540a588a6) (w 0x40c10a881500e6 0x17ac1c242158406 0x164434f82151132 0x282c1a1421589b2))) (q (q (w 0x130c5e28d790896 0x123410a8829039a 0x13c5d2889d09b2 0xea10ac897025a) (w 0x5742aa830b06c6 0xabc03984a11872 0x5fc02b827303fe 0x80c09a854514da)) (q (w 0x15e31784d9051e 0x196c15e85691bb1 0x108c53d8ddd0bd2 0x15546bc84490a26) (w 0x18bc35b81cd0986 0x20a20aec4d9051e 0x2d54246815d00ae 0x12c10a804f1d72))))) (q (q (q (q (w 0x57632a8057912e 0xb6c50883b3064d 0x350c3878120842b 0x13c10a887e8243) (w 0x15ec53742158096 0x18c450e88990242 0x225426c80070c4e 0x15c0278215174a)) (q (w 0x3b8202bc89702ba 0xfa41198069028a 0x57650a83608243 0x38442142158d02) (w 0x25ec41486810467 0x5241738327001a 0x21fc16d8a111b52 0x8d6096804b009e))) (q (q (w 0x2c0c0e480ad088d 0x572157cecb05aa 0x3574090800d010a 0xfc43ab82af101a) (w 0x282c070884303ae 0x14c460c889d1052 0x4b411a8ba51a72 0x225402b804f0096)) (q (w 0x2aa042c057004a 0x9415381bd033a 0x1b8c23286570bd2 0x336c148835f06b6) (w 0xa2432b82b10832 0x2f5c1fd846513de 0x81c5aa88a1174a 0x18bc14786110dc6)))) (q (q (q (w 0x15c027804b010a 0x1bd419d871a809f 0x224a02bc01901e6 0x17ac27a404f809e) (w 0x1d947658ded0b66 0x116414182c50e9a 0x2161ba81cd1b32 0x7d4055c17100ad)) (q (w 0xcf44ce856d0626 0x19941118e2c81e7 0x353455889b51c32 0x266c0c583750bd6) (w 0xacc15d412185d6 0x18ec11683b50132 0x210c0e985e4825b 0x57644b89dd10fe))) (q (q (w 0x57425e85e110fd 0x2b2c45d415d8d0a 0x5760ae8685017e 0xb745cd80d5111d) (w 0x2c8206ac6850de6 0xe0c6b588b91ca2 0x2a6445d418b8b92 0x198c34a818b11b2)) (q (w 0xdd435086ad03d2 0x1adc06a88a109b2 0x18ca06ac15d009e 0x35444288c71736) (w 0x356342815d0de6 0x45431e85730cf9 0x20fc6d18d67072e 0x1d7a0aec5451136)))))) (q (q (q (q (q (w 0x2e445898edf015a 0x39c53981cd18c6 0x13c0ae80d48317 0x45402a8e4e82bb) (w 0x37c46b3894303a6 0x62c0ae824510e6 0x1a14186823f05a6 0x57602780d5107e)) (q (w 0x75441a885d1371 0xe5c08a863d03a6 0x213c6d18d670a8a 0x13c0ae88d91176) (w 0x2fe05f80d5107e 0x2c4c31e81d3105d 0x7a40f6875f0a8a 0xbfc1cb8399022a))) (q (q (w 0x21245f58da31ace 0x2fc46288c71492 0x13c06a883f05d6 0x5765768da2817f) (w 0x57446e8aed1ad5 0x2fc37980d50a8a 0x1020cec04f0d0a 0x3aac2338beb1716)) (q (w 0x22e426c83750b9a 0x17241c1819d1142 0x2fc02780d505d6 0x238c1ba89928083) (w 0x10605f80d50082 0x4544a1827f014d 0x232c6b382d30ada 0x2fc02088c5118e)))) (q (q (q (w 0x1a1406a830d047e 0xc644204041809e 0x1832053c88f12aa 0x36c68e40bf828e) (w 0x12b436e816c81ab 0x676260804082db 0x273c6b58397014d 0x674020816d0a62)) (q (w 0x14c46af40a7809e 0x15940eb80be82db 0x29c020887f02da 0x156c05f84d482db) (w 0x2fc46b58b27037a 0x17040b686b706ea 0x642053c0a7009e 0xe5c08a84a10aba))) (q (q (w 0x29c6d18d6702ba 0x29e02780410a62 0x5b629889cf1115 0x12b40b682411acd) (w 0x614599416d8a62 0x18942ce41918a62 0x11ec3358dcf084a 0x3aac18184e3063e)) (q (w 0xdd451085ff0c7e 0x20d42e08edf0322 0xdd40c2419190ba 0x644445815d120a) (w 0x13c053816d106a 0x29e44d80410a62 0x13c59381bd0fb5 0xdd429c80251176))))) (q (q (q (q (w 0x29c0208c371142 0xdd42ad8d6a82db 0x39c76f8c371142 0x1adc2e9816d105a) (w 0x9445d8a350b82 0x5b602780a70082 0x7a4653856d04a9 0xbfc45b80350026)) (q (w 0x86c6b38b311286 0x22ec169816d05d6 0x10401280a7146a 0x1a341964041809e) (w 0x4ec02080a78766 0x77c5ec416d90fe 0x5b62a2816c830b 0x1a7c6b586f315d9))) (q (q (w 0x33c67d88988323 0xfec047819f0cf2 0xf94041408f930a 0xe2c3948273011e) (w 0x210c50a89c503a6 0x13c0b6883f0082 0x1a140c888a1026a 0x29fa041c545009e)) (q (w 0x29a047c36d0d2a 0x1042a2887f028e 0x1a1416f8bc2814f 0x13c0c5882882db) (w 0x227444b80a70106 0x62e29889ce8107 0xb4c707897d0c99 0x335c68b8615072e)))) (q (q (q (w 0x10436e85a11a0a 0x228402785c90106 0x1c0c39f8a548083 0x36c1cc824318d6) (w 0xdd42b68d6b0c7e 0xbac02085cd05a6 0x227402785c9014e 0x13c1c188948083)) (q (w 0x2afa053c0410107 0x20446385b512c2 0x29c45d8025000e 0x3ae4020c04f0082) (w 0x2d9c1cb8ad2814f 0x23920c8c21b063a 0x5440a9831b05e6 0x86c4a1805d00b2))) (q (q (w 0x5465ce816e80bb 0xf142aa83970441 0x24da0cec4d905a6 0x10444b7419f9b22) (w 0x6b42fe850f0062 0x21c0da81b70632 0x210440581030eae 0x4c19f84468063)) (q (w 0x171417f89430c36 0x21e2e48e2305a6 0x1fcc43a80311136 0x6f40e381cf026a) (w 0x2bb426c8b8b0ee6 0x1a14379819d0042 0x13c02080a70d3e 0x209c04388328063))))))))) (q (q (q (q (q (q (q (q (w 0x13645c58aed0062 0x1bcc0ce8021039a 0x13c053869f0d0a 0x672018c5450082) (w 0x1a7c02786850de6 0x1924485419d814e 0x172426c890f0912 0x886010887e83eb)) (q (w 0x93c18e80351b21 0x29ec10984c5048e 0x154c216862d0be2 0xb4c26c8c7d1c1a) (w 0x24dc23981f48447 0x1d246c841f58896 0x88c0fa838f0d92 0x71c5c58aed1c46))) (q (q (w 0x172424686b705a6 0x1bcc11081f589b2 0x13c02086850296 0xc42c680a70d3e) (w 0x1040ce865d033a 0x73437981f48447 0x29c2c6869f0d0a 0xc40ce8223009e)) (q (w 0x845de40318082 0xc62a28030814f 0x21e7078369010d 0xb4c04381eb00b9) (w 0xc6018889680bb 0x90c22386a70819 0x2c9c1e2837906d2 0x2e4407a82d3015a)))) (q (q (q (w 0x12b448d40878b92 0x21fa056c0310a62 0x51c04540bf817e 0x10401880bf10fe) (w 0x60c075888e8117 0x2b4020808b16aa 0x845758b26817f 0x2d5402780bf01d7)) (q (w 0x20a2045c08b0082 0x1cd402e40bf815a 0x2284043889b0436 0x172404585310082) (w 0x2fc0188439009e 0x335c1cb85e280bb 0x208406c88a10dba 0x226a05fc5c91066))) (q (q (w 0x1b7466b83970bc6 0x8cc45040d98b92 0x2b405f80d901eb 0x17402780310116) (w 0x2fe1f48d4480bb 0x2fa06cc2150019 0x1d5c29880d9028a 0xd1c02e80310082)) (q (w 0x13c045830d015a 0x2d5407a405d8d0a 0x104056805d1052 0x335c100883880bb) (w 0xb4c59383c5072e 0x1234094408b837a 0xf437c87251646 0x33fc0ac815b017a))))) (q (q (q (q (w 0x2e440f18dfb15aa 0x3ac572403d837a 0x21c45040bf964e 0x22c5aa803d017e) (w 0x2b402e81bd0082 0xc602780310b92 0xf62e082410321 0x227202ec1350af1)) (q (w 0x20e04180318062 0x21e17984750cdd 0x22ec0038ba5157d 0x13c02080310106) (w 0x5e40da40319126 0x24d40b140418a7e 0x2c9a041c24f00aa 0x22e5f883790042))) (q (q (w 0x12146bf84d707a1 0x36c23a80d505de 0x14d445040ad8006 0x2af467a88a0817f) (w 0x228206cc04f0062 0x4441fd40eb968e 0x126c09981d30622 0x228441688470db6)) (q (w 0xf1a07ac0eb1106 0x4461b98897038e 0x13ea0a2c6db1735 0x2c8414e858b01d6) (w 0x39c0e68d9914ba 0x225c08880f514e6 0x2041cb80310d6e 0x262a075ceb9009e)))) (q (q (q (w 0x1a843de846703d2 0x298c0778a2f0902 0xc4321837509b2 0x3be44b80eb009e) (w 0x4460278ba50fdd 0x3ad20bcc3790e61 0x2c84330829d0e9a 0x15bc1bc8d790846)) (q (w 0x7345c88b69178a 0x13645c585ab1b32 0x3774009898c8307 0x29ec125824f1682) (w 0x15545908423053a 0x842ac81ab1af2 0x190c35b8b8b10fe 0x123426c804f0062))) (q (q (w 0x3bc08880eb01de 0x60c37f882c8323 0xc432186b7000e 0x20c20c1c04f10fe) (w 0x299a0cecba50dfe 0x1ffc31386311af2 0x171c0ce88b11722 0x64443f80210306)) (q (w 0x225c077804f01d6 0x3be09d891c81d7 0xcec4a8878b0159 0x86c01a824b03d2) (w 0x60e78189431ace 0x5420c8cb4711b9 0x1adc0c1819119ea 0x3ac1cb8031009e)))))) (q (q (q (q (q (w 0x36c6354151891a 0x3c0c67d89d30582 0x3b7c0af40db85d6 0x13c0a880e7039a) (w 0x3ae4075839d0732 0x30120a8c39701b2 0x32dc2e6815f880e 0xdd417587bd08ce)) (q (w 0x7ae19d8d34833b 0x4c0f583791989 0x7d64a1821b0496 0x136465b8c9b0d61) (w 0x15544e685588403 0x1f8410083b91af2 0xe741cc833b0eca 0x32040a7421589b2))) (q (q (w 0x205c42681350fda 0x15140b742239066 0xa0412880550446 0x2a3c35881bd038e) (w 0x7d410a83790356 0x67434f84d9072e 0x3ac1cc839d02a2 0x7d602780310c86)) (q (w 0x2b6c67b8dff19dd 0x86c03c8b8d0ad6 0x94400282fa845b 0xe3c0e3857f01e2) (w 0x34841e38cb70d62 0x1638d870b09b2 0x15d43ac808701e1 0xd0c5a08693098a)))) (q (q (q (w 0x15542ac842312b6 0x1c6c002837b0772 0x13641ce83990676 0x7d40bc8005963a) (w 0x5440ce84d9091a 0x190c0758399073a 0x852043c04f0062 0x2bc6cc856f06f2)) (q (w 0x5440ce848d010e 0x190c0758399073a 0x5ba043c04f0062 0x170435b889b132a) (w 0xe5c0a8869f010e 0x7a43d74087809e 0xe641758d670306 0x86c1258013073a))) (q (q (w 0x7aa0a8c9430b82 0xe741cc875b16c6 0x5e467b84f682f3 0x86c125801302a2) (w 0x2fc45085c11286 0xc432186b70102 0x21c075804f072e 0x15bc057800482a3)) (q (w 0xe641ce819d042a 0x8444974005800e 0x211c3f6824b06c2 0x1ac40e388110502) (w 0x9d41bc81ab151e 0x21c1cb8007000a 0xe740a8819d09b2 0xc432180eb0732))))) (q (q (q (q (w 0x1ee445b4005809e 0xc6c24982111172 0x1e5439180f1017a 0x6c20389bf07a2) (w 0x1ac40e386670cca 0x36642928cb71d56 0x8541bc81ab1a9e 0x67400285c10b8e)) (q (w 0xe74043815109b2 0x13c01886430732 0xe3c244400581d6 0x262c24440878eb2) (w 0x32da075c4d9121e 0x231200dc5250036 0x1b5c0b78615162a 0x138c60241518cc6))) (q (q (w 0x225a0bcc6ad0d56 0x14c43694005800a 0x22540c1c0310dc6 0x160028025072e) (w 0xc402782071579 0x71c07a41ab912a 0xc444b83c51bb2 0x320404988f083d7)) (q (w 0x1fb419181bb029e 0x29c32e880b026a 0x84420888518ba 0x6f40f5837506f6) (w 0x13c35b83c50782 0x24e00380050062 0x33d45aa8da30321 0x13c00280311142)))) (q (q (q (w 0xd439a819e83eb 0x136404389430436 0x88c3ab88f2833f 0x5bc5738833102e) (w 0x136404382ad033e 0x6f40188dd918ba 0xdec1ba869f078a 0x1402783c103ea)) (q (w 0x24e2a288970126 0x272c04780d518d5 0x2ccc443419f89b2 0x226c1e68b0e83eb) (w 0x133406a81f513a6 0x19e43038baf0d6a 0xd941b180310db6 0x856002804f0782))) (q (q (w 0x2d52111c3b3111d 0x15143e48223042a 0x104434442158126 0x6dc0d6c50f035a) (w 0x40c02081b504e2 0x1974053880b0f92 0x84420888518ba 0xf040de837506f6)) (q (w 0xc402786b7078a 0x24c00282150d3e 0x18542e2889a814f 0x1b6c0278b73175e) (w 0x6b210ac5450062 0x14418441ad8082 0x6b40db42338f72 0x2bac20b880d036a))))))) (q (q (q (q (q (q (w 0x6f401887c9076a 0x22841ba81c718ba 0xf141e08dd9042a 0x24c2a28005009e) (w 0x7aa049c897014e 0x220c1d9802106ea 0x36a053c3c50782 0x19e445b8b5506ca)) (q (w 0x1c002804f0782 0x22434588f281b7 0xed40db41ad9902 0x4540d6850f029e) (w 0x1fb408182ad0082 0x228426c8375010e 0x204442380a701b6 0x6f40e38363105a))) (q (q (w 0xf141e08dd918ba 0xc40278093116a 0x1272020c007000a 0x29a043c0310db6) (w 0xde4450808701b6 0x9d400380050782 0x9c11140418082 0xc40c183c106c6)) (q (w 0xf12013c041000a 0x9c44a40878042 0x351c14f4027800e 0xf040de802115ca) (w 0x1a7c01886e3078a 0x10401381130a62 0x21c5464093800a 0x1401381130126)))) (q (q (q (w 0x1c2013c0410a92 0x81c44d407186c6 0x9c01886e30bc6 0x375c002804f0082) (w 0x16d44b087ee804f 0x9c06c88970222 0x9543f74041809e 0xecc0204087809e)) (q (w 0x2af4027404190fe 0x63c6968c048127 0xa54333866d014f 0x1441088239062e) (w 0x14618686430f72 0x14206cc7ef009d 0x228468884d906f2 0x3643dc86790422))) (q (q (w 0x1401883c10126 0x13c01388970b8e 0x940d540058082 0x32da002c005004e) (w 0xdd4047846702be 0x221433c888f004f 0x2282020c56f0c86 0xafc1638041028a)) (q (w 0x106018804f000a 0x15bc3218027112d 0xc402082c7057e 0x1172013c04f000a) (w 0x1f8410083bd1af2 0x2e2c3b187010f6a 0x51c32f404189b2 0x9e0138ba480a3))))) (q (q (q (q (w 0x212a049c36d15bd 0x160a06cc8d5075a 0x1f7433582ed0796 0x64206dc1ef1356) (w 0x2b438180f51a12 0x1e5c0f783cd13ba 0x190c06d8dcd0f2a 0x1402782bf0062)) (q (w 0x21fc06c83b3000e 0x225c75c803113ba 0x88422e40d9804e 0x1ef447f8a4f0f6a) (w 0xb4426c80411716 0xc1a07ac2c7057e 0xac0f78a6108fe 0x142015c8c306ea))) (q (q (w 0xac1d9868501de 0x13c06c80f5110a 0x9c00280310c86 0x36c1de8482804f) (w 0x19e403d8b55057e 0x190c00286b71142 0xae02780070062 0x15bc3de85ab0a8d)) (q (w 0xafc163802b0082 0x1a3c45c88b505a2 0x190c0278007004e 0x13c55e80050062) (w 0xae33c88dc804f 0x33ea028c54502b9 0x144467819104c2 0x36602780070062)))) (q (q (q (w 0x1b6c46e8b3111a9 0x366027803101b2 0x33b2088c2551d72 0x18ac6ff87eb125a) (w 0x2cc403c856b015e 0x86c33c88b7171a 0x225c08888b91142 0x190c35b82bf058e)) (q (w 0x13c01380050062 0xa640ce4079800e 0x2744781808f033e 0x8b444d408f89b2) (w 0xb4415f804111fe 0x190c00284d913a2 0x44635b804f0062 0x199c33682f1014d))) (q (q (w 0x5e42a28150814f 0x1a7c1cb8399076e 0x1c7c0534145858e 0x249418b842905e2) (w 0x251410d81450b8a 0x23fc11640a7858e 0x231445a8945014e 0x1adc00380790222)) (q (w 0x9c00280310c86 0xafc0204027809e 0x10626c89d105a2 0x171c5c388970056) (w 0x190c02780270b82 0x153a013c0050062 0x18bc36d85410d9e 0x9c4ee88a10062)))))) (q (q (q (q (q (w 0x225c00388951d72 0x18141de8b648057 0xe5c28983fb10ee 0x33d45aa8b730d9e) (w 0x18bc15e86db0a82 0x33ec1db85a480f3 0x1e445040a78d0e 0xac01380050062)) (q (w 0x29c5aa4079809e 0x2fc450823300f6 0x1634002803100f2 0xac1868007004e) (w 0x13a013c897009e 0x14018864301ea 0x2f4156402b804e 0xef4292801b01e2))) (q (q (w 0x16ac22e83bb038e 0x15bc47f871d0f6a 0x1045c5875f0ec6 0x274400382d1057e) (w 0xac00dc08f09b2 0x140188643009e 0x21c013c897004e 0x171c01886430082)) (q (w 0x225c0278005004e 0x1d46228564804f 0xae2988679103a 0x13341fc84ef0ba9) (w 0xaf434285df0056 0x1402782d10dc6 0x7d401380310286 0x9c75685310dc6)))) (q (q (q (w 0xc41038eb90062 0x9c0128895004e 0x190c03880da8057 0x13c0188eb9057e) (w 0xae013802b000a 0x1063178d051141 0xae013802b0a51 0x1c646e8679119d)) (q (w 0x2d52015c0870055 0x2284015867901b2 0xae01880270082 0x17042e3820700e1) (w 0x13c01380310056 0xae0138025112a 0x9c01883371085 0x1c601589550083))) (q (q (w 0x26c42f9850503f5 0x1b8c40581e5012a 0x20a203ac5310d3e 0x106015804101c2) (w 0x13c16880750316 0xc400280270056 0xf440b402b80e2 0x13c01881e5095a)) (q (w 0x1416880410a62 0x81c02780270056 0x9c03280270062 0xdd401640059126) (w 0xcd2013c39d0732 0x7bc197402b857e 0x3664141802a805b 0x1bd44ce402b839a))))) (q (q (q (q (w 0x1066288004807b 0xbac5f586451881 0x19ec002404f839a 0x1c634286f300cb) (w 0x2bb201ec03d0ad9 0x21d203ac6b7132a 0x4540ea84a507ee 0xb8457582bd101a)) (q (w 0x1d45438dd90d46 0x20a40e6899500ca 0x1c435b889d10fe 0x1442038c8970082) (w 0x102203ac4a905b2 0x1c403cc68500ca 0x1bc608819880e3 0x3204284808900d2))) (q (q (w 0x10441440698552 0x35ec270803a80df 0xd94027403b86f6 0x13e0e68a5b0ffa) (w 0x296c069836f1135 0x734450887f0ada 0xe5c31a86d680f7 0x534034891707f6)) (q (w 0x28dc1b781bd00da 0x212406780d301c6 0x221446588070ada 0x1433d807b118a) (w 0x1a6037814b00e2 0x12036c0651141 0x1a6034807b85d2 0x223c403892710a5)))) (q (q (q (w 0x13346a88840810f 0xdd4106810d0c02 0x23c5138916811f 0x342c0438ab9022a) (w 0x4c462c8435087e 0x140378071094e 0xba40388005142e 0x71c01d406f800a)) (q (w 0x9d40b880570077 0xdd43fe8a1515ea 0x20e44178827133a 0x1bcc2c6800508fa) (w 0x15a471340578d0a 0x1bc02b88a100e3 0x245a043c0650082 0x15b42b48c5b029a))) (q (q (w 0x15c04388851196 0x15e032806f0082 0x20c2032c67f0009 0x20d41ba80650456) (w 0x15c253867b1072 0x106020887f000a 0x214c4d68a3701f9 0x21a42374065800a)) (q (w 0x14042458561081e 0x1402b84a7093e 0x19fc425408780de 0x23e002884f0456) (w 0x33c04781d7010d 0x201c032856d06ea 0x129c24f867b0082 0x21fc002805700de)))))))) (q (q (q (q (q (q (w 0x10433f8d388083 0x285c03c8041800a 0x1417480050082 0xec055856c8083) (w 0x163423e8071133a 0x21fc33d88a104ea 0x5fc3178a6d04e6 0x225c00280690082)) (q (w 0x235202bc00505d2 0x237438b856b0cfe 0x364c1ec83b30cf6 0x1c5c44d4065800a) (w 0x386400c80970aee 0x2c846f685b30d2a 0xf1c1e182990506 0xecc18686b706ea))) (q (q (w 0xf640208643037a 0xecc6c984410376 0x104c02b8065028e 0x1184414406580ae) (w 0x1adc450889711be 0x21f4020867b0c86 0x19402b830d000a 0x1a4317825a80d3)) (q (w 0x15c02080650b6a 0x176a02bc00505d2 0x2ae427982070346 0x1402080570dc6) (w 0x9e01382b88083 0xfe33f803f1131 0x10400288290952 0x9c43f405780da)))) (q (q (q (w 0x15e03680570082 0x5b2032c67f0fdd 0x104002805710fa 0x3202020c54500f6) (w 0x19ec465405783be 0x1f4459406986ea 0xf140bb8dcc80db 0x1be52e8e390786)) (q (w 0x227402082b71145 0x13644e288a080e3 0x2c1c1fd80710aaa 0x1e8c1344071913a) (w 0x2c1c038841f00f3 0x1044518b43113a 0x210c15b8a4a80e3 0x228c44e8b0700e2))) (q (q (w 0xada038c0411126 0x104451889d07fa 0x155c225807880f7 0x228c44e8b4300f6) (w 0x1c41fe80411126 0xb6409d816080e3 0x38e458883c480f3 0x2da03dc7a31706)) (q (w 0x1f60ea8c810b2a 0x1bc11e82651135 0x1e456b80cf06a6 0x4d40e9851305b2) (w 0x1e5a037c0411146 0xe7c1e283c316be 0x2efc2f3806f10fe 0x107426684d704ba))))) (q (q (q (q (w 0x10445185130ab2 0x179c07b80b0810f 0xe7c151406f80de 0x1c9c037887f05d6) (w 0x12345e08bbf07ea 0x104451851d1052 0x23e154807c80df 0x1bc229880d00e6)) (q (w 0x2d0c30188a1138a 0x21c2a580d50892 0x1be02088a31052 0x1ec1668371078d) (w 0x1ee5d485571ac2 0x203403982a900ad 0x1ec20f844d07f6 0x155426c88a1138a))) (q (q (w 0x190c414806f0aae 0x15e02088a31686 0x1e3c24282c307a1 0x1c4c5e08bbf160a) (w 0x39c2ac841d09ae 0xffa037c8a30a3a 0x228c28e806f0a96 0x23c406406f81ce)) (q (w 0x190c03d844d138a 0x10445185570892 0xd40378bc51142 0x318c0ad8055002a) (w 0x228c5a1805701ce 0x15e03880411126 0x15e02b87851125 0xaa46408b8100f9)))) (q (q (q (w 0xef464986b480df 0x8bc1ed407186c6 0x1dc4d2807880fb 0x4d403e82d900e6) (w 0xe7c2d287fc80fb 0x1544038807d10fe 0x1bc444e848d099a 0x1bdc45089c500de)) (q (w 0x73c40680731146 0x15243428041037a 0x1cb41de85fa80e3 0x32f41518489135e) (w 0xbac1cf89810b4a 0x1c406a807d10fe 0x1cc4e2806f113a 0x73c37b880d1142))) (q (q (w 0x228c41481bd091a 0x165c37c406f8082 0xa8c2d287250912 0x1c606a82eb140e) (w 0x15c0e6806f00ad 0x287c363406f9126 0x1bc09240738d82 0x104451405780ae)) (q (w 0x1e411789a680df 0x29a203cc2d90656 0x1e403585e7134e 0x20a40e9813510fe) (w 0x12142be838c80d7 0x2c7c23a80c50a6e 0x5540ad8035002a 0x39c2468057039a)))))) (q (q (q (q (w 0x1ca00ac78500d6 0x2d7c15083c50a9a 0xd941f3858d1c5a 0x16943d587fd04fa) (w 0x1bdc4ed8a0700e2 0x15c246806f073e 0x271c451406b802a 0x79c02a8a65057a)) (q (w 0x73451c834502b6 0x1a14035814b01ce 0xc3402b85b50082 0x56449801505d6) (w 0x15e03786f704a9 0x6a2035cc8f1459 0x1c617a8c5d0d7e 0x35bc386878d0159))) (q (q (w 0x73452f406180c2 0x94401b80610a6e 0x7bc16989d500e2 0x15c44e8899079a) (w 0xfea01bc01500de 0x6cc2a181930e76 0xe4c1d780991a66 0x27140ea81470716)) (q (w 0x1a242a187d480af 0x7540a384630136 0x15345548cfc80c3 0x19c4d340718a3a) (w 0xfec0448469030a 0x15e4e2806100ae 0x73c2ab844d00f5 0x2ecc1e4886e80cf)))) (q (q (w 0x39c0e6887b00f6 0x15c1fd88290112 0x2714033880d00c2 0x136426788a100e2) (w 0x1044518643099a 0x156422983f480cf 0x145c28e81cf1552 0x184064805680f3)) (w 0x1e42aa4057938a 0x228402b880d039e 0x19c02088a30dee 0x15e00a803710fe))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,17114497145),(3,66527433515093),(4,2040039),(7,4685932415214223163417),(8,2287643987310893277206),(10,7933054781343073214504),(13,2535600815799726173892777267830825),(15,12819292332),(16,12281348129),(17,633893310382394418246206496801),(18,123703179010133),(19,562980193548181529),(20,18135842856281024290144260),(21,309518863323354474797813014553),(22,257522056758416179545309093929),(23,1040450275608486041),(24,140203840405625),(27,594276206441751298258596700213),(28,39034340671495),(29,8389402653),(30,37782031195214961937973272),(31,7969952775290753556521),(32,17114521721),(33,118761685328007),(34,139102583701558),(35,69823399006939383589814312),(36,29017651170518961557717020),(37,1148544363044741160),(38,139646366089276),(39,3800466158588149309460),(40,77380661263144407477428265),(41,75263933868855918030454837),(43,35727302646315006451209850977541079093),(46,7969961797884983779461),(47,8302007711856162185364),(48,8892299031259624218769),(49,5639163528149804608873601035214854),(50,117106109390889),(51,40047354544218884961786357292720365609),(52,1008923420962299957),(53,6752256010987735072819),(54,9371900838335818244189),(55,14429438073),(56,38386973869007873545510953),(57,4685968442361840410644),(58,69521167687164059169529896),(59,6789108968389319204997),(63,2576175541549400078886664677982240),(64,8322211925),(65,26587663495794422041945987962779279398),(66,37783101264014816236077081),(69,824227458869207081),(70,9408924968811891384480),(72,5476443726140886613743508215889926),(73,68725651234869),(78,1745020),(79,9408960997608910422173),(81,88255274419400942389723140),(82,240187571588616416826824531985),(84,572025879736918108),(87,8412152194057900466201),(89,7674566190327542120583),(90,436896998315434009),(92,7674624743720103247912),(96,572010484829167648),(101,65289853400928323191906440),(102,968374535534575763),(104,1085494518219399313),(106,50583239565331),(110,21103705443539299784353635982117109780),(112,68725181227033),(117,309518863434079988979635224580),(118,414377898989232157),(119,968378385771470900),(121,2535553769544134258025677606682648),(124,84122639949876),(125,117108257235078),(126,8043753310768690602117),(127,8117526762517462917254),(128,64078381673879059237888041),(129,86321931657268),(131,6936804518167793008680),(132,69521167556555819269013545),(133,117108257234996),(135,9445881520549575508174),(137,68723637919792),(144,170159960874930893850309148895652167876612),(149,65288783381669163702583336),(150,1148544910317723688),(151,136903627317395),(155,37480242601799905253564444),(158,436900846740611104),(159,122060287959172),(160,959350843269783592),(164,968374534258720808),(183,9408974511706595901630),(185,140203907621047),(186,544997133670604885),(189,118210050556051),(192,4612194982366663966756),(195,572025875844210717),(196,418865005472260125),(198,31133160660864922755940356),(203,38388006967750691788636218),(205,7969822188495894134929),(208,9445872500154771898583),(210,69827377463343),(215,14228095063),(220,572025879065714767),(223,572024230469156911),(225,436895896790343705),(226,4464575992126815543303),(229,436871705521192977),(232,309514026291725786591868944400),(254,136901614051368),(255,95118829191208),(257,101715093651496),(258,90718635196456),(260,125905155432488),(261,95118829854772),(263,572013781216305193),(270,2089298657723290842374773225496597),(271,454917993894682649),(275,9408961006404734492712),(276,727940178934492593807220351012),(277,4381527874628597679117423983648821),(280,1753212),(283,454896551270359060),(285,65289853400915678338400296),(287,1116994424627699753),(289,222105577119788),(292,55528894341140),(297,97317853143080),(299,128104178720808),(300,1044961014141591605),(303,128108608659496),(305,999917878961709188),(306,72846303856306410151280680),(307,20605326119329653072569700807524859948),(308,1819524076029780000),(309,110016861775403971802210345),(310,9334881253798960111668),(311,1121528813467148328),(317,572025878662783001),(321,68723033874464),(322,17114587340),(323,29017724939481407440912404),(325,1819524076835577909),(326,1139547610023649437),(327,132506789404712),(329,34155733477834273237237789),(337,84023517582450822507331602),(338,314474553411792001818159595581),(341,18610956659194675678103867431114129412),(346,69521425955105633276846121),(352,55528894382125),(356,139103052759068),(358,33853243727977340482306097),(359,4169459613795531243565),(364,101717107744808),(365,101717106917416),(367,1116994422614433833),(368,279253415614423062),(369,1416262035383727805107924779632974452584947736),(370,38388006927186405009727496),(371,1040449723704746024),(372,1744948),(379,4686036006255144190012),(380,623989789994527079329942306869),(382,69822255308792517060386856),(389,846777896022474804),(391,563003834994483255),(393,20771215915286340538405503059441713176),(394,85767611654165),(400,14905541237433497231377),(408,101717107744820),(409,38386604744946624145596434),(414,37782510923150869070675997),(416,38388006963242143821783062),(420,20771641863224014104114108463463940100),(421,238718269719232517),(422,4686036006805437251688),(423,76473450434700800018735264),(425,67102135280663800793243798),(426,2535581006341135234067634657280044),(427,534854477731978015660810477628),(428,571990141984759834),(430,9445746397715736666272),(437,72846303851792363083071528),(446,1842018978516606982),(448,572025878998384695),(451,103915527053364),(452,139100905914420),(455,468400752277233669),(458,623988277066311086771828523061),(465,1135023664799686749),(466,571987392802971689),(467,9335043388883103547537),(468,572019282331631663),(472,126459139006569),(479,572025875844210729),(489,4888627757517009094939016997478540),(490,299612623073542241224168251399),(491,1035949974583173326),(495,463922444504342535),(501,9297717512285738139702),(502,9187451444436650893462),(506,224306412503116),(511,27808430162463454560198676),(512,3557007385),(513,314473948469262345536983933006),(514,68727664648261),(518,14942277077601376845828),(522,38387564205351728073539616),(523,81917106159640),(525,4686036001857030864941),(528,572025878662987793),(530,309518863433985395795408814100),(533,3136266277794537988117),(535,4686022496006420889647),(536,4685981958661636341798),(537,1040450275608289415),(539,9445746396616225054880),(542,118761685901462),(545,9187564039927376830671),(546,5030592243528567713134934110707860),(552,68722496970784),(560,2555893128923544553389291471175705),(563,563009333559468085),(579,9335137992517187469517),(583,1040451374381850710),(585,47834259382294),(586,1040457421293019176),(587,51682885181459),(588,572025878663061551),(600,68725651185684),(603,53882311630898),(604,1013432525932642388),(610,52232909922324),(611,131956831363177),(613,3800475183379724541977),(623,689131016531509288),(626,37783101318059662709833774),(629,12839492374438441811996),(631,123709890871453),(632,954848891298807869),(636,122060489269405),(638,8302007727800557142149),(641,2068959301668795535373010177687591),(659,118210252169382),(663,77380144799410672119767247),(667,29139474259987),(669,563005484933161013),(670,963856090553565245),(685,20937876492335541792812127441509515284),(694,68723168157716),(696,9445746394416664912029),(706,1080932636824084521),(707,983124),(708,486445941138726917),(711,8214690355266556165292223898001429),(716,38387490413872933589631015),(722,3173222820734921252885),(727,391859900516835353),(729,68723436593172),(731,69827377815599),(733,3837161484502868107269),(735,2576175536109455283082613892792364),(741,4612172464368526991401),(742,562979093835259945),(743,18135842856279375626797062),(744,4169432590551519764557),(747,116556621946973),(748,9187564042126735638712),(750,2039908),(755,84122438541352),(759,563009331076177940),(761,9408924968811823866001),(764,109414159147143),(767,68726724927508),(772,633898146676441616215547707565),(775,5192923328738667914020240177209492),(777,414377898519330841),(788,8302007711856162185237),(792,53332153114644),(796,38388006891177951707627582),(799,46733271146501),(800,468430991934496847),(805,534847527736942039470343110802),(809,572010483016982557),(827,25388807397082652425232390),(832,828757449729155124),(839,7896161326732369788982),(844,116556353568855),(845,72542264476329302475374645),(850,455610297135183834202753761320),(855,30225285519868054475153412),(860,70126220505421030774784055),(862,101553901355202208690978892),(869,224858516987950),(891,572025878663045173),(893,100616858026134),(896,213858904293420),(897,222652312633348),(898,3318039),(899,224851335888900),(900,468429892288651341),(904,3318025),(906,3837386691973973352455),(908,3318031),(911,37782363340203724858834988),(912,16617114724937517060081701812950990869),(917,563017030140936269),(918,3350807),(921,1085491219885859022),(923,3350811),(931,3252517),(933,1906761929699564254969570930106372),(935,127005875363990),(937,3252519),(939,118208037281844),(941,216057927548972),(942,14646976032994075500562),(943,217707194990636),(945,222105241501740),(946,224854020571180),(950,549710667369640007405794680873),(951,116551789518869),(952,633898146454972550907230543964),(954,2072676),(955,572024229395554366),(957,2576138397908276654113774499119148),(960,101167351906367),(961,2072696),(962,85768417222709),(968,307043285734533586578026397724),(971,222105442885678),(973,3252551),(974,77380661380305078804144288),(975,3318087),(977,222657145061452),(978,4058752127208774164559),(979,968358592548855860),(980,224307217989731),(982,572017632728244265),(985,2109578588423922127133101053329414),(986,3318097),(990,563005485268770869),(993,3318109),(995,69827377455136),(998,633893310309008307950621294620),(999,3318111),(1007,2576118576963230112882884507664390),(1009,138548934582325),(1015,125352446599209),(1016,572025878662783005),(1019,18135842856281025699545094),(1021,2250741493062791380996),(1022,32989040254996),(1023,391835709717291015),(1024,2109620692289712716710386317246500),(1027,30240126771225),(1028,65289927187891973176582196),(1042,77380439947315850935247001),(1073,5030572426814613989120105539313717),(1077,1015895),(1080,123703514759270),(1083,279256165937225769),(1084,314474552673922236670552981580),(1085,76473450412173454421926028),(1086,999917329071923353),(1131,9371981942711529709673),(1142,88520954478620),(1146,104465886814260),(1148,69827377741886),(1149,51682885672982),(1150,67626139820100),(1151,68726255427661),(1152,69825297276990),(1154,382838957366747161),(1155,1148536666665394383),(1158,1040450275608043655),(1161,51682885394454),(1162,117108525670534),(1163,34088551882774),(1164,238718270792998917),(1167,1134992871695753236),(1169,9445818456959444689053),(1171,1013428127954239645),(1177,2072660),(1178,119307280056404),(1180,119307280056406),(1181,1148519072331514009),(1190,3837138962656105013255),(1191,689132662241525788),(1196,9445746394409080692769),(1197,3320765255823988736044),(1199,2039860),(1200,8560320643241886785589),(1201,20771479574223626224264158461368246276),(1204,563017029805056045),(1206,8191178622027387027601),(1216,69825498669118),(1217,139104327958615),(1218,139103053660317),(1219,21460573363691889757585447),(1223,3959857172),(1224,69826572435503),(1227,2039892),(1230,68723168157732),(1232,69827377725500),(1233,69822679760934),(1236,69827377725493),(1237,454896551270432809),(1239,414377898989232148),(1241,572025878998401077),(1245,30829748465705265861550086),(1246,32989040255012),(1249,270246217769164845),(1250,139102919516317),(1251,69822679744544),(1253,34088551882790),(1258,508962286787174438),(1259,572010484829167686),(1260,69827377856604),(1261,69822679785510),(1263,562996686356914201),(1264,572010485164728345),(1265,8855464076159572877366),(1267,69827377741879),(1269,572025878663061559),(1270,8855464076159304409142),(1272,1783455692431409196),(1273,68727664943149),(1274,563017031214342189),(1276,120411020517526),(1277,508960090515308561),(1278,2068959300762027352157247196250116),(1279,218254266122244),(1280,9371959417022582866041),(1281,136904298946775),(1282,633901471333153050184327233708),(1283,34088551882759),(1285,131956697178221),(1286,8301998720048258031644),(1288,127005875298344),(1289,127004800630824),(1291,123709488275639),(1292,382836208453320729),(1293,563017579560869933),(1296,563000536660877337),(1300,572025878998343733),(1301,508963937866588197),(1304,572010484829167671),(1305,2039932),(1307,140202431127709),(1309,490925348289355796),(1310,71333560125763489279221905),(1311,1475820599486753849348),(1312,116558702321757),(1313,1144053407936053374),(1314,572008833883758630),(1316,139103255052384),(1321,38387896282777701094899756),(1322,30240126844950),(1323,314474553005990655443782287404),(1324,68727664902197),(1325,247727118711201797),(1326,29140078297108),(1328,4612140932571314167849),(1329,563000534983155732),(1332,86321730322579),(1333,117110270566547),(1337,46733204037657),(1338,33854018585804027250196524),(1339,80274080735272),(1340,4686036006805034557527),(1344,30830818381368988665061396),(1345,1819524072003149856),(1346,118209782317222),(1350,7896161326732369723446),(1351,53330340814865),(1352,184665178586120197),(1353,75264524615086170844102863),(1354,2576123542323728897554372471496722),(1355,968374536943902772),(1360,544997684231725141),(1362,468430991934283783),(1367,33854018585813373099032620),(1368,563017031214735420),(1369,7969822190145161576581),(1370,2576168110887034289502884068704300),(1371,69825095983126),(1373,15053106167432971141196),(1382,14942101406429315383300),(1384,125352446664809),(1389,544992186539229222),(1393,69827377872958),(1403,8855464092651978825812),(1407,69825297080375),(1414,382843355748802580),(1416,69825296998447),(1417,1787959290313760772),(1419,1837530776884428881),(1420,1270064574820999191),(1421,184665178854596613),(1423,3173083187703512612868),(1424,4648863265240792809516),(1427,62126433837088),(1430,4132476041012858945552),(1431,3837377657284981891077),(1434,15089819488501457166344),(1435,88520953921552),(1438,34088551653395),(1439,1117018059497611305),(1441,572010485097603104),(1442,68727664844845),(1445,4501460462632102674469),(1446,38387195193890916597440534),(1447,69822142816288),(1448,37478951172067865758367772),(1450,2072628),(1455,69822679752751),(1456,34155991781788153232621605),(1461,572025879736918076),(1469,4685941425713019543593),(1470,8191210153272293859463),(1476,468430992672219143),(1477,8389361723),(1480,382828510462550021),(1487,486445941273698372),(1489,468429892825489444),(1490,1876020),(1492,8523595835),(1497,572024229395554336),(1498,4501496501875354517541),(1503,1824027674583752780),(1504,1783495277937418316),(1506,563003286044188704),(1508,563003286043754525),(1511,68726725288027),(1512,1842001386330562566),(1514,69827377872990),(1520,139096341946471),(1522,98531513050719486512644174),(1525,56628540227631),(1527,2089231806845254059076751080964100),(1531,3689740657049234284569),(1533,314463066328857160383392169988),(1534,2250709958520020836358),(1537,123709890928846),(1538,33853944789819433645621292),(1539,53332622876701),(1546,69521204589642911155667092),(1547,8486515702584237539465),(1548,15101255833),(1550,127006345191559),(1553,1035946675980648582),(1558,6752215479142120038541),(1560,100615448576132),(1565,7969822190145161560080),(1573,68727664525357),(1574,76473450434700800018350225),(1575,69827377668125),(1580,1013431976379195590),(1583,69827176546359),(1586,69822679760918),(1587,69822679785494),(1588,29140413816852),(1594,69823015346224),(1597,572004985123282969),(1599,68726725247029),(1603,105009870503965),(1608,68010047175511386971357332),(1611,126457663250599),(1618,707149264137109638),(1622,1837528577726980174),(1624,727940178971584252433408524294),(1625,4685968447862754230310),(1635,391858251249369095),(1636,38388006886672702141603886),(1640,68723637747741),(1641,68723637723161),(1649,32988100501521),(1659,463926289976598566),(1661,454893802491289620),(1662,1837521980522930254),(1665,32946770778245046251143196),(1670,47833453633555),(1672,33539064520742),(1675,139103322218702),(1677,1787975784867209222),(1678,50583239294995),(1681,69826370822199),(1686,563017029335531597),(1687,62126433706001),(1688,175654130839355399),(1689,8191322743263783526545),(1692,131956697145449),(1695,1824004580007124998),(1703,68727664771117),(1707,4686036006805034360880),(1708,38386900045993434027507756),(1709,382838957635182617),(1710,123709689569425),(1714,30829305680793252013326340),(1721,1144031411796680757),(1725,68725987065885),(1727,454892702778335252),(1729,954848886466486293),(1730,29017651170518961356374044),(1731,247606143699950350403966746630),(1733,4686022496006420889679),(1736,15717068780757343856017412),(1740,53330340872217),(1741,391847256133115929),(1746,572025879736934462),(1750,28715419661567709145317420),(1754,572010482681323537),(1755,7896134314484615553175),(1756,122060287959223),(1759,8302007711856162185352),(1760,855785096552431769),(1761,1459212463857246217),(1762,4685941425714160394281),(1763,2535541388028047405901083754987552),(1766,224854221955118),(1769,4612091385279905505326),(1770,25993934493259411985842180),(1772,53330475089945),(1776,69827377856572),(1777,572025879736934455),(1781,2089231806845364757556692634509333),(1783,572024229798355023),(1791,3837377684775725506565),(1794,382843355748802585),(1798,508966138500743209),(1799,62126568210473),(1800,68726725271643),(1803,1842020078028251140),(1804,68726724976693),(1811,563003283896442905),(1820,222109872152620),(1834,212944427136656475319624056836),(1839,391835709247488007),(1844,508963938873499696),(1847,62126567923729),(1857,123616465476733266517180420),(1869,572025877991931983),(1874,12839492374438441771036),(1877,68725584339004),(1894,69276749578336),(1899,7305658334849832984711),(1903,29140078370836),(1908,1824012829767278596),(1921,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2711946 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfec286808910f5 0x27e407580611142 0x7b440683c9028e 0x72c24481e903de) (w 0x20a425e80e70c26 0x1a1443f806700ae 0xdc32180150a92 0x3ba424240378f0a)) (q (w 0x1694480879719f6 0x3c0c1cf807110ee 0x228c24684d7074a 0x281c3fd40578082) (w 0x1861d2839f10ee 0x104451805701aa 0xde00a80371e06 0x15e2e689ab1809))) (q (q (w 0x175a033c29b14e9 0x1e0c450889f0cea 0x20c4082884a80e3 0x1ee004889a80f3) (w 0x280c1fd84650ae1 0x12ac03ec4430dd6 0x23e5018732810f 0x25644084b91b71)) (q (w 0x14c42af8907021d 0x1c444b40978dc2 0x42204dc28d0133 0x1f2005c0090016) (w 0x221a03ec4ab099a 0x23444678de31b72 0x14cc25580090ce6 0x12ac04f85851146)))) (q (q (q (w 0x26c45084cd00fa 0x14cc6dc407d8132 0xdd434d40a78956 0x2ac6f1887e8157) (w 0x2222043c0a7010e 0x29c043883313be 0x241444840878012 0xdd404f883b014e)) (q (w 0x12ac04b409f8956 0x21e043809e812f 0x5a40b581391949 0x7840fe812f0bce) (w 0x264255807d010e 0x13344cb809b1142 0x12343fe809480fb 0x20ac6c184ab06ea))) (q (q (w 0x21e33a8a33114e 0x23a04ac4e71085 0x14c404b855f1526 0x28ca047c4ab0dc2) (w 0x1f40388087012a 0x2561078840810f 0x228423284e70f99 0x1bac501867107f6)) (q (w 0x225c25784cd0886 0x2c476864a812f 0x369409d8339072e 0x2284273884f012a) (w 0x2e04b84af0ce2 0x213404ac4e71465 0x2152004c0090016 0x225c0478009012a))))) (q (q (q (q (w 0x14c4254009899a 0x22843f184e7109e 0x2413786730ce2 0x1f40438997112e) (w 0xfea004c89f00e2 0x14cc0eb8923069e 0x248c1fd400b8dd2 0x1c60eb808d0dc6)) (q (w 0x121c0d0852f07f5 0x14cc699407d8dd2 0x35c0748e54810f 0x29cc5f7408f85d6) (w 0x224a04ac2eb167a 0x19c445086751442 0x25e44f88290012 0x19c44508a0b18fd))) (q (q (w 0x26644f80090ce6 0x227a04dc3730ca5 0x26a4450409f8cea 0x142053c6711146) (w 0x12bc05382270dbe 0xfb2028c87f00f6 0x25c02884af0276 0x26004889f0132)) (q (w 0x146508825f0b59 0x1c62808a3700e1 0x1a444d08d030d55 0x25e50886fa80f7) (w 0xbf204cc5e702c1 0x284419540a785b2 0x29ac04c40ab85b2 0x41416c813303a6)))) (q (q (q (w 0x2b628583a68133 0x76c02f81410195 0x225202fc4b305b2 0x14c2ee40b18012) (w 0x2de34b87a280a7 0x2405ec1af1129 0x177444f40bf813a 0x17ac23388928193)) (q (w 0x225c05f809f0192 0xdd4029409f913a 0x227444f80bf013e 0xc1c2bf889880a7) (w 0xdd40738b0d0bfe 0x19cc05885870102 0x6943fb409f913e 0x2fe1e983fa8163))) (q (q (w 0x1cca04fc09f1051 0x12d43758825086e 0x12d437585630a56 0x7843ce84ef03c2) (w 0x225c3de80808197 0x2444a85870192 0x27c1df826e8193 0x2040648053113e)) (q (w 0x35600488950b0e 0x176444c8629046d 0x228c06a887f0672 0x227c04f826f096a) (w 0x2041ba80c900a6 0x35600488950b0e 0x32e25a86eb0195 0x9bc44c8315046d)))))) (q (q (q (q (q (w 0x22542c3808106ea 0x35406586730012 0x227c029809f0192 0x2401b88b28013) (w 0x27e33d885280a7 0xee41de87911201 0x70470284850912 0x2cc48a40c981ce)) (q (w 0x319c08b80608167 0x356c35783068197 0x166c4c3859c81ab 0x44c162864701b3) (w 0x212a06dc66b0ab6 0x199c558867f17ee 0x3fa074c3750606 0x140429c83b316fa))) (q (q (w 0x30b41a940eb83c6 0x29dc6ae80b9072a 0x3c629c81d7025a 0x9ac205858f0fcd) (w 0x102c2c740f59c32 0x26841728de11c72 0x383a07bc3751366 0x271400540ff8f02)) (q (w 0x233401b88c08017 0x42600480051166 0x43644180411121 0x43e4758041117d) (w 0x44600480371155 0x3782065c9190195 0x230a089c37f0bee 0x229c71c8b450cfe)))) (q (q (q (w 0x102c4d9827b0b1e 0x1a4452c83751342 0x22d402088cc822f 0x4b653b836a824b) (w 0x1f625384ff00f9 0x223a097c2eb1bd5 0x28ec2f74045808a 0xe7c2d2413186fe)) (q (w 0xdc44e18c748273 0x281c09c86768283 0x319c0c3856d137a 0x272a09cc375073e) (w 0xd40ad414393fa 0x53e5da8304828b 0x10520a2c14502a9 0x54616a89fb08ae))) (q (q (w 0x5540ad814500c5 0x576028889880c7 0x39c0afc9331141 0x1c44382815100c6) (w 0x3e0e6800f04d2 0x5461cf850313b5 0x1e8a0aec15d10fd 0x194427584550992)) (q (w 0x1aec337814f043e 0xbbc06380c30d7e 0x18c09482d51cde 0x187438287110802) (w 0x226c0ae814502aa 0x24cc1f540c38c2a 0xeec5b0830682d7 0xa1c34b86c50772))))) (q (q (q (q (w 0x87c2e887a308b6 0x7240ae816b0192 0x226c30a861d0186 0x53c22780b68187) (w 0x193432780a30bda 0xb5402d82ef018e 0x1c1438880630252 0x1d1c0a2815b02aa)) (q (w 0xfbc211826680c7 0x2de0b584c50a46 0x13b473483bd135d 0x87c2e884c50f46) (w 0x18c03980b702d6 0x1f143e981510186 0x1d943b1875f0f6e 0x18e200800f131e))) (q (q (w 0x5aa039c39f0285 0x34c03980e7001e 0xc2007c06301c6 0x190c018c8a30cf6) (w 0x24007810f0012 0x6fc6ec8402801f 0x26441d0864f1cd2 0x18e16283a90c3e)) (q (w 0x3c0318031021d 0x52007c6430012 0x2445080318cf6 0x2a05bc89500e7) (w 0x228444b88430592 0x2dc44a889d0802 0x1bc004400f801e 0x22a424a8880816f)))) (q (q (q (w 0x2433c8ad08187 0x31c005889c818f 0x225c20082c91086 0x3e00780731142) (w 0x2252039c53300f9 0x228a007c86b001e 0x1f600480410282 0x284c43f82751509)) (q (w 0x8c4007889b00fa 0x228c17580ca801f 0x1f600780090082 0x24ca063c0371125) (w 0x19e43f740c988fa 0x25344dd40cb8012 0xb4c03181ef13aa 0x2c33c889d1132))) (q (q (w 0x29cc24684011086 0xdc44b82c90196 0x100406488930196 0x228c004807d001e) (w 0x1dba031c0090082 0x18c0078edf0192 0x125c199400f9142 0x8c2031c51b039a)) (q (w 0x31c004400f801e 0xc6018800880fb 0xc6018867b0179 0x2fac1b88365025d) (w 0xe6409740c785d6 0xf1c1e189bd04ee 0x2fac0e6804f018e 0x14521404f85d6))))))) (q (q (q (q (q (q (w 0x170429b8a94818f 0x7bc3ba40c98012 0xc400781cd0192 0x2dc33d80c68063) (w 0x2b6a018c0310012 0x24073803907aa 0x85c1d08cb2816f 0x1e92063c5c10c46)) (q (w 0x317c3bd86c70cc6 0x18841f040c9873e 0x19ac065c0d91962 0xc00081290696) (w 0x1d443b1879f0e0a 0x167a001c98f0eb6 0xe601c8b891a62 0x28c33582ef0e06))) (q (q (w 0x1d8c38087430006 0x28fc0ab4003931e 0xbbc0f98039163e 0x72418183070cd6) (w 0xe0018a5d06e2 0x1d443b1879f0195 0x1e6c3e540398eb6 0x166c2138be50a46)) (q (w 0x1b0c36386630d2e 0x2402051c6230742 0x1f3c24284730a46 0x3243b1801d0c42) (w 0xe7c0a08a19012a 0x7653980e70146 0x2dc01cc2490071 0x29cc00e80030ad6)))) (q (q (q (w 0x1234051893301ce 0xe204ac00f0062 0xc05b856b131e 0x94073801d0146) (w 0x2404a8a491266 0x245f0800f0062 0x14dc3814003801e 0x7bc2b58dff016e)) (q (w 0x29cc76f87630eea 0x1704063893301ce 0xe00780030012 0x11f4007c0051145) (w 0x228400480031266 0x225200ec27b0007 0x104423403180de 0x74018403990aa))) (q (q (w 0x1445940958012 0x34c04282aa8147 0xdd45408a5b0732 0x2de0e682831c4e) (w 0xa3c32d840f0509 0x122c505816f0c5e 0x226c25d88a30cfe 0x33c26685e90d3e)) (q (w 0x2c842d980931c32 0xe5c14c82bd016e 0x7347138d990506 0x123405a80a306ea) (w 0x1524342801d012a 0x2aea00ec0090006 0x19042ab40b589ba 0x1c540ac40b78a32))))) (q (q (q (q (w 0x2f447418e170cd2 0x137426880b5031a 0x2de05b80d301c6 0x1182064ca1b12d1) (w 0x73404280b70b72 0x16cc0498009009e 0xa0c02782991642 0xdd40e68e271b32)) (q (w 0xc00e809504f6 0x10142fa8b9e803b 0x124408e83e2809f 0xfcc28f8477156e) (w 0x39c31f80d4810b 0x1e7c3e1808509d2 0xa2c4fa8bf70be2 0x6944d08b6b1bc2))) (q (q (w 0x2ca049c3750d22 0x29dc6ae80f1032a 0x75c535850101d6 0x210c43f880d146e) (w 0x34bc34f889b1146 0x2401280a306ea 0x5f406f80e8812b 0x2401280a3012a)) (q (w 0x29e2049c093112e 0xc0a04ac0090b7a 0x17fc4c7813101b6 0x2ce00485bd06ea) (w 0x2e417c8c2d12d9 0x29ac2808a771aba 0x21fc4068539146e 0x33c34f88a31086)))) (q (q (q (w 0x28c059889701be 0x34bc0498aa1012a 0x331a049c3750012 0x4846b289f50cca) (w 0x122059c39d05d6 0xb3c51584b70c32 0x2cc2de84cb025e 0x29541a5896301a6)) (q (w 0x16bc2b68399073a 0x26744038d9b023e 0x241ba809305d6 0x22641048c308093) (w 0x9d4089812d012e 0x29ac1908e39101a 0x21fc44989b30b1e 0x12444d889d1086))) (q (q (w 0x26846f0840b18f6 0x24e004802506ea 0x1e843e2808509d1 0x24c4c781310eca) (w 0x378420581a5004a 0x21600483751342 0x294a049c0e7022d 0xc0c6ac866d1d36)) (q (w 0x26cc1cd80930262 0x378420581a50d22 0x212049c3751342 0x3b3402480930802) (w 0x216001801d0092 0x23e40a682831c71 0x1ec2c7851f156e 0x378420581b901be)))))) (q (q (q (q (q (w 0x2401283751342 0x147c1ef80288127 0xc1c60281f712b6 0x6e42db898f0262) (w 0xdd44d08de10816 0xa404988968053 0x14e403840298092 0x37c451889d1086)) (q (w 0x1c600480250146 0x228c44e817310fd 0xa444b80710ada 0xc00e8049010a) (w 0x13e427e848e8053 0x14cc253813f18b2 0x225444d88431126 0x37c0738029019e))) (q (q (w 0x1bb422f83d68093 0x249c0eb85010ac6 0x210c4498533094e 0x2434286b7112a) (w 0x163406f80030d3e 0xc401480e70092 0x7444b80290012 0x15fc0d280d48093)) (q (w 0x4c42ff8b0d060e 0x21fa038c3750c7e 0x22544498a170ffa 0x124014807106ea) (w 0xc400e88970006 0x2200ec0090052 0x7444a84a7007e 0xb4c6ab40298006)))) (q (q (q (w 0x7bc212871f0b92 0x4c44c78307034a 0x2407384b109c6 0x74014889306ea) (w 0x9ec44b40298006 0x2c2014c0030052 0x27d472f803f86ea 0x4c401f40498d22)) (q (w 0x3a6c03d403f9cbe 0x15c0a6866d156e 0x54c07b40579506 0x17241ba8095164e) (w 0x163c02b40718012 0x29640d280f50816 0x37c34883751342 0xfe01f80e704f6))) (q (q (w 0x18c01f80710091 0xa600e80030052 0x2c9a01fc0090062 0xb2024c375039a) (w 0xb62e58a610816 0x2401285c706ea 0x15e001801d007e 0x2341fd8089017d)) (q (w 0x11ac0f185f30a02 0x338c200880d1086 0x227402b889906ea 0x28c00e80031146) (w 0x24014803f004a 0x244c2498cac8053 0x19b417781150e0e 0x298c18180ff0b76))))) (q (q (q (q (w 0x242e48e5f0bde 0xc9a02bc2d306ea 0x15c0a9824f0422 0x383c16f887f072e) (w 0xdd41698027164e 0xfc01485c90d0a 0x9e001801d0012 0xdd400485c70059)) (q (w 0x225c1ba802a8053 0xfc013801d0006 0xac02488968057 0x20a4001801d004e) (w 0xd5c06785fe8007 0x2aa00ec3750bd6 0x2b4400440279b6e 0xb660c80028057))) (q (q (w 0x31a201fc1330155 0xbac001814b011e 0x2252024c39f140e 0x3702016c897005a) (w 0x220c1cb82d91422 0x22e40018a291366 0xc02f887e80af 0xfc5464063912e)) (q (w 0xb4001848d00c6 0x28a4435403f8012 0xfe01f802d00e3 0x7203dc89710e2) (w 0x1234022888713da 0x28a00ec6430012 0x24001802500be 0xdd41158898808b)))) (q (q (q (w 0x2401280a30966 0x216001802d112e 0xc0678105123d 0xac04288a08113) (w 0x12cc03d8045003a 0x9401f80a30cf6 0x240168003112e 0xa015c67f003b)) (q (w 0x9c001403f8476 0x2a340618051087e 0x22ca013c0090ade 0xac013800500e2) (w 0x225c0048025003a 0x7644d802d091a 0xb6409d804702cd 0xae0ec8862804f))) (q (q (w 0x243407d802710fd 0x9e00188950952 0xc943f18c8710a9 0x19ec09980991276) (w 0x21fc508800305b2 0x21fa022c58d003a 0xc022851b014e 0x9e013858d003a)) (q (w 0x74001814b01e5 0x163433d88a1008b 0x24018802708fa 0xc0433b8302808f) (w 0x2b2028c0030296 0xc04f8811020a 0x1ee25484a080e3 0x144c03d8071117d)))))))) (q (q (q (q (q (q (q (w 0xa841e286c7039e 0xd940a88295052e 0x5044d18a0700a2 0xc48b81150136) (w 0xbac23e858d003a 0x26cc0238027073e 0x9c023839f0b1a 0x19ec4f588a080e3)) (q (w 0x163400e804700e2 0x170c1154027804e 0xbac0918050808f 0xc0a5874a80a3) (w 0xbac18183010032 0x144f588a280e3 0x15c460407b8012 0x163400e800500f6))) (q (q (w 0x9c05e8009004e 0x163400e8027002a 0x3c004407b8012 0x21637b8880801f) (w 0x9c03d8003014e 0x3c2c6801d0a36 0x9c0078057004e 0x3e01380bd0b1a)) (q (w 0x146c318842b11f5 0x9c00a800e80af 0x3e004858d003a 0x1d943d180b50a75) (w 0xe6412185190a2a 0xb041ba803d00e2 0xc0a58beb0626 0x11f4022833d05d6)))) (q (q (q (w 0x1c82013c67b1142 0x11c5158d8701ae 0x158c22486e3113a 0x2423e814b0ac2) (w 0x15b41ba84b305d6 0xf629c800303b6 0x2e2c4218acd0ec5 0xf426685010192)) (q (w 0x641758beb154a 0x158a00cc99d0ada 0x131c371879d1806 0x228c0ed85390032) (w 0xc259801d001e 0x225c33d88a10012 0x660048031004e 0x21fc00ec0991085))) (q (q (w 0x18c00c80030076 0x17c44b40198032 0x19ec00c88a0804f 0x644f5887e8033) (w 0x147c0c48d848063 0x23e41e1840b0a42 0xe7c1ba8de11342 0x64018887f08fa)) (q (w 0x7200cc67b1142 0x6401380030076 0x225433d88a10006 0x764f580848033) (w 0x319c0c3837500a1 0x7444b8a8d004a 0x3c00c804b1146 0x7600c80bd0012))))) (q (q (q (q (w 0x1662013ca291111 0xc652286c71202 0x225c2da896111ad 0x22cc50080070102) (w 0x2400780190096 0x224c02b89d6807b 0xf400e830d0032 0x225c0128892803b)) (q (w 0x225400c8009003a 0x76004806f0033 0x74c08288631015 0x37bc4208421026a) (w 0x1a4409c80270076 0xc0a584a90d0a 0x64246801d001e 0x74c60a40278012))) (q (q (w 0xc254808910a6 0x319c08a848d0092 0x19ec00e800f0032 0xb200ec87f004e) (w 0x7600e8019091a 0x2400e80150031 0x7600c848d005a 0xfc03a81a710f9)) (q (w 0x2400780150952 0xc00e813b05b2 0x3c60b40158032 0x64001801d0276) (w 0x5600a8896801f 0xb6400a800f1b7d 0x52007c003003a 0x3c00c8003095a)))) (q (q (q (w 0x560808880801f 0x66422809b1101 0x44401b820f1101 0x237200ec009001e) (w 0x52c10781390cf6 0x21fc246800f0006 0x12459b4027803a 0x123400780031b6a)) (q (w 0x243407d816510fe 0x8fc00181350006 0x9c004800f0d0a 0x6409a819a804f) (w 0xc0138037002a 0x240078685047e 0x207c09a802a804f 0x35cc3fe8a8f019e))) (q (q (w 0xc013810d0212 0x3c020848d0d0a 0x12dc09b40278012 0x34743d484851d4a) (w 0x346c0308cfb08ea 0x1d7c45387c51e06 0x21dc1b280691b9a 0xe7c09c80490432)) (q (w 0x5044ed83a5041e 0x52c442812505d6 0x24007848d0006 0x341f48ed68057) (w 0x1e5c38282a30176 0x4d403b821110ee 0xbac4ed83a5073e 0x7444080150032)))))) (q (q (q (q (q (w 0x9c254803700a6 0x52c342823f0056 0x104246800f0006 0x69c2fc40158012) (w 0x308c251887d182a 0x19fc03c40198276 0x640678d7f18d2 0x3c0a58c9700d6)) (q (w 0x144c09d843d0946 0x3200cc00310fa 0x207200eca6b01fa 0x76459b80278fe2) (w 0x1824468402b8006 0x93c0f782bd05a6 0x8442d385a9049a 0x33413981b1065a))) (q (q (w 0x4ec3a7800f02f6 0x9c402402d8006 0x154016800d00ba 0x1f8c547802b02c6) (w 0x19ec33f86ef003a 0x6421980fb13f2 0x2400780410d0a 0x4ec21e84a310fa)) (q (w 0x6603e80150006 0x27e4021843d0039 0x6600c8896803b 0x9e33d8bc9021d) (w 0xae459806d01d9 0xb6459806d135d 0x74c0b1801d0211 0x6424680030276)))) (q (q (q (w 0x144c013401d802a 0xc004848d10fa 0xe40e383730056 0x123402088cd003a) (w 0x5600a80190012 0x24020810500a5 0xa642e7401d8006 0x3ec01983c3078e)) (q (w 0xdcc0678003001e 0xe40e38373005a 0x233400a80cf003a 0x24020848d0032) (w 0xc254807c802b 0xc00a8939002a 0x560018c19091a 0x224c2da82590fdd))) (q (q (w 0x225a00cc009001e 0x5403280191832 0xe0018009001e 0xa444c4015912a) (w 0x2400a8007001e 0x52003c09d0cfe 0x1e00380090d32 0x56007800900ca)) (q (w 0x1a446968879112d 0x228c238802502ea 0x172405e88951126 0x1400780070b82) (w 0xe0018009002a 0xba2003c5130ed9 0xc4af40098006 0x2e9200ac89f001f))))) (q (q (q (q (w 0xc5aa40198006 0x1f1c55a89e6803b 0x1eca013c691169e 0x139470640298006) (w 0xb61cb8cd28057 0xce00182031051 0x227442181c70525 0xe7c00388f8806f)) (q (w 0xe60048892800f 0xf84093872d0f41 0x18842c982f31712 0x1eb45bd89a3063a) (w 0x2b8a01ec39f0436 0x228437784d90ee2 0x2e2c0cb403f8a92 0x10626c89d915c6))) (q (q (w 0x89402d861705ad 0x1d4c4ff876b166a 0x2ecc5e08bbf19fa 0xd4457f8d231a22) (w 0x9e426c84d716a2 0x1dac16b40438006 0x2941be8d3f162e 0x15542ac851d07fe)) (q (w 0x2d7c13c811b0086 0xb841e18b3d0386 0x7341cf89c71686 0xe7c10d84308087) (w 0x11e001820a808b 0xc2a024c0030d01 0xc07c404b8006 0x14e00181f880a3)))) (q (q (q (w 0xe1a02bc003129d 0xc1c4405d8006 0x186001875680bf 0x2d42031c0030eb9) (w 0xc05740658006 0x1ae00187a680d3 0x3642036c0031011 0xc136406f8006)) (q (w 0x1d600188f480e3 0xcc203bc003082d 0xc08140798006 0x1f6001810a80f7) (w 0x812042c0030405 0xc01040898006 0x23600182da8043 0x2a5a047c00303fd))) (q (q (w 0xc08340938006 0x25e0018148812b 0xb8a001c00301dd 0x188c31089a31896) (w 0x2804348839f0f5a 0x26610d8005004a 0x2b8c1b48379155d 0x1b1204dc2f711f2)) (q (w 0xa1a04ec697097e 0xc74336814d1a5a 0x2c64632409f9346 0xbc41b483590e6e) (w 0x2142051c95b07ea 0x2ae03d80a5989e 0x1ec0e980890d49 0x21409a807100c2))))))) (q (q (q (q (q (q (w 0x22600c889880e3 0x2ff416b805b02b5 0x1c0408d8b130ece 0x9e41b380110ebe) (w 0xe7c4e383c316be 0x16e04a800c8023 0xf1445582d305cd 0x843218af70862)) (q (w 0xcac1088003072e 0x2b600c80790276 0xf1428e87090599 0x194c1b38c070ab2) (w 0x11f44218a41038e 0x1c4044839f1302 0x95c50240af9142 0x12c0b0808f04a6))) (q (q (w 0x185421080cf166e 0x1bbc3bb80dd06c6 0x353c35489a115c6 0x1a7c34884d90076) (w 0x4d41cf86b7015e 0x227400c80850072 0x1ba057c87f1052 0xe3c18e824f006a)) (q (w 0x26c3bb80dd0426 0xec6a786a90036 0xf41cf869109b2 0xee00e88a08037) (w 0x21fc05780390036 0xf603888428037 0x19640de825302c1 0x18542ac80cf0096)))) (q (q (q (w 0x1ddc2f480dd06c6 0x1aa44d08ae30892 0xfc34884d91a9e 0xe435b88a10dde) (w 0x23f201fc085073e 0x19c16686c30796 0x15641bb83670a3a 0x194c60385b9078a)) (q (w 0xf404484db038e 0x4d44c085b5007e 0x34e401c801b073e 0x1fbc41480190036) (w 0x225c43f80190036 0x228403880368037 0xe7c4c086430082 0x150c1f284a4806f))) (q (q (w 0x226c03b860f130a 0x71c09a80191086 0xf141b188a1037a 0xb4c70780450082) (w 0x190c3788037167e 0xe7c4c0801b0d6e 0x21fc41480190072 0x10c43f401b912e)) (q (w 0x6c44b801900d2 0x9e4032401b8072 0x6e00d889e806f 0x1ec534805d00b5) (w 0x234414813b0126 0x2c4401b403d812e 0xf0c5d48c0711f2 0x51c1948397078a))))) (q (q (q (q (w 0x23c13940378042 0x144035804b06be 0x13201fc095001a 0xd8c02f88a10746) (w 0x20a40018093007e 0x1adc0468097007a 0x1e4414403d88fa 0xda46e34037806e)) (q (w 0xec26c8451009a 0x2d3c35b80370a3a 0xde01e80211686 0xca40068049003d) (w 0x25c046814700c2 0x156428e83fe807b 0x12c1d180cf0aaa 0xf0c047801d06c6))) (q (q (w 0xf41948397003e 0xdc034808d028e 0x6c010803908fa 0x2d2c242401b8032) (w 0x27fc0aa8475018a 0x93c12580591a7e 0x225400d8896803f 0x51c195401b801e)) (q (w 0x146c1cf8030806f 0x27ac00d40318036 0xe7c14786b8807f 0xc433d801b1156) (w 0x260c00d80811142 0xc601f801b1142 0x1af201fc86b0035 0x1cac71c8a570f6a)))) (q (q (q (w 0x2f541cd86210836 0x146c2dc856b11f2 0x22aa020c0890d22 0x84053851b027a) (w 0x20a4004887f0a36 0x30445740418082 0x10444680210012 0xc6018801b007e)) (q (w 0x155c21084d11659 0x7343958bb313c2 0xc4348801b0a36 0x1fa018c00f0076) (w 0x1a44395849908a2 0x1a3a020c01b0a36 0x10401088870b8e 0x6400d848d13d6))) (q (q (w 0x214403c84448083 0x28c40558d7b111a 0x123402088af106e 0x302021c01b0a36) (w 0x10402188af039a 0xc400d803f0012 0x2f3c1524031801e 0x146c2e18d8b16d6)) (q (w 0x2f12020c5eb0d22 0x22bc44680438042 0x22a40218886808b 0x10e00c89eb0a36) (w 0x27ac02180410089 0x6c28d803f0012 0x6e44b800f0062 0x2cbc33784771001)))))) (q (q (q (q (q (w 0xc6381806303e2 0x11e4686849307c5 0x4201fc7ff0232 0x27c1e240118382) (w 0x6c2a48b5f0542 0x317c4f3842d073e 0x4ac0b240418d22 0x1162e08dc48087)) (q (w 0x6a024c5b9009d 0x2acc26f404d942e 0x76c09a806d02d2 0x13e00d84ad010a) (w 0x3132005c5070015 0x1460ee80d11a2e 0x3752027c04f1129 0x92c4d18013006a))) (q (q (w 0xafc009c213049e 0xe7c003809b0682 0x1e04485c70076 0x26c289858d0569) (w 0x24c195839711f2 0x4ec03c8b4f0006 0x21fc00d84ad0042 0xec00d84ad000e)) (q (w 0xef40094007809e 0xe0404d80270682 0x2d1400d839f0132 0x13c2e3803b0d22) (w 0x2400388a50112 0x24e403d8c3a8027 0xf0c1e2853d05a2 0x9e00d81db0a92)))) (q (q (q (w 0x9c01ac39700e9 0x4c546802100f2 0x6c2a4804f000e 0x1e414803b0012) (w 0x294009c07b1921 0x2409d8079115e 0x9e00d84ad111a 0x20aa003c0070029)) (q (w 0x2764271804f8012 0x2c42140598bea 0x1c00d80111142 0x6c03988a08017) (w 0x33dc58989f08023 0x31c6ff89a3063a 0x171c1cf856b0436 0x72416889c680b7))) (q (q (w 0x2034299805080bf 0x16c44d805f1142 0x6c00580111126 0xd22005c089000e) (w 0x15ac072830f043a 0x26c1438473013a 0x334c02088ff0146 0x23e4216801b0a92)) (q (w 0x2cf43488c4b15c6 0xe41cf80070112 0x3aac1b48a748023 0x104625863907e6) (w 0x6c2a48ae311fe 0x1a441cf8089000e 0x2c00885b90072 0x285c449400b8112))))) (q (q (q (q (w 0xca401688448023 0x2340048147007a 0xf4421402d90fe 0xec01680e110fe) (w 0x1032016c0070016 0x23fc0e285bf09a6 0x6c008887e8083 0x1740238a3c8023)) (q (w 0x30743a78087001a 0x210c44d880d00c2 0xb441db8de10bd2 0x149c108801f057a) (w 0x1040a3809b072e 0x2d3c5c887630ebe 0x38443f80210f8e 0x6c5a2802d0022))) (q (q (w 0x1a440058089000e 0x284401b40078076 0x171c43f83b1011a 0x64044800b000e) (w 0xaf41324007912a 0x840ac83c500aa 0xc9c1cb832b022a 0x2272005c08d1422)) (q (w 0x10a003c015000e 0x224c0ed84b300fa 0xcc414801b004a 0xd02006c89f000e) (w 0x1c08f839f169a 0x7e43f80118112 0x1c00d802502bd 0x125c031866e805b)))) (q (q (q (w 0x256c6ac875f08ee 0x15ac02485b70372 0x1f1c3488b450022 0x2c44d8089000e) (w 0x34016801f0042 0x21ac003400b913e 0x84c02b8082801b 0xdec1b48067022a)) (q (w 0x317c1a0809b0a42 0x1141cf89e70702 0x2d1400d80250a92 0x22400385c70d22) (w 0x152449a8012803f 0xb6003801b004a 0xb4506803519a1 0x2a3403c80210266))) (q (q (w 0x2441581db003e 0x6c012848d0a92 0x7e003800b001a 0x6e46ac84970061) (w 0x2242e3856b0092 0x1d8c3af80070d22 0xdec58d8bfa805b 0xa454840318ffe)) (q (w 0x26ec3d0803f13fe 0xa63ff87650ebe 0x2d3c3e38031005a 0x6c01280210ffe) (w 0x2242e38691168a 0x4443f8011000e 0x227c005800d003e 0xf0a003c89d001e))))))))) (q (q (q (q (q (w 0x6c47c89a112b2 0x21404a82628017 0x361b1801b095a 0x284467802f08dd) (w 0xd7470681d10bd6 0xf140de80230ace 0xde4289800d05a6 0x2b8c00588f90c3e)) (q (w 0x190c2a48de315a2 0x6c256839f000e 0x1a7c37680150032 0x225435b80070c86) (w 0xde46d6400d8076 0x23e430f861d06d2 0x27641a68de100b2 0x20c441b85eb0b86))) (q (q (w 0xec43f839f001a 0x212a006c019000e 0xde430f861d06aa 0x2c571837b06d2) (w 0xe5c01380ad1a72 0x2409d80030026 0x1c321801b095a 0xe00c8079061a)) (q (w 0x134c30f861d1ba5 0x27641a68de11056 0x17ac2e18059009a 0x22540018831106e) (w 0x3400e86ed1142 0x6400386430d6e 0x282c7084003801e 0xe0436587d30a46)))) (q (q (q (w 0x23e4571861f0c3a 0x6c2a4839f1bc6 0x6401d80070c86 0x241aa88808017) (w 0x362c30f836906f2 0x27b44f1834d1bc2 0x1a440038643110e 0x227c01d800b0032)) (q (w 0x38401e884a8017 0x3600c80091152 0xea438f803d09e1 0x17ac5b580a91b16) (w 0x2b443e389f3001a 0x8400180070012 0x6401d86910016 0x2241aa80388007))) (q (q (w 0xf1c0458369169e 0xc59f82d31aae 0xec0058021000e 0x2254007889f0032) (w 0x1c043a180528007 0x3643580028017 0x2c33580010fbd 0x35642028ba30b02)) (q (w 0x23e41b483790c3e 0x170c4ec8de115c6 0x378c34880030bd6 0x22641cf800d000e) (w 0x8c01540118032 0x147c70783c506d2 0x23e46ab861f0a26 0x442e482d315c6))))) (q (q (q (w 0x1bb4001801b073e 0x3434f80070c86 0x4643f86b70d0a 0x6c01280091151) (w 0x20aa009c0190006 0x66025800900ae 0x370c00080170121 0xedc328845b079e)) (q (w 0x1e543db871911f2 0x2e8c36587631992 0x6c01285490302 0x1a44217837906d2) (w 0x170c001800d0bd6 0x16240054001800e 0x12c00c80cf02b6 0xde4217800103ce))) (q (q (w 0x362c1b1837b06d2 0x17ac2e189d91bc2 0x94003808d0026 0x3434880030036) (w 0x13a000c0110042 0x8a40f3801900f2 0x29e43af80290ea6 0xd8c1bd8369169e)) (q (w 0x1724169808b078e 0x4418680210002 0xc00d8025000e 0x64518015001a) (w 0x227c00080090009 0x1e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2711946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3872,(R u1 Z3 1),(R u1 Z3 1)⟩,Z921,(R u37 Z1907 37),Z2791⟩,⟨⟨(R Z272 u5 5),Z4054,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1083 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z496,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2368,Z3323⟩,⟨Z677,Z1519,(R (R Z2562 u58 58) u178 178),Z3606⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3918,(R u65 Z63 65),(R u65 Z63 65)⟩,Z956,(R u37 Z1959 37),Z2823⟩,⟨⟨Z353,(R (R Z4112 u36 36) u100 100),Z353,Z353⟩,(R u21 Z1142 21),(R (R Z2219 u105 105) u123 123),Z3166⟩,⟨Z528,Z1373,Z2399,Z3418⟩,⟨(R u79 Z751 79),(R u32 Z1562 32),(R (R Z2619 u59 59) u179 179),Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3945,(R u1 Z104 1),(R u1 Z104 1)⟩,Z990,(R u101 Z1997 101),(R Z2856 u117 117)⟩,⟨⟨(R u1 Z415 1),Z4132,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1188,(R u37 Z2281 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z554,Z1440,Z2425,Z3475⟩,⟨(R u32 Z789 32),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2656,Z3746⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4026,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1038,Z2046,Z2911⟩,⟨⟨Z472,Z4162,Z472,Z472⟩,Z1221,Z2345,Z3296⟩,⟨Z612,(R (R Z1496 u89 89) u125 125),Z2483,Z3522⟩,⟨Z816,(R (R Z1787 u33 33) u36 36),(R Z2694 u100 100),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3901,(R u65 Z19 65),(R u65 Z19 65)⟩,Z925,(R u37 Z1912 37),Z2795⟩,⟨⟨Z288,Z4058,Z288,Z288⟩,(R u85 Z1106 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u122 Z3091 122)⟩,⟨Z500,Z1325,Z2373,Z3328⟩,⟨Z687,Z1533,(R (R Z2567 u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3928 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z962 u17 17),(R u37 Z1970 37),(R Z2829 u53 53)⟩,⟨⟨(R Z375 u136 136),Z4116,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1156 85),Z2253,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z538 u15 15),(R (R Z1390 u89 89) u123 123),Z2409,Z3427⟩,⟨(R u79 Z761 79),(R u79 Z1591 79),Z2639,Z3666⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3952,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1001,Z2011,Z2875⟩,⟨⟨(R Z429 u137 137),Z4138,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1194,(R Z2299 u173 173),Z3245⟩,⟨Z558,(R Z1446 u96 96),Z2435,Z3493⟩,⟨(R u32 Z794 32),Z1712,Z2665,Z3752⟩⟩,⟨⟨⟨Z173,Z4033,Z173,Z173⟩,(R u21 Z1044 21),Z2053,(R u57 Z2926 57)⟩,⟨⟨Z476,Z4166,Z476,Z476⟩,(R Z1232 u96 96),Z2351,Z3304⟩,⟨Z616,(R u32 Z1504 32),Z2487,Z3546⟩,⟨Z894,Z1811,Z2753,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3908,(R u1 Z37 1),(R u1 Z37 1)⟩,Z936,(R u101 Z1933 101),(R Z2803 u117 117)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4064,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1112 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨Z504,Z1353,Z2380,Z3357⟩,⟨Z702,Z1545,Z2604,Z3637⟩⟩,⟨⟨⟨Z87,Z3932,Z87,Z87⟩,Z971,(R u37 Z1974 37),Z2838⟩,⟨⟨Z400,Z4122,Z400,Z400⟩,(R u85 Z1167 85),Z2261,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z543 79),Z1423,Z2414,Z3443⟩,⟨(R u79 Z766 79),Z1597,(R (R Z2644 u113 113) u123 123),Z3691⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3958,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1015 u28 28) u148 148),Z2025,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z460,Z4144,Z460,Z460⟩,(R u32 Z1199 32),Z2332,(R (R Z3259 u123 123) u125 125)⟩,⟨Z570,(R u21 Z1456 21),Z2450,Z3500⟩,⟨(R Z799 u15 15),(R (R Z1735 u33 33) u36 36),Z2677,Z3756⟩⟩,⟨⟨⟨Z181,Z4040,Z181,Z181⟩,(R u85 Z1060 85),(R u57 Z2067 57),(R u122 (R u121 Z2973 121) 122)⟩,⟨Z480,(R u57 Z1248 57),Z2355,(R Z3315 u96 96)⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 Z1511 32),Z2544,Z3559⟩,⟨Z899,(R u37 Z1875 37),Z2767,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3914,(R u1 Z43 1),(R u1 Z43 1)⟩,Z944,(R u101 Z1939 101),Z2812⟩,⟨⟨(R u79 Z334 79),(R (R Z4106 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1131 21),Z2201,(R u57 Z3118 57)⟩,⟨Z516,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2387,Z3388⟩,⟨Z719,(R u32 Z1554 32),Z2613,Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3938,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z983 u81 81),(R u101 Z1987 101),Z2849⟩,⟨⟨Z405,Z4126,Z405,Z405⟩,(R u85 Z1171 85),(R Z2273 u100 100),Z3225⟩,⟨Z547,Z1430,(R u79 Z2418 79),Z3469⟩,⟨(R u79 Z774 79),(R u32 Z1609 32),Z2649,Z3697⟩⟩,⟨⟨⟨Z149,Z4018,Z149,Z149⟩,Z1033,(R Z2032 u36 36),Z2907⟩,⟨⟨Z466,Z4150,Z466,Z466⟩,Z1214,Z2341,Z3291⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1470 u157 157),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3506⟩,⟨(R u79 Z808 79),Z1765,Z2684,Z3769⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4046,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u21 Z1078 21),(R u57 Z2080 57),(R u122 (R u121 Z2977 121) 122)⟩,⟨Z488,Z1288,Z2362,Z3319⟩,⟨(R u79 Z648 79),(R u32 Z1515 32),Z2551,Z3599⟩,⟨(R Z904 u17 17),(R u101 Z1895 101),(R Z2776 u53 53),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3895,(R u1 Z5 1),(R u1 Z5 1)⟩,Z922,(R u37 Z1908 37),Z2792⟩,⟨⟨Z284,Z4055,Z284,Z284⟩,(R u21 Z1085 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z497,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2369,Z3325⟩,⟨Z681,Z1520,(R (R Z2563 u58 58) u178 178),Z3608⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3922,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z957 u17 17),(R u37 Z1960 37),Z2824⟩,⟨⟨Z370,(R (R Z4113 u36 36) u100 100),Z370,Z370⟩,(R u21 Z1143 21),(R (R Z2220 u105 105) u123 123),Z3167⟩,⟨Z532,Z1375,(R Z2404 u15 15),Z3420⟩,⟨(R u79 Z756 79),Z1566,Z2626,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3949 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,Z992,(R u101 Z1998 101),Z2859⟩,⟨⟨(R u1 Z417 1),Z4133,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1190 32),(R u37 Z2284 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z555 79),(R Z1442 u96 96),(R u79 Z2426 79),Z3488⟩,⟨Z790,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2658,Z3747⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4027,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1039,Z2047,(R u57 Z2923 57)⟩,⟨⟨Z473,Z4163,Z473,Z473⟩,Z1224,Z2346,Z3298⟩,⟨Z613,Z1500,Z2484,Z3524⟩,⟨Z818,(R (R Z1788 u33 33) u36 36),(R Z2697 u100 100),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,(R u37 Z1913 37),Z2799⟩,⟨⟨Z290,Z4061,Z290,Z290⟩,(R u85 Z1108 85),(R Z2165 u105 105),(R u122 Z3093 122)⟩,⟨Z501,(R Z1335 u89 89),Z2374,Z3351⟩,⟨Z690,Z1536,(R Z2590 u113 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3929,(R u65 Z68 65),(R u65 Z68 65)⟩,Z967,(R u37 Z1971 37),(R Z2830 u53 53)⟩,⟨⟨(R Z376 u136 136),Z4117,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1158 85),Z2255,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z539 79),(R (R Z1391 u89 89) u123 123),Z2411,Z3428⟩,⟨(R u79 Z763 79),Z1592,(R (R Z2641 u113 113) u123 123),Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3953,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1011 u28 28) u148 148),Z2019,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u65 Z434 65),Z4139,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1195,(R (R Z2325 u105 105) u125 125),Z3246⟩,⟨Z565,Z1447,Z2437,Z3495⟩,⟨Z795,Z1729,Z2669,Z3753⟩⟩,⟨⟨⟨Z175,Z4034,Z175,Z175⟩,(R u21 Z1046 21),Z2057,(R u57 Z2927 57)⟩,⟨⟨Z477,Z4167,Z477,Z477⟩,(R u57 Z1239 57),Z2352,Z3307⟩,⟨Z617,Z1506,(R u57 Z2490 57),Z3550⟩,⟨Z896,(R (R Z1813 u97 97) u100 100),Z2764,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3909,(R u1 Z38 1),(R u1 Z38 1)⟩,Z941,(R u101 Z1934 101),(R Z2804 u117 117)⟩,⟨⟨(R u79 Z331 79),(R (R Z4103 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1128,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨Z510,Z1355,Z2382,Z3359⟩,⟨Z705,Z1546,Z2606,Z3639⟩⟩,⟨⟨⟨Z88,Z3933,Z88,Z88⟩,Z972,(R Z1983 u167 167),Z2839⟩,⟨⟨Z401,Z4123,Z401,Z401⟩,(R u85 Z1168 85),Z2262,(R u122 Z3196 122)⟩,⟨(R u79 Z544 79),Z1424,(R u79 Z2415 79),Z3445⟩,⟨(R u79 Z771 79),(R u79 Z1598 79),(R (R Z2646 u113 113) u123 123),Z3692⟩⟩,⟨⟨⟨Z139,Z3959,Z139,Z139⟩,Z1027,Z2026,Z2888⟩,⟨⟨Z462,Z4145,Z462,Z462⟩,(R u32 Z1200 32),Z2335,(R (R Z3260 u123 123) u125 125)⟩,⟨Z576,(R u21 Z1458 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3501⟩,⟨(R u79 Z804 79),Z1755,Z2678,Z3757⟩⟩,⟨⟨⟨Z184,Z4041,Z184,Z184⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2070 57),(R u122 (R u121 Z2974 121) 122)⟩,⟨Z481,(R u57 Z1251 57),Z2356,(R Z3316 u96 96)⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1512 32),Z2545,Z3560⟩,⟨Z900,(R u37 Z1879 37),Z2768,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3915,(R u1 Z44 1),(R u1 Z44 1)⟩,Z945,(R u101 Z1941 101),Z2813⟩,⟨⟨(R u79 Z335 79),(R (R Z4107 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1133 21),Z2205,(R u57 Z3124 57)⟩,⟨Z520,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2388,Z3412⟩,⟨Z720,(R u32 Z1557 32),(R (R Z2615 u59 59) u179 179),Z3645⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3939,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z985 u81 81),(R u101 Z1988 101),Z2850⟩,⟨⟨Z406,Z4129,Z406,Z406⟩,Z1180,(R Z2274 u100 100),Z3226⟩,⟨Z548,Z1434,Z2420,Z3470⟩,⟨(R u79 Z775 79),(R u32 Z1614 32),Z2651,Z3742⟩⟩,⟨⟨⟨Z152,(R (R Z4022 u36 36) u100 100),Z152,Z152⟩,Z1035,(R Z2033 u36 36),Z2908⟩,⟨⟨Z469,Z4151,Z469,Z469⟩,Z1215,Z2342,Z3292⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1475 85),Z2478,Z3517⟩,⟨(R u79 Z810 79),Z1782,Z2686,Z3773⟩⟩,⟨⟨⟨Z247,Z4048,Z247,Z247⟩,(R u21 Z1080 21),(R Z2086 u33 33),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z489,Z1294,Z2365,Z3320⟩,⟨(R u79 Z656 79),(R u32 Z1516 32),Z2553,Z3602⟩,⟨(R Z906 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2777 u53 53),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3896,(R u1 Z9 1),(R u1 Z9 1)⟩,Z923,(R u37 Z1910 37),Z2793⟩,⟨⟨Z285,Z4056,Z285,Z285⟩,(R Z1102 u150 150),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3052⟩,⟨Z498,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2370,Z3326⟩,⟨Z683,Z1525,(R (R Z2565 u58 58) u178 178),Z3610⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3923,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z959 u17 17),(R u37 Z1961 37),Z2825⟩,⟨⟨Z372,Z4114,Z372,Z372⟩,(R u21 Z1144 21),(R (R Z2222 u105 105) u123 123),Z3168⟩,⟨(R Z533 u15 15),(R Z1388 u89 89),(R Z2406 u15 15),Z3424⟩,⟨(R u79 Z757 79),Z1571,Z2627,Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3950,(R u65 Z117 65),(R u65 Z117 65)⟩,Z993,(R u101 Z2000 101),Z2862⟩,⟨⟨(R u1 Z420 1),Z4134,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1191 32),(R u37 Z2287 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z556 79),(R Z1443 u96 96),(R u79 Z2427 79),Z3489⟩,⟨(R u32 Z791 32),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2660,Z3749⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4030,(R Z165 u36 36),(R Z165 u36 36)⟩,Z1040,Z2051,(R u57 Z2924 57)⟩,⟨⟨Z474,Z4164,Z474,Z474⟩,Z1227,Z2347,Z3301⟩,⟨Z614,(R u32 Z1501 32),Z2485,Z3525⟩,⟨Z821,Z1808,(R Z2698 u100 100),Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3906 u36 36) u100 100),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z932 u81 81),(R u37 Z1914 37),(R Z2801 u117 117)⟩,⟨⟨Z291,Z4062,Z291,Z291⟩,(R u85 Z1110 85),Z2170,Z3095⟩,⟨Z502,Z1341,Z2375,Z3352⟩,⟨(R Z692 u142 142),Z1543,Z2594,Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3930,(R u65 Z69 65),(R u65 Z69 65)⟩,Z969,(R u37 Z1972 37),(R Z2832 u53 53)⟩,⟨⟨(R Z377 u136 136),Z4120,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1159 85),Z2256,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z541,(R (R Z1393 u89 89) u123 123),(R u79 Z2412 79),Z3430⟩,⟨(R u79 Z764 79),(R u79 Z1595 79),(R (R Z2642 u113 113) u123 123),Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3954,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1013 u28 28) u148 148),Z2020,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4140,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u32 Z1196 32),Z2329,Z3257⟩,⟨Z566,(R u21 Z1449 21),Z2439,Z3496⟩,⟨(R u32 Z796 32),Z1732,Z2674,Z3754⟩⟩,⟨⟨⟨Z178,(R (R Z4038 u36 36) u100 100),Z178,Z178⟩,(R u21 Z1050 21),(R Z2058 u100 100),(R u57 Z2928 57)⟩,⟨Z478,(R u57 Z1242 57),Z2353,(R Z3312 u96 96)⟩,⟨(R (R Z639 u5 5) u15 15),Z1507,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3555⟩,⟨Z897,(R (R Z1814 u97 97) u100 100),Z2765,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3910,(R u1 Z39 1),(R u1 Z39 1)⟩,Z942,(R u101 Z1936 101),Z2806⟩,⟨⟨Z332,(R (R Z4104 u36 36) u100 100),Z332,Z332⟩,Z1129,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨Z512,Z1358,Z2383,Z3375⟩,⟨Z714,(R Z1548 u96 96),Z2607,Z3641⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3936,(R u1 Z90 1),(R u1 Z90 1)⟩,Z980,(R u101 Z1985 101),Z2840⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,(R u85 Z1169 85),Z2268,(R Z3208 u125 125)⟩,⟨(R u79 Z545 79),Z1428,Z2416,Z3447⟩,⟨(R u79 Z772 79),(R u79 Z1599 79),Z2647,Z3694⟩⟩,⟨⟨⟨Z141,Z3960,Z141,Z141⟩,Z1030,Z2027,Z2894⟩,⟨⟨Z463,Z4146,Z463,Z463⟩,(R u32 Z1202 32),Z2336,(R Z3261 u125 125)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1461 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3503⟩,⟨(R u79 Z805 79),Z1756,Z2680,Z3765⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4042,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1076,(R u57 Z2074 57),(R u122 (R u121 Z2975 121) 122)⟩,⟨Z484,(R u57 Z1254 57),Z2358,Z3317⟩,⟨(R u79 Z645 79),(R u32 Z1513 32),Z2547,Z3561⟩,⟨Z901,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2770,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3916,(R u1 Z45 1),(R u1 Z45 1)⟩,Z946,Z1957,Z2814⟩,⟨⟨(R u79 Z346 79),(R (R Z4110 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1140 21),(R (R Z2217 u105 105) u123 123),(R Z3129 u53 53)⟩,⟨Z521,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2390,Z3415⟩,⟨Z721,(R u32 Z1558 32),(R (R Z2616 u59 59) u179 179),Z3647⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3943,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z988 u81 81),(R u101 Z1995 101),Z2852⟩,⟨⟨(R u1 Z408 1),Z4130,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,(R Z2275 u100 100),Z3227⟩,⟨(R u79 Z550 79),Z1435,(R u79 Z2421 79),Z3471⟩,⟨Z777,(R u32 Z1620 32),Z2652,Z3743⟩⟩,⟨⟨⟨Z155,Z4023,Z155,Z155⟩,Z1036,(R Z2034 u36 36),Z2909⟩,⟨⟨Z470,Z4152,Z470,Z470⟩,Z1218,Z2343,Z3293⟩,⟨Z606,(R u85 Z1481 85),Z2480,Z3519⟩,⟨(R u79 Z812 79),Z1784,Z2688,Z3774⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4049,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u21 Z1081 21),Z2117,(R u122 (R u121 Z2979 121) 122)⟩,⟨Z491,Z1296,Z2366,Z3321⟩,⟨Z671,Z1517,Z2557,Z3603⟩,⟨(R Z908 u17 17),Z1905,(R Z2778 u53 53),Z3870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3900,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z924,(R u37 Z1911 37),Z2794⟩,⟨⟨Z287,Z4057,Z287,Z287⟩,(R u85 Z1103 85),(R (R Z2142 u58 58) u170 170),(R u122 Z3090 122)⟩,⟨Z499,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2371,Z3327⟩,⟨Z684,Z1532,(R (R Z2566 u58 58) u178 178),Z3612⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3924,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z960 u17 17),(R u37 Z1969 37),(R Z2827 u53 53)⟩,⟨⟨(R Z374 u136 136),Z4115,(R Z374 u136 136),(R Z374 u136 136)⟩,(R Z1154 u151 151),Z2250,Z3178⟩,⟨(R Z534 u15 15),(R (R Z1389 u89 89) u123 123),(R Z2408 u15 15),Z3425⟩,⟨(R u79 Z760 79),(R Z1579 u15 15),Z2630,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3951,(R u65 Z118 65),(R u65 Z118 65)⟩,Z995,Z2009,Z2863⟩,⟨⟨(R u1 Z421 1),Z4137,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1193 32),(R u37 Z2290 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z557 79),(R Z1445 u96 96),(R u79 Z2428 79),Z3491⟩,⟨(R u32 Z793 32),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2662,Z3750⟩⟩,⟨⟨⟨Z172,Z4032,Z172,Z172⟩,Z1041,Z2052,(R u57 Z2925 57)⟩,⟨⟨Z475,Z4165,Z475,Z475⟩,(R Z1230 u96 96),Z2348,Z3302⟩,⟨Z615,(R u32 Z1503 32),Z2486,Z3545⟩,⟨Z883,Z1809,(R Z2699 u100 100),Z3816⟩⟩⟩,⟨⟨⟨⟨Z35,Z3907,Z35,Z35⟩,(R Z934 u81 81),(R u101 Z1932 101),(R Z2802 u117 117)⟩,⟨⟨Z293,Z4063,Z293,Z293⟩,(R u85 Z1111 85),Z2188,(R Z3103 u123 123)⟩,⟨Z503,Z1352,Z2376,Z3353⟩,⟨(R Z695 u142 142),Z1544,Z2600,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3931,(R u65 Z70 65),(R u65 Z70 65)⟩,Z970,(R u37 Z1973 37),Z2837⟩,⟨⟨Z382,Z4121,Z382,Z382⟩,(R u85 Z1166 85),Z2259,(R (R Z3183 u58 58) u190 190)⟩,⟨Z542,Z1422,Z2413,Z3441⟩,⟨(R u79 Z765 79),(R u79 Z1596 79),(R Z2643 u113 113),Z3690⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3957,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1014 u28 28) u148 148),Z2021,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z459,Z4141,Z459,Z459⟩,(R u32 Z1197 32),Z2330,(R (R Z3258 u123 123) u125 125)⟩,⟨Z567,(R u21 Z1452 21),Z2444,Z3498⟩,⟨(R u32 Z797 32),(R (R Z1734 u33 33) u36 36),Z2675,Z3755⟩⟩,⟨⟨⟨Z179,Z4039,Z179,Z179⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2060 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z479,(R u57 Z1245 57),Z2354,(R Z3313 u96 96)⟩,⟨(R (R Z640 u5 5) u15 15),Z1510,Z2541,Z3557⟩,⟨Z898,(R u37 Z1873 37),Z2766,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3911,(R u1 Z42 1),(R u1 Z42 1)⟩,Z943,(R u101 Z1938 101),Z2811⟩,⟨⟨Z333,(R (R Z4105 u36 36) u100 100),Z333,Z333⟩,(R u21 Z1130 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨Z515,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2385,Z3378⟩,⟨Z718,Z1553,Z2610,Z3642⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3937,(R u1 Z91 1),(R u1 Z91 1)⟩,Z982,(R u101 Z1986 101),Z2841⟩,⟨⟨Z404,Z4125,Z404,Z404⟩,(R u85 Z1170 85),(R Z2270 u100 100),Z3211⟩,⟨Z546,Z1429,(R u79 Z2417 79),Z3449⟩,⟨(R u79 Z773 79),(R u32 Z1608 32),Z2648,Z3696⟩⟩,⟨⟨⟨Z146,Z4017,Z146,Z146⟩,Z1031,Z2031,Z2906⟩,⟨⟨Z465,Z4147,Z465,Z465⟩,Z1205,Z2340,(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1462 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3505⟩,⟨(R u79 Z807 79),(R (R Z1760 u97 97) u100 100),Z2682,Z3767⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4043,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u21 Z1077 21),(R u57 Z2076 57),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z486,(R Z1256 u17 17),Z2359,Z3318⟩,⟨(R u79 Z647 79),(R u32 Z1514 32),Z2548,Z3598⟩,⟨Z903,(R u101 Z1889 101),Z2771,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3917,(R u65 Z62 65),(R u65 Z62 65)⟩,Z954,Z1958,Z2815⟩,⟨⟨(R Z349 u69 69),(R (R Z4111 u36 36) u100 100),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1141 21),(R Z2218 u105 105),Z3158⟩,⟨Z522,Z1372,Z2394,Z3417⟩,⟨Z723,(R u32 Z1560 32),(R (R Z2618 u59 59) u179 179),Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3944,(R u1 Z103 1),(R u1 Z103 1)⟩,Z989,(R u101 Z1996 101),(R Z2855 u117 117)⟩,⟨⟨(R u1 Z414 1),Z4131,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u32 Z1187 32),(R u37 Z2278 37),Z3231⟩,⟨(R u79 Z551 79),Z1436,(R u79 Z2424 79),Z3473⟩,⟨Z788,(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2654,Z3745⟩⟩,⟨⟨⟨Z158,Z4025,Z158,Z158⟩,Z1037,Z2045,Z2910⟩,⟨⟨Z471,Z4153,Z471,Z471⟩,Z1220,Z2344,Z3295⟩,⟨Z607,(R u85 Z1487 85),Z2482,Z3521⟩,⟨Z814,Z1785,Z2691,Z3794⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4053 u36 36) u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1082 21),Z2135,(R u122 (R u121 Z2980 121) 122)⟩,⟨Z492,Z1305,Z2367,Z3322⟩,⟨Z672,Z1518,Z2560,Z3604⟩,⟨Z920,(R u37 Z1906 37),Z2790,Z3871⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
