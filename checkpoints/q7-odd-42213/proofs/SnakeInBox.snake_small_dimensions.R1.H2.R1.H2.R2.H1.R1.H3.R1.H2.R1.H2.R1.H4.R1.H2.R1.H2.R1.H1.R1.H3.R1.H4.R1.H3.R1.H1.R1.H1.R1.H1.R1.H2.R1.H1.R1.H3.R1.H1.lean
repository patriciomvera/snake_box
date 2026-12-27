import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2751260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107462768) (lf 57349) (lf 57349)) (lf 97318121824393) (lf 7449731087) (lf 16980599003)) (node (node (lf 112710479093893) (lf 1638507) (lf 112710479093893) (lf 112710479093893)) (lf 7583703081) (lf 15101141145) (lf 3473689)) (node (lf 17044108140563) (lf 16845873339) (lf 1603340847951945764) (lf 3260753)) (node (lf 122606218076303) (lf 125908377247941) (lf 132507057823917) (lf 125353990062096))) (node (node (node (lf 872488965) (lf 138549740404776) (lf 872488965) (lf 872488965)) (lf 1417379) (lf 12396716465226540220432) (lf 1153060609606779068)) (node (node (lf 97316511015053) (lf 125358687682646) (lf 97316511015053) (lf 97316511015053)) (lf 12282388627) (lf 53332555817045) (lf 3408169)) (node (lf 100615985488007) (lf 68723570810925) (lf 1071983720075411622) (lf 3318163)) (node (lf 1351717) (lf 7896134315035445444742) (lf 69826438094895) (lf 125354526933016))) (node (node (node (lf 1543626759) (lf 125356540198966) (lf 1543626759) (lf 1543626759)) (lf 11879686309) (lf 8043744303020015894674) (lf 3252619)) (node (node (lf 10403111059) (lf 131956697071716) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 9298167940976811344076) (lf 3473717)) (node (lf 10404369013426366930962) (lf 4228309039) (lf 132506789404873) (lf 3342701)) (node (lf 125906229502117) (lf 1794253) (lf 132507192107185) (lf 125354795368476))) (node (node (node (lf 9740061023700435124228) (lf 15302418532) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040468655) (lf 14967038151) (lf 3326221)) (node (node (lf 29139004465157) (lf 138554572243056) (lf 29139004465157) (lf 29139004465157)) (lf 101717107974297) (lf 1008928926708973774) (lf 3547567)) (node (lf 8117414157133615939724) (lf 21475328048) (lf 1941739) (lf 3187075)) (node (lf 127005875364007) (lf 14027432133) (lf 1728691) (lf 12080930868)))) (node (node (node (node (lf 9518817198302440767492) (lf 1032227) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 16040730831) (lf 2072701)) (node (node (lf 87420906365063) (lf 16913072252) (lf 87420906365063) (lf 87420906365063)) (lf 132503030849681) (lf 1117015867118911640) (lf 3277083)) (node (lf 47830836387863) (lf 16845856923) (lf 1062977070778040484) (lf 3391829)) (node (lf 8191210140627843104918) (lf 8412634141899923931268) (lf 139104127590605) (lf 9664708624))) (node (node (node (lf 4630814725) (lf 13423247412) (lf 4630814725) (lf 4630814725)) (lf 1925295) (lf 132505178579145) (lf 1720444884026638398)) (node (node (lf 7674566190327676371080) (lf 131955757547606) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 169328347742228) (lf 68725987057749) (lf 3522857)) (node (lf 7896026202252887867526) (lf 139100906021045) (lf 62129454243881) (lf 3473761)) (node (lf 55528088969221) (lf 13490512009) (lf 131407143362735) (lf 138548666662936))) (node (node (node (lf 13355786375) (lf 131953610063926) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 186923151433748) (lf 3326211)) (node (node (lf 7748434236364146507923) (lf 15772467302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105015777091751) (lf 53332690034775) (lf 3277117)) (node (lf 120407194837147) (lf 8523341855) (lf 128108608430249) (lf 3441009)) (node (lf 8412526040113757855906) (lf 1925327) (lf 141303419117745) (lf 136349911810076))) (node (node (node (lf 110510650499205) (lf 16107724912) (lf 110510650499205) (lf 110510650499205)) (lf 12819226767) (lf 14430150857) (lf 3490065)) (node (node (lf 99516071190675) (lf 16912466044) (lf 99516071190675) (lf 99516071190675)) (lf 136901614297241) (lf 1585320401457348688) (lf 3342661)) (node (lf 34636696870935) (lf 1630403) (lf 1941613) (lf 3441021)) (node (lf 1384489) (lf 14832738501) (lf 991319) (lf 1638435)))) (node (node (node (node (lf 1597573) (lf 13087604776) (lf 1597573) (lf 1597573)) (lf 385069) (lf 16040714383) (lf 208915598639164)) (node (node (lf 113810124972175) (lf 126458065109076) (lf 113810124972175) (lf 113810124972175)) (lf 132503030800529) (lf 14832853203) (lf 3359007)) (node (lf 84023517546408279781031942) (lf 4094124061) (lf 128108608413863) (lf 3539285)) (node (lf 88521357631633) (lf 12027736546106338197510) (lf 9298240007368015970476) (lf 92369177608216))) (node (node (node (lf 11074117765) (lf 136351522422836) (lf 11074117765) (lf 11074117765)) (lf 3288703013) (lf 8855446076609906966728) (lf 141304157634784)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103916265447589) (lf 68725718556749) (lf 3260715)) (node (lf 1261021641035644936) (lf 139100905971869) (lf 66528037642281) (lf 3391845)) (node (lf 88255274414894044026257412) (lf 630851) (lf 62129856946257) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 1638467) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488437388) (lf 14832804037) (lf 3482023)) (node (node (lf 29139004465171) (lf 15436071014) (lf 29139004465171) (lf 29139004465171)) (lf 100617327796375) (lf 69825498701911) (lf 3277119)) (node (lf 51129237069845) (lf 105015642808479) (lf 136904835899593) (lf 3539313)) (node (lf 1368103) (lf 5436448837) (lf 9445818464107209818288) (lf 116558836432926))) (node (node (node (lf 7379454317793297612932) (lf 16913031292) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1450033) (lf 16711950551) (lf 3211543)) (node (lf 99516071190661) (lf 833265998702641304) (lf 15504023779) (lf 3244363)) (node (lf 52231030431767) (lf 55531042086981) (lf 68727060930605) (lf 3359103)) (node (lf 10920688686960707141640) (lf 15906480269) (lf 1040439) (lf 14362001443)))) (node (node (node (node (lf 1335443) (lf 125355600674856) (lf 1335443) (lf 1335443)) (lf 876591) (lf 53331750412305) (lf 139105067180221)) (node (node (lf 44533509398537) (lf 136353669906516) (lf 44533509398537) (lf 44533509398537)) (lf 12282405043) (lf 14698569883) (lf 3227943)) (node (lf 118209782161559) (lf 8389107765) (lf 1071984270166999238) (lf 3277149)) (node (lf 1351843) (lf 118210990497927) (lf 69826572574799) (lf 13423018008))) (node (node (node (lf 13221798021) (lf 13423263798) (lf 13221798021) (lf 13221798021)) (lf 4094009381) (lf 14295916691) (lf 3187075)) (node (node (lf 1812127763) (lf 138553498501216) (lf 1812127763) (lf 1812127763)) (lf 846777897163571348) (lf 139103322218709) (lf 3211569)) (node (lf 153933305774088) (lf 1564735) (lf 136904835916005) (lf 3342697)) (node (lf 99517145063557) (lf 876623) (lf 13577312605488510795824) (lf 13423050780))) (node (node (node (lf 22541666164743) (lf 14362001475) (lf 22541666164743) (lf 22541666164743)) (lf 7449600047) (lf 6376054807) (lf 3178761)) (node (node (lf 46731190542357) (lf 16913358972) (lf 46731190542357) (lf 46731190542357)) (lf 828762948696850582) (lf 69825498701855) (lf 3440961)) (node (lf 10478164998020038557708) (lf 175926021685296) (lf 132506789159081) (lf 3449251)) (node (lf 127005338443943) (lf 6241755205) (lf 2056403) (lf 136350046027806))) (node (node (node (lf 86321394720901) (lf 14362935382) (lf 86321394720901) (lf 86321394720901)) (lf 3288703017) (lf 16711950549) (lf 3326231)) (node (lf 117110136283269) (lf 4228358203) (lf 59930430971941) (lf 3359055)) (node (lf 10551960982613777367054) (lf 125907840344261) (lf 110016824881924623630434348) (lf 92368640737296)) (node (lf 10920940892388331913224) (lf 6376005711) (lf 2039929) (lf 15302156388))))) (node (node (node (node (node (lf 155653) (lf 16643981347) (lf 155653) (lf 155653)) (lf 128104984289447) (lf 100949364644900102929432590) (lf 16980598971)) (node (node (lf 1171471) (lf 1925320) (lf 1171471) (lf 1171471)) (lf 7583703057) (lf 16711950489) (lf 3490073)) (node (lf 30238247673875) (lf 12819325107) (lf 1603338648727093284) (lf 3293521)) (node (lf 105014031999119) (lf 125907840311429) (lf 139104396091597) (lf 131951059927056))) (node (node (node (lf 2483101701) (lf 11275321384) (lf 2483101701) (lf 2483101701)) (lf 1532077) (lf 132505178595529) (lf 1139548160517701820)) (node (node (lf 114910844559503) (lf 126458199326806) (lf 114910844559503) (lf 114910844559503)) (lf 1482805) (lf 68725987057755) (lf 3424553)) (node (lf 118209782210711) (lf 68723570810909) (lf 1908841) (lf 3375457)) (node (lf 29140078370853) (lf 8486466157489704943750) (lf 110620845065368920025317422) (lf 126454038577176))) (node (node (node (lf 2617434119) (lf 126456051843126) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 1744981) (lf 3260675)) (node (node (lf 12013723795) (lf 136354743648356) (lf 12013723795) (lf 12013723795)) (lf 34638307581975) (lf 8265136760400524181660) (lf 3506485)) (node (lf 10404369013426501148690) (lf 8523341879) (lf 132506789404841) (lf 3211631)) (node (lf 125905692565637) (lf 1925325) (lf 141303419363537) (lf 126454307012636))) (node (node (node (lf 110510650499207) (lf 15435874371) (lf 110510650499207) (lf 110510650499207)) (lf 12819226791) (lf 14967038103) (lf 3211535)) (node (node (lf 46732801187861) (lf 16107159664) (lf 46732801187861) (lf 46732801187861)) (lf 136901614297269) (lf 1008928926708908190) (lf 3178821)) (node (lf 8117414155484147122316) (lf 565315) (lf 1958123) (lf 3219847)) (node (lf 127005875298439) (lf 14832771277) (lf 137454121795762) (lf 12215148598)))) (node (node (node (node (lf 1106053) (lf 1335422) (lf 1106053) (lf 1106053)) (lf 8560118005452542083208) (lf 14966972615) (lf 68726792364093)) (node (node (lf 96216999387271) (lf 1638526) (lf 96216999387271) (lf 96216999387271)) (lf 97318390276241) (lf 1794139) (lf 3326235)) (node (lf 30238247673863) (lf 9224227824150620029082) (lf 1044961022799544484) (lf 3424597)) (node (lf 8191210140627843072142) (lf 8412670172895966150788) (lf 139104127590573) (lf 85772107743256))) (node (node (node (lf 10000343173) (lf 117659824472116) (lf 10000343173) (lf 10000343173)) (lf 1532067) (lf 114912724066449) (lf 141304224751857)) (node (node (lf 7674638247921714299016) (lf 136353804124246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387141674136010772) (lf 53332555767837) (lf 3162411)) (node (lf 1253401) (lf 139100906021021) (lf 66528037642341) (lf 3490145)) (node (lf 29140078338053) (lf 14027399365) (lf 1080995317913600174) (lf 10201579544))) (node (node (node (lf 11208351879) (lf 136351656640566) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 186922681532436) (lf 3350935)) (node (node (lf 1220629) (lf 131956831289446) (lf 1220629) (lf 1220629)) (lf 105015777091735) (lf 69825498701915) (lf 3326269)) (node (lf 120407060603027) (lf 69823216607263) (lf 136905372803301) (lf 3457393)) (node (lf 8412490009117514285188) (lf 1794243) (lf 9445818464107210014928) (lf 138548935098396))) (node (node (node (lf 92919001325701) (lf 16643981379) (lf 92919001325701) (lf 92919001325701)) (lf 16040583343) (lf 16711868629) (lf 3522833)) (node (lf 99516339626131) (lf 101716973658265) (lf 193520556818524) (lf 3227975)) (node (lf 52231030431771) (lf 1728707) (lf 68727060930661) (lf 3473789)) (node (lf 26940786663433) (lf 15906480325) (lf 991287) (lf 1638563)))) (node (node (node (node (lf 1204359) (lf 13423149096) (lf 1204359) (lf 1204359)) (lf 483373) (lf 8781650092566125265038) (lf 1711436585126035516)) (node (node (lf 927837190414786694) (lf 14227955796) (lf 927837190414786694) (lf 927837190414786694)) (lf 797232803100295312) (lf 14832853147) (lf 3522847)) (node (lf 100615582834835) (lf 8389107771) (lf 131407143526599) (lf 3359063)) (node (lf 123705863938193) (lf 118211393167559) (lf 9298226494919463764140) (lf 100065759117336))) (node (node (node (lf 13221601413) (lf 12080627764) (lf 13221601413) (lf 13221601413)) (lf 4094042157) (lf 8265082710607389065360) (lf 141304157569248)) (node (node (lf 1204243) (lf 15772418144) (lf 1204243) (lf 1204243)) (lf 101716973625493) (lf 68725718556701) (lf 3309867)) (node (lf 153933305790484) (lf 139100905906333) (lf 13282196226605860044900) (lf 3424613)) (node (lf 99517413531813) (lf 745549) (lf 62129856913489) (lf 98966515908636))) (node (node (node (lf 13356032135) (lf 1638595) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 14295802005) (lf 3514795)) (node (node (lf 46732801122323) (lf 16643981419) (lf 46732801122323) (lf 46732801122323)) (lf 105015642742935) (lf 53332690001951) (lf 3350935)) (node (lf 10478020865789331144716) (lf 105015844126878) (lf 136904835899561) (lf 3252619)) (node (lf 25841275035655) (lf 6241787981) (lf 9445818464106941382832) (lf 117658348077086))) (node (node (node (lf 15944059559941) (lf 1032259) (lf 15944059559941) (lf 15944059559941)) (lf 3288719401) (lf 16711868617) (lf 3227927)) (node (lf 117110136316053) (lf 1116994424628641944) (lf 8634112179769926238370) (lf 3260747)) (node (lf 10551960965571011592206) (lf 55531042021381) (lf 68726792429645) (lf 3383707)) (node (lf 10920940892388331929636) (lf 8707854109071898083468) (lf 843863) (lf 14362632278)))) (node (node (node (node (lf 1597587) (lf 126455112319016) (lf 1597587) (lf 1597587)) (lf 876603) (lf 62128917192781) (lf 141304224653501)) (node (node (lf 10035244958226898321416) (lf 138552693194836) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12550840499) (lf 16846119067) (lf 3260711)) (node (lf 100615985488019) (lf 4094009373) (lf 1071984270166999206) (lf 3293533)) (node (lf 1368227) (lf 127007083520135) (lf 69826572574767) (lf 116558433779736))) (node (node (node (lf 7231862348606289805445) (lf 116560447045686) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094009357) (lf 14698602707) (lf 3195139)) (node (node (lf 10134659219) (lf 15033417824) (lf 10134659219) (lf 10134659219)) (lf 828761849185206420) (lf 139103322218653) (lf 3375413)) (node (lf 10268893333) (lf 4228341815) (lf 128108608659657) (lf 3178861)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 13577312605488242360368) (lf 116558702215196))) (node (node (node (lf 13745036271621) (lf 14362894422) (lf 13745036271621) (lf 13745036271621)) (lf 11879702695) (lf 1540282755446259734) (lf 3293449)) (node (node (lf 29138736029701) (lf 1032299) (lf 29138736029701) (lf 29138736029701)) (lf 855785096552431766) (lf 105785658223678075989245982) (lf 3473729)) (node (lf 103914386186381) (lf 21475344444) (lf 136904835670185) (lf 3473785)) (node (lf 100616656707719) (lf 7315497029) (lf 2056371) (lf 138549069316126))) (node (node (node (lf 95117487743109) (lf 15034024032) (lf 95117487743109) (lf 95117487743109)) (lf 3288702993) (lf 16711852233) (lf 3375385)) (node (lf 7822122132367603810436) (lf 4094124059) (lf 57731139018789) (lf 3178833)) (node (lf 105014166282391) (lf 112713432342661) (lf 110016824868412175078228012) (lf 13422952464)) (node (lf 97318121824421) (lf 7449747535) (lf 25233924200) (lf 15436374118))))) (node (node (node (node (node (lf 286725) (lf 16644333688) (lf 286725) (lf 286725)) (lf 6789194545579406164104) (lf 14027448519) (lf 16846119099)) (node (node (lf 9961593105863934074886) (lf 16107765872) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 91882494582086001678942224) (lf 16711753881) (lf 3522841)) (node (lf 47830433718291) (lf 16845889723) (lf 13134568226422339960868) (lf 3342673)) (node (lf 122608365592719) (lf 125908377182341) (lf 139104396091565) (lf 136349106503696))) (node (node (node (lf 4630585349) (lf 100067638165556) (lf 4630585349) (lf 4630585349)) (lf 1433763) (lf 114912858284177) (lf 1153060608667254972)) (node (node (lf 97317584773261) (lf 14362173526) (lf 97317584773261) (lf 97317584773261)) (lf 169328817643556) (lf 53332555816989) (lf 3457321)) (node (lf 118209782145159) (lf 95509714816837451367415836) (lf 62129454243941) (lf 3408225)) (node (lf 55528357437477) (lf 13490512069) (lf 132507192058063) (lf 131951596797976))) (node (node (node (lf 10134560903) (lf 12214689846) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 51132995510293) (lf 3293443)) (node (node (lf 14161207443) (lf 138553766936676) (lf 14161207443) (lf 14161207443)) (lf 101717107957927) (lf 9298167940976811344028) (lf 3522869)) (node (lf 87421711769747) (lf 4228243487) (lf 136904835915977) (lf 3285391)) (node (lf 125906229436549) (lf 1695939) (lf 141303419363505) (lf 10469859356))) (node (node (node (lf 92919001325703) (lf 15436636262) (lf 92919001325703) (lf 92919001325703)) (lf 11745419407) (lf 14430036119) (lf 3244303)) (node (node (lf 46732801122309) (lf 138555109113976) (lf 46732801122309) (lf 46732801122309)) (lf 101717107875993) (lf 1843297) (lf 3195205)) (node (lf 8117414157133615890572) (lf 581699) (lf 1925347) (lf 3391869)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 1040505) (lf 1335363)))) (node (node (node (node (lf 1204357) (lf 98967321215016) (lf 1204357) (lf 1204357)) (lf 8560118009301034123400) (lf 16040714439) (lf 208915598770268)) (node (node (lf 113809185431687) (lf 117661971955796) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833321) (lf 6376104027) (lf 3490077)) (node (lf 47830433718279) (lf 1548349) (lf 1062977070777794724) (lf 3473749)) (node (lf 8191210140077751713934) (lf 1630279) (lf 139104127393965) (lf 86871619387416))) (node (node (node (lf 11074084997) (lf 126455917625396) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430754) (lf 132505178579089) (lf 141304224751841)) (node (node (lf 7674638256168252850316) (lf 138552827412566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387141674136010772) (lf 68725987057741) (lf 3195179)) (node (lf 13745439023113) (lf 103915996946589) (lf 62129454227497) (lf 3514795)) (node (lf 55528894341157) (lf 13490495625) (lf 1076488969238724782) (lf 86871887822876))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 1531274456545656852) (lf 3416479)) (node (node (lf 15944596496403) (lf 136354877866086) (lf 15944596496403) (lf 15944596496403)) (lf 101717107859607) (lf 53332690034719) (lf 3162431)) (node (lf 102815008776339) (lf 96114251522628260181950494) (lf 132506789388489) (lf 3482023)) (node (lf 8412526037914533249156) (lf 1053962173398220994) (lf 9445818464107210014896) (lf 10470015004))) (node (node (node (lf 110512261111941) (lf 16644595832) (lf 110512261111941) (lf 110512261111941)) (lf 16040452239) (lf 14430150809) (lf 3178773)) (node (lf 117110136283283) (lf 136901614280873) (lf 193520556818512) (lf 3162443)) (node (lf 34636696838159) (lf 1859779) (lf 62129722662989) (lf 3506557)) (node (lf 26940786647049) (lf 13758931085) (lf 1040487) (lf 14227767331)))) (node (node (node (node (lf 1335431) (lf 116559507521576) (lf 1335431) (lf 1335431)) (lf 876589) (lf 1712209) (lf 141304224768237)) (node (node (lf 927837191354310790) (lf 15772319828) (lf 927837191354310790) (lf 927837191354310790)) (lf 1080961229026328744) (lf 14967070931) (lf 3178789)) (node (lf 100615985504407) (lf 4094074925) (lf 127008828350631) (lf 3178845)) (node (lf 303139) (lf 127007486189767) (lf 1957999) (lf 10201096216))) (node (node (node (lf 11074183301) (lf 12214362166) (lf 11074183301) (lf 11074183301)) (lf 3288702989) (lf 14430150867) (lf 141303889133792)) (node (node (lf 1543675923) (lf 131956428636256) (lf 1543675923) (lf 1543675923)) (lf 103915996881045) (lf 105181121517887267174711324) (lf 3326251)) (node (lf 1261021641035644936) (lf 851282596235411612) (lf 13282196226605860044840) (lf 3457381)) (node (lf 95119098552453) (lf 876621) (lf 13577312605488510992464) (lf 100066027552796))) (node (node (node (lf 1122313) (lf 14227767363) (lf 1122313) (lf 1122313)) (lf 3288719375) (lf 990909030104334484) (lf 3547567)) (node (node (lf 15944596496389) (lf 16644923512) (lf 15944596496389) (lf 15944596496389)) (lf 855785096552530086) (lf 69825498701903) (lf 3375425)) (node (lf 10478164980977407000588) (lf 4228358193) (lf 128108474212521) (lf 3408249)) (node (lf 88859811120685952352403462) (lf 7315529805) (lf 9445818463007429755056) (lf 125354929586206))) (node (node (node (lf 9887797121270329483268) (lf 1597566) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719377) (lf 14430052505) (lf 3277079)) (node (lf 99516339626117) (lf 1116994424494424216) (lf 1876069) (lf 3293515)) (node (lf 10551960982613777399830) (lf 11953868503918561476612) (lf 68726792429613) (lf 3506559)) (node (lf 10920940888539839889416) (lf 1695823) (lf 843831) (lf 15033720928)))) (node (node (node (node (lf 873787397950718084) (lf 131952670539816) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736881380318609442) (lf 53331750395921) (lf 1153060609606910172)) (node (node (lf 10035389090457605750792) (lf 14228111444) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12148170899) (lf 9224371956933029675162) (lf 3326247)) (node (lf 118208171532435) (lf 8389107757) (lf 1044962122311188646) (lf 3162463)) (node (lf 1466531) (lf 127008023109831) (lf 69826438291535) (lf 117657945423896))) (node (node (node (lf 1543577607) (lf 117659958689846) (lf 1543577607) (lf 1543577607)) (lf 7315365933) (lf 14430134419) (lf 3219847)) (node (node (lf 10403094675) (lf 15301697636) (lf 10403094675) (lf 10403094675)) (lf 846776247694688404) (lf 139103053717661) (lf 3391797)) (node (lf 32437673631771) (lf 4228341791) (lf 128108608659625) (lf 3195245)) (node (lf 125905424130181) (lf 1695949) (lf 13577312604388730732592) (lf 117658213859356))) (node (node (node (lf 22541666164741) (lf 15033983072) (lf 22541666164741) (lf 22541666164741)) (lf 12819243183) (lf 14430134471) (lf 3178765)) (node (node (lf 46730922074117) (lf 1925246) (lf 46730922074117) (lf 46730922074117)) (lf 855784546461073558) (lf 122610245099679) (lf 3506497)) (node (lf 121506572181645) (lf 175926021685296) (lf 893035) (lf 3506553)) (node (lf 127005875314855) (lf 5167947789) (lf 1859795) (lf 10604232734))) (node (node (node (lf 95118293082253) (lf 15302459492) (lf 95118293082253) (lf 95118293082253)) (lf 7583703085) (lf 16711852185) (lf 3408153)) (node (lf 7822230220957885309074) (lf 4228341787) (lf 59930162274341) (lf 3211601)) (node (lf 105014166282383) (lf 125908377215173) (lf 139104396091621) (lf 116557896908816)) (node (lf 101716168335525) (lf 5436465167) (lf 17249018041) (lf 1335403))))) (node (node (node (node (node (lf 548869) (lf 16912769148) (lf 548869) (lf 548869)) (lf 8560118009301034123428) (lf 14966989007) (lf 1135045110511911098)) (node (node (lf 9961593105864873598982) (lf 16644636792) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 132503030849705) (lf 1008923978503880856) (lf 3244315)) (node (lf 17044108140551) (lf 12550824091) (lf 1062977070778040516) (lf 3375445)) (node (lf 7010483411371519295630) (lf 7822338331541218279556) (lf 132507057627309) (lf 138548129792016))) (node (node (node (lf 4630683653) (lf 13087703092) (lf 4630683653) (lf 4630683653)) (lf 1532079) (lf 132505178595473) (lf 69826438225983)) (node (node (lf 6493974569610265067656) (lf 15772336214) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 169328817643540) (lf 53332555767885) (lf 3506473)) (node (lf 7895918115861830975622) (lf 103916399665309) (lf 57731273498665) (lf 3440993)) (node (lf 55528894308389) (lf 14027399367) (lf 132507192058031) (lf 136349643374616))) (node (node (node (lf 11208302727) (lf 15772074038) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 186923151433796) (lf 3318163)) (node (node (lf 14161240211) (lf 15301853284) (lf 14161240211) (lf 14161240211)) (lf 101717107957911) (lf 1826911) (lf 3178813)) (node (lf 102815008792731) (lf 8523341871) (lf 136904835915945) (lf 3408241)) (node (lf 6641602578041397330052) (lf 1794255) (lf 141303419347121) (lf 131951865233436))) (node (node (node (lf 110512261111943) (lf 16107044931) (lf 110512261111943) (lf 110512261111943)) (lf 16040452263) (lf 999917328870719638) (lf 3440913)) (node (node (lf 83418980840616371454885892) (lf 16644030584) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 136901614297257) (lf 53332690051153) (lf 3227973)) (node (lf 1302559) (lf 1614019) (lf 2056427) (lf 3416479)) (node (lf 8486285992611741450374) (lf 14027432077) (lf 991335) (lf 1597603)))) (node (node (node (node (lf 1335429) (lf 100066832859176) (lf 1335429) (lf 1335429)) (lf 8560118009301034107016) (lf 16040845519) (lf 208915598770236)) (node (node (lf 96217938927759) (lf 125358553464916) (lf 96217938927759) (lf 96217938927759)) (lf 132503030833297) (lf 6376087579) (lf 3522845)) (node (lf 47832447000599) (lf 4094124085) (lf 1892455) (lf 3490133)) (node (lf 88521357631641) (lf 47834057990151) (lf 8855504637150434525356) (lf 10939990040))) (node (node (node (lf 13221568645) (lf 15772057652) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 132505178546321) (lf 141303956250849)) (node (node (lf 7674638256168252850312) (lf 14362329174) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101716973740197) (lf 68725987057693) (lf 3244331)) (node (lf 1261021641035644936) (lf 139100905971885) (lf 66527500738601) (lf 3539297)) (node (lf 55528894275589) (lf 8560226109437932765320) (lf 1974385) (lf 10469269532))) (node (node (node (lf 11208417415) (lf 12214845494) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 14295916741) (lf 3449251)) (node (node (lf 46730922074131) (lf 138553901154406) (lf 46730922074131) (lf 46730922074131)) (lf 105015642841255) (lf 53332690001999) (lf 3211583)) (node (lf 1286173) (lf 105015911309471) (lf 132506789388457) (lf 3506545)) (node (lf 8412526040113556504708) (lf 1679437) (lf 8892402629997261095088) (lf 13423067166))) (node (node (node (lf 110512261177481) (lf 16912449603) (lf 110512261177481) (lf 110512261177481)) (lf 8781505959783715618958) (lf 15101255881) (lf 3277077)) (node (lf 99516339658901) (lf 136901614182553) (lf 193520556802128) (lf 3195211)) (node (lf 52228882882575) (lf 1613893) (lf 62129722662957) (lf 3539325)) (node (lf 57727649128457) (lf 15906611405) (lf 1040471) (lf 14228414548)))) (node (node (node (node (lf 1597575) (lf 117659019165736) (lf 1597575) (lf 1597575)) (lf 483375) (lf 62128917192783) (lf 141304224768189)) (node (node (lf 26939175837705) (lf 131955623329876) (lf 26939175837705) (lf 26939175837705)) (lf 1080961229026328720) (lf 14967070875) (lf 3211559)) (node (lf 100615582834823) (lf 4094074909) (lf 131407143297191) (lf 3244381)) (node (lf 319523) (lf 127008023060679) (lf 69826572574823) (lf 13087473688))) (node (node (node (lf 13221666949) (lf 13087719478) (lf 13221666949) (lf 13221666949)) (lf 7315267629) (lf 14698586323) (lf 3162371)) (node (node (lf 1812111379) (lf 136354475212896) (lf 1812111379) (lf 1812111379)) (lf 846777897163571364) (lf 139103053766813) (lf 3178801)) (node (lf 153933305790472) (lf 1135011022429847708) (lf 132506789404901) (lf 3228009)) (node (lf 125905692598437) (lf 745551) (lf 13577312605488510992432) (lf 13087506460))) (node (node (node (lf 13745036271623) (lf 14228676692) (lf 13745036271623) (lf 13745036271623)) (lf 4228243495) (lf 1761367) (lf 3383707)) (node (node (lf 29139004497941) (lf 16912449643) (lf 29139004497941) (lf 29139004497941)) (lf 855785096552530070) (lf 53332689936415) (lf 3408193)) (node (lf 10478164998020038606868) (lf 175926021685296) (lf 136905372803241) (lf 3424633)) (node (lf 100617059377319) (lf 5436448781) (lf 2056419) (lf 126454441230366))) (node (node (node (lf 9887797121271134789636) (lf 14228717652) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7583703087) (lf 16711868569) (lf 3293463)) (node (lf 117110136348821) (lf 1531963) (lf 59930430971973) (lf 3342667)) (node (lf 10551960982613777399822) (lf 11953940561512599404548) (lf 110016382146554406048989228) (lf 3539327)) (node (lf 10920940892388331929608) (lf 5436465223) (lf 712759) (lf 15301640227)))) (node (node (node (node (lf 1089541) (lf 136350717116456) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 62128917192721) (lf 1153060609606910140)) (node (node (lf 10035389090457605734408) (lf 123159664394326) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12550856883) (lf 1810525) (lf 3375401)) (node (lf 118209782145171) (lf 8389107741) (lf 1071984270166769830) (lf 3211615)) (node (lf 1859747) (lf 127008023044231) (lf 69826438291503) (lf 123155503644696))) (node (node (node (lf 2617319431) (lf 123157516910646) (lf 2617319431) (lf 2617319431)) (lf 7315234829) (lf 14698569875) (lf 3227907)) (node (node (lf 14161191059) (lf 15772450916) (lf 14161191059) (lf 14161191059)) (lf 846777897163456660) (lf 139103053652125) (lf 3424565)) (node (lf 50031738724379) (lf 8523341883) (lf 136905372803303) (lf 3309933)) (node (lf 99517413499013) (lf 1679555) (lf 141303419363565) (lf 123155772080156))) (node (node (node (lf 22541666230281) (lf 15301640259) (lf 22541666230281) (lf 22541666230281)) (lf 11879702671) (lf 14430134423) (lf 3195149)) (node (node (lf 46732801155093) (lf 136355548954736) (lf 46732801155093) (lf 46732801155093)) (lf 101717107974313) (lf 122609976598687) (lf 3522881)) (node (lf 6936696433977169445004) (lf 21475344432) (lf 909419) (lf 3539321)) (node (lf 127004935774343) (lf 7315628109) (lf 1859763) (lf 11275624488))) (node (node (node (lf 112710479126669) (lf 15436677222) (lf 112710479126669) (lf 112710479126669)) (lf 3288670225) (lf 16711950537) (lf 3424537)) (node (lf 1237015) (lf 12819341499) (lf 1603340847951945796) (lf 3244369)) (node (lf 122608365609119) (lf 125907571875973) (lf 132507057823949) (lf 117657408552976)) (node (lf 101716705222823) (lf 7449862223) (lf 140754200363192) (lf 1925283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ae33f87590e4d 0x3d40df832d057d 0x23be14c82d691db 0x23c607a81b9057d) (w 0x23ce32787690c19 0x1cc247ac549075d 0x1c4c22d47318ece 0x23de09b867b0cae)) (q (w 0xa9a47cc4d308b5 0x1dcc38948fb81be 0x23fe3b3876491fb 0x13ac30689018e4a) (w 0x16402e80089207 0x241e2ef851a920b 0x4ba484c7730ee1 0x35c153412f81b2))) (q (q (w 0x42447c490b862e 0x1a6e3a2869a91f3 0x2436242848310f5 0x243445b8481110d) (w 0x1e6423f879e8903 0x1b5a240c4810f4e 0x1d8c377479f8ece 0x21c1dd8663121b)) (q (w 0x1c8a003c0070002 0x13b43b880878ee6 0x1afe3ac86be921f 0x1c94488c7670e11) (w 0x21e04387129227 0x147248ac1dd0a39 0x1cb43954917872e 0x1af248dc6dd1233)))) (q (q (q (w 0x1af4154491d8f3e 0x1c2a490c64d123f 0x1dcc36a49238eb2 0x1b6435f82ac924b) (w 0x24a60d9822c924f 0x19da495c57d0c49 0x176c30f46478c8e 0x1a36329868c8cef)) (q (w 0xeec35987210de9 0xa7415c492d843a 0x24c61cc801c925f 0x1ad610e864b0d69) (w 0x8b2499c5ef11cd 0xce41af49358c06 0x1d4c33949378db2 0x24e614c82b88ce7))) (q (q (w 0x5b4276891b06bd 0x192c33c416d82de 0x19e6120822c82df 0x7248dc7670d79) (w 0x1b0a436c80510da 0x24f6387893b8e5a 0x2506225893f8552 0x250e23a84851155)) (q (w 0x221c4a2c47710f1 0x1d3438649479286 0x2526281844b0e6a 0x147a4a5c91309dd) (w 0xcc415c494d83ba 0x1dc64928770929f 0x1132492c91d06c1 0x1cb4387494b9296))))) (q (q (q (q (w 0x254e17685fe92a3 0x82a498c3691261 0x18924aac1990336 0x1d643ab49578ad2) (w 0x178416c49598db2 0x257625b83cc92b7 0x832359c6b30439 0x12724afc54903be)) (q (w 0x1f8a0a5c43f0296 0x25860cd819d05b2 0x724a7c299129d 0x21d442781170226) (w 0xe741ca887892c7 0x259e2f8888a92cb 0x1afc3b449699072 0x18444b5c2a70d7f))) (q (q (w 0x25be35f861092db 0x69c14089250559 0xd6c1a188ae92e3 0x25d648e82a692e7) (w 0xa924bbc5f1115d 0x1e7c3b2496f92de 0x1a824bcc35b0f3f 0xa924bdc6bd0ece)) (q (w 0x1d6436c46bf8d7e 0x125c270497d8d46 0x102e0c581870816 0x142a24bc97506c1) (w 0x18142f1497586fa 0xc8c257896e92ff 0x26062f787aa92df 0xbc24c1c3970f3a)))) (q (q (q (w 0xc5c1b04985858a 0x26261a4835e930f 0x1abc4c5c7530c7d 0x92c2c8498d8012) (w 0x8b24c7c5070a16 0x1d643514991865e 0x264619489909327 0xeec004898b0de1)) (q (w 0xb5c18286069317 0x18424cac2a10bc6 0x266632689978eca 0x13bc4cdc9010c21) (w 0x24a649482ba933b 0x1bc24cfc385131d 0xa6415d49a18ea6 0x52425b849c9347))) (q (q (w 0x26962c48506893b 0x13b24d3c5890a11 0xccc11649a98c4e 0x12fc4ae432b8656) (w 0x163401b83f292bb 0x2f41e6822d003a 0x5940b08149028e 0x52a4d5c95d0656)) (q (w 0x1e41e6801d0c02 0x52e4ae89ab00fe 0xd412849ad8322 0x180c05e822d003a) (w 0x28c311816502c2 0x52c21883e507ce 0x99404980950656 0x192204ac95d0336)))))) (q (q (q (q (q (w 0xa7406440a38c96 0x178c18082b6817b 0x83c146822d0536 0x193438484468297) (w 0xd3c123822c87cf 0xa6447782bb0572 0x192e075801c8c93 0x26124d7c29f0bc5)) (q (w 0x3ac4974985855e 0x26c6075894e925f 0x26ce29681a703e5 0x253a4dac29f0459) (w 0x260c3cc49b781ea 0x26e630085e29307 0x112224ac4e1092a 0x8b24ddc4ab01c6))) (q (q (w 0x180430183cd0b1a 0x257419586250c42 0x193c3858446937b 0xc6447d49bf8ed2) (w 0x244e48984ea9383 0x1c3c32986c31381 0x270606f84a90892 0x194c3618319054d)) (q (w 0x270e06f84490e1e 0x2716420856b1091 0xd6a4bcc9790c21 0x271e153891d923a) (w 0x173420285870799 0x13aa202c3690ba6 0x9142e545879336 0x21c275499b8ba6)))) (q (q (q (w 0xa041af408791f2 0x272e3cf860e9393 0x20f24e6c31906c2 0x11ec43c49cf8be2) (w 0x11ec41c49d1911a 0x15c430749d39076 0x17bc4e845718632 0x275e47f867c93ab)) (q (w 0x276644e847b1115 0x17dc42749d593aa 0x1a124eec5ef13b7 0x11ac43b46858caa) (w 0x13b24eac9d5072e 0x3643d949df883e 0x20942f888328f67 0x14444a989c103ba))) (q (q (w 0x1db44a88448904b 0x224f1c61113c3 0x260a4f2c6410c7e 0x27a64ea89e79382) (w 0x15a42b585071141 0x27b624d80c893d7 0x17342e983e50b25 0x27be0a381888b27)) (q (w 0x20a41cb85ef1055 0x27ae4f588a893e3 0x27ce43e856b1109 0x96c2c985f11389) (w 0xb8c0f2821f0452 0x20944f485ff13e2 0x14c0cd898313aa 0x271628885170c12))))) (q (q (q (q (w 0x20e444283431391 0x13444e749c99026 0x1c944e4839709d6 0x18343b2864d0dae) (w 0x8a412d8593138a 0x27c417181e5043e 0x182428b80530336 0x20944f485ff0952)) (q (w 0x164e288898313aa 0x213c4e2c5f7115d 0x20cc44582e3072e 0x27a42ff859313eb) (w 0x27d42ff45938a22 0x13643e949f58a22 0x31c275818d09a2 0x19342f18725018a))) (q (q (w 0xf043b284e10c0e 0x7142c8860d003a 0x142c2e98569055e 0xe541d283a70a0e) (w 0x18242728369090e 0x20e2157c4a90886 0x27de1cb84e18be2 0x994131825b055e)) (q (w 0x79410f82270452 0x164c4fa89f105c6 0x275441289e90bfe 0x145c28880530336) (w 0x25fa114c9830a2a 0x8b41e682af8876 0x164e2b085810afe 0x1da430883191051)))) (q (q (q (w 0x111c412c70b0c9e 0x12a44e1882893ab 0x10542b485ce93d3 0x1da44f8c4ef0c1a) (w 0x1c2c326864f0e4a 0x13824fac4a90e12 0x260c1cb89e905c6 0x27e60ee881293d3)) (q (w 0x13f427b883903e6 0x1bb431c873b0aee 0xf6c26584d50776 0x1834275831d0aba) (w 0x1d94351872b0c22 0x1b74326864f0ca6 0x7441af86d70db2 0x27c227bc3630952))) (q (q (w 0x193432987650e56 0x27c625486d70dba 0xd400e80eb0f71 0x20e414c82b9056e) (w 0xc3418f819b1052 0x13dc13889f106b6 0x182431985af0be2 0x13de25489c309ca)) (q (w 0x66c0f089b505ad 0x20e423288ee93e3 0x13dc19c83431052 0x144402983691386) (w 0x13de25483970a2e 0x164a4fcc9f91071 0x66c0f089f1059e 0x26522c9c5610b02))))))) (q (q (q (q (q (q (w 0x741c383c10786 0x164c28385090072 0xda4232845d13ee 0x145428880530336) (w 0x18cc221839d072e 0x20a21e1c4e50c12 0x1d94308830d1272 0x37c27787250c9a)) (q (w 0x27d42e7844d082a 0xc1411645938952 0xa642f188ef0ace 0x32c22649398392) (w 0x164e25489f50b26 0xada49cc2411271 0x209422649958532 0x37c41448258952))) (q (q (w 0x20961218995104a 0x27c414f83050bc5 0x27ee0f0819b045a 0x178c4e18299105d) (w 0x24e441289fb0ace 0x66c232845d0b26 0xe5c28a85170a22 0x164e0f081dd0952)) (q (w 0x2752354c6550d51 0x2096254839709ee 0x66c0fd82010295 0x23c414e801c8297) (w 0x184418682018572 0x1ed4392864d0eca 0x105406580d909de 0x52c4fa85cf089a)))) (q (q (q (w 0x17c4254819b108e 0x27d4223414b83b2 0x52c0f2825b0f6b 0xda4412845d0b26) (w 0x145c28880530336 0x182431984a90a2a 0x52e1e184f709ca 0x13dc0a585c70f69)) (q (w 0x1444272863313d2 0x8a430489830a2e 0x37c154414b8952 0xf0e0a3822c8453) (w 0x87227bc6550d89 0x7044ca4593931a 0x1ed617189a28cab 0x142a412c0df123d))) (q (q (w 0x209422681a106de 0x2032417c0df0e12 0x1c24224480d9386 0x24e639288f18c9a) (w 0x222a4c6c36f088d 0x8720a5c3970296 0x23cc38549d58d5e 0x23ce4f0860c8e17)) (q (w 0xe5c44549e18952 0x27d637883ba93d3 0x27f619683270459 0x184a100c2ed0402) (w 0xc0449449ff8f3e 0x1d2a494c5670bb6 0x1ca6394874b8e9a 0x238a500c4ef0b7a))))) (q (q (q (q (w 0x26ba501c8e90c56 0x7fc11681e50c06 0x66c2e9899b04b6 0x1af43b3867c83ff) (w 0xac412381c6940b 0xe41c383e90c4a 0x7f44c24a078a0e 0x28262c48a06930b)) (q (w 0x282e15882470391 0xa040f9897d1391 0x78443e88850a5a 0xf341168a090b06) (w 0x26142f186010c06 0x6840e8819b0496 0x17fc0fe88131106 0x20a417189c8930b))) (q (q (w 0x1934327891f0db2 0xa040f986a10d46 0x172c06c88850a5a 0x257426183e30f72) (w 0x21f430f86250c02 0x204c4c28a071416 0x17fc22e81fd1106 0x7440cd84e506d2)) (q (w 0x110c28a85170a22 0x260c4f4839d072e 0xa044d941fd8342 0x2214414887d0987) (w 0x248433e495d9026 0x1c405549858272 0x1c601c83e107da 0x13824d9c5fd03f9)))) (q (q (q (w 0x2726441824b13f6 0x37c154897b12b9 0xa6400e88290386 0x66c27089fb0542) (w 0x25ee44181a103a2 0xf84038817d0161 0x14b43bd887d0a0e 0x7c40f9805500be)) (q (w 0xd7c36c864f0d46 0x904124833906a6 0x7440f089fb05ae 0x204c14088830342) (w 0x180430183cd09c2 0x220c4e4897b0bc6 0xd415c40718c56 0x119422e807082fb))) (q (q (w 0xe744f481fd1366 0x144428a8983072e 0xae2038c36900a6 0x1c4442497b848e) (w 0x1c60fe862b072e 0x27a403881dd13ed 0x7a42f889f880e3 0x178a0fec39713d2)) (q (w 0x1eca4d9c2b70c2e 0xc0c0c647b381be 0xc0e30185e3060e 0x26524e4c41f0ef5) (w 0x1b641af49f785c6 0x190431f890493f3 0x281e17188ee93f7 0x1a82504c58b0a11)))))) (q (q (q (q (q (w 0x21f44ae81a71242 0x281c4148a0901be 0xc0c27081e1045a 0x220c2d781d10336) (w 0x1c428a845d1026 0x14444c189e903fa 0x64404a4303872e 0x20ba049c2650126)) (q (w 0xd8443e86d70ece 0x1ee4255831712e2 0x281c41480df0126 0xda4181826503ca) (w 0x1454029819b09ca 0xa0444185af073a 0xe5c40985111306 0x48c270409383fa))) (q (q (w 0x28244d9895c812b 0x17fc11686a308ba 0xb24167834f0c9e 0x98c1af81e50db2) (w 0x14c0e8819b0672 0x118404942659106 0x1c428a809504ca 0x14444f482810b5e)) (q (w 0x24e0fe83971026 0x142c04ac36f0895 0x996414895d01be 0xcc42f889f71071) (w 0x13ac25587b904ca 0x194c38486a30e56 0x1b6436e864d0c9e 0xd2426c835f0dae)))) (q (q (q (w 0x204c14080930f9e 0x145428881d10b5e 0x1c44c189e9072e 0x90c312407183fa) (w 0x8b42c183e3080a 0x178c3008603079a 0x7fc27081e1058a 0x221431585ff08ba)) (q (w 0x14c0cd83691106 0xe5c28a85170a22 0x1c64f48071073a 0x22049c9110cf9) (w 0x26120fec6390c6e 0xb3e06f8265834e 0xe5c0a580711111 0x52e478867c80e3))) (q (q (w 0x17dc42643038272 0x193436b8360880b 0x1124270c70908bb 0x1a8e25584488ca7) (w 0x27dc15c80350c95 0x192e14c82e313fa 0x7ca395c5ef11d1 0x1934140852d0d42)) (q (w 0x11242f787091406 0x257639588ac9243 0x1d34352498580e2 0x8a24f4c6811367) (w 0x18e43718377034e 0x17408280090c6e 0x4e4099844b00b2 0x37c33d86bb0e0e))))) (q (q (q (q (w 0x12ac2754637894e 0x282e27b82288d77 0xd6c07f8339140d 0x193433e86d70266) (w 0x21a506c4490e12 0xc7c506408789a6 0x192c3e680d9141b 0x2374419884f03c2)) (q (w 0x14c0cd83690bee 0x24c0994a0f8952 0x17bc5074a118892 0x25dc41e4a0f9382) (w 0x260c0388985141e 0x192c50687bc9427 0x66c1b48a1303c2 0x20ac45384a900a6))) (q (q (w 0x1c44c28a0f13ce 0x7843254a0d9306 0x8040f2464b8336 0x26344f542018336) (w 0x183420a85690b9e 0x19fc327872709de 0x2414004810b026e 0x87435786410c7e)) (q (w 0x1d944cb831d0626 0x1fc442c84a90e12 0x42c09b4765914a 0x18fc4828009131b) (w 0xc4c10e86af0c82 0x19f436b8973063a 0x76440b87650c9a 0x20f4100825304b6)))) (q (q (q (w 0x37406c87bd0c96 0x20ac50680cb019e 0x1fc445288a713ce 0x14c1b48a0f10b2) (w 0x260c28a85170a22 0x2282100c98500e2 0x37c417891f034e 0x1dfc4d687bc8d5f)) (q (w 0xc5c26384150fa6 0x13ac277817100be 0x4cc09c836106be 0x193433e86d70e4a) (w 0x205c14089650d5e 0x66c1b481dd03c2 0x37c28a851100a6 0x273c31588a9114e))) (q (q (w 0x26b43e647658bde 0x131c20a83950f12 0x13bc445805f062e 0xa0409c836109d6) (w 0x208c33e86d70e4a 0x1c240ee81e10c9a 0x21c224884f0fba 0x22bc50188dd0bee)) (q (w 0x66c1c683690eca 0x1d9606f860900a6 0x96426784170805 0x1bc4041834d0776) (w 0x18f4320840b0d9e 0x1e2431d863f0322 0x17c1878339120a 0xd841af80ff020a)))))))) (q (q (q (q (q (q (q (w 0x19f436b81330272 0x202446d84e5071a 0x20e3ee828110e6 0x6840d3850b118d) (w 0x1c24225836f0452 0x23e4041864d0d7a 0x18dc32b86f90e26 0x1f3442781dd1046)) (q (w 0x1444501880910e6 0x129c25586090a2a 0x37c2fb87650942 0x112a041c5ef071a) (w 0x1aac31c86e306ee 0xcfc1a38315043a 0x1c1c261835f06c2 0xa0406f869f0daa))) (q (q (w 0x5241e6463780ba 0x6444d581610856 0x1d6433f46398656 0x4cc384c6d90d3f) (w 0x40448fc35f105f 0x1e431c87d30692 0x18e645380b3003a 0x19fc099816d0221)) (q (w 0x100c27687270c9e 0xeec26a8599082e 0x18f432086710de2 0x18e4482863b0c7e) (w 0x1dfc31b86570df2 0x37c1b4805900be 0x21643f888a50be2 0x5b61c688790502)))) (q (q (q (w 0x8b40a4829f0615 0x269c5048615079a 0x68445087d30a12 0x7c426183390692) (w 0x194436c86a506be 0x4e433f86810c9e 0xcac140896502da 0x20f40ee81e1102e)) (q (w 0x22bc45487bd0be2 0x129c2508083114e 0x37c3b2849f0956 0x14c0e8819b06d2) (w 0x20e31585150a22 0x20ac0b6c5ef1065 0x26c44db801c8807 0x18dc2f787cc8c6f))) (q (q (w 0x14c0cd836905c6 0x804041840313ba 0x231a31bc98300e2 0x27dc0d081c11242) (w 0x281c1a7822d065e 0x7844118a1101fe 0x237442787dd03ba 0x36404385f70bde)) (q (w 0x66c1c686370956 0x20c201860903a2 0x21e4c180710402 0xa041af88f10dad) (w 0x77450388170672 0x21c45480830806 0x12ac100862b00e2 0x22bc4e7898301b2))))) (q (q (q (q (w 0x7c2197c071010e 0x3fc50846378342 0x260c06c84ab065e 0x1ef432589ce865f) (w 0x21c45388af065e 0x14c1b480830806 0x20e4c180710402 0x260c038810f12ed)) (q (w 0x20f42f7884e810f 0x21e0388087065f 0x18e645485ef11c5 0x12ac18b845d0d5d) (w 0x205c4de82810f7a 0x13844dd445d914e 0x26f414087cd062e 0x11742f788dd1046))) (q (q (w 0x66c1b486390806 0x1f7222ec5150a22 0x2092270c8af11f2 0x228436b81a70c9a) (w 0x17bc1b088171056 0xec052818909c2 0x188400e80fd061a 0x17642488499087e)) (q (w 0x26f40ff83cd0392 0xa4c2b085830afa 0x174c4cd85cb04e2 0xb24162849508ba) (w 0x21c0ee81e105c6 0x66c1c6836901fe 0x17fc28a851700a6 0xe541d283a9074e)))) (q (q (q (w 0x14441008083090e 0x260c272844300e2 0x1d9c35740878e26 0x1ef409984ab0cfa) (w 0x205c4de882b0f66 0x66c0ee81e105c6 0x17bc4e788a70bfe 0x29628a851106d2)) (q (w 0x1ecc3e684ab1421 0x23740f082e3137a 0x29445785f7109e 0x17fc0cd8369010e) (w 0x8040418487072a 0x139422180710a22 0x26ec3e640879306 0x237441989bd014b))) (q (q (w 0x213c0cd81e105c6 0x17bc41e40fd8bfe 0x7fe2f788a68393 0x20aa149c5ef0f79) (w 0x12ac27584d11376 0xb8c0ff89bd0526 0xda407e81c903c2 0x121c1ca85ff0336)) (q (w 0x1c428882010106 0x1c8c38384e50886 0x2712041c0870cae 0x1c603880830be2) (w 0x2762041c24d0669 0x208a043c0710bde 0x17bc44e40fd8bde 0x7fe23d888c8393)))))) (q (q (q (q (q (w 0x11ac43c4201872e 0x21c100833590ee 0x17bc446407180e2 0x80602a8136810f) (w 0xa9a1c6c7610d29 0x205a22ec64d0d7a 0x142a248c46b01fa 0x17bc4454495870a)) (q (w 0x183a288c87909c3 0xa044e645158632 0x36c09c45cb902a 0x1f414580b08c7b) (w 0x24ec153463f8322 0x192e14780ac8c83 0x205a326c1630f59 0x1344411464f8bde))) (q (q (w 0xa842f14651902e 0x17bc45046578872 0x13844a34671918e 0x1c233fc0710bf2) (w 0x174a038c67f090a 0x38c4b6467f8c56 0x32c22443238646 0x1a9648e82a48d2b)) (q (w 0x178a357c56b0c19 0x1c3a183c309060e 0x243438f43098c82 0xd82320c4db0776) (w 0x91c19b46bd84fe 0xc644b5860e866f 0x20fa378c56b01be 0xb8c2ff46f98bee)))) (q (q (q (w 0x1c3e23f888a8e0f 0xfac28447139176 0x120c3d5471f8a16 0x1c9e41783608907) (w 0x111a191c4b30645 0x15ac307470b8e16 0x46c0a6818c8ecb 0x1b14154414d869e)) (q (w 0x278a362c76f0dc2 0xe5424347678966 0x88c1a947ad873a 0x13c428e4825843e) (w 0x49a417c5391057 0x27da47cc00d0016 0x1aaa0bec29902fa 0x6c610e81b1071a))) (q (q (w 0x1dea1c6c11f10d9 0x52c098490580be 0x1b963b186e48263 0x3643b3490d8dfa) (w 0xa6c0e582b6923b 0x3d443649218446 0x14c16c493b81d6 0x68415f496b80a2)) (q (w 0x260e20685aa92e7 0x26162ce859f1259 0x1d224cbc4f10a35 0x1d6439947498eb2) (w 0x1d6608c89608e67 0xcda39ac74d0e69 0xcde15d82b905fe 0xb52137c08f04dd))))) (q (q (q (q (w 0x51c185474d83c2 0xac01682be92c3 0x25ce06589729337 0x147233cc25d0cf1) (w 0x177c15b49a78092 0x26b62ef82ba9357 0xb62051c0a30011 0x23c0c549bd83c6)) (q (w 0x273e04480ae938b 0xaea4f1c2ff06a5 0x99c16a49e7838a 0x23bc13182d893d7) (w 0x23bc4f182638532 0x25ee4bd82ba93c7 0x1e0a3a4c7490ead 0x272a3abc28104fe))) (q (q (w 0x1b8436f47838ad6 0x283612082948dbf 0xae4131864913c5 0x12c0534a0f8532) (w 0x2fc2f1404b808e 0x4c00580fa9427 0x285e02782d4942b 0x141a3acc2c10eb1)) (q (w 0xea50cc57f06f2 0x13c428c4a1b86de 0x1a4e3708692943b 0xd7a50fc5e91265) (w 0xc7c3dc4a2192b2 0x26843734a239112 0x18824d0c3770776 0x9240e54a25926a)))) (q (q (q (w 0x181a513c1990062 0x158c2d645678ace 0xe8e1b483a28b5b 0xe82279c36d09e5) (w 0xdac22043a186d2 0xe2e1b3838a8883 0xe221c3c367070d 0x66c0f2438986ce)) (q (w 0x79e0cd81e683cb 0x163a2d5c5630b55 0x15842c8458f8ac2 0x72e0cc81ca8ac3) (w 0x7320e3c199038d 0x6640e741cd8332 0x16460cc8678839f 0x15ea303c5631305))) (q (q (w 0x15742bc457b8aba 0x15de2ae85768af3 0xdda0eac19703a9 0xd941c8437786c6) (w 0xdd61b1837486cb 0x257a1c8c55f0b45 0x202c4b145a380ce 0x5f6171817c8cf3)) (q (w 0x2612115c22b1241 0x98c32449218abe 0x191632280088c93 0x2231dc63b0011) (w 0x1aac10e40098c86 0x1aae356821c8c87 0xeea10ec6b10439 0x1bbc1dd46ad8dda))))))) (q (q (q (q (q (q (w 0x1bb637983ba8d63 0xeea377c6f50775 0x1dcc34843bb8dee 0x19a639686688d23) (w 0x1a3a341c72d0d05 0x1b84335468f8dc2 0x1b363b086cc8cd7 0x190a370c7610e39)) (q (w 0x1d8435646438ec2 0x197e3b1865e8d5b 0x18ea379c7630e79 0x1d8c355463b8ec6) (w 0x1ac63b186b08d57 0x1b9a34cc7530d31 0x1d4c37546e78ea6 0x1bd63a987368dd7))) (q (q (w 0x2237bc7450e01 0x1d1410e40098e8a 0x1bb63a286ec843b 0x1c0a32dc7210cb5) (w 0x1c8438d47018e42 0x191639086448e07 0x1a2a377c7210ddd 0x1b4c34e468b8da6)) (q (w 0x1b2e36986ca8d3b 0x72330c6d30cc1 0xdac00e43c5878a 0xd9e1b3801c86d7) (w 0x721b4c3690039 0xefc00e436d86da 0xf2e1e5801c877f 0x72369c8110039)))) (q (q (q (w 0x214c00e471b90c2 0x1c8642b801c8e3b 0x72396c8710039 0x21a400e473790ea) (w 0x1d1642d801c8e7b 0x723a9c8370039 0x1e5c00e476190ca 0x1dce42e801c8ec7)) (q (w 0x723cbc8270039 0x6c1e6401d8f6e 0x1ede3f383cc8037 0xf32008c0110799) (w 0x1ffc3db4017802e 0x13ce0cf84f2879b 0x1b4a1b6c19f06d9 0x1fe438d46d38fbe))) (q (q (w 0x1c763f5871c8e37 0x1cb2390c7ef0e41 0x202c39b472d900e 0x1cf6400873c8e6f) (w 0x1d4a3a2c7f30e89 0x1fec3b047538fc6 0x1d8e3c787628ec3 0x1e5a3b9c7f50ee5)) (q (w 0x1ec400e47978fc2 0x1ec64f882da803b 0xa923dbc1a70551 0xb40e542a5834e) (w 0xa923f1c2bb12f6 0x6c43642a59236 0x1f9e46a8011002e 0x69c2b586bf0c1d))))) (q (q (q (q (w 0x204619b82d48fff 0xd6a413c25d052d 0xf6c496483792b2 0x1404281855d046e) (w 0x231c29588e287b7 0x215e24f84ea90a7 0xb6242dc36f08a9 0x221a025c1250096)) (q (w 0x9a4053485d872e 0xd415b426984ba 0xd82115c22b0536 0x11223c1c2810f06) (w 0x252a430c4ab01b2 0x24c226486581b2 0x21a625580d90272 0x15b62b6841b1401))) (q (q (w 0x187c25f824b0b1d 0xae451385db02ca 0x3643294871857e 0xcc43de82810956) (w 0x1e0c4564653861a 0x24d2329c30d0ca6 0x21d63128621048a 0x22724acc5950b6d)) (q (w 0x8ac15c495f8bca 0x154058422b8536 0x7a40d08a2703f2 0x260e08189e492c7) (w 0xeea4c2c95f1131 0x1c824f8c4170836 0x176c3114a2981d6 0x28b606a81389457)))) (q (q (q (w 0x1402266c4cd09d5 0x7da517c56f034a 0x16ea518c1370586 0xa041b049a99352) (w 0x15742af85b69467 0x65c0ca81f2946b 0xa74300830a946f 0x21b43f3822d028a)) (q (w 0x1f40448091011e 0x2c4057807900fe 0x127251cc8d5100a 0x127630084dd0876) (w 0x221c212842b0fcd 0x1d4251dc0551472 0x4740644a3d8d0a 0x3ac0a2829d087a))) (q (q (w 0x1a4031886c8193 0x47620a8a39110e 0x28c635486851461 0x28e603c80c90e35) (w 0x16da08ec0c90239 0x1d444d44a3f8ea2 0x2433a49a98e5e 0x290602186758222)) (q (w 0x4dc0fb80dd019e 0x1aa451b86850272 0x8b404587369487 0x2374405829b053a) (w 0x180404680168117 0x57407586230e6e 0x1f42c7808b057a 0x2c4057807900fe)))))) (q (q (q (q (q (w 0x15ea045c8dd12c6 0x28a046c6ef0e7e 0x4dc06e80cf0216 0x33c099415d8272) (w 0x16405141038206 0x576081815d00ba 0x13b425384d50775 0x28a2bdc9f109de)) (q (w 0x290c06e80cf020e 0x258e3428139026e 0x28dc2fd89b30eb5 0x1d242fd4a459006) (w 0x230a3a4c8d3146a 0x13aa523c5310a5a 0x292e2508a498996 0x13bc2de849f12ad))) (q (q (w 0x133625084cc949b 0x33c527c1010265 0x294e49c84ea94a3 0x25cc2814a55893e) (w 0x25ce1b1885f0896 0x279252bc5e703a9 0x258c02e805914a2 0x1a1426689f513e2)) (q (w 0xaf24b1c41b082e 0xa6452cc0cb0342 0x217c41a844b0a06 0x6444384a5b86c6) (w 0x1e243e687dd0196 0x128452584cd0892 0x25cc430815d13e2 0x7a409582c105e6)))) (q (q (q (w 0x16bc2728635148e 0x127c34a4871883e 0x1a565068875057a 0x22bc091825b05b9) (w 0xa6419c808b0d2a 0x213c3ee835f0322 0x202c46e87890f9a 0x258c52180550bca)) (q (w 0x107c4388a5b10c2 0x1d2c31a8a4d082a 0x1aa448887311232 0x1d743ad86df0d0a) (w 0x29143a4875f0eaa 0x16bc0f484e50bf6 0x239a045c985148e 0x127c51247498be2))) (q (q (w 0x189c46684eb03c2 0x28fc46a88050b2e 0x15ec35a822f0ade 0x234c401872f1496) (w 0x292c2bd456f90d6 0xc9448886a28af7 0x15ec06586c70e4a 0x69415e86b50c86)) (q (w 0x1aa41b081f30342 0xb740e8856f0dbe 0xcfc1a387d90246 0x182415183390692) (w 0x22ac43588d31006 0x1a522b7c84b0532 0x64416e811d04b6 0x20142d781e90246))))) (q (q (q (q (w 0x107c3c2829911aa 0xaf40f1893a823b 0x140442e81a10a42 0x16dc2f68595119a) (w 0x189431085690bae 0x2b2290c29910ae 0x12fc12287e70122 0x1f40c886210c3e)) (q (w 0x17b41cb88cc8af7 0x8b42bd85d908ce 0x127408e834f06a2 0x131c26c87d90246) (w 0x1e1443087c90a42 0x293420a841f110e 0x2444398874b1232 0xd7c36b86db0dba))) (q (q (w 0x139431a88e70ade 0x212c46a88050b5e 0x874364411d9156 0x129c2b64521864a) (w 0x4e452c81f88adb 0x4722b7c9930d3e 0x261404588c30e92 0x24337408b948e)) (q (w 0x12962528a48823b 0x7dc06680d51481 0x1aa43428139026e 0x14040d4837481ab) (w 0xd1c35a457b89fe 0x198403a815305f2 0x1a5418d83608d2b 0x28c06681330172)))) (q (q (q (w 0x1b7c06a805d00b2 0x1aa451b868f0d0a 0x106c20f875f0692 0x1d7448c84a513e2) (w 0x17ec3ad874b146a 0x3563af86df06be 0xe22252c4691115 0x11a41f582bd0072)) (q (w 0x188431284550bb6 0xe2621a84bd01ee 0x17ea25ec5e50f99 0xe2425e84a501aa) (w 0x139431a8a4d0bd6 0x1d2c3ae89190b5e 0x22c52385fb0eb6 0x28c44fd89d481ab))) (q (q (w 0x8f429043898682 0x1a562348850897b 0x22ba06ac08b01aa 0x35606a86a38bca) (w 0x1f9a42bc469110d 0x22aa42ec4df09ba 0x354045887190ae 0x3562f688cc8117)) (q (w 0x17ec3af86df06c1 0x22c1868a471277 0x27ee2348898930b 0x1b5c488888710c2) (w 0x261445587c906c2 0x22e045830d0662 0x237400880170e6d 0x1e403480b0930b))))))))) (q (q (q (q (q (q (q (q (w 0x273e03189ce944b 0x4da51fc41b09dd 0x1fda520c059020e 0x260a524c1950a02) (w 0x49439b49838216 0x22e140808a949b 0x217c437856b09fd 0x12a4277485f86c6)) (q (w 0x6fc1f7825090df 0x8b400880f502ca 0x5240a3871b1472 0x6240448091011e) (w 0x32445f87f90316 0x16ec1ff84ec87df 0xffe51a89f10776 0xdbc03c81bf0075))) (q (q (w 0x111c396822d0196 0x22404781470892 0x64402a818b0312 0x1f6c52180c90246) (w 0x131c20f89630f0e 0x1aa451b84eb09de 0xee42688d9100e 0xffc3658a2f0649)) (q (w 0x15b4151803b0942 0x17ac51a88610f96 0xd841af833905f2 0x246448886df118a) (w 0x1d54398885f0eba 0x17ec3ad874b0ebe 0x12a447f86ae8077 0x1c6c0658a1a828f)))) (q (q (q (w 0x2242248447141a 0xfbc0c580a104be 0x324091819100aa 0x21044b187d51486) (w 0x13ac26385af03d2 0x21843e0841f0f02 0xc3427786a9146e 0x1b7c1af833906c2)) (q (w 0x28408183888143 0xd841af8313063a 0x1b7c01d84a9028e 0x1d7448c89110d0a) (w 0x28dc3aa873110be 0x1d2c51a875f0d52 0xffa01dc5fb0eb6 0x96435a860d0946))) (q (q (w 0x16dc189831d0836 0x15ac1b0835f0b7a 0x28d401d889b111e 0x1aa436f8281146e) (w 0x1d7448c88ff0ebe 0x1cc442f875b0e96 0x291c04585fb0eaa 0x28623488888077)) (q (w 0x7e4282805d06e9 0xe26371857a837f 0x106c30684a30d5a 0x1cc42b585bd082e) (w 0x1d2c51a875511fe 0x21f21f7c5fb0eb6 0xa0405083ef08d2 0x1cc442f803b0886))))) (q (q (q (q (w 0x291c04585fb0eaa 0xa040a383ee8077 0x217c01d88a1115a 0x291c2fd87550e62) (w 0x273c436403b8116 0x1abc47240a1944a 0xd7c31388e6828f 0x1d2c48c85b709d6)) (q (w 0x1dbc3b5876d0dbe 0x51e472856b028e 0x51a1c6c1250719 0x22c01d88c3148e) (w 0x215c44c41478502 0x51c1ffc4a907df 0x22c01d88ab11ca 0x22e1b184468077))) (q (q (w 0x7d40cb804303f9 0x37406784fd026e 0x1084224844700be 0x15e439d873f0e02) (w 0x13bc27583d507f2 0x1aa434282370116 0x24643aa89110ebe 0x4e20a3c5fb0eba)) (q (w 0x6840f682bd0196 0x86442283db0532 0x1c14358815d0436 0x1cc43af86850dfa) (w 0x9fc210415d8eaa 0xbca0aec15d032f 0x86e15f82bd0532 0x16409b804303e9)))) (q (q (q (w 0x65a223c6a90d0a 0x68422380a30e0a 0x112406580cf0436 0x1d7c0f4812b0662) (w 0x1cc452489110116 0x51c1f3837306e2 0x13bc27583f90eaa 0x17ec3ae89190076)) (q (w 0x1d406c8158832f 0x197c35882150f8a 0x57418684210dfa 0x1d54488808b0d1e) (w 0x1f320aec75f04fe 0x65c0ae8a4b10c2 0x246427784eb07f2 0x1cc452489110eba))) (q (q (w 0x51c1f3837306e2 0x51e2fd87550076 0x1bf43588a4b11d1 0x13ac1fc827f0842) (w 0xdc40a388d709de 0x1d7448c803b07ce 0x17ec3aa89110116 0x1ab439d8578828f)) (q (w 0x65e02e81f482bb 0x1bea0aec55d02b9 0x15ea1b9c4210d5a 0x13f621086fd0dca) (w 0x1ba211bc2370af1 0xd8c01383750146 0x1bcc11b84fc8af3 0x9ba27ec4210dfa)))))) (q (q (q (q (q (w 0x169c0f087d106a2 0x1fbc44a8891045a 0x9be234877d112e 0x13f41e883d509fd) (w 0x9fc2fd87550e62 0x9c09c44fd87f2 0x51c01d84fc804f 0x1d7448c84eb09de)) (q (w 0x7844c841478bf6 0x13f60cd88dd11a2 0x23a232fc5e51115 0x157430646af8bca) (w 0x15d411986128d97 0x1bee1b883e68467 0x1dae35987010841 0xfe436586110626))) (q (q (w 0x1e1e18986108f03 0x9cc404878109dd 0x1d7448c88ff0466 0x9fc2fd87550df6) (w 0x20e4234883a8f03 0x235e2b9860c90bf 0x235c1fc86cb0ed5 0x1e1c3ae891909de)) (q (w 0x1dae2fd875511fe 0xdd446cc90d0841 0x1dac00281950a06 0x235c1fc823304e6) (w 0x23fc3ae891909de 0x162fd87550e62 0x1208ec11d01cd 0xec2f2878104fe)))) (q (q (q (w 0x68410d4005828e 0x246400284ea828f 0x4e2002c5fb0eba 0x9a119c05d01ba) (w 0x2d4051402780ba 0x7b40d48139026e 0x1e06342875e8ed7 0x5da486c3d106e9)) (q (w 0x1dac0cb49638282 0x65e39d874103fa 0x290409b81010c75 0xedc1d984208e77) (w 0x84c1ef815c8767 0x14120aec3db0a02 0x12d23b5c3d907be 0x1c644e7c0cf019a))) (q (q (w 0x1bb64fa86ed13ca 0x15ee2bd844509fd 0x157411b86b50e81 0x15e622285788e33) (w 0x12d23c0c7810bf5 0xdd406686e70e2e 0x14622bcc4450af2 0x8dc2bd46e7872e)) (q (w 0x108437e86e50de6 0xa6427e82dc8af7 0xc341ad8339109e 0x10d422a44fd8436) (w 0x179c27e88e888ab 0x5da27ec0cb01fe 0x275419e835b05f6 0x13f217dca4113ca))))) (q (q (q (q (w 0x1b7c2f281e90256 0x7b409b81390342 0x13f62fd875f0d0a 0x13b20aec48d02b9) (w 0x1d7448c815d0af6 0x4cc3aa87310ed6 0x12362fd875f0d0a 0x1cfc0cb8703139d)) (q (w 0xedc2bc8505046e 0x4cc02e81eb091a 0x111c3548685026e 0x1d54398876b0ebe) (w 0x8dc28041978bf6 0x1dac21086fd0de6 0x18ec34b8a5683d7 0x12360fa8139016a))) (q (q (w 0x5760ae81eb09d9 0x15041cb842f075d 0x238c44588d10f12 0x15e622581eb86de) (w 0x15e425a831102a5 0x1cfc330870300ea 0x54e11b87190e82 0x1dac0a981eb0a09)) (q (w 0x19d405c85e702a7 0x24443af868f09ae 0xedc2fd87550e62 0xc4617d8674846f) (w 0x179c18880b902a5 0xee411b84ed07fa 0x154096815d076e 0x1a1436f8279091a)))) (q (q (q (w 0x244434786930d52 0x1d7c223875d1232 0x65c2fd87550e62 0x140a096c27f04e6) (w 0x13f40968027804e 0x1a142f280050076 0x17ec3aa87310ebe 0x179440488730bd6)) (q (w 0x54e2ae8500825b 0x21520aec33f06b5 0x3dc42d41978d2a 0x1ebc2818237886a) (w 0x13b20cac1950fda 0x27f2188c4db0842 0x9bc441887f03c2 0x1eea137c19b065a))) (q (q (w 0x86a1dbc7b908d2 0xa6416e83b704de 0xd6c19c843590be 0xee432182f70626) (w 0x65425184ad0622 0x68424f84a9095e 0x41c2f386f70dc2 0x474336866f0216)) (q (w 0x3fc06580b501ce 0x9fc13981370272 0x4ac11881ed0352 0x1b7c13881e90546) (w 0x179448c875f0d0a 0x65c3aa8731032a 0x12a425785fb0eba 0xff427640e7893e))))))) (q (q (q (q (q (q (w 0x19d41dd84d705f6 0x6443be41ed8146 0x289c0b284550fa2 0xa6416e826f086a) (w 0x2242137c3b710be 0xc460f1887f08d2 0x9bc1dcc03906cd 0xb74188819b086a)) (q (w 0x1c82137c85f0532 0xc4413780f701ea 0xc4c1ad833905ba 0x217c14c83b705ee) (w 0xd6c305850484df 0x1b3c371834d06ea 0xbde0a986ab0c86 0xc463e784690fa1))) (q (q (w 0x40417b85e704dd 0x7a409581ed0166 0x1b7c25184ad0076 0x65c48c86930d0a) (w 0x12a425781950eba 0x1d543988153093e 0x3fc2fd875f088e 0x1d543988685004e)) (q (w 0x9ba013c5fb0ebe 0x12b417b83110246 0x127c25484af032a 0xc4c19e835a83db) (w 0x13b41fe817284df 0x5ce137892d09ae 0x217c0b985e703d9 0x17408e80b3016e)))) (q (q (q (w 0x4ac01381370266 0x12b401d81e90546 0x1a4c34286df0946 0x6543ae81971232) (w 0x54c24f84a9095e 0x1d7c22387550e62 0x9cc13c85eb0bf6 0x39c2f2827104fe)) (q (w 0x1601d8005025a 0x231a013c25512c5 0x32c15e40b78bca 0x111c52c813881cf) (w 0x263208ec68500b2 0x1405b412d80b2 0x5ce0678448800b 0x4400d80170e35))) (q (q (w 0x1cc43218388832b 0xbe43548a370eaa 0x1d7c36f836106be 0x3dc10d41ed8bf6) (w 0x7cc0d087cd113a 0x7b417bc34704ae 0xc3435481e90256 0x1d7c36f835f06c2)) (q (w 0x1b7c1b0831d0bf6 0x13fa0f6c5fb0ebe 0x7b444987c5046e 0x127c25684af0c16) (w 0x1b7c1b087550e62 0x295a0f6c5fb0ebe 0x1a6c0d281f3088e 0x28dc36786d10d56))))) (q (q (q (q (w 0x17941a642378d52 0xd8417c82370623 0x17ec3af86df06be 0x75434e86e8846f) (w 0x1740fc41bf837e 0x33452743758352 0x1acc3638645064a 0x179c0df40cd8c86)) (q (w 0x69411e81f30ed6 0x1a1411b8a41019a 0xbe451b87550e62 0xdd436f836106be) (w 0x3362fd875f0d52 0x6fe44984691101 0xd1c11bc4a51139 0x17ec3af86df06be))) (q (q (w 0xe240cb80cc8713 0x17ac15181ed037e 0x69411e8500819b 0x28dc3aa87310a42) (w 0x17ec3af86a905f2 0xc420cbc4ab0952 0x1b340fe81330202 0xa643638445023a)) (q (w 0x854422832509fe 0x1a1415181970aba 0xc3451b87550e62 0x1d7c354837505f2) (w 0x47625584a90bf6 0x17c0fe80cf0af1 0x179c363805500b2 0xd1c1a283251486)))) (q (q (q (w 0xa8c52d811d0422 0x28dc3aa87311222 0xd841af82f9061a 0x1d7c35483750dbe) (w 0x33425584a90bf6 0x4ca08ec03b000a 0x7cc28282c3088a 0x1b2419281a5047a)) (q (w 0x4b417989730012 0x12ac08e82c10206 0xbe41ba80cd0952 0xd841af8a37061a) (w 0x1a1435489110e62 0x17ec3af87550dbe 0x140f482a30256 0x40e3418132819b))) (q (q (w 0x47609c89e903f1 0x4e40fc80cb028d 0x51e0cc83b8825b 0xb720cbc30d1275) (w 0x1aa409641bf8246 0x4b60f4812b0d0a 0x108406789e50dfd 0x22c02c805f0892)) (q (w 0x7b61e883e68117 0x8cc04581970259 0x13ac1fc81ed0d0a 0x1d74488891909de) (w 0x17ec522875f0eaa 0xbdc355408b8076 0xd7c3c3830d063a 0x1b7c0f4812b1276)))))) (q (q (q (q (q (w 0x1b2c3af86a9146e 0x142fd875511fe 0x23fc46b84210dfa 0x13bc27583f90eaa) (w 0x3342fd875d1232 0xc7c49d41978076 0x65e02f8005032e 0x4420f6c34506bd)) (q (w 0x28c412b89d50ce6 0x28dc36f835f0f0e 0x1aa40fb80430d96 0x1a1409b8139016a) (w 0x1d5447f875f016b 0x5c41af42158bf6 0x4dc0fc81a5042a 0x1d7c35486850dbe))) (q (q (w 0x17ec3ae891909d6 0x65e0668005032e 0x85648683d111b1 0x54c28282570979) (w 0x28dc3aa873103e6 0x54e17c875f0d52 0x136c1da83470a41 0x1b8437b83b30842)) (q (w 0x69419286c70d92 0x1d7c3548a3702a6 0x1c120a9c2f907f2 0xf5c03a84210cc2) (w 0x241d88420847b 0x123c0a186890dee 0x4cc11e81550172 0x140c0d0821b0196)))) (q (q (q (w 0x17c10a81530636 0xc3417c812d00b2 0xa8c095893b06be 0x1a3c34286df03d2) (w 0xdd451b87550e62 0x13ac1fc875f0d52 0x17ec3ae891909de 0x86c0d0850282a7)) (q (w 0x4cc02f80cb042a 0xd7c1868171025a 0x1b7c0f4812b1276 0x1aa41ba87550e62) (w 0x17ec3af868507f2 0x13bc002803b02a6 0x17ec3ae891909d6 0x22a0a9c197019a))) (q (q (w 0x22e0a980cd000a 0x104a066c22b0459 0x24421385a5073a 0x6c1b4415389be) (w 0x7cc11c81b082e3 0x4b416e805d03a2 0x21043ea82990246 0x231c1a18349068e)) (q (w 0x1aa41af833905f2 0x17ec186875f0dbe 0x22f400282a31276 0x1832002c08b0fee) (w 0x29444c5408b87aa 0x4b611984cd1482 0x65e377873f0aed 0x8cc5208a510b25))))) (q (q (q (q (w 0x9cc36f868504de 0xfe449641b184f2 0x13ac26687870116 0x6c4397876f09de) (w 0x6c6254827904e6 0x164a05bc52f016d 0x29045288345063a 0xd7c1b0826f0466)) (q (w 0x13ac39786df0d0a 0x2dc00242158952 0x2de189815c800b 0x57613982790d65) (w 0xd7c18e83471259 0x169c0f0851a8473 0xb0e2f5883c847b 0x1d12002c0050d45))) (q (q (w 0x229c00d8011002e 0x18a42f6839085e7 0x141ff88aa85ef 0x3240c880a085f3) (w 0x9ba192c7d90623 0xf0a137c7870f3e 0x2840c4828f0512 0x17c3c2842f0322)) (q (w 0x1f6405a80c90246 0x23fc45588d5100a 0xd7c19c831d0e4a 0x1b7c1b0831f0f92) (w 0x1b441a643758e5e 0x62414783c2869b 0x235440281910142 0xe2600288e68313)))) (q (q (q (w 0x1b7c37d80b71259 0x1c2a1c8c72f0e4a 0x13bc1b9857307a2 0x221c23488990722) (w 0xe4643588d31006 0xec63c3879f016d 0x9fc13982790721 0x7da1d9c4cb09aa)) (q (w 0xd1c0e9835f12fa 0x18444f2831d125a 0xc0c3b780cf01ba 0x27d41b9805f1486) (w 0xd1c1c843b58762 0x1b5c1b0835f063a 0x22641da841d0df6 0x221c1ba846909de))) (q (q (w 0x237c43588d31006 0xecc26584d5098e 0xe46455884b09b2 0x221a11cc23906c1) (w 0x18a42ca85d1085e 0x9c413f83550f0a 0x3d40af435591be 0x2a4044818110da)) (q (w 0x10bc0c8885d00fe 0x17c443878506ea 0x1f6405a80c900aa 0x15a41aa835f0692) (w 0x23fc48487c90c1a 0xc3418f831d0dbe 0x161c39787250e46 0xe24318839109d6)))))))) (q (q (q (q (q (q (w 0x22ac272884b05f2 0x230c304803b11be 0x17c41c440b5800a 0x12a44fd40b5816a) (w 0x1b5c186899882bf 0xb401582390436 0xdec37783af02ba 0x1f9c43683cf0852)) (q (w 0x146428e85a503c6 0x119c2ee843d0876 0x132c26c87d90246 0x131c47383b109aa) (w 0x21ac469880303d2 0x1e120c0c15f072e 0x9c413f85d5085e 0x21741f481648437))) (q (q (w 0x1e40c48191075e 0x17c07a8785085e 0x78c0f8886d00aa 0x32416e81d103c2) (w 0xce41a487d90246 0x13e43e4821b06be 0x1834186831f0ad2 0x23fc47386110c62)) (q (w 0x1cbc39286df0d52 0x212c14c818109d6 0x148c30484e50256 0x57c29388cd072e) (w 0x2d43a488c3110e 0x1401d88df1156 0x2d636f835a80f3 0xcfc1a3831b0d65)))) (q (q (q (w 0xbda0afc35f06c2 0x1ac44968743067e 0x86e00288868303 0x8b2066c9910199) (w 0xa3c1448189069e 0x201421781910142 0x1c03b40a191aa 0x27c04e83470476)) (q (w 0x1b64333835f06c2 0xaf40218636800f 0x4e411980cb0dda 0x10e34f8993026e) (w 0x1e1402f827f000e 0x197419880c90142 0x129c25586ad0f92 0x21ac469880309ce))) (q (q (w 0x132c26a84c70532 0x1f6423488990246 0x282003c8e509b2 0x55203bc1230192) (w 0x19d41b980b907ae 0x1a3c392813309de 0x112438889110d0a 0x1e1403b87c901b2)) (q (w 0x200c02e805900be 0x237c455886b11a6 0x27204fc7d91096 0x10403b878504fe) (w 0x5cc06c86750f92 0x244409b81390466 0x1cbc39286850cd6 0x22ac435880309de))))) (q (q (q (q (w 0x1f2204ec7d91096 0xdcc03b837110d2 0x237c43588d30f0a 0x1a0c02081368143) (w 0x7e411d86a70136 0xcfc1a381a10a42 0xd7c1b082bd13ca 0x199c06580cf01ba)) (q (w 0xa8c2b783030db2 0x12fc1f9415584fe 0x21b42c1837b0102 0x14742d281e30fce) (w 0xe5c23385dd0a32 0x5542918527119a 0x1f2419880c9093a 0xa6443588d31006))) (q (q (w 0x239423488990246 0x626384813882ab 0x1bbc0aa80d902be 0x28413f841d13ea) (w 0x1c04f809d082a 0x13643ec84691132 0x200c26384d50996 0x237c455886b11a6)) (q (w 0x100431440079096 0x1b7c1a48a5105f6 0x242439786930d0a 0xc9413c82730e46) (w 0x21ac469880304e2 0x24d4311409d8f92 0x160c050c289013f 0x644117885d1476)))) (q (q (q (w 0x1f642908077093a 0xce41a4833f068e 0x1b7c04e835f06c2 0x200c40282a30e5e) (w 0x11a444c88d511a6 0x17c3c2842f00ba 0x55647287c90662 0x1ddc36f869305f5)) (q (w 0x9cc02e8a510c52 0x18a20afc34904f2 0x57c33d82f79212 0x200c13883250692) (w 0x17c3c2886b11a6 0xd7c3b8862882bf 0x160c14780a085f3 0x12740c8885d1476))) (q (q (w 0xce41a487d900ee 0x17c3c288d5100a 0x57c17c40a18662 0x55427683fb07fa) (w 0x28402f8785085e 0x11a444c84ab0f92 0x6020afc8e5093e 0x24241af827304f2)) (q (w 0x13b439787230dbe 0x1f24050815f06e6 0x127c25084a70956 0x237c43588d31006) (w 0x17c234889911ca 0x12fc25b87e682bf 0x23941fa81550637 0xbec3ec41558f92)))))) (q (q (q (q (q (w 0x9e405880850322 0x1e14469827104e6 0x200c43589e50cca 0x12fc42e8076864b) (w 0xd7c1a480a10fb2 0xaf40aa8a27064a 0x33c06c87c90662 0x1a143498a530196)) (q (w 0x57c275872f0dbe 0x16402f8785085e 0xa64472805500ba 0x7a446f88e7000e) (w 0x11a444c803b00f2 0x230c455821b1096 0x1a141194077800a 0x9fc3c2872f013a))) (q (q (w 0x8cc52882fa813b 0x1ddc36f86850d26 0xc443ec83490c52 0x27427683fb07fa) (w 0x9cc13c8785085e 0x234c401827104fe 0x7c204ec7c910d6 0xb7429081d1034a)) (q (w 0xce419f834701fe 0x1aa41af8361026e 0x188a050c6df0d0a 0x171c04f41558c06) (w 0xc44147828910ea 0xbe43c283490fb2 0x13b420a83fb0832 0xcc404e80a10e5e)))) (q (q (q (w 0xa8c24f84ab0f92 0x23544698803100a 0x11a444c829911ca 0x36404e80a0813f) (w 0x13ac39786850272 0x234c40182a3013e 0x27623488990532 0x9e41b9890f0301)) (q (w 0x26a04fc27f04e6 0xd84376823b0082 0x1b6c09b81390466 0x1a9c4d986690d06) (w 0x1ad40e881a503e2 0xce419f834705ba 0x48c3ec409b8776 0xd7c1a4809b02bf))) (q (q (w 0x13b41b980430db2 0xcc404f80a10e5e 0x128425384ab0f92 0x21ac46988030546) (w 0x212021c29911ca 0x290439d82fb0cc6 0x1e1421783110fb2 0x9c413f827304f2)) (q (w 0x5cc06c87c90142 0x1a4c48881390466 0x1cbc39286df0d0a 0x1dc04e804309d6) (w 0xa6400384691132 0x234c40182a31096 0x1e447388c310d6 0x14455803b11be))))) (q (q (q (q (w 0x1447385f10436 0x108c21487e6800b 0xee0d88214800f 0x13141f9404389b2) (w 0x4403d85690b86 0x23cc28c80f5006e 0x177421e843b06d6 0x1c40f1822d08ce)) (q (w 0x192416c834f0196 0x48c0a98a0704c6 0x222c25480430f9e 0x11ac31588771112) (w 0x2414272853f0e0e 0x220c3f588810fd2 0x1de171829910a2 0x22043f480431115))) (q (q (w 0x2954312407990a2 0xae40e5824b0196 0xb8c14c899502fa 0x36434f813280f7) (w 0xd6c3dc80ff0db2 0x1ec186833113c6 0x18ac44584d90692 0x7a43e780791112)) (q (w 0x1f4025407985c6 0x2c14780fb0322 0xd3c0f3822d0026 0x281c131864905b2) (w 0x11ac43b80790246 0x24140f4812b00ee 0xb8c14c88830fd6 0x159c180822a8097)))) (q (q (w 0x98c41280cc80ef 0xec4448463140e 0x1fac44087e90f9e 0x11ac43b84c710a2) (w 0x7a444182e30096 0x29c03e87b88077 0x8b4529828f0956 0xd3c0bf81850196)) (q (w 0x48c50382630c92 0x131c23588770076 0x241402a82e30096 0x144b488830fd6) (w 0x77 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,74961813346609485027024921),(3,9150670547930928717944),(4,14794586003383372529668),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(19,389329884951174371177439045442866040242194),(29,40047618294784893113936348458061602825),(33,21104029996758603857020956172762734617),(56,1121523314164293729),(59,76171587928187214358814888),(61,348491185613292233344422095339078533496917),(65,1067457028019355804),(67,117661972291668),(69,1711436584052203597),(70,2515288693821595319438654726225964),(73,2793753),(74,186930197864468),(81,15089733908562725355524),(82,12544488600940107702325),(90,29058646076),(91,175930384293947),(94,7748447747163028619411),(100,968373436358566035),(106,136354877923448),(115,846776247694688277),(126,11275001896),(129,235846922059796),(142,31433842382078812268691464),(150,3925312288806579672344438459752492960825204761),(151,10330559503190271901704),(152,3394583729276255895560),(163,108312969494662),(165,154487558414356),(166,8191196642473344655502),(169,8892371093253319286929),(170,1139540462862303419),(174,14905446625006944854050),(175,9150553435095270621214),(182,12080308276),(183,3350807),(184,579421832443704368047410167940),(185,1531274456545304595),(190,1121499673590669445),(192,4259615214973086965939501976721855833262358562),(196,176473294143496),(202,8634103167071704154212),(203,2271899778577775274351287710793772),(223,7932955736241568268447),(227,810742502202318980),(228,14227791956),(229,1026915284316102788),(230,1026919682362613892),(231,1026919682631049348),(234,10847144912193109417990),(242,819750800968704134),(243,1035923583082487942),(245,64984780886189499684003856),(246,175925082054687),(254,14351864145614343290884),(255,1121513968449011796),(256,153940822007830),(270,14794766160564486242338),(276,1387155418031357977),(277,8412562077158187901096),(281,1261054627659587589),(283,14429438036),(284,435582533688797989721098124775944863744034),(286,8892375605650314944687),(305,828762948898250902),(306,3726481016211246317576),(308,7047444454062500708488),(311,68725651234847),(329,117658214195228),(338,1878056573977665577),(343,1017933926738911410),(353,117659958976598),(359,3726625137997465722888),(377,981902380337037398),(379,1860056472475123774),(380,572017632124321840),(385,414377896640151560),(387,124258908332187),(388,187470759501844),(397,9335169515514481582200),(401,68725181423645),(405,9335106447525364908189),(407,14362787894),(410,136902620135508),(411,76169374120719644240347284),(422,120897230824728158263427102),(434,1468229558850871302),(435,887298196832829572),(436,896305396087570564),(437,950348591616016516),(438,124804368744580),(441,277330608654923736974124138512),(443,1459221259950268420),(451,954875284611965060),(453,1026937276964839556),(454,9150553435095270719608),(464,963883583378350214),(465,1035945575865442438),(472,69827377725499),(477,15053020595190753755202),(479,923326993851793540),(482,932334193106534532),(485,986377388634980484),(486,119860593524899),(493,484579372508107798630571985681493877096482),(499,229254349103172),(503,136353871233108),(511,9150553403207352852573),(513,14362771508),(514,138550679928919),(517,554661822473859659052858130574),(544,981902380739747986),(558,229252201357332),(576,8053850136),(577,136904298184728),(584,136903493222440),(586,8560320698775009263749),(587,32988905996308),(590,1139531116677685405),(609,10920981453922841731110),(614,1585320401255964703),(624,1638487),(633,128658297356515),(635,3547445),(648,1753288),(650,208915598770229),(688,1135039063399170220),(691,138555311210682),(694,34155991781797500155437104),(695,8539359963302585398318117895217160),(696,1711436585461260333),(707,563003286044246076),(711,1080994217999302828),(712,1053947328648847525),(721,8523301086745796616327),(725,131957436039342),(726,131407076245678),(741,64079267108596195745497141),(771,131957435981998),(796,16107880560),(798,1261037034399662085),(799,62870525954605979326881928),(800,2555846082063747991168796903096350),(801,14352044302795457003554),(802,14942159955973048942596),(803,3318039),(804,579411555725583813176189960340),(805,72845455256526777146785932),(806,544750442628953971534915158044),(807,117659019501608),(808,963862685744357416),(809,35560682710830039868277937018549641241),(810,8449455563656272453805),(811,1126024165952250003),(813,3318025),(815,1638521),(824,15302574180),(826,1744450650320982405170890815881220),(827,1153060608666992819),(828,689133764974985270),(831,76473745654672370307825840),(833,3514649),(834,3547417),(837,3350811),(838,3514653),(839,3547421),(840,3383583),(841,3547423),(844,3252519),(847,3449113),(849,14362288214),(850,34088887427108),(852,3547433),(853,14499618255385133416482),(854,14352044320389790793794),(855,16912449657),(857,14905446625006743552034),(858,15089914065743839068194),(861,1585320401457291293),(862,175925887311889),(863,209460992057380),(866,209460522156052),(873,756685010740740136),(879,3547457),(883,8781695141208057897161),(885,3252551),(887,14942340130748496445506),(888,4612194980716322660377),(890,3252585),(892,123157516910679),(896,3318097),(899,1153058409375260853),(900,2629913),(903,16711950462),(905,16711139424),(909,1026900988382969956),(910,109960961769604),(911,1044961022799618212),(912,954843394345042004),(915,270242367599198228),(916,3023201),(917,16912449623),(918,1134987379439861884),(920,3416421),(921,3449189),(922,3481957),(923,80273342496894),(926,1080944183911415920),(930,963850593599782998),(932,16643981367),(933,3481969),(934,8523251547150365376687),(937,819735405523927094),(939,131951059410985),(940,968375087236669593),(944,1035908187637710950),(945,684627416702812184),(946,1711436585461653564),(947,562996686692261908),(953,1008886589873487968),(960,18858582120),(961,563012082606768169),(963,208915598639163),(971,810728206269186100),(975,3121473),(982,8523404684932469547160),(984,70730683699002957085638806),(985,810733700538114069),(986,1121496924677243028),(987,1387164214124421140),(1009,68915560935102388437680265),(1011,1117012568181407864),(1023,4612194980714644938793),(1030,54407860551667615931891737),(1032,623977397139857511869121265812),(1042,12819210398),(1043,1080968925809049744),(1045,1044962122512515238),(1047,1121523316177813670),(1051,25300549692),(1065,1080989263351193705),(1067,136353871995000),(1070,9150589481488032718968),(1072,1531277205324406809),(1074,29319845709414273399365657),(1078,1116972980930379896),(1079,1585335794821406800),(1080,136353737015382),(1082,633901773306272447823716139170),(1131,1711436584656273485),(1141,2892057),(1142,828761848849604741),(1143,855785096552554646),(1144,229254349103124),(1146,69823140833611887920095368),(1147,3468379737509561810952),(1148,963857191877664901),(1149,1387155418501259289),(1150,3383639),(1151,3416445),(1152,3121505),(1153,563009333559541852),(1154,900799093062967305),(1155,1071984270166614182),(1157,169328347684889),(1159,210562987049040),(1160,3416405),(1161,187473242865756),(1162,8560329705973257527465),(1163,8560329705974398525606),(1164,3514721),(1165,3416373),(1166,562996686692261913),(1167,279249566853939220),(1168,2576140873485644109582156943425570),(1169,3449173),(1170,20737130544),(1171,1445688469291827220),(1172,621503028255454755554388623508),(1173,9445872508951536042172),(1174,2150158270771006118241827568320546),(1175,846777897163399315),(1176,7933005284632488460420),(1177,16643981399),(1179,28187287600),(1180,194069977014292),(1181,66527433293872),(1182,2793781),(1183,187470289600532),(1184,382843355278901268),(1185,110511187230806),(1186,136902620684374),(1187,10268639318),(1188,3837377677627759034388),(1189,3579082728199984545812),(1190,8781695141206178586793),(1191,9334881264245931221140),(1192,3514709),(1193,1153058409375244457),(1194,1044936279962443912),(1195,1153060607593250925),(1196,13577880060690827116592),(1197,950360688727212182),(1198,16913186940),(1199,14228070484),(1200,75564874335441879278280861),(1202,127007486173270),(1203,1638455),(1205,896317493198864519),(1206,563000534983155732),(1207,563003283292323869),(1208,4169419057209629024276),(1210,8560320698775009566884),(1211,14362001463),(1212,68725651259452),(1213,828761849185280148),(1215,1017933926403367090),(1216,10201260056),(1217,119988322814686348131360772),(1218,981897982155833470),(1219,175925417607197),(1220,175930383663135),(1223,623994323983129723818510745796),(1224,9335106447525834768546),(1225,3449129),(1226,846777897297813668),(1227,1071984270167023782),(1229,846777897163235461),(1230,563003285909930044),(1231,5111761502069798697521240633606277),(1232,262473514794756239832709087236),(1233,828762948898160788),(1234,9335097462319832735940),(1235,8560329705971109666951),(1236,1069618581506773910340428619824),(1237,1022420481855627428),(1238,1022418282630906004),(1239,1126024165750956215),(1240,9334881264245931221139),(1241,3481897),(1242,8633900483645847994530),(1243,9334881264245931221125),(1244,1139534965237235890),(1245,1531277205324603421),(1246,8523224525002509566087),(1247,209463139803204),(1248,563003285439946777),(1249,563000536660877337),(1250,67102393539577835217404049),(1251,34088887427092),(1252,900799097895395409),(1253,176480005750844),(1254,68726724927536),(1256,136903559659604),(1257,136901412159542),(1258,14610298719827390726178),(1259,3121433),(1260,16711139412),(1261,12214845527),(1262,1491031),(1263,1585329197751713809),(1264,563009333559468052),(1265,6973698022811108622486),(1266,14647012050793696116740),(1267,8449437547608159715461),(1268,2433305),(1269,8818399452329718202543),(1270,75868175800576053846638739),(1271,67102393593621030745907350),(1272,123314603042287727034376258),(1273,1080989268317282413),(1274,14610298737421724516418),(1275,1121499673590669476),(1276,28186230832),(1278,8633927506343123763357),(1279,1445724207111176252),(1280,34156139369260889183748144),(1281,1157562001888608368),(1282,2531609),(1283,1121500773102297238),(1284,9335097462319832473764),(1285,1950105371452669977),(1286,1080961229026295973),(1287,70728949673533180319285396),(1288,414377896640167956),(1289,1126024163603161235),(1290,954848893111279751),(1291,7010591510958326341767),(1292,8892375604550803497161),(1294,1071984270167023814),(1295,2031703),(1296,25300549680),(1297,138551888150589),(1299,125355601207437),(1300,64079746868077093224218708),(1301,1139540462862303411),(1302,1261023840260128773),(1305,175929444237353),(1310,3023129),(1311,1585329197751697485),(1312,1261030437732687879),(1315,1117018059497611305),(1317,1585336894333083733),(1318,7932924193449842868350),(1320,1261054626988498963),(1321,436900847076155412)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751260,get4 s2751260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc36c869f025d 0xcc44f1835b0f72 0x2224315807b061a 0x222c26c83490086) (w 0x214444087e90f9e 0x7a4235887705c6 0x288c064871c8097 0x1c1c43f862b03c6)) (q (w 0x6840fa85230a4e 0xd6c186899502fa 0x1a0434f89b30db2 0xce406581d10272) (w 0x48c503864905b2 0xb8c14c88830fd6 0x12e43e88390096 0x1e63ed84d911d1))) (q (q (w 0xb8c4ca817d0395 0x2162d3851e80f7 0x279204dc18906bd 0x2765208a510466) (w 0x281c4f1882500f5 0x28600b8146813f 0xee01d804b0009 0x12e257831f12f1)) (q (w 0x1bba066c9cb06b5 0x27d2097c4d50996 0x147a0bfc4d50996 0x294a0c2c5a512ca) (w 0x26120c4c4ab01b2 0x1c8a0d2c8dd0036 0x259c01d41b185ee 0x68419689f68077)))) (q (q (q (w 0x264c43081f30f72 0x8b436b86d91222 0xce41a781d106be 0x48c503826305b2) (w 0xb8c14c82810a5a 0x1a7c48c812c83e3 0xd7c2cc86d90dba 0x1f3c26c834905f2)) (q (w 0x21dc2b6888b03e2 0x20e4296828108d6 0x22043f5888310a2 0x4b643e88850fd2) (w 0x7c60fb89e9026d 0xb5447781d101fe 0xec09641d18532 0x2a201dc967000a))) (q (q (w 0x13aa096c18302f6 0x12a4529417b8952 0x6740cc82b68307 0x4e447584ec83e7) (w 0x119c2ee851c83eb 0x85625483e683ef 0x7607b80f90039 0x3de1c9839902e1)) (q (w 0x720b8c9ff06c1 0x99c0f2401d81da 0x27e20f2c51d0a32 0x17d4468421b8d3e) (w 0x13ca17bc5f10477 0x17b444e42fb8aca 0x17b43e143119122 0x210c2f6884e864b))))) (q (q (q (q (w 0x11cc01d42f785ee 0x23c056403b800a 0xd443a642898512 0xdc601d887886ab) (w 0xd82181c0cb0605 0x1b7c399825307b6 0x1354265807103ce 0xebc16a876f0ed2)) (q (w 0x51c09686110b0e 0x46c0d08a27061a 0x19243da82b90242 0x21643f887f3114e) (w 0x223425483b10532 0x4b645082e308f6 0x1da427788d706e5 0x112448889230e4a))) (q (q (w 0x32c52984d50996 0x12a402187d3025a 0x18cc44685af085e 0x7a4272870708f6) (w 0x22bc45288590fe2 0x22841b8883d115a 0x17c3bf8055000a 0x17b4451412d8076)) (q (w 0x4b41c4c54506eb 0xec0028371115e 0x1c9c06c87bc825b 0xae407f830d13fa) (w 0xa643f988a70c92 0x1da446b82388723 0x112438889230dbe 0x32c52984d50996)))) (q (q (q (w 0xec43e983550722 0x228c44684a90086 0x4b40f7852708f6 0xa6445288590fe2) (w 0xdc441e88af05c6 0xec45680051142 0x4dc4eb8610825b 0x192415c80ff061a)) (q (w 0x10c3e983030532 0x1fc43f988a70952 0x7fc41e88a510b2 0xdc445688af025a) (w 0x1401d883d05c6 0xb5402787448087 0xa6404f88250176 0x224053409f85c6))) (q (q (w 0x4b64d881910e8a 0x2cc52989e502fd 0x4b43de80fb0956 0x90451380cb013e) (w 0x5f44fb82b90ada 0x194c296828100f6 0x18ac44688af1152 0x7a4095870708f6)) (q (w 0x228445288590fe2 0x20f4171829906e2 0x17402a8043000a 0xec02f877f00b2) (w 0x13641a482f8813f 0x22bc1c48370825b 0x7420bfc03b000a 0x14b4140856f126e)))))) (q (q (q (q (q (w 0x18ac44688a90ca6 0x5fc383847b013e 0xa641b888a10086 0x1401d883d05c6) (w 0x1401d8976800b 0xee20485aa800b 0x39a021c27503d9 0x9ec1b0409f861a)) (q (w 0x5fe0eb82d481cf 0x18720e8c0ef0571 0x1d2c2dd41ef8afa 0x8e602389a683ff) (w 0x14c133851703cd 0x7f4371837680a7 0xaec4bd81ca8607 0x16040e085088397))) (q (q (w 0xdde29f85fe86e3 0xe2628c80710a35 0x17fa1c8c4f10a11 0x13c428343998a96) (w 0xece2b483b18a72 0x20ba1dac26b13d5 0x285c50343b783c6 0x18ac1cc43b98532)) (q (w 0x14e427883888787 0xf6e29c85fe879f 0x279a196c32d0ca9 0x13c42f143e781ea) (w 0x40e08186c287fb 0x21ca200c3190ffd 0x1132211c8350be2 0x21ca21ac0d90956)))) (q (q (q (w 0x134435d44478bde 0x118e1ca851888ab 0x71a071c0e3054d 0x111c42c448d8496) (w 0x12963b78610888f 0x112a25ec3870a15 0x1422262c36301be 0x93c2b044d78562)) (q (w 0x136e278850a849f 0x147a184c3090895 0xa042dd44f3872e 0x13f618c861289f3) (w 0x2c2280c90f0c51 0x4d2282c42d00fe 0x134c27540938126 0x14860ef820a826b))) (q (q (w 0x21ac293c5e510e5 0x15be2bf85068adb 0x141a2b9c29905b1 0x1774246c50b091a) (w 0x15e60ee820a8aef 0x15ee43185ed10e5 0x17fa223c477088d 0x1d542fd45938c56)) (q (w 0x17460ee82d88b87 0x164a271c3c109c5 0x111c2b6460b8a7e 0x15b634c81d4888f) (w 0xae2306c249038d 0x6ec4d1463785be 0x1b4105463b85be 0x119416c46538a92))))) (q (q (q (q (w 0x198618c835a8cab 0x5c008801b0e41 0x3c43904663912a 0x9842d5466581d2) (w 0x6ec14d82b68ccf 0x19ae25489028cd3 0x91c336c039038d 0x175c284866f8a0e)) (q (w 0x18ac2be892b0c3a 0x1a5627889148ce7 0x556116832b02a9 0x1a6606980e50145) (w 0xd601a802b0409 0x202234ac53d0d29 0x161a34dc7f10bde 0xb5234ec4af063e))) (q (q (w 0xc1450946a783ba 0xd612180348d63 0x1a6e3f484730d35 0x26e02f827f0135) (w 0x200a35dc4d909d5 0x1a6e404869b0bca 0x1b1e0dc802b0415 0x4ca364c1e1132d)) (q (w 0x17c09c46cb8f02 0x1b3e0e08a088d9b 0x144e2f1851308cd 0xe1a368c4f10dcd) (w 0x12a422446e187d6 0x2160ec80848dc7 0x76628d840d0741 0x12d2372c4a7147d)))) (q (q (q (w 0xa7c4b044b587a6 0x1bb649e84488dd3 0x170a379c039070d 0x1e522e1c2a91236) (w 0xfc41274447888e 0xee617183b8849f 0x1992262c4c5088d 0x150c042466581e6)) (q (w 0x2362ae808c810b 0x22a339c54b0ce5 0x1bc3c2408b8962 0x129c1dd44b1903e) (w 0x6c05046f78942 0x1bee48287988143 0xc0a37ec1af0551 0xb9c2ff43038d36))) (q (q (w 0x161414785d48dff 0x1c1649e82ac8e07 0x127c385c30d0892 0x164a38bc61d0c3e) (w 0xfa437947198aae 0x1bfa391c5090de7 0x17cc46647338aae 0x65239fc5e90e77)) (q (w 0xbac0e84195917e 0x136426988ae83a3 0x1f4c26887dc85d7 0x17ac42742eb85d6) (w 0x17a416144d38bca 0x212c2fb88aa8587 0xa6431b42c38586 0x13b41e984ea8c6f))))))) (q (q (q (q (q (q (w 0x1d0634d892087a7 0x220fec69b03f9 0x1a6c05140098d36 0x1d0e34d89e48147) (w 0x1aca322c69b0c89 0x1a6c35a46b38d36 0x1dae34d89d48d6b 0x1aaa321c69b0c85)) (q (w 0x1a6c10e46ab8d36 0x19d634d8674843b 0x24b20c0c69b0301 0x1a6c0ae47718d36) (w 0x27634d809c82bb 0x1a623bec69b1305 0x11b445546998d36 0x11f43ce446d8f4e))) (q (q (w 0x1e6a236c46d08d6 0x1cca34dc88d08ee 0x10405147958c56 0x544068817502ee) (w 0x1040bb40d181c2 0x34c34c814102ea 0x1a2c38a80d1096a 0xf4c1fd83bb0d5a)) (q (w 0x1a442af84eb09da 0x10636e89190daa 0x1dc2068c53b0da1 0x1ea2070c37304f6) (w 0x11b434d41518b26 0x241c32a41758bf2 0xb9c0ee85470a3e 0xf3c44781a7102a)))) (q (q (q (w 0x2744235883b1122 0xd2431485950d4a 0x17c42f685ef09b2 0x9ec438889884f7) (w 0xb6213dc5e50bde 0x37c4e344b5920e 0x21f424287a08cab 0x121443f4691879e)) (q (w 0x16c427f86910f46 0x84c10b81810b66 0x12a422283fb0082 0x133427584ed07a6) (w 0x1b5c36e87311232 0x157c2ca835b138e 0x195422385ed0c52 0x1061a484d904f6))) (q (q (w 0x13c40ee853d0a35 0x1e9c4a188868303 0xd2413d86550082 0x173a020c5e50bde) (w 0x2d43bb42138b5a 0x1962020c3490082 0x9a05ac06103fa 0x19143a186b30d0e)) (q (w 0x85e2688a52804f 0x9ee26484a114a5 0x6c00880170ee5 0xb410343d39166) (w 0x176c30e4445841a 0x17942f388d0888f 0x157e06b87ba89ff 0x16b62ef85490a35))))) (q (q (q (q (w 0x27d22d8c2df1329 0x26d22d9c4cf0992 0xb9c16d82d703ae 0x3c417089e68cb3) (w 0x38e18b80e28d0f 0xd92024c0490741 0xb621b2c9f50dd6 0x154428446918232)) (q (w 0x142433685068d33 0x23542f288dc8cdb 0x1ab62f888dc8d37 0xe82368ca210bf5) (w 0xb5236ac47108fe 0x17b446e46eb8532 0xc3c18a86b48e2b 0x1ebe2f688c88e63))) (q (q (w 0x119a38ac7151191 0x14323e2c12312b6 0x22ca0fdc20303f6 0xe240f185190daa) (w 0x15941e488dd0f5e 0x146c38a42038ac6 0x80e2b185650406 0x80e10186ad108d)) (q (w 0x220c10185450e29 0xf2636f89a88407 0x1a6a2b1c64502b9 0x5cc33a42038406) (w 0x1a6e14083588acb 0x13ac27684a313e1 0x41408680a28d5b 0xd1c19f86b28dab)))) (q (q (q (w 0x1ebe41b85fa8e2b 0x1dc23eac02f070d 0x127c27747db8832 0x69c18b82ac8fd3) (w 0xc540d682ac8fdb 0x3bc170894e8fe3 0x15b62b6876a8fef 0x14723ffc5df05b9)) (q (w 0xc54156480383c6 0x12ec3dc41a38346 0xd143b5480990f6 0xf641814835867a) (w 0x18321ecc4490896 0x175c28340318062 0x20de29b85068c1b 0x20da423c58b038d))) (q (q (w 0x80c116483789e2 0x2156101899e845b 0x19223d8c2030f61 0x80c19546498406) (w 0x216e10189fc8657 0x164242fc203131d 0x80c4c845918406 0x218e1018a0e90c3)) (q (w 0x21d2008c2030021 0x80c00b48698406 0x6e101801a802f 0x55207bc20301ed) (w 0x80c05041558406 0x80e10186588143 0x1d822b6c2570ad9 0x1966008801b002e)))))) (q (q (q (q (q (w 0x153c0db85810a11 0x6740cc82ba90e3 0x136e29e84da90eb 0x220e18783150d65) (w 0xe56212839511e9 0x224e143828d0459 0x8b244ac1bb0b61 0x16c21a7c351069e)) (q (w 0x3d43b145b18366 0x812453c78b01d6 0x12ac3e648b3808a 0x3644a787cc917b) (w 0xa642e848bf8196 0x17442ef89149193 0x152448a48d58a92 0x224c10648d78ec2))) (q (q (w 0x216c1a7817e9127 0x33c06e80a282ff 0xdb446b871c8147 0x1a543038180819f) (w 0xea414f889291af 0x15640ee88d50ba2 0xd3c4f7822c9127 0x6742e887fa91b3)) (q (w 0x204614c881091bb 0x6643f087b51009 0xae44bd817e91e7 0x17cc416417f8532) (w 0x7660ec851c905b 0x3643d349058a8e 0x17cc3b049098f92 0x17a438788e6921b)))) (q (q (q (w 0x5fc17588ba921f 0x248639485ba82ff 0x115c487817f1065 0x1eaa0bfc5e911e6) (w 0x19e4496c7cd01b2 0x6e406582c110c6 0x17a449ac8e70f6a 0x17bc0bf88330196)) (q (w 0x24de2f480cb11e6 0x16b416d826b0c0d 0x16b60ee88d50ba2 0x243c45d84a90b0d) (w 0x253c15c830d11d2 0x3141b548d58532 0x24d2487c2fb0bc6 0x20cc06585e911aa))) (q (q (w 0x32c47989370bde 0x216c2d849358bd2 0x24e22d8c351069e 0x1d9a22ac4550956) (w 0x17bc39b4937863e 0x98c08981171273 0x23cc3da885b0372 0x3be14c80ef03a2)) (q (w 0x49a0e8c4a9042d 0xb542d8825d1166 0x85e14c885b03ae 0x199c1de838b0729) (w 0x147c3168487104e 0x5fc46a4827841a 0x3ac15a821682ff 0x22ce0908736856b))))) (q (q (q (q (w 0x17fc10685c90c65 0xdbc2ad847f075e 0x172646389491116 0x23442a388270bfd) (w 0x1142e487950be6 0x49c1dc81db12d6 0x22540d081b31166 0x115c22182b513ee)) (q (w 0x202c07a80eb0532 0xb640ed8736856b 0x5fc07580f5056a 0x24d42f480ef0bde) (w 0xe82077ca1f0532 0x147c31687ad0752 0x24a4487417f841a 0xd3a15ac1d703ba))) (q (q (w 0x19e201ac2d3006a 0x156c38345c98582 0xbec2f1888b0c2e 0x5fc2ff46178532) (w 0xed406286170a8e 0xbfc43085910e6e 0x115c22182d51022 0x172414c82b90c76)) (q (w 0x18ec15a87b50372 0x1ed40dc82990572 0x8342ad888a82ff 0x76c02282ff0b22) (w 0x1ed415c817f0772 0x5fe14c85e911e6 0xad605d80f10e6d 0xad407d8035024d)))) (q (q (q (w 0x5f439b40358176 0x2ec14c82d5006a 0xad62f988d0806b 0xc342f987670f85) (w 0x17262f988ce8b23 0x75c2c8c8610b22 0x24d40bf803503ba 0x115c50f80ef0bde)) (q (w 0x5f448646178886 0x110c01a81dd0c2e 0x17bc0bf80bb08ae 0x3ea01aca1f01de) (w 0x185e05d800b022e 0x5fc30b880b0069 0x17bc0778a1f0886 0xae44308336806b))) (q (q (w 0x66c464859082ff 0xcde14c826305b2 0xbec11686b10e6d 0x5f44fb88950366) (w 0x66c0ed817f066e 0x2324503826305b2 0x287c07785ef006a 0xd60b68299126a)) (q (w 0xa3444980490419 0x9ac303840d045a 0xb6c2a38907122a 0x12616c829f0bbe) (w 0x225410b8331100d 0x151c2ff40ef8376 0x1c1c31688e882fb 0xeba0bfc8c70aa6)))))))) (q (q (q (q (q (q (q (w 0x15841de842b0746 0x7ec4308243052e 0xdc0eb81dd041e 0x3ec00786c700da) (w 0x3bc2d784870c2e 0x1c1c05d8a030276 0x154c31d81bb112a 0x23a2036c17f118e)) (q (w 0x66c463889510c2 0xa64036826305b2 0xb9c16f883080db 0x146a01ac5e9006a) (w 0x24c22540ef8b4e 0x4ee2c5822c8127 0x14820bfca090459 0x26ac0bf41fb8a92))) (q (q (w 0x83c12d88610cd2 0x1b84284417f8416 0x1d0c2d942178a16 0xcde36f875085f7) (w 0x5fe0dd895502fd 0x20e201ac03513b9 0xdc37043a38bee 0x210a290c50b0a12)) (q (w 0x7ea2c8c5f30bee 0xe2c47a41fb80ce 0x984333803b077a 0x77c2d1839b0a3e) (w 0x6cc11641df80ce 0x16ce15c82bf0536 0x12a4508461790b6 0x19a6012844a8c77)))) (q (q (q (w 0x217a33cc21b026d 0x17bc38746b1870e 0x1d9e0ee80488dc3 0x231a408c6e1143d) (w 0x77448248278bde 0x80e1a782029087 0x17bc40587670569 0x18c640886309127)) (q (w 0x161a46ac5ef1175 0x115c46a84a905d6 0x23d408a89dc91eb 0x21fa47ac0350632) (w 0x23d2482c5470ab6 0x115c44948f59022 0x18c44ee82ef1127 0x40c156463191ea))) (q (q (w 0x204640888d48207 0x18c440889c11301 0x25ac1b44631806a 0x26ec49e80e29023) (w 0x18c6318872a81c7 0x1dc247ac1a10451 0x107c277490f8b32 0x26ec25589129253)) (q (w 0x24d63a188349227 0x287a49ec35105b9 0x1cce4ee86310e66 0x1eaa4a1c5530dfd) (w 0xb9c2f78893022a 0x287c2f784829293 0x17cc48286fe8907 0x2102482c631143e))))) (q (q (q (q (w 0x1dbc3b2860f0766 0xa9c424836f09ee 0xc642fb85910612 0x241401a80df143e) (w 0x5f2184c4830e66 0x10142e483b385ce 0xc2650f86310612 0x5f2241c5ef0569)) (q (w 0x16442fb879305de 0x1be20beca1f0c62 0xc2401a817d1382 0x2414202417d920a) (w 0x66c103417d82fa 0xea410642ef8332 0x20e2184c1dd122a 0x172641f840588fe))) (q (q (w 0x60446b826b05b5 0xa4225463183ba 0x246c48882a907b2 0xf66141835e8053) (w 0x1c4217dc6e505f5 0x3bc11646f99416 0xd3c16e85df053e 0xde4306861c8e67)) (q (w 0x18b446a460d8b12 0xbaa3b2c17d143e 0x134442784571292 0x194c48d88f4920b) (w 0x77439b867d090e 0x2344090811b0266 0x37c2f9889308b2 0x213c17389050256)))) (q (q (q (w 0xbac31680350886 0x287c3b284d108ae 0x1d9a22cc5f702fa 0x1214445476785ce) (w 0x17bc482c7ab11eb 0x3fc4494949943e 0x1e2431f82029127 0x15420a841f0fba)) (q (w 0x4e427680ff0212 0x244434287250266 0xd92101c80b0e22 0x1cbc22d84ed082e) (w 0x17cc33d868511fa 0x21cc44983658266 0x1bc3c4441585ce 0x13b40d0841f0af2))) (q (q (w 0x234448d872f0452 0x4cc2f9867d0d0a 0x11242538415021a 0xb9c445855b0406) (w 0x17bc501884f0f9a 0x5f430485f704f6 0x252448980df143e 0x5f601a876508b2)) (q (w 0x2342101c6ff0b91 0x17bc2f9884f0766 0x4ca20aca1f02fa 0x1ca427644598212) (w 0x17dc20a445b8b6a 0x16d649f8448882b 0x102c41745c9834e 0x127c434440b84da)))))) (q (q (q (q (q (w 0x277c47586cc8c7f 0x1c4427b87b68cf7 0x1d9620788d88e53 0x16aa205c1e10815) (w 0x102e1a7840b0eca 0x1d9628388470a15 0x211e1bf81c50a15 0x136a027c04f0a39)) (q (w 0x1eda26dc37f037a 0x24405448699236 0x23f60d387169127 0x6c00880170e39) (w 0x252650282ac927f 0x17fa4a7c3791349 0x1eaa4aac48505e2 0x17bc473895b890a))) (q (q (w 0x16941e6822c92c3 0x180430183890b4e 0x258e2c185850bae 0x69237cc6f90891) (w 0x37c37c49658b4a 0x1884419849f034e 0x1b343c446f992c6 0x8b421486850e06)) (q (w 0x11242d389650e22 0x180430180df0712 0x202c419849f0bae 0x22ec37c86250c3e) (w 0x25842f788e708fe 0x112418b87048df3 0x8b2382c49f1012 0x8f431289618b0a)))) (q (q (q (w 0x1c1431085d70c06 0x37c24382f109ca 0x1fac22b84430256 0xba41d142f19052) (w 0x17fc0d382f10f32 0xbc637c88871052 0xe8e29f8541110d 0xbc61d182f1104d)) (q (w 0x10bc3998071075d 0xdbc40587890fba 0x4cc225805501fe 0x254436684590272) (w 0x37c15686c30d06 0x23f222cc833034e 0x10a44b288330c02 0x90c3d985d50b9a))) (q (q (w 0x22ea214c5850666 0x11fc186842908b2 0x12144aa89810bde 0x90c2e643a38746) (w 0xe8c50f44298b0a 0xbc627082f1104e 0xbc6178862b143d 0x8b21d1c5a508c5)) (q (w 0x11fc45844598dd2 0xbc617882b488c7 0xbc22e6c0df14a5 0x118c43f42f18bde) (w 0xeac12085d488c7 0xec41d5c66d0a12 0x2344374c54b09e2 0x15f422b8443090e))))) (q (q (q (q (w 0x18ac2a585ff05d2 0x1ba43d146f98e1e 0x139426884870b9a 0x17fc17484570886) (w 0x684382470f8a96 0x118c27886e90a12 0x127c2be86f90e1e 0x118e2a5862b0ce6)) (q (w 0x37c3d186e90f31 0x15f42ff82e908c6 0x1c8a231c54b0c56 0x152c27883b10dd2) (w 0x152c1d585068dd3 0xbc42f984628757 0x15f433986e90b22 0x20b4178862b0886))) (q (q (w 0x110c31586730dd2 0x1422178c2f10afa 0x188a231c66d0482 0x287a2c8c601096e) (w 0x8b2178c0fd05e2 0x1ba62eb8603047a 0xe4237cc34f0315 0x109405443918a6e)) (q (w 0xe243a389588e0b 0xa04296854510d2 0x175c471888b1176 0x1c3e31286210ad2) (w 0x231a391c97111c5 0x127c2dac5b5034e 0x1c3c18687228e8f 0x17cc4688747118e)))) (q (q (q (w 0x37c482470f8bde 0xbc42f7870f0e47 0x1f0414089868e1f 0x1c4436f87291182) (w 0x3f4370870e8e53 0x52404881a48dc3 0x1f41228161014e 0xa520a4c1910b1e)) (q (w 0x97e05880a904be 0x524215807f0b1a 0x1f444941498322 0x64401d822d0b56) (w 0x2bc21581a48b1f 0x163c13682610b52 0x188c2eb86030712 0x202c0c881490b22))) (q (q (w 0x4241b241498a8a 0x21cc22b87dd05d6 0x52415a458f91b6 0x16d424f84a70b1e) (w 0x15402c805f0f12 0x9ec4b8811d061a 0x69c29682811116 0x231c45d888b12b6)) (q (w 0x52631686091406 0x130a2d4c34f0f61 0x17c08e45b58d52 0x5262f781488d53) (w 0x17bc39480a51175 0x1b8431682f10292 0x5262cd890e814b 0xa9615286d706b1))))))) (q (q (q (q (q (q (w 0x3f405285ef0e45 0xfd41298770814b 0x180c2c581a5045a 0xc3c31086250c02) (w 0x236c24b830d062a 0x3f6306880b10e6 0x127c253888b0aa2 0xbea0d2c27b0b9a)) (q (w 0x41434287250466 0x28443888911021a 0x180c09d42fb8892 0x127c25380fc8277) (w 0xa0443988db05f6 0xa040d2855104f6 0x1c4c47189051116 0x1b3207ec0a505e2))) (q (q (w 0x6443c480290cfa 0x13d422b83cf0816 0x3fc40588731176 0x2682014c105021a) (w 0x23dc04985b907ee 0x1a0400080590e96 0xa42ca813306ca 0x236c43984f5079e)) (q (w 0x22ec48987cd04f6 0x188c2b4858b056a 0x127c2fb884f0502 0xa645d85cd094e) (w 0x23dc049838f1341 0x163c084800100b2 0x9ec46d88730fba 0x8cc36a81328003)))) (q (q (q (w 0xfd438886f70d0a 0xdbc1bc80a10896 0x180430a85070a12 0x129c00080290bae) (w 0x154446d88730b9a 0x22ec24b830d1116 0x182450182810c5a 0xd3c22c400189ea)) (q (w 0x16e2014c6230b16 0x1b7c3a5835f04b2 0xdbc22587110e1a 0xa42eb86150a0e) (w 0x139c35a808d04a6 0x1f3437b849f094e 0xc5c26782eb05f6 0xc3418a830f0002))) (q (q (w 0x17dc13d884f092e 0x18b445d84f508ae 0xa0446d88731016 0x222c2a886091406) (w 0xbc407e888b12b6 0x17bc4118723014a 0x1892000c5ef1066 0xa619586210276)) (q (w 0x1d92049c1e11279 0x9dc44140a5870e 0x10ac03f83f281fb 0x4262c48379097e) (w 0xc2c06384990881 0x1a1a09dc29f135e 0xb7c46441a58532 0xbc6037839484f7))))) (q (q (q (q (w 0xc0a185c5410745 0x21d430b430386c6 0x7ce0f985b286b3 0x26821b2c8750c91) (w 0x1524184436386c6 0xe3e43a88628613 0x238a1cac331125d 0x4841a943a38c16)) (q (w 0x87c0f183b905b2 0xa64115807b0e6e 0xb8c1988395136e 0x8ae4b583b680f7) (w 0x26dc1ca807b0e6e 0x294a03dc29905c6 0x1eac45d84ab05f6 0x236c3e6848508fe))) (q (q (w 0xe8c03d88731116 0x276c000882305c6 0x11543dc407b856a 0x1ee2f7807a85f7) (w 0x8a21a9c2e7109d 0x2444225891b09f6 0xe8e09982298cfa 0x13c446b82610611)) (q (w 0x1eac1d188c70302 0x1d9c242817d01fe 0x236c419888b109e 0xd4c30585ff1016) (w 0x5f615a84570a8e 0x1ea130c8810829 0x9820bec5f702fa 0x2582130c5230ab6)))) (q (q (q (w 0xcac31086250c06 0x13943168202856b 0x5f62f7817c8407 0xe542d881df024d) (w 0x15e20efc5ad136e 0xbac02a834f0366 0x1f342558a530262 0x16b416a80ff03be)) (q (w 0x13d429288d103ba 0xd4471806d0532 0x222c38c884f1176 0x115c22186091016) (w 0x98417682030546 0xeb4286406d8256 0x22540bf81bb0c36 0x1b62f7806c8263))) (q (q (w 0x1e2c0ee81df05a9 0x1e8429284550f46 0x1bfc3d280350262 0x1e4c0a8878f0532) (w 0xa8c22b84430c12 0xd6482848505da 0x20e43cc87f705f5 0x1b42408905006a)) (q (w 0x17dc03d817d04c2 0x176c16e4035943e 0xd3c4e288d880db 0x25604a850680f7) (w 0xb8c4c085ef117d 0x601a800113ba 0x2098c5ef11a1 0x650f84e1090a)))))) (q (q (q (q (q (w 0x1c120a8c055075d 0x37c0b6417d8122 0x222c24280351302 0x22fc427416d8bde) (w 0xbb401a85ef0f56 0x62fb800102da 0x24cc000848509c1 0x9f413b86b48003)) (q (w 0x5b643081f2806b 0xe42000c5e90001 0x18820bfc4f10cde 0x9ac46b41b38bae) (w 0x239c23d889c83bf 0x7ce27080010bde 0x1b5a0e4c0010391 0xfc0ea420390d2))) (q (q (w 0xc5412b86ab0d2e 0x15f41d5403f861e 0x13b20eac4f10c56 0x1e0409c42619242) (w 0x6740cd82d885f7 0x7ce2f481f286a7 0x3f61ad80fd06bd 0xd4c2d443a38e2a)) (q (w 0xb9c46e804887ef 0x2452024c1dd0a1e 0x102e2a3884300a2 0x8b210ec21d0699) (w 0x9f438a434d84ba 0x12e425d87ba882b 0xdb41b4891488ab 0xd3c0da857888b3)))) (q (q (q (w 0x48408d84590596 0x6060ef81808597 0x77e1ad841506c1 0x220a20ac0250a05) (w 0x77e1d181df0422 0xc54156823106c1 0x5c00d83668463 0xab61c28381079a)) (q (w 0xe8e0cd81e10569 0xd7a1e6c05105b5 0x14b443e44978e2a 0xa0c3bc4499910a) (w 0xa7c04142838502 0x1b416e86210c3a 0x22604480a88107 0x1d4a054c53702fd))) (q (q (w 0x252409c417f8bee 0x12ee18b80d70973 0x1144156860103dd 0x15f41e783b10b4a) (w 0x13ee0d384ba879f 0x24ac33985d709ad 0x152c2be81ef0786 0x1d5c37d81f883df)) (q (w 0x1d941de838689af 0xd1c139835e8a07 0xa04298893a8b1f 0x16b602e8a2c8b53) (w 0x10521a5c34b0c51 0x22ca20ac63d035e 0xf8428345b18236 0x1eaa1f2c43107ca))))) (q (q (q (q (w 0xb7c37545b38bda 0x17b441145cd83ba 0xa1432186b68c17 0x22c42f688ba8c2f) (w 0x18762f688e68c37 0x18b61a1810f0cf1 0x236a31ec5f11095 0x169450e46438bca)) (q (w 0x19be140812c8c93 0x4ca1e7c62b079d 0x11cc440467381be 0x190e452864311a6) (w 0x223233cc56b0cd5 0xe82340c8910be6 0xb642d2846512d6 0x1afa343c51b0a3a))) (q (q (w 0xc861908571035a 0x239a19bc3370b71 0x17a435145718c7a 0x1424124866c8d2f) (w 0xbcc00086628493 0x17d62fa87608cc7 0x37409c80250899 0x1c94488872f0d0a)) (q (w 0x1ade31a8624804b 0x1afe13a827706e5 0x1b8641e80011075 0x142a375c3170081) (w 0x17bc0ba46fb8a72 0x9ac25a47058256 0x1c3610f81e10f62 0x102382c7051139)))) (q (q (q (w 0x2ec093470f8632 0xb9c2a38578824f 0xef41f082128af3 0x66c0cf851c8427) (w 0x1c663f983970e27 0x1d4a246c54b0919 0x543ac87238be2 0x1c8a394c019001e)) (q (w 0x3c00c872905d2 0x202a391c80b002a 0x201439187f30bde 0x15f41c847238f1e) (w 0x1ca62f2880a8723 0x7623a3c5e50e6d 0x7660cf819b002a 0x25d2391c7290e45))) (q (q (w 0x15360cf81990a9a 0x1c7e0cf81990e3d 0x66411085090ac2 0xf1c2b34757833e) (w 0x1de62cb812c8eb3 0x3c394c72910d9 0x202a3c0c0150032 0x15443ab478b8bda)) (q (w 0x1e0c04f811c8f1f 0x67402e81a90502 0x18243c7871b0332 0x3c00c85af0fd6) (w 0xa5a04fc781002a 0x1be10582ef00de 0x1f063ef855b05da 0x66411085af013e))))))))) (q (q (q (q (q (q (q (q (w 0x1e043f582250336 0x6bc362860e813f 0x27c3cb80db0632 0x16bc304878f0e36) (w 0x1fac00a800f0032 0x1e2c3b0409f8f02 0x642398744835f 0x1c82362c015001e)) (q (w 0x64007800108f6 0x1e2e3c087eb002a 0x1fac04f88070d8a 0x18b4405409f8f02) (w 0x67c0cc86988c5b 0x1d4c06588f2833f 0xa040d4862d023a 0x1c6c15185f900ba))) (q (q (w 0x27c2b4819f0d8a 0x3c00c87810fd6 0x8842d787c1002a 0x1fac112819b0332) (w 0x15ac38d462d8f02 0x642d788070f1e 0x1e043f58015001e 0x664110806e8d33)) (q (w 0x1052037c2250336 0x1b0436187350d06 0x47206dc0db0dfa 0x36c38d42218502) (w 0x15a43168797033e 0x540078019013e 0x1f8204fc7810fd6 0x664186831913ee)))) (q (q (q (w 0x156c173806e81b7 0x201c06d87830fbe 0x1fac3c0878f0e36 0x5400780190b5e) (w 0x1df4100820881b7 0x1dbc3b582710d0a 0xc844e683410676 0x66c0cc80cd0c1e)) (q (w 0xbb43cb87fd0fca 0x1e0c3ef855b00de 0x1c6c34c8807013e 0x16bc3f587810f1e) (w 0x5400780db0ea6 0x18ec3f7409f8032 0x1b14065801d021e 0xc6418f87e1057a))) (q (q (w 0x36c3a9809f061a 0x1fac0cc819d100e 0x5400780190f02 0x15143c58718803b) (w 0x6bc04fc7810fd6 0x6400a800f003a 0x1c642fa401d8e46 0x1bc17387530bee)) (q (w 0x148c00a800f0032 0x16bc3f58781003a 0x1fe404f875680df 0x1b4c294852d0ff6) (w 0x54007801900de 0x7600e85230b5e 0x743fa847f0e39 0x7600a800f0032))))) (q (q (q (q (w 0x1ca2037c5e910d9 0x640078015003a 0x27e091807a803b 0x21b206dc5e510d9) (w 0x24c195410f8e8e 0x1c720cdc4470c4a 0x16aa0cec10f08e6 0x67e28e851904ce)) (q (w 0xf140ce85e905e5 0x6be00e83cb077e 0x654100c55110bd 0x16bc0d787e70802) (w 0xf141b383cb06da 0x656304801d077e 0x17a433184790fcd 0x67417981950e5a))) (q (q (w 0x741e583bf078a 0x12a42e4871a832b 0x1d8c06f872d0402 0x11ec24287210cc6) (w 0x6741b3836d0b5e 0xefc1e2819507a6 0xbcc037801d0796 0xf141e5893f033a)) (q (w 0xbca0cac01d077e 0xf141e5819d0be6 0x5fa104c01d077e 0xbcc1b48209019e) (w 0xefc1e283cb033a 0x65436980cf803a 0x6742fb82f282ff 0x741e583bf078a)))) (q (q (q (w 0xa6403b85e2832b 0x8040ca875305c6 0xdb42d781af0fce 0xf2c49f836b06ce) (w 0x1e5c00e83bf078a 0x1de30480cf02fe 0x1d84067c5ed0e6d 0x198c23d87e682ff)) (q (w 0xbcc03b872d0bd2 0xf141e5893f033a 0x22aa03bc01d077e 0x18c04441959266) (w 0x6be2f988ae8113 0x826309879f1465 0x5b43194225863e 0xbce4ec88e682db))) (q (q (w 0x13ba190c5b105b1 0xe74324433b895a 0xf4e2a5856e86d7 0x1a920b2c18f02c9) (w 0x11a444e418f8632 0x111e08f8a4c882b 0x1082027c04f03c9 0x79627784eb07f2)) (q (w 0xbcc11b85e9115d 0x108627886fa85e7 0x5cc02c83dd0605 0x16b409c8159089a) (w 0x364341868d12a2 0xc0e41a835e81b3 0x12b641885e51065 0x42294c4d10b0d)))))) (q (q (q (q (q (w 0x8b207bc0f70726 0x10b4144439384d6 0x1c3430384b4885b 0x37408e454b88ca) (w 0x12cc112411d8352 0x174c12683928353 0x13a2112c2ff0baa 0x15fc41b43938832)) (q (w 0x156e091846689d3 0x16b631185bf0c41 0x16c62ee86e70bb2 0xb462f082d108cd) (w 0xfca271c3bd09c5 0xdaa040c37b0102 0x64404f436b8a6e 0xa8408f82d8813f))) (q (q (w 0xfce13585aa86f7 0xd3617f82430699 0xb7c2a386c70f69 0x2222e9c1b903ba) (w 0x287c35140898856 0x17d609185d08857 0x183e08081071269 0x18b608081070e85)) (q (w 0x200a346c5e91159 0x256437346998736 0x17a43ad88ad0e96 0x239414085310bf6) (w 0x22544fb88e11042 0x14242b4824d0b02 0x1a9629d84f10382 0x146a362c43f12fd)))) (q (q (q (w 0x4ec15c82c907e6 0xb3405e46c78532 0x85a05ec2990572 0x85e27881c10d4a) (w 0x784364826b05b9 0xe8450c86c68d4b 0xb7420682ff0036 0x4c14c84f10a3a)) (q (w 0x2fc21e84390bb2 0xae2363c43f018a 0x1b2614c82ff0592 0xc2e2b0830b0035) (w 0x142c28483eb070e 0x4ec47783290562 0x1764111800d09e2 0x10fc062843d0872))) (q (q (w 0x1b24363851a8277 0x4ee27880bf0276 0x47c00d8a190741 0x146c16e840d0c0e) (w 0xc1430280130a3a 0x13c414c813b0bc6 0xfac1854013844e 0xacc290850b0a12)) (q (w 0x2f407680bb11de 0xc0430283050026 0x4ec2f183070c06 0x4e14c84f10446) (w 0x1f2440f81a911bd 0x16ac068842b1132 0x148410b85e30eb2 0x27dc07580ed017e))))) (q (q (q (q (w 0x15a41268581057a 0x8b40e086cf0a12 0xa6427881dd03c2 0x2f60098019001a) (w 0xacc284858107e5 0x1a9416e82d9045a 0x4c00c82990176 0x2f428d851d081a)) (q (w 0x93415e413b89e2 0x65210bc1c10a12 0xb8c08f82b18856 0x85c11683b50d4a) (w 0x4c05e851b0276 0x4e14c84f10032 0x714423852113cd 0x4ee49c8744817b))) (q (q (w 0x66400e83911001 0xc0635188aa8567 0xd9a183c06f0e89 0x142c01b85210d32) (w 0xa6427881c1042e 0xb8c15841c18026 0x78c28e896b042f 0x4c09d829909e2)) (q (w 0x4ec10b80bc8277 0x76205ec29909e2 0x4ee00e88010a9a 0x10dc156856f002d) (w 0x14416e83050bc6 0x8b414c85170742 0x4ec278823d06e2 0xc1a0ecc5a5017a)))) (q (q (q (w 0xd9a10bc1e3038a 0x85a158c50b092a 0x78c15885bf0e0e 0x13c400981d90a3a) (w 0x51c28380bd0276 0x76428e81e30562 0x2f409d801309e2 0xda40e282b083b3)) (q (w 0x13c428d851903c6 0x85e05e813b0026 0x71403bc0770e79 0x1a9430343058562) (w 0xc140f1851d00a2 0x4ec009829909e2 0x1ba183c217017a 0x1d1428385bf0e0e))) (q (q (w 0x76434c884706fa 0x13c405e8217060e 0x76623480bd8026 0x25942df870701b5) (w 0xefc1e585070a32 0xc140e2814706d2 0x1fac27880130562 0xe7c40141d983b2)) (q (w 0xca42d28560842f 0xe0c15e85090022 0x13c41b38037028e 0x142c0e2819c8563) (w 0x70411682af0562 0x147428c871303c2 0x85c0ec80130532 0x15820cec4f1017a))))))) (q (q (q (q (q (q (w 0x178c0f080ef0c32 0x44157843b045a 0x14242908383057a 0x7041b481c50a16) (w 0x85c0ec80130532 0x6741ce839709e2 0x1c7c25e4013817a 0xe5c009800f0332)) (q (w 0x2f410b81d9033a 0x74400401389e2 0x2f621d89b8803b 0x208a077c5e50f55) (w 0x197c44341998bca 0x4e00985390a76 0x6762b383c70b55 0x26f20e0c1171379))) (q (q (w 0x3d403b41c5824a 0x43ce41d981d6 0x440b42b18f36 0x445542bd902a) (w 0xfb41d843059132 0x89c2b3430787e2 0x1bcc1c842278c0e 0x1922185c57d106e)) (q (w 0xd3411243298a6e 0x1ee0c8807a844b 0x1aa2109c3eb0425 0x86435f437184fe) (w 0x47602e811c8433 0xb52070c21901c1 0x60434c83690186 0x13c434a863103ba)))) (q (q (q (w 0xde427440c3803a 0x5461b781508303 0x21604282df06b1 0x28a10cc01100ed) (w 0x42e09c81370216 0x4de29d837f0a15 0xd66278853b122d 0x21fa044c07f0111)) (q (w 0x21c4116437d8bda 0x233a1c8c5df053e 0xb9c353439f8bda 0x3447c81290596) (w 0xb2e238895c8253 0x11021d0c3a1033d 0x15dc100800d0782 0x1a1a100c5510bba))) (q (q (w 0x216a1f5c1dd0612 0x72c15c88f906aa 0x119c2ad804e87db 0x2392027c43b09ba) (w 0xfc639588ad08ee 0x10ae39584771159 0x22ba1f8c6af07e1 0x10ee45184398bda)) (q (w 0x5c221fc0131145 0x5c613c831d0aea 0x13241dd89f10675 0x7c218ec6ad099e) (w 0x27418141d383a6 0xc0e04e883483e3 0x100a0dac1b50ca5 0xb7219dc82908e6))))) (q (q (q (q (w 0x1f43254403920e 0xcee19d84ac8883 0x10fa24ac4af09dd 0xb0e45582c30bce) (w 0x1da170c2e1071d 0x118a0e5c1cb01d2 0x1364529443f8b82 0x49408f807688c7)) (q (w 0xcec3d9855e895b 0x11c02282da897b 0x11e1f887a8808b 0xfc625484af0f75) (w 0x40a257c0f708cd 0x1582081c2a3097a 0x13c421085090702 0x8220e3c1c70a72))) (q (q (w 0xcec18c866d0ad2 0x28cc06c86dc8413 0x7be18581ee81b3 0x11ec185c4730dc1) (w 0x11dc19743819072 0xcde19b8360897b 0xcbe19784731071 0x7561e781d503dd)) (q (w 0x25720f7c30f11f5 0xfaa1e7c88908e6 0x250c2e282ef0722 0x13c429c823d05ce) (w 0x78c1e683b685df 0xa840c781470672 0xe460d080130676 0x1f4434e84510c99)))) (q (q (q (w 0x2ec08d80c105d6 0xce40c740c1823e 0x8ac1b380c105ae 0x684179870f0722) (w 0x142405482490072 0xbbc2df85fd0a0e 0x270429c84f10712 0x195a0c7c0130676)) (q (w 0x284229844f13da 0xf8438780c1070e 0x9241798039028e 0x14241d585d50152) (w 0xbbc21f833b0b4a 0x14e427883890026 0x306362801a8143 0xdfc00882af090d))) (q (q (w 0x8b40608367070a 0x139405085810afe 0x13c41c485a5047a 0xcec4e0812b0a72) (w 0x58c14940a18026 0x15a4054824905e6 0xff424d80cd0096 0x114c228844f055a)) (q (w 0x14416e84870672 0x78c34c8217076e 0xc642d284e50142 0x14e4278838905de) (w 0x4c19d89c10256 0x10dc043404b831e 0x8b415786050bc6 0xf4c2c082f30022)))))) (q (q (q (q (q (w 0x8f402583b1091a 0x13c41c482ef0b4a 0x4c19d89c10a72 0x1ef40c887d28097) (w 0x1c3c4b780a700a3 0x85c11c804d0bde 0x68417983e10866 0xeac2ea8249028e)) (q (w 0x20bc2c085070a12 0xa8414f82c5045a 0x13940c783db0096 0xbbc21f85a5047a) (w 0x270429c84f10712 0x4ea025c0130676 0x270402587ef08d6 0x12e009833b0a72))) (q (q (w 0x1e6a026c47d1301 0x1360ba804d0e0a 0x17bc3ee81650f99 0xe1c39283e9026a) (w 0x9241b78039042a 0x16fc28385090152 0xe24174848507b6 0xc8c22184f10a72)) (q (w 0xc64254896d0196 0xe64c080130676 0x1e74050c4730f31 0x12c0268039014f) (w 0x14e4278838905de 0x13401c8947079e 0xe242fc82ef0096 0xe61e784f10a72)))) (q (q (q (w 0x12e1c2837f10ed 0xf6a026c4430099 0x13424382e90c66 0x122026c03909ca) (w 0x67432b40a98816 0x71c111821f09e2 0x181c1db40c18026 0x71c10f80c100ee)) (q (w 0x2a4026812b090e 0x13c41c484e50026 0x19b2026c0390a72 0x240427540c18ac2) (w 0x9340b183f109fa 0x161a066c569049e 0x924123816307e2 0xbac06080cd0a12))) (q (q (w 0x103c20882c9031a 0xe942d584c10a3a 0x80405f86a506f2 0x13c41c480c5018e) (w 0x257418c82a10a72 0x18cc1d983db08f6 0x4c19d84e50072 0x67c1de80c0817f)) (q (w 0x178c2b382270446 0x13c41c48013017e 0x18cc1d982a10a72 0x217a05fc4e50072) (w 0xf1c1e0819f074a 0x13434c8077017e 0x13601c853909e2 0x1a9435883bd0b55))))) (q (q (q (q (w 0x85c25680770542 0xe24026847308d6 0x13601c853909e2 0x2fe47089c1112d) (w 0x2fc14189cd1111 0x199c13680ab0f32 0xe2423b846b0b56 0x13941de83e5060e)) (q (w 0x15a401c84f10a72 0x10840de802d0762 0x4c19d804d0706 0x14e427883bd0742) (w 0x306026800b0072 0x13c41c484110b55 0x102421840c58a72 0x31c06280aa818f))) (q (q (w 0x139429c84f10712 0x2fe05f87a4818b 0x1e6444489c10095 0x14e427880c110be) (w 0x4c19d804d0072 0x12a44df84fc8097 0x15a4025842b0e0a 0x21541b781470a12)) (q (w 0x4c19d80c110be 0x3401c853909e2 0x1e42005c04d0016 0xcec25489c10412) (w 0xec40e185690b96 0xdfc09b80bf12ba 0x121423d84db08e6 0x13c401c804d0016)))) (q (q (q (w 0x2e009833b0a72 0x107c3668a3d0b71 0xc0c3e940398502 0x1b7c342819106be) (w 0xc5c18a87510f7a 0xa0442c83370b72 0x12e06f80390efe 0x13dc485809d00a1)) (q (w 0x112a026c8590d0a 0xd8c4fa804d0e22 0x97c025841b082e 0x1eb41d380110916) (w 0x1dfc42c801f09ca 0x165444680df0072 0x78421285aa803f 0x1dfc00f851d075e))) (q (q (w 0xac444680df0072 0xb42b48473057a 0x4dc1d880310386 0xe242ca84f506fe) (w 0x2c29c894f03e6 0x7e009833b09e2 0x1540c884bb0f79 0x232025c0ab015a)) (q (w 0xe4265894b07be 0x12c3bf867b083e 0x28240d080310482 0x10440a6822d045e) (w 0x16ac01d83f5081e 0x4b43e9811b0126 0x2164457828101be 0x13d415e82b1111a)))))))) (q (q (q (q (q (q (q (w 0xacc304859509e2 0xa84009833b03e6 0x1d9403b836f08e6 0x2c1c48013003e) (w 0x7e27885390d32 0x7c17384db0185 0x152c054401f8a72 0x13c417381dd0d2a)) (q (w 0x14c2a540398a72 0x1d2c4e485b88077 0x1ec419c835f0db6 0xff4062845f0506) (w 0x15a430a82950097 0xbc01985091412 0xf6c1c48595028e 0x342728487042e))) (q (q (w 0x2c01c8013014a 0x12a006c4f10a72 0x1854018802d141a 0xec421085690b16) (w 0x103c05282d1001a 0x14740cf81e1077a 0x13941ed84870076 0x14e427883890b2a)) (q (w 0x3600980390016 0xcdc18687e90c41 0x27242dc874f1232 0x283401dc0c50506) (w 0x10842b48031005a 0x2941c485950762 0x14e400580390026 0xa5401d402d89e2)))) (q (q (q (w 0xcc2848a090ad2 0x10f40168147005e 0x119c05285fd0bb2 0x78416683bd081e) (w 0xe242ca851d033e 0x3400980390016 0xb629c84f1042e 0x63424e84930105)) (q (w 0x222c33787ce805f 0x17f4230802f1026 0x29400880bd058e 0x87c136866d0b12) (w 0xe74029860707e6 0x13c41c48595005a 0x4c01c800b0a72 0x7cc00f8879001a))) (q (q (w 0x11cc442400d8016 0x190c006801f9152 0x36197800b03e6 0x28242d581c30a05) (w 0x1f4c08a83f70e1a 0x22a44578281025a 0x1c1401c82bd0002 0x34174848508ee)) (q (w 0x13c41c485950026 0x36197800b0a72 0x2c016c1f310f1 0xcbc006847b08d6) (w 0x18ac3ca81d4801b 0xcbc009800b001a 0x11cc238887a8017 0xbe239887a801b))))) (q (q (q (q (w 0xc623f84710a21 0xbc018889f11aa 0x2c018c031005f 0xc2420686668017) (w 0xb9c2a389150a36 0x46c1b6403383ba 0x6d4120882503f6 0xe62ef86a703ba)) (q (w 0xa5c47c838b05e1 0xef400e8039069e 0x177c1da86a70b56 0x740b681ce8073) (w 0x46c05d88250077 0x111410385a306da 0x11ec0ee83b50072 0x12437f847f090a))) (q (q (w 0xcc2ef86a708e6 0xea01cc2e70a8e 0x83405d824104ba 0xea409484590af2) (w 0x1a9c01c894d0736 0x11cc02480330bbe 0x7437f848508fe 0xce0ee82e70a8e)) (q (w 0x177c48a84650151 0x77417382d505b6 0x37c48f40398a8e 0x4b43e8403b81fe) (w 0x21ec3cc803b113a 0x174c222833b04e2 0x11ac23887c5095a 0x165419c81dd08ee)))) (q (q (q (w 0x177c2e883f3081e 0xe41358607122a 0xb9c2a3800b0066 0xe600580330a22) (w 0x12d401984650a21 0xb9c0ee8039129a 0x20f2019c5470016 0x9f423586b5063a)) (q (w 0x273405b883b068e 0x211421189c10cc2 0x1db448c876f0dbe 0x1e4a01cc33b0a2a) (w 0x254c01c803b897a 0x20fc2a3884f0c66 0x2104424884d0ad6 0x77a01cc00b0066))) (q (q (w 0xe0401c4049825e 0xce01984050066 0xe600089e10e55 0x74a025c4c91205) (w 0x1dc436a80a300b2 0x105c01c804b13e2 0x47450083130836 0x20f425481710f06)) (q (w 0x15ac23f8473107e 0x210429688450846 0x213201cc2810016 0x203c41c80390616) (w 0xec42480330886 0x17e4240403993a6 0x124440a403b89ca 0x19c2025c4010de2)))))) (q (q (q (q (q (w 0xcc005804b08e2 0x11c4327404b8076 0x64c134404d9046 0x1a6c36c899309ae) (w 0xc3442d874d0672 0xae43f181a1144e 0x126400e82990f6a 0x247a00ec2e308fe)) (q (w 0xee419c80cb0502 0x7644de80ff03b2 0xb8c14c804d003a 0xe4005804b0676) (w 0x7601d812b0066 0x27cc43b81a90f71 0x11fc00e800b08f2 0x76019847f1026))) (q (q (w 0x11fc0f9847110f1 0x1ef200ec01d0596 0x221201dc7bb0002 0x18e200ec01d08fe) (w 0x72c078838f0232 0x1e9417182990382 0x207400288b48097 0x11ec270404b8096)) (q (w 0x1460008897009b 0x12e47185ef0095 0x2212029c47b1109 0x14402980bf090a) (w 0x74025833b116a 0x7c00580330072 0x10040f9895c803f 0x26cc2b684c28097)))) (q (q (q (w 0x80c1af82a90d82 0xc5418786430502 0x14b4110805912e2 0x130c01f81f880a3) (w 0x1b5c3508a3306be 0x21a4140852d034e 0xcc2398812807f 0x16623b80a080a7)) (q (w 0xfa03bc0050675 0x190c002833b01be 0x16422b801f0a1e 0x2c43e80530016) (w 0x11cc235887708e6 0xc3c19f82a4807f 0x16601f851080a7 0x12a424289c30f41))) (q (q (w 0x11ec4478001118a 0x16402580839142 0x12e005801f007e 0x12143ce80df00a1) (w 0x7c04181a70a1e 0x16423d888d0016 0x205a025c04b007e 0x12c248405183e6)) (q (w 0xa8c40640598066 0x12143c840838952 0x16440a88130106 0xcc02580511042) (w 0x19e4410404b807e 0x194424882bd102a 0x1423640519032 0x136028804d0bf2))))) (q (q (q (q (w 0x1663ce848510f1 0x12142884005800a 0x1c1c0e486328107 0x14402680050a8a) (w 0xcec0268083090e 0xcc005803f0096 0x1600f801d0072 0x16002801d005d)) (q (w 0x7618b80d712e1 0x7e06f89270d79 0x77428d85c507d5 0x18dc05d8810805f) (w 0xa642e2834d129a 0xcba019c27b0b9a 0x18fc52940398766 0x1f3c33f8041061a))) (q (q (w 0x119c26384df080e 0xe240f082cd0bba 0x115c2d2839d030a 0x1fac445879901be) (w 0xddc174846b10ee 0x14fc19787070676 0x10a201fc031000a 0x1ccc2c2861f0a26)) (q (w 0x177c2ee855b00e2 0xc4002853f0bae 0x1c2a025c32f0246 0x1c0c3bd404d81be) (w 0x24fc19c83e30136 0x13430f860100da 0x69c3f587330b0a 0x13609180df093e)))) (q (q (q (w 0x176449f85830e2d 0x134038855b009e 0x131c26c87cf0096 0x1e6406f849f14a6) (w 0x222c43e8813034e 0xe423588770fd6 0x1c1c19d837705d2 0x2c002853f065e)) (q (w 0x5ca01fc03f0062 0x174361867512a2 0x1bac3f68103007a 0x1ee418b84fb0956) (w 0x69c43b80df10a2 0x10404987ce8097 0x6cc28f830d08ca 0xad411e85a70bbe))) (q (q (w 0x222c01f804b0746 0x22243cc881310fa 0x2c22b846b0fd6 0x14fc383833b0062) (w 0x141bb82e90072 0xb4444403f865e 0x1b0c3db402d807e 0xe8c2d38402807f)) (q (w 0x188401d832b044a 0x3fc224849f0956 0xfc34189510ce6 0x1dfc21787030dd2) (w 0x223406f82cf00be 0xac415e87f31142 0x11ec239895d03e6 0xcec018800b005a))))))) (q (q (q (q (w 0xba401c853f0e0e 0xb6197800506ee 0xb401889c113a1 0x14fc19787070676) (w 0x270443b4039800a 0xc401c846b08e6 0xcbc383833b005a 0xba405380050a7e)) (q (w 0xe6002832f06ee 0xcbc1bb82e91302 0x17bc01c403b800a 0xcec4e089d88073) (w 0xe4016853f0e0e 0xc401d832f000a 0x16941ce851e805b 0xc427284868073))) (q (q (w 0x171422283688077 0x14fc1c48915042e 0xdec0168031000a 0xea01fc32f05ce) (w 0x270403b403b8886 0x7141b6802e8097 0x1429f82990ba6 0xb9c0ee837b005a)) (q (w 0x177c01f402f865e 0x27043c687230bea 0x774017833b0e1e 0xfe197803105ce) (w 0xfc3cc804b1025 0xc400589450076 0x18ac444403b866a 0x17bc01d8005005a)))) (q (q (w 0x1d142e988168077 0x1e7408d81210096 0x1a7426882eb111a 0x11ec4ae80310016) (w 0xb4315803b065e 0x12c3ce403f800a 0x1362688651111a 0xfc1a987670d3a)) (w 0x11ec4ae80310016 0x18ac01d832f05c6 0x1fc005005a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,136905305677878),(3,9150670547930928717944),(4,1805979735667294212),(5,136904701681718),(6,16711868512),(8,119860593524869),(9,127008962437301),(11,119860593524871),(13,119860593524883),(14,4169419053360532922393),(15,25691887514813037763829777),(18,1589821251701121029),(19,214020291254243630300654520572190951052600703864324100),(20,77380587539282836839481501),(22,140754200354870),(23,9187518998430927364150),(24,2039904),(25,349850320894188772993697733523084768723076),(26,1842034377115516977),(28,8892375605649576943782),(29,1121523314231074870),(31,616563962926223820386252275741),(32,572010483016966175),(33,175925014814737),(34,855785096552194183),(35,16912449560),(36,6490685544094578573011241157541941),(37,68913383840948738905677849),(38,4624919292048662229618713525231711),(41,4685927890723740713001),(44,136903559659544),(54,1130507972356915350),(55,1116972980930379863),(59,8412152194057900466201),(60,1134993975838253151),(61,549700692145365843257385468049),(64,71334740861516989435453573),(66,596756921707370948774153396372),(67,117661972291668),(68,61964864567030738534408327),(69,1711436583582441549),(74,102767402575407293557022740),(77,279245718563225617),(78,119996218156275477900419097),(79,549710363957796167558068674705),(90,19948751844240868136501252),(100,968373436358566035),(103,80273342496871),(104,1071983720276877513),(106,136354877923448),(108,279804675418570056375554252825),(109,1116972980930379903),(112,2271892346101135253292024943034417),(113,53332018634781),(115,175925887344657),(119,10201538584),(123,8043748802220925706402),(126,14906410425567597281333),(132,9335083938325132976273),(133,123622995615119366364012552),(135,136349240836228),(147,7895918115861831000198),(150,572017632325533727),(151,122408425186410819356295234),(152,15435874391),(164,2576145827664243249198766473297964),(165,154487558414356),(168,8560226109437931724809),(169,8892371093253319286929),(170,76473265944715673285705885),(174,1819512527466668073),(175,9150553435095270621214),(183,3350807),(185,1531274456545304595),(189,1585335794821480533),(190,62569327476838052316414088),(191,126453636186244),(192,1085494519158907081),(193,563003286044188692),(196,436900846605934617),(202,16644751480),(203,2271899778577775274351287710793772),(204,11275280424),(205,42540427899124553931712959405897261206),(209,1387137825308483604),(210,1031424932129742981),(215,14362329191),(216,1589840494832894014),(223,7932955736241568268447),(230,1026919682362613892),(232,4686035998007800537108),(236,1080963426908545158),(239,14906410433264648798261),(242,106397868842561390946910224),(243,1035923583082487942),(245,64984780886189499684003856),(246,175925082054687),(247,1387155418434150425),(248,53174799168554637821224831493932834841),(249,2072663),(250,3579091732646768836616),(251,70126220933327874010955926),(254,1751936540138848260),(255,15680241429891131244592),(265,72846340956972236466946222),(268,8855419053362740609158),(269,18858098736),(270,311992928758686608703401328670),(276,84930913099093473694523412),(278,102266259734690),(280,1441321209106374676),(281,1261054627659587589),(283,14429438036),(285,15436070967),(304,34156213156237184156172336),(305,828762948898250902),(306,3726481016211246317576),(311,68725651234847),(324,72845455265533977341075596),(353,1117018616032043094),(368,824258247879999636),(373,117658348167263),(377,1032276),(379,1884342),(380,572017632124321840),(381,544992731194359816),(384,16644751446),(386,1139547059529613432),(392,15436775508),(397,9335169515514481582200),(400,55617340012335923540820094),(402,126454307217436),(404,1085494519158923462),(405,1139514621251829917),(406,8449437548707872874653),(407,16711598134),(413,1474612),(421,14093884489946221633567),(422,105016045478050),(423,860288145685758111),(425,101167352012950),(426,8523224525002509770911),(428,1040457422434017446),(433,32040223973969267557703684),(434,6789226077373397647508),(437,1085494519158989007),(440,3837107434709196111889),(441,277330608654923736974124138512),(442,126458199531606),(445,968375087236694163),(446,15436677247),(448,139104932511798),(454,9150553435095270719608),(455,828762948898046100),(457,12986944728738600443921),(458,1139511872942481555),(460,1153058409979617464),(463,138553901179004),(477,15053020595190753755202),(479,923326993851793540),(481,1139547611097505976),(482,932334193106534532),(484,794795892785419489312823042096),(485,986377388634980484),(487,16913473660),(492,175929444253713),(499,8449437547608159789189),(502,21102972465229825412959358199824673304560895451284),(503,136353871233108),(511,9150553403207352852573),(522,118210989899860),(534,72845344585069535083765900),(538,12544222866020157857817),(540,14362140758),(541,15436791894),(544,72845455256526777952116878),(547,968374535333118078),(554,1139534415614607388),(557,34156213174255431157792848),(558,229252201357332),(561,4685909894469320433684),(577,1884247),(586,1585335794821365789),(587,14906410433264178561068),(590,1139531116677685405),(594,237502900961340),(599,549711271832923659125763883158),(600,9150490359409638965264),(604,2213847999418284015624),(610,186922681524277),(614,1585320401255964703),(617,1491065),(625,123160269267102),(633,8781695141207319584934),(635,3547445),(636,13577312605488242360361),(639,1884281),(640,4685968444013859700798),(642,72845344589573134576918664),(659,991299),(660,4686035998008136097852),(689,262463237744567271133242507268),(690,462799306878925532512718438117670727499780),(696,16644489336),(697,828762948898177174),(701,1884227),(707,563003286044246076),(711,175930383654953),(712,1139540462795194525),(713,1139547611097530552),(721,8523301086745796616327),(724,66528037273641),(726,9335178533711067709628),(728,5132046386949029094871831582154940),(729,10201391128),(730,15975389330119258873894),(737,544992733073539092),(740,3726656680787848798228),(745,9187518980838741319813),(773,11275132968),(774,77380587552798586611278025),(775,262463237929012188375112933380),(779,277330607474187983474303238160),(781,15436873824),(782,16643981415),(790,14647012049144898576388),(797,4612122914322164924436),(798,136351656697976),(800,2555846082063747991168796903096350),(801,876630),(802,1823994134176776196),(803,3318039),(810,382840057213919257),(812,1035947774888738918),(813,3318025),(815,1638521),(817,9335034403677772824780),(818,815235655193903188),(820,1531270603892400133),(821,563009333559541845),(825,1261054628464893974),(826,212945636025492529259076435972),(827,1153060608666992819),(832,126458200227924),(833,3514649),(834,3547417),(837,3350811),(838,138552827412601),(839,3547421),(840,7932928714643804045465),(841,3547423),(843,1753209),(847,3449113),(853,1769972931565568044),(855,16912449657),(857,1819512527466643500),(858,1842030525603495980),(859,76473708756679523212951740),(861,1585336894333091871),(862,175925887311889),(869,544992731194376212),(870,1261030437329993745),(872,66527433310256),(879,3547457),(881,1531292599292960788),(882,1585329197751640141),(883,8781695141208057897161),(885,572010482547023901),(886,169880721203220),(887,14942340130748496445506),(890,3252585),(891,123314344747336099095494722),(892,549700692145365843807275499662),(894,1387164214124249093),(896,3318097),(899,1153058409375260853),(900,2629913),(902,8560329682882506645654),(906,1819524075560099884),(912,954843394345042004),(913,1335320),(915,270242367599198228),(917,16912449623),(918,1134987379439861884),(920,1842030525804879918),(921,4888635188480499354405059534512278),(923,80273342496894),(925,136354877866071),(927,16644882519),(928,314470321470415540720478142508),(930,963850593599782998),(931,80273342496889),(932,16643981367),(933,3481969),(945,684627416702812184),(947,75264155630643656852258966),(949,1783483730447679532),(952,262470492037476332793191841836),(953,1008886589873487968),(956,4685981958111477760031),(958,14647012062339038109700),(963,208915598639163),(983,66527433310268),(1002,954875284611965065),(1005,17614238560735380151424580822902341649),(1011,1117012568181407864),(1016,1387164214124453908),(1023,1022421581300023446),(1028,1139532215182163996),(1045,1044962122512515238),(1065,1080989263351193705),(1067,136353871995000),(1069,851279847053607069),(1070,9150589481488032718968),(1072,1139514621721690274),(1074,29319845709414273399365657),(1078,1116972980930379896),(1079,1585335794821406800),(1098,1031427681043259561),(1107,6678405983748827086872),(1118,702630817612669013),(1141,2892057),(1142,828761848849604741),(1143,855785096552554646),(1144,229254349103124),(1145,824248351939559476),(1146,16711360638),(1149,1387155418501259289),(1151,3416445),(1156,9150287705672744869909),(1157,169328347684889),(1158,1035908187637710935),(1160,3416405),(1164,3514721),(1165,3416373),(1166,562996686692261913),(1167,279249566853939220),(1169,3449173),(1170,20737130544),(1172,1585329197751697425),(1174,702645113209921557),(1176,7933005284632488460420),(1179,68725181227028),(1180,80273342496855),(1181,66527433293872),(1183,119860593524936),(1184,382843355278901268),(1192,3514709),(1195,1153060607593250925),(1198,16913186940),(1199,14228070484),(1220,175930383663135),(1229,846777897163235461),(1230,563003285909930044),(1233,828762948898160788),(1237,1022420481855627428),(1238,1022418282630906004),(1243,9334881264245931221125),(1246,8523224525002509566087),(1248,563003285439946777),(1251,34088887427092),(1260,16711139412),(1272,123314603042287727034376258),(1274,14610298737421724516418),(1281,1157562001888608368),(1283,1121500773102297238),(1290,954848893111279751),(1300,64079746868077093224218708),(1301,1139540462862303411),(1315,1117018059497611305),(1317,1585336894333083733),(1320,1261054626988498963),(1321,436900847076155412)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x60c3dd80f51451 0xe3c4de804d0196 0xa6401883530ece 0x11cc4ae8485007e) (w 0x11ec002802d0c56 0x2c01d832f05c6 0x1d1407a87bc809b 0x5ea027c0bb0bde)) (q (w 0x1db448c835505d6 0x216c29487bc80a3 0x23cc186861100a2 0x12a414c82a30572) (w 0x4841758a5280a3 0x12a402880cb009e 0x257401f804d010e 0xb8c239847b090a))) (q (q (w 0x18ac19780310bf2 0xfe01d8005005a 0x21c4e085ef00b1 0x18ac018847312ba) (w 0xcec01d8005005a 0xee01d847b007e 0x12c19d802f1045 0x280c018800b1382)) (q (w 0x14016803b0b5e 0xec47a402f88ae 0x8cc3c38562807f 0x1b7c342876d06be) (w 0x1c444a88105021a 0xce406586e30c76 0xcec25488ef071e 0xfb4496404d9382)))) (q (q (q (w 0x13407f863b0196 0x12c017833b0532 0x21cc405832f1382 0x2c2d78a0311b6) (w 0x1eac0f480310bfa 0x14016803b007e 0xbca005c03b13b2 0x214496404b8076)) (q (w 0x8340c181270752 0xc8401982eb0b46 0xcec3b382990ba6 0x110c4e0802f090e) (w 0x2c41181dd0096 0x280c2fe803f0f56 0xcbc016803b1016 0x16bc29f803109ca))) (q (q (w 0x22bc2fb8005800a 0x4371872a8017 0xbe239888a805b 0x1600285f10016) (w 0x1f1a005c3150291 0xc7c48e4031926e 0x6c00b82188067 0xfe0d884ea8077)) (q (w 0x12e25b84bf0075 0x24a2026c30f138d 0xdf2027c6cd11d6 0xbb419d4051800a) (w 0x232c2f688e280b3 0x1c62d987a280bb 0x17c4041c0050475 0x21e1a189c6810b))))) (q (q (q (q (w 0x236002860b1035 0x1b8a049c54109e5 0x281c19d40a19222 0x29614e833a8147) (w 0xcaa053c4a30b0d 0x562054c07f0512 0x2ae25984a50d1e 0xcea056c2b70675)) (q (w 0x23b419d40b78576 0x2f615c833a8177 0xcea05fc2e30675 0xafc19d40c181e6) (w 0x316075833a8187 0xcea063c0e90675 0x3c419d40cd81da 0x3ae07c833a81d3))) (q (q (w 0xcea076c1b90675 0xa6419d40f185be 0x3d614d833a81e7 0xcea07cc3270675) (w 0xa8c17a41038376 0x43615181cc820b 0xcea08ac3310675 0x26dc19d411b86ca)) (q (w 0x48642d833a823b 0xcea093c7070675 0x218419d41299336 0x4de1c7833a826b) (w 0xcea09dc2630675 0x26b419d41479356 0x326064833a8293 0xcea0a6c32d0675)))) (q (q (q (w 0x199419d416387ce 0x5b64d1833a82cb 0xcea0b8c1a50675 0x225419d4175914e) (w 0x6361ca833a830b 0xcea0c7c1d90675 0x15cc19d40138026 0x676161833a8327)) (q (w 0x22420cfc2e10675 0x1220d0c899000a 0x1cfc45541a58dbe 0x5260a4850a8353) (w 0x1caa0d8c61d1199 0x1421d40018002 0xdd20dac8ab0367 0x6720dcc8ab000a))) (q (q (w 0x6520cec1b50bf2 0x23440f41bb88d2 0xc3c153408d8332 0xc3447d81148333) (w 0x25606f8094822b 0x119a019c0330001 0x4520dec43d023e 0x39437e411589ee)) (q (w 0x1f9c002865881cb 0x6160c2808c8383 0x23ea0e1c5eb11cd 0x6943a841c58dda) (w 0x69614084f904c2 0x71e088800300c1 0x2320e4c4d50725 0x177c05e41cb841e)))))) (q (q (q (q (q (w 0x40e081808c817b 0x29606380a5016d 0x232032c0650119 0x169c04940c78416) (w 0xcfc13c86b4839b 0x163c398835b06c2 0x74e00288a2839f 0x7563eb85ed0fb9)) (q (w 0x76635b828f04a1 0x24320bfc00502fd 0x36a0f0c745000a 0x33c39b87fb000a) (w 0x1d14235810e819f 0x11cc06d41e39272 0x7e62ac808c81b7 0x1cb40f180db0cc5))) (q (q (w 0xefc1e2893f0e6e 0x1dca06dc0cf0796 0x6406741e388e2 0x2260c880888033) (w 0x2067c1d10001 0x15740cb41838306 0x37606e8668832f 0x2320e8c5570119)) (q (w 0xa3404641fb8516 0x80e2a9808c8403 0x232104c54f0119 0x1554046420b8a7a) (w 0x8562a1808c841f 0x23210bc5490119 0xa44046421985ce 0x88e143808c8443)))) (q (q (q (w 0x232035c06b0119 0x3b4046406780ce 0x896172808c81db 0x232078c0f10119) (w 0x77404641d783ae 0x6de0db808c83bb 0x2320edc1db0119 0x81c046405980b2)) (q (w 0x816102808c840f 0x79a046c20d0119 0x7a408641e783d2 0x8360f48294821b) (w 0x702082c1e90209 0xefc39b85ed0bca 0x14720e0c3c50796 0x1c8c0e041e983ba))) (q (q (w 0x270406d41c18256 0x21b40f181c10ec6 0x11ac39040db8e8e 0x784087c10f01b6) (w 0x1be087874500de 0x1d1c087c17f10d9 0x70601182a882ff 0x42a0f0c2250d21)) (q (w 0x2192085c3410436 0x129c0ac83d707ba 0x8d41b041e3861a 0x23ec09a82530d66) (w 0x1b7c40288d3027e 0x564010864509ee 0xc3434781570172 0x4e401e87c90956))))) (q (q (q (q (w 0x4ac08a89090266 0xbf41ad413f8d0a 0x2434486df0286 0x55c05c81590042) (w 0x1f24255830d0d1e 0x24240998139007a 0x4fc342812b022a 0x1d404b83568013)) (q (w 0xd5a03ac021061a 0x5a40f18075046a 0x2e40fe865d0012 0x12ac0ac81570042) (w 0x242409c8133007a 0x1a1434781150f92 0x26186812b0dbe 0x8610082230459))) (q (q (w 0x19cc0838101004d 0x11a444c80e51496 0x1a4c27b89191312 0x1ddc3ba86df0d0a) (w 0xc3c1a4886b11a6 0x9e3758041062a 0x1d608b811302fd 0x784046829f0041)) (q (w 0x3b40614021844a 0x40c0b6408d81d2 0x774105882a812f 0x3a649b87be81cb) (w 0x44e16a834d040d 0x3e00780150031 0x4400b801b02fd 0x824081850c8023)))) (q (q (q (w 0x1f40fd8250802b 0x6dc2844017836e 0x1ac03740198b16 0x92c0e5401b80ca) (w 0x191407e4065848a 0x4940c9406f8c1e 0xeea08ac0f103b6 0x2440084035806a)) (q (w 0x2d4021876a822f 0x37452881070c5a 0x37c11881ef098a 0x5e2c580168087) (w 0x2d6169834d0409 0x2c2056c0f50159 0x2c60c8807d03f6 0x18c06d83a90379))) (q (q (w 0x34c224406380d2 0xa040d181f080d3 0x8cc307835e81a7 0x1b7c14082310d96) (w 0x17ec3af84f70d0a 0x40403740db8a62 0x13dc36f82310d96 0x42037c5fb0ebe)) (q (w 0x2e40a040f587ea 0x227205cc17902ee 0x4ac2444101917a 0x841bd801a820f) (w 0x2ba00dc21503ba 0x860c88505022e 0x48c3c641178442 0xec26f809e824b))))))) (q (q (q (q (q (q (w 0x3c2c4858b093a 0x1764199861e8077 0x506007819a827f 0x137c0ad842d0021) (w 0xd44047809f030e 0x644091832b0666 0x1be2047c00f093a 0x109c048844109be)) (q (w 0x50e00781910246 0x56626a81cf0ded 0x56e3a0834b0ee1 0x1e9a0b4c4bf0021) (w 0x116a0b6c219044a 0x46409241778b32 0x1dc42c680f4824b 0x8b4195822f0c46))) (q (q (w 0xb6c2ed829f03ae 0xce419f834705ae 0x11cc47340f5801e 0x10c33941799116) (w 0x1b7c34284f71222 0x13b40fa872f0e4a 0x37409c404381be 0x1b6431689110d3e)) (q (w 0xd407e891f0dae 0x37c02686ef13ea 0x246c0d582aa830f 0xd8439386d70c5a) (w 0x27d401a87710e62 0x66e06f841713e2 0x140417c84170069 0xd40ff86da8357)))) (q (q (q (w 0x6ac26a84e70092 0x2144002887f0b2e 0x13425384a1110e 0x2c0d541bd81be) (w 0x2332005c04d138e 0x16ec2b485970282 0xd436d874b0b7a 0x2c26a84e70092)) (q (w 0x21ac31a87d90246 0x127c02681bd08e6 0x190c25384a109ca 0x6ae06f817908ae) (w 0x864091849d01e9 0x190c44388510f9e 0x15a40bb40f588ae 0x240ef86250dde))) (q (q (w 0x21ac276872f0dbe 0x1fc408488c282ef 0x1b5c04f891b10ba 0x1dc43c281df045e) (w 0x190c20b841f0dde 0x27e007886b08ae 0x135402480350791 0x18d43ec809f02ee)) (q (w 0xd1c07a847310d6 0x139424f81ab067e 0x115c32184a70942 0x21aa07ac0df02f2) (w 0xd2400581bd08e6 0x128406f80f509b2 0x5e422b8643094e 0x11cc23a87a681eb))))) (q (q (q (q (w 0x6ac02888868357 0x237a07ac17901ea 0x3d607a888508e6 0x372041c08311cd) (w 0x42c36b877d1222 0xd43b880fd123e 0x128437b86ef13ea 0xc5406f804d094e)) (q (w 0x20c42740fd8caa 0x1354005408381ea 0x37c25384a101fa 0x17c41c040fd8686) (w 0x20e07a80830c7a 0x3d636f84f70461 0x7442c9821905ed 0x20c2b8810b800a))) (q (q (w 0x110c272810682f3 0x2e2083c0830216 0xbe43bb82550d26 0x2e6108859f02b6) (w 0x239c06a800f0035 0x6e041810b02f2 0x230c2be801702a9 0x6c3d34017801e)) (q (w 0x42c0bc810702da 0x843c2401b8106 0x39c13880218962 0x1cc422e86d706c2) (w 0x129c25086f70ee2 0x1c06f886b11a6 0x1e140588732820f 0x233420c81dd0962)))) (q (q (q (w 0x7e439785ed09da 0x5fa058c00f09aa 0x4440adc1db0166 0x1c5401e81bf0c8e) (w 0x3d409c86731456 0x20405886850012 0x41c1fa87e70b06 0x1f64091849d000e)) (q (w 0xce419f8349068e 0xb0443588d308ae 0x6c0d580df11ce 0x5e4041849f0216) (w 0x1bdc39889c682db 0x10642ca8500837b 0xd7c13882850b9e 0x1f9c05885830dbe))) (q (q (w 0x16bc091849d000e 0x239c26a83f503f2 0x1064142812c8163 0x2c43ec804307f6) (w 0x271c18a86ab0d72 0x234c2d781bd09aa 0x5b402688e710d6 0x42c00d81ab01be)) (q (w 0x82058c1790106 0x86003827104ea 0x3dc49885830101 0x2cc225836f075e) (w 0x4e402a803d0222 0x1b5c36c89110d3e 0x1c010835f123e 0x7e422b8167093a)))))) (q (q (q (q (q (w 0x24a059c00f01be 0x233409681dd0b2a 0x136402180b901c2 0x1a2c0b780b30fb2) (w 0x12840a7849f0dee 0x21ac46985af094e 0x37c02688e70582 0x127401040438356)) (q (w 0x5c010c0270fb2 0x18a417c84190f0a 0x10c26a85a10a02 0x5b405882530656) (w 0x5e4473801b0356 0x3c041849f0216 0x5542eb8018802f 0xcac461857d0c46))) (q (q (w 0xc5430b4019801e 0x14044e382f90832 0x1340de84d50b3a 0x12c408b87848037) (w 0x56c0df4027800e 0x243398a2b0cea 0x1cbc02b805b0d0a 0x9c20c84ed03ea)) (q (w 0x13543f385830102 0x1274003810707ea 0xce419f83490fb2 0xb0424f886b08ae) (w 0x15c40d580df11ce 0x1cc439c4009910e 0x2400d8535138e 0x5c2d7886b11a6)))) (q (q (q (w 0x221c0d580df11ce 0x18a401082f88013 0x10c00c84d50b42 0x239c0048253068e) (w 0x127c44385710356 0xa2004c0170a46 0x255c2dc40198c6a 0x94c2cd874b0656)) (q (w 0x1240de80350db6 0x2c02684d509ce 0x3c25384a1093e 0x12bc2f082dc8037) (w 0xa430681d710ba 0x860078123093a 0xe5c0ee87ff03d1 0x844618525119a))) (q (q (w 0xce41a487d90246 0x212c0d580df0036 0x127c47386350be2 0x234c00b852309ca) (w 0x221c00488df10d6 0x141be888a8013 0x2600484730012 0x17b40d0401787de)) (q (w 0x11ac004889d0043 0x13dc4854009802e 0x1f2425583ee802f 0x12ac19240298012) (w 0x4040108101000a 0xa423580290012 0x241ff88e48013 0x11ac254889c8043))))) (q (q (q (q (w 0x17fa01ac0210053 0x17b401a40438406 0x8423584a90342 0x260048021079e) (w 0x11ac0d085ed0051 0x762010c4a907de 0xa61958155021a 0x13c429b857d0129)) (q (w 0x212c04f87d8806b 0x5dc19f8349068e 0x239c31a800b01fa 0x21ac46984e5093e) (w 0x129c250802111ca 0x226425587c901be 0x2e44388df10ae 0x18d400d86270349))) (q (q (w 0x21ac46984e511ce 0x237c25587c9094e 0x226406f800b09ce 0x2401088e510ae) (w 0xd6413380188017 0x237c0058a4701a2 0x221c25587c909ca 0x239442b8899119a)) (q (w 0x3c24f80090042 0x25040a882648017 0x1f9a00cc0df034e 0x230c194857d0b22) (w 0x26c3c2842f0032 0x1041a484e3061a 0xe5c06f84e502ce 0x230a00dc8e70a82)))) (q (q (q (w 0xe3400c83af06fe 0x1e14233842f00c6 0x212c186809b0b62 0x37c2f880410692) (w 0x1264438541072e 0x1fc04082890051 0x6440a987e70b06 0x13d40d383710f0a)) (q (w 0xa6007849d000e 0x230c0c083290021 0xa61cb849d0052 0xa43ec801b0091) (w 0x221c47380df09ca 0x5840a2810e8037 0x160c03f80890102 0x10bc24e81910fce))) (q (q (w 0x6042c880108053 0x230c19480498afa 0x26c3c2842f0032 0x37c0208349061a) (w 0x664738541072e 0xc540fa83470fb5 0x7c02f809b00a6 0x7e0d380df04fe)) (q (w 0xa40c880a90021 0x3c24e800702a6 0x106437a89f4800f 0x17c00f81f50a66) (w 0x643ec80070f0a 0x16bc06f886b11a6 0x233400d888711ce 0x1c36687848023)))))))) (q (q (q (q (q (q (q (w 0x136436c87d90d3e 0x2c473801102b2 0x129c250886b11a6 0x221c25587c901be) (w 0x239442b8899119a 0x187424f80090042 0x1e9c23a8886800f 0x21fa003c0070013)) (q (w 0x1c2398007000a 0xd1419e819a8017 0xba008c417030e 0x1e00580070bda) (w 0x1c2435e400b801a 0x11bc443400d8d9a 0x2c00388b70033 0x23842548896800f))) (q (q (w 0x11a40e288988017 0x6e003831701ae 0x77c372812f09d5 0x1a0c34286dd0e5e) (w 0x24443928928803f 0x444001817300c2 0xe01e865b0c8e 0x1b5c48880dd0ac9)) (q (w 0x19cc01e800303be 0x118c06f801f0272 0x24442b2400381be 0x4200fc725004a) (w 0x4637284ef099a 0x6ec44c800311cd 0x115c46f8749110e 0x1e9c43588d3000e)))) (q (q (q (w 0x38424b4003916e 0x292c0e483d1025e 0x7bc22684eb09de 0x244436e872f0462) (w 0x19f434186851236 0x4bc24b402181be 0x107404c86df01ea 0x5cc27584ef0e22)) (q (w 0x15c02d8675003e 0x9c01086730272 0x1c22b8167093a 0x37c2d7886b11a6) (w 0x7e2f889c111ca 0x7c010c4630fb1 0x11a444c80df11ce 0x221c00d87c9000e))) (q (q (w 0xe45b87a70006 0x7618b801d01b1 0x2bc03e826b0419 0x1094209817d0316) (w 0x1f9c42e80f70122 0x230a00fc00f0322 0x7a012c1090b92 0x3fc02a8025093a)) (q (w 0x221c0a586730272 0x1f2406f804f0f0a 0xc00388df003a 0x215c44c89c111ca) (w 0x34a00ec8b70f4e 0x1cbc36f868509ee 0x37c00e87d90022 0x1c46f88571132))))) (q (q (q (q (w 0x22dc3d3886b11a6 0x6c44340118006 0xc6c014401b8f4e 0x1e140478143003b) (w 0x239c043800d1096 0x37c00388f0801b 0x740a1884a803f 0x1b343b587850efa)) (q (w 0x19f42c782330ce6 0x239c43588d30dae 0x341878315061a 0x37c4e088e5110e) (w 0x1f244738021003e 0x215c44c80df0036 0x22dc3d380070022 0x3c11640038006))) (q (q (w 0x36007832a800f 0x4d2008c00f0241 0x3c1a7401b801e 0x7e007807a803b) (w 0x2d2010c00f0699 0x3c0894025801e 0x11d400c8002801f 0x4fc00f4003910e)) (q (w 0x12c1ce84df08ce 0xa00fc03b0282 0xa013c88b00a2 0x22ea001c02708e6) (w 0x84c3ea402788de 0x16040db81cb0a1a 0x652014c21f0402 0x14241402f8006)))) (q (q (q (w 0xe01780030366 0x29a017c0331121 0x17ac00140338992 0x1062f280028077) (w 0xa00fc123003d 0x17a4001404b81de 0x13e32f8002809b 0x1a14099803d05f5)) (q (w 0x22ba01ec5fb0ebe 0xf40e34053846e 0x1d7c342813305f6 0x1b7c10e83d90bf6) (w 0x191c32d85fb0ebe 0x70403740578d66 0x66417d803d00ae 0xec2fd875f09ee))) (q (q (w 0x9c44540578006 0x15e020805680b7 0x15c029c0df00a5 0x18d433b40578082) (w 0x16dc0ee82dd0ad2 0x964186884f01fe 0x24ec2f581330672 0x16bc2fc84e506be)) (q (w 0x1d2c3af86850dbe 0x9dc00185fb0eb6 0x11541cb889e80bf 0x19d410b80690a3a) (w 0x188c011849f1012 0x16dc2ef85690552 0xce412c806d05ba 0xd841af80ff061a)))))) (q (q (q (q (q (w 0x1b7c09982fb007a 0x1d5448884f70d0a 0x5c13b875b0e96 0xc2fd875f03ba) (w 0xec42788e900be 0x10446881ed00a6 0x1d7c36f805704ee 0x5a200bc0030bf6)) (q (w 0x1f3400685ad096e 0xe40e680930bae 0x213c0ee81e91216 0x13dc44583970076) (w 0x234410a85fb0ebe 0x23a447188af0006 0x5e32180170082 0x8a2011c5270005))) (q (q (w 0x127c2d6403981be 0xa9c529803d861a 0xf41ad405381be 0x246c4a886d70892) (w 0x131c19c80530d86 0x19cc07f81f705ba 0x11a444e80df0072 0x214c46385d70bbe)) (q (w 0x77407281e90a3e 0x5c291803b109e 0x222c1cb88e90046 0x9c001804111a2) (w 0x22ba00bc0411116 0x17a400b80238082 0x13fc00140178006 0x39c0f589408073)))) (q (q (q (w 0x1542fd86d70a56 0x1fc425c875f1236 0x11a444e80df01ea 0x39446381ad062a) (w 0xe5c01d8041109e 0x5c01c8003009e 0x8e0f98022802f 0xc00b868d002e)) (q (w 0xe61b58048802f 0x14c4463803511c5 0x24443ae85fb0a5e 0xd6001867d0d06) (w 0x87412b85b5118d 0xc3c3ee801f0ebe 0x36c31a85fb0da2 0x16bc29882810b52))) (q (q (w 0x1b343c4884f0bf2 0x1f3427280df006a 0x115c321887301c6 0x14bc2e1401f8006) (w 0x3401c88c7034e 0x7c47185410e1a 0x4cc07f80e30f9a 0x11a444e80df006a)) (q (w 0xc468888b109e 0x1044458105004e 0xec00180170bf2 0x37c49281a2801b) (w 0xc5413c8469113a 0x5c00680411116 0x8c006c0030d5e 0x179c001800d0d1a))))) (q (q (q (q (w 0x1054457400d8006 0x104006888b1382 0x22ba006c0030bd2 0x134006804100b6) (w 0x1a5c001400d8096 0x5c23a865e802f 0x67a001c00d0006 0x17a40ce400d8232)) (q (w 0xc009873a802f 0x5e0018016803f 0x35400180130c79 0x9e00980d48047) (w 0xd600180590085 0x142201cc0030339 0x17c40e1403b828e 0x1062f2884e807b))) (q (q (w 0x3600180c10019 0x112020c03d0081 0x3c410380c70042 0x13fa021c00303b6) (w 0x10600180410026 0x212a00fc01f1155 0xc020803d004e 0xf6020802791ce)) (q (w 0x1423585f30875 0x1421d8131007a 0x15c2020c03d08d6 0x19401d404589a6) (w 0xc08181cb0486 0x126269863c8077 0x2b2025c5c70395 0xcba026c00301f2)))) (q (q (q (w 0x522027c045010a 0x40c03383ad031e 0x96c00340538006 0x14c0e5803b018e) (w 0xee0018103009a 0x2da026c0010365 0xc05d40538006 0x15e00180c280ab)) (q (w 0x3aa02cc0030199 0xc079405b8006 0x18600180a280bf 0x472031c0030235) (w 0xc00840658006 0x19e00181268023 0x6a034c0030251 0xc09d401b8006))) (q (q (w 0x1be00180c880db 0x53203bc00300ed 0xc0b1407b8006 0x1fe001817080fb) (w 0x5d2040c003026d 0xc0c640838006 0x4e0018012810b 0x312043c0030325)) (q (w 0xc0b240898006 0x24600180be811f 0x40a049c003031d 0xc05e40958006) (w 0x26e00180ec8133 0x29204fc00301e1 0xc0c240a38006 0x25e0018096814b))))))) (q (q (q (q (q (q (w 0x52046c0030119 0xc08a40158006 0xd631780348007 0xc12053c041090d) (w 0x22aa026c95d009a 0x82402140a983a6 0x225c3cd808f015b 0x25c05280950082)) (q (w 0x1e92047c04f013e 0xe40f0800f0412 0x6c0eb808f0002 0x27c04a805f008e) (w 0x3a000c04f014a 0x11e104801b03ae 0x17c02088971136 0x13c052809f012a))) (q (q (w 0x237c02388e4815f 0x29404f809500be 0x4c27f4047809e 0x1e40c440b1809e) (w 0x1c17f80610246 0x238445c87cb0052 0x3c0eb801b0022 0x11c238820308e6)) (q (w 0x4c02f80410162 0x13c052809f012a 0x132000c0af0002 0x10405780010162) (w 0x1fc051817e8003 0x11e027809f012a 0x13c009800300e2 0x237c056804680f3)))) (q (q (q (w 0x13c05280950f4e 0x20e49b808280ff 0x1fc1018043008e 0x2540478079002e) (w 0x27c04b80cb014a 0xc4200bc001009e 0x1e602780130082 0x5ac09e80e106b9)) (q (w 0xf5c24780230c82 0x12540bd815707f2 0x129436b87250d1e 0x1f2425480a10156) (w 0x32c186886b116e 0x2c40008079012e 0x75c00884570c86 0x27c04a8209001e))) (q (q (w 0x8e02780a500be 0xdc015804b0029 0xbfc030811f01f6 0x19c2398029000e) (w 0x3c0eb80110046 0x4c02f80410412 0x27c04b80a5012a 0x1e02780170256)) (q (w 0x237c101863300cd 0x2c40008609000e 0x11c40134007809e 0x13a003c0b1000e) (w 0x1cc1b14015803e 0xf5c4918373086a 0xfe426580ab0ed2 0x190c42c87bd0c22))))) (q (q (q (q (w 0x33c254899d0b0e 0x32c052830d09ea 0x5c027809f012e 0x3a4000800700f2) (w 0x75c00880970196 0x2540008079001e 0x294104805f013e 0x8fc0cb401f809e)) (q (w 0x1db41eb86130047 0x1c944a884cf10de 0xb401981830156 0x22bc08087cd0142) (w 0x4400f88731176 0x13d4104800f03ae 0xc3404a805f0082 0x27c04b80cb014a))) (q (q (w 0x1e40038001009e 0x2ac1ea80228023 0x21bc3b687c70c26 0x1c944a8803b099e) (w 0xcc10180a70306 0x22a400580a1005a 0x4445a886711be 0x294186804109ea)) (q (w 0x13c04f80970196 0x1e400b812b0c12 0x2e00380b10002 0x17c03e808902fd) (w 0x46027809f012e 0x1e05880070029 0xd402180930061 0x1e400580070406)))) (q (q (q (w 0x32c05280950002 0x6027809f012e 0x18ca003c04112bd 0x19c00781d70036) (w 0x1c44c800b8406 0x29404a805f0082 0x13c00085af013e 0xe340158024800f)) (q (w 0x6c0eb806d05aa 0x25402f80b111ca 0x13c04f8097014a 0x239c1a4815e802b) (w 0x9c4010835d05ae 0x83c49484b10396 0x28444386d70e4a 0x2c445b87c90956))) (q (q (w 0xc3404a805f002a 0x27c04b80cb014a 0x13c00180110002 0x25402f800b000e) (w 0x42d7809f014a 0x2c40d84001809e 0x13c009800108e2 0x4c02086808003)) (q (w 0x132003c001009e 0x13c009804109fe 0x6a2005c0070002 0x402780130162) (w 0x25c0658082802b 0x10c023800b000e 0x541018095014a 0x10e2003c04f013e)))))) (q (q (q (q (q (w 0xbc3e1400b8be6 0x44003800b0152 0x542fc82030086 0x25400980410002) (w 0x792000c04f014a 0x23fc397886f0116 0x1c0404e867d0d0a 0x9cc254815d0ed6)) (q (w 0x12a4137827f04f2 0x4c23b8070800f 0x72005c04f007a 0x1043c68a1500f6) (w 0x1b40f38477009e 0x4940308081010e 0xf0c1cf8a028023 0x13c04880130732))) (q (q (w 0x13c009805d007a 0x190c003861a802b 0x15ec000800b08ae 0x13c0098079002a) (w 0x5e254861a800f 0xf423986bb10f5 0x262436e8919002e 0x11cc00980071116)) (q (w 0x5403c803d009e 0x79c03d8a14800f 0x184043806d003a 0x4c020812300c6) (w 0x5602780910002 0x2c095800703aa 0x11c4027803d0026 0x1de443f4007807a)))) (q (q (q (w 0x13c01e84730026 0x222c00080070502 0x4c30d803d08e6 0x440004007809e) (w 0x13c01e80910026 0x543e74001800e 0x11cc00380010256 0x601e8471007a)) (q (w 0x1e00085ef0071 0x23440038001035d 0x6003804f0026 0x1e02d809b00a5) (w 0xe340bf80590101 0x1dc04f8003000e 0x179444c800d0f4e 0xc04000804900be))) (q (q (w 0x1c2f288b6800f 0x5fc02a801c800f 0x17c091806f05ae 0x5fa005c003013e) (w 0x221a006c08500ca 0x26446f82150dce 0x32c186856b119a 0x161c33585ed0b2a)) (q (w 0x1364254803f14a6 0x343ec88e50692 0xc04f88c30016 0x77406a40038002) (w 0x13643ec8123010e 0x27c00187c90312 0x179445b800900ee 0xc0400080070092))))) (q (q (q (w 0x6e423980508007 0xe2f780030bf2 0x179400184710031 0xe2f785e5036a) (w 0x239a003c09b0049 0x2342004c0030bce 0x1c046400b8006 0xb54077807500d6)) (q (w 0x17c00581dd05b2 0x3c0344007813e 0x27c02f809b018e 0x111c34b400d83ba) (w 0x360018215001a 0x26c065830d00ad 0x22bc22386cb0f5e 0x17a400180ff013e))) (q (q (w 0x3416a833910a6 0x27c02f81dd05b2 0x11400480070016 0xc47380010006) (w 0x222c23981ae800f 0x1c002c00511a2 0x1dc45d40078006 0x600180070002)) (q (w 0x222c00184750f55 0x239c2f488af0002 0x11bc44540018006 0x17a445780010006) (w 0xc002800311ce 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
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
  intro h16 h28 h32 h36 h44 h58 h59 h64 h108 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4010,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1021,(R u37 Z1974 37),(R u121 Z3137 121)⟩,⟨⟨Z291,(R Z4108 u36 36),Z291,Z291⟩,(R u32 Z1200 32),(R u108 Z2267 108),Z3436⟩,⟨Z513,(R u85 Z1482 85),(R (R Z2563 u49 49) u58 58),Z3692⟩,⟨Z765,Z1755,Z2792,Z3910⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4032,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1061 85),(R Z2034 u36 36),(R Z3207 u122 122)⟩,⟨⟨Z382,Z4125,Z382,Z382⟩,(R u121 Z1277 121),Z2330,Z3509⟩,⟨Z555,Z1518,(R Z2646 u123 123),Z3756⟩,⟨Z883,Z1813,Z2826,Z3932⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4057,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1103 85),Z2112,Z3322⟩,⟨⟨(R u65 Z443 65),Z4144,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,Z2376,Z3568⟩,⟨(R Z643 u5 5),(R u32 Z1558 32),Z2679,Z3817⟩,⟨Z927,(R u101 Z1891 101),Z2889,Z3953⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4088,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1159 85),(R u108 Z2201 108),Z3380⟩,⟨⟨Z476,Z4163,Z476,Z476⟩,Z1423,(R Z2429 u127 127),Z3620⟩,⟨Z721,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u101 (R u85 Z2736 85) 101),Z3866⟩,⟨Z980,(R u101 Z1932 101),(R u121 Z2944 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4015 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1038,(R u101 Z1987 101),Z3158⟩,⟨⟨Z331,(R Z4112 u36 36),Z331,Z331⟩,Z1218,(R u108 Z2275 108),Z3446⟩,⟨Z519,(R u85 Z1493 85),(R Z2589 u122 122),Z3708⟩,⟨Z773,Z1761,Z2796,(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4038 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1068 85),Z2049,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z401,Z4129,Z401,Z401⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2341,Z3515⟩,⟨Z562,Z1533,Z2654,Z3761⟩,⟨Z899,(R u108 Z1853 108),Z2851,Z3938⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4061,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3327⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,Z1372,Z2383,Z3602⟩,⟨Z648,(R u32 Z1563 32),Z2683,Z3828⟩,⟨Z931,(R u101 Z1896 101),Z2905,Z3958⟩⟩,⟨⟨⟨Z180,Z4096,Z180,Z180⟩,(R u85 Z1169 85),(R u108 Z2251 108),Z3397⟩,⟨⟨Z488,(R Z4167 u127 127),Z488,Z488⟩,Z1430,(R (R Z2456 u44 44) u64 64),Z3641⟩,⟨Z736,(R u101 (R u65 Z1698 65) 101),Z2753,Z3876⟩,⟨Z989,(R u101 Z1936 101),(R u59 (R u57 Z3002 57) 59),(R Z3993 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4021,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1044 21),(R u101 Z2000 101),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z335,Z4117,Z335,Z335⟩,Z1227,(R u101 Z2307 101),Z3460⟩,⟨Z538,(R u32 Z1503 32),Z2630,Z3715⟩,⟨Z805,(R Z1788 u36 36),Z2803,Z3922⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4047,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1077 21),Z2058,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z405,Z4134,Z405,Z405⟩,Z1325,Z2346,Z3522⟩,⟨(R (R Z587 u16 16) u44 44),Z1545,Z2665,Z3776⟩,⟨Z908,(R u37 Z1874 37),Z2862,Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4079 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1128,(R u108 Z2154 108),Z3335⟩,⟨⟨Z465,(R Z4153 u127 127),Z465,Z465⟩,Z1381,Z2388,Z3610⟩,⟨Z678,Z1596,Z2687,Z3832⟩,⟨Z936,(R u37 Z1906 37),Z2909,Z3970⟩⟩,⟨⟨⟨Z191,Z4100,Z191,Z191⟩,Z1182,(R u108 Z2255 108),Z3424⟩,⟨Z499,(R Z1441 u96 96),(R u121 Z2516 121),Z3665⟩,⟨Z743,Z1729,Z2768,Z3880⟩,⟨(R Z1010 u28 28),(R u101 Z1941 101),(R u59 (R u57 Z3012 57) 59),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1052 21),Z2020,Z3193⟩,⟨⟨Z372,Z4121,Z372,Z372⟩,(R u121 Z1265 121),(R u101 Z2320 101),Z3501⟩,⟨Z548,(R u32 Z1513 32),(R Z2641 u123 123),Z3746⟩,⟨(R u85 (R u65 Z862 65) 85),Z1800,Z2814,(R Z3928 u36 36)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4053 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1081 21),(R u121 Z2100 121),Z3318⟩,⟨⟨(R u1 Z417 1),Z4139,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1337 u122 122),Z2367,Z3546⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1553,Z2675,Z3800⟩,⟨Z923,(R u37 Z1880 37),(R Z2883 u64 64),(R Z3949 u36 36)⟩⟩,⟨⟨⟨Z149,Z4083,Z149,Z149⟩,(R u21 Z1144 21),(R u59 Z2189 59),Z3351⟩,⟨⟨Z472,Z4159,Z472,Z472⟩,(R Z1391 u123 123),Z2392,Z3616⟩,⟨(R Z697 u16 16),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2692,Z3861⟩,⟨Z969,(R u37 Z1910 37),(R u121 Z2940 121),Z3978⟩⟩,⟨⟨⟨Z284,(R Z4104 u36 36),Z284,Z284⟩,(R u32 Z1193 32),(R u108 Z2261 108),Z3430⟩,⟨Z505,(R u21 Z1449 21),Z2554,Z3680⟩,⟨(R Z749 u16 16),Z1750,Z2777,Z3900⟩,⟨(R Z1015 u28 28),(R u37 Z1960 37),Z3052,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4011,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1022,Z1983,(R u121 Z3138 121)⟩,⟨⟨Z300,(R Z4109 u36 36),Z300,Z300⟩,(R u32 Z1202 32),(R u108 Z2268 108),Z3437⟩,⟨Z515,(R u85 Z1484 85),(R (R Z2565 u49 49) u58 58),Z3694⟩,⟨Z767,Z1757,Z2793,Z3914⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4033 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1062 85),Z2043,(R Z3209 u122 122)⟩,⟨⟨Z389,Z4126,Z389,Z389⟩,Z1288,Z2332,Z3510⟩,⟨Z557,Z1519,Z2647,Z3758⟩,⟨Z894,Z1817,Z2829,Z3933⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4058,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1104 85),Z2117,Z3323⟩,⟨⟨(R u65 Z446 65),Z4145,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1358,Z2377,Z3569⟩,⟨(R Z644 u5 5),(R u32 Z1560 32),Z2680,Z3820⟩,⟨Z928,(R u101 Z1892 101),Z2893,Z3954⟩⟩,⟨⟨⟨Z174,Z4089,Z174,Z174⟩,(R u85 Z1166 85),(R u108 Z2203 108),Z3384⟩,⟨⟨Z478,(R Z4164 u127 127),Z478,Z478⟩,Z1424,(R Z2432 u127 127),Z3632⟩,⟨Z722,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z3868⟩,⟨Z982,(R u101 Z1933 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4016 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1039,(R u101 Z1995 101),Z3178⟩,⟨⟨Z332,(R (R Z4113 u36 36) u127 127),Z332,Z332⟩,Z1220,Z2276,Z3449⟩,⟨Z520,Z1496,(R Z2591 u122 122),Z3710⟩,⟨Z775,Z1763,Z2797,Z3918⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4040,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1069 85),Z2050,Z3301⟩,⟨⟨Z402,Z4130,Z402,Z402⟩,(R (R Z1313 u25 25) u58 58),Z2342,Z3517⟩,⟨Z565,Z1536,Z2658,Z3762⟩,⟨Z900,(R u108 Z1855 108),(R Z2856 u127 127),(R Z3939 u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4062,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3328⟩,⟨⟨Z459,Z4150,Z459,Z459⟩,Z1373,Z2385,Z3604⟩,⟨Z651,Z1573,Z2684,Z3829⟩,⟨Z932,(R u101 Z1898 101),Z2906,Z3959⟩⟩,⟨⟨⟨Z181,Z4097,Z181,Z181⟩,(R u85 Z1170 85),(R u108 Z2252 108),Z3399⟩,⟨Z491,Z1434,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3645⟩,⟨Z740,(R u101 (R u65 Z1703 65) 101),Z2764,Z3877⟩,⟨Z995,(R u101 Z1937 101),(R u59 (R u57 Z3003 57) 59),(R Z3994 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4022 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1046 21),Z2009,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4118,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1229 u96 96),(R u101 Z2311 101),Z3467⟩,⟨Z541,(R u32 Z1504 32),Z2632,Z3716⟩,⟨Z818,Z1796,Z2804,Z3924⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4049 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1078 21),Z2059,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z406,Z4136,Z406,Z406⟩,Z1328,Z2348,Z3524⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1546,(R Z2668 u36 36),Z3778⟩,⟨Z920,(R u37 Z1875 37),Z2865,Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4080 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u108 Z2158 108),Z3337⟩,⟨⟨Z469,Z4156,Z469,Z469⟩,Z1384,Z2389,Z3613⟩,⟨(R Z692 u16 16),(R (R Z1603 u96 96) u127 127),Z2688,Z3854⟩,⟨Z942,(R u37 Z1907 37),Z2910,Z3971⟩⟩,⟨⟨⟨Z258,(R Z4101 u127 127),Z258,Z258⟩,(R u32 Z1187 32),(R u108 Z2257 108),Z3425⟩,⟨Z501,(R Z1445 u96 96),Z2537,Z3666⟩,⟨(R Z746 u16 16),Z1732,Z2770,Z3881⟩,⟨(R Z1011 u28 28),Z1957,(R u59 (R u57 Z3013 57) 59),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4027,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1057 21),Z2025,Z3199⟩,⟨⟨(R Z374 u16 16),Z4122,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u121 Z1268 121),(R u101 Z2322 101),Z3503⟩,⟨Z550,(R u32 Z1514 32),(R Z2642 u123 123),Z3747⟩,⟨(R u85 (R u65 Z868 65) 85),Z1801,Z2815,Z3929⟩⟩,⟨⟨⟨Z87,Z4054,Z87,Z87⟩,(R u21 Z1084 21),(R u121 Z2102 121),Z3319⟩,⟨⟨(R u65 Z434 65),(R Z4140 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1338 u122 122),Z2371,Z3563⟩,⟨(R u108 Z595 108),(R u32 Z1554 32),Z2676,Z3810⟩,⟨Z924,(R u37 (R Z1888 u5 5) 37),(R Z2884 u64 64),Z3950⟩⟩,⟨⟨⟨Z152,Z4084,Z152,Z152⟩,(R u85 Z1156 85),(R (R Z2192 u41 41) u44 44),Z3357⟩,⟨⟨Z473,(R Z4160 u127 127),Z473,Z473⟩,(R Z1392 u123 123),Z2408,Z3617⟩,⟨Z705,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2693,Z3862⟩,⟨Z970,(R u37 Z1911 37),(R u121 Z2941 121),Z3979⟩⟩,⟨⟨⟨Z285,(R Z4105 u36 36),Z285,Z285⟩,(R u32 Z1196 32),(R u108 Z2263 108),Z3432⟩,⟨Z507,(R u21 Z1455 21),Z2557,Z3689⟩,⟨Z756,Z1751,Z2778,(R Z3906 u36 36)⟩,⟨Z1016,(R u37 Z1961 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4012,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1036,(R u101 Z1985 101),(R u121 Z3150 121)⟩,⟨⟨(R Z323 u5 5),(R Z4110 u36 36),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1205,(R u108 Z2269 108),Z3439⟩,⟨Z516,(R u85 Z1488 85),(R Z2567 u58 58),Z3696⟩,⟨Z770,Z1758,Z2794,Z3915⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4034,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1065 85),Z2044,(R Z3210 u122 122)⟩,⟨⟨Z393,Z4127,Z393,Z393⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2333,Z3512⟩,⟨Z558,Z1525,Z2648,Z3759⟩,⟨Z896,(R u108 Z1846 108),Z2838,Z3936⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4059,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),Z2135,Z3325⟩,⟨⟨(R u65 Z447 65),Z4146,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1369,Z2378,Z3570⟩,⟨Z645,(R u32 Z1561 32),Z2681,Z3823⟩,⟨Z929,(R u101 Z1894 101),Z2894,Z3955⟩⟩,⟨⟨⟨Z175,Z4090,Z175,Z175⟩,(R u85 Z1167 85),(R u108 Z2205 108),Z3385⟩,⟨⟨Z479,Z4165,Z479,Z479⟩,Z1428,Z2435,Z3633⟩,⟨Z723,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2745 85) 101),Z3874⟩,⟨Z983,(R u101 Z1934 101),(R u59 (R u57 Z3000 57) 59),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4017,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1040,(R u101 Z1996 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z333,Z4114,Z333,Z333⟩,Z1221,(R u37 Z2278 37),Z3456⟩,⟨Z521,Z1500,(R Z2593 u122 122),Z3712⟩,⟨Z776,Z1765,Z2799,Z3919⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4043,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2053,Z3302⟩,⟨⟨Z403,Z4131,Z403,Z403⟩,(R (R Z1314 u28 28) u58 58),Z2343,Z3519⟩,⟨Z567,Z1543,Z2660,Z3763⟩,⟨Z901,(R u108 Z1859 108),(R Z2858 u127 127),Z3940⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4063,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),(R (R Z2143 u44 44) u58 58),Z3331⟩,⟨⟨Z460,Z4151,Z460,Z460⟩,Z1375,Z2386,Z3606⟩,⟨Z656,Z1579,Z2685,Z3830⟩,⟨Z933,(R u101 (R Z1904 u69 69) 101),Z2907,(R Z3960 u127 127)⟩⟩,⟨⟨⟨Z183,Z4098,Z183,Z183⟩,(R u85 Z1171 85),(R u108 Z2253 108),Z3412⟩,⟨Z495,Z1435,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3661⟩,⟨Z741,(R u101 (R u65 Z1704 65) 101),Z2765,Z3878⟩,⟨Z1001,(R u101 Z1938 101),(R u59 (R u57 Z3010 57) 59),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4023,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1048 21),Z2011,Z3186⟩,⟨⟨(R Z352 u69 69),Z4119,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1230 u96 96),(R u101 Z2313 101),Z3488⟩,⟨Z544,(R u32 Z1511 32),Z2636,Z3742⟩,⟨(R u21 (R u1 Z836 1) 21),Z1797,Z2806,Z3926⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4051,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1079 21),(R u121 Z2093 121),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u1 Z408 1),Z4137,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1331,Z2354,Z3525⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1547 u96 96),(R Z2672 u36 36),Z3780⟩,⟨Z921,(R u37 Z1876 37),(R Z2880 u64 64),Z3945⟩⟩,⟨⟨⟨Z141,Z4081,Z141,Z141⟩,(R u21 Z1132 21),(R Z2168 u122 122),Z3339⟩,⟨⟨Z470,Z4157,Z470,Z470⟩,(R Z1389 u123 123),Z2390,Z3614⟩,⟨(R Z693 u16 16),(R u32 Z1608 32),Z2689,Z3859⟩,⟨Z962,(R u37 Z1908 37),Z2911,Z3973⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4102 u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1190 32),(R u108 Z2258 108),Z3427⟩,⟨Z502,(R Z1446 u96 96),Z2541,Z3668⟩,⟨(R Z747 u16 16),(R Z1734 u36 36),Z2771,Z3885⟩,⟨(R Z1013 u28 28),Z1958,(R u59 (R u57 Z3014 57) 59),Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4030,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R Z1059 u5 5) 21),Z2026,(R Z3205 u122 122)⟩,⟨⟨(R Z378 u16 16),(R Z4123 u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u121 Z1271 121),Z2325,Z3506⟩,⟨Z551,(R u32 Z1515 32),(R Z2644 u123 123),Z3750⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,Z2823,Z3930⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4055,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1085 21),(R u121 Z2106 121),Z3320⟩,⟨⟨(R u65 Z437 65),Z4142,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1339 u122 122),Z2374,Z3564⟩,⟨Z621,(R u32 Z1556 32),Z2677,Z3811⟩,⟨Z925,(R u101 Z1889 101),(R Z2885 u64 64),Z3951⟩⟩,⟨⟨⟨Z155,Z4086,Z155,Z155⟩,(R u85 Z1157 85),(R u108 Z2198 108),Z3372⟩,⟨⟨Z474,(R Z4161 u127 127),Z474,Z474⟩,(R Z1393 u123 123),Z2421,Z3618⟩,⟨Z715,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u37 (R u21 Z2710 21) 37),Z3863⟩,⟨Z971,(R u37 Z1912 37),(R u121 Z2942 121),(R Z3980 u127 127)⟩⟩,⟨⟨⟨Z287,(R Z4106 u36 36),Z287,Z287⟩,(R u32 Z1197 32),(R u108 Z2265 108),Z3433⟩,⟨Z508,(R u21 Z1461 21),Z2560,Z3690⟩,⟨Z758,Z1752,Z2790,Z3907⟩,⟨Z1017,(R u37 Z1962 37),(R u108 Z3097 108),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4014,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1037,(R u101 Z1986 101),(R Z3155 u127 127)⟩,⟨⟨(R Z326 u5 5),(R Z4111 u36 36),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1215,(R u108 Z2271 108),Z3445⟩,⟨Z517,(R u85 Z1490 85),(R Z2588 u122 122),Z3707⟩,⟨Z771,Z1760,Z2795,Z3916⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4037,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1066 85),Z2047,Z3231⟩,⟨⟨Z400,Z4128,Z400,Z400⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2340,Z3514⟩,⟨Z560,Z1532,Z2651,Z3760⟩,⟨Z898,(R u108 Z1849 108),Z2839,Z3937⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4060,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3326⟩,⟨⟨(R u65 Z450 65),(R Z4147 u127 127),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1370,Z2382,Z3598⟩,⟨Z647,(R u32 Z1562 32),Z2682,Z3827⟩,⟨Z930,(R u101 Z1895 101),Z2900,Z3957⟩⟩,⟨⟨⟨Z177,Z4095,Z177,Z177⟩,(R u85 Z1168 85),(R Z2222 u123 123),Z3394⟩,⟨⟨Z484,(R Z4166 u127 127),Z484,Z484⟩,Z1429,Z2437,Z3635⟩,⟨Z724,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),Z3875⟩,⟨Z985,(R u101 Z1935 101),(R u59 (R u57 Z3001 57) 59),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1041,(R u101 Z1998 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,Z1224,(R u37 Z2291 37),Z3458⟩,⟨Z522,(R u32 Z1501 32),Z2594,Z3713⟩,⟨Z804,Z1783,Z2802,Z3921⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4045,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,Z2056,Z3307⟩,⟨⟨Z404,(R Z4132 u127 127),Z404,Z404⟩,Z1316,Z2345,Z3521⟩,⟨(R (R Z586 u16 16) u28 28),Z1544,Z2662,Z3764⟩,⟨Z903,Z1867,Z2859,Z3941⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4064 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),(R u108 Z2145 108),Z3333⟩,⟨⟨Z463,Z4152,Z463,Z463⟩,Z1378,Z2387,Z3608⟩,⟨Z671,Z1591,Z2686,Z3831⟩,⟨Z934,Z1905,Z2908,(R Z3969 u36 36)⟩⟩,⟨⟨⟨Z186,Z4099,Z186,Z186⟩,Z1180,(R u108 Z2254 108),Z3417⟩,⟨Z497,Z1440,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3663⟩,⟨Z742,Z1712,Z2766,Z3879⟩,⟨Z1008,(R u101 Z1939 101),(R u59 (R u57 Z3011 57) 59),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4024,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1050 21),Z2019,Z3188⟩,⟨⟨Z365,Z4120,Z365,Z365⟩,(R Z1232 u96 96),(R u101 Z2317 101),Z3500⟩,⟨Z546,(R u32 Z1512 32),Z2639,Z3745⟩,⟨(R u21 (R u1 Z842 1) 21),Z1799,Z2811,Z3927⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4052,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1080 21),(R u121 Z2096 121),Z3317⟩,⟨⟨(R u1 Z411 1),Z4138,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1336 u122 122),Z2365,Z3545⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z1550 u96 96),Z2674,Z3795⟩,⟨Z922,(R u37 Z1879 37),(R Z2881 u64 64),Z3948⟩⟩,⟨⟨⟨Z146,Z4082,Z146,Z146⟩,(R u21 Z1140 21),Z2170,Z3341⟩,⟨⟨Z471,Z4158,Z471,Z471⟩,(R Z1390 u123 123),Z2391,Z3615⟩,⟨(R Z694 u16 16),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2691,Z3860⟩,⟨Z967,(R u37 Z1909 37),(R u121 Z2939 121),Z3974⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4103 u36 36),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u32 Z1191 32),(R u108 Z2259 108),Z3428⟩,⟨Z504,Z1447,Z2553,Z3670⟩,⟨(R Z748 u16 16),(R Z1735 u36 36),Z2776,Z3886⟩,⟨(R Z1014 u28 28),(R u37 Z1959 37),(R u59 (R u57 Z3015 57) 59),Z4001⟩⟩⟩,⟨⟨⟨⟨Z35,Z4031,Z35,Z35⟩,(R u85 Z1060 85),Z2031,(R Z3206 u122 122)⟩,⟨⟨(R Z379 u16 16),Z4124,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u121 Z1274 121),Z2329,Z3508⟩,⟨Z554,(R u32 Z1516 32),(R Z2645 u123 123),Z3752⟩,⟨(R u85 (R u65 Z875 65) 85),Z1811,Z2824,Z3931⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4056,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1086 21),(R u121 Z2109 121),Z3321⟩,⟨⟨(R u65 Z441 65),Z4143,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1340 u122 122),Z2375,Z3566⟩,⟨Z628,(R u32 Z1557 32),Z2678,Z3816⟩,⟨Z926,(R u101 Z1890 101),Z2887,Z3952⟩⟩,⟨⟨⟨Z158,Z4087,Z158,Z158⟩,(R u85 Z1158 85),(R u108 Z2200 108),Z3373⟩,⟨⟨Z475,Z4162,Z475,Z475⟩,Z1422,Z2426,Z3619⟩,⟨Z718,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u37 (R u21 Z2716 21) 37),Z3864⟩,⟨Z972,(R u37 Z1913 37),(R u121 Z2943 121),Z3982⟩⟩,⟨⟨⟨Z288,(R Z4107 u36 36),Z288,Z288⟩,(R u32 Z1199 32),(R u108 Z2266 108),Z3434⟩,⟨Z512,(R u85 Z1475 85),(R (R Z2562 u49 49) u58 58),Z3691⟩,⟨Z760,Z1754,Z2791,Z3908⟩,⟨Z1020,(R u37 Z1972 37),(R (R Z3100 u122 122) u123 123),Z4008⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
