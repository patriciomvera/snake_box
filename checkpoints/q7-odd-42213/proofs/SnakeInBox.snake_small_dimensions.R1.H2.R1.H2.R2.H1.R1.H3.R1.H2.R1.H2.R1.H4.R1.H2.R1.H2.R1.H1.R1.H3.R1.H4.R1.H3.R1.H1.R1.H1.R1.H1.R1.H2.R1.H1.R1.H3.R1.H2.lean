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
private def s2751257 : Store4 := (node (node (node (node (node (lf 57349) (lf 163831125229612) (lf 14698569875) (lf 141304157634800)) (node (lf 918828892453707908) (lf 12148170899) (lf 121510733455517) (lf 3326269)) (node (lf 47830433718279) (lf 68723570860085) (lf 1071984270166769830) (lf 3449251)) (node (lf 123705863954589) (lf 1477237857751449668) (lf 13577312605488510992464) (lf 1376296))) (node (node (lf 13221568645) (lf 11611185293) (lf 52232641372183) (lf 3482023)) (node (lf 1204243) (lf 101716973625493) (lf 53332689936415) (lf 3408201)) (node (lf 13745439023113) (lf 851282596235411612) (lf 66528037642281) (lf 92368640737296)) (node (lf 99517413531813) (lf 14027432133) (lf 9445818463007429755056) (lf 123159530176596))) (node (node (lf 13355786375) (lf 16040468655) (lf 16711852185) (lf 3490073)) (node (lf 15944596496389) (lf 105015642742935) (lf 17248821469) (lf 3539285)) (node (lf 102815008792731) (lf 175926021685296) (lf 62129722662989) (lf 123155503644696)) (node (lf 56628003282983) (lf 14966989007) (lf 17249018089) (lf 131956428636256))) (node (node (lf 92918464454791) (lf 7583703081) (lf 53332555817045) (lf 3506473)) (node (lf 99516071190661) (lf 833265998702641304) (lf 130307497435301) (lf 3539301)) (node (lf 8117414157133615939724) (lf 116561924366468) (lf 130307497500845) (lf 138548935098396)) (node (lf 57727649128485) (lf 7584096337) (lf 141304224768189) (lf 138555109113976)))) (node (node (node (lf 1204359) (lf 12483674284) (lf 186923151433796) (lf 3162371)) (node (lf 10035389090457605750792) (lf 837769598330101906) (lf 139103322218653) (lf 3375425)) (node (lf 100615985504407) (lf 4094009373) (lf 7047274597) (lf 3187075)) (node (lf 123705863938193) (lf 1477237857751433224) (lf 13577312605488242360368) (lf 126455917625396))) (node (node (lf 11074183301) (lf 8707709976289488437388) (lf 14967038151) (lf 3178765)) (node (lf 14161191059) (lf 828761849185206420) (lf 122609976598687) (lf 3539273)) (node (lf 1261021641035644936) (lf 1135011022027194524) (lf 136904835916005) (lf 125353990062096)) (node (lf 125906229469349) (lf 13758931085) (lf 1859795) (lf 136353669906516))) (node (node (lf 7305658333200028598407) (lf 12819226767) (lf 136354475966616) (lf 3178789)) (node (lf 46730922074117) (lf 855785096552431766) (lf 9445746397716005126304) (lf 3318163)) (node (lf 102815008776339) (lf 1613893) (lf 68726792429645) (lf 136349643374616)) (node (lf 10847144912193109417990) (lf 16040714439) (lf 16980598971) (lf 126459138850916))) (node (node (lf 92919001325701) (lf 97318524493969) (lf 53332555767885) (lf 3244331)) (node (lf 117110136348821) (lf 12819341499) (lf 1062975421309026468) (lf 3162479)) (node (lf 52231030431767) (lf 6912860231) (lf 1135037413527748780) (lf 125354929586206)) (node (lf 10920940892388331929608) (lf 101553901350691461298487312) (lf 141304224653533) (lf 10920940892388331929608)))) (node (node (node (lf 4630585349) (lf 7315267629) (lf 14832804051) (lf 3252619)) (node (lf 97317584773261) (lf 169328817643540) (lf 139103053652125) (lf 3506497)) (node (lf 118208171532435) (lf 95509714816837451367415836) (lf 7047274537) (lf 3416479)) (node (lf 29139809902597) (lf 1794255) (lf 141303419363505) (lf 123157516910646))) (node (node (lf 1105927) (lf 3288719375) (lf 999917328870719638) (lf 3293461)) (node (lf 12013756563) (lf 34638307581975) (lf 53332690051153) (lf 3260747)) (node (lf 10268893321) (lf 4228309039) (lf 136904835915945) (lf 1179664)) (node (lf 125906229436549) (lf 5436465223) (lf 991335) (lf 125358687682646))) (node (node (lf 2751537159) (lf 1450033) (lf 14832853203) (lf 3211559)) (node (lf 83418980840616371454885892) (lf 136901614297269) (lf 59930162274341) (lf 3473761)) (node (lf 1286173) (lf 5704818693) (lf 13429788191944442740780) (lf 98966515908636)) (node (lf 127005875314855) (lf 8781650092566125265038) (lf 68726792364093) (lf 1867876))) (node (node (lf 756688309946753156) (lf 132503030833321) (lf 53332555702301) (lf 3178801)) (node (lf 1237015) (lf 16845889723) (lf 128108608643271) (lf 3441009)) (node (lf 7010483411371519295630) (lf 127008023109831) (lf 1648378493358686254) (lf 98967321215016)) (node (lf 6789194545579406164104) (lf 123709085556881) (lf 1153060609606910140) (lf 6789194545579406164104)))) (node (node (node (lf 4630814725) (lf 11879686309) (lf 14832803989) (lf 3326211)) (node (lf 7674638247921714299016) (lf 101716973740197) (lf 53332690034775) (lf 3293509)) (node (lf 118209782210711) (lf 103915996946589) (lf 8121032805) (lf 3383707)) (node (lf 55528894275589) (lf 7315529805) (lf 9445818464107210014896) (lf 136351656640566))) (node (node (lf 4764917767) (lf 7449600047) (lf 16711950551) (lf 3375385)) (node (lf 15944596496403) (lf 105015777091735) (lf 193520556802128) (lf 3391829)) (node (lf 6789122479188201341064) (lf 105015911309471) (lf 136905372803241) (lf 98966247473176)) (node (lf 1026919682362613892) (lf 6375989319) (lf 843831) (lf 138552827412566))) (node (node (lf 1677860873) (lf 3288703017) (lf 14698569883) (lf 3326247)) (node (lf 117108525670547) (lf 101716973658265) (lf 13134568226422339960868) (lf 3391845)) (node (lf 121508719730829) (lf 117111747289221) (lf 139104396091597) (lf 125354795368476)) (node (lf 819750800968704134) (lf 62128917192783) (lf 1711436585126035516) (lf 1884262))) (node (node (lf 95118293082253) (lf 1080961229026328744) (lf 105181121517887267174711324) (lf 3522869)) (node (lf 17044108140551) (lf 1548349) (lf 131407143297191) (lf 3539313)) (node (lf 8191210140627843072142) (lf 7047094343) (lf 131957436039342) (lf 125355600674856)) (node (lf 8560118009301034123400) (lf 14698586323) (lf 141304224751857) (lf 8560118009301034123400))))) (node (node (node (node (lf 141838207991812) (lf 1433773) (lf 981902380739747986) (lf 141304157634784)) (node (lf 87420906365063) (lf 12550856883) (lf 139103053766813) (lf 3211583)) (node (lf 47832447000599) (lf 4094074925) (lf 1071983720075411622) (lf 3473785)) (node (lf 88521357598865) (lf 1477224662940811272) (lf 13577312605488510992432) (lf 100067638165556))) (node (node (lf 10000375941) (lf 15906218149) (lf 1540282755446259734) (lf 3514795)) (node (lf 1543675923) (lf 103915996881045) (lf 12913148743045081579550) (lf 3424585)) (node (lf 1261021641035644936) (lf 1135011022429913260) (lf 7584161833) (lf 116557896908816)) (node (lf 95119098552453) (lf 15906513101) (lf 2056419) (lf 125358553464916))) (node (node (lf 11208417415) (lf 12819226791) (lf 16711950489) (lf 3522841)) (node (lf 29139004497941) (lf 855785096552530086) (lf 15101304993) (lf 3359063)) (node (lf 120407194837147) (lf 21475344444) (lf 62129722662957) (lf 125354526933016)) (node (lf 30239321546759) (lf 16040730831) (lf 17249018041) (lf 136354475212896))) (node (node (lf 92919001325703) (lf 62125695639569) (lf 68725987057755) (lf 3522857)) (node (lf 117110136316053) (lf 1116994424628641944) (lf 1062977070778040516) (lf 3178861)) (node (lf 8117414155484147122316) (lf 125358017388676) (lf 139104127393965) (lf 1277980)) (node (lf 10920688686960707141640) (lf 6510223377) (lf 139105067180253) (lf 2031736)))) (node (node (node (lf 9798992004) (lf 1417261) (lf 186923151433748) (lf 3187075)) (node (lf 97316511015053) (lf 1482805) (lf 139103053717709) (lf 3408193)) (node (lf 100615582834823) (lf 8389107757) (lf 7584161895) (lf 3219847)) (node (lf 1008894837821505688) (lf 181425459019852) (lf 13577312604388730732592) (lf 136351522422836))) (node (node (lf 13221666949) (lf 1433647) (lf 14967038103) (lf 3522833)) (node (lf 10403111059) (lf 846776247694688404) (lf 1008928926708973774) (lf 3162443)) (node (lf 153933305790472) (lf 1564735) (lf 128108608659625) (lf 131951059927056)) (node (lf 125905424130181) (lf 15906611405) (lf 1859763) (lf 138552693194836))) (node (node (lf 1122313) (lf 16040583343) (lf 1794139) (lf 3227941)) (node (lf 46732801155093) (lf 855784546461073558) (lf 15504023779) (lf 3375457)) (node (lf 981871590655615122) (lf 5704884293) (lf 68726792429613) (lf 138548666662936)) (node (lf 100617059377319) (lf 13893165199) (lf 16846119099) (lf 131956697071716))) (node (node (lf 684626317392527492) (lf 132503030849705) (lf 68725987057749) (lf 3260715)) (node (lf 117110136283269) (lf 12685107355) (lf 1062977070777794724) (lf 3211631)) (node (lf 10551960982613777367054) (lf 6912925767) (lf 1957999) (lf 131951999451166)) (node (lf 10920940892388331913224) (lf 123709085573265) (lf 141304224653501) (lf 10920940892388331913224)))) (node (node (node (lf 2483134469) (lf 4094009381) (lf 14295916741) (lf 3260675)) (node (lf 97317584773257) (lf 169328347742228) (lf 9298167940976811278492) (lf 3522881)) (node (lf 118209782145171) (lf 103916399665309) (lf 66528037642341) (lf 3441021)) (node (lf 55528894308389) (lf 14631420108) (lf 141303419347153) (lf 125356540198966))) (node (node (lf 2617319431) (lf 4228243495) (lf 15101255893) (lf 3162391)) (node (lf 14161240211) (lf 1396149973036613654) (lf 1585320401457348688) (lf 3293515)) (node (lf 12416393367) (lf 4228309023) (lf 136905372803301) (lf 85772107743256)) (node (lf 810742502202318980) (lf 6376005711) (lf 991319) (lf 126458199326806))) (node (node (lf 22541666164741) (lf 3288719401) (lf 16846135515) (lf 3227943)) (node (lf 86321931657363) (lf 101717107875993) (lf 1603340847951945796) (lf 3490145)) (node (lf 10478164998020038606868) (lf 6778560517) (lf 139104396091621) (lf 116558702215196)) (node (lf 127004935774343) (lf 1712209) (lf 208915598770268) (lf 131956831289446))) (node (node (lf 9887797121270329483268) (lf 132503030833297) (lf 68725987057693) (lf 3391797)) (node (lf 17044108140563) (lf 12550824091) (lf 131407277777095) (lf 3457393)) (node (lf 8191075032088930599054) (lf 127007486173319) (lf 132507192058063) (lf 116559507521576)) (node (lf 8560118009301034123428) (lf 132505178579089) (lf 1153060609606779068) (lf 8560118009301034123428)))) (node (node (node (lf 9463472261) (lf 12685025453) (lf 14295802005) (lf 3350935)) (node (lf 7674638256168252850316) (lf 103915996995749) (lf 53332690034719) (lf 3342661)) (node (lf 118209782145159) (lf 139100905971885) (lf 66527500738601) (lf 83572547584016)) (node (lf 10773132750418941878276) (lf 5436448781) (lf 8892402629997261095088) (lf 138550679928886))) (node (node (lf 4765048839) (lf 11879702695) (lf 15101255833) (lf 3408153)) (node (lf 29138736029715) (lf 101717107859607) (lf 15101321437) (lf 3424597)) (node (lf 17044376608787) (lf 105015642808479) (lf 1117024664621465768) (lf 100065759117336)) (node (lf 1026919682631049348) (lf 7449731143) (lf 712759) (lf 1753174))) (node (node (lf 2751602697) (lf 62125695672361) (lf 16846119067) (lf 3408169)) (node (lf 117110136283283) (lf 136901614280873) (lf 125909316706469) (lf 3424613)) (node (lf 6936696433977169445004) (lf 125907840311429) (lf 139104396091565) (lf 126454307012636)) (node (lf 1035923583082487942) (lf 6510223437) (lf 1711436585126035516) (lf 136355548954736))) (node (node (lf 112710479126669) (lf 1080961229026328720) (lf 139103322218715) (lf 3359031)) (node (lf 30238650343447) (lf 4094124085) (lf 1071984270166999238) (lf 3252619)) (node (lf 8191210140077751713934) (lf 5436383241) (lf 131407076245678) (lf 131952670539816)) (node (lf 8560118009301034107016) (lf 14295916691) (lf 141304224751841) (lf 8560118009301034107016))))) (node (node (node (node (lf 1106053) (lf 1532077) (lf 1744981) (lf 141304157569248)) (node (lf 96217938927759) (lf 12282388627) (lf 139103322218701) (lf 3277119)) (node (lf 84023517546408279781031942) (lf 4094074909) (lf 1908841) (lf 3506553)) (node (lf 123705863954577) (lf 1477237857080344584) (lf 111225344864161882050265136) (lf 117659824472116))) (node (node (lf 11074117765) (lf 15906349229) (lf 14430134471) (lf 3547567)) (node (lf 10134659219) (lf 846777897163571364) (lf 123710025162959) (lf 3457353)) (node (lf 1261021641035644936) (lf 1135011022429913244) (lf 8121032745) (lf 117657408552976)) (node (lf 125905692598437) (lf 14832738501) (lf 2056403) (lf 126458065109076))) (node (node (lf 13355901063) (lf 11745419407) (lf 123159665344664) (lf 3522845)) (node (lf 46731190542357) (lf 855785096552530070) (lf 15101206689) (lf 3277149)) (node (lf 102814874558611) (lf 21475344432) (lf 68727060930637) (lf 126454038577176)) (node (lf 56628540153895) (lf 14027448463) (lf 140754200363192) (lf 138553498501216))) (node (node (lf 84122371432581) (lf 7583703057) (lf 53332555816989) (lf 3162411)) (node (lf 99516339626117) (lf 1116994424494424216) (lf 1062977070778040484) (lf 3244397)) (node (lf 8117414157133615890572) (lf 1630279) (lf 1080994217999302828) (lf 98966650126366)) (node (lf 10920940892388331929636) (lf 7583965201) (lf 139105067180221) (lf 2064508)))) (node (node (node (lf 1089541) (lf 3288703013) (lf 186922681532436) (lf 3195139)) (node (lf 88520417992841) (lf 33538661720085) (lf 121510330736797) (lf 3440961)) (node (lf 118209782161559) (lf 8389107741) (lf 62129454243881) (lf 3375485)) (node (lf 1351717) (lf 1695949) (lf 141303419363565) (lf 1474612))) (node (node (lf 13221798021) (lf 3288719399) (lf 14430036119) (lf 3178773)) (node (lf 12013723795) (lf 846777897163456660) (lf 1008928926708908190) (lf 3195211)) (node (lf 153933305774088) (lf 4228341815) (lf 136905372803303) (lf 136349106503696)) (node (lf 99517413499013) (lf 15906480269) (lf 1728691) (lf 1736788))) (node (node (lf 22541666164743) (lf 16040452239) (lf 6376104027) (lf 3309861)) (node (lf 46732801187861) (lf 101717107974313) (lf 15436906723) (lf 3408225)) (node (lf 981886983952629915) (lf 6778626117) (lf 13429734148748914294828) (lf 1245208)) (node (lf 127005338443943) (lf 16040845519) (lf 138555311210682) (lf 136354743648356))) (node (node (lf 756688309476966532) (lf 132503030849681) (lf 53332555767837) (lf 3309867)) (node (lf 7822122132367603810436) (lf 16845873339) (lf 1892455) (lf 3285391)) (node (lf 105014166282391) (lf 5839052807) (lf 62129856897103) (lf 138549069316126)) (node (lf 101716168335525) (lf 132505178595473) (lf 141304224522429) (lf 101716168335525)))) (node (node (node (lf 2483200005) (lf 7315365933) (lf 14295916693) (lf 3293443)) (node (lf 6493974569610265067656) (lf 1387141674136010772) (lf 9298154428528259072156) (lf 3547567)) (node (lf 100615985488007) (lf 139100906021045) (lf 7584161893) (lf 3506557)) (node (lf 55528088969221) (lf 5436448837) (lf 141303419347121) (lf 126456051843126))) (node (node (lf 4764803079) (lf 7449468967) (lf 16711868629) (lf 3277079)) (node (lf 7748434236364146507923) (lf 101717107957927) (lf 193520556818524) (lf 3342667)) (node (lf 10805780629) (lf 4228243487) (lf 132506789388457) (lf 86871619387416)) (node (lf 1026919682631073957) (lf 7449747535) (lf 991287) (lf 131955757547606))) (node (node (lf 1677795333) (lf 62125695688745) (lf 16846151899) (lf 3260711)) (node (lf 99516071190675) (lf 136901614297257) (lf 1603340847951945764) (lf 3514795)) (node (lf 10478164998020038557708) (lf 11953940565911115702276) (lf 132507057823949) (lf 117658213859356)) (node (lf 127005875364007) (lf 6510223439) (lf 208915598770236) (lf 136354877866086))) (node (node (lf 86321394720901) (lf 132503030800529) (lf 68725718556749) (lf 3424565)) (node (lf 30238247673875) (lf 16845856923) (lf 128108608413863) (lf 3482023)) (node (lf 8191210140627843104918) (lf 127008023044231) (lf 132507192058031) (lf 117659019165736)) (node (lf 8560081976655523119240) (lf 1080987069898670284) (lf 1139548160517701820) (lf 8560081976655523119240)))) (node (node (node (lf 10000343173) (lf 15906250925) (lf 990909030104334484) (lf 3416479)) (node (lf 7674638256168252850312) (lf 99517816152213) (lf 53332690001999) (lf 3211591)) (node (lf 7895918115861830975622) (lf 139100905971869) (lf 7047258153) (lf 85771570872336)) (node (lf 10773348923201055662084) (lf 7315628109) (lf 9445818464107209818288) (lf 1490998))) (node (node (lf 10134560903) (lf 12819243183) (lf 16711868569) (lf 3424537)) (node (lf 46730922074131) (lf 105015642841255) (lf 17248821471) (lf 3473749)) (node (lf 50029859676187) (lf 105015844192430) (lf 1941613) (lf 116558433779736)) (node (lf 1368103) (lf 7449862223) (lf 2039929) (lf 125359358771296))) (node (node (lf 2751668233) (lf 7583703085) (lf 9224371956933029675162) (lf 3424553)) (node (lf 86321931657349) (lf 136901614280857) (lf 130307766132901) (lf 3457381)) (node (lf 8117288054694580748428) (lf 125908377182341) (lf 139104127590605) (lf 131951865233436)) (node (lf 1384489) (lf 7583965261) (lf 141304224768237) (lf 138554572243056))) (node (node (lf 95118293049477) (lf 12282405043) (lf 123709890977949) (lf 3178813)) (node (lf 47830836387863) (lf 4094124061) (lf 1071984270166999206) (lf 3408249)) (node (lf 88521357631641) (lf 7046995977) (lf 1974385) (lf 136350717116456)) (node (lf 385069) (lf 14698602707) (lf 141304224686305) (lf 385069))))) (node (node (node (node (lf 1204357) (lf 1532079) (lf 51132995510293) (lf 141303889133792)) (node (lf 113810124972175) (lf 12550824083) (lf 123709890863261) (lf 3350935)) (node (lf 100615582834835) (lf 8389107765) (lf 62129454243941) (lf 3539321)) (node (lf 88521223381137) (lf 1477237857751449608) (lf 13577312605488510795824) (lf 125356405981236))) (node (node (lf 13221601413) (lf 15906218125) (lf 14430134423) (lf 3383707)) (node (lf 10403094675) (lf 846777897163571348) (lf 122610245099679) (lf 3490121)) (node (lf 153933305790484) (lf 1135011022429847708) (lf 132506789404901) (lf 123154966773776)) (node (lf 99517145063557) (lf 15906480325) (lf 2056371) (lf 131955623329876))) (node (node (lf 13356032135) (lf 16040452263) (lf 136353804877976) (lf 3359007)) (node (lf 29138736029701) (lf 828762948696850582) (lf 17248821409) (lf 3211615)) (node (lf 120407060603027) (lf 21475328048) (lf 68727060930605) (lf 131951596797976)) (node (lf 56627600613383) (lf 14966972615) (lf 16980599003) (lf 1835104))) (node (node (lf 92918464454789) (lf 91882494582086001678942224) (lf 68725718605909) (lf 3195179)) (node (lf 117108525670533) (lf 4228358203) (lf 1044961022799544484) (lf 3342701)) (node (lf 52228882915351) (lf 5839118407) (lf 1135039063399170220) (lf 116558836432926)) (node (lf 10920940888539839889416) (lf 62128917192721) (lf 139105067049149) (lf 10920940888539839889416)))) (node (node (node (lf 1409359877) (lf 4094042157) (lf 1531274456545656852) (lf 3227907)) (node (lf 97316510998665) (lf 169328817643556) (lf 139103053717661) (lf 3473729)) (node (lf 100615985488019) (lf 68723570810909) (lf 8121032807) (lf 3391869)) (node (lf 55528357437477) (lf 1794253) (lf 132507192107217) (lf 116560447045686))) (node (node (lf 7231862348606289805445) (lf 4228259887) (lf 118211661586583) (lf 3277077)) (node (lf 14161207443) (lf 1499191) (lf 1843297) (lf 3244363)) (node (lf 10805780631) (lf 4228341791) (lf 132506789404841) (lf 138548129792016)) (node (lf 125906229502117) (lf 1695823) (lf 137454121795762) (lf 123159664394326))) (node (node (lf 1677795335) (lf 8781505959783715618958) (lf 6376087579) (lf 3326245)) (node (lf 46732801122309) (lf 101717107974297) (lf 1876069) (lf 3440993)) (node (lf 981886983952621714) (lf 6778691653) (lf 13429788193594314162220) (lf 92369446043676)) (node (lf 100616656707719) (lf 16040714383) (lf 2072701) (lf 138553766936676))) (node (node (lf 756688309946753158) (lf 97318390276241) (lf 68725987057741) (lf 3326251)) (node (lf 7822230218758660702340) (lf 12819325083) (lf 61029808136231) (lf 3408241)) (node (lf 105014032031895) (lf 12027736550504854511622) (lf 62129856897071) (lf 1294366)) (node (lf 101716705222823) (lf 132506252353741) (lf 1153060609606910172) (lf 101716705222823)))) (node (node (node (lf 4630683653) (lf 7315234829) (lf 14832804037) (lf 3318163)) (node (lf 7674566190327676371080) (lf 103916265447603) (lf 1826911) (lf 3178821)) (node (lf 118208171532423) (lf 139100906021021) (lf 62129454227497) (lf 3539325)) (node (lf 55528894341157) (lf 6241787981) (lf 9445818464107210014928) (lf 131953610063926))) (node (node (lf 2617434119) (lf 4228243471) (lf 14430150809) (lf 3293463)) (node (lf 1220629) (lf 105015777091751) (lf 193520556818512) (lf 3244369)) (node (lf 10805780617) (lf 11732412989545260630046) (lf 136904835899561) (lf 92369177608216)) (node (lf 1026915284316102788) (lf 5436465167) (lf 843863) (lf 136353804124246))) (node (node (lf 22541666230281) (lf 7583703087) (lf 14967070875) (lf 3309863)) (node (lf 99516339626131) (lf 136901614297241) (lf 1603338648727093284) (lf 3539297)) (node (lf 103914386186381) (lf 125908377247941) (lf 132507057823917) (lf 123155772080156)) (node (lf 127005875298439) (lf 7583965263) (lf 208915598639164) (lf 138553901154406))) (node (node (lf 95117487743109) (lf 797232803100295312) (lf 68725718556701) (lf 3506485)) (node (lf 47830433718291) (lf 9224227824150620029082) (lf 127008828350631) (lf 3506545)) (node (lf 8191210140627843104910) (lf 117661570228358) (lf 131407143362735) (lf 123156577386536)) (node (lf 8560118005452542083208) (lf 14430150867) (lf 1153060608667254972) (lf 8560118005452542083208)))) (node (node (node (lf 11074084997) (lf 12684992677) (lf 1761367) (lf 3449251)) (node (lf 7674638256168252833928) (lf 103916265447589) (lf 53332690001951) (lf 3227975)) (node (lf 1253401) (lf 139100905906333) (lf 8121098345) (lf 86871082516496)) (node (lf 10773348927599370608644) (lf 7315496973) (lf 9445818464106941382832) (lf 117661971955796))) (node (node (lf 11208302727) (lf 11879702671) (lf 16711950549) (lf 3473689)) (node (lf 46732801122323) (lf 100617327796375) (lf 15101305041) (lf 3490133)) (node (lf 87421711769747) (lf 105015844126878) (lf 68727060930661) (lf 117657945423896)) (node (lf 30239724216359) (lf 14027448519) (lf 25233924200) (lf 126458870415456))) (node (node (lf 84122371432583) (lf 3288670225) (lf 1810525) (lf 3457321)) (node (lf 99516339658901) (lf 136901614182553) (lf 128108474179749) (lf 3506533)) (node (lf 8117414157133615939732) (lf 125358554316997) (lf 139104127590573) (lf 136349911810076)) (node (lf 26940786647049) (lf 62128917192781) (lf 141304224768221) (lf 1966192))) (node (node (lf 918828891648401540) (lf 12550840499) (lf 139103053766869) (lf 3277117)) (node (lf 30238247673863) (lf 8389107771) (lf 1044962122311188646) (lf 3424633)) (node (lf 88521357631633) (lf 7047094281) (lf 62129722695729) (lf 138549740404776)) (node (lf 483373) (lf 14430134419) (lf 141303956250849) (lf 483373))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9e31e87010d9d 0xab23f4c27d0589 0x174a3f5c0e5034e 0x1b6c3f6c61f0e26) (w 0x14fc1a7851509b2 0x1b6638886d88fdf 0x1b0c21147f18dde 0x1fce09586390c4e)) (q (w 0x127c21147f5893e 0x1fe606582908fef 0x19ea3fdc7190d85 0x1c3a33dc6390e32) (w 0x1ffe36687fd8e22 0x20061d483a502c5 0x200e02680530005 0x49a402c5ab09f9))) (q (q (w 0xbac0a748078206 0x2a404c15d02ca 0x203606a880b81c2 0x203e18280c30521) (w 0x19523fbc0fd0fed 0x1c4434546558dda 0x204e38586ac9023 0x19d240ac7190d95)) (q (w 0x1c4435c48178e02 0x1b0a40dc6cd1033 0x74427f4815902a 0x1b4e36a86d2903b) (w 0x208625b881f8d22 0xa4a411c8110ce5 0x1aea412c61d0ce6 0x1c4436648278e02)))) (q (q (q (w 0x20ae2e482f69053 0x5ca416c1a10411 0x14f42fa482f82fa 0x154c2fb483188be) (w 0x185e30b86369067 0xe2c33686c90d65 0xa0415346378402 0x20de06d800a906b)) (q (w 0x19be100861b0cdd 0x17ca41cc2850589 0x864104483b863a 0x20fe3888672907b) (w 0x210624885590bed 0x1afc421c6d50ced 0x211e2068293108b 0x212636e86f50d79))) (q (q (w 0x12e2425c4d7081a 0x744280481b9036 0x213e18e82a6909b 0x214630e86b90819) (w 0x103a429c823068d 0x1b5435f48559036 0x216616d85c490af 0x1bfa42dc53d0bed)) (q (w 0xb1a37fc68d0e02 0x117c2f9485d8b5a 0x2186241839290bf 0x1172336c66d0401) (w 0x213a431c401028e 0x41c005484f84fa 0x219e3ce88658216 0xa4440bc8170e25))))) (q (q (q (q (w 0x11cc18788698bae 0x1c04389486b8186 0x21be075883690db 0x15a4438c59b0c09) (w 0x21d6411829090e7 0x21de39c82d10e75 0x21dc16b82dd0f05 0x374069800a90ef)) (q (w 0x2046408870e81a7 0x19cc43cc7110cb5 0x205e40b828e90f7 0x21f632e87010d19) (w 0x12aa43fc3a70acd 0x5e40b883c708ae 0x12ae2e585ae88af 0x1b3c440c7010d45))) (q (q (w 0x221625b83871107 0x183a443c05b0e35 0x222600186690df6 0x138c27382230acd) (w 0x223618d82089117 0x1072447c7010cb9 0xc54446489188be 0x1752449c2a7111b)) (q (w 0x1b4c25b48958a7a 0x226617885cc912f 0x226e14285af058a 0x227630e870f0bad) (w 0x12e444fc7ff0bad 0x228e41682a89143 0xa3a452c35d1115 0x1c3c2ea48a7860e)))) (q (q (q (w 0x9f415448a98c3a 0x1ae438886a09157 0x120c22e48ad8702 0x9fc104445d8286) (w 0x22be2ae84e48907 0x22c614385c90b5d 0x22ce18b831f0411 0x8a2430c49110c1)) (q (w 0x64c26b48b58052 0x5cc177833c916f 0x186c30c417382f2 0xcf614080b485df) (w 0xe2c31487090d55 0x8742ca887e8c33 0x6a427281fb09ce 0x12bc302461b85b6))) (q (q (w 0x187435c84088c53 0x82245cc6a110ff 0xaa41538339043e 0x16ba45dc27d0fd2) (w 0xff42e588bd8506 0x20d606b8834917f 0x792460c7eb0016 0x822461c5170326)) (q (w 0x39442748c58506 0x23262e385ae918f 0x232e23680cd0815 0xe4c466c5630411) (w 0x17dc2f985c70b92 0x19ca467c8611166 0x1ffc25c48299052 0x1022469c5d311a3)))))) (q (q (q (q (q (w 0x2356389861f0d76 0x1fe246bc5bb0f09 0x188c33b88d9860e 0x11ac20588db8d7e) (w 0xc1c14848dd8196 0x1afc311867711bf 0x238e06588e18816 0xd0a414c8290521)) (q (w 0x239e14888e59046 0x1e0a474c3e10971 0x227c25a47838b76 0x167c10e8596913f) (w 0x23b640885d491d7 0x7a2477c307068e 0x188c33088f184c2 0x148c1f083870d4e))) (q (q (w 0x1ed447ac05d11e7 0x1fd247bc59f0eea 0x1ff431d47f581fa 0xc3447cc12d0bb6) (w 0x1d8c3c680c308e6 0x14f40ec814105a2 0x23ac2cb823b0412 0x1b5435348fb8b3e)) (q (w 0x5ea47fc66111fb 0x8ec0ec82bb056e 0x23cc3ef859f11f6 0xf1c02e87f50ede) (w 0x1e041bb83cb077e 0x13e402381bd06ca 0x1e7247dc7bb09ea 0x240e0e889018b76)))) (q (q (q (w 0x190a47dc7bb11f6 0x10d43d646438c4a 0x23ee3a688fb120b 0x1712483c0f10255) (w 0x102247dc4f511f6 0x3143a84909869e 0x103c41387128ea3 0x23743c648278ba6)) (q (w 0x243627a88591217 0x175c38a88570815 0x238623588e0921f 0x1844488c60f0005) (w 0x245618388689227 0x245e30e863b0259 0x23ec48cc8dd0e99 0x21e643c86b89237))) (q (q (w 0x2c2e6845b0169 0xa6415081b10b5e 0x173c0ec82e1040e 0xe8c2b4491d8b8a) (w 0x1f2a48fc5990b3e 0x4b2490c77911ea 0x14741c2492380ba 0x80c11d891e924b)) (q (w 0x1e1c16881d91242 0x14fc4694787837a 0x8ec48f877b07c2 0x1dc416881d90406) (w 0x22e41c248d38b9e 0x234c45cc05d0a3a 0x11ac2e78787069e 0x234e10285cc8f0f))))) (q (q (q (q (w 0xd842d781b3071e 0x247401682b505a2 0x174c29e84e509c6 0x11ac202870f0b9e) (w 0x1f7c1e9859e923b 0x76411d88f30972 0x1740de878d05a2 0x249e0a08174923f)) (q (w 0x1874366846b123d 0x1114212842d123a 0xd943c384af080a 0x23ec3a6890d1236) (w 0x11c27a84f909ee 0x1d3447d890d0f02 0x1eea3c3c4f50b8a 0x246e3ce890d8b76))) (q (q (w 0x247601683a106c1 0x249248fc3fd0955 0x14f42cd492580ba 0x1c4c25c85d307a6) (w 0x1aec30e861f0d9a 0x1d3a494c46b0d72 0x2314162492b80ba 0xe3c44d492d83aa)) (q (w 0x1394016800b06c2 0x9f4152489b89c6 0xa0c17885ae925f 0x24c60ea8209125a) (w 0xe0a331c6250cc5 0x2a1c1c4b91106 0xa9c3f589338502 0x24de0e68208926b)))) (q (q (q (w 0x226e21684251135 0x24e61f08523070d 0x32c149493b80ba 0x18963128678927b) (w 0x24ba444c8890401 0xe9c1b0493f835e 0x139427380211283 0x226a4a1c1a90c36)) (q (w 0x173410381d905a2 0xffc140838f0b5e 0x1394016800b06c2 0x22aa44dc04709c6) (w 0x220c25c494585a2 0x13940d4889a928f 0x2dc07880b49137 0xe4c22d812d0256))) (q (q (w 0x17449c87df0aaa 0x187431d86a10f02 0xa042d785d30e1e 0xd940d8800b07fe) (w 0xe0a4a4c53d008e 0x26402e873107c6 0x8ec2b385930f02 0x25140ec8203048a)) (q (w 0xd84010802b004e 0x25242738349074e 0x11c1b2889b1286 0x1ae420542458b9e) (w 0x164e36683838c3a 0x914485489b8972 0x10143a684f709ea 0x9163c3846b06e2))))))) (q (q (q (q (q (q (w 0xf841a788ad081d 0x22b63ef87d10a2a 0x802485c3e10701 0xf8444d46698cd2) (w 0x135a4a4c46b1137 0x174c2eb82150336 0xc304860b0c92 0x1dec0e8879701ea)) (q (w 0x15402e804f06fe 0x1c4c36e812d024e 0x187430f86210c76 0x215435c86bb0d7a) (w 0x25243e5834f081e 0x1fb435d419b88d6 0x1e0413a892886ff 0x1cc431d812d00ba))) (q (q (w 0x215435c83e30c3a 0x66c3e8834f081e 0x66e23584f909ea 0x1f2a35dc05d0709) (w 0x24e41c287ed8a3a 0x1abc1c5492980ba 0x9140cd874c9293 0xc4c104419b9232)) (q (w 0xb6c49a894b8632 0xa9c0d38932926b 0x252c3b14933855a 0x169c17688a2929b) (w 0xb6c4a689329147 0x22e24a6c047039a 0x22e63e88781069e 0x253e1f0805d0ef5)))) (q (q (q (w 0x1b44379c6f50de5 0x254e25c858b12a3 0x255630e870f0ba5 0x255e25c88830701) (w 0x25661f0834f0a2a 0x11ac1b2894d1171 0x66c3c680c5016e 0x66e3a682451232)) (q (w 0x9161a785150701 0x22e63f285f90fbd 0x256e3e8894d92b2 0x8240ec85c91179) (w 0x167c475823b03de 0xe0428e878083df 0x187c3c686a310b2 0x12e442a86cf0196))) (q (q (w 0xf4c0f748eb869e 0x10944ac88eb0fbe 0x256c3f287d10b8a 0xaaa475c04706ca) (w 0x1e3418e883b0b4e 0x79c05b80cb031a 0x188c31f8661025a 0xe1435286a70c42)) (q (w 0x7343c0805d0a3a 0x1f443b1834f119e 0x117c0de83650fca 0x2144350462188da) (w 0x18861b886208c47 0x1032311c0cb0c45 0xb6c499495d869e 0x257e05b80cb0f1a))))) (q (q (q (q (w 0x1e040e688b3081a 0x1ae447a87e50ec6 0xf8412286a10c3a 0x11c0de8365069e) (w 0x11b431087d11172 0x13dc27c84f511d6 0x8241ff88b08c43 0x22c60d581a50016)) (q (w 0x58c3b1846d10a9 0xac01385af05e6 0x8241c9836107fa 0x157c2ae834912be) (w 0x139c2f585e90bba 0x1e040e688b109ca 0xd9445c83e111ea 0x13dc27a8047037a))) (q (q (w 0x101431087e506e2 0x1f7c1f088549163 0x32c2a9834908da 0x1e3427284e70ec6) (w 0x73442c81ed119e 0x23d43ef41ed8b8a 0x6f41b284e50aa6 0x19cc388863a919f)) (q (w 0x154c48e84e291d7 0x233c47a87df03de 0x171421281ed0f02 0xd9431087e51162) (w 0x13e427a8047037a 0x7b61b8840509ee 0x230a310c6d90d41 0x209431d48b184c2)))) (q (q (q (w 0x1b6432d48c3825a 0x247601482a6919f 0xa9a4afc01f00d9 0x11b44ac4961843e) (w 0x1a9637a86a492c7 0x32c3a849658c7e 0x2c605882888ea3 0x5924b2c9650259)) (q (w 0xb44497496780ea 0x25ae346834492d3 0x25b602e80590e41 0x259602e89651271) (w 0x183e308860f1005 0x1392308c2d10fd1 0x209432d48038abe 0x66c0f648258326))) (q (q (w 0x206431d419b8e9a 0xa4b7c40d03db 0x2302304c60b0c12 0x64c461460b85b6) (w 0x4b41c1863a9183 0x230e2dd879a8707 0x18fc4b8c6f50cbd 0x102c0f6812692e7)) (q (w 0x24d649a81d892eb 0x1e024bbc0ff0255 0x25e60e888f591ea 0x1a344bdc7010c79) (w 0x25fe1a2812712fb 0x26063dd87f70edd 0x12bc202819b0889 0xefc1b888f68337)))))) (q (q (q (q (q (w 0x24141bb48f786ca 0x13e402381bd11ee 0x23de3a684f50336 0x23d60de836511e9) (w 0xddc1df859f0fbe 0x8ec0e688f7083e 0x13d43a684f9008e 0xbac112832091ef)) (q (w 0x10442f985ef1166 0x23d43a644118b5e 0x1743fa876e9307 0x7bc2d2841102f6) (w 0xadc15a82bb0fbe 0xefc1e3878103b2 0xd9422283770796 0x13dc023841f095e))) (q (q (w 0x23dc0ec82d10e9a 0x13e427a85c5008e 0xefc1bb417b9306 0x16ec3cb41ef8b3e) (w 0x5ee481817a8823 0x1eea47bc19b0f59 0x5ec47b8983886a 0x8242ee88bc82f7)) (q (w 0x261e0bf8164930b 0x19ce30e86730521 0x1e744c4c5bb1305 0x22e44bc898b91ee) (w 0x25e63a681bd06ca 0x24ca0bdc17b0b9e 0x26360e682db111a 0x224e0ec827d1125)))) (q (q (q (w 0xa0420e80210015 0x86c15481fb0b5a 0x263e43789330342 0x16bc0d383fb0015) (w 0x263c241886f0552 0xe341c889350926 0x24cc451843506ee 0x13d40e881cd05b6)) (q (w 0x120e023886f09ee 0x228e0bd84af0f02 0xddc1c8817b0b99 0xd742734935808e) (w 0x23d647a87dc931f 0x15a42cd860511f6 0x16bc1fd800b131e 0x13d414b829f126a))) (q (q (w 0x66c3a684f709f2 0x80c257817b0906 0xefc1c6823b040e 0x21ca14bc04706ee) (w 0xaa4140800b131e 0xefc1c6886f095e 0x21ca49ac5c506ee 0xfec4c8c00b0362)) (q (w 0xddc1df838d0b5e 0xa5c49a829b0b8a 0x5ec25782030476 0x11c27a84f909ee) (w 0xe44103817b0b9a 0xa5e21a804706ee 0x170c47d81ef11e9 0x5ec0cd84f909ea))))) (q (q (q (q (w 0x26420f7c74d008e 0x171415382ad0502 0x13e427a81ef11eb 0x12bc0bd848310de) (w 0xe3414b823b0406 0x11c21a8377077e 0xa5e4be812a83df 0x166c128805d068e)) (q (w 0x3c400581b10ad2 0x16bc308860507f6 0xefc10482ed05d2 0x10d417c8377071a) (w 0x25142e282a7043e 0x7bc0ec82d104fa 0x12bc43784831146 0x13dc27c84f5008e))) (q (q (w 0xc9a0f7c17b0e9a 0x1eb2241c22505da 0x22820cdc19b03de 0x252c30541ef87c2) (w 0xc1c2ea460b839a 0x228e063812c9143 0x23ee0c9851d03cd 0xdda49ac43511ed)) (q (w 0x210c1484991808e 0x49c4c9c6411087 0x12da4cbc0f1132b 0x26a40ac423102a) (w 0x234c498427384e6 0x170c4cb88d38b4a 0x26441c8830709ee 0x5ec4c58979126a)))) (q (q (q (w 0x14543bd49978e9a 0x248649489210702 0x1a341a3825110e1 0x18f6257863d0c3e) (w 0x24ac0b1809102bd 0x81417a82ed04ee 0x4ac314859b0b9a 0x175422f853d0c7a)) (q (w 0x15a2048c0f10bae 0x15a62cd85cd040a 0xd742b4894f1241 0x63414746298692) (w 0x12e44a7856909ce 0x2c314841d08be 0xd1c1288981021e 0x1a8436686750256))) (q (q (w 0x187c361863b0d16 0x1c3c38986270c3a 0xd9407880910e1a 0x234a048c5a5060e) (w 0x265c05b80910b86 0x26441c68391077e 0x13e427a8047037a 0x74447b817b09ee)) (q (w 0x25e43a6898b03aa 0x22542cd4091926a 0x1a24386834704a2 0x5fc3984569860e) (w 0xd1c195825f02f2 0x2254271461d8686 0x1c3c32e88fb0fa2 0x1a2c34687110e02)))))))) (q (q (q (q (q (q (q (w 0x2a30fc05d060e 0x43c04d809d0036 0x1cc4128861d02fe 0x23e230ec34704be) (w 0x18743b180c308e6 0xd1c128859b0a7a 0x1e044c0805d0c3e 0x1c643618307037a)) (q (w 0x17447d45698ad2 0xd942b486048c3b 0x13e427b84f5008e 0xefc1e3817b095e) (w 0x262c3a683710796 0x784147456992f2 0x19e43c0805d070a 0x14f42ed87170d2a))) (q (q (w 0xd1c12886050b36 0x13d41b2868b0d42 0xefc0bd84af09f2 0xd244bc83070e9a) (w 0x25e4183889d0ad2 0xfec14285ae83c3 0x249447f88fa8c3f 0x1e043e8862780ba)) (q (w 0x24430f800b06ba 0x15a41a481e108e6 0xd940de898b12f2 0x1d3447b84f7008e) (w 0x36409f80b48123 0x66c048878c83c3 0x2440e8898a8123 0x2443c387e48123)))) (q (q (q (w 0x10d41bb409182f6 0x24602388f70122 0x2420bdc2dd0f19 0x207c25c419b8882) (w 0x18a60bd80908ad3 0x75431ec43d1235 0x11c406898d1126 0x61c04e465d8122)) (q (w 0x12c02d83270e5e 0x81c11d88f311ea 0x6f40ec877f0406 0x1f3a33ac80d095e) (w 0x182c4a1876112c6 0x13d402383650cea 0x1eac04884f909ee 0x41c201460b9172))) (q (q (w 0xba417687e90b5e 0x2514153821f0412 0x1974305827d03aa 0xefc1e5878d101a) (w 0x10f41bb838d0722 0x24427b80470c52 0x5ec2e2419b8336 0x5ee04884f50336)) (q (w 0x1f920cdc3e11029 0x1b7c26c460b8b92 0x10f404846298daa 0x19d61f088b88cbb) (w 0x22e2344c6a10702 0x1a9c36a86611162 0x1b0e1a7851d0702 0x23cc37d80511221))))) (q (q (q (q (w 0x33c1c588b90d5e 0x10342308469017e 0x1a2438886b90812 0x1a2429188b88d13) (w 0x100c30585ae8d13 0x8240d98283000e 0x222c27184e70aae 0x1b0c3e786890692)) (q (w 0xa2c27b8365037a 0x1dfc27a81d502f6 0x19404b468983a2 0xe3433a868880cb) (w 0x11c1bb83af0722 0x100c4c246758cba 0xb400384e51006 0x16ba1afc35f06c2))) (q (q (w 0xa0c00386898806 0x17742af82090366 0x1b0a357c4e309ce 0x1b0e3a7875d07c2) (w 0x1b0c066846d1159 0x1c3602d88f28d87 0x53c0b1845f1299 0x1c3e09a86c302fa)) (q (w 0x1c3c3e5870d0e51 0xbc10f82190132 0x81409a8137000e 0x4de36187d0826b) (w 0x24c409a807d80fa 0xf2c1df812f0f02 0xe341af86af0bf2 0x6f41b282d70cea)))) (q (q (q (w 0x1c201828b03aa 0x74432e83770722 0x13d427b809102f6 0x1f41044135808e) (w 0x4e415f85af0c16 0xb5c0de801b0046 0xafc22b814e80fb 0x177c2d78283057a)) (q (w 0x22cc069815b02ca 0x4d403e8137008e 0xf2c25780070806 0xe341af86af0bf2) (w 0xe440de83650cea 0x24432e804706ee 0x5ec14581d103aa 0xcfa03ec4f509ee))) (q (q (w 0x256a09ac13f028a 0x34c09a816308be 0xd940de81371166 0x1de22efc5f9008e) (w 0x12c45c895911e6 0x17d40c3845f0272 0x1694102856500fe 0x4d441780b5067e)) (q (w 0x4dc2ef88b301a6 0x21940058285058a 0x17e41af86af00fa 0xe340ea828b0cea) (w 0xddc1e583c70722 0x74427b865d008e 0x13d40de836502f6 0x17143d6809105ae)))))) (q (q (q (q (q (w 0x110404882d709ea 0x17e42cf407d8122 0x197403e891a80ff 0x11b440d88ca80fb) (w 0xc3c0668868826b 0x5ee183889e826f 0xa3a1afc0cd11c1 0x14fc2e945df91ca)) (q (w 0x4fc15e86888c17 0x19d60be882f08ae 0xbd617a82f30b5d 0x1d8a344c8430d7d) (w 0x424469867506be 0x1eb42e784af09ee 0x1dbc24f817a86bf 0xf1c1e5891b06be))) (q (q (w 0x11ac3dd83770722 0x170c22087ad087a 0x5ee03e8091008e 0x128c1c588130d8d) (w 0xbae175832286bf 0x235a191c25f068d 0x24408f887705ba 0x1e3216ec65d02f6)) (q (w 0x87c193417b82f6 0x19d622087ac8947 0x7640d6823b11e9 0xa9c140827d0016) (w 0x246a357c933055a 0x100a361c65d03aa 0xba42d7892d015e 0x251410f820905da)))) (q (q (q (w 0x1b0c48d84f704fa 0xe341c883bf0d5e 0x11040bd880d06ee 0x13d4023865d05ba) (w 0x173c04884af09f2 0x814194407d80fa 0xb5c2e2417b864a 0x18f403e809109ea)) (q (w 0x110c3e3407d8122 0xb762dd87928123 0x1e42192c8db0819 0x32c19243298b76) (w 0x1e7421c890c864b 0x171231ec07d0f8e 0xd3c313465d85a2 0x103448b86b88c4f))) (q (q (w 0x21ec0f146af8692 0x1abc273818d052a 0x9442a987e5060e 0x1eb4065859f0b2e) (w 0x4b20f1c78100ba 0x7a432f86f50c7e 0x1f7c130865f8a46 0x17431387d103c6)) (q (w 0xddc3d683bf0196 0x19743c68439087e 0x1f1c31e81d10f02 0xd940de80910e9a) (w 0x13e427b84f5008e 0xe34445409180fa 0x10e41c283770692 0x198436a86a706ca))))) (q (q (q (q (w 0x189e221874c83c7 0xd3c0f488ff0709 0x78c3e8463d80ba 0x174291863d03d2) (w 0x1eb43ef836504c2 0x240c3c041e3887e 0x1d3421c87bb03c6 0x13d402381bd0886)) (q (w 0x1f1c2ff85fb09ee 0xd1a048c09100fa 0x11dc09b41e3861a 0xd3c1bf8408826f) (w 0x13de23b837f8a7e 0x11dc29f834f104d 0x14fc2ea463d818a 0x1c0436d84d28d4f))) (q (q (w 0x19e414946af8e26 0x243a33cc7170d2a 0x17432f46b988ee 0x1b0e02e81e88cbf) (w 0x11dc20546c78a46 0x1c3e05280ec8e1b 0x1c4629685ff0b89 0x1e1e1018205067d)) (q (w 0x1e4629484cb09fd 0x204e00380050239 0x175440fc86d0db5 0xba4193482789b2) (w 0x9f448e8968905f 0x21b6089800a9087 0xa92438c0c50d71 0x21ee102827f036e)))) (q (q (q (w 0x22560228047058d 0xe12456c3c90af1 0x132c27e46218c42 0x235e38086f091a7) (w 0x134a36dc7010db5 0xd9428147019092 0xd3c29f88269093 0x18a631486be904f)) (q (w 0x1afe26c881f0bb1 0x128a36ec6f50db9 0x128e15482a705d2 0x162c351c8d70d45) (w 0x1bd602d83e50712 0xbda40fc1d50585 0x7c15648d78282 0x154c2f848db803a))) (q (q (w 0x20f611e883c91c3 0x13fa177c2ef0005 0xe22472c4cb0a4e 0x75c16348f380b6) (w 0x23de042817891eb 0xaa247cc2e9067d 0x91c16149038362 0x1fa412182c6921b)) (q (w 0x1a8c1c3424384fa 0x1fa412188f8921f 0x24464b082a891f3 0x1cae130825f0e55) (w 0x592349c6950d25 0x86413c4917804a 0x90c45d88f89237 0x1d1a48ec27d054e))))))) (q (q (q (q (q (q (w 0x16ba490c71b04c6 0x1407649298152 0x10c161492b8012 0x24c61a4802e8087) (w 0x1022499c4cb09f5 0x16cc3f146298c52 0x250e37f8344926b 0x25360128221036d)) (q (w 0x120a058c2f30161 0xb4442142f38bca 0x209e28a88268907 0x22ea37ac2630de9) (w 0x185400148438486 0x183630680028c2b 0x802001c6130005 0x199c10046138cca))) (q (q (w 0x80633582008ccb 0xe2a333c6ab0715 0x1ac41c5466b8d5a 0x1ab6359838a8d57) (w 0x191a1c5c6b50715 0x1b5432046478e32 0x191634a86448c83 0x18ca315c6950c55)) (q (w 0x1c2437446338e12 0x184e38486128d2b 0x1832333c7090ccd 0x1c2c332460d8e16) (w 0x19ae385866a8ccb 0x194a325c6fb0c95 0x1bec34f46538df6 0xe37680028d3f)))) (q (q (q (w 0x1aaa100c6ed0401 0x1b2431846ab8dda 0x1a6636486988c63 0x1ab230ac6c90c29) (w 0x1a1c32746ad8d92 0x196634386588c9f 0xb22340c6870d01 0x148c37a4687925a)) (q (w 0x186e29b861a8d63 0x13a2359c1930525 0xa3a35ac5db0a7a 0x7c0db46c98326) (w 0x1b2236ac2a91222 0x205c2ea46e9907e 0x17ca376c1930a7e 0x9ea37ac565044a))) (q (q (w 0xc9c153427b847a 0x1bfc1a146fb9222 0x1c261a787d08dff 0x1f7a385c3330f39) (w 0x1f42289c7d10a26 0x14643c947198a32 0x1bd637a85ee902f 0x17da45dc7fd0d4d)) (q (w 0x214c147492d891e 0x8f4124809490a7 0x256601482a4929f 0x102a43dc87b04fe) (w 0x103a4adc46d018a 0xf841c44961818a 0x11b4062885492c7 0x7b60f6840e92f3))))) (q (q (q (q (w 0x26160628981825a 0x251c1c4498b88da 0x15041ef8952928f 0x7040e388888a83) (w 0xa411181b68383 0x17cc2d382a5054e 0x21ec15348898bee 0x3d4489487b84fe)) (q (w 0xf641ef838a92a7 0x264624d84b4931b 0x150e2a1818f09a9 0x265e09582b103d1) (w 0x11724ccc261068d 0x11762e384a707fa 0xa041ff81110169 0x265a088c0d7027e))) (q (q (w 0x2a09fc6630c86 0x18d2253c0750222 0x265e08286358006 0x32405e899b806e) (w 0x190c096812b03d2 0x3fc177499d8cc6 0x4b409580c9017a 0x3d405e8126933f)) (q (w 0x2f407c82ee9343 0x4ac4ce89a38192 0x1f324d2c643025a 0x10224d3c5210a2e) (w 0x117c42d49a988c2 0x264242dc4b90b16 0x3cc093499188c2 0x12d24d6c0bd1357)))) (q (q (q (w 0x7222c9c45f0b26 0x26b448949af8b62 0x26344d28053009a 0xf6432189911292) (w 0x63415549a587be 0x26ce120891a9363 0x216a4dac5c90be5 0x80433f485b87c2)) (q (w 0x11a42a049b78622 0x18be001862e8a83 0x7a405c80c11335 0x198c321812d0256) (w 0x12bc303885a8183 0x1bcc38286d30afa 0x216e4d385bf0e06 0x266e07a80b9024d))) (q (q (w 0xcc409f860f0cd1 0xc241a2832d0c1f 0x190c4cd8693068e 0x216e42d87e29337) (w 0x26e60f584d10b15 0x26ee02e83e10712 0x16fc3838693068d 0x216c17c89a7137b)) (q (w 0x1f344d389ba937f 0x1a3c44788810de6 0xbe44df83470d1a 0xd3c1c447cd90b6) (w 0x117c205485b80ba 0x13407c812a937f 0x254e07f89529383 0x22424e1c05d0255)))))) (q (q (q (q (q (w 0x12e41a48891816e 0x1741f08389025a 0x1f3613087cc938b 0x8a24e3c46b0971) (w 0x3940b281ad0756 0x2c25382090726 0x21c04281430282 0x4440bc81750106)) (q (w 0x16241de84b68453 0xba253c98d0716 0x2dc1a48075035a 0x102c204800b0412) (w 0x5d404180850282 0x4640bf804b02f2 0x1cbc3b6899d0222 0x12e424b83e7134a))) (q (q (w 0xc420bac79b096a 0x118425386810a86 0x1d842a0828b02ea 0xcac17385b512b6) (w 0x1a4c3e78347068a 0x1b6438286d31032 0x1c0c37987070dfa 0x1ff430541758b7e)) (q (w 0x2dc49841ad88d6 0x102c204891b0016 0x5e4045823f0106 0x4640bf804b0452) (w 0x26943b4899d0222 0x125c2be81dd0f26 0x1d641f38729096a 0xd1c17c84b912b6)))) (q (q (q (w 0x22e34983450656 0xc2c04589a10c1d 0x6b41a3834505fe 0x190c349817508d6) (w 0x1bf438286d31032 0x129a045c5bf0e0e 0x8e433785d308c6 0x160c17f830b07be)) (q (w 0x14fc1a383450b16 0x98404587ab0f46 0x1b4c3fe87070d26 0x1bf438186f30e0a) (w 0x22e4d387cd0b7e 0x198c38288fd1375 0x16fc38186f30e0e 0x22c1fb89c482eb))) (q (q (w 0x1b4c47e87070c86 0x22e4d385bf0e0a 0x22c3d8826102e9 0x46c436408b934e) (w 0x22e04587e282eb 0xab4155827d05c5 0x4ac01b81e6835b 0x8a63318643009a)) (q (w 0x8fe33386e30a9d 0x2232171c0170259 0x134449243df83aa 0x18cc08282290072) (w 0x153c11f86e30936 0x28c38288fd0422 0x190c02e812b025a 0x63426a423f8e0e))))) (q (q (q (q (w 0x5a41a182f9035a 0x18d2253c11f06be 0x8a426c810506a6 0x4b405186fd0db2) (w 0x1c1c321805d0256 0xf7e1ef87d889a3 0x1e7413e82cb0b62 0x6b417c83430656)) (q (w 0x129c24d84d1031a 0x4ac05b80f1047e 0x47c02e83db025a 0x190c349808b03ba) (w 0x16fc37e86d90e0e 0x12e425a85b50766 0x1f942df87050da6 0x8fe0ca81e68117))) (q (q (w 0x152c107c20f0bb5 0x134617f85d6894f 0x1bf42a0c8191211 0x16d408245438b7e) (w 0x15242e940018002 0xc3400080d0820b 0x18dc051849b0bae 0x185c02e812d0256)) (q (w 0x1c1c321866d0c62 0x1b4c25c81050766 0x1bf43fe84d10e0a 0x129c14582530b7e) (w 0x62df86fd0ffa 0x2253c62f01a1 0x1b4c25a808b0a86 0x4b2000c5bf0e0a)))) (q (q (q (w 0xb8a045c0530192 0x190c38342e380a6 0x2f405c84788a93 0x252435589130d8a) (w 0xaac2d385f28a9f 0x8bc118816a8c17 0xe761ce84d28463 0xb2a2a4c5490b7d)) (q (w 0xcac3ce827d07be 0x183e0d682f90686 0x1f9230bc3f70839 0x2dc07885b10c1e) (w 0x63434981dd023e 0x190c0ef812b025a 0x270a307c5bf0e0e 0x18be2df87070c86))) (q (q (w 0x28c3068651135d 0xd0a318c1e7025a 0x174318463385f2 0x1c1c11486630c86) (w 0x18be129862f0b7e 0x18bc171c2e309ad 0x1b6438386430c1e 0x183e2da85bf0dfa)) (q (w 0xe1a317c05d070d 0xf54333463187aa 0x129c3168039070e 0x4ac09680a301a2) (w 0x11bc14581df032a 0x23f4383864308c6 0x11ac23985bf0e0a 0x77e05184a681a3))))))))) (q (q (q (q (q (q (q (q (w 0x248a253c02d0015 0x190c14582e303be 0x11ac23986fd0db2 0x270c2df87070452) (w 0x3442df87070c86 0xe22000c0010c1e 0x2dc15540d187c6 0x183e026897685c7)) (q (w 0x83a000c0010fa1 0x5a419b420f8422 0x18b41ea84b68c5b 0x1b4c31b86650d06) (w 0xd1c1a282e70e0a 0x18b62df87070d26 0x1d8c3d680e90359 0x18b411981e5031a))) (q (q (w 0xbe433181dd023e 0x1c1c3498345068e 0xc2c32189c30b7e 0x16fc3838693068e) (w 0x6b6237846308e6 0x63c0f28229135d 0x1a0c34286650caa 0xd1c17383370cc6)) (q (w 0x16fc3838693068a 0x65402981ea8453 0xc4405c89aa8c5b 0x184c336867d0c2a) (w 0x18d602e81ea8173 0x8a44e080b9031e 0xd1c1a282e70c86 0x1c1c331862d0d26)))) (q (q (q (w 0x8cc36140b98b7e 0x1c1c34983450cc6 0xa2c0d680b90b7e 0x85426a40b98b6a) (w 0x1bf436c89b7031e 0x11b423585bf05ce 0x1744ce41ad8516 0xd1c1a281ad066a)) (q (w 0x2e42df87070d26 0x101c09341ad8002 0x8540f284d90562 0xc33f8311031e) (w 0x11b40d689a10c1e 0xb9c31680b908d6 0x198c36c8347068a 0x1c1c37e86930c86))) (q (q (w 0xe000828b0b7e 0x4ac096803703bd 0x190409340b983d2 0x4b44b981ea835b) (w 0x8a647e8704842b 0x302188c1190595 0x4ac25a813f02d2 0x1a4c32186d3068a)) (q (w 0x1742df87070e0a 0x19561ca887e8183 0x2e233ec3350689 0xc145805d0182) (w 0x1c1c331862d0c86 0x150a000c0010b7e 0xf42000c0010006 0x21c1f6857306e2))))) (q (q (q (q (w 0x43e840038952 0xdbc34f89488003 0x428d87d08183 0x94c12c866c8003) (w 0x15d40ea84fc87a3 0x12dc44183888a87 0x19fe0bf88f68c5b 0xcda000c0010fc5)) (q (w 0x21f40f443378d0a 0x8fc4894681868a 0xcb407a82b10cd2 0x198c1a1860f0256) (w 0x175c38b86930c86 0x198c4cd80b8847f 0x1b5c1a9834f0c86 0x2e602e84b9128e))) (q (q (w 0xac60df83310d01 0xd0a341c1bd03cd 0x4b2342c97b0d1a 0x17242fa469f92fa) (w 0x1ca6321812a8dc7 0x1cbe31f86a50711 0x71426b88cf03cd 0x13ec12382088ed3)) (q (w 0x156c2d185c909fe 0x17da3b6c5f70be6 0x6dc11180b70b26 0x9f44978483054e) (w 0x5fc04b459385a2 0xe4404383ed0926 0x251405b89808927 0x79c42d818d0962)))) (q (q (q (w 0x4ac31f89710d4a 0x1fa416180f1037a 0xd3c28e82d104fa 0xd0c43f868a8963) (w 0x260405b82a705f2 0x6dc49747cd88d6 0x1f943b188c7063a 0x12c419587cd0f0e)) (q (w 0x774482834f1316 0x18ca258c2d104fa 0x2c4bd84830d1a 0x3c408d81130256) (w 0x12d423588b89107 0x3c4095897b0d9e 0x6da467c2d10fd2 0x248e168892f0906))) (q (q (w 0x10b4498c5750a01 0x3c414b495b8a5a 0x248c17c88f90686 0x233c19589778f0e) (w 0x233e168857d03ba 0x167423585e50fc9 0x216c2d783d3096a 0x1a943678923099a)) (q (w 0x25ec10182470476 0x109c09581db0c7e 0x1fa416180f10236 0x147413e81dd0656) (w 0x8ee32e852d05a2 0x80c34686331245 0x46c09581db12f6 0x7743f482c301e2)))))) (q (q (q (q (q (w 0x9f4168865d0a5a 0x2414467823b12ee 0x1f4416881dd0962 0x63417c89688477) (w 0x1a340f383430963 0x4b431f897b12e2 0x1e8c28e8843016e 0xb1c0de86110656)) (q (w 0x79a2cec27d05a2 0x634096863392e6 0x252c421892f016e 0xb1c0de82430ec2) (w 0x156c2f846cf84fa 0x10c42d28209111a 0x197429681db112a 0x262c3e686cf0bf2))) (q (q (w 0xb1c121851d069e 0xce4195827d05a2 0x77421a859d0c22 0xffc218459d8232) (w 0x1f240eb807d0016 0x120c0c681e70a22 0x1a341a182f9125e 0x4b431f897b12e2)) (q (w 0x6f42ce8843016e 0x46430882c70656 0x8ee13e82d10476 0x27044d6808b1225) (w 0x17411d879c8b3b 0xd241c2423b8002 0xc2c2a586be8ec3 0x1e1c491454b831e)))) (q (q (q (w 0x10ac35fc61111f2 0x164a215c2d103ba 0x262c36785f9111a 0x77428e834f0f9a) (w 0xcac13e82d10486 0x10ac08c87d10c22 0x8ec3ce8905092e 0xd0a11dc05d0002)) (q (w 0x94c158442b91da 0x4ac33d82b28563 0x164e48280008567 0x32430a854b0cd9) (w 0x14742358981017a 0x117c05c454b869e 0x1cc43b6825f07c6 0x1474296800306e2))) (q (q (w 0x4ac05e896e8173 0x63c33489531226 0x2e43ec8769032a 0xc7422e88410726) (w 0x22e43f287630ede 0x14742be828b0a96 0xccc196834f1316 0x26a435641958662)) (q (w 0x216c1e883d507b6 0x20644b886a503d2 0xd3c28e863b0c7e 0x19ec30781948cf7) (w 0xbfc11f4195865a 0x1474158846b0a96 0x2e44208392847f 0x1dbc3ec845d063a))))) (q (q (q (q (w 0x16e445c87e50ec6 0xa2c3408259047e 0xd3c4c5851d0afa 0x65415980ff01f6) (w 0x152c0ff823e8173 0xdc42e3839281ff 0xc74420876d1076 0x1af43528924832b)) (q (w 0x183434e840906de 0x26041ea80bd0192 0x14b40ca845f128e 0x22e43f287630fb2) (w 0x7144c5857d01fe 0xd3c05c81c3037e 0x164c00087d10a3a 0x1fb205cc23b00ba))) (q (q (w 0x25cc09540ff8a46 0x6f407881e9032b 0x6fe13e82c30fd2 0x220c34081bd058d) (w 0x9f416881bf0656 0x10d43d3878f04c2 0x241c16341bf81fe 0x1a0434681bd12f6)) (q (w 0x267435441c3868a 0x9841f087d110b6 0x4aa0e2c0ff0fbe 0x1a4c321834502d2) (w 0xd3c42d862d0d52 0x1f7c3e883e104c2 0x1740df81c501fe 0x26ea0b4c0010172)))) (q (q (q (w 0x1a3c44788810de6 0x4fc1a241bf8d1a 0x216c0df86a9027f 0x1eb43e883e104c2) (w 0x421a80ff0fbe 0x605c816900ba 0x12dc36b8693027d 0x11ac25a40b984c2)) (q (w 0x5a634182c6827f 0x6fe07883650861 0x71609687e7096d 0x7fe21885a909fd) (w 0x76211dc46b10fd 0x76627f84fb048e 0x1f6211fc97b12d5 0x256415342b18b72))) (q (q (w 0xbfe158879c8567 0x26a1b7c07b02c9 0x207a2a5c26d010a 0x252c15345938676) (w 0x6f431945b981d2 0xb0c4b886828c5b 0x600087ba8cf7 0x15e2341c0830129)) (q (w 0x11ac3f7469d8786 0x34602c80d08d9f 0xf541c083b9096d 0xb8e17c82e28ed3) (w 0x1db636f88570811 0x12da082c7fd0209 0x72c16147cd8942 0x1fb604884fc8fcf))))))) (q (q (q (q (q (q (w 0x12da3f7c6d30e09 0x6c040488387c6 0xa9a040c09b013a 0x154c2f748cf81be) (w 0x23e61a7838491db 0x1a9a4a3c53d09d5 0x1abc2ed4959860e 0x25ae3f784b68d5f)) (q (w 0x11c12384f903b5 0x16244a884b892df 0x234646885da92e7 0xaa44bbc911036d) (w 0x155c0d784e492fb 0x267629685c49337 0x13f2314c34f0c51 0x12da4d0c4fb00fa))) (q (q (w 0x132c27249a5893e 0x26a629985c4934f 0x26ae29484cb09c5 0x92c48649af8a7a) (w 0x26de0eb8790921b 0x10e13e80430c21 0x25824ddc5f91351 0x132c4d04961869e)) (q (w 0x14a42e249c18a52 0x27261a7884a938b 0x24fa4e5c7010819 0x394481493f8632) (w 0x273e1a7840e939b 0x151447487ff0bb5 0x83c1a347ff88de 0x1134205420f8616)))) (q (q (q (w 0x274e26585ae93a3 0x1bb20d6c1ad0ced 0x7b409346ed860e 0x314236840e83db) (w 0x27561148384881f 0x6ca4ebc0cd0521 0x8a42df49d98446 0x2776270841c93b7)) (q (w 0xa424efc48f0be9 0x189437049e18c4a 0x278e38b85d68dc3 0x23624f2c25f0689) (w 0x45c21848d98c4a 0x279e2a984e4822f 0x1fc626987f10b01 0x4aa4f4c29f09c9))) (q (q (w 0x14f44ef49eb80b2 0xcce199834293db 0x139a113c2270acd 0x1a2420649ef8996) (w 0x27c611285668d13 0x16224f9c8810d19 0xc1c2ed49f584c2 0x17ac01582ac93ef)) (q (w 0x139c27288af06c2 0x27e616d81a9086a 0x27ee1f9807b013d 0x138a4fec49f0969) (w 0x9f416349ff8aaa 0x139c4ec84e29403 0x280e0e881f693b3 0x16fa502c5f90b89))))) (q (q (q (q (w 0x97c0f54a078dfa 0x282e0e882c69413 0x12b2506c0e30551 0x14b45024a0f871e) (w 0x194e32981c89423 0xa9a509c2210365 0x6a44554a15859a 0xc1c1a14a17859a)) (q (w 0x286e2db87c89433 0x121e243807b02b9 0x6ca50ec2410af1 0x138c10f8a1f805a) (w 0x17bc2d184e51443 0x288e2fc85531066 0x1b8a512c4cb1039 0xbba371c2091166))) (q (q (w 0x16fa513c0bf019e 0x36c19e4a298a3e 0x740f84a2b87f6 0x3844884a2d8052) (w 0x68c13781f4945f 0x15842744a3180ce 0x28962958a248ac3 0x49a494c2f11251)) (q (w 0x86c51646858d0a 0x1741b587f4945b 0x135629f84d49467 0x28d60d3801d03ed) (w 0x49a469c1d511a5 0x15c0964a378a92 0x28ee235840a9473 0x24c251ec3e30971)))) (q (q (q (w 0xf241bb4931839a 0x17ca520c4fd147f 0x105c4d54a438912 0x235e14188d6948b) (w 0x15ea523c3491355 0x16662cc85a10786 0x1682524c02d06c1 0x281a525c55907de)) (q (w 0xeb41134a07907e 0x10e1688042844f 0x24c2243c189090d 0x11d408249318a5e) (w 0x216e28e885a820b 0x27e2249c38d0925 0xb4435f49f98a6e 0x1bc00280708d7f))) (q (q (w 0x1c61cb865480df 0xe2a32ac5331445 0x2772511c46108d2 0x17cc2fb860b0b4a) (w 0x2776074831d091e 0x107401683a706c5 0x20ec30585f70b4a 0x182e24780e9063a)) (q (w 0xa4a41dc05d110d 0x1340f341998332 0xb542e241c7838e 0x102c4228294910f) (w 0x17bc2f8845f05f2 0x293e0c0814e949b 0x17da528c5391409 0xe945244a53874e)))))) (q (q (q (q (q (w 0x288a52bc4e514ab 0x24242068a27944e 0x296e29c888694b3 0x1b8614986e109ad) (w 0x23461f0853f11a1 0x16cc3eac5b70fa9 0x156c18d85f694bb 0xb6616c88ce94bf)) (q (w 0x233e03181cf03ed 0x1022530c51b0f01 0x8d42b84a6388ce 0x38c4bb8a0c94cb) (w 0x1dbc24f87ba81c7 0x299e2da879c92ef 0x16222e8c5d10815 0x2852534c22d046a))) (q (q (w 0xc2c2eb4a1584fa 0x29b6349834094d7 0x4aa537c5a90839 0xe5c25a4a7181fa) (w 0x10dc3db4397896e 0x110439f4a738e92 0x1f22539ca73086a 0x1cf253ac5310a6e)) (q (w 0x296a53bc79f087a 0x1aac3624a798bf2 0x16f45398a768d57 0x29de40282c68d8b) (w 0x13f253dc0cb11cd 0x29f626581d10a56 0x29fe3d881930ee9 0x166a2bdc57b0b35)))) (q (q (q (w 0x1622540c2230432 0xbbc1c54a8387c2 0xd1c19683d0950b 0xd9c1c04a878686) (w 0xe945294a8987aa 0x7e400f81f294a7 0x2a362d385ee9517 0x1d4a547c5b10fb1)) (q (w 0x1402548c0cb0186 0x18842694a93926e 0x80c10383208c43 0x2a56166892e8643) (w 0x2a5e0e9837509fd 0xb2416281cb1189 0xb3c48148c585aa 0xc144eb4a9981c2))) (q (q (w 0x2a6e1a58a8493af 0x2122367c1930d9d 0x1041bb4849837a 0x2a760c981ea8083) (w 0xb1a08bc375022d 0x32c0944a9f821a 0x1c1c32181289543 0x2a8e01583608253)) (q (w 0x287e2728a1f09c5 0x38a4a1c9430b7d 0x912071c27d059e 0x10e41bb4aa586ca) (w 0x2aa613e82c2954f 0x2aae17d83030cdd 0x22da429c19310a5 0x15bc31b48b7869e))))) (q (q (q (q (w 0x2ab614683468adf 0x19ca557c6150cad 0x1a7c1a34ab18196 0x21f643e81ea9567) (w 0xbe41484ab5868e 0x2ae607a8126956f 0xd520efc01703bd 0x1b2255dc2ef0d36)) (q (w 0xd3c5314abd860e 0x2afe30a83d094c7 0x63e0c7825903d5 0xfec142810f03c1) (w 0xd341ce84b883c3 0x1741c4439d87b6 0x2b0e130858a9583 0x2632562c2610681))) (q (q (w 0x2b1e25a84b708c6 0x2b2607b810105dd 0xdda565c3010ba9 0x9741a04acd808a) (w 0x2b4623484b8959f 0xb2a1dec3bd06bd 0x1bfc2df4ad3867e 0x2b5601083608dff)) (q (w 0x244a56bc45f0971 0x8b40e44ad9819e 0x72256dc1e703d6 0xd9c1c54add83fa) (w 0xc0c0cb829495bf 0x37c167884e832f 0xd441b38a8495c3 0x194e329866895c7)))) (q (q (q (w 0x2b963b18ae10f39 0x7aa573c1d709fd 0x1d32007c00f002a 0x194456d4ae595ca) (w 0xec41dd858095d3 0x2bae180828e8777 0x2bb619783350cd1 0x2b8a577c6590391)) (q (w 0x284a1a5c34b06da 0x1441c24a13804a 0x1a643264ae386da 0x1a6629384e28c9b) (w 0x1a62578c55f0365 0xcc433646998996 0x6942ab84e495e7 0xd2435a4af58a6a))) (q (q (w 0x1cd406587648d6b 0x1d9629589ee8e6b 0x27be17d83030cd9 0x1d4439980cd0e71) (w 0x1d4629f84d88e73 0x8223b2c1a90ec9 0x82257bc26b04e2 0x5940af80790282)) (q (w 0xcd431b4af99166 0x2bf60d48a9495f7 0xce619d83390411 0x2a5257fca250fb1) (w 0x3940054a958342 0x2c0e3998b0181ae 0x282a582c03d03e1 0x11b43b14b07850a)))))))) (q (q (q (q (q (q (q (w 0x31442787629613 0x2bfc3844b0b816e 0x282a586c36506d6 0x16ac40e4b0f84fa) (w 0x14f43104b119416 0x2c56446892e9627 0x1f9a54dc3511535 0x2a3f3c94b0672)) (q (w 0xbba58bc10f022a 0x82258cc0bd0192 0x2c42493c339124e 0x24443f34b118a5e) (w 0x2a3f3c27d054e 0x16dc3c44b1b821e 0x14c452084fe8f13 0x1d7c06287489483))) (q (q (w 0x12c29f8620963b 0x2a4c0fc87df06ca 0x16dc3ec85310e22 0xb0c11e87090fa2) (w 0x252c18981cb121a 0x285c3f182a71222 0x1e34310c5b304fa 0x1e3442787e4963f)) (q (w 0x25dc3e34b1f963e 0x25442c447e78fce 0x2c7c3f3878c8b13 0x3143a647e7883e) (w 0x247443389518ec6 0x69c433c0b7055e 0x16cc58fc7e3128a 0x2dc3f3878d016e)))) (q (q (q (w 0x1f1c235889e9643 0xa9c17c87e50c42 0x2c7c310c27d109e 0x2c843c680b70b66) (w 0xce44a58a94909f 0xc3435c4a958676 0x69c4328242963f 0x37c16c89451296)) (q (w 0x2c1408e42d984fa 0x72c1618a95047a 0x188254ac27d1296 0xa8c54a46218fce) (w 0x27243e847e781ae 0x25a457e818d1393 0x2a3f3c41f0fce 0x3943f382c7039e))) (q (q (w 0x213c16c862101ae 0xce216cc93504fa 0x2722310c2c1145a 0x1f9e4a2818d142e) (w 0x472405c0a51015 0x29440580ed0c42 0x202e241800a8c43 0x29413e82c30c42)) (q (w 0x27262db87d88c43 0xbe42db86b90eb5 0x28b62db87d6942f 0x72c50bc88d142e) (w 0x213c3f3862103a2 0x101420f893505b2 0x24d43f380a51016 0x42c0764621909e))))) (q (q (q (q (w 0x1f9c31080a5000a 0xb6449a884f080a 0xa9c44684a28c43 0x90c5878a168fcf) (w 0x824494800a9017 0x25a457e81a1099a 0x73c3f3880b0906 0x2c3c3088243058e)) (q (w 0x213c49a82d90c42 0x9ac54542d984fa 0xb643c644cd8a72 0x18862fd8a4285b3) (w 0x9c4405c04103f1 0x92c45683c90412 0xb242988805103a 0x213e16382830b56))) (q (q (w 0x200a494c5310b89 0xb343c54a17834a 0xb662d982d905aa 0x206a3c5c57509f9) (w 0x82240dc90907c2 0x25042724a438abe 0x206e236881a952b 0x135a582c6930df1)) (q (w 0x9a40f9476d8eda 0xb644804b21839a 0x2c8e2db87d285b3 0x139c272802b1281) (w 0x16dc2dd87949283 0xab413f882c964b 0x11ac4ba482d854e 0x14fc380840892eb)))) (q (q (q (w 0x2c9e58283448e03 0x4aa008c0110819 0x2ca602c8265047e 0x222a397c72f0255) (w 0x1a941c34b2b86c2 0x2cbe42b8908965b 0x172410489370f15 0x2bdc4054b318b46)) (q (w 0x2c4414188050792 0x134a405c1d11416 0x1a9c38986db0e12 0xc1c2ff87df0a7e) (w 0x15ac28046db85b2 0x2c460e8884e95ef 0x1f4449a86db0fc9 0x22841a489468db7))) (q (q (w 0x2cce1b68a84928f 0x132c520c1d11481 0x1f645128045166b 0x2cde480841f0b6e) (w 0x272259cc3391189 0x107c16a8b3b9622 0x24d436d8b371202 0x227a59bc6030db7)) (q (w 0x107c3e3846b12ee 0x227c0848900913f 0x227e36d82d9060e 0xb7c59dc41f1675) (w 0x227e44f8b371202 0x227c48c86db0f8d 0x225400546db85b2 0x232c42289d6913f)))))) (q (q (q (q (q (w 0x1b6e36d87e4908b 0x272a465c18d1279 0xd3c38049cb8a7e 0x16041a489ae8e03) (w 0xfbe1f78360966f 0x2aca59ec91315d9 0xb2a59fc05904ca 0x2ac431d4b418676)) (q (w 0x1a7e34f83429687 0x296e36d8a5b1269 0x14dc4434b459202 0x2cec084874c968f) (w 0x189c49a4b4985aa 0x2d3608382c69697 0x29d43e9834f1395 0x2d142db88870a62))) (q (q (w 0x24d416c8b4b0196 0x50c0ae49cb8db6 0x17544d7879294eb 0xd2431287170d4e) (w 0x2c9434482910f2e 0x32c49a83070b76 0x2d2c5a289cb05b2 0x1e4e16a89288d13)) (q (w 0x1a2446189af945a 0x1c02344c9350db6 0x16dc3df87d308d6 0x296c49a86db0f26) (w 0x272c3c98a1a9397 0x1a2436d8935168e 0x1cec16f89289397 0x24d436d8b250b76)))) (q (q (q (w 0x24a446e83289253 0x1a264e5868905b2 0x1a2436d89af1269 0x2bda344c6891186) (w 0x9941a246db86ca 0x9bc13482089187 0xf9c41088c284d3 0x11ec24283929043)) (q (w 0xcb61968af29253 0x16ac141878b0411 0x1f1a4d7c3390596 0x272e34489350bf6) (w 0x1e7420f8b4912ed 0x286c08f84449437 0x272c20f85fb080a 0x286e2dd8689126a))) (q (q (w 0x1022516c2d51621 0xdb41b38819144e 0x269440a86cd161a 0x12c1b5888494b7) (w 0x5f451681390fb2 0x2dc52d876f0212 0x1d8c16f8a1b083e 0x173c45c83e1026a)) (q (w 0x24d434482d91396 0x1b34586885085b3 0x1dba442c9a5102a 0x286c16c88851692) (w 0x22e43a6879d07c2 0x24d434489cb0b9e 0xb640788b3a85b3 0x24d43a6879d05be))))) (q (q (q (q (w 0x101422242d98b76 0x24d434485fb083e 0x1f6216cc2d9023e 0xb642db879d0f26) (w 0x211a344c5bb126a 0x1ef2442c193069e 0x13223dec7bf138a 0x5ca1e3c3c7077e)) (q (w 0x5ce2bb83cd079e 0x92c12684570f21 0x1f2222bc579048e 0x115a3dfc52d0a66) (w 0x28fc0ec417382e6 0x272e3798a8288af 0x286e1b281bd0f21 0x117c2f48a470811))) (q (q (w 0x138c57884e68bd3 0x296e53087d0948f 0x234a359c83f0d65 0x15942fa42418482) (w 0x23ae47582948acb 0x21f22acc5590b41 0x15d41044a6184be 0x156c2d185c91342)) (q (w 0x2bce2b9839295e3 0x8222adc55b0411 0x8642d048d791ae 0x132c52b89aa95ef) (w 0x2bdc2724a578a66 0xb5c2224af7943e 0x14b44e44b0d8b8a 0x17e42578b0d1623)))) (q (q (q (w 0x18a259dc405083e 0x221416e46298326 0x217c28e8628968b 0x18a62fc853d15e2) (w 0x210442fcaf31341 0x17c43b185a30b8e 0x3342fc82dd0c52 0x1db2314c9c9168a)) (q (w 0x2a2457182ef1446 0x64c1a786e90d42 0xb7405f80cf0a3a 0x18a216ecb4505f2) (w 0x2cec3c182dd1622 0x189e065862685bb 0x189c314c8850fa1 0x150c104476d8f8e))) (q (q (w 0x1db23c1c5a30b92 0x292216ec78d05ba 0x168c27184e514a6 0x14cc2a985f911c2) (w 0xe4c1e780968edb 0x13ac1b080270042 0x293410d8277031a 0x1ce419085970b42)) (q (w 0x11ec24484bf0986 0x107c58682d7090a 0x17e429985c50aa6 0x1954202876d0bce) (w 0x154c32a8a57164a 0xce40bc4277880a 0x295c13b87888643 0x101416e85530caa))))))) (q (q (q (q (q (q (w 0x2b8c52c42778f02 0x147447e88571512 0x9dc49a42dd869e 0x11ee29389a684ef) (w 0x852242c3390d0d 0x21e4206405780ae 0x179e2e48a428b2f 0x17d42af833911ad)) (q (w 0x136026812a8f13 0x10142948b0d0821 0x1f2c59184af083e 0x1740e24411910a) (w 0x291c002845690f3 0x1bbc40c840d0692 0x2704586856b13ea 0x101431485290996))) (q (q (w 0xf8429184af083e 0x722208c4111392 0x7ac5348051155e 0xb7433086f71162) (w 0x33c3e881930b76 0x9841f08523017e 0x289a16ec4ed019f 0x115e2038ae31512)) (q (w 0x1bdc44086d30966 0x27042b589f50de2 0x27241f0852305ba 0x5ca16ec4110fbe) (w 0x2c342e2817d0266 0x25dc29489c1088a 0x4ce25787d10ec6 0x4d420f8405110a)))) (q (q (q (w 0x4ca0b9c7df07c2 0x107c20280cf099e 0x13b43ef83e1026a 0x1e0416e89c902e6) (w 0x8242bb88d28267 0x17242ae855f0726 0x22cc2f985f70b8e 0x243c2c241738912)) (q (w 0x1e442b5853d06ca 0x80c0ea88d3143e 0x4b216ec4cb0a52 0x104602e83051686) (w 0x1cc404ec1890139 0x9341e983e50082 0x90416e87910aee 0x1d8c0b981d511a6))) (q (q (w 0x1d34170805d0822 0x1f4429484430b8a 0x984291841f110a 0x1f7c09987c70c4e) (w 0x17cc2f385f68083 0x1044e441339166 0x7545a040418f02 0xb761b08a4682e7)) (q (w 0x1745594411800a 0x6f43c887d88b0b 0x259432f836506d6 0x37448b45e784c2) (w 0x291c273817d0bd6 0x26941a4876f1356 0x2064369840d0bd2 0x15ac4fa86ef0dee))))) (q (q (q (q (w 0x22e429484cb1382 0x27242fd87c70b9e 0x22143e885e70e9a 0xf8409a87630a46) (w 0x17ec3e385cf1172 0xd2c0288938826b 0x12cc24e84991536 0x220436984570812)) (q (w 0x1bbc37886f71032 0xd2e05f83e10a46 0x272427689c1019d 0x4d41a58a830ad6) (w 0x22e43e3852304c2 0x10602085fb0b9e 0x1e02067c25713dd 0x10613b878d0082))) (q (q (w 0x15ba09ac8ff12c5 0x3744b342778ada 0x2cc22c840281bb 0xa0c45e82f70167) (w 0x115e13e8a988697 0x233a22cc2cd161d 0x17f4525456f85a6 0x17a6297880a8bcf)) (q (w 0x182a2f5c31d1069 0x22cc3c4460b93ba 0xb1c08a833e8c4f 0x2c10181d70086) (w 0x231c13e887b1246 0xcfe168831d0bd6 0xcfc0058895136d 0x9f416888c70bd6)))) (q (q (q (w 0x18a602e8214867f 0x1d34221881b0f8d 0x1f7c3b182610c52 0xb44497818d0fa2) (w 0x29b4360462981fe 0xb0c206832b0f13 0x9f427683df0e12 0x18a43ef826105f2)) (q (w 0xf7e19f82d11422 0x11b41f0856b12e5 0x1f1c29182611382 0x19742fd88b90ec6) (w 0xcfc2e783df0a52 0x272448080410f02 0xc742448888867f 0x148c28887d287bf))) (q (q (w 0x17dc2e4855a8c53 0x1a222adc8b30be6 0x11142fd85c50a0a 0x107c202879d05aa) (w 0x1cea405c5bb023e 0x1a2216fc2df05aa 0x2cd239dc7df0a2a 0x142c3ec8a2d0216)) (q (w 0x1f7c3e8874d0d12 0x294439d841f0f3a 0xb7e40585bb05be 0x164096433f867e) (w 0xcfe19f89348d13 0x28942f483c91599 0x23dc493473b94fa 0x644149480b8672)))))) (q (q (q (q (q (w 0xb44585874c8323 0x21ee19f80411202 0x1f42463ca111391 0x2b94433881b08ae) (w 0x2b84157811f0fbe 0x1043e382d7118e 0x24d4480887b067e 0x4d609a81ea8083)) (q (w 0xcfe1f385691185 0x24d4020844310f5 0x19ba020c7e305be 0xf9e12e82df84ae) (w 0x1022b4c88d1059 0x16ac16240418b66 0x132c510847a90cf 0x22344da820890f7))) (q (q (w 0x231e2d185f29187 0x1f443c6805d1181 0x1743b848c18f02 0x2306460874c8ee3) (w 0xa4a467c0410f59 0x1f020d6c0f7035a 0x235e3ed87a7087e 0x199432880330391)) (q (w 0xce17d83030466 0x11120e4c5c70de9 0x19462a98655148a 0x9844b28a1b0cbd) (w 0x107c25786510fbe 0x194421f8a568ccb 0x1d82328c5530caa 0x1e4427386f586ca)))) (q (q (q (w 0x18fc0de818d0d4a 0x132c096865f042a 0x984291805d0a52 0x107c332865111ae) (w 0x1e0449a88c10082 0x162425b46658e9a 0x15262a4812c8b13 0xf423b0c05d0a4a)) (q (w 0x16cc33248c185f6 0x23860ea82088ccb 0x33e1a180cf0689 0x1f8a47bc08702f1) (w 0x23fe20f80f1145a 0x22e2487c7930fc5 0x243c3f185cf11d2 0x23fc09386430dae))) (q (q (w 0x11440e48ff88be 0x6ea487c5311482 0x245e0f98a8b0446 0xcac48b825112fd) (w 0x16ac26585f50586 0x28b4078890f0b46 0x74420f853105aa 0x8061008336924f)) (q (w 0x199447f89271269 0x8f611e8208866f 0x86c2d582c305d2 0xb5451681f3121e) (w 0xcda47fc1d10a62 0x3c40934337956e 0x190449a841f145a 0xcde33283370cee))))) (w 0xd144ef8251122d 0x190418286910eae 0x3abc1270d0a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,8892371093253319286929),(7,10920940892388331790341),(8,1531270603892400133),(25,30829932964675598999150601),(32,16979255381),(33,1121500773102297223),(38,1261030437330010119),(43,31433842382078812268691473),(50,62870046267194771252543621),(55,92369178460297),(56,229253879308365),(62,1121523314164293729),(63,76473745654672370307825840),(64,515044718053547161499015979150),(69,1261054627659587589),(72,136904701436071),(78,68009751991577410062631048),(88,100067639189659),(89,117661972979867),(92,2292169806060729590862042806558728),(96,30830929201458765682499590),(103,1819630178901934133),(104,12101532540045589946385),(105,86321931657350),(110,66497856775238581711151237),(113,68916630855267512113897604),(127,131956697014313),(130,1878069770868924493),(136,968373436358566035),(139,8523395679382683246727),(148,1697870804890583048),(153,9445872502353861918877),(154,279805884528780543951089467400),(155,68725181423645),(159,1585335794821480533),(180,6004048859930275429286196063535112),(185,8523220018653901873302),(186,118209782145156),(189,138551150149788),(199,10920940921525658525704),(200,1387137825039876101),(202,163279154626568),(203,1387164214124453908),(204,1387164214124249093),(205,4169401061505099153430),(214,3209972179398599802899),(223,999917328869679127),(224,31131979875570177766735876),(225,3732416506927321982054805104959496),(226,3579091732646768836616),(227,89464348038143194538647559),(228,77380587588826833874542796),(236,70126220951332925597876358),(239,25389988096791959916683270),(240,959367336615452819),(241,175930249445405),(246,3394583752915957235732),(247,563012082338594876),(255,70126220933327874010955926),(256,2324550991755692310558),(263,1711543788650594349),(266,31433842382078812268691464),(275,138554573168781),(276,3088713),(280,10551960975468025602070),(285,1878069770600489028),(286,105015844151468),(287,18858098736),(288,8560329707621518287023),(289,828762948898250902),(290,12101573074642400837702),(308,102266461036689),(313,72845455256526777146785932),(315,34156250045217882449068076),(317,1080968925809049744),(331,176473294159880),(344,1884215),(345,846777897163571333),(364,1157518019946799189),(366,5132024103121443089840328007811204),(367,1842034373894217772),(369,815249400095285269),(373,1135011022027194523),(375,224851335888900),(377,138004615635100),(378,124258908332187),(383,1884342),(392,7932955736241568268447),(400,67102135271650004401569934),(401,175925887311889),(402,562996687229329433),(404,123157516910679),(406,222105577119788),(409,175925887426591),(411,344404140494494676296772425461720793948180),(412,105015642783903),(414,7748447747163028619411),(415,508960090381336593),(421,619038331847659695132846284983),(431,3505286745255513260062),(439,66498484090639526938181777),(447,563012082607030357),(449,414377896640151560),(453,224306412503116),(459,193520556818509),(462,13135667104731418599501),(477,13577312604388730724423),(478,4095605075811915890718),(483,9445746396615621009568),(488,222105241526313),(495,633901773084934034738583503005),(499,224857711657009),(503,8892344070006422151300),(519,12544222866020157857817),(520,5132024103121443089840328007811207),(533,68726725001276),(555,1031424932129742981),(556,1040432131384615062),(558,1139531116677685405),(573,1085497268072390820),(577,1121499673590669445),(578,8523224525002106986646),(579,8301958157414907936913),(585,5111763974927156791759565879345288),(593,76169374120719644240347284),(595,108312969494662),(597,1017933926403367090),(600,1121496924676399141),(614,75264524430412744175698053),(616,208915598639163),(618,13134644792564009181220),(635,563012082606972957),(649,131956697145449),(672,229254953140309),(673,8892375605650314944687),(676,544992731194359816),(677,72845455265533977341075596),(679,2515249074903823188992562502352900),(684,77380587593332631719747760),(685,9445872508950931685533),(688,8449626711987856973988),(690,626473226597592430477972045996),(692,9334881263145949929620),(695,8560113501852780404871),(701,596758434119235748101247860910),(706,270242368672964628),(708,34156213156237184156172336),(713,8523224525002509770911),(715,163283181535252),(716,77380144848956866029813934),(718,14647975849153043619865),(732,7859141737249454276765),(744,12544348980005004877844),(751,34088887427108),(755,9335137996365679403184),(756,72846303991414949198241942),(757,1139511872942481555),(772,213856219611140),(773,1153060607123431581),(774,216055242866692),(775,1261038134985170951),(776,1121500773102297238),(777,213858904293420),(778,222652312633348),(779,990910129817288852),(780,147890354372684),(781,636377351706831180215142916232),(782,10920927384338228887577),(783,1126024165952250003),(784,9335178538108174434461),(785,1481731011212910617),(786,3547445),(787,626473226191728011716364329117),(788,131956831232041),(789,3547409),(790,10367822327739895283720),(791,12101532530699875459097),(792,12101532540046328512520),(793,10367538566328553340936),(794,10920940892388331913241),(795,3320765255823988736044),(798,4612194980716322463769),(800,3514649),(801,3547417),(802,3547421),(803,3383583),(805,3252517),(806,2662693),(807,3350821),(808,5132066196709740795620990421106840),(809,30829748465705265861550086),(810,76473745654667421699965096),(812,3350823),(814,1153058409375260853),(815,4169180355983011160084),(817,3547433),(818,76473081297127651217694740),(819,213861052039244),(820,217707194990636),(821,216060075294796),(822,222105241501740),(823,224854020571180),(825,229252201357332),(826,16711360596),(828,209460522156052),(829,8620494554384228386983874224488456),(830,175925082054687),(831,67102393539577285327372433),(832,3837202016899514548232),(833,53198639737299335484866695),(834,279256163923705876),(835,8523251547150365327510),(836,153933305774097),(841,3547457),(842,3187055),(844,1085497268072390852),(846,131957436063918),(847,279256163923689480),(849,3023177),(850,3481929),(851,1711436585461653564),(853,191870819483724),(854,222657145061452),(855,37782916828106975731023932),(856,508966136084504593),(857,1878056573507805204),(858,940903649198728926824843747388),(860,562996686692261908),(861,12101532525202183102489),(863,75264044810566526567694486),(865,10920940892388331929625),(866,136894969708568),(867,10920981424784978264089),(868,1387164214594281513),(871,37783101282034714451288105),(873,3514721),(874,68915560935102388437680265),(876,3416421),(877,1044962118283944007),(878,3481957),(880,3837377668280903565332),(881,9335115471767049961629),(884,1878056573977665577),(886,563012082606710825),(889,3481969),(890,1477290092405784584),(893,76169189653278907144831124),(895,66527433310268),(896,4612194982366664163413),(900,15301517381),(901,12214329375),(902,1531292598487195668),(903,7822122132367738052740),(904,1121528813870391480),(908,15301812329),(916,238045945315336),(917,131951059410985),(919,3837283092686849622024),(922,6641539518845151330325),(924,810733705034899477),(925,72846304058985436350439593),(936,107599010140684363212816420),(939,104090718876363547769908001134404487238250504726179956512883130388),(944,66523205148692),(946,1040457421158785193),(948,12987985065750416711748),(950,9335174030110769184956),(952,810740295393288201),(961,76473819441645366543835308),(963,12819210398),(964,187470893776944),(965,8892375605650314879142),(968,1121523316177813670),(969,1153058409308151977),(990,77380439942792452984569952),(991,1121528814003601508),(998,1585320400517718047),(1002,136354877866071),(1011,57732997103667068974366868),(1012,855785096552554646),(1013,6936804533563372576901),(1014,9187550532977523704007),(1015,3088737),(1016,34156213174255431426113604),(1017,3468379737509561810952),(1018,3579060201952221798408),(1019,12618009843414641926169),(1020,1387155418501259289),(1021,3383639),(1022,3416445),(1023,563012082338471996),(1024,7564052382712138514580),(1025,9335097462319832473764),(1026,1071984270166614182),(1027,1261055728110739476),(1028,544759509646406076895413289100),(1029,549700692145356836058130727057),(1030,99516071190662),(1031,169328347684889),(1032,3121473),(1033,963857191877664901),(1034,3579091736498750930966),(1035,1026920778719633462),(1036,3416405),(1037,508962289740324893),(1038,8560329705973257527465),(1039,8523251547150365376687),(1040,508960090515554321),(1041,2629941),(1042,1337624618223345684),(1043,4612194980716322717732),(1044,194067829268500),(1045,9334908288592877338778),(1046,6936804533563708219540),(1047,1135012122142802076),(1048,1139548157295566941),(1049,9445872508951536042172),(1050,846777897163399315),(1051,959366236432547972),(1052,855785096552300691),(1053,83572547723273),(1054,105015844151461),(1055,3416373),(1056,9445872508949925167261),(1057,6789226077373397647508),(1058,53332018634781),(1059,382843355278901268),(1060,1071983720074371111),(1061,3837377677627759034388),(1062,8781695141206178586793),(1063,616563962926237348230384107670),(1064,229253879201812),(1065,454896551270416425),(1066,3579082728199984545812),(1067,3514709),(1068,1153058409375244457),(1069,12101519022650443505689),(1070,950360688727212182),(1071,616566985905080864282139787361),(1072,139103053660317),(1073,9224371956933029240979),(1074,100615582834820),(1075,1022421581367271574),(1076,563000534983155732),(1077,563003283292266521),(1078,968374535333134468),(1079,117110136283270),(1080,562996686692261913),(1081,42706561121140127448084514153933701292),(1082,176475643224084),(1083,1121498015665127448),(1084,3579091732647842619412),(1085,596758434119240263244606505128),(1086,11843278096073809494024),(1087,229254349103172),(1088,3449161),(1089,193520556818449),(1090,454910295165706260),(1091,1153058409375260841),(1092,633901773084911518939671339176),(1093,76171182117838041390874820),(1094,139100905971886),(1095,3449129),(1096,959382182504931349),(1097,626453277144609765429198618758),(1098,896317493198864519),(1099,235851754487888),(1100,138555311210687),(1101,508960090381525012),(1102,229256563753020),(1103,7342632904285098229892),(1104,208915598770229),(1105,1261037034399662085),(1106,623994323909329235074650570885),(1107,169333179719716),(1108,229256563884092),(1109,828762948898160788),(1110,131957435981998),(1111,9335097462319832735908),(1112,10920981453922841731110),(1113,139100905914525),(1114,71333560125763488272449669),(1115,13134550210373489172521),(1116,141303955292272),(1117,1878069771674361916),(1118,1126024165750956215),(1119,1017933926738911415),(1120,1819487788119498793),(1121,9445872497403442348204),(1122,9187334333253415149718),(1123,1153060608063275196),(1124,1139534965237235890),(1125,1387199400644091929),(1126,1139541011611467950),(1127,16980279383),(1128,4612194980717128286268),(1129,8781695141208258961583),(1130,209463139803204),(1131,1080929888783564884),(1132,1950127363832848409),(1133,846777897163235461),(1134,563003285439946777),(1135,169333179719700),(1136,1040433780786299047),(1137,563000536660877337),(1138,1085494519158849702),(1139,34088887427092),(1140,193521630584924),(1141,1265544484197007380),(1142,9445872513900143747292),(1143,68726724927536),(1144,10920981455571303841800),(1145,12101532530699741241361),(1146,8523224525002509566087),(1147,67103020796430335752716433),(1148,12101532542245754421256),(1149,10920927384338228887560),(1150,3514697),(1151,75264155630646956326723748),(1152,1491031),(1153,8449437547608159715461),(1154,16711868500),(1155,153941761531912),(1156,186923755470933),(1157,12101573076292473503812),(1158,1076461478293684399),(1159,75264155684703895750516887),(1160,828761849185280148),(1161,218254266122244),(1162,68725651185684),(1164,684615869347307573),(1165,1080961229026295973),(1166,828762948898046100),(1167,1017933926738911410),(1168,8855121781692070961176),(1169,75264044833085625088704680),(1170,12101519014403300991001),(1172,139103322218702),(1173,954848893111279751),(1174,9445872506201682968733),(1175,846777897297813668),(1176,1085494517078286505),(1177,1071984270167023814),(1178,2031703),(1179,1040433780048076967),(1180,12101573072442370629640),(1181,12101573072442370629657),(1182,1387155418031357977),(1183,8449437548707872874653),(1184,8560320698774942154901),(1185,66527433310256),(1186,1121496924677243028),(1187,114856513184054455839531061),(1188,217709342736460),(1189,103915996954781),(1190,125355601207437),(1191,7047444454062500708488),(1192,85772108210197),(1193,1787959290313760772),(1194,229256563884124),(1195,3837359667078345834564),(1196,1711436585461653557),(1197,75264524642103917297320087),(1198,186923755413524),(1199,756695457309204614),(1200,12544240884268098887705),(1201,12101573076292473487368),(1202,4169401048307872243732),(1204,1121499673590669476),(1205,207264452165712),(1206,92368640614409),(1207,131404995559591),(1208,3481897),(1210,4612122914322164924436),(1211,117658348167263),(1212,3579051200253008257049),(1213,3449113),(1214,68915560935102388437680260),(1215,279249566853939220),(1216,3394583752915957219336),(1217,16711852118),(1218,3394583752916225695752),(1219,66497856770734981748236428),(1220,16711852087),(1221,3579051193653321211912),(1222,1837530776884428881),(1223,8560320698775009263749),(1224,1585320401255964703),(1225,154485410668564),(1226,270245116378267668),(1227,25993897505195122300600324),(1228,175929444237353),(1229,8892375604550803300525),(1230,1153058409979633848),(1231,15090697706923012333576),(1232,9187550532977523703905),(1233,15089819475306847854613),(1236,1153058409979617464),(1237,1121526065091354820),(1238,1261054626988498963),(1239,596757225156310956348273844374),(1240,846776247694557221),(1241,1080995314088083621),(1243,9187519006128649724039),(1244,61150491679154695724429164440912732168),(1245,1139547611097505976),(1246,66527433293872),(1247,186931808477204),(1248,1121527164602982497),(1249,153934379556886),(1250,1153058409308528824),(1251,1585335794821406800),(1252,1884247),(1253,15680241429891131383856),(1254,8449437547608159789189),(1255,1531279404817883156),(1256,1531276106215890964),(1257,1126026915805282482),(1258,1697914238821498888),(1259,169330495365149),(1260,70126147164355531113824388),(1261,22079807592),(1264,238048294379540),(1265,237502900961340),(1266,175926021529617),(1267,9335137996365948010660),(1268,71335183677961894706487477),(1269,153933305790481),(1270,9335178518314481852525),(1271,222105442885678),(1272,1135039063399170237),(1273,2695489),(1274,13577312605488242360361),(1275,1711436585126035509),(1276,636377653938286083874718392489),(1277,72845344589573134576918664),(1278,1585320401323089951),(1279,8892375604550803497156),(1280,828762948898177174),(1281,70126220762173494038659208),(1282,1139547611097530552),(1283,20737630312),(1284,10920940888539705516040),(1285,8523224525002509721750),(1286,7859141737249454194841),(1287,1008928925903593630),(1288,1139547611097522360),(1289,98967322140813),(1290,846777347407683732),(1291,9335097462319832473769),(1292,175930249560117),(1293,1121523316176773159),(1294,131957436039345),(1295,71335183677961894102401192),(1297,1837521980522930254),(1298,1040457421293019305),(1300,25233924209),(1301,959366236768223379),(1302,9187518997881305768086),(1303,6789217068525815013509),(1304,8560068465856640852101),(1305,3800466176179530096665),(1306,70124486754712069675851909),(1307,544992731194376212),(1308,1261030437329993745),(1309,1531292599292960788),(1310,193520556802065),(1311,131406002446470),(1316,116561924366501),(1319,68010120971497080356036754),(1321,1153060606586691772),(1322,121510263562405),(1325,125355600846953),(1326,16644882519),(1327,9445872508950931742893),(1328,11843278092225183096840),(1329,1531292599561445461),(1330,1648378493358686247),(1331,1491065),(1333,208915598639149),(1335,1022438075987951764),(1336,1261055726500126728),(1337,117106042126360),(1338,66499000473372251483439244),(1339,71939646596753318401589398),(1340,1139547611097129129),(1341,382840057213919257),(1343,8412679160296561352741),(1344,8892402627796626940069),(1345,13577312605488242499632),(1346,3320765255821304053764),(1347,1819630175345106985),(1349,8560118009301034123397),(1350,1153060608667254963),(1351,1884281),(1352,954848886466486293),(1353,71939646596761015184359593),(1354,70126147164364328347664516),(1355,8560329705974398263431),(1358,89464348029142593159110664),(1359,7932928714643804045465),(1360,10330559516384411435016),(1361,116561924366485),(1362,12101960390808498249808),(1363,1121520016099434630),(1364,855785096552554662),(1365,224854221955118),(1366,1441181021038223381),(1368,1878047777884643353),(1370,3837193009700259790856),(1372,1261038133911388179),(1373,30226244885681618611650564),(1374,1387177411485278249),(1375,2140043011473245519876),(1376,12101532530699741241369),(1377,13577312604388730732585),(1378,1441214007326769193),(1379,15054128499942889365598),(1380,1842020078028251140),(1381,1711436585125765173),(1383,1441214007326769197),(1384,1585320400853270605),(1385,56221802922147636644659350),(1386,116561924366473),(1387,193528878342224),(1388,14647097629632178044934),(1389,6004321182859828938078344638955526),(1390,10847144912193042309126),(1391,1837518131829506119),(1393,12101532534548031938567),(1395,8560329705973257527431),(1396,7951437456570546440298380358909958),(1397,1387177408666705956),(1398,217707530518559),(1399,15089896049146306289670),(1401,1085498917339742412),(1402,1085493419445690537),(1403,5192893616968946859784893688610984),(1404,626464157218668824716580651153),(1405,27203708975712865310048287),(1406,1031427681043259561),(1407,1031433178601300070),(1408,99516339626118),(1409,6678405983748827086872),(1410,3023169),(1411,8523224525001905586323),(1412,85768417288277),(1417,8744225120829609377800),(1418,9334881264245931360420),(1419,100615985488004),(1420,1842018978516606982),(1421,824246153117745284),(1422,9150287705672744869909),(1423,68725181227028),(1424,70126220762169095992148113),(1427,24763678768),(1428,508940844431228945),(1429,623994323909329235074583462020),(1430,1914087021606387720),(1431,235852022906965),(1432,76473819441645366543745193),(1433,27204041026120539034501124),(1435,7464543298107294035887320063410245),(1436,9187302802008508194966),(1438,2324487928714646044676),(1439,508939744919584785),(1446,6789226075724599992467)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751257,get4 s2751257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245e58b8a310671 0x1e1c0dd88ff0ead 0x2ca439389171026 0x16ac26582c30656) (w 0x213c48780f10b46 0x14c453c82d511ae 0x107c46783370f86 0x1e3433281d10082)) (q (w 0x17ec3c943378f3a 0x2cb431f4757926a 0x213e344805907ca 0x1d5c3cc843f0f1d) (w 0xcde3328041066e 0x199623f848b0725 0xae419c81a31405 0x1d5e08a810f0016))) (q (q (w 0x19b219bc5b3066d 0x1d3217ec2fd0612 0xd1a184c5bb066e 0x8361818295041a) (w 0x156a19bc3570725 0xd34599478f83aa 0x1fca1a6c389070e 0x2ba21b6c04f06da)) (q (w 0xf844b5460d8c1a 0x40402647999452 0x235e55681ea809b 0x18fc32089710d22) (w 0xd2458948ff8256 0x140453785ef06ca 0x23fa3c1c51d0f06 0x148c56048ff84c2)))) (q (q (q (w 0x17429188fe922f 0xb40108a0291ff 0x243c08a800b14de 0x14c416a8a2d021e) (w 0x1a4c33188d6924f 0x24ec21084b691af 0x23fc46b86a90dae 0x148c02e83e104c2)) (q (w 0x107c493878111ff 0x1d8c247843f0f8e 0x6ea4b3c0b70186 0x7e4501826f1026) (w 0xb5451681d1144a 0x1643c087310a62 0x1f424b5c04b00ba 0x80c2ba878b0f06))) (q (q (w 0x14b42ad878f0ca2 0x1e0445c87df00ba 0x173c20f892712ce 0x24d40618763091e) (w 0x4aa328c309016e 0x1b5c1b2864312d6 0x107c4bb84b7102a 0x1fa3c1c76f01fa)) (q (w 0x14b42ad826d0aea 0xf8c45c87df0e62 0x19443c183d307c2 0x24d421f87c70b9e) (w 0xc240618763091e 0x23a203fc8cf1202 0x1e32184ca290fde 0x5fc57c465180fe))))) (q (q (q (q (w 0x1946328874c8f07 0x1e3e13082650e41 0x233e1698107160d 0xdcc28183cf0091) (w 0x9ee3c3827a8093 0x21ea041c083012d 0x21ee2a983738a4e 0x1d32493c0590e59)) (q (w 0x4b24b3c76f1466 0xc1406188eb91d6 0x25ce20b84e292d7 0x105c19b85c711d9) (w 0x154c4e089ab0ae6 0x269e220874c934b 0x27a24dac05d14e1 0x26ec41986550b46))) (q (q (w 0x26ee299855311da 0x2776395883b03d5 0xe2a4efc27503f1 0xbf24f4c3db07aa) (w 0x297c4618a870456 0xf5422f84650d5a 0x119625b84b5072e 0x12e217ec2fd150d)) (q (w 0xd12238c3db08e2 0x1ab417e833104a6 0x119424e849908e2 0x16c50442fd8ec6) (w 0x9b6136820888cb 0xcb211cc2390401 0x11c61a3834304ba 0x228a23cc6ab08f1)))) (q (q (q (w 0x132c29d405380a6 0x14f40c684e909d6 0x23cc2c581eb0692 0x1e7229dc26300b6) (w 0x1fbc2df46ab95fe 0x230e1f087de8fdf 0x23ce35689ef08e1 0x1e5a4f7c9ef1379)) (q (w 0xe8427147978a3e 0x1f7a1d1c3f50746 0x143c3ec4a098a3e 0x1aee1b586ba9443) (w 0x2aa2513c2610c69 0x13a2518c1d1059a 0x2592519c1b106ba 0x241c48e4a4191fe))) (q (q (w 0x71436b80b70c86 0x19741944907896e 0xca62fc852d0ca2 0x190c34886d705f9) (w 0x174081812b0c82 0xca44d387810f3a 0x1104328860b0cba 0x272449a85f90a5a)) (q (w 0x9844dc896285fb 0x1f443ef832987c2 0x1bcc352897101fe 0x1a944b883288c17) (w 0x117c44443298de6 0x1b441a388e905f2 0x1f7c130860b0d1e 0x1d3402e890105a2)))))) (q (q (q (q (q (w 0xbf449a87810ca2 0x1b224dcc7c71392 0x11044dc48239046 0x120c41b49b9926a) (w 0xb0c0ea888d1126 0x1944168827d0086 0x40c31f812a906f 0x1d3402e879d0c16)) (q (w 0xcac41b860b8f02 0x1740e148379392 0x3fc45c874d04c2 0x182c13e82d10f02) (w 0x27242e78651106e 0x26e417e87c70882 0x24d421f81c3926a 0x182e130858285fb))) (q (q (w 0x269241bc5731265 0x32c09348938bf2 0x26962918a829267 0x1e7a039c39f00e5) (w 0x23421cfc7a50b6e 0x22541bb4a4388e6 0x13fc1638573085a 0x2c142c34a4589fa)) (q (w 0x292e2d9879e948f 0x23f409581bf070d 0x6fe38387050c86 0x16cc526c4330f75) (w 0x295e2d987ba94a3 0x2966545806b03f1 0x287a52fc34f09a5 0x140a534c4e50442)))) (q (q (q (w 0x2ad2470c4cb11c2 0x17da185c2590616 0x840fa45f78c0e 0x13ea536c1ab09ce) (w 0x2cc253ec4cb0a52 0x118c1c54a878a5e 0xa1408980b49513 0x180c2d04a9987fe)) (q (w 0x14ee1f2853a8c07 0x154633786e70aa1 0x29da337c52909cd 0x80c0ea86870496) (w 0x2a6e18383408dcf 0x210a0cdc36b0335 0x4ac09680f1016e 0xb542988a029553))) (q (q (w 0xe341d0857a9407 0x15bc034800a8743 0x233c16981d103ee 0xba441e88728adf) (w 0x1e1415382a90bda 0x12d436587fb0846 0xb0c22f878712ee 0x108e4e085c30b82)) (q (w 0x171427888990c3d 0x1dc43f944f18572 0xb0c168887712ee 0x3c41b289b909e2) (w 0x270403e80ad0722 0xabc02283770792 0x1dd2278c793021e 0x13c439f87850002))))) (q (q (q (q (w 0x3c41b284230f26 0x1f405683bf087e 0xf244e08363083a 0x1141bb838d000e) (w 0x43c22080af014a 0x2b629989d880fb 0x13a2211c55308f5 0x2fc56c44f18aba)) (q (w 0x15ee25084b2817f 0xd122f6cb271505 0x98449d86cb93e6 0x1fce06588848ee3) (w 0x21fa2a2c5450ba5 0x19e42ea46b58d6a 0x21ce41f81988cf3 0xd1a43bc2610429))) (q (q (w 0xf1c1bb487f84ca 0x202e08c880a878f 0x15124dcc4670bad 0x91c2bc454588ea) (w 0x2a82123c4ff09f6 0x11ac25949d980ba 0x27ce437841c8967 0x27f41cb83671511)) (q (w 0xe4a1cbc49f0fee 0x132c1b885af08b6 0x4ac0ef812c8fef 0xa7c17984e883bf) (w 0x28ac1fd82f485e7 0x195c56e819e9513 0x3dc30486150c92 0x4ac01b80150206)))) (q (q (q (w 0x17436181eb025a 0x302081c2610a46 0x9144b183bb006a 0xd3c234846107c2) (w 0x3062db87ba806b 0xc342ed88111331 0x2ec0c981ac848b 0xeee23587e4835b)) (q (w 0x1fc4e446098082 0x110421a874d0f76 0x10f43a646498f1a 0x10406587bb0caf) (w 0x19263c686490f5a 0x302408c53913bd 0x2a863d689df886a 0x1f9a556cb171671))) (q (q (w 0x49448680b70b72 0x1b5c1b286430a02 0x9f41f18883102a 0xf403e800a955f) (w 0x9a448681f90a02 0x10fc3e382db0412 0x9f421a8a2d0a62 0x1f63ce878d03a2)) (q (w 0x1b5c40888c3096d 0x494005864300c2 0xba441680b701b6 0x2abc398807d040e) (w 0x74416d85310f76 0x1e345188a2d01e2 0x1e74556843512ee 0x162203ec43f0f8e))))))) (q (q (q (q (q (q (w 0x14541f088150db6 0x1cc412882750fbe 0x1f4025805903f2 0x2ab40e880f112ee) (w 0x10fc3e3879d145a 0xb6c29884350f76 0x26243f1407d8f1a 0x2a843ec807d024b)) (q (w 0x6a40d381a10fa2 0x19d43a6878d0f5a 0x10fc3e3407d8fc6 0x18fc19c867a8343) (w 0x14095841f023a 0x14740db8001000e 0xa7c10f818d099e 0x3c43c0805d0536))) (q (q (w 0x187c00541b78e9a 0x8243f382ed0086 0x132c4e0890d0b72 0x87c0db87d10362) (w 0xa7c151891d0536 0x4963f181250f3a 0x148c4cc826110f9 0x4943e387110fbe)) (q (w 0xa7c02e82f9031a 0x4963c0874d0fc6 0x4940dbc9df0fb1 0x18cc40341258fc6) (w 0x9a60de81d70f3a 0x9a44808b17058d 0x26aa134c78100ba 0x1f443ef89c10b1a)))) (q (q (q (w 0x141428e85230b8a 0xa8414e800b04d2 0x2dc06d80eb0836 0x10fc3e38781031a) (w 0x2402134c4350f76 0x9f4480429d85a2 0x10d43dd829d054e 0x1d344ef87d904d2)) (q (w 0x6560ca81ea84d3 0x1e72237c46f0971 0x148c1f080b9120e 0x1f1c3c0805d0fbe) (w 0x19641bc8ada8173 0x25c436b8397096e 0x18fc32187fb0b76 0x29c43fa836d0c72))) (q (q (w 0x17405c8a110fca 0x3f43e387d90f02 0x9a43b78977053a 0x10d43e387bb13be) (w 0x2e63a6818d087e 0x1d8a134c371106d 0x166214ec731130e 0xde610182190446)) (q (w 0x19d403e81250171 0x1f63d687e30f1a 0x2e601684df0371 0x123c3f283071139) (w 0x49622f896b0ec6 0x23aa1cbc8ff10ed 0x22e40994589860e 0x25942c487630fca))))) (q (q (q (q (w 0x26ac3ec836b12d6 0x6e40d982030446 0x2dc01484190836 0x10fc3e3828b031a) (w 0x1d3402e84350f76 0x14cc1bc41338f02 0x1f942c488ff0fbe 0x6344b58763125a)) (q (w 0xde610f822300ba 0x494195868b1431 0x138c45c8a6f10ce 0xde42e185c11482) (w 0xdac4b3879d162e 0x6344d587d90b76 0x1d3402e84350f76 0x1a4c191436b8446))) (q (q (w 0x1aec0bf86a90e62 0x16663a6851112ce 0x17063fa8365136d 0x2c4e9876f0162) (w 0x2bcc0a3845b0286 0x18142cc87d91342 0x1f1c14585cf060e 0xe5a058c74d00ba)) (q (w 0x1f1c05888b90a46 0x1d3402e896b0ec6 0x2c2e0876e8163 0x1f7c57981470286) (w 0x17142c482e111fe 0x24b41bc87e51342 0xd5c0b281630162 0x104c20b80b909b6)))) (q (q (q (w 0x87c110836b0692 0x1f1c14581b30446 0x4cc21a87bb087e 0x1740c6896b0ec6) (w 0xc8a058c7810e9a 0xfb404b40b994c2 0x2e4398817f010e 0x217c3ec851112ce)) (q (w 0xfe427185550726 0x1d3402e841d14de 0x1dba0a1c53306ba 0x29c439882218926) (w 0x1a2c31d83930646 0x50c0928481091a 0x162418388ff0fbe 0x25ac3b187c70b9e))) (q (q (w 0xe5a0a1c74d00ba 0x195402e87df0c52 0x50c3f2848f0ca2 0xa2c058801f004a) (w 0x10d43dd843f0f8e 0x6344b587630266 0x2c63c0874d00ba 0x58c1fc817f029d)) (q (w 0x8820a1c41d02ca 0x123431d839314e2 0x1cc40a181250902 0x1bb418387df0172) (w 0x87c003801f005a 0x6e428e87e5040a 0x1f444a681c3036a 0x6344b587630162)))))) (q (q (q (q (q (w 0x10d43dd843f0516 0x4cc3c0874d00ba 0x27c1e280948163 0x2e629989fe812b) (w 0x592058c0b10fc5 0xc1c2ef413382fa 0x5f61308a9a8287 0x2c63f184410161)) (q (w 0x66a0dac70b0285 0x11043f1419b893e 0x1e743c981b68387 0x12741ea8814836f) (w 0x6de4c481b68443 0x10d43dd86511391 0x12bc2be86050516 0x2c40e181b70342))) (q (q (w 0xb863d687e300fa 0x7445168a8b162d 0x1f642dd879d05aa 0x1f7c29c87bb0b6e) (w 0xc1c1a38251086a 0x20fc34582e11172 0x1f8c03e80b1036e 0x19243f241b78f5a)) (q (w 0xa2c1478293060e 0x1f8c03e81b7031a 0x19440cd87d8836f 0x22e43a6828b01fa) (w 0x260c2fd87c70b9e 0x10fc0cd87c685c3 0x24021b5c5390fbe 0x19443ec836b110e)))) (q (q (q (w 0xb8421a87bb01fa 0x2c43f1874d0516 0x1352170c76f0386 0x240451287d10a2a) (w 0x205436683650db2 0x127c0cd87d9096e 0x66e1f0874d01fa 0x1eea1b5c8970dbd)) (q (w 0x1dbc0c684350336 0x1cec4e4419b8fca 0x82c46288130376 0x244c0a1832b15da) (w 0x26541b680bb018e 0x10d43dd897701fa 0x66c3ef81b505aa 0x1dbc3a6828b031a))) (q (q (w 0xb840d087e5060e 0x6dc0e180b10fc6 0x1e0203ec7ad00fa 0x288429284cb152e) (w 0x6ac00540b18a0a 0x2c629280b10f02 0x74410482f10595 0x44c2a182850c3e)) (q (w 0x132c3c081a514ce 0x288450480b10a4a 0x1f43d685bf0a0a 0x1e043b0807c8287) (w 0x1e320cdc0b70352 0x18940c680b70526 0x1d340cd81430e0e 0x1eb20cdc7ad086e))))) (q (q (q (q (w 0x1e643ef41b5886e 0x70e0ba8a66836f 0xf6c22580a11509 0x2c027805507aa) (w 0xdd41c283810726 0xd24218836506e2 0x1f1c1ab8a8f005a 0xfdc0da874d0866)) (q (w 0x1e32050c07d0f5a 0x17842d7829b051e 0x12dc12883d30b42 0x63417c89bd036e) (w 0x166c540826c8537 0xcdc1e683c1036e 0xa6c2fa85c90b8e 0x1c1c38286250da6))) (q (q (w 0x1f1c03e83f70286 0x105c27084db0866 0x1e02136c4970f5a 0xa6e12882750c6a) (w 0xa6c25b83d30c05 0x125c39887c7031a 0x34427085bd036e 0x1b4c3e384970692)) (q (w 0x50c38387050cc6 0x34439880a104da 0x1f1c03e81b50e9a 0x2863d683490866) (w 0x24dc5798287123d 0x2d2136c8e509f6 0xe4c43181470b4e 0x1d8c136842906e2)))) (q (q (q (w 0x6943c682930186 0x2c429287810352 0x23f40508a211412 0x50c38387050c4a) (w 0x63426d8357082e 0x6d43a6819b07ee 0x1bf2050c7ad00fa 0x154c3f2814312aa)) (q (w 0x66c30b845f0a7a 0x4aa058c7ad0142 0x2a3a01bc04f006e 0x1f405080b10d32) (w 0x2c418487de8163 0x66c050861708be 0x1eb421987c700fa 0x5c0518aba8143))) (q (q (w 0x1d840e383850256 0x10c43c0836500ba 0xf6c3ef84970a6a 0x1b4c25c88e9096a) (w 0x1c14321866311fa 0xfdc0c681430e0e 0x1f40da874d099e 0x117c28284330f8e)) (q (w 0x1eb405084df0c2e 0x1740df40178336 0x1e0451483e1092e 0x149c29587df036e) (w 0x5c3ec40a38a0a 0x1d341fb80a10146 0x10cc3e3807d036a 0x16c403e40178f5a)))))))) (q (q (q (q (q (q (q (w 0x1f42da86aa8143 0x2c60508017085a 0x28c095862d09fd 0x2c43c0852500ba) (w 0x10b405087d90996 0x10cc3e3801701e2 0x1f40c681b50e9a 0xe4a00bc7ad07ee)) (q (w 0x1bf2050c48d0902 0x28e02e85bf024a 0x1d32058c4330f8d 0x2d620f84370002) (w 0x43a680e314cd 0x5c3c0841f0372 0x185a071c7ad00fa 0x1e3421b874d0146))) (q (q (w 0x38c0168029016a 0x5c52d8781031a 0x1eb405887ad00fa 0x203c068829c8147) (w 0x1c1c382862511fa 0x1e340dd821f0b7e 0xb41a48a8f08b2 0x2c1428ad28163)) (q (w 0x10c4101820506ea 0x74422c84ad0376 0x16d43ce8a8f0162 0xe341c783a90386) (w 0x1d3438c83630f8e 0xfdc21b8433082e 0x5c051841b005a 0x1072058c7ad00fa)))) (q (q (q (w 0xc1c3b187e5091e 0xa4c147880f016e 0x1e342df87070c4a 0xfdc0c68459016b) (w 0x2d2071ca67151e 0x299c0718175034e 0x10dc3a683f7031a 0x5c05180b10e32)) (q (w 0x56a00bc7ad00fa 0x18d2051c0a50156 0x5c52b40ab8a4a 0xbac0b2401780fa) (w 0xe541aa407d82ba 0x2d6265866e8163 0x38e26587ed14f9 0x1ab431b83d10cf9))) (q (q (w 0x12e44c883db07aa 0x1a4436b84d1041e 0x18ec32086430ffa 0x29ac2a6412588d6) (w 0xf544a48a630ba6 0x1b9423583db07c2 0xd120a1c7fd1032 0x1b5c349820f15da)) (q (w 0x13441e881430972 0x27a20a1c46b0ffa 0x50c36684b91322 0x270c07c861505de) (w 0x4942ce89ad0116 0xdac52f412588d6 0x152a0a1c50707c2 0xfcc2ac414787e6))))) (q (q (q (q (w 0x1b9c4568a768337 0x11dc12241b5885a 0x2ce05982f4836f 0x6e6291825b0b15) (w 0x29f427e8047078d 0x1732023c5290996 0x70e17a85af08b6 0x244a0e3c5550d31)) (q (w 0x12e210fc055009e 0x77c56042458fde 0x10c2026c05d009a 0x283a0efc5ad057e) (w 0x149c134425b871a 0x17e02f808284d3 0x2a5a041c17f1015 0xb1a136c4cb0a56))) (q (q (w 0x29d2143c2850226 0xd7430b429b8902 0xb861db8636853b 0x15e2175c3d50f99) (w 0x14ac50b43558496 0xea41b0436b8996 0x20644ae436d804e 0xba410d823c86f3)) (q (w 0x14c451a89448437 0x8f60d381d1059a 0x1eea1cac5250b7d 0x30c3aa4397926a) (w 0x2cf21dbc7850e7e 0x9641e0c0f301f2 0x1a4c32183470256 0x14941ca86ff0e0e)))) (q (q (q (w 0x3cc07c8912878b 0xcd41978612882f 0x100620084aa8853 0x9f415382bb0679) (w 0x120612582ca88b3 0x13fa249c1d511a6 0xffc00484cb147e 0xba415b82a6893f)) (q (w 0x2a5427344ab84fa 0x132c1a587e9053e 0xffc1fd85a5000e 0x127c27e40af815e) (w 0x132c05480af0956 0xf2408983768153 0x2427f84fd0596 0x9f405485af05e2))) (q (q (w 0xa844a040098996 0x116406d80a50fd2 0xbd417682f10012 0x9f426580a90b5e) (w 0x1df40db87da8013 0x2502054c7a90ebe 0x139411282ab01b6 0x132c0ea8209035e)) (q (w 0xd52057c00904fa 0x82415084e50aae 0x29424982cb058e 0x13fc1e4800904fa) (w 0x6de26580af09fa 0x6bc27282250555 0xb440898396844b 0x894104890d0926)))))) (q (q (q (q (q (w 0x2405784fd036e 0x240a004c27d0996 0x892057c1b11282 0x9f426581af1282) (w 0x8961688396836f 0x132c0eb84ff112a 0xbd6004800b04fa 0x132c17a8225015d)) (q (w 0x27fc1c940af84fa 0xbc42d783f9066e 0x13e41bb80450596 0x150c4cd820904fa) (w 0x8962b980af0996 0x75c17ac1b10015 0xfe64c7800a8793 0x13fc1e4c1d70792))) (q (q (w 0x2bc2658009044a 0x2c0d883f8844b 0x132c1e484fc87f3 0x22b21e4c0af0012) (w 0x75c27f80450926 0x2413e84cb07f2 0xf2411283c9015e 0x132c00483f8815f)) (q (w 0x14944ea8394844b 0xdd457343c980ba 0xc542b9856687f3 0xd6c15584e50726) (w 0x132c005802b094e 0xc5417a84e6862b 0x7540db8209123e 0x2413e84ff09f6)))) (q (q (q (w 0x132c05783f9044a 0x1e2c2f2856685eb 0xff410485af03aa 0xd6c1558393123e) (w 0x6c427384e51282 0x2413e81b70016 0xdc426583f9044a 0x1732004c0af05ea)) (q (w 0x2be1c782f10aba 0x1f7a0dbc2a11531 0x2322112c0090a4e 0xd6c27842f587fa) (w 0x1d3218ac1b10726 0xe121fdc7810792 0x1df4130805d0d96 0x11661a483fb0e92))) (q (q (w 0x1c6a04ec3f10139 0x1c821f8c7370a76 0x25b41c383e5144e 0x23f4379809d07e2) (w 0x1c1c38287030cc6 0x12442fb87e30b7e 0x82419e8249029a 0xa7c150883d0672)) (q (w 0x1164274818d035e 0x1574036832b05e2 0xe4c16782cb0b5e 0x2c143811307fe) (w 0x9f426582f5062a 0x149c29585290a0a 0xdd400484f506ca 0x21fa036c22506e2))))) (q (q (q (q (w 0x2760c68a3905c6 0x20ec124c9db070d 0x25b4124429f87ca 0x9261f2829f0e6e) (w 0x190c331809d03d5 0xf941c386a90d26 0x1d243be892704c6 0xba04ec27d0492)) (q (w 0x2bc2d7424981ca 0x2c08983ff0596 0x63427482270492 0x1c1c1a4866303d6) (w 0x20ec13085bf0792 0x27439687210e36 0x141413e84cb00de 0xdd41b2852b0a52))) (q (q (w 0x1be004852709ea 0xcf42d781450b99 0x132c08983ff01ae 0x1dc43e1414584fa) (w 0x121c37f87490efa 0xe3c1958339029e 0x234049824e829f 0xeac0a783111012)) (q (w 0xbe418c894b0626 0x39412482ab09d2 0x51400581b106b6 0x9f4265806f00f6) (w 0xd9429585290a0a 0xdd400484f509e6 0x2a43f0406f871e 0x1bf4454874a811b)))) (q (q (q (w 0x2a629e85bf146e 0x49c3a5830d1605 0x1c1c32180b70152 0x14f4155808d0b7e) (w 0x6c41ad84e905e6 0x44c217800b0b5e 0x132c16182cb01e2 0x14ac294850504fa)) (q (w 0xdd400484f50a4e 0x1be112806d00de 0x132c05784250b5d 0x13a2054c06f04fa) (w 0x16ba0a2c1b106b6 0x51400583ff1132 0xdd413e84cb0152 0x1be037806d071e))) (q (q (w 0xacc01589f109d1 0xa1c44f81b11206 0x13d4293827d0996 0x2c7459f40a98012) (w 0x61437f87490e5a 0x1c1447e8380828b 0x9842c2414f8b7e 0x53c3a4877d163a)) (q (w 0xc640a284c907a6 0xcac30082f90f0e 0x1c7c4b683c4828b 0x27439687210e36) (w 0xce4193815d0312 0x27617c8449028a 0xb2a0a2c2971331 0x114c22a809d085a))))))) (q (q (q (q (q (q (w 0xac2d782ab08b6 0x247c1fe834906da 0x340d8839309d2 0x149c282827d0996) (w 0x13d41b2852b0a52 0x1bc11283710012 0x6dc274409d80da 0x2c1b083ff0fee)) (q (w 0xdd413e84cb013a 0x276036806f0152 0x174a054c37b0259 0x1dfc3a7814f88ee) (w 0xfec054862e82bb 0x1c1447e87070c86 0x53c58140a98b7e 0x574054814f8e96))) (q (q (w 0x2342df86fd0ffa 0x53a054c0b701ae 0x1bf43fe815d0ec2 0x2c072808d0b7e) (w 0x27c415580b70152 0x1bc04e853d09ba 0x14ac294850504fa 0xdd400483650a4e)) (q (w 0xa1c005406d80da 0x23622b82cf00df 0x84c0cf864d0161 0xd04055862f0032) (w 0x1c14349866311fa 0x9841e485bf0e0e 0xa2c08982cb0656 0x17543d5409d84fa)))) (q (q (q (w 0x112c0cf83150426 0x1a5c34d86670c9e 0x18bc05883dd07ae 0x1ff447e853d0156) (w 0x1bf438284e90cc6 0xf242df83490e0e 0xa2c26584cf04c2 0x27400581b1001a)) (q (w 0x1b43b9873d0f52 0xdd41b88225011a 0x14ac2948505099e 0x1b600484f506ca) (w 0x115c1678b4d113d 0x198c31a408d84fa 0x16fc3ba873f0e0e 0xf243db409d8b66))) (q (q (w 0xe5a054c7750e7e 0x1b6004806d0a52 0x2c6a072c5b30fb5 0x6bc19c82cb008a) (w 0x3920a7c27d0362 0x1ed400485270a52 0x24d2072c0090a4e 0x160a0aec0090a52)) (q (w 0x1a5c29e869514ca 0x641eb80b109d2 0x1b1c31a862f031a 0x1c0c33188fd0de6) (w 0xd242df87070e0a 0x1cfc3db80a904c2 0x13b4267815d0eea 0x14ac29485050996))))) (q (q (q (q (w 0x234036840506ca 0x66072800909ea 0x28cc22983ab0725 0x53c0a6408d853a) (w 0x2bc20e84e9091a 0xb2c3fb845b06ae 0x2c0898a2b1512 0xfdc43785af011a)) (q (w 0x1b400c837506e2 0x2413e84cb09ea 0x107424585cc8033 0x1b622d83f706ae) (w 0xc7c2af848f0bed 0x12a447085cd029a 0x10cc0368393079a 0x28ac544843108b6))) (q (q (w 0x2429485270226 0x9f41fb85af0032 0xeac4f8406d8996 0x6c451982ab0bc6) (w 0xf341aa408d853a 0x75c21885030596 0x3ac04640a98236 0x2c06d806c811b)) (q (w 0xfdc2d780a9011a 0x24293827d0996 0x754240406d8032 0x6413e820911c2) (w 0x17341c88578811b 0x1ed44da877a8153 0x1dd447887b4815f 0x3960d785608163)))) (q (q (q (w 0x53639b860b0e8d 0x24294806d072d 0x53e08588f480db 0x2a620aec11b11e9) (w 0x252a0c2c3ff0386 0xaac28182cb0496 0x78c0c681bd0eaa 0x1ee439f809d0d8e)) (q (w 0x9842d9827d030a 0x28a438386630d26 0x6164e1873e813b 0x16cc04e80f10226) (w 0x27651487070c86 0x27416781071239 0x2429585050996 0x2a04ec2250032))) (q (q (w 0x115c167814f829e 0x46c0c2419f84fa 0xbe44cc418581e2 0x61400581b10556) (w 0x190c34985b304fa 0x67c1128a290e0e 0x11dc35a4185813a 0x1b1c4a5874b0e66)) (q (w 0xcac16581bd03aa 0x132c15582f90682 0x6be3fe826104fa 0x6de28183550595) (w 0x2c02581bd0092 0x6340d881eb03ca 0x149c282827d0996 0x232024c0190012)))))) (q (q (q (q (q (w 0x6ba0e1c3130632 0x2740cf81850092 0x1c1c37e86930cc6 0x12611282611452) (w 0x1e0204ec1c30555 0x12400481858a56 0x28a439487068093 0x1dcc0cf873d00ba)) (q (w 0x3c4004852b00da 0x6bc0898a4a835f 0x63404e41af80da 0x198c0f186350ea6) (w 0x1cf451487070d26 0x9840d7891d059e 0x9f402487730f56 0x14ac112806d0a0a))) (q (q (w 0x17443f240498012 0x15ac19585830682 0x1b1c0de85030596 0x198c349826104fa) (w 0x1bcc37e88190e0e 0xd0204ec5bf0e06 0x15ac19585830ba2 0x2c0c0eb85030596)) (q (w 0x9f404e874b0e1a 0x1c1c3498261016e 0x1c0c37986fd1032 0x67a04ec7ad0b7e) (w 0x2743c041af81aa 0x1b400c85050996 0x6bc004852b044a 0x28dc39b409d8092)))) (q (q (q (w 0x3c451b41c381e2 0x46c3868b02844f 0x2064113873f0e96 0x2dc2d985bf0dfa) (w 0x1740948a288493 0x3c40e182490e7a 0x12405b81af013a 0x1b4004852b0a0a)) (q (w 0xa840b44049844a 0x247204ec27d031a 0x115c1678865035e 0x2429487e28253) (w 0x2c52024c04902d3 0x8220d7c1d50576 0x52c274855f1056 0xa94580802b0572))) (q (q (w 0x140c2bb888d0556 0x2c0d88315035e 0x132c17a811b0232 0x6be024801904fa) (w 0x70e39e80410e7d 0x984055831d1361 0x10406287b50eaa 0x40c3cf40c5816e)) (q (w 0x133c11380c50f4e 0x198c321827d0516 0x3160e185bf0e0e 0x40e3b980410ee9) (w 0x67c0d780c5818a 0x14ac293850509da 0x5a4024806d0012 0x44c08380c4833f))))) (q (q (q (q (w 0x149c28284ed033e 0x12403680090a56 0x294c07240c582d2 0x129404683930636) (w 0x10c422485c9097a 0x111c17a83ff0b5e 0x6403680c50252 0x9f402480090a52)) (q (w 0x75c0db40e58996 0x111c17a83150016 0x6403680c50252 0x12400485270a52) (w 0x41e07284cb04fa 0x17d20cfc60b0fbd 0x1e020d7c5f10982 0x22340d7853d033e))) (q (q (w 0x10c42d2856b0aee 0x12942df87030de6 0x3140948447020e 0x149c294806d0092) (w 0x2429585050032 0x1cac0f4419f82d2 0xfac04c41b79076 0x1a243904225810e)) (q (w 0x52c11281b70e6e 0x2c04011801d05ee 0xadc0468279016e 0x6c4159855f0556) (w 0x75c446800b035e 0x67c28181bd03aa 0x16fc38386430cc6 0xbd425284310b4a)))) (q (q (q (w 0x5a40628129088e 0x14a4295801900da 0x12400485050a4e 0x41c07284cb04fa) (w 0x14a403681290892 0x4dc3a740098012 0x1d7200cc7730efe 0x8e3d387dd026e)) (q (w 0x26aa024ca070521 0x2692036c3ad0752 0x20ec49089390d46 0x26cc04c408d8e8e) (w 0x2362b58737011a 0x18da062c2831079 0xd0c2ed822f0732 0x39610784d1068e))) (q (q (w 0x154c34c8a550845 0x38e29480e2820f 0x4a63d689f30f19 0x1ca0a5c14102ed) (w 0x61c06e4073842e 0x5a6293883681bb 0xe820bbc51911f1 0xd9c110419f874e)) (q (w 0x15e12f8056835f 0xf120d8c51d0651 0x32c42841b780ba 0x85e0ee853a841f) (w 0x2272110c50f0f29 0x2a52112c307080e 0x89e26587650352 0x2b42124c44d0bad))))))))) (q (q (q (q (q (q (q (q (w 0x153c093424f87b6 0x267c02a804f12a6 0x118423589490716 0x2c6455c426388d2) (w 0x267c02a804f05de 0xa5e10f8668809f 0x16ac1418af50411 0xa8628a82d8853f)) (q (w 0xaae412851d1539 0x2912159c377048d 0x164c4a542b983a2 0xb664be82a71026) (w 0x211a06ec45f01b9 0x44437d42e3831a 0xa041ff833d0292 0xe2c4c6846e8223))) (q (q (w 0x526563849d0932 0x18c2177c59d15d9 0x1bd405a42f186ce 0x18d40de818d0f22) (w 0x174440888f03d2 0xc461868a4285e7 0x15ac4fa82f30de1 0x148c13083e11382)) (q (w 0x414366824e862b 0xf541b489568637 0x1e603c8272864f 0x4aa139c4730971) (w 0x252410f812d1346 0x93c17589ad0716 0x39425c43299322 0x6e2072c473061a)))) (q (q (q (w 0x1da413141b98a8e 0xd06167891c867b 0x28321a1c3630839 0x2a167c27d059e) (w 0xb221b3c0e701b2 0x159a01fc03f007a 0x132c05a84e506ae 0xbd21abc1b30a52)) (q (w 0x41c47642898512 0x26ea17ac36b150e 0xb41f74369820e 0x13941a482e286d7) (w 0xe06523834685c7 0x258a0a0c1411001 0x15ac1f08523166e 0xe5e29484cb1342))) (q (q (w 0xae21ccc89306d1 0x14a42a182d5053e 0x5c272429f8996 0xe8629484cb0573) (w 0x11121d4c4010725 0x2c1ae8393123e 0x155c2aa82090752 0x15cc2a184af0742)) (q (w 0x47c29484cb1342 0xe86004878d11ba 0xcac215853d0571 0x75c4db80450596) (w 0x14a426583070742 0x75e004878d11ba 0x23740eb80170169 0xae20ebc0090f1a))))) (q (q (q (q (w 0x75c14182090aae 0x237429484cb0a86 0x1eb20ebc0090f1a 0x4cc3b142b9934e) (w 0x1b341d289fd0ede 0xd24016823b06c2 0x138c272837314d2 0x268416b89c50b1a)) (q (w 0x4dc20284cb0a52 0xc1c2358869016e 0x4ce3a680090f1a 0xb2e3f281d70e99) (w 0x4cc165843d0f75 0x1f9414f81d70572 0x75e18a87748267 0xb5c15cc6051389))) (q (q (w 0x4cc25789a7088a 0xdce4878a2c8597 0x80c26580a90c3d 0xe860048357040a) (w 0xe8400588ad136d 0x47c22283570406 0x12bc00483730596 0x4cc29484cb1342)) (q (w 0xd5e2b38a1e8597 0x124c595838d0af1 0xfe40ba800b050a 0x132c4d082cb086a) (w 0x1e9a142c1330a52 0x1dfa165c7dd11ba 0xb2c3c788ef062a 0x9341b28099011a)))) (q (q (q (w 0x10d42bc8247143a 0xe8c03689a1087a 0x132c29484af071a 0x7c4d5853d0266) (w 0xa141ad80b50356 0xe3415980090f1a 0x1409985290996 0xf3c2bc406d850a)) (q (w 0x23629484cb1342 0x262165c3c307e9 0x132c4d082cb011a 0x27da046c4af0a52) (w 0x1f943d6846b11aa 0xd2425384e50a7a 0x1e34036888b114a 0x4cc29484cb0012))) (q (q (w 0x1b61428005000e 0x74451281b506e5 0x4ce29484cb05aa 0x161a0dac96f0369) (w 0xd1434786f307c2 0x109c3c786870656 0x9e4142c9d3011a 0x1394401853d0bba)) (q (w 0x15ac2538021004e 0x11141fc89c51342 0x2416e8007095e 0x132c294806d0266) (w 0x7c48d82848597 0x14f42af85dd1426 0x77c16589ab016a 0x7541c683cd05ba)))))) (q (q (q (q (q (w 0x11140da84ff048e 0x26842b584af138a 0x4cc03685290996 0x2b5c2f941b58012) (w 0x1bdc369838105f2 0x1e3c1f081df8b0e 0x7c48d808d811a 0x26ac05a853d1426)) (q (w 0x2416e89a10ad6 0x132c294806d0266 0x14f413c808c850b 0x8401384e51006) (w 0x16941ff8285094e 0xf3421882dd0b86 0x91c0ea82bb071a 0x1b44d0856b09fe))) (q (q (w 0xfe40da80090266 0x1e02013c5290996 0x170c1f081df04c2 0x14f42ae83930b8e) (w 0xdc44568203143e 0x132c4d0856b004e 0x24099806d0a52 0xc540e14027836a)) (q (w 0x1b409980270206 0x1eea013c79d0fbe 0x10f4046c7ad0082 0x9e3ce806d004e) (w 0x1cfc3da813303ad 0x10d4004806d0ca2 0x9e3ce80270882 0x9c2fc8a790731)))) (q (q (q (w 0x1db2013c79d00da 0x1b60048a7910f6 0x1dcc3d386b10e45 0xe3400282b2836b) (w 0x2d444582230366 0x75e29484cb1356 0x228429182f30e25 0x1f043a087c504c2)) (q (w 0x1e3421e84390eee 0x77e00489ab0a7a 0x148c04c884f0e4d 0x1d043d083a30196) (w 0x93421c87770f82 0x22f4104824111a6 0x15741c985c707fa 0x284c3c6843d0996))) (q (q (w 0x88c0d9801f086a 0x14a405a80091356 0x77e0ef837106ca 0x1c9c065852300ad) (w 0x1ddc3e087410f42 0x1a741e780990872 0x13ec0ea891b048e 0x10d400f81df09fe)) (q (w 0x63450982230366 0x1e3426589ab016a 0x7e294843d0012 0x1b1a02bc35b0725) (w 0xd9427f81bd0b2e 0x1742918623070a 0x1d043d082610196 0x10e421a87770f82))))) (q (q (q (q (w 0x7c1a485290996 0x9c004878d087a 0x1944302401f8f3a 0x17ec3d741df8f5e) (w 0x1ac401142418ca2 0x202409b871d0032 0x131c26081b502f2 0xafc15e8099138a)) (q (w 0x274c29e821d056a 0x84054840309ca 0x2a8c1028007005a 0xf0c1e783571656) (w 0x7541c68391079a 0x14a426584ff048e 0x75c1b683490f1a 0xd5a00cc43f0012))) (q (q (w 0x22b41018a1f074e 0x14a426581d70032 0x14f447740198012 0x132c4568203143e) (w 0x1ddc130878d0a52 0x16ba011c7e50f82 0xc9405487a10826 0x222c1ab8349040a)) (q (w 0x91c0ea82b5071a 0x18143de802309fe 0x13b407180190e82 0x1f9429484cb099e) (w 0x9c00f80090f1a 0x286c1c240198f3a 0x2ac432d86a10162 0x1ed43ba852300ba)))) (q (q (q (w 0xb5c22182b88047 0x1eba00cc79d0032 0x110c22087ad0082 0x171c2e48a4e8133) (w 0x1884003816302ca 0x1d5455183610912 0x8c17c830514a6 0x8e3cf834906da)) (q (w 0x8c05a818d0429 0x1e7c065805d0a46 0x1cfc3d78261087e 0x194412087b50eea) (w 0x1e3400f80190132 0x663ce80270012 0x154c4dd897300d9 0x7e29484cb0bf2))) (q (q (w 0x19dc32089b50e99 0x8e3dd88a70f02 0x8c3b387350cf1 0x5a2011c78d060e) (w 0x11f40a583930796 0x2662e5834a80db 0x12ec036817b092a 0x1b600484cb0986)) (q (w 0x1e3418387390cf1 0x2c60c0807c8153 0x1cf43b9805d12d5 0x1b405880a90ea6) (w 0x110c21c80230672 0x284c01482090f8e 0x2e429e8557031a 0x1e344d580b5015a))))))) (q (q (q (q (q (q (w 0x132c29485430012 0x8e0d0801f0fca 0xa6272836b15ed 0x12fc262858f008d) (w 0x262036c5ff0872 0xf3427f8393056e 0x132402383c702f6 0x2429484cb00fa)) (q (w 0x25b40964047800a 0x1d3406586730c76 0xbe40bd81890f5a 0x944477407d8f1a) (w 0x172c02b85730b3e 0x15e004878d0a52 0xadc1c88aa70f21 0x15c4e982f70806))) (q (q (w 0x110c00f804700fa 0x2a8c29e836d0e22 0xd8400280070506 0x824059806d0aaa) (w 0x242ff80290aae 0x132c21c85290a86 0x172c22889d2800b 0x22f4176815a808f)) (q (w 0x130c0238403092a 0xa0c00380b3000a 0x15541048aa306c2 0x17fc1b680290aae) (w 0x14a42a180090872 0x1f943e3801f0996 0x6401181a1003e 0x4ca002c0270f3a)))) (q (q (q (w 0x163ce8005053e 0x16ac40e842d06e5 0x74416a82c30592 0x32c4bf40198a62) (w 0x9443a687ad01e2 0x5d411e8a8b0f1a 0xcac0e8843d086a 0x22b440e85ab1416)) (q (w 0xb5429880190496 0x1ed428a85ec803f 0x18140ef86510f62 0x106410c85648047) (w 0x18140118569054a 0x1f7a011c251088a 0x1f441a7884b0a2a 0x20b415280b7031a))) (q (q (w 0x86c011843f0f5a 0x20742d185ab003e 0x92c1aa838d115a 0xb5400c832b0ad6) (w 0x9e2988005110e 0x28c39c878912b9 0x280c01e808f0016 0x204c13d87870376)) (q (w 0x6410d82510656 0x1f943c68307098e 0xa629888870bf6 0x1ce434286b90e65) (w 0x1d5c005801d02be 0xa408a810f02de 0x16ac50580f10656 0x131c00c821b05aa))))) (q (q (q (q (w 0x1f943c683070982 0x1eb429888870bf6 0x9c014c7d1087e 0x221c16a821b0046) (w 0xd541c6856b0656 0x22b440e85ab0b46 0x14c400280190496 0xba4416401f803e)) (q (w 0x2943c382090376 0x7e401e800b021e 0x74400f8a8b03e6 0x22b440e85ab1416) (w 0x14c400280190496 0x94032401f85aa 0x42c0fc800b04f6 0x233c084812f0262))) (q (q (w 0x16ac505801f0ade 0x22b434e83cf103a 0x74416a824b06aa 0x9ea00fc0190a62) (w 0x227c0fc8025012e 0x233c084812f0262 0x25fa011c1d10ade 0x1814328873f076e)) (q (w 0x6419580258052 0x28c298888704a2 0x6ec5018093011e 0x9ec3c380a5142a) (w 0x86c0788813023a 0x56c01240278032 0x227c00e801b1222 0x5bc0b687570672)))) (q (q (q (w 0x94410d8027021e 0x8c078832b110e 0x10b41bb83bf0796 0x14c416a8019008a) (w 0x1ed4413879e8037 0xa843ef40258f62 0xd0c3e880250f5a 0x26c2f581590fca)) (q (w 0x9617c82d50102 0x131c0c585eb0c09 0x1e1c0dd82a7004a 0x2c0c6810f014a) (w 0x6c54581f314b2 0x221c0e882d50046 0xefc1c685a90032 0x14c421683770796))) (q (q (w 0x13f453b8805008a 0xb540e8801f109a 0x234200dc531000a 0x1a844b1401f860e) (w 0x1541a980c710e6 0x6c3ce40238a2a 0xc743f5800a8037 0xdfa012c2db0bd6)) (q (w 0x2204026402788d6 0x6c4561863f0de2 0x145c00083e10622 0xa6145805d0a7e) (w 0x1752022c6ed0f19 0x11e4ae88570e2a 0x1d0a026c0d5029d 0x1eb4221800509ee)))))) (q (q (q (q (q (w 0x252c4b44057887e 0x15c40f2822b031a 0xed433586eb14ca 0x196c377814d0b16) (w 0x2512032c73704c2 0xde43a880b7031a 0x119c032834f0db2 0x1cdc28b837f08ea)) (q (w 0x1ccc39b80450a7e 0x110c3d6874300ae 0x6c00284ed087e 0x14fc02340458f3a) (w 0x1f443768780808f 0x253a02bc01b000a 0x1a3444789dd0312 0x252c40f832b158a))) (q (q (w 0x1b540c6894d05f2 0x3fc13e8945054e 0x9844bf406585a2 0x2c04021832b016e) (w 0x19458088f501e2 0x1e34168827d0f02 0x6c3ce800500ae 0x248a02bc045023e)) (q (w 0x23d408a8787105e 0x19613e82d10086 0x1d643a9834f0ea1 0x25c436c868f03c6) (w 0xb0c0de81e50cb6 0x173c4a284a3031a 0x1b6130827d05a2 0x1d62023c0470f59)))) (q (q (q (w 0x2dc02387a310e2 0x15c07f843f00da 0x120c17c8005008a 0x6f434040478f3a) (w 0x29430882c70656 0x1b402e804701da 0x1407f8261087e 0x9f402b8045023e)) (q (w 0x1762023c79d05a2 0x1b7438a84d90962 0x11dc4b086bd10ae 0x145421f8773069e) (w 0x11c3bc874f0a7e 0x11400d879d000a 0x30c4f0404780ae 0x1c5c4ac406d861e))) (q (q (w 0x1b63bc874f00da 0xc3c130887503c5 0x1d6203ec78d0186 0x1b43c6807d0dda) (w 0x15c022801b000a 0xaaa022c0470f1a 0x1e7a023c05d04c2 0x1e3402380cb0872)) (q (w 0x1ec2023c4430ca2 0x110c32880470872 0x11c21c8102808f 0x11c21c81c2808f) (w 0x1f94221801b000a 0x1043aa4047808a 0xb4421c83df0ea6 0x1e7400d8005008e))))) (q (q (q (q (w 0x11e02287e50bf6 0x27433086411551 0x29404f86bf1076 0x12fc49580ed12be) (w 0x248c4a682190986 0x24bc2418889054e 0x1974282827d02a2 0x10e40e181030bf6)) (q (w 0x25f202bc44305a2 0x90c2c988130e1e 0x9f421c8057111a 0x15e0a8844305a2) (w 0x1ec40e187f30f3d 0x194421c806d8206 0x1402380570f1a 0x1f943ce84430036))) (q (q (w 0x1d1a022c43f008a 0x1e343f980478886 0x10fc3d3877b0f96 0x1f623b898480af) (w 0x20d4005811511e9 0xb442c9894b0906 0x2c6456f408184fa 0x298c2068ae3124a)) (q (w 0x18fc40c81050d4a 0x2043b580af0c76 0x1043f2807d0eba 0xd3c07f84390f6a) (w 0x15c3bd805d0f96 0x114023843f0f4e 0x1163ce801b000a 0xc1c3648b2f0ced)))) (q (q (q (w 0x10840a2404788d6 0x17452086d3096e 0x26643d8869107c2 0x12da02bc6ed060e) (w 0x6c40ca84210da2 0x64c1f0805d1482 0x15c13087cf0f72 0xbe42d289ec80af)) (q (w 0x123c4cc841d0b16 0xedc34783490df2 0x6c409a88d7016e 0x1ec41f0805d10ee) (w 0x15c3288a7f00da 0x6c02bc78d04c2 0x1e7416882d70fbe 0x1d2a036c00501fe))) (q (q (w 0x1d0c39f86ed0ca2 0xb5c3ef800500da 0x1b63ce82d10f1a 0x1a8203ec2f10699) (w 0x48a040c3071176 0x1f407b80bb1326 0xc1c1f085150102 0x1f600f84630046)) (q (w 0x2b2c2c582df0291 0x190c3fe86f30dae 0x2522040c63b0c7e 0x2ec090821f035e) (w 0x2b244148148811f 0x8e0118307024e 0x18ec040883f032d 0x118c03e808f0046)))))))) (q (q (q (q (q (w 0xc1c29f801f0ffe 0xf8403f877f003f 0x1de439b87750a2a 0x1f7c00d800500da) (w 0x1e74168878d05ae 0x22c401981ea8047 0x1a2c32d8999068a 0xce13085170326)) (q (w 0x135c21a834f0f59 0x8c27680330db2 0x145c168878d0326 0x1cdc3ef80050e86) (w 0x1b600d879d05ae 0x13b403ec6b30065 0x1f7c3ce82d10f1a 0x6c3c080050fa2))) (q (q (w 0x1fc06587ac80ff 0x1b43ce82d10f1a 0x1e02011c023086a 0x43c6406d8036) (w 0x1e34065807c80ff 0x107c3ef84ed0002 0x1f4403680050cae 0x1b621a87ad000a)) (q (w 0x1f7c00d811f00ad 0x1407f828b00da 0x10417e87ac80af 0x1eb417e86c480fb) (w 0x1bb4220874a8103 0x1f7c002801b0102 0x1d0a040c0570f5a 0x15c3d680810882)))) (q (q (q (w 0xbe406e4081800a 0x219401988530a82 0x3343aa81870272 0x16c4428725016e) (w 0x70c13081350096 0x1b3c1a787e50082 0x20420287d10326 0x1b402b80ff09da)) (q (w 0x143ce87df0046 0x1dd417e81028047 0xf8428a801e8067 0x1dfc3ba84410e6e) (w 0x1de43ef806d0066 0x7e00d80050046 0x1dfc00f80270ee5 0x1401187790066))) (q (q (w 0x7e03687df0036 0x10143e880290fc9 0x1e04220874d05fa 0x16f40008a728047) (w 0x1f42011c7810046 0x1f43f2846b06fe 0x1e3401187bb0f5a 0x6c002806d003e)) (q (w 0x1143e3401b8fbe 0x1fcc3a6401b8036 0x8e3c087d1003f 0x1e3422187930f5a) (w 0x17fc21f80050cba 0x1f1c3ce801b0a5a 0xa63c9879c804f 0x1e344ce82d70046))))) (q (q (q (q (w 0x6c296879d0cba 0xce21a87ad000a 0x14b432e86510f75 0x1e7400d899d05ae) (w 0x18ea019c0330fca 0x1832022c3070dd2 0x147447d8057806e 0xf04100406d80ba)) (q (w 0x2bac50c8347045e 0x196c4b8883f0d1e 0x31c02289c300da 0x17418588eb0176) (w 0x29fc183807d8a3a 0x1427687750f62 0x19743c680330052 0x20600d852d0f3a))) (q (q (w 0x1e8c3b9819300f9 0x20421a830711ba 0xa4013800509da 0x1e7432e878d0066) (w 0x1b1203ec01b0a5a 0x1f439b8743008e 0xb5c0148027000a 0x19743c68033133a)) (q (w 0x11e00d852d0f3a 0x1e744ce82d70e99 0x20fc575407d8036 0x8bc100865b0103) (w 0x228c50c834700da 0x1474022830b1046 0x1f440c981ad00ba 0xa400284ed0f02)))) (w 0x19743c68307008e 0x1e7400d80330a5a 0x8f80fa 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412530502476195242009),(1,8892371093253319286929),(2,136904701681718),(4,127008962437301),(7,10920940892388331790341),(8,1531270603892400133),(11,1351764),(12,1121523313560445097),(13,136905305677878),(15,684602674402205737),(17,1026913084218449973),(18,9335173997121393369222),(19,136904700592182),(20,1153058409308037174),(25,1153058409307668534),(26,500950144747628311465835778962742118629461),(27,153934245339143),(31,855785096552194183),(32,16979255381),(33,1121500773102297223),(34,1265580221546274857),(35,1153058409307357238),(36,544992733543440404),(38,571983915489871540322485575812),(39,1842126184927125529),(41,1261037035473543173),(43,3300891422915516560719761273525316205737476100),(47,62870046294220767264604295),(50,5111783784083663688512302369439879),(54,402940847483299472579047302841157309054980),(55,7932928714642998476932),(56,229253879308365),(57,1207024624592855044),(60,72845455256526777952116878),(62,1153058409307095064),(63,8412152194057900466201),(64,1878069768050090020),(65,67103315912816914783772817),(69,1261054627659587589),(70,16980295892),(71,1153058409307095070),(72,136904701436071),(74,7637744768020833730696),(80,121510330744989),(85,10921017453581997211673),(90,1121523316177797284),(95,1787975784867209222),(96,1753191),(98,860288146155643045),(103,1819630178901934133),(104,12101532540045589946385),(105,86321931657350),(113,136905171460325),(114,940940827135494306750597283869),(131,9335137995816192155860),(136,623986766351853002946210070675),(139,8523395679382683246727),(146,4612122914323238739993),(148,8117513256115083313204),(159,1585335794821480533),(160,61964717119194331721474196),(161,34156139364759488915292245),(163,72845344585069535083765900),(174,8523364137141049639047),(185,8523220018653901873302),(186,118209782145156),(187,12101609103439419719688),(190,11806479219254102499369),(194,128108608659496),(199,10920940921525658525704),(200,1387137825039876101),(204,1387164214124249093),(205,77380587593332631518183569),(207,72846340956972236466946222),(214,3726634145196720463891),(219,4464382304357422669828),(220,13577366650331427348521),(223,933473892937211103989964414984),(224,31131979875570177766735876),(226,3579091732646768836616),(227,1085494519158907076),(228,77380587588826833874542796),(236,70126220951332925597876358),(240,959367336615452819),(246,3394583752915957235732),(247,563012082338594876),(255,70126220933327874010955926),(256,2324550991755692310558),(262,1441321209106374676),(263,1878047778421514265),(267,61151141169391593414703951045070233617),(269,12819341489),(271,218254735982601),(272,1035927977974374454),(274,15385147554161062486037),(275,70126220964851420994281604),(276,3088713),(280,10551960975468025602070),(284,4095460943029506244638),(285,1878069770600489028),(286,9187518980838741319813),(287,18858098736),(289,828762948898250902),(290,544992736026787920),(291,8855482117502896029894),(292,1711436584253612092),(295,193520556744781),(301,123160269267102),(305,84628386460255841707024409),(308,1085494519158989007),(310,1040457422433755271),(313,1585335794821365789),(315,34156250045217882449068076),(323,968375087236694163),(324,626465972267852926118792691858),(331,2140029502324100710409),(333,66196547657539709675143308),(334,8449599695888791535749),(344,1884215),(359,959367338091905177),(364,2576046443509500172480390405252032566383534228),(366,5132024103121443089840328007811204),(368,27203819656174557982982159),(369,584377824689863845826879987732),(373,193520556695583),(375,84627943603267541385076761),(378,77380587593332083373277353),(383,1884342),(388,66528037576796),(389,4612154417530397818888),(394,75264155698159163523014681),(397,563005485268770893),(400,67102135271650004401569934),(401,175925887311889),(403,3837386691425694507076),(404,12987768889119206531097),(406,222105577119788),(409,175925887426591),(411,1031444175731146949),(412,105015642783903),(414,58492685138164153805876731451615404057),(415,508960090381336593),(416,824258247879999636),(426,131957436039359),(431,3505286745255513260062),(435,117108525670534),(436,633901773859769369270167437480),(439,66498484090639526938181777),(448,4169459615996366520368),(449,414377896640151560),(453,224306412503116),(458,25233924137),(459,7464738898073741623632085821759496),(462,13135667104731418599501),(463,126458200227924),(477,138544975421525),(478,4095605075811915890718),(480,2324487928715115945988),(484,544974042382540825),(488,222105241526313),(499,224857711657009),(508,8560329705974398378119),(519,12544222866020157857817),(520,5132024103121443089840328007811207),(523,1787946096174227460),(529,1139543212379906212),(532,213859239821343),(555,1031424932129742981),(558,1139531116677685405),(562,1333122667058069521),(568,1819630178901917751),(572,37480131907821365579317276),(573,1085497268072390820),(578,8523224525002106986646),(601,12987070831177568526416),(614,75264524430412744175698053),(616,208915598639163),(649,131956697145449),(673,8892375605650314944687),(674,1711436585461522509),(676,544992731194359816),(680,37480722248663321169739820),(685,9445872508950931685533),(701,12986944727638283509791),(713,8523224525002509770911),(732,7859141737249454276765),(755,9335137996365679403184),(756,72846303991414949198241942),(758,4169459613798484131888),(763,76473708756679523212951740),(772,53332555784277),(775,1261038134985170951),(776,1121500773102297238),(778,222652312633348),(779,990910129817288852),(780,147890354372684),(781,636377351706831180215142916232),(782,10920927384338228887577),(786,3547445),(787,626473226191728011716364329117),(788,131956831232041),(789,3547409),(795,3320765255823988736044),(798,4612194980716322463769),(800,3514649),(801,3547417),(802,3547421),(803,3383583),(805,3252517),(808,1139537711398584407),(809,30829748465705265861550086),(811,16711868440),(814,1153058409375260853),(815,4169180355983011160084),(817,3547433),(818,139103053717710),(820,217707194990636),(822,222105241501740),(831,67102393539577285327372433),(833,53198639737299335484866695),(836,153933305774097),(841,3547457),(844,1085497268072390852),(847,279256163923689480),(850,3481929),(851,1711436585461653564),(854,222657145061452),(855,37782916828106975731023932),(865,10920940892388331929625),(873,3514721),(876,3416421),(878,3481957),(880,3837377668280903565332),(881,9335115471767049961629),(889,3481969),(895,66527433310268),(896,4612194982366664163413),(900,15301517381),(908,15301812329),(919,3837283092686849622024),(944,66523205148692),(946,1040457421158785193),(950,9335174030110769184956),(961,76472675441731484377055377),(965,8892375605650314879142),(971,1080963974248079414),(972,66528037576798),(991,1121528814003601508),(1002,136354877866071),(1012,855785096552554646),(1013,6936804533563372576901),(1016,34156213174255431426113604),(1020,1387155418501259289),(1022,3416445),(1030,99516071190662),(1031,169328347684889),(1033,963857191877664901),(1035,1026920778719633462),(1036,3416405),(1037,508962289740324893),(1040,508960090515554321),(1041,1445711009750097961),(1048,1139548157295566941),(1049,9445872508951536042172),(1050,846777897163399315),(1052,855785096552300691),(1055,3416373),(1056,9445872508949925167261),(1057,6789226077373397647508),(1058,53332018634781),(1059,382843355278901268),(1060,1071983720074371111),(1066,3579082728199984545812),(1067,3514709),(1068,1153058409375244457),(1069,12101519022650443505689),(1070,950360688727212182),(1072,139103053660317),(1074,100615582834820),(1075,1022421581367271574),(1077,563003283292266521),(1078,968374535333134468),(1080,562996686692261913),(1082,176475643224084),(1084,3579091732647842619412),(1087,175929444237329),(1088,3449161),(1089,193520556818449),(1090,454910295165706260),(1094,139100905971886),(1096,959382182504931349),(1101,508960090381525012),(1102,229256563753020),(1104,208915598770229),(1105,1261037034399662085),(1109,828762948898160788),(1110,131957435981998),(1111,9335097462319832735908),(1113,139100905914525),(1114,71333560125763488272449669),(1115,13134550210373489172521),(1116,141303955292272),(1119,1017933926738911415),(1120,1819487788119498793),(1123,1153060608063275196),(1125,1387199400644091929),(1126,1139541011611467950),(1131,130870057134768111030018056),(1132,1950127363832848409),(1133,846777897163235461),(1134,563003285439946777),(1135,169333179719700),(1137,563000536660877337),(1138,1085494519158849702),(1139,34088887427092),(1140,193521630584924),(1141,2213847999418284015624),(1142,9445872513900143747292),(1145,792315780617812745033412419630),(1147,67103020796430335752716433),(1150,3514697),(1153,8449437547608159715461),(1154,16711868500),(1156,186923755470933),(1157,12101573076292473503812),(1161,218254266122244),(1162,68725651185684),(1163,12101573063096387575833),(1164,684615869347307573),(1166,828762948898046100),(1167,1017933926738911410),(1172,139103322218702),(1173,954848893111279751),(1176,1085494517078286505),(1177,1261054628464893974),(1179,1040433780048076967),(1181,12101573072442370629657),(1182,1387155418031357977),(1183,8449437548707872874653),(1185,66527433310256),(1186,1121496924677243028),(1187,114856513184054455839531061),(1188,217709342736460),(1189,103915996954781),(1192,85772108210197),(1193,1787959290313760772),(1197,75264524642103917297320087),(1200,12544240884268098887705),(1202,4169401048307872243732),(1204,1121499673590669476),(1210,4612122914322164924436),(1212,3579051200253008257049),(1213,3449113),(1214,68915560935102388437680260),(1215,279249566853939220),(1216,3394583752915957219336),(1220,16711852087),(1221,3579051193653321211912),(1223,8560320698775009263749),(1224,1585320401255964703),(1227,25993897505195122300600324),(1228,175929444237353),(1229,8892375604550803300525),(1231,15090697706923012333576),(1232,9187550532977523703905),(1236,1153058409979617464),(1237,1121526065091354820),(1239,596757225156310956348273844374),(1244,1711436583985127484),(1247,186931808477204),(1248,1121527164602982497),(1249,153934379556886),(1251,1585335794821406800),(1252,1884247),(1253,15680241429891131383856),(1254,8449437547608159789189),(1255,1531279404817883156),(1256,1531276106215890964),(1259,169330495365149),(1260,10330559516385485201430),(1261,22079807592),(1263,16711852135),(1265,237502900961340),(1266,175926021529617),(1267,9335137996365948010660),(1269,153933305790481),(1271,14905514204290391343150),(1274,13577312605488242360361),(1275,1711436585126035509),(1276,636377653938286083874718392489),(1277,72845344589573134576918664),(1278,1585320401323089951),(1280,828762948898177174),(1281,9187518980837935972488),(1282,1139547611097530552),(1284,16107118697),(1288,1139547611097522360),(1292,175930249560117),(1295,71335183677961894102401192),(1296,15436030057),(1297,1837521980522930254),(1300,25233924209),(1302,9187518997881305768086),(1303,6789217068525815013509),(1307,544992731194376212),(1309,1531292599292960788),(1310,193520556802065),(1316,116561924366501),(1318,15101239382),(1320,15101239417),(1323,1753209),(1326,16644882519),(1331,1491065),(1334,70126147164344535259332741),(1336,1261055726500126728),(1341,382840057213919257),(1345,13577312605488242499632),(1350,1153060608667254963),(1351,1884281),(1352,954848886466486293),(1353,71939646596761015184359593),(1355,8560329705974398263431),(1359,7932928714643804045465),(1362,12101960390808498249808),(1365,224854221955118),(1368,1878047777884643353),(1374,1387177411485278249),(1375,2140043011473245519876),(1377,13577312604388730732585),(1383,1441214007326769197),(1386,116561924366473),(1398,217707530518559),(1399,15089896049146306289670),(1401,1085498917339742412),(1405,27203708975712865310048287),(1406,1031427681043259561),(1408,99516339626118),(1409,6678405983748827086872),(1412,85768417288277),(1419,100615985488004),(1423,68725181227028),(1424,70126220762169095992148113),(1439,508939744919584785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1e043e880451385 0x1e7432e878d000a 0x11c07e80330052 0x6c296807d011e) (w 0x15cc1b885008053 0x25f42c988128067 0x9f407485b9123a 0x1f646e807e808f)) (q (w 0x9f411e815d0015 0x1e7416a81d1050e 0x18ec32d806c811f 0x23c3c0406d8326) (w 0x1446e807d0f1a 0xa42be88b9004e 0x132047c41f0036 0x1e3413e891d145e))) (q (q (w 0x28b42428781157a 0x1b344fe876f0212 0x242436088190c4a 0x10f43d687bb0c12) (w 0x15f445c879d0882 0x6c00287d1004e 0x2afa026c0290b86 0x1c541a2808b09a2)) (q (w 0x3dc08086930c86 0x28ec4ba86c110ae 0x1fa448e832b016e 0x24e46e878d08d6) (w 0x25d405b82d912a1 0x1e3413e809301e2 0x1e7446e807d011e 0x170c002857d1172)))) (q (q (q (w 0x1343a681dd004e 0x4a203ec01b0052 0x19420d8419082a 0x141458047128a) (w 0x1342e185f90f3a 0x1eb421a801703ba 0x11e00d802900fa 0x94c03680810401)) (q (w 0x28641a388a314e2 0x6b441180450616 0x11c3c683070326 0x10d43dd805d0a3a) (w 0x22e4276807d0f5a 0x1d3400287d10afa 0x1600d8029009a 0xf419c881300d5))) (q (q (w 0x17a400c827104ea 0x5c21a81f31406 0x1342e1852d0f5a 0xa4002878103a2) (w 0x1112002c79d0036 0x1d340028405011e 0x1601384af009a 0x38a00cc7bb0b76)) (q (w 0xd2438481c715e6 0x9e21e80188037 0x1f1c46e86570031 0xa22014c0190872) (w 0x157416e8393000e 0x80c1038577143e 0xe3420840078996 0x132c456857903b2))))) (q (q (q (q (w 0x1142fc8368808b 0xabc29480e3000e 0x1e00c8405000a 0x1f94003843d0045) (w 0xa2c00c81dd0052 0x8e21c8018800f 0x643f2843d1231 0xcf2014c0230f8e)) (q (w 0x1bdc32188810da6 0x1cc2022c6f90de2 0x22cc2e18b21167e 0x17d42f7818d05f2) (w 0x14f44d085a30dc2 0x114541858b0ad6 0x21544bc845f0ec6 0xf84298834f0a2a))) (q (q (w 0x10f43a680cb000a 0xb8c4d540478032 0x10f43a680cb0a62 0x1c3c084cb0032) (w 0xcc407a8296809b 0x190c1a28127025a 0x1be417d83030d26 0x1961f085870702)) (q (w 0x15ac032853d0099 0x1402387d101c6 0x6421e874d0196 0x1e0401480230f8e) (w 0x23f401a4029800e 0x215426980450dbe 0x27043e887090a2a 0x1400c841f09da)))) (q (q (q (w 0x160201ac0cb07c2 0xd3c28a8855008a 0x19fc2bc404587c2 0xebc3b7849706aa) (w 0x98c19484b701e2 0x1d8c32086d3024e 0x29b41b0404788da 0x91c05a88af0122)) (q (w 0x23cc49e83af031a 0x118402386910cee 0x1e04298840508d2 0x95c128857d000e) (w 0xf8401482650e62 0x1f4426588dd0fca 0x32c01a856b008a 0x232c05a404d800a))) (q (q (w 0x215436b83490c4a 0x1143e8804d11d2 0xf8400280350ad6 0x26ac38440358196) (w 0x12c397404d8692 0x7340cc895303ea 0xbec2bc85510cd2 0x24f414883af031a)) (q (w 0x11c348867711e6 0x118423488dd0afa 0x11e1f080cb10aa 0x2ac454986a11549) (w 0x17d417c8317063e 0x27044d087d10b46 0x25e422f8763008e 0x14f42bf804d10aa)))))) (q (q (q (q (q (w 0x32c46e87e5006a 0x94400387810a62 0x1cc412e8257000a 0x195c1f0802904ca) (w 0x10e43e340298032 0xa600c8029006b 0x1dbc22e80030725 0x7b402c80fb0e62)) (q (w 0x7343c540039302 0xc22f855b118e 0xbe418287631082 0x11741c940038196) (w 0x9d40cd876f075e 0x1cc407d8a230ec6 0x49c02789cf081e 0x19dc31d88570d12))) (q (q (w 0x1c2400187f91562 0x1f9445c82f50fa2 0x6420280cb11ba 0x1e0401487df0a62) (w 0x6432b8005000e 0x1f7a001c019006a 0x502003c7c7062a 0x71c4c0876f016e)) (q (w 0xe4c00d846b024a 0x1db413f891f0fca 0x9a42ba894b0412 0x17420280071336) (w 0x407185290996 0x6420f80270e9a 0x8c3e380030f1a 0x11441888548053)))) (q (q (q (w 0x1404153856b016e 0x1f4438485a30b56 0x9b40e98a9706ea 0x18141f08025063a) (w 0x216416d80190fbe 0x1e0429880030f1a 0x8c3e380050052 0x2602012c0270e9a)) (q (w 0x164405b81f90096 0xdd42d58501054e 0x20d400581d3152e 0x4443b740458fd6) (w 0x7cc199800b0546 0x9ac4ad868b06ea 0x8ec49b8931099a 0xbe418c894b0626))) (q (q (w 0x1d340028019008a 0x11ac16d8a11004e 0x2164012857d1172 0x1e0429880030f1a) (w 0x9601187c70052 0x941a487650e11 0xc3c680290f02 0x27e4010861a804b)) (q (w 0x132c42c82270eca 0xe5c3ef40298a52 0x822022c0e30b1a 0x1c2ba801b123e) (w 0x1bcc02285c50532 0x18fc05a82230d4a 0x262c0968349009a 0x38c014878100ba))))) (q (q (q (q (w 0x6420284cb0a52 0x1d8c4a880030f1a 0x1d3401187c7004a 0x9240724007804e) (w 0x12d445c83d5061a 0x14c442c88e90972 0x1b3438a80010f02 0x1b0440c88570d26)) (q (w 0x11b400387d112c2 0x9c3a680250ec6 0xc3c680230f8e 0x12000c019083e) (w 0x600087ad1312 0x17a001cb1f0eb9 0x113423c40058306 0xc344384007896e))) (q (q (w 0x8b411a85ec8033 0x8e17d88e68037 0xac2012c2db0f19 0xe3c0e440278002) (w 0xa6c1c9402988fe 0x28403a861706b2 0x37c3c6404582fe 0x13640c8a3a808f)) (q (w 0x1e32027c6110f19 0x19140aa405f8502 0x1e32032c47713c6 0xaa43c6406b854a) (w 0x1d6168878c80db 0x3ba03ec2ad0f19 0x35c3c640818516 0x24606a878c811f)))) (q (q (q (w 0x1e32049c0db0f19 0x3ac3c6409781c2 0x26e0d3878c8133 0x1e3204ec2cd0f19) (w 0x6a43c640a184fa 0x29614582e48147 0x1e32054c28b0365 0x210c3c640ad92d2)) (q (w 0x2c64a5878c815f 0x1e32059c9450f19 0x236c3c640b58cba 0x336446878c8173) (w 0x1e3206ac91d0f19 0x240c3c640d78486 0x10e021878c81b7 0x1e3206ec93f0f19))) (q (q (w 0x20343c640df939a 0x38e455878c81c3 0x1e32072c4570f19 0x2bf43c640e99606) (w 0x3be145865081d7 0x1e3207bcb010f19 0x28043c640098012 0x3f6167878c81f7)) (q (w 0x1e9207fc3410f19 0xe1a080c7a90002 0x642081c1e91092 0x29743db4105818e) (w 0x42e41f88de8213 0x1c02020c0410fc9 0x9942f6410f8a16 0x43e235810e8223))))))) (q (q (q (q (q (q (w 0x8ea08ac6dd09ad 0x4762358915044a 0xc1c1a382111141 0x16fc11480d08243) (w 0x48e065868881a3 0x12ca094c8d90e0d 0x181c546412f87c2 0x42fb88b302e6)) (q (w 0x6600c80408263 0x5da05fc0bf0815 0x1af2099c3890762 0x273c1a78509022a) (w 0x1160738044822b 0x1bf2075c0eb0f01 0x16d43f1411d823a 0x1c5c4a3840c826b))) (q (q (w 0xa4433b862510ae 0x18fa09bc3070196 0x197c09684ef1396 0x984286805d12ca) (w 0x5160c188f68283 0x1e020a4c1fb0f01 0x17c03640a38146 0x11a41de40918122)) (q (w 0x44419f882108c2 0x18e03187808223 0x1eca0a5c1f70f01 0x199420e414d8002) (w 0xdec25b414f816e 0x5661a7820e82a3 0x4ca00dc2330035 0x32400841338a32)))) (q (q (q (w 0x32629c87808023 0x1e020adc26f0f01 0x68c3c0415d84e2 0x58e29b878082bf) (w 0x1e020b2c5350f01 0xb543c041698a5e 0x5be13a878082db 0x1e020b9c26b0f01)) (q (w 0x19c3c0406980d2 0x186030878080cf 0x1e0204dc09b0f01 0x2743c0417985a6) (w 0x5ee0e58780813b 0x1e020c0c1cd0f01 0x6943c0418383a2 0x62e0d587808313))) (q (q (w 0x1e020c8c1cf0f01 0x7cc3c04025804a 0x65e0f88780832b 0x1e020ccc1f90f01) (w 0x7740ed419b83ea 0x2a60ee80a88343 0x85a052c1dd0149 0x4742df41a38afa)) (q (w 0x696079821e823b 0x69e44e88910529 0x14f44fb88910215 0x1ff40d3818d09d2) (w 0x60c0b4819a8217 0x1ba0d3c16f0337 0x2a7a037c17900d2 0x19c04f41a982f2))))) (q (q (q (q (w 0x267a04fc07702b6 0x8220d5c331047e 0x11c20b9c15d02e6 0xd3c35741ad90ea) (w 0x8c417041af88ee 0x5ac4c8897f096e 0x5ac1ec8afa82d7 0x264431c8647096e)) (q (w 0x49e09386430dae 0xfdc1ac80e70839 0x5600a819c82d7 0x6760c8811b0591) (w 0xa4a0d8c303159d 0x62c4c741b38176 0x5ca0c5c1850996 0x5e40d481990506))) (q (q (w 0x25c04d807c8353 0x1be0c1806e812f 0xb2416380c50331 0x6660bd8208818b) (w 0x2812071c0a301c5 0x18434141b58192 0x316062814a8377 0x70e161821b0329)) (q (w 0x6060b481810f15 0x138c4f385e71491 0x23b417685a302e6 0x5ce0b285531066) (w 0x1ca016c02d0151 0x55409e80130c32 0x28c275401382a6 0x155c23d407382ca)))) (q (q (q (w 0x62427240a98312 0x1a4005413d8abe 0x1854067406380c6 0x46c07d41558782) (w 0xe2a08dc09d0322 0xf542bd41c787ce 0x1c1c32183288393 0x65a0e5c7050da6)) (q (w 0x3120cbc2c10436 0x60c086817900de 0x1be0c284cb07f2 0xa3c14886a70029) (w 0x48437f8aed0c96 0x1894349851f060e 0x28a437e87fd0e0e 0x250c46086fe802b))) (q (q (w 0xcd41e889ee818b 0xbac35680c5065e 0x1c143698991049e 0x9540f541858b7e) (w 0x252405f863700a2 0xdba028c1c90936 0xa3402840bf830e 0x6e42eb8a3b0602)) (q (w 0x198c2a2812f07c2 0x1bf43fe88190e0e 0x1c0c37987050da6 0x14623585210b7e) (w 0x612097c8cd0be9 0xbac35641c98a4a 0xcbc3368991049e 0x73e18085d6839b)))))) (q (q (q (q (q (w 0x18603080670015 0x83451b80f302a9 0x16fc38386250d26 0x28dc09680f900aa) (w 0x1562df87070c86 0xe4c005807b0375 0x185a022c17f008a 0x242c005834901b2)) (q (w 0x5d4218836506ea 0x1c122406787ee 0x1e2df87050da6 0x1d8206cc0e70539) (w 0x312073c05d11ae 0x96407a8615065a 0x149407389c30c1e 0x1c1c31281050c86))) (q (q (w 0x14c0db40c5872a 0x5d441c800a81e7 0x27ac063841681eb 0x10a433882670d12) (w 0x1ff41a3812115da 0x1bf419a86930c86 0xc1c2df86ff0e0e 0x8cc0e08652818f)) (q (w 0xd1400782e70426 0x9844cc86c30156 0x1d8a007c7610a4a 0x1c1c31287ad13ae) (w 0x3e658487ac8157 0x10c41b289db1215 0x60c037885d0e12 0x299c5478179021a)))) (q (q (q (w 0x1eb43a68799092e 0x47c22441058fbe 0x41608284af0b7a 0x60c0d4828700c5) (w 0x299c547817902d2 0x1f92031c1050e9a 0xf541c989c708ba 0xd7c0a84121875e)) (q (w 0x4842058461081a 0x5bc3b7817f13f6 0x206420f87310396 0x1b4c12780cb0dfa) (w 0x152402c804b0e0a 0x18c3d685bf0196 0x3e42054105820a 0x2a442df86fd1032))) (q (q (w 0x18e3d6810500c6 0x1c62082c3030521 0x28843ce874d00de 0x604371406f80c6) (w 0x132c0838553027a 0x205c3cb82210f36 0x4f437141218a0a 0x132c2a181070aa6)) (q (w 0x288450487190fca 0x18c46e81210a0a 0x21143b1406380de 0x18e3d685b500c6) (w 0x11741c984a90105 0x4c2037c55d0abe 0x2b0c3b7853d137e 0x1bf440c84af0392))))) (q (q (q (q (w 0xf842df87030de6 0x140a090c10d0fbe 0xdc409c8145056e 0x40c430804b0952) (w 0x1dbc29e856b0262 0x7241308ac313ea 0x23f43838663095e 0x16fc38186f30e0a)) (q (w 0x61c08687df07c2 0x1cc42658121016e 0x1f7c38186f30346 0x198c2de870511fa) (w 0x6ca081c5bf0e0e 0x1bc2748997031a 0x1dbc01c834906a2 0xca44ec893b122e))) (q (q (w 0x68c39881030e9a 0x189433186430b7a 0x1c1436988fd0e0e 0x107c2df87030de6) (w 0x132c3ef83e10f3a 0x27d411c817c8207 0x11ac0dc81cf00a2 0x1ff438386930fca)) (q (w 0x16fc38186f30dfa 0x1463ef83e100c6 0x14408188b70fa1 0x18c2df86fd0db2) (w 0x2ac2df4051951e 0x18da028c0510157 0xe1c4e883b9046e 0x22414682fb0606)))) (q (q (q (w 0x16c1f18883049e 0x97c19189e508ca 0x55c0a3839280b7 0x21404181710952) (w 0x464459831f0676 0xc82042c45d02fe 0xfb404380790952 0x1d8203cc17f0232)) (q (w 0x1406940878196 0x124403d83f3017e 0x1e422e80850726 0x1408e87e4800b) (w 0x6143b780870e9a 0x198c349805b0e62 0x1bf440c87070c56 0x16fc38286d311fa))) (q (q (w 0x2ac02880630f3a 0x195c3f140058b6a 0x7140d2812680a3 0x95c0e386690942) (w 0x16e1f0846908c2 0x1a444bd86d30651 0x6c402d40858d1a 0x73202dc085068a)) (q (w 0xcd40658085041a 0x190c36b863b107e 0x8c02d40859266 0x22d4040405b8196) (w 0x1e0c2b18161014e 0x5fc19d83391166 0x22cc097407b80f6 0xb242d3828302f6)))))))) (q (q (q (q (q (q (q (w 0xebc1c9807b058a 0x41203dc251038e 0xd1413b868b107e 0x1174398807b0bda) (w 0x16c3b781110232 0x117c202841f0046 0x47c3ef846908c2 0x15b41af405b8196)) (q (w 0x17d429e87f10286 0x189c45987d10e12 0xb1416485a702f6 0x117c20f876f0232) (w 0x1ee1f0846908c2 0xb2410582830331 0x21407883c1058a 0x67407a800d00f6))) (q (q (w 0x1f64028805b0656 0x1f8c3ef800102da 0x3623587e50f3a 0x1f8a028c43d0e89) (w 0x42006c00d004e 0x6ac34589531032 0x71c31b80cf12fe 0x118451186ad1292)) (q (w 0xc0c065802308d2 0x2aac0d6401194f6 0x5b417f40238d5a 0x16e00080c9140a) (w 0x288a006c00d0fc6 0x8e23484610046 0x43ef850b0fb1 0x3600687e300b6)))) (q (q (q (w 0x7840b780790089 0x10d400687ac808b 0x1894407400d8fc6 0x10d400680f880f3) (w 0x11ac3d6400d8fc6 0x171203dc7e3086a 0x1ec3f2408182c6 0x7f4196400d801a)) (q (w 0x118435680230022 0x142008c0cb08d2 0x2bba011c0010196 0x6c01d8a230022) (w 0x259432f88790772 0x8c02883e104c2 0x3431484350202 0x463f180010fa6))) (q (q (w 0x168c4f3802d09c5 0x1efc00dc55311da 0x80c01188850f92 0x404236875b0ab6) (w 0x1f5c00885f9086a 0x403d800d08be 0x24143f140118fc6 0xb606586568047)) (q (w 0xb421e81410e99 0x1f8c00680230fbe 0x14cc00d40118022 0x156c10187d10bf2) (w 0x7c3f2845f0bf2 0x8c20280f9087a 0x3403d87e30022 0x1eb2006c7e3006a))))) (q (q (q (q (w 0x117402240118776 0x1eb4065889a8037 0x343a687c70fbe 0x7e3f18439086a) (w 0xe0a011c8e30f59 0x10f400f402d8196 0x67c56a401f8fc6 0x155c0c4814909d6)) (q (w 0x1f9201dc20302ba 0x1d3421a805b0046 0x17401687ac8047 0x7c3a684350046) (w 0x1f8c21e800d0fc6 0x7e23981ee801b 0xfd2011c183135d 0x57c04a802f06b2))) (q (q (w 0xb60ad809f00ee 0xbe3dd80011391 0x1e92006c7e3001a 0x5b42e240198032) (w 0x16d400640458192 0x220c24b81be80a3 0xe4c1d7800680b7 0x5ac3e88029073a)) (q (w 0x18c202806701b2 0xf843f280ef0f76 0x1b4c47e86fd0db2 0x117c50485bf0e0a) (w 0x343cc84970ec6 0xd9c01640078fbe 0x5fc04180610016 0x1cc41fb811703c2)))) (q (q (q (w 0x4443f87bb0ede 0x173c18385b3002a 0x1e643b18497000e 0x18943038309101e) (w 0x1e742df87070d26 0x16f450487df0fb2 0x342d8800d00a2 0x42a003c74d0f8e)) (q (w 0x2c0f3835d051a 0xfdc4cb8031006e 0x198c37e8525083e 0x190c029805d0c4a) (w 0x1d8405d83950e0e 0x9843ef4015801a 0x14941ca870701ce 0x1d82003c00d000e))) (q (q (w 0x1d32014c00d0186 0xb62198007800e 0x1dbc265806f09d1 0x1cc40c683490e12) (w 0x24f420680550ec6 0x1eb406589d70246 0x147c5338a8f0fca 0x206438386250c86)) (q (w 0xb40068a290dfa 0x32016c00d14ae 0x4a43d6403194a2 0x1c0168031006f) (w 0x1d343ef800d1452 0xb61f1805a800f 0x343d080630f3d 0x1f1c00287ba8063)))))) (q (q (q (q (q (w 0x1e72002c00d0f5a 0x12c0d3405580a2 0x16e344812d0e62 0xd8c1b2825b03fd) (w 0x12c010838502ea 0x344398801b034e 0x1d8c02d814f0692 0x1f1c00b842300f2)) (q (w 0x190c1fb80330fca 0x16fc38288fd0e0e 0x10140c18169001a 0x6e3ec80050f76) (w 0x5cc3d681590fa1 0xcc2fe84331252 0x5a40c187bb0fca 0x1c02a801b0fb2))) (q (q (w 0x6e00685bf0dfa 0x862fe810702e5 0xce38c80170845 0x101404680630f8d) (w 0xce00687e50066 0x1f9452680210e31 0x6c00687d90066 0x6e00685b3000e)) (q (w 0xf240de836511c9 0x1a640c6834903ce 0x17429285530846 0x861ca87070cc6) (w 0x15a019c0c50019 0x190c02e852500a6 0x64c0d986630c3a 0x341ca87070c4a)))) (q (q (q (w 0x843e880330097 0x6c3f287d9000e 0x2c5c011401b801a 0x860b480a90316) (w 0x1c1436980590059 0x66c0308730805b 0x7842df815d005a 0x1d8c00b87190046)) (q (w 0x1eec0b483f70232 0xc4028879d0042 0x343ec886b11ba 0x62409b40218f8e) (w 0xb438c8048805b 0x4643d680230196 0x1eec028879d0866 0x1f640b483070042))) (q (q (w 0x22fc19b4021801a 0x5c05484e70412 0x60413481690f5a 0xdf442340238996) (w 0x32c09b818d11d6 0x16d438c879d0046 0x843b787bb018e 0x343ec857d02d2)) (q (w 0x219c00a4021860e 0x12c19581e10fa2 0xa437f87631386 0x190c2928307000a) (w 0x1443ce876f0232 0x5600683950e0e 0xe5400a8433006d 0x2943dd800d0042))))) (q (q (q (q (w 0x6c00380210b7a 0x1c1c32180f3001a 0x1c1838021072a 0x342d9801b001a) (w 0x1e3a6800d0b62 0x16cc3e387bb0876 0x10dc3dd4015801a 0x6e00685b3000e)) (q (w 0x18c010ca570019 0x5600680150036 0x107c00384370009 0x5429280070876) (w 0x1f52002c021001a 0x202003c0050012 0x1b2006c005004a 0x56002805f0126))) (q (q (w 0xfa00dc1350f39 0x2740ca814b0436 0x2a3a010c0050322 0x8e002801b0012) (w 0x1f8a003c0070f6d 0x1f644ef80238046 0x522014c0230002 0x9c3ce402d8b2a)) (q (w 0x1043dd40318036 0xde002806a8067 0x1f201fc00500d9 0x140494041800a) (w 0x12e00280988093 0x2b2028c0050141 0x140274053800a 0x15600280ae809f)))) (q (q (q (w 0x2ca02bc0050161 0x1405a4059800a 0x17e00280b880b7 0x35a030c0050199) (w 0x1406d4063800a 0x1ae002807e80cf 0x372021c0050085 0x1406f406d800a)) (q (w 0x1de00280e480df 0x3a203cc00501a9 0x14004407b800a 0x1f600280fa8013) (w 0x3fa03fc00501f9 0x140474081800a 0x21600280e08107 0x11a03ac00500e9))) (q (q (w 0x1407b4047800a 0x960028024810f 0x26a044c0050145 0x1404e408d800a) (w 0x2460028090811f 0x38a049c00501d5 0x1404b4095800a 0x1ce0028072812f)) (q (w 0x32002c0050235 0xa4222400d8bfe 0x26e0a687b68133 0x21404ec1650041) (w 0x22401487a70e7a 0xc404780950126 0x1840bd81c2810b 0x1443ed87e102ca))))))) (q (q (q (q (q (q (w 0xc4049808f0112 0xc40048a8e813f 0x5ec03087e48143 0x28404f81630386) (w 0x24c047808900a2 0x244005409f8062 0xc4047808900ee 0xc4002874d00ef)) (q (w 0x1f6c04e80768123 0xc404980890e92 0x1ee58f807a813b 0x2740b1802100ee) (w 0x224042809114ae 0x23c04a80b70126 0x1eb2042c09f0062 0x87c09540918052))) (q (q (w 0x25241af81670276 0x54c1d9839b089e 0x1b343228273027e 0x13403289e30c76) (w 0xbe43e1875f08d6 0x2440428095016e 0x15c20f80a1013e 0x2240b281c302f6)) (q (w 0xc40498051011e 0x740168072809b 0x13c08980ed0056 0x16c01d820905d2) (w 0x70c0bd8057009a 0x24028802902ca 0x23c04a80930112 0xae0188085023e)))) (q (q (q (w 0x1f6c0b1860500b5 0x28404f85cf0056 0x10e43f1402b8062 0xc2015c0a10056) (w 0x47c04c4007800e 0x2a016c0850056 0x254028806f0106 0x1a01dc031011e)) (q (w 0xa003c0a10056 0x58c0068021010e 0x27c048802d000e 0x25405b80930112) (w 0x1812001c031011e 0x16c0e1817b00c2 0x740cb400782c6 0x5ec03182c302ea))) (q (q (w 0x14405087e100c2 0x23c04a80930112 0x7c3af400d8062 0xbe400680a10f86) (w 0x1401d80030126 0x22402880070062 0xc2be808f0126 0x10e401140038062)) (q (w 0xa41cf40038006 0x1e00180310012 0x3600380030065 0xc400480a10211) (w 0x2dc03d401d8006 0x1dc0068007012a 0x58c04480930042 0x1e018808f003a))))) (q (q (q (q (w 0x30404d80190eb5 0x58c010803b000e 0xa4001801d0b7a 0xc404980890012) (w 0x19c0ba80788007 0x8a003c03100a2 0x22e44d4400d8cae 0x1f7c011803100ea)) (q (w 0x3409287c68033 0x6604880190006 0xce40d0806d1255 0x154027807d00c6) (w 0xc00480290232 0x643b7803100ea 0x10e4011800d023e 0x5043ec40198046))) (q (q (w 0x6400380b70012 0xc018802300ea 0x8c21c800d0f8e 0x1e19580428007) (w 0x243ec80030181 0x12c00540038062 0x23401f40098092 0x11c040400d8096)) (q (w 0x2344364019821a 0x14043805900f2 0x6440044005804a 0x10c004401d858e) (w 0x14400e8078803f 0x862ff8044803b 0x1f8a011c08d032d 0x8c04b40298b62)))) (q (q (q (w 0xb0c3a6886500d2 0x1443ec8183058e 0x70c02f4023811e 0x23c028808d0296) (w 0x5d452b402b8306 0x102015c1690056 0x1bfc04680b705f2 0x23c3dd8175146e)) (q (w 0xcac28985b301e2 0x60c163802b0586 0x8c3ec808f00a2 0x8e001801b0052) (w 0xdc005803d032d 0x2e0478051002a 0x9c00ac0230fc5 0x2c00f40238f3a))) (q (q (w 0x5c00e800d00b2 0x8c02880250f5a 0x26e41af400b802a 0x215c32287150026) (w 0x258408a81af13c6 0x1d8c4a8874d061a 0x16dc3dd8005087a 0xc9c3668a3d096a)) (q (w 0x1f94008831b0476 0x8c01287df036a 0x14240058709080a 0x1f4400a80010fb2) (w 0x14019400d8006 0x3440d810f0ec6 0x5400087d90fa2 0x36001800b0046)))))) (q (q (q (q (w 0x4601180210029 0x343e384430029 0x5421c80328027 0x14060401d8016) (w 0x1d3400e863d0ec6 0x1f1c00887df0026 0x5400087d90fa2 0xc005800d0046)) (q (w 0x16220801a8003 0x1aa005c5bb00d5 0x143a6400d8b66 0x43ce87c70016) (w 0x343a640058006 0x2e001800100fe 0x2dc00480070d3d 0x1f8c029805905f2))) (q (q (w 0x1fc3a6805d0016 0x5c3e380050002 0x10fc3f140058f5a 0x1600287ad14a2) (w 0x4001806b0f8d 0x262028004800f 0x299c00c80f90811 0x16fc37e88190e12)) (q (w 0x1eec00387c70e9a 0x1f8c3e8851b0b66 0xc0008009000a 0x16cc21d87ba800f) (w 0xfa2004c0070fc6 0x3c17786b713ca 0x2f401c89971226 0x5dc0c7812b0266)))) (q (q (w 0x1741a7876100e2 0x6c157808b10b6 0x1a4c321866311fa 0x16fc38386fd0e0a) (w 0x1c25780090e9a 0x1f443f1851b0b66 0x1600180050002 0x420f806b0cad)) (w 0xbc00280350006 0xa 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h59 h63 h64 h108 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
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
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2751257 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2109 121),(R (R Z3312 u96 96) u127 127)⟩,⟨(R Z298 u69 69),(R u121 Z1271 121),Z2362,Z3604⟩,⟨Z521,Z1507,(R Z2645 u123 123),Z3861⟩,⟨Z807,(R (R u36 Z1839 36) u44 44),(R Z2880 u64 64),(R (R Z4033 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1108 85),Z2188,Z3335⟩,⟨Z406,Z1328,Z2391,Z3653⟩,⟨Z567,(R Z1547 u96 96),Z2665,Z3900⟩,⟨Z920,(R u101 Z1932 101),Z2911,Z4115⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1159 85),(R u108 Z2265 108),Z3437⟩,⟨Z470,Z1384,(R u108 Z2473 108),Z3715⟩,⟨Z647,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2765,Z3931⟩,⟨Z943,(R u101 Z1986 101),(R u108 Z3095 108),Z4137⟩⟩,⟨⟨Z173,(R u32 Z1200 32),Z2330,Z3514⟩,⟨Z499,(R Z1441 u96 96),Z2586,Z3783⟩,⟨Z721,(R (R Z1760 u97 97) u100 100),Z2798,Z3959⟩,⟨Z1002,(R u36 Z2028 36),Z3188,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3317⟩,⟨(R Z378 u16 16),(R Z1282 u81 81),Z2371,Z3614⟩,⟨Z544,(R u32 Z1514 32),(R u36 Z2650 36),Z3866⟩,⟨Z818,(R (R u36 Z1844 36) u44 44),(R Z2884 u64 64),Z4043⟩⟩,⟨⟨(R u65 Z69 65),Z1128,(R u108 Z2201 108),Z3372⟩,⟨(R u65 Z441 65),(R Z1338 u122 122),Z2426,Z3660⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1552 u96 96),Z2675,Z3910⟩,⟨Z924,(R u101 Z1938 101),(R u121 Z2942 121),Z4121⟩⟩,⟨⟨Z139,(R u85 Z1169 85),(R u108 (R Z2275 u100 100) 108),Z3488⟩,⟨Z474,(R Z1392 u123 123),Z2485,Z3756⟩,⟨Z656,Z1712,Z2770,Z3937⟩,⟨(R Z962 u17 17),(R u101 Z1996 101),(R u121 Z3138 121),Z4141⟩⟩,⟨⟨Z181,Z1214,Z2340,Z3521⟩,⟨Z504,(R u85 Z1475 85),(R Z2592 u122 122),Z3818⟩,⟨Z743,(R u36 Z1771 36),(R Z2804 u117 117),Z3973⟩,⟨(R Z1014 u28 28),Z2035,Z3198,(R Z1014 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1080 21),(R u108 Z2144 108),Z3322⟩,⟨Z393,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2375,Z3618⟩,⟨Z551,Z1525,(R u36 Z2657 36),Z3875⟩,⟨Z897,(R u101 Z1895 101),Z2894,Z4056⟩⟩,⟨⟨Z88,(R u21 Z1132 21),(R Z2222 u123 123),Z3418⟩,⟨(R u65 Z449 65),Z1358,Z2437,Z3666⟩,⟨(R u108 Z600 108),(R u32 Z1558 32),Z2682,(R (R Z3917 u63 63) u127 127)⟩,⟨Z929,(R u37 Z1959 37),(R u59 (R u57 Z3001 57) 59),Z4125⟩⟩,⟨⟨(R u36 Z151 36),Z1182,(R u101 Z2307 101),Z3500⟩,⟨Z484,Z1424,Z2560,Z3761⟩,⟨Z671,(R u36 Z1727 36),(R Z2778 u53 53),Z3944⟩,⟨Z971,Z2009,Z3178,(R (R Z4147 u63 63) u127 127)⟩⟩,⟨⟨(R Z193 u100 100),Z1221,Z2344,Z3545⟩,⟨Z512,(R u85 Z1488 85),Z2623,Z3828⟩,⟨Z771,Z1808,(R (R Z2832 u53 53) u63 63),Z4017⟩,⟨Z1036,Z2052,(R Z3206 u122 122),Z1036⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1103 85),(R u108 Z2156 108),Z3327⟩,⟨Z402,Z1316,Z2383,Z3639⟩,⟨Z557,Z1543,(R u36 Z2661 36),Z3881⟩,⟨Z903,(R u37 Z1908 37),Z2907,Z4062⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1144 21),(R u108 Z2255 108),Z3432⟩,⟨Z460,Z1373,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3708⟩,⟨Z612,Z1591,Z2691,Z3923⟩,⟨(R Z933 u81 81),(R u37 Z1969 37),(R u59 (R u57 Z3014 57) 59),Z4131⟩⟩,⟨⟨(R u36 Z159 36),(R u32 Z1193 32),(R u101 Z2320 101),Z3506⟩,⟨Z492,Z1434,(R Z2567 u58 58),Z3776⟩,⟨Z717,Z1756,Z2793,Z3953⟩,⟨(R Z983 u81 81),Z2019,(R (R Z3183 u58 58) u61 61),(R (R Z4153 u63 63) u127 127)⟩⟩,⟨⟨Z287,(R Z1230 u96 96),Z2354,Z3570⟩,⟨Z517,Z1500,Z2639,Z3832⟩,⟨Z775,(R u36 Z1824 36),(R (R Z2856 u117 117) u127 127),Z4026⟩,⟨Z1040,(R u121 Z2096 121),Z3301,Z1040⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1060 85),(R Z2112 u97 97),(R (R Z3313 u96 96) u127 127)⟩,⟨Z331,(R u121 Z1274 121),Z2365,Z3608⟩,⟨Z522,(R u32 Z1511 32),(R Z2646 u123 123),Z3862⟩,⟨Z808,(R (R u36 Z1840 36) u44 44),(R Z2881 u64 64),Z4034⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1109 85),(R (R Z2192 u41 41) u44 44),Z3337⟩,⟨(R u1 Z408 1),Z1331,(R Z2408 u63 63),Z3654⟩,⟨(R (R Z586 u16 16) u28 28),(R Z1548 u96 96),(R u36 Z2666 36),Z3907⟩,⟨Z921,(R u101 Z1934 101),(R u121 Z2939 121),Z4116⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1166 85),(R u108 Z2268 108),Z3439⟩,⟨Z471,(R Z1389 u123 123),(R u108 Z2474 108),Z3716⟩,⟨Z648,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2766,Z3932⟩,⟨Z944,(R u101 Z1987 101),(R u108 Z3097 108),Z4138⟩⟩,⟨⟨Z175,Z1201,Z2332,Z3515⟩,⟨Z501,(R Z1445 u96 96),(R Z2588 u122 122),Z3810⟩,⟨Z722,(R (R Z1761 u97 97) u100 100),Z2799,(R (R Z3960 u63 63) u127 127)⟩,⟨(R Z1010 u28 28),(R u36 Z2029 36),Z3192,(R (R Z4166 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1076,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3318⟩,⟨Z382,Z1288,Z2372,Z3615⟩,⟨Z546,(R u32 Z1515 32),(R u36 Z2653 36),Z3868⟩,⟨(R Z826 u96 96),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2885 u64 64),Z4047⟩⟩,⟨⟨(R u65 Z70 65),Z1129,(R u108 Z2203 108),Z3399⟩,⟨(R u65 Z443 65),(R Z1339 u122 122),(R Z2429 u127 127),Z3661⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1553,Z2677,Z3914⟩,⟨Z925,(R u101 Z1939 101),(R u121 Z2943 121),Z4122⟩⟩,⟨⟨Z141,(R u85 Z1170 85),Z2276,Z3491⟩,⟨Z475,(R Z1393 u123 123),(R u121 Z2516 121),Z3758⟩,⟨(R Z666 u69 69),(R u36 Z1723 36),Z2771,Z3938⟩,⟨Z967,(R u101 Z1997 101),(R u121 Z3150 121),Z4144⟩⟩,⟨⟨(R Z189 u100 100),Z1215,Z2341,Z3522⟩,⟨Z505,(R u85 Z1481 85),(R Z2593 u122 122),Z3820⟩,⟨(R Z749 u16 16),(R u36 Z1773 36),Z2806,Z3977⟩,⟨(R Z1015 u28 28),Z2046,Z3199,(R Z1015 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1081 21),(R u108 Z2145 108),Z3323⟩,⟨Z396,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2379,Z3619⟩,⟨Z554,Z1532,Z2658,Z3876⟩,⟨Z898,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2899,Z4057⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1140 21),(R u108 Z2250 108),Z3422⟩,⟨(R u65 Z450 65),(R (R Z1362 u25 25) u28 28),(R (R Z2456 u44 44) u64 64),Z3668⟩,⟨(R u108 Z601 108),(R u32 Z1559 32),Z2684,Z3918⟩,⟨(R Z930 u81 81),(R u37 Z1960 37),(R u59 (R u57 Z3002 57) 59),Z4126⟩⟩,⟨⟨Z155,(R u32 Z1187 32),(R u101 Z2310 101),Z3501⟩,⟨Z486,Z1428,(R (R Z2562 u49 49) u58 58),Z3762⟩,⟨(R Z694 u16 16),(R u36 Z1728 36),Z2790,Z3950⟩,⟨Z972,Z2011,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4150⟩⟩,⟨⟨(R Z270 u5 5),Z1224,Z2345,Z3564⟩,⟨Z513,(R u85 Z1490 85),Z2626,Z3829⟩,⟨Z772,Z1810,Z2838,Z4023⟩,⟨Z1037,Z2053,(R Z3207 u122 122),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1104 85),(R u108 Z2158 108),Z3328⟩,⟨Z403,Z1319,Z2386,Z3641⟩,⟨Z558,Z1544,Z2662,Z3895⟩,⟨(R Z904 u17 17),(R u37 Z1909 37),Z2908,Z4063⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1156 85),(R u108 Z2256 108),Z3433⟩,⟨Z462,Z1375,(R u108 Z2462 108),Z3710⟩,⟨Z619,Z1596,(R Z2698 u100 100),Z3924⟩,⟨(R Z934 u81 81),(R u37 Z1970 37),(R u59 (R u57 Z3015 57) 59),(R (R Z4132 u63 63) u127 127)⟩⟩,⟨⟨(R u36 Z160 36),Z1195,(R u101 Z2322 101),Z3509⟩,⟨Z495,Z1435,Z2577,Z3778⟩,⟨Z718,Z1757,Z2794,Z3954⟩,⟨(R Z985 u81 81),(R u36 Z2022 36),(R (R Z3184 u58 58) u64 64),Z4162⟩⟩,⟨⟨Z288,(R Z1232 u96 96),Z2358,Z3572⟩,⟨Z518,(R u32 Z1501 32),(R Z2641 u123 123),Z3854⟩,⟨Z776,(R u36 Z1831 36),(R (R Z2858 u117 117) u127 127),Z4030⟩,⟨Z1041,(R u121 Z2100 121),Z3302,Z1041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1062 85),Z2117,(R (R Z3314 u96 96) u127 127)⟩,⟨Z334,(R u121 Z1277 121),Z2369,Z3610⟩,⟨Z538,(R u32 Z1512 32),Z2647,Z3863⟩,⟨Z812,(R (R u36 Z1842 36) u44 44),Z2882,Z4040⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1111 85),(R u108 Z2198 108),Z3339⟩,⟨(R u65 Z434 65),(R Z1336 u122 122),Z2413,Z3656⟩,⟨(R (R Z587 u16 16) u44 44),(R Z1549 u96 96),(R u36 Z2667 36),Z3908⟩,⟨Z922,(R u101 Z1936 101),(R u121 Z2940 121),Z4117⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1167 85),(R u108 (R Z2271 u100 100) 108),Z3458⟩,⟨Z472,(R Z1390 u123 123),(R u108 Z2479 108),Z3746⟩,⟨Z650,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2767,Z3933⟩,⟨Z945,(R u101 Z1988 101),(R (R Z3100 u122 122) u123 123),Z4139⟩⟩,⟨⟨Z178,(R u32 Z1202 32),Z2333,Z3517⟩,⟨Z502,(R Z1446 u96 96),(R Z2589 u122 122),Z3813⟩,⟨Z723,Z1765,(R Z2802 u117 117),Z3964⟩,⟨(R Z1011 u28 28),(R u36 Z2030 36),Z3193,(R (R Z4167 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1077 21),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3319⟩,⟨Z384,Z1305,Z2373,Z3616⟩,⟨Z548,(R u32 Z1516 32),Z2654,Z3873⟩,⟨Z883,(R u101 Z1889 101),Z2887,(R (R Z4049 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1130 21),(R u108 Z2205 108),Z3412⟩,⟨(R u65 Z446 65),(R Z1340 u122 122),(R Z2432 u127 127),Z3663⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u32 Z1554 32),Z2678,Z3915⟩,⟨Z926,(R u101 Z1941 101),(R u121 Z2944 121),(R (R Z4123 u63 63) u127 127)⟩⟩,⟨⟨Z149,(R u85 Z1171 85),(R u37 Z2278 37),Z3495⟩,⟨Z478,Z1422,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3759⟩,⟨(R Z668 u69 69),(R u36 Z1724 36),(R Z2776 u53 53),(R (R Z3939 u63 63) u127 127)⟩,⟨Z969,(R u101 Z1998 101),(R (R Z3155 u117 117) u127 127),Z4145⟩⟩,⟨⟨(R Z191 u100 100),Z1218,Z2342,Z3524⟩,⟨Z507,(R u85 Z1482 85),Z2594,Z3823⟩,⟨Z756,(R u36 Z1774 36),Z2812,Z3979⟩,⟨Z1017,Z2047,Z3200,Z1017⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1085 21),(R u108 Z2147 108),Z3325⟩,⟨Z400,(R (R Z1314 u28 28) u58 58),Z2380,Z3620⟩,⟨Z555,Z1533,(R u36 Z2659 36),Z3878⟩,⟨Z899,(R u37 Z1906 37),Z2900,Z4058⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1142 21),(R u108 Z2252 108),Z3427⟩,⟨Z455,Z1369,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3670⟩,⟨(R u108 Z604 108),(R u32 Z1561 32),Z2686,Z3919⟩,⟨(R Z931 u81 81),(R u37 Z1961 37),(R u59 (R u57 Z3003 57) 59),Z4129⟩⟩,⟨⟨(R u36 Z156 36),Z1189,(R u101 Z2316 101),Z3503⟩,⟨Z488,Z1429,(R (R Z2563 u49 49) u58 58),Z3763⟩,⟨(R Z697 u16 16),(R Z1737 u33 33),Z2791,Z3951⟩,⟨Z980,(R u36 Z2016 36),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4151⟩⟩,⟨⟨Z284,Z1227,Z2346,Z3566⟩,⟨Z515,(R u85 Z1493 85),Z2630,Z3830⟩,⟨Z773,Z1811,Z2839,Z4024⟩,⟨Z1038,(R Z2058 u100 100),(R Z3209 u122 122),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1106 85),(R Z2168 u122 122),Z3331⟩,⟨Z404,Z1322,Z2387,Z3644⟩,⟨Z560,Z1545,(R u36 Z2663 36),Z3896⟩,⟨(R Z906 u17 17),(R u37 Z1913 37),Z2909,(R (R Z4064 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1157 85),(R u108 Z2259 108),Z3434⟩,⟨Z463,Z1378,(R u108 Z2467 108),Z3712⟩,⟨Z622,(R (R Z1601 u96 96) u127 127),Z2753,Z3929⟩,⟨Z936,(R u37 Z1972 37),Z3052,Z4133⟩⟩,⟨⟨(R u36 Z161 36),(R u32 Z1197 32),Z2325,Z3510⟩,⟨Z496,Z1436,Z2580,Z3780⟩,⟨Z719,Z1758,Z2796,Z3957⟩,⟨Z989,(R u36 Z2023 36),Z3186,Z4163⟩⟩,⟨⟨Z290,(R u121 Z1265 121),Z2359,Z3598⟩,⟨Z519,(R u32 Z1503 32),(R Z2642 u123 123),Z3859⟩,⟨Z804,(R u36 Z1834 36),Z2859,Z4031⟩,⟨(R u21 Z1044 21),(R u121 Z2102 121),Z3304,(R u21 Z1044 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1066 85),Z2135,(R (R Z3315 u96 96) u127 127)⟩,⟨Z335,(R u121 Z1280 121),Z2370,Z3613⟩,⟨Z541,(R u32 Z1513 32),Z2648,Z3864⟩,⟨Z814,(R (R u36 Z1843 36) u44 44),(R Z2883 u64 64),Z4042⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1112 85),(R u108 Z2200 108),Z3341⟩,⟨(R u65 Z437 65),(R Z1337 u122 122),Z2421,Z3658⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z1550 u96 96),Z2674,Z3909⟩,⟨Z923,(R u101 Z1937 101),(R u121 Z2941 121),Z4120⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1168 85),(R u108 (R Z2273 u100 100) 108),Z3460⟩,⟨Z473,(R Z1391 u123 123),(R u108 Z2480 108),Z3752⟩,⟨Z651,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2768,Z3936⟩,⟨Z946,(R u101 Z1995 101),(R u121 Z3137 121),(R (R Z4140 u63 63) u127 127)⟩⟩,⟨⟨Z179,Z1205,Z2335,Z3519⟩,⟨Z503,(R u21 Z1449 21),(R Z2591 u122 122),Z3817⟩,⟨Z737,(R u36 Z1770 36),(R Z2803 u117 117),Z3970⟩,⟨(R Z1013 u28 28),Z2031,Z3194,(R Z1013 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1078 21),(R (R Z2143 u44 44) u58 58),Z3321⟩,⟨Z391,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2374,Z3617⟩,⟨Z550,Z1519,(R u36 Z2655 36),Z3874⟩,⟨Z896,(R u101 Z1891 101),Z2888,Z4054⟩⟩,⟨⟨Z87,(R u21 Z1131 21),Z2211,Z3417⟩,⟨(R u65 Z447 65),Z1341,Z2435,Z3665⟩,⟨(R u108 Z598 108),(R u32 Z1556 32),Z2680,Z3916⟩,⟨Z927,Z1958,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4124⟩⟩,⟨⟨(R u36 Z150 36),Z1180,(R u37 Z2291 37),Z3496⟩,⟨Z479,Z1423,Z2541,Z3760⟩,⟨(R Z670 u69 69),(R u36 Z1726 36),(R Z2777 u53 53),Z3943⟩,⟨Z970,(R u101 Z2000 101),Z3158,Z4146⟩⟩,⟨⟨(R Z192 u100 100),Z1220,Z2343,Z3525⟩,⟨Z509,(R u85 Z1487 85),Z2613,Z3827⟩,⟨Z762,(R Z1791 u33 33),Z2813,(R (R Z3980 u63 63) u127 127)⟩,⟨Z1020,Z2051,(R Z3205 u122 122),Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1086 21),(R u108 Z2154 108),Z3326⟩,⟨Z401,Z1315,Z2382,Z3632⟩,⟨Z556,Z1536,Z2660,Z3879⟩,⟨Z901,(R u37 Z1907 37),Z2906,Z4061⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1143 21),(R u108 Z2253 108),Z3428⟩,⟨Z459,Z1372,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3691⟩,⟨(R u108 Z609 108),(R Z1579 u63 63),Z2688,Z3922⟩,⟨(R Z932 u81 81),(R u37 Z1962 37),(R u59 (R u57 Z3013 57) 59),Z4130⟩⟩,⟨⟨Z158,(R u32 Z1191 32),(R u101 Z2317 101),Z3505⟩,⟨Z491,Z1430,(R (R Z2565 u49 49) u58 58),Z3764⟩,⟨Z705,Z1755,Z2792,Z3952⟩,⟨Z982,(R u36 Z2017 36),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4152⟩⟩,⟨⟨Z285,(R Z1229 u96 96),Z2348,Z3569⟩,⟨Z516,Z1496,Z2636,Z3831⟩,⟨Z774,(R (R Z1813 u97 97) u100 100),Z2851,Z4025⟩,⟨Z1039,(R u121 Z2093 121),(R Z3210 u122 122),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1107 85),Z2170,Z3333⟩,⟨Z405,Z1325,Z2389,Z3645⟩,⟨Z565,Z1546,(R u36 Z2664 36),Z3897⟩,⟨(R Z908 u17 17),(R u37 Z1915 37),Z2910,Z4114⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1158 85),(R u108 Z2261 108),Z3436⟩,⟨Z469,Z1381,(R u108 Z2472 108),Z3713⟩,⟨Z645,(R (R Z1603 u96 96) u127 127),Z2764,Z3930⟩,⟨Z941,(R u101 Z1985 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4134⟩⟩,⟨⟨Z172,(R u32 Z1199 32),Z2329,Z3512⟩,⟨Z497,Z1440,Z2583,Z3782⟩,⟨Z720,(R (R Z1759 u97 97) u100 100),Z2797,Z3958⟩,⟨Z1001,Z2025,Z3187,(R (R Z4164 u63 63) u127 127)⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1268 121),Z2361,Z3602⟩,⟨Z520,(R u32 Z1504 32),(R Z2644 u123 123),Z3860⟩,⟨Z805,(R u36 Z1837 36),Z2872,Z4032⟩,⟨(R u21 Z1046 21),(R u121 Z2106 121),Z3307,(R u21 Z1046 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
