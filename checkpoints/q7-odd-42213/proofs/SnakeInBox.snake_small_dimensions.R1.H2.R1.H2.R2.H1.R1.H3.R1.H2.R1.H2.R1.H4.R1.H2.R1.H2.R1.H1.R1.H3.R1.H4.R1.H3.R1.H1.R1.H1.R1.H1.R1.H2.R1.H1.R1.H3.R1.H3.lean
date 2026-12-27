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
private def s2684278 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 1491107) (lf 286727) (lf 286727)) (lf 8412526040113757855906) (lf 1679437) (lf 141303419363565)) (node (node (lf 9887797121270329483268) (lf 14227767363) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707709976289488437388) (lf 1744981) (lf 3416479)) (node (lf 86321931657363) (lf 105015777091751) (lf 139103322218653) (lf 3539273)) (node (lf 1286173) (lf 4228243487) (lf 1071984270166999206) (lf 92368640737296))) (node (node (node (lf 9463472261) (lf 1925155) (lf 9463472261) (lf 9463472261)) (lf 57727649128485) (lf 1695823) (lf 1728691)) (node (node (lf 96217938911367) (lf 14363033684) (lf 96217938911367) (lf 96217938911367)) (lf 16040452239) (lf 14967038103) (lf 3490073)) (node (lf 7822230220957885309060) (lf 136901614297241) (lf 6375989279) (lf 3293533)) (node (lf 10551960982613777399830) (lf 581699) (lf 132506789388457) (lf 10201096216))) (node (node (node (lf 4764917767) (lf 125355600674856) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034123428) (lf 16040714383) (lf 141304224768237)) (node (node (lf 7674638256168252850316) (lf 16913186940) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833321) (lf 6376104027) (lf 3506473)) (node (lf 118208171532423) (lf 16845889723) (lf 193520556802128) (lf 3178861)) (node (lf 123705863954589) (lf 954875284410613892) (lf 68726792429613) (lf 12215091228))) (node (node (node (lf 2751537159) (lf 15772057652) (lf 2751537159) (lf 2751537159)) (lf 1053944579064430754) (lf 123709085573265) (lf 141304224751841)) (node (node (lf 15944596496403) (lf 16108011632) (lf 15944596496403) (lf 15944596496403)) (lf 169328817643556) (lf 68725987057749) (lf 3350935)) (node (lf 12416458905) (lf 95509714816837451367415836) (lf 1603338648727093284) (lf 3449251)) (node (lf 55528357437477) (lf 1477224662940811272) (lf 1957999) (lf 13087522846)))) (node (node (node (node (lf 1204357) (lf 1597603) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 7315497029) (lf 141303419363505)) (node (node (lf 95118293082253) (lf 15033172035) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 186922681532436) (lf 3547567)) (node (lf 117110136283283) (lf 100617327796375) (lf 139103053652125) (lf 3260747)) (node (lf 10478020865789331144716) (lf 105015642808479) (lf 1908841) (lf 14362476560))) (node (node (node (lf 11074117765) (lf 16107462768) (lf 11074117765) (lf 11074117765)) (lf 10920940888539839889416) (lf 6375989319) (lf 140754200363192)) (node (node (lf 1187857) (lf 14227955796) (lf 1187857) (lf 1187857)) (lf 7583703087) (lf 15101255893) (lf 3440925)) (node (lf 1252017190627065862) (lf 833265998702641304) (lf 123710025162959) (lf 3375457)) (node (lf 105014166282391) (lf 1859779) (lf 1117024664621449384) (lf 123155503644696))) (node (node (node (lf 11208302727) (lf 131952670539816) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034107016) (lf 7583965263) (lf 139105067180221)) (node (node (lf 1543675923) (lf 15772418144) (lf 1543675923) (lf 1543675923)) (lf 1080961229026328744) (lf 16846135515) (lf 3244331)) (node (lf 7896026205551489900690) (lf 1548349) (lf 15101304993) (lf 3211631)) (node (lf 123705863938193) (lf 127008023109831) (lf 139104396091621) (lf 125354795368476))) (node (node (node (lf 1677860873) (lf 1491011) (lf 1677860873) (lf 1677860873)) (lf 7315267629) (lf 132505178579089) (lf 141304157634784)) (node (node (lf 46732801122323) (lf 16108052592) (lf 46732801122323) (lf 46732801122323)) (lf 103916265447603) (lf 68725987057693) (lf 3473729)) (node (lf 10404224882845128286226) (lf 103915996946589) (lf 1062977070778040516) (lf 3416479)) (node (lf 88255274378863047984037892) (lf 647245) (lf 13503521126143666798638) (lf 125354929586206)))) (node (node (node (node (lf 1335431) (lf 1753251) (lf 1335431) (lf 1335431)) (lf 100616656707719) (lf 15906513101) (lf 8892402629997261095088)) (node (node (lf 112711552966797) (lf 1884227) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 14295916741) (lf 3178773)) (node (lf 117110136316053) (lf 828762948696850582) (lf 9298154428528259072156) (lf 3391829)) (node (lf 121508719730829) (lf 175926021685296) (lf 7584161833) (lf 16644177936))) (node (node (node (lf 13221798021) (lf 16912769148) (lf 13221798021) (lf 13221798021)) (lf 101716168335525) (lf 14027448519) (lf 1135045110511911098)) (node (node (lf 114909770817679) (lf 138552693194836) (lf 114909770817679) (lf 114909770817679)) (lf 7583703081) (lf 15101255833) (lf 3227941)) (node (lf 100615985504407) (lf 4094124059) (lf 122609976598687) (lf 3490145)) (node (lf 7010483411371519295630) (lf 6778691653) (lf 1958123) (lf 15771828248))) (node (node (node (lf 13355835527) (lf 12080144436) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 7583965261) (lf 1153060609606910172)) (node (node (lf 14161191059) (lf 15436906596) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 16846119067) (lf 3211569)) (node (lf 1261021641035644936) (lf 68723570860085) (lf 9445746397716005126304) (lf 3375473)) (node (lf 303139) (lf 963883583311200390) (lf 139104396091565) (lf 131951865233436))) (node (node (node (lf 92918464454791) (lf 15033876576) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 1080987069898670224) (lf 3187075)) (node (node (lf 29138736029701) (lf 16913358972) (lf 29138736029701) (lf 29138736029701)) (lf 101716973625493) (lf 105181121517887267174711324) (lf 3211591)) (node (lf 120407194837147) (lf 851282596235411612) (lf 1062977070777794724) (lf 3539325)) (node (lf 99517145063557) (lf 1679555) (lf 1080995317913600174) (lf 131951999451166)))) (node (node (node (node (lf 873787397950718084) (lf 15302156388) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298439) (lf 13758931085) (lf 2056403)) (node (node (lf 87420906365063) (lf 16107724912) (lf 87420906365063) (lf 87420906365063)) (lf 11745419407) (lf 990909030104334484) (lf 3375385)) (node (lf 117110136283269) (lf 101717107974297) (lf 6510338127) (lf 3539285)) (node (lf 8117414157133615939724) (lf 21475344432) (lf 136905372803303) (lf 10939990040))) (node (node (node (lf 2617319431) (lf 13087604776) (lf 2617319431) (lf 2617319431)) (lf 128105521160359) (lf 16040714439) (lf 208915598770236)) (node (node (lf 97317584773257) (lf 1753195) (lf 97317584773257) (lf 97317584773257)) (lf 97318524493969) (lf 16711950489) (lf 3326247)) (node (lf 100615985488019) (lf 12685107355) (lf 53332690051153) (lf 3424613)) (node (lf 8191210140627843072142) (lf 117111747289221) (lf 68727060930661) (lf 86871887822876))) (node (node (node (lf 7305658333200028598407) (lf 123157382692916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433763) (lf 7583965201) (lf 1153060608667254972)) (node (node (lf 12013756563) (lf 16644866148) (lf 12013756563) (lf 12013756563)) (lf 6863008549520194945170) (lf 68725987057755) (lf 3506485)) (node (lf 10805780631) (lf 4094009373) (lf 59930430971941) (lf 3482023)) (node (lf 1466531) (lf 7047094341) (lf 139104127393965) (lf 10940039198))) (node (node (node (lf 92919001325701) (lf 1925302) (lf 92919001325701) (lf 92919001325701)) (lf 15906218149) (lf 14698602707) (lf 3260675)) (node (lf 46732801187861) (lf 846776247694688404) (lf 121510733455517) (lf 3408201)) (node (lf 120409073901723) (lf 1135011022027194524) (lf 131407143526567) (lf 3539327)) (node (lf 125906229502117) (lf 1794255) (lf 13577312605488510992432) (lf 11275624488))))) (node (node (node (node (node (lf 286739) (lf 548899) (lf 286739) (lf 286739)) (lf 8412490009117514285188) (lf 6241787981) (lf 132507192107217)) (node (node (lf 86321394720901) (lf 14228676692) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 51132995510293) (lf 3449251)) (node (lf 99516071190675) (lf 105015777091735) (lf 139103053717709) (lf 3162443)) (node (lf 33537051025429) (lf 516143) (lf 1044962122311188646) (lf 98965710602256))) (node (node (node (lf 10000343173) (lf 1335403) (lf 10000343173) (lf 10000343173)) (lf 57727649128457) (lf 5436465223) (lf 137454121795762)) (node (node (lf 113810124955783) (lf 123159530176596) (lf 113810124955783) (lf 113810124955783)) (lf 8781505959783715618958) (lf 14430036119) (lf 3522841)) (node (lf 1237015) (lf 136901614280873) (lf 12913153249393756454942) (lf 3342685)) (node (lf 10551960982613777399822) (lf 1614019) (lf 136904835899561) (lf 13087473688))) (node (node (node (lf 4765048839) (lf 15436415016) (lf 4765048839) (lf 4765048839)) (lf 8560081976655523119240) (lf 8781650092566125265038) (lf 141304224768221)) (node (node (lf 7674638256168252850312) (lf 125359358771296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833297) (lf 6241869851) (lf 3522857)) (node (lf 118209782210711) (lf 12550824091) (lf 15101321437) (lf 3244397)) (node (lf 88521357598865) (lf 1026932878448541828) (lf 110016382146554406048989228) (lf 116558702215196))) (node (node (node (lf 22541666164741) (lf 131953475846196) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 132505178595473) (lf 141304224686305)) (node (node (lf 29138736029715) (lf 2031846) (lf 29138736029715) (lf 29138736029715)) (lf 169328817643540) (lf 53332555767837) (lf 3375425)) (node (lf 12416393353) (lf 103916399665309) (lf 13134568226422339960868) (lf 3187075)) (node (lf 55528894308389) (lf 1477237857080344584) (lf 7584211023) (lf 116558836432926)))) (node (node (node (node (lf 1335429) (lf 14227767331) (lf 1335429) (lf 1335429)) (lf 1324083581831888902) (lf 7315628109) (lf 141303419347121)) (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 1531274456545656852) (lf 3293453)) (node (lf 86321931657349) (lf 105015642742935) (lf 9298167940976811344076) (lf 3293515)) (node (lf 10478164998020038606868) (lf 105015844192430) (lf 7584161893) (lf 123154966773776))) (node (node (node (lf 13221601413) (lf 2031651) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929608) (lf 7449731143) (lf 16980599003)) (node (node (lf 10035389090457605750792) (lf 15772319828) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3288703017) (lf 16711868629) (lf 3522845)) (node (lf 87421443301523) (lf 1116994424628740264) (lf 123710025162911) (lf 3408225)) (node (lf 87421577519247) (lf 1613893) (lf 893035) (lf 125354526933016))) (node (node (node (lf 13355786375) (lf 16644374568) (lf 13355786375) (lf 13355786375)) (lf 385069) (lf 5436465169) (lf 141304224653533)) (node (node (lf 1812127763) (lf 131956428636256) (lf 1812127763) (lf 1812127763)) (lf 1080961229026328720) (lf 14832853147) (lf 3260715)) (node (lf 1253401) (lf 4094124085) (lf 17248821457) (lf 3285391)) (node (lf 1008894837821505688) (lf 118211393151111) (lf 132507057823949) (lf 15436316700))) (node (node (node (lf 2751602697) (lf 1597622) (lf 2751602697) (lf 2751602697)) (lf 4094009381) (lf 132506252353681) (lf 141304157569248)) (node (node (lf 15944596496389) (lf 2031723) (lf 15944596496389) (lf 15944596496389)) (lf 101716973740197) (lf 68725718556749) (lf 3506497)) (node (lf 10404369013426366930962) (lf 139100905971885) (lf 1062977070778040484) (lf 3441021)) (node (lf 99517413531813) (lf 745551) (lf 132507192058063) (lf 15436333086)))) (node (node (node (node (lf 1597575) (lf 15033172003) (lf 1597575) (lf 1597575)) (lf 127005875314855) (lf 14027432077) (lf 9445818464106941382832)) (node (node (lf 918828892453707908) (lf 1884355) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702671) (lf 14832804037) (lf 3277077)) (node (lf 99516339626117) (lf 855785096552431766) (lf 1826911) (lf 3424597)) (node (lf 6936696433977169445004) (lf 175926021685296) (lf 132506789404901) (lf 85772107743256))) (node (node (node (lf 7231862348606289805445) (lf 98967321215016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447402149) (lf 16040730831) (lf 2072701)) (node (node (lf 114910844559503) (lf 15034138720) (lf 114910844559503) (lf 114910844559503)) (lf 62125695639569) (lf 16711868569) (lf 3309861)) (node (lf 118208171548823) (lf 4228341787) (lf 1008928926708973774) (lf 3514795)) (node (lf 8191075032088930599054) (lf 5704818693) (lf 1925347) (lf 131951596797976))) (node (node (node (lf 11208417415) (lf 13087703092) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 62128917192781) (lf 1153060609606910140)) (node (node (lf 10403111059) (lf 15301697636) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 9224371956933029675162) (lf 3391797)) (node (lf 153933305790472) (lf 4094074925) (lf 15504023779) (lf 3408241)) (node (lf 319523) (lf 1035941177349128326) (lf 132507057627309) (lf 16644276252))) (node (node (node (lf 92919001325703) (lf 15302312036) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 14430150867) (lf 3195139)) (node (node (lf 46730922074117) (lf 16644964464) (lf 46730922074117) (lf 46730922074117)) (lf 846777897163571364) (lf 139103322218715) (lf 3227975)) (node (lf 102814874558611) (lf 1135011022429913260) (lf 131407277777095) (lf 3359103)) (node (lf 125906229469349) (lf 1794253) (lf 1076488969238724782) (lf 16644292638)))) (node (node (node (node (lf 1409359877) (lf 1884195) (lf 1409359877) (lf 1409359877)) (lf 6715398561535624495238) (lf 15906611405) (lf 2056371)) (node (node (lf 113809185431687) (lf 2031683) (lf 113809185431687) (lf 113809185431687)) (lf 16040452263) (lf 14430134471) (lf 3408153)) (node (lf 6641530511650192507012) (lf 136901614297269) (lf 53332689936415) (lf 3359067)) (node (lf 8117414155484147122316) (lf 21475328048) (lf 132506789404841) (lf 92369177608216))) (node (node (node (lf 4764803079) (lf 116559507521576) (lf 4764803079) (lf 4764803079)) (lf 101716168319113) (lf 13893165199) (lf 208915598639164)) (node (node (lf 6493974569610265067656) (lf 1925334) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 123159665344664) (lf 3408169)) (node (lf 118208171532435) (lf 16845873339) (lf 1585320401457348688) (lf 3457381)) (node (lf 8191210140077751713934) (lf 125907840311429) (lf 62129722662989) (lf 10469269532))) (node (node (node (lf 1122313) (lf 125356405981236) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 62128917192721) (lf 7449862207)) (node (node (lf 14161240211) (lf 138553766936676) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 53332555816989) (lf 3522869)) (node (lf 10268893321) (lf 8389107757) (lf 59930162274341) (lf 3506545)) (node (lf 1859747) (lf 5436383241) (lf 8855504637150434525356) (lf 92369580261406))) (node (node (node (lf 92919001391241) (lf 16107618416) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 14430134419) (lf 3293443)) (node (lf 46732801122309) (lf 846777897163456660) (lf 139103053766813) (lf 3424585)) (node (lf 981886983952629915) (lf 1564735) (lf 127008828350631) (lf 83572547584016)) (node (lf 125905692565637) (lf 1925327) (lf 13577312605488510795824) (lf 12080021539))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526037914533249156) (lf 7315529805) (lf 132507192107185)) (node (node (lf 95117487743109) (lf 1753155) (lf 95117487743109) (lf 95117487743109)) (lf 3288719399) (lf 186923151433796) (lf 3482023)) (node (lf 99516339626131) (lf 101717107859607) (lf 121510330736797) (lf 3195211)) (node (lf 51129237069845) (lf 516127) (lf 1071984270166769830) (lf 12214992912))) (node (node (node (lf 11074084997) (lf 1925283) (lf 11074084997) (lf 11074084997)) (lf 10920688686960707141640) (lf 6376005711) (lf 17249018089)) (node (node (lf 927837190414786694) (lf 125358553464916) (lf 927837190414786694) (lf 927837190414786694)) (lf 1450033) (lf 122609976533143) (lf 3293467)) (node (lf 17044108140563) (lf 136901614280857) (lf 123710025195735) (lf 3211615)) (node (lf 88521357615247) (lf 1630403) (lf 136905372803241) (lf 116558433779736))) (node (node (node (lf 9597689991) (lf 11275165736) (lf 9597689991) (lf 9597689991)) (lf 8560118005452542083208) (lf 1712209) (lf 141304224768189)) (node (node (lf 7674638256168252833928) (lf 15436873824) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 1558297154291458074) (lf 3162411)) (node (lf 118209782145159) (lf 16845856923) (lf 17248821471) (lf 3309933)) (node (lf 123705863954577) (lf 1630279) (lf 110016824881924623630434348) (lf 14362574876))) (node (node (node (lf 1677795333) (lf 16644472884) (lf 1677795333) (lf 1677795333)) (lf 3288703013) (lf 132506252353741) (lf 141303956250849)) (node (node (lf 46730922074131) (lf 16913318012) (lf 46730922074131) (lf 46730922074131)) (lf 169328347742228) (lf 68725987057741) (lf 3408193)) (node (lf 6789122479188201341064) (lf 139100906021045) (lf 130307766132901) (lf 3219847)) (node (lf 55528088969221) (lf 1477237857751449608) (lf 7584210991) (lf 14362591262)))) (node (node (node (node (lf 1597573) (lf 14228414548) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 14027432133) (lf 9445818464107210014928)) (node (node (lf 112711552868493) (lf 15301640259) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 1531274456545656852) (lf 3211535)) (node (lf 99516339658901) (lf 855785096552530086) (lf 8265136760400524181660) (lf 3342667)) (node (lf 103914386186381) (lf 105015844126878) (lf 62129454227497) (lf 125353990062096))) (node (node (node (lf 11074183301) (lf 2031779) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331913224) (lf 5302181903) (lf 16980598971)) (node (node (lf 88520417992841) (lf 131955623329876) (lf 88520417992841) (lf 88520417992841)) (lf 7583703085) (lf 14430150809) (lf 3359007)) (node (lf 100615582834835) (lf 1116994424628641944) (lf 123710025097375) (lf 3440993)) (node (lf 105014032031895) (lf 5704884293) (lf 909419) (lf 15436283928))) (node (node (node (lf 10134610055) (lf 138549740404776) (lf 10134610055) (lf 10134610055)) (lf 483373) (lf 62128917192783) (lf 141304224653501)) (node (node (lf 10134659219) (lf 16644833376) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 14967070875) (lf 3309867)) (node (lf 1261021641035644936) (lf 4094124061) (lf 15101206689) (lf 3309935)) (node (lf 1008894837687255184) (lf 127007486173319) (lf 132507057823917) (lf 10469859356))) (node (node (node (lf 2751668233) (lf 14228570196) (lf 2751668233) (lf 2751668233)) (lf 7315365933) (lf 1080987069898670284) (lf 141303889133792)) (node (node (lf 29139004497941) (lf 2031851) (lf 29139004497941) (lf 29139004497941)) (lf 103915996995749) (lf 68725718556701) (lf 3522881)) (node (lf 87421711769747) (lf 139100905971869) (lf 1044961022799544484) (lf 3473789)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 132507192058031) (lf 10604077086)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (lf 127004935774343) (lf 14832738501) (lf 9445818463007429755056)) (node (node (lf 1171471) (lf 1597547) (lf 1171471) (lf 1171471)) (lf 16040468655) (lf 14832803989) (lf 3227927)) (node (lf 117108525670533) (lf 855784546461073558) (lf 6510338139) (lf 3473749)) (node (lf 8117288054694580748428) (lf 21475344444) (lf 136904835916005) (lf 86871619387416))) (node (node (node (lf 1105927) (lf 12215189544) (lf 1105927) (lf 1105927)) (lf 101716705222823) (lf 14027448463) (lf 68726792364093)) (node (node (lf 97316510998665) (lf 15302574180) (lf 97316510998665) (lf 97316510998665)) (lf 7583703057) (lf 16711950549) (lf 3211559)) (node (lf 100615582834823) (lf 12819341499) (lf 1008928926708908190) (lf 3539297)) (node (lf 8191210140627843104918) (lf 6778560517) (lf 2056427) (lf 16644243480))) (node (node (node (lf 13355901063) (lf 116560312827956) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 7584096337) (lf 1153060609606779068)) (node (node (lf 12013723795) (lf 15772450916) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 1810525) (lf 3424565)) (node (lf 153933305774088) (lf 4094074909) (lf 8634112179769926238370) (lf 3441009)) (node (lf 1351843) (lf 5436399685) (lf 139104127590605) (lf 138548935098396))) (node (node (node (lf 84122371432581) (lf 1884342) (lf 84122371432581) (lf 84122371432581)) (lf 12684992677) (lf 14698586323) (lf 3227907)) (node (node (lf 46732801155093) (lf 138554572243056) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163571348) (lf 123709890977949) (lf 3293511)) (node (lf 120407060603027) (lf 1135011022429913244) (lf 128108608413863) (lf 3383707)) (node (lf 125905424130181) (lf 1925325) (lf 1974385) (lf 138549069316126)))) (node (node (node (node (lf 4630585349) (lf 1884323) (lf 4630585349) (lf 4630585349)) (lf 8486285992611741450374) (lf 15906480269) (lf 1859795)) (node (node (lf 96217938927759) (lf 2031811) (lf 96217938927759) (lf 96217938927759)) (lf 12819226767) (lf 14430134423) (lf 3424537)) (node (lf 7822122132367603810436) (lf 101717107875993) (lf 6510338079) (lf 3178845)) (node (lf 8117414157133615890572) (lf 1597507) (lf 136904835915945) (lf 98966247473176))) (node (node (node (lf 1543626759) (lf 14362673192) (lf 1543626759) (lf 1543626759)) (lf 101716705222793) (lf 16040845519) (lf 1711436585126035516)) (node (node (lf 7674566190327676371080) (lf 16107880560) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849681) (lf 136354475966616) (lf 3424553)) (node (lf 118209782145171) (lf 12819325107) (lf 193520556818524) (lf 3506533)) (node (lf 88521357631641) (lf 125908377182341) (lf 62129722662957) (lf 92369446043676))) (node (node (node (lf 22541666164743) (lf 15436513332) (lf 22541666164743) (lf 22541666164743)) (lf 1925295) (lf 101553901350691461298487312) (lf 210014103650366)) (node (node (lf 7748434236364146507923) (lf 1884267) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661720085) (lf 68725718605909) (lf 3178813)) (node (lf 10805780629) (lf 8389107741) (lf 1603340847951945796) (lf 3539313)) (node (lf 1351717) (lf 7047094281) (lf 9298240007368015970476) (lf 98966650126366))) (node (node (node (lf 684626317392527492) (lf 2031798) (lf 684626317392527492) (lf 684626317392527492)) (lf 15906349229) (lf 14698569875) (lf 3326211)) (node (lf 83418980732527781374738436) (lf 101717107957927) (lf 139103322218701) (lf 3457353)) (node (lf 981886983818403986) (lf 4228341791) (lf 131407143297191) (lf 85771570872336)) (node (lf 125906229436549) (lf 1794243) (lf 13577312605488242360368) (lf 12080930868))))) (node (node (node (node (node (lf 1106053) (lf 1335363) (lf 1106053) (lf 1106053)) (lf 8412526040113556504708) (lf 6241755205) (lf 141303419363537)) (node (node (lf 112709673787525) (lf 1753283) (lf 112709673787525) (lf 112709673787525)) (lf 4228259887) (lf 186923151433748) (lf 3514795)) (node (lf 117108525670547) (lf 105015642841255) (lf 139103053717661) (lf 3244363)) (node (lf 51131384569883) (lf 105015911309471) (lf 1071983720075411622) (lf 116557896908816))) (node (node (node (lf 13221568645) (lf 16107044899) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929636) (lf 7449747535) (lf 17249018041)) (node (node (lf 927837191354310790) (lf 15436775508) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288719401) (lf 999917328870719638) (lf 3326235)) (node (lf 17044108140551) (lf 136901614182553) (lf 123710025195679) (lf 3318163)) (node (lf 105014166282395) (lf 1728707) (lf 1117024664621465768) (lf 14362542104))) (node (node (node (lf 10134560903) (lf 15771959336) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123400) (lf 6510223439) (lf 139105067180253)) (node (node (lf 1204243) (lf 15033262176) (lf 1204243) (lf 1204243)) (lf 797232803100295312) (lf 14832853203) (lf 3195179)) (node (lf 7895918115861830975622) (lf 9224227824150620029082) (lf 15101305041) (lf 3342701)) (node (lf 88521223381137) (lf 1468216364241534982) (lf 110016824868412175078228012) (lf 123155772080156))) (node (node (node (lf 22541666230281) (lf 138550545711156) (lf 22541666230281) (lf 22541666230281)) (lf 4094042157) (lf 123709085556881) (lf 141304157634800)) (node (node (lf 29139004465171) (lf 16107044971) (lf 29139004465171) (lf 29139004465171)) (lf 1387141674136010772) (lf 53332555702301) (lf 3440961)) (node (lf 1269787) (lf 139100906021021) (lf 130307497435301) (lf 3391869)) (node (lf 55528894275589) (lf 1477237857751433224) (lf 7449731119) (lf 123155906297886)))) (node (node (node (node (lf 1204359) (lf 1753123) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 14832771277) (lf 9445818464107210014896)) (node (node (lf 95118293049477) (lf 15302418532) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 14832804051) (lf 3457297)) (node (lf 99516071190661) (lf 855785096552530070) (lf 9298167940976811278492) (lf 3178833)) (node (lf 88521223348365) (lf 4228358193) (lf 7047258153) (lf 131951059927056))) (node (node (node (lf 13221666949) (lf 16912449571) (lf 13221666949) (lf 13221666949)) (lf 97318121824421) (lf 7449862223) (lf 16846119099)) (node (node (lf 97317584773263) (lf 16644735060) (lf 97317584773263) (lf 97317584773263)) (lf 3288670225) (lf 16711950551) (lf 3522847)) (node (lf 87421443301511) (lf 1116994424494424216) (lf 122610245099679) (lf 3473761)) (node (lf 105014032031887) (lf 6778626117) (lf 1941739) (lf 10201423896))) (node (node (node (lf 11208351879) (lf 12215287860) (lf 11208351879) (lf 11208351879)) (lf 483375) (lf 6510223437) (lf 141304224522429)) (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 14698569883) (lf 3326251)) (node (lf 153933305790484) (lf 8389107771) (lf 17248821409) (lf 3342703)) (node (lf 1335331) (lf 127008023044231) (lf 139104396091597) (lf 15771861020))) (node (node (node (lf 84122371432583) (lf 1753270) (lf 84122371432583) (lf 84122371432583)) (lf 11879686309) (lf 1008921229322190992) (lf 3162371)) (node (node (lf 46731190542357) (lf 16912449643) (lf 46731190542357) (lf 46731190542357)) (lf 103916265447589) (lf 105181121531399715726917660) (lf 3547567)) (node (lf 102815008792731) (lf 139100905906333) (lf 1062975421309026468) (lf 3506557)) (node (lf 125905692598437) (lf 1695949) (lf 131407143362735) (lf 15771877406)))) (node (node (node (node (lf 1597587) (lf 15301640227) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 15906480325) (lf 2056419)) (node (node (lf 9961593105863934074886) (lf 16107044931) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819226791) (lf 14295802005) (lf 3277079)) (node (lf 117110136348821) (lf 101717107974313) (lf 53332690034719) (lf 3490133)) (node (lf 8117414157133615939732) (lf 175926021685296) (lf 128108608659625) (lf 10200834072))) (node (node (node (lf 1543577607) (lf 11274838056) (lf 1543577607) (lf 1543577607)) (lf 97318121824393) (lf 14966972615) (lf 208915598770268)) (node (node (lf 97317584773261) (lf 1884374) (lf 97317584773261) (lf 97317584773261)) (lf 91882494582086001678942224) (lf 16711852185) (lf 3227943)) (node (lf 118209782161559) (lf 12685107379) (lf 1843297) (lf 3391845)) (node (lf 8191210140627843104910) (lf 125908377247941) (lf 1941613) (lf 138548666662936))) (node (node (node (lf 13356032135) (lf 14362771508) (lf 13356032135) (lf 13356032135)) (lf 1925293) (lf 6510223377) (lf 1139548160517701820)) (node (node (lf 14161207443) (lf 131956697071716) (lf 14161207443) (lf 14161207443)) (lf 12550824083) (lf 53332555817045) (lf 3473717)) (node (lf 10268893333) (lf 8389107765) (lf 1876069) (lf 3457393)) (node (lf 1368227) (lf 4765294601) (lf 139104127590573) (lf 10603487262))) (node (node (node (lf 92918464454789) (lf 1491051) (lf 92918464454789) (lf 92918464454789)) (lf 11611185293) (lf 14295916691) (lf 3252619)) (node (node (lf 29139004465157) (lf 16913465468) (lf 29139004465157) (lf 29139004465157)) (lf 828761849185206420) (lf 139103053766869) (lf 3342663)) (node (lf 102815008776339) (lf 1135011022429847708) (lf 131407143526599) (lf 3408255)) (node (lf 99517413499013) (lf 1695939) (lf 13577312605488510992464) (lf 11274616867)))) (node (node (node (node (lf 4630683653) (lf 876579) (lf 4630683653) (lf 4630683653)) (lf 1384489) (lf 8707854109071898083468) (lf 1859763)) (node (node (lf 113810124972175) (lf 16912449603) (lf 113810124972175) (lf 113810124972175)) (lf 16040583343) (lf 14967038151) (lf 3473689)) (node (lf 7822230218758660702340) (lf 136901614297257) (lf 6376087583) (lf 3277149)) (node (lf 1302559) (lf 565315) (lf 136905372803301) (lf 12215058456))) (node (node (node (lf 2617434119) (lf 123156577386536) (lf 2617434119) (lf 2617434119)) (lf 6789194545579406164104) (lf 14966972559) (lf 1711436585126035516)) (node (node (lf 7674638247921714299016) (lf 2031830) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318390276241) (lf 1794139) (lf 3457321)) (node (lf 100615985488007) (lf 12819325083) (lf 193520556818512) (lf 3539301)) (node (lf 88521357631633) (lf 1026937276964839618) (lf 68726792429645) (lf 98966515908636))) (node (node (node (lf 1677795335) (lf 12080472116) (lf 1677795335) (lf 1677795335)) (lf 1532067) (lf 132506252353743) (lf 141304224751857)) (node (node (lf 1220629) (lf 1925350) (lf 1220629) (lf 1220629)) (lf 1387141674136010772) (lf 53332555767885) (lf 3277117)) (node (lf 10268876937) (lf 68723570810909) (lf 1603340847951945764) (lf 3252619)) (node (lf 29140078370853) (lf 1477237857751449668) (lf 9298226494919463764140) (lf 12215107614))) (node (node (node (lf 756688309476966532) (lf 16912924796) (lf 756688309476966532) (lf 756688309476966532)) (lf 15906218125) (lf 8043744303020015894674) (lf 3350935)) (node (lf 83418980840616371454885892) (lf 101717107957911) (lf 123709890863261) (lf 3490121)) (node (lf 981886983952621714) (lf 516155) (lf 1071984270166999238) (lf 86871082516496)) (node (lf 6641602578041397330052) (lf 1053962173398220994) (lf 13577312604388730732592) (lf 1490979))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5432b85070fa5 0x1d8439648f98692 0x14f447ec69d11f7 0x7dc1b482fa91ff) (w 0xb3418749018226 0x44c0f882fa9207 0x9d413b8192920b 0x1a0c3b58636920f)) (q (w 0x162c2b187391213 0x1cda485c5b90762 0x158c3a9890d8ed2 0x3d4171490f8bfe) (w 0x244e3b487669223 0x245e31b89158e56 0x10540cd49198a7a 0x187c2c0491b8832))) (q (q (w 0x67419c817e923b 0x43c00c491f832a 0x1dd43b949218206 0x536077814c9247) (w 0x24961aa80ed05c5 0x249e16a82d302f9 0x218c43385c910b5 0x1b543b086a89253)) (q (w 0x24ae3b486e48d53 0x1ca2496c7650e09 0x24be29f87730eea 0x1c42498c7610da9) (w 0x24d639589338ed2 0x1cc249bc2130b05 0x24ee37589398e66 0xe5e1cb893d8a7e)))) (q (q (q (w 0xe4449fc92b0da5 0x1b4c17242df85be 0x1c4a4a0c6810723 0x85402c49438ec2) (w 0x251e3ba86e2928b 0x6ca4a4c1eb04c1 0x1dd43a8494b837a 0x253e2e48658929b)) (q (w 0xfb436687270e15 0x844188495184a2 0x255616882f492a7 0x19524abc1090031) (w 0x1b3a4acc4d50692 0x1952367c2510cfe 0x18b4130495b86da 0x257e1bd839892bb))) (q (q (w 0xbd234ac75f0d29 0x24ec1cc4961859a 0x9bc13049638a7e 0x259e3b486d292cb) (w 0x2276416889d0031 0x1c5c4b4c7330db1 0x25b624482e512d7 0x122439d87590e29)) (q (w 0x24d42a0496f8ac2 0x25ce109858492e3 0x45c4bac36d05e9 0x25e6106831292ef) (w 0x25ee34087110911 0x251c3b9497d8e56 0x25fe49f839a928f 0x1c5a4c0c9710919))))) (q (q (q (q (w 0xc8c31449838e66 0x261e2db8658930b 0x134a4c4c6210621 0x13ec1ff498b8c56) (w 0x1b363668250931b 0x91a3b9c94d0ee5 0x5d4269494d842a 0x1f8400c498f88fa)) (q (w 0xc4440047e18fb2 0x25d24c8c1d703b2 0x25f429f4975859a 0x96c16c497d8a3a) (w 0x24c6498876a9327 0x265e31d899585c6 0x266607684e906be 0x18ea4cdc7610ed5))) (q (q (w 0x4644ab499d9262 0x267e308866a92af 0x24fc17149a18bbe 0x26764ce82e09347) (w 0x1e7a4d2c56b1149 0x213a4d3c79d0636 0x269c4d4c321064a 0x26ae2b587aa934f)) (q (w 0x1d9a4d6c2130f3d 0x26c61ca89af9256 0xb824d9c7690d75 0x1d8437349319262) (w 0x26de1cd89b58d7a 0x6c421b84cd0a65 0x18bc31144cd8372 0xd7c274899c9373)))) (q (q (q (w 0x26ee17e8328933b 0x6fc3c983550735 0xe141cc49bd8372 0x26f64de8795137f) (w 0x7740f185b71355 0x1af43ab82270bfe 0x1b9c37486830d0a 0x27063b086fa9357)) (q (w 0x27161f289c38e5a 0x272603589c78a7e 0x19d24e5c06b0ef5 0x1436489cd8ebe) (w 0x27462b487aa939f 0x15a42b682790bb9 0x9cc13c824893a7 0x18c431149d58bba))) (q (q (w 0x27661b5826093af 0x27624edc7610d79 0x277617a89d986ca 0x1c1a4efc4ab0f4d) (w 0x27361f68005139a 0x188c18783410c61 0x245c29d49e185aa 0x278e3b3863a922f)) (q (w 0x245431d49e58d02 0xbda4f4c54113cf 0xef44e949499292 0x27b61ab82e093d7) (w 0x18ea4f7c2cd05ed 0x16dc4e849f186ae 0x1be24e8c3ab0762 0x26f24f9c7110ed2)))))) (q (q (q (q (q (w 0xc24166879d1356 0x1e7c1588209060e 0x27d64d6879a937b 0x11542bd8575137a) (w 0x134c0b88792937b 0x1cb42a084d509c6 0x147437d87950d06 0x1e6c03589c907ca)) (q (w 0xf144de877b135a 0x1ecc22a89df0f4a 0x11e431586230cbe 0xe943d883c907fe) (w 0x134a4dec57b0f4e 0x27d24e4c17109f6 0x197c3d989bd0b22 0x27d61678260937b))) (q (q (w 0xac41ef89d10bfd 0x1d5c4d6879b0b22 0x1cbc34186850df6 0x15ec2ba83c50e5a) (w 0x15a24e8c7b308aa 0xeac1d887ab0baa 0x27e62ea856a93ef 0x27ee16b862d0c45)) (q (w 0xeec0f7801904c2 0x27f62ea85690ad6 0xe644ffc65b0a7d 0x1cb43aa85fd1403) (w 0xf7c37d86830dce 0x26b43cd85910562 0x15d41e289bd13ee 0x11544ef87a50af6)))) (q (q (q (w 0x6e24dec65f0f66 0x85c3cf4a03837e 0xd9c1b78260940b 0x138c3c9819d06cf) (w 0x1c44244848501be 0x162c1ef86f90d02 0x2c44fb85690f56 0x103420784110826)) (q (w 0x11543d8853708da 0x14244c640b18f66 0x1764017841e931b 0x33c1ff82610032) (w 0x6740cc817102de 0x263a4fbc98d06ce 0x20c1ff80190c56 0x281e4c689f70116))) (q (q (w 0x115427189d10a81 0x6fc50349d18f66 0x29c05889d10f26 0xe944de8299014a) (w 0x15d402b81d7078a 0x277c3d287b10af6 0x2c632f87a70792 0x98400c802d0501)) (q (w 0x6740cc862d019e 0x104420980b30cae 0x29c1b38a0708da 0x26340eb8299014a) (w 0x33e0f185608167 0x6e40d9833f0715 0x104e33f867c867f 0x19aa33ec2d101b9))))) (q (q (q (q (w 0xcec179467f8a6e 0xb0413082cf0c46 0x1c4424249bd8492 0x281e37c89d18d02) (w 0xbd41c3827504c1 0x2826166890305ee 0x44c505c1050031 0x269c3c982cd05ea)) (q (w 0xd241ab835d0f3a 0x283e1698622941b 0xffc13084790c5e 0x1eac2b485cb0b9a) (w 0x12143d883ab0762 0x18ec3b586830e26 0x75c1d2821b141a 0xf242bd857500ae))) (q (q (w 0x277c3d284e10f4e 0x281405887b7135a 0x26ea058c0b10cfe 0x4144aa49ad85d6) (w 0x26ee082897492ab 0x1634502c1e3044d 0x284e16982609423 0x2c250ac11312e9)) (q (w 0x188a058c7a7093e 0x3e42434a178c56 0x17641304a1989c6 0x1954315862d07fe) (w 0x286e4c683670cb2 0x286c10782170651 0x287616d87b103ae 0x2c42ba89a70c51)))) (q (q (q (w 0x1edc50d8792934f 0x287e3d8835706aa 0x11542c889ab0735 0x24542a049ab8562) (w 0x1edc27089158c6e 0x10442db83ff0c56 0x1ec4309860f088a 0x1e4c50e87b69443)) (q (w 0xe942a084e309c2 0x98431687b6943b 0x18342db82730c72 0x1d9c3988a1d088a) (w 0x1b9437586810d0e 0x1ecc51082a50736 0x1ec42be82091356 0x84c3cd89df0f4a))) (q (q (w 0xf244d38217143e 0xbf431183a503ae 0x15d4058849b0c52 0x2c63cf857b0f4e) (w 0x1dac34187130909 0x15824d5c63b134f 0x24424efc1e30b1e 0x1c5c34386d906ae)) (q (w 0x287607a84e1090e 0x1b6450fc35705c5 0x3d424387170d0e 0x26c64d8863a9443) (w 0xb8c49fc93f0729 0x289607a84869447 0xffa513c4550a81 0x184c30784310ba6))))))) (q (q (q (q (q (q (w 0x279c29e4a29874a 0x184c139860c9457 0x28be4d78638945b 0x215c518c3570736) (w 0x8d42db821b0636 0x75c309860d054a 0xd5c4db822a9467 0x215c03685910562)) (q (w 0x21bc109831b107a 0x26de1048a33117a 0x1b04519c2b10455 0x11541f286ff0d0e) (w 0x28de0368a358b22 0x184c51cc83d117a 0x26dc147820f1477 0xf141d283d10862))) (q (q (w 0x15d42be80570412 0x28f62c889c6936f 0x1b0451fc7330dfd 0x21b2521c3e51483) (w 0x78c4d24a458426 0x1a0436982e103ba 0x28c41cd85b70dca 0x37c0cd4a4786ae)) (q (w 0x1a6c044827d02aa 0x1344264868104c2 0x18e41ff87670c5e 0x183c3c385b70822) (w 0x291c15282af0c26 0xd5c45589990f86 0x1a8e34486a28f0f 0x1e1c42a4a4782aa)))) (q (q (q (w 0x85c17e831b0c46 0xe9451a88ad10da 0x15d410481d7078a 0x20ec036857b0afa) (w 0xf24255849b148a 0x54a3c3c0b1136e 0x290c11449b78246 0x1e1c3144a438b1e)) (q (w 0xec424247878aea 0x292e07787be9493 0x1daa526c213109d 0x18dc2468a4f9286) (w 0x15ac2b685b70756 0x261450e8a4c94a3 0x260c2434a538aea 0x295e31d8a558ede))) (q (q (w 0x19d633b86750009 0xf8233bc357132d 0x5524f9c48d13e6 0x296e3408a598d36) (w 0x29763c38a1d0161 0x8a44d9c9b30e21 0x297e1d8858f091a 0x17341ff862f04c1)) (q (w 0x2986309860f0822 0x183247fc8ff02a9 0x156442483df088a 0x1dac31b85b70b72) (w 0x1c4c34086830df2 0x21041d8848d0e22 0x372531c1dd14a2 0x299e3188a6589a2))))) (q (q (q (q (w 0x86c311801904b6 0xc6c17582f103fa 0x29a60eb88471066 0x7f43118a670031) (w 0x97412d82eb05e2 0x75c10d832905d7 0x892533c6290c66 0x298434282a50d7e)) (q (w 0x28d40aa88630d3e 0xbf418d862310c2 0x29a40368a67042e 0x12ec24d84a30792) (w 0xf141d28a510c52 0x15c10481d70a6e 0x18cc2bd857d0aea 0x1e1c52984e10902))) (q (q (w 0x297a530ca5d0162 0x20cc42d8a6980da 0x10442ef4a6b8636 0x235a536c60f0c26) (w 0x2122537c841146e 0x29b4537890b14d2 0x86c129825d051e 0xf14530862914d6)) (q (w 0x15d402b820903ae 0x294c27086330afa 0x242e52e80b10f0e 0x2942530c06d02a9) (w 0x163c1f14a5189c2 0x29660368a5894d3 0x29bc129828f14d9 0x216c46a831b0436)))) (q (q (q (w 0x298a535c20903ae 0x1234388868114b2 0x29443148a6b0762 0x15c1e2890b03ba) (w 0x18cc2bd857d0aea 0x2c43c38a5309c2 0x16e448a490b94ba 0xa3c536884908aa)) (q (w 0x20cc18d821b04a6 0x245631981d7108e 0x1b42c78a0707c5 0x18cc53583b1122a) (w 0x954318491589c2 0x21840ff83f3140f 0xbf418d83c10c46 0x15ac2b48a670062))) (q (q (w 0x18cc0eb86370b6e 0x294627084810ece 0xf842ee84450c25 0x15ac2b683ab082e) (w 0x299c129825d051e 0x75c1e283a50436 0x6d2531c63300ae 0x9840df8a6782de)) (q (w 0x147451687830fba 0x14f4431844508ae 0x21843df8a350a82 0x298c10b831b0602) (w 0x138410481d700da 0x1cac37c890b01de 0x127c2518a510d02 0x14dc24084bb0936)))))) (q (q (q (q (q (w 0x294c52e83c5122a 0x15f42bd87870162 0x242e1d280570aea 0x242c419831b1069) (w 0x2c43c38a5314ba 0x18ea3c3c5750c52 0x10341e0490b8692 0x15ac30881fd122b)) (q (w 0x26da528c6370b6e 0x11e434082eb0d36 0x172c31b83ff0ece 0x18cc2b4856d0b6e) (w 0x269c52842eb84ba 0x20d403682eb0756 0x12040eb821b0652 0xc448a42eb89c2))) (q (q (w 0x26e248ac56b0c22 0x9841ff8a5188f2 0x294e2d785cd0b96 0x294c52ec9150ad1) (w 0x75c175821705fa 0xc40ff42eb8902 0x15ac2b4831b04de 0xbac147860b0436)) (q (w 0x14dc319866b03ae 0x298e0368a6885d7 0x18ec1ab883310b6 0x1a0434186f90ed6) (w 0x29a624287110e26 0x29a4535c3b110b5 0x29b62708a21078a 0x18dc22285b70c21)))) (q (q (q (w 0x1cac3b58a718a82 0x1c4438986810d06 0x13842424a7389c2 0xec44394a7594e6) (w 0x86c1478a7514ef 0xe941758a6d0636 0x15f42ba805703ae 0x19ac05883c90af6)) (q (w 0xbae3c385370c66 0xbac1098323109d 0xbae05884e11442 0x19c43a083b10b85) (w 0x145428c83ed0e06 0x14f41ad85ab0812 0x1d9c398863b0c6e 0x1b9437586810d0e))) (q (q (w 0x29b61cf84e10732 0x1a1c3b3873114e1 0x138437286eb0d02 0x29d603687bc94e3) (w 0xb40aa8019020a 0xb3417a82f301be 0x29ac53b821314f3 0x1a0c34e856914f7)) (q (w 0x184422285410e5a 0x29ea53ec3ab03ae 0x25543e04a7b83ae 0x7cc0fe8a790032) (w 0xf6c114883294f3 0x29e4427821307b2 0x150453d856d03ba 0x1a0434d86bb0e56))))) (q (q (q (q (w 0x29f42db86370ece 0x29c41ca834906ba 0x8240eb8a6d054a 0x14dc319866b0bea) (w 0x29b62708a210756 0x75c10b8a13061d 0xf6c11488349427 0x284c42781f307b2)) (q (w 0x1a0435d872b0a82 0x128c0ee86370ece 0x17342b685af0b6e 0x15ec2ba82090ad2) (w 0x240a1ecc3ab09c2 0xf645358a770946 0xe945108a6d06f6 0x15ec2be857500ae))) (q (q (w 0x14dc319866b09c2 0x84c1d8884087b3 0xc1c52943db94ee 0x17340eb82171426) (w 0x3d44274a6d8b5e 0x29cc130848d059e 0x138430585cd14a6 0x8bc48a4a7190f2)) (q (w 0x83c53885690ad6 0x1f7a48ac48103ae 0x115c28e87851406 0x1be439583e10a7a) (w 0x16dc31b87670d02 0x123407787c114ba 0xa5c147806d14e6 0x245410d88350532)))) (q (q (q (w 0x15c0eb83c5074a 0xf242bd857d0aea 0x18cc33584e10902 0xfd44f049158a6e) (w 0xc400c83c107e6 0x278653685690ad6 0x127c251849b122a 0x15d402b81d7074a)) (q (w 0x19ac24083c90af6 0x24561ec85370c66 0x216c419858f07bd 0x1bec31d834912c2) (w 0x1cb434086830ece 0x111407a85410e56 0x13845398611091a 0x16d41a0826092c3))) (q (q (w 0x80416686231206 0x258406f848c9407 0x280a4b0c4e114e6 0xb341794a0384de) (w 0xd5c22b878294e3 0x1c4c341876b0c76 0x29e62708981091a 0x23ee2a088fb0d79)) (q (w 0x163c03684570456 0x3d442d88330f06 0xb0c1388a7114f2 0x188a53cc2a509c2) (w 0x284c1698a7b8682 0x29f610b81d704c2 0x188c51082cd10c1 0x280c53c8a7d0b6a)))))))) (q (q (q (q (q (q (q (w 0xf14251849b12c2 0x15f42ba820903ae 0x85c10984e10af6 0x1b0e34486c292c3) (w 0x24541ec83c514d1 0x13845108a4d09c2 0x8bc11b89bc9407 0xb4400c422f83ae)) (q (w 0x26f617a8905046f 0x1a043b3863b0692 0x3bc2a087c10e56 0x1844246844501be) (w 0x75c43c822f14e6 0x1212117c20f09c2 0x86c1478a4d94e6 0x280c24d8961045e))) (q (q (w 0x15d402b81d7074a 0x19ac270857b0afa 0x24541ec85370c66 0x24561078260845f) (w 0xf64117860b1499 0x15d429b866b05d6 0x1e1c31980b10afa 0x16441f2422f89c2)) (q (w 0xf6603682eb88aa 0x1b6a4b0c0f505c9 0x11544f946898d12 0x273e4e782509407) (w 0x27ba526c1f914e1 0x270c2a04a698636 0x115c47d822494e7 0x1b451a878f055e)))) (q (q (q (w 0x1b451a886291f7 0x29fe510883294f3 0x2a063408711090d 0x2a162a08a838e56) (w 0x942543c45507bd 0x115454246c98d92 0x1c4e4848712950b 0x24262708a550c6d)) (q (w 0xf8c52ac58f11ad 0xfb2544c06d05d6 0xd8c13047078e0e 0xc8c4de8a8b86d2) (w 0xbd40f88236937b 0xcec4a4423785f6 0x21224a4c5b50c36 0x1d5a546c45500da))) (q (q (w 0x2a3e39787578eb2 0x162c2a089c307bd 0x2104548c4550762 0xec42c583de9527) (w 0x86c3168a0e952b 0x28b4147823504c2 0xbe254bc1d70c26 0x2a661b6895b0c36)) (q (w 0x134a54dc97b0df1 0x3d454d4a9d82e2 0x2a7e02d81549537 0x27ea550c3b10911) (w 0x7bc00c826108f6 0x138c4c049fb83ea 0x1b4c3b4869a9547 0xbbc13a81fe954b))))) (q (q (q (q (w 0xc41e084150cb2 0x8c44d64aa78ad2 0x103c05f88fa935b 0x2aa632c860f09aa) (w 0x158c555c90d0df1 0x235c1d8858f1512 0xa455485b70b9e 0x28dc0ee8203004a)) (q (w 0x2a9e2ea8aa69553 0xad422d858b121d 0x2fc55487811092 0xa6414780250762) (w 0x1044130820314de 0x17642e78649083a 0x77410481d70b6e 0x297a487c62d0b6a))) (q (q (w 0x21243e8806d01de 0x103c3068a6f1522 0xf141d284d5131a 0xbbc13a820094bf) (w 0x2a9c4878a5f0cb2 0x188c31585b507fe 0x75c1e283a5135a 0x8c40ee84810412)) (q (w 0x15f42ba849b0c52 0x80605883c90af6 0x2122487c2b11421 0x29bc1d88a951512) (w 0x14fc39686830df6 0x1c043618228935b 0x1a6a508ca890b1e 0x29e407a81551282)))) (q (q (q (w 0x1fc05f4a5f80da 0x29e6018840d0832 0x1aea553c6270401 0xeac2b44aa9921a) (w 0x2abe01682f4955b 0x1ef2558c02500fd 0x2a4c26a84e3033a 0x9dc13a802d03f6)) (q (w 0x138c0778a029567 0x27dc20f87bd0756 0x190c315838d07fe 0x6416a8623061e) (w 0x11c43c080691566 0x14dc1e283a50176 0x9dc1378255108e 0x138c549447184f2))) (q (q (w 0x120409087bd03f2 0x190e49583908243 0x1e0441982b50732 0x37c09081bf1376) (w 0xdec1c681a701ba 0xe9400c82d5061e 0x69e12a81dd078a 0x2a5407a89410df1)) (q (w 0x7ec0fb8a6f1066 0x8240ee8a3708aa 0x6bc09080dc9257 0x11c418780b3014e) (w 0x24ac00c81a705aa 0x211c41a821714fa 0x75c29b83c5146e 0x2ac424f865f0412)))))) (q (q (q (q (q (w 0x80455384a30936 0x15c2bd80b10792 0x9d417a4121874a 0x29bc1d88a10834f) (w 0x264c31141af80da 0x7f453e86410436 0x2401881fb0ad2 0x77452f447183ae)) (q (w 0x1f4427188fa9257 0xa64147810514f2 0x86c2b482f507fe 0x29f432086450c56) (w 0x24ac16881f90c46 0x23a40d784710032 0xf141d281211092 0x15ec02b820903ae))) (q (q (w 0x197c0ee83c90162 0x2a9c24d84a30402 0x84c43d41218aea 0x1a0439b856088e3) (w 0x21cc2c58a950df2 0x15a239bc45507b6 0x27ec1fa85af0782 0xf141d284710e6e)) (q (w 0x15ec2ba805703ae 0x84c10f81dd0902 0x1cdc43d43f5841e 0x87c10983f503ea) (w 0x774100865f0242 0x17241ed4121878a 0x138c30784451302 0x1f0424d8235152e)))) (q (q (q (w 0x21e432f8a1b0c52 0x75c1d280f510f6 0x84c107821f00ae 0x15f42bd80b10792) (w 0x29ac4c042018aea 0x111427180ef0b92 0x8d454b87bf0c1e 0x197c3148a1b0936)) (q (w 0xe94100886110c6 0x15f42ba805703ae 0x83c05883c90af6 0x8d632f887a8403) (w 0x15d41098201130a 0xbcc32286228403 0xdac43c826087eb 0x138c548447183ae))) (q (q (w 0x15b439bc7c110e6 0x11c411b8905005e 0x15c0eb83c5074a 0xfd416882cf0032) (w 0x11c602b81d7074a 0x1bf2059c0b3067d 0x23ee34f833f8eb2 0x922059c1bf0165)) (q (w 0x1f22057c0af015a 0xf8427183ab0ada 0x1cb422a8a950a82 0x1a1437e869d0d06) (w 0x3d4525492b8d3e 0x264c49581549327 0xd0c19e81b49257 0xafc130862d0c46))))) (q (q (q (q (w 0x2bc495805b0492 0x17d429b80a50166 0xf140eb83a500ae 0xd0c19e81ba814b) (w 0xb62057c62d0c46 0x2a6c54a40b381b2 0x1e343c184550762 0xafc046828081b3)) (q (w 0x18ac2b583ff01b2 0x2cc31186410c8a 0x2bc1c582610376 0x75c23883a5014a) (w 0x224140408d878a 0x92402d892b06ce 0x263439b40a5857e 0x18b431183370cae))) (q (q (w 0xf141d280a504c2 0x1f7c22a897c814b 0x1dc01980df07b6 0x176c00c841d082e) (w 0x87c0eb825505ae 0xffa057c5f50426 0x98405985d909a6 0x192c3208623015e)) (q (w 0x15d40eb83a5014a 0x15c10782130af6 0x188c1a18260814b 0x192c32085d709a6) (w 0x2be4fe856b07fe 0x23405780a501b1 0x83c23883a500ae 0x75c2ba857b0426)))) (q (q (q (w 0x2361098879078a 0x2a54052c8fb02a9 0x213c439806901ea 0x23422d8879015e) (w 0x127c251849b08e2 0x15c0eb83c5074a 0x83c10983c90af6 0xeac4c0408d8aea)) (q (w 0x484313808c815f 0x2ba046c0b10402 0x1cdc3e0856d09c6 0x286a057c4551326) (w 0x2344c280af10f2 0xe94109820f0402 0x15ec2ba81d7078a 0x23609080b10792))) (q (q (w 0x20d2057c0830339 0x1c4424640d9946e 0x15b439583ab0d02 0x138c0778a930a82) (w 0x80622a8a370f7a 0x1f6a1c5c31b14e1 0xffc28e84d302e2 0x195c2eb85d9135a)) (q (w 0x211c4c685f5078a 0x1b9c1cc43db874a 0x1bec152868308e3 0x29bc0488a950502) (w 0xc3c2b583ff06f6 0xf6c30d86410c56 0x127c251849b14fa 0xf2450d84550bea))))))) (q (q (q (q (q (q (w 0x80410b8367074a 0x75c42385750af6 0xf6e1e28209146e 0x85c1ed86271435) (w 0x8041e481d7074a 0x28dc42385750af6 0xf1406c83c50412 0x23409080b10412)) (q (w 0x1b4034878081b3 0x1b405282ea8403 0xf6e47e8540814b 0xc6c481464582aa) (w 0x1e362eb856a8e6f 0x23ee0f189410d75 0x1962495c3ab0911 0x2a5c2078a2904e2))) (q (q (w 0x6ba4bec5d900ae 0x21244318a6f03c6 0xffc13089f912fa 0x188c2da862b0c5a) (w 0xe94313831b05fa 0x26b610481d7078a 0x78c43182cd07e9 0x29f43c68a6f035e)) (q (w 0x18a432f88e91092 0x15d410483c5135a 0x85c1e4857b0afa 0x18a20d7c49b0946) (w 0x3bc4f94235846a 0x20d21faca770f82 0x13544c683f500da 0x188c19482e90caa)))) (q (q (q (w 0x173c2e483ff0c56 0x21ec54b860f088a 0x15f41e283a50c4e 0x86c147825d0792) (w 0x6bc11a805703ae 0x2c4090808d01b2 0x23624d85750af6 0x1206cc9330d35)) (q (w 0x15aa090c6710cde 0xe4446d81dd14a6 0x3d41e283a514c6 0x236c5298568835f) (w 0x1bf40d783ab0762 0x1a6c34f86810d0a 0xbf443380f502aa 0x1b40eb83a50636))) (q (q (w 0x8d60eb89e0835f 0x3d40ee8a6910cd 0x1b040aa822901be 0x1bfc34286870d3e) (w 0xec42c78a630dfa 0x128c24d823511b6 0x85c426806d035e 0xf141d2887f0426)) (q (w 0x15ec2ba80570412 0x6be47a83c90902 0x21fc1098a371099 0xf14117808d035e) (w 0x1a6a046c0b10412 0x138c24341af9502 0xbd40168a0a845f 0xb3418d8a8b0716))))) (q (q (q (q (w 0xe4606b8622846b 0x1a7c1fac7590d7d 0x19c60e889608cdf 0x8d60eb82170469) (w 0x1a160eb89bd0435 0x1b9c343c7610d39 0xe6437fc14f0dfb 0x120404684ba92c3)) (q (w 0xe941e8408d8a6e 0x10c41e48a3a931b 0x12ac43649ad878a 0x15c10489ad131a) (w 0x2c42ba808d0afa 0x26ee147820f042e 0xce44dec27d06e1 0x123c32a865106ce))) (q (q (w 0x1940aa49e18c46 0x27de22a8a3c93e7 0x21b216fc0ed05bd 0x27f610989fb811a) (w 0x27f4501c4ab10dd 0x25f413049fd8426 0x22b4315862d07fe 0xf2424d8a370c46)) (q (w 0xe94455883b0976 0x15d41048537078a 0x86c17e857b0afa 0xb7a4bec05703ae) (w 0x78c3f287c5070a 0x22d40dd834906ce 0x123c2e489e10caa 0x22f454b860d0c32)))) (q (q (q (w 0x10dc4d68a37054a 0x22ec42b843b0862 0x25f4255883d131a 0xc6c182830105fa) (w 0xf144dd89fd0436 0x15f402b820903ae 0x18a404680b10af6 0x78c52142df8aea)) (q (w 0x84c51b883a891f 0x22b410483c513f6 0x2c404682df0cbe 0x9843208a0e92fb) (w 0xf142558a389377 0xb7c4be865f0412 0x22f216fc2130162 0xb7c50149e188aa))) (q (q (w 0x1b4c17142df92fa 0x276411b497d8d02 0x27ee0eb820f0646 0x75c10d82cd13b9) (w 0x1264013801893bb 0xbdc124862105a2 0x255c11b81eb04e2 0x7c423b80189417)) (q (w 0x27d44ab82f70c46 0xfec342850f1416 0x12ac1e883ef07f2 0x83c19182371292) (w 0x255c2bd85750426 0x143e1d281d700ae 0x143c342c4ab1079 0x18c24fac2df0a6e)))))) (q (q (q (q (q (w 0xe941e883f905be 0xef42b64a0b80ae 0x177c3088a389423 0x188c23b80191422) (w 0xf1417482ef1416 0x15ec2be85750412 0xb7c28781d70162 0xa3c12d82530a6e)) (q (w 0xe941e8843107de 0x2682174c05704ba 0xbdc16880191422 0x10c41f789570a6e) (w 0x282e31483a507a2 0x268600c81fd1341 0x10c41f7862308ee 0xbb431483a507a2))) (q (q (w 0x97414782e91416 0x15ec16f853704a6 0x75c02b85750afa 0xfe412d82df0c62) (w 0x15c12e83a507a2 0x189c4d642e98956 0xf442be85750412 0xbb60588057074a)) (q (w 0xbd417d82d11341 0x15d417689a18c52 0x143c0eb89570afa 0xa3c129853705be) (w 0xf4421883ef05d2 0x15c12e83a50956 0xba637e815284bb 0x1844152806d0736)))) (q (q (q (w 0x48c00c81fd0bbe 0x188c39b866b08ee 0x10c4130833b066a 0xd241e883ef07f6) (w 0x18a417a82750956 0x86c18d82cd14d2 0x255c28789f504ba 0x15c0eb8537074a)) (q (w 0x2c42bd857d0aea 0xdec4d8425d85be 0x21b445884a30e6e 0x22c41ae84e91142) (w 0xbb616f808d04ba 0x21b2287c45513d1 0x22ac17687c3046a 0x97404683a500ae))) (q (q (w 0x9760ee89a4846b 0x552176c3570c71 0xf1451b495781e2 0x111424788a4934b) (w 0xf141d2861114ba 0x78c2c78228891f 0x29b417e8a52935b 0x54c09189ad114a)) (q (w 0x1d9c340869b0d76 0x8240eb85b70c72 0x27d610b835700da 0x1af44d6825d0449) (w 0xa941cd86e70d06 0xd5c43689f5091e 0xe9403689a5115a 0x15ec2be85750412))))) (q (q (q (q (w 0x22c411a88550162 0x23445083c905be 0x894522883a844b 0x896255808d811a) (w 0x21ba12ec0571319 0x224060448f844a 0x27d61bd8a22934b 0xb8a505c3c913c1)) (q (w 0x53c350896992d2 0xb0c0604a1b8246 0x12ac16f88c09453 0x281c53e4a37811a) (w 0x286c503c6190b6a 0xfe41ab857b0c4e 0x123c51b822504ba 0x212250dc0b105be))) (q (q (w 0x2a2453783df0b16 0x28ee0cd87b89473 0x1b9c1cd82a5133d 0x1a7629b869d0d06) (w 0x29d40cd80b7032d 0x9541a2833b058e 0x54c33f86110c62 0x18e426a85b70d3a)) (q (w 0x2de09185b50c76 0xb1e1c2806d0fb5 0x184431882550bbd 0x2a3451c467f8b6a) (w 0x1a761d583bd0cfe 0x15b44cfc1dd05c1 0x13542a08a8d0cfe 0x4e400c869d0932)))) (q (q (q (w 0xe541cd82a5058e 0x1be439586d502a6 0x1a04341869b0dca 0x48c05b87670ed6) (w 0x18641ab83c5074a 0x2dc3138a06816f 0xfe42188a1b01be 0x8240eb825d07de)) (q (w 0x15ec2be857500ae 0x85c109808d05be 0x89451b80b1091e 0x7742b688b4816f) (w 0x1b4c35e82e1135a 0x1b9437386810d06 0x1f940368385072a 0x15ec2ba8209107a))) (q (q (w 0x6e2112c21306ae 0x1b40df81530246 0x266411287890f8a 0xf2421d8437055e) (w 0x1da434d848f0162 0x18442db86390ece 0xb7c3358575054a 0xd5c2be84310a6e)) (q (w 0xe6c1bd883d146e 0x28dc1e48357072a 0x97603689ac844b 0x16dc2b4883d116a) (w 0x1d843b386bd0c72 0x89437286e70ed2 0xf242bd85750412 0x89651b83570162))))))))) (q (q (q (q (q (q (q (q (w 0x1b41f1822105c1 0x1dc437786db107a 0x19ac30885b70c7e 0x1b9437c839b054a) (w 0x14dc2be8575078a 0x2c41e4843105be 0x8941d58a3706ae 0x88651b835713ca)) (q (w 0xb1e23b82d50c45 0x1b45318a411359 0x641de883d116a 0x88427480b7058e) (w 0x123c51b82250756 0xe941e281d70412 0xf24046857b00ae 0x5b406e40b18162))) (q (q (w 0x2c442b40b7820e 0x2c64fe83c9046a 0xf2405887871181 0x12ac1e840b185be) (w 0x291c39a4221874a 0x2340588220844b 0x2c625b808d80ae 0x232110c93b0a81)) (q (w 0x12cc42b42359352 0x21ba247c08d05bf 0x277410b867f8966 0x12cc1e883fb13f6) (w 0x23402b81d71242 0x4b423f4681874a 0xcd419d89030c46 0x29a417a827504c2)))) (q (q (q (w 0x1a0443f82cd042e 0xfec1fc848f1242 0x75c11a84b307a2 0x2342bd8057074a) (w 0x12cc04646818162 0x26ea34ec8c10d07 0x242b5878d08fe 0xefe1df83c10062)) (q (w 0x2435ec47f0c45 0x175c13081ff05a6 0x1b4e2b4856d0c82 0x22f43c4806b1469) (w 0x290448746d5907a 0x22f450588b5152a 0xefc36983c5107a 0xb6c0eb869d0cbe))) (q (q (w 0xf441fc83ef042e 0x15ec3418057074a 0x15d410486810426 0x15d431486831142) (w 0xf421dfc08d0642 0xefc1fd86818966 0x23402b83a5096e 0x1ee03d80c2877f)) (q (w 0xefe34183bf10dd 0x184a1cbc385072d 0x25c450c469d8cbe 0xd7c07c89968da7) (w 0x1e1e1ab8a2a8ecf 0x18da49dc93f05c1 0xc1c35e493f8b72 0x6f44a584cd02da))))) (q (q (q (q (w 0x1d9c3e24307874a 0xfe421d8a07060e 0xc8425987e507a2 0x14dc2bd8057074a) (w 0x13842408633011a 0x10dc3404307877e 0x15c1d2867f060e 0x12cc4504307811a)) (q (w 0x23418384cd8162 0x1a0616c89d6860f 0xd161a283430c45 0xd140db833d14f5) (w 0x4c4095847f0d02 0xf441fc843b0fca 0x75c05884b302b2 0x2342bd8057074a))) (q (q (w 0xc1c16d83bf0c66 0x129421b83d08163 0x129602b833d874a 0xfec3f7813307a1) (w 0xe9418384a50162 0x1e1a058c08d00ae 0x23425b88a109c2 0x12cc058851d077e)) (q (w 0x1cc42a040b1811a 0x1c5a183c73308ae 0x24b439244a592d2 0xce41b9457b87da) (w 0xdce157839a8673 0x123a11ac0b10469 0x9d41bb40b18162 0x1336266808c891f)))) (q (q (q (w 0x86c0fb828f1341 0xbd416882cd0032 0x8de0eb823705f6 0x1a06341821710dd) (w 0x282203dc2c500f5 0x70c03d821b0262 0x147422b87e50f12 0x1da4395853d0a82)) (q (w 0x19ac27081d713c6 0x8dc1a484cd0d02 0xfec1f784310876 0x8d4058892107a2) (w 0x15c1d281d70d06 0x23429b857d0aea 0xde203dc3bf0c66 0x18a2058c37504aa))) (q (q (w 0x15c0eb821b064e 0x8d603d808d0aea 0x2342ba83210c51 0x30c36a423780f6) (w 0x18a4259816102c6 0x12cc1e884310c26 0xa6410483a5078a 0x8d4147820f00ae)) (q (w 0x15f4046807b046e 0x265431c407b8aea 0x2362dc80f506ae 0x1c420b0c31b0c51) (w 0x8d6244816394b6 0x1afc3ac869f02a9 0x15aa11bc5910456 0xe6a147c56d082e)))))) (q (q (q (q (q (w 0xd741cd43758dfe 0xefe276876686f3 0xf461d887130909 0x16e431c44cd8b72) (w 0xc84098830e8d03 0x1bbc36d82e48d07 0x13b452b46bd8ee2 0x184c208860e8d7f)) (q (w 0x8de03682368dab 0x8aa36dc3c90975 0x1c4e2c8871180da 0x1c5e00a8011028d) (w 0x472392c4ed090d 0x1dcc2fe4731819a 0x166433286288ecf 0x94c12a838c8ed3))) (q (q (w 0x16542a985828ee7 0x2400381468f0f 0xb4416681488fdf 0x814101827505ea) (w 0x1ce20a4c7ef0e2e 0x158c31c82059336 0x248619a83768e2f 0x24b61668aaf0715)) (q (w 0x1afa4b4c13d1139 0x80c179499581de 0xc424ccc255059e 0x17c24cdc05500ae) (w 0x2aac1f149a18872 0x26ee13b819c9353 0x1d524ebc5530b01 0x1d8439c49e38ec2)))) (q (q (q (w 0x1d8609b89908e73 0x17844fdc3c50b0d 0x16e438b49fd8412 0x81431e47178762) (w 0x1d6439d42058ac6 0xbd419a848e8e77 0x278c37d448f85ee 0x278e1f385ff0df7)) (q (w 0xc32503c09d0545 0x5bc1a34a0b842e 0x28d62e486529437 0x160a4b2c29112c9) (w 0x9c2b64a378096 0x28f630f82f29473 0xf9a209c4130009 0x8641884a4380d6))) (q (q (w 0x292e04e81b8948b 0xbda529c3350719 0xa6c1864a5783fa 0x240c14b831094b7) (w 0x18b41308a5d859a 0x240c52e8a5294bf 0x69e0d382f694a7 0x1e3e15882af0f1d)) (q (w 0x1bb2536c5b9145d 0xa640dc46ed8dde 0x312537c3890626 0x9bc1644a7588d6) (w 0x29745048a5294f3 0x1eca53dc2cd05ea 0x188a544c77b0566 0x1c08e4a8d81a2))))) (q (q (q (q (w 0x14c1864a93801e 0x2a9e2a9857e952f 0x1f02357c6ef0d5d 0x1f2a557c87f06ba) (w 0x15ba559c8e506ba 0x257432a4ab58c2e 0xa413b8202956f 0x76416c4ab983aa)) (q (w 0x16d62da863085b3 0xf4a2f9c5b10be5 0xea42aa43d3874a 0x11fe1d3847e8aab) (w 0xf0a1e0c3a30781 0x75c10d43c38746 0x8760eb821c8437 0x176a2f8c5b10be1))) (q (q (w 0x16bc2ee45db8b5e 0x177e2d785de8bbb 0x7fa101c1d50405 0x75410341ff83aa) (w 0x2ce1a180b2840f 0x26821a1c1d512c9 0x16ac2e346318b62 0x17162d585c48b8f)) (q (w 0x82a2e1c5ab0b85 0xe841e3420b83a6 0x17a62d685e8878f 0x24b20f4c1d103d1) (w 0x16bc4ea492d8636 0x259612f89988b5f 0x282238bc58b0e2d 0x1e8c506499994ba)))) (q (q (q (w 0x19ee33d80049343 0x12339c6730009 0x1b1412840058cf2 0x1b1636382508cf3) (w 0xfb2128c6cb04a1 0x1c141f646c78e06 0x1c0e38483ec8d97 0xfb2382c70b07d9)) (q (w 0x1c6c26243ed8e1a 0x1ab63ba86ac898b 0x1a3a262c7750989 0x1ccc350468f8eb2) (w 0x1aae37786aa8d43 0x1b1a33cc7630cf1 0x1d9433946c78ec6 0x1b163b286c48ce7))) (q (q (w 0x1ac2365c7650d95 0x1d7c35b46b18ebe 0x1bbe3af86f28d6f 0x942002c74b0009) (w 0x1d2c38142518e96 0x1a2e393868a8de7 0x1bd2352c7270d49 0x1c9c39046f58e4e)) (q (w 0x19ee393867a8e07 0x1a9a382c7270e09 0x1b8435c46a78dc2 0xfde1fb80188d73) (w 0x621d3c3a70031 0x201400c43a38746 0x1c2644a80188dc3 0x621cec39d0031))))))) (q (q (q (q (q (q (w 0xea400c43a5874a 0xfc61f880188753 0x621fec3fd0031 0x223c00c470b9072) (w 0x1c6e44180188e1b 0x62390c8990031 0x21ac00c4727910e 0x1d2e44980188e67)) (q (w 0x623acc7a30031 0x214c00c475f9116 0x5e00b83fe8033 0xffa3b1c80907fd) (w 0x4c1ff400d801a 0xffe41287628027 0x2ca2aac1db0aa9 0x73c37040b383b2))) (q (q (w 0x1c2641187088dc3 0xea21cec8070739 0x1fe438543a983b6 0x1c3640c870c8e17) (w 0x1c8238dc80d0e35 0x204439347219052 0x1cce40087328e4f 0x1d623a5c81d0e95)) (q (w 0x20543af47598f32 0x663fe80188ebf 0x26823b1ca130625 0x78c17247658f32) (w 0x1e8e0f185628eeb 0x80a402c1e305c1 0x201e17b81a7004a 0x2272404c9671009)))) (q (q (q (w 0x23b40068013002e 0x4d4096889c904b 0x16e449886389073 0x9f432a485383c6) (w 0xa44165486b8bb6 0x220e0f882f68597 0xd743df4887859a 0x21ac328488b86ae)) (q (w 0x223e4bf82e090d7 0x2ea449c3490735 0xbca44ac291053a 0x25941678899805a) (w 0xac4536839a9263 0x25fe55c819c92cb 0xf9a4d0c0ef0919 0x3bc4c049d588aa))) (q (q (w 0x3642464a0989c6 0x3bc509c155141b 0x29cc1f34abb89c6 0x1954139895c94e7) (w 0x9e410142738cb2 0x186c17982f5005a 0xbd24aec6590caa 0xfb255ec2cf1262)) (q (w 0x195a229c44d08a6 0x145c29e4abf8c36 0x27fe4ff85fc8a2f 0x17e2560c2b10735) (w 0x89a561c5ab0b5a 0x2722562c1d303a2 0x2726315852f08f2 0x2b1e23d813b01b9))))) (q (q (q (q (w 0x2b26082816d05a2 0x27fa565c75d0bf1 0x1a5a4ffc7350eba 0xfc34bc129000a) (w 0x8ac07980e5159b 0x2b14351815502a6 0x1d142e34acf8d86 0x14641f645c78e0a)) (q (w 0x114c2a0853f09be 0x1d162c688d888a7 0x14f2568c4d70909 0x2b5626b8ad38a2a) (w 0x15042ff84d5130d 0x145e26b8516930f 0x2b5e0728125029d 0x1354541ca830a79))) (q (q (w 0x37c0ee82f895b3 0x12242b082cd15b7 0x2b761cf888d10d2 0x195256fc29514f1) (w 0x135455b4ae18c5a 0x196c471853d042e 0x16f456588ed105a 0x2b5422986cf04c6)) (q (w 0x226c475882b0e6a 0x114e56a84528b7b 0x1cac1b08933045d 0x19e422980df0dba) (w 0x7740f082f90d9e 0x1bb4361839b044e 0x50c18a82090b7a 0xe141bf83830fe6)))) (q (q (q (w 0x20ac31982db06f6 0xb3445f889b11d6 0x11544c3422f90fa 0x1ba437587571272) (w 0x14dc336822f0732 0x94436f422f8bea 0x2b6c116445386c2 0x16f64ed868702aa)) (q (w 0x1d14457822f11b1 0x160028692845f 0x2b3233cc4db15a5 0x54c11580e101d6) (w 0x1a4e36186a302aa 0xbe436fc0310785 0x196424c861b082e 0x11cc28381170caa))) (q (q (w 0x14bc4124ab78cda 0x1bb44df4acb8a62 0x2b3628e853f0e6a 0x1a4c39a875d130d) (w 0x1f4c566866d00da 0x1d1429b8455156e 0x22fc2fa889b1056 0x38433d422f845e)) (q (w 0x8b42ad85fe930f 0x1b422a83e7156f 0x1d5c46c874515a7 0x1b9c37489db1382) (w 0x8be11783490736 0x2b8e03683b107cd 0x54a572c4d5090d 0x205a573c05d024e)))))) (q (q (q (q (q (w 0x54a574c1d10abe 0xac41174aeb80da 0x2bb62708540845f 0x126420c802b0785) (w 0x23da577c117033a 0x196c1cc493f927e 0x1d5c49c85f90a7a 0x1dc43b6876f0dda)) (q (w 0x196e47b85b9127e 0x4ee09d81411139 0x196a49fc14512d1 0xac411788d90e8a) (w 0x1b422a89e28cb7 0x11cc08b84990756 0x138427488af0fa6 0x16e4158865b09aa))) (q (q (w 0x8bc46c88bf11ee 0x37c0aa422f8e8a 0xbe4166832c8cb7 0xfc114432d85f6) (w 0x1b0c351805d02a6 0x1b1c3a085c492d3 0x1d062d58269080a 0x281a387c6c70e1d)) (q (w 0x7c0aa49e38712 0xe841cf8a62940f 0x2bce2d5863695e3 0x2bd60e981d10451) (w 0x18ea133c2670c7d 0x24cc5244af7869e 0x16fe2df863695f3 0xcb2002c00501fd)))) (q (q (q (w 0x3cc0aa40ff83ba 0x18c5034afb80c6 0x54c0928672940f 0x3842784afd95ce) (w 0x1bcc33a871f01ca 0x11cc24c40e18e0e 0xe5419881a295ff 0x2b9c33a86c906fa)) (q (w 0x2c0e1a483949603 0x1582580cb010d2d 0x1b41f24a07940e 0x2c1e1bf8394960b) (w 0xe8a584c0c90009 0xdf41ca4b0b8062 0x6fc5774b0d869e 0xbe2577c47306da))) (q (q (w 0x2b6c0aa4b0f81be 0x176351805d12d2 0x1c324b4c50715dd 0x2b6e00680170026) (w 0x2bfa133c26904cd 0x18c11642698756 0x1b411641e583ca 0x55401f8b089623)) (q (w 0x2c4e562822b02a6 0x2c560aa866f0459 0x55411680df01fd 0x11cc08b849881ff) (w 0x25fe4bf832c962f 0x2c4a585c1d51615 0x50c18a4b1983ca 0x1a8c36180fe9637))))) (q (q (q (q (w 0xe6207fc21f0296 0x1a540944b1d8702 0x2bdc14586c90253 0x2bcc56286ed0732) (w 0x324361822b007e 0x1a56351815302aa 0x982579c5ab0ab9 0xf242214abd957a)) (q (w 0x14c404f84630bd6 0x10162028636963f 0x145c5738ad71399 0x1d3c2f449cd95f6) (w 0xf1c37787069643 0x2b9c56b89ce8ddf 0x1bb43518b0d15f6 0x2542591c2ab054e))) (q (q (w 0x145c57b8405084a 0x1cd43b885410a7a 0x138415582a71646 0xe041ad89ce9647) (w 0x2c3457d8ae715ae 0x1bb435183990736 0x273e270853d0e6a 0xfb2586c8fd02a5)) (q (w 0x32458484130cf2 0x2c1e1a78b068cf3 0x2c9615382ab0d99 0xe641ad838312a1) (w 0x17b410b8580964f 0x3400987269653 0x281a595c8bb002e 0x174196800503ba)))) (q (q (q (w 0x243410f82db0296 0x54c0aa80c90df2 0x2fa002c7010d46 0x5fc007807f014e) (w 0xfbc1f98791037e 0x115c129825504de 0x66c10183c3088a 0x1455c803107ce)) (q (w 0x87c0a5897f065a 0xb3446c889b1056 0x1b458b83ab10fa 0x135427487d3022e) (w 0x1627088af117e 0xcb629f89c307cd 0x1b9c34389db1631 0x1bb458349c38736))) (q (q (w 0x14641f389510e02 0x281e26c84e50a72 0x248c596c5e90cb9 0xdfc5838b2f8dc6) (w 0x111c38289510e9a 0x270c1558a07065a 0x141a48a8b0506 0x1f4c58b83ab00da)) (q (w 0x13a427284d9115e 0x8bc16d84d509c2 0x23b4475882b105a 0x1645f88d91136) (w 0x26da3a6c69702a5 0x2c1c4a849c380da 0x29cc39a83af0dda 0xebe28a85190a82)))))))) (q (q (q (q (q (q (q (w 0x281e57b89af160d 0x2544036844f075d 0x23ac41582a70556 0x145428c8a071136) (w 0xe644da822a875f 0x1b0c3498b129663 0x1cd41da83b10d46 0x2c4e036854114e6)) (q (w 0x1b9c489890b0b79 0x2c9c1cd490b8dca 0x1b4589844f1216 0x146428a851d075e) (w 0x226c475882b05b6 0xebe503887d059a 0x17a4213842b1609 0xe3c367865d0e9e))) (q (q (w 0xd6c475882b054e 0xe140368694871f 0x248c4e0838f0732 0x1cb41ad86ed1226) (w 0x28ac39a872b0e52 0x1450383af0a7a 0x2362002c8d9045e 0xe52002c0050b1e)) (q (w 0xdfc1a6838f8dda 0x139c1f289510e02 0x2bbc25387d3078a 0x226c475882b08e6) (w 0x37c4bf43af89aa 0xdb40df89330912 0xec457187d30df2 0x1e441d788af09c6)))) (q (q (q (w 0x52c15782a70556 0x1b446c858f043e 0x224c07f43af89aa 0x11cc25340ff8dda) (w 0xf9457183c5115e 0x14e41d780ff0e02 0x144c03688d90b1e 0x14743f985150a32)) (q (w 0x17a64e28540875f 0x13dc41283c911c5 0x37c1d58aff0a06 0x1a1c4e0815507c6) (w 0x1f4c1a683950dce 0x113c4a8837f12d2 0x11cc25383c50bd2 0x163c44d88eb1056))) (q (q (w 0xaac153806d11b2 0x1b3227bc2af0f22 0xe6c1bf838306b2 0xfc33c43598732) (w 0x276c0a981550456 0x1f4c1ac86e70d0e 0x1c141f18969076a 0x113c38087350f22)) (q (w 0x2c4c07f83c508ae 0x120423984f7094e 0x1fcc0a183af097a 0x144c28c85150a3a) (w 0x20ac16d85370296 0x1447b889b11d6 0x21f403688d90b1e 0x2cbc1ca43af917e))))) (q (q (q (q (w 0x1c741bf84f1069a 0x1b2c36389510e92 0x13de1048228869b 0x1c043b986c3062a) (w 0x77401883e30406 0x45c58b82f90756 0x136c3e9896906da 0x271c2018447069a)) (q (w 0x20ac10f84a7078a 0x163c47b889b11d6 0xa9c26a82cd11b2 0x120415787910556) (w 0xcc4229467988e6 0x1b9c0d08395030e 0x1a6434383850d5a 0x48c0a181530fe6))) (q (q (w 0x2bfa198c8eb1056 0x1cd41d586a30cb6 0x1b7a229c53f065a 0x2c5c29a82f907de) (w 0x1f4c4b4836d022e 0x111c1a684bf09b6 0x120433c84530806 0x226c475882b0a6e)) (q (w 0xb3446c858f11ee 0xcc4157879109aa 0xb6c03682a70556 0x55457d80e08663) (w 0x15721a6c6a300ba 0x111c3a0834d0e7e 0xec43e9832d06da 0x22bc26f84e309ae)))) (q (q (q (w 0x226c475882b0662 0x1b446c858f11ee 0xfc0704331859a 0x54c0aa81e50456) (w 0xd64373868713b6 0x1b1c382871d09e2 0x11c2070c06d0b1e 0xdb43f985bd070a)) (q (w 0x38426d87d312d2 0x226c475882b0902 0x1b446c858f11ee 0x784136856281c3) (w 0xe641cd837f06c2 0xdb436e85bd0dce 0x135c1d887d30d8e 0x1e4407088af09c6))) (q (q (w 0x14fc2018457088e 0xcc407f87350e7e 0x23dc44d88eb05b6 0xb3403688d90b1e) (w 0x1a34216809681c3 0xed402086731602 0x1bb42c78a730bd2 0x54c0aa80c90d5e)) (q (w 0x1b429e87350d46 0x1d241bf8b2c812f 0x13120f2c6cb12a2 0xbe455c819b02ce) (w 0x238a0b3c36d0a0e 0x1a5c02e89d9042e 0x20b41bd8385062a 0x163c44d88ed1056)))))) (q (q (q (q (q (w 0x324091887d059a 0x1b4351815302aa 0xe540c184c48193 0x55437680eb0192) (w 0x22ba064c06d0d46 0x3243e981671492 0x25c223844f03ca 0xabc15382ab01be)) (q (w 0x3fc499892302aa 0x1cd439587290d46 0xb341d780e10a7a 0x23ac415821f10fa) (w 0x23dc11788bf1136 0x1b446c858f000a 0x25e4ec8abc800b 0x32634386e70729))) (q (q (w 0x1972070c6fd02a9 0x251c32e40ff9246 0x13ec41241678732 0x18b432b41838a12) (w 0x9b60a187f2845f 0xf9a198c6a302a5 0x273a1acc69f067e 0xebe28e83619646)) (q (w 0x9e406f8ad90cb1 0x29c449682f50406 0xc321dac31b059a 0x75c12c825f071a) (w 0x12ac28e87e2885b 0x29a406f8a128b7b 0x8a457181dd0a72 0x54c34f83f5067e)))) (q (q (q (w 0x240c18681230412 0xec42c7831b059a 0x19e64e886e48cb7 0x37c17a8349072a) (w 0x1fd2346c4e11426 0x80c53846958a3a 0x1ee236eca1506da 0x1dcc34a86dd0a3a)) (q (w 0x2aec32d837b0d1a 0xb3410f85bd0762 0x1b9c58145bd8636 0x54c38d8687125a) (w 0x196e0918145027a 0x29ec52989310719 0xe1432d873714ba 0x10b425588ab0fc6))) (q (q (w 0x87c216c31b059a 0xaac26b81e48dbf 0x8ac578853d054e 0xcfc3968af315ea) (w 0x1a1c486892307ea 0x54c34d86990d3e 0x240c18681230412 0x113c223831b059a)) (q (w 0x1d062c783b1065a 0xc6c538892d0405 0x1d3e2f685848e93 0xba2449c5990946) (w 0x294c1ca890b8246 0xdec3b987490692 0xc6c2fa821f0e82 0x236a2dec5bd0dbe))))) (q (q (q (q (w 0x205c469865f075e 0x3841cc46df911a 0x5842cc88d09263 0x1fa425588a50dbe) (w 0xd241c545bd8b7a 0x8a41ca86df83ba 0x1a7c34383f50dce 0x163c4cc80df02aa)) (q (w 0x1cdc1bd88a51156 0xb3418d83110412 0x25a63378228928f 0x29c406f81dd02aa) (w 0x1f544788a8b1332 0xb34188820914ba 0x27642e8865291e3 0x1b743e7497f84c2))) (q (q (w 0x129c30c897f04ae 0x5842cc821d1336 0x2aec34688f10cbe 0xc4452e858f0762) (w 0xe1c1bd82cd0636 0x87c25589470e6e 0x11ec25342578286 0x234410c807b0e1a)) (q (w 0x1b9c1ca8349125a 0x266406f81550d0e 0xc441bd825711aa 0x16f40a187371322) (w 0xf8a12bc2cd0636 0x1bc439683c71382 0x2b9c57d8afd139a 0x1784152869c8b7b)))) (q (q (q (w 0x248c373865d0732 0x16642de86990d0e 0xcb42278447088a 0x2bec33a45bd8a3a) (w 0x21d234ecae715ae 0xebc43f85bd8b7a 0x12ac4368a77070a 0x21dc43487ff0fbe)) (q (w 0x1b412b88730b1e 0xeac1f1497f800a 0xd6c2e08204938b 0x1314394420583c2) (w 0x1a9428a8ad502d2 0x111c22786cd12a2 0x284c539820501ca 0x5a655d858f09c2))) (q (q (w 0x29cc38084df0699 0x1212102c58f15c6 0x158a262cacf0e32 0x254439f85b703c2) (w 0x135426b834d0cb2 0x1a8c02e874c8d4b 0x14f407280f30e6a 0x131202ec6a51426)) (q (w 0x13845038169054e 0x1ffc32f887f02d3 0x13162c7887710d2 0x8120b4c58f02d1) (w 0x8162c7832d0a32 0xd34126877903c9 0x81429c844700ba 0x18b42e882610506))))))) (w 0x137c4ad86590c36 0x163c2fa84d509ae 0x5d86da 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,9150611980787290284057),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,810728206269186100),(46,57903029998225714217091178288156750458078537217344201852226701686366521204744),(61,1121523314164293729),(70,4612194980716322660377),(75,5132029054577819110327497048522914),(82,4169401048307872243732),(87,66497856775238581375606917),(88,138551150149788),(89,100067639189659),(91,64383048328718116948459667),(100,18858098748),(103,13134550210372348321833),(108,2793753),(112,176473294143496),(127,227056533880894),(144,14351864145614343290884),(148,1787945546284154886),(157,1117010915759415428),(164,4624919283586181550880148700717204),(166,10330559503190271901704),(176,1153058409375260853),(177,187468410421256),(179,60479448268848),(180,1393940871415209475240968822918740120174796808),(193,1139547059999326365),(211,828761849185280148),(215,154487558414356),(242,519970067997303138912428745599189195784226),(244,10773348923201055662084),(255,810742502202318980),(256,92368640614409),(257,1026915284316102788),(259,1026919682631049348),(261,161631296610310),(269,819750800968704134),(270,1035923583082487942),(272,176478126571600),(274,194065480187912),(279,1139540462862303419),(282,382843353399721992),(283,4169180355983011160084),(296,14794766160564486242338),(299,338961285071566830196731029513918044381192),(302,10920927384338228887577),(307,1711436584051941421),(308,990910129816895557),(310,1117010917370028062),(313,633901773306272447823716139170),(327,1044961022799618212),(355,1126024165952250003),(357,1080968925809049744),(364,837769598330101906),(367,136901278507060),(372,176473294159880),(373,12101573072442370629640),(374,208915598770229),(387,235851754471441),(406,3837359668177857445896),(408,238045945315336),(412,1135011022027194523),(414,122608902398086),(415,3481929),(417,1053947328648847525),(418,124258908332187),(428,1265568675265019912),(432,20771337609746078105555393489852948505),(435,9335106447525364908189),(441,175925887311889),(442,270242367599198228),(444,175930249445405),(453,1121499673590669476),(455,29058646076),(456,1126024163603177619),(459,3579091732649117876255),(462,80273342496835),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(471,2535563673064374673019090812264473),(474,348491185613292233344422095339078533496917),(479,68725181423645),(480,116561924366468),(481,125358017388676),(483,179225630400518),(488,563009333827960917),(489,126457663250566),(492,12101573072442370629657),(493,154487894016080),(502,15053020595190753755202),(504,923326993851793540),(506,3481897),(507,932334193106534532),(510,986377388634980484),(511,119860593524899),(514,1711436584052203597),(521,15089733908562725355524),(534,41376846290564671052426588503197032456),(553,4462662491399397460933783316537352),(568,28186230832),(575,981902380739747986),(583,76169374120719644240347284),(594,187470759501844),(610,2865984719295323350058612117413892719733055496),(614,563012082607030357),(635,10921224649951181832200),(647,563012082338594876),(651,1585320401255964703),(682,128658297356515),(701,12950091770787864870978),(727,623994324093810174514053849224),(730,138555311210682),(734,12706380458335580088047043715270763318041883412535399097245704),(735,1711436584656273485),(737,13429734148748914294828),(738,13429788193594314162220),(739,2515288693821595319438654726225964),(749,1080994217999302828),(750,1135039063399170220),(751,1135037413527748780),(756,3837359667078345834504),(760,131957436039342),(761,131407076245678),(792,131957435981998),(801,176475173322772),(802,3579082725447514095624),(813,41376582611812183344922193662463647752),(823,2433305),(824,1387155418031349785),(825,14499438098204019703812),(826,14647012050793696116740),(827,68725651185684),(828,176477790969924),(829,14942159955973048942596),(830,7748447747163028619411),(831,16711598233),(832,1711436585461653564),(833,9187334333253817720985),(834,136903493222440),(835,3449113),(836,3547445),(837,3318029),(838,30575915459935762525643825520264290312),(839,3481873),(841,71946574805879945202934372414722875400),(842,1134993975838253151),(843,19948530537359028045004804),(846,983009019136208714960434618393),(848,3514649),(849,3547417),(851,3350811),(852,2531613),(853,3547421),(854,3383583),(855,3547423),(856,3252517),(859,3252519),(860,3350823),(862,209460522156052),(863,562996686692261908),(865,3547433),(866,14499618255385133416482),(867,14352044320389790793794),(868,14610298719827390726178),(869,14499618272979467206722),(870,14905446625006743552034),(871,15089914065743839068194),(873,3579082728199984422941),(874,9445818464106941358256),(877,8523404684932469547160),(878,626466575439346530336185319581),(879,1121496924676399141),(880,80273342496803),(886,3547457),(887,32039854985043497991028742),(889,14794766178158820032578),(890,3318087),(893,3023177),(894,2629913),(895,176473294159892),(897,3318109),(898,14942340130748496445506),(899,14610298737421724516418),(900,80273342496875),(901,756685010740740136),(902,1026900988382969956),(903,12433582936723997425730),(904,10920940892388331929625),(905,10920981424784978264089),(907,4612194980716322717732),(909,954843394345042004),(912,1080944183911415920),(914,1531292598487195668),(915,117657543164036),(920,7822122132367738052740),(921,100065357119620),(923,1121500773102297238),(924,3449189),(925,3481957),(928,2776701422225684291400738390629876468417765384),(930,1117018059497611305),(932,75264044833085625088704680),(933,126453636186244),(935,8892375605648435830950),(939,3481969),(940,684627416702812184),(943,1008886589873487968),(944,968375087236669593),(945,70730683699002957085638806),(946,75262384463962462849835032),(947,14130714927699528908848),(948,1121528813870391480),(953,12819210398),(954,1387164214124421140),(963,1121523316177813670),(966,9335097462319832473764),(967,131951059410985),(977,107598382910851808959569961),(1008,711649014467035166),(1015,963857191877664901),(1026,1387164214594281513),(1027,68915560935102388437680265),(1028,1878056573977665577),(1042,136354073264332),(1052,1116993323170717828),(1065,4612194980714644938793),(1077,77380587633869427754893516),(1089,6789217068525546537093),(1091,6789226077374068719749),(1093,98966516506685),(1095,32988905996324),(1097,75264524642103917297320087),(1098,7047444454062500708488),(1100,6936804533563976491141),(1102,136349240836228),(1144,23020702705636755434712712441534058566282425606152),(1148,76473782579684614330622005),(1149,1337624618223345684),(1150,2892057),(1151,3579091739243838603272),(1152,828761848849604741),(1153,855785096552554646),(1154,6936804533563372576901),(1155,6383316631413488566420),(1156,563009333559468052),(1157,176481749901320),(1158,3416421),(1159,10920981453922841731110),(1160,1387155418501259289),(1161,3416445),(1162,70730683680981960566825122),(1163,4612172460519766851664),(1164,563009333559541852),(1165,7564052382712138514580),(1166,1071984270166614182),(1167,544759509646406076895413289100),(1168,1135012122142802076),(1169,3383679),(1170,169328347684889),(1171,981885336094474395),(1172,8744567407048492089396),(1173,186930197864468),(1174,1121499673590669445),(1175,210562987049040),(1176,279249566853922824),(1177,3416405),(1178,2892117),(1179,8560329705973257527465),(1180,3514721),(1181,34088887427108),(1182,176478126587984),(1183,1117010917370028164),(1184,229251731456020),(1185,3449173),(1186,69822771754588833749991559),(1187,2776753149963948494440875993967421785559474184),(1188,621503028255454755554388623508),(1189,67101249760377172994998414),(1190,70126220762169645747732615),(1191,9445872508951536042172),(1192,2150158270771006118241827568320546),(1193,6789226075724801294471),(1194,846777897163399315),(1195,1261037034399662085),(1196,1153060609605738557),(1197,9445872513898734067869),(1198,633901773084911518939671339176),(1199,21476401200),(1200,279249566853939220),(1201,436900846270660656),(1202,563012082606768169),(1203,3416373),(1204,10367538566328553340936),(1205,2793781),(1206,382843355278901268),(1207,3837377677627759034388),(1208,187473242849360),(1209,8781695141206178586793),(1210,9334881264245931221140),(1211,9335011869184880951453),(1212,7010591510958125162646),(1213,229253879201812),(1214,229252201357332),(1215,4888625282241282609378656346513433),(1216,3579082728199984545812),(1217,3514709),(1218,1153058409375244457),(1219,1002751380351690879196421210116),(1220,950360688727212182),(1221,9335052421375286984858),(1222,117661570228358),(1223,9224371956933029240979),(1224,12349366422),(1225,810733700538114069),(1226,562996686692261913),(1227,563000534983155732),(1228,579411555725583813176189960340),(1229,896317493198864519),(1230,563003283292323869),(1231,169335864131637),(1232,12544200348022021005337),(1233,176475643224084),(1234,62870636653085369849487502),(1235,209463139803204),(1236,1607842246274088968),(1237,563000536661000252),(1238,10920927384338228887560),(1239,3121473),(1240,68725651259452),(1241,2793769),(1242,2629929),(1243,153941761531912),(1244,1017933926403367090),(1245,66497856833789775383339156),(1246,1067457028019355804),(1247,21475229727),(1248,3449161),(1249,153941761663001),(1250,1477288986652753928),(1252,1139531116677685405),(1253,684626310949175305),(1256,229254349103172),(1257,623994323983129723818510745796),(1258,12101573076292473487368),(1259,1071984270167023782),(1260,9335106447525834768546),(1261,3449129),(1262,5132029041279524382573637607260294),(1263,1603336997244936233),(1264,131955757424721),(1265,71937838568131166416920721),(1266,229256563753020),(1267,194072191664188),(1268,563003285909930044),(1269,5111761502069798697521240633606277),(1270,169333179719716),(1271,828762948898160788),(1272,208915598639157),(1273,153933305774085),(1274,105007387418644),(1275,4169401061503958065160),(1276,9335097462319832735908),(1277,1071983720075149383),(1278,1040455766186188839),(1279,130568157950968302156636208),(1280,12987949040801688453168),(1281,16711852214),(1282,89464348029142593159110694),(1284,3579051200253008257049),(1285,8523251547150365376687),(1286,1265562078530797588),(1287,1126024165750956215),(1288,8560320698775009263749),(1289,3394583752915957219336),(1290,9334881264245931221125),(1291,1139534965237235890),(1292,1531277205324603421),(1293,75564874335441879278280861),(1294,563003285439946777),(1295,169333179719700),(1296,563000536660877337),(1297,34088887427092),(1298,1531274456545533977),(1299,193521630584924),(1300,72845455256526777146785932),(1301,563003286044246076),(1302,9445818464106941382829),(1303,176480005750844),(1304,68726724927536),(1305,10920981455571303841800),(1306,9445872513900143747260),(1307,8560329705971109666951),(1308,8560320698771720708229),(1309,544750442628953971534915158044),(1310,1022420481855627428),(1311,3514697),(1312,2695465),(1313,12101532530699741241361),(1314,8523224525002509566087),(1315,238045945298952),(1316,186923755470933),(1317,67102393539577835217404049),(1318,8449455563656272453805),(1319,3121493),(1320,1017933926738911410),(1321,6973698022811108622486),(1322,1080989262411538473),(1323,8449437547608159715461),(1324,228701170245652),(1325,8818399452329718202543),(1326,828762948898250902),(1327,5132071146352543551689834926194838),(1328,153934379556884),(1329,12101519014403300991001),(1330,75868175800576053846638739),(1331,67102393593621030745907350),(1332,1121496924677243028),(1333,1026919676791791668),(1334,1445724207446794300),(1335,67102172214685994126139542),(1336,846777897297813668),(1337,3837359667078345818120),(1338,72846082459336082153635976),(1339,125356540076101),(1340,1080961229026295973),(1341,70728949673533180319285396),(1342,4746655843864697994391114873102486),(1343,54407860551667615931891737),(1344,229254349103124),(1345,436900847076155412),(1346,508960090381525012),(1347,12101573076292473503812),(1348,8855121781692070961176),(1349,8633927506343123763357),(1350,1126024163603161235),(1351,3023201),(1352,4169419077553211744326),(1353,954848893111279751),(1354,12101573074642400837702),(1355,7010591510958326341767),(1356,77380587498728999045275796),(1357,1481731011212910617),(1358,75566055071195379098968221),(1359,153940822007828),(1360,186923755413524),(1361,3579051200253008257044),(1362,2531609),(1363,1071984270167023814),(1364,2924841),(1365,2924873),(1366,1062977070778040389),(1367,138550680191037),(1368,756695457309204614),(1369,138553901416509),(1370,1130533264211607716),(1371,61150491679154695724429164440912732168),(1372,125355601207437),(1373,3579051193653321211912),(1375,1139540462862303411),(1376,175929444237353),(1377,1657386792460812336),(1378,1333122667527872547),(1379,7932901679850289528979),(1380,968373436358566035),(1381,1117015317564457119),(1382,53331683049503),(1383,8782540875601453505890262563627016),(1384,1531277205727518788),(1385,61151141169350787150201099709271318553),(1386,193520556793941),(1387,1261054626988498963),(1389,8634103167071704154212),(1390,881516075078420073062309994563),(1391,1080995314088083621),(1392,1153060607593251003),(1393,99135754586077220890288153),(1394,186931808477204),(1396,1603406818918072355),(1397,153934379556886),(1398,1585335794821406800),(1400,1477236207611355161),(1402,1333122667058061320),(1403,208915598639163),(1404,229254953140309),(1405,1261054627659587589),(1407,990910129817288852),(1409,21476384830),(1411,21475860539),(1412,1703885830509216145508482672541700),(1413,108312969494662),(1414,194065480204296),(1415,846776247694688277),(1416,10920940892388331913241),(1418,31433842382078812268691464),(1420,3300891422915496352594116245019698093516595208),(1421,7932955736241568268447),(1422,175925082054687),(1423,8892371093253319286929),(1424,1837530228068040750),(1426,14905446625006944854050),(1428,8892375605650314944687),(1429,119861130412236),(1432,3837202016899514548232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2684278,get4 s2684278 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2684278 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14240068b1f10e9 0xd43998083033a 0x8160df89c910f2 0xd360a980d90909) (w 0x115c3c282050d2e 0x29cc06f80e501e6 0x21fc1b6805d1426 0x1f0456484c502d2)) (q (w 0x12ac4368a771576 0x21dc2c7897f033e 0x1ffc43c880110d2 0x14036825710e6) (w 0x1a9628e8a2a84af 0x1cdc52987730e91 0x10b40a189468e9b 0x10b610f84ab101a))) (q (q (w 0xc6c10f84a10e99 0x27641b687ce928f 0x2aec478865f076a 0x87c2c783b10d1a) (w 0xdec166831b14ba 0x113c0f243b58e6e 0x14fc56a8427054e 0x1b9c396865d0732)) (q (w 0x55434c86871246 0x266413080df04c6 0x23544698817111a 0x29741bd8387076a) (w 0x251c0a187371322 0x10b418d85130bea 0x10b60098b0a876b 0x16f2346c00d0785)))) (q (q (q (w 0x144c1b0887f070a 0x163c43b88690ffe 0x81434b833086c3 0x37c07280f30e6a) (w 0x1741b68a130a7a 0x1e14262816910fe 0x1f7c564832d08ae 0x29dc55d87c106c2)) (q (w 0x21dc2c784ab10da 0x1ffc43c880110d2 0x95c28983b510e6 0x26c202ec06d000a) (w 0xe52102c4e906ba 0x14543824257945e 0x145438343318a32 0x3bc54143618a32))) (q (q (w 0x25a40a943b589c6 0x16f607f8728898b 0x8a23e7c4d514e5 0x164452a494787ea) (w 0x2646337815292ff 0x240c10481230456 0xc424e3c2cd061a 0x196c4e6cb310412)) (q (w 0xb3418d89c706f6 0x12ac456886d0562 0xd2456e465b92fe 0x2b3c499890d0736) (w 0x2b8c38086f90dda 0x1a7c0ee8946938f 0x2764104815514e2 0x23c452e831101be))))) (q (q (q (q (w 0x50c4cc8abb02d2 0x1fc41d882cd0636 0x209c474882910f6 0x1446b889711ce) (w 0x27fc4e648f192fe 0x2b3c166831b0286 0x271c44688730fd2 0x1447882b108aa)) (q (w 0x1dcc3a048f192fe 0x2aec47a87d10dba 0x21ec1d883af0636 0x235c44b88e7104e) (w 0x1b7628e819f043e 0x1b74158845512c5 0x196c478851d070a 0x176002805d00da))) (q (q (w 0x276c4e0875715a5 0x14f232dc6e70dd2 0x1cb40d08395030e 0x1a6434386ad0dce) (w 0x1b76270853c830f 0xbca3a0c4f70621 0x14fa478c1d903aa 0x160a4a3c15511fa)) (q (w 0x27424b1c4a70c3a 0x4241d249cd89c2 0x1c9606c8724939f 0x86a503c9af0735) (w 0x86e2c1857f0536 0x1552238c68708e1 0x226417a45558b66 0x28be49c853c9133)))) (q (q (q (w 0x302529c08b0339 0x29a252ac2bd013a 0x8143e281170292 0xc6c3f2874d070a) (w 0x29de1c48a0a8293 0x2af608b8a8b05e9 0x1dc439b86a3136d 0x13a4102863b06f6)) (q (w 0x8244b449b786ba 0x48c0ee830d02a6 0x5a24b4ca690712 0x5a603683b1075e) (w 0x2af408b896914b9 0x1f140b488a10292 0x22ec10f814b136e 0x22e4442880f1022))) (q (q (w 0xb3445a858f00da 0x1402e886f0636 0x48c0c38152822f 0x1f943a6851d070a) (w 0xc6c02e806d043e 0xfd427b4149800a 0x54c1c4869f061a 0x69c09181dd012e)) (q (w 0xb3410f899914d2 0x29744ec40978636 0x1254393895d027e 0x52404b81090232) (w 0x197c25d89770f8a 0xb3418d81171182 0x87c29b814b10de 0x1b440888bb000a)))))) (q (q (q (q (q (w 0x1602e88b50b1e 0x1a8c36186931631 0xe641c289ff138e 0x22f422a82b10cb6) (w 0xb6c036858f000a 0x17445a8885101e 0x17604c80ba800b 0x25e28e838502cd)) (q (w 0xf1a08bc4330be1 0x10a429f41498dee 0x2c3a0b4c44707be 0xebe0a781878692) (w 0x14fa24ac9130b7d 0x15419e44f78a36 0x16fe1a085b4867b 0x24a32dc4570a7d))) (q (q (w 0x24e06080c30042 0x26aa349c5c90ca1 0x12451b49698762 0x26ae1ab868092ef) (w 0x15c14d857d0439 0x271e03d8310936f 0x28de2fe8a8f0a81 0x2af617b81a70405)) (q (w 0x15aa567c5d70cad 0x18a2569c5cd03f2 0x1ec2c04ad98b32 0xe243414add8afe) (w 0x2b9e2a9856a8d07 0x592577c59f0c51 0x15a2579c10b00ea 0x16dc57ec5950aa6)))) (q (q (q (w 0x296e14f8a5a9603 0x1e1a582c1050e15 0x2a5c39b4b0f8432 0x197c5774a97859a) (w 0x26861d889a095df 0x2c4e2ca855315b9 0x293258bc5950c51 0x44c52b4a4d86d2)) (q (w 0x2c8e1d8848c9633 0xe6a582c1131609 0x188a133c35b04ce 0xd5c4294b278aa6) (w 0x2cb6506814e90a7 0x53a597c0ef09c6 0x138c2464b338d46 0x11ac2a84b3581de))) (q (q (w 0x13b44d84b378cc6 0xb8a59dc35d1673 0x9e40ff4b3d81f2 0x2d062838656967f) (w 0x33a5a1c68905c5 0xc9417a40cf873e 0xb8c354818a864b 0x2d1623486148d53)) (q (w 0xe62245c4d50915 0x1bb439f4b47855e 0xe7c1d08a869693 0x2d360a084a69697) (w 0x15b25a7c5c90ad5 0xbbc2b54b518782 0x17242e783c296a7 0x2d5e034815296ab))))) (q (q (q (q (w 0x2561bd80950371 0x2d025acc3cb094d 0x154c2b64b5b8b6e 0x1296252848896bb) (w 0x1b9a5afc27d0bb9 0xac42fe4b619382 0x2d961ab863e96c7 0xf04326802f05f5)) (q (w 0x12ac2b6856b13f2 0x19725b3c32303e6 0x22c062492f925e 0x144c29f4b6988d2) (w 0x2db62e5856896d7 0x15a25b7c2cd0621 0x91259fc56d167e 0x257c18a4b718426))) (q (q (w 0x2dce259888492bf 0x253a5bac4450aa1 0x197c3144b778cc6 0x2dee157822c96f3) (w 0x2de25bec2130621 0x2dcc44d4b7f8b32 0x1ade35b820a96e7 0xbd25c0c27703fd)) (q (w 0x7cc4f74b83862e 0x128c1884b85862e 0x3400b871a970f 0x1c6a455c8ab0026) (w 0x25125c4c103021e 0x6524a2c3cf0132 0x17c25c5c4ff0116 0x138448c4b8d852a)))) (q (q (q (w 0x2e4601881fe971f 0x15ac5c9c56904ea 0x17244a786510c2e 0x154c49b4b958cbe) (w 0x9841b3822e972f 0x3a407d8412845f 0x4c00b87589733 0x19f25cdc7b1001a)) (q (w 0x9825cec4770212 0x8c11f4b9f866a 0xafc1214ba1805a 0x2e5a5d1c07703da) (w 0x7444f64b978b2e 0x2e96259880e93db 0x2e9e41081cf14f5 0x2e9a5d4c137101d))) (q (q (w 0x5540a980df0246 0xd745154ba78636 0x84c1864bab89d2 0xbd406686e0975b) (w 0xc3410689d9125a 0x20840e78737152e 0x221a5d7c31b059a 0x5144074ba19742)) (q (w 0x1b8409e880e9763 0x2e8618d8ba11762 0x4b4370810f14ad 0x206a5d9c2cd026a) (w 0x276c562858913ae 0x209c15883990dce 0x203a562c31b15de 0x2ea43cb4bb5895e))))))) (q (q (q (q (q (q (w 0x2ed45d4c813000a 0xa445d087f7158a 0xb3452e8a5b052e 0x1b82562c37b0636) (w 0xbd40668ba19762 0x2764496831b059a 0x2ec60e78821158a 0x1b842aa83411519)) (q (w 0x7ac108821304c2 0x2a361668821039e 0x1da441382b1046d 0xc6c0e980051026) (w 0x87437081030f2e 0xc4454687f701be 0xbcc49682f51762 0x73c4108ac513b2))) (q (q (w 0x206a5dbc31b059a 0xc445db8bb98432 0x2ec618d82cd1762 0xe6437389db0e25) (w 0x2ede15881d30f2e 0x2ecc3708bb90621 0x209c3fb8bb70206 0xbcc5d88aef03e6)) (q (w 0x2b144ec892d05ea 0xb3441081cf06f6 0xac41ba4ac58636 0x334370892d0692) (w 0x1fdc0918a9701be 0x1e5c5778827175e 0xc6c56287371766 0x277410b881a86eb)))) (q (q (q (w 0x2a5c410837513bb 0x2b145d782cd061a 0x19845d443758636 0x2ebc1ba87f70e6e) (w 0x19bc5d34375958a 0x2ebc3fb806d15ea 0xdd40b08589158a 0x2a5c4ee43758f2e)) (q (w 0x2ebc41082cd061a 0xdd24eec31b158a 0x2b1439b89dd02ae 0x3340898ba086eb) (w 0x48c064814e93bb 0x27743dd835d01be 0x2a5c1bd8375105e 0x1c940a740c98636))) (q (q (w 0x32437081191016 0x37c06689dd0f76 0x3260918375105e 0x209c3fb8965102d) (w 0x206c2cc859d0b2a 0xb3417a834902c2 0x32418d8375105e 0x25962d2866a8e4b)) (q (w 0x1fdc036899115e9 0x283a4b2c58912ca 0x1b8413080d70676 0xc340fe8553042e) (w 0xdec40b881b152e 0x1bac11483950b1e 0x54c34f86a107ea 0x20840e781d300da))))) (q (q (q (q (w 0xbd41a481a703a2 0x32418d8a69059a 0x16c5d341d18246 0xd0c37382470d0e) (w 0xc341bd8335072a 0xd2418d82cd1042 0x25242aa839083a7 0x14c10682130dc2)) (q (w 0x1fdc5c281f103a6 0x1c944b281cf03a2 0x32453482f5176a 0xb3418d83750246) (w 0x3263378af480a7 0x20ba0e8c4550bd1 0x1eec1a4837b1672 0x20841ba87371516))) (q (q (w 0x73c18d805314ba 0x1b4064815483a7 0xe465dc86e08193 0x74c40581090232) (w 0x20840e78a8b091e 0xb341888a5d06ea 0x74e02987370636 0x1fdc2c480df0191)) (q (w 0x7cc54640c98466 0x19c15789308467 0x30c0c780be8bd3 0xc440828390831f) (w 0xb340e982f5125a 0x14f21c8c0530636 0x24e4274866f8a3a 0xe5433286eb1026)))) (q (q (q (w 0x1eec5db835d104e 0x9841c387d70722 0x52c41081cf03f2 0x20bc1bd80c90c52) (w 0xc4411987f706ea 0x74c17a892d05e6 0x1cdc18d8a5d059a 0x2d2457441cf80a6)) (q (w 0xac42dc858d0732 0x144094391902e 0x73c1c888270cca 0xdd441780c90c52) (w 0xc4411987f706f6 0x74c17a892d05e6 0x1cdc18d8a5d059a 0x2e943cb405380a6))) (q (q (w 0x220a029c0530193 0x5144a941cf8232 0x14e029882a83a7 0x912119c3b10ac1) (w 0x275a1bac1f10046 0x19c0aa4391842e 0x14e02987fe8dc3 0xf02392c0711289)) (q (w 0x115c2a047bb882e 0x1d3e107874e8faf 0x160440bc4391319 0x14c4f687fa9037) (w 0x220e20885689043 0x176a410c6891041 0x322498c41d04fe 0x32602987fb0ce2)))))) (q (q (q (q (q (w 0x13c24a2c5010ca9 0xb4c50d49498806 0x2086410877092a7 0x18ea4b2c96b090d) (w 0x20bc1ab84e11042 0x204c02987fb0cbe 0x1ffa410c80f095e 0x16944108629063e)) (q (w 0x1e5c07a8a608fff 0x14c3fd880f0966 0x1ffc3fb86d90d42 0x19c425987968fef) (w 0x14c3fd880f0fee 0x19c4255880a8ce3 0x27fc1cc4671901e 0x1ffe255880e8fef))) (q (q (w 0x137c28e812906c1 0x1154513814f0a7e 0x12cc409879701ea 0x200c0018001095e) (w 0x203c02987fb103e 0x1ffc4058671104e 0x636c89390d42 0x43ff80c91015)) (q (w 0xc41e040019056 0x173c23286148007 0x3262db860c80a7 0x2a5a094cb730f41) (w 0x4445c446718636 0x1e8618b88868f2f 0x1c923fdcaf10251 0x7245c547258282)))) (q (q (q (w 0x1d3e2cd874e8fff 0x2b8a24ac4eb0929 0x16ac2e348038b1e 0x202e2d18b668b8f) (w 0x2e523a6c31b0e99 0x13ac202480f8b3e 0x135c26f83ec880b 0x407589869027)) (q (w 0x10b600b842c81d7 0x67240fc06d1395 0xb92410c6591262 0xc7c314482783ce) (w 0x174416186149057 0x221e0e0817e905f 0x24c631584fb12b5 0x188a4adc5a516f1))) (q (q (w 0x105c32c49878aaa 0x275e20a80029397 0x2b6a4eec5a51055 0xdac32c49ed91aa) (w 0x84412249ff8ba2 0x4644e74a8d80e6 0x6ec0de817c939f 0x13742424a978372)) (q (w 0x2b6e28e87e4958b 0x154231ac635090d 0x2e0a571c46509fe 0xd6c31d4ae9859a) (w 0xa7413d8b9e95e3 0x6d44a58195032e 0x1d9e3b3865c9297 0xe4a57ac1c50365))))) (q (q (q (q (w 0x19425a4c7710dda 0x14f2435c86b0bae 0x4825b3c53f0806 0x433941218002) (w 0x104e00084128ce7 0x19ea33ac0010ce9 0x4366467b8002 0x1b3e00086ce8d9b)) (q (w 0x1b12364c0010d91 0x412846c58002 0x1a5e000869684a3 0x25420f2c00103c9) (w 0x459249518002 0x1a76000869c964b 0x2e62584c0011611 0x111c4a840018002))) (q (q (w 0x2e0e1c2839496e7 0x2e163da84ad117d 0x2e2625584b70f4d 0x12cc3d24b85970a) (w 0x197c4ee4b8b9142 0x404085889c93bb 0x2e66379871e972b 0x6840d1803d0825)) (q (w 0x39e07b818501ce 0xf60d0803d0345 0x2524074800102d6 0x1b1c353871d01ce) (w 0x14fc5b3842707da 0x1b8c35685ad0a7a 0x2e2a073c6eb1272 0x24745c340f7970a)))) (q (q (q (w 0xc7c109859d0b0a 0x2c4c45281e31076 0x5ae255886d114e 0xc7c2ce8b7913c1) (w 0x2c4c45a81e3107a 0x5ac460886f116e 0xe5437589390a7e 0xe1432e85e11276)) (q (w 0xe1449d416b8a3a 0xf1402d83e2830b 0x16744e08585048a 0x156c2ac831f0426) (w 0x95c41d81a38dce 0x6140ee81e3072a 0x21b44538b13114a 0xe1432e85e10956))) (q (q (w 0x20f22acc51d02d6 0x78c1ca82570346 0x2c4c45a893b03ba 0x5ac2ac886f116e) (w 0x14741c2865d0bc2 0x19a40138b5482d7 0x166c30982430c22 0x11543c888f3058a)) (q (w 0x14dc1098aff0cb6 0x29f20d1c445117e 0x164c2c0856b0b9a 0xcbc0a988f30246) (w 0x2e14256806d08aa 0x212c0f188d90aa6 0x14f429f84d50346 0x1b9c37586871272)))))))) (q (q (q (q (q (q (q (w 0x11cc0c281dd072a 0x238c476887d115e 0xb6c06f816b117e 0x14741c2865d0bc2) (w 0x61648e831082d7 0x5ae1c2816b1445 0x7920d1c0f51445 0x39c126824f08aa)) (q (w 0x14fc5b384e1084e 0x1bac49c85170a7a 0x19742d683951446 0x14740b581a30252) (w 0x165c2c040e7870a 0x20f20b5c5530426 0x1842126c8b503c6 0xe3c3bc424f8be6))) (q (q (w 0x66a073c38501ce 0x24016802902fe 0x9e41378610871f 0x156e22a87668ab3) (w 0x1d7a353c4550bf9 0x232400b800d0026 0x1b1e20983ec8d5b 0x1c7628484fb1735)) (q (w 0x9023b3c4151395 0x19424a4c247004a 0x9f40ce49cb8c36 0x75c48a427f84fe) (w 0x26a64d4855c922b 0x15c24f0c31914b9 0x96c1b84a7d83f6 0xc5c5384b5584a6)))) (q (q (q (w 0x8541e78582970f 0x43c18c8a56973f 0x2cf61aa8b3c9743 0x12621d6c3ad0d8d) (w 0x8244fd46c78232 0x2e96104858693f7 0x8b25d3c04b1319 0xf3c5a64ba983c6)) (q (w 0x2ebe09b8310969b 0x15a25d8c02f0781 0x26325c8c56b1722 0xb341864bb3895e) (w 0xd2c1a986ce976b 0x223e0f1888e976f 0x18da5dcc06d1661 0x26242534bbb89ba))) (q (q (w 0xe6a5dec1431313 0x2ecc4644bbf85ba 0x237c56e82190afe 0xfee2d885b307f6) (w 0x16cc1fd858111bd 0x22ea1fdc8790b62 0x3d44be45b1895e 0x157455583de8b67)) (q (w 0x211c2ce88de90f3 0x166446f484787f6 0x1fda474c3fb11d2 0xfd436187f78dd2) (w 0x78c00288609557 0x1154555822d0aae 0x2186158806d0b12 0x218446a859511bd))))) (q (q (q (q (w 0xfee474884707f6 0x22ec1fd84b30f61 0x1ec6070839a87f7 0xfee1fd85b11191) (w 0x16c61cd89b50459 0xf4a112c225144d 0x7c584484780a2 0x21861d88ac4803f)) (q (w 0x8b245dc67b1649 0x11720f0c1e10556 0xfec476445d8e1e 0xb5409c80b687f7) (w 0x101c2a040b788ee 0x1b42387c44f07ce 0xadc032805f0ce6 0x23562f185fc9193))) (q (q (w 0x17fa46fc06d07cd 0xac41c948e98562 0x2aae26f854091db 0x1b32201c4030bfd) (w 0xcc4562c38306fe 0x2f0601383c09613 0x24345e1c3b113bd 0x2f1e2708af8978b)) (q (w 0x2cf25e4c4d50a81 0x3ec33a4bcb8d12 0x10bc21285fc979b 0x198c2808a98885f) (w 0x1bcc38f84ee8bfb 0x2a661f584ee8de7 0x82a2e0c5c10c71 0x2f3e114822d050a)))) (q (q (q (w 0x17025e8c5f711cd 0x1adc36445c186b6 0x297e1fd8a5e8d6f 0x2f3a5e9c2190b05) (w 0x10ac2fb4bd58d6a 0xd4c17344238846 0x179432e41df83be 0x2f5e04c80588857)) (q (w 0x2f6627584dd0e0d 0x2f6e46185010f91 0x1b221a8c35105c1 0x2a621bec37d0702) (w 0x1ae41054a9987d2 0x1bcc20584028d73 0x102e0148b808807 0x100e21784c10805))) (q (q (w 0x15a2040c0810311 0x175c0ff41898b26 0x6262a98188885f 0x216c42e892910c6) (w 0x9861fd82608983 0x1d8a494c3fb13d5 0xfec4cc476387f6 0xd9e1fd83669333)) (q (w 0x274a4f5c3fb1515 0xfec1a149d387f6 0x27661fd89d88687 0x3253dc3fb14f5) (w 0xfec139400d87f6 0x4e1fd801284e7 0x1a3200bc3fb002d 0xfec117468d87f6)))))) (q (q (q (q (q (w 0x252e1fd894a845f 0x2452216c3fb0859 0x3400c43fb87f6 0x3400b8732922b) (w 0xaf42f689e29517 0x4c3a549e3842e 0xf7a5c0c00d002e 0x24525eec429084a)) (q (w 0x15aa48ac0170026 0x2f7e2d081ef0b9a 0x2f860ec81d505ed 0x2f8e42780f50f3d) (w 0x2f963ca80f50fb9 0x2d725f3c0830065 0xd4c3664b5d8b2e 0x3d442c4be98696))) (q (q (w 0x3e43ce4beb8f52 0x1df24c9c9930f26 0x1dfa3bec1bd0386 0x1df63be87b9038e) (w 0x2d723bfc5b90ac5 0x5bc13047b983e6 0xd9c0ce81970112 0xe061c0895096bb)) (q (w 0x9825c3c1f3170d 0x252a5f6c389070e 0x44c3ac494b82da 0x625f7c793020a) (w 0x2df200ccb7d05aa 0x4c5454bf185aa 0x2fce1668b7c9517 0xeb2095c12b1295)))) (q (q (q (w 0x4fc3af43ad8766 0x3cc20943b38272 0x54095494b81ca 0x25e61c489788257) (w 0x2fd65cb863102d5 0x2fde331845f0aa1 0x299e5f68a6704c1 0x20725fcc5e50bf1)) (q (w 0x7a25fdc1d916fa 0x4e444e426b84d6 0x206c2c14bfd827e 0x16025ffc59d1037) (w 0x3bc3da4c018c62 0x3bc3d44c038fa6 0x167449b40ef8f8e 0x301e1ae86be980b))) (q (q (w 0x91a4a2c6611289 0x10e413082c1174e 0x247449b829f0c62 0xb4c30f83130b3a) (w 0x222c35f4ba78622 0x30262ce86288d7f 0x1602605c1ef0f19 0x13d44124c0d8bda)) (q (w 0x11842338824981f 0x304e29688249823 0x25c6524845512e1 0x98260ac3ab13a1) (w 0x1eec2b54c178bae 0x25c627189709833 0x292260dc6ed0eb9 0xbc3dd4935926a))))) (q (q (q (q (w 0x9823ddc56d0ad6 0xbd417d82cf03d6 0xe6260fc9eb183b 0x109c2fc4c219836) (w 0x742444c238bfe 0x11c62388152803b 0x274a1acc35902a5 0xcfc1f24c258782)) (q (w 0x30a64c18a48984f 0x303227fc4ff181d 0x185c316826107f6 0x2fe61548bf8981f) (w 0x2ffa615c213174d 0x266c1d24bff8426 0x30be4b58b3c985b 0x2542618c5e312a1))) (q (q (w 0x2c02619c4eb09ba 0x11941e04b018756 0x30d633a837c88cb 0x30de03482b50f61) (w 0x1a6a61cc3890629 0x3841ca4c3b8b66 0x12961d884a481c3 0x20aa61ec9671679)) (q (w 0x5c40ca4c3f8b46 0x302618f8c089883 0x310e0ea81d70481 0x982622c2b50731) (w 0x3112623c2bf0572 0x2092622c45b127a 0x982279c4f309fa 0xc5430f82d3181a)))) (q (q (q (w 0xc7c61544fd97da 0x114622886f29857 0x17de2fb8a8f0a7d 0x1bce0f183b112d9) (w 0x10de21b84310aa1 0x290a624c9350a75 0x167c4684c4b88ae 0x8243c34c4d8b32)) (q (w 0xe7c1d64c4f878a 0xeb62f78260873f 0x15b2628c5e512a1 0x23ca217c569085e) (w 0x2362629c8d90b16 0x259c3ba4c558ae2 0x315e14a83908eeb 0x1f2600cc010b05))) (q (q (w 0x2a941734c59808e 0x316e2e78614954b 0x59a62ec5d104c1 0x2444124c5f8bce) (w 0x65e0cb819d02e2 0x18524a9c95304c1 0x31865c8856b04de 0x318e5c8826f0ad5)) (q (w 0x319631584fb0cad 0x11142db83c510f1 0x18b4594826098cf 0x1d9c0014c698c2e) (w 0x28d430b85690ad6 0x28d62cf85c90cbe 0x2b9a635cbed0371 0x2fb43b14ae78b26))))))) (q (q (q (q (q (q (w 0x31be0338b1498db 0x30c2244c9b30911 0x1b941c949b38bca 0x305e3168c169863) (w 0x195c2eb8bed12a5 0x1754284865092a7 0x31ce04b87de98e3 0x55263ac06d128d)) (q (w 0x305c32c4c779876 0x23a260bc3670caa 0x176432c4c798b6e 0x30e263dc36704c2) (w 0xf042174c39842e 0x1ec603687b098fb 0x275263fc2a917d1 0x140460b4a419482))) (q (q (w 0x24f649e839a9903 0x11fa057c10b015d 0xd1c06dc0db099e 0x2e82267c2d3141e) (w 0xc5c5f94ba1859a 0x2a3618e8a8c97e7 0x1302029c66300a5 0x2f8460f44c18c66)) (q (w 0x23c64788c1c983f 0x29ea4cccbe11331 0x2b0c2014be197c2 0x2b0e1b689548807) (w 0x254a095c1010255 0x266c587495386ce 0x28be2898a2e983b 0x320e1b6850112b9)))) (q (q (q (w 0x3172642c59111c1 0xd9c32a86590c5a 0x18b4605826098bb 0x1e7a4a9c9530c2e) (w 0x552193c327063e 0x186c18a4c8780d2 0x304e2938c129913 0x292e5f68a4b14cd)) (q (w 0x15a24afc20912bd 0x5c40da492b9256 0x19e0338470836b 0x1542238ca410459) (w 0x17940b34a4188c2 0x21e61d888789917 0x1b3a646c5db045d 0xf02647c2ad0552))) (q (q (w 0x187c1874c91881a 0x154c5c98ae69927 0x5e60bc84d29727 0x25d63c98bef12e9) (w 0x2b864ec8ae104c1 0x2fd264ac6170ca9 0x163c42d4c97853e 0x322c3664c999066)) (q (w 0x31fc1a58353158a 0x1ad401c820a9917 0xd2c1a9828b0d8a 0x82e15389508073) (w 0x53a4e2c3c51389 0x326e29f88fd91fa 0x32760368455128d 0x327e0ec81d70621))))) (q (q (q (q (w 0xe62650c21704c1 0x2b1463fc39518fe 0x31b664f8c6c9947 0x327e296809f0371) (w 0x84c18f8bfb174d 0x2ffc02a8936974f 0xa441304bfb8b3a 0x32961c28a2297ff)) (q (w 0x1a422c8c270d3d 0xab45624c27990e 0xea41d28936994f 0x2fb40f68b709953) (w 0x4fc09c8ca90606 0x325e64b816a8607 0x329e1ca8ca70735 0x2fa2655c40d0785))) (q (q (w 0x92e6518ca70496 0xd4c17382650735 0x328e62e87c084cb 0x2cda653c1c5166d) (w 0x5c1d14b378392 0xef41db83ff0026 0x5c1d38498995b 0xffc009800d0d1a)) (q (w 0x75c10b8c5c87ff 0x32be02a83128d1b 0x8b25eac67317a9 0xdfc5924bbf977e) (w 0x2efa658c39b072a 0x15fa5dfc6ed0d86 0x32ce30b85870472 0x4a4090869101f9)))) (q (q (q (w 0x4860df8b5c81fb 0x1a4622a82b11279 0x2d7615882b50f01 0x2fc618e812d17e1) (w 0x195432882d31379 0xb2a4decc89062a 0x26405e42cb8ee6 0x2c863678b20996b)) (q (w 0x17245c9c5931725 0x32e60348790996f 0x55265dc3550f81 0xd540768aa5954a) (w 0x32fe22b8784997b 0x1a4a660c4930ad1 0x17ac2498cad0c56 0x330e2e48b1315fa))) (q (q (w 0x2d4a662c1e31979 0x2bbc4a7880f0c2e 0x2d4e2cf85c90d26 0x1e3e3c7881f0459) (w 0xf024ffc9ff15c1 0xfb2217c42f07de 0x1502570c44f088e 0xe62663c44f09ce)) (q (w 0x1ac5bd4cc9854e 0x33261c18cc896f7 0x13c215ec2bd04c1 0x1bc0b24b999732) (w 0x18e03189569997 0x15bc2b885530b4d 0x8b41d585b703ba 0xacc0358a430bfe)))))) (q (q (q (q (q (w 0x255e10c85848b4f 0x290e2d585ad17a1 0x2f46208840d0ad1 0x4fc18a4ccd88da) (w 0x1d6608c8758999f 0x3ae07589f30cf5 0x27fa4f9c219199d 0x2ed212fc25f04b6)) (q (w 0x15ba4ffc213062e 0x7925dac1fd077a 0x278c0904ccf888e 0xac455b89d493c7) (w 0x1d5c19f83f508aa 0x33461aa888e956f 0x28141ef89fd0d4d 0x115435d86f90ea6))) (q (q (w 0x31161c28c4493fb 0xfd4375895f0e25 0x257e158869f0d42 0x103c2a384cb0a15) (w 0x142e062819d0326 0x290e47384551485 0x552669c35704ad 0x23aa66ac6a3177e)) (q (w 0x12bc4754cd78966 0x17ac5534cd99172 0x334e1c28cd2954f 0x1c2609e81450e11) (w 0x2fb43f682b1012d 0xe2c5c381f9108a 0x1cdc52e88e713b2 0x208c475831b15de)))) (q (q (q (w 0x2e0a66dc8c70b5a 0x1de437686a3075e 0x7f428e83850cba 0x48c0a187090fda) (w 0x1ebc16685ad19b6 0xec459743af918e 0x73c50a88a90f9a 0xc5c16681230e12)) (q (w 0x33765be88dc99b7 0x14422831719b6 0x231c16683af11a6 0x22a21d7c7af1172) (w 0x1fb40e7851d171e 0xc5c66e81430e12 0x22e42d58005108a 0xef436341cf859a))) (q (q (w 0x246445484d508e6 0x1c243f6851d171e 0x2422363c5ab0286 0x12ac53d88a901be) (w 0x208c2d588eb0636 0xebc47781cf0d8e 0x73e3d788b9118e 0x203a1d7c3850cb9)) (q (w 0x239c1ea89330916 0x32744a388ef0d36 0x1b42d58b8f02aa 0x211407a86f311a6) (w 0x203a1eac8eb10be 0x239c245c93315ca 0x5544af88ef0d36 0x50c2538621143a))))) (q (q (q (q (w 0xf54289851d0fda 0x22a407a86f311a6 0x217c422806d0956 0xc7c66e43d591d6) (w 0x187c60288dc8d8f 0x1c260a186c78d8e 0x277447384551935 0x22a407a8b8f11de)) (q (w 0x147436381230956 0x16ac1ea87090fda 0x234a1eac8eb10be 0x1cb45cb89c1152a) (w 0x239c22a853f11ba 0x22a45c788ef13ba 0x2372363c5ab0956 0x14743f68bbd0426))) (q (q (w 0x1b1e18f86c70a26 0x1354270880f11dd 0xcfc1ec88e7090e 0x55434d869f1266) (w 0x22a407a86f311a6 0x1b1c422806d0956 0xf56475885f07aa 0x554469848b0d35)) (q (w 0x2774422806d0de6 0x122e42f88a901ea 0xc7c4bc8bf511b9 0x234c4e083d9108a) (w 0x239c5138a910e5a 0x1c262d189528d8f 0x21e62d5858b10f1 0x1c2618f89790e11)))) (q (q (q (w 0x234c38480a51089 0x135427187cd10f2 0x122c47384550d8e 0x22a407a8a1d11de) (w 0x14743f681430956 0x1b1e1e2885f1046 0x203c03689f711cd 0x128c1894709908a)) (q (w 0x256c46e8213192e 0x197c66147cd863e 0x3d447388a90fdb 0x1a8c4e0815507b2) (w 0x14f439a872d11ba 0x2114384806d09aa 0x1c261e2885f0f9a 0x1f365c784ab1151))) (q (q (w 0x1c262d5870911de 0x122a2d5c5ab0f99 0x2a3c521448b8956 0x239c22a858b0a7e) (w 0x234c2d588ef0916 0x23ac1ea86c70e12 0x122e07a814e87ab 0x336446381cf07a9)) (q (w 0x21dc45c8cd70f5e 0xf562dc8b8e839f 0x16ae467866511e9 0x170a363c5910d4d) (w 0x16342fc44098812 0x266c4c647098b72 0x160c18885eb0946 0x16342b147af8b02))))))))) (q (q (q (q (q (q (q (q (w 0x203e60d85fa8f9b 0xfb409281270825 0x252403e82469047 0x15ac13b8b9080fb) (w 0x161c0eb8ca084ef 0xd6c2d848458aa6 0x2ff418a45b18556 0x19b432c4879859a)) (q (w 0x154c2ca857e9153 0x234e2cd8c0e9173 0x11ec16a813d01b9 0x169e22c85a691cf) (w 0x15b2484c35501cd 0x52c07b49198b2a 0x1d8c14f818492a7 0x39a4adc253042e))) (q (q (w 0xd5c1c9497986ae 0x48c06f899893ef 0x2dc2521c15302aa 0x2fb253dc31f0b3a) (w 0x16ba547c9490582 0x103412745af804e 0x1e46544a9187de 0xc741098245151a)) (q (w 0x177c3084a8d97e2 0x193c19a83430cd6 0x1dcc42b82f505ee 0x2c4c3138625061a) (w 0x215c002883c8bbf 0x12d42ef8c090f4e 0x126403d80d50862 0x2421c8b130786)))) (q (q (q (w 0x33402a898d07de 0x35609c84b701ae 0x177e0eb81db0b05 0x1cca312c59f167d) (w 0x5400580110ec2 0x193c19087328c9f 0x2044008800b002a 0x29b44fb464f905a)) (q (w 0xac4385476186ae 0x1e66327879893ef 0x206a536c5c915cd 0x206e0ed81d70022) (w 0x15aa291c57b0a45 0x15ba2bdc1db03aa 0x3a45e64ae58baa 0x2cfe227895095cf))) (q (q (w 0x129a0bec17d0365 0x10c41e941b387a6 0x76c0ea828e96e3 0x2f360218696851f) (w 0x1a9a5b5c93916d5 0x2d841cc46a79842 0x2fd615883d916c3 0x1d2a4fbc9f70d4d)) (q (w 0x2ff600880150016 0x16741e28bf50e15 0x2c00a85810b0e 0x1e640ed81d70022) (w 0x16242ce89f683b7 0x27de008800b002a 0x17844fb86310bbd 0x9642fa8bfd03b6))))) (q (q (q (q (w 0x135452441db905a 0x1ccc58d87d884b3 0x2c0ec8015070a 0x1c9c1bd81d70022) (w 0x76c00880150016 0x76e07a86f283b3 0x209a35ec6bd0c71 0xac458a49f792ce)) (q (w 0x764257881497fb 0x103406241d99022 0xe6a602c3c10832 0x10dc4c64c0f856a) (w 0x440ec889c886f 0x292a0ecc0150016 0x12cc44e4c1b8286 0x30e41b34c219736))) (q (q (w 0x1c2a64bc9cb0cb2 0x22e42ce870d1006 0x19743a585e115ba 0x1ca439689231382) (w 0x12ac38d84550a7e 0x7641d283a90a3a 0x32a23f0c7e1070a 0x1ab23a5c74b0b3a)) (q (w 0xfdc1fe87e1095e 0x1d2a3f0c1d907e2 0x3945e6474b83b2 0x16441ec871102a6) (w 0xac457d806d193a 0x1b0c4e0874b0e16 0x14fc39a872d0d46 0x12ac356871b08aa)))) (q (q (q (w 0x50c25384af0a26 0xff41ce87e1033e 0xe9c1f883f7074a 0x308444e873303b2) (w 0x7641fe83f707e2 0x394079867a873b 0x15fc14d85f087b3 0x364550429b8b06)) (q (w 0x15bc13a89ba81b3 0xe74595427584fe 0x7641fe83f107ee 0x188c268801684ff) (w 0x552356c5530792 0xd1200fc153003e 0x21e2385cb9d08ee 0x274a3a5c82d17da))) (q (q (w 0xec37747e19106 0x115454a89d50846 0x108e1d884df09ae 0x1bbe081810f0e4d) (w 0x21e609681350e4d 0xd7431f89af1581 0x220e038894c8c7f 0x2a9a4a6c9910459)) (q (w 0x10d405d49918792 0x167c5b64435818a 0x24ee1ab893a935f 0x88622b822106e5) (w 0x26ee02f803f02a5 0x2cae28284f90019 0x2f3606680d30325 0x672095c1bd0255)))))) (q (q (q (q (q (w 0x114219cc1950672 0x154c48c44518892 0x2f2e5e587349233 0x2c72610c90703fd) (w 0x111c3828951164a 0x99c2a08517089e 0x244c375873515ee 0x138434d86a10d46)) (q (w 0x18dc57885c2963b 0x1154223870710c2 0x24cc3a184e1089e 0xdf41cc45c39226) (w 0x150439a86ed04ce 0x244c57b8b250b86 0x145c570426789c2 0x104c133872b0a82))) (q (q (w 0x2bec57581270cf6 0x138458e869d15ae 0x332419886cc84cf 0xd741c289b086fb) (w 0x1a760368aba8b87 0xca631484b30651 0x1e72366c4fb1229 0x11a452a48618966)) (q (w 0x2aee2348c5a922b 0xf6e22b83db190d 0x213a570c12306b1 0x612578c85d1812) (w 0x2bde251895b0c62 0x1f7457dc51d125d 0x2df45d6814306f6 0x24dc2c2861f0bc2)))) (q (q (q (w 0x189c427821315ee 0x115442b885d0b3a 0x1302578caf110c6 0x138c59a89a10756) (w 0x2bc44ee884e8983 0x58c2604af190ce 0x2bc4419806d10ce 0x1efc0a589930bea)) (q (w 0x58c112886282c7 0x1b40a5899309c6 0x58e3df8af11066 0x46a112c4ab10ad) (w 0x12ac42a411b800e 0x216a0b1c85702c6 0x58c43044c19492 0x89442a416390ae))) (q (q (w 0x24cc58984c1044b 0x150451b872b0bc2 0x115457888330b22 0x20cc43182b110c6) (w 0x26ec00f44c195e2 0x237c0aa87110906 0x1644428879d00da 0x1a8c41982b108aa)) (q (w 0x1d544e0875d0d86 0x60442b8b630966 0x20cc22a859102c6 0x1841e3401f95e2) (w 0x11542c88a9513aa 0x1bb43978a0090c3 0x21824eac701067e 0x137c53586cb0de2))))) (q (q (q (q (w 0x216c42f885109ae 0x178c58989d5044a 0x1154260801f0bc2 0x2bc441988630562) (w 0x1574554822a803f 0x16142db82a50412 0x8962cc860d0c26 0x17b462e85090d99)) (q (w 0x1a32260c7fd0bd6 0x8942c284450f9e 0x194a112c5990cbe 0x16dc1bd86ed1606) (w 0x298c4d483150e02 0x8941e284a300f6 0xca442d8c9914d6 0x20cc03684ab10aa))) (q (q (w 0x185c259879d15e2 0x197c2608add0c3e 0x215c0b1801f0b32 0x197c2608b1310ce) (w 0x21744338163003e 0x58e2578856803f 0x18fa00fc01f10b2 0x293c4d0422589da)) (q (w 0x183637d88e88983 0x16ba31fc4d516e9 0x7d42b5856d082e 0x1cac60a8afc8b5f) (w 0x245c29d885b0b6e 0x115400f84e107aa 0x279c29d43d590ba 0x36c1a246cb89c2)))) (q (q (q (w 0xf561ea885481b7 0x22e42c08057086d 0x16d202bc5950aa6 0x1b361a2862309a2) (w 0x62206ec2d701b9 0x214665687cf8b96 0x129a430c8fd0a81 0x17c33a48678286)) (q (w 0x2ccc3b848b980ca 0x180432a48fd8c76 0x14741d749178cae 0x26a628e853e875f) (w 0xc263108309094d 0x32d24c8c5931321 0xec1e3406f80de 0x306a4eac3df07ce))) (q (q (w 0x111c29d49e7837e 0x4f4188453b8a32 0x5dc5634a0185aa 0x293e27c8a9c82ef) (w 0x310208dc00f0235 0x2e8c27e4a9d89f2 0x2192554c2130b36 0xef457f4ac78956)) (q (w 0x13de22384f695e3 0x286214ec29d014d 0x17c250cc72b1266 0x165c6054b03853e) (w 0x10641e04b1d8aa6 0x24cc5504b338056 0x2fcc09a871a96eb 0x9c45ff4ba397e2))))))) (q (q (q (q (q (q (w 0x2eb611f8271866a 0xc5c2ce837514d1 0x22bc1bac1f10426 0xe2e1c588ae97ff) (w 0x302e4068c47066a 0x302c120859d115d 0x302e10989ff062e 0xe2a60acc59047d)) (q (w 0x20346058c1504e2 0x2fcc10989ff062e 0x22821c5cbff1746 0x23c4066871b028a) (w 0xe2c0f88bf3062e 0x20344ff82710522 0x8ac2f08ba48523 0x1f121c5c2b116c6))) (q (q (w 0x1c6e42b87a701da 0x107a5d1c14316f9 0x30d2043c3b9010e 0x19d25d2c125024e) (w 0x26e25ffc125024e 0xc1433e447d88fa 0xc524dcc2cd05ea 0x85c1c88c0b853e)) (q (w 0x154c40b8582982b 0xbd240bc47b001e 0x306e16683350602 0x240c1778c190ad9) (w 0x18640048553099e 0x35e06b847b08ee 0x35c60d88170b01 0x2632068c55301a2)))) (q (q (q (w 0x160418a8439027a 0x188c1a0800f0b06 0x35e2a982cd01a2 0x33448182f10f75) (w 0xd0406b89b90212 0x34431183450676 0x23ca068c2cd0aa6 0x22bc3e9884b044a)) (q (w 0xbe408487ba81af 0x9840fc856b04fa 0x541668553042e 0x173458142ef81a2) (w 0xc4413082f10ad6 0xb340668c15062a 0x160c21c80d1002a 0x11de2a982ef0b02))) (q (q (w 0x7e42b5827d05f1 0xc6c09e88be902f 0x205c1308a5b182a 0x344177858108ee) (w 0x3461668553002a 0xbbe0fe87bb14ad 0x7540ec8a6d1051 0x1eec40b44779062)) (q (w 0x205e166855303f2 0x266c4dcc31b117d 0xb342a982190b06 0xbba4cdc0d10e4e) (w 0xb342a9899b1372 0x32b45b6801285df 0xc541a0862308ea 0xb342be898d00aa))))) (q (q (q (q (w 0x154c5948ad304c2 0x15f62f582ef1036 0x1c9e10c81fd0e4d 0x266e2b68a110745) (w 0x15f42c182190e4e 0xbbc40d855301a2 0xe940fe899a8afb 0x154c2c0857f0432)) (q (w 0x1c9e177881b01a2 0x7f44dcc27f0e41 0x30543184a5b9336 0x296c10c858300aa) (w 0x206c06882cd0aa6 0x1c9c2be872705de 0x18040b0889c85df 0xe942b4857f0afb))) (q (q (w 0x266c52d81fd1616 0x20b2393c55301a2 0x15ec2c0860102c2 0x1c9c0eb81d91052) (w 0xf3c5e941d78aa6 0xd942f585dc8af7 0xeec17c856b001a 0x154c1d1802f1616)) (q (w 0xe742be87208e4f 0x1c9c2b6856903fa 0x85c40b826114a2 0xb342c1857f0bbe) (w 0xbbc2bd81d701a2 0x19242ee457d8aa6 0x9843118217181a 0xbe40068a5108f2)))) (q (q (q (w 0x15b42b587bb0776 0xb3440b83a503fa 0x154c2bd81d701a2 0x346177857d0792) (w 0x2c0ea828f16a1 0xbbc2bd81d701a2 0x76441440d18aa6 0xd042ea85b483af)) (q (w 0xbc447341d987e6 0x164c2ca88f2851f 0x11e450b42ef81a2 0x341dd8ae48683) (w 0x1bb41cc456d83fa 0x1b45b083e28afb 0xeac3da884b0562 0x26fc4da8b108bbf))) (q (q (w 0x1ed442587f30562 0x7740fc8bed0c93 0x17541bd85df0ade 0x4f400b8319062a) (w 0xd042b6839d1402 0x16542c482cd0aa6 0xf142c981d70b2e 0xf241e780d10aea)) (q (w 0x61c607456d85de 0x1b0c11681dd0dc2 0xf9438086ed0d46 0x212c65c82b308b2) (w 0xca0c3c2cd0f6a 0x61c3c840338226 0x165c2ca8589030f 0x16d2159c0d1078a)))))) (q (q (q (q (q (w 0x41433e862302e6 0xb342a9813d08f6 0x212c5fa88cc8bbf 0x2fb40bf87ff0f6a) (w 0xa8a0bfc3f306f6 0x2c6c48f80ad0172 0x27ac1b1841b02fe 0xcc17c856f06d2)) (q (w 0xe940fe83bb0226 0x154c159808b0bbe 0x75c2cb8595059a 0x15d42b983c50b26) (w 0xce1f983cf01a2 0x16dc056c0d711ed 0xe940fe83bb0ade 0xb342a98315027a))) (q (q (w 0x164c0eb85970b2a 0xcc1e780d10aea 0x188a019c2ef0ada 0xb342a981d90936) (w 0xeec2b740d78066 0x16fc311417f83fa 0x35c0bf839d08f6 0xfcc1e782cd0aa6)) (q (w 0xce01982ef0ada 0x22640178b5f0add 0x280461681fd14ae 0x164c0eb82cd0aa6) (w 0x1ec206bc0d10aea 0x1ed44258c030562 0xa8e1a4836902ff 0xddc0ca81c9030d)))) (q (q (q (w 0x2b020c3c4bd0546 0x13240c342a385d2 0xbc31182f909a2 0x15bc52884791666) (w 0xb342a981fd001a 0xf142cb85950b12 0xcc17783c901a2 0xa3c2b741878ada)) (q (w 0xe741e0847b0d5a 0xf3c1668553030e 0x15b401980d705de 0x61e08280ac81af) (w 0x61c1d281130159 0x16dc2b28b5f05f2 0x1654166803301ae 0x3442c981d70b2e))) (q (q (w 0xe72019c56d079e 0x2b65d083191402 0xbbc0568033115d 0x3442ba8595079e) (w 0x2b62ca88be8067 0x35e0b8852715e9 0xce06880330159 0xc5402a81390749)) (q (w 0xb340fe81f917da 0xa3e4af8154830f 0x32159c0ad01a1 0x2bc45da84c90836) (w 0x14140c3817a85df 0xedc0ec84990ade 0x1c2c18a86ad09a2 0xbbc1d2813d173a))))) (q (q (q (q (w 0xf2423989cf0c46 0x15d401982b3079e 0x164c0eb82cd0aa6 0x140c2da403381a2) (w 0x134423983b70932 0x175c28388a8830f 0x21142da817b06de 0x61c00b843d0a62)) (q (w 0x1c2c25384d10952 0x16542c9813d173a 0x11cc311803301a2 0x1c820bdc553059a) (w 0x106c5af4187873a 0x7f45da82f90c8e 0x10f458141d995e2 0x8642538587062a))) (q (q (w 0x4640ec42b3828a 0x61c084817a83b3 0x11cc31182b303b2 0x3442c982cd0aa6) (w 0xdac17c417b8066 0x85c605418783f2 0x75c1668261108a 0x76601980d10b26)) (q (w 0xace2da83f90be1 0xbbe41e8a331179 0x3442ca817b117d 0x4d609a8a4482f7) (w 0x239a1bbc1451489 0x26e220dc47b0d9a 0xb345d08319026a 0x76224dc0d10b26)))) (q (q (q (w 0x106a1b4c36306d2 0xe4a20dc2cd0aa6 0x17841bd85f90c6a 0x126a1c9c587062a) (w 0xbc43a0449b8206 0x26e2178c2cd03ba 0x2f82264c1050226 0x2e8418c88390936)) (q (w 0x2b224dc0d10b2a 0x1922056c0d10836 0x7e44dc82190e96 0x23cc2c481dd03fa) (w 0x16542cb849b0b26 0xda40bf41f981a2 0x2b40fc82f90692 0x23cc0bd88af059a))) (q (q (w 0x16542cb849b0b26 0xba44df40ad81a2 0xbe41a482a282ff 0x1b42c988f3059a) (w 0x165c425849b0f6a 0x2b409180d10b2a 0x7f40ee894c83fb 0xac42c480ad0246)) (q (w 0x1ed4036859311e6 0x16542cb884b0936 0x2ccc2b740ad81a2 0x1342fc80bd0b6e) (w 0x13242f081c9008e 0x7743e98587119a 0x1e44104844508aa 0x1c441c58b1106f2)))))))) (q (q (q (q (q (q (q (w 0xcfc3ab86eb0b4e 0x54434f86a107ea 0x23cc15885530246 0x54606f884b00da) (w 0x1bac38882090725 0x1a8449983f50eae 0xac4166869b0d3e 0x5440aa80df11e6)) (q (w 0x1ed403680ad01be 0x22bc42588f70936 0x16542c985890aa6 0x5ec01980d10b2e) (w 0x2b6036828e8067 0x165c42582cd01be 0x126c3da859311e6 0x7e20a8c0d10b2a))) (q (q (w 0x18b417c862308f6 0x5440c381d906ca 0xcc45f82cd0aa6 0x1fca019c0d10b2a) (w 0xcc091814302fe 0xac43da88bf00da 0x164c42588f30936 0xce06885970b2a)) (q (w 0x15a2068c7470811 0x106457e4151995a 0x1bec363417b883a 0x1ecc40f8a8905d6) (w 0x5fc56f80be82ff 0xd0a0bfc5e10f36 0x4243ac418785a6 0xfbc1f9853283b3)))) (q (q (q (w 0x6244eb8a6c83f3 0x4bc66541fd8b92 0x14fc26c8b72825f 0x6da147cb670a7a) (w 0x4dc43c42a382de 0x5de16b817685d3 0x2ba0ecc11103b1 0x71464f40af838e)) (q (w 0xd0e2808b3685d7 0x293a1b2c593154d 0x142463d436988ea 0xe4e2d68b208717) (w 0x2a42204c1bf1495 0x2c554441b882e 0x126e1578c6e883b 0x2ada033c2af00cd))) (q (q (w 0x3d44bd44d98b1e 0x14ce2c689fc8a07 0x31405e8293014d 0xd5c24189e4814f) (w 0x1d3c18b8c1e8527 0x110e22f84428acb 0x30622b6c00d1371 0x15be2a987b903e6)) (q (w 0x6ca2b9c44f1555 0x1b220d9c00f027a 0x5b457a45a79172 0x238c25788b68b5b) (w 0x140e281869a8b6b 0x187c1698bdf04c1 0x177e1b38b408b7f 0x2a820dac1bd0369))))) (q (q (q (q (w 0x12bc46045f981ea 0x191e2c78ba88c6b 0x191a306c60d1005 0x263414d464791f6) (w 0x1fd437f89be8c93 0x134a33ec1230286 0x1eba269c17109ea 0xabc59846ad8426)) (q (w 0x1b8626a80ae8d9b 0xb0c04480490175 0x1a0c5f6821d009e 0x187c2a98c930622) (w 0x25dc20d46838642 0x29bc09580c51616 0x7e42068c630ad6 0x2ccc1e08417082a))) (q (q (w 0xc8457986830c4a 0x43c0818c2c83f3 0x70c0974417859a 0x230425988f6825f) (w 0x1bee25988c08d07 0x117206cc0d902a9 0x1a0237fc4dd09d6 0x362340c73b0eda)) (q (w 0x252c0a440d980da 0x1c2e03688fe8293 0x18e2390cac710a9 0x18e61a7837f1692) (w 0x260c1a78c330909 0xa342ae873d0d02 0x1d4c38881e10e12 0xac42dc858d0d76)))) (q (q (q (w 0x138439041e180da 0x1efc4c986be8abb 0x271448c4681803e 0x2c4410481dd0f0e) (w 0x1b44e089db0456 0xf661ec84868d7f 0x1baa15ec2c30579 0xb141cc8783060e)) (q (w 0xc1e0b18859054a 0x58c42c855d003d 0x15765e3872a890f 0x24d436e4709944e) (w 0xaac50385c08e23 0x1afc3aa45c186b6 0x115458985e116c6 0x342390c5910562))) (q (q (w 0xe0c52484850d9e 0x248c56e85e10cba 0xd3c1ad85991266 0x28ac431872b0e52) (w 0x217c1ea86dd171e 0x7c42a816310b2 0x18dc580885a81a3 0x24cc4898a49090a)) (q (w 0x7c2558855090e 0x2f7c558856a86b7 0x9400c43d58b9a 0x189c1a482811562) (w 0x16dc3b786150c76 0x216c52483d11306 0xb0c04480c507aa 0x1e0c2bd89e7037e)))))) (q (q (q (q (q (w 0x218c22284570b32 0xd6c3958a2715da 0x1ff4340884f0286 0x1f74289801f10aa) (w 0x12ac24380d10a3a 0x660b1885910ae 0x12ac243870910a9 0x215c0b18859003e)) (q (w 0xb7c00c855310b6 0xd6e1ad872a81a3 0x21540b188590dba 0xca21e8c01f0956) (w 0x28b43098bed060e 0xc1e1bd84870ffa 0xf562bb8867109d 0xd6c5768445060e))) (q (q (w 0xf44289851d0fba 0x166430e816310b2 0xc1e00f84ab10aa 0x1e0c15e83d50c25) (w 0x286c576844508ae 0x144c28e87dd06b6 0x26c41e883491116 0x187c0b188590ffa)) (q (w 0x215424385990c3a 0xd6e30b801f0956 0x144c22280c9171d 0x15e403684a714e6) (w 0x2c6c4198c9900f6 0x213c3ee8c090286 0x2164183835b070a 0x166430e861f02c6)))) (q (q (q (w 0x154c2558855090e 0x271c433401f803e 0x14743ee884f0286 0x7c31383d10a26) (w 0x187430f816310b2 0x215c255885514d6 0x642a980d110c6 0x6642e82df0f3a)) (q (w 0x219200fc0891451 0x9c53e40198032 0x54c093894a80f7 0xfb438388b902aa) (w 0x145c2b984f715ae 0x34621d88468193 0x2f820b1c4e31161 0xf0c24c42df8632))) (q (q (w 0x14c429789ec860f 0xf465f6887286b7 0xd6e045835b1169 0x263c16b81911435) (w 0x27b4130870d0c5e 0x206404f809d0132 0xd6c041808b0112 0x1c340a088b487ab)) (q (w 0xf540db81b902da 0xf441ad8083037e 0xa020dbc8190112 0x12bc46c435b83ba) (w 0x287400c43d1916a 0x11a42e7841e87ab 0x2af408189b8883f 0x45408389b8890f))))) (q (q (q (q (w 0x15e63028c628aef 0x134a302c51d1505 0x4f44dc44d38a4e 0x11c1894527828a) (w 0x1a0c3db40498092 0x138427487c28c6f 0x15ac1db85dc8d03 0xede2ca85531232)) (q (w 0xb944c58b6b0db1 0x192c54586230166 0x177600c85d50c82 0x20d21dbc1ff076d) (w 0xb641a046838e42 0x1b6c3188a8b04b6 0x31f400480070436 0x2e4210dc86f0aa6))) (q (q (w 0xfbc2ea85f104a6 0x1a4a10dc5530436 0xb6658e88d303fa 0x1f0448c83ab1411) (w 0x17bc2c18c170462 0x154c56e88010792 0x12cc3cf886d0b2a 0x1e1a118cb1710de)) (q (w 0x2cc1fd898b093e 0x2a2c1a08479066e 0x154c32a86510baa 0x30dc3c240b3963a) (w 0x8ec32c80bf0692 0xa840bd89f90baa 0x18ac2f88b8d1516 0x14dc1188ccd0166)))) (q (q (q (w 0x1e7c5f1855315ba 0x115458b886d0966 0x165419482d910f6 0x2ce4008a0310de) (w 0x21ec05984d51509 0x20042ca832905b2 0x21b443784b317c6 0x2ab44c040b39406)) (q (w 0xeb2118c4d50c96 0x11ec31185dd05ae 0x19040ee81f50e66 0x2f8c4008afd1232) (w 0x2c7443d845510da 0x2cc32f821b173e 0x154c29b8add0966 0xb5e501886f0b2a))) (q (q (w 0xfec152816f18e5 0x66c01382450492 0x19342b383c11762 0xb665998b1d0baa) (w 0x6fc4a3851d0fbd 0x1f4666805b0182 0x17bc14a82a1048e 0x1f0416c822f041e)) (q (w 0xb5c1d58b331412 0x115458e8b9f0462 0x189c32f887b0436 0x14dc4008be30166) (w 0x16542a98add0bc2 0x21bc259879f10da 0x1a0c43d40b39406 0x1e7c2a9865f1016))))))) (q (q (q (q (q (q (w 0x86e059886f0966 0x2d4a118c72110f5 0x20d4118829583fa 0x1e7c059821b130a) (w 0x1654501886f0966 0x86e257886e8167 0x2ce05982d790e2 0x6e216cc03108c9)) (q (w 0xf54193432980aa 0x21fc2ca8b17130a 0x1e7a193c2d70166 0xeb650e83378cfe) (w 0x18042b581f30032 0xb5c56e80b310fe 0xf5619385950aa6 0x21fa1fdc5950add))) (q (q (w 0xfec00c82d7075a 0x154c1ea86270b5e 0x2cc43683270b2a 0x203c1cd43279406) (w 0x12cc118879e875b 0x8c6193883505ae 0x12ac3cf8a1d10d9 0xf5600c886f0966)) (q (w 0xfee16b80b310fe 0x37c1b1816f1235 0xeac34e8a130f82 0xb3c5288a8b0f9e) (w 0x17ac2f68ad304c2 0x1b413382310fbe 0x12cc255879f10da 0x21fc43b880110d2)))) (q (q (q (w 0x154c16b8add0166 0xfec19388350b2a 0x280c436423190de 0x21fc11884e1059f) (w 0xa52059c2d70166 0x111c63a42318fda 0xa56664837d12a2 0x2b5414a834b1221)) (q (w 0x1bac39a81df0ae6 0x1a6c35086a312ce 0xa5603680f502aa 0xb5e6648be91961) (w 0xa5445884ab1181 0xc9e00c88ef113e 0x1ab21b1c84d0066 0xd8c18f837d8b7e))) (q (q (w 0x2ca423b86fb0f6e 0xdf21b1c5530b2a 0xc7c61f86091886 0xdf62a985951652) (w 0xdec10c8caf161d 0x6416a893b1616 0x28ea1fdc1dd0066 0x2b6c3f18bab0926)) (q (w 0x4f4066813901a6 0xc3c1bd893a81a7 0xfec60e83a301a6 0x9dc01881dd12f2) (w 0x189c2b4856b1726 0x154c56e837d0c02 0xcc00c8a1d0b2a 0x124453282c687f7))))) (q (q (q (q (w 0x34c1e0842d092e 0xc4585840d12f2 0x15ac30a8b9304ee 0xdf42bc80190bd6) (w 0x16542a98add0066 0x10b623e801681a7 0xef40068a510975 0x172c130842d0746)) (q (w 0x2ca429b80d30b9a 0x16542a98add0bd6 0xcc00c8a1d0296 0x9dc0cd87c481a7) (w 0x95c10285b71726 0x12446568b2709a2 0x12ec1bd84970926 0x15ec5878055062a))) (q (q (w 0x17ac29b80d30432 0x154c56e837d06ae 0xcc00c814b0b2a 0x11d445040d387f6) (w 0x984528862f0c46 0x18944d785cd001a 0x17ac59480d315fa 0x16542a98add06fa)) (q (w 0x34e0198019143a 0x2ec3e281bf0fc9 0x25dc0288979133a 0x774206846f0af6) (w 0x15ac30a82771616 0x9843c385cd0ad2 0x34c16a82d305fa 0x2ca429b83fb162e)))) (q (q (q (w 0x2b741be85790bd6 0xcc00c85950aa6 0x2034255881a80a3 0x642ca8a1d00a2) (w 0x2ac428540518066 0x154c2b58b9304ee 0x279c2978b9a81a7 0x6fc06985cd0b96)) (q (w 0x15ec3ca82210ef6 0x1e6c3c987a712f2 0x12043cc85790bd6 0x13844cb80df077e) (w 0xcc07b801906ae 0x154c56e837d00a2 0x3082069c3630b2a 0x1f940fc80310356))) (q (q (w 0x15a42b58b91134a 0x181c4bc87890efa 0x1f1441e82210c02 0x34c19084b3162e) (w 0x13841df899701be 0x1443cc80f70902 0x2b7429b837d0af2 0xd8c1ab85530b2a)) (q (w 0xeb2028c0330032 0x20ec45684550562 0x1c8441e40d3877a 0x1d4c14989d08357) (w 0xac41ab86c7132e 0x2c5a0fcc7a509c2 0x12ec19082778cd6 0xbf602885371712)))))) (q (q (w 0x2e9a1b1c6fb0f6d 0xacc16343a397f6 0xedc12a82530aa6 0x18c458742b38066) (w 0xedc12982b31372 0xe8c17e814b0976 0x154c56e85370066 0x17c2159c0510b2a)) (w 0xb5460a8c2507de 0x12ac2bd85271372 0x16542a98add0566 0x2b380a2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089819494550180372486),(1,116561924366501),(2,1026920227352682521),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1474612),(14,1531270603892400133),(15,72845455256526777952116878),(25,127008962437301),(28,3910993503941611020297),(30,10551960982613777399815),(36,855785096552194183),(40,76171514199764864521920609),(41,9335137996365679403184),(43,5192913424614001442187910292619424),(46,53198639737299335484866695),(49,1261037035473543173),(51,279245718563242001),(55,62870046294220767264604295),(61,8707908163810150654085),(62,574459795310133834047684739206),(64,47193029724323313617874886896212115460),(67,71334740884036637108084869),(70,4612194980716322660377),(73,515044718053547161499015979150),(74,8191075032088661450767),(75,60479649480735),(82,4169401048307872243732),(83,515045321926098099812703469702),(86,55314923963861594607394836),(87,8117414155484079988869),(88,138551150149788),(89,136904701681846),(91,959367336615452819),(100,871594416375427377095166386201),(103,13134550210372281212969),(104,15436669071),(105,39881485033145867689834317410437070908),(106,41376907135326669536664546317855105076),(107,68010157743385838343037070),(108,454910294360268820),(109,1017931177758515355),(110,7748474768760792842387),(112,279256163923689480),(115,53330340913183),(117,122414069709916001290829830),(119,8264843990133075779605),(123,16710795288),(126,25388475337673277540712452),(127,227056533880894),(139,131957436063918),(141,810733705035423879),(144,626464157218677831915835392145),(148,548888),(149,8191345248066774179987),(151,6789117975588439728263),(154,8523224525002509590663),(157,1117010915759415428),(164,25692551678678227757473798),(166,10330559503190271901704),(168,71335183677961896652873934),(176,1153058409375260853),(177,9298113844446847803421),(179,60479448268848),(180,12987985065750416711748),(181,1071983720276615337),(187,968376734893375635),(188,75566055071195379099197599),(189,1121523316177870989),(190,4503234730088753546258102210412686),(191,2676414768329786937942740739799457136627990552),(193,1139547059999326365),(194,71939646596753318401589398),(195,860288146155643045),(196,1085497268072390852),(199,62870636581021727692275848),(203,5030582337589516297595698359279764),(209,382840057213919257),(211,828761849185280148),(213,616563963479774770180395900953),(215,154487558414356),(217,69521425950599287018021011),(218,67103463518287554891948182),(219,8412431456273702166628),(231,107),(232,4169432588352093732872),(233,7932928714643804070023),(235,1966243),(236,959366236432547864),(237,454910295165706265),(239,1387137825308483604),(240,566250630036050501543049970356173238771737),(242,63472908691077043324271087109276024876),(244,10773348923201055662084),(252,4300247207529198208047495556440088),(254,9335137995816192155860),(255,810742502202318980),(256,92368640614409),(257,1026915284316102788),(258,68725986803741),(259,1026919682631049348),(261,2150158270771006118241827769647145),(269,16711950518),(270,1035923583082487942),(272,436899745416683537),(274,4612194984564613259293),(279,76473265944715673285705885),(280,633901773859769369270167076961),(281,1603338648727232548),(282,382843353399721992),(283,4169180355983011160084),(293,1819630178902294581),(294,1026938374059368485),(295,596758434119235748101247860910),(296,1806001728584532012),(299,68726725001276),(300,186931808608341),(302,10920927384338228887577),(303,9445872508950931792053),(304,102266259734690),(306,1441321209106374676),(307,309517049934616048952525709337),(308,990910129816895557),(309,10773348932546904498180),(310,1117010917370028062),(312,105016045478050),(313,77380587498732848208527522),(314,567044850418962585529831628948),(315,76171514195261264894886072),(319,80273342496881),(327,7139717697535322645810782765695020),(328,69823288326490337179934804),(329,15385147554161062486037),(330,32040113270980228550041625),(333,8855482117502896029894),(334,927846537203146886),(337,67102393593621030745907342),(345,76171514154727765649162337),(350,1085469776657268881),(355,1126024165952250003),(357,1080968925808935056),(359,16711598164),(363,1819630178432098345),(364,8892344070006422151333),(367,824258247879999636),(372,100615582834820),(373,8301967182756440096913),(374,208915598770229),(375,89469366052500625726685192),(376,6004046383445254333397158469115912),(385,4706091014078297540169694620868744),(387,68916889244808478203216004),(388,8191322751510859112615),(402,9187325324955051303060),(403,76171513924986454520700953),(404,67102725648525156399825031),(406,3837359668177857445896),(408,14942340134597927993410),(411,16711598104),(412,623988277361513036796581281932),(414,14966907031),(415,3481929),(416,1139534965237276850),(417,9335137992517186986129),(418,124258908332187),(422,3394583752915957235720),(424,1387177408666705956),(428,3837283092686849622024),(429,8707709976289488240677),(432,14610298741271156064322),(433,138555176222744),(434,1085494519158923462),(435,1139514621251829917),(436,9224371956382870790301),(441,175925887311889),(442,9187518980838741319813),(443,8523364137141049639047),(444,175930249445405),(446,75264524678141514033324201),(448,2150158270771006118244577152696351),(453,77380587431177754084917405),(455,544759510679549850211432243333),(456,8781695141208258961583),(457,4132570614954423861292),(459,3579091732649117876255),(462,968354193227153521),(463,32039855016569794759639046),(465,9187519004480456024233),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(470,4169459615996366520368),(471,210014103674911),(473,8264965591174996852832),(474,436900846605934617),(480,116561924366468),(481,125358017388676),(483,179225630400518),(488,15302664292),(489,126457663250566),(490,1121496374854000737),(492,122416283436329225825755142),(493,436899743067701265),(502,15053020595190753755202),(504,923326993851793540),(506,3481897),(507,932334193106534532),(510,986377388634980484),(511,68916889267328125742186644),(513,61147003104702867452716371966354128924),(514,1711436583582441549),(516,549700692145365843257385468049),(517,98967322140813),(521,1842008532686258180),(523,60150848751905175040630933),(525,72846340956972236466946222),(526,596756921153905564072180588677),(527,76473450412173454421926028),(529,500950144747628312070372475746351544180802),(533,1720437186371239983),(535,5132024103121443089841977275252868),(538,7637744768020833730696),(539,77379554481079015601078406),(545,72846562295392469364818062),(552,2515298597341762042045660530229276),(553,4462662491399397460933783316537352),(558,2271892347914856037619194541916176),(568,279805884528780543951089467400),(575,981902380739747986),(579,4868342861151581260513422120894596),(580,163283181535252),(581,1261054628464893974),(583,76169374120719644240347284),(586,1878069770868924493),(589,3837107434709196111889),(594,454910295635566612),(608,14056873898312282120217),(610,31433584114150981452873736),(612,1080963426908545158),(614,563012082607030357),(615,619038331847659695132846284983),(617,9224385467181551575197),(620,15680241424942858838024),(633,1139547060267884750),(635,193520556695583),(638,4888635188480499354405059534512278),(639,1117016417478754461),(641,1265558229099126809),(647,563012082338594876),(651,1585320401255964703),(657,262472306053458110236139733022),(659,1080982120351064196),(665,69124541577017122564941085918351458345),(669,193520556802127),(682,15436906723),(684,8892402627796626940069),(685,34156213156237184156024880),(686,1589839394717311061),(690,596756921707370948774153396372),(694,8855419053362740609158),(697,193520556744781),(699,1080981019094589574),(701,8560329705974398378119),(702,29058646064),(723,262463237744553761984097697801),(725,9482761497890326970464),(726,557140118928181498678174949518),(728,4612154417530397818888),(729,1878047777884643353),(730,1884385),(734,194071185047614),(736,68726255099945),(737,68725651005469),(738,13429788193594314162220),(739,307042076661112988414421516332),(749,1080994217999302828),(751,76473782525628771802038429),(756,279245718563225617),(760,131957436039342),(761,131407076245678),(763,34156213174255431157792848),(764,1531279404347858969),(766,76473450434678256271859860),(770,436899747094323220),(774,279807093713003214743483523097),(786,616566985794377865346520776836),(792,131957435981998),(794,138555177050236),(795,16912449560),(796,68726724976688),(799,9445746397711977652305),(801,176475173322772),(802,3579082725447514095624),(803,3726481020060610756616),(804,72544109506583724813828230),(807,1335449),(813,193520556818449),(823,193520556802079),(824,1121500773102297223),(825,1769950938648330244),(826,1787965337157812228),(827,68725651185684),(828,176477790969924),(829,1823994134176776196),(830,623986766314824387561670254612),(831,16711598233),(832,954848891298914397),(834,136903493222440),(835,3449113),(836,3547445),(837,3318029),(838,633901773564576422044139577501),(839,3481873),(840,508960090515537961),(841,9445872513900143747292),(842,1134993975838253151),(843,2435105338364073656324),(848,3514649),(849,3547417),(850,563003285909766175),(851,4169459613798484131888),(852,3394471154679204233236),(853,3547421),(854,596757225156504617730461548713),(855,3547423),(856,3252517),(859,3910970977696532979718),(860,224853215207430),(862,4612172440176049815572),(863,1042420777233988345677494951961),(865,3547433),(866,1769972931565568044),(867,13577312605487772336169),(868,1783483730447679532),(869,4612122919273994256444),(870,3837202013051022352392),(871,1842030525603495980),(873,3579082728199984422941),(874,9445818464106941358256),(878,1585335794821480533),(879,1121496924676399141),(880,6936682920978659975261),(886,3547457),(887,963869836328476806),(889,454910295165706260),(890,3318087),(893,138555176460412),(894,2629913),(895,20771459326487225480858085001590751248),(897,3318109),(898,14942340130748496445506),(899,14610298737421724516418),(901,3579091739244912386068),(903,12987985065750416695304),(904,4612140935322375258197),(905,10920981424784978264089),(907,4612194980716322717732),(909,963869286774013973),(910,9335047910074916995096),(912,75264155698159163523014681),(914,8523364128893101547655),(920,7822122132367738052740),(921,100065357119620),(923,1121500773102297238),(924,3449189),(925,3481957),(930,1117018059497611305),(932,75264044833085625088704680),(934,75264044810566526567694486),(935,1085494517078286505),(939,3481969),(943,1008886589873487968),(944,4612194980714779156528),(945,8523251547150365327510),(946,75262384463962462849835032),(947,1153060606586691772),(948,1121528813870391480),(953,12819210398),(954,1878056573507805204),(959,107599010140684363212816420),(963,1121523316177813670),(966,9335097462319832473764),(967,89469365773264254690205732),(971,815235655193903188),(972,1335320),(976,824258248953725061),(977,107598382910851808959569961),(984,270242368672964628),(989,8560320698774942154901),(998,107598567396306944564469796),(1003,193520556802065),(1008,76171182117838041390915780),(1015,963857191877664901),(1019,130579631866318395575762992),(1021,180326685499433),(1025,12101519022650443505689),(1026,1387164214594281513),(1027,68915560935102388437680265),(1028,1878056573977665577),(1033,123314344747336099095494722),(1037,127558852722851),(1039,83572547723273),(1040,5192923328738667914020240177209492),(1041,2150158270771006118226982751887364),(1042,136354073264332),(1043,1387164214124249093),(1045,1153058409375260841),(1047,77380587593332631719485585),(1064,72846304058987637320040653),(1065,563012082606710825),(1072,3579082725447514112020),(1075,8191322758108935544991),(1077,77380587633869427217891501),(1089,70126220762169645747806343),(1091,68010120971497080356036754),(1095,454896551270416425),(1097,75264524642103917297320087),(1098,7047444454062500708488),(1100,846777897163571333),(1102,136349240836228),(1108,76473708756679523212951740),(1109,981901280825409620),(1116,1787965337627672585),(1117,262463237744567271133242507268),(1124,18610530701354691351287750754771795977),(1129,76473819441644812828483746),(1130,13577312602188096856112),(1135,12101532530699741241369),(1140,13577312604388730732585),(1142,1441214007326769193),(1144,6936804533563708219540),(1148,76473782579684614330622005),(1150,4612100382580132724756),(1152,828761848849604741),(1153,855785096552554646),(1154,6936804533563372576901),(1155,6383316631413488566420),(1156,53329870970909),(1157,176481749901320),(1158,3416421),(1159,10920981453922841731110),(1161,3416445),(1162,72845344585069535083765900),(1163,9335178533711067709628),(1164,1121523316177797284),(1166,1071984270166614182),(1167,544759509646406076895413289100),(1168,1135012122142802076),(1169,3383679),(1170,169328347684889),(1171,981885336094474395),(1172,623994323909329235074650570885),(1173,102767402575407293557022740),(1174,1121499673590669445),(1175,495449291633590334),(1176,1153060607526084765),(1177,3416405),(1179,8560329705973257527465),(1180,3514721),(1182,436900846270644272),(1183,1117010917370028164),(1184,229251731456020),(1185,3449173),(1186,9335178538108174434461),(1187,3579091732646768836616),(1188,8560118009301034123397),(1189,15089819494548301324294),(1191,9445872508951536042172),(1192,262470492037476332793191841836),(1193,16711360596),(1194,846777897163399315),(1195,8781695141206178586759),(1196,1153060609605738557),(1197,8560329682882506645654),(1198,633901773084911518939671339176),(1200,279249566853939220),(1201,70126220933327874010955926),(1202,169880721203220),(1203,3416373),(1204,563005484933226556),(1205,2793781),(1206,382843355278901268),(1207,3837377677627759034388),(1208,508962289740324893),(1209,8781695141206178586793),(1210,626453277218428258123119820824),(1212,68725986730015),(1214,229252201357332),(1215,131956697014313),(1216,3579082728199984545812),(1217,3514709),(1218,1153058409375244457),(1219,1126026365982359730),(1220,67103315980377507874783382),(1221,9335052421375286984858),(1222,117661570228358),(1223,9224371956933029240979),(1224,1085494519158989007),(1225,810733705034899477),(1226,562996686692261913),(1228,6789226077373397647508),(1231,169335864131637),(1232,12544240884268098887705),(1233,176475643224084),(1234,62870636653085369849487502),(1235,209463139803204),(1236,193520556703775),(1237,1711436585461653557),(1238,10920927384338228887560),(1239,9187564042126802657476),(1240,68725651259452),(1241,279808000481105357465559973932),(1243,131404995559591),(1244,131951194325124),(1245,153934245339143),(1246,5192923322692636696759908521181334),(1247,21475229727),(1248,3449161),(1249,153941761663001),(1252,1139531116677685405),(1253,1153060608667254963),(1254,1878069770600489028),(1256,229254349103172),(1257,76171182117838041390874820),(1258,12102532343011962634308),(1260,1139514621721690274),(1261,3449129),(1262,1139547611097129129),(1263,1603336997244936233),(1264,824258249356419222),(1265,42041723999407240355317562715971682449),(1267,549710363957796167558068674705),(1268,563003285909930044),(1269,851279847053607069),(1271,828762948898160788),(1272,208915598639157),(1273,8523251546600273862791),(1274,105007387418644),(1275,1878056573507633157),(1276,9335097462319832735908),(1277,1071983720074371111),(1279,1040435979809628329),(1280,968375087236694163),(1281,16711852214),(1282,89464348029142593159110694),(1284,3579051200253008257049),(1285,8523251547150365376687),(1286,1265562078530797588),(1287,1126024165750956215),(1288,8560320698775009263749),(1289,3394583752915957219336),(1290,9334881264245931221125),(1292,1589824000480419869),(1294,563003285439946777),(1295,169333179719700),(1296,563000536660877337),(1297,34088887427092),(1298,1531274456545533977),(1299,193521630584924),(1301,563003286044246076),(1303,235860210229340),(1304,68726724927536),(1306,9335174030110769184956),(1307,34156213156237184021954608),(1308,8560320698771720708229),(1310,1022420481855627428),(1311,3514697),(1312,77379554490089513927573649),(1313,84631596599101415626055688),(1314,8523224525002509566087),(1315,238045945298952),(1316,186923755470933),(1318,8449437548707872874653),(1321,66498484090639526938181777),(1322,72845455265533977341075596),(1324,228701170245652),(1326,828762948898250902),(1327,626473526762809314453939830934),(1328,153934379556884),(1329,12101519014403300991001),(1331,4503148070659668846165739286274198),(1332,1121496924677243028),(1334,1139543212379906212),(1335,67102172214685994126139542),(1336,846777897297813668),(1338,72846082459336082153635976),(1339,8523224525002509770911),(1340,1080961229026295973),(1341,9187518980837935972488),(1343,54407860551667615931891737),(1344,229254349103124),(1345,436900847076155412),(1346,508960090381525012),(1347,12101573076292473503812),(1349,119860593524918),(1350,70126220757662197494333593),(1351,40047699364997350205752611991805223045),(1353,954848893111279751),(1354,12101573074642400837702),(1355,4503234731298638596562915014361230),(1356,12839492374438441771036),(1357,1481731011212910617),(1358,66196547657539709675143308),(1359,153940822007828),(1360,186923755413524),(1361,3579051200253008257044),(1362,2213847999418284015624),(1367,138550680191037),(1368,756695457309204614),(1369,138553901416509),(1370,1130533264211607716),(1372,125355601207437),(1373,77380587593332631518183569),(1374,68915560935102388437680260),(1375,1139540462862303411),(1376,175929444237353),(1377,1139511872942481555),(1378,222108462866476),(1380,968373436358566035),(1381,1117015317564457119),(1382,53331683049503),(1383,9335178527112722612397),(1384,1531277205727518788),(1387,1261054626988498963),(1388,1153058409979633848),(1389,117658348167263),(1390,9187550532977523703905),(1392,5571385128606559838216),(1393,77380144799411770892746909),(1395,14647097636781151133702),(1396,846777347407683732),(1397,153934379556886),(1399,1139547611097505976),(1400,8449599695888791535749),(1401,55616491367525793297211525),(1403,594281345077884325831166582950),(1404,229254953140309),(1405,495449290693918751),(1406,1121526065091354820),(1407,990910129817288852),(1409,131957436039359),(1410,6678478045741919027240),(1411,21475860539),(1412,32040113316021723254480940),(1413,108312969494662),(1414,194065480204296),(1418,31433842382078812268691464),(1419,1153058409308528824),(1420,8449437547608159789189),(1421,7932955736241568268447),(1423,8892371093253319286929),(1425,1531279404817883156),(1426,1819512527466668073),(1427,1126026915805282482),(1428,8892375605650314944687),(1429,995412629462950021),(1430,3394583752915957235732),(1431,3579051193653321211926),(1432,3837202016899514548232),(1433,14228693133),(1434,12544222866020157857817),(1436,562996686826733597),(1437,68725181497373),(1438,169330495365149),(1439,2150175605558518093897895155974188),(1441,238048294379540),(1442,77380144848956864352092305),(1443,175926021529617),(1445,1477242807164608579),(1446,8523395679382683246727),(1447,9335137996365948010660),(1449,77380587629366377950445736),(1450,103915929854108),(1451,153933305790481),(1452,8191322758109539254407),(1453,9335178518314481852525),(1454,92368641335345),(1458,1711436585126035509),(1459,193520556818509),(1460,72845344589573134576918664),(1463,828762948898177174),(1464,126457864577158),(1466,229254953082900),(1467,9335137994716412084412),(1468,1139547611097530552),(1469,1333122667058069521),(1470,8523224525002509721750),(1471,1139547611097522360),(1472,126458468614348),(1473,21475328031),(1474,1744920),(1475,1031427681043259561),(1476,16711852056),(1477,136903425425432),(1478,131957436039345),(1480,71335183677961894102401192),(1482,1116979029519540358),(1483,1040457421293019305),(1484,2515281262251981731506388558430236),(1487,8560329705974398263431),(1488,1031424932129742981),(1489,69823399011459478643351711),(1490,262463237929012188375112933380),(1493,68725987065885),(1494,472950223541155074972583215240),(1495,7932928714643804045465),(1496,116561924366485),(1497,1121520016099434630),(1499,1842030525804879918),(1500,3837202016899514548249),(1501,1711436585126027349),(1502,67103315980377507874783391),(1503,130870057134768111030018056),(1504,116561924366473),(1505,1603336998385786921),(1506,1878056575655387177),(1508,193528878342224),(1509,194069506990109),(1510,6936696433976968110220),(1511,89471357805394803795492870),(1512,1044961022799651021),(1514,6003850754157854623380473691291652),(1515,59847953106111429574983815),(1516,119688268305299409180672066),(1517,9335079443514820132892),(1518,1477237858758156356),(1520,828762948898046100),(1521,819754098429173781),(1522,6641539518845151330325),(1523,59243416400319521383055493),(1524,1819512527668027438),(1525,8264952076524132671509),(1526,860288145685758111),(1527,6678405983748827086872),(1528,1040432130579177619),(1529,1040432131384615062),(1531,76473450434700800018735264),(1532,1657386792527921199),(1534,34155991511547983381561352),(1535,14647012049144898576388),(1536,8855482117502895767718),(1537,1116978479696093205),(1538,64080337249461892902092932),(1539,68725181227028),(1540,1153058409308151977),(1544,1117016417277452433),(1545,1117016417612955807),(1546,70126220964835477874401430),(1547,77380587539282836839481501),(1553,13577312604388730724400),(1555,4169432573504190054417),(1556,235852022906965),(1557,75264155630643656852258966),(1558,60150848751903525773131908),(1559,187472437223453),(1560,228702579818544),(1561,2535563671855448907461402672087084),(1563,508939744919584785),(1564,8523220018653901873302),(1565,1265558228562255897),(1566,229253879078941),(1570,508960090515300369),(1572,3726679203736405581904),(1573,12101532540045590077457),(1574,136905372803172),(1575,1121523316176773159),(1576,2292187139941215097370564656316460),(1577,136355549839465),(1578,9150648037628500541540),(1579,8560329707621518287023),(1582,77380587593326032367927453),(1583,423381799843266607),(1584,5192893616968946859784893688610984),(1586,1139540462795194525),(1587,8744698052668835012676),(1588,626473528865958842727098843298),(1589,549700692145365843807275499662),(1590,8523224525002106986646),(1592,9445872513899338244253),(1594,3579091732647842619412),(1595,3136216737647002025992),(1596,13577871053491303743529),(1598,5132024103121443089840328007811204),(1599,14906410425567597281333),(1600,77380587539285585618550941),(1601,633901773084934034738583503005),(1602,131956831232041),(1603,153933305774097),(1604,1130507972356915350),(1605,14905478176595635576885),(1606,5132043909859618804046894355202205),(1607,1842034377115516977),(1608,116562259910788),(1610,1153060608063275196),(1611,42540427899124553931712959405897261206),(1614,4169401061502011777044),(1617,633901773564526861556913553436),(1618,32988905857044),(1619,76473450434700800018342033),(1620,574474000446768720772995268740),(1621,125358352932996),(1622,1031444175731146949),(1625,9261337508720391168169),(1626,62870046294216368882516103),(1627,76473450461726243993059496),(1628,136349105725449),(1629,100066027610165),(1630,238710573406298120),(1631,100065222598737),(1632,8707908163813708112085),(1634,3726481016211514793992),(1635,193520556679197),(1636,21475221545),(1638,72544109497576526230200526),(1639,519970067997310567762033021876733831659564),(1640,454892702644117533),(1641,68726724927519),(1642,130870057134768111030050824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2684278 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbf647a8a1d1159 0x28c41dbc7211099 0x2fc0bf82fd16ba 0xa6c5c682a1078a) (w 0x2b7425984ab0be2 0x14dc1f78ccd02f6 0x16dc02885530b2a 0x24640fa802515fa)) (q (w 0xcc00c82b30776 0x16542a983ef0c92 0x5ee159800700a2 0x154c56e84410be1) (w 0x10cc236417f8b2a 0xef40bf80be877b 0x14dc2ca855315ba 0xbf617e87b282ff))) (q (q (w 0x7e61b181f90f35 0xedc1ab8a1d01a5 0x2b742f082fd03f2 0x29ec2b585b71252) (w 0x5ec4e98b0b004e 0x2402885950aa6 0xcc00c82b3000e 0x13844d38b6481a7)) (q (w 0x16dc06986fb12a6 0x274c1d58b0b0ad6 0x154c019801902f6 0x1c00480510b2a) (w 0x2bdc1d140518566 0x154c18f8213172e 0x26dc57b40d38b2a 0x1d5c22a85fa82f7)))) (q (q (q (w 0x1d8c1bd83990dd2 0x2c9c0bf849d16ba 0x16dc32082c903f3 0x9c015856b0f1a) (w 0x2c5c56e85e11616 0x2429b84bb0af6 0x144069803318fa 0x7e2159c5530b2a)) (q (w 0x1904205802514f2 0x2bf448c85b70bae 0x10f463e83090566 0x160c14d821707de) (w 0x14dc58b84bb02f6 0x16542a98add0bc2 0x5ee01980d300a2 0xeb41a48bc90ca9))) (q (q (w 0x7e62fd875b1272 0x5fe0bf8b5d08aa 0x16dc205802514f2 0x2b742f08afd1232) (w 0x144069803318fa 0x5fa159c5530b2a 0x15ac3c685b70592 0xacc58580270056)) (q (w 0x31f4313861908f6 0xc141f7843d094e 0x17842c1829b042e 0xcc069805115ba) (w 0x16542a9857b02f6 0x272426589bc8057 0xe1457d417f8376 0x11540fc82b10fb6))))) (q (q (q (q (w 0x18ac313849f02fe 0x31f4006834105fe 0xa845c885b70baa 0x26dc3188b0304a6) (w 0x2b742f0802b0792 0x34c02885950aa6 0x1e9a015c17b0066 0x34c015883d0e42)) (q (w 0x34c14a88488057 0x22b40198019112e 0x2cc0e7802b0f66 0x17c40fd842e8057) (w 0x4c4636895b0f1a 0x22f415880970fca 0xc8425980d3107a 0x2b742f080330056))) (q (q (w 0x2cc02885950aa6 0x22f406981aa8057 0xac25b84ab0f4e 0x2774118402b8166) (w 0x2cc028802b0cbe 0x277465b8a348057 0x1c32440518066 0x274c13c81ff07de)) (q (w 0x16542a98afd1232 0x164435f876a82f7 0x1ea446782b105da 0x12cc257883f1196) (w 0xcc57e85b70032 0x2fc613878a82ff 0x228c66680f50b22 0x12bc41f88cb0f52)))) (q (q (q (w 0x98462b83910542 0x343158479141e 0x12cc0eb85530baa 0x94255840b0032) (w 0xcc57e827903fe 0xf241e285951232 0x164424d417f82fe 0x1ea4451878b01ea)) (q (w 0x2fc257883f1196 0x29e414d81170882 0x5fc2c1857f042e 0x9e40ff84ab004a) (w 0x2bf448c81dd0816 0x12cc01980190aa6 0xeec00641178b2a 0x824244871282ff))) (q (q (w 0x2a6c1f183c50b06 0xac407a806d0b22 0x20fc46587a91146 0x16542a984af0956) (w 0x6425981170756 0x45e059802b0066 0x20f445082250f89 0x198445941ab917a)) (q (w 0x89631a88ce83f3 0x1be41778c4f07c5 0x164403685b30d76 0x5ea118c8bd107a) (w 0x12d445082310756 0x643d388b306ae 0x89405981170066 0x12e413b417b8056)))))) (q (q (q (q (q (w 0x5ee059817b0642 0x221a13bc4b91165 0x66c0ce862b0c5a 0xf0428089450012) (w 0xd543b387c51762 0xeac59982310692 0x77458a419b9142 0x1b42c8819b1232)) (q (w 0xac425a88a101ea 0x22f441e87a71166 0x45c0bd827703f2 0x2cc01580330032) (w 0x2d4c6608050822f 0x16542a9865f0b92 0x5ee25588b280a3 0x12cc459419b896a))) (q (q (w 0x1a241738beb03f3 0x228c1ab82ed0ee2 0x2f9435e42318032 0x641ab8cd30fc6) (w 0x3421d836484ef 0x133a13cc4f50546 0x2c428882a18c5e 0x154c2a4854304f2)) (q (w 0x264c35e42798066 0xce2151c01906ae 0x1b465e42b38382 0xa8c3e187a51076) (w 0x9dc5f682790566 0x98411884b9095e 0x7540ee840b005a 0x18944d785b70b9a)))) (q (q (q (w 0xcc00c8afd1232 0x8942a985951652 0x31820eac19b00a2 0x15a118c56b05b2) (w 0x12bc2a3854d0c06 0xc0415042778cca 0x2c421e8583001a 0xce42a88057086e)) (q (w 0x1c01985950aa6 0x1a6c1008154801b 0x22843d380f512fa 0x641a480b10392) (w 0x184c1528a3080af 0x1654317817f0bd6 0x1e1a058c0330032 0x11fc18083f91766))) (q (q (w 0x15c0588b27068e 0x1da425c8051001a 0xb4c5d885b71666 0x172c1e080070012) (w 0x173413080db04ee 0x2ca401986650462 0x154c25785951036 0x18bc2638b26801b)) (q (w 0x283c19d819280af 0x152402b847f0a22 0xb4c00480db001a 0x172c1308bb10782) (w 0x2ccc40d82310b9a 0x2ca401984af0cca 0x3602885530b2a 0x8940ea819b1166))))) (q (q (q (q (w 0x25f452c405780a2 0x15c25987a917d6 0x3441f88a306ae 0xcc00c819b03aa) (w 0x2cc08b8051044a 0xdf4069400d8056 0x36059800d02d6 0x187c49b84a30745)) (q (w 0x84c18f830d0626 0xec4596402b8b3a 0x2f6c3d488a317d6 0x3d44b0405189aa) (w 0x14742ad40578246 0x1eac3d987950b16 0x15c04b87e28163 0x14340c080510162))) (q (q (w 0x1dcc33585db0cae 0x252400c82a504e2 0x12bc5de852706ea 0x84c0eb84b30956) (w 0xfbc2f0837b1056 0x185c581843d07f2 0x24dc30f8b7d0246 0x34015829f0c62)) (q (w 0x1a9a028c31f0b3a 0x22cc45a88bd0b16 0x162c4b74057854a 0x77445a83b1117a) (w 0xa4447882f301be 0x75c1388057096a 0x18c449b861f00a2 0xac1bd85e1053e)))) (q (q (q (w 0x2c62ce800d063e 0xac1bd87611179 0x20ac3308635054a 0x2c445a80190b3a) (w 0xac2f0837b00ae 0x23c2028c051001a 0x1dcc1308207066a 0x11c6548139019a)) (q (w 0x1444a48241048e 0x187c5be821303ae 0xac14f8631126e 0x14618f859d001a) (w 0x91c01480bd0595 0x4c40ac815b185a 0x84c0eb8a8d17e2 0x1e9c38d896080af))) (q (q (w 0xa94015837b0163 0x29ec05c80b5179a 0x1dcc0668ae9040e 0x48c3f781470596) (w 0x2ce01581d704e2 0x840d381930161 0xc0c5f68c2d0046 0x2cc09c81ad0352)) (q (w 0xdec0eb82a504e2 0x10c421d80570246 0xac02a84a3131a 0x2282010c59d063e) (w 0xc1c45a88bd0e2e 0x2b0c0c8866b0c6a 0xd2418f80930182 0x72c561866a8127))))))) (q (q (q (q (q (q (w 0x81c17a80930a9e 0x77409c80cd0ee6 0x2524120807d074a 0xc7c0eb80570042) (w 0x1874015882b0426 0x263421d843107de 0x8602a859d0946 0x8202ac58b03a1)) (q (w 0x25cc2c08185123a 0x3418f821300a2 0x287416740218b3a 0xf5202bc01900a3) (w 0x21c42ce866b130a 0xe7203ec02110fe 0xc8c561836d120a 0x2c6198824a8127))) (q (q (w 0x137c0588b750dc9 0x2ce1d884551302 0x2cc29f8b750e55 0x645f180b388aa) (w 0x34439887710d2 0x195c2db8422816b 0x243426a8a3f0ea6 0x37c11989810e7a)) (q (w 0x187c51e82f503ba 0xdb40498b9f0c2e 0x28243e080b50646 0x21bc255886d0762) (w 0x162c22a867f0f3e 0x21a42ce887100fa 0x21ec006887310ee 0x86010821b0042)))) (q (q (q (w 0x1c0203ec4e10999 0x24e0358c4b177e 0x2d600284af10e1 0x21ba05cc58d0c19) (w 0x21cc0ed8019016a 0xcdc0108835001a 0x291413f40b5859e 0xb34087810305d2)) (q (w 0x37c0ee8a6881a7 0xec44868b750efe 0x45e25787a681b7 0x1a1441d41478972) (w 0x22d20acc853011a 0x340ac815b895e 0x20f20acc1470042 0x72444a416b895e))) (q (q (w 0x23b437389db0f1e 0xd244f58a0b06f6 0xbd440381dd1572 0x25fc0eb82cd14d2) (w 0xac44b041858636 0x1324338837b01be 0x6142648a450246 0x6418d82cd02d6)) (q (w 0x8405a800d02b2 0x1d220acc1470296 0x291409f87731242 0x616166831b0ce2) (w 0x1f243e183b10efd 0xfd448686e906f2 0xc3410482270d76 0x18cc534848f03ba))))) (q (q (q (q (w 0x64615882cd0636 0x1f220c9c5b90355 0x12bc0c988a5132a 0x840a38159096a) (w 0x2d44968349001a 0xdec1048b308327 0x47406687370622 0x12d40c8806d0326)) (q (w 0x52c006897f0562 0xc6c1668159028e 0x1b7c31e4191816a 0x260c39d876f0ac6) (w 0xec427689a10e2a 0x16e42c584b51076 0x340c888410f7a 0x5640a38021016a))) (q (q (w 0xd7c0768b428323 0x64c3b889aa8327 0xde20c9c8410f7a 0x3b41af82b11346) (w 0x214c3e4419b8032 0x340c980190336 0x640ac81470042 0xac432341478322)) (q (w 0x12bc450415980da 0x56c00c815901ea 0x84006811702d6 0x320c3e241178972) (w 0x3408b831b095e 0x18d433080b50042 0x1a845214117828e 0x1d3440f82f10d82)))) (q (q (q (w 0x47455880cd018a 0x9bc2a485471526 0x257417a87491572 0xb340c08a71125a) (w 0x20f433081610b12 0x12e418d84af0f4e 0x1fbc3988abc82b3 0x5644ec8a5d14ee)) (q (w 0x12e418d82cd095e 0x76c45041598302 0x56e41e88b50f4e 0x45c0ac8019095e) (w 0x12e401081d7001a 0x12d40a38635016a 0x26e409f8a44822f 0x29dc4f5892d12aa))) (q (q (w 0x51e166831b03ae 0x45e08b84af1179 0x43c5f081371179 0xc6c1668135090e) (w 0x1446541598f66 0x1b620acc1591092 0x13841ab88051852 0x6462708a4882d7)) (q (w 0x64e0ed84b30f65 0x235c0c984ab1159 0x45c0ac80191092 0x22f40068021016a) (w 0x230442988b482b3 0xd2430c8b5a8327 0x141c56084990bfe 0x1c6c37483ab0eba)))))) (q (q (q (q (q (w 0x13642388bbf01be 0x22d422a806d17fa 0xac40c9824d02b6 0x564010815b8032) (w 0x25fc05a831b0642 0x2d419087a7001a 0x8b20c9c021107a 0x2b041cc890f0072)) (q (w 0x16340f186e50d76 0x12ac5c540398562 0x66a0d3c0e90337 0x334407e41a981f6) (w 0x6ae158888e81fb 0x2b142f2836102cd 0x1f320d6c1290b76 0xd4c5f481ad0762))) (q (q (w 0x19ec33a80fd0356 0x69c15881e30252 0xec45c540fd8352 0xe448685610956) (w 0x640f18193039e 0x343d5858d0636 0x2d4190879b02b2 0x14c425341a78042)) (q (w 0x30e4090871d0792 0xe20d4c61f0c3a 0xc6c00c81ab8eea 0x6b60ac81cf016a) (w 0x6b4452888d0529 0x2d418d8019001a 0x20ea0d6c1a7039e 0x2ce41b88410166)))) (q (q (q (w 0x564010800d035a 0x73c05a831b0032 0x2efc26c87f6835b 0x1634158845500da) (w 0x20ec07a88a50397 0x8400681ad01ea 0x56405a831b0032 0x64e0c984ab034e)) (q (w 0xeba0d3c4ab1075 0x19cc37883c70bc6 0x248c4e08ad7152a 0x1cb4032805f0d46) (w 0x26a419687350e52 0xec422a858b0a3a 0x3d405941ad906e 0x28243de81470032))) (q (q (w 0x20ec1d881ad0fb6 0x2ce42084550956 0x3405984b30f35 0x73c0ac80b50042) (w 0x18448680fc8167 0xcb401c86f301fb 0x843a6851d0032 0xec44bf819f039e)) (q (w 0x115400687ab01ee 0x12cc0598159016a 0x74603e87aa835b 0x3f4238419b8336) (w 0x73c15880390de6 0x2e245c583b10b1a 0x4dc3d581e302b2 0x2cc00680b5035a))))) (q (q (q (q (w 0x138c28e8c4881fb 0x2e2c07e801912ea 0x66c3db84551712 0x6b409b81450f56) (w 0x64c0ac80b5001a 0x2e2c1d88aa281fb 0x29143c980df03b2 0x50c0a3845517c2)) (q (w 0x51e16687ab0f2a 0x66e09b80d317c1 0x2be42994147828e 0x207c09081a909aa) (w 0x1bcc23880df1326 0x640f1858d0562 0x7443db83b10286 0x50c636825301ee))) (q (q (w 0x51c25987ab0f2a 0x2d40eb800d01fa 0x3f6059819302b2 0x6434f81cb02a9) (w 0x51e036800509b2 0x6aa0d4c0050031 0x73c002801901ea 0x6b60ed81a88357)) (q (w 0x3407e81ab02b1 0xa5400c41ab8166 0x340d5888d000a 0x6ae07e80b3039e) (w 0x12ac0d581471149 0x3f40598159001a 0x3f625588a48167 0x564010814b02b5)))) (q (q (q (w 0x344bf82db0166 0x1b820adc0f7028f 0xe44478af90692 0x1f140e3816505d2) (w 0x1bcc3c480df01f2 0xac4238805b00d6 0x78c1d887a7039e 0x51c4bf815b116a)) (q (w 0x2d40ac81930166 0x2cc41e4039801a 0xe5a01cc0210072 0x4c422a87e515b6) (w 0x34c17a8be10692 0xb3400282b10f4e 0x2cc01c8019107a 0x2d4010800d0326))) (q (q (w 0x4d4243403982b2 0x3bc4b040b3859a 0x48c09b837b0f52 0x276452e8a0b0562) (w 0xb340eb892d142a 0x1ea2069c4ab1146 0x2af405980df015a 0xb3441f80d30a4e)) (q (w 0x11240f040ad9166 0xec42c680b901b6 0x66c3d440b38b72 0x228c05682250166) (w 0x222446188b30956 0x1ea2056c83f118e 0x22cc059c1db0966 0x2b400c883f1186)))))))) (q (q (q (q (q (q (q (w 0x2b40bd88a2815b 0xe40068159016a 0x228a056c021022e 0x22cc25580d383b6) (w 0xc8418d87a90032 0xe4461883f015a 0x3401080b5022e 0x2cc25588a28043)) (q (w 0xe6459800d1186 0x1c940a1841d1951 0x2e0c64387e70f16 0x2fac2d986e50d36) (w 0x12cc16d88150f52 0x16642558a011146 0x89418f83570426 0x21c401088b313ba))) (q (q (w 0x30b201cc039107e 0x9c44b98ae9019a 0x2fcc4ff82cd0c12 0xea409e88b2815b) (w 0x1ab40568247008e 0x2054109837517e6 0x16640b0831b059a 0x181c0c7878a8167)) (q (w 0x11c02685850bd2 0x1ea41c28219030a 0x55c3f3875f185a 0x2af41d980df019a) (w 0x2dfc1668815001a 0x20fc2cc81610636 0x21c401c80190166 0x13b447e404d8042)))) (q (q (q (w 0x4643d487c71146 0x2d606f810f0226 0x48c2c7806d0989 0x36c0fc87a881b7) (w 0x2dfc247830d0412 0xb3418d80b3107e 0x22ca06dca6903ba 0x36c4f582171126)) (q (w 0x1344968349016a 0x3446188150246 0x17d42cc81610b56 0xe400c831b16fe) (w 0x228a026c02110e2 0x4641a487c71672 0x228a077c92d0226 0x41408487c71676))) (q (q (w 0x29141bd80ef0ebe 0xb3418d890317c2 0x1d7c616895681df 0xb3440a8abd019a) (w 0x282c4f580da819b 0x24b41a48271016a 0x48c0268609019a 0x2dfc2d580b301de)) (q (w 0x6418d82cd02c2 0x205443888c30072 0x842cc85f5001a 0x22d40ed87a68073) (w 0x2ce10d8038809b 0x58400c804d1079 0x12bc450831f0642 0x842cc8665096a))))) (q (q (q (q (w 0x76c3ed404d801a 0x2cc0268768816b 0x277a01cc0390042 0x1e7a026c76b0e72) (w 0x21cc43784b3035a 0x12cc002879e8167 0x18ec1ab801910de 0x138424289830ede)) (q (w 0x21cc43683b10072 0x21b2066ca03001a 0x250c43784ab0322 0x32fc4c040db8ed6) (w 0xbd430480df1106 0x2e7c1e7861f0b0a 0x24144aa8733042a 0xec431d8349155e))) (q (q (w 0x18cc255886d09c2 0x36c0288019130a 0x21cc0668835066e 0x842cc8039001a) (w 0xc8c02b405190de 0x33441a833700a2 0x256454140518072 0x2b1202bc51d01ce)) (q (w 0x1c14344839504ca 0x14ec2b987190dca 0x2f2c59a84e3187a 0x1f7c4e487c11976) (w 0x12fc43b886900ae 0x21cc1d8879f0c56 0x20d41918be30032 0x3401c865f0166)))) (q (q (q (w 0x21b4259859916f2 0x14443f886f0956 0x13541ed40cd8042 0xb1446987850ca2) (w 0x251a06dc8010582 0x18543c2844500d2 0x3be2e780db1576 0x14c465980570fbd)) (q (w 0x127c0778a8b0bd6 0x135465140578a26 0x129c0918b2d165e 0xf2456e874f0c3a) (w 0x15c1d888010bd6 0xc8c00c8be3019a 0x3443980b3106a 0x12ac43684b30f3e))) (q (q (w 0x21fc32f8b7910de 0x842cc803900a2 0x17b45048ca280af 0x185436a8445081e) (w 0x15c54585cf01b6 0x20d41918be3019a 0x21b43cf83b10166 0x2de443784ab0966)) (q (w 0x21cc028887f0cbe 0x842cc800d1002 0x15e60480518072 0x1a2441e88051169) (w 0xd5c270863b0ee2 0xa3c38783308167 0x1b42d882d71992 0xd8c0ed88b0819b)))))) (q (q (q (q (q (w 0x317206dc8db109a 0x242454187bd09aa 0x3be3fc80f50a3a 0x13542718c5d0f79) (w 0x279c3de41178ff2 0x20bc29e8513167a 0x1e0422286890e56 0xf6c4c087191266)) (q (w 0x3bc05a81171646 0x76c3fc83b101ea 0xd2426a8c9481df 0x2d428e80e71506) (w 0x187c2c284a31872 0x3bc59485ed042e 0xa5442040b581ea 0x2d60e780b5111a))) (q (q (w 0x278c1a480e70f29 0x312c3bd82590caa 0x264c39e8a3f1306 0x185c37989df01be) (w 0x3be1d8858f0032 0x1bcc4c9871d18b9 0x3bc56e8b290bd6 0x2d43cc879b0f56)) (q (w 0x2b6419080570072 0x166402881610032 0x22aa05ac00d0042 0x1f8a077c4fb0a12) (w 0xd2425180e71872 0x17b430f8c950b0a 0x20343468c5d1652 0x129c51786c0822f)))) (q (q (q (w 0x18741048305135a 0x17ac1e48add0b0a 0x1f0c08b84d501de 0x229441d806d198a) (w 0xe406d80b51716 0x6456c80570956 0x842cc805102c2 0x1a8c4e140b5801a)) (q (w 0x157c3f2873f09fa 0x19441a485b701ce 0x94c5948c69192a 0x1f14283868d18ba) (w 0x1e9c2c7806d198a 0x3441e88b5049a 0x16640b080190072 0x8456c832100ae))) (q (q (w 0xc9c42640db80a2 0x58406d836300ae 0x14dc25d85991036 0x8456c80b50642) (w 0x1a6a05ac03900a2 0x2f5206dc3571012 0x1b42c789ad1376 0x1ba41a880cc81df)) (q (w 0xfd44b38a3f1272 0x36c07786bb0d82 0x1b455280e301e2 0x9341ab81178b1e) (w 0x3441e88b5110a 0x6405a80570072 0x842cc805102c2 0x78c08b4147839e))))) (q (q (q (q (w 0x287445288811076 0x340a384ab06ae 0x6405a80570072 0x842cc805102c2) (w 0x13431d4117839e 0x1eac0b580f6809b 0xe400681170f36 0x2d456c832100ae)) (q (w 0x166402881610032 0xf242c240578042 0x14dc25d40b58bd6 0x25241d241178072) (w 0x2b7449b857b0c12 0x15c01c80210b32 0x51e028831f1402 0xc440988adb0e21))) (q (q (w 0x2cc00c415789c2 0x3430f82cd0746 0x1f12059c03900a2 0x4c44f58adb1756) (w 0xc843778be1064a 0x641ab804c8263 0xe432784e10262 0x85c1d88321026a)) (q (w 0x12cc0288213107a 0xe4028832102ae 0x12cc45a84b30166 0x120408b404d801a) (w 0x45e50e81a88167 0x25a2098c16b0031 0xc6c16683770eca 0x14400681170262)))) (q (q (q (w 0x1cda098c03909c2 0x26c43ed837b0286 0x2c143de41358d4a 0x4d41a4835d05ea) (w 0x29fc18d82cd06ee 0x138402881310f36 0xea435641318072 0x1664166837506ee)) (q (w 0xc7c1098a010042 0x187c0a3413580a2 0x1e543cc81579746 0x4d400c8979143a) (w 0x14401c831f0426 0x210408b87aa82b3 0x13405981590262 0x3ba026c00d0072))) (q (q (w 0x1a6c35d86f90ff6 0x1ba406640b383c6 0x1b041fa8a3f1272 0xd4406780db01de) (w 0x3c40598967121a 0x163c0f18aa501c6 0x3f4059c35700da 0x73c00680050032)) (q (w 0x1340d38039009a 0x6a2066c04d01ee 0x22d43d3883d0166 0x73c01c800d019a) (w 0x3542b2848e8167 0x91c0238ca90212 0x4d440888a1015a 0xb341ba89ff17e6))))))) (q (q (q (q (q (q (w 0x197c01c85990032 0x84c18f802100ae 0x2a3c654404780a2 0x1f9409c813f0056) (w 0x842cc88111856 0xae0288213063e 0x12ac40681570fc5 0x84c02389790056)) (q (w 0x1340288039063e 0xac4a980b28057 0x12ac458402b809a 0x236c002801903b6) (w 0x230425987b7001a 0xe401080570cbe 0x19f41528948800b 0x74c5be80f51952))) (q (q (w 0x280430f80191162 0x84c0a381350956 0x1edc002884d063e 0xac41888c10966) (w 0x15c32f80510b32 0x10144a840058042 0x8615a893c801b 0x1f42015c3531365)) (q (w 0x70c0374039980e 0x136284891e808f 0x15b2028c35d1329 0x24ba009c0170026) (w 0x16f429e40178bc6 0xa1414686a680af 0x13ec284801280df 0x2ce2f3892e815b)))) (q (q (q (w 0x62066c34b1445 0x143d640cf8646 0x36e002887481ab 0x229a077c00511c1) (w 0x1442140f7800a 0x11e4297817881fb 0x4c644c8018822f 0x269405d804b16e1)) (q (w 0xffa05dc0d10112 0x2bfc57883b9153a 0x4d60df8b2b0106 0x62086c10d0031) (w 0xb4400c41398e6e 0x51e0768264827f 0x620abc1f70031 0xbdc00c415983d6))) (q (q (w 0x5ae480801882b7 0x620bcc9030031 0x44400c417b8636 0x61617c80188223) (w 0x47a0c7c2fb0031 0x44c00c411f85b6 0x41608280188227 0x62081c1030031)) (q (w 0x43c00c41098212 0x46608c8018821f 0x620c8c1f10031 0xc6400c4193862e) (w 0x69e16680188337 0x620d5c2db06e1 0xb6c19741ad83e6 0x72e16d832a8387))))) (q (q (q (q (w 0x620e8c2db03fd 0xdac00c41d386da 0x75e538801883ab 0x620ecc9990031) (w 0x27ac00c41e1942a 0x7c6534801883d7 0x620b0c1610031 0x2f8400c41f393b2)) (q (w 0x7e652e801883ef 0x620ffcac90031 0x293400c42018f42 0x86658c8018840f) (w 0x6210dc7970031 0x24c400c422793de 0x8c64f08018845b 0x2d52119cba10031))) (q (q (w 0x297c00c424d85b6 0x9de2fe801884b3 0x6213cc2db17d5 0x2fcc00c427f97de) (w 0xa465c38018850b 0x26f214acac30031 0x97c00c429f85b6 0xa8616d833884bf)) (q (w 0x46a151c4c90031 0xcc00c411b85b6 0xace5b780188067 0x62164c4170031) (w 0x3dc457401985be 0x8ac4fd83e48597 0xb360858be68457 0x25605580950731)))) (q (q (q (w 0x1fca055c19b02f1 0x7045714179994a 0xb4601981a8859f 0x82a16cc545094d) (w 0x1cac1cc81690a2e 0xfc20b4c6e50df2 0x22da080c10b0202 0xcc4147420b800a)) (q (w 0x22dc00288be851f 0x19dc14989cc85b7 0x171c2ff429389c2 0xb9e146839285bf) (w 0x294a01dc03b0825 0x3f442542e98a0a 0xbb622a892e81fb 0x10aa177c0f5190d))) (q (q (w 0x19b44e542f18706 0x1445483671872 0xbd607a892a85e7 0x129a14bc2970b0d) (w 0x114217bc47b027a 0x3ec41342f988aa 0x198c0e9865885f7 0xbfe2968a4085fb)) (q (w 0xc0641280051701 0x3f2181c5251049 0xc162c4858f173e 0xc1e031867b05ad) (w 0xc3209ac1150269 0x333c29f4309975a 0xa4614880fc862f 0xea18cc06b0d99)))))) (q (q (q (q (q (w 0x6e1f383df0036 0xee34081630fa9 0x197c2b586170ca5 0x1a5a0b1c5c90b3e) (w 0x10c1f1431b8082 0x92407e432180c2 0x6b60d680fc8493 0x4fe081813f02b5)) (q (w 0x3f2118c1370461 0x91407e407380e6 0xdfc15586ce848b 0x33245db83950736) (w 0xc9617688f28647 0x8c0f9820d0611 0x64c0d382010262 0xf2400942018322))) (q (q (w 0x304c0458cb48613 0x7c5f684090092 0xc9e235882d0132 0xbf628085d105f9) (w 0xa12195c4af0fe5 0xb4407e82010a4e 0x1f9c2fa87d90fd6 0x8063f287f50656)) (q (w 0x6a43f284af0fcd 0x5ec4ee8aef01fa 0x1fd410087f10fe6 0xa1655a86568403) (w 0x2272026c3f30099 0xc02168c81d000a 0xb441fb83f107fa 0x5600a82d08657)))) (q (q (q (w 0x2bca08bc62f022d 0xfbc42842d1838e 0x1d603a82cc865f 0x6ca166c1c505fd) (w 0x66c16441b388f6 0x5261d081488593 0x8217fc4e10dfd 0xa2c037402188b6)) (q (w 0xa2e2c8847080df 0x24a00ec0f30039 0x169407e4093855e 0xafe15f80fc866f) (w 0x3f2160c2c101f9 0x56407e41ed83da 0xce62d180fc82b3 0x3f21a0c5a101f9))) (q (q (w 0x166c07e43478b2e 0xc7e18f80fc86a3 0x3f2162c2c501f9 0xaec07e423d847a) (w 0xae615c80fc8577 0x3f203cc07901f9 0x1c407e407780ee 0x6460c880fc80e3)) (q (w 0x3f218ec31d01f9 0x8e407e41938326 0x83610680fc8473 0x3f2107c20f01f9) (w 0x84c07e4215842a 0x7be0f780fc8427 0x3f20fac1f501f9 0x84407e423b8476))))) (q (q (q (q (w 0x33e06780fc8423 0x3f2120c24101f9 0x91c07e423f847e 0x3f612180fc848f) (w 0x80a10ec21f0439 0x87c0e84203843e 0x90e10f85a883a3 0x70a03fc21f00fd)) (q (w 0x87c0e541c3843e 0x87e10985828397 0x29d21afc0611175 0x20c16283638392) (w 0x84c1a880fc86cb 0xb040f780fc86d7 0xdc6500832a86db 0xdc2012c0250476))) (q (q (w 0x2eba11dc31d00f2 0x1dc0624371863a 0x1842042c085057e 0x146440943758682) (w 0x9821bcc5410a7e 0xa2a1bec2c10576 0xa3435b428b8562 0xa2c48786c700c2)) (q (w 0x1d4c35d81e30562 0xe021c8c3530696 0x163c1d8816909ee 0x20b44f187f30e56) (w 0xd7c502416991d6 0x23ca1afc58f135a 0x135426b839102d2 0x3e43e980df0762)))) (q (q (q (w 0x163c0f18b7b0f22 0x238c43e835711ee 0x23ac1a583530d76 0x60c0b443818de6) (w 0xe4438388f30842 0x3e43e980df0762 0x163c0f18b7b0f22 0x238c43e835711ee)) (q (w 0x23ac1a583530d76 0x17143d141698de6 0x275438a84550e76 0xe040b483eb090a) (w 0xd5c37c858f0762 0x1bdc573874306a6 0x27520b4c6f30002 0x1bdc0b483e9089e))) (q (q (w 0x1be42c783b10002 0xd2c1af83210de6 0x3a42c783b111d6 0x1be435d86f301f6) (w 0x1b5c39d8bc281f7 0x4a407d81e305c2 0x22bc07dcbc50296 0x12c4466814b170a)) (q (w 0x2f74178416985b6 0x248c4e087070d92 0x1843a8875515ce 0x23cc22a828b11d2) (w 0x74414285b70b92 0x2bc0ce8b330112 0x4a40498791038e 0x24cc56888eb0296))))))))) (q (q (q (q (q (q (q (q (w 0x137c26a8c3d0fa6 0x31e2057c0df115e 0x233447988a908aa 0xa2e29483028253) (w 0x11cc1dc81150931 0xfbc0c188af05c3 0x31402280c08307 0xa601481d0808b)) (q (w 0xc4a178c02300fd 0xb92181c211028a 0x5cc06e432181c6 0x5ce109837081bb) (w 0xd1c2a981f51421 0x91c169837c86bf 0x8ea1c0c31d06e2 0x61c123423b8426))) (q (q (w 0x58a0c3c3130622 0xb94467834903ba 0x89a0b1ca1f05c6 0xcdc5bc4227835a) (w 0x176038805c85cb 0x9020c3c1870489 0x521c8c30d04e2 0xa005c00b0022)) (q (w 0xdf42b48b4f00a6 0x253c349833b0c2e 0x461a085c90016 0x16143078c670c25) (w 0xd4410785ed0576 0x14e01881d0802b 0xcee1a081ad0ae1 0x7bc04482bf0501)))) (q (q (q (w 0x175c0f7856a86fb 0x1cc03c832a872f 0x5660ac81d680f3 0x40e096810303ed) (w 0xaca096c67b18fd 0xe760c98211028a 0x5660c981d502b1 0x6a0eacc8f07d9)) (q (w 0x2f200dc0e90906 0x4a05ec08300ee 0x114061808b0136 0x119c2308012808b) (w 0x1945d24045808a 0x27c180409b855a 0x2fa417d867a8743 0xdf62eb837c85f7))) (q (q (w 0x2eec611800d0bfd 0xc2c138823e801b 0xa04208846c847f 0xa0604480c5086a) (w 0x4dc18e823b030d 0xd1c2a9857b0426 0x5ce0d38172830f 0x6fc04482bf0189)) (q (w 0xaec1078246818b 0x5045eb424786a2 0xaee1e7821500e2 0x294a14cc2990439) (w 0xe8e080830b838e 0x2aa14cc04f0531 0x1841cf40ab826e 0xa4c1ab8c30874b))))) (q (q (q (q (w 0x5060a08b588753 0x26e21d6c0691191 0x1721d9c07100ee 0x4d4180832b0116) (w 0xf4a1dbc1bf026b 0x2bfa194c0d10652 0x2a1c19583ab020e 0x149c25383c5079e)) (q (w 0x69405f410788e6 0x108418041a5810a 0x2ee05d88668773 0x26221ddccad15fd) (w 0xc821dec3cb0422 0x17e435888b904d6 0x12f200ec01d06c2 0x280403c426b8296))) (q (q (w 0xc861a882130702 0x59618e813702c9 0x6fc5b483a10185 0x30c23183008187) (w 0x592061c2c516d2 0xb5403c832b0216 0x1e618e8303061e 0x1e52085c6f513a9)) (q (w 0xd4c17143038286 0x4c29889e686c3 0x2c2ea85d71392 0x18641b786528027) (w 0xe860058c968703 0x14c40c689150601 0xe2404e89e70362 0x6fc0a1836706de)))) (q (q (q (w 0x31aa0c6c00b1392 0x118c04f801f0a62 0x6c600581bf0286 0xefe28c83231025) (w 0x1454227832307d9 0x9d401482848647 0x195c0ce86171666 0xf7c1d283e48053)) (q (w 0xd9c080819c84eb 0x624594857b1666 0x2c2e785530b26 0x40400181888203) (w 0x1d2001ca6d0b92 0x10c1d3822903ba 0xeac1cf83d7006a 0xf1425382f7090a))) (q (q (w 0x144c28a832304ea 0xa080c00b026e 0x14241d1400383fa 0x27240db8301008e) (w 0xc3f481b1031a 0xc743da40478016 0x24e4064418d863e 0x32637386eb0d0e)) (q (w 0x6de28c85e305d9 0x17944b3836112a1 0x75412586a70dca 0x224406681b70e0a) (w 0xcc42f185f68453 0x98c2db8ac512a2 0x8341b382610cae 0xc3c189861b05a6)))))) (q (q (q (q (q (w 0x2c1c1837f06f6 0x1cd4058853e850b 0x122c35086a30dd6 0x224411482850246) (w 0xbb607a8455000a 0x31b4353826318a1 0x3340db822903aa 0x226c3f98143050a)) (q (w 0x11540e780f505da 0x5e28c80168453 0x14142c4b30f59 0xc0e09b830285db) (w 0x2b2c41283bd1729 0xd9c60b838b1042 0x6f403c8389070e 0x1ed43f9866d1392))) (q (q (w 0x1354114830305da 0x2c26f84d70a6e 0xc7c18e84bc80f3 0x1e6240853700f2) (w 0x1cb40ea89c11695 0x2b3429f80170696 0x1e428e838501ce 0x73c26f84d708aa)) (q (w 0x25442ec83b8802f 0x9841b382630cae 0xc4c30d82d3041a 0xdec1bf8383061e) (w 0x3bc47940798016 0x75200bc01701df 0xac4978167089a 0x1e2015c0cd1446)))) (q (q (q (w 0x21f203cc1431392 0x5e00b81d581b6 0x8a6376868904c9 0x30e02d81bf0185) (w 0xcdc5bc831f10e9 0x5c43e82ed800a 0x55406187908627 0x111c1bc40c3990e)) (q (w 0x1cd413289510d9e 0x1a8435189670dd6 0x1fcc4e480c30d36 0x226c475837f070a) (w 0xadc2be426581ea 0x251c29f80690e6a 0x1b1419884470da2 0x68c1a98be912a2))) (q (q (w 0x23ac2fa8265019a 0x9aa034c0f51136 0x5c17684810a6e 0x99600583208347) (w 0xbb4189826b91c6 0x68c0c687b5002e 0x5e00b82ed0626 0x6360c6826b0f69)) (q (w 0x21f426f84d700d2 0x6360c6887c80d3 0x1a6c048835b1281 0x30c41282c10ba2) (w 0x2d40a189c909fa 0x24600580f50426 0x24bc3bc83dd148d 0x3244df8289075e))))) (q (q (q (q (w 0x3d404887f30a3a 0xe0c44d88eb031a 0xa0c471836710fa 0x2c00b858900d2) (w 0x50c6448c7080d3 0x1fcc4e4887d104a 0x19b4192851d0123 0xe1404840c38a6e)) (q (w 0xf242f08b030186 0x305c10785830b02 0x162429b84d50cda 0x5c4718c530aa6) (w 0x305a034c00b00d2 0x36a048c00b0cda 0x16245bc80c3863e 0x1a1c00e81548193))) (q (q (w 0x1b9437389671266 0x135c01580b11446 0x7607a81cf09be 0x741c280790fd5) (w 0x135c26a88910f5a 0x12cc47081cf09be 0x32400280db063e 0x129a00bc01700d2)) (q (w 0x2c7c1e48cb915c2 0x764e48acb104a 0x2b140a1826309f9 0x23ac07383950fe6) (w 0x2b14059402b8016 0x84c0158353176e 0x1bb447183510057 0x1c8c381853f0e6a)))) (q (q (q (w 0x2e642788519088e 0xeda034c89b11d6 0x1e605b82c50362 0x1e4465c845708a5) (w 0x17b41c68c888167 0x23e4308893f0c5a 0x20942e784690306 0x238c1a88213016a)) (q (w 0xb1403c87f301ce 0x1ed425f85150166 0xe4a064c8af095a 0xd4c1a5818d8512) (w 0xe140738acd125e 0x740d1c7f30a3a 0x1004203844f11c6 0x21f4064806907d2))) (q (q (w 0x1ed423981810c66 0x5c45785f5095a 0xac471406989aa 0x1c0c29f87350dda) (w 0x21f428c84470e46 0x226c4758b9909e2 0x20944e481a28057 0x21f44718213016a)) (q (w 0x17d41f48401089e 0x3222064c0690b12 0x39c47c8c690ee6 0x177a0d1c00b033e) (w 0xcac12983050c2e 0x68c3f980b709fa 0x60c197893f11b2 0x84c05a88250b9e))))))) (q (q (q (q (q (q (w 0xac25f887d11c6 0x18cc03485890192 0x2c00b88af0302 0x684092867a8057) (w 0x2fa2034cc7f007a 0x179407389c10216 0x2d9c19287f30e5a 0x115447585131596)) (q (w 0x275205ac40111e6 0x322c39686f51382 0x115428e80e71352 0x42e18488668193) (w 0x2d406487f31392 0x6dc5cc8401080e 0x11cc44d88eb0302 0x18cc45788f311c6))) (q (q (w 0x146415d80b2816b 0x10040c18b990656 0x23ac0c0863309aa 0x22bc25687b51136) (w 0x324565810a8193 0xe143f989c9016e 0x11cc471887d016a 0x2d60158017115e)) (q (w 0x41c02c843f0a69 0x5141e782bb00e2 0xeac57f8577022a 0x1bd443e89d50426) (w 0x238c37689c10496 0x14fc05987350e5a 0x2d41f584bf0a2a 0x23ac29b84d508aa)))) (q (q (q (w 0x5c45784ad0f6a 0x262a05ac02b11e6 0xcac1dd8175093e 0x160c1e483cf0aee) (w 0xd7c2a98091041e 0x2d42c48c5311c6 0x135445784730056 0xb2a015c0170a6e)) (q (w 0x5e01584ab002e 0xc3c1068239049d 0xb1c511837b1912 0x245a015c2d50aaa) (w 0xdd430b85f3049a 0x2f5a048c34102a2 0xaa038c0710422 0xae3e983550122))) (q (q (w 0xac10989f51635 0x21c038832b05aa 0x2cc2e78469058a 0x14bc298849f0942) (w 0x24243f985131596 0xd545c280ed10fa 0x83418a402b8fa6 0x98c493834504c2)) (q (w 0x288c1bd8ac50376 0x50c07683550aaa 0x1f4c48487f310fa 0x226c210870507f2) (w 0x31aa038c00b11d6 0x2c16282c1039a 0x1c42e483748123 0x3441e98b710872))))) (q (q (q (q (w 0x24243f9887d10ce 0x73419440718fa6 0x106451180bf06f6 0xd5429b8cab0786) (w 0x1f4c07689090fe6 0x6ac32b40b581a2 0xeec1b6862b022e 0x2bfc05a83410b92)) (q (w 0x46c0a082110096 0x3440488071000e 0x21f443381430a6e 0x1f4c48487f308e6) (w 0xcac16a8b1a8097 0x288c234808706f6 0x2b1451140718166 0x1dc0d240878662))) (q (q (w 0x2afc195860704f6 0x2c6c4c582d5123a 0x1c41bd8825053e 0x174404380b31446) (w 0xf2427e82630582 0x12c1a88213169a 0x21f4015814310ce 0x23ac5c284ad01da)) (q (w 0x1fcc23983551136 0xae00587d31212 0x202038c6891249 0x53c075868b0196) (w 0x1a8c35582290496 0x1cd402f80650dda 0x3b461b853f128e 0x2c2040c45506aa)))) (q (q (q (w 0x2e1407680811346 0x22bc1aa889b11d6 0x22bc3e9802b11e6 0x87c30f8b1a8057) (w 0x288c471837b0426 0xc5a040c49f0b12 0x288c39a87790706 0x13f4131808700e2)) (q (w 0x50c040804b0426 0x2e1425680ed10fa 0x16241aa889b11d6 0x1f4c48487f30bea) (w 0x84c14f404b8016 0x1fcc43e813b17da 0x154c1cb866d1212 0x14dc4718c5306be))) (q (q (w 0x12c00585890fa6 0x139c26d88af0056 0x5c26a87d309c6 0x1427187ca8057) (w 0x12ac01580170596 0x37c57f40178056 0x10342348cb9128e 0x2b2c2e98615088a)) (q (w 0x9c57f402b8a26 0xcac08a81ed06d6 0x13f4160802b169a 0x21f410980b70286) (w 0x11cc4718351170a 0x9e00589790fe6 0x1f4c29b84d50cd2 0x23dc27088af09d2)))))) (q (q (q (q (q (w 0xb84412402b802e 0x1e4415d832a8097 0x144c565802105c2 0xf24025832a8043) (w 0x844338b4d06d2 0x50c05b84731912 0xd1c2b540218426 0x16e446c855303de)) (q (w 0xdec5f682570b6e 0x21f4471800b0042 0x22bc1ab89790fe6 0x13a43e9802b11e6) (w 0x5c26a88f709c2 0xae19c86288043 0x8425584e10595 0x1c600288e48097))) (q (q (w 0x2fb413082d3061d 0x12c03840818016 0x209200bc0170042 0x2362010c991065e) (w 0x26ec195825d15e2 0x37c0718697006a 0x1a1c0318aeb02aa 0x12e036889b13b6)) (q (w 0xb5c66482ab051d 0x1b9c3968b070736 0x1fcc43e80b70096 0x226c475835712f2) (w 0x18e45787d3170a 0x18c043c4ab0595 0x5c27084e909ca 0x2c94566406389aa)))) (q (q (q (w 0x2e6427884470e06 0x2b342c8818c8123 0x101c227832d125e 0x15fa058c38507d2) (w 0x2d63368243192a 0xe1404b82e71771 0x1abc01e8bce817f 0xf635a87790d86)) (q (w 0xa9c0c686c5075e 0x78c05a85f5017e 0x23ac29b88d90b1e 0xd241c2806d11c6) (w 0x2d6073834b06a6 0x161c60b821710f9 0x2d401085530cda 0xf2400588e30a6e))) (q (q (w 0x12fc2618535087a 0xd2c058809107d6 0x14dc0cf80e706a6 0x1f4c240889b11d6) (w 0x18c47b851311c6 0x2d600b806d09aa 0x11a406f8a550241 0x2cc55281bf0116)) (q (w 0x8446c858f03c6 0x2724036869111e6 0x107c47940c98016 0xba406f8497193a) (w 0x23ca075c1bf0116 0x163c2c888d90042 0x41c07580b2820f 0x272456580c90692))))) (q (q (q (q (w 0x238c3e980b50fe6 0x5c03188f70a26 0x115456640b589aa 0x78c01e410b8562) (w 0x63446c86c5075e 0x23cc05f8021054e 0x12fc26181070216 0xd2c058809107d6)) (q (w 0x1474073838506a6 0x120444d88eb00c6 0x8600b88e300da 0xeac46f8cd50e01) (w 0x15dc158845515fe 0x3aa01ec06d11e6 0x2c7c18080c90692 0x2724083803d0166))) (q (q (w 0x72048c473169a 0x14645cc8401080e 0xf404885150a72 0x1fcc4e48b4d020e) (w 0x135447180b50042 0x120444d88eb002e 0x1f4c03188f708e6 0x1bb43518306803b)) (q (w 0x1bac56088f28043 0x77446c86a114da 0x1b45528cc502aa 0x7447180ed06aa) (w 0x7603188f7002e 0x154c2c985c905e9 0x2b041a48128807b 0x1bac01e88f30b22)))) (q (q (q (w 0x1a8446c89330eae 0x29840ed869b0d3e 0x22bc47180f50a6e 0x5c03188f7003a) (w 0x2e14457401d89aa 0x2bc395403d803a 0xd241a9834b05ba 0x164424086910a7e)) (q (w 0x120c07d88d908aa 0x5c00e87b5007a 0xcaa048c06311ee 0x72c0b6812f05a2) (w 0x175404582f3032a 0x2be0058133038e 0x2a5c1e485ef052d 0x2bc56588250256))) (q (q (w 0x4cc090825b013a 0x2be00585531392 0x43808061177d 0x24428d88130036) (w 0x3ec46c80af0fe6 0x37c24180930f22 0x226c475853709aa 0x743da806311ee)) (q (w 0xf415884e30fa6 0x23cc22a80170b22 0x1cbc3ab81288003 0x14dc348853f0692) (w 0x6e47984550b22 0x259c3ab81df05bd 0x146415886e50dd2 0x135c44d88eb077e)))))))) (q (q (q (q (q (w 0x1bcc00d88f309be 0x13542c884550002 0xf403188f7002e 0x25a000c8e311e6) (w 0x15643c885e1055e 0x7441a4830b17a2 0x62401880e70782 0x154c53685930b92)) (q (w 0x120447b80fb11b2 0xdbc0e8401b81be 0x17240c480290062 0x6f40b488d914da) (w 0x120447b801b0fe6 0x18c00b84d501be 0x138c3e9801d0f6a 0x11c43e401b807a))) (q (q (w 0x17843c883af038e 0x2f442ac83bf0cb6 0x744372872b0eee 0x77401889410782) (w 0x29b42c985c90312 0x5c37988d90aa6 0x18c47b889b11d6 0x1f4c240801d0f6a)) (q (w 0x400d803d09c6 0x3d4142400191c6 0x1ae4409401b800a 0x31d4214806f0086) (w 0x115415880a5046e 0x12ac165801b050a 0x224446e8017190a 0x76000800511c2)))) (q (q (q (w 0x185c5a780530ad1 0x234462685c90d26 0x3174129801b0de6 0x12ac16584e30f96) (w 0x1354472801d0cbe 0x40028063002e 0x16d446240018016 0x6e0008017800a)) (q (w 0xdf200ec6fd137d 0xb4140403186de 0x1740b683b30656 0x94c0df81210332) (w 0x2c04482bf06de 0xbbc37e8372805b 0x14bc05d89e6807b 0x10e00581bf08f2))) (q (q (w 0x22ba023c0f51949 0x6c46680538952 0x2fdc180405d8002 0x198c29581c1059e) (w 0x2ddc1a48c7680c3 0x3d403681db11b2 0x2a7c5b440638f6a 0xd0c0e482c50516)) (q (w 0x1ed407a82ef0f22 0x23641d8850300df 0x1ed433180630022 0x9bc60240638902) (w 0x1e342b4879103f6 0xbc41bd85750bd2 0xddc187831105b2 0x320455f80290c32))))) (q (q (q (q (w 0x29bc1b785d7159e 0x70c3da814318da 0x2c2a981c10a56 0xe6437e8a608053) (w 0x238c014887c8123 0x76c46c80f50902 0xe1404840298f6a 0xa601480918fe6)) (q (w 0x23cc3da80f50562 0x4466805d00c6 0x21f2049c01b09aa 0x1a3c37580950286) (w 0x305204ac69f0d42 0x2afc600829b067a 0x84c2ea83470aa6 0x1bb43578068812f))) (q (q (w 0x2a844b6871903ce 0x130c04b88d90762 0xd24645870309de 0x14a41458a230802) (w 0x446684d50a26 0x18cc07a889b11d6 0x6c43e838511e6 0x7d451c80fc80d3)) (q (w 0x15ec600832b18ae 0x25e10983470aa6 0x2f409d85ad0655 0x114041832a814b) (w 0x100a022c1c9086a 0x26fc0b386e90eae 0xecc0224083870a 0x2be00d88e2808b)))) (q (q (q (w 0x2960e0852b0149 0x5bc1d980c504c1 0xc04045819902da 0x29404e809f06ce) (w 0x27240e082bb1822 0x116404a409f8016 0x1e4465c82b505de 0x23cc29581c1013e)) (q (w 0xae415f8c8c812b 0xf2417b8045012e 0x47a022c00b104a 0xecc02680a7000e) (w 0x302003c08b07de 0x29c18a823d053a 0x3c09e82d51402 0x1141f7808b000e))) (w 0x1e0e482131822 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,118204010307637),(1,42041723999409961619228509524735533209),(2,2040039),(3,104090618491777883848683412744490896689181333133361291645963116584),(5,163),(6,34714767393885434938667962935482419152891448508460),(8,633901773564567417596147302440),(9,5132043912580033989117679601164433),(10,633898146417930431326113529896),(11,2039904),(12,824242854515867700),(13,136903626825781),(14,18857984031),(15,72845455256526777952116878),(16,1072088112990568036787348979718),(18,64986515060305552884154408),(19,348490354683515792063515579916828407144488),(20,23112760238990208551200843049696116148473170173972),(21,1153058409173942312),(22,5132043908650692844812429388029992),(24,9335083920729994043432),(25,127008962437172),(28,8855139785649448198164),(29,1135023664799686749),(30,3136216737648075808785),(33,569518614692823034595523141777),(35,382838957232349209),(36,855785096552194183),(37,69955653860521508333170122825002106905),(40,68725181227033),(41,136354543099988),(42,4169419077553211621384),(43,495449291633688638),(46,118203741798453),(48,626470505961059945455249776797),(49,42041866001034779225290405266091319349),(51,279245718563242001),(52,2821370977072349816302580907919884968744157209),(55,381158292817452113858020122076577729519656),(56,16913473660),(57,84121834545192),(58,7231862353554964619397),(59,79723788017704),(60,4888600521324802939479015508025384),(61,8707908163810150654085),(62,563012082607071317),(63,684622468900487209),(64,6789226073525979439254),(65,20605326119329652925054289514774913052),(66,7674624745369370665000),(67,16711868500),(70,4612194980716322660377),(72,9150296655692092874772),(73,76472490897725701029797929),(74,23112760259408978457931450641602742931218483183641),(75,72544072604082328745164840),(77,2292174748450567792612412645105673),(85,968378385771470900),(86,1139542661952815261),(87,126458266361909),(91,959367336615452819),(92,34156139355743492426244121),(97,16711622696),(98,62870525909568882736169000),(102,34088820318228),(103,136901613223976),(104,15436669071),(105,67707667772822829113090073),(106,16711352344),(107,68010157743385838343037070),(108,454910294360268820),(109,2039990),(110,7748474770410060284051),(112,279256163923689480),(115,53330340913183),(119,1966192),(123,16711843924),(125,74959045974710458337632297),(127,227056533880894),(128,76902240428881920064158471762152778470977138887467356981796201549824568664082),(129,828762947018973236),(130,86321663205428),(132,117107988783156),(133,62128916865055),(134,86321931657268),(135,84122639835188),(136,117108257234996),(137,86321663090740),(139,990912328974688415),(140,117107988668468),(150,6490650879656382500862965567242244),(152,846777896961876020),(154,296761951278108389826778061775202835111976),(156,1121500773102043188),(159,828752501658509364),(163,11807303344999421419545),(164,3136297812335899353094),(166,10330559503190271901704),(171,95118829854772),(172,1139511322648936488),(173,828760198978109492),(176,1153058409375260724),(177,762646328724427350998402899988),(178,64986515033277358788378664),(179,60479448268848),(180,1116976827005837353),(181,828757449729155124),(185,8523364136589279526952),(187,968376734893375635),(188,1116979573033443348),(189,136901614297140),(190,4503234730088753546258102210412686),(191,1031444175261311109),(194,846774597487591476),(195,8523427204578262851624),(196,1085497268072390852),(199,846777896022474804),(200,90718635196456),(201,101717106917416),(203,5030582337589516297595698359279764),(205,101717107744820),(211,12282388532),(212,1026874044844417049),(213,851282595698409525),(214,125905154768936),(215,154487558414356),(216,72845713664078841734471825),(217,8486502191234995904659),(218,67103463518287554891948182),(225,1116994422614433833),(231,107),(233,139100905775156),(234,182),(235,846777897297674292),(236,6789226065278165745716),(237,454910295165706265),(240,9334881264244320411700),(242,63472908691077043324271087109276024876),(244,10773348923201055662084),(245,851275997957562420),(247,125905692565544),(248,1121496923536261172),(249,1139514621251829812),(250,125905155432488),(251,828762946817654836),(252,828762948495392820),(254,9335137995816192155860),(255,968361341596360756),(256,6752219967892031258649),(257,1026915284114505769),(258,68725986803741),(259,8449437548707335872564),(261,2040022),(262,100617059360808),(264,100616522227752),(265,127005875298344),(266,127004801294376),(268,8449437545957482864692),(269,689132665597231156),(270,1035923583015108649),(272,436899745416683537),(274,138555176222816),(275,8449437548705657290792),(276,238047824551956),(277,54504352009753514187822073206347735048),(278,1153060607525888052),(279,76473265944715673285705885),(280,968374536943902772),(281,1031424930250530868),(282,382843353399721992),(283,4169180355983011160084),(284,128105521143848),(285,69823399006939383589814312),(287,3874408231249658874001166062125096),(288,8560118009300832780328),(290,8560118003803140194344),(291,8892371076208741384232),(292,8560118009300698333224),(293,1819630178902294581),(296,1806001728584532012),(299,68726725001276),(300,626473526762809309505466318900),(303,9445872508950931791924),(304,102266259734690),(306,72846303995918548825481256),(307,309517049934616048952525709337),(308,990910129816895557),(310,1117010917370028062),(312,105016045478050),(313,77380587498732848208527522),(314,54500498020118270004728277602044026898),(315,76473450434668909953187892),(316,8264825944947502260245),(319,5608481308422950846488),(322,136904634458136),(328,1031427681042202664),(329,1878069770600489013),(330,1139511871331786804),(332,126455045546025),(336,623988277066311086771828523061),(337,1080950232232017972),(345,828762947891413044),(348,97318524297256),(349,8523364123394603802664),(350,1085469776657268881),(351,97318390079528),(352,132503030833192),(354,132503030603816),(356,7342628389138921070644),(358,9445746396615620681873),(365,214),(370,1139547611097137192),(373,8301967182756440096913),(375,1261054628464893969),(380,307043285808307049324398264348),(381,51177428023226828228420103076090888198),(382,9335137992513898651700),(383,2535578531065224425210870703341584),(385,968374535332282392),(396,468408448858767377),(397,2619734912536380850180),(398,101717107744808),(399,136901614297128),(401,6490633545776819408144616527405097),(403,337600155542941754416681624720833709744263),(405,9798992004),(412,136904835899432),(413,8892393618947298459688),(415,3481929),(416,132506789388328),(419,128108608659496),(422,3394583752915957235720),(424,132506789404712),(428,3837283092686849622024),(431,1040457422299242536),(433,72846082459334432886194312),(434,72846082373759442292351016),(435,1139514621251829917),(440,7932924208294592192552),(448,9445872506201548628125),(455,544759510679549850211432243333),(456,4705987024999377424435598043922472),(462,968374534258720808),(464,5192923327529852774867304413634710),(468,4612122914324648206384),(470,2271793298505211346592743012057097),(474,436900846605934617),(488,15302664292),(489,126457663250566),(492,122416283436329225825755142),(502,15053020595190753755202),(506,3481897),(516,549700692145365843257385468049),(525,72846340956972236466946222),(545,72846562295392469364818062),(558,2271892347914856037619194541916176),(586,1878069770868924493),(594,454910295635566612),(608,14056873898312282120217),(614,563012082607030357),(617,9224385467181551575197),(633,1139547060267884750),(639,1117016417478754461),(647,563012082338594876),(657,262472306053458110236139733022),(669,193520556802127),(684,8892402627796626940069),(686,1589839394717311061),(701,8560329705974398378119),(723,262463237744553761984097697801),(729,1878047777884643353),(736,68726255099945),(737,68725651005469),(756,279245718563225617),(760,131957436039342),(770,436899747094323220),(795,16912449560),(796,68726724976688),(799,9445746397711977652305),(801,176475173322772),(802,3579082725447514095624),(823,193520556802079),(827,68725651185684),(828,176477790969924),(829,1823994134176776196),(835,3449113),(836,3547445),(842,1134993975838253151),(843,2435105338364073656324),(848,3514649),(849,3547417),(852,3394471154679204233236),(853,3547421),(865,3547433),(866,1769972931565568044),(868,1783483730447679532),(869,4612122919273994256444),(873,3579082728199984422941),(878,1585335794821480533),(886,3547457),(901,3579091739244912386068),(905,10920981424784978264089),(930,1117018059497611305),(939,3481969),(953,12819210398),(984,270242368672964628),(989,8560320698774942154901),(1003,193520556802065),(1008,76171182117838041390915780),(1025,12101519022650443505689),(1041,2150158270771006118226982751887364),(1042,136354073264332),(1065,563012082606710825),(1072,3579082725447514112020),(1075,8191322758108935544991),(1077,77380587633869427217891501),(1102,136349240836228),(1130,13577312602188096856112),(1155,6383316631413488566420),(1156,53329870970909),(1157,176481749901320),(1161,3416445),(1169,3383679),(1177,3416405),(1183,1117010917370028164),(1185,3449173),(1189,15089819494548301324294),(1200,279249566853939220),(1201,70126220933327874010955926),(1202,169880721203220),(1203,3416373),(1205,2793781),(1208,508962289740324893),(1212,68725986730015),(1219,1126026365982359730),(1223,9224371956933029240979),(1224,1085494519158989007),(1231,169335864131637),(1232,12544240884268098887705),(1240,68725651259452),(1245,153934245339143),(1247,21475229727),(1248,3449161),(1252,1139531116677685405),(1256,229254349103172),(1258,12102532343011962634308),(1261,3449129),(1267,549710363957796167558068674705),(1268,563003285909930044),(1272,208915598639157),(1273,8523251546600273862791),(1275,1878056573507633157),(1276,9335097462319832735908),(1280,968375087236694163),(1286,1265562078530797588),(1289,3394583752915957219336),(1292,1589824000480419869),(1294,563003285439946777),(1296,563000536660877337),(1297,34088887427092),(1298,1531274456545533977),(1299,193521630584924),(1301,563003286044246076),(1307,34156213156237184021954608),(1311,3514697),(1328,153934379556884),(1329,12101519014403300991001),(1331,4503148070659668846165739286274198),(1334,1139543212379906212),(1335,67102172214685994126139542),(1344,229254349103124),(1345,436900847076155412),(1346,508960090381525012),(1353,954848893111279751),(1356,12839492374438441771036),(1369,138553901416509),(1381,1117015317564457119),(1387,1261054626988498963),(1399,1139547611097505976),(1411,21475860539),(1412,32040113316021723254480940),(1414,194065480204296),(1421,7932955736241568268447),(1426,1819512527466668073),(1428,8892375605650314944687),(1430,3394583752915957235732),(1432,3837202016899514548232),(1439,2150175605558518093897895155974188),(1442,77380144848956864352092305),(1443,175926021529617),(1451,153933305790481),(1473,21475328031),(1474,1744920),(1482,1116979029519540358),(1496,116561924366485),(1502,67103315980377507874783391),(1504,116561924366473),(1516,119688268305299409180672066),(1526,860288145685758111),(1532,1657386792527921199),(1535,14647012049144898576388),(1536,8855482117502895767718),(1537,1116978479696093205),(1539,68725181227028),(1544,1117016417277452433),(1546,70126220964835477874401430),(1559,187472437223453),(1561,2535563671855448907461402672087084),(1563,508939744919584785),(1564,8523220018653901873302),(1565,1265558228562255897),(1570,508960090515300369),(1577,136355549839465),(1578,9150648037628500541540),(1583,423381799843266607),(1586,1139540462795194525),(1608,116562259910788),(1610,1153060608063275196),(1619,76473450434700800018342033),(1628,136349105725449),(1635,193520556679197),(1636,21475221545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2684278 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x27dc3518bff029d 0x2a644ea87010df2 0x1b14364871f0de2 0xbe415682a904a2) (w 0x259c17d85b2801f 0x1b942f28127024a 0x3c4df808312c2 0x25c46c8c530762)) (q (w 0x23ac25f862b131e 0x60403486331136 0x23cc07a8385019a 0x2bc04a87f310fa) (w 0x23343da80630126 0x6c02e84d50002 0xad400e82ee801f 0x21f400780070f22))) (q (q (w 0x2bc04a87f300d2 0x135403188f30126 0x12040c08001119a 0x1e00d87b500ba) (w 0x6c410e83d31779 0x14ac0a18a6f064e 0x1ec03f400f8382 0x173404c83630b26)) (q (w 0x7c1618089001e 0x1e4443e846b13ce 0x7040ed803d11b2 0x1ed400088cd0a56) (w 0x1c47b835700ba 0x5e4005801b0386 0x1741ab87b501ea 0x3e00d800711ee)))) (q (q (q (w 0xc445d885750fc1 0x186c0ca809907a6 0x5c406b88670c2e 0xb34233847909a6) (w 0xf43c88c110112 0x50c2a88a6f0102 0xd5c240852b0382 0x23dc479885311b2)) (q (w 0x199c158887d0122 0x13540e1800f11e6 0x17407a8001119a 0x3e00d80070f6a) (w 0xd5c3c88c3b05dd 0x197421282fe803b 0x16cc37c877707c2 0xec462a401f86ae))) (q (q (w 0x18442f0801f0756 0x2c6c0cc837b04fa 0xcac1e282d502da 0x2244b1802500b6) (w 0x279c10980c5010a 0x14ac44d88eb0286 0xd44162846b0152 0x70400e80af0576)) (q (w 0x17d426a8001119a 0x1ed402e800711ee 0x21f4005800f0036 0x1ed407a81790036) (w 0x1c47b805d06ae 0xd1c3dd401d8036 0x7bc30b81950086 0x134c0b882bf0112))))) (q (q (q (q (w 0x21f460889e708f2 0x23461b88d90f22 0x135429581c10aa2 0x3d42408001119a) (w 0x23dc1ab87b500ba 0x7433388f3001e 0x3e005801b000e 0xd5c00780470fe5)) (q (w 0x1ed402e800711ee 0x26c0aa40078036 0x1a6c1ca839b029e 0x12c4466400f8dca) (w 0x1e00d80070002 0x3b41aa852b02f1 0x11a00ec7d30f6a 0x1e4465387f306aa))) (q (q (w 0x23dc2d9869b05de 0xd5425488af09da 0x1c00e87d30f6a 0x135400d8001119a) (w 0x3b41aa87b0803f 0xac400387d30f6a 0xf600d801f11e6 0x45c32a886b0355)) (q (w 0x15442338c110c56 0x8e44fc4043838a 0x11e40408b1b104a 0x2140fa86210c3a) (w 0x3440d9832b10ce 0x6e4175809d0132 0x23340e28a2306f6 0x3002022c87d0286)))) (q (q (q (w 0xd1c2a982d5182a 0x152c0228213012e 0x21f40a188d90086 0x10e3e98355119a) (w 0x11607683550949 0x1e44022804302f1 0x22bc2768c3711ee 0x1ed407683550952)) (q (w 0x2334003801d0fa6 0x7c47984d50002 0x2334258803d0036 0x8aa000c0010036) (w 0x1912003c3f5067e 0x6e3c88cb908ae 0xa1c19980cb0b4d 0x62c1cd886102aa))) (q (q (w 0xd540768395028e 0xae41b38272803b 0xb44f38531026a 0x2c0df85071392) (w 0x7c4f888f6803f 0x19ec06381250fe6 0x226c475824b0cda 0x1cac48987350dda)) (q (w 0x446688f3144e 0x21840aa803700ca 0x1aac00e87d30036 0x1cd437686a30d12) (w 0x23344798455144e 0x7e00088eb1136 0x2364471835f0655 0x1043f98055016e)))))) (q (q (q (q (q (w 0xd402f8153024e 0xb433d824a805b 0x21f400f80f101c6 0x1a24355801d0fa6) (w 0x289c39a86ed0d46 0x226c46688f308aa 0x22ba00ec00111d6 0x1cac499801d144a)) (q (w 0x23344798001144e 0x331c584401d8f6a 0x1cd40a383950a7a 0x1a8435189670dd6) (w 0x1aa200fc3550d36 0xdc03286970196 0x242400f814f02aa 0x23ac00080ed06aa))) (q (q (w 0x23343da87d31136 0xb64e48078803f 0x55414481250759 0x1bb43518399029e) (w 0x19bc1a980570e6a 0xd607383850a3a 0x8a428a8519167d 0x28ac4f4838306fe)) (q (w 0xd5c31d89b10ee2 0xd43f9802d11ee 0x226c47580010036 0xc6c1f0401b8bea) (w 0x1cb435189c116ae 0x32e43eb84570e6a 0x226c0cf802d0f22 0x2ffc0a9402d90fa)))) (q (q (q (w 0x26fc14483ad0d92 0x15c39a86ed0d46 0x147433783530696 0xb201ac0e7070a) (w 0x1e2016c50704d2 0x115c013879109f2 0x23dc334835713d2 0x38c01a87f3005a)) (q (w 0x400d80df01e2 0x17d4466889b11d6 0x7400f84bd10fa 0x18143f9401b8f6a) (w 0x15042238322803b 0x1a8c3758735004f 0xb638581550d42 0x226c475800100da))) (q (q (w 0xd600d88cd0f6a 0x14f201bcb0d0cdd 0x12c373872d004e 0x4283887d016e) (w 0x9e0cf889b11d6 0x1dc422386ed0645 0xd5c31d89e91456 0x23ac000802711ee)) (q (w 0x49c01040279136 0x1fcc33780370e6a 0x23ac000806d004e 0x7c01a80e31136) (w 0x7e00d88cd0f6a 0x3d4010c1af14c1 0x22bc00d8001004f 0xc5200dc7b5003e))))) (q (q (q (q (w 0x34443386210532 0xd60058260803f 0x7aa01bc00b06cd 0x2c0f9403d8016) (w 0x10e005822e8083 0x2fb2022c00b04b1 0x2c53340478016 0x13600584088097)) (q (w 0x9c202ac00b13cd 0x2c15e405d8016 0x1e600582c880d3 0xe4203dc00b047d) (w 0x25ac1ec400b8016 0x2a04372824b05c6 0x2a0434d815500be 0x23ac00084a9115e))) (q (q (w 0x3b4479801b1136 0x1fe3e983550f6a 0x152040c0530035 0x1e443f980310a56) (w 0x45408c37001e 0x3d400d889b11d6 0x254471400f8f6a 0x6c03f85010f6a)) (q (w 0x92c0f486428063 0x17c032867b0d66 0xd4c07a815515ae 0x3c01887f3035e) (w 0x226c475800110fa 0x1ed407a855711e6 0x6a007c07f0102 0x194096405f8952)))) (q (q (q (w 0x284c3768127024a 0x1fcc38c8385165a 0x3d41d88031091a 0x23ac000805f115e) (w 0x236447987b51136 0x2884457400f801e 0x19647b803180be 0x3e3da8001001e)) (q (w 0xbbc30a82c50f21 0x16cc279869b08be 0x172425488af0022 0xd043da801b0cc6) (w 0x1ed40008065001e 0x268203fc7d306aa 0x236404087b5185e 0x1fe00087d300fe))) (q (q (w 0x140425486630021 0x1ed400d800100ca 0x1ba008c07f001e 0x22bc07a83b1141a) (w 0x6c3da80010952 0x1fc00888d900ca 0x3e3da8001001e 0x3b402f8021115d)) (q (w 0x1ed400780010fa6 0x20407a80288023 0x6c00885010f6a 0x3e00788f30562) (w 0x3c2548063115d 0x3e008801b0a02 0x23dc3da80010061 0x7c0dc400f801e))))))) (q (q (q (q (q (q (w 0x150450c88ae8023 0x3c0a58001170a 0x23343e988f308aa 0x6c258800e8037) (w 0x14ec37283228037 0x286454086d30a7a 0xc74132401f81f2 0x6c010c00f10fa)) (q (w 0x12b4457401b91c6 0x23ac44d8001003e 0x3c00d88cd0fa6 0x7e01088e28037) (w 0x6e00784b10035 0x8656581b51049 0xa646c85c918c9 0x1fcc3c8851d1889))) (q (q (w 0x161a018c1bd038e 0x2b401b85f1192a 0x85402c80a30142 0xde0af8b95079e) (w 0x3c039823b10f9 0xdc00e405991c6 0x7625688af01be 0x238c00e816510f9)) (q (w 0x3c00d80310cda 0x233447980590002 0x21f40c388d8803b 0x22bc00e88f700fa) (w 0x2334471800f095a 0x4dc43e401d91e6 0x7600f800f003a 0x14c425383810099)))) (q (q (q (w 0x4c1d080ad0792 0x1cbc2f080068027 0x115403587d7146e 0x4a003c2b10b22) (w 0x1e4400d887d0cda 0x5a446c8553000e 0x447188cd11e6 0x402009c00f0266)) (q (w 0x1bb436189431382 0x1b2c3b8876b0a32 0x19dc074887d0c76 0x226c00988f706ae) (w 0x164422a801b11d6 0x1c3c884ad115e 0x3c0b488d90aa6 0x447188cd11e6))) (q (q (w 0x1c08587f2800f 0x1e00e88f3119a 0x21f2009c1330041 0x1c47188d90006) (w 0x3c00d84ad037a 0x7407d800e8007 0x22bc001801f919a 0xf82001c00f095a)) (q (w 0xeac22282750446 0x129c2b88615078a 0x11e40b885cd120e 0x2b2c412804d097e) (w 0x2d12010c2a511d6 0x8615280210b96 0x227420a899f00e9 0x1a416181770542))))) (q (q (q (q (w 0x172c234808b0c2a 0x841d4837b0026 0x14ec33487710d12 0x3a409981bd0c76) (w 0xa4c39586f91322 0x8843c8887d0af6 0x233433b80df06ae 0x6c25688af0002)) (q (w 0x164c2a988f7001e 0x22bc00f88d911c6 0x740078003095a 0x12b40074003800e) (w 0x5fc64885588027 0xa459481890086 0x21f40fe8a6d0b92 0x15c47b83490bc2))) (q (q (w 0x14741c2897901ce 0x264446c85530b26 0x4c457801f11b2 0x2334471801b0002) (w 0x12c400187f3000e 0x1e0438003801e 0x143d680f51509 0x14000800711c2)) (q (w 0x12bc00288c50006 0x50c00840078006 0xc2598006801f 0x15c420d8bc0800f) (w 0xb042e681ef0492 0x34c461401184a6 0x287417288e48027 0x1443a88a7063e)))) (q (q (q (w 0x25940b1401b8956 0x6c4518279095e 0x143d684af0956 0x229c07a802c803b) (w 0x140e7806d1122 0x86255801d003f 0x8425780271145 0x143d6801d0956)) (q (w 0x35400d8016803b 0x6e2558002802f 0xc003801f002d 0x4a00fc01b0002) (w 0x7400f801b095e 0x40018007002e 0x12cc00180050f5a 0xe45f80018006))) (q (q (w 0x82a003c4e90a1d 0x182000c0030002 0xc6c1f140039392 0x208c291401382a6) (w 0x6e0238b1a802f 0xe3200ec13d0655 0x280406e830f041a 0x6200fc2d508f6)) (q (w 0xcc43e4021826e 0xaa013c8e30002 0x82014c001019e 0x122010c0010222) (w 0x64c120824500ba 0x82a015c0010422 0x922016c0270956 0x40ab40318c16)))))) (q (q (q (q (q (w 0x10e000815a806f 0x612024c00102d5 0x40c7404d8002 0x166000810880af) (w 0x46202ec001021d 0x40d3405f8002 0x18e00081d280c3 0x4e2032c00103ad)) (q (w 0x40ec40698002 0x1be00081e080d7 0x7c201ec0010079 0x40b040738002) (w 0x106000804080eb 0x7fa03ec00103f1 0x40d4407f8002 0x20e00081308103))) (q (q (w 0x862042c001040d 0x411640878002 0x22e00082328113 0x9da022c0010089) (w 0x40fb408d8002 0x24e000827e8123 0x97a04ac0010529 0x401940978002)) (q (w 0x26600082b28067 0x6203cc00100f1 0x408240198002 0x276000821a8137) (w 0x5ea04fc0010335 0x408640a18002 0x29e00082a2814b 0x6b2054c0010225)))) (q (q (q (w 0x410040ad8002 0x2c600082fc815f 0x64a059c0010321 0x411840b58002) (w 0x2ee000813e816f 0x89a05ec0010521 0x408140bf8002 0x31600081588183)) (q (w 0xe72063c0010675 0x40b940c98002 0x600080aa8197 0x17ac05183cd0885) (w 0x2a419540a38a5a 0xa633280288153 0x12ea03bc07706c9 0x89447b40ab805a))) (q (q (w 0x33e22488d4819b 0xaa068c2b1137d 0x1e9404e80d38682 0x2f4056802d115a) (w 0x2760ea80b5017e 0xdc400583410f65 0x18dc020820d05b6 0x2f405a80ad00c2)) (q (w 0x83400540d783aa 0x22c406ec3410082 0x2b4030802d115a 0x38e0ea80bd016a) (w 0x18447980dd11ed 0x75405e80b5015a 0x50c34a83b481bb 0x4401a833500d2))))) (q (q (q (q (w 0xf447a88cf0faa 0xce4005820d0082 0x18401680dd095e 0x2f405a80ad0066) (w 0xb6c07180d703aa 0x22c05d832a81af 0x22e0ea80b5015a 0x2b43da88f301a6)) (q (w 0x24a05dc1d5017a 0xce4015808b180e 0x2f4056809d0176 0x75405a80bf01be) (w 0xb4453408b81ae 0x31a049c1d50066 0x47401780230062 0xd419a8069027a))) (q (q (w 0xf401380750022 0xb41a0800b041a 0x2f4056803300c2 0x22c0a580b5017e) (w 0x19ac03a401183aa 0x18cc00888f30672 0x9a008c1d501ae 0x2aa008c011095e)) (q (w 0xbe04580110296 0x184043809b0655 0xc60ea80b5017e 0xe2008c011117d) (w 0xce4014802b014e 0x35c049802f0022 0x2fc06f80bd015a 0x19aa008c1d5016a)))) (q (q (q (w 0x1d4005820d0082 0x8c03d40298672 0x83403e830d127e 0x2b403088f70082) (w 0x75405a80bf017a 0x233400387d28047 0x4405e83490046 0xa40ea80c90062)) (q (w 0x2d405e80ad00c2 0x1e0ea80110bea 0xdec1c2826d061d 0x1c25788e28023) (w 0x1e16d81d50066 0x75401380330509 0x2a4c04280468047 0x12cc0ea802d0f2a))) (q (q (w 0x24404c807d043a 0x2392014c30300d2 0x754050803315de 0x75401988e1004e) (w 0x73c13388c48057 0xac44880070046 0xae0ea80330126 0x11c10e80851525)) (q (w 0x1ac034809900fa 0x1c019802d0286 0xb63f581d50142 0xcc011814b0056) (w 0x9c25781d5004e 0xcc46280070216 0xa4003402383aa 0x75401380a10066)))))))) (q (q (q (q (q (q (w 0x52c01640078046 0x9c0198023000e 0xb6c01384af03aa 0x17c0598042800f) (w 0xcac02c80908047 0x2d40648023127e 0x22bc01087b50102 0x22fc003887d00c2)) (q (w 0x16409e80908043 0x2d406480230656 0x84466402380c2 0x57423c817c8043) (w 0x129c02782550ee6 0x1e4032832b0406 0x304048804100ba 0x27c00080b70132))) (q (q (w 0x1240234027800e 0x50c03f830f0656 0xa606480b500c2 0x6609b80a50031) (w 0xae04a806f0655 0xb63da80cb11c5 0x2a0a00cc0190f69 0x9c048851301be)) (q (w 0x81409b809f0c6e 0xb400c87d309c6 0x63da800106f6 0x23dc28e855d0db9) (w 0x2364014802b0fe6 0x6600380c9016a 0x238a008c0610021 0x1fcc0a180990426)))) (q (q (q (w 0x643e983b50a3a 0x23340008081016a 0x22fc003802110fa 0xcac05980568003) (w 0x26c0544019814e 0x244059801c8043 0x30c064802100e6 0xb6c000800510ea)) (q (w 0x229402887c8803b 0x130431d4027800e 0x9c07b8ab30f96 0x1c401d800501aa) (w 0x7400084ab0966 0x1446280010416 0x36c00040278002 0xb6000820b0046))) (q (q (w 0xbe003800511a1 0x23843e58971114d 0xbc06182e5000a 0x740008027005a) (w 0x760008005118a 0x12cc00380810f59 0x76000801d000a 0xfb41a7894b01c1)) (q (w 0x9e27584dd1866 0x4002801d1189 0x16258800185b6 0x76046838f0405) (w 0xb600383d10001 0x1ed2001c5010005 0x416d8005095e 0x1141098986800b))))) (q (q (q (q (w 0xcac23d813d1402 0x2d406480c50106 0x102017c00700c2 0x2bc017801b041a) (w 0x36200dc061018a 0x238a018c14b1806 0x10445783b1002a 0x12bc43e802f0046)) (q (w 0x14dc0668663005a 0x37c00e40158002 0x25c1d8806d046a 0x2c42578089115e) (w 0x198c254850100c6 0xc4457401d800e 0xc625484af005a 0x14dc066802d003a))) (q (q (w 0xc200ec001002a 0x33400a801d0006 0xe00280010a6e 0x91c10980250015) (w 0x2d406488e30082 0x21f4030858f005e 0xb6c0018589095e 0xb40008537019a)) (q (w 0x2e1d88a128007 0x2d449f801f0655 0x1f200ac0c90042 0xd2401e83951216) (w 0x2cc03b80571972 0x3240088021002a 0x200a00ec001016a 0x19e45a3401f8896)))) (q (q (q (w 0x7c0f240218762 0x1b9c14689231382 0xc645a381670dc6 0x7e1c2802d055e) (w 0x7c0798521002d 0x429b80670bd2 0x200a00fc385000a 0x248c4e0865d084e)) (q (w 0x1b2458386e30dce 0x1b40938bff004e 0x3fa012c3850b82 0xd6434c82ff084e) (w 0x9e01683b102a6 0x945ec82a718bd 0x1b4016802717fe 0x5c1ac4025870a))) (q (q (w 0x3cc012852105fe 0x1374275801f01b2 0x1b444d80010a6e 0xb42e083b1000a) (w 0x2cc41468166802f 0x2ffc33d86c9164a 0x3cc1a68385024e 0x332200fca1301ca)) (q (w 0x2ffc4e886c90dca 0xe144d8834f0b82 0x1a6c24a845c804b 0x147c012815306b2) (w 0xd3c079801f0a42 0x5c4d88a130042 0x429b85c1070a 0xec4002806d1136)))))) (q (q (q (q (q (w 0x12a4457801d005a 0x73c00180050002 0x14a00bc7f310fa 0x7e00085c309da) (w 0x22bc60184ed0015 0x1f4a005c7d30296 0xc3f98017003e 0xcaa00bc001095e)) (q (w 0x65c0ce80a3011e 0x238c61c803d0096 0x70403080d901be 0x50c29584d50002) (w 0xa403f84a9115e 0xfc34b401f8002 0x65a010c31900ce 0x1e440d8805509fe))) (q (q (w 0x14ac4d883490042 0xa40e0819f1136 0x132010c00110fa 0xcac01e804b006e) (w 0x2c6c00789f3042e 0x3cc072802106f6 0xec400f8a1301be 0x1fc0e0802900da)) (q (w 0x22bc0a180610a56 0x3e43e80010952 0x1dc405a86a314c1 0x13b44d8863b0022) (w 0x1f4c601835d003f 0x21f425488af001e 0x5c25780010296 0xb400180050002)))) (q (q (q (w 0x21f42c7801c801f 0x5e016800f000a 0x5c2c7802910f9 0x7a007c00f005a) (w 0x21f425488af1806 0x400787d306ba 0x12bc00180050296 0xe07782db0002)) (q (w 0xbc00d83491705 0x1a8451f8012801f 0x8dc36080f301ca 0x82403687130762) (w 0xdec2548b1b115e 0xac406883990fe6 0x14001800f0e8a 0x226c46c887d00c2))) (q (q (w 0x1c0008537019a 0x2cc02d807a801f 0xc34091893f029a 0x1043e9820d00fa) (w 0x8c017802b115e 0x4e03080b50192 0x298a00bc4a90001 0x29841d889bb0292)) (q (w 0x1c46c8017115e 0x1d141588713019e 0x276c34387570026 0x3c37386e91382) (w 0xc0008537019a 0x3e003887d000a 0xa400a80090031 0x95c1a4835d0fa6))))) (q (q (q (w 0x17d405a80c90022 0x1c00188d90b72 0x22bc5fc800c8013 0x1ba425489130eae) (w 0x226c00080d10dca 0xac431c85c10e8a 0xc46c85b90012 0x70431f400d800e)) (q (w 0x22bc00580b9099a 0x343f984a90a56 0x23642dc800900da 0x73c00786330cce) (w 0xc2fa800110fa 0x42578007000a 0x5b6 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h59 h63 h64 h108 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2684278 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3986 u27 27),(R u1 Z10 1),(R u1 Z10 1)⟩,Z931,Z1905,Z2887⟩,⟨⟨(R Z270 u5 5),Z4081,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1128,Z2117,Z3331⟩,⟨Z486,Z1372,Z2371,Z3660⟩,⟨Z671,(R u32 Z1561 32),(R Z2642 u123 123),Z3900⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4006,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1002,Z1958,(R u121 Z2944 121)⟩,⟨⟨Z343,(R Z4114 u43 43),Z343,Z343⟩,(R u85 Z1171 85),(R u108 Z2203 108),Z3437⟩,⟨Z511,Z1430,(R u63 Z2402 63),Z3747⟩,⟨(R Z747 u16 16),(R u37 (R u1 Z1672 1) 37),Z2686,Z3926⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4026,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1037,(R u101 Z2000 101),Z3186⟩,⟨⟨Z403,(R Z4131 u43 43),Z403,Z403⟩,Z1221,(R u37 Z2278 37),Z3514⟩,⟨Z556,(R u85 Z1488 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3810⟩,⟨Z807,(R Z1760 u100 100),Z2771,(R Z3945 u27 27)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4045,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 (R Z1075 u69 69) 85),Z2046,Z3302⟩,⟨⟨Z460,(R Z4150 u51 51),Z460,Z460⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2341,Z3613⟩,⟨(R u108 Z610 108),Z1525,(R (R Z2565 u49 49) u58 58),Z3861⟩,⟨Z896,(R (R u36 Z1840 36) u44 44),Z2806,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,(R u37 Z1911 37),Z2894⟩,⟨⟨Z287,Z4085,Z287,Z287⟩,(R u21 Z1133 21),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3339⟩,⟨Z495,Z1381,Z2375,Z3666⟩,⟨(R Z692 u16 16),Z1596,Z2647,(R Z3908 u43 43)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4010,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1013 u28 28),(R u37 Z1969 37),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z353,Z4118,Z353,Z353⟩,(R u32 Z1191 32),(R u108 Z2250 108),Z3454⟩,⟨(R (R Z538 u27 27) u43 43),(R Z1441 u96 96),Z2413,Z3758⟩,⟨Z756,(R u101 (R u65 Z1704 65) 101),(R Z2699 u100 100),Z3931⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4030,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1041,(R u36 Z2017 36),Z3193⟩,⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1230 u96 96),(R u101 Z2310 101),Z3521⟩,⟨Z561,Z1500,(R u108 Z2474 108),Z3820⟩,⟨Z818,Z1808,Z2790,Z3953⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4051 u27 27),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1080 21),Z2053,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z469,Z4155,Z469,Z469⟩,Z1315,Z2345,Z3617⟩,⟨(R Z639 u5 5),Z1543,(R Z2588 u122 122),Z3875⟩,⟨Z906,(R u37 Z1873 37),(R Z2829 u51 51),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3998 u43 43),(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R u101 Z1934 101),Z2908⟩,⟨⟨Z293,(R Z4089 u51 51),Z293,Z293⟩,(R u85 Z1157 85),(R u108 Z2145 108),Z3412⟩,⟨Z501,(R Z1391 u123 123),Z2380,Z3708⟩,⟨Z717,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u36 Z2666 36),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4014,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1017,(R u101 Z1985 101),(R Z3155 u127 127)⟩,⟨⟨Z388,Z4122,Z388,Z388⟩,(R u32 Z1200 32),(R u108 Z2256 108),Z3491⟩,⟨Z544,(R u21 Z1455 21),Z2426,Z3762⟩,⟨Z771,(R u36 Z1726 36),(R u101 (R u85 Z2742 85) 101),Z3935⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2023 36),(R Z3205 u122 122)⟩,⟨⟨(R u65 Z441 65),(R Z4141 u51 51),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1271 121),(R u101 Z2322 101),Z3546⟩,⟨(R (R Z589 u28 28) u44 44),Z1507,Z2485,Z3826⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1813 u100 100),Z2794,Z3957⟩⟩,⟨⟨⟨Z173,(R Z4056 u27 27),Z173,Z173⟩,(R u85 Z1104 85),(R Z2062 u100 100),Z3318⟩,⟨⟨Z473,Z4159,Z473,Z473⟩,Z1328,Z2354,Z3644⟩,⟨Z648,(R Z1547 u96 96),(R Z2593 u122 122),Z3879⟩,⟨Z923,(R u101 Z1890 101),(R Z2856 u127 127),Z3977⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4002,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z982,(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨Z331,Z4096,Z331,Z331⟩,(R u85 Z1167 85),(R Z2168 u122 122),Z3432⟩,⟨Z505,Z1423,(R u63 Z2390 63),Z3715⟩,⟨Z721,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2678,Z3921⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4021,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1024,(R u101 Z1996 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z396,(R Z4127 u43 43),Z396,Z396⟩,Z1214,(R u108 Z2268 108),Z3506⟩,⟨Z550,(R u85 Z1481 85),Z2437,Z3778⟩,⟨Z775,Z1756,Z2764,Z3940⟩⟩,⟨⟨⟨Z139,Z4041,Z139,Z139⟩,(R u85 Z1065 85),(R u36 Z2030 36),(R Z3210 u122 122)⟩,⟨⟨(R u65 Z449 65),(R Z4145 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1282,Z2332,Z3569⟩,⟨(R u108 Z598 108),(R u32 Z1514 32),Z2554,Z3830⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1830 36),Z2799,Z3962⟩⟩,⟨⟨⟨Z181,(R Z4060 u27 27),Z181,Z181⟩,(R u85 Z1109 85),(R u121 Z2102 121),Z3323⟩,⟨Z478,(R Z1339 u122 122),Z2362,Z3653⟩,⟨Z660,(R Z1552 u96 96),Z2633,Z3886⟩,⟨Z927,(R u101 Z1895 101),(R Z2881 u64 64),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3989,(R u1 Z15 1),(R u1 Z15 1)⟩,Z932,(R u37 Z1907 37),Z2888⟩,⟨⟨Z284,Z4082,Z284,Z284⟩,Z1129,Z2135,Z3333⟩,⟨Z488,Z1373,Z2372,Z3661⟩,⟨Z677,(R u63 (R u32 Z1562 32) 63),(R Z2644 u123 123),Z3901⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4007,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1008,(R u37 Z1959 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z344,Z4115,Z344,Z344⟩,Z1180,(R u108 Z2205 108),Z3439⟩,⟨Z512,Z1435,(R Z2404 u43 43),Z3749⟩,⟨(R Z748 u16 16),(R u101 (R u65 Z1692 65) 101),Z2688,Z3927⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4027 u51 51),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,Z2009,Z3187⟩,⟨⟨Z404,Z4133,Z404,Z404⟩,Z1224,(R u37 Z2285 37),Z3515⟩,⟨Z557,(R u85 Z1490 85),(R u108 Z2462 108),Z3813⟩,⟨Z808,(R Z1761 u100 100),Z2776,Z3950⟩⟩,⟨⟨⟨Z155,Z4046,Z155,Z155⟩,Z1076,Z2047,Z3304⟩,⟨⟨Z462,(R (R Z4151 u51 51) u60 60),Z462,Z462⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2342,Z3614⟩,⟨(R u108 Z611 108),Z1532,(R Z2567 u58 58),Z3866⟩,⟨Z898,(R (R u36 Z1842 36) u44 44),(R u63 Z2814 63),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3995,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z962 u27 27) u51 51),(R u37 Z1913 37),Z2900⟩,⟨⟨Z288,Z4086,Z288,Z288⟩,(R u21 Z1140 21),(R (R Z2142 u41 41) u58 58),Z3378⟩,⟨Z496,Z1384,Z2376,Z3668⟩,⟨(R Z694 u16 16),(R (R Z1601 u96 96) u127 127),(R u36 Z2659 36),Z3909⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4011 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1014 u28 28),(R u37 Z1970 37),(R u121 Z3137 121)⟩,⟨⟨(R Z378 u16 16),Z4119,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u32 Z1193 32),(R u108 Z2252 108),Z3458⟩,⟨Z539,(R Z1442 u96 96),Z2415,Z3759⟩,⟨Z761,Z1712,(R u37 (R u21 Z2710 21) 37),Z3932⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4031 u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1044 21),(R u36 Z2018 36),Z3198⟩,⟨⟨(R u1 Z417 1),Z4137,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1232 u96 96),(R u101 Z2311 101),Z3522⟩,⟨Z565,(R u32 Z1501 32),(R u108 Z2478 108),Z3823⟩,⟨(R Z826 u96 96),Z1809,Z2791,(R Z3954 u51 51)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4052 u27 27),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1081 21),Z2057,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z470,(R Z4156 u60 60),Z470,Z470⟩,Z1316,Z2346,Z3618⟩,⟨(R Z643 u5 5),Z1544,(R Z2589 u122 122),Z3876⟩,⟨Z920,(R u37 Z1879 37),Z2838,(R Z3974 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3999,(R u65 Z27 65),(R u65 Z27 65)⟩,Z971,(R u101 Z1935 101),Z2910⟩,⟨⟨(R Z298 u69 69),(R Z4090 u51 51),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1158 85),(R u108 Z2154 108),Z3417⟩,⟨Z502,(R Z1392 u123 123),Z2382,Z3710⟩,⟨Z718,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2674,Z3918⟩⟩,⟨⟨⟨Z87,Z4017,Z87,Z87⟩,Z1019,(R u101 Z1987 101),Z3158⟩,⟨⟨Z389,(R Z4124 u43 43),Z389,Z389⟩,Z1201,(R u108 Z2259 108),Z3495⟩,⟨Z545,(R u21 Z1461 21),(R Z2429 u127 127),Z3763⟩,⟨Z772,(R u36 Z1727 36),(R u101 (R u85 Z2745 85) 101),Z3936⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4037,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),Z2025,(R Z3206 u122 122)⟩,⟨⟨(R u65 Z443 65),Z4142,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1274 121),Z2325,Z3564⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u32 Z1511 32),(R u121 Z2516 121),Z3827⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1814 u100 100),Z2795,(R Z3958 u60 60)⟩⟩,⟨⟨⟨Z175,(R Z4057 u27 27),Z175,Z175⟩,(R u85 Z1106 85),(R u121 Z2093 121),Z3319⟩,⟨⟨Z474,(R Z4162 u60 60),Z474,Z474⟩,(R Z1336 u122 122),Z2358,Z3645⟩,⟨Z650,(R Z1548 u96 96),Z2626,Z3880⟩,⟨Z924,(R u101 Z1891 101),(R Z2858 u127 127),(R Z3978 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4003 u51 51),(R u1 Z37 1),(R u1 Z37 1)⟩,Z983,(R u101 Z1939 101),(R u121 Z2941 121)⟩,⟨⟨Z333,(R Z4097 u60 60),Z333,Z333⟩,(R u85 Z1168 85),(R u108 Z2198 108),Z3433⟩,⟨Z506,Z1424,Z2391,Z3733⟩,⟨Z722,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2680,Z3922⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4023,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1029,(R u101 Z1997 101),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z400,(R Z4128 u43 43),Z400,Z400⟩,Z1215,(R u108 (R Z2271 u100 100) 108),Z3509⟩,⟨Z551,(R u85 Z1482 85),(R (R Z2456 u44 44) u64 64),Z3780⟩,⟨Z776,Z1757,Z2765,Z3941⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,(R u85 Z1066 85),Z2031,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z450 65),Z4146,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,Z2333,Z3570⟩,⟨(R u108 Z600 108),(R u32 Z1515 32),Z2560,Z3831⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1831 36),Z2802,Z3963⟩⟩,⟨⟨⟨Z184,(R Z4061 u27 27),Z184,Z184⟩,(R u85 Z1110 85),(R u121 Z2106 121),Z3325⟩,⟨Z479,(R Z1340 u122 122),Z2365,Z3654⟩,⟨(R Z668 u69 69),Z1553,Z2636,Z3895⟩,⟨Z928,(R u101 Z1896 101),(R Z2883 u64 64),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z933,(R u37 Z1908 37),Z2889⟩,⟨⟨Z285,(R Z4083 u43 43),Z285,Z285⟩,(R u21 Z1130 21),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3335⟩,⟨Z491,Z1375,Z2373,Z3663⟩,⟨Z678,(R u63 (R u32 Z1563 32) 63),(R Z2645 u123 123),(R Z3902 u27 27)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4008,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1010 u28 28),(R u37 Z1960 37),(R u108 Z3095 108)⟩,⟨⟨(R Z349 u69 69),Z4116,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1182,Z2214,Z3447⟩,⟨Z513,Z1436,Z2409,Z3752⟩,⟨Z752,(R u101 (R u65 Z1698 65) 101),Z2691,Z3929⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1039,Z2011,Z3188⟩,⟨⟨Z405,(R Z4134 u51 51),Z405,Z405⟩,Z1227,(R (R Z2299 u41 41) u61 61),Z3517⟩,⟨Z558,(R u85 Z1493 85),(R u108 Z2467 108),Z3816⟩,⟨Z812,Z1765,Z2777,(R Z3951 u43 43)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4047 u60 60),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1077 21),Z2051,Z3307⟩,⟨⟨Z463,(R Z4152 u51 51),Z463,Z463⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2343,Z3615⟩,⟨Z612,Z1533,Z2580,Z3868⟩,⟨Z899,(R (R u36 Z1843 36) u44 44),(R u63 Z2815 63),(R Z3971 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3996,(R u65 Z23 65),(R u65 Z23 65)⟩,Z967,(R u101 Z1932 101),Z2906⟩,⟨⟨Z289,Z4087,Z289,Z289⟩,(R u21 Z1142 21),(R (R Z2143 u44 44) u58 58),Z3384⟩,⟨Z497,(R Z1389 u123 123),Z2377,Z3670⟩,⟨Z705,(R (R Z1603 u96 96) u127 127),Z2660,Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4012 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1015 u28 28),(R u37 Z1971 37),(R u121 Z3138 121)⟩,⟨⟨Z384,Z4120,Z384,Z384⟩,(R u32 Z1197 32),(R u108 Z2253 108),Z3460⟩,⟨Z541,(R Z1445 u96 96),Z2417,Z3760⟩,⟨Z762,(R u36 Z1723 36),(R u37 (R u21 Z2716 21) 37),(R Z3933 u51 51)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4032,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1046 21),Z2019,Z3199⟩,⟨⟨(R u65 Z434 65),(R Z4138 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1265 121),(R u101 Z2317 101),Z3524⟩,⟨(R (R Z586 u16 16) u28 28),(R u32 Z1503 32),(R u108 Z2479 108),Z3824⟩,⟨(R Z829 u96 96),Z1810,Z2792,Z3955⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4054 u27 27),(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1085 21),(R Z2058 u100 100),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z471,(R Z4157 u60 60),Z471,Z471⟩,Z1319,Z2348,Z3619⟩,⟨Z645,Z1545,(R Z2591 u122 122),Z3877⟩,⟨Z921,(R u37 (R Z1888 u5 5) 37),Z2839,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,Z972,(R u101 Z1936 101),Z2911⟩,⟨⟨Z300,Z4093,Z300,Z300⟩,(R u85 Z1159 85),(R u108 Z2156 108),Z3425⟩,⟨Z503,(R Z1393 u123 123),(R u63 Z2385 63),Z3712⟩,⟨Z719,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2675,Z3919⟩⟩,⟨⟨⟨Z88,(R Z4018 u27 27),Z88,Z88⟩,Z1020,(R u101 Z1988 101),Z3178⟩,⟨⟨Z391,(R Z4125 u43 43),Z391,Z391⟩,(R u32 Z1202 32),(R u108 Z2261 108),Z3500⟩,⟨Z546,(R u85 Z1475 85),(R Z2432 u127 127),Z3764⟩,⟨Z773,(R u36 Z1728 36),(R u101 (R u85 Z2746 85) 101),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4039,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),(R u36 Z2028 36),(R Z3207 u122 122)⟩,⟨⟨(R u65 Z446 65),Z4143,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1277 121),Z2329,Z3566⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u32 Z1512 32),Z2537,Z3828⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1819 36),Z2796,Z3959⟩⟩,⟨⟨⟨Z178,(R (R Z4058 u27 27) u51 51),Z178,Z178⟩,(R u85 Z1107 85),(R u121 Z2096 121),Z3321⟩,⟨⟨Z475,Z4163,Z475,Z475⟩,(R Z1337 u122 122),Z2359,Z3649⟩,⟨Z651,(R Z1549 u96 96),Z2630,Z3881⟩,⟨Z925,(R u101 Z1892 101),Z2859,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4004 u51 51),(R u1 Z39 1),(R u1 Z39 1)⟩,Z985,(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨⟨Z334,(R Z4098 u60 60),Z334,Z334⟩,(R u85 Z1169 85),(R u108 Z2200 108),Z3434⟩,⟨Z507,Z1428,(R u63 Z2392 63),Z3742⟩,⟨Z723,Z1659,Z2682,Z3923⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4024 u43 43),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1032,(R u101 Z1998 101),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z401,(R Z4129 u43 43),Z401,Z401⟩,Z1218,(R u108 (R Z2275 u100 100) 108),Z3510⟩,⟨Z554,(R u85 Z1484 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3782⟩,⟨Z804,Z1758,Z2766,Z3943⟩⟩,⟨⟨⟨Z149,(R Z4043 u51 51),Z149,Z149⟩,(R u85 Z1068 85),Z2035,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z455,(R Z4148 u51 51),Z455,Z455⟩,Z1305,Z2335,Z3598⟩,⟨(R u108 Z604 108),(R u32 Z1516 32),(R (R Z2562 u49 49) u58 58),Z3832⟩,⟨Z883,(R u36 Z1837 36),Z2803,Z3964⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4062 u27 27) u60 60),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1111 85),(R u121 Z2109 121),Z3327⟩,⟨Z481,Z1369,Z2369,Z3656⟩,⟨(R Z669 u69 69),(R u32 Z1556 32),Z2639,Z3896⟩,⟨Z929,(R u101 Z1898 101),(R Z2884 u64 64),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3991,(R u65 Z19 65),(R u65 Z19 65)⟩,Z934,(R u37 Z1910 37),Z2893⟩,⟨⟨Z286,(R Z4084 u43 43),Z286,Z286⟩,(R u21 Z1131 21),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3337⟩,⟨Z492,Z1378,Z2374,Z3665⟩,⟨Z681,Z1591,(R Z2646 u123 123),Z3907⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4009,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1011 u28 28),(R u37 Z1961 37),(R u108 Z3097 108)⟩,⟨⟨(R Z352 u69 69),(R Z4117 u51 51),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1187 32),(R Z2222 u123 123),Z3449⟩,⟨Z517,Z1440,Z2412,Z3756⟩,⟨Z753,(R u101 (R u65 Z1703 65) 101),(R Z2698 u100 100),(R Z3930 u43 43)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4029,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1040,(R u36 Z2016 36),Z3192⟩,⟨⟨Z406,Z4135,Z406,Z406⟩,(R Z1229 u96 96),(R u101 Z2307 101),Z3519⟩,⟨Z560,Z1496,(R u108 Z2472 108),Z3817⟩,⟨Z814,(R (R Z1791 u43 43) u51 51),Z2778,Z3952⟩⟩,⟨⟨⟨Z158,Z4048,Z158,Z158⟩,(R u21 Z1078 21),Z2052,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z465,Z4154,Z465,Z465⟩,(R (R Z1314 u28 28) u58 58),Z2344,Z3616⟩,⟨Z618,Z1536,Z2586,Z3874⟩,⟨Z903,(R (R u36 Z1844 36) u44 44),(R u63 Z2826 63),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3997 u43 43),(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R u101 Z1933 101),Z2907⟩,⟨⟨Z290,Z4088,Z290,Z290⟩,(R u85 Z1156 85),(R u108 Z2144 108),Z3395⟩,⟨Z499,(R Z1390 u123 123),Z2379,Z3689⟩,⟨Z708,(R u32 Z1608 32),(R u36 Z2663 36),Z3914⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4013,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1016,(R u37 Z1972 37),(R u121 Z3150 121)⟩,⟨⟨Z387,(R Z4121 u60 60),Z387,Z387⟩,(R u32 Z1199 32),(R u108 Z2255 108),Z3467⟩,⟨Z543,(R Z1446 u96 96),Z2421,Z3761⟩,⟨Z764,(R u36 Z1724 36),(R u101 (R u85 Z2736 85) 101),Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4034 u27 27),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1050 21),(R u36 Z2022 36),Z3200⟩,⟨⟨(R u65 Z437 65),Z4139,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1268 121),(R u101 Z2320 101),Z3525⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u32 Z1504 32),(R u108 Z2480 108),Z3825⟩,⟨Z830,Z1811,Z2793,Z3956⟩⟩,⟨⟨⟨Z172,(R (R Z4055 u27 27) u43 43),Z172,Z172⟩,(R u85 Z1103 85),(R Z2059 u100 100),Z3317⟩,⟨⟨Z472,Z4158,Z472,Z472⟩,Z1325,Z2353,Z3620⟩,⟨Z647,Z1546,(R Z2592 u122 122),Z3878⟩,⟨Z922,(R u101 Z1889 101),Z2851,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4001,(R u65 Z32 65),(R u65 Z32 65)⟩,Z980,(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨(R Z323 u5 5),Z4095,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1166 85),(R u108 Z2158 108),Z3427⟩,⟨Z504,Z1422,Z2386,Z3713⟩,⟨Z720,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2677,Z3920⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4020,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1021,(R u101 Z1995 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z393,(R (R Z4126 u43 43) u51 51),Z393,Z393⟩,Z1205,(R u108 Z2265 108),Z3501⟩,⟨Z548,(R u85 Z1478 85),Z2435,Z3776⟩,⟨Z774,Z1755,Z2753,Z3938⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4040 u43 43),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1064 85),(R u36 Z2029 36),(R Z3209 u122 122)⟩,⟨⟨(R u65 Z447 65),Z4144,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1280 121),Z2330,Z3568⟩,⟨(R u108 Z595 108),(R u32 Z1513 32),Z2541,Z3829⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1822 36),Z2797,Z3961⟩⟩,⟨⟨⟨Z179,(R Z4059 u27 27),Z179,Z179⟩,(R u85 Z1108 85),(R u121 Z2100 121),Z3322⟩,⟨⟨Z476,(R Z4165 u60 60),Z476,Z476⟩,(R Z1338 u122 122),Z2361,Z3651⟩,⟨Z656,(R Z1550 u96 96),Z2632,Z3882⟩,⟨Z926,(R u101 Z1894 101),(R Z2880 u64 64),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4005,(R u1 Z44 1),(R u1 Z44 1)⟩,Z989,Z1957,(R u121 Z2943 121)⟩,⟨⟨Z335,Z4099,Z335,Z335⟩,(R u85 Z1170 85),(R u108 Z2201 108),Z3436⟩,⟨Z509,Z1429,(R u63 Z2398 63),Z3746⟩,⟨Z724,(R u37 (R u1 Z1666 1) 37),Z2684,(R Z3924 u27 27)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4025,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1036,(R u101 Z1999 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z402,(R (R Z4130 u43 43) u60 60),Z402,Z402⟩,Z1220,Z2276,Z3512⟩,⟨Z555,(R u85 Z1487 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3783⟩,⟨Z805,(R Z1759 u100 100),Z2770,Z3944⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4044,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1069 85),Z2045,Z3301⟩,⟨⟨Z459,(R Z4149 u51 51),Z459,Z459⟩,(R (R Z1309 u25 25) u28 28),Z2340,Z3602⟩,⟨(R u108 Z606 108),Z1519,(R (R Z2563 u49 49) u58 58),Z3854⟩,⟨Z894,(R (R u36 Z1839 36) u44 44),Z2804,(R Z3965 u27 27)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4063 u27 27),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1112 85),Z2112,Z3328⟩,⟨Z484,Z1370,Z2370,Z3658⟩,⟨(R Z670 u69 69),(R u63 (R u32 Z1557 32) 63),(R Z2641 u123 123),Z3897⟩,⟨Z930,(R u101 (R Z1904 u69 69) 101),(R Z2885 u64 64),(R Z3985 u27 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
