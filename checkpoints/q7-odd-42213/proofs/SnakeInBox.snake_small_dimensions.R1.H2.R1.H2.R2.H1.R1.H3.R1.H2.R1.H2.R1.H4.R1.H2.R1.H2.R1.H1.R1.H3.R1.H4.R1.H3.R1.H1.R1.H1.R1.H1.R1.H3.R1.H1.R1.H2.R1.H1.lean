import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2739505 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 14765670548) (lf 141838207991812) (lf 141838207991812)) (node (lf 118209782161559) (lf 1071984270166769830) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226791) (lf 3514795) (lf 12819226791) (lf 12819226791)) (node (lf 56630687899719) (lf 131951865233436) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 10134560903) (lf 1810525) (lf 10134560903) (lf 10134560903)) (node (lf 17044376608787) (lf 16175145129) (lf 17044376608787) (lf 17044376608787)) (node (lf 103366442500260) (lf 3244331) (lf 103366442500260) (lf 103366442500260)) (node (lf 114912455614601) (lf 1753174) (lf 114912455614601) (lf 114912455614601))) (node (node (lf 110511187370119) (lf 123710025162959) (lf 110511187370119) (lf 110511187370119)) (node (lf 56628540203047) (lf 132507057856689) (lf 56628540203047) (lf 56628540203047)) (node (lf 12416639145) (lf 3490121) (lf 12416639145) (lf 12416639145)) (lf 15906480325)) (node (node (lf 1220741) (lf 141302345474257) (lf 1220741) (lf 1220741)) (node (lf 163831125229612) (lf 2056411) (lf 163831125229612) (lf 163831125229612)) (node (lf 4228341815) (lf 3375461) (lf 4228341815) (lf 4228341815)) (lf 132506252353743))) (node (node (node (lf 9798992004) (lf 188022797295638) (lf 9798992004) (lf 9798992004)) (node (lf 100615985488007) (lf 7047274537) (lf 100615985488007) (lf 100615985488007)) (node (lf 3288703017) (lf 3424537) (lf 3288703017) (lf 3288703017)) (node (lf 127007486189767) (lf 109962437656616) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 11208351879) (lf 15101305051) (lf 11208351879) (lf 11208351879)) (node (lf 10551960982613777399830) (lf 16175177933) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 103366442385556) (lf 3506487) (lf 103366442385556) (lf 103366442385556)) (node (lf 1044949476249747652) (lf 1966192) (lf 1044949476249747652) (lf 1044949476249747652))) (node (node (lf 7674638247921714299016) (lf 122609976598687) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 100616656707719) (lf 2056403) (lf 100616656707719) (lf 100616656707719)) (node (lf 12416524441) (lf 3342667) (lf 12416524441) (lf 12416524441)) (lf 14966972615)) (node (node (lf 30238650343447) (lf 1153045214430625952) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685025453) (lf 140754267373756) (lf 12685025453) (lf 12685025453)) (node (lf 105015844126878) (lf 3506535) (lf 105015844126878) (lf 105015844126878)) (lf 123709085524113))) (node (node (node (lf 13221601413) (lf 122060220809366) (lf 13221601413) (lf 13221601413)) (node (lf 6715326495144419672198) (lf 7584161865) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499315) (lf 3359007) (lf 1499315) (lf 1499315)) (node (lf 127008023109831) (lf 1376296) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1122313) (lf 1810637) (lf 1122313) (lf 1122313)) (node (lf 2751766533) (lf 62129856897103) (lf 2751766533) (lf 2751766533)) (node (lf 170428463505446) (lf 3440961) (lf 170428463505446) (lf 170428463505446)) (lf 181425459019852)) (node (node (lf 15944596496403) (lf 1843297) (lf 15944596496403) (lf 15944596496403)) (node (lf 1035923583082487942) (lf 1728691) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12819341499) (lf 3293535) (lf 12819341499) (lf 12819341499)) (lf 53331750412361)) (node (node (lf 47832447000599) (lf 1612349146718330918) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906349229) (lf 2105569) (lf 15906349229) (lf 15906349229)) (node (lf 21475328048) (lf 3482023) (lf 21475328048) (lf 21475328048)) (lf 1794259))) (node (node (node (lf 1105927) (lf 14967087323) (lf 1105927) (lf 1105927)) (node (lf 1261021641035644936) (lf 16175145191) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12685090981) (lf 3424553) (lf 12685090981) (lf 12685090981)) (node (lf 12101532526851584983048) (lf 126457259802696) (lf 12101532526851584983048) (lf 12101532526851584983048))) (node (node (lf 40133852209157) (lf 53332690001999) (lf 40133852209157) (lf 40133852209157)) (node (lf 30239724216359) (lf 131957436039342) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015642742935) (lf 3547567) (lf 105015642742935) (lf 105015642742935)) (lf 7315628109)) (node (node (lf 1220755) (lf 193520556818512) (lf 1220755) (lf 1220755)) (node (lf 10920940892388331913224) (lf 17181769912) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1548475) (lf 3473761) (lf 1548475) (lf 1548475)) (lf 62128917192777)) (node (node (lf 87421443301511) (lf 127008828350631) (lf 87421443301511) (lf 87421443301511)) (node (lf 4228243495) (lf 3293443) (lf 4228243495) (lf 4228243495)) (node (lf 13490495621) (lf 1179664) (lf 13490495621) (lf 13490495621)) (lf 14832787653)))) (node (node (node (node (lf 1106053) (lf 14094467220) (lf 1106053) (lf 1106053)) (node (lf 100615985488019) (lf 1908841) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452263) (lf 3547567) (lf 16040452263) (lf 16040452263)) (node (lf 56630687948871) (lf 1277980) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 11208302727) (lf 53332555816989) (lf 11208302727) (lf 11208302727)) (node (lf 50029859676187) (lf 15638012073) (lf 50029859676187) (lf 50029859676187)) (node (lf 103366442500244) (lf 3309867) (lf 103366442500244) (lf 103366442500244)) (node (lf 128107132035269) (lf 1835104) (lf 128107132035269) (lf 128107132035269))) (node (node (lf 110510650499205) (lf 123710025162911) (lf 110510650499205) (lf 110510650499205)) (node (lf 56628540137479) (lf 141303419314385) (lf 56628540137479) (lf 56628540137479)) (node (lf 12416639129) (lf 3244363) (lf 12416639129) (lf 12416639129)) (lf 13758931085)) (node (node (lf 1237015) (lf 1153045214564942032) (lf 1237015) (lf 1237015)) (node (lf 1433773) (lf 17249034429) (lf 1433773) (lf 1433773)) (node (lf 4228309039) (lf 3506533) (lf 4228309039) (lf 4228309039)) (lf 123709085556937))) (node (node (node (lf 10000343173) (lf 188022327394326) (lf 10000343173) (lf 10000343173)) (node (lf 118208171532423) (lf 62129454243913) (lf 118208171532423) (lf 118208171532423)) (node (lf 7583703085) (lf 3473689) (lf 7583703085) (lf 7583703085)) (node (lf 127008023060679) (lf 117659019165736) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 11208417415) (lf 1810651) (lf 11208417415) (lf 11208417415)) (node (lf 123705863954577) (lf 16175177901) (lf 123705863954577) (lf 123705863954577)) (node (lf 1499191) (lf 3522871) (lf 1499191) (lf 1499191)) (lf 1044945627757707400)) (node (node (lf 10134659219) (lf 1008928926708973726) (lf 10134659219) (lf 10134659219)) (node (lf 127005875364007) (lf 2056371) (lf 127005875364007) (lf 127005875364007)) (node (lf 1515689) (lf 3359063) (lf 1515689) (lf 1515689)) (lf 14966972559)) (node (node (lf 47830836387863) (lf 7315431461) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992677) (lf 137454792966332) (lf 12684992677) (lf 12684992677)) (node (lf 175926021685296) (lf 3539303) (lf 175926021685296) (lf 175926021685296)) (lf 132505178546321))) (node (node (node (lf 11074183301) (lf 118211594469526) (lf 11074183301) (lf 11074183301)) (node (lf 1253401) (lf 7584161833) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 3309863) (lf 1466515) (lf 1466515)) (node (lf 127008023044231) (lf 109963377180726) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 22541666164743) (lf 1810589) (lf 22541666164743) (lf 22541666164743)) (node (lf 11342749829) (lf 62129856897071) (lf 11342749829) (lf 11342749829)) (node (lf 170428463505430) (lf 3473729) (lf 170428463505430) (lf 170428463505430)) (lf 1794253)) (node (node (lf 15944596496389) (lf 53332690051153) (lf 15944596496389) (lf 15944596496389)) (node (lf 1384489) (lf 137454121795762) (lf 1384489) (lf 1384489)) (node (lf 1548349) (lf 3318163) (lf 1548349) (lf 1548349)) (lf 62128917192783)) (node (node (lf 47832447049751) (lf 1612345848116068390) (lf 47832447049751) (lf 47832447049751)) (node (lf 1433647) (lf 17248952545) (lf 1433647) (lf 1433647)) (node (lf 1613893) (lf 3539313) (lf 1613893) (lf 1613893)) (lf 1728659))) (node (node (node (lf 2617319431) (lf 16846135515) (lf 2617319431) (lf 2617319431)) (node (lf 153933305790472) (lf 15638257865) (lf 153933305790472) (lf 153933305790472)) (node (lf 12685090965) (lf 3457321) (lf 12685090965) (lf 12685090965)) (node (lf 12101532530700077023240) (lf 131954818023496) (lf 12101532530700077023240) (lf 12101532530700077023240))) (node (node (lf 22541666230281) (lf 53332690001951) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239321546759) (lf 1974385) (lf 30239321546759) (lf 30239321546759)) (node (lf 855785096552530086) (lf 3375433) (lf 855785096552530086) (lf 855785096552530086)) (lf 14027432133)) (node (node (lf 10268876933) (lf 193520556802128) (lf 10268876933) (lf 10268876933)) (node (lf 128104447402149) (lf 2097336) (lf 128104447402149) (lf 128104447402149)) (node (lf 1548461) (lf 3490145) (lf 1548461) (lf 1548461)) (lf 62128917192721)) (node (node (lf 118208171548823) (lf 1071984270166999238) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449468967) (lf 3326211) (lf 7449468967) (lf 7449468967)) (node (lf 112163609419908) (lf 86871619387416) (lf 112163609419908) (lf 112163609419908)) (lf 14161584277)))) (node (node (node (node (lf 1204357) (lf 14765555860) (lf 1204357) (lf 1204357)) (node (lf 118208171532435) (lf 7584161895) (lf 118208171532435) (lf 118208171532435)) (node (lf 3288719401) (lf 3383707) (lf 3288719401) (lf 3288719401)) (node (lf 56630687883271) (lf 131951999451166) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 13355786375) (lf 53332555702301) (lf 13355786375) (lf 13355786375)) (node (lf 51131384569877) (lf 1080992019110232232) (lf 51131384569877) (lf 51131384569877)) (node (lf 101167016476820) (lf 3326251) (lf 101167016476820) (lf 101167016476820)) (node (lf 114912455598217) (lf 131956831289446) (lf 114912455598217) (lf 114912455598217))) (node (node (lf 110511187370117) (lf 123710025097375) (lf 110511187370117) (lf 110511187370117)) (node (lf 10846928735012546469894) (lf 141303419314353) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1515703) (lf 3260747) (lf 1515703) (lf 1515703)) (lf 14966989007)) (node (node (lf 30238247673875) (lf 1153045214564941984) (lf 30238247673875) (lf 30238247673875)) (node (lf 1532077) (lf 17248788669) (lf 1532077) (lf 1532077)) (node (lf 4228309023) (lf 3359079) (lf 4228309023) (lf 4228309023)) (lf 114912724066449))) (node (node (node (lf 13221568645) (lf 1540282755446259734) (lf 13221568645) (lf 13221568645)) (node (lf 118209782210711) (lf 62129454243881) (lf 118209782210711) (lf 118209782210711)) (node (lf 3288670225) (lf 3490073) (lf 3288670225) (lf 3288670225)) (node (lf 118210990497927) (lf 126455112319016) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 13355901063) (lf 15101305037) (lf 13355901063) (lf 13355901063)) (node (lf 725166411895472272) (lf 131957301805228) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 34638307581975) (lf 3350935) (lf 34638307581975) (lf 34638307581975)) (lf 1044949476249747592)) (node (node (lf 7748434236364146507923) (lf 1008928926708908190) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 127005875298439) (lf 1859795) (lf 127005875298439) (lf 127005875298439)) (node (lf 1515673) (lf 3473751) (lf 1515673) (lf 1515673)) (lf 8781650092566125265038)) (node (node (lf 30238247673863) (lf 1603340847951675428) (lf 30238247673863) (lf 30238247673863)) (node (lf 11611185293) (lf 140753327849660) (lf 11611185293) (lf 11611185293)) (node (lf 21475344444) (lf 3285391) (lf 21475344444) (lf 21475344444)) (lf 8855446076609906966672))) (node (node (node (lf 13221666949) (lf 122060220711062) (lf 13221666949) (lf 13221666949)) (node (lf 1261021641035644936) (lf 7047028777) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12282388627) (lf 3326247) (lf 12282388627) (lf 12282388627)) (node (lf 1646665) (lf 131953610063926) (lf 1646665) (lf 1646665))) (node (node (lf 40133852209159) (lf 1826911) (lf 40133852209159) (lf 40133852209159)) (node (lf 94569275629700) (lf 131407143362735) (lf 94569275629700) (lf 94569275629700)) (node (lf 170427993604118) (lf 3506497) (lf 170427993604118) (lf 170427993604118)) (lf 1794255)) (node (node (lf 10268876947) (lf 193520556818524) (lf 10268876947) (lf 10268876947)) (node (lf 10920940892388331929636) (lf 17248886969) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 4094124061) (lf 3375457) (lf 4094124061) (lf 4094124061)) (lf 53331750395977)) (node (node (lf 87421443301523) (lf 128108608643271) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719399) (lf 3227907) (lf 3288719399) (lf 3288719399)) (node (lf 4899512325) (lf 3449251) (lf 4899512325) (lf 4899512325)) (lf 14698602707))) (node (node (node (lf 2617434119) (lf 16846151899) (lf 2617434119) (lf 2617434119)) (node (lf 153933305774088) (lf 15638257833) (lf 153933305774088) (lf 153933305774088)) (node (lf 12416491669) (lf 3506473) (lf 12416491669) (lf 12416491669)) (node (lf 12101532530700077006856) (lf 1638472) (lf 12101532530700077006856) (lf 12101532530700077006856))) (node (node (lf 40134926082057) (lf 12913148743045081579550) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540153895) (lf 13577312605488242360368) (lf 56628540153895) (lf 56628540153895)) (node (lf 855785096552530070) (lf 3424585) (lf 855785096552530070) (lf 855785096552530070)) (lf 14832771277)) (node (node (lf 1253525) (lf 141302345490653) (lf 1253525) (lf 1253525)) (node (lf 128104447385737) (lf 1900728) (lf 128104447385737) (lf 128104447385737)) (node (lf 1548445) (lf 3514795) (lf 1548445) (lf 1548445)) (lf 123709085573321)) (node (node (lf 100615582834823) (lf 1071984270166999206) (lf 100615582834823) (lf 100615582834823)) (node (lf 7449600047) (lf 3350935) (lf 7449600047) (lf 7449600047)) (node (lf 1630279) (lf 117657945423896) (lf 1630279) (lf 1630279)) (lf 14832672917)))) (node (node (node (node (lf 1204359) (lf 188022797295686) (lf 1204359) (lf 1204359)) (node (lf 118209782145171) (lf 7047274569) (lf 118209782145171) (lf 118209782145171)) (node (lf 7583703087) (lf 3375385) (lf 7583703087) (lf 7583703087)) (node (lf 118211393167559) (lf 1294366) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 10134610055) (lf 1567303803656044572) (lf 10134610055) (lf 10134610055)) (node (lf 1302559) (lf 1941613) (lf 1302559) (lf 1302559)) (node (lf 103366039732372) (lf 3359031) (lf 103366039732372) (lf 103366039732372)) (node (lf 128106595131529) (lf 1884262) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 918828892453707908) (lf 122610245099679) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 127005338443943) (lf 2056419) (lf 127005338443943) (lf 127005338443943)) (node (lf 12416639129) (lf 3293515) (lf 12416639129) (lf 12416639129)) (lf 16040730831)) (node (node (lf 47830433718291) (lf 1153045214564843680) (lf 47830433718291) (lf 47830433718291)) (node (lf 12483674284) (lf 140754267504860) (lf 12483674284) (lf 12483674284)) (node (lf 105015911309471) (lf 3457383) (lf 105015911309471) (lf 105015911309471)) (lf 132506252353741))) (node (node (node (lf 11074117765) (lf 122060220809414) (lf 11074117765) (lf 11074117765)) (node (lf 118209782145159) (lf 57731273269289) (lf 118209782145159) (lf 118209782145159)) (node (lf 7583703081) (lf 3522841) (lf 7583703081) (lf 7583703081)) (node (lf 127007083520135) (lf 131952670539816) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 13356032135) (lf 1843421) (lf 13356032135) (lf 13356032135)) (node (lf 1351717) (lf 1957999) (lf 1351717) (lf 1351717)) (node (lf 1396149973036613654) (lf 3375425) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1044949476249731208)) (node (node (lf 1220629) (lf 1008928926440472734) (lf 1220629) (lf 1220629)) (node (lf 819750800968704134) (lf 1859763) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12416524441) (lf 3277149) (lf 12416524441) (lf 12416524441)) (lf 1712209)) (node (node (lf 47830433718279) (lf 1612349146718330950) (lf 47830433718279) (lf 47830433718279)) (node (lf 15906218149) (lf 2105585) (lf 15906218149) (lf 15906218149)) (node (lf 21475344432) (lf 3457393) (lf 21475344432) (lf 21475344432)) (lf 1761491))) (node (node (node (lf 13221798021) (lf 6376104027) (lf 13221798021) (lf 13221798021)) (node (lf 153933305790484) (lf 62129453998121) (lf 153933305790484) (lf 153933305790484)) (node (lf 12013838485) (lf 3375401) (lf 12013838485) (lf 12013838485)) (node (lf 12101532530700077023300) (lf 1490998) (lf 12101532530700077023300) (lf 12101532530700077023300))) (node (node (lf 22541666164741) (lf 53332690034775) (lf 22541666164741) (lf 22541666164741)) (node (lf 1368103) (lf 131957436235950) (lf 1368103) (lf 1368103)) (node (lf 1396149973036613654) (lf 3522881) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14631420108)) (node (node (lf 10268876947) (lf 1585320401457348688) (lf 10268876947) (lf 10268876947)) (node (lf 10920940892388331929608) (lf 2097384) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 4094009373) (lf 3440993) (lf 4094009373) (lf 4094009373)) (lf 62128917192781)) (node (node (lf 118207768879251) (lf 128108608413863) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449485359) (lf 3252619) (lf 7449485359) (lf 7449485359)) (node (lf 13758963909) (lf 3383707) (lf 13758963909) (lf 13758963909)) (lf 14430134419))) (node (node (node (lf 4764917767) (lf 14967070875) (lf 4764917767) (lf 4764917767)) (node (lf 828746454143238280) (lf 16175145161) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12684927125) (lf 3522857) (lf 12684927125) (lf 12684927125)) (node (lf 128106595147973) (lf 123159664394326) (lf 128106595147973) (lf 128106595147973))) (node (node (lf 110510650499207) (lf 123710025195735) (lf 110510650499207) (lf 110510650499207)) (node (lf 56627600613383) (lf 13577312604388730732592) (lf 56627600613383) (lf 56627600613383)) (node (lf 828762948696850582) (lf 3457353) (lf 828762948696850582) (lf 828762948696850582)) (lf 14832738501)) (node (node (lf 1286293) (lf 123710025212065) (lf 1286293) (lf 1286293)) (node (lf 6789194545579406164104) (lf 17181769912) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1564735) (lf 3539297) (lf 1564735) (lf 1564735)) (lf 114912858284177)) (node (node (lf 118207768879239) (lf 1044962122311188646) (lf 118207768879239) (lf 118207768879239)) (node (lf 12819243183) (lf 3482023) (lf 12819243183) (lf 12819243183)) (node (lf 56630151028807) (lf 1245208) (lf 56630151028807) (lf 56630151028807)) (lf 14765670596)))))
set_option maxRecDepth 65536 in
private def p2739505 : Prog := (q (q (q (q (q (q (q (q (w 0x81a1d5c181040d 0xd5a1d6c1830472 0x9541d7c30906ea 0x44409e43b1812e) (w 0xc141a5820c8767 0x8ec1dac09b060e 0xee61bb834a876f 0xd3417f836704e5)) (q (w 0xd361bb832685ff 0x1c404b4367860e 0x80400a817a8777 0xc1a1dec1f103fe) (w 0x8021dfc2090772 0xf0e17383c18592 0x1d603a80790011 0x1e612081870429))) (q (q (w 0xf1603081790405 0xd521e3c05d0401 0x81c1a5c34b06ee 0xd6e1ae835a840f) (w 0x62c10943c9866a 0xf360bb81fe8797 0xcba1e7c18d0429 0xa7c16f43d1869a)) (q (w 0xc8c1a9834687a7 0x4fa1eac0e10362 0x44c09143d78192 0x16400443d980b2) (w 0x38417e832487b7 0xf760f78200864b 0x5ba1efc15d05d1 0x63410943c98792)))) (q (q (q (w 0xf8e0a582d887c3 0x3821f2c37706c9 0x1dc00443238646 0x1841ed407780fe) (w 0x5dc118820487b7 0xb4a1f3c1f1036e 0x240db81130436 0x80c100817902ee)) (q (w 0x4ba1f3c3db07ce 0xdd4198412f87a2 0x12c00443e98632 0x804108801507d7) (w 0x7bc10d821d03fe 0xd5c1ba833c8437 0x96419ec19b043b 0xfb60ad80e686af))) (q (q (w 0xfb218cc3750631 0xfb6091815982b2 0xc1618283270269 0xbea1f7c1110249) (w 0x3ac07342fb85fa 0xecc092812302ce 0x9dc16b41678222 0x81e103825485fb)) (q (w 0x35a1f8c1d904b5 0xd04180831d021e 0xc0614b81d90336 0x1ac1db431d807a) (w 0xd061ae8340876f 0x274187c303061d 0xfd6031809a87e7 0xbd617b82f50001))))) (q (q (q (q (w 0xf417bc2950331 0xfe6088812087ef 0xcaa18fc303063d 0x44c00443038606) (w 0x76414b819a8657 0xfba1fec03d07f7 0xc8407043ef828a 0xc861a181b081c3)) (q (w 0x4a409180b30655 0xd0e1b8836e8657 0x48a1b7c2ef0751 0x3ac09143ff8026) (w 0x100e17782d68803 0xc2c19fc371067d 0xfe2203c09d080b 0x101c1fd4409828a))) (q (q (w 0x5141d943fb807a 0x4dc1b3809a8817 0xc6e1b8831a86cf 0xdd418443718616) (w 0x25c1bac3310613 0x103e01c809c881b 0xcaa208c1ef0421 0x31e063814b02b2)) (q (w 0xc741ce818907cd 0x5f41b780c70722 0xbc1ed8279016e 0x33c08883ec818f) (w 0xdfc06382fc819f 0x5c41ba809a818f 0x8341a5825884f3 0xc76202809a85fb)))) (q (q (q (w 0x95402783f306bd 0xf9e0a682dc8657 0xbf2063c0c704ee 0xddc18b43ed83b2) (w 0xb72193c32707e7 0x4bc0b7414f829e 0x10162068170825f 0x35a206c1ef0405)) (q (w 0x5a2209c297007a 0x83a072c0e301ca 0xffc20444158482 0x7dc10943ff8222) (w 0xbc09f41f7810e 0xa6c16e402f805a 0x7841208266882f 0xd961f9836484cf))) (q (q (w 0x9de1098277027d 0xfce05b8063027d 0x80a20cc02504fd 0xbec000441b80ba) (w 0x85611f821485f7 0x5a2066c0cd027d 0x40409f416982a2 0x5a420ec1110766)) (q (w 0x100409241698766 0xcde19c83368803 0x5a219cc18104e5 0x444091841d02ce) (w 0x107e05a812482d3 0x2d2015c02b0275 0xffa007c00f01da 0xa1c19c40ed828a)))))) (q (q (q (q (q (w 0x59e20e81668673 0x6c2000c2f90001 0xd1c0d842f9868a 0x6c61a481b0868b) (w 0xc32188c3770621 0xdb417c430d86ba 0xd1e1a9835085f3 0xd12000c3530001)) (q (w 0xcb418a434586a6 0xcb60d983bc862b 0x3c615680f105d1 0x80410281c10592) (w 0xb9a1a4c22f0786 0x7640ce40f181e2 0xab607782ac85cf 0x48c00980ef0169))) (q (q (w 0xbb417482cb0242 0x74c0eb81b086a3 0xd76029809c86a7 0x4b604d812d01ad) (w 0x4b21b6c30f06e5 0x11a096c31f061e 0x5c0bd40478386 0x8cc02f82008387)) (q (w 0xdce11883cc863f 0x21bbc0610401 0x9ac15f43bd80a2 0x62c1d3426b81b2) (w 0xf3a1ffc1ef041e 0x22c1f043cf8116 0x10860c5820e87c3 0x9ca211c31f0705)))) (q (q (q (w 0x3d4138401f803e 0x7400f40f581ee 0xd3c0288226803b 0x7e19082f905ea) (w 0x36207bc0170011 0xf2a058c0b1006e 0x1a409a422783de 0xd3e1d7809a85f3)) (q (w 0x42608281090645 0x67612c821d0339 0x8760b783e901ad 0x44c02c8401083d) (w 0x23c10943cb878a 0xcf412d43e9831a 0x101e0278406867b 0x35a1bac3750139))) (q (q (w 0x5d40cc436586ca 0x107e0f7842082eb 0xb6a210c29905b9 0x5ea212c14505de) (w 0x109e1008203037e 0xe72214c00500b2 0x51416d442b807a 0xfe407680b4885b)) (q (w 0xdd40b743f9828a 0x83c0168090885f 0x7bc21484318422 0x80c0b981988867) (w 0x241858061067e 0x18c045817d0136 0x7bc2148211041e 0x80c110832a8333))))) (q (q (q (q (w 0x6fc0db432b83fe 0xe5a21ac2010406 0xa540cc4425884a 0x24c0958433073a) (w 0x8f221bc4250856 0x7bc195423d842e 0x10e611a81730657 0x84c19f817d05ed)) (q (w 0x2404e808b0616 0x92421a804f00c2 0x10a41ce8387048e 0x10d2045c16503de) (w 0x72412383f7080e 0x84c1ce838702fa 0xd9c031806903de 0xb5a045c4390116))) (q (q (w 0x18421a42f78532 0xa641b782d686cf 0x100a1fbc2bb074e 0x2f41fb42998532) (w 0x10dc212842b0116 0x2f41b282728117 0x86c1b343658512 0x23c0c882d30012)) (q (w 0x84410782a504ea 0x4440f782dd0852 0xf410dc393028a 0x6641c2427581a6) (w 0x26c185833f07fa 0x83c108817d00c6 0xff41d4419983de 0x18c04d830b067e)))) (q (q (q (w 0x7bc107821102fa 0xd9e1b8809a85a7 0x2dc03180d781ae 0xdc6088813b0766) (w 0x86e06982d30435 0x2dc18483f5027d 0x8760b7821d0662 0x4440a2837102be)) (q (w 0xe6c1c9810f0526 0x22c13a821a85a7 0xfbc07b82028437 0x9dc047800900c2) (w 0x7bc16e8429054a 0xf41c981450222 0x5cc0ce427581a6 0xfba0cec1d90656))) (q (q (w 0x2407b837180c2 0xa941958277011e 0xe54088814505ba 0x34c0f78429033a) (w 0x8d413a82d3052a 0x6620cec08b0436 0xa540498433014e 0x4b6096816e8333)) (q (w 0xe74215812b0331 0xea20ccc08b033a 0xcdc096408b8116 0x764087825906be) (w 0xa540cc82350116 0x22e0ce842b073a 0x6da096c1930425 0x7bc2114193830e))))))) (q (q (q (q (q (q (w 0xbec1a982bc8333 0xa0405180a1055e 0xe9c11a818b0152 0x2ec14980b107fe) (w 0xd0c09b80b7017a 0xccc188834d0632 0x43c0b7832f0662 0xe5c03481650752)) (q (w 0xe1c16a814505de 0xf12051c08b0332 0x924107419983de 0x5dc0c94187830e) (w 0x80c2088213043e 0x44c02c8085009a 0xf84004404d83de 0x1360f78199009a))) (q (q (w 0x22a0cec03f0359 0x22051c0a3009a 0x7ac0d64085810a 0xf2c004421b807e) (w 0xe5c0cc81ef07d2 0x87e04580a301a6 0x59413ac0bd025d 0xea40878387074e)) (q (w 0x7bc1098063055f 0xb4e02c8202857b 0xaf40c6819f0012 0x7bc16e829b053e) (w 0x28c10f804d0332 0x5141cb404d8116 0x13410fc2db0147 0xe1c03482ae857b)))) (q (q (q (w 0xf840428410855f 0x91c0db408583de 0x6641578187010a 0xa6c15e81ef06e6) (w 0x22c02682d7053e 0xae2042c3a1009b 0x3d40b7408b838e 0x1a40b2813281eb)) (q (w 0x91e0be820e830f 0x4c2157c1c102f5 0xb6a098c1630182 0x8bc10242bd85e2) (w 0xdce01184188657 0x82612a834b0411 0x9ba0edc1db057d 0x2d20bfc2b102fe))) (q (q (w 0x31c13e42b1802e 0x7bc10940c784f6 0xb6c17283dc84fb 0x444015840a8697) (w 0x62e0c581a88057 0xbb21c2c1ef03fd 0x23c13e4393845e 0xe56038820a84fb)) (q (w 0x4a4091811301ed 0xece11982ea81ef 0x72610881c90425 0xb5a1e2c14d0245) (w 0x6fc10143cb8536 0xbcc16b41bf8402 0x83c016821087c3 0xb5a1fac1ef005b))))) (q (q (q (q (w 0xb9409143f785e2 0xff620d820505a2 0xf3a1ffc2c905d1 0x53416d43cf8486) (w 0x102e14e82dc880f 0xb5a20cc23504b1 0x10961778423853e 0xf72201c2a10805)) (q (w 0x7d4108442b80ba 0xb6617782d88867 0x49221bc22f03fd 0x5404f443980ba) (w 0x85c0d8443b801a 0x3ec06241b98372 0x5fa062c26f04e6 0x1c409940fb8516))) (q (q (w 0x8b41e6417f869a 0xf40c083b6842f 0xec086842e84df 0xede04783d684e7) (w 0x9a21e6c2d10249 0x51401543d7838a 0xcb6115832c8057 0x6d612581b5049d)) (q (w 0xef2125c1f30851 0xf041ef424f80a6 0x4d21dec23300be 0x19c10543c1817a) (w 0xefc04b43df8302 0xaac0ad82ec877f 0xbb60c0820a8557 0x10a61c3823b0741)))) (q (q (q (w 0x9321ebc3d704c9 0x584084424d8432 0xc82084c16d02e2 0x812190c239046e) (w 0x65a217c17900b6 0x1c418241978302 0x10fe0f78376887b 0x48a0a3c14705b5)) (q (w 0xee4176444180ba 0x314000831285db 0x38405d82f48627 0x38608782be8177) (w 0xafe033806f05f5 0x6e038801b0269 0x3e607c80fd04e1 0xc8a052c0a502d9))) (q (q (w 0x7740db40fd82c6 0x7406241e383c6 0x31617f8394803b 0x8e40e9818305f9) (w 0xacc06082708307 0x9c6083816e8183 0x262159c2ed060d 0xbc0044099806a)) (q (w 0x79e0f38268805f 0x3f2134c37502d9 0x91413140fd82c2 0x26a0eec1dd048b) (w 0x4402342ed8066 0x48c16882008023 0x11e0ae805f0466 0x105a17dc2f10795)))))) (q (q (q (q (q (w 0xa7c16c42fd829a 0xbfe182830685b3 0xe92182c31901a9 0xf5218cc297051e) (w 0xdd60b0816302ae 0xaf21d2c3d102dd 0x60406243d1828a 0xbc417b43d5817a)) (q (w 0x6e00d809a8887 0xcbc198834d0612 0x42c0838324888b 0x2260448008820f) (w 0x25a033c067077d 0x4c10243af875e 0x39e07f80e6877f 0x3fe0aa81570645))) (q (q (w 0xd22037c06f05d9 0xa4c1cd42ed85e2 0x7cc0044323852a 0x6bc100818f02f2) (w 0x22223c29b035a 0xb340f9844986e6 0x111c1008205001a 0xa6417644478536)) (q (w 0x6ec0e381b68897 0x11360f881fe8377 0x9bc1ce444f8456 0x66a137c38706fe) (w 0x101c1bf419b863a 0x8341f98338863b 0x8360c083b907ca 0x6da118c231036d)))) (q (q (q (w 0xaa619683c30552 0x10da196c0bd0189 0xe4c17482af0592 0x912174c11b00c2) (w 0x72c024424583c2 0x4413180ad001a 0xf5c12282c1055e 0xaa41e1832b03c2)) (q (w 0x8bc174400d845e 0x36155800c8023 0xc641cd828d0731 0xe24145838c815b) (w 0xf52056c0ad071e 0x3fc08441cb851e 0x786112825a8213 0x4240b1810502dd))) (q (q (w 0x426029801e820b 0x3f2122c10f0751 0x3f60b8816d0216 0xafa085c1d703c1) (w 0xdc1ae416d806e 0x7940ef81b683c3 0x7e112801e83cb 0x96412a822306a5)) (q (w 0x3fc0b1827084c7 0xaa61a2827181fa 0x22207ec0ff01f9 0x407f40838106) (w 0x3fe02e837e8113 0x3f201cc03902e9 0xc4a0bac097049e 0x5d2155c18107be))))) (q (q (q (q (w 0xab4093401b8036 0x103c00042ad85d6 0x88c1034001849e 0x81e02982bf0362) (w 0x604147832d043d 0x87e177831d0722 0xc1c1c082070139 0x8340e881d503b2)) (q (w 0x7460c08357076a 0x14c19e80bf003d 0xe0c0ec83fb0602 0xf411c82370752) (w 0x44402381d10302 0xcb401e8397028a 0xf9c1bf83a30302 0x87c05682a50722))) (q (q (w 0x14e19a82a8803f 0x7e1ce801f074d 0x441a4800d07ed 0x8bc1de82bd080e) (w 0x3600f82f1003e 0xb9a00fc2ef05ee 0x2b60ec810f04d6 0xcfc18d82950752)) (q (w 0xc6c05640bf8686 0xc2a056c343067e 0xf4038809b017e 0x8841a841d1872e) (w 0xd640b883f102a6 0xea408780bf0666 0xdfc01e81d1028a 0xe8c00f839d0722)))) (q (q (q (w 0xb9410240bf880e 0x106c0df81c282e3 0x17409483c505a2 0xb44158843883ab) (w 0x56c17283c7040a 0x33a103c05d03aa 0xac09d80cb07b6 0xab2065c1450222)) (q (w 0xb2416883b30382 0x17c0ae831f040a 0x7441bf40cf8466 0x32c09dc391073a) (w 0x872065c00d02be 0xdbc1bf810f007a 0x5141ce83910646 0x32e065813b0222))) (q (q (w 0x32c09dc14d040d 0x7e00f80bf0746 0xbc415e80110895 0x83a006c01f001a) (w 0x2e405d401183de 0xb840d980f08177 0x32e01e834e817f 0x312078c28b032d)) (q (w 0x6fa062c0c3030a 0x34c152415d85a2 0x65e0c083ec830b 0x274031804f02cd) (w 0xd0401c41678136 0xa1c15f801d06d2 0x5ea00ec3150302 0x8d4123417b837e)))))))) (q (q (q (q (q (q (q (w 0x7061ad84188367 0x992099c3a50265 0xae20e8c23f0452 0x40e13f827b0206) (w 0xb2103c14b0815 0x8fc016420d8482 0x83e02d8202805b 0x80a07ac0f901e9)) (q (w 0x4a407cc1bf0386 0x4cc11c8374837f 0x1c40288067080a 0x2c405d813480cf) (w 0x5540ab834d0636 0x25c20283070616 0x2ee0388293021e 0xb340f881bb018d))) (q (q (w 0x13c1008205088e 0x8941cb80670176 0x43c1c181450446 0xdfc1b780cf05ba) (w 0xbf41e5829b0532 0x94400f83910442 0xb2c171812280cf 0x4ce21481968177)) (q (w 0xe7404f806300ea 0x102c15180dd074e 0xaf41b783e70746 0x524172842b0742) (w 0xa8c1f340dd8166 0x75406e8406826b 0x73206ec14d026a 0x1dc03a8027036a)))) (q (q (q (w 0x8ac0db82b7013e 0xbf40d1819f034e 0x4ec17580f702ba 0x38c0ad80ef0802) (w 0xf9c1fe82b1002e 0x37420380bb05de 0x106a013c14d057a 0x174013407582f6)) (q (w 0xe5401c82aa804f 0xd8c1dc83e50682 0x5c201cc18106c2 0x6e204fc26d02e6) (w 0xeac1d683f1003a 0xee41ac83950416 0x5cc078833b067e 0xb941d1820503b2))) (q (q (w 0x60401c809f057a 0xb440f781230742 0x2400c842705b6 0xa8c1d4839d0496) (w 0xe9c06982830542 0x52c16e814b0816 0xa141b782de803b 0xe620583a70506)) (q (w 0x6032800101f9 0xc3c1f280f5012e 0x1961af8355066e 0xe8403882b30775) (w 0x19412c823507ea 0xe82032c1d90032 0xedc03180830266 0xe8c0328397027e))))) (q (q (q (q (w 0x36c1d4839d057a 0xe9c16e82a10546 0xe0c00480390816 0x13c02f8059022e) (w 0x2cc0a580af003a 0x5c200ec02706fe 0xb6c075811f0562 0x20c09f40398232)) (q (w 0x20e1b380d880cb 0xe7204fc0850721 0xbdc21183a707aa 0xe7205dc2d70506) (w 0x65400f40d98396 0x8e415440db84a2 0xd7c12a810b046e 0x376186830f066a))) (q (q (w 0xd6c12a810b0641 0x93c17a8105066a 0xdc06e809700a2 0xa4c1c180830066) (w 0xdbc08780cf00ce 0xe4405783cb0532 0xce06d839d00e2 0x43c06a843d062d)) (q (w 0x108a01bc0bd051a 0xe9c01b83a906de 0x27c06d839d0066 0xdfc0578145072e) (w 0x6fa019c0270722 0x48c16e82d1053e 0x27e21083a680cf 0x25c183834d0782)))) (q (q (q (w 0x1c41d48067009e 0x105c00f4037806e 0x9441c88037074e 0xcc405b8304803f) (w 0x43c072816f00ca 0x3b4088839107f2 0xde0af8283072e 0xde401180290091)) (q (w 0x9bc007827300ca 0x27c16182c5053e 0xac0af80370752 0xb740918009009e) (w 0xe5c08880ed085a 0xdfc0578085003e 0xe401983d90722 0x20a007c027003a))) (q (q (w 0x1c405d8245007a 0x65407c81ef0742 0xd2200fc283015e 0xe5c00f839d053e) (w 0xaf40a2811d05aa 0xe8c1bf83f70722 0x3e013801d001e 0x26a00ec017077d)) (q (w 0xd4061801f85fe 0x5c0098202804f 0x64420a401383de 0xa611681e6802f) (w 0x10ca019c1f305a5 0x1641004035847e 0x32c12c403783e6 0x12612480908073)))))) (q (q (q (q (q (w 0x96a032c04f0129 0x7bc1074067875e 0x454043813e8107 0x5f411a83568137) (w 0xd9204fc2130422 0xfac20840af821a 0xddc1ee80bb87ea 0x3a407340c383de)) (q (w 0x1f406640cb82a2 0x78403782f480fb 0xb60fa802c80df 0x9a02ec05d00e9) (w 0xa54056402780da 0xad404581a880eb 0x22e14d80c70312 0xf82056c2430185))) (q (q (w 0xec06b40d5853e 0x104c193813681af 0x25c0b6809c81b7 0x38e0c7819c81bb) (w 0x1112072c29b0315 0x2ec21340e780e2 0x1b404c40bb83de 0xb410681b680db)) (q (w 0x26611d8038805b 0x10e2074c12d0011 0x22075c1110286 0x21c004405580aa) (w 0xd40c940ed811e 0x22077c08703ee 0x109a00ec037003a 0x20a02ac1ef00aa)))) (q (q (q (w 0x105c09680550876 0xf441cb405583de 0x3c620b800c8107 0x15207ac0ed01d1) (w 0x45413b40558102 0x66a040c0ed01ea 0x27c03180390366 0x81c1c84039807a)) (q (w 0x2041268376813f 0x7bc16e84110392 0x28c0538083072e 0x4c1ed83ee814f) (w 0xe5c053808f01da 0x5a406683da811f 0x154088837b011a 0x1561cb80a3011e))) (q (q (w 0xdc2046c1c90461 0x13402a40138026 0x1ac04c404d813e 0x1ae078838a80ab) (w 0x11040a382e50039 0x2141be807d01d6 0x13403580f10222 0x761cb82070146)) (q (w 0x202026c0f1073d 0x1340f782dd0026 0x740418207072e 0xf6a00ec397028a) (w 0x43413c4025804a 0xb9401b403b8076 0x164093404d8796 0x136007804d0226))))) (q (q (q (q (w 0xfe021803f0011 0xa9c1dd836d01c1 0x3fc08d808505d6 0xb1c1158201009e) (w 0x40c0f883a30526 0x77c0f281e90752 0x63c071821b039e 0xe4414d82dd003a)) (q (w 0x113c0f24043840e 0x10c0048179035e 0x812021c04d0536 0x113c0db406b80c2) (w 0x624004806b037a 0x1f60d781ab031e 0x6ec06382cf024d 0x7f41d1822b05ca))) (q (q (w 0x63c0d6800f04c2 0xf2c03e81790012 0x35a040c29b009a 0x2dc10080ff00e2) (w 0x31c14083a1059a 0xa4c0e281c7083e 0x434212836f03da 0x63c0d681770722)) (q (w 0x81c03e81790012 0xa6c026801d0796 0x10c1bc83a30102 0x11340f1404385f6) (w 0xb34224407d84c2 0x1ae14d81ff00d6 0x80c011800b0011 0x22c0e382cd0502)))) (q (q (q (w 0x1ac0de842503da 0x6840d2807d0746 0x10c01f829b0796 0x54c01d400b809a) (w 0xdfc0388023824e 0x24101804505a2 0x6a41d0818f004a 0xa6c007801d01ca)) (q (w 0xfc1bc82070722 0x96005804d0086 0xe4400781fd0045 0xa6c1b982cf040e) (w 0xe84038803f06f2 0x1041bf8021044e 0x13401281790012 0x76a011c01d0086))) (q (q (w 0xbac14983a3054e 0xc2c1a1836f05f6 0x111c027811b012a 0x89c1d080710046) (w 0xdcc010837f058e 0x940bc80090082 0xfc1bc810d0016 0xe4402680430062)) (q (w 0xa6c1e582dd040e 0xc8c173400b803a 0x2c1ce803d0752 0xc2c19f82990746) (w 0xe7407f803d013a 0x5cc04f804f0016 0xf7400683a08047 0x27c069800b0046))))))) (q (q (q (q (q (q (w 0x5341e682008047 0x1c40a98278804b 0xb441bf8127007a 0xf7410080250742) (w 0x2c1ce800f003a 0xea41038391021e 0x2c00640258886 0x5ac05080888077)) (q (w 0xc6c19a80a90162 0xc2c18680b90622 0x59404a80db060e 0x4b411a838700c6) (w 0xec1d080c3015a 0x241c1803d0032 0x7ec00a805f01fe 0xa5c0878025009e))) (q (q (w 0x7410380370722 0x110c1d4800b073a 0x34c00640158046 0x95c0b283c88033) (w 0x4403d8235070e 0x8ac21a81910392 0x884005839d03b2 0x7400a81fd03f2)) (q (w 0x10d2011c3a9021e 0xdfa00bc229002e 0x76414880230072 0x5c1ce83a90746) (w 0x5400581f903fa 0xa740a78048802f 0x6440e483910022 0x4ac1158435002e)))) (q (q (q (w 0x109c0018005003a 0x540fc800b03fa 0xe84103800c8007 0xa640058003000b) (w 0xe4414e83e28007 0xb2006c00b0032 0x1841d18009045a 0xe840f780850066)) (q (w 0x1dc07440158722 0xdfc00bc05700b6 0xb5c1c2829d002a 0x341d081ef081a) (w 0x7bc00b400d8006 0x4b403183b0802b 0x8d4110804f03de 0x341c2825d0746))) (q (q (w 0xc206801506fe 0x24025808c801b 0x2c05d8219001a 0xc206838503de) (w 0x14001840d00c2 0x88c10440038016 0x29404b4005846e 0x9d2005c32f060e)) (q (w 0x85c077400d821e 0x7bc10b401583de 0xfa421f8008802f 0x84a00ac01503de) (w 0xb404880350326 0x1e410a81b68033 0x7bc00c401d831a 0x6da00ac017002a))))) (q (q (q (q (w 0x5c0258079006a 0xf3c0cc80088033 0x7200ac019002a 0x10bc02b800900fe) (w 0x7bc1008015002e 0xbcc2034015845e 0x661778406802f 0x7605e8073025d)) (q (w 0xc24037805101b9 0x9620183908047 0xe42016c2f305b5 0x2cc1c840338546) (w 0xde0a08390806b 0xe4201cc0c90721 0x37c1c8403b8296 0x10606980d0807f))) (q (q (w 0xb72021c0d30169 0x22022c0330076 0x102017c02f04fa 0x21c04d813d0202) (w 0xa40db4041822a 0x6c2014c26703a2 0x32c01f4049820e 0x40ba403f8272)) (q (w 0xc00380408003 0x10606c83a6800f 0x12e1d180d50739 0xcbc04b80a507e1) (w 0xca41a6830d06b6 0x1360348165030e 0x19c186822500a5 0x492028c0710776)))) (q (q (q (w 0xaa029c11300b2 0xd4092405782be 0xd4094405980c2 0xd61ec800900c2) (w 0xe609f803907b5 0xfd406182e50069 0xba01ac03b05b6 0x18c20e40138026)) (q (w 0x5140038012805f 0x5341e940078222 0x1004021401385de 0x10bc10082d1079a) (w 0xae01583da8087 0xe6088803902d1 0x2016c1450059 0x8f412c405b80da))) (q (q (w 0x4187835f07e2 0xd1c0ec80c101f6 0x4c402d400184e2 0x41b58303061e) (w 0x60138271049e 0xaa412781d700a1 0x5fc005402784e2 0xc3c00d400b80e2)) (q (w 0x1c41af83370606 0x16e07381088037 0x1241548157080a 0x96413181d3064a) (w 0x2c0b181610036 0x2e1128071000a 0x8e4154805b00a1 0x14112800b04a6)))))) (q (q (q (q (q (w 0x58c0bf400b80e2 0x12612a83550036 0x4840048021007d 0x2601b811100a6) (w 0xcc02e82e506ed 0xf9c1e68129080e 0xdfc01d800f01fe 0x2c00d83f08043)) (q (w 0xd2c0ac83a101e6 0xe8c02383830252 0x70419a4033857a 0xa1c1d08001006a) (w 0x11c1c1804d03b2 0xaf41d18003074e 0x601083970076 0x4038800b00cd))) (q (q (w 0xea40ec8033009e 0xe0c022839d004a 0xec15e80470746 0x600783970042) (w 0x1641f780090055 0x44401d800f0072 0x4c1d440018002 0x72004c37f073a)) (q (w 0x35a009c00102ca 0x7a00ec001021a 0xde40f581ad0062 0x2f4196817d003a) (w 0xc14f83a70512 0xe74004808500e2 0xb62004c0010752 0xe740048397028a)))) (q (q (q (w 0x12c1d440098752 0x641bf40098012 0x21400180408033 0xe5c1d181950032) (w 0x15c13440198002 0xfbc0a9804f07b6 0x3ac1bf803d0812 0x2400780190002)) (q (w 0x1e00380008033 0x7600081cb0109 0xdfa00cc0190751 0xdfa00bc019002e) (w 0x19200fc00f01d6 0x97c19483dd061a 0xe1c21882f900d2 0xc1d380bd0126))) (q (q (w 0x8600081ef072e 0x441bc817d015d 0xa401082430156 0xe9c020824b0742) (w 0x6541cb800305e6 0x240168001007a 0x261d480170032 0x10c09482e5080d)) (q (w 0x3c1bf80ff029a 0x8c19840118002 0x9c085832106a6 0x1400d804904b6) (w 0xaec06783830016 0x58c14980c50306 0x1c400183a7001a 0xe5c0088001010a))))) (q (q (q (w 0x16004839d0746 0x3fc176400b803e 0x2e00580090576 0x13c0ac802f0809) (w 0x51420483ef02a6 0x24087800f000a 0xe1a002c0010016 0x85c00981b703ba)) (q (w 0x46c1ff8397074e 0xaf417882ed017e 0x5400183a1045e 0xe74000810f0576) (w 0x16002800907a2 0xc0c283e706fd 0x140ca80090576 0x741d3400b8002))) (q (q (w 0x2c00183a3072e 0x3600f800b800a 0x1541858167070d 0x401e81d900ea) (w 0x51400383a10746 0x14004800b001a 0xc0c283f6800f 0x65400480010576)) (w 0x7000a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2739505 : (runProg 5 (evenMask 217) (s2739505,get4 s2739505 0) p2739505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h32 h44 h58 h63 h64 h108 h114 h123 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u50 := (R (R (R Z4147 u63 63) u114 114) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u60 := (R u58 (R u57 (R u50 Z2948 50) 57) 58)
  have u42 := (R u58 (R u57 (R u50 Z2954 50) 57) 58)
  have u26 := (R u58 (R u57 (R u50 Z2955 50) 57) 58)
  have u90 := (R (R (R Z4049 u26 26) u63 63) u127 127)
  have u106 := (R (R (R Z4123 u42 42) u63 63) u127 127)
  have u124 := (R (R (R Z4166 u60 60) u63 63) u127 127)
  have good : Claims4 f s2739505 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z548,(R Z2645 u123 123),Z548,Z548⟩,⟨(R u85 Z1166 85),Z3337,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1773,Z3957,Z1773,Z1773⟩⟩,⟨⟨(R u65 Z116 65),Z2329,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z619,(R u124 Z2691 124),Z619,Z619⟩,⟨(R (R u90 Z1336 90) u122 122),Z3521,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z1851,(R (R Z4132 u63 63) u127 127),Z1851,Z1851⟩⟩,⟨⟨Z176,Z2413,Z176,Z176⟩,⟨Z954,Z2898,Z954,Z954⟩,⟨(R u90 Z1422 90),Z3658,(R u90 Z1422 90),(R u90 Z1422 90)⟩,(R u101 Z1937 101)⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z2475,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u126 (R u121 Z3137 121) 126),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u32 Z1554 32),Z3775,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2045⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z555,(R u50 Z2651 50),Z555,Z555⟩,⟨(R u32 Z1193 32),Z3434,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1797,Z4022,Z1797,Z1797⟩⟩,⟨⟨(R u65 Z126 65),(R u106 Z2356 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z747 u16 16),(R u126 Z2793 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u90 Z1340 90) u122 122),Z3578,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R Z1865 u108 108),(R (R Z4164 u63 63) u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩⟩,⟨⟨Z402,Z2426,Z402,Z402⟩,⟨Z970,(R u121 Z2940 121),Z970,Z970⟩,⟨(R u90 Z1434 90),Z3670,(R u90 Z1434 90),(R u90 Z1434 90)⟩,(R u101 Z1995 101)⟩,⟨⟨Z518,(R Z2487 u108 108),Z518,Z518⟩,⟨(R u85 Z1104 85),(R u126 (R Z3207 u122 122) 126),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R (R Z1603 u96 96) u127 127),Z3791,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2055⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z2219 u108 108) u123 123),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z559,(R u50 Z2659 50),Z559,Z559⟩,⟨(R u121 (R u90 Z1265 90) 121),Z3460,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z1808,(R (R Z4033 u63 63) u127 127),Z1808,Z1808⟩⟩,⟨⟨Z141,(R u126 (R u106 Z2372 106) 126),Z141,Z141⟩,⟨(R u50 Z899 50),Z2812,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z3616,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨⟨Z460,Z2435,Z460,Z460⟩,⟨(R Z985 u81 81),(R u121 Z2944 121),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u85 Z1475 85),Z3755,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2016⟩,⟨⟨Z522,(R (R Z2616 u49 49) u59 59),Z522,Z522⟩,⟨(R u85 Z1111 85),(R u126 (R u124 Z3302 124) 126),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3830,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩,(R u121 (R u106 Z2096 106) 121)⟩⟩,⟨⟨⟨Z88,(R u101 Z2304 101),Z88,Z88⟩,⟨(R (R Z589 u28 28) u44 44),(R u124 Z2678 124),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u90 Z1325 90),Z3510,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z1842 u44 44),Z4107,(R Z1842 u44 44),(R Z1842 u44 44)⟩⟩,⟨⟨Z156,Z2387,Z156,Z156⟩,⟨Z941,(R (R Z2856 u117 117) u127 127),Z941,Z941⟩,⟨Z1384,Z3620,Z1384,Z1384⟩,(R u37 Z1913 37)⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R (R (R Z2460 u16 16) u44 44) u64 64),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R Z1015 u28 28),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u126 (R u90 Z1533 90) 126),Z3761,(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩,Z2028⟩,⟨⟨Z543,Z2636,Z543,Z543⟩,⟨(R u21 Z1140 21),Z3325,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u106 Z1753 106),(R (R Z3917 u63 63) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u106 Z2148 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z550,Z2647,Z550,Z550⟩,⟨(R u85 Z1168 85),Z3339,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1782,(R (R Z3960 u63 63) u127 127),Z1782,Z1782⟩⟩,⟨⟨(R u65 Z117 65),Z2333,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z622,(R u124 Z2693 124),Z622,Z622⟩,⟨(R (R u90 Z1337 90) u122 122),Z3524,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z1856,(R (R Z4140 u63 63) u127 127),Z1856,Z1856⟩⟩,⟨⟨Z180,Z2415,Z180,Z180⟩,⟨Z956,Z2902,Z956,Z956⟩,⟨(R u90 Z1423 90),Z3665,(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u101 Z1938 101)⟩,⟨⟨Z512,(R Z2482 u108 108),Z512,Z512⟩,⟨(R u85 Z1060 85),(R u126 Z3188 126),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u32 Z1558 32),Z3782,(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2048⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z556,Z2653,Z556,Z556⟩,⟨(R u32 Z1197 32),Z3436,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1799,Z4024,Z1799,Z1799⟩⟩,⟨⟨(R u65 Z128 65),(R u126 (R u106 Z2361 106) 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z812,(R u126 Z2794 126),Z812,Z812⟩,⟨Z1341,Z3579,Z1341,Z1341⟩,(R Z1868 u108 108)⟩,⟨⟨(R u65 Z434 65),(R Z2431 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z980,(R u121 Z2941 121),Z980,Z980⟩,⟨(R u124 (R u90 Z1435 90) 124),Z3716,(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,(R u101 Z1999 101)⟩,⟨⟨Z519,(R u50 Z2560 50),Z519,Z519⟩,⟨(R u85 Z1107 85),(R u126 (R Z3209 u122 122) 126),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u32 (R (R Z1627 u16 16) u28 28) 32),Z3792,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u32 (R (R Z1627 u16 16) u28 28) 32)⟩,Z2056⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z2220 u108 108) u123 123),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z565,(R u50 Z2660 50),Z565,Z565⟩,⟨(R u121 (R u90 Z1271 90) 121),Z3505,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z1811,Z4053,Z1811,Z1811⟩⟩,⟨⟨Z149,(R u126 (R u106 Z2374 106) 126),Z149,Z149⟩,⟨(R u90 Z923 90),Z2813,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z3617,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,(R u101 Z1891 101)⟩,⟨⟨Z470,Z2437,Z470,Z470⟩,⟨Z989,(R (R (R u121 Z2945 121) u122 122) u123 123),Z989,Z989⟩,⟨Z1500,Z3756,Z1500,Z1500⟩,Z2019⟩,⟨⟨Z531,(R (R Z2618 u49 49) u59 59),Z531,Z531⟩,⟨Z1129,(R u124 Z3307 124),Z1129,Z1129⟩,⟨Z1712,Z3832,Z1712,Z1712⟩,(R u121 (R u106 Z2100 106) 121)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u101 Z2310 101),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u124 Z2681 124),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u90 Z1326 90),Z3512,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z1843 u44 44),Z4110,(R Z1843 u44 44),(R Z1843 u44 44)⟩⟩,⟨⟨Z158,Z2389,Z158,Z158⟩,⟨Z944,Z2859,Z944,Z944⟩,⟨(R Z1389 u123 123),Z3652,(R Z1389 u123 123),(R Z1389 u123 123)⟩,(R u101 Z1932 101)⟩,⟨⟨(R u106 Z500 106),(R (R (R Z2461 u16 16) u44 44) u64 64),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1019,(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),Z1019,Z1019⟩,⟨(R u126 (R u90 Z1544 90) 126),Z3762,(R u126 (R u90 Z1544 90) 126),(R u126 (R u90 Z1544 90) 126)⟩,Z2031⟩,⟨⟨Z545,(R Z2641 u123 123),Z545,Z545⟩,⟨(R u21 Z1142 21),Z3327,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R (R Z1761 u97 97) u114 114),Z3919,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,(R u106 Z2152 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z551,(R u50 Z2648 50),Z551,Z551⟩,⟨(R u32 Z1187 32),Z3341,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1785,Z3977,Z1785,Z1785⟩⟩,⟨⟨(R u65 Z118 65),Z2344,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z690,(R Z2696 u114 114),Z690,Z690⟩,⟨(R (R u90 Z1338 90) u122 122),Z3525,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z1857,Z4150,Z1857,Z1857⟩⟩,⟨⟨Z182,Z2417,Z182,Z182⟩,⟨(R Z957 u17 17),Z2903,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u124 (R u90 Z1424 90) 124),Z3666,(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,(R u101 Z1986 101)⟩,⟨⟨Z515,(R Z2484 u108 108),Z515,Z515⟩,⟨(R u85 Z1062 85),(R u126 Z3200 126),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u32 Z1559 32),Z3784,(R u32 Z1559 32),(R u32 Z1559 32)⟩,Z2050⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z2195 u44 44) u59 59),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z557,Z2654,Z557,Z557⟩,⟨(R u32 Z1199 32),Z3437,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z1800,Z4027,Z1800,Z1800⟩⟩,⟨⟨(R u65 Z129 65),(R u106 Z2366 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z824 u96 96),(R (R Z2802 u114 114) u117 117),(R Z824 u96 96),(R Z824 u96 96)⟩,⟨Z1358,Z3613,Z1358,Z1358⟩,(R Z1869 u108 108)⟩,⟨⟨Z455,(R Z2432 u127 127),Z455,Z455⟩,⟨Z982,(R u121 Z2942 121),Z982,Z982⟩,⟨(R u124 (R u90 Z1436 90) 124),Z3721,(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,Z2009⟩,⟨⟨Z520,(R u50 (R Z2564 u49 49) 50),Z520,Z520⟩,⟨(R u85 Z1108 85),(R u126 (R Z3210 u122 122) 126),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z3823,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩,Z2061⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z2221 u108 108) u123 123),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z586 u16 16) u28 28),(R u50 Z2663 50),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u121 Z1277 121),Z3506,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1818,Z4061,Z1818,Z1818⟩⟩,⟨⟨Z150,Z2382,Z150,Z150⟩,⟨(R (R Z932 u81 81) u114 114),Z2851,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z3618,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,(R u101 Z1895 101)⟩,⟨⟨(R u90 Z488 90),(R (R (R Z2458 u16 16) u44 44) u64 64),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1011 u28 28),(R u124 Z3096 124),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u32 Z1503 32),Z3758,(R u32 Z1503 32),(R u32 Z1503 32)⟩,Z2022⟩,⟨⟨Z539,Z2623,Z539,Z539⟩,⟨(R u21 Z1130 21),Z3321,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u50 Z1728 50),Z3861,(R u50 Z1728 50),(R u50 Z1728 50)⟩,(R u121 Z2102 121)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u101 Z2316 101),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u124 Z2682 124),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u90 Z1328 90),Z3514,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z1844 u44 44),(R (R Z4113 u63 63) u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩,⟨⟨Z161,(R Z2408 u63 63),Z161,Z161⟩,⟨Z945,(R Z2884 u64 64),Z945,Z945⟩,⟨(R Z1390 u123 123),Z3654,(R Z1390 u123 123),(R Z1390 u123 123)⟩,(R u101 Z1933 101)⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z2464,(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1031,(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),Z1031,Z1031⟩,⟨(R u126 (R u90 Z1545 90) 126),Z3763,(R u126 (R u90 Z1545 90) 126),(R u126 (R u90 Z1545 90) 126)⟩,Z2042⟩,⟨⟨Z546,(R Z2642 u123 123),Z546,Z546⟩,⟨(R u21 Z1144 21),Z3328,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1765,Z3930,Z1765,Z1765⟩,(R u106 Z2161 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z554,(R u50 Z2650 50),Z554,Z554⟩,⟨(R u32 Z1191 32),Z3432,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1796,(R (R Z3980 u63 63) u127 127),Z1796,Z1796⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z2354 u42 42) u62 62),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z724,Z2753,Z724,Z724⟩,⟨(R (R u90 Z1339 90) u122 122),Z3572,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z1860,(R (R Z4153 u63 63) u127 127),Z1860,Z1860⟩⟩,⟨⟨(R Z298 u69 69),Z2421,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z969,(R u121 Z2939 121),Z969,Z969⟩,⟨(R u124 Z1430 124),Z3668,(R u124 Z1430 124),(R u124 Z1430 124)⟩,(R u101 Z1987 101)⟩,⟨⟨Z516,(R Z2486 u108 108),Z516,Z516⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u126 (R Z3205 u122 122) 126),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1591,Z3789,Z1591,Z1591⟩,Z2051⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z2217 u108 108) u123 123),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z558,Z2657,Z558,Z558⟩,⟨(R u32 Z1200 32),Z3439,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1801,Z4030,Z1801,Z1801⟩⟩,⟨⟨(R u65 Z130 65),(R u126 (R u106 Z2367 106) 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z883,Z2806,Z883,Z883⟩,⟨(R (R Z1362 u25 25) u28 28),Z3614,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,(R Z1870 u108 108)⟩,⟨⟨Z459,(R Z2433 u127 127),Z459,Z459⟩,⟨(R Z983 u81 81),(R u121 Z2943 121),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u124 Z1440 124),Z3746,(R u124 Z1440 124),(R u124 Z1440 124)⟩,Z2011⟩,⟨⟨Z521,(R (R Z2615 u49 49) u59 59),Z521,Z521⟩,⟨(R u85 Z1109 85),(R u126 (R u124 Z3301 124) 126),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3829,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩,(R u121 (R u106 Z2093 106) 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u37 Z2278 37),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z2666,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u90 Z1322 90),Z3508,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z1839 u44 44),(R (R Z4064 u63 63) u127 127),(R Z1839 u44 44),(R Z1839 u44 44)⟩⟩,⟨⟨Z155,Z2383,Z155,Z155⟩,⟨Z936,(R (R Z2854 u117 117) u127 127),Z936,Z936⟩,⟨(R (R Z1366 u28 28) u59 59),Z3619,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨⟨(R u106 Z489 106),(R (R Z2459 u16 16) u64 64),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1014 u28 28),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u32 Z1514 32),Z3760,(R u32 Z1514 32),(R u32 Z1514 32)⟩,Z2025⟩,⟨⟨Z542,Z2630,Z542,Z542⟩,⟨(R u21 Z1133 21),Z3322,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u106 Z1749 106),Z3881,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u121 Z2106 121)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u101 Z2317 101),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z615 u108 108),(R u124 Z2690 124),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u90 Z1331 90),Z3515,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z1847,Z4124,Z1847,Z1847⟩⟩,⟨⟨Z174,Z2409,Z174,Z174⟩,⟨Z946,(R Z2885 u64 64),Z946,Z946⟩,⟨(R Z1391 u123 123),Z3656,(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R u101 Z1936 101)⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z2465,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1036,(R u124 (R (R Z3104 u108 108) u122 122) 124),Z1036,Z1036⟩,⟨Z1553,Z3764,Z1553,Z1553⟩,Z2044⟩,⟨⟨Z547,(R Z2644 u123 123),Z547,Z547⟩,⟨(R u85 Z1157 85),Z3335,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1771,(R (R Z3939 u63 63) u127 127),Z1771,Z1771⟩,(R (R (R u106 Z2164 106) u108 108) u122 122)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2739505 ok2739505)
