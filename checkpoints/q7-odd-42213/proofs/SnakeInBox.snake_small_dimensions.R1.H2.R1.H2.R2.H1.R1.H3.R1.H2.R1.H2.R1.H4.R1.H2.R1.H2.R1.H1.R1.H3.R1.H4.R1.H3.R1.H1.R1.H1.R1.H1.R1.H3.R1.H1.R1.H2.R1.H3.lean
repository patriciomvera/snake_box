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
private def s2751468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155772080156) (lf 57349) (lf 57349)) (lf 29140078370853) (lf 7896134315035445444742) (lf 62129856897103)) (node (node (lf 110512261111943) (lf 100067638165556) (lf 110512261111943) (lf 110512261111943)) (lf 1532067) (lf 53331750395977) (lf 140753462083774)) (node (node (lf 99516339658901) (lf 131955757547606) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136010772) (lf 999920078253867162) (lf 3506487)) (node (lf 828750302635278472) (lf 12685058205) (lf 1892455) (lf 3408241))) (node (node (node (lf 2483200005) (lf 123155906297886) (lf 2483200005) (lf 2483200005)) (lf 30239724216359) (lf 1695949) (lf 62129856716849)) (node (node (lf 774704907479523460) (lf 116560447045686) (lf 774704907479523460) (lf 774704907479523460)) (lf 12684992653) (lf 114912724066449) (lf 3252619)) (node (node (lf 30238650343447) (lf 136354877866086) (lf 30238650343447) (lf 30238650343447)) (lf 170428463505430) (lf 123709890928797) (lf 3162439)) (node (lf 10478164998020038606868) (lf 12819226783) (lf 62129454243941) (lf 3383707))) (node (node (node (lf 4764852231) (lf 13422362659) (lf 4764852231) (lf 4764852231)) (lf 100617059360903) (lf 14832771277) (lf 9445818463007429755056)) (node (node (lf 7674638256168252850312) (lf 15033983072) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452263) (lf 14430134419) (lf 3408153)) (node (lf 118207768879239) (lf 101717107875993) (lf 123710025195735) (lf 3391821)) (node (lf 88521357615247) (lf 55530505183301) (lf 66528037642313) (lf 9664552976))) (node (node (node (lf 40133852209159) (lf 16107462768) (lf 40133852209159) (lf 40133852209159)) (lf 97318121808009) (lf 7449731143) (lf 17181909176)) (node (node (lf 29138736029715) (lf 15772221512) (lf 29138736029715) (lf 29138736029715)) (lf 97318524493969) (lf 188022797295638) (lf 3408169)) (node (lf 153933305790484) (lf 12819325107) (lf 8265145767599913156766) (lf 3473761)) (node (lf 88521223381137) (lf 56629748359175) (lf 1080992019110232232) (lf 10201366552)))) (node (node (node (node (lf 1335429) (lf 131951865233436) (lf 1335429) (lf 1335429)) (lf 55528088969221) (lf 40136939708425) (lf 16175194343)) (node (node (lf 92919001325701) (lf 116560312827956) (lf 92919001325701) (lf 92919001325701)) (lf 3288703013) (lf 53331750363153) (lf 2105569)) (node (node (lf 117110136316053) (lf 15033262176) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447589) (lf 53332555767885) (lf 3211583)) (node (lf 87421711769747) (lf 4228341815) (lf 1612345848116068390) (lf 3506545))) (node (node (node (lf 11074084997) (lf 15771877406) (lf 11074084997) (lf 11074084997)) (lf 56627600613383) (lf 1695939) (lf 13577312605488242360368)) (node (node (lf 96216999387271) (lf 126456051843126) (lf 96216999387271) (lf 96216999387271)) (lf 3288719399) (lf 132506252353737) (lf 3350935)) (node (node (lf 47832447000599) (lf 16644923512) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957911) (lf 121510330736797) (lf 3375433)) (node (lf 6936696433977169445004) (lf 21475344444) (lf 66528037642343) (lf 9663963152))) (node (node (node (lf 9597689991) (lf 14362001443) (lf 9597689991) (lf 9597689991)) (lf 6715398561535624495238) (lf 15906480325) (lf 15168323762)) (node (node (lf 1812127763) (lf 15436636262) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715618958) (lf 1531274456545656852) (lf 3522841)) (node (lf 118209782145171) (lf 136901614280873) (lf 15101321431) (lf 3359063)) (node (lf 122606352326807) (lf 117111747322053) (lf 136905372803303) (lf 86871619387416))) (node (node (node (lf 40133852209157) (lf 100066832859176) (lf 40133852209157) (lf 40133852209157)) (lf 8560118005452542083208) (lf 14966989007) (lf 15906611389)) (node (node (lf 29139004497941) (lf 123159530176596) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833321) (lf 122609976631495) (lf 3522857)) (node (lf 101715094462613) (lf 1548349) (lf 193520556818524) (lf 3391845)) (node (lf 725166411895472272) (lf 98531217785703672605851654) (lf 1941739) (lf 131951596797976)))) (node (node (node (node (lf 1597575) (lf 92369580261406) (lf 1597575) (lf 1597575)) (lf 88255274414894044026257412) (lf 12101532530700077023240) (lf 16175194287)) (node (node (lf 110511187435657) (lf 126455917625396) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 123709085573321) (lf 17249018097)) (node (node (lf 117110136283269) (lf 15435874404) (lf 117110136283269) (lf 117110136283269)) (lf 846777897163571348) (lf 123709890978005) (lf 3408193)) (node (lf 837756402579759250) (lf 4228243487) (lf 128108608413863) (lf 3424633))) (node (node (node (lf 11074183301) (lf 11275624488) (lf 11074183301) (lf 11074183301)) (lf 88859811084653856798556166) (lf 1925339) (lf 141303419347177)) (node (node (lf 113811198713999) (lf 136351656640566) (lf 113811198713999) (lf 113811198713999)) (lf 4228243495) (lf 8855446076609906966728) (lf 3383707)) (node (lf 84023517546408279781031942) (lf 855785096552530086) (lf 1826911) (lf 3490121)) (node (lf 8117414155484147122316) (lf 1597507) (lf 66527500754985) (lf 100065222246416))) (node (node (node (lf 10134610055) (lf 819235) (lf 10134610055) (lf 10134610055)) (lf 26940786663433) (lf 15906480269) (lf 827477)) (node (node (lf 14161191059) (lf 16643981379) (lf 14161191059) (lf 14161191059)) (lf 7583703087) (lf 120960574963908) (lf 3522847)) (node (lf 118209782145159) (lf 1116994424628641944) (lf 15101321375) (lf 3277149)) (node (lf 8191210140627843104910) (lf 918844288368394372) (lf 136904835915945) (lf 98966247473176))) (node (node (node (lf 40134926016521) (lf 116559507521576) (lf 40134926016521) (lf 40134926016521)) (lf 10994736881380318609442) (lf 16040845519) (lf 15839494332)) (node (node (lf 46732801155093) (lf 15772319828) (lf 46732801155093) (lf 46732801155093)) (lf 12550840499) (lf 118211594469526) (lf 3260715)) (node (lf 88520954912905) (lf 4094074909) (lf 1013431976714698912) (lf 3506535)) (node (lf 1335331) (lf 127008023060679) (lf 62129722662989) (lf 92369446043676)))) (node (node (node (node (lf 1089541) (lf 13087522846) (lf 1089541) (lf 1089541)) (lf 810742502202319010) (lf 1044945627757707400) (lf 131407143362735)) (node (node (lf 95117487743109) (lf 136351522422836) (lf 95117487743109) (lf 95117487743109)) (lf 15906250925) (lf 123709085573265) (lf 3162371)) (node (node (lf 17044108140563) (lf 16643981412) (lf 17044108140563) (lf 17044108140563)) (lf 1499191) (lf 121510733455517) (lf 3522881)) (node (lf 33537051025429) (lf 12819325087) (lf 1044962122311188646) (lf 3539321))) (node (node (node (lf 1105927) (lf 12215148598) (lf 1105927) (lf 1105927)) (lf 127005338443943) (lf 6241787981) (lf 9445818464107210014928)) (node (node (lf 6493974569610265067656) (lf 14228676692) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702695) (lf 14430150867) (lf 3293455)) (node (lf 87421443301511) (lf 855784546461073558) (lf 53332690001951) (lf 3244363)) (node (lf 10551960982613777399830) (lf 1630403) (lf 62129454227497) (lf 116557896908816))) (node (node (node (lf 7305658333200028598407) (lf 1925155) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10920940892388331929608) (lf 6376005711) (lf 25233924200)) (node (node (lf 14161240211) (lf 123158724870216) (lf 14161240211) (lf 14161240211)) (lf 7583703081) (lf 120960574849172) (lf 3227943)) (node (lf 7896026205551489900678) (lf 4228341787) (lf 14967038159) (lf 3318163)) (node (lf 123705863954589) (lf 47834058006599) (lf 132506789159081) (lf 109961363914776))) (node (node (node (lf 84122371432583) (lf 126455112319016) (lf 84122371432583) (lf 84122371432583)) (lf 1925293) (lf 1712209) (lf 16040845503)) (node (node (lf 117108257235091) (lf 14362116182) (lf 117108257235091) (lf 117108257235091)) (lf 12550824083) (lf 6376104027) (lf 3391797)) (node (lf 6789122479188201341064) (lf 12685107381) (lf 1153045214430625952) (lf 3260783)) (node (lf 1368227) (lf 118211393151111) (lf 16175177901) (lf 13087506460))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469802012) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357437477) (lf 8486430125394151096454) (lf 62129856897071)) (node (node (lf 84122371432581) (lf 12080144436) (lf 84122371432581) (lf 84122371432581)) (lf 1925307) (lf 62128917192781) (lf 15973728446)) (node (node (lf 117108525703317) (lf 136353804124246) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447603) (lf 1810525) (lf 3522871)) (node (lf 828750302635262088) (lf 12684992669) (lf 61029808136231) (lf 3441009))) (node (node (node (lf 4630683653) (lf 10604019742) (lf 4630683653) (lf 4630683653)) (lf 56628003282983) (lf 1679555) (lf 62129454063665)) (node (node (lf 918828892453707908) (lf 117659958689846) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906349229) (lf 132506252353741) (lf 3260675)) (node (node (lf 47830836387863) (lf 16107044971) (lf 47830836387863) (lf 47830836387863)) (lf 170427993604118) (lf 15101305037) (lf 3227975)) (node (lf 88521223397525) (lf 860289795624386718) (lf 66527500755045) (lf 83572547584016))) (node (node (node (lf 2617434119) (lf 13423108168) (lf 2617434119) (lf 2617434119)) (lf 127005875364007) (lf 15906513101) (lf 1859795)) (node (node (lf 7674638256168252833928) (lf 819267) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226767) (lf 8043744303020015894674) (lf 3424537)) (node (lf 118209782161559) (lf 136901614297257) (lf 15101321435) (lf 3178833)) (node (lf 105014166282395) (lf 55531042054213) (lf 66528037642281) (lf 131951059927056))) (node (node (node (lf 40134925950983) (lf 16643981347) (lf 40134925950983) (lf 40134925950983)) (lf 6789194545579406164104) (lf 5302181903) (lf 16712007864)) (node (node (lf 46730922074131) (lf 131954818023496) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849705) (lf 188022327394326) (lf 3424553)) (node (lf 1261021641035644936) (lf 12819325083) (lf 1843297) (lf 3490145)) (node (lf 123705863938201) (lf 56630687948871) (lf 1117020816129196200) (lf 126454038577176)))) (node (node (node (node (lf 1597573) (lf 136349911810076) (lf 1597573) (lf 1597573)) (lf 55528894341157) (lf 44535120453641) (lf 132507192058063)) (node (node (lf 110511187370117) (lf 117659824472116) (lf 110511187370117) (lf 110511187370117)) (lf 4094042157) (lf 62127843385361) (lf 17249018097)) (node (node (lf 99516339626117) (lf 15772418144) (lf 99516339626117) (lf 99516339626117)) (lf 103916265447573) (lf 53332555767837) (lf 3277119)) (node (lf 102815008792731) (lf 4228341791) (lf 13208364209916567142438) (lf 3539313))) (node (node (node (lf 13221568645) (lf 131951999451166) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 1794255) (lf 13577312604388730732592)) (node (node (lf 113809185431687) (lf 12214689846) (lf 113809185431687) (lf 113809185431687)) (lf 4228259887) (lf 123709085524113) (lf 3482023)) (node (node (lf 47832446984211) (lf 136355548954736) (lf 47832446984211) (lf 47832446984211)) (lf 105015777091735) (lf 14832803997) (lf 3408201)) (node (lf 8117288054694580748428) (lf 175926021685296) (lf 62129454243913) (lf 10939924496))) (node (node (node (lf 10134560903) (lf 14362632278) (lf 10134560903) (lf 10134560903)) (lf 8486322024707295297670) (lf 13758931085) (lf 991333)) (node (node (lf 10134659219) (lf 1925187) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 121510330785941) (lf 3522845)) (node (lf 100615985488007) (lf 136901614280857) (lf 123710025162911) (lf 3473751)) (node (lf 122606218076311) (lf 112713432342661) (lf 132506789404873) (lf 10200834072))) (node (node (node (lf 40134925950981) (lf 11274838056) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034123400) (lf 16040730831) (lf 17181802716)) (node (node (lf 46731190542357) (lf 14227898452) (lf 46731190542357) (lf 46731190542357)) (lf 132503030800529) (lf 122609976631447) (lf 3162411)) (node (lf 88520954929289) (lf 4094124085) (lf 193520556818512) (lf 3359079)) (node (lf 1008894837821505688) (lf 118211393167559) (lf 1958123) (lf 136349643374616)))) (node (node (node (node (lf 1335443) (lf 98966650126366) (lf 1335443) (lf 1335443)) (lf 99517413531813) (lf 12101532530700077006856) (lf 132507191861423)) (node (node (lf 110512261177481) (lf 12080472116) (lf 110512261177481) (lf 110512261177481)) (lf 11879686309) (lf 132505178595529) (lf 17249018081)) (node (node (lf 6641530511650192507012) (lf 876644) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 828761849185206420) (lf 15101305051) (lf 3440961)) (node (lf 981886983818403986) (lf 11732412989545260630046) (lf 131407143526599) (lf 3449251))) (node (node (node (lf 13221666949) (lf 12080021539) (lf 13221666949) (lf 13221666949)) (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 132507057856721)) (node (node (lf 96217938911367) (lf 13422362691) (lf 96217938911367) (lf 96217938911367)) (lf 7449468967) (lf 8855378520966094717072) (lf 3178761)) (node (lf 87421443301523) (lf 855785096552530070) (lf 53332690034775) (lf 3539273)) (node (lf 8117414157133615890572) (lf 565315) (lf 57731273269289) (lf 9664225296))) (node (node (node (lf 11208417415) (lf 1335396) (lf 11208417415) (lf 11208417415)) (lf 57727112224777) (lf 8707854109071898083468) (lf 827445)) (node (node (lf 10403111059) (lf 16644595832) (lf 10403111059) (lf 10403111059)) (lf 3288703017) (lf 120960574963860) (lf 3178789)) (node (lf 6715326495144419672198) (lf 1116994424494424216) (lf 14967070935) (lf 3211615)) (node (lf 8191210140627843072142) (lf 954873085387358340) (lf 128108608430249) (lf 100065759117336))) (node (node (node (lf 40134926082057) (lf 117659019165736) (lf 40134926082057) (lf 40134926082057)) (lf 1433773) (lf 14966972559) (lf 140753327849660)) (node (node (lf 46731190509573) (lf 131955623329876) (lf 46731190509573) (lf 46731190509573)) (lf 12148170899) (lf 122060220711062) (lf 3309867)) (node (lf 101715631349909) (lf 4094009373) (lf 1153045214564941984) (lf 3539303)) (node (lf 303139) (lf 118210990497927) (lf 62129722662957) (lf 98966515908636)))) (node (node (node (node (lf 1409359877) (lf 109961766567966) (lf 1409359877) (lf 1409359877)) (lf 774711505958748292) (lf 1044949476249747592) (lf 16040714415)) (node (node (lf 95118293082253) (lf 12214362166) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 132505178595473) (lf 3187075)) (node (node (lf 30238247673875) (lf 15435915366) (lf 30238247673875) (lf 30238247673875)) (lf 34638307581975) (lf 14832853149) (lf 3547567)) (node (lf 51129237069845) (lf 105015642808479) (lf 1071984270166769830) (lf 3187075))) (node (node (node (lf 1006706695) (lf 1597475) (lf 1006706695) (lf 1006706695)) (lf 100616656707719) (lf 6241755205) (lf 9445818464107210014896)) (node (node (lf 7674566190327676371080) (lf 14362001475) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819243183) (lf 14698586323) (lf 3277077)) (node (lf 100615985504407) (lf 101717107974313) (lf 53332689936415) (lf 3260747)) (node (lf 10551960982613777399822) (lf 1728707) (lf 66527500738633) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 1335403) (lf 1122313) (lf 1122313)) (lf 10920940892388331913224) (lf 7449747535) (lf 141303956185273)) (node (node (lf 7748434236364146507923) (lf 13422592072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695639569) (lf 1761367) (lf 3309863)) (node (lf 7896026205551422750854) (lf 12819341499) (lf 122609976598687) (lf 3375457)) (node (lf 88521357598865) (lf 56630151028807) (lf 136904835670185) (lf 116558433779736))) (node (node (node (lf 110510650499207) (lf 11275165736) (lf 110510650499207) (lf 110510650499207)) (lf 1433763) (lf 53331750412361) (lf 17181819102)) (node (node (lf 99516339626131) (lf 126458199326806) (lf 99516339626131) (lf 99516339626131)) (lf 6863008549520194945170) (lf 14967087323) (lf 3522869)) (node (lf 720660063086346376) (lf 12685107357) (lf 1053968771877191842) (lf 3285391)) (node (lf 1466531) (lf 127007486173319) (lf 15906480301) (lf 109961632350236))))) (node (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1106053) (lf 1106053)) (lf 29139809902597) (lf 8486466157489704943750) (lf 13503521126143666798638)) (node (node (lf 92918464454789) (lf 13087703092) (lf 92918464454789) (lf 92918464454789)) (lf 1053944579064430754) (lf 53331750395921) (lf 2105593)) (node (node (lf 99516071190661) (lf 15033204832) (lf 99516071190661) (lf 99516071190661)) (lf 101716973740197) (lf 53332555817045) (lf 3178813)) (node (lf 32437673631771) (lf 851282596235411612) (lf 1612349146718330950) (lf 3457393))) (node (node (node (lf 9463472261) (lf 126454441230366) (lf 9463472261) (lf 9463472261)) (lf 30239321546759) (lf 1794253) (lf 13577312605488510992464)) (node (node (lf 9961593105863934074886) (lf 123157516910646) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906218125) (lf 123709085556881) (lf 3293443)) (node (node (lf 30238247673863) (lf 16108052592) (lf 30238247673863) (lf 30238247673863)) (lf 1396149973036613654) (lf 15101304989) (lf 3293511)) (node (lf 103914654638235) (lf 175926021685296) (lf 57731273498697) (lf 85771570872336))) (node (node (node (lf 4764917767) (lf 14227767331) (lf 4764917767) (lf 4764917767)) (lf 127005338427527) (lf 14027432077) (lf 1859763)) (node (node (lf 1543675923) (lf 1597540) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 1744981) (lf 3473689)) (node (lf 100615985488019) (lf 136901614297241) (lf 123710025195679) (lf 3391829)) (node (lf 122606352326811) (lf 55530236715013) (lf 62129453998121) (lf 136349106503696))) (node (node (node (lf 40133315338245) (lf 16644333688) (lf 40133315338245) (lf 40133315338245)) (lf 8560118009301034123428) (lf 7449862223) (lf 140754200363192)) (node (node (lf 46731190509587) (lf 136352864600136) (lf 46731190509587) (lf 46731190509587)) (lf 132503030849681) (lf 1540282755446259734) (lf 3457321)) (node (lf 153933305790472) (lf 12550824091) (lf 53332690051153) (lf 3514795)) (node (lf 123705863938193) (lf 56630687883271) (lf 893035) (lf 10201423896)))) (node (node (node (node (lf 1204359) (lf 10603487262) (lf 1204359) (lf 1204359)) (lf 88253503491431971867082756) (lf 12101532530700077023300) (lf 132507192058031)) (node (node (lf 110512261111941) (lf 123157382692916) (lf 110512261111941) (lf 110512261111941)) (lf 7315267629) (lf 62128917192721) (lf 17249018081)) (node (node (lf 117108525670533) (lf 131956428636256) (lf 117108525670533) (lf 117108525670533)) (lf 103915996881045) (lf 53332555702301) (lf 3350935)) (node (lf 120407194837147) (lf 4228309039) (lf 128108608643271) (lf 3252619))) (node (node (node (lf 11074117765) (lf 136350046027806) (lf 11074117765) (lf 11074117765)) (lf 56628540137479) (lf 1925327) (lf 132507192107241)) (node (node (lf 96217938927759) (lf 15772074038) (lf 96217938927759) (lf 96217938927759)) (lf 3288719375) (lf 132505178546321) (lf 3514795)) (node (lf 47832447049751) (lf 100617327796375) (lf 14832738461) (lf 3424585)) (node (lf 8117414157133615939732) (lf 21475344432) (lf 62129454243881) (lf 92368640737296))) (node (node (node (lf 11208302727) (lf 15033172003) (lf 11208302727) (lf 11208302727)) (lf 1384489) (lf 15906611405) (lf 991317)) (node (node (lf 10403094675) (lf 16107044931) (lf 10403094675) (lf 10403094675)) (lf 3288719401) (lf 117112149942421) (lf 3359007)) (node (lf 118208171532423) (lf 136901614182553) (lf 15101321423) (lf 3490135)) (node (lf 105014031999119) (lf 117111478853765) (lf 132506789404841) (lf 10939990040))) (node (node (node (lf 22541666230281) (lf 13087604776) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034107016) (lf 14966972615) (lf 17181802684)) (node (node (lf 29138736029701) (lf 126458065109076) (lf 29138736029701) (lf 29138736029701)) (lf 1080961229026328720) (lf 122060220809414) (lf 3195179)) (node (lf 101715631349911) (lf 4094124061) (lf 193520556802128) (lf 3424615)) (node (lf 1008894837821505680) (lf 127007486189767) (lf 1925347) (lf 86871887822876)))) (node (node (node (node (lf 1597587) (lf 100066161770526) (lf 1597587) (lf 1597587)) (lf 99517145063557) (lf 1044949476249747652) (lf 16040911055)) (node (node (lf 110512261243017) (lf 15772057652) (lf 110512261243017) (lf 110512261243017)) (lf 12685025453) (lf 114912858284177) (lf 17248952545)) (node (node (lf 7822122132367603810436) (lf 1925220) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846776247694688404) (lf 123709890977949) (lf 3473729)) (node (lf 1286173) (lf 105015911309471) (lf 1071984270166999238) (lf 3473785))) (node (node (node (lf 13221798021) (lf 12080930868) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 1679437) (lf 132507057856689)) (node (node (lf 113810124955783) (lf 13423370312) (lf 113810124955783) (lf 113810124955783)) (lf 7449600047) (lf 8855446076609906933904) (lf 3211529)) (node (lf 100615582834835) (lf 828762948696850582) (lf 53332690034719) (lf 3162443)) (node (lf 1302559) (lf 581699) (lf 66528037642341) (lf 13087408144))) (node (node (node (lf 13355901063) (lf 15435874339) (lf 13355901063) (lf 13355901063)) (lf 10920940892388331929636) (lf 1695823) (lf 696373)) (node (node (lf 12013723795) (lf 116561655005256) (lf 12013723795) (lf 12013723795)) (lf 7583703085) (lf 117112082825364) (lf 3227941)) (node (lf 7895918115861830975622) (lf 4228358203) (lf 122610245099679) (lf 3277151)) (node (lf 88521357631641) (lf 954875284410613892) (lf 136905372803273) (lf 10201096216))) (node (node (node (lf 79790579942186610048679940) (lf 123156577386536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1417379) (lf 16040714383) (lf 17248936159)) (node (node (lf 83418980840616371454885892) (lf 136353669906516) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12550856883) (lf 999917328870719638) (lf 3326251)) (node (lf 101715094446217) (lf 11658617006051033448476) (lf 9445746397716005126304) (lf 3309933)) (node (lf 319523) (lf 127007083520135) (lf 13429720636300764741676) (lf 100066027552796)))) (node (node (node (node (lf 2483101701) (lf 116558836432926) (lf 2483101701) (lf 2483101701)) (lf 810742502000967812) (lf 1044949476249731208) (lf 8855513644349823500462)) (node (node (lf 112710479126669) (lf 13087719478) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 123709085556937) (lf 3195139)) (node (node (lf 47830433718291) (lf 15772467302) (lf 47830433718291) (lf 47830433718291)) (lf 1396149973036613654) (lf 123709890928845) (lf 3178821)) (node (lf 51131384569883) (lf 12819292335) (lf 1071983720075411622) (lf 3219847))) (node (node (node (lf 2617319431) (lf 1335363) (lf 2617319431) (lf 2617319431)) (lf 127005875314855) (lf 7315628109) (lf 9445818464107209818288)) (node (node (lf 7674638247921714299016) (lf 14362894422) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040468655) (lf 14295916691) (lf 3277079)) (node (lf 118208171548823) (lf 101717107974297) (lf 52232909938719) (lf 3293515)) (node (lf 10551960982613777367054) (lf 1859779) (lf 66527500738601) (lf 9664495632))) (node (node (node (lf 22541129293831) (lf 1925283) (lf 22541129293831) (lf 22541129293831)) (lf 92919941079177) (lf 5436465167) (lf 17181909224)) (node (node (lf 1220629) (lf 126457259802696) (lf 1220629) (lf 1220629)) (lf 7583703057) (lf 52232641372183) (lf 3326247)) (node (lf 1253401) (lf 12685107379) (lf 14967038111) (lf 3408225)) (node (lf 123705863954585) (lf 56630687899719) (lf 1117024664621465800) (lf 117657945423896))) (node (node (node (lf 92919001325703) (lf 131952670539816) (lf 92919001325703) (lf 92919001325703)) (lf 1532079) (lf 62127843434569) (lf 17181819070)) (node (node (lf 117108525670547) (lf 14362173526) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 14967070931) (lf 3359031)) (node (lf 828750302635278484) (lf 103915996946589) (lf 59930162274341) (lf 3342703)) (node (lf 1859747) (lf 127008023044231) (lf 1080994218401956012) (lf 116558702215196))))) (node (node (node (node (node (lf 1204357) (lf 10469859356) (lf 1204357) (lf 1204357)) (lf 55528894308389) (lf 1646665) (lf 13503516619794991923246)) (node (node (lf 110510650499205) (lf 109963242962996) (lf 110510650499205) (lf 110510650499205)) (lf 1417261) (lf 62128917192777) (lf 2105585)) (node (node (lf 117108257235077) (lf 126458870415456) (lf 117108257235077) (lf 117108257235077)) (lf 101716973740181) (lf 53332555816989) (lf 3277117)) (node (lf 50029859676187) (lf 1564735) (lf 1612349146718330918) (lf 3482023))) (node (node (node (lf 10000343173) (lf 10604077086) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 1925325) (lf 13577312605488510992432)) (node (node (lf 87420906365063) (lf 12214632502) (lf 87420906365063) (lf 87420906365063)) (lf 1433647) (lf 132505178579089) (lf 3326211)) (node (node (lf 47830433718279) (lf 16643981419) (lf 47830433718279) (lf 47830433718279)) (lf 105015777091763) (lf 14832804045) (lf 3342663)) (node (lf 103914654638229) (lf 175926021685296) (lf 57731273498665) (lf 86871082516496))) (node (node (node (lf 4765048839) (lf 14228414548) (lf 4765048839) (lf 4765048839)) (lf 127005875298439) (lf 14832738501) (lf 1728691)) (node (node (lf 1812111379) (lf 15435874371) (lf 1812111379) (lf 1812111379)) (lf 16040452239) (lf 51132995510293) (lf 3490073)) (node (lf 118208171532435) (lf 101716973658265) (lf 123710025162959) (lf 3539285)) (node (lf 105014166282391) (lf 97926681115943859833552900) (lf 66527500509225) (lf 85772107743256))) (node (node (node (lf 22541666164741) (lf 98967321215016) (lf 22541666164741) (lf 22541666164741)) (lf 8560081976655523119240) (lf 14027448519) (lf 17248788669)) (node (node (lf 15944596496389) (lf 117661971955796) (lf 15944596496389) (lf 15944596496389)) (lf 97318390276241) (lf 1540282755446259734) (lf 3506473)) (node (lf 153933305774088) (lf 855787295844221082) (lf 1585320401457348688) (lf 3539297)) (node (lf 123705863905425) (lf 98530627489893313900199942) (lf 909419) (lf 15771828248)))) (node (node (node (node (lf 1335431) (lf 10940039198) (lf 1335431) (lf 1335431)) (lf 88255274378863047984037892) (lf 12101532526851584983048) (lf 16175194319)) (node (node (lf 92919001391241) (lf 12080414772) (lf 92919001391241) (lf 92919001391241)) (lf 4094009381) (lf 101553901283135817486237712) (lf 17248952545)) (node (node (lf 117110136348821) (lf 136354475212896) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163571364) (lf 12839352759550854397980) (lf 3375425)) (node (lf 102815008776339) (lf 4228309023) (lf 131407277777095) (lf 3375481))) (node (node (node (lf 13221601413) (lf 11274616867) (lf 13221601413) (lf 13221601413)) (lf 88858040197222780681601030) (lf 1794243) (lf 132507192107217)) (node (node (lf 113810124972175) (lf 131953610063926) (lf 113810124972175) (lf 113810124972175)) (lf 7449485359) (lf 132506252353681) (lf 3547567)) (node (lf 47832446984199) (lf 105015642742935) (lf 8265136760400524181660) (lf 3457353)) (node (lf 8117414157133615939724) (lf 21475328048) (lf 66527500755017) (lf 98965710602256))) (node (node (node (lf 13355786375) (lf 15033720928) (lf 13355786375) (lf 13355786375)) (lf 22542605918217) (lf 14832738445) (lf 991285)) (node (node (lf 12013707411) (lf 16107724912) (lf 12013707411) (lf 12013707411)) (lf 62125695688745) (lf 121510330671253) (lf 3490079)) (node (lf 118209782210711) (lf 833265998702641304) (lf 123710025097375) (lf 3539287)) (node (lf 8191075032088930599054) (lf 117111747289221) (lf 136904835915977) (lf 92369177608216))) (node (node (node (lf 40133852274697) (lf 109962437656616) (lf 40133852274697) (lf 40133852274697)) (lf 385069) (lf 16040714439) (lf 17181671612)) (node (node (lf 46730922074117) (lf 14227955796) (lf 46730922074117) (lf 46730922074117)) (lf 12282405043) (lf 122060220809366) (lf 3244331)) (node (lf 101715094462601) (lf 4094074925) (lf 1153045214564942032) (lf 3457383)) (node (lf 1008894837687255184) (lf 113812943986823) (lf 1941613) (lf 10940022812)))) (node (node (node (node (lf 873787397950718084) (lf 10603749406) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413499013) (lf 936859236700815496) (lf 16040911023)) (node (node (lf 86321394720901) (lf 131953475846196) (lf 86321394720901) (lf 86321394720901)) (lf 11879686285) (lf 132506252353743) (lf 141303956250849)) (node (node (lf 1237015) (lf 16107044964) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 14832853205) (lf 3506497)) (node (lf 15944730714125) (lf 12819325111) (lf 1071984270166999206) (lf 3506553))) (node (node (node (lf 7231862348606289805445) (lf 12214255651) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96218610196615) (lf 5436448837) (lf 141303419347121)) (node (node (lf 44533509398537) (lf 14227767363) (lf 44533509398537) (lf 44533509398537)) (lf 7449468943) (lf 8855446076609772716176) (lf 3326217)) (node (lf 118207768879251) (lf 855785096552431766) (lf 53332690001999) (lf 3195211)) (node (lf 52231030431767) (lf 1614019) (lf 62129454227529) (lf 109960827043856))) (node (node (node (lf 13356032135) (lf 15436374118) (lf 13356032135) (lf 13356032135)) (lf 10920940888539839889416) (lf 5436465223) (lf 2039929)) (node (node (lf 12013756563) (lf 117661166649416) (lf 12013756563) (lf 12013756563)) (lf 3288670225) (lf 990909030104334484) (lf 3211559)) (node (lf 7896026205551489900690) (lf 4094124059) (lf 14967070879) (lf 3293535)) (node (lf 88521357631633) (lf 1630279) (lf 136905372803241) (lf 13087473688))) (node (node (node (lf 79791760605864921497911300) (lf 11275108392) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532077) (lf 8781650092566125265038) (lf 17248936127)) (node (node (lf 99516071190675) (lf 123159664394326) (lf 99516071190675) (lf 99516071190675)) (lf 12282388627) (lf 1794139) (lf 3211569)) (node (lf 101715631349897) (lf 103916399665309) (lf 1153045214564843680) (lf 3211631)) (node (lf 1351843) (lf 127008023109831) (lf 16175177933) (lf 10469531676)))) (node (node (node (node (lf 4630585349) (lf 117658348077086) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 12175328519692063703106) (lf 1974385)) (node (node (lf 112710479093893) (lf 109963377180726) (lf 112710479093893) (lf 112710479093893)) (lf 15906218149) (lf 132505178579145) (lf 3227907)) (node (node (lf 17044108140551) (lf 131956831289446) (lf 17044108140551) (lf 17044108140551)) (lf 170428463505446) (lf 15101305045) (lf 3342661)) (node (lf 51131384569877) (lf 12819292319) (lf 1908841) (lf 3416479))) (node (node (node (lf 4764803079) (lf 1597603) (lf 4764803079) (lf 4764803079)) (lf 127004935774343) (lf 100344827939109294114897932) (lf 9445818464106941382832)) (node (node (lf 7674638256168252850316) (lf 15033172035) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 14698602707) (lf 3375385)) (node (lf 100615582834823) (lf 136901614297269) (lf 12913148743045081579550) (lf 3342667)) (node (lf 88521357615255) (lf 1613893) (lf 57731139051561) (lf 126453501706256))) (node (node (node (lf 22541666164743) (lf 16107044899) (lf 22541666164743) (lf 22541666164743)) (lf 101716705222823) (lf 6375989319) (lf 140754200363192)) (node (node (lf 15944596496403) (lf 13422649416) (lf 15944596496403) (lf 15944596496403)) (lf 91882494582086001678942224) (lf 188022797295686) (lf 3375401)) (node (lf 1261021641035644936) (lf 12685107355) (lf 14966972575) (lf 3440993)) (node (lf 123705863954577) (lf 47833655336967) (lf 1117024664621465768) (lf 123155503644696))) (node (node (node (lf 110511187370119) (lf 136350717116456) (lf 110511187370119) (lf 110511187370119)) (lf 1925295) (lf 62128917192783) (lf 17181687998)) (node (node (lf 117110136283283) (lf 15772336214) (lf 117110136283283) (lf 117110136283283)) (lf 33538661720085) (lf 14698569883) (lf 3473719)) (node (lf 828746454143238280) (lf 12685058221) (lf 13134568226422339960868) (lf 3375473)) (node (lf 1351717) (lf 8486466157489772093634) (lf 1957999) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x137a496c38f0751 0x14ac405492f87ba 0xce427585609263 0x1d7a275c64709fa) (w 0xcca27ec6c30f26 0x1e7c3b4493385de 0x1ac43a484e48ed3 0x24de0b289358d7e)) (q (w 0x14e427249398a72 0x24f62ac84ec9277 0x1ca449fc7a10e91 0x1aac3b785889283) (w 0x89c27286ab8e96 0x1bf24a1c3dd0b66 0x251e35f89458f42 0x19c00149498642))) (q (q (w 0x4a40b0494b80be 0xc5410985fc929b 0x253e32384cd0892 0x1344269803307a1) (w 0x3340c849518976 0x24fc35f41a38346 0x10ca4aac4e112a7 0xc824abc54f0a8a)) (q (w 0x4f42774959825a 0x4cc09c801692b7 0x151c1f584f292bb 0x4441e684d492bf) (w 0x24ee091893a92c3 0x22644b1c6850cd5 0x259e0ee818092cb 0x1c424b4c10909a5)))) (q (q (q (w 0x1e7439b496b8f3e 0x25be3d0875a92db 0x25c61a3834b10fd 0x25ce344837f0cdd) (w 0x173c4bac6850cb9 0x1dbc3c3874a92ef 0x25ee1cf833292f3 0x1d223a2c79f0e89)) (q (w 0x25f626f874992de 0x1d8a4bfc23d0b31 0x260638b87638eca 0xeae1d589838ad6) (w 0x13c24b5c96b0df1 0xf24268498587e2 0x219c1a68898930f 0xfcc279497192e2))) (q (q (w 0x19ba4c5c55d1313 0x2514387498d8d12 0xeb44c8c31f131f 0x26562ea86649327) (w 0x265e3f981090ff9 0x15e24ccc3c909b1 0x17bc338499b8952 0x424433499d8a06)) (q (w 0x424443499f90e2 0x42445049a191aa 0x176c33149a39102 0x226408488f4934b) (w 0x225c08488f2934f 0x26ae3ad856a9353 0x107c37987590e79 0x8ec19a49ad84e2))))) (q (q (q (q (w 0x3fc1798310935f 0x26ce1f980169363 0x1bd613886a90de9 0xcda4dac4b909a5) (w 0xe0433749b78476 0x26ee1c383ac9373 0x22224adc55d12b5 0x265e4cb81010206)) (q (w 0x22024dec52b09a5 0x21a24dfc8670682 0x26fe4df8347067a 0x27063f883410fe9) (w 0x5a4e1c79f0df1 0x19ca469c86511a6 0x13c24e2c52d0bee 0x16d43f049c787e6))) (q (q (w 0xe0418849c98fd2 0x27361cb82849397 0x197a4b5c96b075d 0xd2432f49cf8d0a) (w 0x26ce1dc89b293a3 0x274e0fb81f904d1 0x1c4c3c8c7930f21 0x77428f857293ab)) (q (w 0x27663d0876a93af 0x276e4e985d910c1 0x19ba4eec5230add 0x1bcc13849df8a06) (w 0x278628f898c8de7 0x278e0ee85510aed 0x27962e9823f04d5 0x5a4f3c5251371)))) (q (q (q (w 0x4dc40cc80f1032 0x207a4f4c13d0282 0x27a442588bd12ba 0x7ec19a883892bb) (w 0xbbc4e549e983f2 0x27ae4c783a89397 0x135422385170865 0x194c46d49ed89a6)) (q (w 0xb644b5830093df 0x194c47c496b840e 0x27ce294899893e3 0x264a4fac09102f5) (w 0x263c18e499385b2 0x1f6c1a58888863b 0x1f4419f87d293ef 0xd141a5888093f3))) (q (q (w 0x1c3c1d449f993f2 0x1b8c3c9871293f7 0x139c357874e93fb 0x194c3f044e78e06) (w 0x25d2500c7d113ff 0xd3c3314a038b22 0x281e3c9872c940b 0x282e2088a098ebe)) (q (w 0x1c43d14a0d8ad6 0x1bbc3c6869e941f 0xdfc1424a118006 0x1b8e3c986e29427) (w 0xde45094a158f06 0x25be4b786fc9427 0x1ac635886fd0645 0x1f8237ec2ef0625)))))) (q (q (q (q (q (w 0x28663ed8a178ca2 0xa1250dc2f90c91 0x1a9a50ec37b0706 0xbd432446a78d52) (w 0x287e3b2874c8d53 0x28862dc820704a9 0x272a511c2f50509 0x121c2b549cb8216)) (q (w 0x289e4c083a8944b 0x25f42b44a298ad2 0x28ae243856c92fb 0x1c04356874d09c5) (w 0x1c041914a2d864a 0x19223a6c74d0d5a 0x97c1244a2f86c2 0xb6412c425f8572))) (q (q (w 0x104439886ad0dce 0x24e2356c5c5090e 0x75c3fb49398246 0x1d943984a318f66) (w 0x1b22373c6e70e63 0x28ce0b386c98d5e 0xa51ac11702c9 0x103a51bc6a10d3e)) (q (w 0x1b40b24a398b7e 0x28e60398a389477 0x1fea51ec11702c1 0xcca51fc7f100e6) (w 0x29060fc82431446 0x1ba2521c2ef061d 0x1abc38146e98d5e 0x291611c82848e07)))) (q (q (q (w 0x291e24385c50821 0x1abc37d4a4980e6 0x284650882708df7 0x15b237ec33f0df9) (w 0x121c2064a4b9412 0x1bbe3778270949b 0x103a527c3870d05 0x16fc48b4a5180e6)) (q (w 0x1ce639c841e94a7 0xdde1be83770509 0x1d841bec7870f09 0x29562b6862b0f0b) (w 0x295e1e185b70819 0x155c52cc18d0a01 0x1be43cf86c094b7 0xc2414d82188df3))) (q (q (w 0x288616c8a208433 0x1e2a52ec651122d 0x1abe38c862b0d5e 0xc4252fc0310621) (w 0x1954447429b8536 0x1a4432e4a618ca2 0x2996328888e94c7 0x1b14397c7870e5d)) (q (w 0x35e06b82fa94cf 0x290a534ca6702cd 0x29a45234a6b867e 0x1a7c4a54a6980e6) (w 0xcfc499469f8d42 0x252e09083248d43 0xc94536c94702c9 0x1a6c34c800294df))))) (q (q (q (q (w 0x1a6e3a684e28d33 0x1b14372c7870dc9 0x29c64a984e28e9b 0x592539c5310ad1) (w 0x1e4c3614a75824a 0x58453bc7130d87 0x58253dc3ad14f3 0xc9253ec11701ba)) (q (w 0x7e412f4a7f871e 0x2a06091881484bf 0x208a541c06902cd 0x12e42774a858ca6) (w 0x2a2632988a6950f 0x12e44f64a8b9102 0x5924f6c3b90802 0x2a3e1d78a8d94ee))) (q (q (w 0x1ac2548c39f0d05 0x1cc49b4a938242 0x13943a4856a952b 0x299e5338164952f) (w 0x204254cc1231035 0x192254dc81b00e6 0x2a7e25e8a9d85ee 0x15a406e8a330ecd)) (q (w 0x2a864c0856c9467 0x121c54b4aa3875a 0x2a9e3d08728954b 0x23aa041c0830175) (w 0xd143314aa98ca6 0x2ab63d086de9557 0x1d4a557c65511cd 0x1d4e29f841f12da)))) (q (q (q (w 0x60a041c0970105 0xd2c331496d812a 0xc7618e83ac9563 0x15c2559c33f0cbd) (w 0xefc26c4ab58a96 0x2ae62f78626956f 0xeba55dca1504b1 0x12e426a4a7994f2)) (q (w 0x484536894a957b 0x9643a6816694db 0x96255fc0730b8a 0x2b0e2e28ac180e6) (w 0x2b16009800f02a9 0x19b2563c0eb0fe9 0x2b40604ac98532 0x2b3634b865e9597))) (q (q (w 0x556003800502a9 0xa12567c09b0365 0x151c2764ad18c2e 0xbbc52f8a6a95a7) (w 0x12fc2a084ec94bf 0x2b5e26084f095ab 0x1b43db4ad98292 0x154433f4adb80e6)) (q (w 0xbc410d830e95bb 0x25042074adf84ee 0x2b8e2e7866295c3 0x189c3c9c7930f05) (w 0xc4a3b6c5870eda 0x2b9608281830052 0x148c573c49d0af1 0x22544ab881295d3))))))) (q (q (q (q (q (q (w 0x1e1c3b74895910a 0x1e1e24b85768edf 0x255e24b85470aed 0x23ca556caad0ed5) (w 0xcd2575c8d50baa 0xcd2576c4f10b22 0x1cb2577c21f022e 0x1cb6209862b0f26)) (q (w 0xd9a3c9c2430661 0x42426a43678316 0x2bce245841295e3 0x15e257ac4b915e1) (w 0x11440514af78886 0x1a9e353800295f3 0x13ca57dc54109e5 0x16f448b4afd8a92))) (q (q (w 0x91c19a4aff8b86 0x2c0e1ee8a2c9603 0xcc24e6c39d1399 0xe7433e8b058582) (w 0x24cc15f8334960f 0xa6c1894b0985de 0x1c002815a8537 0x2c2e2ff868282b7)) (q (w 0x2c3616c82d70f85 0x24ca38cc71b0e31 0xf742c44b0f939a 0x2c4e05784769623) (w 0x2c561778b071425 0x2c5e25485cb0835 0x55e0ac800d02ad 0x5663b58aa7081d)))) (q (q (q (w 0x1e8a3b5c0530661 0x147c2694aa78916 0x2c6e01584d49633 0x2c5a368c71b0da1) (w 0x1c641d64b1d87ea 0x171c2e188e2963f 0xbbc09d897a9643 0xa141cc867e9647)) (q (w 0xb414e821a964b 0x7ec17d429d83ee 0x10161dc840485f7 0xffa30ec5eb0c39) (w 0xee420143ff8772 0x15ee1de857a8807 0x130a200c3b90801 0xedc1ea44c38776))) (q (q (w 0xf461db83d087ab 0x9221e9c3b707a5 0x7e4125424983f2 0x17f62f485fc8497) (w 0x87210dc1f70435 0x7dc10c421d83ee 0x35e1b280d68433 0x17d21b2c33d1645)) (q (w 0x7d411745f58bca 0x8ce0fa8232845f 0xf1a118c1f50461 0xed41f343c78766) (w 0xfa61da83e887cf 0x1812106c1f30419 0x179c30346058bce 0x83e0f9820e8c0f))))) (q (q (q (q (w 0x262a108c1f30421 0x2044f2498b829a 0x297e19f8a5e93cb 0x2c42041c1e10105) (w 0xd0c4d24b118b4a 0x29fe0968a7e9647 0x2b7a564c37f1591 0x10bc4a84adf8502)) (q (w 0x253e2f4894e92a3 0xa352c6a50005 0x1a8c001469d8d3a 0x1a8e37582708007) (w 0x9c2375c6ed04e1 0x1cd420f42718de2 0x1bc639b841e8ddb 0x107a39ac73b083d))) (q (q (w 0x1cfc20f47378e7a 0x10fe3a0843e883f 0x10fa366c7a10d99 0x1d94363443f8f3e) (w 0x1b3e3b286ce8d8f 0x1c82365c71b0d95 0x1e6c351471b8f36 0x1bb63cd86ec8d47)) (q (w 0x1baa34ec79d0d39 0x1e7437846eb8f3a 0x1b563c686d48de3 0x1c8a36cc78d0db1) (w 0x1dec3bc47218f1a 0xe3bd80028e47 0x1cd2138c77b04e1 0x1d6435c47358ef6)))) (q (q (q (w 0x1c963ac87248d73 0x1a9239dc7590ead 0x1d6439b46a58eb2 0x1b7638686dc8e6f) (w 0x5a35bc70d0d6d 0xeec00b44298852 0xede1db80168777 0x5a386c83b002d)) (q (w 0xee400b43b18762 0xef61de80168773 0x5a211c423002d 0x21b400b442f885e) (w 0x1cfe46280168e7b 0x5a3a0c8b5002d 0x233c00b47579172 0x1d9645e80168eb3))) (q (q (w 0x5a3bcc89d002d 0x1f5c00b477b9192 0x1e6e46080168f1b 0x5a3cec885002d) (w 0x1fe400b479f8f6a 0x5600a8432802f 0x10ca3d0c83f0865 0x44219400b8016)) (q (w 0x10ce42e87a08023 0x35a2bdc1fd0af5 0x7c438640d783f6 0xec641e83b08e1b) (w 0x1cf21dec1fd0779 0x214c39f473d9062 0x1d0642187408e7f 0x1d623abc8470ead)))))) (q (q (q (q (q (w 0x212c3b2475990c2 0x1de641c87788ecb 0x1e323bdc8570ef5 0x213c3cd478d8f9a) (w 0x1e7641a879c8f37 0x5a3cfc7ab0f3d 0x290419b40178fde 0x1eae21289508f43)) (q (w 0x1ed6008800b0775 0x1f5e25e867b0c1e 0xe3c4ac898f0749 0x1f5c2a687b48ff3) (w 0x12f425d85e90bee 0x1ed628f84d30cd6 0xeea3ebc07f1639 0x134c26c84bd079a))) (q (q (w 0x16f446d483b8a3e 0xa410d483f8b8e 0x234a42ec3130536 0x24a40058011002a) (w 0x4fc09a83b690db 0x22761c78958910b 0x4245ac7030641 0x19ba45cc5430a9a)) (q (w 0x23062fe88bd8546 0x19ac26c88c58892 0x872467c51f1193 0x174c4f282690526) (w 0x27341994951847e 0x27564ea83a893cb 0x290625485d90835 0x2c9e326864b11d5)))) (q (q (q (w 0x2ca644383dd1121 0x19ec33f82c50745 0x22141dc84189657 0xc4a596c135027e) (w 0x2cc61778b2f842a 0x2cce44b85b5111d 0x2cd645385b5115d 0x2cde41185bb1035)) (q (w 0x2ce62da85c111b5 0x2cee45385bb113d 0x2cf62d185b5123d 0x15ba460c8c10cd5) (w 0xeda59fc54d092e 0x2d0626c8969097a 0x2d0e40d838f113d 0x2d16325864f111d))) (q (q (w 0x231633588c509a1 0xdc43fc4b478a3e 0x182411e85968ff3 0x96c50a862a9693) (w 0xb6e16d806d091a 0xc3a50ac369075d 0x2b7c1788b4b8062 0x2d36243841295bf)) (q (w 0x96a525ca4b0825 0x29543b3857d0dd2 0x1cc16c8a2b1496 0xa7c2fe4b4f890e) (w 0x88c1148a1096a3 0x17bc2ff86269423 0xbc456f831096a7 0x96c02d80c295bf))))) (q (q (q (q (w 0x2d5612681ff053a 0x161a5abc11b146d 0x120c20f4b59844e 0x17f43384b5b88fe) (w 0x2d760d9809b013a 0x59a5afc5f10c49 0x26743154b6181ce 0x14d42b4499d8ada)) (q (w 0xdd41c9850716c7 0x1bac5ad87050e12 0x1c161aa86f50d46 0x9625b2c2f106cd) (w 0x19ea5b3c1650636 0xeba5b4c5ff0a62 0x2c9c47a4b6b85b2 0x17942f3862696db))) (q (q (w 0x7d40f9825496df 0x13040a380da96e3 0x1ba43648b6681b7 0x4c400186bc96cf) (w 0x17d235ec0430263 0x1a9a2fac7370eea 0x59407780e3024a 0x38c0b0477582ce)) (q (w 0x17c3534b738236 0x2dcc3ba8b7580ce 0x2dce08d83208eeb 0x96410482250d4e) (w 0x2dd65b98b7504b6 0x2dde2e185b91231 0x208c5bcc55d0cfd 0x2d8e2828b6296f7)))) (q (q (q (w 0x1a9c071811902c1 0x2dfe22685fc96fb 0x11c45c0c55310d9 0xc525c1c67d0cfe) (w 0xc5210bc10b042e 0x26725c2c0dd03fe 0x1c5438b837d0ec6 0x2e2605780be970f)) (q (w 0xdd61ba82710e0d 0x1b0c0b38b8504b5 0x2df45ad47078dc6 0x194448c4b7d96c6) (w 0x2e2e5b68b27170b 0xf340a681470779 0x15ec1f8841709e2 0x2d725c6c4b90c92))) (q (q (w 0x1ef4401852b021e 0xe00186ba96bb 0xbcc277814d076d 0x2d54149821a8d77) (w 0x15a429886bb062a 0x134c26a8503079a 0x1e6437484b9049a 0x28a149c7970ec6)) (q (w 0x39c35e444b8896 0x59c0b2825901be 0x271a35dc6e90d92 0x4440b08779022e) (w 0x2ddc14980dd01fe 0x20e43cc86c90972 0x192c5ae42938f62 0x271e01a83d08d7b)))))))) (q (q (q (q (q (q (q (w 0x14ac5aac10f09a5 0x13b25c7c4b916bb 0x123435e4b918aba 0xdf43cb8763133a) (w 0x1af630f86590f2a 0x2e4e08d80df02c1 0xe345b3869f0ddd 0xebc1b983ad0712)) (q (w 0x2e4c3748b710e32 0x2e4e3cc869f8d92 0x16c5c682ef0525 0x1ba45b881b50d76) (w 0x15ea149cb770f32 0x53c32484f50b26 0xa4c2c9c89f05de 0xeb41c386830bd6))) (q (q (w 0x12e43cc87190aba 0x1e541be8b6f1726 0xfc420b429396ee 0x19c432484cf0af6) (w 0x16c2f782ef062a 0x20a440a881b03fe 0xe4412a82590c4e 0xbf438282b1056a)) (q (w 0x11e425c8b6f16e2 0xeb4382c99d090e 0x2e4c14983af06e6 0x1e6437487190d7a) (w 0x1234243847916de 0xdf43cb8763133a 0x2ddc5c586590f2a 0x189c14883748527)))) (q (q (q (w 0xe341c386830bfe 0x15741d683af0712 0x2d740f546bd96de 0x1af625c82fd0d7a) (w 0x14ac3fa814f09dd 0x17fc31385ef0ce2 0x15741d683870d06 0xa1c2fe4b958972)) (q (w 0x19c426b87050892 0x14ac08783ad075e 0x57435e8b9503d6 0x12e45b8861f0ac6) (w 0x89c2c446bd96ee 0x2e4e5c986588e0b 0xbcc3bc83eb0015 0x2e344c584ed05de))) (q (q (w 0x145c2c9855d0972 0x189c2f786710a4e 0xe1c34185eb0bfe 0x2e4c35d805b075a) (w 0x6540f581b50aba 0x11e424382930d7a 0x1c642b1815d133a 0x1ba45b887970ec6)) (q (w 0x1e541be8b6f0f32 0x2e2c25c8b770cb2 0x164e32588c28527 0x192c47c42938526) (w 0x19ba149c2930d77 0x19b45c186bd889a 0x2e361f5893c9707 0x19bc226851710d9))))) (q (q (q (q (w 0x149c4c34b938cda 0x33408889b2972b 0x154c28084d309da 0x2e345ca886d0a2e) (w 0x1cb24d9c4b910ca 0x19c426b85ef077e 0x1a7a396c52b021e 0x26725cbc8d1124e)) (q (w 0x202c5cb87670f16 0x239403984870e5a 0x1cb625c8b771366 0x26725cbc11109a5) (w 0x121c383875f0f06 0xbbc4d988e500e6 0x240c5bb872d1162 0x1a92149cb8b0526))) (q (q (w 0x15f4315470781be 0x121c209872d84b6 0x1c641d74b9980e6 0x2ddc5cdc6590f32) (w 0x23d25cec29306d2 0x2e6447286511366 0x281c1be891916ee 0xebc38987150dc6)) (q (w 0xa4c1b48b9d1206 0x2e7628489ac8527 0x2e7e03983c30825 0x30a5d0c2250645) (w 0x59204bc097010e 0x18925d1c05f023e 0x2d5a5d2c5e50bce 0x1cc0b24b57824a)))) (q (q (q (w 0x134c53e84ee974f 0x15b42b585030a62 0x4841904a7d8972 0x26260a689889753) (w 0xa4a5d5c6d10371 0x374269429385b2 0x2ebe2ad84f2975b 0x17c0b2804304ad)) (q (w 0x13b25d8c6e90d92 0x1a1c33d4bb387e2 0x2ede1cf867e976b 0x1c0c0b282510645) (w 0xecc51c42518d92 0x1a1c33f4a39876a 0x17ac1608a129773 0xe243794bbb83f2))) (q (q (w 0x7d40f98256977b 0xe00180f4977f 0x3d615782a90b0d 0x2f0603380ef02cd) (w 0x2f0e22f84650b09 0x143a5e2c6c90f31 0x28dc3a880e301be 0x6f25e3c7390e6a)) (q (w 0x1962156c2ab055a 0x12e426b4bc5978a 0xea41ab81ba9793 0x2e8c51b86ef0716) (w 0x2e8e1b483a88377 0x1cc2084bcb870e 0x2f3e25c8b54979b 0x15aa5e8c0c50005)))))) (q (q (q (q (q (w 0x14ec0dd845d88ba 0x6ee3538131083e 0x104a5e9c035076d 0x3fc39f4bd58912) (w 0x13c44b084d307e6 0x39c0dd4bd78972 0x236c0398167018a 0x2144489811717ae)) (q (w 0x2eb40b041bb9186 0x11ec3764bad8972 0x236c10884110da6 0x402f80451762) (w 0x2eb408b81bb17ae 0x2e3c40185070a1a 0x1b2436887310ec6 0x19643cc87970e32))) (q (q (w 0x244c17e82cd05a6 0x2f5a000c5031186 0xea2022cbad022e 0x39c0cf86a5177a) (w 0x11446d807302ce 0x46c0928b8f1006 0x1e6438c86c9175a 0x244c16682d30cb2)) (q (w 0x428188c310a2 0x6ee02f8a748003 0x63258001164d 0x236a108ca8711d5) (w 0x59439f807312c2 0x12e408b81510292 0x29d647586c90422 0x229c12881170421)))) (q (q (q (w 0x193432c879914ea 0x1e5c3b185690a62 0x4439f42118cb2 0x842128c00b002a) (w 0x96a000c64b0002 0x2612108c20900ce 0x1b9412c49858972 0x1d3412d4a758d8a)) (q (w 0x18242cd4bad82ce 0x12e408784d69763 0x2f4e0fb8bd2977b 0x19ea5ecc1210645) (w 0x17e43364bdb8c1e 0xa125efc37f17bb 0x1a1c3374be195be 0x2e6c5f2c36917c7))) (q (q (w 0x45c10f833897cf 0x2fae00a83b897d3 0x140c2b485311771 0x1d8c149891717ce) (w 0x1c641d683870f2e 0x192c00086590f32 0x15ac23c841a8003 0xedc3af85310096)) (q (w 0x258426984ed0196 0x1145eb84d10d86 0x167c59388530972 0x20fc2d8891107e2) (w 0x592022c0010b7a 0x14c408b856909fa 0x2f5e25c84ed09e2 0x1b420d84ad0f79))))) (q (q (q (q (w 0x140c5938bd700b6 0xfc457f859f008a 0x20fc2de85b11222 0x184450940018002) (w 0xb3416986f2808b 0x1834121859697af 0x2fb63438bde97cf 0x1d92000c0010d75)) (q (w 0x23fc00a800b0022 0x15ac504841297df 0x1c2e38583929413 0x2fc61d689fd04b1) (w 0x2fce1f9815109e1 0x1a1c5ef89cd0cfd 0x2fde25c84f497eb 0x2e0a505ca0b0ad9))) (q (q (w 0x2f7c4e6867d008a 0x11649488650d0e 0x19aa5c1ca1317c1 0x21b42fb863d0882) (w 0x19f42a985590576 0x2f7c5c186110cf6 0xd4449488650d0e 0x29dc0b34045808a)) (q (w 0xa4c022892a94ef 0x40ae824d1206 0x1163b1856c8003 0x104a149caad04b1) (w 0xc82556c6c50e5e 0x11842c44b83928a 0x2f8611385a716b2 0x2fe63b9870317b1)))) (q (q (q (w 0xf9a5d9c4b91765 0x2f842c48bfb8e4e 0x1d6c36489d90eea 0x6ea5fec2270ece) (w 0x2ff63b38bfd0d92 0x198a5ffc65111a9 0x1a443304c018b92 0xf42602c33f1807)) (q (w 0x301e26984d5088e 0x19b2604c00701fe 0x2f417286351426 0x27b432e80af0936) (w 0x44426a802f0d22 0x15460481530e82 0x210c25c84ef09da 0xb145924c0b91c2))) (q (q (w 0x30365ef867f0cf6 0x40ae8c0b17fd 0x1cc46d8adb00b6 0x1d0c21c848e9817) (w 0x1d8c38d8a7d0ad2 0x2f8438083e70d8e 0x89c5fc83250b12 0x187c2cf85c911ba)) (q (w 0x17c0398a630242 0x2a6c5a18bff00da 0x14c4039889f049a 0x46028c0b0aba) (w 0x59a247c07311b6 0xa6c38980dd0d86 0x1c6e1c389cd075a 0x2e8a3a1cc05113d))))))) (q (q (q (q (q (q (w 0x1d5c3618a5f0e26 0x45c0a8814902ca 0x2a6e19f866094fb 0xcfc5218a5f0435) (w 0xa145098bdc9747 0x13b402a81529817 0x12e46048c0f89de 0x304e32888a09823)) (q (w 0x3014453815d1822 0xefc2074c158002 0x1b14088872f09aa 0x5341eb81650772) (w 0x302427784ed022e 0x30546098c178972 0x301445388390b7e 0x1d0e000848f0e86))) (q (q (w 0x134426a85031465 0x305600583d09467 0x111c269830b0cd9 0x19845198c150892) (w 0x14c434585530ab2 0x13c2456c4b9115a 0x111c60a4c1982a6 0x304a60dc4d309aa)) (q (w 0x1d0c60288a7115a 0x305a3a1c48f0002 0xc9411388dd10ae 0x100c3078681070e) (w 0x1a2c32e859f0b92 0xc64608814d09da 0x59435f894502ba 0x22b625c84ef022e)))) (q (q (q (w 0x1a2c602c6090cf5 0xc9411388ed183b 0x4840b286bf128a 0x1c0c3b94c1f871e) (w 0x3032611c31f1843 0x2074345884711e2 0x251c1924c1f983e 0x44568c1e928f)) (q (w 0x307e60b8c10915b 0x22b63a1848f1159 0x1b343af845d0379 0x4840b286bf0d86) (w 0x309627c853e88bb 0x309e1c3868b0cfd 0x48441186911819 0x24544298c2714de))) (q (q (w 0x89c60e8910984f 0x22b40008651184e 0x28ca456c743091e 0x157440e4a338972) (w 0x309e2ae8b42983b 0x306c18584cf17c5 0x154c2ac86611052 0x28cc25c868b0aba)) (q (w 0x307660e8c298a62 0x48460e4c2b871e 0x30760008c2b14de 0x208a616c55d1035) (w 0x1972617c38f0aba 0x30ce3458c318b92 0x6744024c3591da 0x43c0dc83a90ad2))))) (q (q (q (q (w 0x306c36687130ebe 0x59448e86bf0d86 0x30a432e81210b92 0x14c434585530ab2) (w 0x30a661a8c2b0972 0x30a2615cc3311b9 0x123c0008c1d044e 0x29b260ec8ad0e86)) (q (w 0x26042b44a6d871e 0x30d62ae88169853 0x2d8c16983571739 0x6e41d683a90ad2) (w 0x88436687130ebe 0x59453786bf0d86 0x1574411812108ba 0x244c42888c3185e))) (q (q (w 0x27121abc5310ca2 0x307222ec6910702 0x123c3a188ad06ae 0x89c149858886af) (w 0x163432442938b4e 0x198c276848f8bc2 0x1d0e19f82ef0972 0x19b2456c14f12f5)) (q (w 0x2ffc46d4b638d0a 0x227c3a18bfe973b 0x3076126807311b6 0x1d0e44f874311a9) (w 0x29244308c171055 0x45c0b286c50e5e 0x12e427684ef07ae 0x294e2e28a52982f)))) (q (q (q (w 0xbbc19f848f0cc5 0x57425c8c1109da 0x1d340b2448f849a 0x45c61bc2590e9b) (w 0xbbc1988933043e 0x2fc410f83349873 0xcfc61c838714fa 0x23cc45082d905de)) (q (w 0x305c0da848e94fb 0x9343a18a5314fa 0x1b0c51a8334891f 0xeb45f88713043e) (w 0xbbc19f8c39070e 0x238c44f82d90b72 0xcfc456474391b6 0x1944453882305de))) (q (q (w 0x6dc0b248ad8002 0x1ccc38c86c9075a 0xb641e18b9f1412 0x1c6c61c4b9f890e) (w 0x245445382ef067e 0x297416c8b9f10a6 0x1c6e4568a530002 0xd5c60e848f0e86)) (q (w 0x2f4c26a448f8002 0x5443a081110dfa 0x198c60485e115da 0x2ffc19f82ef0972) (w 0x93403988db113e 0x28cc1df8a08915b 0x44437e4a09890e 0x5443ac8bd314bb)))))) (q (q (q (q (q (w 0x198c2f08a3315da 0x282445782ef067e 0x93453e84b91812 0x1c6c456874314a6) (w 0x123c29888ad0e86 0x19fa247c3570002 0x1dcc2c4471b8d0a 0x28fc46e869f044e)) (q (w 0x4444f68b8f07ee 0x13bc1eb80550e82 0x238446f824d09da 0x236c2dc82d91166) (w 0x1a7e25c8c0900e6 0xa3a1c0731859 0x5842b4819b018e 0x1b3436187630372))) (q (q (w 0xeb438787130e2e 0x14c43a1838f0242 0x19c17e88d50d3e 0xb64459884100be) (w 0x236c328807311c6 0xfdc4f6419b80e6 0xa4c3a088dd0222 0x13b427783d700aa)) (q (w 0x238446d84b91812 0x238c46d82d917fe 0x484546469f8336 0xc646138c2d075a) (w 0x66c47182d90d3e 0x1d0e0ae8c1e8d3f 0x1d0c456c65111e5 0x294c18c891710c2)))) (q (q (q (w 0x30440da8c168e87 0x1c6a470ca5302ba 0xdf45cc49ed870e 0x1c4c38a86e3140e) (w 0x27b64f683ac9413 0x28ce16c88eb1412 0x28aa51fcb670759 0x1d8c0b38413098e)) (q (w 0x1c4c38b86c3140e 0xb6451989ed090e 0xc644708a530e86 0x123c34f819b0002) (w 0x6742b444c786ae 0x1c4c3af81b90752 0x202435f86c30d9a 0xe3c090810f02ca))) (q (q (w 0x154c2ac882b1836 0x12e449285310aba 0x66c48b865111e6 0x1d0e2638357091e) (w 0x1d9c470c719147d 0x121c4f6c2d90ad6 0x294c26385310e86 0xd5c247819b0d3e)) (q (w 0x7ec0fb830e8337 0x123e2f5867a86af 0x1dd4263ca930d7d 0x2f842c483e70e4e) (w 0xf9e113805f17f2 0x1a7e08b83d709e9 0x59c3a1c4fd0ad5 0x28ce1fe84f08eeb))))) (q (q (q (q (w 0x28fe1f583f317d5 0x228453ec651114d 0x2a4e00883b6951b 0x249400a80110eb1) (w 0x2e3e5c1870e96cf 0xee25ccc6750b35 0x12e44b04b9f81fe 0x22b6456891692c3)) (q (w 0x19225f0c6850001 0x2fae1de83b903f6 0x16642ca82c10491 0x15ee2f6857a97f3) (w 0x17b620d802b0829 0x1b42dc848d13d9 0x3046113831c97ff 0x3fc26a4c17871e))) (q (q (w 0x2d2e5a583109837 0x2d8c26a85e91525 0x7ec1798303060e 0x2e5446086490a2e) (w 0x173c2bd85d50cc2 0x48460b4a938cba 0x25845c68a92983b 0x229c6098a938972)) (q (w 0x66c5f08661067e 0xb1430e4c138002 0x309e33f867b183f 0xc9261cc6bd16c5) (w 0x4460c4c3b822e 0x30e42f4800b147e 0xc0c2ae855316c6 0x192461381fb05e6)))) (q (q (q (w 0x1754330833f171a 0x29ba60cc65d0b9e 0x89c090838f07ce 0x230410b852e87cf) (w 0xe842108a13164a 0x262c33f8c270eb2 0x247c1f3882b0aba 0x217c49288f310c2)) (q (w 0x101c2b18917119a 0x130432385d50b3e 0x173c2bd8c19097e 0x574000819b0cba) (w 0xf9e2fe8b62842f 0x2cac210827706f2 0xe3c18e498b984e 0x307440e4c3d8242))) (q (q (w 0x2f045be4c1d91da 0xda436187630756 0xeb461c87130e2e 0x1dec1c780390022) (w 0x231c48d891d10aa 0x1fb21d5c2d9104a 0x15a461c850b0702 0x203440c8bfd0022)) (q (w 0x89c61e8829102e 0x105a1d5c2d90756 0x2c04383cb0942 0x1efe48e87bf0797) (w 0x30f441483cb0f4d 0x2ffc1d587bf044e 0x30421d5c2d9080e 0x208c4888c2f0242))))))))) (q (q (q (q (q (q (q (q (w 0x15642748c1d0756 0x198419f898b0a62 0x12fc26085d50b3e 0x19742e7857b1832) (w 0x304c10b82d902ba 0x2f84000819b1526 0xdf455c8b628757 0x230429787150702)) (q (w 0xe1c2ff8421075a 0x157433f867b184e 0x158c10b82d90756 0x304c54985d50b3e) (w 0x173c2bd8c19097e 0x40cd8be10cba 0x544279419b82ba 0x13041dd421787e6))) (q (q (w 0xf2e1ea84168757 0xf562fb85270cd5 0x2fa274c9750001 0xb9617287bf815a) (w 0x1844414c3a10cf9 0xcfc58a8ba2923b 0x2d8c316867c9317 0x24746058a130732)) (q (w 0x228c1138a6d103e 0x172447d8bdf1316 0x1cc42588ff049a 0x66c46b84e90d0a) (w 0xda43374a938002 0x28242818b7d875e 0x2a4c48082d9169e 0x235c2df80010d0a)))) (q (q (q (w 0x1e4a504c19b11f2 0x19444734a938736 0x19b414f8a6a969f 0xcfc3428b151316) (w 0x447f884b1317 0x66c451819b049a 0x1c6450a8b6291ff 0x2d643b687730bde)) (q (w 0x2fea5d1c22705b2 0x2764371858916ea 0x1c3c389805f128a 0x19f41c383ad17e2) (w 0x1a145d185ff0c02 0x240447d822705b2 0x13a42cf85d50b9e 0x4504840711fe))) (q (q (w 0x66c47c88bb1092 0x66e090881e8003 0xeb2274c06f17a9 0xe3c19048ff81ea) (w 0x11241e84a098242 0x2e8e5e1856a96eb 0x2f06090838f0379 0x2f0e1c6822b063d)) (q (w 0x1a945ab822d0645 0x16125eac6f30dde 0x116e5d1845b08ae 0x22ca5d1c7770c09) (w 0x2f7e1da83b3081a 0xcc25f0c53b0ad5 0x154c2764bf1846a 0x2d262e68b4897f7))))) (q (q (q (q (w 0x280e2ca8a030b2d 0x2ff62c7846f0805 0x28a5ffc7630f2d 0x9605f80c1004a) (w 0x1982609c4910aed 0x11b42024c198d26 0x22c0828182983b 0x30e634a866a985f)) (q (w 0x136261ec53109bd 0x119c2004c3f8a3e 0x310e5fe867a9883 0x311619a804d02fd) (w 0x15a43a4c74909c1 0x31265ff856a988f 0x312e43b85b510f9 0x18aa626c93f125d))) (q (q (w 0x1fc1dd4c4f891a 0xb742468a5498a3 0x13bc236840298a7 0x60262ac4c109e2) (w 0xf6c2c241818272 0x1e142b643db8c02 0x125405e4c578c52 0x5f4025818298b3)) (q (w 0x24bc5b4858498b7 0xf3410d4b6987ba 0xc4c14d821a98bb 0x31862e0887c98bf) (w 0x1382631c5390ad5 0xb145824c65927e 0x319e25c84f0960b 0x1a8262ecc5d09b1)))) (q (q (q (w 0x19ba3b5c2ef0ed6 0x18f2634c685162a 0xf742724c6b88f2 0x13944bc858498db) (w 0x317662e831298df 0x19ca638c93f09c5 0x12a43204c738a3e 0x7240e581aa98eb)) (q (w 0x72e25485768357 0x138a63bc1f5063d 0x194c4614c798252 0x31f632a88b698f7) (w 0x31fe268803309a5 0x2f4a640c6850cc1 0x320e18b831105e6 0x21aa642c0e902c1))) (q (q (w 0xd24643c16500e6 0x322e1c783ac9913 0x175c463870510d5 0x103424388cd0b92) (w 0x1cbc1d983b50b3e 0x5cc2b94c8d8ede 0x1fe616b87f8991f 0x1d3a648c3b518f1)) (q (w 0x184434048b5916a 0x325629c8c469927 0x12a42b74c97825a 0x4341e684d89933) (w 0x32761f685949937 0x12e44ad4c9f8c2a 0x5400583b092b7 0x32861da87048763)))))) (q (q (q (q (q (w 0x328e307855f0d01 0x220a652c52b0ce1 0x19444614ca78ca6 0x1a4c4f34ca9916e) (w 0x13bc23684f09957 0x32be342866e995b 0x32c6657844d16c5 0x298a4fac1db13e9)) (q (w 0x149c4da4cb38baa 0x32de2e7865c996b 0x135263dcc7b1105 0x21aa65cc4d3088e) (w 0x24f265dc8c71942 0x16cc6504cbd87ee 0x33065c783a8997f 0x24b2661c5ff0b09))) (q (q (w 0x1a3432e4cc58e1e 0x4b42738958998f 0x205c45d84e7871e 0x14c41da85510a92) (w 0x332e34b865c9993 0x205c666c1df0aed 0x1c0c3d98bd9095e 0xa4c2f0877305ae)) (q (w 0xed42c08ca1044e 0x333e461824d0b3e 0x156276805509dd 0x2932668c4490bf9) (w 0x1c02669c3b3076a 0xe3c0dc8cd58d9e 0x13d266bc1211412 0x14c2784cd9829a)))) (q (q (q (w 0x103c4a08c7880a7 0x1f542e280731283 0xed41a4834b10d6 0x17dc1e84cdb8766) (w 0x337e037816499bb 0x1982670c2270d35 0x199c1884ce3869a 0x42457884d90c8e)) (q (w 0x339e2c988d099cb 0x13d2674c4b91729 0x40c4de43f987f2 0x1c0c5044ceb8972) (w 0x26262a5898899db 0xec2677c4bd09a5 0x18f21d8c8cb0022 0x150428048cb8576))) (q (q (w 0x15042a383b099e3 0x33d62a1850099e7 0x198267bc4430cd5 0x33ee3498cf98696) (w 0x148c2b78cc91135 0x33262c988d10d26 0x17244598cbf118d 0xecc2644cbf8baa)) (q (w 0x13cc08b8c8899fb 0x33f43a386c907ee 0x22dc0758c911176 0x140c289851f0762) (w 0x173c459893f0ade 0x27642cf8ca1118e 0x1fda3a3c34b0faa 0x33cc2b787470a4a))))) (q (q (q (q (w 0x173c4598cdb1176 0x27642cf8ca1118e 0x234444d88c3194e 0x31ea3a3ccc90b26) (w 0x19843a3886b0692 0x234432e859311a2 0x197446847478b26 0x15446664c898b26)) (q (w 0x2f643d98817194f 0x1dcc12c870300da 0x21ac1138ca105b2 0x31ec1a583490faa) (w 0x167c36f889b1832 0x164c46887471912 0xd2c51c87d49943 0x21ac32988830cc2))) (q (q (w 0x173c2e888b31186 0x1ca46448ca1118e 0x1d1e2c988d10e8e 0x28e62a1854d0761) (w 0x175466780731165 0xd2c43587d50cba 0x147c63e4c898692 0x28e42b78c891106)) (q (w 0x1d1c4668c31118e 0x226c2c988d11992 0x1a4c2c988d10cc2 0x1523a3c59311a2) (w 0x147c6544a39897e 0xa8c31985fc98fb 0x197463e866f0cd6 0x164c46886930e8e)))) (q (q (q (w 0x32262eb865c98fb 0x33da650c5d10cc5 0x1d1c63e8ca98882 0x31f650387128e8f) (w 0x164c46886930e8d 0x164c66988be8b27 0x32ea3a3c72f0b3e 0x1d1c45985db0b9e)) (q (w 0x1d1e2cf889b0ede 0xd2c3ea8c910001 0x19842c988bf1136 0x230c32988831977) (w 0x1d1c3a585db10d6 0x1d1c3a58cba9993 0xe1c5d44c7b98f6 0x17fc33d867d186a))) (q (q (w 0x2f7c39489d90b0a 0x167c1da8ce30faa 0x22cc24387470dfe 0x231c2c988bf1992) (w 0x226c63d886b0ba2 0x1ca44ec8b689753 0x231c5d488bb17be 0x121c63d886b0ba2)) (q (w 0x1d1c3a58cc91166 0x19742c988bf0b3e 0x2da616c86288e8f 0x21723a3c6850e8d) (w 0x175432e485d812a 0x1d1c65988cc9753 0x194c67c888297bf 0x1d1c46686911186))))))) (q (q (q (q (q (q (w 0x129c04e80c2986b 0x19fc2af85570762 0x1fdc3d98a3105d6 0x3a440b805b00de) (w 0xe1c0b08a0902ca 0x1a2c4e888830642 0x1c0c0948747119a 0x1d2c646874f0d92)) (q (w 0x22cc61a87d51922 0x226c2c988bf17be 0x4a43a786c9190e 0x30d43ea889b1922) (w 0x28121d8cbdf1166 0x22fc1268001186a 0x30d43ea83b10b26 0x167c0ac8cbe8763))) (q (q (w 0xecc1da80730762 0x1f543a388cd1136 0x5665ef88b3186a 0x21ac1d8c5d714c5) (w 0x5663a388cd02b2 0x24722c9c4930c7d 0x1a1c60647478d0e 0x5660ac8ce68f67)) (q (w 0x106a3fbc64b11a1 0x11bc33d489b87da 0x15a24e8c46d119b 0x100c2764a058a72) (w 0x2f7e32788d09463 0x13ba606c1091369 0x2f7c4414c35897e 0x31125efc33d068a)))) (q (q (q (w 0x26ec19c4c45827e 0x230c64087f698f7 0x321e348865e8fef 0x1fde0ac8bdf0fed) (w 0x13425efc3451831 0x1a243354c8d8a3e 0x8f419a4cbb8a3e 0x33260848312997f)) (q (w 0x3336015803302fd 0x5fa58fc387163d 0x17fc33e485d90ba 0x334e2a68bda999f) (w 0xce266dc6d90465 0xcec1884ce7873e 0x33de1c0831499e7 0x1d5a67ec087082d))) (q (q (w 0x23c4008800b002a 0x2d961cc8b6491e3 0x33fe07b81050ead 0x13cc27783fd0755) (w 0x8e4171826a8757 0x1624159822e9a03 0x1254589422f8b0a 0xf6e2d583da9627)) (q (w 0x1e32681c5c10cb1 0x1f9c0058011002a 0x144c25f8cf08fcf 0xd8e1b1819299e3) (w 0x247a682c68915b9 0x19f2683c5af0b82 0x4a41904d09939a 0xa12686c9451a17))))) (q (q (q (q (w 0x19bc33582a306b6 0x24940058b669a1f 0x2d9e25f8bfa924b 0xa6a1b1c363039d) (w 0x14744c34bfb820a 0x4bc5d0820e9a23 0x1bcc37786a50daa 0xb1c23a861c841f)) (q (w 0x21242ae86808dab 0x20341c381290bfe 0x2f6463b83230b0e 0x2dc436f894513b2) (w 0x173c42f885505b2 0x2e860fa859f0baa 0x1382689c1db02f1 0x25640968701143e))) (q (q (w 0x2c444bc84e49a2b 0xb645b8497987ba 0xc44065870c9a2f 0xcc411a8a1314be) (w 0x21640f886a10ed6 0x262a350c33f05de 0x284c18789cd0426 0xbbc0f88859073a)) (q (w 0x7c44c5476b867e 0x7c63b586a110b2 0x1a8603983dd1271 0x13c23b5c4871415) (w 0x4445974d198286 0x26be0a889ae965f 0x346e431864b10a1 0x193442241f183e2)))) (q (q (q (w 0x347e29884e09a3b 0x2142690cbc502c1 0x79c0604d238b7a 0x30644314d25895e) (w 0x345e2e18d169a4f 0x3032694c34b1a35 0x16ec4284d2b8a3e 0xe1c2a4867e9a5b)) (q (w 0x34ac68e4d2f98ee 0x1bfc3b785869a3b 0x34a468e8d269a57 0x349e32383129a3b) (w 0x2142694cc191a35 0x15444eb4d318b6a 0x29fc326880d108a 0x275e0fa86df128a))) (q (q (w 0x2c00880150e19 0x15e4239844f09f6 0x12bc69280c30aee 0xb2c16b87a903ce) (w 0x2efc5b8885f00b6 0x1a2442c89d71a2e 0xd1c431882f1a46 0x34744248d290696)) (q (w 0x2122227c1f1106e 0x7d469783230252 0x1c340408b1c8f53 0x3fc417885510be) (w 0x2c642de85a30b6a 0x1c3625c896110a2 0x215628f8d1f0add 0x21542548d3110bd)))))) (q (q (q (q (q (w 0x287c38688490252 0x1f2c34487a90e02 0x21140f88837089e 0x34b4420470d8c9a) (w 0x25143c786590e1a 0x113c3e586890f52 0x1972386c1f1106e 0x1c3443186890b3e)) (q (w 0x1c3466388628f53 0x218c3448ba0908b 0x113c3e588450e1a 0x31da422c1f1106e) (w 0x20342a8871b070e 0x2514386886317b2 0x210403982570dbe 0x7cc0fa87a9108a))) (q (q (w 0x7c441b844f0f96 0x1ea61a48660889f 0x1c34431844f105e 0x2e84420444f8d12) (w 0x1bfc372825700e6 0x7cc0fa81290646 0x19742cf87a9105e 0x1f2a0f8c1f1106e)) (q (w 0x1f2a0f8c1f119f2 0x7c4330834b0002 0x113c42687a9105e 0x7ce126835083e3) (w 0x19f20f8c1f11a35 0xda433841f58c12 0x2e6c28185ef04af 0xb74246856d0c56)))) (q (q (q (w 0x7c43428d1a889f 0x1c362eb8c8683e3 0x1ea62cb846f0801 0x16622c9c60f0b25) (w 0x280a11fc23f07ea 0xd0c33147cb8c12 0x114415285fc901b 0x1dc35b8b5a905f)) (q (w 0x7c432988328d6f 0xb8456541f190a2 0x20de28f866e9067 0x1382420c4690af1) (w 0x17243e54845822e 0x79c25785768f97 0x213625c8b189093 0x32443eac7f70fa9))) (q (q (w 0x7d634381f48fef 0x2cc2428c10919fd 0x1a3c59f48558676 0x217e2e68d0090b3) (w 0x31523d5c5170f55 0x1a3c3da4863801a 0x254600289508f6b 0x2d024ebc689168d)) (q (w 0x17942fa4b318212 0x2cfe19f8c688beb 0x12d25a0c29b18b9 0x2d6225ac4b70842) (w 0x12f460444b78b4e 0x25460408950968f 0x107a56bc0cb15ad 0x1c1a5acc5050a12))))) (q (q (q (q (w 0x26e2383c1f101ce 0x283c3ec4b718a56 0x11442fe4a0f95b6 0x2e8641781b295b7) (w 0x197a5dfc6890cf5 0x146c4dc4c098686 0x31762bd864898ab 0x31e2634c4490ce5)) (q (w 0x474271495392a6 0x175c6044c7787ba 0x25564aa81609813 0x161a648c355063d) (w 0xf742c242af855e 0x3406094816299ff 0x19ca128c91504a1 0x94268bc5f906fe))) (q (q (w 0x19fa68dc5130a46 0x150c33d86111a1e 0x346c33585f704a2 0x2456429891519a6) (w 0x138a68dc11d09c1 0x30841914d1d87ba 0x4445cf4d239622 0xc8a692c4d3173f)) (q (w 0xf4426b4d298256 0x245c2dd88e29a5b 0xffc02c4b399672 0x34be30b868287ff) (w 0x2b462ce85eb15a1 0x19ea420c8410ae5 0xa342fa4d318d0a 0x33ca699c6250c52)))) (q (q (q (w 0x13c2794cf385de 0xf3467e4d358096 0x1403d83ca99fb 0x48c29e84e09a6f) (w 0x1c9e39383e88a7b 0x59269cc689176d 0x10e42b44d3b8246 0x7c45084d3d8ad6)) (q (w 0x1a660f886989423 0x1a9a34ec1f10d39 0x7c451b46a783e2 0x1a960f886a4946f) (w 0x1bd2379c1f10de5 0x7c437746f583e2 0x1a8e0f886a28ddf 0x9c2375c1f10dd5))) (q (q (w 0x7c4098427183e2 0x26b60f889ac8263 0xdd25ebc1f117ad 0x7c45e3437583e2) (w 0xe0f88002978f 0x2d5a5e8c1f117a1 0x7c45ea4b5783e2 0x7c60f8820e97ab)) (q (w 0x8c2107c6911811 0x1d4269fc6a50db6 0x174440647358e6a 0x1dc34c86b28ea3) (w 0x1ace24386288d33 0x1e6a406c12912a9 0x242c00a800b0022 0x17dc24f86389a83)))))))) (q (q (q (q (q (q (q (w 0x3516353841e9a87 0xea41d7838917ad 0x11ec1ec840c9a8f 0x13040a484ee9a93) (w 0x6c40e281b29a97 0x31a62238c68838b 0x9c6a6c441082d 0x353e1e48cb918fe)) (q (w 0x2a9e3f48aa70fb1 0x354615282a30365 0x166c522c1f91489 0x36427f81929aa7) (w 0x64e0a18a8681b3 0xe1227fc12312a9 0x290a6aac27304fa 0x14cc39c4d578676))) (q (q (w 0x8d45114d598a6e 0x288e1a183370666 0x24b26adc9cd0d05 0x35761c78321131e) (w 0x357e1e6810709b1 0xf3426c8027082d 0x358e19d8b2e9ac3 0x10026b2c11109ad)) (q (w 0x1c841f44d67809e 0xff466c47218e72 0x348e1138d2299b3 0xc7a516c12d1459) (w 0x89c4a54d69844e 0x2a561ee8a949297 0x1ac26b5c6c71909 0x1a9c3934d6d8252)))) (q (q (q (w 0x35be32582508e4f 0x109e218842d084e 0xee2216c12b09c1 0x19f2019c033019a) (w 0x109c49440cd870e 0x10c625c8c8c884f 0x147c494c4b918fd 0x35ce1c689ac9ae3)) (q (w 0x35d6044821504d1 0x35de1c381170671 0x35e61f2812f09c5 0x250a6bdc3450cc1) (w 0x1cc12d4d7d825a 0x14e02b80529aff 0xeba02bc6f50ef9 0x27ac68542ff85fe))) (q (q (w 0x17ac2a8867a93d7 0x360e08483109b03 0x34726c2c5f114a9 0x1a9436d4d87927e) (w 0x30a41d7422f845e 0x17cc2f889ac9853 0x29de53b83ae8be7 0x19aa6c0c68d1b01)) (q (w 0x28a26c4c5e90a4a 0x19f41c3848f0a62 0x140c33683690bd6 0x320432d85e90cd6) (w 0xcfc1c2448f92ea 0x242c6c08d890746 0x9fc13c866d091e 0x196c33e85e90506))))) (q (q (q (q (w 0x9e62f589751902 0x2d5a13fc0230005 0x148455a428380d2 0x80c169825a891f) (w 0x9e613c84268407 0x1204209843b0ad9 0x18434e86f6884f 0x18aa16fc2df00d2)) (q (w 0x49c35345e985b2 0xf5c26f45eb823a 0x242e5ad856a8def 0xa36314828d0c49) (w 0xc8a55ac43d0c49 0x161a6c0c129007a 0x19626c4c2b1056a 0xa4431549d593aa))) (q (q (w 0x119422c86289b17 0x34e62a88d389b1b 0x138a6c7c6890cfd 0x36462f586a707ca) (w 0x7d248ac9151209 0x18944914d93873e 0x365e16e862a9b2b 0x366644f8d391035)) (q (w 0x366e44f83651035 0x1bba6cec2d916dd 0xd944154d9f99b6 0x8412d4da1915e) (w 0x118431240218036 0x34e4411446188ae 0x1bba6d1c8a7120a 0xe926d2c38b0722)))) (q (q (q (w 0x2edc41541998332 0x7ec0fc83309b4f 0x36ae09584e29b53 0x2efa6d6c3691339) (w 0x67c1d44daf8c2e 0xa1613c82849b63 0x28723d0c2790f41 0x9e41bb4a1d84f2)) (q (w 0x273613c89cc86ef 0x2c92509c2791425 0x9e458a4b2584f2 0x2c3e13c8b0e962b) (w 0x2a4f2c27913c9 0x9e4008400b84f2 0x5613c80148023 0x2fd245cc2791171))) (q (q (w 0x9e43d94bf584f2 0x302e13c8c0a8f67 0x262a60ac2791829 0x9e459f498b84f2) (w 0x28fe13c8a3e967f 0x3422687c2791a1d 0x9e45114d0984f2 0x356e13c8d5a9447)) (q (w 0x29126a9c2791aa5 0xb3c315427984f2 0x1e72522c6250c0e 0xe343794db38016) (w 0x356e5828d5a9b6b 0x19c42288d510bf9 0x1de26a8c1b317c6 0x35426dbc00b002a)))))) (q (q (q (q (q (w 0x443bd4d518702 0x35426dcc00b002a 0x105a080c10103aa 0x11642064dbb8126) (w 0x446d9445988be 0x7dc1894db3802a 0xdf43134dbd83f6 0x2c00a873c9b7f)) (q (w 0x370e48e8b249b83 0x284c649c3a11925 0x371e1d082849b8b 0x2caa6e4cb1519e5) (w 0x370c2fe4dcb85e2 0x19bc6e58213089a 0x372418883170cda 0x2d41b181d2889b))) (q (q (w 0xdbc37940b58272 0x254520436386d6 0x37363088a129483 0x1e92697c3a11a5d) (w 0x1e9a3d2c1d503b6 0x1e963d287ed03c2 0x37145f14dcf891a 0x27345f84dc58d0e)) (q (w 0x374605680b897e3 0x1a246e9ca1d0cdd 0x26de09f89b69bab 0x375e17182e90509) (w 0x6b404d818b0509 0xa120d6ca1d0366 0x10121cac39b072a 0x11c42b0439b93a2)))) (q (q (q (w 0x284a4e8c67f0cfa 0x350c3368641057a 0x18f26a1c5f7093e 0xde45098dd70c22) (w 0x17dc335866d0882 0x5400880169bb3 0x155c2af8ddb8016 0x1fbc3438dd91b8a)) (q (w 0x6cc1708a1c9bb3 0x3776250809d0186 0x19f2563cac70fa5 0x284c3374ddf8c2e) (w 0x155c2af8d409bc3 0x12a42ec863e9bc7 0x1824174863a9bcb 0x446e04de78b9a))) (q (q (w 0x36de0088db69b83 0x32fa6f4c6030c51 0xac41184cbf85de 0x87610e82629bd7) (w 0x1a9a36ec6dd0461 0x36ca6f6c0e301de 0x15d26f7c5450a9e 0x137a6f8c695092e)) (q (w 0xa12570c3dd15c2 0x10e42064df3853e 0x20d437e88648873 0x51446946fd83ee) (w 0x1ea42cc41458296 0x18a26fac5d10f53 0x14e44164df78f0a 0x3ac3ef4df986ca))))) (q (q (q (q (w 0x3ac3e44dfb9002 0x14c45854dfd8fda 0x38062e8865e9bff 0x19443268c811231) (w 0x4cc09c88d29c07 0x2d965b282849c0b 0x9aa703c6ab18f1 0x15e2704c2e3046e)) (q (w 0x153c4364e0b895e 0x3106620863e9c1b 0x15d26f8c54f1be1 0x1544460866b0886) (w 0x155c4364e0f8d12 0x384e09987789c23 0x259e03e813912cd 0x2b82566c5d71599))) (q (q (w 0x1c643c54e158a62 0xf9e65883e69c2f 0xc8270cc0470e4d 0x387633e8e1b870e) (w 0xc5c17882130509 0x8b43554e1f8622 0x2a5a355cd9107ca 0x388629b847f07c6)) (q (w 0x2412711c3d718f1 0x8ac2c34e258ca2 0x3ec3fa4e278c06 0x385c1d64e298ef2) (w 0x380c1a48b849c57 0xb441d64e038c9a 0x38be45a84e09c5b 0x592718c61b0d05)))) (q (q (q (w 0x380c5324aad955a 0x380e49f8e2294cb 0x1afa711c72f0821 0x3442614d879b0e) (w 0x38ce30a8bbe8987 0x38d62a1854d10d9 0x1a02708c55f1c21 0x375c308826b057e)) (q (w 0xd1c22683791426 0x38de1cc8dd6889b 0x4245ac8b51a39 0xe1c45a4e3987de) (w 0x148c6d94e3b8e36 0x19545324e3d8a26 0x58e03081629c7f 0x106420e84670809))) (q (q (w 0x74c36a8682880b 0x39061ef8d4483a7 0x3862709c1391c25 0x138c270832308be) (w 0x35ce1c48d729c33 0x3452721c2b90495 0x3692722c539071e 0xb7453b4e47946e)) (q (w 0x128c2bc4e4980de 0x2b361a68acc9c97 0x22a2700c3431c01 0x7e41324e4d9802) (w 0xf8c6a24e4f83ee 0x12343144d4587ca 0x394616e83ac8c53 0xa121d3c6af074d))))))) (q (q (q (q (q (q (w 0x3942729c2e705c2 0x21b272ac48d1306 0x313a72bc5130a46 0x14b46ee4c4f85ba) (w 0x36d61c48db49bbb 0x3752414c6171051 0x14c45db4dd58a4a 0x198272cc539105a)) (q (w 0x48c0b04e5b8686 0x155c2af8db69cbb 0x18943c2856a9cbf 0x39861f685988f0b) (w 0x165410f83d70d35 0x1724488469b8b2e 0x19f4238867e9cc7 0x399e27d8db29ccb))) (q (q (w 0x166a734c47f178d 0x17e44e64e6b8c16 0x39be305863e9cdb 0x24aa738c4fb10d9) (w 0x2412739c9190b6e 0x16f44294e758b7a 0x312a73cc8311cef 0x2c844374aff95fe)) (q (w 0x210c04a89d29897 0x39ee30b859693a7 0x1d02695cd2b0645 0x39f600a800b0022) (w 0x244237cc6f90601 0x39aa73fc9170b52 0x17e46f34e6b87da 0xa1413c8e7a9bcf)))) (q (q (q (w 0x39be2498e6e9cf7 0xa12740c51b0cdd 0xa5431d4e838732 0x182c64e463b8bf2) (w 0x32763088d088c17 0x18e2742ca1d0706 0x32cc44346398c26 0x183c738867e9d0f)) (q (w 0x17e42fb8d09139a 0x1a1c432866d0cde 0x3a263168d089ce3 0x3a22745c51b0ce1) (w 0xe646e34e898bf2 0x3a36292898c9b8f 0x2872747ccb711c5 0x3422748cd090c2e))) (q (q (w 0xe0c7484e938c2e 0x3a4630e867c8707 0x2bde3358af71181 0x14e474acbb71021) (w 0x153c2b74e978a62 0xe561ca87a09d33 0x369a3d0c6a506c5 0x2eda6d3c5310a72)) (q (w 0x157c73e4de39bc6 0x155c6e04e9b8aae 0x32c4733866e9d3b 0xe1c1b4871b1cca) (w 0x592733c3ad075e 0x1cc3ba4e9f80be 0x3a8e2ab8db89d43 0x15e2752c4431181))))) (q (q (q (q (w 0x39947484ea783c6 0x3aa61ad83849d23 0x29da752cea50cd5 0x7840bc4a7780e6) (w 0x3ab668686be9d57 0x6c01086e71699 0x15dc2918dee8dcf 0x37be0ee86930af2)) (q (w 0x3692548c6151521 0xe3c66dc39119b6 0xdbc01e8cda9b4b 0xebc1d68a2104b6) (w 0x81c16c87190dd2 0x260c1d74cdb8b72 0x3a8426e8a789307 0x3abe24382d914d2))) (q (q (w 0x358a225c02f0895 0xd044db4d6385de 0x32fe19d8cbe936f 0x39aa709c13b1c25) (w 0x1a246694e6b8b96 0x35d61a38d7499a7 0x123a6cec5c31b39 0x172c305448f83b2)) (q (w 0x3ac62ae87b28c17 0x2d92393c3b50e4d 0xd5c70f4b6586ee 0x3a163438e849c3f) (w 0x378a318c6311d11 0xed43904de39a72 0x372e1778dca8e43 0x372205ac00d0169)))) (q (q (q (w 0x9cc6ad4dc98676 0x17ce2f285f29ab7 0xaba6a2c3b51a89 0x24c6ee42af8456) (w 0x1fde3fb8e189bbb 0x14ac188864709a5 0x33fa70cc381021e 0xd244d24cff8b4a)) (q (w 0x2d621580b4934b 0x32526adc27b1ab5 0x21844c54c958246 0x3ace19f8c809d13) (w 0x1a4c65b4eb594c2 0x3ae61a58ae29d6f 0x3aee33f8daf1a1d 0x386a75ec3b917f1))) (q (q (w 0x14c435f867f128a 0x34060398d009d7f 0x321a760c65110ed 0x1ac435f4c878baa) (w 0x397e72f8dc29d87 0x1a144068ebf02c1 0x29f4762c1291d7f 0x142c4dc87c69d8f)) (q (w 0x155c3f3450b8a06 0x285a765c55f1d93 0x302a75aceb51d8e 0xd2c6404ec78732) (w 0x3ad65308eb51d9b 0x214c41183a11d8d 0x28b61c78a2c9d9f 0x36fa768c4570e4d)))))) (q (q (q (q (q (w 0x200a6dfc7150bde 0x2c7c3b34ed38ca2 0x17142d9891e963f 0x124c309863e9dab) (w 0x224460088968c27 0x3b6638783a49daf 0x1a02706c5451c19 0x38de30785931c6e)) (q (w 0x106a75aceb51709 0xa443134edb80fe 0x31ee10f8c7a9dbb 0x21947388dcd1a11) (w 0x37126e6cbed0d0e 0x3b1c0fa4e718aa2 0x19b276fc6871052 0x185458946bd8d7a))) (q (q (w 0x2b7c6f94ee18abe 0x2c1c58a830f0cda 0x16b412a4adf867a 0x37ce02b8606960f) (w 0x28b61ee82271459 0x922771c5b71231 0x172c7358e6f0572 0x2b7e1778ade9cdf)) (q (w 0x39be0028e6f0015 0x1afc4a2893f0fed 0x107a3fbc12902ca 0x36165ac8b5b1b0a) (w 0x37b4355805f0fed 0x14143ad890a8d57 0x14162708c47127e 0x141429b85331b09)))) (q (q (q (w 0x3bc2dc86ab0a0b 0x1aae16c812901c6 0x1fde3428a9b14f9 0x540088b251031) (w 0x183c30884330016 0x370a485c6850cf6 0x1f343e48d431d96 0x2fb43428129025a)) (q (w 0x157c2194a7d8baa 0x6d43a3890b16ca 0x11743428c5517da 0x14c429c890a9b0b) (w 0x27441c38e2f1bdb 0x136c62a845d1b0a 0x2f8a22ecbed0d0a 0x370c50985570a5e))) (q (q (w 0x17545f686851a86 0x3ac3f74d438e8e 0x39146fe4ecb8f9a 0x29f422e8ecb1a86) (w 0x3b3a53ec7f7098a 0x11744e8812d0ca2 0x1a1426d8c551b0a 0x200c691880488bb)) (q (w 0x285c07581290ff6 0x1fdc53e8c3108ba 0x75c5c4445d8d0a 0x399423c87b10746) (w 0xb642dc8a5518a6 0x262c45388af1b6e 0x9d413b8299054a 0xf9c28185ef04e6))))) (q (q (q (q (w 0x31544dc866d1962 0x262a3fbc6850702 0x1fde3fb8ac71d96 0x3af253ec129142d) (w 0x173c64f800b0022 0x2f425b87bc958f 0x28ec63c805b0e4e 0x3bc07181bb02ca)) (q (w 0x1f8c25b87e081c7 0x17fc36a846b01c6 0x309c3b786c7143e 0x14dc37f87010cf6) (w 0xe1c71783210a62 0x1a142038ac71d22 0x194412840e38632 0x311c298867b0c2a))) (q (q (w 0x38c32e85e10d0a 0xc5432282f314fa 0x9d414f8299054a 0x32c41f3850304e6) (w 0xe0462a89b90cda 0x11743fb868501ba 0x295427b8b5a81c7 0x32c433785ef0a5e)) (q (w 0x12da27bc6850cda 0x19f43f189d90bfe 0x351c1d088290e1e 0x1a9c27b83691426) (w 0x3cc16c85b90d4a 0x1f843e387e90f92 0x4b409787e50a16 0x1a1426280c50252)))) (q (q (q (w 0x13de765831902b2 0x201c40186ab1011 0x14be18c815901d6 0xc72355c98f0759) (w 0x1a9c38d8225070e 0x16e462385050a62 0x1fa407980e505b2 0x1f9428587e10f8e)) (q (w 0x39618c81590d0a 0x16dc1e184871559 0x14bc401880900e6 0x38c27b80e501d6) (w 0x298475a845d0fee 0x284c6588e9a81c7 0x1a1440d87471b86 0x3b3407140e597da))) (q (q (w 0x38e5c28ec114c2 0x3ce2af83a11c61 0x3062071c0e31c49 0x3ac76943c3867e) (w 0x3ad467d8cab142e 0x15d2071ca6101c6 0xf7470340eb83b2 0x89c581445d844e)) (q (w 0x14163498c3089ef 0x6e2071c0e31709 0x2514367870f0332 0x343438741998e02) (w 0x36040b2450b875a 0x1c4c4a286c30a5f 0x38fc07147f78e1e 0xb5416886f481c7)))))))))) (q (q (q (q (q (q (w 0x26e65098e1e931f 0x208a530c83f10dd 0x21f22dec8110b7a 0x21da53ec5a90b62) (w 0x20fe41f8a610b76 0x29865908c611895 0x27342fc863b0cd9 0x18ee34381f50c12)) (q (w 0x2732071c64d01c5 0x2b1e34381f51bce 0x2b1e56381fd1691 0x2c0e3f085a30fc5) (w 0x2d2604a885f1371 0x2e1642985a310ad 0x2e262dd85a311b9 0x2e2446d85af1221))) (q (q (w 0x7f430485968b5f 0x359c6a94b8983f2 0x217e13e860d10be 0x39ea59ecb3d1cfd) (w 0x2734198864505ea 0x16d44294c4b847a 0x1c941f44c5590c2 0x1fa404a88e298c3)) (q (w 0x238c2d488dc9957 0xea46bb81609a47 0x354e32989189a87 0x361632e8d779132) (w 0x22226dbc65d11e9 0x194c4824de78ca6 0x18ec2e48d769c3f 0x214c32988349c5f)))) (q (q (q (w 0x3002717ce2f1c63 0x38be71788b1069e 0x58271fc11d12a9 0x194c43b4935926a) (w 0x39ee3428d529c8b 0x361473d86851131 0x39fe32989169cf7 0x1cc337852b0ff5)) (q (w 0x25ac5d6836906e2 0x3ad616c82070b72 0x14c429c8bb71045 0x3a8646d84871d42) (w 0x36de0718db71d6a 0x189429385ef0cd5 0x39942ab85ff1b82 0x20441cf8bb70cfa))) (q (q (w 0x1d84364837d1cba 0x3af607188710ece 0x15ac63185311d29 0x23a274ac6851d7a) (w 0x235275ec8f51d6e 0x81c75a8bad00e6 0x39fc3428ea105b2 0x354c2cf80e30b9e)) (q (w 0x21bc2438e949d43 0x3a8443f887d0b9e 0x1d9c4ce4e958b3e 0xda436286c906fa) (w 0x1cc2438eaf02ce 0x219c2e782d9110e 0x167c74a8899112e 0x378c50e8cb09d2b))))) (q (q (q (q (w 0x213c41088011052 0x28544c64ea18d0a 0x59c36387171d5f 0x236c28f8eb580e6) (w 0xb6432988eb120a 0x354c07185cf1cfe 0x221a760ce451d2a 0x173c16c851f1d6a)) (q (w 0x222444b8867111a 0x39ec74a8ec11132 0x2a2c5008e2f01c6 0x145c2938dc09c5f) (w 0xe1c298871a9cf7 0x3ad61d6856b1d2b 0x26f26fbcdf70ad5 0x28aa760c0fd097a))) (q (q (w 0x13f40b04ecd8a06 0x14e4091856b09fb 0x3b4e306863e9d9f 0x59a772c03109b1) (w 0x1cc2e38bc5978a 0x22f645e866a9dcf 0x13fa717cb451c5d 0x14ac3ab4ee98a72)) (q (w 0x4c004800f0fde 0x3bb6329873e9dd7 0x3bbe0fd81f90669 0x1f9a778ce7f112d) (w 0xe52779c5170a4e 0x9c438543959dde 0x145c293886c84e3 0x194c3a889188e17)))) (q (q (q (w 0xaec1424eef9c5e 0x3bbc3a888989deb 0x23d2717ca8b1c5e 0x1b12777c0e313c2) (w 0x149c6ed4e239c46 0x2d147174ef78a2e 0x147c29287fc9c5f 0xdb41b986f29df3)) (q (w 0x3bf62fb8c389df7 0x3aee34485511d75 0x319277fc49911e1 0x347c38d4c658252) (w 0xc0414483ae9a3f 0x4a468f428986de 0x38ba780cd0b070e 0x10d42fe4f03929a))) (q (q (w 0x8c40238c789e0b 0x249c14486ef0db2 0x1b044e1824d0b02 0xe243638717127e) (w 0x25141918d0b071a 0x2d140948f030d7e 0x342c1c38d1f1c5e 0x3c0c35f8945127e)) (q (w 0x27aa360ce2f0252 0x17444ba4c79871e 0x2d1436088991a3f 0x38bc7628d528d83) (w 0x32dc46c4f03968a 0x1a1438b8e669e0f 0x3b5c16c81610d8e 0x4a418c8581069e)))))) (q (q (q (q (w 0x3c0c4338b451132 0xd3a360ce2f0d82 0x1b045004e2f8ba2 0x18547798d0e8d83) (w 0x1c6c69887c90742 0x1f6c3e685310a72 0x374a733c68501c6 0x14ac4644ed78a56)) (q (w 0x3c0e327890e9de7 0x3c26074864f1015 0x305400a83bb09ad 0x305621980110016) (w 0x3902785c64f11e9 0x104e20984110782 0x24da26fc3b509bd 0x1c9a720c06107be))) (q (q (w 0x2adc5a64f0d807e 0x226255bc0730b8a 0x121c6244f0f968a 0x49c74f4c499a06) (w 0x14ac25d8a589d3f 0x81c10081f094b3 0x80634988ce83e3 0x1c5c17fc2ff04b5)) (q (w 0x59436286c70dca 0x26f2789c2d91e23 0x3a044784f158c8e 0x3c5e61982009d03) (w 0xd4a78ccc33112d 0x3c6e1998ce7047a 0x7c618c815903e1 0x200478ec689119d)))) (q (q (w 0x3c864148ed69e3f 0x3b5a55cc2b51571 0x3a4e29588bd1d26 0x3c7c78186891de5) (w 0x3c2c36080dd01d2 0x150c6ed4ef381c6 0x32ec6028cd30bee 0x20826edc6871002)) (q (w 0x20ea78fc8a519da 0x150c0088c150866 0x32ec6028cd30bee 0x3746ed852b1e06) (w 0x3bcc34386c101d2 0x6edc0e31e16 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,815204864639705113),(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,10920940892388331790341),(18,515044718053547161499015979150),(25,7342691439533838475398),(34,235851754471504),(41,118211594215559),(42,122060220809351),(43,1652879341253935148),(65,7674552683927042113669),(75,62871559003799854209179781),(90,67103020661321796974485639),(102,17181818943),(107,100067639189659),(108,116010960257179),(109,7932901679850289528979),(113,712789),(114,75264524502473636277977118),(117,77379554490089513994674333),(121,13892968607),(122,1612345848115896367),(128,990891434495418521),(152,212945636025492529259076435972),(162,9150409306713055330424),(170,963857191877664901),(171,963870386419859607),(172,1491011),(173,963870386419851397),(177,10330505457795518857223),(192,6789122482486937452679),(201,999917329071923353),(204,770027116479879929739335614485),(205,7895918079571503816727),(209,837758051981418645),(213,67405731727066671241920652),(214,544746211536186300568700092561),(221,1261038134985170951),(226,67405731857672160349945996),(229,9445818456959444656288),(233,72544035679055238495723670),(248,421967749017621098016838501415330152333316),(249,1116994424628510761),(250,16175128766),(256,1121528263711826068),(257,10920940921525658525704),(262,10773132750418941878276),(263,136905372393641),(264,89464348029139843910148101),(267,999917328266616967),(268,103916265341093),(269,94569275629700),(270,455616342612931225477283119236),(279,59485062437010571816014483202435497988),(280,10847144907794660253702),(281,10847144912193109417990),(287,8560329705973458739335),(292,819750800968704134),(293,1035927981531652230),(296,119860593524836),(299,15839494205),(303,833265998501306502),(312,32038858770779428822024222),(316,1040433780048076967),(319,207994783005536658841172852742),(321,119988581118654520838250505),(322,102266259734690),(324,1441321209106374676),(326,13577312605488242360365),(329,31133566412661804285370376),(333,828761849185280148),(334,11275640973),(342,10551960975468025602070),(343,13208337187765825708079),(365,279807093712985176152765308945),(367,152458630924802334858062705820768063848457),(370,72845455265533977341075596),(381,837769598330101906),(383,792371089490456342997235834888),(398,279253416688271382),(427,103366442524835),(433,1819512527668027438),(434,100617461948569),(435,7010609527555859144861),(442,32038784983802034472189980),(443,851279847053607069),(446,3481969),(449,9445773401169344086173),(458,8523224525002106986646),(461,1153047962806968454),(467,34156139369251541321482288),(469,8523395679379461947524),(472,16712081577),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(481,136904298651829),(483,11953940565911115702276),(485,64080743203954847623741572),(488,112163609419908),(489,116561655931012),(490,140753663336653),(493,1612350795918467145),(499,136905305325740),(500,12027736546106405347334),(508,8191322758109539254407),(511,4665484109443757495728421985124487),(512,963883583378350214),(513,1035941177416278150),(514,70126184003803232857030790),(521,29961965646353279914391515904291907012083186728964),(527,15053020595190753755202),(529,923326993851793540),(531,106397573658627413568462856),(532,932334193106534532),(534,1540282755446136851),(535,986377388634980484),(536,123709488275652),(537,119860593524899),(540,99135754550044025355288644),(543,126034501605920164077404172),(549,108313439338637),(550,42540184500303068275381608779514806408),(551,111234162457371459896221713),(556,12101532538946816909380),(557,13209454081026391023695),(558,31435871731112846156963865),(560,13577312604388730724423),(583,8302003224201131188381),(602,1080987069898621072),(603,13208364209366676987945),(609,981902380739747989),(611,1265541734411264025),(623,188022797295683),(627,423386198426705951),(628,99135754568056224505602065),(629,554664542999747723825853546654),(635,31133049917342388060495894),(638,194065480204308),(639,423386195809214484),(642,136905372786913),(645,391847256133074969),(663,93702081588658444217532423),(670,1540281106178498585),(701,1884387),(713,9445818460806728720560),(727,126457259958377),(734,756691606937870366),(756,13577312604388730732585),(757,15089828501747556081668),(758,1044949476249747589),(761,279807395833728110513388732462),(762,32946918338680239438708780),(766,131957301805228),(770,1648379043718479918),(771,1648378493358686254),(773,1085494518957596873),(777,77380144830928721678827695),(782,1080995317645164718),(788,111225344864159682556985361),(792,1085497817962045602),(796,77380144848956864553672879),(797,1085495069048758434),(844,178283314408939000453610389508),(845,71939646596776401702412310),(846,1769950938648330244),(847,999917328869679127),(848,31133418915280303409061913),(849,1751958533056086060),(850,1823994134176776196),(851,1842008532686258180),(852,124258908332215),(853,20871364656),(854,34155733401264832295256072),(855,11843318661460032880688),(856,227052842434582),(857,111225344864159682557190192),(859,1260136399559269751729759626670037723579990020),(860,3318031),(861,14362288214),(862,17181548732),(864,1040430480170344468),(865,3449113),(867,3514649),(868,3547417),(869,3547421),(870,3383583),(871,3514655),(872,3547423),(874,131957436235919),(876,3252519),(878,15089896044747857125382),(881,3449129),(882,3481897),(883,2292169806059954773563903186214917),(884,3547433),(885,1769972931565568044),(886,14352044320389790793794),(887,1783483730447679532),(888,14499618272979467206722),(889,1819512527466643500),(890,1842030525603495980),(891,188029843783767),(892,1265544484197007380),(893,3547445),(894,824248351939559476),(897,3547447),(898,13208337187766832390185),(899,14942159953224739758086),(901,1117014217918627960),(902,136905372401833),(908,3547457),(909,16711925950),(912,262474119257666047147497807878),(913,3285359),(914,3318087),(915,30830486416546749686530052),(918,61150491679154695724429164440912732168),(919,3481929),(920,3514697),(922,12876304794493026664514),(923,14942340130748496445506),(924,14610298737421724516418),(925,3318111),(926,756685010740740136),(927,80273342496868),(928,900800198816596040),(929,154487894032464),(930,3416405),(931,16174669983),(932,194070111248406),(934,163279154626568),(936,136904701305001),(937,262472003637517751443241058334),(939,954843394345042004),(940,1080944183911415920),(945,3514721),(946,963850593599782998),(948,3416421),(949,34155991763780352061521928),(950,34156213174255431560069158),(951,3481959),(954,3579091732646768836616),(956,819735405523927094),(957,1035908187637710950),(962,34156213174255431157792848),(963,9445818456959444705440),(966,684627416702812184),(968,3449209),(969,8523251547150365376687),(973,1008886589873487968),(974,810728206269186100),(975,657604719426961424),(976,262463237855265752722788368388),(978,725163654659670032),(980,70126220951341722898841734),(981,14698586312),(985,1085489568135004319),(986,1085491219549929620),(991,62870636662092569238446220),(997,136905372786914),(1002,548888),(1003,8892371098750474723463),(1011,981897982155882520),(1019,11843201538727361036295),(1020,26296165957179614920155153),(1030,423386197419827220),(1036,711649014467035166),(1044,140752991936671),(1047,16108069005),(1049,62870599741582824055120008),(1051,140752589594812),(1053,8301994210401719582854),(1055,109962438058089),(1056,1153045214430617760),(1058,188026622558295),(1060,9445818456959444263057),(1062,123709488275604),(1064,815235655193903188),(1066,824258248953725061),(1068,132506252443855),(1070,60755311652703640501797012),(1071,40047699464041621140919992578110488745),(1073,1035946125218201747),(1078,1117012568181407864),(1090,7268841412844082880644),(1098,8302039248048467902494),(1101,8560329696078257004680),(1102,170430141227039),(1110,16107864176),(1114,3800421132488084480022),(1116,123710025072775),(1118,17181671597),(1120,140753596285132),(1122,1153053460767875282),(1124,1153053460767875220),(1125,77380144857966262831538351),(1126,140752388219079),(1127,1153053461103419540),(1129,1116972980930379896),(1136,130870057143775310284791816),(1144,981901280825409620),(1151,13209309965838314881071),(1157,75264524601573171864633374),(1162,140753662410848),(1166,140753663025311),(1170,1080983771162443888),(1172,120960709206149),(1174,175925887426591),(1175,1540287703718486089),(1176,1117014217917923356),(1177,855785096552554646),(1178,3468379737509561810964),(1179,3468379737509561810952),(1180,3579060201952221798408),(1181,12618009843414641926169),(1182,118211594543302),(1183,3383639),(1184,257517825001475639486164705288),(1185,31133308234815862091358230),(1186,3383607),(1187,1265545583842869270),(1188,154485544902678),(1189,93695551328666361425813529),(1190,1261055728110739476),(1191,594282855571058041966338416809),(1192,8523301086746065051783),(1193,1265559328744988697),(1194,423386195406536724),(1195,9445818456958974943392),(1196,1396163717401862175),(1197,118211795476633),(1198,689133764974657566),(1199,1013428127551529110),(1200,968391031363379333),(1201,16712040668),(1202,1062970470419071028),(1203,8301863588420138508423),(1204,990909030104211609),(1205,4169419057209629024276),(1206,7416419872882147139732),(1207,2892087),(1208,833250051756556328),(1209,123709823557805),(1210,2040040),(1211,16711999689),(1212,31133566520765789206003734),(1213,828762948696793238),(1214,436900847076171846),(1215,8560329705973257527465),(1216,2892097),(1217,436900846270644272),(1218,1040449725718405270),(1219,990909030104408265),(1220,1013428127148531847),(1221,1121496924677275810),(1222,15101296828),(1223,1842034377115516977),(1224,176475777458214),(1225,508940846444650534),(1226,1153058409979388088),(1227,689132662241525788),(1228,990909029768831124),(1229,9445818456959310438560),(1230,911230261322650705346928705584),(1231,6198795141428650868776),(1232,7379386762146062336052),(1233,6715303975492518330420),(1234,136902688022697),(1235,9150274193224595308596),(1236,8855126288044705611828),(1237,226505905651792),(1238,262470492037476332793191841836),(1239,7932928714643804070023),(1240,959370087072440467),(1241,9150553451591300980856),(1242,120960709206164),(1243,855784545856987271),(1244,6789217066326523396244),(1245,21476401200),(1246,117112082505876),(1247,833250047327371304),(1248,6825997952930667626524),(1249,3416373),(1250,1153054009516851357),(1251,112163609419941),(1252,1080947481573662744),(1253,828762948898103429),(1254,105015642783906),(1255,16712007864),(1256,9445741891916951699614),(1257,8560118005452340666440),(1258,66527433310268),(1259,131956496572626),(1260,3383655),(1261,7416419872882348327024),(1262,1153045214564843725),(1263,17181409373),(1264,15101239484),(1265,1153045213624918169),(1266,6789226075725002719382),(1267,140752589332637),(1268,101166009729078),(1269,391847256468676633),(1270,2292169806060729590862042806558728),(1271,13422362677),(1272,14362001461),(1273,959379434061930644),(1274,7416307274094698725521),(1275,9187433413538822389784),(1276,1121498015665127448),(1277,27649359932),(1278,2629929),(1279,10200981528),(1280,12080840728),(1281,1121527164670107874),(1282,1585320401323089951),(1283,3449161),(1284,170427993546777),(1285,31435650392705809278091272),(1286,31435650401713008532832264),(1287,900803498021822473),(1288,2150190453584585897409895756611588),(1289,103915996954786),(1290,21476384816),(1291,10201243672),(1292,14228324376),(1293,124258908332179),(1294,103915527094429),(1295,3514711),(1296,10920981453922841731110),(1297,75262642858011976906588310),(1298,1585329197751713865),(1299,23689936956),(1300,436900847075967036),(1301,1585329197751697481),(1302,3800421132487614603295),(1303,124258908364987),(1304,69521425950599287018160262),(1305,1040449725516660871),(1306,153941761531912),(1307,1787965337157812228),(1308,122060489285767),(1309,1261030437330010129),(1310,153941761531924),(1311,65894390187793823386845316),(1312,8892344063958369771673),(1313,846777897297813668),(1314,7464832940408710983637451789680681),(1315,99136086609449551411879944),(1316,99136086609449551411879961),(1317,31435650392705809278074888),(1318,99136086640987943144570948),(1319,15973728319),(1320,99135754459968184181399577),(1321,131948442361897),(1322,34156139369260889183748144),(1323,99136086627470547662479430),(1324,999919528094982301),(1325,990912328638914717),(1326,9187437916045448609925),(1327,1121499673590669445),(1328,1080973873006977129),(1329,16712081640),(1330,11342094388),(1331,180871340670984),(1332,34155733401264832295149588),(1333,1121499673590669476),(1334,247718872306884616),(1335,2287643984011888607240),(1336,154487222747158),(1337,193529012559964),(1338,10367538570177045381128),(1339,2693494877130267500564),(1340,270242367599198228),(1341,279249566853939220),(1342,1080956277666685031),(1343,1396163716931960863),(1344,6715326459403781218327),(1345,1261048029516038149),(1346,10603634718),(1347,122060220833942),(1348,12214255669),(1349,12215287862),(1350,14228570166),(1351,270242367599198216),(1352,1040453573606301855),(1353,8523224525002509770911),(1354,31133308234815861151703062),(1355,3579091736498750930966),(1356,7379409246058533036055),(1357,140754199961781),(1358,124258908299411),(1359,124259109626003),(1360,176478126571600),(1361,436899746759032880),(1362,34155733495849772466618390),(1363,8855337958878606925848),(1364,14227767349),(1365,136904768413849),(1366,31435023117832309941911560),(1367,117661971955765),(1368,136904768397465),(1369,1153058409375260853),(1370,111225344864159682288812109),(1371,6653175107995794106060564722950169),(1372,111229919670200759126196271),(1373,13614165527149926465544),(1374,118211795779732),(1375,34154847844943360432480276),(1376,89464347903039054343880729),(1377,89464679944432381115809817),(1378,963859941059395735),(1379,132506654793897),(1380,140749636509869),(1381,62870636662092569238446216),(1382,1121528813467279513),(1383,66497856833787026402869393),(1384,69823804902881143901438114),(1385,1013428127752904902),(1386,123709756727494),(1387,118210788761747),(1388,118210789040275),(1389,131957301543053),(1390,140752589406367),(1391,9445557223988177158297),(1392,31435871762645741338132488),(1393,136904701452472),(1394,6789217068524942598277),(1395,9445746396615486808224),(1396,1153045213423935648),(1397,9187528003976283455560),(1398,576949881706115761722038304918),(1399,828762948695810071),(1400,959382182505652377),(1401,99136086640974748669059080),(1402,968391031027835033),(1403,1153053461103476896),(1404,1067447680156934276),(1405,1013430327111630998),(1406,123709488152726),(1407,131952670613609),(1408,8523224525002509566087),(1409,1035911485299957784),(1410,1076461478293684399),(1411,89464680079540369936924708),(1412,828762948898250902),(1413,14899724399),(1414,131951059410985),(1415,6789226077374270161046),(1416,13208332683068834390054),(1417,71939277553794800009076881),(1418,9445584247236215611554),(1419,8892371098750475092104),(1420,123709354033300),(1421,959382179284066437),(1422,8892371098750474584199),(1423,23690993712),(1424,1080973869852729385),(1425,136902688039081),(1426,9445732860525622345887),(1427,1736825),(1428,8486403092793753395252),(1429,1153043562881269918),(1430,574464933503090080909326614660),(1431,7859141737249454235781),(1432,66498779207020608142491780),(1433,1080962874736451636),(1434,1080963974248079414),(1435,900806795013726238),(1436,131954818097257),(1437,900819989153259574),(1438,131956831363177),(1439,1121517265776713890),(1440,544758000001881679439592751252),(1441,900819991636017215),(1442,1474681),(1443,117111411613843),(1444,4888632703533514070556984258797716),(1445,846777897163571333),(1446,99136086640987943144554504),(1447,117661972078678),(1448,131957301805221),(1449,13577880128860883583024),(1450,990909030104211613),(1451,14647012062339038109700),(1452,123314344747336099095494722),(1453,123314603042287727034376258),(1454,117112082702493),(1455,111225344864159682825683021),(1456,1261023840260128773),(1457,16712040636),(1458,6678505075586893078685),(1459,14698602694),(1460,13577312605488242360361),(1461,175929444237353),(1462,16644735060),(1463,1657386792460812336),(1464,140751784026269),(1465,1396149973036507155),(1466,130305551278212),(1467,136347026006057),(1468,140751918317727),(1469,1153039714858336286),(1470,175939042115632),(1471,131957301944492),(1472,9150589481488167305336),(1473,227053312335894),(1474,126454776930409),(1475,97023233508809645069303856),(1476,132506722295971),(1477,2031828),(1478,118211594543305),(1479,176475777458198),(1480,118211594469535),(1481,9445849975558692634744),(1482,117112082899145),(1483,990909030104211589),(1484,9482671416008819392678),(1485,66527433293872),(1486,14228717640),(1487,7859209291242790887558),(1488,72544293924463971663061140),(1489,1765472634030112814),(1490,1657386792460812368),(1491,1261048030589820950),(1492,140754200436937),(1493,15975303740284385574934),(1494,31433842382078812268691464),(1495,968387732626989206),(1496,1085495069048881318),(1497,1040453574143418569),(1498,16175186142),(1499,140752388022431),(1500,16175055038),(1501,131404324577447),(1502,8117535783463230546077),(1503,15973753054),(1504,10551960978765486694414),(1505,170431214968879),(1506,544992731194359816),(1507,17614157431096058850378155918396276740),(1508,990910129817288852),(1509,21476401341),(1510,99135754491495030974652441),(1511,990910129817165981),(1512,207993875794555024665588318212),(1513,108312969494662),(1514,421967749342159459622661945971799740268548),(1515,1819512527466668073),(1516,1396146123605008409),(1517,140753663410383),(1518,140753663131821),(1519,136904298651801),(1520,1585320400517718047),(1521,16175038652),(1522,16175038525),(1523,8892375605650314944687),(1524,855784546460033047),(1525,945865332953759876),(1526,16174719149),(1527,981902380337037398),(1528,55617340012340872215863458),(1529,968389382095954055),(1530,1085489568269377698),(1531,999917329072046230),(1532,70126220951332925597876358),(1533,6789217068525815013509),(1534,1076488417469587590),(1535,3088737),(1536,136905372786872),(1537,16712081592),(1538,140753663484126),(1539,959382182773817476),(1540,1153058409979240617),(1541,9445818435516216230050),(1542,990910129817165977),(1543,67103316034419602213765266),(1544,3800308532600855928854),(1545,9445746397715132653728),(1546,66498963818600725992767636),(1547,3800277003554703794198),(1548,16711950520),(1549,959382182505652371),(1550,1035950524204638342),(1551,1080995317645164735),(1552,2941239),(1553,197366498385958),(1554,12913148744694349021214),(1555,1153053461439037646),(1556,436900847075950640),(1557,1121528811789008968),(1558,1004420927825969182),(1559,7416419879479216906373),(1560,140754200436967),(1561,16712081639),(1562,122060489285782),(1563,31433842382079911780335624),(1564,132506990682332),(1565,1396198901773951014),(1566,188031454339142),(1567,123709353918612),(1568,5192893617573409702023919610232966),(1569,9445782426511681839238),(1570,6789226075723727536263),(1571,436900847076171798),(1572,544997683829129289),(1573,70126220762173494240026786),(1574,1860043277261791305),(1575,13577312604388730871825),(1576,63778253305456582278062212),(1577,4169450606599229636625),(1578,131952335069289),(1579,34156213156237184021954608),(1580,62569327548887949571621000),(1581,828750302635262087),(1582,15436759218),(1583,6789217068525479428228),(1584,14942322109752514502662),(1585,1585320400987488287),(1586,1860038328989442073),(1587,118211795796118),(1588,140751247286460),(1589,9445818464107209556049),(1590,12618036868861838041110),(1591,33249297426092078395867158),(1592,227054990180374),(1593,1153051262080164028),(1594,77380144848956865694474416),(1595,12618036865012607426579),(1596,391846156621307929),(1597,11806740463772523429927),(1598,2695489),(1599,120960574963845),(1600,2039992),(1601,7268863942938726662278),(1602,1261037034668236822),(1603,136905372541112),(1604,140754200436905),(1605,175925551824927),(1606,123709354033348),(1607,77379554490089512451121301),(1608,1396149423549374502),(1609,1153054010657595551),(1610,436899747228540953),(1611,436899747228737567),(1612,9445818456959444811977),(1613,990909029500035205),(1614,9445818433866546118818),(1615,1044962122311262409),(1616,136904701313193),(1617,1153054009651085471),(1618,129756667805853),(1619,1153045213624918161),(1620,17181581517),(1621,8855198339041673674776),(1622,118211594543254),(1623,16711909564),(1624,16711786684),(1625,16712081609),(1626,118211795853460),(1627,140754200355017),(1628,117112082899092),(1629,15839535317),(1630,127008023134415),(1631,1040432131384615062),(1632,34088887443478),(1633,1612420065218322502),(1634,226503422304287),(1635,16712007905),(1636,7859141737249454194841),(1637,136905372795105),(1638,887310291930628229),(1639,17181425775),(1640,131957301747884),(1641,16175079631),(1642,2547999),(1643,423368603623178265),(1644,8523395679382683246727),(1645,8782563164870349599983249622638623),(1646,1085497815747567748),(1647,1261048029516054545),(1648,3800421130838347161622),(1649,140754199847065),(1650,9482585828371828482201),(1651,824256599485046934),(1652,118211795853513),(1653,118211795460249),(1654,238047958655001),(1655,120960574455955),(1656,123709756727450),(1657,846777347407683732),(1658,1013430877135978650),(1659,815249400096071828),(1660,140754199945369),(1661,136904298635417),(1662,7859249834636969386117),(1663,13208364209366677250121),(1664,84628017435285879810891796),(1665,206716307120201),(1666,15101051039),(1667,1080990362527146057),(1668,1153052358772883618),(1669,1396163717401862169),(1670,1860034479021023257),(1671,1153042463705120930),(1672,1013427028241260745),(1673,55616454456021597966966920),(1674,423386197889835039),(1675,1153054010523426989),(1676,968389381894627481),(1677,1540282755445891091),(1678,1540287703248609302),(1679,16711999657),(1680,544992731194376212),(1681,8855473093254163800136),(1682,66498779337645340180627590),(1683,950360688592978068),(1684,1396163716931960851),(1685,4058752127205888016406),(1686,66498779337648090234650756),(1687,127008492609695),(1688,16712057054),(1689,61146779990769587196180854342714753090),(1690,122060220211335),(1691,64080743203954847623815303),(1692,15100993695),(1693,1261055726500126728),(1694,193520556818509),(1695,252559716987521837668862312452),(1696,1008926177124515936),(1697,792366256702326462952528617492),(1698,262474421489161483201370275844),(1699,14906410421716219519017),(1700,99135754568063921825587268),(1701,122060220588179),(1702,8154384229017440518280),(1703,7859258844035449143429),(1704,990891434562527380),(1705,16643981365),(1706,103915929854108),(1707,846777347407683748),(1708,119687567288493311217205314),(1709,999900284628385967),(1710,32989040074774),(1711,990909029500002437),(1712,8117526773515532419205),(1713,959367338091946117),(1714,8117526774614708363397),(1715,963883583378350217),(1716,1396172513494884393),(1717,1932073379146440726),(1718,1860034478551121945),(1719,119860593524857),(1720,123709488275589),(1721,262470492037476332793527459884),(1722,8560104494653659881605),(1723,16644472952),(1724,1540287703248461831),(1725,140754199961753),(1726,31133308234815862091358239),(1727,89464347903039054343864345),(1728,11437373169105750794247),(1729,7859159753297432559769),(1730,140753059086456),(1731,1265568125979009046),(1732,1612345848116011055),(1733,111225344837124888237309997),(1734,13577312602189103489072),(1735,15101313214),(1736,1012738319093439244299231444996),(1737,132506654793887),(1738,111230030337156604477898832),(1739,13577312604388730732561),(1740,1013419872153419806),(1741,7379512865133846511646),(1742,1657391190910001193),(1743,262474118076966323544475885574),(1744,8855252391033294995486),(1745,54982024282142),(1746,32040297639329678275895302),(1747,77380107716711958736265303),(1748,104465954168995),(1749,1540278906014588947),(1750,911230258555598558044417925168),(1751,127008694321327),(1752,1441203012210237461),(1753,981897982156111924),(1754,1819512527802261548),(1755,2854811200682834265730796190773017664678993940),(1756,1035947774888738918),(1757,7674750867053080813713),(1758,101167217795220),(1759,11843877110563008741424),(1760,981897982156013608),(1761,9445818455306821451935),(1762,8892330563603707216031),(1763,105014904504479),(1764,9445557223988244267156),(1765,1153043562545701022),(1766,1117025211021435000),(1767,48664909452135469047595036),(1768,53199193144132843315757192),(1769,1153042462564171933),(1770,123706736394397),(1771,1085469776657326242),(1772,72845898014418291936952348),(1773,614088081593143827646000832537),(1774,507616170865170715849599910033),(1775,140752992059567),(1776,1153042463034032290),(1777,1153033667075104864),(1778,77380144857960215047700649),(1779,116560312967252),(1780,111225344837137533896097839),(1781,10847144917140509089798),(1782,616566985388450403333398323287),(1783,75263934242691524634812468),(1784,8892344074404334141599),(1785,33551602663459632861003820),(1786,616563963369094323334083297414),(1787,34156213156237184156172336),(1788,614073574520206457037761798231),(1789,8264843990133075779605),(1790,5829873772402676318229),(1791,12751593567),(1792,1153058409308151977),(1793,1860096053349900313),(1794,9150301217023463555192),(1795,31435871731111196889497625),(1796,72846340749790159054110855),(1797,9445818456959310102673),(1798,9150598493085333971064),(1799,1080987620392304799),(1800,1117015316825890936),(1801,716156463525953590),(1802,67401451830201503351078920),(1803,3023169),(1804,117110337872029),(1805,170437120548886),(1806,1396256637945569302),(1807,15033172021),(1808,4169428084752130891798),(1809,10367538587771379171336),(1810,15033172053),(1811,13208377720715449131055),(1812,55012803184930330922893340),(1813,24763678768),(1814,175929444253743),(1815,75264229494182245739954328),(1816,1474723),(1817,127008694321359),(1818,1117016417612955768),(1819,5192893615759652006195852007981215),(1820,981896882443313287),(1821,75263823089297988440743958),(1822,1013431426019131444),(1823,423386195406520339),(1824,3468379739158829252615),(1825,1035927981732978822),(1826,11274723368),(1827,262463237929012188374643032068),(1828,4169292956418183430161),(1829,9445818456959310471328),(1830,9187564017384837398582),(1831,1044936280432255139),(1832,175929444253713),(1833,837766848812695697),(1834,508960090515554321),(1835,1117016417478754424),(1836,77380402864621536135602263),(1837,140754199961769),(1838,1261055726500126740),(1839,633898145421837813930679066678),(1840,8560329705973861654694),(1841,1121528814003601508),(1842,17181565118),(1843,75264155351373195988623384),(1844,1260136399559330621244211740964267442271469572),(1845,1085494517682479270),(1846,1085497815143473314),(1847,5192893615457272963828807028244613),(1848,8892344074402589327519),(1849,1117024657037140041),(1850,1008872844031688745),(1851,89618318696489),(1852,92369916469353),(1853,995412629463040040),(1854,981897982156275784),(1855,16107044917),(1856,77379074802677206073188436),(1857,860283197883433119),(1858,1085471426327363741),(1859,1121528810446585908),(1860,9187559513235387646064),(1861,129757070459037),(1862,15101034653),(1863,9445854494003404079176),(1864,1153053461438775470),(1865,9445773414363483619485),(1866,16710885439),(1867,77378004720325314965332008),(1868,9445746396615688183967),(1869,1004414880512729160),(1870,8228175710559159967784),(1871,1261055727171215367),(1872,75264155675679648225935388),(1873,8486506689886686535782),(1874,140753596285137),(1875,9445746396615687774361),(1876,860291444757594268),(1877,55616380669045303128760456),(1878,1265559328208117785),(1879,175936961740848),(1880,1085485719844307103),(1881,16711606453),(1882,12987949116667990769712),(1883,136904701649097),(1884,1121523314298626201),(1885,1040455223745986719),(1886,8523350635683787833428),(1887,9186870392113185603604),(1888,14295474323),(1889,154485075001366),(1890,1121444139662254100),(1891,77380144646266841493422239),(1892,8228175710558555930648),(1893,734172511369601045),(1894,1585388572453380169),(1895,3579060207449779937300),(1896,30830597097011191943839748),(1897,77380144830941916288123055),(1898,1080990361453142057),(1899,1153038614273474717),(1900,226503556562992),(1901,8560226109437932413063),(1902,111225344864159680141066285),(1903,1085494515937329311),(1904,8523328117690885988497),(1905,1116958685869711433),(1906,990909029164556421),(1907,544975689837912084),(1908,436896994691325972),(1909,121506974302236),(1910,80273342496821),(1911,1117016415263457367),(1912,16107602032),(1914,860289795288826018),(1915,995412629462941724),(1916,123709889871900),(1917,1819512527667970077),(1918,132506252443853),(1919,68010121088617062100770900),(1920,12618969199196854738969),(1922,131957301542989),(1923,9445854489055131861064),(1924,1116978473051824149),(1925,136353669611573),(1926,30830486416546749686554628),(1927,16644472884),(1928,257507548209541083421793755144),(1929,279805882905345455629051011080),(1930,117110002131092),(1931,1121523315909501076),(1932,1121523312888774708),(1933,5030609567434492861597585341874326),(1934,131956496572564),(1935,15975889274215164805145),(1936,9445773414362074308765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751468,get4 s2751468 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751468 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3c0d58a911829 0x3c6c26c8145005e 0x1d2463141ab873e 0x6ac41681230a72) (w 0x191c327892b090e 0x37420389bd0976 0x1b046ed8f090a56 0x2b41d082c88357)) (q (w 0x6b430b823905c2 0x3b8c55642c983ae 0x3c4a3a4c3bf00de 0x318a548c0730b8a) (w 0xb244168a0912de 0x1d243e28a9110fe 0x24ac45884870252 0x13640d5864f10ca))) (q (q (w 0x376c784852b01ba 0x191464f41ab8d82 0x138c29b8f0c8e93 0x3c54199496f89c2) (w 0x4a45404ee3873e 0x6c40df81549503 0x27c19c8a1d0366 0xee443686770c2e)) (q (w 0x25fc64f859707ea 0x191c32184bd0976 0x14ac11e85d3137a 0x1f1204fc8651d26) (w 0x2e8410381d705b6 0x329448c8b770bde 0x135c3238a93143a 0x14ac7718145079a)))) (q (q (q (w 0x27c43f892b10ca 0xd8c02f86a4828b 0xeb41d781650722 0x3c420d9c7190d92) (w 0x1c9c02f82db96ee 0x1d9c49d8c6308fe 0x20b409181b30e9e 0xd4c43f82d9028a)) (q (w 0x3742c084db013e 0x234449380e101da 0x193c0d588e51256 0x27e6ed86c11e12) (w 0x32941b385fb0509 0x19dc30b886d143a 0x190c25d869b193e 0x3c842e989bd0c8e))) (q (q (w 0xe343d0414590ca 0x1b241d683af0376 0x16044b741b38e32 0xb640d9874f05b6) (w 0x3b406e814510fe 0x24ac468892701c2 0x24ea0a2c12911ca 0x287c0b28699007e)) (q (w 0x142c38086bf05b2 0xe3c5048e551a1a 0x4a40a2882d0a72 0x2344495809f1162) (w 0x3b478481ab0c9e 0x27e6ed86c101c2 0x15ac69e803f1cd1 0x24ec29e8a0502ca))))) (q (q (q (q (w 0x3c2a0a2c1230a72 0x331204fc0e3013e 0x22c44168d0d06d2 0x3a4c79083870cde) (w 0x202c34381f50a56 0x1b04074864f10ca 0x27e0718f0b013e 0x6ae38c86e905fd)) (q (w 0x1d9c52484dd0ad5 0xb6454881ab0e66 0x6ae2e28073090e 0x3a440487f10ff6) (w 0x21840d588428367 0x6cc16dce931062 0x3a40da8d931d42 0x380465b80dd1e2e))) (q (q (w 0x213c74941b38d0a 0x1d0c0b242ff9002 0x48c29c8073090e 0x20243f687f10ff6) (w 0x18ea16dc0e905b6 0xbfc16d85c91712 0x3c5c0748e010366 0x6ce3428cb701ba)) (q (w 0xb6e400884f1e41 0xe343ad8d3f0d61 0x14c44f58e410ad6 0x22f43378b2506d2) (w 0x157c69842ff8252 0xbfa1b3c61506a7 0x1fec2438ef70356 0x16043f788090fea)))) (q (q (q (w 0x56407080ed01d2 0x6ac41842ff9052 0x7f443088431bea 0xbfc790800f03f2) (w 0x1a1416d8cb709b6 0xd9c07480dd1e2e 0x343c7908ef685b7 0xb6c2e481f51712)) (q (w 0x1a14074882906ce 0x33b43b342db8366 0x1fec40484870ad6 0xab217fc7ed0a72) (w 0x27ac38083630d9e 0x7d41c389590a16 0x14e472086a505fe 0x20043f687f50ff6))) (q (q (w 0xab65408159100e 0xbfe21084250ac1 0x2cac17f8c331181 0xab4295866f06f6) (w 0x1a1465b81b305b6 0x3a406e84db1e2e 0x27c36080e101da 0x28746588e808367)) (q (w 0x1a14423882906ce 0x235454888f2855b 0x195c4748ebd0a0a 0x336c2fc88f285b7) (w 0x28144e88767139a 0x19bc281851b11d6 0xb6c2b1838316c6 0x136c18c8e0110e2)))))) (q (q (q (q (q (w 0x1a1442388ef0b02 0x1ff4156881d0246 0x38c04f86c101d2 0xda463c42db8366) (w 0x227440e437b9d1a 0x102c768438381c6 0x59449d856b007e 0x1c043638a1f0ec6)) (q (w 0xdec47485390706 0x207409182db1142 0x38c0d987fd055a 0x38407680e90b02) (w 0x3aea01fc09f0d82 0xfc787409f8a3e 0x340c5ff8a2a81c3 0xab62938db28367))) (q (q (w 0x247468785570abe 0x20d434381f5180a 0x223c2db862485b7 0x17fc2b5876106fa) (w 0x17bc592867d0a62 0x20d44b288bd1a1e 0x145c156437b890e 0x20a444b837b055b)) (q (w 0x221c32b836705b6 0x219a1bdc685196e 0x24b44408e01174e 0x1c64342866f06d2) (w 0x17c421f43838d92 0x16dc20987390812 0x6e44478197030e 0x37c0738387146e)))) (q (q (q (w 0x14ac28b87f313a2 0x1b4450383830a06 0xf643b3875d0ebe 0x121c54b856b07be) (w 0x221c441889309b6 0x14e40918685196e 0x3c5c446837b1026 0x374071888901c2)) (q (w 0x38478c803f0d82 0x75c0d6403f807e 0x171401186e681c3 0x6b601f8a00832f) (w 0x26b2164c52b0591 0xb644c1437b8a1a 0xbfc5954383890e 0x10261e88c8c87bf))) (q (q (w 0x104e16c82dd0f59 0x10fe07c81070f35 0x323231dc0a70175 0x5421983bb076e) (w 0x1eac25180110016 0x147c4cd85791082 0x2e8465246778d2a 0x1b061a68ca08d37)) (q (w 0x19ba368ce1f1119 0x1b9e1b483711262 0x13fa393c2270d61 0x31ac2b344ff81d2) (w 0x2552399c5030cd2 0x1fbe09487a181d2 0x1c02393c12d0e4d 0x24760968d0b1ad6))))) (q (q (q (q (w 0xe14498c35d0c91 0x145c25d88bd0af6 0x25661cc8ca292ab 0x10405286b917ad) (w 0x6f4272818508c6 0x1b3c50f82d70372 0x29fc3878701074a 0xe3c09682270e4e)) (q (w 0x2964a2889c8083 0x11b4568864312d1 0x21b425d896888c7 0x2fb41ea886508c6) (w 0x118e0fa82bf180a 0x9403984ad11c9 0x118c3f581eb02ca 0xe9439982d70f8a))) (q (q (w 0x24840fa82bb0586 0x284c15386110082 0x249c2b1836906f2 0x2dc4405853910ca) (w 0xe3c0968bed07aa 0x2943ad86bf0e1e 0x20b46e688b110fe 0x18141b98056804b)) (q (w 0x6f40c282b70082 0x1dbc36784b70372 0x89c53f86ff0e02 0xe8a020c38f025a) (w 0x1914178859d057e 0x18d412f8bb080af 0x239424487c5017a 0x86c0028e6f0052)))) (q (q (q (w 0x11e418a8311053a 0x269c4a687ea8053 0x11b402b802901ba 0x24840fa8c0508e6) (w 0x140c48c85670082 0x2f8c21584550c1e 0x1d6c0128b930cda 0x38c43f80a50d7e)) (q (w 0x202c4168539124e 0x2fb41ea861f16e2 0x9644c8dcd1162 0x324c38589590509) (w 0xf545f68e111b8a 0x12ec324402990ca 0x15e0fd81fd0866 0x4459583bb145d))) (q (q (w 0x15c2b080150016 0x345454241bd93a2 0x1ec40388ae084bf 0xa764548869113e) (w 0x2244433812d09ed 0xa7412f8e871026 0x13641df8b750106 0xaec29581030c7a)) (q (w 0x167c1ad83a31aaa 0x35ec32e85d50bae 0x34c429883871866 0x21bc1ee84e68107) (w 0x1043fd425f9022 0x24bc40d88db11be 0x97c6b48701143e 0xa763298e628083))))))) (q (q (q (q (q (q (w 0x17542eb861f0082 0x35f444040419512 0x3a1c409889110ce 0x20c337852b0082) (w 0x34c4298847308d2 0xe1c0de84550c1e 0x17543d5857b13a2 0x19746198d7b0bae)) (q (w 0x1061ea856309b6 0x1c07e8b7509ad 0x19241ae82fb070a 0x145c25d88bd0cd6) (w 0x3004643857b037a 0x2742041c3d5069e 0x3ba20dec1f512aa 0x443f3881901d2))) (q (q (w 0x145c77b80150016 0x3a146aa81bd1a1e 0x1042b184db0106 0x20e64483d500ae) (w 0x2734485891d0ef1 0x2c00887e7070e 0x3bdc4e88561002a 0x19bc2fc852b0a2e)) (q (w 0x136c02b808316c6 0x20e02083d50ac6 0xade2fc82950c79 0x287c329892f11b5) (w 0xa7412f8d690e02 0x2a5212fc5d50bae 0x1f4c434889f0246 0xd3c12f8e4d102a)))) (q (q (q (w 0xaec31f85d70baa 0x214a12fc3870746 0xe1412f8e850ca6 0x3994020835b056e) (w 0x183c69884690a62 0xdc43fa425f8106 0x19bc76b81bc853b 0x274433e85170c22)) (q (w 0x31e0638cd6837b 0xade3f887ef0f9d 0xafe3f687ef0f91 0xb0e40287ef0fc5) (w 0x250c3fd87ef0fb1 0xadc15f812d0586 0x9cc13b83a2856f 0xafe75483e684ef))) (q (q (w 0x4414283bb1261 0x15ec21980150016 0x1c6c0fa8ca30aae 0x157c48542c38e8e) (w 0xb0c68780570856 0xf540da88bd0cde 0x194c12842c38e8e 0xb0c28b83d51946)) (q (w 0xd4e307835286bb 0xd741cc839f05f5 0xef421983bb0c92 0xd4c00a800b0022) (w 0xd761ea82c30a2e 0x1342231c3a11a1d 0x13de3358c7f16ea 0xccc10f811712f1))))) (q (q (q (q (w 0x1a8444f43338662 0x388c0b34567902a 0x18f637c81668c0b 0x104235cc37101d2) (w 0xf7467046f994ce 0x1f3c4b886608e4f 0x145c3f347338cae 0x1f2416183530fdf)) (q (w 0x30cc3f1490b87aa 0xbf4399812d1286 0x242c29c8ba90fb2 0x3acc3e9473399f2) (w 0x3872399ccf90e66 0x31bc3a785ff0e06 0x16941ee812909ca 0x370c408490b90ee))) (q (q (w 0x242c41885310a72 0x1ccc0948bed0e4e 0x6e40c28bd69217 0x58436787070332) (w 0x29bc35f870100be 0x14e41c780a517b2 0x237c3fd822701ca 0x2ea4485886f1086)) (q (w 0x1ccc0ac812916e2 0x30cc43c40e58632 0x39947518824830b 0x34320ccc71b03ea) (w 0x1afc0528199070e 0xf540c2807302ca 0x1f2c42b41858252 0x614615419983fa)))) (q (q (q (w 0x1ccc07281859752 0x20e472f856681cb 0x159e5f68eb310d2 0x6644c58c331151) (w 0xf545d480e50ace 0x308425b40e58e66 0xe1c2ff83250333 0x159e113871b1a62)) (q (w 0x30123e5c9cd0379 0x1cc69d490b8a86 0x2c42498c8e5123b 0x192c4824943844e) (w 0x25be2af8c9292ab 0x25fe4a2894b1241 0x147c3da885900ad 0x26f664e8de090b3))) (q (q (w 0x26f24f5c64b10a5 0x147c68b8cd300ae 0x192c48a49bd87aa 0x287e08487b4922b) (w 0x3ab40b24a2f90ca 0x2d044e3831294cf 0x19ac61f86470bee 0x2c42542c51f1632)) (q (w 0x24fc4ec84e515de 0x149c6a04a9187ba 0x33fc3ec4a938a2e 0x17dc60a4a958fc6) (w 0x34b2568c7ab0cd6 0x33d40c8800701fe 0xf547388d6f0976 0x147c6f0827d16e2)))))) (q (q (q (q (q (w 0x2b843088de495c3 0x2b8628f8de105c6 0x30fc3238b2f07a1 0x147c4b48109068e) (w 0x147c63f840895df 0x2c961ee8c6e8813 0x2d0628f81091191 0x16725c9c2271c0d)) (q (w 0xfee30c824507f6 0x2d1230ccd071a45 0x192c48b4ba19682 0x300619d8b1497af) (w 0x3554754861d0d01 0x2c9659288e4982b 0x2232610c45d11c9 0x89c4834c2b8ca6))) (q (q (w 0x31be59f8c2a98d7 0x33e46154c89909e 0xbfc6984c2b920a 0x22346f086171052) (w 0x4a439389070ca6 0x213c26d8c2b0fbe 0x2292615c875120a 0x24144278c2b18de)) (q (w 0x4a40748ebe9857 0x81e10386b898df 0xafc2f0836704ed 0x33e46bd8ce30cba) (w 0x4a453346b99cca 0x81c446898b114a 0x2414427887500e6 0x22341a48c8094cf)))) (q (q (q (w 0x39941c38a6718de 0x299e549852b1002 0x3276337830b1191 0x327e4a283691db1) (w 0x147c57bc17315ed 0x19ba66bc8cf1832 0x334c5684cdb8616 0xc641a7867702e6)) (q (w 0x32ea670cc190a3e 0x38542b74ced8c62 0x2b4461f8497077e 0x125c74c4cf58a3e) (w 0xac23980bc9a0f 0x2dd4225856f03d2 0x125c4208d070c6a 0x147c568866b187e))) (q (q (w 0x342e28f8cda95a3 0x200a568cd1715a1 0x229c41187bd0ff2 0x35ec0ee81e703c6) (w 0x14c449747f98cee 0x1cbc5e684790ade 0x59c35f86c5127e 0x1f840398cf501ba)) (q (w 0x398c1ee888f0ff2 0x1fe646d851f0cba 0x2dc467c8d0b15a1 0x306428f865d0ff2) (w 0x147c75247f990ee 0x33d621983ba979b 0x34561c78ead1cb9 0x3b5447185ad11b9))))) (q (q (q (q (w 0x21bc2d588789a47 0x2302696cd2310fa 0x3a42574c51f15d2 0x22f40d38ea91aaa) (w 0x7a26b4c51f131a 0x38ca6b5c473017a 0x380c2cd4d6f8a9a 0x29bc0b2821f0d7e)) (q (w 0x16cc22e421f8252 0x328c4b78e8294df 0x364e2ab82509afb 0x17e42958d090539) (w 0xa761b4866d0cde 0x15a44ea850317c9 0x30140fa8531070e 0x3a8a2fcc825166e))) (q (q (w 0x25646dc4dc38abe 0x371464985171816 0xf5442b88911b86 0x302e1538efa92b3) (w 0x15b26a3cefb1a8d 0x376e2408dc38a1a 0x351c1c682cd0759 0x5ec25e8c50859b)) (q (w 0xeda6a3cd5f09a6 0x351c26c81390266 0x2edc3fa4de59abe 0x328c4b78ec69c03) (w 0x20d43e5888092df 0x40c2958de48f97 0x25bc6c98dc49c07 0x2946624d9390a6)))) (q (q (q (w 0x229c6c98823198b 0x37841b486111a12 0x38565f6885317c6 0x34244118c97114d) (w 0x145c128860f12de 0x223c5f68e150a06 0x192c42983d50c9e 0x2943ad4e1d92aa)) (q (w 0x38ce0738bc69c47 0x225a720c61b0d01 0x339a726c2d90c9e 0x2b45dd80bf0392) (w 0x20441778d09176e 0x11446da838b10d2 0x141c4608737135a 0xb54209847f0cd6))) (q (q (w 0x21ec43e87f11426 0xaac165886b1062 0x2eee23c837f16e2 0x2eec72fc2d917ad) (w 0x1d8c2b4856b1a7a 0x1c641d783a90f2e 0x2d1457f86590f32 0x35ca5ddce1d06d2)) (q (w 0x2edc4608869086a 0x21ec43e881105aa 0x14cc29c8e5f10d6 0xea45dd85310a6e) (w 0x19643cc8719075e 0x2eee1b48e1d15fe 0x2edc4d6838910d1 0x21f440882d50906)))))))) (q (q (q (q (q (q (q (w 0x35ce155886b10f6 0x21844928e411425 0x14cc6b982d91c9a 0x15b41c385310a6e) (w 0x1c641d783a90ad2 0x1d8c50283690f32 0x149c57f86590f2e 0x38745dd85030a2e)) (q (w 0x35ce32588769777 0x1e5c3b189df0ad1 0xad43134e418cb2 0x1a02726c5f5135a) (w 0x3904298866d16a6 0x2f5c16c83ad070e 0x1e541be87990e32 0x2eec6b98aff0cb2))) (q (q (w 0xfec0084b539c3a 0x2eee1138d2a87f7 0x34ae16c85c31735 0x36d25a9cb5312a9) (w 0x38761d783a905aa 0xda477d82d11339 0x19c2720c7371c3a 0xeb41b48efb1572)) (q (w 0x120c4ce4ab99736 0x2e6c55c83690e6e 0x397e2418dc29573 0x398e295810f1aa1) (w 0x351a287c7350a1d 0x1e40bc4735908a 0x1ac1e28b4c9a8f 0x1a6e295869a9cd3)))) (q (q (q (w 0x225a5b0c06716c1 0x17ac2714da19b42 0xdcc16983ae9cdf 0x2d4e3438b529d03) (w 0x141c55c4e838ac6 0x1d8c3cc87190a06 0x19643ca837d0f2e 0x15a42998e4c9573)) (q (w 0xdb44ce847f1572 0x34ac1d6836906e6 0x245c16c88c31226 0x1e6438c8d730c96) (w 0x1e541be87970ec6 0x2ae67418aff0cb2 0x393608181e10d35 0x1c24447836f0dd5))) (q (q (w 0x4a40eb83931cc6 0x143c29e84e11046 0x230c48980e30ad2 0x223a1b7c3551006) (w 0x208c1b181d71cc6 0xdbc29985390e6e 0x189c15a8e4d0fc2 0x2674652847f0bde)) (q (w 0x244c69583ad06d2 0x1e6438c82d91186 0x113c3de878f127e 0x1d8c48b879506fa) (w 0x2ae440186590f2e 0x192c7418aff1ae6 0x17a421e856c86df 0x1d8c1be836f0906))))) (q (q (q (q (w 0x245c32c87970f2a 0x35cc3258e8315fe 0x103403583c686df 0x17d21c9c487148e) (w 0xf74522860704de 0x1bc438e87770726 0x121c69985e70dda 0x30415e8b1284df)) (q (w 0x37402d83d701c2 0x1b240b0816509c6 0x2bc3c7893f0f32 0x40c39a40af892a) (w 0x14cc28385688727 0x1bae0ea8e028beb 0x1bb641588611012 0x293a384c2ef0c91))) (q (q (w 0x14345e3471d8bfe 0x15a42838b5a8eef 0x2e246f04a458ad6 0x25642e6882905b6) (w 0x193c05285f905b7 0x1e3c1b78407189a 0x1e5c3b185690a06 0x382459845f98cb2)) (q (w 0xd1c04a85d91abe 0x204c407881b1bc2 0x210c74d8dc4948f 0x1bdc20d4a4f910e) (w 0xf5452780950bb2 0x291c37bc78f127e 0xdbc2fc864f014a 0x140c2b584790f1e)))) (q (q (q (w 0x19643cb87630ad2 0x291e1a389b88bf3 0x22a22fcc6870bf1 0xea41c381f5125e) (w 0xda40848dbd162a 0x136c45e866f0f96 0x140c2b1824d137e 0x293c62682da949f)) (q (w 0x15a43438503127e 0x1e6438c836f0c9e 0x19643cb87630f1e 0x22f43e542db8bf2) (w 0x176444f47cb8d0e 0x1a1c3088dc90c7e 0x4246de89b905c6 0x1f2c34386f6949f))) (q (q (w 0x15a423c8503149e 0x1d8c2b184db0ad6 0x1bde12689bf0f2e 0x1bda3e5cd9b110d) (w 0x17e432c836f0c9e 0xe4c3f642db85b6 0x291a1c9c81b101e 0x17e643088971352)) (q (w 0x20ac0ed88330c9e 0x12243e180a5011e 0x1e3c1b780e31892 0x1d8c2b5847905b6) (w 0xe4a244c6590f2e 0x238a1c9c82b1b9e 0x302c70e46ed8dda 0xd1c39b86f79372)))))) (q (q (q (q (q (w 0x203c409847f0212 0x5743ea882b104e 0x238c4d48de4949f 0x20cc5234ab990c2) (w 0x210c3db8887011e 0x25b41a388349067 0x38b239ac8330e6a 0x20ce70e8efb071a)) (q (w 0x4244498c0b8e6e 0x2ae423f848d0e6a 0x11e40ae87d501c6 0x2cc409c817e9573) (w 0x225c4d48d5f068e 0x5744308cab11c6 0x1cdc6de86f69a67 0x1ebc3e08109068e))) (q (q (w 0x76c699847f091a 0x38c2fa8a4f1572 0x15ac0ae87d506de 0x1bde2b485031a7a) (w 0x1bb424687a50e69 0x193c37b89970726 0xdbc0718489014a 0x1e3c49f87990e32)) (q (w 0x140c2b5847905b6 0x19643cb87630ad2 0xb6c6248bd68727 0x2cc409f817e8913) (w 0x238c44b89a91abe 0x57443088af1956 0x236a376c24d137e 0x21140bf46f78c96)))) (q (q (q (w 0x1e3c49f86f7012a 0x1224327824d137e 0x1cd632c836f0726 0x27541d680f51df5) (w 0x26dc4a883871122 0x2684449879d0e6e 0x42408380f91346 0x26fc376847f0e6a)) (q (w 0x1f5412685f50c9e 0x27643cc871902ba 0xe4c2448d3d0f1e 0x1d8c2b585690a06) (w 0xdbc32c82db0f2e 0x22140bf40f581c6 0xd046af810309b2 0x22bc65588e31012))) (q (q (w 0x3aaa376c15d10c2 0x1edc3fd8341011e 0x7843d84735913e 0x5ec0bf83411382) (w 0x138408b8735012a 0x193c4cb417b849a 0x24fc376848d02f6 0x15a4281856b0f1e)) (q (w 0x3d432c87970ec6 0xdbc07183930912 0x386440140f585b6 0x179c67f891a82f7) (w 0x17942f38d9485b7 0xe4e2438e7e8683 0x203c244c109148d 0x364c44745e59026))))) (q (q (q (q (w 0x18442f2895919fe 0xea41c386810bfe 0xf546028be306d2 0x192c41146ed8d0e) (w 0xacc5d147358a72 0xb6c67f8b110de2 0x214c244888e85b7 0x1204649895905b6)) (q (w 0x301437685030ada 0x187c0ae87d50d0e 0x14dc298836f0e6a 0x1c6407a85390a66) (w 0x1d8c3c789d90f32 0x122632786590f2e 0x1cdc376cefb1c39 0x121c6ed8e408de3))) (q (q (w 0x1cd41a3817a8e6b 0x192c489888f122e 0x14dc0ae87d506de 0x1e6438c80f50a66) (w 0x1e541be87970ec6 0x5ee244864f0cb2 0x356a244cbff0cb1 0x205440985e505de)) (q (w 0x229a39ac24d137e 0x2d141b288458c96 0x14e40bd864f0e6a 0x5ee1b780f50a62) (w 0x1d435a8dab0d39 0x35e42068411003e 0x226a03ac7d507ba 0x4242264885892a)))) (q (q (q (w 0x203c40980950bb2 0x221a4a8c6871036 0x16124d4c8430f66 0x17fc317841b07ae) (w 0xda41d483870d02 0x18be3438be30cd6 0x1a1c2268e371b65 0x276a4e0c5d9012a)) (q (w 0x133c4e08835068e 0x145c2b68479083a 0x2542ec862f0a06 0xf544a889591352) (w 0x133e30f8687180a 0x1fb4317ce5f0de1 0x20ac1a38e19054e 0x1f5441388130bca))) (q (q (w 0xa9c31745e582ba 0xd1c70c89b90ff6 0x210c47188871342 0x5743ea80e311be) (w 0x149c07989248c5f 0x17e669985f90a2e 0x4241a381db12d9 0x302a378c8930f82)) (q (w 0x380c3f947c19cbe 0x1e944b68347106a 0x113c37887c1132e 0x133c2f2862f0bf2) (w 0x5743ea836f01c6 0x14e429985370a62 0x1e6438c817b01ea 0x1e5c3b1878f13b2))))))) (q (q (q (q (q (q (w 0x193c32c879506fa 0x1e741cf89b6899f 0x42408380f91346 0x2bc43238b2e8bcb) (w 0x384c09d83cd1102 0x1f2c04a85e502fe 0x38c32789bf0e6a 0x14e4298836f049a)) (q (w 0x3d6267817b01ea 0x143a09dc1291909 0x13920bdc625087a 0x3564267c56b0816) (w 0x141c5e345e59bb6 0x15a469e84e508ae 0x12146e144578ad6 0x179403b84571ab2))) (q (q (w 0x37c51b869d0d6a 0x253c26c40778036 0x115e087852b16ba 0xf546e2896f1d91) (w 0x1f02242c7cd0d0e 0x179618c81590bea 0x1f1c08781d71aa1 0x123423f87a30bca)) (q (w 0x15a428184850fd2 0x1d8c3cc87190ad6 0x2943e487e50f2e 0x3d43e886590f1e) (w 0x25bc3f744858c9e 0x1f3434383d51b8a 0xe0422b8ca48beb 0x1fa42f287c708af)))) (q (q (q (w 0x121429885370bea 0xdbc3f287c90fa2 0x1e3c05287990e32 0x3d432c87970ec6) (w 0x2dc5cd44858c9e 0x133c0018699033e 0x564216856b0ad2 0x1d8c3c7893f0632)) (q (w 0x2de00d86590f2e 0x1dc216c64b1225 0x1e3c49f836f049a 0x1b240b287970ec6) (w 0x2dc2267c6590f32 0x204c41587ed0d0e 0x20d476b87f28beb 0x2dc477b8dd88bf3))) (q (q (w 0x1a1c6498ca30bf2 0x225c22b88088c5f 0x2dcc1c385f50c5e 0x2940ac84cf0006) (w 0x360405b85310036 0x5840b2878f0e06 0x4a432c87990d92 0x93418c864f090a)) (q (w 0x2e92267c0e306de 0x37c03b8699090e 0x1e5c3b1878f127e 0x1de00d879506fa) (w 0x187c40984570fd9 0x2bc6ee8db28beb 0x1ebc2958a5903ae 0x6b441a87f31652))))) (q (q (q (q (w 0x2be3c7893f09c6 0x1e5c3b1817b0ad9 0x1ada0bdc79506fa 0x201c585817b090e) (w 0xe1c2fa80af08ae 0x113c03b800316e6 0x14dc29984cf0c3e 0x360400d80b70a62)) (q (w 0x4a40b0816501ba 0xdbc12680e3090a 0x1e64364870302b2 0x1e5c3b1878f014a) (w 0xc6432c879506fa 0x1b6a03bc64f01ea 0x2be11883e90e4a 0x3d405bc64b0fc1))) (q (q (w 0xdfc5f88a1281eb 0x16120bdc2ef0676 0x1dc42242319616 0x27541c38da880ef) (w 0xfa619d836902f6 0x3741098a3d13c9 0xfa46798a4306ae 0x1b2403b833b05de)) (q (w 0xdbc5a286590f32 0x6b43f1407781ea 0xd5e28b8db281eb 0x15821f4c64f1665) (w 0x145c17186130392 0x26e40c1817f089a 0x4241a380951c2a 0x136c3f088530b5e)))) (q (q (q (w 0x1dc2d185810b3e 0x1a1c1ea856306de 0xb2c1c7850a889b 0x9444b785931046) (w 0x214c2d78e150a2e 0x1a1c1ea80770b3e 0x1dc2d18581114e 0x2d22226cb45089a)) (q (w 0x244222bc10913a6 0xda44ef44858c96 0x1d6c1d48569099f 0x101c22b45618e1e) (w 0x1f2459b8457868e 0x3b7c2988561014a 0x7d45c48c05070e 0x167c1b78687090a))) (q (q (w 0x17d62268b4500ee 0x1f4c45484571675 0x1dc2cf836f0bea 0x158222bc44d168a) (w 0x30141c385311a1a 0x2114242868703ea 0xee2226c44d08ae 0x166c0f683f50266)) (q (w 0x35d413582bd05c2 0x38644dc817f0472 0x4241a3809512da 0x200c164882288af) (w 0x142c3de85e5071e 0x374311848d08fe 0x1afc3ad81610ad6 0x4a41b78c650e1e)))))) (q (q (q (q (q (w 0xb2603b85b51226 0x138c1c68047015d 0x24fc4a283210646 0x2be094836f049a) (w 0x17ec18a874904a1 0x29645b28ca50426 0x1f040b0880301ba 0x2bc38786bf0eb6)) (q (w 0x14e44118d2f1426 0xb2429885370a66 0x4a45eb85b51226 0x160420384571392) (w 0x158c59e8b3918aa 0x2cd403b859f06de 0x56403b8b45089a 0x37841718ed2815f))) (q (q (w 0x3724265866e8593 0xbbc343817b0c92 0xdbc2bd8b85168a 0x2bc56380af00ee) (w 0x2cf403b444d86de 0x115c1f444cb889a 0x132c2cf836f0ac6 0x113403b8c551672)) (q (w 0x99415d8a1287d3 0x312a132c33b1aae 0xbbc19882650426 0x31541f481ad0676) (w 0x8f422680770b3e 0x1de1b780af0996 0x1f4c3f189430fc1 0x2452057c7d90f9e)))) (q (q (q (w 0x2d4c132c69500ee 0xdbe03b89548577 0x3bf21f4c3dd14a1 0x26ec341444d8a3e) (w 0x33fc2ff892f0a62 0x24fc4ec8907120a 0x19643cc878f0e32 0x21d448688d905b2)) (q (w 0x115e15d8a6100ee 0x3422265c1df0ae9 0x2bc54a85ff12e6 0x368a271c7e10f9a) (w 0x11740398d3b0c96 0x1bdc32c87990d92 0x19643c789d909c6 0x1dc5a28d731682))) (q (q (w 0x115c28f82bb14c2 0x158616c8eae89c7 0x1e6438c851f1d5d 0x1a24271457585b2) (w 0x3bea22bc48508ae 0x35a42bc44e38e0e 0x1a244648b411d4a 0x118c68245e58a3e)) (q (w 0x12ec52d45f58d12 0x107402784148c27 0x12741e484230c47 0x225c46080ff0222) (w 0x147c43089170ca6 0x1c6428f8561119e 0x177c34486590f32 0xaec53e84570cae))))) (q (q (q (q (w 0xce215dc36f1ae6 0xaec24244578296 0x15861b883a88577 0x15846698ae1111d) (w 0x7744018823071e 0x214c34a867703c6 0xdbc15d864b0bca 0x78e32c87990e32)) (q (w 0x179634a8cd315c1 0x23040ec84211829 0x263445e8e0f0aa2 0x2da0ecc51f0d12) (w 0x17945a241e383c6 0x1ad6088878c8c5f 0x1ade64c8c1d1481 0xbbc6b18c451661))) (q (q (w 0x26fc42988a70212 0x934327864b168a 0xdbc05b851f0576 0x22e435b41e383c6) (w 0x2c0c34a844d1932 0x147c0f18b3d0b5e 0x78e15d84db06de 0x16be249849f0015)) (q (w 0x20e419c8d391589 0x18ba35bc1fb03f2 0xaec1b7864b10a6 0x1c96011840e8de3) (w 0x1cd609383e509c9 0x1d260b087070dd9 0x8ba3d2c1291af2 0x229a117c3dd18ee)))) (q (q (q (w 0x300440182a70f4a 0x193c4478b711bc2 0x245c28f8689131a 0x241446188531226) (w 0x1c6415d80770c96 0x1e3c49f87990d92 0x78c3788b3d0cb2 0x11e42658aa680ef)) (q (w 0x154434085ff0c4a 0xdf449687c90742 0x340c3cc87950e32 0x37841b487e9080e) (w 0x32ec344898d0bde 0x78e3e887cd0a3e 0xaee49f81291a39 0x1b6c34e87071505))) (q (q (w 0x1a245d044cb8dae 0x1de03b84848d03 0x10ca242c52f0e91 0x35bc1ea862f0f56) (w 0xdbc03b86810d12 0x18be03b81ad0a5f 0x8fa340c2810709 0x287a11fc6430ba6)) (q (w 0x30fc61c8b750012 0xdbc5a2851f0212 0x1a743448b408d3b 0x216234ec36f168a) (w 0xc5236bcc3f0792 0x284a378c67116a2 0x27ac1fdc83b07f6 0x1a741e486d70de2))))))))) (q (q (q (q (q (q (q (q (w 0x30fc32386430976 0x147c03b810912d2 0xdba34ec36f168a 0x1a7405b426584ca) (w 0x3741b48d428daf 0x2042121c24305de 0xb645be409f813e 0x2a0c35247a5915e)) (q (w 0x15d43f447bd8e0e 0x20c404f45758f9e 0x25347738d98813f 0x1dc2ba8e5d013e) (w 0x37432c87990d92 0x9941b7869d1e3a 0xfee1fd86f08aeb 0x2f9c30584331425))) (q (q (w 0x190c25d83510cde 0x172c2268b19150a 0x1cfa3e5c6950a3e 0x16c58e87d58c96) (w 0x37407f811102ce 0x19643cc86c90f96 0x2d1403b86570dae 0x1b5e1b785750d3a)) (q (w 0x190c25d83c907f5 0x147c58c8c3f0c8e 0x91e123845687f7 0x1bc422bc2d91429) (w 0x191c1e488611062 0x147c58c8c3f07f6 0x1e9634487a487f7 0x32744f482431425)))) (q (q (q (w 0x58408b851f131a 0x27c3d2868901ba 0x397438c851f00ee 0x2534364836f01ba) (w 0x1c6436483fb01ba 0x1b5c05b86590f32 0x15d434e8b4500ee 0x9f46f0409f86de)) (q (w 0x2e242f242438502 0x2d1403b809f0b9a 0x12a416443fb86de 0x99a2bac5d30d2a) (w 0x166c42f8d670612 0xb246eb860d092e 0x2bbc3e682c99bc2 0x173461c866f0bee))) (q (q (w 0x147c68b824304f2 0x173416443098d2a 0x1a5468b824304f2 0x5ec3e942438cde) (w 0x1f343ec81e3131a 0xdbc29782fd0a3e 0x78e1fd809f168a 0x284c30b80cd13a9)) (q (w 0x3361b4880f0d12 0x3344ea83871a09 0x1e6438c8369125a 0x147c03b898d0cb2) (w 0x377a066cb4506de 0x9e635b8a130d12 0xda413c838713a9 0x9e64c6815d09b6))))) (q (q (q (q (w 0xdbc28f8077019a 0x36f2066c1e3168a 0xf3441d878d068e 0x2c6461f84bd047e) (w 0xb2611f89d683c7 0x4443e6878d0aea 0x147c0f1810901fe 0x7e4730805683c7)) (q (w 0x190c11f83c91076 0x15e2e98b19187e 0x15c06e894d04f1 0x78c32c87990d92) (w 0x1dc5a2809f019a 0x20fa04fc36f0a3e 0x136c184809f0c5e 0x20fc59c836f00ee))) (q (q (w 0x16ec42140cd813e 0x57401f824310a6 0x2ce434a883f019a 0xdbc28f807709b6) (w 0xee458b403f813e 0x1f5c41d80f902e2 0x39e457f86951336 0x2e7a066c51f1abe)) (q (w 0x18fc15c859b07ea 0x12a46f0860d0f96 0x39e457f80cd0d2a 0x3362cf851f0cae) (w 0x3fc32582c90e7d 0x33402b82650222 0xdbc5a2803f013e 0x194c488403f80ee)))) (q (q (q (w 0x1de01f8d8480af 0x24aa04fc03f1aed 0x1dcc34386e91442 0x248444c8943044e) (w 0x1a14472891910fe 0x1de01f8077019b 0x2a2a0b8c03f1aa5 0x1de03b809f1556)) (q (w 0x1020f1c3530081 0x10670f869106ba 0x10444681e31b65 0x17843d5869107aa) (w 0x219a020c0770bc6 0x22443e8888714de 0x14ac6f682b680ef 0x10ac7328be304ee))) (q (q (w 0xc641ae808304be 0x117446c41e387aa 0x78c48388750fbe 0xd3c4e7859f0bc2) (w 0x334020809f0632 0x1de0208077007e 0x97c0de8e6d16c5 0x8ba066c4db06ba)) (q (w 0x1a43ad893f13b2 0xf74506856b00c2 0x33443e84871d2e 0x20c43e788690b4a) (w 0xfc43f887710d6 0xdc4775829c819b 0x19ec28185311452 0x39943078be3070e)))))) (q (q (q (q (q (w 0x5c41ae808304be 0x39641c1408381c6 0xfc45886e71256 0xf741c98a0c837b) (w 0x29a20f1c0730b66 0x78c6d3822f8356 0x6f44e7834f13fe 0x36da066c3dd019a)) (q (w 0x21e445487e30356 0x20c2f080cd123e 0x20e03b8041007e 0x3222066cc2b1181) (w 0x1cc10388010a56 0x21d448788a50fbe 0x10401f8083120a 0x1a143f5408380ee))) (q (q (w 0xfc3488d52837b 0x21fc117892a83c7 0xf740de81e30d0a 0x15c0418041007e) (w 0x6f4342890e837b 0x20e4f7803f0106 0xf54161835306ad 0x141c4be41bd8d22)) (q (w 0x78e07385eb083e 0x78c0b38c4d0d7d 0xfc0de889883c7 0x221c43386a11026) (w 0x1a145db42078fa2 0x225c2438a0d0a62 0x1cc3508813040e 0x219c59488810b4e)))) (q (q (q (w 0x223c3e8888d110e 0x1dc04188991122 0x1fe2020c03f0082 0x39142d98d530ca6) (w 0x1de0208695007e 0x1784344865d02e1 0x27bc02b804100ee 0x3384676888080ef)) (q (w 0x20d43498cc70bc2 0xfc02080771132 0x21fc67c87ce80ef 0xfc01480248107) (w 0xe1c4fd402585fa 0x81e1b483331522 0xfc03b8025121d 0x33e439987de847f))) (q (q (w 0x24da11fc077047e 0x283423d848103c6 0x1cc5c988b11cb2 0x246443f880b0b4e) (w 0xfc48788d1124e 0x8fc03b8b7107ba 0x90e072887483c7 0x229212fc0e500ed)) (q (w 0x16cc5c9825f1536 0x78c11f824307ba 0x34a435241e380ee 0x18c38c8703059a) (w 0x250c149877300d6 0xb6456f88b1044e 0x219449388d107ba 0x202c495887f1232))))) (q (q (q (q (w 0x22c2031cb71007e 0x1cc5c98a0d1cb2 0x24ac24380630fd6 0xf7401f890f10fe) (w 0x1c643b18eb480c7 0x121c16c87730ee2 0x20c3f487df015e 0x1dc5598cf9007e)) (q (w 0x14c471d406b8bc2 0x21a42438129152e 0x20e1ee887510fa 0x65c29b85330eed) (w 0x29a41148a0d1416 0x1fd416c86ad090e 0x2e4c45288ab115e 0x564035808300e6))) (q (q (w 0x34b42f080631566 0xf7403b8b7103c6 0xcf4103831080c7 0xbbc01f89190212) (w 0x20e343806280d7 0x954206857d0bd1 0x276437487310efe 0x89c4a187730ee2)) (q (w 0x1aa057c2d907ba 0x22c2035c03f1bf2 0xe7c5f440af815e 0x1cc41686ad0df2) (w 0xbbc03587eb0d42 0x21fc4958487015e 0xf7403b890f1232 0x1a140418d2d007e)))) (q (q (q (w 0x6143f1406380c6 0x1ae01f892119f2 0x215c035898b1151 0x302a035c03f1242) (w 0x1b1c1e080838e2e 0x59455685370a66 0x121c454812913da 0x1ac2f0891f1566)) (q (w 0x33e440287e300e6 0xfc490807716e2 0x16fc483891b118e 0x1a1403188791222) (w 0x18e01f80631242 0x236401f80e511c9 0x1c3c35f874880d7 0xf9428586b1071a))) (q (q (w 0xb6411381291726 0x17844718ab3113e 0x33e43fd87d900d6 0xfc472807716e2) (w 0x236c2d388b311be 0x1a14031886f11ba 0x18e01f806311ca 0x18c03b8a2f0fd5)) (q (w 0x3734458406b807e 0x1dc0358c21015f 0x248443f89190b4e 0x14c4592406b807e) (w 0x20b433f85ff0246 0x25cc69c89cd1a12 0x1fac61088b110ca 0x24842d3806b1682))))))) (q (q (q (q (q (q (w 0x147c01f891910fe 0x331a035c07700c6 0x33e468588cf15a2 0x1dc5b8806b1832) (w 0x18c34480630a3e 0x96012809e80c7 0x17fc38c89bb0cf9 0x318c6fb806b8ece)) (q (w 0x14c46fb40778a72 0x27e33e867f0bfe 0x118c1d685031541 0x1dc416809f070e) (w 0x16fc16c803f10ca 0xfc49584871232 0x21fc472890f004a 0x11543034025807e))) (q (q (w 0x1bd4338877d0e16 0xdcc1b685ef056a 0xebc2f48b6906d2 0x1d8438c837d075a) (w 0x1de16c89270ece 0xac41b28ac30fd5 0xebc3e08efb1162 0x1e2c38c86e9075a)) (q (w 0x1cdc6978a13133a 0x14c429b8533105a 0x1dc2b58e5f18c6 0x219449388d10b02) (w 0x1de01f82d9090e 0x20b40ea8ab70fd5 0x1e24503876318c6 0x32942f785e90f06)))) (q (q (q (w 0x14ac0878e630702 0x243c24389190b7e 0x1dc40540e5807e 0x24642df890f01ca) (w 0xfc495803f10fe 0x3967118c6280ef 0x18c03b81711131 0x94343803f11ca)) (q (w 0x1a446188062804b 0x1cb45a64077804a 0x1cbc372848705b2 0x145c492417186fa) (w 0x20a45098cb10cde 0x616430882b06ce 0x15ac22f853304dd 0x6142438a4902e2))) (q (q (w 0x1cbc1be8767084e 0x1afc36286c9014a 0x294c071812902ca 0x1c544dd418580e6) (w 0x121c16c8171013e 0x5640c288af114e 0x28aa0c2c07314a6 0x1c543b083af099e)) (q (w 0x5c4429898a83ab 0x61474482d903aa 0x27a0c2ca5300e6 0xb64733856b163e) (w 0x294c0c287e9090e 0x2944084185835a 0x39ec51583670eb6 0x20a46f041d58a06))))) (q (q (q (q (w 0x2304337837907be 0x262c43481d503c7 0x136c0c2883110fa 0xe1c2854185835a) (w 0x145c2938e7d1cca 0x262c16c889f03c6 0x210c43787d911c6 0x1dc01284db030a)) (q (w 0x22920c2c063035a 0x1f7c4c581e314ce 0x6b40c28f07109e 0x1dc031802509b6) (w 0x14ac35c8a92830b 0x18c03b8f07019a 0xe0c77840cd804a 0x121c209809e83ab))) (q (q (w 0x3a3a04fc1d510fa 0x236c437888712d6 0x2744298863b013e 0x5d41dd82bf0cfe) (w 0x3e4083810302e6 0x2b6c212836901ba 0x3a9433788c909ee 0x136c33588bd1182)) (q (w 0x19742cf8cf900ee 0x33403180250cc2 0x9443298db2813f 0x14ac28b85270d72) (w 0x40c34040cd99f2 0x22f433788c9013e 0x9467c8077019a 0x1a1404fc18500ef)))) (q (q (q (w 0x11243784025804a 0x2d7426c8647194a 0x336295810f0702 0x30c46858cd70359) (w 0x18c3498c191e2e 0x132c1194175804a 0x1b0c0b28ac3024e 0xa9c06f87130dc6)) (q (w 0xda45098a77075e 0xd4416c8319106e 0x219446880250b02 0x21fc3f580731256) (w 0x6b45b8880b11ca 0x6160ba803f00c6 0x45c09483951161 0x1b0c4988165105a))) (q (q (w 0xdfc16c83af0e26 0x1cc0c2866f06d2 0x147c03181ad0fd6 0x24ac43f88e5004a) (w 0x25aa0c2c175007e 0x233c44c80dd0dce 0x9449581851682 0xfc0ba887f1232)) (q (w 0xfc5178d76830b 0xda449680ae83ab 0x24c436387171dde 0x6b401f8028815f) (w 0x21fc057882d03aa 0x18c0ea81ad0fd6 0x614012803f02ea 0x1c5c63d8ac28053)))))) (q (q (q (q (q (w 0xb6436286c70dca 0x94344802880c7 0x248c2438340804b 0x2be32989128053) (w 0x17f20c2c42d124d 0x2d8c658829f0c62 0x7565598b1514d6 0x78e2168c81124d)) (q (w 0x61419f80af1125 0x13b2057c8ab03c6 0x176c43d41858972 0x2dbc01482d911be) (w 0x5820f1c59f1246 0xbbc19a41b7836e 0x8a662689aa840f 0x642119c689184d))) (q (q (w 0x6fc069835f034a 0x12a475240d38cde 0x69628987ab0323 0x15cc67880d31869) (w 0x69447a40d38a26 0x38c0698902847f 0x8fe289856f047e 0x644259863314c5)) (q (w 0x144c33584250856 0x77c2b7823f0487 0x2c9a11fc5130ae6 0x1eac5934255807e) (w 0x33c40df8c3484bf 0x15cc11f825511ce 0x193411f42658a26 0x144c2b781a504ca)))) (q (q (q (w 0x8fe21288c0834b 0xa8c2fe84af0485 0x34c481866f0cd6 0x38c289856f084a) (w 0xd7c0d140d38c9a 0x144c25d8b190a02 0x19743198ea48347 0x68c47a866b0ade)) (q (w 0x144c2b9825f0cde 0x15bc0c880d3034a 0x1a7c20840d38a26 0x1e5c364873102ca) (w 0x7f432441918f32 0x38c44541a383f6 0x38c3ab41a59112 0x3c4258243807e))) (q (q (w 0x13b212fc0130012 0x16342bd426587d6 0x9e6276864904df 0xeea132c54704c9) (w 0x99410b8d4b0bda 0x85e2a3849107d6 0x211a14ec5471825 0x38c47842a381c6)) (q (w 0x19543ce42a797de 0xade65484b2856b 0x54a15cc54101a5 0x7c26442c3800a) (w 0x1d9c36480ef02ce 0x184a00fc75d0e8a 0x5241db40ef8a32 0x6c0b042c982a2))))) (q (q (q (q (w 0xf94703401b82ca 0x6c3534309845a 0x1c4c4a286c316e6 0x335453f43418e1e) (w 0xee01d803d1782 0x32e201ec5491b1d 0xeec27643518c8e 0x256c3ab43578772)) (q (w 0x39dc32c435d8c9a 0xe3c1d487130f22 0x20621afc73d076e 0x1d941b4835f06ba) (w 0x38c450435d8ef2 0x120c5af435f9146 0xdbe12685e086cf 0xde64758eb31bcd))) (q (q (w 0x1d6a1c9c6971af5 0xf745524395989a 0xf7e6c381648783 0xf7a117c3dd045d) (w 0x361c0b043e5822e 0xfc47443fb81d2 0x4439442581c6 0x7e40fe8598884f)) (q (w 0x1e721f8c84b07e2 0x1944429442d9dda 0x7ec1a5831310a2 0x3c21681f7001e) (w 0x1e7222ec0130012 0x117443244638ca6 0x12ce3428e9088bb 0x1cf222ec45d0f99)))) (q (q (q (w 0x12e40d144c985b2 0x132e19087788347 0x7f40fc800f0f51 0x10e621d8438899f) (w 0x90a21dc549177d 0x142e0048013001e 0x7dc0fd83471991 0x142e285845c8a5f)) (q (w 0x14bc18a833d06b9 0x20d44288cc915e2 0x7ec3ab84b90c9e 0x24009876503ee) (w 0x1564279435d801e 0x19341ae452f87d6 0xd763e6845d0a16 0xf8611683e10b15))) (q (q (w 0x1e2a22ec51d15cd 0x1cc16c8b6911c2 0xea41b483e68a17 0x12cc5e58b628aeb) (w 0x1d4a2bec61f04f6 0x28ac2b584f91412 0xdf43b18cff06ce 0x1c5438b894513b2)) (q (w 0x11542fe857d0e1e 0x1cfc3bd861d0842 0x2400982750ba2 0x216c41e827b001e) (w 0x121c28588310c3e 0xd9e2ff859f06ba 0xeb2285ce2b0d65 0x15f616c8a4918fa)))))))) (q (q (q (q (q (w 0x1d4a2c6c3871bfd 0x216c41e89ad0716 0x117c52b88528717 0x13e40d188470716) (w 0xb543cb87311892 0x189421e86b305a2 0x170432c879506fa 0x90c3b281b3090e)) (q (w 0x163400780130012 0x4c00488d31892 0xa0c0b342d5801e 0x355c06e8e2902c2) (w 0xd8c77d8835062a 0x240fd87370e72 0x216c41e81f7001e 0x211a141c36906ba))) (q (q (w 0x117c0d1873f14ae 0x121c00780090026 0x14240d1875686c7 0x90c3b283630506) (w 0xeb416c82d11062 0x13e438c86c90e62 0x31240d987990f2e 0x4c2e089d50cb2)) (q (w 0x142a0d9c00f0012 0x38ec3bd42838992 0x1de41b38129099e 0x203c3428d31176e) (w 0x2400984db0a72 0x14c41ae8407001e 0xd9e328873e86c7 0xe2e3b281a3108e)))) (q (q (q (w 0x4c0d9886506c6 0x1cf21b1c00f0012 0x16742e883d70afa 0x3c00480130b2e) (w 0x13261ae81fd03f2 0x4c2cf85d10505 0x17fc4ba800f0012 0x24bc1c542838992)) (q (w 0x1d6c49f82830ef6 0x2400983630ad6 0x6cc4328487001e 0x11c1058da48367) (w 0x29a455f8bad0e7e 0x3c403982d90b8a 0x53c3ce873d1032 0x36a419c833f0686))) (q (q (w 0x3c00481fb0026 0xe1c1ae885b03f2 0x6cc16a81a3108e 0x203c2ae871a829f) (w 0x4c0a78779071e 0xb541c3800f0012 0x2d64001414f8366 0x17ac06281270a6e)) (q (w 0x15ac0cf81ab032e 0xebc0b381651456 0x5c438a86c50ec2 0x1cf439f807305b2) (w 0x212c2678df50b3e 0x240098857029e 0x20f40fe81f9001e 0xd74243840710b6))))) (q (q (q (q (w 0xb520a7c1b305aa 0x187c0d983870966 0x53e13d814f0b02 0xa8a0d5c3870965) (w 0x27ac46941b382ea 0x82e00780130012 0x3c47658cf71069 0x5740fb81fb01ba)) (q (w 0x393c04982ec8507 0x176c1a482a384d2 0x269441842d59062 0x25d410542ed8002) (w 0x8c3b4857e86c7 0xb641088bad0dc2 0x176c39e80670412 0x1cfc105814f1086))) (q (q (w 0xd8c00780090026 0x2d8c38b8a148047 0x846094801b0d8e 0x2eb43bc80dd0df9) (w 0x19c16c82090422 0xbb439f82fd0cae 0x53c42180230bde 0x3c00480130416)) (q (w 0x7dc13a861f05aa 0x53c421827b03f2 0x9d415140238416 0x82613d81f903ee) (w 0x2400980230859 0x6b41f84023801e 0x24c3cf42118b9e 0x4c16582dd04ce)))) (q (q (w 0x7e40fb800f0012 0xb5635583208547 0xa8a1c5c27b0355 0x210c16c88310bb6) (w 0xb54151c20b029e 0x210c2e7836285ab 0x309a1b1c20b029e 0x1d94342855d0a5e)) (q (w 0x45c0908129101e 0x53c421838b05aa 0x4c1b1861f0416 0x397216ac00f0012) (w 0x24fc42d883d028a 0x1d8c38986c30e1e 0x1458e2e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,815204864639705113),(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,153933305790469),(15,1589821251701121029),(16,10920940892388331790341),(17,6014147531968321101829),(18,117111411507287),(20,13577884560991651110985),(25,7342691439533838475398),(29,28412966742127634680979463),(30,15101255870),(31,14295179351),(32,69521499728562883298394199),(34,235851754471504),(41,118211594215559),(42,122060220809351),(43,15435874357),(49,695777617002347576090062823449),(53,194080983081008),(58,465560778405296640293640415946263891214352),(59,77379517556057972128555095),(65,8681151116851648422435048407883805),(75,62871559003799854209179781),(79,9445741889167232925783),(82,227054990057503),(87,876598),(90,67103020661321796974485639),(91,10201538584),(99,3468235600881009205267),(102,131955691004061),(105,140752589668571),(107,100067639189659),(108,116010960257179),(109,7932901679850289528979),(112,66497340275412816878534801),(113,712789),(114,436896997979906079),(117,77379554490089513994674333),(119,120410818732189),(121,13892968607),(122,810731502656217112),(128,990891434495418521),(152,212945636025492529259076435972),(157,10330568524685056909337),(162,794806773117764490277157019652),(167,89617781760073),(170,963857191877664901),(171,963870386419859607),(172,1491011),(173,963870386419851397),(177,10330505457795518857223),(184,1052283189384355031163605426184),(186,1121513418626760791),(189,851280947035054242),(192,6789122482486937452679),(194,122060220833990),(200,7647018130941633363885791708913672),(201,999917329071923353),(203,34155733401252737667211269),(204,11474370266437979136041),(205,7895918079571503816727),(209,14430150819),(210,117661972725812),(213,1121528264047050815),(214,127005673848919),(217,1121506269653655639),(219,10330604557878645956628),(221,1261038134985170951),(222,9187564033327622250548),(226,67405731857672160349945996),(229,9445818456959444656288),(233,72544035679055238495723670),(234,9445854463213857841314),(236,8855473107004233777311),(241,13577925166514477817953),(248,421967749017621098016838501415330152333316),(249,1116994424628510761),(250,16175128766),(256,1121528263711826068),(257,10920940921525658525704),(259,828762948898177174),(260,8855482101007402737827),(261,2031779),(262,10773132750418941878276),(263,136905372393641),(264,9187518990734278811800),(267,70125999540869394259697826),(268,103916265341093),(269,94569275629700),(270,455616342612931225477283119236),(271,589329584920166268654061821960),(276,3800466180030908203081),(279,279805582297411222431416524825),(280,13208868660353900011590),(281,1080990369507426510),(287,140753596285147),(289,657599221734514775),(291,8523251546600273862791),(292,819750800968704134),(293,1035927981531652230),(296,119860593524836),(298,991319),(299,15839494205),(303,14362632313),(306,1013428127752904905),(311,15638225095),(312,32038858770779428822024222),(315,105015575683230),(316,1049460773398134962),(319,207994783005536658841172852742),(321,89615902122005),(322,102266259734690),(324,1441321209106374676),(326,13577312605488242360365),(329,31133566412661804285370376),(333,828761849185280148),(334,9445746393866841956512),(337,89617781760049),(339,981902380739707084),(342,995412629463138356),(343,13208337187765825708079),(346,810728206269186133),(347,9445813944562650513552),(348,140752589643991),(349,15237474523479364001817),(351,9187559517633367081116),(353,6715326495144419672197),(356,7932987261437885997188),(358,14906410421715883859997),(362,734148868178370585),(365,487322567007547617796676049172704518545474),(367,152458630924802334858062705820768063848457),(370,72845455265533977341075596),(374,75263048677369446627196953),(381,837769598330101906),(383,1008928926440464542),(388,3837386685925652897799),(398,279253416688271382),(409,3854113441943198152676959230550089),(416,1012731970867714610003559235590),(424,117111747141780),(425,136905372590239),(427,8191322731717166416004),(430,1335320),(431,117661972742198),(433,127004532678753),(434,100617461948569),(435,80273342496853),(439,1080992019110232105),(442,32038784983802034472189980),(443,851279847053607069),(444,136903426236500),(445,17614238568165740544017971682778382365),(446,3481969),(449,4169401061504159547433),(453,1121528264046960703),(457,1121528813467394201),(458,1589827299619561545),(461,1153047962806968454),(467,34156139369251541321482288),(469,8523395679379461947524),(472,16712081577),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(480,34155954870293305093595158),(481,136904298651829),(483,11953940565911115702276),(485,64080743203954847623741572),(488,112163609419908),(489,116561655931012),(490,140753663336653),(493,1612350795918467145),(495,3800421132485601181704),(496,108202919607636518232317959),(498,5571380628855558709256),(499,136905305325740),(500,812120101642940573180854870041),(508,8191322758109539254407),(509,31133049917337438513209366),(511,4665484109443757495728421985124487),(512,963883583378350214),(513,1035941177416278150),(514,70126184003803232857030790),(516,1013427028241252552),(521,92368641335345),(527,15053020595190753755202),(529,923326993851793540),(530,123153423269975),(531,7896021707445729148953),(532,932334193106534532),(535,986377388634980484),(536,123709488275652),(537,119860593524899),(540,12101532537847171063878),(541,15973753047),(543,8265100695865148883040),(549,108313439338637),(550,132506252386509),(551,111234162457371459896221713),(555,175934544945193),(556,12101532538946816909380),(557,13209454081026391023695),(558,9445746392767196111008),(560,13577312604388730724423),(561,810728206269186149),(578,3568541228425153693567262598823283845790638102),(580,23690420328),(583,8302003224201131188381),(601,1121528264047181998),(602,1080987069898621072),(603,13208364209366676987945),(609,981902380739747989),(611,1265541734411264025),(613,93698466292575813050548246),(615,1044962121505898659),(623,188022797295683),(625,262463237855234218180017823750),(627,423386198426705951),(628,99135754568056224505602065),(629,554664542999747723825853546654),(635,1153042465181810888),(638,194065480204308),(639,3468379728164115685401),(642,136905372786913),(645,34156213156237182746738736),(647,262471399174598936929398964252),(670,1540281106178498585),(688,175926021627933),(691,75263823089305683814064150),(698,1441288786063753278),(701,1884387),(713,9445818460806728720560),(727,1085487370991116421),(734,756691606937870366),(756,13577312604388730732585),(757,15089828501747556081668),(758,1044949476249747589),(761,279807395833728110513388732462),(762,123709823402143),(764,9445692331427644211228),(766,131957301805228),(770,31435023117833409453522952),(771,1648378493358686254),(773,1085494518957596873),(780,1080990367828877417),(782,1080995317645164718),(785,1044949476249731207),(788,111225344864159682556985361),(796,77380144848956864553672879),(797,62870046294216368882516103),(798,2213847999418284015624),(827,132506252386464),(844,178283314408939000453610389508),(845,8855396525466046406804),(848,31133418915280303409061913),(849,1751958533056086060),(850,1823994134176776196),(851,1842008532686258180),(852,124258908332215),(855,11843318661460032880688),(856,227052842434582),(858,64381978300462753186365464),(861,14362288214),(862,17181548732),(864,136904701190297),(865,3449113),(867,3514649),(868,3547417),(869,3547421),(870,3383583),(871,3514655),(872,15033860192),(874,131957436235919),(876,3252519),(878,15089896044747857125382),(881,3449129),(884,3547433),(885,7859218287996483903641),(886,122113314206249756458860573),(887,1783483730447679532),(889,1819512527466643500),(890,1842030525603495980),(891,13422764104),(892,31435023117833409453539336),(893,3547445),(897,3547447),(898,13208337187766832390185),(899,14942159953224739758086),(900,124258908299445),(901,1117014217918627960),(902,136905372401833),(908,3547457),(909,16711925950),(910,14899077183),(912,262474119257666047147497807878),(913,3285359),(914,99135754459968181027012613),(915,3800421132487614603286),(919,3481929),(920,3514697),(922,12618036868861837647879),(923,14942340130748496445506),(924,14610298737421724516418),(925,3318111),(926,756685010740740136),(927,80273342496868),(928,900800198816596040),(929,154487894032464),(931,16174669983),(932,435607954930828453738943761955108021256198),(934,163279154626568),(936,136904701305001),(937,262472003637517751443241058334),(939,954843394345042004),(940,1080944183911415920),(945,3514721),(946,963850593599782998),(948,3416421),(949,34155991763780352061521928),(950,34156213174255431560069158),(951,3481959),(954,3579091732646768836616),(956,819735405523927094),(957,1035908187637710950),(962,34156213174255431157792848),(963,9445818456959444705440),(966,684627416702812184),(968,3449209),(969,8523251547150365376687),(973,1008886589873487968),(974,810728206269186100),(975,657604719426961424),(976,3468379728163981434902),(981,14698586312),(985,1085489568135004319),(986,1085491219549929620),(990,1002816059322052934992117514246),(991,62870636662092569238446220),(992,58492522465415955934092620724577951773),(1002,80273342496889),(1011,981897982155882520),(1019,11843201538727361036295),(1030,423386197419827220),(1036,711649014467035166),(1047,16108069005),(1049,14906410425567597223965),(1051,140752589594812),(1053,8301994210401719582854),(1056,1153045214430617760),(1058,12214804534),(1060,9445818456959444263057),(1062,123709488275604),(1066,824258248953725061),(1070,60755311652703640501797012),(1073,1035946125218201747),(1078,1117012568181407864),(1090,8560329695528098078856),(1098,8302039248048467902494),(1101,8560329696078257004680),(1102,170430141227039),(1110,16107864176),(1114,3800421132488084480022),(1118,17181671597),(1120,140753596285132),(1122,1153053460767875282),(1124,1153053460767875220),(1125,77380144857966262831538351),(1126,140752388219079),(1127,1153053461103419540),(1129,1116972980930379896),(1144,981901280825409620),(1151,13209309965838314881071),(1157,1153054011261984987),(1166,10330568534579856269337),(1172,120960709206149),(1174,175925887426591),(1177,855785096552554646),(1178,3468379737509561810964),(1179,3468379737509561810952),(1180,3579060201952221798408),(1181,12618009843414641926169),(1182,118211594543302),(1183,3383639),(1184,257517825001475639486164705288),(1185,108202661339699891323461673),(1186,3383607),(1187,1265545583842869270),(1188,154485544902678),(1189,93695551328666361425813529),(1190,1261055728110739476),(1193,1265559328744988697),(1194,15033376864),(1195,9445818456958974943392),(1197,118211795476633),(1198,689133764974657566),(1199,1013428127551529110),(1200,968391031363379333),(1201,16712040668),(1202,1062970470419071028),(1203,8301863588420138508423),(1204,990909030104211609),(1205,4169419057209629024276),(1208,833250051756556328),(1209,123709823557805),(1210,2040040),(1211,16711999689),(1212,31133566520765789206003734),(1213,828762948696793238),(1215,8377249254085287559378848803184665),(1216,2892097),(1217,436900846270644272),(1218,1040449725718405270),(1219,990909030104408265),(1220,1013428127148531847),(1221,1121496924677275810),(1223,1842034377115516977),(1224,176475777458214),(1225,508940846444650534),(1226,1153058409979388088),(1228,990909029768831124),(1229,9445818456959310438560),(1230,911230261322650705346928705584),(1231,6198795141428650868776),(1235,9150274193224595308596),(1238,262470492037476332793191841836),(1239,7932928714643804070023),(1240,959370087072440467),(1241,9150553451591300980856),(1242,120960709206164),(1246,9445818456958840529077),(1249,3416373),(1250,1153054009516851357),(1251,112163609419941),(1253,828762948898103429),(1254,105015642783906),(1255,16712007864),(1258,66527433310268),(1260,3383655),(1262,1153045214564843725),(1264,15101239484),(1265,1153045213624918169),(1266,6789226075725002719382),(1267,140752589332637),(1269,1335417),(1271,13422362677),(1272,14362001461),(1273,959379434061930644),(1274,7416307274094698725521),(1275,9187433413538822389784),(1276,1121498015665127448),(1278,2629929),(1279,10200981528),(1280,12080840728),(1281,1121527164670107874),(1282,1585320401323089951),(1283,3449161),(1284,170427993546777),(1287,900803498021822473),(1288,2150190453584585897409895756611588),(1289,103915996954786),(1291,10201243672),(1292,14228324376),(1293,124258908332179),(1294,103915527094429),(1297,75262642858011976906588310),(1298,1585329197751713865),(1299,23689936956),(1301,1585329197751697481),(1302,3800421132487614603295),(1304,69521425950599287018160262),(1305,1040449725516660871),(1306,153941761531912),(1307,1787965337157812228),(1308,122060489285767),(1309,1261030437330010129),(1311,65894390187793823386845316),(1313,846777897297813668),(1314,1010265461698437987236542169117),(1317,31435650392705809278074888),(1318,99136086640987943144570948),(1322,34156139369260889183748144),(1326,9187437916045448609925),(1327,1121499673590669445),(1329,16712081640),(1330,11342094388),(1334,247718872306884616),(1335,3800421132487614603289),(1336,154487222747158),(1337,193529012559964),(1338,10367538570177045381128),(1339,2693494877130267500564),(1340,270242367599198228),(1341,279249566853939220),(1343,1396163716931960863),(1344,819741999438700567),(1347,122060220833942),(1348,12214255669),(1350,14228570166),(1351,270242367599198216),(1353,1008927826861736032),(1355,3579091736498750930966),(1356,7379409246058533036055),(1357,140754199961781),(1358,124258908299411),(1359,124259109626003),(1361,436899746759032880),(1364,14227767349),(1367,117661971955765),(1368,136904768397465),(1370,111225344864159682288812109),(1373,13614165527149926465544),(1374,118211795779732),(1376,89464347903039054343880729),(1380,140749636509869),(1381,62870636662092569238446216),(1382,1121528813467279513),(1383,66497856833787026402869393),(1385,1013428127752904902),(1386,123709756727494),(1387,118210788761747),(1388,118210789040275),(1390,140752589406367),(1393,136904701452472),(1394,6789217068524942598277),(1396,9445813953359213306016),(1397,9187528003976283455560),(1398,576949881706115761722038304918),(1400,959382182505652377),(1401,99136086640974748669059080),(1402,968391031027835033),(1403,77380107905922522619781269),(1404,1067447680156934276),(1405,1013430327111630998),(1406,123709488152726),(1408,8523224525002509566087),(1410,1076461478293684399),(1411,89464680079540369936924708),(1412,828762948898250902),(1414,131951059410985),(1415,6789226077374270161046),(1417,71939277553794800009076881),(1418,9445584247236215611554),(1420,123709354033300),(1421,959382179284066437),(1422,8892371098750474584199),(1424,1080973869852729385),(1425,136902688039081),(1427,1736825),(1428,8486403092793753395252),(1429,1153043562881269918),(1430,574464933503090080909326614660),(1436,131954818097257),(1439,1121517265776713890),(1441,900819991636017215),(1442,1474681),(1443,117111411613843),(1445,846777897163571333),(1446,99136086640987943144554504),(1447,117661972078678),(1450,990909030104211613),(1451,14647012062339038109700),(1453,123314603042287727034376258),(1454,117112082702493),(1456,1261030437598470149),(1457,16712040636),(1458,6678505075586893078685),(1459,14698602694),(1461,175929444237353),(1462,16644735060),(1463,1657386792460812336),(1464,140751784026269),(1465,1396149973036507155),(1466,130305551278212),(1467,136347026006057),(1468,140751918317727),(1469,1153039714858336286),(1471,131957301944492),(1472,9150589481488167305336),(1473,227053312335894),(1475,97023233508809645069303856),(1476,132506722295971),(1477,2031828),(1478,118211594543305),(1479,176475777458198),(1480,118211594469535),(1481,31435871731111196889522201),(1482,117112082899145),(1483,990909030104211589),(1484,9482671416008819392678),(1486,14228717640),(1487,7859209291242790887558),(1491,1261048030589820950),(1492,140754200436937),(1493,15975303740284385574934),(1495,968387732626989206),(1496,1085495069048881318),(1497,1040453574143418569),(1498,16175186142),(1499,140752388022431),(1500,16175055038),(1501,4058752127205888040982),(1502,8117535783463230546077),(1503,15973753054),(1505,170431214968879),(1506,544992731194359816),(1507,17614157431096058850378155918396276740),(1508,990910129817288852),(1510,1153053461103419601),(1511,990910129817165981),(1512,207993875794555024665588318212),(1513,108312969494662),(1514,421967749342159459622661945971799740268548),(1515,16107118704),(1516,1396146123605008409),(1517,140753663410383),(1518,140753663131821),(1519,136904298651801),(1520,1585320400517718047),(1521,16175038652),(1522,16175038525),(1525,945865332953759876),(1526,16174719149),(1527,981902380337037398),(1529,968389382095954055),(1530,1085489568269377698),(1531,999917329072046230),(1532,70126220951332925597876358),(1533,6789217068525815013509),(1534,1076488417469587590),(1537,16712081592),(1538,140753663484126),(1539,959382182773817476),(1540,1153058409979240617),(1541,6490650879657268016648745268994077),(1542,990910129817165977),(1543,67103316034419602213765266),(1544,3800308532600855928854),(1547,3800277003554703794198),(1548,16711950520),(1549,959382182505652371),(1550,1035950524204638342),(1551,1080995317645164735),(1553,197366498385958),(1554,12913148744694349021214),(1555,1153053461439037646),(1556,436900847075950640),(1558,1004420927825969182),(1559,7416419879479216906373),(1561,16712081639),(1562,122060489285782),(1563,31433842382079911780335624),(1565,1396198901773951014),(1566,188031454339142),(1567,123709353918612),(1568,5192893617573409702023919610232966),(1569,9445782426511681839238),(1571,436900847076171798),(1572,544997683829129289),(1575,13577312604388730871825),(1576,63778253305456582278062212),(1577,4169450606599229636625),(1579,34156213156237184021954608),(1580,62569327548887949571621000),(1581,828750302635262087),(1582,15436759218),(1583,6789217068525479428228),(1584,14942322109752514502662),(1587,118211795796118),(1588,140751247286460),(1589,8486511133003174191143),(1590,12618036868861838041110),(1591,9186870392115064709145),(1592,227054990180374),(1593,1153051262080164028),(1594,77380144848956865694474416),(1595,12618036865012607426579),(1596,391846156621307929),(1599,120960574963845),(1600,2039992),(1601,7268863942938726662278),(1603,136905372541112),(1605,175925551824927),(1606,123709354033348),(1607,77379554490089512451121301),(1608,1396149423549374502),(1610,436899747228540953),(1611,436899747228737567),(1612,9445818456959444811977),(1613,990909029500035205),(1615,170986742202416),(1616,136904701313193),(1617,1153054009651085471),(1618,129756667805853),(1619,1153045213624918161),(1620,17181581517),(1622,118211594543254),(1623,16711909564),(1624,16711786684),(1625,16712081609),(1626,118211795853460),(1627,140754200355017),(1628,117112082899092),(1629,15839535317),(1630,127008023134415),(1631,1040432131384615062),(1632,34088887443478),(1633,1612420065218322502),(1634,47832782790687),(1635,16712007905),(1636,7859141737249454194841),(1637,136905372795105),(1638,887310291930628229),(1639,17181425775),(1640,131957301747884),(1641,16175079631),(1644,8523395679382683246727),(1645,1153042463302525077),(1646,1085497815747567748),(1647,1261048029516054545),(1649,140754199847065),(1650,9482585828371828482201),(1651,824256599485046934),(1652,118211795853513),(1653,118211795460249),(1655,120960574455955),(1658,65894242622850078675615876),(1660,140754199945369),(1661,136904298635417),(1662,7859249834636969386117),(1663,13208364209366677250121),(1664,84628017435285879810891796),(1665,206716307120201),(1667,9445818456959310487711),(1668,1153052358772883618),(1670,1860034479021023257),(1671,1153042463705120930),(1672,1013427028241260745),(1673,55616454456021597966966920),(1674,391843406231576596),(1675,1153054010523426989),(1676,968389381894627481),(1677,1540282755445891091),(1678,1540287703248609302),(1679,16711999657),(1680,544992731194376212),(1681,1080990367828746281),(1682,66498779337645340180627590),(1683,950360688592978068),(1684,1396163716931960851),(1685,66528037273641),(1687,127008492609695),(1688,16712057054),(1690,122060220211335),(1691,64080743203954847623815303),(1692,15100993695),(1694,193520556818509),(1695,252559716987521837668862312452),(1696,1008926177124515936),(1698,262474421489161483201370275844),(1699,55616491349509745386070151),(1700,99135754568063921825587268),(1702,8154384229017440518280),(1703,7859258844035449143429),(1704,990891434562527380),(1705,16643981365),(1706,103915929854108),(1708,119687567288493311217205314),(1710,32989040074774),(1711,990909029500002437),(1712,8117526773515532419205),(1714,8117526774614708363397),(1717,37056449636262464445415526573215416456),(1718,1860034478551121945),(1720,123709488275589),(1721,11275280424),(1725,140754199961753),(1726,9445818447060484243615),(1727,89464347903039054343864345),(1729,7859159753297432559769),(1732,1612345848116011055),(1733,111225344837124888237309997),(1734,13577312602189103489072),(1736,1012738319093439244299231444996),(1739,13577312604388730732561),(1742,1657391190910001193),(1743,262474118076966323544475885574),(1744,8855126267699847921694),(1746,32040297639329678275895302),(1750,911230258555598558044417925168),(1751,127008694321327),(1752,1441203012210237461),(1753,981897982156111924),(1754,1819512527802261548),(1756,1035947774888738918),(1757,7674750867053080813713),(1758,101167217795220),(1759,11843877110563008741424),(1760,981897982156013608),(1762,8892330563603707216031),(1763,105014904504479),(1765,1153043562545701022),(1766,1117025211021435000),(1768,53199193144132843315757192),(1769,1153042462564171933),(1770,123706736394397),(1773,1585320400316342301),(1776,1153042463034032290),(1777,1153033667075104864),(1780,111225344837137533896097839),(1781,10847144917140509089798),(1783,75263934242691524634812468),(1784,8892344074404334141599),(1785,33551602663459632861003820),(1786,616563963369094323334083297414),(1789,8264843990133075779605),(1790,5829873772402676318229),(1791,12751593567),(1792,9445732852278210510876),(1794,9150301217023463555192),(1795,31435871731111196889497625),(1797,9445818456959310102673),(1798,9150598493085333971064),(1799,1080987620392304799),(1800,1117015316825890936),(1803,3023169),(1804,117110337872029),(1805,170437120548886),(1807,15033172021),(1808,4169428084752130891798),(1810,15033172053),(1811,13208377720715449131055),(1815,75264229494182245739954328),(1816,1474723),(1817,17614157431096058850378158117688090630),(1818,1117016417612955768),(1820,981896882443313287),(1822,1013431426019131444),(1823,423386195406520339),(1825,1035927981732978822),(1826,11274723368),(1827,262463237929012188374643032068),(1828,4169292956418183430161),(1829,9445818456959310471328),(1832,175929444253713),(1833,837766848812695697),(1834,508960090515554321),(1835,1117016417478754424),(1837,140754199961769),(1838,1261055726500126740),(1839,1585329197751574557),(1841,117110136373405),(1842,17181565118),(1844,812122821762991257833175326725),(1845,1085494517682479270),(1847,123625283020393905364606980),(1848,8892344074402589327519),(1849,1117024657037140041),(1850,1008872844031688745),(1853,995412629463040040),(1854,981897982156275784),(1855,16107044917),(1856,175924880678941),(1858,1085471426327363741),(1861,129757070459037),(1862,15101034653),(1864,1153053461438775470),(1866,16710885439),(1870,8228175710559159967784),(1871,1261055727171215367),(1874,140753596285137),(1875,9445746396615687774361),(1876,860291444757594268),(1880,1085485719844307103),(1883,136904701649097),(1884,1121523314298626201),(1888,14295474323),(1889,154485075001366),(1890,1121444139662254100),(1894,1585388572453380169),(1895,3579060207449779937300),(1899,1153038614273474717),(1901,8560226109437932413063),(1902,111225344864159680141066285),(1904,8523328117690885988497),(1906,990909029164556421),(1907,544975689837912084),(1910,80273342496821),(1914,860289795288826018),(1916,123709889871900),(1917,1819512527667970077),(1919,68010121088617062100770900),(1920,12618969199196854738969),(1922,131957301542989),(1925,136353669611573),(1934,131956496572564),(1935,15975889274215164805145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751468 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf4423828312d5 0xbb459181a30f3a 0x20641b481450eca 0x12cc1cf873f07ce) (w 0x2400982750c3e 0x53c421827b001e 0x1de401183630416 0x4c15183ad05aa)) (q (w 0xd8c0d5800f0012 0xd74105827b0c3e 0x168410888568047 0xd241ae815d0e7e) (w 0x210c011859f0412 0x3c105861f029e 0x214a0a2c0130012 0x4c0a2873d0b72))) (q (q (w 0x8e011800f0012 0x213a0a2c549150d 0x10ea0a7c023198e 0x213c0a785cf17fa) (w 0x383a0a7c00f0046 0x2cac21981c70a46 0x152430a8afd0656 0x306434982b9007a)) (q (w 0x7e40fe859d0502 0x8c427861f029e 0x3adc6fa81b2829f 0x213c0fe81f9001e) (w 0x53e0a7884b0046 0x233c41b830b1c61 0x213c3498c190c3e 0xad442341a38046)))) (q (q (q (w 0x3c00980090346 0x6ac1c08e8c8357 0xe920d9c023109e 0x45418a83691322) (w 0xe2c11382d90366 0x2a6c1a487790e7a 0x306434981a30356 0xd740ae814f0ef6)) (q (w 0x240fd80130c3e 0x8c42781f7001e 0x8c3ea88d28047 0x8e0048013001e) (w 0x150408ac5110ae5 0x68e16e83ae829f 0x10ca0d5c521179d 0x234a0d9c51d0a22))) (q (q (w 0x8c1ab41f78c9a 0x7f62a4835683f7 0x20644ae855d09e9 0x7f601181fc8413) (w 0x82e2788e5b02a5 0x25d2108c27707cd 0xedc26842758bb6 0x36ea13dc0230776)) (q (w 0x28ac2b68e7d08f2 0xee41db827b0a06 0x350432c87970ec6 0x10bc211842903fa) (w 0xdc43ce41fd8046 0x5e6758af5002e 0x21b43428b910415 0xd9c3ab801703fa))))) (q (q (q (q (w 0xea41dd83b9076e 0xb6439e8e510f3e 0x10bc2118429075a 0x24c20c40178046) (w 0x25d446985c11cfa 0x10a41dc83b7085e 0x5c2cf80230846 0xeb43cf82d90e7a)) (q (w 0xca426540179ca2 0x19242788c81022e 0x8c1dd83b9077a 0x7dc00b870f128a) (w 0x19642da825083ef 0x8c2118429085e 0x5a42ae815283fb 0x13b427884d50652))) (q (q (w 0x7f443686850cc2 0x1e440fb87570c92 0x10bc1de80170e26 0x108c21483b9076e) (w 0x346200bc0230776 0x5a601183bb0772 0xe3c40c855d06ad 0x1de20fbc0170046)) (q (w 0xeec1de81f70e12 0x16643bd41f78046 0xee41de859f0b52 0x13543ab41fd8046) (w 0x7f469080dd01e2 0xcb41948c8111a6 0x7ec2ae81530c92 0xeec1db83bd022e)))) (q (q (q (w 0x7dc3ce815d0046 0x8c1dd83b909e2 0x1de41c7820881e3 0x136c1dd83b902d2) (w 0x1e3200bc0170046 0x306200bc01701e2 0x1c8c3aa40f1869a 0x6a604d81a882d3)) (q (w 0x309a0fbc24311a5 0x11e420a86850b9e 0x1d9c2b4856d0a62 0x1c243bc894d0d92) (w 0x374281878d1a82 0x13542688af1191a 0x187c12182a710da 0xeec1dc83b7077a))) (q (q (w 0x10bc73e801717de 0x1e7401184230852 0xd2465041fb9dda 0x1a142988c2683fb) (w 0x4a460c8d410782 0x7f43bd83490c3e 0x29943ab8af10f1a 0x7ec1db83bb05fa)) (q (w 0x108c214801717de 0x1922104c023085e 0xbbc01183bb077a 0x92104c2090ef2) (w 0x2fbc0fd8209080e 0x10bc2118429002e 0x10a400b82a70046 0x7ee011842f0846)))))) (q (q (q (q (q (w 0x6b2105c73f08c6 0x82c0fb42438d82 0x10a4211801717de 0x1520fbc023085e) (w 0x150402a420b8a8e 0xa0608384d484f7 0x18ea141cd8911fd 0x271c26a42a380f6)) (q (w 0x1bb215ac3171972 0x96a16ac11b0f7a 0x29c05e425b8e9a 0xca601a8ee485db) (w 0x30d2196c2d9160d 0x14e41e043638aaa 0x14dc23d8a968717 0x8b47618164874b))) (q (q (w 0xc426a43e780c2 0x13ca018c4b9006a 0x5921f8c46f08e2 0x642216c0610086) (w 0xfdc569446380e6 0x132e28e8e4a8993 0xb32284c4bd1835 0x171c6bf452f8e0e)) (q (w 0xf1e21b83c68aab 0xa0221bc5411869 0x14642694281879a 0x12f407f84d28afb) (w 0xcac2c78afc8b1b 0x1a342a4867f0cf6 0x1944444458f9832 0x28fc1f5800a8b2f)))) (q (q (q (w 0x15e425188948b33 0x125c71e459b8ae6 0x37bc0da81dd0b36 0x16a62158c268b37) (w 0x15bc0b6846709e5 0xda233c5471082 0x357c012403782e6 0xda2e0c88b034a)) (q (w 0x1144221857902ee 0x19bc33582190892 0x170415c84671b66 0xde3498661069a) (w 0x5de14e816d12bd 0xf5c1fb82931121 0x1ebc27982d700e2 0x5b62a381e702da))) (q (q (w 0x8662bb846b0875 0x151c0bb888702da 0xdc28f8e3d034a 0x2f7c330888112e2) (w 0xde44786570d26 0x1c414983931101 0x17544488b29110e 0x2b34433888f0b92)) (q (w 0x147c26d81a482db 0x222c2a38e3c82ef 0x79c705417782ee 0x19cc15080a083cf) (w 0x128c2fb84531d4e 0x151c6598db307a6 0x79c01b81a50572 0x197201bc1770d26))))) (q (q (q (q (w 0x26d444580a182da 0xb5c01b867702e6 0x25c40bb81e70f5e 0xde32b86930cc2) (w 0x19840bb8af7119d 0x223c2cb80370d26 0x5b62cb888e806f 0xdc28f8c8f119d)) (q (w 0x2820bbcc1902da 0xdc42487af05ae 0x2860bb8acd10ce 0x1b7c27989451875) (w 0xa4c12c81e787ae 0x167c443822700e2 0x30cc5318cb31122 0xb5c1c780a11116))) (q (q (w 0x204c3d78c1913f2 0x2b342cd884910ce 0xdc447815d02ee 0x1c0c53f40378d26) (w 0xe14375809e80e3 0x9f444581a51962 0x2de42ab8db304e6 0x1a1438d8e650966)) (q (w 0x187c1c3838f1026 0x27e41a685810046 0x27e1a5803702ba 0x195c4b882271325) (w 0x5de65988968143 0xdc1a680410142 0x28626d81a50b02 0x104050809f02ed)))) (q (q (q (w 0x6942c08037069a 0x6f4409403789b6 0x10626d81a5071e 0x221c04fc5db0cb9) (w 0x1c6c44685310782 0xe3c40981d90d0a 0xe1c0208897069e 0x136c0d283190b02)) (q (w 0x10601b87d10252 0x1d242fc82730ae9 0xc2438786bf0456 0x27c5948c711c0e) (w 0x1043e8834f0252 0xc644498883006e 0x16042d086850c3e 0x32dc01240a19902))) (q (q (w 0x1a1405088910486 0x15646d940a1911e 0x19bc31685171a62 0x3aa415f8cb10cda) (w 0xd144ad8ceb04ee 0x5de34286610cba 0x9dc656814705f5 0x192415f8db306c2)) (q (w 0x15ec29585270a2e 0x9d42eb85d109ee 0x1a14330865d069e 0x13c20bbc1770972) (w 0xc9c195864904de 0x1a14330865d02ee 0x149c27b41778972 0x39942a98db319d2))))))) (q (q (q (q (q (q (w 0x1a1425c81770e36 0x13443168cd082ef 0x1a1432b8965117a 0x52c27541a592ea) (w 0x2204574879d0672 0x355405081a7021a 0x222c2e7861d0582 0x191c337871b02ee)) (q (w 0x232444b81a5097a 0x19f432b89650c5a 0x1a1473282ad12ea 0x4a402088b4821b) (w 0x396c44887d11102 0x221c0ba8243069a 0x5dc4458c81021a 0x28444040418d0a))) (q (q (w 0x5dc44586851cb6 0x159c09487d0821b 0x3254409414b806e 0x52c44089f9073e) (w 0x225c448810d10ce 0x222c238860f0c2a 0x3204020888f02ee 0x147c44682ad0a06)) (q (w 0x52e64a89f8821b 0x696686875b1409 0x338c03b85cf1121 0x52c0d287d1006e) (w 0x434698855f1026 0x140c28f82ad111a 0xe1c0bb888b0d0a 0xde64089750082)))) (q (q (q (w 0x225c65985d702e9 0x22f44e688810142 0x20d40208975006e 0xde0bb888b0d0a) (w 0x5b2020c1c70aed 0x308c25b4037806e 0x385c3134077844e 0x156c0a940a196d6)) (q (w 0x52e69f8c90821b 0x15e20b6c0050225 0x12343a1417583ca 0x33c32441779476) (w 0x6f627e856c819f 0x7665b38a390805 0x7960348061146d 0x2262121c4890ad9))) (q (q (w 0x19ea137cb45006e 0x12ac653427588d6 0x8ce2a482328543 0x2ed2045c08b18a1) (w 0x2752156c60f0ab2 0x52419a42bf871e 0x41c58d42fb85ee 0xce616b8292864f)) (q (w 0x5b206dc18f01b5 0xcc280400d801a 0xa2c1d6403389a2 0x63e34383d482db) (w 0x19fc68782c50cf5 0xe4e23d8be086c3 0x28a1e9c68706c1 0x78605e80c103c2))))) (q (q (q (q (w 0xb261e682c91309 0xa561ad82951de9 0x13040a943d584c6 0x110e2a484ed15fa) (w 0x1962151c4a10545 0x160416d44518b8e 0x46408f8e4685b7 0xebc0b282d308a7)) (q (w 0x27543cc87190d92 0x28da169c5c708a2 0x1d6208cc119023e 0x8c430446783ee) (w 0x11c625f86488047 0x59a244c2d914ed 0x4fc580406380c6 0xbbc14d89e48957))) (q (q (w 0x3ec085846689d7 0x18e03980628217 0x13f63ed80e30fb9 0x151e43880e310e5) (w 0x15d647a80e31205 0x234a2cbc0ff0d69 0x1062083c0f9020e 0xee41db84670b96)) (q (w 0xf2424f841c8833 0x2d8474f8a368b37 0x171609c8d468b83 0xc8e1908deb0645) (w 0x10322e7c68906c1 0x147443645d1878a 0x2e2401145e38a22 0x17e628f8a928bcb)))) (q (q (q (w 0x165a06dc2f901b5 0x1a1c5ee42f98212 0x9ee25f827a8b2f 0x26f213ac55904e9) (w 0x1a140ea44bf8d0e 0xfa62d983e883ab 0x39a2306c5590cf5 0xf641d246138b7e)) (q (w 0xf666de84ea874b 0x5c21f3c12507cd 0x1cc16941718b7e 0x1c6038874e85a7) (w 0x3aa275c68f1215 0x2732075c5150a8a 0x2c233451593d6 0x18760c681890c2f))) (q (q (w 0x23aa2e7c5490b9d 0xc82316c8f901c6 0x274151462f86aa 0x18c667d88868547) (w 0x31ca339c54900a9 0x3f467746778d2a 0x38c01f88ec8d03 0x1a7e0f286ee8d3b)) (q (w 0x103a355c03f10e1 0xda1e3c411078e 0x151408a403799f2 0x10462ea8cca822b) (w 0x1ab62b984410aed 0x30da359c3691981 0x1a3415046b580da 0x1ade2908c9a8543)))))) (q (q (q (q (q (w 0x1892163c2c70179 0x155c33f46b996b6 0xc9c3238ae48d83 0x1b5e6ac8a44864f) (w 0x1b7e0018a370d4e 0x1b8625d851112d1 0x34822e2c1db0b89 0x2ef2372c7070236)) (q (w 0x1a3c64c46e78a56 0x180c11185868de3 0x180e09487f68b0f 0x1bf6252868d0af1) (w 0x301a391c65b1885 0x30f4341472d897a 0x11ee23d856a8e67 0x48c68d801b1a89))) (q (q (w 0x1a8a3a1c5391276 0xa9457c46a3871a 0x58e0928162854b 0x2d23a2c4330b31) (w 0x2e422284b108d2 0x1e605380790182 0x29e289852317dd 0x2d62a1854d17dd)) (q (w 0x9ba222c64b1205 0x82c00844698ca6 0x1934475420b84f6 0x1a544ee474d807e) (w 0x1d565138a2a8e9f 0x10223acc65511d5 0x15645c044098972 0x1dde51984668ebb)))) (q (q (q (w 0xc9a3c1c1411465 0xcf4664416b82d6 0x1fc0c0432785de 0x317c07b846680ff) (w 0xfc07188f28303 0x1e4628e89988f13 0x119a3cecc831579 0xcda3d2c1510292)) (q (w 0x1662026c04d0096 0x1ea60a48ad9086e 0x10cc0d985411931 0x23ea0d9c4b904ca) (w 0x109447b44338d3a 0x1a763a688f88a83 0x23da15cc6930571 0xd2423447af81c6))) (q (q (w 0x1d444538ca10f97 0x326c34081f68ea3 0x10c41858c6883ef 0x229434982010812) (w 0x941a788a30002 0x5743a8886912ee 0x183630a860c8813 0x2a342048a8913f1)) (q (w 0x1a0617e834e8813 0x1972204c4091901 0x1a4c23488f90b1e 0x163e2048bdf035a) (w 0x1f363fe80e30ffd 0x163e20483c30b1d 0x12264b5848911b5 0x2404571802506f1))))) (q (q (q (q (w 0x6045fd8b0f0286 0x8c19f82ef0956 0x1f4648b86510fd2 0x24321cec39d0f25) (w 0x1f463e8887d0002 0x23cc3ebcae30049 0x1f4619f87d101c6 0x31fc3bbc7a50eed)) (q (w 0x2bb23f7c52b1d82 0xbde3d2877705ee 0x1d4448b87d108d1 0x27c23bbc58f0812) (w 0xcfc1a2826f035a 0xcfc23441ad8812 0xfdc2ad84f48fa3 0xd1419f8a008ab7))) (q (q (w 0x12e43f747f38812 0x1d643e884088fdf 0x1fde204833f04de 0x21dc3fcc65110e1) (w 0x204e3298758900f 0x1222413c6531005 0x292a244c82706e2 0x140c1df848700e6)) (q (w 0x3a44da8abd0ff6 0x25d42cf848901ba 0x32f473d84f68913 0x1fbc3428cb70912) (w 0x1ddc3a887f70972 0x6b4204833f04de 0x9ba0d6cc810fe6 0x423444898002)))) (q (q (q (w 0xc60188a5c88d3 0x369227bc4db0001 0x262c1374047808e 0xbbc25581808fdf) (w 0x38c3eb88e88303 0xc417b44ab91ee 0x29ea018c4b90cc6 0x50c1c387df1bf6)) (q (w 0x2c243c982d9022e 0x8c52f89cb1426 0xc601888e905de 0x60406e80630fbd) (w 0x21d401887a518be 0x12ac57188d905de 0x1d4420487770da2 0x24143e881ad0b1e))) (q (q (w 0x30cc204858f035a 0x146c29688f08063 0x5d6292817480c7 0x60603682d7151d) (w 0x6b617980ff0629 0x260a17bc53309c1 0x504233440985ba 0x14963d788e88957)) (q (w 0x80460c8cdb069d 0xc418c86930a3e 0x286468f85058a0a 0x9440e458f8fbe) (w 0x38c474475181c6 0xd2c3684777804a 0x42433382b48da3 0x33e41a58c0d0972)))))))) (q (q (q (q (q (q (q (w 0x1e4e32888e8856b 0x3ae43bb88f7056a 0x347c482865304de 0x80440942b58b1e) (w 0x2f342bc47af82e6 0x1ebc40987d78a3e 0x1a4c01b8c331832 0x5400b82a68f5f)) (q (w 0x148c28f800b0022 0xa9e25583aa802f 0xad62c787af0569 0xeaa255c79d04dd) (w 0x2eba09bc2a7026e 0x12ec2be42a7827a 0x15f61f68ee08757 0x1d62072c48701c9))) (q (q (w 0xe9c2f7866b0a4e 0xe9e16c8cb106d2 0x2d9c2a98a390e45 0xe1c1c78b7a8b1f) (w 0x163c3068251074e 0x32dc2cf88db090e 0x1a146408975006e 0x347c15a891710ee)) (q (w 0x23aa128cc330062 0x38c65b82b5804a 0x347c12888f90d0a 0x38c15a42518fc2) (w 0xe9e3428360856b 0x194412847598a62 0x194c34280368f3b 0x14ac3ff425184a2)))) (q (q (q (w 0x9443ce87da8f5f 0x1fce32887da8f3b 0x2c13c810d1959 0x26d46038517000a) (w 0xc2c5a38303196a 0xc6432e8661069e 0x943ee84b90062 0x1a143ce82511a3e)) (q (w 0x18342c787e6821b 0x32044ba86851962 0x1e7401287dd021a 0x4364bb8d1f04a2) (w 0x74605683a103a1 0x7445b283770351 0x66a07dc0fb0312 0x2c67a41898252))) (q (q (w 0x172427b84ce8337 0x1e6c39e84670772 0x25020d4c1fd021a 0x23dc48280730b7e) (w 0x280a0e8c87511b2 0x1004236846f0e46 0xca432184b91a4e 0x16340d48b970222)) (q (w 0x172432d88c88353 0xca43218d2717f2 0xc418c8b970222 0x2fe2128c1a903fa) (w 0x9441de84670b92 0x7f401883190352 0x1ddc47b41a98b1a 0xc2c65883d084a3))))) (q (q (q (q (w 0x6a40028c0709a2 0x7f412842798cc2 0x109a181c2790972 0x12e4181834f804a) (w 0x9e60fe810d04f2 0x61402986750b39 0xd3c08643038972 0x7f4128840183fa)) (q (w 0x6a413c830304a3 0x19ac32d8c8084f3 0x190c26883d10892 0x9e60d4800504f2) (w 0x12e40c280531731 0x9e432e81a904a2 0xefc1a781d080a7 0xf5c0fe810d0062))) (q (q (w 0x7460d4805307fa 0x236447b89531a01 0x136406e840110ea 0x7f4086803103a2) (w 0x6a402983fd07ae 0x4340ae850480a7 0x9bc4bb805303fa 0x4441948d2680a7)) (q (w 0xa5c05141a9972e 0x185a05dc0c10176 0x109c47b41d18022 0x74425c8cbc84a3) (w 0x9428b852704a2 0x7f4086851f168e 0x9bc4bb80531866 0x9e671288e880a7)))) (q (q (q (w 0x9bc3fc80010f25 0x443b429789b6 0x14c14b4001920a 0x9bc0fe84db0002) (w 0x5c43624303821a 0x38c47988eb02ca 0x2352194c12900e6 0x9e4194c32901c6)) (q (w 0xc418182510a8e 0x25dc13781fd021a 0x3be4337427980a6 0x894110836909c6) (w 0xc640ac8c37151e 0xc2181c8ef0252 0x251449f810d1e02 0x1a4c1818d010d7e))) (q (q (w 0x1cc07188f305b2 0x167c018810d00a6 0x14c4bb8b9d04f2 0xd3e504881a8607) (w 0x1a3415c801706c1 0x22b4346860d0a92 0x2d3c47c40178046 0x74600a81d08573)) (q (w 0x14c18180170571 0x1184206401784f2 0x9e63c0872b08fa 0x7f40298017100d) (w 0x944086401784de 0xc408685250652 0x7f44bb80530a8e 0x94600b8cc704de)))))) (q (q (q (q (q (w 0x9bc26d82970001 0x9440fe810d00a6 0x5c137865d0d26 0x4840b240019866) (w 0x14e008819a802f 0xc640ac87c110f9 0x1d9c363871710f6 0x141c623419b8d92)) (q (w 0x36c40b041fd8a66 0x742128c70f0d7e 0x1a14658866f09f6 0xaa4159850a852f) (w 0x146c29681d08553 0x197471786608567 0x4340ae80310632 0x742000c00105fa))) (q (q (w 0x2018c5170a4e 0x12740e840018d0a 0x1a343e58660821b 0xc0e66385db11b6) (w 0x10ec13a804107e1 0x9ba020c5490466 0x2e5446042758692 0xd2634980d28653)) (q (w 0x1a8a196c2270659 0xf3420243fd8712 0x10162958c9a8803 0xce28b803309a5) (w 0x16a2213c5531b81 0x8fa230c0010a86 0x233449e423f8a2e 0x25343e7446d8ab2)))) (q (q (q (w 0x3a7224ec0dd133e 0x2d2c13744cf8abe 0xa9e1f582a689ef 0xab41e9818f084d) (w 0x2b5c39e43eb9062 0x109e25c8cb91a9e 0x109c268804b1a99 0x2e346e08c670792)) (q (w 0x9ba213cb670972 0x43c13741ab8356 0x7a469b8442821f 0x1416251874e89f7) (w 0x146e30888cb0cf9 0x76223dc53708f5 0x9ba0ecc42b0aa6 0x1a2c65142f385e6))) (q (q (w 0x14b61cf86c08a4b 0xa222c7c03f11dd 0xb9450e428981d2 0x3ac47889c5013a) (w 0x211c25786951be2 0x3ae0ca8ef903be 0x2db2172c4a51dfd 0x151417281750d26)) (q (w 0x6bc4178e8a82eb 0x634075826f0702 0x65477c857105ca 0x23d4327817503be) (w 0x3be40ba85730d26 0x9ba075c19503be 0xd2c13741758426 0x6be187826e831b))))) (q (q (q (q (w 0x9ba109c31304dd 0xc4413742e59266 0xc4619f826e861f 0x9ba084c10904dd) (w 0xc5c1374313862a 0x44e17e8112862b 0x9ba07bc0f704dd 0x41413740ff81fe)) (q (w 0xc2e185826e820b 0x9ba088c11104dd 0x8541374317868e 0xcee19d826e842b) (w 0x9ba19ec33d04dd 0xbf41c242ef85de 0xc16182826e867f 0x9ba183c30704dd))) (q (q (w 0xc3413742f185e2 0xd1e1c0826e861b 0x9ba1a5c37f04dd 0x25cc137437f92d2) (w 0xe16521826e8703 0x35a1bbc37704dd 0x2ac413740d785fa 0xd961b2826e895f)) (q (w 0x9ba2a2caf104dd 0x2b24137457195ea 0xa6e14d826e8b3b 0x9ba2d4ca1304dd) (w 0x2c3c13745bf962a 0x1836584826e8b93 0x9ba30bcb5d04dd 0x26cc137465b90aa)))) (q (q (q (w 0x1a8e5fa826e8ceb 0x9ba391cbed04dd 0x2d1c137472b9d62 0x1d3e4f3826e8e7b) (w 0x9ba3bbcb3f04dd 0x2f3c1374781985e 0x1e76672826e8f27 0x9ba3e5c85d04dd)) (q (w 0x303413747e792c2 0x1fe668b826e8fef 0x9ba414cd2504dd 0x2e7c137483596e2) (w 0x20f66b2826e9073 0x9ba41fc2fd1aa9 0x371413748479b96 0x1ece3d9826e9093))) (q (q (w 0x872428ccbf04dd 0x2d94137421d85fa 0x21566a8826e90a7 0x9ba080c10104dd) (w 0x386413748579b9a 0x216e738826e90b3 0x9ba25fc4bf04dd 0xbf4754485d9bc2)) (q (w 0x5ee0bd826e90bf 0x9ba07ac2fd01e9 0x75413748619cc6 0x219e54d826e83ab) (w 0x9ba066c0cd04dd 0x1634137486f9b06 0x826104826e8b1b 0x9ba0fdc1fb04dd))))))) (q (q (q (q (q (q (w 0x26c413745098a12 0x1c26384826e90e3 0x9ba1e1c3c304dd 0xbe413743d987b2) (w 0x42e085826e85f3 0x9ba006c2fd0019 0x81c13742fd8dc2 0x1b86373826e840f)) (q (w 0x9ba373cd2704dd 0x6b41374327864e 0x5ae0b5826e835b 0x9ba07dc0fb04dd) (w 0x2d5413741a98352 0x9be67d826e9103 0x220e47a800111d9 0x207200fc01f17a9))) (q (q (w 0x1fca443c03f01c6 0x1fce3f587e10402 0xa742378dd509f5 0x10ec16284210922) (w 0x13ee01e82330082 0x257a444c02306be 0xcae01e82330656 0xcac445c6530c59)) (q (w 0x3064346800110ce 0x2074071881e8657 0x153464f8296911b 0x23ec16c85671296) (w 0x223e1c780011202 0x220c448c2d91821 0xe3c44780e315d6 0x62431683030a8e)))) (q (q (q (w 0x23ea446c201111a 0x1dc449c88301c6 0x2b7469883870bfe 0x151c316888d0aa2) (w 0x331c181868d0002 0xcac44484fb0402 0x101c000868d0402 0x173a181c7f30046)) (q (w 0xcae21d86151cae 0x110c0028d350795 0x124421080410a92 0x10ec344823308de) (w 0x394c2ef43cb807a 0x7a40438099017a 0x1e9410b8397139a 0xa744af8dd50796))) (q (q (w 0x8cc02086d50922 0xf421d82c50656 0x233c34480230aea 0x432020c3030d12) (w 0x2b3c429410d8922 0x1541ab421786ee 0x12e46b88b190196 0x2e3202ac1450a92)) (q (w 0x37c71f429d8972 0x4c68887a88607 0x12e44c3432b8972 0xdde25c8d1086af) (w 0x1a5421881b3076d 0x12e45f9892908ce 0x13c20d9c3570656 0x82c0a984370e8a))))) (q (q (q (q (w 0x2bec008415384ca 0x54a132c3f312be 0xcae1bb81b30972 0x32c4af84370029) (w 0x1f9c5f540cb86ee 0x152c0c284b91312 0xd5c63f811286af 0x32e25c80cb0656)) (q (w 0x13441db814104c9 0x5746af80f906ba 0x123a07cc3770972 0x82c0a984670952) (w 0x3e40658c9b01fa 0x134c1bb81b30972 0xda065c51f0972 0x3e634a88f51552))) (q (q (w 0x25e207ec5530cf5 0x10c20a9c12d0a72 0x32c33b8d7119ba 0x82e2a482188367) (w 0x1eba10cc3711981 0x27c4137426586e2 0x147c557432b9206 0xacc0798a1c86af)) (q (w 0x3202159c66b0cda 0xda1bbc903069a 0x27c40c643978d22 0x10de4818c811206) (w 0x110e0c685e10cc5 0xdea247c2cf1bd1 0x4b418e437b8a0e 0x6244514491844e)))) (q (q (q (w 0x12ec02941899502 0x157c3414053897a 0xbb603d82ec897b 0x13ee33386390b51) (w 0x4a41138a7502bd 0x14f629e874282bf 0x2f40d6808703f5 0x20bc14f802505da)) (q (w 0xda41b882cb16c6 0xea41d6846b0f5a 0xe1c60f8dc71ca2 0x20c4698871b0daa) (w 0x187c01f887f0002 0x75618881d483f7 0x20c438d83870ac2 0x1c6a176c03f10fe))) (q (q (w 0x21a449683690422 0xfc43f881105da 0xcfc3bb42118c3e 0x9cc13e85271962) (w 0x21fc38d84b3099e 0x20c407185470d56 0x133a176c873073e 0x438d82ed031e)) (q (w 0x38c2a386ab10fe 0x39ea176c873073e 0x11621f5c3eb055a 0xc2a2a3c4d7077e) (w 0x17844ba45618ca6 0x35cc43f800107d6 0x1a1411f859887d7 0x2e546598831084e)))))) (q (q (q (q (q (w 0xfac25c8d7310fe 0x109e290888087d7 0x32a46e0846b1a61 0x1a4c28f83490ade) (w 0x8621a4cd7310fe 0x1ae2290c38f025a 0x7f41a0837d0bde 0x4a4301871516c6)) (q (w 0x21a434081fb0696 0x21ac43d82ed1b8e 0x17fc38d8387032a 0xd8473d860f10fa) (w 0x320469886851062 0x35cc43f89750b3e 0x21d41f5887302ba 0x260450241fb8692))) (q (q (w 0x21cc0fd88110422 0x183c43e850307d6 0x1a1441883611cf6 0x21fc1a488751a62) (w 0x35c62e41fb9ae6 0x11d400081cf01b2 0x1a1441883611cf6 0x32044b883451a62)) (q (w 0x35cc43f871b0732 0x1eb4209862881af 0x1c541be80d703b6 0x14841d481171022) (w 0x25c443483710432 0x167c0fd87cf068a 0xfac4398c8112ea 0x17fc38d8387032a)))) (q (q (q (w 0xd8473d860f10fa 0x21d469886851062 0x35e6b9887f0692 0x21f406cccb30049) (w 0x1fc429583a6839f 0x35cc43f883101ae 0x1a041858cae81af 0x8fc086857902e6)) (q (w 0x3064349851f0402 0x7ee6b9887f0c3e 0x140c20f85f118a5 0x6c46486a70d32) (w 0x7f40cd849d02ca 0x4a471083090606 0xdc41a87cf0fe2 0x21cc262886b10f6))) (q (q (w 0x187c06b853107d6 0x21e443b85a1080e 0x7ec43a88690002 0x66e6b9887f0d0a) (w 0x1fc426785211021 0xfac439852b0a4e 0x217c25940d781ae 0x22f44648103107e)) (q (w 0x66c34080d7195e 0x443486851902 0x35e6b9887f0c3e 0x35c4188e450fdd) (w 0x306206bcd7310fe 0x35c012419b8fa2 0x21cc0e783eb10e6 0x35e6b9887f07d6))))) (q (q (q (q (w 0x100a0e7c47d0c49 0x27520fdcad504f6 0x10ac0fd416d82da 0x35c40341fb8002) (w 0x1e00382c281af 0x8464728c6d1205 0x13f213dca6f11a9 0x235444180f914de)) (q (w 0x32bc78540f981c6 0xbb613a8c188587 0x1ff44a684e30751 0x1afc66f87b901d6) (w 0xc640ac8b830e1e 0x3ae07188ef0252 0x8ac075838715b9 0x3ae1ee8e070612))) (q (q (w 0xbb4316864b0ae9 0xd0601f87ea8607 0x23e2181c8370605 0x1a241814345888a) (w 0xd2613a870c8607 0x216c41643998aea 0xe6428f82ed10ca 0xbb43f54399925a)) (q (w 0x100e176892a87d7 0x251442d889d1059 0x100c17688650a3e 0x104c68e88828827) (w 0xda41cc870f127e 0xe6607184030252 0x248427085311b5d 0x4a4387893f0576)))) (q (q (q (w 0x1f140ef8e0e8577 0xaec49681a3105a 0x68e30f851f05da 0x16dc0758d5d1039) (w 0x16a40d1862d1106 0x38c1cc861f0046 0x1a2412a83eb0252 0x1ef20d1c30306d2)) (q (w 0xbb4222411b8236 0xdda0d1c1a311f2 0x9560d188f90c96 0x20b42c689670775) (w 0x147c176837f0352 0x30642ba42bb862e 0xda466283170576 0x68c0ae835d0606))) (q (q (w 0x192c34e41a384aa 0x1f220d1c1a304ab 0x4a449a42bb8aa2 0x14c41ee84e70576) (w 0xaec40680f48577 0x2f3406e856f0a62 0xd3432e85d7119e 0x354c28f86931832)) (q (w 0x139a15dc1a313e2 0xfec40e8ef90eb2 0x38c349812901d6 0x3c427e42ed87ba) (w 0x16940118b4f05da 0x3c62ba80011126 0x3be463c83690585 0x4a407583fb103a))))))))) (q (q (q (q (q (q (q (q (w 0x13f4557869301c6 0x224c2d280f1159a 0xaec31685750002 0x3ae0d1864f0346) (w 0x15e42b78d071ad5 0x18d43198bef0056 0x19ac225844916ea 0xd2c18587ab187e)) (q (w 0x20dc34085e1106a 0x43498c190cba 0x3c628f80251206 0xae40008a6f1125) (w 0xc64078857509fa 0x3c607580d7080e 0x15d42c086530885 0x9407c82b51106))) (q (q (w 0x101c078832b01c6 0x954075c0eb01ae 0x1e60ed807881e3 0x19ba07ccd53134d) (w 0x920d1ce91107e 0x19ba12ac08f0122 0x279215ac66d16fe 0xe1427b81750f4a)) (q (w 0xcc20bdc2ef02f6 0xfc27e42b987aa 0xff436942bb89b6 0x175407588d68587) (w 0x23e2075ca630cae 0x3ae07588a30336 0x23dc0cdc9f10911 0x195c21b87dd01d6)))) (q (q (q (w 0x3b4033863c81d7 0x3ac1d880d680cf 0x1f740cd80d681d7 0x23da076c657086e) (w 0x66e4f880ed0786 0x23e440f8189111d 0x1f7442583a70aa2 0x35c0758657086e)) (q (w 0x1922176c19b1146 0x1dc47c43038986 0x399433d83870bfe 0xbb429180a7016a) (w 0x35c00088fb0d0a 0x23da03bc19b1146 0x27c03bc07701da 0x17bc159409f8d0a))) (q (q (w 0x23dc243833f0f0a 0x235c2d5884b15ba 0x9cc48088fb013e 0x12cc33e85ff04fa) (w 0x1c6c14b85310002 0x29e3428e6501d6 0x354233804d0439 0x288c1a18b0502aa)) (q (w 0x29c40f838f1146 0x19f413982bd0582 0x442583870966 0x1dc0758657086e) (w 0x1acc14b404d8d0a 0x1f740c4804d01d6 0x2d64518657086e 0x2d42a68a2511ed))))) (q (q (q (q (w 0x235c07589010a62 0xc843808763013e 0x10dc3ee804d0312 0x23da05ac8a30cae) (w 0xe9c2818a2b06ae 0xc843808763016a 0x240442588a30312 0x13404f88d701d6)) (q (w 0x396c32b84370fba 0x343a05ac68500ee 0x1a1442583a106ae 0x7a06ac0b5014e) (w 0x1c0c4738b731786 0x1d543b3836b04ca 0x140c06a88f71456 0x371c4518d0f050e))) (q (q (w 0x2d4053839f0742 0x23ec42588bb11fa 0x195c21b87dd0002 0x235c34280eb1202) (w 0x198200fc04d013e 0x1dc342801f04ea 0x1362458d96803f 0x35a03bc5af082d)) (q (w 0x191c187409f84da 0x3dc1798212814f 0x13c05384f0816b 0x2072027c14102fe) (w 0x35a053c8e90a72 0x61c39c407d80fa 0x3ae13480d681ab 0x3b60a1833d0b91)))) (q (q (q (w 0x12e467480330b31 0x8d415c403387e6 0x196c27b80270b52 0x9e10a833b05de) (w 0x1faa0a0c64d1039 0x21640a041878c96 0x66c60c882c8337 0x206c065881c8337)) (q (w 0x36fc336421d8c9a 0x17fc1c3834b075a 0x10ec344803d0a2a 0x35c41682d90b7a) (w 0xe12132c33b0622 0x14542df866d053e 0x20b44078689007a 0x208a132c2651832))) (q (q (w 0x1e9442842698b6a 0x136c24480d7004e 0x187c407817a84db 0xe1c3d282e482f7) (w 0xb641b483ad09ee 0x1c640bd80d71a56 0xbbc13486590f32 0x136c244417b8c3e)) (q (w 0x2c8c3d2886284d3 0x35c4d780270412 0x5ec416800104d2 0x5ee30f880f05de) (w 0xcec104c48901ad 0x136c132882102f6 0x221c0ea882c82f7 0x5ee407817b103e)))))) (q (q (q (q (q (w 0x1d442448c191041 0xc44643820f01ae 0x37f4426881c841f 0x3b9c10e426581ba) (w 0x207c0ae819b04ca 0x83c41680d7110e 0x20820cdc17b1056 0x20b4443819b0912)) (q (w 0x35c0bd882b041e 0x87644384888337 0x5040d9830b1099 0x35c0cd821d1042) (w 0x83c4168887103e 0xa120a0c17b1056 0xe140ba857b1436 0x130430688510b52))) (q (q (w 0x26bc01388190292 0x221c40f81410676 0x5ec415820f105a 0xb4a013c2ef101e) (w 0x3b720a0cee701ce 0x14d434189ad0bfe 0x1d8c1be85690a62 0x1e5c3ca847f0906)) (q (w 0xd7a0bdc6590486 0x7420cdc8a3007e 0x18a0d9c5530ab2 0xd9c3ab40638a56) (w 0x8766598864841f 0x31a2132c6510ead 0x300c1e88c070ac2 0x1cfc2338cb30d22)))) (q (q (q (w 0xedc3ea88650972 0xeda13ec765041e 0x1f5410e42b386ba 0x93401283b708ce) (w 0x210a15cc27d041e 0xbac3cf806f1966 0x7e45e9805b04ce 0x35c23385d70566)) (q (w 0xedc3ea88650572 0x1de409483de83f3 0x1a2c5d48c090e82 0x35c23382b304fa) (w 0x2194000877b0572 0x7e60fc83b70faa 0x136c21884690f35 0x9f60fc873f06ba))) (q (q (w 0x1d9412f821d0049 0x99406b827d08ce 0xec443240258e7e 0x9601284670faa) (w 0xeec0fc8eed0a89 0xd24233421d804a 0xfc436846701b2 0x94214842f0846)) (q (w 0x1344295811281b3 0x3bb406c425f89aa 0x175c12f820881b3 0x13ca104c6910cba) (w 0x1e5c08b876314e6 0x1dd212fc6591a42 0x105402d853108f2 0x36e473e84191766))))) (q (q (q (q (w 0x97c2cf85a30b76 0x134406e85030e7e 0x10bc21483b9157a 0x1e3410488d30846) (w 0x119c01283bb043a 0x1d940fc84310f36 0x176406b40d981b2 0x826071858e83f3)) (q (w 0x92086c4a90219 0x1a3423040258026 0x97e2198892843b 0x5aa132c1d70545) (w 0x4613416b82de 0x9f62d6858682df 0x37ca09bc023026d 0x16b424742a38bce))) (q (q (w 0x33e06880ce8567 0xbfa009c01301f5 0x123420440d18dfa 0xaa615882a881f7) (w 0x85a15cc6570081 0x19a427d421783ae 0x7c610281f08583 0x1994169c34d01ad)) (q (w 0xbb62eb80d685cb 0x35a173c2e701ad 0x5d406b42e985d2 0xc3e2ed80d682eb) (w 0x35a195c5cd01ad 0xd0c06b433f8ba6 0xbae17580d68687 0x35a171c2e301ad)))) (q (q (q (w 0x98406b42e185c2 0x23e04780d684c3 0x35a049c09301ad 0x22406b4095812a) (w 0x21604280d68113 0x35a040c08101ad 0xcec06b4215842a 0x8d611a80d68677)) (q (w 0x35a11bc23701ad 0x8f406b42398472 0x23604680d6847b 0x35a12ec25d01ad) (w 0xc5c06b423b8476 0x9d613a80d6862f 0x35a131c26301ad 0x99c06b426b84d6))) (q (q (w 0x926126824881af 0x177a10dc24d0435 0x9343404267849a 0x36606c820e849b) (w 0x21ba06bc24b01ad 0x1652107c2ef067a 0x119c30485e50772 0x92e233832b077a)) (q (w 0x26417380850185 0x249c000891a8693 0xd5e0028400869b 0xd7604a81f90835) (w 0x54008800b01b1 0x255c0e581fb0017 0x73a008c6970d5a 0xb843df40158c02))))))) (q (q (q (q (q (q (w 0x30c02480be8397 0x30e54c87d88093 0x7420e7c03f11a9 0x14243cd41fb8a22) (w 0x15ec54e43678fce 0x213c1e682c90f36 0x362164c4b917e6 0x36209ac13f026a)) (q (w 0xb4a099c1390266 0x4330865d06de 0x8c62c1823086d7 0x134a0f8c38903e1) (w 0x32f43c185f9087e 0x7c419643778972 0x7c618f8d291786 0x45c16c8c171149))) (q (q (w 0x1564656890d0326 0xddc48385f9055a 0x12e44ad87f71042 0xdde4ec8704863f) (w 0x7b21ccc68b05c9 0xec60bf817d011e 0xa745b38ce91a81 0xfcc2fc8828876f)) (q (w 0xa7425c884f076e 0xb261648366876f 0xd9e34882ed05c9 0x41608282150629) (w 0xb221dcc30f0cc5 0xee2164c4b917e6 0xb4c64043b98686 0x27c72180ea8777)))) (q (q (q (w 0xcdc11a8284877b 0xbd64f289cd05ea 0x3202174c2e9013d 0x109448743378da2) (w 0x213c0ea4337866e 0x110428d43d59c3e 0x17dc35e866b0b52 0x211c2bd847087d7)) (q (w 0xfac6a08553180a 0x1504156884f0e56 0x3c01243f38c9e 0xd6c15a40098012) (w 0x2a007c3a304ee 0x961b085230a26 0xad62a486731461 0x20e42698cb903f5))) (q (q (w 0xd6e24b800a83f7 0x255c0a784cb0015 0x4542a7800a829f 0x15cc288810c8747) (w 0x150c00543fd8aee 0xff622e83fd0a9a 0x84a200c1750709 0xf5c21c4403842a)) (q (w 0x104e01488de8813 0xcec11d8151040d 0xcec1a5840082a3 0x105619b88f68803) (w 0x362a20cc98f083d 0x117c2c2428b8516 0x1894146843d135a 0xe241c686830bfe))))) (q (q (q (q (w 0x14c418c8159070e 0xfac005442389f2 0x10a63238312884b 0x30404e80ab03a1) (w 0x141400540498092 0x1960328af2813b 0x18a2055c47f17c1 0x8d42d4442b85ba)) (q (w 0x14543d2833109ee 0xbbc19d840113ca 0xba60ba82e8846b 0xa56197829504c5) (w 0x1f7a197c5530015 0x4342bc4401882a 0xfac07e800a882b 0x6ba07ec2ad0d0e))) (q (q (w 0x8e4135442f85e2 0x92218c32b05c6 0x1092012c5490d12 0x3092212c68f19a6) (w 0x5a6232860702d2 0x42e085806301c1 0x10f63778b570e91 0x74a21fc38f171d)) (q (w 0xf5c1bb41d38a62 0x8ca1bbc11709e6 0x2eea105c6890416 0x1e6438183250e3a) (w 0xdd2119c2270cb2 0x17fc31382910506 0xeb41c383550d06 0xa0e16c85c316d6)))) (q (q (q (w 0xe1c1aa839102f5 0x19643cc8719075a 0xa46344874e82f7 0x8ce2d883770465) (w 0x114c0bd819f1a41 0x19643cc8719075a 0x10ec1f8802482f7 0xc962ab800a804b)) (q (w 0x120c5ad87211cdd 0xfac197437788fe 0xcbe3438bb9055a 0x2721f8c68707e5) (w 0x15243478cd301a6 0x1524347867e813b 0x199c02784aa81a7 0x386a027c7f70212))) (q (q (w 0xc5c02743f3822e 0x742220cb270c9e 0x15c43fb844708da 0x2c9c0ec84b90c9e) (w 0xcc0c244418882 0x6ce0118ce90366 0xfe2220cb270882 0x17fc55a414d829a)) (q (w 0xe1c0db8683178e 0x1ce20dbc53109f2 0x45c08c84f50812 0x3746688bc88233) (w 0x1a0c13b811902c2 0x19c42f786250bfe 0xe4c0db89d506d2 0x140c0578159102a)))))) (q (q (q (q (q (w 0x1cc43cc86c909f2 0x1e541be87970ec6 0x14c40c8806900c2 0x340c59384b91892) (w 0x46645288af090e 0xdd421c85831921 0x5431287c10a1e 0xda416886710bde)) (q (w 0x108c4ea816d075a 0x3124121850309f2 0x1c0c38c8b27098a 0x1cc43c789d90f32) (w 0x1e541be87970ec6 0x1f8c00ac4870cb2 0x2d5c19141b78fd2 0x17fc14686ef0db2))) (q (q (w 0xe1c1c4838d0d06 0xb440a586f284ef 0x27541d6816d0d4a 0x184034827716e6) (w 0x12e424380150322 0x1e643818719164e 0x5632c879506fa 0x3294224861b03a1)) (q (w 0x43c1a3821701de 0x1d4a0a5c0230dc2 0x52c4048ddb08b6 0x140c27c806f0f86) (w 0x136c2b582430322 0x276459381590972 0x104c3cb87630f1e 0x186432c879506fa)))) (q (q (q (w 0x52a10bc82b123e 0x28d45fb414b8a56 0x161413bc3d70816 0xe1c34185ff042e) (w 0x1e3c4ec86c9164e 0x1e643818a09123e 0xb7a10bc6190cb2 0x138c13f42df80de)) (q (w 0xf5c16f8bc5081e 0xc8408b812509ea 0x27541d6816d055e 0x5448f821716e6) (w 0x2c9c25c84c5036e 0x1c64422864f02b2 0x1e3c4ec87990e06 0xdf420987970e62))) (q (q (w 0x186422086590f2a 0x85e310858482db 0x20aa0b6c16d0ded 0x1f6213fc7e91412) (w 0x9fc2438c2d1412 0x5b4298855d0ad6 0x1d8c3cc8703108a 0x186422086590f2e)) (q (w 0xa3421e880082db 0xe3434185ff0296 0x243448483870712 0x75c42a428d8aba) (w 0x1bb4400810f0a56 0x2dcc1d686a505a2 0x18403487bb051a 0x1c6425c819100de))))) (q (q (q (q (w 0xdf43cc86c90e06 0x157448689090f2a 0x200418d8748851b 0x17fc0a583e10b16) (w 0x24241c3838d0d06 0xeb20a5c55d121a 0x9dc3dd814b042e 0x1b24593828d0916)) (q (w 0x1574486878f13b2 0x1c643818a091042 0x23643ef86590f32 0x11040ac816d120e) (w 0x6cc422864f0c32 0x193c11a414b964e 0x2a011c14b0046 0xab41e9814b8a2e))) (q (q (w 0x9dc392416d831e 0x5945e2819117a2 0x1b2459384b9098a 0x6463cb87310f32) (w 0x1e94177833b0805 0x6142378bbe842f 0x2c9c25c8023056a 0x2c9c065802284ef)) (q (w 0xc463f427784ee 0x4de25c8137197a 0x32443be80430db9 0x189415186070c5e) (w 0xa2c16886710bde 0xafc645839306d2 0x1c643ef84870f92 0x1e5c3b187990e06)))) (q (q (q (w 0x1fa4681879506fa 0x13e422c87528087 0x31241218e5f077e 0x42c17c87c71792) (w 0x10c0da8d2f19b2 0x1d8c1be844f0f46 0x340c3cb87950e62 0x1fa43f287d3090e)) (q (w 0x4dc01887df0fb2 0x160425c84c509b6 0x2c9c32782771766 0x13d2021c00902b2) (w 0xfdc381868307e6 0x196402187990c2a 0x9dc25c81370fa6 0x5408c4043964e))) (q (q (w 0x9dc5d98a2b0826 0x1e5c3b181590c9e 0x2c9c32c879506fa 0xd3c44f40158086) (w 0x1e6478f8703002a 0x9dc5d980430cb2 0x9fc4574015964e 0x1e64381815d002a)) (q (w 0x5a200ac0430cb2 0x121c315862505a2 0xa12085ca2b1892 0x3fc06d81ad02ea) (w 0x70405e40db8012 0x42c3db41198692 0xdf43cb8763089e 0x1eea085c6590f2a)))))))) (q (q (q (q (q (q (q (w 0xdf408588d9009a 0x238a026c6590f2a 0x1343e1890d09d2 0x12c414c85010232) (w 0xac1df8cd103a2 0x92c41e83cf005e 0x16a433885ef01b6 0x540da8d2f19b2)) (q (w 0x2ecc2c084b909b6 0x1e5c398864f04ee 0x2c9c01880430cb2 0xb543a4402f8012) (w 0x26417380b88087 0x11dc12584b5010a 0x71c0e68dc7028e 0xfdc27a8615029a))) (q (q (w 0x185434180150012 0x12e413b8bb3005e 0x44410b4015964e 0x54417d820701b2) (w 0x7ea017c23d0676 0x12e433981850992 0x2ce400a404d8012 0x2ecc327802f009a)) (q (w 0x1ef200acb2704ee 0x5b400a404d8dca 0x118a00ac009164e 0x22bc44f87d3090e) (w 0x8cc48f40858972 0xf5c1df8a4d115e 0x171c59381850ae2 0x11443cb87310f1e)))) (q (q (q (w 0x6dc0424099802a 0x5643278b270132 0x1e541be85c70052 0x5204cc01508a2) (w 0x266327809904d2 0xb644ce83691a55 0x2c9c09b87e9090e 0xdf43cb87630b8e)) (q (w 0x2e600a84510f2a 0x3b9c0dd852f0321 0x1e6436487190b8e 0x21400a807308a2) (w 0xa404c80b902ba 0x171c0ac864f164e 0x54228879506fa 0xa60048b2702da))) (q (q (w 0x13bc46e81171821 0x12e44ad81371686 0x5b447182d9113e 0x12243ec40858012) (w 0x2c9c26d8029010a 0x36b2014c64f002a 0x1e54695876306fa 0x114424382d90f2e)) (q (w 0x136c24485c70fd2 0x5b400a8b270326 0x9c2042c009164e 0xd545b08e8102f6) (w 0xdf41d6827d0506 0x1e5438c86c913b2 0x34ac16c87990f1e 0x2c8447188dd0cb2))))) (q (q (q (q (w 0x22cc3ec86a304da 0xc640c980af010a 0x193c00a8b270052 0xcc27640298012) (w 0x2459384b90052 0x200402682cc8053 0x7cc5608859044a 0x22fc484865705b2)) (q (w 0x1e6437486c90e32 0xc7c3ef88a51a06 0x6cc48688d91642 0x193c00a8b2702da) (w 0x4c2019c0090052 0xa3c508842d1b4a 0xeb401080c506aa 0x2dac0b28ac10aaa))) (q (q (w 0x1a8c48682d91dce 0x1c6418c88bf1212 0x19643cc86e90d92 0x1f7c00480731cea) (w 0x193c0198b270326 0x5601484db002a 0xcc00a82c911b1 0x56593864f0052)) (q (w 0x54014c00900a9 0x31244574015964e 0x14c459388a5031e 0x15642a9800b0a92) (w 0x31244154033802a 0x1f7c62487e8809b 0x112412b89d480ab 0x58406e8bc91672)))) (q (q (q (w 0x63c090838f1292 0x15642a9800b0a4e 0x2082042cb27002a 0x15242988085009a) (w 0x2c0c784070aba 0x2c9c00a85590aa6 0x149c3fb803300aa 0x2c2a48531031e)) (q (w 0x2c9c00a85590aa6 0x63c11a40338c9e 0x15642a9800b164e 0x193c0198009002a) (w 0x12e40848cb88067 0x2c9c0178022809b 0x152011c0150a92 0x136c327804d0912))) (q (q (w 0x2c2a48531164e 0xcc00a85590aa6 0x15642a9800b031e 0x132017cb27002a) (w 0x15642a9800b0c9e 0xbc3ef8015164e 0x367a02ac0150a92 0xd5414782b11422)) (q (w 0x2b042aa83ad0042 0x3b9c2e382d916d6 0x841f8890c8043 0x5940628121023e) (w 0x208445f89091dce 0x1b2438c80730aba 0x15432c87990dd2 0x152401780330b8e)))))) (q (q (q (q (q (w 0x2542cd4021802a 0x33a43ec402f83f2 0x2c593864f009a 0x8400a85590aa6) (w 0x8c042889e8067 0x8461680330c9e 0x154c005818f002a 0x122459380150ab2)) (q (w 0x33a4019864f09b6 0x15642a9800b164e 0x193c1db4023802a 0x1524010802311b2) (w 0x10aa00acb27002a 0x25d2010ce511c2e 0x251c0b04023861e 0xf4c0c7875c8067))) (q (q (w 0xbb432e40558012 0x2660908d5c810b 0x2e63f081031005 0x15a062c55d1a5d) (w 0x36e6a980578002 0x115a081c36f0cb9 0x1294005410b8e32 0xb846e8411f8932)) (q (w 0x7945ab81648263 0x51e1eb8bf6826f 0x53629485190015 0xaac1ac80c90d3d) (w 0x6841d781bd02ce 0xdc407483a90512 0xab438580548193 0x5a61b1800a80ab)))) (q (q (q (w 0x27320b6c0090509 0x242d4417b8012 0x64600485be830b 0x1ed20c9c0091659) (w 0x2441d41a18012 0x6de004872a835b 0x21220e0c0091a11 0x243d941cd8012)) (q (w 0x7ee004885283a3 0x3a12103c0091ba5 0x2442e42178012 0x8ce0048ed6844b) (w 0x1baa070c00901c1 0x242fa42358012 0x75600481d48497 0x22a12bc0091b8d))) (q (q (w 0x241b0408b8012 0x9b600483a684d3 0x35f213bc0090581 0x24076427d8012) (w 0x9fe00483ea81db 0xbd2141c0090529 0x2407e42858012 0xa26004842481fb)) (q (w 0xcba012c0090049 0x11b401840098012 0x1b2c064428b918a 0x88c55d40c98df6) (w 0x315a111c2b3059e 0xa2a035c56d00d6 0x16dc488428b8972 0xdbc4ba428d8b56))))) (q (q (q (q (w 0x1a14145428f8002 0x3a145cd531026 0x10ec01282c5038e 0x2282007c20b007a) (w 0x1c3c5b5402586f2 0x82e342836a807b 0xab414ac18f0015 0x32cc409800103b2)) (q (w 0x29120eccd530516 0x7942f58d59072a 0x143408e860500d2 0xf7424380e907f6) (w 0x79635783ae80d3 0x1bc2145c21717c5 0x105a155c5750a3e 0xabe4628ea5099a))) (q (q (w 0x2a5c3b7848105b5 0xe941ee81fd0e96 0x240c46888e50422 0x1e408381788423) (w 0x14ac0704079811e 0x15ec354816c811f 0x1c2c0298611117a 0x1a1c0fa8e650cfa)) (q (w 0x14ac14540e1831e 0x5e628f8574820f 0x3220fac12907f5 0x15b43b387190d92) (w 0x4ea034c5ab00d2 0x281c03a40c992a6 0x1d7c16c82dd127e 0x3242b68c570eb6)))) (q (q (q (w 0x34c413685ff0a06 0x1d62d583dd090e 0x15c03a85310451 0x1a44544075890e) (w 0x121c03a88ab0fa6 0x22ba034c1590002 0x247c3f4807583ea 0x354c00f800100d2)) (q (w 0x3994018406983b2 0x2094064c39f0346 0x97c07a80e91d9e 0x1a140ec801f0002) (w 0x3043d340f59aa6 0x1dac16582dd00b6 0x140c0f5846b18ae 0x2edc0b785ff08ea))) (q (q (w 0x14c429c8d3104da 0x16ac11484870d0a 0x7c24380f507ba 0x30603481d91aa6) (w 0x3d62af80310345 0xfec09180c91055 0x30448f87e911e6 0x38c342800100d2)) (q (w 0x1a60ec8d53003e 0x14c43ad8ecd04d9 0x3061ee83c118e2 0x1fb4700839f01e9) (w 0x30409481230fea 0x1f1c40487cd0d0a 0x76400f8001100a 0x206a034c0691aa6))))))) (q (q (q (q (w 0x3d62988539176e 0x3d43d080c90185 0x1fec46a8c6f113e 0x1a1400080690fb2) (w 0x354c0ec801f01c6 0x1a41058d5280d3 0x40fa890680d3 0x4ee1ea88a48193)) (q (w 0x100446c88010192 0x354c0ec801f00d2 0x354c0ec801e80d3 0x19e10280668193) (w 0x1974640824d061d 0x89c0f841f58d0a 0x44ba81e31222 0x1c544a286e306fa))) (q (q (w 0x194c5b5870f0e26 0x39fc1b88d530046 0x78e06480691512 0x4742f58a370dad) (w 0x231a093ce5f024e 0x2dbc09383b50b12 0xc040b3824f04a6 0x270c361837d0ec6)) (q (w 0x1c4c38a871713b2 0x2dac53c870f0e22 0xdc403380e905b2 0x354c1dc80011cfe) (w 0x1a146bd87e0824f 0x78c6a981270ca6 0x1a641380c900d2 0x23dc0748ec50275)))) (q (q (q (w 0x20046a981d90802 0x14741d1406980d2 0x10dc3ee41278af2 0x237407888a88277) (w 0x78e6a981d90002 0x15cc2bc8ca90745 0x1ec41af81df0a3e 0xfec72481290312)) (q (w 0x1a4c0ec80e906e2 0xe1c0d141f19aa6 0x235409482190a3e 0x1a4c0f181f1113e) (w 0x403480c901c6 0x1d447141a39aa6 0x7640d1891f1202 0x306203acd530002))) (q (q (w 0x434981030686 0x1a403a81a39aa6 0xb4c07887d280eb 0x17bc0f241e39832) (w 0x5cc2bc84790cd6 0x147c60c8201049a 0x7c616c869306e2 0x278c698846b02dd)) (w 0x13f4290881d0aa2 0x78c69181f106be 0x354c00080e30d26 0xb7c1d90276)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,207993875794555023565875363844),(3,819742003801809029),(4,132505581109300),(5,14631420108),(6,702645114753835061),(7,9445813956108797796534),(8,9187564039927511048352),(9,67101286662874168533590068),(10,1761401),(11,1261038134314082312),(13,153933305790469),(15,16711860310),(16,4169459613798484131857),(17,16711753768),(18,136903425425462),(19,824245596717301785),(20,15101255893),(23,8892290022962065776680),(24,131956228137166),(25,2287643984011888607252),(27,140754199715892),(29,28412966742127634680979463),(30,226506979115049),(31,14295179351),(32,8855450575807863488632),(33,435607954930828455854969815192073450758150),(34,235851754471504),(35,32040297675368920990933023),(36,4868318109604165922084120947654791),(38,968391031631585332),(39,9482594844916931829812),(41,117112150016204),(42,1117025213169180792),(43,16710942773),(49,121509860581460),(50,99136086640974748669059077),(51,270245117452034053),(52,1080987066341195829),(53,77375421887924619275010096),(56,1544782504635187231),(58,72542928577134750427488281),(59,72845824317529935047622789),(60,1520415186323555193094822836695615050630436632088586158120),(62,84121834545192),(63,7416419867934277705863),(64,110510113611816),(65,8681151116851648422435048407883805),(66,140754200436776),(68,84121834528808),(69,950370032562618505),(70,110510113595432),(71,7859096689157143167121),(73,110510650499112),(74,110511187370024),(75,62871559003799854209179781),(76,32989040074777),(78,16175079639),(79,8560118009300698333224),(80,34156213174255428674388009),(82,227054990057503),(83,8265096195010676318292),(85,1585329197751590943),(87,876598),(90,828752501658509364),(91,10201538584),(92,959348640957300760),(93,515044717463179285298995593348),(96,75259801699095418256302102),(97,7379409281793667956759),(98,127008022847647),(99,3468235600881009205267),(100,8053768245),(101,123709488275657),(102,131955690807348),(103,15167824019),(104,616561545296094167939394289809),(105,132506252402878),(106,980480550526275350749570637851),(107,4706088535477877643378293350645800),(108,9798992004),(109,8053899317),(112,9150670545180874432632),(113,712789),(114,4169401057655868809247),(117,8560118003803140194344),(118,968374536742576180),(119,120410818732189),(120,123709420019767),(121,13892968607),(122,77378631977177815500644424),(123,84122639949876),(124,1116976830227611732),(125,508960090515537937),(126,132507124817972),(127,117107988783156),(128,990879339733262388),(129,9445854494003337691177),(130,6936804518167793008680),(131,132505446834333),(132,117108257234996),(133,238056951914537),(134,123709689569481),(135,117108525670452),(136,117107988668468),(137,5756068780064155664437),(138,9445746396066267529375),(140,34563498022873369502708616679178412072),(141,8215069157966257760551216481492998),(143,123709689569425),(147,77379554494589265331355807),(152,52896408282395678191190056),(153,87421443301508),(154,100615582834820),(155,983009018693486864887382687748),(157,117655797940248),(160,2454434027395512070339127830355993),(162,123709488275606),(163,999917329071652935),(165,121510330745036),(166,121510330744989),(167,9445818456958974992544),(168,968374534258720808),(169,255046177048793809618980880415),(170,963857191877664901),(171,963870386419859607),(172,1491011),(173,963870386419851397),(175,2109625640724032447088759733911560),(177,10330505474288394600455),(180,968387183273828502),(181,7859002109165579575348),(182,12483674284),(183,39881403910939324079631700110965186584),(184,128452537753131901748846600),(186,95118829191208),(187,34155733495824480477560849),(188,1117016417478819960),(189,12819292332),(192,270238519308501009),(194,12685000756),(195,136349643218968),(196,963870386418819095),(198,136901614051380),(199,16174981325),(200,1153025420805201972),(201,70125113953008977955586180),(203,34155733401252737667211269),(204,11474370266437979136041),(205,117659958976566),(208,132506252386452),(209,8855450575260187820085),(210,29319845718411576177057817),(212,990909028358987828),(213,1013428127953821748),(214,1013427027636813958),(215,846777896962129972),(217,131955825483977),(219,132505580855348),(221,1261038134985170951),(222,3579082725447514112020),(224,140753461764268),(226,67405731857672160349945996),(229,62870599701049876713406504),(230,1085489570752225332),(231,900786451766739016),(232,132506050617396),(233,72544035534923557678268511),(234,16711606324),(236,14429388853),(240,4219246330294658315468693994274948),(242,4169450606598088523824),(243,89770933429067899971493926),(248,41377089704247782638472151566024777757),(249,1116994424628510761),(250,1121506820348903477),(251,8117526769664288407665),(252,132506789158952),(253,783720903834050612),(254,436899197472710678),(256,1121528263711826068),(257,10920940921525658525704),(259,140752253730973),(260,8121049175),(262,10773132750418941878276),(263,959370087005102132),(264,337595668891237262448753796872298658242582),(265,828760198978109492),(266,90718635196456),(267,132503836221597),(269,94569074032681),(270,136905305628891),(271,589329584920166268654061821960),(273,34155991790795351010910216),(274,140752253730868),(276,3800466180030908203081),(279,279805582297411222431416524825),(280,108207052065622997253021735),(281,140751783968925),(282,959377232220102809),(283,96218475716648),(284,127005338427432),(285,100616522227752),(286,127005875298344),(287,140753596276949),(289,544992736026787920),(291,8523251546600273862791),(292,819750800901324841),(293,15101296799),(294,833265996822650921),(296,15200535985588822810646),(298,959350843001348183),(299,12819202207),(301,31433842382078812268707848),(302,91820295004200),(304,97317853143080),(305,6789194543930004275240),(306,7564070381167729320071),(307,1117024664621465641),(308,17181688028),(309,8560118009300832550952),(310,16711925980),(311,136904298405940),(312,32038858770779428822024222),(314,136901613223976),(315,72846340916441489759248436),(316,125732454690528032190963780),(317,524947026748403106550892535833),(318,1153054009650938015),(319,140753663270964),(320,959382182840967301),(321,472950223541218124266982146088),(322,828762948294066216),(324,132506252427316),(326,126451421356105),(327,136905305423913),(328,15100780596),(329,31133566412661804285370376),(330,132505782624462),(331,1121528263577551036),(333,828760199582089268),(334,118211795869897),(336,1121520015763562641),(337,4095636594410358423596),(338,130302598029444),(339,968387732828315801),(340,4169432588350818476071),(341,74962293160182513147650168),(342,16174997711),(343,633897843780818348165873967240),(347,9445813944562650513552),(348,9187559536326473875604),(349,83571004596248),(353,1319612969164136492),(355,72240992360238507778736264),(358,14906410421715883859997),(361,136901614051368),(368,97318524297256),(369,132503030849576),(370,1153058409375014952),(372,72846340749789057327202344),(373,132503030603816),(374,136905372803112),(375,12282388532),(376,12550823988),(377,12013690932),(379,1540284404982276118),(380,959348643239198744),(382,1013430326977044532),(383,1008928926440464542),(385,8338910223697456808085),(386,101716839407668),(387,101716839276596),(388,3837386685925652897799),(389,103916265185332),(390,103914923008052),(391,136904835670056),(392,136901614297140),(393,846774597487591476),(394,846777896022474804),(395,101715093651496),(398,279253416688271382),(401,93702598165046503502168070),(402,122609372594335),(403,959367336950964276),(404,9445813950610434310345),(405,132506789404712),(406,10920981455022487576612),(409,3854113441943198152676959230550089),(411,123155570753623),(412,31133566412661803815411720),(413,101717106917416),(414,101717107744820),(415,128108608430120),(416,1117009815777501208),(417,136901614297128),(418,16644751446),(419,12684861492),(421,12684992564),(422,8053940326),(424,117111747141780),(425,136905372590239),(427,70126184003809830262341765),(429,1085491219885859020),(430,8892267502764704342056),(434,100615985504308),(435,136905372147752),(439,1080992019110232105),(442,32038784983802034472189980),(443,31240857634348440055852013311651984294608388538372),(444,136903426236500),(445,2150175606465101724096830399414301),(446,3481969),(447,990909030103982132),(448,123709823492148),(449,4169401061504159547433),(450,846777897297674292),(453,34155954870289455863029782),(459,136905372147764),(460,1121528813936910376),(461,1153047962806968454),(462,1040432681274720431),(465,77379554494589265062920351),(466,436896997912944662),(469,120410818715796),(472,554652754017426409053639311400),(477,16711360552),(478,574473698252265853157117050920),(480,34155954870293305093595158),(481,136904298651700),(483,6653432566578965862610439078215684),(485,594280740393613596780031033496),(488,112163609419908),(490,136904231542880),(492,828762946817654836),(493,1612350795918467145),(495,3800421132485601181704),(498,5571380628855558709256),(499,463910897484767239),(500,99135717629532080812924953),(510,1153045213960806560),(511,4665484109443757495728421985124487),(512,123159664394264),(514,117111478526085),(520,136905372737737),(522,9445746396616359223456),(524,279806488733480985624857493553),(527,15053020595190753755202),(531,1013427028240867380),(532,950362886475251764),(534,1261048030455603207),(535,846779546632224820),(536,8892371076208741384232),(537,126458199482470),(542,29233155004771096109304498785639799589104949182468),(543,176475307499542),(546,136353803968598),(549,108313439338637),(550,132506252386509),(552,206716306792489),(555,175934544945193),(568,124259512541362),(573,1585320400987480137),(578,3568541228425153693567262598823283845790638102),(580,436896446344929305),(584,31133049867798943398961183),(599,136904768167988),(603,13208364209366676987945),(606,130855776796831),(607,1085491219550101556),(611,1265541734411264025),(613,9445818456958840709280),(623,188022797295683),(625,262463237855234218180017823750),(627,423386198426705951),(629,132506655138011),(639,3468379728164115685401),(645,34156213156237182746738736),(650,105015642783865),(656,391843407708020765),(658,1121528812259491999),(662,140752186695839),(670,6937277362911205783907758458003481),(672,123159664599136),(675,6653175107998081659955541432721481),(685,8523364151436311257238),(691,75263823089305683814064150),(696,968391031027605556),(698,136353804877944),(701,1884387),(702,1040445326866243729),(710,120960574447668),(713,9445818460806728720560),(715,16174776493),(718,140749368041524),(727,1085487370991116421),(736,983009019209995691254937231378),(738,6789117975588439728263),(744,99135754586074471641694213),(753,9150598491986426708088),(756,13577312604388730732585),(758,1044949476249747589),(761,279807395833728110513388732462),(766,131957301805228),(769,1445703312832929799),(773,1085494518957596873),(777,99136086627477144262221829),(779,117112082505780),(782,72543150154257864512987270),(785,1044949476249731207),(791,1396149423549374486),(792,9187491968584946090036),(797,62870046294216368882516103),(826,9150553451591300481076),(845,8855396525466046406804),(846,14362288228),(848,31133418915280303409061913),(850,1823994134176776196),(851,1842008532686258180),(856,227052842434582),(858,31433842382079911780335633),(859,1013427027636887685),(861,14362288214),(864,140752186753183),(865,3449113),(867,3514649),(868,3547417),(870,3383583),(871,3514655),(879,32154296157679423409392996117591471140535823024132),(880,968391031027638324),(883,950360687451996212),(884,3547433),(887,1783483730447679532),(888,1085491220154384585),(890,1842030525603495980),(892,31435023117833409453539336),(897,3547447),(899,14942159953224739758086),(900,124258908299316),(901,1117014217918627960),(908,3547457),(913,16174653492),(915,3800421132487614603286),(918,959376681726009476),(919,3481929),(921,1540361927195811910),(922,12618036868861837647879),(923,14942340130748496445506),(925,3318111),(926,117111411335220),(931,16174669983),(934,8120991831),(937,262472003637517751443241058334),(942,1117015317564457080),(945,3514721),(948,3416421),(950,34156213174255431560069158),(951,3481959),(960,7416419867933874888756),(962,34156213174255431157792848),(963,9445818456959444705440),(964,131949516423255),(968,1013427027905683604),(969,990910129816969268),(974,9482585828371828252724),(976,3468379728163981434902),(981,14698586312),(997,60755311639179097522995252),(1003,1153053461103419552),(1019,990910129816936500),(1020,1153054010523361332),(1043,10469416988),(1047,16108069005),(1049,14906410425567597223965),(1050,140751783829556),(1051,140752589594812),(1056,1153045214430617760),(1059,1153043562411311156),(1067,1117025211020935220),(1068,117110337675316),(1072,117108727062580),(1075,140754199961652),(1079,7859159753297231028276),(1080,959370087072161844),(1089,116556286443604),(1090,8560329695528098078856),(1093,14363033653),(1096,4169428065508529610774),(1101,8560329696078257004680),(1118,17181671597),(1120,140753596285132),(1124,1153053460767875220),(1127,1153053461103419540),(1166,10330568534579856269337),(1174,175925887426591),(1178,3468379737509561810964),(1179,3468379737509561810952),(1180,3579060201952221798408),(1183,3383639),(1185,108202661339699891323461673),(1186,3383607),(1190,1261055728110739476),(1194,15033376864),(1197,118211795476633),(1201,16712040668),(1205,4169419057209629024276),(1213,828762948696793238),(1215,8377249254085287559378848803184665),(1226,1153058409979388088),(1229,9445818456959310438560),(1230,911230261322650705346928705584),(1255,16712007864),(1260,3383655),(1264,15101239484),(1271,13422362677),(1273,959379434061930644),(1274,7416307274094698725521),(1275,9187433413538822389784),(1276,1121498015665127448),(1278,2629929),(1279,10200981528),(1282,1585320401323089951),(1283,3449161),(1284,170427993546777),(1287,900803498021822473),(1291,10201243672),(1301,1585329197751697481),(1302,3800421132487614603295),(1314,1010265461698437987236542169117),(1322,34156139369260889183748144),(1334,247718872306884616),(1335,3800421132487614603289),(1336,154487222747158),(1340,270242367599198228),(1341,279249566853939220),(1343,1396163716931960863),(1344,819741999438700567),(1348,12214255669),(1359,124259109626003),(1361,436899746759032880),(1364,14227767349),(1376,89464347903039054343880729),(1381,62870636662092569238446216),(1397,9187528003976283455560),(1414,131951059410985),(1417,71939277553794800009076881),(1422,8892371098750474584199),(1427,1736825),(1446,99136086640987943144554504),(1456,1261030437598470149),(1457,16712040636),(1461,175929444237353),(1462,16644735060),(1466,130305551278212),(1467,136347026006057),(1473,227053312335894),(1475,97023233508809645069303856),(1477,2031828),(1479,176475777458198),(1481,31435871731111196889522201),(1491,1261048030589820950),(1492,140754200436937),(1493,15975303740284385574934),(1496,1085495069048881318),(1499,140752388022431),(1505,170431214968879),(1507,17614157431096058850378155918396276740),(1515,16107118704),(1516,1396146123605008409),(1517,140753663410383),(1519,136904298651801),(1521,16175038652),(1522,16175038525),(1539,959382182773817476),(1541,6490650879657268016648745268994077),(1543,67103316034419602213765266),(1544,3800308532600855928854),(1548,16711950520),(1550,1035950524204638342),(1554,12913148744694349021214),(1556,436900847075950640),(1563,31433842382079911780335624),(1567,123709353918612),(1568,5192893617573409702023919610232966),(1572,544997683829129289),(1575,13577312604388730871825),(1577,4169450606599229636625),(1580,62569327548887949571621000),(1581,828750302635262087),(1584,14942322109752514502662),(1589,8486511133003174191143),(1594,77380144848956865694474416),(1595,12618036865012607426579),(1596,391846156621307929),(1600,2039992),(1603,136905372541112),(1605,175925551824927),(1611,436899747228737567),(1618,129756667805853),(1620,17181581517),(1622,118211594543254),(1623,16711909564),(1625,16712081609),(1629,15839535317),(1630,127008023134415),(1632,34088887443478),(1633,1612420065218322502),(1635,16712007905),(1638,887310291930628229),(1639,17181425775),(1640,131957301747884),(1644,8523395679382683246727),(1651,824256599485046934),(1662,7859249834636969386117),(1663,13208364209366677250121),(1670,1860034479021023257),(1673,55616454456021597966966920),(1674,391843406231576596),(1681,1080990367828746281),(1684,1396163716931960851),(1685,66528037273641),(1687,127008492609695),(1688,16712057054),(1692,15100993695),(1694,193520556818509),(1695,252559716987521837668862312452),(1700,99135754568063921825587268),(1705,16643981365),(1711,990909029500002437),(1712,8117526773515532419205),(1718,1860034478551121945),(1725,140754199961753),(1734,13577312602189103489072),(1736,1012738319093439244299231444996),(1742,1657391190910001193),(1744,8855126267699847921694),(1752,1441203012210237461),(1754,1819512527802261548),(1759,11843877110563008741424),(1773,1585320400316342301),(1777,1153033667075104864),(1791,12751593567),(1794,9150301217023463555192),(1795,31435871731111196889497625),(1798,9150598493085333971064),(1800,1117015316825890936),(1803,3023169),(1807,15033172021),(1808,4169428084752130891798),(1810,15033172053),(1811,13208377720715449131055),(1817,17614157431096058850378158117688090630),(1818,1117016417612955768),(1820,981896882443313287),(1832,175929444253713),(1834,508960090515554321),(1838,1261055726500126740),(1839,1585329197751574557),(1842,17181565118),(1845,1085494517682479270),(1849,1117024657037140041),(1855,16107044917),(1856,175924880678941),(1866,16710885439),(1871,1261055727171215367),(1874,140753596285137),(1895,3579060207449779937300),(1901,8560226109437932413063),(1917,1819512527667970077),(1922,131957301542989),(1934,131956496572564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751468 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45408f81270aed 0x5bc034411f83ba 0x348c0f8412780ea 0x38c46a8c1905a6) (w 0x49c3ec8d530002 0x76403a813b00d2 0xada093c0690346 0x20ac2bc8841023e)) (q (w 0x3064100852102e6 0x2f7c47988af0a3e 0x1fa46a980e30d26 0x76403a813b024e) (w 0xc3c663407580d2 0x8fc20a411f9aa6 0x3064100824d02e6 0x47c44586930a3e))) (q (q (w 0x1d46a9806903b2 0x35840678112823f 0x34086856f183a 0x76428f8201047e) (w 0x4349857b17be 0x47c1bc80691aa6 0x354c0ec801f01c6 0x1e12006c82700ea)) (q (w 0xe1c33e85ff051a 0x15ac3b387190752 0x258c1b485310bde 0x121c3428caf04da) (w 0x8c46e40698002 0x241c295800100d2 0xb8410340698002 0xe84667878480eb)))) (q (q (q (w 0x8cc29885ef0312 0x1a1413689630182 0x14ac03485ab090e 0x7646a9801f001a) (w 0x20bc75280be819f 0x1edc0eb8075015a 0x14c404c80fb1036 0x9b44b1823306d2)) (q (w 0x33c44f8685195e 0x1d66a9800d0a56 0x22f406081170509 0x3429580690d0a) (w 0x1d41a181d9003e 0x72c3db40999aa6 0x3a9407d82ff0392 0xda441785fd050a))) (q (q (w 0x258c45e823301ea 0x2643428caf04da 0x7c29580750686 0x1d66a9800d03b2) (w 0x95c3b78cc30cf9 0x31e427288210e96 0x22941b485310252 0x1a14657826d117a)) (q (w 0x23641ea83dd0b56 0x34034852b00ea 0x1d60ec8d53003e 0x354a04cc4950015) (w 0x9b203ac0750046 0xeec3ec40ad8a56 0x2b205fc0751aa6 0x121c11440ad8a62))))) (q (q (q (q (w 0x8c05f40ad815a 0x3400f8069015a 0x76403a84011aa6 0xda406e8a788047) (w 0xb643428caf1192 0x17fc05040698a56 0xe7c33e83690bde 0x227c3428caf12c6)) (q (w 0xbfa03ac2d90186 0x2304323824119ce 0x9b40fa83290466 0x4a403a81f70d0a) (w 0x16b41178069022e 0x7c006852b00ae 0x5740118d5303b2 0x25ac05c40579c3e))) (q (q (w 0x32bc464836901ba 0x3429581950d0a 0x8e6a9802300ae 0x222a02bc1d91115) (w 0x8e73f81d90046 0x1a4c41b81a70fad 0x354c00680230402 0x1bc37c400d80ae)) (q (w 0x23404080d88047 0x1a61a1865e80af 0xd4c3a38063040d 0x9a4307814a80df) (w 0x3203ac18f1a62 0x322042cd53010a 0x1a44042408d81c6 0x2a042cd53001a)))) (q (q (q (w 0x132c08a83a30f0e 0x36c5378a888143 0x236a056c0850192 0x934329868b132a) (w 0x2146a9800d015a 0x129c00540ad82ba 0x236c20889048173 0xf1c6c8871e817f)) (q (w 0x1b1449f872f18ee 0x194c03381670d7e 0xf742d9807301d2 0x306000891080cf) (w 0x21406d837100cd 0x41c40140678192 0xde403380ad001a 0x19e32980ad1aa6))) (q (q (w 0x16142c485310461 0x1ca449f89d909be 0xecc40b83e9073e 0x16cc1ee86a100ce) (w 0x2b404280c901b6 0x24dc091882280cf 0x63c03a8de30a62 0xf7404280730d16)) (q (w 0x2b403380c901b6 0x2b2067cd53001a 0x19c06788e91a72 0x48c538891c80cf) (w 0x2140678067103a 0x194c06480db07ba 0x32cc46e40678caa 0x149414a40858002)))))) (q (q (q (q (q (w 0x2b4345852d073e 0x1fea067c00d1aa6 0x30c29c87a1020e 0x5745d480cf1036) (w 0x1a2c06480ad00ce 0x30a2061cd53001a 0x258c32085030596 0x1ff424f85f706e2)) (q (w 0x1bc1a9800b0a62 0x1a2c056852d176e 0x2354006861f15d6 0x1be6a980670186) (w 0x165c031860f0381 0x13fc3fe821717c6 0x2b4037881d014e 0x3434585630192))) (q (q (w 0x2fa031c0c31aa6 0x354c00680670ca6 0x1f4a031c08d00c6 0x27fa033c2e500d2) (w 0xe643f1406980c6 0xc92037c2ed0002 0x14c427387c906a6 0x18c09d818f00ea)) (q (w 0x354c006868b03b2 0x4ec03783dd00ce 0x1a2c17682e503b2 0x19e6a9800d00c6) (w 0x18c03383670fb5 0x362033cd53001a 0xd4c005406f8e5a 0x28b4411818f0f56)))) (q (q (q (w 0x18c09d8407114e 0x1a43458d7b03b2 0x346a9806701b6 0x27ba031caa90ca6) (w 0x18c6a9800d1966 0x228a006c64f011a 0x5447b4063802a 0x1a6251835a80cf)) (q (w 0x52a03ac0151175 0x5447c408d8a4e 0x2b600a8900814f 0x2fe47180cb11e5) (w 0x262061c6150979 0x82447e40998942 0x2641708aca8193 0x24c07781d7011e))) (q (q (w 0x24e0e788d6811f 0x25c06c807b0091 0x30c077800a8093 0x33e32580a6812f) (w 0x5a2024c0990091 0xe5a06dc13d054e 0xd1c65240e9801a 0x363429f40ef801a)) (q (w 0x3124121873b09f2 0x17bc07787ff059a 0x1c641be8c8b0bd2 0x121c32c87990f2a) (w 0x240416c80930b8e 0x239207ac4c5007e 0xdea083c00d072e 0x79452a837306da))))) (q (q (q (q (w 0xd1c21486168227 0x10f208ac00d021e 0xd541b9838d16c2 0x34ac0dd83ad0ffe) (w 0x195c0f982d910b2 0x1e6436487191176 0xfc3ee85c30cb2 0x28aa08fc00d0632)) (q (w 0x1d8c38781611b62 0x282438089450d8e 0x20a093c121071e 0x25340de86c70a1a) (w 0x4b41c540838252 0xbcc07f82128297 0x2fe05f890082d3 0x109a0b4c00d02d1))) (q (q (w 0x1ac4387416f801a 0x247c350882a82e7 0x36404483bc832b 0x614217816c8347) (w 0x27c075859d046e 0x6120d3c00d00fa 0x22408280eb0472 0x2d40d380d90346)) (q (w 0x399400540b5801a 0x7a075c6850d82 0x21c06c401f81c6 0xaf40fd408780f6) (w 0x2c04d83ef1626 0x4c04382650c76 0xd1a04dc00d03ae 0x340d741a3801a)))) (q (q (q (w 0x6be0068212834f 0xc520ddc00d0625 0x3408741c1801a 0x3de00680f6821f) (w 0xc2a07fc00d01fd 0x3408841c9801a 0x72e006820c8223 0xc120e7c00d05dd)) (q (w 0x3418341d9801a 0x7c600682f083c7 0xd2a0fac00d0619 0x341bf41f7801a) (w 0x816006838083f7 0x27da103c00d0709 0x344fc4209801a 0x83600684ae8417))) (q (q (w 0x15c2109c00d06c9 0x3414d4217801a 0x61600681848433 0x19d20c8c00d0321) (w 0x343914229801a 0x6de00681b6845f 0xdd2118c00d0e79 0x340014233801a)) (q (w 0x8e600684888007 0x1e4a11fc00d0f01 0x343ce4241801a 0xde00680368487) (w 0x1fda126c00d0f95 0x343fc424f801a 0x97e006883484a7 0x211a132c00d1b41))))))) (q (q (q (q (q (q (w 0x340e6426d801a 0x74600681d0839b 0x215a080c00d0201 0x3425f4285801a) (w 0x89600682248517 0x752146c00d10c1 0x340d541d5801a 0xa5600688668357)) (q (w 0x21ba066c00d0199 0x342c6429b801a 0xac60068870854f 0xf0a159c00d0e11) (w 0x341ec42b5801a 0xaf600682f8856f 0x1b7a15fc00d0c61 0x3437042c1801a))) (q (q (w 0xb2600686e6858b 0x5aa167c00d064d 0x3442c416b801a 0xb5600682fc85a7) (w 0xc4216dc00d0679 0x3413742df801a 0x636006818c84df 0x6a2084c00d0211)) (q (w 0x3400941a9801a 0x9de00682768027 0xc5a13ac00d04e9 0x3401342e5801a) (w 0x8560068214804f 0xcea076c00d01d9 0x340ba42e7801a 0x9fe006827e82eb)))) (q (q (q (w 0x412107c00d041d 0x341744105801a 0x546006815085d3 0x22144c00d0511) (w 0x3407e4009801a 0x13e006804e81fb 0xa42026c00d0099 0x3dc0be400d801a)) (q (w 0x1fc11f813301b2 0x3de536882080ff 0x239211fc27b11cd 0x243a13dc7d9057e) (w 0x1f7c19b829180ce 0x2f424d80b8857f 0x2f635d813a8173 0xbb648b864b1255))) (q (q (w 0x301a177c60b0015 0x13409e8ccd01b6 0x36e25c8109042e 0x4f607f811101b1) (w 0x85e0888215035d 0x36407f8149056d 0x73c1738151042e 0x54617283b08293)) (q (w 0xbc602d8d130f89 0x364179c2150381 0xbca15ec2b1057a 0x44615880d90222) (w 0x362158c2bb0fd5 0x7ec153805307de 0xbe0178d5f06ba 0xa6a15dc7891255))))) (q (q (q (q (w 0xba40c2816d03e2 0x9aa174c32b0862 0x44433880810c6e 0xbce0fc8185044a) (w 0xb8c13582a700ad 0x86a02bc1f905e6 0x9dc12481bb04e6 0xf2417742499db6)) (q (w 0x7ec26c86430976 0x19142f6824884d7 0x39ac1f6860b0926 0x2652124c26b011a) (w 0x1f8446d8691031a 0x86410d418d922e 0x9de32382c904d7 0xa9e47180e90fb1))) (q (q (w 0x2462177c19b1161 0x138c4a642f38d3a 0x330418486bf0456 0xf742d28b831c0e) (w 0x79c149422b8252 0x12e41188c0e83cf 0x6b609e81ac8463 0x1ee416b81e71581)) (q (w 0x44113807303be 0x152c47a888311aa 0x2dd4254802e8023 0x5e461f866b0352) (w 0x6a608482e50d2a 0x38340f482a5058d 0x31d431f80050102 0x11340d682ab1336)))) (q (q (q (w 0x239417184a903f2 0x15d4078822504be 0xb9c458869502f2 0x6b411b805683cf) (w 0x1ba02bc695044a 0x316c03f817d02d6 0x1be08481dd0306 0x3a0203fc26b035d)) (q (w 0x7a20bec20313fa 0x153c239802b0172 0x18d402983d10896 0x19ac26984d90bee) (w 0x1a40e485790ade 0x1eac41b865d04a6 0x1a5c60c851f04be 0x15e0bc805680d3))) (q (q (w 0x246405cc6511105 0x77607888d682f3 0xbca0b1c1630085 0xb943f542038c96) (w 0x68c34d425384ea 0x24643a680a684d7 0xa4e00a87dc814f 0x24aa152c2e504a6)) (q (w 0x192c155c13b00aa 0x1c2c01742c7814e 0x7b417584ad0b26 0x8440fc80950306) (w 0x1a1c15f880b0a72 0x20b40d4812d05a6 0xaec17782e501f2 0xb1c26d82b1007e)))))) (q (q (q (q (q (w 0x29a017c4c5014e 0x13c13641a98c96 0x12e4026875d0c92 0xa940d4813b0fd6) (w 0x3162026c5810af6 0x5b4051808d05c2 0x7c41a8817503f6 0xa6c0e080510c8e)) (q (w 0x25417282d30222 0x13641e48052809f 0x3e438581fb00a3 0x2c40f04053898a) (w 0xb840298421092a 0x56c027818503ee 0x2540c1815103da 0x136c15f814b11ca))) (q (q (w 0xfc41684c501f2 0x3c7417282d3009a 0xac401f82ef01f2 0xbc30f804d09b6) (w 0xb24140402f898a 0x36c3f5404d842a 0x13e15281a90276 0x28e0e8818f1c21)) (q (w 0x2540bf804d1c09 0x13626280f905ca 0x2cc11b80f307fd 0x1f40f8817502da) (w 0x44414d81c10272 0xb470240b185ca 0x95403c8131013e 0xb2c16e87c503b6)))) (q (q (q (w 0xb9405182d300de 0x1cca016c03f009a 0x24fc4ec8cff0bfe 0xebc037c3dd0e1e) (w 0xda40c283a1005a 0x13447285dd0162 0xfc07c80a30576 0xbc02784db0562)) (q (w 0xb60538581098a 0x2e2a017c65116d9 0x9b4238402d805a 0xab413f86790016) (w 0x2607e80090d0e 0x23400585570399 0x63c343822f04fa 0x10340038146809f))) (q (q (w 0x15ac1df8b750a62 0x1cbc3b182c501de 0x49c37f87011016 0x22c40ae882d1412) (w 0x24ac11488e5090e 0xa6406b400780aa 0x3344002802b04e6 0xb1407781d916ea)) (q (w 0x30942b5407985a6 0x10c36487671456 0x1cec2438e2707b6 0x2f0c0b140439066) (w 0x10c3b987030d92 0x10e1f388330e0e 0x15ac72f85070ea5 0x27643b183db1456))))) (q (q (q (q (w 0x202c021870f0e2e 0x121c00381b500f2 0x177414888e50b42 0xa411486491256) (w 0x16042bd84b900aa 0x249c01680a702b2 0xbc0d489031162 0x6dc0044043814e)) (q (w 0x34543878db08013 0x1561c781a5014a 0x15448781e700ad 0x13c12f882d1016) (w 0x136c2ba815d0d0e 0x31c00d800280af 0x1540528d150d7e 0x3c1202ac1290a72))) (q (q (w 0x389c1198bc7050e 0x18bc0b0801b05ee 0x1c0c364893f13b2 0x313c0f2878b0efe) (w 0x17bc16e848d18a6 0x43c04780ef0f8a 0x136c2ba89271016 0x15441681291c42)) (q (w 0x15c15d85a10612 0x22c402180e3014e 0x1e60d48159005a 0x302c38384830105) (w 0x37c160408d9066 0x1d8c0b0801b1cbe 0x23438987170d86 0x3884184807903fa)))) (q (q (q (w 0x4a4071892702b2 0x22c402b82bb0b42 0x29c021802d0352 0x98c17081e880f3) (w 0x72404082370496 0x341fe822503ea 0x27840208689035a 0x1e4040c90f0a3e)) (q (w 0x22c4016815d00ae 0x6a402184db0aea 0x1e60eb828c80af 0x8ac046838700dd) (w 0x8c3e280791016 0xaec1e084870a66 0x1541d2882d009e 0x16941ee8309121e))) (q (q (w 0x15d402b88e501e2 0x10c26d80e30252 0xb40d489271162 0x902011c0a702b2) (w 0x1c439a402d829a 0x10e02a8539045a 0x80a02bca9f01b1 0x1be59380230292)) (q (w 0x5ec0ba8283040d 0x8ec19a83310096 0xb9c0e7821700ae 0x15ec011802f00af) (w 0x8e03789190b02 0xbe005810d1135 0x2c9c037c03f019d 0x248430480fc80e3)))))))) (q (q (q (q (q (q (q (w 0x1c2a03cc9030046 0x240c25c824f197a 0x248448c80b90fd6 0xb2046c0710046) (w 0x1c403c402d853a 0x6fc2ad861c80f3 0x11240d88005000e 0x3bc0d1882f16ea)) (q (w 0x2484146852b058a 0x43c25c808d0046 0x239473981ab0522 0x1c403c8903005a) (w 0x14ec5d58766800b 0x140bc40078156 0x2e2002c02300e2 0x240c01189190366))) (q (q (w 0x1a016c07100f2 0x4da003c37b033a 0x1d9c07380df0d92 0x1bbc0038a2b037a) (w 0x322c1b9836d05a2 0xe3c0908487125a 0xaa406f8d3e800f 0x2f640b0801b085a)) (q (w 0x1c3c38989450d86 0x3942003c121000e 0x15fc3e281cb0586 0x12c43b485010232) (w 0xa6400c802b0016 0x112422a8279050e 0x20bc1df8cd116ea 0x19c426b8c0b0bde)))) (q (q (q (w 0x2464281850d0a0e 0x336409e80c5030a 0x1c416855d0972 0x239473980290522) (w 0x24ac002880b005a 0x249c458808d00f2 0x240c011892102b2 0x184383401980e2)) (q (w 0x46a00dc1bd02ca 0x1d9c364801b024a 0x56441980191456 0x1440588b1124e) (w 0xa41488487011a 0x24ac01688e51206 0x1d4a00cc07100f2 0x15ac28185070a8e))) (q (q (w 0x281c3b18ddb1456 0x4f400c87130e2e 0x1c416855d19b2 0x12e40148291090e) (w 0x2484458892702b2 0x14405892b0046 0xb447280791ce6 0x2e40388903011a)) (q (w 0x1603880231232 0x1fac129809505d1 0x140c5f2892c800f 0x660528c970e1e) (w 0x9741308c411761 0x1a1c17480b500fa 0x248400386090656 0x94c00284db0046))))) (q (q (q (q (w 0x14a003c0710fd6 0x60c16981ed110a 0x2484026833f012a 0x42412985630046) (w 0xb4a00dc0710fd6 0x3522015c07104a6 0x11ec1e2875f140e 0x4bc4198c0b0d4a)) (q (w 0xb6283850d0256 0x107c26e85d10d4d 0x281c3b1847b0ad6 0x141c01687130e2e) (w 0x4ac09784870a1a 0x2d3403282f0805b 0x281c41986a5078a 0x15b43b3875f0e32))) (q (q (w 0x45c097812b005a 0x2464072882d090e 0xe4191404d924e 0x14c46978185057a) (w 0x1b6c4a287630ad6 0x302c39b870f0e2e 0x6142e282bc8073 0x38446298d2f0f8a)) (q (w 0x246421a850d0be2 0x42412980231242 0x7f401c40618fd6 0x8c490804d074a) (w 0x3944168061090e 0x4240ac89271162 0xac40582530fd6 0x1400d88e51ce6)))) (q (q (q (w 0x2e403880071256 0x1e03880231232 0x14e402a803b043d 0x13c416401b871e) (w 0xcac304801b0057 0x22c4011892102b2 0x1314002800700e2 0x1afc01d80168037)) (q (w 0x5e29c8055014a 0x34bc0b685fb012d 0x6c40e2818b0386 0x9ac077852b105e) (w 0x20b400d810f0346 0x1400384c5002e 0x1c449081591162 0x343412840398046))) (q (q (w 0x1b24242403b8252 0x4a43b387190e06 0x1563018e32809b 0x1064605837314f2) (w 0x15ac522847f0dea 0xec1c68389009a 0xee286812903fa 0x14dc60580550105)) (q (w 0x7f4286803b0aca 0xe34686403b8252 0x1562b4875b009a 0x15b455182d10099) (w 0x120c5c78c0a80c3 0x14dc09481fd00c2 0x39c1bb406580aa 0x1c3c3018a79127e)))))) (q (q (q (q (q (w 0x1cdc60584191df6 0xe240268e5f0ada 0x15429b8065071a 0xe440581fd0076) (w 0x24ac0948023124e 0x22c400280070036 0x13203cc07102b2 0xec5158061071a)) (q (w 0x1e424380391016 0x249c0ac801b1256 0x1400380711162 0x1c401189190172) (w 0x2543c8802e800f 0x6e16a8109067e 0x6c017c0f111c9 0x8c49088b10fd6))) (q (q (w 0x1c487800509b6 0x13ac144401b80e2 0x1c48780231242 0x1c040403980e2) (w 0x1c401c801b02ba 0x243c00284db005e 0x2e403888b1000e 0x1603889190046)) (q (w 0x1e2bd8057164d 0x6bc141804b0279 0x2c9c28a8175034e 0x1c11e83350662) (w 0x1e00282e7039e 0x4d404482830209 0x52405c401b85ce 0x12c141402f9232)))) (q (q (q (w 0x73c0b481a701b2 0xbc0aa80b905ce 0x5ec1cf81750036 0x248411e83350662) (w 0x73c17380071232 0x3202002c023000a 0x29a002c00504ea 0xaec4804007831a)) (q (w 0x14ac0f98687049e 0x6e00282d304be 0x8e26d80150555 0x6e4496819d1409) (w 0x251436787630e1e 0x29fc09685390e02 0x202c027882d071e 0x89c222803f0576))) (q (q (w 0xbe0028023057e 0xe608485cb0491 0x24043ee88fb11ae 0xe4490404b800a) (w 0xfc15d82b1020e 0x6c011802f0096 0x1fa2003c005000e 0x1a141538cb3006e)) (q (w 0x8c00382ee8037 0x82464340078036 0x6e5b688d511e6 0x1faa011c05d0d49) (w 0xe3c248402f8526 0x1c00d4039800a 0x1644121839a800f 0x12ec2d78077083a))))) (q (q (q (q (w 0x240446b83310502 0x4fc0a1816b02f6 0xadc03f8219006a 0x73c08482db059e) (w 0xfc017c02f000a 0x24aa01ac0070036 0x8640bd803501c2 0x1c0e7810905b6)) (q (w 0x6c01783410036 0x1e00381d5000e 0xbe01f80150179 0xbc13781a11255) (w 0x9da003c0070212 0x43c0b786b703e6 0x32cc0c3402f800a 0x1c3ec87e10fd2))) (q (q (w 0xb5c35a40078036 0xfc11c401b800a 0xd64aa8005000e 0xaa025c2390009) (w 0x12c6598159002e 0xae65988b1000e 0x4c024809b01b1 0x33f441581d70abe)) (q (w 0x27cc04c800b002e 0xb32005c10f0756 0x4e002822702e6 0xcc21a838701d5) (w 0x20ac00987070e6e 0x2c404801703fa 0xf8c00d83d70f86 0x169c1138b930612)))) (q (q (q (w 0x22bc0008129123e 0xac4958923122e 0xd40ac80070096 0x32cc486400b800a) (w 0x2e01a800b121e 0x24aa009ccb30509 0x2c01a801303aa 0x13c021881a8017)) (q (w 0x227c00282391166 0x239404288d9000e 0x75400588e3006a 0x2e005803511ca) (w 0xfc009c0cb0689 0x178a015ccb30037 0x1544019c6f117b6 0xca01ac68f1966))) (q (q (w 0x32cc34787911c6a 0x1afc58e897e8067 0x37409e8e5d00f6 0x20b40f4838f0066) (w 0x4c01588b1006a 0x1a3c65983fd005e 0x14005800702ba 0x1f0c036815e8027)) (q (w 0x3972015c005161a 0xac150882b098e 0x37448f859f044e 0x24ac0208001198e) (w 0x4c45780bf17ae 0x14005800702ba 0xbb4005828b0027 0x4e0058013056a))))))) (q (q (q (q (q (q (w 0x2392015c0150125 0x1c0ae802b00d2 0x1e009800b11c6 0x2db446a8cb311e5) (w 0x641554007800e 0x3a415f88b1105a 0x54c004813a8017 0x42bd87e3044e)) (q (w 0x1f7c3e987c90fd6 0x13c002800b0fc2 0x642005c00700de 0x4e16d820f0d0e) (w 0x1a2c14a4019816e 0x2c00c80130fd6 0x1b240c48ba68017 0x13c00284510f32))) (q (q (w 0x5c4164013802a 0x1411c81591162 0x5c53788248033 0x22a2015c0050472) (w 0x64000802b07be 0x1c03982391502 0x31aa00cc00502b2 0x229448780f70002)) (q (w 0x1400380730032 0x13c00580070026 0x1bc0ea82848017 0x3a43ed400b8016) (w 0x29bc11c401396da 0x220c0098019800a 0x2db44748025164e 0xdba005c0070016)))) (q (q (q (w 0x24ac009c20d0002 0x143f480ad0057 0x1c2038789005f 0x101c3f4802b0016) (w 0xae002800b000e 0xce48f80010575 0x1c01582390032 0xae002800b121a)) (q (w 0x14e40bd83330065 0x42416d82650432 0x245c20387e9005e 0x2f5a017c8af039e) (w 0xf944bd40338016 0x416f891f032a 0x73c11c80331256 0xac0178073115e))) (q (q (w 0x1c005890d11e6 0x27409d400b800a 0x9bc3ed402b819e 0xfc015402f96da) (w 0xd608481a08067 0x77c3d18a0f0671 0x1c0c53f87c90142 0x89c4a183dd0ee6)) (q (w 0x1f4c3f580010fc6 0xac01980350fc2 0x1c203868f005e 0xba015c0050016) (w 0xae005802b0516 0x53c11881c701a5 0xce34781450a92 0xcc07880691161))))) (q (q (q (q (w 0xce0ae840700de 0x19ec5ec85ff0331 0x19fc1c38011103a 0x8fc2d282270a92) (w 0x2c9c44188eb1142 0xac00384070066 0x46002800b0d1e 0x2db2015c00b0516)) (q (w 0x2c008802b056a 0x434681028023 0x2b2019c0050057 0x23cc019892b007e) (w 0x2c0038011080e 0x2e1ab8132800f 0x2392008c61f0365 0x4e00287d90026))) (q (q (w 0x8a008c61f0022 0x34a41968259003a 0x1c6438186e91066 0x76002822705b2) (w 0x424048800b13e9 0x267407981848017 0x123400e87670f16 0x8d4405800b0f8a)) (q (w 0x24841338039105a 0x249c5bb82d90c3e 0x322a005c00500a6 0x394200ec12d087e) (w 0x6142468387170e 0x157c07987c50d06 0x185400e882d0afa 0x2ddc16c80530016)))) (q (q (q (w 0x2e09d8401000a 0x2c00ec685006d 0x95c0fb82968017 0x1a14698867d0abe) (w 0x1dcc0858b628047 0x17fc3b684b70bde 0x89c01c87c90046 0x1fac2dc80010fc6)) (q (w 0xb6430f800b0fc2 0x3202005c0050276 0x56400588b10416 0x187c03780130022) (w 0x5408f400b800e 0x1e541be8d9d02ba 0x66c00285c30cb2 0x385c6054011802a))) (q (q (w 0x17cc2ff8e5f0c4e 0xe341c48683009a 0x246416c8065070e 0x14dc298812903fa) (w 0x1411c892700aa 0x7cc169880b0076 0x8e40ae8159124e 0xabc4644035800a)) (q (w 0x16c3428e650062 0x304461b83d7070e 0xb6430f82271c0e 0xde00282390252) (w 0xec02a8e9500c9 0xdc1a680cd100a 0x56430f80350002 0x1c00880050472)))))) (q (q (q (q (q (w 0xec02a40358016 0x3342b387fb0a62 0x236c11c81290c3e 0x1400088dd11be) (w 0x56401a88e5006f 0xd600580070022 0x2ddc2dc85ad0181 0xd5c0c9403b800a)) (q (w 0x22c08482db049a 0xacc54f82930087 0x540e7803f0126 0x1c30f82670af6) (w 0x1262c080050cae 0xb6c107839d0309 0x10cc01f82930097 0x2c0248015039e))) (q (q (w 0x99c54f80428093 0x7540d982b30fd6 0x187c002857b039e 0x402587ea8087) (w 0x73c02480130086 0x2e003861f0016 0x2c5b682091901 0x3a9466886228017)) (q (w 0x147c65d81ad040a 0x42414940138d12 0x187c344803f119e 0xac2021c00b000e) (w 0x233c08481c91832 0x32c09d868913c2 0x187c005804304f6 0x2e005802f000e)))) (q (q (q (w 0xfc002823900cd 0x6cc47b402f8016 0x10e002823911b2 0x120c364893f0a79) (w 0x281403587670eb6 0x12600282d90076 0x140c46080d104d1 0x7ac0bb87b10092)) (q (w 0x187c0da85390246 0x1a1445584db02ba 0x12600280011152 0x6141d68dbf16c5) (w 0xec73280f3070e 0x8c2ff868505b2 0x2322011c0050c3e 0x8c0188caf0392))) (q (q (w 0x3346408049102a 0xec01a82ef0d0a 0x187c005804309b6 0x32a420b4035800e) (w 0x2084075805b0792 0xe41c38c3707ae 0x241c60882271726 0x229400086850252)) (q (w 0xb6401d8035121e 0x187c0058043005e 0x36201ac005000e 0x10741e683c91c72) (w 0x12ec04380990836 0x15ec13382b3153e 0x86a01cc00503aa 0x45420280ef053e))))) (q (q (q (q (w 0x34f406a4049800a 0x1d8c2e081b90156 0x1c5c06f86cd0d86 0xeb453d870f0e26) (w 0x14091853905b2 0xc402884d28097 0x30dc0238938809b 0x11e002812302fa)) (q (w 0x33f434184730175 0x10841f68615092a 0x3bec23f8c60809f 0x37453c8ecf126a) (w 0x16c02f804f009a 0x12c1c38391008e 0x1f1401c858103d6 0x6d429c812302ee))) (q (q (w 0x57416c803b0c3e 0x234448c8927121e 0x140ea80491016 0x846ff8e54808f) (w 0x45c0e940218076 0x9c41aa818101f6 0x12340be82230042 0xe43e281ef00da)) (q (w 0x57401d861f0b02 0x2464493890f0632 0x20b41cf80491016 0x132010c00503aa) (w 0x2484123813d0186 0x11c416839f0042 0x860ea81cf0c3e 0x6ea01cc5f30225)))) (q (q (q (w 0x1b1c0ff871708ae 0xb6401d816504b6 0x8401a4047800a 0x1c30f8043005e) (w 0x75444f40218016 0x22cc46c88e5006e 0xbc00580070042 0xfd404380588043)) (q (w 0x7a40ab82450152 0xff4125822504ce 0x340d6801301fe 0x32c02086890a3e) (w 0x57430f801b000a 0x8040e489e08027 0x4e30f80131832 0x2394014803f03b9))) (q (q (w 0x187c0098033113e 0x6e00d80208027 0x1a244f081c90321 0x57430f801b0082) (w 0x1c00580210026 0x239401480928037 0x1c00982b50036 0xf2009c0210016)) (q (w 0x8c14b8d6d06d2 0x4a4113881d0ace 0x187c0ea88a1002e 0x23ac593888316da) (w 0x23a411c8007116e 0x5e002800b0026 0x78c2bd83cb0605 0xae410e8c19056a))))))))) (q (q (q (q (q (w 0x2db446a8001002e 0x187c005815d0026 0x32407a400b800e 0x2242009c005002a) (w 0x32b41c78921022e 0x256c018882d197a 0x1fac48184b9049e 0x4e002861f0026)) (q (w 0x4e00980631161 0x11200bc52b0201 0x250c3938771005a 0x6e00284870076) (w 0x36d450386130d49 0x4bc2b68aa30ebe 0xb6401d802d0256 0xa8a010c005090e))) (q (q (w 0xec285831d0442 0xe2011c00505b2 0xe940fe8023071a 0xec1b683730042) (w 0x1400d848705b2 0x1d8c0c2899c8043 0x1c5438b8d2f06fa 0x841c18b6b0a62)) (q (w 0xb6401d801b1242 0x3944168927090e 0x5c00dc80b000a 0xbbc17980e5105a) (w 0x4c26d803f0562 0x2c2038007057e 0x1c30f828f02b2 0x4e002800b080e)))) (q (q (q (w 0x22c411c82d30035 0x7cc008890f1232 0xa3c002815d02b2 0x101c003861f0026) (w 0x83a008c0050016 0x141498d2b06d2 0xb6c10c80ec8027 0x4c3f589030212)) (q (w 0xe2c4904013839e 0x20b40c28117073a 0xb6c109820f056e 0x4c01f82b10212) (w 0x2c00381d5057e 0xa42009c011039e 0xa00bc0050472 0x4740cb819f11a2))) (q (q (w 0x5940b38a2b0c96 0x1b143b08b6b1d3e 0x1c16c81710e2a 0xe002800b00e6) (w 0xbcc0018541121d 0x273a001c01709b6 0xc00082df06de 0x1c30f80110026)) (q (w 0xe002800b080e 0x220c00c8209139d 0x41b788e9164e 0x2c203800316da) (w 0x9400280070c3e 0xbba001c00316da 0x3c40cd401181e2 0xa44814013802a))))) (q (q (q (w 0x42009c013002f 0xc005801309b6 0xac43ee401196da 0xa44f0819105b6) (w 0x445b680030d12 0x9c0a087fe8027 0x278469c800d06d2 0xc64057801500ea)) (q (w 0xc0058017000a 0x36009801116da 0x64409181c9008d 0x34e434489e1004e) (w 0x340028073039e 0x1c5b680110026 0xaa006c0030016 0x101c00380050c3e))) (q (w 0xe00680030016 0x74003cb8b098a 0x136c11c8a168017 0xc7128003000a) (w 0x15ec00440058016 0x400780070002 0x1460c82df0d1a 0xc003801f000e)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h16 h28 h32 h44 h58 h64 h108 h114 h123 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3952,(R u1 Z3 1),(R u1 Z3 1)⟩,Z894,Z1813,Z2812⟩,⟨⟨Z177,Z4034,Z177,Z177⟩,(R u85 Z1069 85),Z2022,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z497,Z4129,Z497,Z497⟩,(R (R Z1309 u25 25) u28 28),(R Z2325 u125 125),Z3578⟩,⟨(R Z616 u108 108),(R u126 Z1545 126),Z2594,Z3827⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3972,(R u1 Z43 1),(R u1 Z43 1)⟩,Z941,(R u101 Z1889 101),Z2869⟩,⟨⟨(R Z294 u69 69),Z4054,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1110 85),Z2050,Z3322⟩,⟨⟨Z518,Z4151,Z518,Z518⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2368,Z3642⟩,⟨(R Z694 u16 16),(R u127 Z1599 127),Z2648,Z3881⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3993,(R u1 Z101 1),(R u1 Z101 1)⟩,Z979,(R u101 Z1933 101),Z2911⟩,⟨⟨Z404,Z4086,Z404,Z404⟩,(R u85 Z1168 85),(R u121 Z2106 121),Z3433⟩,⟨Z547,Z1428,Z2409,Z3672⟩,⟨Z752,Z1724,Z2664,Z3912⟩⟩,⟨⟨⟨Z150,Z4010,Z150,Z150⟩,Z1027,(R u37 Z1970 37),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z462,Z4109,Z462,Z462⟩,Z1214,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3509⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u85 Z1484 85),Z2430,Z3761⟩,⟨Z814,Z1775,(R Z2696 u114 114),(R Z3932 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3957,(R u65 Z22 65),(R u65 Z22 65)⟩,Z899,Z1822,(R u127 Z2837 127)⟩,⟨⟨Z181,Z4039,Z181,Z181⟩,(R u21 Z1077 21),Z2029,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z501,Z4135,Z501,Z501⟩,Z1325,Z2340,Z3608⟩,⟨Z645,(R u32 Z1554 32),(R (R Z2618 u49 49) u59 59),Z3831⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3976,(R u65 Z64 65),(R u65 Z64 65)⟩,Z946,(R u101 Z1894 101),(R Z2884 u64 64)⟩,⟨⟨Z332,Z4058,Z332,Z332⟩,(R u21 Z1130 21),Z2054,Z3328⟩,⟨⟨Z522,Z4157,Z522,Z522⟩,Z1370,Z2373,Z3652⟩,⟨Z718,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2652,Z3898⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3997,(R u65 Z115 65),(R u65 Z115 65)⟩,Z983,(R u101 Z1937 101),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4090,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1180,(R (R Z2139 u41 41) u44 44),Z3439⟩,⟨Z554,Z1435,(R u127 Z2414 127),Z3716⟩,⟨Z757,Z1749,Z2678,Z3919⟩⟩,⟨⟨⟨Z156,Z4018,Z156,Z156⟩,Z1039,(R u101 Z1986 101),(R u126 Z3204 126)⟩,⟨⟨Z471,Z4115,Z471,Z471⟩,Z1221,Z2207,Z3515⟩,⟨Z594,Z1500,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3776⟩,⟨(R Z824 u96 96),Z1788,(R u101 (R u85 Z2736 85) 101),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3963,(R u65 Z27 65),(R u65 Z27 65)⟩,Z908,(R Z1843 u44 44),(R u127 Z2841 127)⟩,⟨⟨Z185,Z4043,Z185,Z185⟩,(R u21 Z1085 21),Z2042,(R u126 Z3301 126)⟩,⟨⟨Z505,(R Z4141 u114 114),Z505,Z505⟩,(R Z1337 u122 122),Z2356,Z3615⟩,⟨(R Z665 u69 69),(R u32 Z1561 32),Z2630,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3982,(R u65 Z69 65),(R u65 Z69 65)⟩,Z959,(R u101 Z1901 101),Z2896⟩,⟨⟨Z336,Z4062,Z336,Z336⟩,(R u21 Z1140 21),Z2058,Z3341⟩,⟨Z538,(R Z1389 u123 123),Z2382,Z3658⟩,⟨Z722,Z1659,Z2656,Z3902⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4001 u114 114),(R u65 Z125 65),(R u65 Z125 65)⟩,Z995,(R u101 Z1941 101),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u65 Z441 65),Z4097,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1191 32),(R (R Z2164 u108 108) u122 122),Z3467⟩,⟨Z558,(R Z1445 u96 96),(R u127 Z2418 127),Z3746⟩,⟨Z774,(R Z1761 u114 114),Z2682,Z3923⟩⟩,⟨⟨⟨Z160,Z4023,Z160,Z160⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z475,Z4119,Z475,Z475⟩,(R u121 Z1268 121),(R (R Z2220 u108 108) u123 123),Z3522⟩,⟨Z602,(R u32 Z1512 32),(R Z2483 u108 108),Z3791⟩,⟨Z830,Z1799,Z2765,Z3943⟩⟩⟩,⟨⟨⟨⟨Z35,Z3968,Z35,Z35⟩,(R Z931 u114 114),(R Z1868 u108 108),Z2851⟩,⟨⟨Z285,Z4047,Z285,Z285⟩,(R u85 Z1106 85),Z2046,Z3317⟩,⟨⟨Z513,(R Z4145 u114 114),Z513,Z513⟩,Z1341,Z2362,Z3619⟩,⟨Z677,(R u127 Z1595 127),(R Z2644 u123 123),Z3864⟩⟩,⟨⟨⟨Z88,Z3986,Z88,Z88⟩,Z969,(R u37 Z1907 37),Z2906⟩,⟨⟨Z400,Z4082,Z400,Z400⟩,(R u85 Z1156 85),(R u121 Z2093 121),Z3388⟩,⟨Z543,(R Z1393 u123 123),Z2389,Z3665⟩,⟨(R Z747 u16 16),(R u101 (R u65 Z1698 65) 101),Z2660,Z3907⟩⟩,⟨⟨⟨Z139,Z4006,Z139,Z139⟩,(R Z1014 u28 28),(R u37 Z1960 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4105,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1200 32),(R (R Z2169 u108 108) u122 122),Z3501⟩,⟨Z563,(R u21 Z1461 21),(R u127 Z2425 127),Z3756⟩,⟨Z807,Z1770,Z2692,Z3928⟩⟩,⟨⟨⟨Z172,Z4027,Z172,Z172⟩,(R u85 Z1064 85),Z2011,(R u127 Z3257 127)⟩,⟨⟨Z489,(R Z4125 u114 114),Z489,Z489⟩,(R u121 Z1280 121),(R u37 Z2278 37),Z3564⟩,⟨Z612,(R u126 Z1533 126),(R Z2487 u108 108),Z3822⟩,⟨(R u85 (R u65 Z868 65) 85),Z1809,(R u126 Z2794 126),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3953 u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z896,Z1814,Z2813⟩,⟨⟨Z178,Z4036,Z178,Z178⟩,(R u85 Z1073 85),Z2025,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z498,Z4130,Z498,Z498⟩,Z1315,Z2329,Z3579⟩,⟨(R Z617 u108 108),(R u126 Z1546 126),Z2613,Z3828⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3973 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,Z943,(R u101 Z1890 101),Z2878⟩,⟨⟨(R Z298 u69 69),Z4055,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1111 85),Z2051,Z3323⟩,⟨⟨Z519,Z4154,Z519,Z519⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u126 Z2369 126),Z3645⟩,⟨Z698,(R Z1600 u96 96),Z2649,Z3895⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3994,(R u1 Z102 1),(R u1 Z102 1)⟩,Z980,(R u101 Z1934 101),(R u121 Z2942 121)⟩,⟨⟨Z405,(R Z4087 u114 114),Z405,Z405⟩,(R u85 Z1169 85),Z2112,Z3434⟩,⟨Z548,Z1429,(R u127 Z2411 127),Z3689⟩,⟨Z753,Z1726,Z2665,Z3914⟩⟩,⟨⟨⟨Z151,Z4011,Z151,Z151⟩,Z1036,(R u37 Z1971 37),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z463,Z4110,Z463,Z463⟩,Z1215,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3510⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1487 85),Z2435,Z3762⟩,⟨Z816,Z1782,(R Z2697 u114 114),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3958,(R u65 Z23 65),(R u65 Z23 65)⟩,Z901,Z1825,Z2838⟩,⟨⟨Z182,Z4040,Z182,Z182⟩,(R u21 Z1078 21),Z2030,(R u127 Z3295 127)⟩,⟨⟨Z502,Z4136,Z502,Z502⟩,Z1326,Z2342,Z3610⟩,⟨Z647,(R u32 Z1556 32),(R Z2619 u59 59),Z3832⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3977,(R u65 Z65 65),(R u65 Z65 65)⟩,Z954,(R u101 Z1895 101),(R Z2885 u64 64)⟩,⟨⟨Z333,Z4059,Z333,Z333⟩,(R u21 Z1131 21),Z2055,Z3335⟩,⟨⟨Z528,Z4162,Z528,Z528⟩,Z1373,(R u126 Z2374 126),Z3653⟩,⟨Z719,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2653,Z3899⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R u65 Z116 65),(R u65 Z116 65)⟩,Z988,(R u101 Z1938 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u65 Z434 65),Z4092,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1182,Z2150,Z3458⟩,⟨Z555,Z1436,Z2415,Z3721⟩,⟨Z763,Z1751,Z2679,Z3920⟩⟩,⟨⟨⟨Z157,Z4020,Z157,Z157⟩,Z1040,(R u101 Z1987 101),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨Z472,(R Z4116 u114 114),Z472,Z472⟩,Z1227,Z2209,Z3517⟩,⟨Z596,(R u32 Z1501 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3784⟩,⟨(R Z826 u96 96),Z1796,(R u101 (R u85 Z2742 85) 101),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3964,(R u65 Z31 65),(R u65 Z31 65)⟩,Z920,(R Z1844 u44 44),Z2842⟩,⟨⟨Z186,Z4044,Z186,Z186⟩,(R u85 Z1103 85),Z2043,(R u126 Z3302 126)⟩,⟨⟨Z506,(R Z4142 u114 114),Z506,Z506⟩,(R Z1338 u122 122),(R u126 Z2358 126),Z3616⟩,⟨(R Z669 u69 69),(R Z1579 u63 63),Z2632,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3983,(R u65 Z70 65),(R u65 Z70 65)⟩,Z962,(R u101 (R Z1904 u69 69) 101),Z2897⟩,⟨⟨Z343,Z4079,Z343,Z343⟩,(R u21 Z1142 21),Z2060,Z3351⟩,⟨Z539,(R Z1390 u123 123),Z2383,Z3660⟩,⟨Z723,(R u37 (R u1 Z1666 1) 37),Z2657,Z3904⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4002 u114 114),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1005,Z1957,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u65 Z443 65),Z4098,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1193 32),(R (R Z2166 u108 108) u122 122),Z3488⟩,⟨Z559,(R Z1446 u96 96),(R u127 Z2420 127),Z3752⟩,⟨Z775,(R Z1762 u114 114),Z2683,Z3924⟩⟩,⟨⟨⟨Z161,Z4024,Z161,Z161⟩,(R u85 Z1060 85),(R u101 Z1999 101),(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨Z477,Z4120,Z477,Z477⟩,(R u121 Z1271 121),(R (R Z2221 u108 108) u123 123),Z3524⟩,⟨Z603,(R u32 Z1514 32),(R Z2484 u108 108),Z3792⟩,⟨(R u21 (R u1 Z836 1) 21),Z1800,Z2766,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3969,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z932 u114 114),(R Z1869 u108 108),(R u127 Z2852 127)⟩,⟨⟨Z287,Z4051,Z287,Z287⟩,(R u85 Z1107 85),Z2047,Z3318⟩,⟨⟨Z515,Z4148,Z515,Z515⟩,Z1358,(R u126 Z2365 126),Z3620⟩,⟨Z678,Z1596,(R Z2645 u123 123),Z3866⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3990,(R u1 Z89 1),(R u1 Z89 1)⟩,Z970,(R u37 Z1910 37),Z2907⟩,⟨⟨Z401,Z4083,Z401,Z401⟩,(R u85 Z1157 85),(R u121 Z2096 121),Z3417⟩,⟨Z544,Z1422,Z2391,Z3666⟩,⟨(R Z748 u16 16),(R u101 (R u65 Z1703 65) 101),Z2661,Z3909⟩⟩,⟨⟨⟨Z141,Z4007,Z141,Z141⟩,(R Z1015 u28 28),(R u37 Z1961 37),Z3096⟩,⟨⟨Z455,(R Z4106 u114 114),Z455,Z455⟩,Z1201,Z2170,Z3505⟩,⟨Z564,(R u85 Z1475 85),Z2426,Z3758⟩,⟨Z808,Z1771,Z2693,Z3929⟩⟩,⟨⟨⟨Z174,Z4028,Z174,Z174⟩,(R u85 Z1065 85),Z2016,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z491,Z4126,Z491,Z491⟩,Z1282,(R u101 Z2304 101),Z3570⟩,⟨(R Z613 u108 108),(R u126 Z1536 126),(R Z2537 u114 114),Z3823⟩,⟨(R u85 (R u65 Z873 65) 85),Z1810,(R u126 Z2799 126),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3954,(R u65 Z19 65),(R u65 Z19 65)⟩,Z897,Z1817,(R Z2830 u63 63)⟩,⟨⟨Z179,Z4037,Z179,Z179⟩,(R u85 (R Z1075 u69 69) 85),Z2026,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z499,(R Z4133 u114 114),Z499,Z499⟩,Z1316,Z2330,Z3598⟩,⟨Z621,(R Z1547 u96 96),(R (R Z2615 u49 49) u59 59),Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3974,(R u65 Z62 65),(R u65 Z62 65)⟩,Z944,(R u101 Z1891 101),(R Z2880 u64 64)⟩,⟨⟨(R Z323 u5 5),Z4056,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1112 85),Z2052,Z3325⟩,⟨⟨Z520,Z4155,Z520,Z520⟩,(R (R Z1366 u28 28) u59 59),(R u126 Z2371 126),Z3649⟩,⟨Z700,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2650,Z3896⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3995,(R u1 Z103 1),(R u1 Z103 1)⟩,Z981,(R u101 Z1935 101),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z408 1),(R Z4088 u114 114),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1170 85),Z2117,Z3436⟩,⟨Z550,Z1430,Z2412,Z3708⟩,⟨Z754,Z1728,Z2666,Z3915⟩⟩,⟨⟨⟨Z154,Z4012,Z154,Z154⟩,Z1037,(R u37 Z1972 37),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z466,Z4111,Z466,Z466⟩,Z1218,(R (R Z2195 u44 44) u59 59),Z3512⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u85 Z1490 85),Z2437,Z3763⟩,⟨Z818,Z1785,(R u37 (R u21 Z2710 21) 37),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3961,(R u65 Z25 65),(R u65 Z25 65)⟩,Z904,(R Z1839 u44 44),Z2839⟩,⟨⟨Z183,Z4041,Z183,Z183⟩,(R u21 Z1080 21),Z2031,(R u127 Z3296 127)⟩,⟨⟨Z503,Z4137,Z503,Z503⟩,Z1331,Z2344,Z3613⟩,⟨Z648,(R u32 Z1558 32),Z2623,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3978,(R u65 Z67 65),(R u65 Z67 65)⟩,Z956,(R u101 Z1896 101),Z2886⟩,⟨⟨Z334,Z4060,Z334,Z334⟩,(R u21 Z1132 21),Z2056,Z3337⟩,⟨Z531,Z1381,(R u126 Z2375 126),Z3654⟩,⟨Z720,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2654,Z3900⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3999,(R u65 Z117 65),(R u65 Z117 65)⟩,Z989,(R u101 Z1939 101),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u65 Z437 65),Z4095,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1187 32),Z2152,Z3460⟩,⟨Z556,Z1440,(R u127 Z2416 127),Z3722⟩,⟨Z767,Z1753,Z2680,Z3921⟩⟩,⟨⟨⟨Z158,Z4021,Z158,Z158⟩,Z1041,(R u101 Z1995 101),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨Z473,Z4117,Z473,Z473⟩,(R Z1232 u96 96),(R (R Z2217 u108 108) u123 123),Z3519⟩,⟨Z597,(R u32 Z1503 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3787⟩,⟨(R Z827 u96 96),Z1797,(R u101 (R u85 Z2745 85) 101),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3965,(R u65 Z32 65),(R u65 Z32 65)⟩,Z923,(R Z1865 u108 108),(R u127 Z2849 127)⟩,⟨⟨Z187,Z4045,Z187,Z187⟩,(R u85 Z1104 85),Z2044,(R u126 Z3304 126)⟩,⟨⟨Z507,(R Z4143 u114 114),Z507,Z507⟩,(R Z1339 u122 122),Z2359,Z3617⟩,⟨Z671,Z1591,(R Z2641 u123 123),Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3984,(R u65 Z71 65),(R u65 Z71 65)⟩,Z967,Z1905,Z2898⟩,⟨⟨Z344,Z4080,Z344,Z344⟩,(R u21 Z1144 21),Z2062,Z3352⟩,⟨Z541,(R Z1391 u123 123),Z2386,Z3661⟩,⟨Z724,(R u37 (R u1 Z1672 1) 37),Z2658,Z3905⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1011 u28 28),Z1958,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u65 Z446 65),Z4103,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1197 32),(R (R Z2167 u108 108) u122 122),Z3491⟩,⟨Z560,(R u21 Z1449 21),Z2421,Z3754⟩,⟨Z804,(R Z1763 u114 114),Z2690,Z3926⟩⟩,⟨⟨⟨Z162,Z4025,Z162,Z162⟩,(R u85 Z1061 85),(R u101 Z2000 101),(R u127 Z3245 127)⟩,⟨⟨Z484,Z4121,Z484,Z484⟩,(R u121 Z1274 121),(R Z2222 u123 123),Z3525⟩,⟨Z605,(R Z1525 u62 62),Z2485,Z3816⟩,⟨(R u21 (R u1 Z842 1) 21),Z1801,(R Z2778 u62 62),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3970,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z934 u114 114),(R Z1870 u108 108),Z2855⟩,⟨⟨Z288,Z4052,Z288,Z288⟩,(R u85 Z1108 85),Z2048,Z3319⟩,⟨⟨Z516,Z4149,Z516,Z516⟩,(R (R Z1362 u25 25) u28 28),Z2366,Z3632⟩,⟨Z681,(R u127 Z1597 127),(R Z2646 u123 123),Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3991,(R u1 Z91 1),(R u1 Z91 1)⟩,Z971,(R u37 Z1913 37),Z2909⟩,⟨⟨Z402,Z4084,Z402,Z402⟩,(R u85 Z1159 85),(R u121 Z2100 121),Z3427⟩,⟨Z545,Z1423,Z2395,Z3668⟩,⟨(R Z749 u16 16),(R u101 (R u65 Z1704 65) 101),Z2662,(R Z3910 u114 114)⟩⟩,⟨⟨⟨Z147,Z4008,Z147,Z147⟩,Z1018,(R u37 Z1962 37),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z459,Z4107,Z459,Z459⟩,(R u32 Z1202 32),Z2188,Z3506⟩,⟨Z565,(R u85 Z1478 85),(R u127 Z2427 127),Z3759⟩,⟨Z810,Z1773,(R Z2694 u114 114),Z3930⟩⟩,⟨⟨⟨Z175,Z4030,Z175,Z175⟩,(R u85 Z1066 85),Z2017,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z492,Z4127,Z492,Z492⟩,Z1288,(R u101 Z2313 101),Z3572⟩,⟨(R Z614 u108 108),Z1543,Z2560,Z3825⟩,⟨(R u85 (R u65 Z875 65) 85),Z1811,(R Z2802 u114 114),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R u65 Z21 65),(R u65 Z21 65)⟩,Z898,Z1818,(R Z2832 u63 63)⟩,⟨⟨Z180,Z4038,Z180,Z180⟩,Z1076,Z2028,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z500,Z4134,Z500,Z500⟩,Z1317,Z2333,Z3602⟩,⟨Z622,Z1553,(R (R Z2616 u49 49) u59 59),Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3975,(R u65 Z63 65),(R u65 Z63 65)⟩,Z945,(R u101 Z1892 101),(R Z2881 u64 64)⟩,⟨⟨Z331,(R Z4057 u114 114),Z331,Z331⟩,Z1129,Z2053,Z3327⟩,⟨⟨Z521,Z4156,Z521,Z521⟩,Z1368,(R u126 Z2372 126),Z3651⟩,⟨Z709,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2651,Z3897⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3996,(R u1 Z104 1),(R u1 Z104 1)⟩,Z982,(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z411 1),Z4089,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1171 85),Z2135,Z3437⟩,⟨Z551,Z1434,Z2413,Z3715⟩,⟨Z756,Z1737,Z2667,Z3918⟩⟩,⟨⟨⟨Z155,Z4017,Z155,Z155⟩,Z1038,(R u101 Z1985 101),(R u126 Z3200 126)⟩,⟨⟨Z470,Z4114,Z470,Z470⟩,Z1220,(R (R Z2196 u41 41) u59 59),Z3514⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z1496 u125 125),(R (R Z2457 u16 16) u44 44),Z3764⟩,⟨Z821,Z1787,(R u37 (R u21 Z2716 21) 37),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3962,(R u65 Z26 65),(R u65 Z26 65)⟩,Z906,(R Z1842 u44 44),(R u127 Z2840 127)⟩,⟨⟨Z184,(R Z4042 u114 114),Z184,Z184⟩,(R u21 Z1081 21),Z2034,(R u127 Z3298 127)⟩,⟨⟨Z504,Z4138,Z504,Z504⟩,(R Z1336 u122 122),(R Z2354 u62 62),Z3614⟩,⟨Z656,(R u32 Z1559 32),Z2626,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3981,(R u65 Z68 65),(R u65 Z68 65)⟩,Z957,(R u101 Z1898 101),Z2888⟩,⟨⟨Z335,Z4061,Z335,Z335⟩,(R u21 Z1133 21),Z2057,Z3339⟩,⟨Z532,Z1384,Z2377,Z3656⟩,⟨Z721,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2655,Z3901⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4000,(R u65 Z118 65),(R u65 Z118 65)⟩,Z992,(R u101 Z1940 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u65 Z440 65),Z4096,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1189,Z2161,Z3465⟩,⟨Z557,(R Z1441 u96 96),Z2417,Z3724⟩,⟨Z772,Z1756,Z2681,Z3922⟩⟩,⟨⟨⟨Z159,Z4022,Z159,Z159⟩,(R u21 Z1044 21),(R u101 Z1996 101),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨Z474,Z4118,Z474,Z474⟩,(R u121 Z1265 121),(R (R Z2219 u108 108) u123 123),Z3521⟩,⟨Z599,(R u32 Z1511 32),(R Z2482 u108 108),Z3789⟩,⟨(R Z829 u96 96),Z1798,Z2753,Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3967,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z926,(R Z1866 u108 108),(R u127 Z2850 127)⟩,⟨⟨Z284,Z4046,Z284,Z284⟩,(R u85 Z1105 85),Z2045,Z3307⟩,⟨⟨Z512,(R Z4144 u114 114),Z512,Z512⟩,(R Z1340 u122 122),(R u126 Z2361 126),Z3618⟩,⟨Z676,(R u127 Z1592 127),(R Z2642 u123 123),Z3863⟩⟩,⟨⟨⟨Z87,Z3985,Z87,Z87⟩,Z968,(R u37 Z1906 37),Z2900⟩,⟨⟨Z372,Z4081,Z372,Z372⟩,(R u21 Z1145 21),Z2063,Z3359⟩,⟨Z542,(R Z1392 u123 123),Z2387,Z3663⟩,⟨Z743,(R u101 (R u65 Z1692 65) 101),Z2659,Z3906⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1013 u28 28),(R u37 Z1959 37),Z3052⟩,⟨⟨(R u65 Z449 65),Z4104,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1199 32),(R Z2168 u122 122),Z3500⟩,⟨Z561,(R u21 Z1455 21),(R u127 Z2424 127),Z3755⟩,⟨Z805,Z1765,Z2691,Z3927⟩⟩,⟨⟨⟨Z164,(R Z4026 u114 114),Z164,Z164⟩,(R u85 Z1062 85),Z2009,(R u127 Z3246 127)⟩,⟨⟨Z488,Z4124,Z488,Z488⟩,(R u121 Z1277 121),Z2276,Z3546⟩,⟨Z608,Z1532,(R Z2486 u108 108),Z3820⟩,⟨(R u85 (R u65 Z862 65) 85),Z1808,(R u126 Z2793 126),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3971,(R u1 Z39 1),(R u1 Z39 1)⟩,Z936,(R u37 (R Z1888 u5 5) 37),Z2859⟩,⟨⟨Z291,Z4053,Z291,Z291⟩,(R u85 Z1109 85),Z2049,Z3321⟩,⟨⟨Z517,Z4150,Z517,Z517⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u126 Z2367 126),Z3641⟩,⟨Z690,(R u127 Z1598 127),Z2647,Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3992,(R u1 Z92 1),(R u1 Z92 1)⟩,Z972,Z1931,Z2910⟩,⟨⟨Z403,Z4085,Z403,Z403⟩,(R u85 Z1166 85),(R u121 Z2102 121),Z3432⟩,⟨Z546,Z1424,(R Z2408 u63 63),Z3670⟩,⟨Z751,Z1712,Z2663,Z3911⟩⟩,⟨⟨⟨Z149,Z4009,Z149,Z149⟩,Z1020,(R u37 Z1969 37),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z460,Z4108,Z460,Z460⟩,Z1205,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3508⟩,⟨(R (R Z586 u16 16) u28 28),(R u85 Z1481 85),(R u127 Z2428 127),Z3760⟩,⟨Z812,Z1774,(R Z2695 u114 114),Z3931⟩⟩,⟨⟨⟨Z176,Z4031,Z176,Z176⟩,(R u85 Z1068 85),Z2019,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨Z495,Z4128,Z495,Z495⟩,Z1305,(R u101 Z2320 101),Z3577⟩,⟨(R Z615 u108 108),(R u126 Z1544 126),(R Z2564 u49 49),Z3826⟩,⟨Z883,Z1812,Z2806,Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
