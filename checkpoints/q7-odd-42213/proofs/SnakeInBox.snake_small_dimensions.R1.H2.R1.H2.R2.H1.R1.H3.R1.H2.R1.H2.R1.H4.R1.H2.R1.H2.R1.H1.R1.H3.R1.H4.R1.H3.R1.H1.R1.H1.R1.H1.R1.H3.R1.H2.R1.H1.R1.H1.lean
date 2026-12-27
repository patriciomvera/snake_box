import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2608213 : Store4 := (node (node (node (node (node (lf 57349) (lf 128104447402121) (lf 14698586323) (lf 3277077)) (node (lf 113810124955783) (lf 846777897163571348) (lf 139103053717661) (lf 3424597)) (node (lf 87421443301523) (lf 1564735) (lf 129757942939812) (lf 92369446043676)) (node (lf 10551960982613777399822) (lf 12101424440460528091144) (lf 17181909224) (lf 139652339056726))) (node (node (lf 13221798021) (lf 11879686285) (lf 1761367) (lf 3227943)) (node (lf 14161207443) (lf 828762948696850582) (lf 69825364418639) (lf 3359079)) (node (lf 6715326495144419672198) (lf 140200551866551) (lf 1071984270166769830) (lf 123155906297886)) (node (lf 88521223381137) (lf 5436448837) (lf 141304224653533) (lf 88521223381137))) (node (node (lf 13745036271621) (lf 16040468655) (lf 6241869851) (lf 3424565)) (node (lf 99516071190675) (lf 1116994424494424216) (lf 122609976598687) (lf 3219847)) (node (lf 828746454143238280) (lf 13758963909) (lf 1941613) (lf 109963242962996)) (node (lf 12148056197) (lf 5436465223) (lf 141304358887647) (lf 12148056197))) (node (node (lf 92919001325701) (lf 12550840499) (lf 53332555702301) (lf 3227975)) (node (lf 7822122132367603810436) (lf 4094074925) (lf 1153045214564942032) (lf 1179664)) (node (lf 33537050976269) (lf 127007486189767) (lf 139654017433774) (lf 123158724870216)) (node (lf 100617059360903) (lf 53331750395977) (lf 3162371) (lf 100617059360903)))) (node (node (node (lf 1204359) (lf 8560118005452542083208) (lf 14698569875) (lf 3424537)) (node (lf 7674566190327676371080) (lf 1499191) (lf 1826911) (lf 3490135)) (node (lf 100615985504407) (lf 4228309039) (lf 61029808136231) (lf 117658213859356)) (node (lf 7010483411371519295630) (lf 1044949476249747652) (lf 17114833147) (lf 139653010145376))) (node (node (lf 4765048839) (lf 15906218149) (lf 188022327394326) (lf 3457321)) (node (lf 1220629) (lf 101717107974297) (lf 140202833862875) (lf 3211631)) (node (lf 153933305790484) (lf 140200551833759) (lf 66527500754985) (lf 138549069316126)) (node (lf 1008894837821505680) (lf 100344827939109294114897932) (lf 1153060609606910172) (lf 1008894837821505680))) (node (node (lf 22541666230281) (lf 12819226767) (lf 16846151899) (lf 3506487)) (node (lf 117110136283283) (lf 12819341499) (lf 8265145767599913156766) (lf 3383707)) (node (lf 10404369013426501148690) (lf 14295867589) (lf 15906480301) (lf 138550545711156)) (node (lf 56628540153895) (lf 7449862223) (lf 1153061709118554334) (lf 56628540153895))) (node (node (lf 110511187435657) (lf 12550824083) (lf 139103322218715) (lf 3457353)) (node (lf 47830433718291) (lf 8389107757) (lf 1153045214564843680) (lf 92369177608216)) (node (lf 103914654638235) (lf 127007083520135) (lf 1859795) (lf 138551887888456)) (node (lf 819750800968704134) (lf 12396644407632502292496) (lf 3252619) (lf 819750800968704134)))) (node (node (node (lf 2483200005) (lf 1433773) (lf 121510330785989) (lf 3244315)) (node (lf 1543675923) (lf 170427993604118) (lf 53332690001999) (lf 3211615)) (node (lf 118209782161559) (lf 8523341871) (lf 13208364209916567142438) (lf 138548935098396)) (node (lf 8191210140627843072142) (lf 1044949476249747592) (lf 17114816699) (lf 139653412798566))) (node (node (lf 13355835527) (lf 1433647) (lf 118211661586583) (lf 3195179)) (node (lf 15944596496389) (lf 136901614297241) (lf 123710025162911) (lf 3482023)) (node (lf 101715094462613) (lf 1144019321196232862) (lf 15638257865) (lf 109962437656616)) (node (lf 1315079681447600132) (lf 14027432077) (lf 1153060608667254972) (lf 1315079681447600132))) (node (node (lf 79791760605864921497911300) (lf 3288719401) (lf 9224371956933029675162) (lf 3375425)) (node (lf 99516071190661) (lf 16845889723) (lf 1843297) (lf 83572547584016)) (node (lf 102815008776339) (lf 1630279) (lf 69826438291535) (lf 123157516910646)) (node (lf 10847144907794660253702) (lf 14966972615) (lf 1148555359906676926) (lf 10847144907794660253702))) (node (node (lf 95118293082253) (lf 1387141674136010772) (lf 139103053766813) (lf 3244363)) (node (lf 30238247673863) (lf 139100906021045) (lf 15906709701) (lf 117657945423896)) (node (lf 121508719763613) (lf 127008023044231) (lf 1024121) (lf 1736788)) (node (lf 57727649128487) (lf 123709085556937) (lf 3350935) (lf 57727649128487)))) (node (node (node (lf 10000375941) (lf 3288703013) (lf 120960574963860) (lf 3440925)) (node (lf 12013707411) (lf 105015777091751) (lf 53332689936415) (lf 3440993)) (node (lf 100615985488007) (lf 69823216672815) (lf 131407143297191) (lf 100066161770526)) (node (lf 123705863954589) (lf 1794253) (lf 141304224768237) (lf 138555109113976))) (node (node (lf 7305658333200028598407) (lf 7449485359) (lf 122060220711062) (lf 3326251)) (node (lf 46730922074117) (lf 136901614182553) (lf 140202699612375) (lf 3449251)) (node (lf 101715631349909) (lf 1613893) (lf 16712016073) (lf 136350717116456)) (node (lf 12148088997) (lf 15906611405) (lf 210015244501054) (lf 12148088997))) (node (node (lf 110511187370119) (lf 11215841098488869093392) (lf 53332555816989) (lf 3522881)) (node (lf 117108525670533) (lf 1548349) (lf 193520556802128) (lf 100065222246416)) (node (lf 981886983952629915) (lf 56629748359175) (lf 140203773452463) (lf 138550679928886)) (node (lf 127005338443943) (lf 16040714383) (lf 141304224751841) (lf 127005338443943))) (node (node (lf 113809185431687) (lf 103916265447589) (lf 123709890863261) (lf 3391821)) (node (lf 47830836371463) (lf 139100905971869) (lf 129757943185604) (lf 136349643374616)) (node (lf 8117414155484147122316) (lf 1646665) (lf 1024053) (lf 123159664394326)) (node (lf 10920940892388331929608) (lf 1008921229322191048) (lf 3514795) (lf 10920940892388331929608))))) (node (node (node (node (lf 141838207991812) (lf 6789194545579406164104) (lf 14295916691) (lf 3277079)) (node (lf 113811198828687) (lf 828761849185206420) (lf 139103053652125) (lf 3359063)) (node (lf 100615582834835) (lf 4228341815) (lf 1892455) (lf 100066027552796)) (node (lf 10551960982613777367054) (lf 12101532526851584983048) (lf 140754200363192) (lf 126458870415456))) (node (node (lf 7231862348606289805445) (lf 15906250925) (lf 52232641372183) (lf 3309863)) (node (lf 12013756563) (lf 855785096552431766) (lf 69825364418591) (lf 3457383)) (node (lf 7895918115861830975622) (lf 140200551866527) (lf 1071983720075411622) (lf 126454441230366)) (node (lf 123705863938201) (lf 6241787981) (lf 141304224653501) (lf 123705863938201))) (node (node (lf 22541666164741) (lf 12819226791) (lf 14967087323) (lf 3359031)) (node (lf 117108257235091) (lf 1531963) (lf 140202699579551) (lf 3391869)) (node (lf 828750302635278472) (lf 14295834821) (lf 200119438647340) (lf 123157382692916)) (node (lf 810742502202318980) (lf 7449747535) (lf 141304358756543) (lf 810742502202318980))) (node (node (lf 110511187370117) (lf 12148170899) (lf 68725987057693) (lf 3293511)) (node (lf 1237015) (lf 4094074909) (lf 1013431976714698912) (lf 138548129792016)) (node (lf 10478164980977407000588) (lf 113812943986823) (lf 2056419) (lf 126457259802696)) (node (lf 127005875364007) (lf 53331750395921) (lf 3187075) (lf 127005875364007)))) (node (node (node (lf 9798992004) (lf 8560118009301034107016) (lf 981902380739747986) (lf 3473689)) (node (lf 7674638247921714299016) (lf 1396149973036613654) (lf 53332690034775) (lf 3539287)) (node (lf 118208171548823) (lf 4228309023) (lf 1612349146718330950) (lf 123155772080156)) (node (lf 8191075032088930599054) (lf 936859236700815496) (lf 16980599003) (lf 1884262))) (node (node (lf 10134560903) (lf 12684992653) (lf 1540282755446259734) (lf 3506473)) (node (lf 15944596496403) (lf 136901614297269) (lf 123710025195679) (lf 3244399)) (node (lf 1261021641035644936) (lf 140200551768223) (lf 57731273269289) (lf 139648580960286)) (node (lf 1351717) (lf 14027432133) (lf 1153060609606910140) (lf 1351717))) (node (node (lf 40133852274697) (lf 16040583343) (lf 14967070875) (lf 3522871)) (node (lf 86321931657349) (lf 12685107355) (lf 9371954918371161194654) (lf 3441023)) (node (lf 87421711769747) (lf 13758931077) (lf 139104127393965) (lf 139650057355316)) (node (lf 56628540203047) (lf 14027448519) (lf 1153061709118554302) (lf 56628540203047))) (node (node (lf 110512261243017) (lf 837769598330101906) (lf 123709890977949) (lf 3490121)) (node (lf 17044108140551) (lf 8389107741) (lf 1153045214430625952) (lf 98966247473176)) (node (lf 121508719730843) (lf 127008023109831) (lf 1859763) (lf 139651399532616)) (node (lf 1035923583082487942) (lf 123709085573321) (lf 3260675) (lf 1035923583082487942)))) (node (node (node (lf 4630683653) (lf 1532077) (lf 121510330785941) (lf 3326235)) (node (lf 1812127763) (lf 1396149973036613654) (lf 69825498701911) (lf 3318163)) (node (lf 100615985488019) (lf 8523341855) (lf 131407277777063) (lf 139648446742556)) (node (lf 8191210140077751713934) (lf 1044949476249731208) (lf 1144052860663316666) (lf 2031736))) (node (node (lf 11208417415) (lf 3288719399) (lf 122060220809414) (lf 3244331)) (node (lf 29139004497941) (lf 101716973658265) (lf 140202833862863) (lf 3252619)) (node (lf 88520954929289) (lf 21475344444) (lf 15638257833) (lf 116559507521576)) (node (lf 99517413531813) (lf 14832738501) (lf 2089087) (lf 99517413531813))) (node (node (lf 84122371432583) (lf 3288703017) (lf 1810525) (lf 3408193)) (node (lf 117108257235077) (lf 12550824091) (lf 1585320401457348688) (lf 85771570872336)) (node (lf 120409073901723) (lf 47834058006599) (lf 69826438291503) (lf 126456051843126)) (node (lf 10847144912193109417990) (lf 16040714439) (lf 141304359002361) (lf 10847144912193109417990))) (node (node (lf 112710479126669) (lf 101716973740197) (lf 123709890928845) (lf 3260747)) (node (lf 47830433718279) (lf 139100906021021) (lf 15906709669) (lf 123155503644696)) (node (lf 121506572181645) (lf 963883583378350214) (lf 991317) (lf 136353669906516)) (node (lf 57727649128457) (lf 114912724066449) (lf 3416479) (lf 57727649128457)))) (node (node (node (lf 11074117765) (lf 4094042157) (lf 117112082825364) (lf 3522847)) (node (lf 14161191059) (lf 101717107859607) (lf 69825498701855) (lf 3490145)) (node (lf 118208171532423) (lf 69823216672799) (lf 1071984270166999238) (lf 109961766567966)) (node (lf 88521357598865) (lf 1794255) (lf 141304224768221) (lf 139654620758136))) (node (node (lf 1122313) (lf 7449468967) (lf 999917328870719638) (lf 3178801)) (node (lf 46732801155093) (lf 833265998702641304) (lf 122610245099679) (lf 3506553)) (node (lf 6789122479188201341064) (lf 46734412161093) (lf 16712016041) (lf 138549740404776)) (node (lf 11342749829) (lf 14832738445) (lf 1720444884026638398) (lf 11342749829))) (node (node (lf 110512261111943) (lf 97318524493969) (lf 53332555767885) (lf 3547567)) (node (lf 117110136348821) (lf 4094124085) (lf 141302345474257) (lf 109960827043856)) (node (lf 981886983818403986) (lf 56630687883271) (lf 131407143362735) (lf 139650191573046)) (node (lf 100616656707719) (lf 8781650092566125265038) (lf 141304291885280) (lf 100616656707719))) (node (node (lf 96217938927759) (lf 103916265447573) (lf 139103322218653) (lf 3178833)) (node (lf 47832447049751) (lf 139100905906333) (lf 129757943185572) (lf 138548666662936)) (node (lf 8117414157133615890572) (lf 44535120453641) (lf 696373) (lf 1753174)) (node (lf 10920940892388331913224) (lf 941365585509941392) (lf 3547567) (lf 10920940892388331913224))))) (node (node (node (node (lf 1106053) (lf 8560118009301034123428) (lf 14698602707) (lf 3375385)) (node (lf 927837191354310790) (lf 846776247694688404) (lf 8265136760400524181660) (lf 3424599)) (node (lf 118207768879251) (lf 4228341791) (lf 61029942616135) (lf 109961632350236)) (node (lf 88521357615255) (lf 12101532530700077023240) (lf 17181909176) (lf 1835104))) (node (node (lf 1543577607) (lf 12684992677) (lf 188022797295686) (lf 3375401)) (node (lf 14161240211) (lf 855784546461073558) (lf 105785658223678075989245982) (lf 3539303)) (node (lf 1253401) (lf 105015642808479) (lf 1908841) (lf 1294366)) (node (lf 123705863938193) (lf 5436448781) (lf 141304224522429) (lf 123705863938193))) (node (node (lf 40133852209157) (lf 11745419407) (lf 16846135515) (lf 3424567)) (node (lf 99516339626131) (lf 4228358203) (lf 140202699514015) (lf 3416479)) (node (lf 828750302635262088) (lf 117111478853765) (lf 16980484301) (lf 1474612)) (node (lf 1368103) (lf 6375989319) (lf 140204578824415) (lf 1368103))) (node (node (lf 110512261111941) (lf 12550856883) (lf 105181121517887267174711324) (lf 3342663)) (node (lf 17044108140563) (lf 8389107765) (lf 1153045214564941984) (lf 85772107743256)) (node (lf 10478164998020038606868) (lf 127008023060679) (lf 2056403) (lf 1638472)) (node (lf 127005338427527) (lf 53331750363153) (lf 3195139) (lf 127005338427527)))) (node (node (node (lf 1409359877) (lf 385069) (lf 1744981) (lf 3490073)) (node (lf 7674638256168252850312) (lf 170428463505446) (lf 69825498701915) (lf 3277149)) (node (lf 100615582834823) (lf 8523341879) (lf 1612349146718330918) (lf 126454307012636)) (node (lf 8191210140627843104918) (lf 8560226109437932765320) (lf 16980598971) (lf 136354877866086))) (node (node (lf 11208302727) (lf 15906349229) (lf 1540282755446259734) (lf 3522857)) (node (lf 29138736029715) (lf 101717107875993) (lf 123710025162959) (lf 3285391)) (node (lf 153933305790472) (lf 860289795624386718) (lf 66527500509225) (lf 98967321215016)) (node (lf 29140078370853) (lf 14832771277) (lf 1153060609606779068) (lf 29140078370853))) (node (node (lf 40134926016521) (lf 16040452239) (lf 14698569883) (lf 3277117)) (node (lf 99516339658901) (lf 16845873339) (lf 9371954918371161129118) (lf 3506559)) (node (lf 102815008792731) (lf 14295801989) (lf 138554371571884) (lf 109963377180726)) (node (lf 56628540137479) (lf 14966989007) (lf 1153061709118423230) (lf 56628540137479))) (node (node (lf 7379454317793297612932) (lf 1482805) (lf 139103053766869) (lf 3162443)) (node (lf 30238650343447) (lf 95509714816837451367415836) (lf 1892579) (lf 100065759117336)) (node (lf 103914654638229) (lf 118211393151111) (lf 1728691) (lf 117661971955796)) (node (lf 1384489) (lf 114912858284177) (lf 3293443) (lf 1384489)))) (node (node (node (lf 11074084997) (lf 1532079) (lf 117112149942421) (lf 3375389)) (node (lf 10134659219) (lf 101717107957927) (lf 53332690001951) (lf 3375457)) (node (lf 118208171532435) (lf 69823216705591) (lf 128108608413863) (lf 92369580261406)) (node (lf 88521357631641) (lf 181425459019852) (lf 2072701) (lf 2064508))) (node (node (lf 13355901063) (lf 4228259887) (lf 122060220809366) (lf 3260715)) (node (lf 46731190542357) (lf 136901614280873) (lf 123710025097375) (lf 3375481)) (node (lf 101715631349911) (lf 21475344432) (lf 136904835915977) (lf 117659019165736)) (node (lf 11611218085) (lf 15906480325) (lf 210015244632158) (lf 11611218085))) (node (node (lf 110510650499207) (lf 3288702993) (lf 53332555817045) (lf 3440961)) (node (lf 117110136316053) (lf 16845856923) (lf 193520556818524) (lf 86871082516496)) (node (lf 837756402579759250) (lf 56630687899719) (lf 1648378493358686254) (lf 1490998)) (node (lf 100617059377319) (lf 13893165199) (lf 141304359002337) (lf 100617059377319))) (node (node (lf 918828892453707908) (lf 101716973740181) (lf 139103322218709) (lf 3293515)) (node (lf 47832447000599) (lf 103915996946589) (lf 15637979301) (lf 126454038577176)) (node (lf 8117288054694580748428) (lf 1035941177416278150) (lf 991285) (lf 138552693194836)) (node (lf 10920688686960707141640) (lf 123709085556881) (lf 3449251) (lf 10920688686960707141640)))) (node (node (node (lf 11074183301) (lf 11879686309) (lf 990909030104334484) (lf 3178789)) (node (lf 10403111059) (lf 855785096552530086) (lf 69825364451415) (lf 3514795)) (node (lf 118209782210711) (lf 69823216607263) (lf 1071984270166999206) (lf 116558836432926)) (node (lf 123705863954585) (lf 14631420108) (lf 139105067180253) (lf 123705863954585))) (node (node (lf 22541666164743) (lf 11879702695) (lf 1794139) (lf 3211569)) (node (lf 83418980840616371454885892) (lf 1116994424628740264) (lf 140202699612319) (lf 3539321)) (node (lf 720660063086346376) (lf 1459212463857246212) (lf 15638012073) (lf 139649252048936)) (node (lf 12148121765) (lf 15906480269) (lf 141304358985967) (lf 12148121765))) (node (node (lf 84122371432581) (lf 97318457409704) (lf 53332555767837) (lf 3227973)) (node (lf 117110136283269) (lf 4094124061) (lf 123709890896033) (lf 116557896908816)) (node (lf 981886983952621714) (lf 12027736546106405347334) (lf 140203773255855) (lf 116561655005256)) (node (lf 127005875314855) (lf 1712209) (lf 141304291852512) (lf 127005875314855))) (node (node (lf 113810124972175) (lf 101716973625493) (lf 139103053717709) (lf 3211601)) (node (lf 47832446984199) (lf 851282596235411612) (lf 127558517031076) (lf 139648178307096)) (node (lf 1302559) (lf 57729796874249) (lf 2039929) (lf 136353804124246)) (node (lf 101716168335525) (lf 1008921229322190992) (lf 3383707) (lf 101716168335525))))) (node (node (node (node (lf 1204357) (lf 8560081976655523119240) (lf 14430134419) (lf 3408153)) (node (lf 6493974569610265067656) (lf 846777897163456660) (lf 9298167940976811278492) (lf 3473751)) (node (lf 87421443301511) (lf 8523341883) (lf 57731273252903) (lf 116558702215196)) (node (lf 88521357582479) (lf 12101532530700077006856) (lf 16712007864) (lf 138553498501216))) (node (node (lf 2617319431) (lf 11611185293) (lf 188022797295638) (lf 3424553)) (node (lf 7748434236364146507923) (lf 101717107974313) (lf 123710025195735) (lf 3178861)) (node (lf 13745439023113) (lf 140200551833775) (lf 66527500755017) (lf 136350046027806)) (node (lf 1008894837821505688) (lf 6241755205) (lf 139104127525053) (lf 1008894837821505688))) (node (node (lf 40134925950981) (lf 16040452263) (lf 14967070931) (lf 3473719)) (node (lf 117108525670547) (lf 4094124059) (lf 9371954918371161194702) (lf 3359103)) (node (lf 10404369013426366930962) (lf 13490495621) (lf 16980484269) (lf 136351522422836)) (node (lf 56628003282983) (lf 7449731143) (lf 140204578824383) (lf 56628003282983))) (node (node (lf 92919001391241) (lf 12282388627) (lf 123709890978005) (lf 3424585)) (node (lf 30238247673875) (lf 4094009373) (lf 9445746397716005126304) (lf 86871619387416)) (node (lf 88521223397525) (lf 118210990497927) (lf 2056371) (lf 136352864600136)) (node (lf 127005875298439) (lf 12396576851988690042896) (lf 3227907) (lf 127005875298439)))) (node (node (node (lf 4630585349) (lf 163831125229612) (lf 1531274456545656852) (lf 3522841)) (node (lf 7674638256168252833928) (lf 170428463505430) (lf 53332690034719) (lf 3293533)) (node (lf 118207768879239) (lf 4228243487) (lf 1612345848116068390) (lf 1277980)) (node (lf 8191210140627843104910) (lf 1044945627757707400) (lf 17114816731) (lf 138553901154406))) (node (node (lf 13355786375) (lf 15906218125) (lf 122609976631495) (lf 3162411)) (node (lf 46730922074131) (lf 136901614297257) (lf 140202833862871) (lf 3309935)) (node (lf 153933305774088) (lf 1144019321196298414) (lf 16712016103) (lf 100066832859176)) (node (lf 29139809902597) (lf 15906513101) (lf 1139548160517701820) (lf 29139809902597))) (node (node (lf 40134926082057) (lf 1450033) (lf 16846119067) (lf 3350935)) (node (lf 117108525703317) (lf 12819325083) (lf 9371954918370892693662) (lf 3539327)) (node (lf 120407194837147) (lf 954875284611965060) (lf 1957999) (lf 116560447045686)) (node (lf 10846928735012546469894) (lf 16040730831) (lf 1153061708313116862) (lf 10846928735012546469894))) (node (node (lf 86321394720901) (lf 33538661720085) (lf 121510733455517) (lf 3195211)) (node (lf 47830836387863) (lf 103916399665309) (lf 15906660549) (lf 109961363914776)) (node (lf 121506840682637) (lf 127007486173319) (lf 137454121795762) (lf 123159530176596)) (node (lf 26940786663433) (lf 123709085573265) (lf 3326211) (lf 26940786663433)))) (node (node (node (lf 13221568645) (lf 12483674284) (lf 120960574963908) (lf 3391773)) (node (lf 10403094675) (lf 101717107957911) (lf 69825498701903) (lf 3408225)) (node (lf 118209782145171) (lf 69823216705567) (lf 127008828350631) (lf 98966650126366)) (node (lf 88521357631633) (lf 1695949) (lf 1711436585126035516) (lf 2080894))) (node (node (lf 13356032135) (lf 3288719375) (lf 118211594469526) (lf 3309867)) (node (lf 29138736029701) (lf 136901614280857) (lf 140202833862815) (lf 3424633)) (node (lf 101715094462601) (lf 21475328048) (lf 136904835915945) (lf 1376296)) (node (lf 99517145063557) (lf 13758931085) (lf 210015244632126) (lf 99517145063557))) (node (node (lf 92919001325703) (lf 3288670225) (lf 68725987057755) (lf 3506497)) (node (lf 99516339626117) (lf 9224227824150620029082) (lf 193520556818512) (lf 92368640737296)) (node (lf 981871590655615122) (lf 47833655336967) (lf 140203773452495) (lf 136351656640566)) (node (lf 96218610196615) (lf 16040845519) (lf 141304358969569) (lf 96218610196615))) (node (node (lf 87420906365063) (lf 99517816152213) (lf 123709890928797) (lf 3342667)) (node (lf 47830836371475) (lf 139100905971885) (lf 15906414757) (lf 1245208)) (node (lf 8117414157133615939732) (lf 1035945575865442438) (lf 1024085) (lf 139652204838996)) (node (lf 10920940888539839889416) (lf 123709085524113) (lf 3482023) (lf 10920940888539839889416)))) (node (node (node (lf 13221666949) (lf 12685025453) (lf 120960574849172) (lf 3211559)) (node (lf 12013723795) (lf 855785096552530070) (lf 52232909938719) (lf 3539297)) (node (lf 118209782145159) (lf 105015911309471) (lf 1044962122311188646) (lf 117658348077086)) (node (lf 123705863954577) (lf 1679437) (lf 139105067180221) (lf 123705863954577))) (node (node (lf 40133852209159) (lf 12819243183) (lf 6376104027) (lf 3391797)) (node (lf 86321931657363) (lf 1116994424628641944) (lf 140202699579599) (lf 3187075)) (node (lf 828750302635278484) (lf 117111747322053) (lf 136904835670185) (lf 100067638165556)) (node (lf 11611185285) (lf 8707854109071898083468) (lf 141304358985951) (lf 11611185285))) (node (node (lf 110510650499205) (lf 12282405043) (lf 68725987057741) (lf 3342661)) (node (lf 6641530511650192507012) (lf 8389107771) (lf 141302345474209) (lf 126453501706256)) (node (lf 1286173) (lf 118211393167559) (lf 131407076245678) (lf 117661166649416)) (node (lf 127004935774343) (lf 53331750412361) (lf 141304157634784) (lf 127004935774343))) (node (node (lf 96217938911367) (lf 846777897163571364) (lf 121510330736797) (lf 3391829)) (node (lf 84023517546408279781031942) (lf 1135011022429847708) (lf 129757540286628) (lf 86871887822876)) (node (lf 10551960982613777399830) (lf 12101532530700077023300) (lf 25233924200) (lf 138552827412566)) (node (lf 101716705222823) (lf 14430150867) (lf 3211529) (lf 101716705222823))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10923cec30b0665 0x174005479f86aa 0x1ae434c47a180a6 0x13543d2c6090f47) (w 0x1ea612f829e8f4f 0x2a3d5c31b0b71 0x10aa3d6c05900c6 0x1ebe30285fd0d06)) (q (w 0x1ece24a87b1825a 0x10ca3dac4950855 0x1b2434147b7897e 0x17dc351850e8f73) (w 0x72421585f78d0e 0x190a3ddc3550a56 0x1efe30287bd8d92 0x1f0e09487c1851e))) (q (q (w 0x1b0a3d5c49b0f55 0x15ac28e46c38d8a 0x1f1e07a81288f8b 0x15b420a81b90509) (w 0x1d403c808a8f93 0x15942e447cb873a 0x59c04b81548f9b 0x5ec165815c82cf)) (q (w 0x1ee4302415d82ea 0x1b2c2dc47cf884e 0x2a3e8c6850bea 0x106400f87d3818e) (w 0x159420c47d5882e 0xa3a3ecc5a90faf 0x16242d447db81f6 0x1f7e08584348fbb)))) (q (q (q (w 0x2a3f0c6c90d8d 0x1f9608087e3820e 0x128c3e8c7d1084d 0xd1420d47e781f6) (w 0x9940ad47e981ba 0x3bc3da47eb84ce 0x1fb62e987dc8f6b 0x185a3f7c2b50b0d)) (q (w 0x35420c46178d8a 0x1fce360866e8fe3 0x1a523fac5890b59 0x1fe636387f78d92) (w 0xadc39c47fb89ae 0xbdc2d647398566 0x16023fec5d50b12 0x1ae432047ff8ba6))) (q (q (w 0x1a8c35886868c83 0x200e194829e9003 0x13e2402c6c50cfd 0x1fdc34148078a7a) (w 0x147a404c4250fef 0x1a7434d480b83ba 0x105a406c6570d37 0xae43a3480f867e)) (q (w 0x16aa39cc7390e5a 0xd9c21c48118b12 0x205618685b89027 0x1fd240bc6c90ca1) (w 0x1ef432848198baa 0x207619a828d1037 0x107a40fc1950311 0x6540c54821867e))))) (q (q (q (q (w 0x1d7406a87409047 0x1cfc06a874e904b 0x16ae2b385aa904f 0x20a63a580d50eed) (w 0x20ae3a280d50ee1 0x19d2416c69509ad 0x83c1ca86370d26 0x3241318280905f)) (q (w 0x20ce064800a9063 0x103a41ac3670015 0x58c30c85f50d02 0x17c431c416388ba) (w 0xffc20c4639841e 0x20de0ed82a28d03 0x1f7a41cc2f90b59 0x120420c47df8986))) (q (q (w 0x11bc23f839c9077 0x1cb4156873e907b 0xacc154872e8e5b 0xab4381472d8e5a) (w 0xeac1c8483f8e02 0x1b1431f4841871e 0x211617c82809087 0x85a423c1d50545)) (q (w 0x205c36343218642 0xa142b6841c8d8f 0x160a40bc1b90686 0x1ae435b48498ba6) (w 0x1b2435046b78caa 0x212e2c584508d43 0xe7231bc637041d 0x2a426c4430766)))) (q (q (q (w 0x2112427c10f020a 0x40c005484584be 0x206c1994851821a 0x21561a6800a90a7) (w 0x20ca42bc83d0fa9 0xd241ce485981ba 0xe4c00a828490b7 0x107c23e83ad05fe)) (q (w 0x100c1ce800b067e 0x15ba42ec56d0802 0x2c1ce8263088a 0x106c20c8345067e) (w 0x208242ec85910ba 0x2086200839d08fe 0xcfc1c983ad083d 0x1004201839d0f5a))) (q (q (w 0x21861a1841a90bf 0x30c005485f90be 0x217e42f886381a6 0xe4a432c0690279) (w 0x106a433c3dd0076 0x213420c4869869a 0x21ae431884d8836 0x85422485bf0b25)) (q (w 0x1e860a587a08b7f 0x45400580dd10d1 0x206c145486987fe 0xffc43584348517) (w 0x1bac15586ec90d7 0xac415b873e8ddb 0x166c2b746ed8dda 0x4c4082841904d6)))))) (q (q (q (q (q (w 0x2072098c3ff10d6 0xd2420b481d861a 0x21b6186828c90d7 0x2a437c6510665) (w 0xa32065c0cb017e 0x1952438c30d10a6 0x131a439c6270d72 0x6440c483d10896)) (q (w 0xdc1b0885e8897 0xd0c27e44c78a2a 0x21d6200839c90bf 0x217442b80db1041) (w 0x20860f48211042a 0x208242ec2e310e1 0x20862c382b50556 0xaea43bc0950015))) (q (q (w 0xce41bf4879852a 0x17e4344842490f7 0xc34249828d0c92 0x21fe35c868490fb) (w 0xc4c19a48818d96 0x1a6435c86669107 0x1a6626b83850ccf 0x1912442c5890b91)) (q (w 0x222636588878d72 0x1b42445c5b9051a 0x1acc2f346d1809a 0x13f4114854c911b) (w 0xbdc10b488f89f2 0x15b42d2841c9123 0x1072449c283050e 0xbc4448489588a6)))) (q (q (q (w 0xc44686709123 0x190c148488d872a 0xd3444748978bfa 0x226e12f82829133) (w 0x20b244ec4930849 0x1142416c6830bfa 0x13e244fc14f08e2 0xc3419a48a18a8a)) (q (w 0x22962a284fa9147 0xeac453c3af09f1 0xbec10b43f987f2 0x1fe42dc42f385e6) (w 0xc4c24d84d705f7 0x62c167832e9153 0x17c42f7432f8322 0x17c613180a68bdf))) (q (q (w 0xa0418f8225042d 0x22ae12f87a90506 0x21e2456c2650add 0x124c26a487984e6) (w 0x22c60628844915f 0x22ce14f83010b71 0x211245ac265042d 0x162c2b748b781ae)) (q (w 0x22ee28a85809173 0x22f626a880d0665 0x1352404c80909a9 0x1ed63da88bf8fee) (w 0x19242fc86890851 0x65c04648c18526 0x17e432482909187 0x7fc0f448c58d12))))) (q (q (q (q (w 0x164410b41ff847a 0x232643e8754918f 0x181a3d9c0ef0f65 0x1a7433546c38d86) (w 0x7e41c2862b0cd7 0x183e2fd860e9197 0x38c09648cd825e 0x17a42f38002919f)) (q (w 0x17a63d3812e8bcf 0x4b23d3c14d0319 0x840e148d18092 0x2356071812891a7) (w 0x9fa45ac8b5053d 0x1e8c31348d784be 0x17ec316462789b2 0x17ee2fd864a8c5b))) (q (q (w 0x235a0ecc1d9042d 0x189c0fa464b837a 0x13c370825707ca 0x18cc10741f58eca) (w 0x18ce18085d08c4f 0xe523d1c04f0705 0xbbc10b46718ce2 0x13c39b42ef85ea)) (q (w 0x1e5c2e9879491b3 0x53e0a7845091b7 0x160246ec58f097a 0x238628a88df91b6) (w 0x18fe31f86c50c0d 0x1d1243cc1fd10f1 0x239615588e38af6 0xeac1db806d0115)))) (q (q (q (w 0x95c37084f90042 0x8f439b8755103a 0xe7447281e9048a 0x145401b856f0b16) (w 0x15dc470836b0a2e 0x7141b281fd10f2 0x2c01084f891cb 0xdc472840711cf)) (q (w 0xe72472c5170a2a 0x15bc20288e98a8a 0x145c43c88e50b32 0x21b243cc8bb06d6) (w 0xa02443c655110e 0x5403648e5803a 0x23b6112828091d7 0x21e628a88790b0d))) (q (q (w 0x17f4477c64310d9 0x14543f788e291e3 0x19a6358866891e7 0x28c13548f58c16) (w 0x23de28a85868147 0x23c626b88f10d29 0x17ce2f9867f081d 0xcd233fc2ab11ad)) (q (w 0x22941ce48f98caa 0x166427d48fb880a 0x12c36b48fd8ade 0x1e9426c48ff809e) (w 0x240e15587a89203 0xa4a482c54709f5 0xd943b2490781da 0x161c14a88fc9213))))))) (q (q (q (q (q (q (w 0x145c28a88fb0b02 0x115444648fd86d6 0x135405780b901e2 0x181434a812f025a) (w 0xf841ef88ef0bfa 0x1efc096488d91e2 0x38c485c29311e3 0x13c4468489086a)) (q (w 0x7143aa8737061a 0x15dc470890911fa 0x23ec37b887911e6 0xdac28b851510f2) (w 0x2236402860690f3 0x17862f185e10005 0x241a2f1c57b0e91 0x21e43ca48e18636))) (q (q (w 0x231421448798aee 0x1d64479c0f5118b 0x161a47dc1c506a2 0x23ec28a88fd8556) (w 0x23ee43c877f0dee 0x178a314c6b10c51 0x117426a45e391f6 0x1ed624a87b491f7)) (q (w 0x4b22f1c5770bc5 0x1ae4304490981e2 0x2a486c6550c13 0xaac38788b1116e) (w 0xd4446448b1806e 0x22dc479875a916f 0xc2c14948b786a2 0x71445888b691e7)))) (q (q (q (w 0x178c2e9857b0e8a 0x22fc44e48b18dee 0x117446d88b78926 0x178c2ca83511162) (w 0x172a2f1c8790ef6 0x178c2c048798b12 0x11409745e38a2a 0x22fe059870e9163)) (q (w 0x243e2fe86831139 0x1dc2488c3511139 0x124c3bd49138bc6 0x245e236839c922b) (w 0x246620d84190766 0x105c48bc47d122d 0x246404a800b003e 0xdc1b583ff086a))) (q (q (w 0x10d248ac489122a 0xa6c3bd891b87fe 0x5ea48ec5150b0e 0x1b841798071032e) (w 0x2cc1f284530e1e 0x4bc26b84d50152 0x1c9448786050d2a 0x2334345491f8f66)) (q (w 0x534387889d0166 0x1c940c9891f042e 0x1d943a2804f0f66 0xdcc1ea83d10e6e) (w 0xe721eac3510842 0x162c2cd886b90d6 0x1dec1e8842f0ade 0x145c01b83d5123a))))) (q (q (q (q (w 0x1bdc45d8913122a 0xa6414d81e303ba 0xf5628a8587052a 0x162c2cd880f0739) (w 0x219c26b442f8ade 0x11f420f80a9025e 0x10ba433c6950c0a 0x243c1a1886710ea)) (q (w 0xf541b283610ef6 0x14541a88587052a 0x22ec48989150a2e 0xb8c3a243d58dee) (w 0x23bc2fe86510666 0x7143878755061a 0x1f541ff877a885f 0x232401b842f0902))) (q (q (w 0xf5448981c506a2 0xf5645d859511b6 0x236a217c3611041 0xdc21747d58b2a) (w 0x2462217c5170a2a 0x22da410c37307fe 0x219e1a8877b08a6 0x106420f840310a9)) (q (w 0xdac01b885910ce 0xdc42c842f1042 0x22ec48983d50faa 0x1f5647e81e887ab) (w 0x20523f7c5150fdd 0x17d634285f50d96 0x12c38a88c30dad 0x1814324812d11e6)))) (q (q (q (w 0x1a0c34485fd0bf2 0x10aa2fcc42901ea 0x17e2344c4930bea 0x1064142848711d6) (w 0x1cf42e885650ace 0xe5c1cd83cb07a2 0x1cd41b980f510fa 0x17e639884d106a2)) (q (w 0x11142e888710e79 0x1c041d982eb073a 0x215c42684190836 0xdc0e2836b07fe) (w 0x63c38a46d78a32 0x114c0b8816b0f6a 0x1cf42e885650832 0x17e443e83d105fe))) (q (q (w 0x90c36b873506e6 0x1cbc1088215048a 0x23dc15581e903fe 0x7141a8873b085e) (w 0xdc42c86f70a32 0x13f20b5c3d50fde 0x63e0058171869a 0x70400541ff84c6)) (q (w 0x17e634184288a33 0x4b4341c04f0ec9 0x3d42fc85fd0c0a 0x5ac37b83510ef6) (w 0x17e60f18755085e 0xdac1ff885705fd 0x8441ea80370bf2 0x21a409045f9842a)))))) (q (q (q (q (q (w 0xe74222856f04c6 0x106420d84350766 0x145c1b583ff109a 0x17f60f1803710b2) (w 0xa1436bc0210015 0x106420f856d0806 0x1c062fc803710b2 0xa0414382630a31)) (q (w 0x7fe13981fe8e63 0x7d4046816f0115 0x7fc14281ab11d6 0x1c0422984870e62) (w 0x1bdc28b8515038a 0x13441ea87ef10b2 0x17e411e824502d6 0xdcc1e5839b072e))) (q (q (w 0x1f5401b842f0bfa 0x5ae28a80370fde 0xbfa0b7c0e30851 0x1dc20fac22d059a) (w 0x17420b5c5e302d6 0x2dc09741ff8652 0x178e0a58176885f 0x4b22fcc82d0855)) (q (w 0x3bc38d45fd91ea 0x1cc61a6841e8e03 0xf562bc83d50f29 0x1ed639a84930e79) (w 0x1f5620182670add 0x5ae0b583d50e89 0x5ac1eac2b70e89 0x208628a85870fdf)))) (q (q (q (w 0x20b60b582b111ed 0x161a426c05d0111 0x234c27c48558562 0x219e2a288a510af) (w 0x1c0e1834f09f9 0xe742c5856f04d6 0x10141ce486990ce 0x219e4338869114b)) (q (w 0x189632186c90c49 0x84410a813110cd 0x161c2c082b903d2 0x145c28a803706d6) (w 0x20b4410826d02d6 0xd44464877a8263 0x4c6098882d038a 0x1dda28bc31b0fcd))) (q (q (w 0x4c446f47e78af6 0x15ec3a741318a2a 0x15ec3b6474f90fa 0x5ac26383651042) (w 0x131c3f383510e9e 0x4c428a85810ba6 0x7140b58821105a 0x6243d0813c8263)) (q (w 0xf0c2aa41898216 0x1ca424d85bb09ae 0x18c436086a90312 0x94c16d86e3041e) (w 0x32c19a887104ae 0x21f43bf830d006e 0x1b2434a865106a2 0x191435c86cb0c86))))) (q (q (q (q (w 0x1b8a065c1c510da 0x32c0d0833504ae 0x914121885d0e22 0xae40f4873b0462) (w 0x190c36485870ca2 0xdc0e2830d10da 0x145428188db0eb2 0x20b4098882102d6)) (q (w 0xa32065c5150b02 0xc4c2dc41318616 0x32e2bc80ca82d7 0x62616a82d30add) (w 0x1b2c35c86851139 0xe543f9869085ab 0x1bc42644a5894a 0x18c615b8586898f))) (q (q (w 0x14542c380cb0fdd 0x190e24988148197 0x1dba145c28b0669 0x15e43c346458af6) (w 0x1a4615585828d0b 0x1e12354c3ff0835 0x32c45d87970bae 0x5ae251816a8d73)) (q (w 0x1b2607688f1120d 0x1ec04646e3861a 0x84410983308e77 0x14bc276851e8e9f) (w 0x1fbe038817a8f43 0x10ca3f9c559042d 0x239433f4821895a 0x129c219482d84be)))) (q (q (q (w 0x101c21b484d880a 0x45c005485d822e 0x13c02486da90cf 0x22de29c858690d3) (w 0x22ee01a80370541 0x20ba461c3d30ac1 0x1472464c5510aa6 0x14d42c348cd89da)) (q (w 0x2396016814291bf 0x3440a280150505 0x1a8e35886a291d7 0xa1a358c52f0b0d) (w 0x1ee435a48ef819a 0x53416b48f1884e 0x2206440842691e7 0x1d9247ac5730ee9))) (q (q (w 0x147a47bc77b06aa 0x35420d4907805e 0x244e2b5827e921f 0x243a48ac56b0505) (w 0x17bc001491987fe 0x247625784388bdf 0x230248fc22309fd 0x3ec392492186aa)) (q (w 0xb2419849238eaa 0xc8619383208663 0xa0a492c21505fd 0x91c14e49278382) (w 0x162419385cb1253 0x1ea412182a09257 0x1b1c2dd492d84be 0x1ea449683308d8f)))))))) (q (q (q (q (q (q (q (w 0x23b647682828663 0x512497c2570dc1 0x196c32c493189be 0x128c440816a8cb3) (w 0x24b445583309267 0xf6a198c25f0502 0x24ac44843db80fa 0x14070492b84be)) (q (w 0xcc14e49358012 0x24e623a8418926f 0x186a49dc0170835 0x13c42d4461b8cb6) (w 0x1d6417587028cb7 0x1e3c175870c8eb3 0x1da417587048f1f 0x24fe2968764927b))) (q (q (w 0x250612f81091005 0x231c10b83230b99 0x28e16980a29287 0x25020fac59f03e9) (w 0xaac41642d38552 0x131e0d084c6905b 0xa455c92d1155 0x179400145ed8bda)) (q (w 0xe2f580028bcb 0x83a2f5c62f041d 0x19b41ca420f8c6a 0x18d633783948c5f) (w 0xe52336c6730729 0x19dc1ca466f8cea 0x1b1433c83a8872b 0x183634e860c8753)))) (q (q (q (w 0x18ba2f5c6bf0bd5 0x1b042f2462f8d7e 0x18d636086348bcb 0x1972310c6b30c41) (w 0x1acc330465d8d66 0xe35680028cc3 0x19b2107c6ad041d 0x1a4c331466d8d5a)) (q (w 0x19ce349868e8cc7 0x19ba2f6c6930bd9 0x193c309466f8d26 0x193e00287ca8c27) (w 0x1c4233ac3450015 0x1f6a33bc2e305ca 0x17ec14746798616 0xe72349c6cf0d1f))) (q (q (w 0x16b234ec4a90966 0xc8414f46ad845a 0x1ade35b83328d67 0x22142e6824b0659) (w 0x6dc14146bf8b12 0x1b16201800a8d83 0x7413f47118fe2 0x1f6e446840e8f97)) (q (w 0x223622e80b5025e 0x179a4a0c5890b99 0x12342dc494581ce 0x25262b28436928f) (w 0x13524a5c0b1025d 0x984479448f891e 0x12ec202889e929b 0x454053489f8b16))))) (q (q (q (q (w 0x52c13180a7880e 0xc301494f818a 0x1fe426a40ff81fe 0x115424689470c07) (w 0x254e073828e92a3 0x11544aac48d09a9 0x2566261894092af 0x4a24adc455091d)) (q (w 0x16b24aec0af01ca 0x83c326495f8b1a 0xc300420f85da 0xbb622c89548007) (w 0x1204300c0db0831 0x25560e4850e8c9b 0x16b24b0c3630715 0xd7c3db49638772))) (q (q (w 0x259e23e880e92cb 0x135c34f86591105 0x2ac2f649698936 0x1af432c833692d7) (w 0x17c047496d8afe 0xc5c2dc405f80de 0x25160788944862f 0x22524b7c04f0259)) (q (w 0x46c40948958152 0x7be0f7812c9027 0x5fe367861b02fd 0x10624b8c7e10b71) (w 0x130421c49738152 0x219e08f886692eb 0x25de11a82390b6d 0x8d611a82390b75)))) (q (q (q (w 0xa1c142825f057d 0x25ee317867a92f3 0xca44a0497d87ce 0xe00180bc92ff) (w 0x142a05ec1ab12f1 0x1af21e2c3c50792 0xf7c33843c98c1e 0x2bc05584649303)) (q (w 0x19c433685e70d1a 0xa142b385ac9307 0x261e18385b8930b 0x146a1e4c3c90afd) (w 0xffc20e498986ca 0x263602783849317 0x125c26b83c30b69 0x26461838332931f))) (q (q (w 0xa4c9c3ff0c01 0xc1419940918122 0xf4484499585be 0x265e00881f69213) (w 0xa924ccc66b0d75 0x36c20e499b83ce 0x3b4148499d87fe 0x106c1d98486933f)) (q (w 0x268e3d2812c9343 0x18da4c8c2df1321 0xe1a4d2c25104a6 0x1942333c4d70cce) (w 0x21cc0fc497192e2 0x47c21b4873866a 0x196419949a786ce 0x26ae1ff843a9353)))))) (q (q (q (q (q (w 0x4ba4d6c7e11029 0x1b1c19a49af921a 0x25c64b883348d8f 0x16d24d8c7bd051d) (w 0x61c04549b38a9e 0x22243d5408f811e 0x180c2dc418791c2 0x1eae15585848c07)) (q (w 0xe0a444c9af0669 0xc3414749b58672 0x26e624d85b8936f 0x26ee24b848d0cdd) (w 0x19c24dec7bf0525 0x1b224dfc497091a 0x203426a46c98616 0x27062e98810901b))) (q (q (w 0x10ea4e1c5d31281 0x135a4e2c0e306a2 0x10da4e3c12f0f4a 0xd7c1ce49c986e2) (w 0x26c64d886509397 0xe423f4c3ff0fd1 0xe424e6c36700aa 0x91c0f449cf87da)) (q (w 0x23e24e8c51f0a36 0x72414548f98c12 0x2756064841a93a7 0xa024ebc1c910e5) (w 0x92c2af47cb8f96 0x258e4b189c093b3 0x2a4edc4450b25 0x1fe42da49dd880e)))) (q (q (q (w 0xc4c36347f989aa 0x3b438f49df8936 0x278e1e7856093c3 0x2796076830b051d) (w 0x135a4f3c3510865 0xf0428543c5878a 0xf161e283c38786 0x135a12ac255066d)) (q (w 0x75414e44998932 0x27ae25c843293d3 0x16cc28d86b90a39 0x27b61e983748d73) (w 0x135a4f7c69b0d75 0x17642c249f187ca 0x27d62eb858493e7 0x641dd817300e9))) (q (q (w 0x66044808d0442 0x241a0b9c475083d 0xb40a04221805a 0x1fdc21349078542) (w 0xd5440447f789aa 0x27de08884349013 0x1e7a4fcc05d0289 0x16400549fb8f72)) (q (w 0x10d41e8837493fb 0x2806203843713ff 0x14c0cd81070285 0x4fc01581449407) (w 0x146c065851c940b 0x281e24a84d68197 0x13e2504c7b9084d 0x24a2505c52f09da))))) (q (q (q (q (w 0x46400549298496 0x10da507c113141b 0xd0c20f4a1187fe 0x28560f387a09427) (w 0x24de12f89371205 0x285e29784ed0195 0x286607480f30bdd 0x105a50dc395084e)) (q (w 0xd0c20b4a1d87fe 0x28863dc8428943f 0x192a511c4750b61 0x47c508464b85ea) (w 0x289e07a8428944b 0x1062514c4ed0add 0x4a2515c417003e 0x1f6e05a845d0fb6))) (q (q (w 0xa1c14082630dad 0x2d422e840e945b 0x17d624985f4945f 0x23ea518c5390b01) (w 0x1a3c34548fb8926 0x3ec24a87f68d1f 0x3641a2841e9467 0x28de2c485d0946b)) (q (w 0xd862ab83610a35 0xffc3ef4a3989da 0x26664cc83828fbf 0x107251dc2290385) (w 0x12042d74a3d89ee 0x1ad43dc8a26947f 0x10d41e884369483 0x21960cd88649487)))) (q (q (q (w 0x1602522c2b70501 0x20145174a478a6a 0x28be18683330ca6 0x292620c83b30835) (w 0x1eda4d0c9a10831 0x26c41994a4b86d6 0x293612b83349363 0xc2c17288530261)) (q (w 0xb962eb85808263 0x1602527c30d0b6d 0x3d42164a518a5e 0x10cc01a8434885b) (w 0x46c1b6843894a7 0x29561ff8a5286db 0x146c0f283d70ac1 0xf344524a578a3e))) (q (q (w 0xe4442084370872 0x10ea420c02d0066 0x295c21c411b8236 0xdc428f8033123a) (w 0x24762a481c2914b 0x26da52cc19909c9 0x13c42c049b78bf6 0x29763ec817314b7)) (q (w 0x27662e489d90b99 0x161a43ec1c910f9 0xd0c3544a5f8a76 0x298e1ff896694c3) (w 0xffc532c0cf1075 0x29a62b28a5294cf 0x138a409c4b11025 0x3545094a6b87e2))))))) (q (q (q (q (q (q (w 0x29be117854c94db 0x13f2538c40310c1 0x129c4254a7389da 0x12a42c7845094eb) (w 0xf341e785ce94ef 0x29ee2b285a894f3 0x29f61d583af082e 0x153253fc2b70b09)) (q (w 0x10145294a81845a 0x2a1629b85869507 0x147a543c3b9083d 0x14d41b289d11082) (w 0x1fec2dd484189da 0x2a2606786808ff7 0x1722545c3430711 0x125426a4a8d87a6))) (q (q (w 0x2a461ba8432951f 0x2872549c0d50d01 0x101421a4a958686 0x13f451d84f8952f) (w 0x30c5384a3b8ad2 0x241e086890694e3 0x105a54cc5d30b09 0x17543ee4a9b88ea)) (q (w 0x7741504a9d88ea 0x2a8606a8282953f 0xa0a551c53910a9 0x70a552c1b90182) (w 0xca41524aa7844e 0x2aae15382809553 0x2ab615381b91135 0x27724a6c3231299)))) (q (q (q (w 0x277621c843506e2 0x9fa557c2410ac1 0x234a13fc1b904c2 0x234e27d84f9044a) (w 0x142c287823b039d 0x202e276880a839f 0x17c21edc3ed07b5 0x29d2558c4030192)) (q (w 0x56a53ac469080a 0xfc41ce42cf859e 0x149c3c54ab387d6 0x2ad619088788a4f) (w 0x1ef455bc0f5051d 0x2aee16482169573 0x2af62d685a9045a 0x224417988bf0e89))) (q (q (w 0x1c3c2408770957f 0x9aa05dc0b30176 0x217a560c09904ea 0x10144f54ac38a4a) (w 0x62e167818a93d7 0x202a167c54909fd 0x11cc407480b8a66 0x9341ec855e901f)) (q (w 0x2b1e2498426958b 0x1944564c7e102d5 0x13c1aa87b29597 0x12412b88888f67) (w 0x1b0606e86c09113 0x24ca566c23f0409 0x78c466493381de 0x2b3e1e48128919b))))) (q (q (q (q (w 0x16d2330c6610d55 0x1240974ad18926 0x1896312886c95a7 0x191e32386a30a19) (w 0x241256ac56d0505 0x7b415f4ad7837a 0x2b6e1da834e95b3 0x107256ec3d306e5)) (q (w 0xd440b74adf8686 0x2b86157858682df 0x1602571c2b113e5 0x17d45634ae58bb2) (w 0x1cea573c0f50beb 0xf34275425b84b6 0x2ba618983328e77 0x23ca575c3a308c9))) (q (q (w 0xffc49c48f384ca 0x29be1de8a6e95db 0x29f249bc2ab126d 0xacc5524a7d875a) (w 0x28060048a00954b 0x24fa4b1c58912c5 0xe6c2674ac39586 0x98c55244cb8996)) (q (w 0x258e2e98962899f 0x115622a845b0729 0x20e24b5c0b112d5 0x2a9624080db0fae) (w 0x1b4643486d10ddd 0x20e2434c5d51109 0x4a2238c58b08e2 0xb1414647cf8f9e)))) (q (q (q (w 0x143611c850c858b 0x15ba577c0f50255 0x3a42134af18b12 0x2bd61aa842895e7) (w 0x56a57bc8590831 0x56e0c88193032a 0x27e20d8c2190361 0x12543c049f981a2)) (q (w 0x124c39547818936 0x15ba395c7810e3e 0xf9437047818b7a 0x2bee2ac85d095f3) (w 0x2bf607d84a3084d 0x1d923f9c7f30a45 0x1cec2724aff87ca 0x2aae12f8aaa8e77))) (q (q (w 0x5dc124822b1575 0x5d60c6882302ea 0x63601980370871 0x92618d80fb0525) (w 0x109a55dc49d0b69 0xd7224fc0ef093e 0x17544bf46658cca 0x2c0e077812c9603)) (q (w 0x2c1626b83a309a9 0x1e2a583c53b15c1 0xc4c4dc4b098aa2 0x19b6336868c9373) (w 0x179c355468d95d6 0x22741e383570aaa 0x3e421346ab8f3e 0x2b8629b8ae081f3)))))) (q (q (q (q (q (w 0x13b40ee85330a39 0x26a64d486ce95d7 0x16ea4dcc3131372 0x3d43e74b0b8926) (w 0xcdc18189a4961b 0xaa44964b0f8666 0x2c4e088891a9623 0x2c564ee83750871)) (q (w 0xbf258bc0ef0f9d 0x235a58cc211042a 0xdc428f4b1b854e 0x122c3384b1d83be) (w 0x8e42aa4b1f8922 0x34415489268473 0x2c8e19085d09643 0x107a592c81b0f39))) (q (q (w 0x1b02593c34501a6 0xdc28d46c1854e 0xdc408d4b298a3a 0x2cae07d88c08237) (w 0x4aa596c1c90519 0xffc5484b2f8c1e 0x20043cf4b3194aa 0x19962f786649003)) (q (w 0x239242bc85709f5 0x25c00548e58066 0xffc54d4097803e 0x11d41ff8a2a9667) (w 0xab408482a2966b 0xb6c1708638966f 0x17ec0e4886c9673 0xba44174b3b8d7a)))) (q (q (q (w 0x6bc0fd4b3d85be 0x2d061588584967f 0xdd25a1c0ef0f61 0x214c55b4b45806e) (w 0x3d44408ad090a7 0x1ee457a48818926 0x1a24284888a95a3 0x3d418688810926)) (q (w 0x106c06784868d13 0x203419b4881882e 0x26be4d78336901b 0x3d4349c6931029) (w 0x275e18689d6968f 0x10b2001c0130005 0x39c094442d8926 0x125c2a885b49693))) (q (q (w 0x2d362f689a49697 0x13624bdc97b07d1 0xe1e1f08387074e 0x11401f85e50c79) (w 0xf04212463d84b2 0x2d461fb84e2969f 0x1ea25a9c3510849 0x23c42bf4b55854e)) (q (w 0x2d5e22d84d891e3 0x9e07a80270521 0x18da5acc3010665 0x26ec5adc311060e) (w 0x2d7e00b814496bb 0x15fa5b0c0d90e61 0x3cc09546b78d6e 0xb9c5ad4b63807a))))) (q (q (q (q (w 0x2c0625b8b0096cb 0x28642f7835b0851 0x10941e385b486b7 0x7ec11981d28b6b) (w 0x97c55441d383ee 0x7dc0d881f896cf 0x2da628482928363 0x1d3438d8b010ed5)) (q (w 0x334154884496d7 0x1d54169872496db 0x2dbe0f3851e85a7 0x7ea4cbc00d132d) (w 0x9c2008c00d0022 0x25025b8c1ad05c2 0x16a43aa85470642 0x25fc3924b738b12))) (q (q (w 0x6e00d8aa696eb 0x7242884aa789fe 0x2de62ac886896ef 0x2a5bdc5470385) (w 0x4641514b7d8202 0x2e06184863696ff 0x4fa591c9291645 0x98435f4b8381c6)) (q (w 0x2040c58190970b 0x14cc5394081820e 0xb6c17086368317 0x2e14195894094e7) (w 0x173a5c2c2831122 0x16245914b878656 0x2bee1958afa9647 0x1b4e0ca819b0da5)))) (q (q (q (w 0x1b4c37f81a10da9 0x62e0dc818a8da7 0x20da4f4c32113d1 0x53410b4837821a) (w 0xbcc0bd817700e2 0x157c1cd815a80e3 0x29dc1ce414d958a 0x5ee0dc8b1a82b7)) (q (w 0x2b16192831f042d 0x250443c83d70991 0x170c03d881e8993 0x6540bb817505e6) (w 0x89611285b082ef 0x2a0bac14b02e9 0x207e02b8061099e 0x2dfa54fc25f153d))) (q (q (w 0xb5c10b4b7f83b6 0x5d608081749713 0x75e0eb80570405 0x2be05780b90bdd) (w 0x2baa101c1130015 0x85a5c5c80b1186 0x4fa3d3cac50f4e 0x2e3e0848b8d833a)) (q (w 0x1c825c8c8c30a39 0x1bca5c9c6ff11f6 0x1fd25cac70b016a 0x297c3c947f58ba6) (w 0x6d44824b978ae6 0xabc15387469733 0x25325cdc573172e 0x289a4a6c217118e))))))))) (q (q (q (q (q (q (q (q (w 0x12f41ce45f78bee 0x23be17c88ee973b 0x85a5cfc547042d 0x224413f8913120a) (w 0x82e104820b047a 0x8f60dc806b0a7a 0x2a13fc5730f25 0x2b6c27d4ba180ae)) (q (w 0x2e141434ba389fa 0x82e0dc820a970b 0xa3a597cb2f0d15 0x7c56d4ba58602) (w 0x85a56dc4fd09f6 0xa0414382610366 0x11ac23c839c974f 0x2ea62bb874888d7))) (q (q (w 0x1f1a47cc8f90259 0x192614786490c1a 0x1a3c2134bab81ea 0x2ebe2ae85d0975b) (w 0x2ec65cb82b504fd 0x1d225d9c34f111d 0x1d0c29d857715ca 0x1d262b98bb10e8e)) (q (w 0x2ea252cc47b14b1 0x1d2c29d85810ba6 0x1bac3a480f50bea 0x1cfc0f68b970e72) (w 0x15cc5d887471736 0x38c49688908e73 0x2b4656886048e93 0x85a5cbc55710d1)))) (q (q (q (w 0x13145ce4b9b84c2 0x1e144fa8796973b 0x1a3e3478af49753 0xdda39cc57b0e71) (w 0x2ec61c783930796 0xa9245dc8bb0015 0x125458b4bb5864a 0x2ee61b98522976f)) (q (w 0x21e25c0c3031701 0x20425ddc5590656 0x128c58b4bbd8a8e 0x2efe0778128962f) (w 0x32a5e0c2f30b59 0xd4446249b39366 0x231628e851b038a 0x156c1eb83d9065d))) (q (q (w 0x93422587a0865f 0x112e2b082470496 0x16242e583d71281 0x291427985aa9787) (w 0x110c4ec45ab850e 0x16ac06684850736 0x162415b89630b5a 0x20045bb44858a5e)) (q (w 0x172c4a0854f0912 0x112a2d5c3550b12 0x2b744e8444b865e 0x151c47389048b97) (w 0xf5c41187a70296 0x13b4297855b07b2 0x91c3d047a78212 0x1e9e3d3856106e6))))) (q (q (q (q (w 0x285415183251185 0x1e9e08487a703ce 0x2bd2400cb2f084d 0x2ef44a14823965e) (w 0x239e4a0832b1122 0x250e27c8b7b09f9 0x28561a381c109f9 0x1472019c0330a3d)) (q (w 0x2e4428f4a458ab2 0x191e323829095bb 0x291231fc63f04e1 0x2282522c21703b2) (w 0x23cc10b48a18682 0xaec42486fc91e7 0x2dee5ce897e965f 0x21f25c8c0050385))) (q (q (w 0x158c4d94b9d86aa 0x2ad62ac8ab49367 0x13822afc55f10f1 0x50a1f5c3eb096a) (w 0x2dd25dec2b10212 0x2e7a5bac489092a 0x2b144794b9f8b1a 0x16a2479c5af0a8e)) (q (w 0x2d6a5e2c5450906 0x112c50b4bc78cde 0x2f2601e812c8897 0x16c24e3c04f138d) (w 0x2e7e17985ad173e 0xbf22afcbc30abd 0x78c5da4bcb8592 0x2f361a78942976b)))) (q (q (q (w 0x2f324d7c04f135d 0x8944824bcf800e 0x68409d42258a8e 0xac40ca87a68277) (w 0x1d5407185f48f4f 0x10840ca87a70896 0x29423d3c785142e 0x17645284bd18ba6)) (q (w 0x2f562ac88cc97a7 0x120c1f98073077d 0x102a1a0c5450682 0xb5c052c0a5089a) (w 0x147a1f9c265115a 0x9345dc444d86de 0x1b0203fc08300fe 0x97c590408384be))) (q (q (w 0x1b0615688368907 0x253241bc2a7153d 0xacc11e48ad85de 0x2060048080847b) (w 0xcba4a6c2111645 0x91403f432f8aae 0x72e0e5850c80ff 0x1062122c5671165)) (q (w 0x36c24082810ada 0xe6c040450d85f2 0x5d605f81748103 0x237a179c2f311e5) (w 0x2de455e48b3856e 0x1ef45d248f39282 0x2a7e24486051282 0x18c2577c04f15dd)))))) (q (q (q (q (q (w 0x2a7c4004b218a5e 0x174c02780f515de 0x2c8e5e887969003 0x3845628095053d) (w 0x235c4168281037a 0x2a62070c25f0556 0x238c3cb882d8556 0x2e9644b860496f3)) (q (w 0x1d345dcc5d31461 0x2c3454f812897a3 0x1afa54fc0f50ba6 0x2a7c5e846bf91ce) (w 0xe744488962953f 0x2c3626284bd0656 0x174c54f8a310ddd 0x2a6254fcb790f2e))) (q (q (w 0x1e5c54f8bd1856e 0x12dc4734a9f91c6 0x2006400875497af 0x174c3738b0d11cd) (w 0x22441958724961b 0x2c3415b8849090a 0x16ac18088c101f6 0xd542e9840d09a2)) (q (w 0x16ae3c581c90a56 0x1b9a460c30b1655 0x2dda586c6f317ae 0x21e4343854f0d46) (w 0x2244244832b0f3e 0x2124390848511ce 0x230458682b713ea 0x7241aa852b0b56)))) (q (q (q (w 0x10343aa88010f16 0x2a7c39b87970ba6 0x12164718b2316f2 0x235c0de8ac50e49) (w 0x38c49689031122 0x124c1558bb70f9e 0x1bdc55187648b57 0x13cc2d845ab8b56)) (q (w 0x200617c847b11ae 0x27cc3b082ab116d 0x121447182ab0b56 0x21e62ec8a308b57) (w 0x23063aa830d1755 0x230429c86310ded 0x1d9447184850b56 0x18144fd878a8b57))) (q (q (w 0x14bc3c28493025e 0x13c3aa82ab0b0e 0x176429786909183 0x1d2407049f59182) (w 0x4943c587251046 0x1a444fa88010556 0x2c5c027840d0556 0x3863aa88c10bb2)) (q (w 0xc3407a87c115dd 0x153c3fc40e181c2 0x1c3c2498a1708ba 0x117440447498f0a) (w 0x1e14387878b0926 0x1bb435886f716da 0x27cc3aa80e104da 0x1bb6070826d0dda))))) (q (q (q (q (w 0xde42d987a70e49 0x1bdc28b87490f4f 0x1e2a3a4c0e10dda 0x20063c287f9973a) (w 0x27ca376c6ed0e92 0x29fc37b4749856e 0x38607086ed0bb2 0x1cda376c52b0f15)) (q (w 0x238c24285ab01c2 0x12c09740e18e72 0x112e369844a890b 0xa922d5c5390ed5) (w 0x141c21448098ace 0x3843c948238522 0x1926186864881c3 0x22422aac6610aa9))) (q (q (w 0x198640c87fd156a 0x211405ac0b50e1d 0x11743fb47fd8152 0x1ff437e86e50926) (w 0x38c5ca80a9108a 0x2a41558331108a 0x21c2372c8e301c2 0x7943d047f78392)) (q (w 0x17d43cb47fd86d2 0x211637b875501ea 0x1e12438c04911f1 0x2a8c372c6e5108a) (w 0xde42d58630908b 0x275c28286c68b57 0x21f401d8069125e 0x17d4071878b0282)))) (q (q (q (w 0x1cdc1868493056e 0x22cc05485ab0eaa 0x1b9407088e30f0a 0x120c0054505908a) (w 0x238c1988103021a 0x1b9415880e10152 0x23ec2258b928b57 0x1b3432c869b149a)) (q (w 0x285c2a785bb0d9e 0x38c3b288010f4e 0x1d5418687d10a2e 0x1e5c39b84930842) (w 0x1b9428285ab0f0a 0xec1c6444b8f26 0x20b43aa438d825a 0x239c392450591c6))) (q (q (w 0xc045d68489092a 0x2f14238839d1786 0x16ae07a85d30b12 0x28cc37384c511cd) (w 0x2f1422985ab073a 0x174c2c484711072 0x2d605a86f688e3 0x238c070850508e2)) (q (w 0x174c35f44718896 0x238c5e884708a0b 0xcac5d7444b8896 0x2e0419a4471898a) (w 0x112e2258792898b 0x13b429785570d71 0x112e22587848b57 0x1afe0e483550bed))))))) (q (q (q (q (q (q (w 0x2b92273c3ef09cd 0xbe44c285b109e6 0x2482366c5d908f6 0x1b3405a46e58392) (w 0x238c22580e10152 0x1e4c471844b0e92 0x22445d340e18e72 0x1b362ad83728897)) (q (w 0x1cda39cc253041d 0x24fc39b47498a52 0x3862b980e08f4f 0x2a3e8c56b053d) (w 0x54c228480186d2 0xa9418085ba82a7 0x147c290856b0a9e 0x2274213835101c6))) (q (q (w 0x148624987b90fc2 0x20b608482ad0fa1 0x20e6448895f042d 0x1d12422c24b1715) (w 0x2b3414e487d8aea 0x168c2d3883903aa 0xa9c12f81b90a02 0x1d92459c17b05ee)) (q (w 0x1f3a460c6f700d6 0x1ebc09448f981d2 0x23ee5ad83328f5f 0x1e4c490cae50f09) (w 0x168400e8a1292bf 0x217c2c084f91286 0x3843b889858686 0x2f1a4ebc52f09da)))) (q (q (q (w 0x271c2dd8b0507be 0x18143f084931576 0x13c097860f0d3e 0xb0c128882e93eb) (w 0xb6410b8459135e 0x2e7c2d682250e1e 0x135458283df08a6 0x16245ea8b75138e)) (q (w 0x2dc44fa88db0f2e 0x181c30788430d3e 0x1d943aa804f025e 0x153c29784ed0b2a) (w 0x14bc4af89d7142e 0x1bdc3a287370f26 0x31c201883a844b 0x1e963d281288587))) (q (q (w 0x5c44afc01d083d 0x2dd43cb49c7869a 0x916249824493af 0x14b41e4c3c9025d) (w 0x1ab43ee49f5809e 0x21f411246ad8b12 0x28ce0f18216844b 0x2a7e276853110bd)) (q (w 0x2b362a2834909fd 0x1e4a11fc23f042d 0x8963aa822515c2 0x1a52565cacb15d1) (w 0x6ec0b84aef8a42 0x21f41124b0d89da 0x21164228aea844b 0x2c5e16e82e70c6d))))) (q (q (q (q (w 0x23ca591c7b9158d 0x12de2c485d5096e 0x2822063c0c70bc5 0x86419b45e381ea) (w 0x89210cc2e104e2 0xa451342718f8e 0x864313862103a2 0x181c42181ed0a06)) (q (w 0xc0c30686570f72 0x1ef41488ab70612 0x89407a82710c0a 0xb8624985e284e3) (w 0x1d2a181c30b10a5 0x4a430282e10ffe 0x1d1c29b8ae50e86 0x21f411280f504e2))) (q (q (w 0xaec358879284e3 0x21f413882250512 0x1bac2ba86f884e3 0x14dc15d42e184e2) (w 0x188614489f315ca 0x1b2c43f89110f41 0x1b3c2fd886d038a 0xb8431086f30c86)) (q (w 0x1ffa310c22504e2 0x12045e045378a6e 0x14dc2978b2e8d97 0x89431086fd0512) (w 0xe72112c27105c2 0xd2428f851d07a6 0x16342c5841d03b2 0x9c629984ed0aca)))) (q (q (q (w 0x1e4a170cb531015 0xd5c3d845378aea 0x1b3428f4357807e 0x251c18886aa8c43) (w 0x124c1ef8a1b1576 0x1b3629b87448d57 0xd5a375c0f31791 0x10040a7435781e6)) (q (w 0x1d520a7c4810b16 0x19d420f46f395c2 0x1bcc36646758586 0x1b345e987848de7) (w 0xe1c35584d68e87 0x1aae249866b0d36 0x74c13781ad11f5 0x17b435586570c56))) (q (q (w 0x2dc05685e50c3e 0x26cc0f182f2835b 0x1c940d685250a42 0x140c38780bb0eca) (w 0x1f843dc84930166 0x1cdc09380f301de 0x2ec33a41ad9646 0x79c05980a90e1e)) (q (w 0x6b60d685350a42 0x10641b483450d89 0x9be29a83910726 0x236422983dd0eca) (w 0x4b426a84d70076 0x124c34a86050152 0x8840054521835a 0x107c00b85690806)))))) (q (q (q (q (q (w 0x9be29a826f0832 0x1c45da856d1075 0x1c3c39286e1032e 0x114c1ee826f15fe) (w 0x38c07784d509ae 0x2a40d686950a42 0x8943aa84930166 0x6b63a186f30d9a)) (q (w 0x6b4137c0e10ee1 0x3d42fa8742835b 0xc1c4d241ad835a 0x17d619b83330a43) (w 0x216a0d6c1ad0e89 0x12dc37f462b8802 0x16245dd86ca8ceb 0x1ab455a86ca8d57))) (q (q (w 0x216a366c5890902 0x6b43cb46f38aae 0x174c36688be835b 0x174c35588be8d9b) (w 0x1c8418187508d57 0x285c2ac86ca8607 0xb6418185890ba6 0x1aac38784810b5a)) (q (w 0x6b42c485d30d9a 0x14dc11280b317a6 0x11d425b41ad84de 0x9be2b488a0844b) (w 0xbf20d6c1ad0e89 0x3e42f343038596 0x1c60cb807081f3 0x2c1426b82ed1301)))) (q (q (q (w 0x6b60d686f6896f 0x222355c92f0e6d 0xf3c1ce407780ee 0x100420b46cb8756) (w 0x2e9409446cd88da 0x1d1e05987ce8dff 0x55c16b47c781ea 0xb5e3de867882af)) (q (w 0xcb233cc4010add 0x2af2196c2110426 0x4ba41dc5890656 0x17f41c2463f8c7e) (w 0x206e40d8b2c8bfb 0xc0a2fbc1c90bed 0x100453b87f114ca 0x2f2a181c4751032))) (q (q (w 0xf3c53c87cd0fe2 0x12cc39d84e10346 0x7941b7852290a7 0x149c3b2487f8ab6) (w 0xc0c429839c917f 0x11d435688190607 0x236604a80de90a7 0x7ea479c5651535)) (q (w 0x29720fdc92f0da2 0x196c36646d188ea 0x13c4479465b8b16 0x13c623a8a230b5a) (w 0x216c4748a7b1535 0x13c457248f388ea 0x1bb6376876489e3 0x2d0a259c4b3172d))))) (q (q (q (q (w 0x14ac35f44a38946 0x23ee58b8b0e8d7f 0xf84488c46109b1 0x26ce12883349303) (w 0x27f247dc8fb0612 0x2c9c20c813d0806 0x1322504cb270fca 0x288e2c4825f0cf2)) (q (w 0x8ec1e3855506b9 0x16ec146889d0a12 0x124c563830d01fa 0x20bc173825481fb) (w 0x282211dc98f12fa 0x3f21e3c0cf0902 0x3f63de87b90fc2 0x1ad42bf81f11115))) (q (q (w 0x124c186897101fa 0x2c14176823a81fb 0x1aec32c869b09ae 0x124c3f089870d7a) (w 0x8ee18889b283e3 0x14263aa8afd0e49 0x1c3a2aac3011785 0x27d2445c745154a)) (q (w 0x25c637b876512e6 0xb4a4b9c1e70015 0x19bc4178b0f060a 0x135c582845907be) (w 0x1aec32c869b09aa 0x1adc2bf82530d7a 0x8c43d3876512da 0x2a944488a6d0e1e)))) (q (q (q (w 0x1cdc16c85750e8a 0x22f42aa839c8463 0xc16229846d08fa 0x1732118c2d90462) (w 0x2e1a2aac5891076 0x15d43a288910aba 0x1554236847d073a 0x8c424484950e4a)) (q (w 0x7bc19b42318f2e 0x1ad432c860f112e 0x23120f7c0f50d7a 0x1d243c584ed0ab2) (w 0x3d40f7857f0a4a 0x1004277841c83df 0x2dec264827b1446 0x7bc3aa83211256))) (q (q (w 0x1f742a2887d1122 0x1bdc39b84210d5a 0xc1416c87970462 0x191a0f7c2d90f2e) (w 0x153c3a483058392 0xcac5dd85cf0f16 0x1d5407a887d1122 0x122424a89d70e4a)) (q (w 0x1e5c11886f703de 0x14b435b41ef8e6e 0x19ba118c30d01fa 0x1a6c58282ed131e) (w 0x2d6c35a86bb0fc2 0x25b435b857f04a6 0x241c00544c98926 0x20ac24182a914e2)))))))) (q (q (q (q (q (q (q (w 0x24a2277c74504be 0x13b44668ac304f2 0x132429287490f16 0x2a94448825f0e1e) (w 0x8c43aa85750e8a 0x7be0f7873705b2 0x12242ba88e70e89 0x1a6c54784d50e4a)) (q (w 0x16b4229857f0d76 0x1e2a118c7970b12 0x14943a487a71472 0x1514236839d0462) (w 0x1e5c2c488110b5a 0x424588887c8463 0x20543aa816b0e4a 0x124c2bf86b50fc2))) (q (q (w 0x2a94160824482d7 0x7c4563870f01c6 0x1d540b5897106f2 0x15942c68815042e) (w 0x114c2d885ad0a8e 0x1cdc2be823b09aa 0x19640f782310926 0x1ad43f087b90d7a)) (q (w 0x5ae2bf86bb0d36 0x916070857509dd 0x162c466855b0739 0x2bba160c5ad1072) (w 0x167445787d512e6 0x6b450a82c108a6 0x228407e8755048a 0x13b427c8a9f0452)))) (q (q (q (w 0x1e9c296878b0686 0x8c40b585250e92 0xcc207ec1ef0e6e 0x5ae06a82a90212) (w 0xcd207ec0fd0f09 0x3e20f7c96d16ca 0x119207bc42701ee 0x10c4a540f98cda)) (q (w 0x916021842e8463 0x1d12160c7e1131d 0xf0416a42d385a6 0xb5624984d7131e) (w 0x1a543dc87e10b69 0xcda16ac49305aa 0x250a217c2e704a6 0x13261a18a6d164e))) (q (q (w 0x1992277c5310725 0x4b4055803d06b6 0x1ee450c84290252 0x1af430782310d6a) (w 0x9041ed435b872a 0xec1a88071011a 0x4a409684290152 0x1ad43dc86bd0c1e)) (q (w 0x13222aac3ed00fa 0xd0c27684f90b42 0x132629287a70f16 0x1d1441582a91135) (w 0x27ec0e981ab035e 0x188c07b8001008e 0x1d5439b866f0ce2 0xf7c24a87b901c2))))) (q (q (q (q (w 0xb5c5478a0708b2 0x260435a86bd0c5a 0x62bf86bb0d36 0x19bc47d857505a5) (w 0x1af432c80478e6e 0x135422c80f79302 0x1aec34d84d707be 0x3f42be85dd0afe)) (q (w 0x1a6c07b42d389a2 0x122c248857f0d76 0x5ac43e40f785a6 0x1cac33788fb0eb6) (w 0x124424580f70f6a 0x196421082d30926 0x1aec34d89810d7a 0x1352000c0010afe))) (q (q (w 0x1d9207bc48b08b2 0x27f41c540018002 0xf74593842506a2 0x1ee426a84d708a6) (w 0xd0c35d869b0d6a 0x29b443e416b94e2 0xe2c0b7886485a7 0x1a40cd807d0032)) (q (w 0xf7402383e30dc2 0x114c23e84d9073a 0x1af432c872505a6 0x1a6c07b86b50f72) (w 0x12441a186cd0d76 0x15fc000816b092a 0x134407e857d0bba 0x1e40f380388003)))) (q (q (q (w 0x1cc005839d00a6 0x248c3ea815d00de 0x6607181a1019e 0x1fcc26381e50015) (w 0x84410a807f0296 0x13b400c807102ee 0x109c1a8878b01c6 0x1b8421e84250f3e)) (q (w 0xf741f283df0d1a 0x165426a84d7160a 0x1ad43dc80e10842 0x1d942c486bb0d36) (w 0x6638780cf0902 0x1ec26387e30321 0xf9437080710656 0xe60ca817507ba))) (q (q (w 0xd540388afb0f15 0xe9c026837f0dc2 0xe426c80f9070e 0x124424584950e4a) (w 0x120406780190912 0x16243b287370e1e 0x134407e80e10b2a 0x15fc35d869b0cd6)) (q (w 0x15d43a040198002 0x15f400c85dc8073 0xf1a00cc4d101fa 0x1254392870f032a) (w 0x15fc000801902d6 0xf7c1188a1a8003 0x183c3b287370dee 0x3dc35a87b90d7a)))))) (q (q (q (q (q (w 0x1aec34d8b0509ae 0x286446840198afe 0x2d3c023c39512fa 0x183c39b86f70462) (w 0x2c1426b80f70d7a 0x1aec34d86b50f72 0x400c83790afe 0xe5450c812c8033)) (q (w 0x1bdc4c0804f0462 0x1af430787650e6e 0x124435d869b01ee 0xd44211838c80df) (w 0x1e61ad857e80e3 0x22442d784f312f1 0x1d14200839d08e2 0x4a4054857515be))) (q (q (w 0x1bdc1a1842300e2 0x17742c484950e4a 0x1c626880fd0afa 0x14443a281c516cd) (w 0x38c0ff854f0aea 0x1c451384290eaa 0x122435a86a10f72 0x17742c484950e4a)) (q (w 0xe7c35e860f0afa 0x1e423084d907ba 0x1bc1bc87370dee 0x124426880fd0002) (w 0x1aec34d80f70032 0xec1c540718afe 0x183c1a88423025a 0x2aa203dc6f70686)))) (q (q (q (w 0x38c0e281930fd6 0x7fc2a78a210a22 0x1ec2fb87550652 0x1c4236839d00fa) (w 0x57c35a86a10d7a 0x162424a87250912 0xf741cf857d0bba 0x118426c83e30dc2)) (q (w 0xde439b86f700f2 0x1aec34d80f70922 0x400c857f00de 0x54a038c4d101fa) (w 0xe7410b85a10802 0x2bec1b081bd09f2 0x13b454f8531035a 0x1e41cf80710f16))) (q (q (w 0x1cdc37b87250b12 0x1bc1bc83430bba 0x642448491092a 0x426880fd0afa) (w 0x15fc35d869b01ee 0x1be49783368033 0xefc51f807305b2 0x11c41ce885b0a8a)) (q (w 0x1c9407a875505e6 0x1a3421e849f084e 0x1c3c37b8589169e 0x3842ca87370bba) (w 0x196426880fd0afa 0x2c1400c80010d7a 0x135422986b50f72 0x1aec34d84d707ba))))) (q (q (q (q (w 0x26d420f40718afe 0x27d409680a90846 0x1af43078765009e 0x1bdc2bf86bb0cd6) (w 0x95c0088ad280e7 0x19ec26c83e7008e 0x1552008c62f01f2 0x183c46886e1032e)) (q (w 0x11c417940478d7a 0xe7402380f50eaa 0x1cc1bc8011073e 0x1c942c48481029e) (w 0x16542ee870f0dee 0x183c268857d01c2 0x1aec34d86bd0c5a 0x122c24884890afe))) (q (q (w 0x640388737092a 0x626880fd0002 0x1322008c54f0c65 0x426880fd0e92) (w 0x15bc13b8ade8033 0x13e41b085a110ea 0x13b454f81ad1142 0x17743c583430b12)) (q (w 0x15f400c87490f4e 0x429284d101fa 0x6618e85ba8003 0x112a023c19b04b5) (w 0x1d1441580718566 0x66c12d857500e7 0x50203cc0670e4a 0x2c9c1598711020e)))) (q (q (q (w 0x23043b287451056 0x384392807b824a 0x1f626a84530002 0x1c1415680670275) (w 0x1b62033c74d0db6 0x504156883f0342 0x38c033806b027a 0x1b82033c1ed084e)) (q (w 0xf741f282d700f2 0x1ad400080e109ae 0x1e62bf86bb0d36 0x1d543cf82e10f15) (w 0x42bf86b50f72 0x14f41c9407980f2 0x1f203fc34300d6 0x1a6c35a82d70aea))) (q (q (w 0x1f603c857f0d76 0x2c1718b590d81 0x3f606980c3104a 0x38407e8aad0071) (w 0x1fc3a686bd0cb2 0x1a6c26b807d07ba 0x42bf80790d76 0x33c57f80668073)) (q (w 0xe41ee807f0e0a 0x1ad43dc800109ae 0x1e42bf86bb0d36 0x20ac556403980fa) (w 0x1c2033c7550e8a 0x15fa038c71701aa 0xd5443d407993de 0x2bec5c2878b1126))))))) (q (q (q (q (q (q (w 0x20ac03981b90566 0x19ac2c480e10e8a 0x15d42bf86bb0e4a 0xe424a84890512) (w 0x207c023407d8002 0xf943a280730dc2 0x1f43cb404787ba 0x3842ba8725008e)) (q (w 0xe424a84930002 0x1c412f894c808f 0x7b439687190e2e 0x125424480010aea) (w 0x2a038c0470072 0x17441a6824103ae 0x112c5c2832b1126 0x1cfc41381b9099e))) (q (q (w 0x1f60f6872d0b12 0x7743ea82650299 0x2cdc416829f108e 0x1f4194810903fe) (w 0x162403885750e5a 0x122400081ed01c2 0x2ab2038c0470072 0x1d6c2ba874b1052)) (q (w 0x4070804700e2 0xe72023c0390926 0x1cc236847d08e2 0x384392858900f6) (w 0x11c01c84950002 0xe424987970aea 0x2dc05685ee8073 0x135c1bd842a808f)))) (q (q (q (w 0x260a038c981163e 0x2c1421583c108b2 0x2442039c4d709aa 0x1440398b1f07c6) (w 0x179c2f285ff00e2 0x107a006c00d0156 0x36c240864d0f92 0x36c17c881680a3)) (q (w 0xe601c86f680e3 0x32028c2f900a1 0x1ee400081ed0b2a 0x4b435d869b0d6a) (w 0x362bf86bd0c1e 0x343a280510e1d 0x4a409685fb004e 0x3d42bf86bd0c1e))) (q (q (w 0x3600085750072 0x7441ae86630c45 0xbdc4f48890804f 0x20ca028c25f054e) (w 0x194005407396fe 0x8d40f7406580b6 0x196407b81f10cde 0x2c1435a87e10d7a)) (q (w 0xb542bf86bb0d36 0x1d541948b5480f7 0x109c07180ef0e4a 0x21f42bf86b50f72) (w 0x1f601c8001001a 0x1ec3a680710e05 0x114c006875b13f6 0x1ad435d869b09aa))))) (q (q (q (q (w 0x443e807d0afe 0xc04423889080e3 0x5ec15382d90d6e 0x23c4071807100f7) (w 0x217a038c87d0002 0x343aa407d8a7a 0x6cc46a86b281ef 0x14455588d70152)) (q (w 0x3dc028c2a704be 0x21f42bf86bd0c1e 0x2dfa07ec0390002 0x283c03d4107958a) (w 0x3f4395875b0106 0x421080710926 0x23c2006c87d001a 0x1c63c5883701c6))) (q (q (w 0x15fc35e860f00a1 0x3dc006807080a3 0x20da038c00110fa 0x1443958791141e) (w 0x3dc04180710926 0x21f401c80010842 0x20041c7400d801a 0x2c340358a710686)) (q (w 0xc2401480268073 0x1ef414782910852 0x141c21540278f72 0x1352014c7b9112e) (w 0x181434a8129112a 0xa607a802900a3 0x18143de87b91045 0x239c2d1828480e3)))) (q (q (q (w 0x4a43cb807b8152 0x125439280710926 0xd0c28080290912 0x3d42b4856b0a4a) (w 0x6e403e823d0dee 0xa60068001117e 0x14607a85e300a1 0x1e42013c0270c09)) (q (w 0x9c249812900f6 0x122424884950e46 0x1bdc07a802900a2 0x14042b58569047a) (w 0x22fc293834300fa 0x6e4006852503da 0x2e8410540278002 0xa637b82b3099e))) (q (q (w 0x1f242b740518a4a 0x162452282f104c2 0x144573879700e3 0x62c2768b0d15ae) (w 0x342928001004e 0x259a013c87d0eaa 0xe3c1e5839d04de 0xd0c035807f0d9a)) (q (w 0x149445f86f700d7 0xd0c459887c80f7 0x342928001117e 0xc8442240f7804e) (w 0xe40dc81ac81fb 0x3f43604039953e 0xdcc01a8837035a 0x13b41e98b990072)))))) (q (q (q (q (q (w 0x9c07b8aeb1016 0x1084000800d0a4a 0x3618686b68003 0x2cfa013c3550f45) (w 0x19741f4833d04ae 0xe8431a86710cfa 0x128424e8383070a 0xcdc4b585208073)) (q (w 0x183c32c812f0d6e 0x4a207bc57f0d7a 0x26944b585ed01d2 0x196435b8337060e) (w 0x3f62bf86bd0c1e 0x1e7a084c5ed162d 0x43c240398072 0x2a742a288528277))) (q (q (w 0x2c0401c87968297 0x3843a287550e4a 0xaa43aa403986aa 0x15b459d84f71542) (w 0x1fc43ec879702e6 0x38437b882b0296 0x15fc39b826d08ea 0xcf450c865e8297)) (q (w 0x1c3c0a6c231025a 0x13c013898d0742 0x183c335814b0e6e 0xd542bf86bd0d76) (w 0x21f43b28aa501c2 0x28ea0a5c13b0f4e 0xaa45c7414f81a6 0x1c9437b887d01aa)))) (q (q (q (w 0x36c0b941538eaa 0xe8401c814d0e1e 0x13c013898d0672 0xd5400080e102a6) (w 0x1ee435e862d0c1e 0x2cec56486bb0cd6 0x175435a87370f2e 0x52c3b287a70afe)) (q (w 0x25ac58b40278276 0x9e013878a8073 0x20aa0a5c40111b9 0x284c07086f70aea) (w 0x4ec23a8027029b 0xe741f5872482a7 0x15fc35e860f177e 0x1d242d4854502a6))) (q (q (w 0x287c2b283430d9a 0x4ec23a8a130152 0x20a437e4153804e 0x53623a814c82bb) (w 0x7840b5c1190549 0x2d84179800b064a 0x3a408480fc82df 0x1c3c09482310476)) (q (w 0x1c9459d875502de 0x2efc5b186590f2e 0x5342bf86bd0c1e 0x100c05481530baa) (w 0x287c50985650ada 0x1d2439b813b08ea 0x16da013c78b004e 0x3d41868a4116d2))))) (q (q (q (q (w 0x1ad43f086bd0bf6 0x4e009838281fb 0x2a084c1a516a1 0x2c6c06481b3020e) (w 0x20c35b82d91556 0x1d543a28725054e 0x1ae29e806a820f 0x11d440c85d50605)) (q (w 0x53654e85470a8a 0x6e40a9c2b315a9 0x5760ae874b1272 0x20ac28482b31719) (w 0xa2457a80e30e8a 0x6e40a987f082df 0x5ba0a9c741104a 0x19c2bf86b50f72))) (q (q (w 0x1ac0a6815d02a6 0x11d403d857501c2 0x1f2033c0270276 0x1bda035ca1f0ad2) (w 0x6e4035406780ce 0x2dcc2a2869c80d7 0x11d43cb8a9d0baa 0x1ee407a8af480f7)) (q (w 0x17944b588b0829b 0x1ea0a9c61f0c46 0x15fc35a813b029a 0x1d94035874480f7) (w 0x1ae09d847500f6 0x20c15380731559 0x1d5439287450602 0x1ac49980fd020e)))) (q (q (q (w 0x19c013857f0aea 0x194559839280cf 0xd0c50f86cd0806 0x11d40338525117e) (w 0x9e3c580270276 0x4b2032c30d1571 0x2ed2033c0f701e6 0x1cf2035c715141e)) (q (w 0x1c4a039c715044a 0x17b4587407b8cea 0x4a405580b11212 0x11d43ce807300f6) (w 0xb6440c879680e7 0x183c32c847500e6 0x1ce286857f0d7a 0x1cbc39e85d50cc1))) (q (q (w 0x20e3418b0280f7 0x38c3928bb5157d 0x2dac02789f5025a 0x22c42f640f78106) (w 0x183c03340fd92d6 0x5aa033c57f0d7a 0x168c469410783ce 0x15b451e85ae829b)) (q (w 0x13dc142415d8ace 0x2f20b7c5af02d7 0x54c5da81d31122 0x4b405580e301e6) (w 0x183c281857d13ea 0x14b42bf86bd0c5a 0xa0205ec25f009e 0x13fa0a9c97902ba)))))))))) (q (q (q (w 0x43a1415d869a 0x21fc4484001804e 0xd3442d816f0016 0x15942b684030802) (w 0x13b406a87f102e6 0x34039417588ea 0xafc37480f50f4e 0x9c0ba857d0512)) (q (w 0x1c3a0bbc13b0002 0x3d4039819180ce 0x1e9c0bb86f7009e 0x15f414482bf0a1a) (w 0x4ec000802702ea 0xa2415f815305b2 0x40ba84750afa 0x1bda039c0270276))) (q (q (w 0x9c09d800102ea 0x894033875a82a7 0xb6401387190e06 0x3da033c00105f2) (w 0x20c033825f0322 0x183c39b8153009e 0x9c3d3857f0d7a 0x417c82d900e6)) (q (w 0x7040ae40678276 0x24cc12f806a81ef 0x1ae374807b0e5e 0x283c3ea899b0015) (w 0x85c38a858d063e 0x1cbc035893304be 0x9c27686e900f6 0x6b88ea)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139527815793680471),(1,25389988096791959782440966),(6,572023680109346871),(8,1148555358832025663),(9,99135754459968181027012613),(12,14093884489946221633567),(13,98967322140813),(19,1139537163857109079),(20,9335097435927727865880),(25,8560329705973257265287),(28,2250709958520020836358),(35,1842001386330562566),(40,9334867745747178954776),(47,62871559003799854209179781),(50,1860056470931300377),(51,5131977052633872795933191927685193),(53,2821350557138719601835185474046672829789159464),(55,175931524612137),(56,42374274389747919354812997440434962601),(57,5131977052633097942595257890316343),(59,62870046294216368882516103),(60,23690420328),(62,1017930627264356516),(63,959381083329470617),(64,67103020661321796974485639),(65,10331077449034330529817),(71,62870636590030026458628232),(72,25389360799404313821626372),(75,108312298430598),(81,100067639189659),(82,117661972979867),(83,7932901679850289528979),(87,1842018978516606982),(90,85772108210197),(93,1139532205316579349),(94,1551058358795873348317430186617201401003808416778554679321),(99,66498779238544706425299091),(101,9187550532977523703905),(112,16979255381),(123,1062973771169046661),(124,37480131907821365579317276),(126,122414069741441198682423302),(127,25993897505195122300600324),(131,8523251546600273862791),(132,8302034753246343700625),(141,8523395679382683246727),(152,562980193548156959),(157,1139533865322225751),(165,9408830389920711565469),(166,77682819007700592556933288),(167,574468561313719730156464185493),(169,1139527811833978904),(171,5071142200200959281524266887250066),(173,77077323026173159754268826),(177,29319587378408007435190284),(179,837758051981418645),(181,8744644003431160627348),(183,626473225859583038347411865748),(184,1044959372659425413),(185,1139534415078654100),(186,9335092956520309498009),(189,103366375415977),(191,14130629332913430413334),(195,4685909874125201203225),(196,124258908332187),(197,127006747828393),(198,122060220457095),(199,8560307180826013089926),(214,1139537711398584407),(216,732948758678933967724783665156),(229,13208337187765825708079),(231,886453928013460628651850924038),(236,1040433780048076967),(250,138004615635100),(253,89467890033738357926076452),(257,824246153117745284),(263,37478951172067865758367772),(268,1441321209106374676),(272,1044962122310688903),(280,1261030437598470149),(284,1648378493358686257),(285,175930383654953),(287,105015844151468),(290,1261037035473543173),(292,11437553330685045162015),(298,175925887344657),(312,626473528496969908161036492948),(319,2031701),(325,279253416688271382),(352,1860180168674123855),(353,139102516387987),(354,1396149423549374502),(359,1017926228882333860),(370,140204444549345),(374,1585336894333083677),(375,103915996954781),(377,76473782453554685089669277),(381,194072325898302),(386,4058752127205888040982),(395,1720444882952609823),(400,140200551833772),(406,105015575683230),(407,72241841050081336164081814),(408,9371774752393350267028),(416,1139523419156750481),(427,423386198627786759),(438,999917328669073543),(458,224306412503116),(468,126034501605920164077404172),(481,1612345848116158543),(482,13209454081026391023695),(484,544992731194359816),(490,136901614051380),(493,71939277553794800009076881),(505,619038331847659695132846284983),(508,8560307186876347433160),(534,103367843486942513972305945),(535,175924880678941),(550,8560329705973861367943),(554,1837521980522930254),(565,123709890871453),(577,100617461899397),(578,1261048029516038161),(583,1585320401323122719),(588,1585320400517718047),(593,4685864846374794895368),(594,38084668604606074516504606),(601,1148557008704381135),(603,119696643221686665119080477),(610,1819630175009505324),(613,1144037465621446814),(627,77379554490089513927573649),(631,1040445876622360712),(632,9445872513349314060476),(642,77078356174452272410312885),(646,1139527816062607517),(651,69824827285535),(652,99516876472454),(659,126451958227017),(667,2031669),(687,9445881522747927412910),(725,140204444541135),(735,1157563659545469103),(741,4848070369274782622717381442863238),(752,213856219611140),(754,216055242866692),(755,218254266122244),(756,3579091739243838603272),(757,213858904293420),(758,222652312633348),(759,224851335888900),(760,7748447747163028619411),(761,1878051627853185044),(762,1819630179841441833),(764,3579091736498750930966),(765,3547447),(766,31435023117833409453539336),(768,990909030104211613),(769,572010485298987070),(772,3449113),(774,3514649),(775,3547417),(777,3350811),(779,3416349),(781,3547423),(784,4848070369274782622717380973084806),(786,163286000001062),(787,217707194990636),(788,3481897),(789,117112150016197),(790,3547433),(792,136904768397465),(795,222105241501740),(796,224854020571180),(798,1480737233094692327419541605974025),(799,2213847999418284015624),(800,3449141),(801,1720444883154165815),(802,123159530176565),(804,4685864838128055009300),(805,828762948898234525),(806,1139527817807437981),(807,4422080338314117699579800034803847),(812,3547457),(813,9445872504552885543125),(819,31435650401713008532815880),(820,3481929),(821,3514697),(823,222657145061452),(824,217709342736460),(825,3318109),(827,138548934582325),(828,1126024166355148978),(831,1121499673590669476),(832,120960709206164),(834,138553498271797),(836,4685936918815998140441),(838,307037240588872628475169177628),(839,3800421132488084480022),(840,1153058409375260853),(841,572008833883758614),(844,31435650401713008532832264),(845,3514721),(848,3383655),(849,3481959),(852,118211795779732),(853,11275468849),(856,16711999672),(857,9408668240540568223894),(859,66527433310268),(860,9408961004756541432034),(863,3800421132487614603289),(865,3121433),(866,117112149426308),(867,572017632124321840),(868,247718872306884616),(869,131406270963909),(870,139102919499972),(872,9445872513349314060436),(873,725163654659670032),(875,108312969494662),(881,4685720713594532995080),(882,31133049917342388060495894),(885,1261055727171215367),(886,126457259827241),(889,9408915964911037358277),(895,247718871904206868),(896,7379409246058533036055),(904,8117526758668903694468),(920,120960574455941),(924,307027568001579957941950554140),(925,1153045214430617760),(931,3468379728163981434902),(935,139650795937950),(940,1135007172124975158),(960,9482775003198496850098),(967,1135033560404377661),(975,1540287703718486089),(976,136904701427878),(978,194065480204308),(979,109962438058089),(980,855785096552554646),(981,140754199961781),(982,110511187443849),(983,3468379737509561810964),(984,3468379737509561810952),(985,31133418915280303409061913),(987,1148536116574019782),(988,3383639),(989,31133308234815862091358230),(990,3383607),(991,2547993),(992,154485544902678),(993,279253415144636436),(994,1071984270166614182),(995,3468379729265103708185),(997,846777897163571333),(998,1153061708313116883),(999,423386195406536724),(1000,1022421581367271574),(1001,959353042293014660),(1002,1126024165952250003),(1003,138003474981012),(1004,9445872506202152935572),(1005,3579051193653321211926),(1007,1148536116774953113),(1008,3383679),(1010,87421443301508),(1011,139652204838965),(1012,968391031363379333),(1014,1148557009912430812),(1015,66497856833787026402869393),(1017,77077544414117043620905126),(1018,1148557009912299708),(1019,572013781551865897),(1020,69517920537732897281859625),(1021,4685968444013859700798),(1022,1121523314298577031),(1023,140204713124072),(1024,1040442028197036164),(1025,9408668240540568117398),(1026,3416405),(1027,1062973770363863209),(1028,1130507972356915350),(1030,436900847075950640),(1031,1013427028241260745),(1033,1013428127148531847),(1034,210015244501047),(1037,1445712109395959849),(1038,69822679744550),(1040,1013428127752904902),(1047,3320765255823988736044),(1048,959370087072440467),(1050,968384434159108228),(1054,121510330744989),(1056,9187518998432269648040),(1057,3416373),(1060,1148557009912398008),(1061,9335052421375286984858),(1062,123709756727494),(1063,118207768879236),(1064,100615582834820),(1066,136904768413849),(1067,8707908162161353261224),(1068,117110136283270),(1069,119861063303365),(1070,118210789040275),(1072,117112082866324),(1073,117108257235078),(1074,7416307274094698725521),(1075,118209782145156),(1076,1148557009174143198),(1077,990911779084845262),(1078,170432825581606),(1079,27649359932),(1080,2287612460463764455441),(1081,3837202016899514548232),(1083,83023128215684),(1084,139104932864201),(1087,1040455772629491847),(1088,623989487689469876103349305497),(1089,175930383663135),(1090,1153061709319880926),(1091,176480139534374),(1092,279245718563225617),(1093,1153060607122374684),(1094,3579051193653321211912),(1095,1135034664614461636),(1096,139100905971886),(1100,9298203972522273767557),(1101,828762948898160788),(1102,1540300898059345990),(1103,1139531116677685405),(1104,1139538264241840329),(1105,175930383720496),(1106,8560329705975069728903),(1107,1044959372391325892),(1108,69825498578975),(1109,6789226077373397647508),(1110,9408654724793481027741),(1114,7010591510958058078358),(1115,16711753912),(1116,1139534965237235890),(1117,7342632904285098229892),(1118,436900847075967036),(1119,126457259958377),(1121,139654017376430),(1123,140204578291884),(1124,38387490413869084560539692),(1125,257515709381291302889053274120),(1126,1071984270166646959),(1127,153941761531912),(1131,846777897297813668),(1132,6641530511650326749316),(1133,141303955308668),(1135,136904701452472),(1136,11437553313091718209561),(1137,1474645),(1138,828754151395762311),(1140,139104127500494),(1141,6789217068524942598277),(1142,828761849185280148),(1143,9334881263145278742681),(1145,9445872500154704765134),(1146,138552693194873),(1147,117661166788679),(1148,423386195406520339),(1149,1819630175009447965),(1150,136904768413877),(1151,756683907134595081),(1152,154487894016080),(1153,1121500773102297238),(1154,1139538264241578148),(1155,6789226075723727536263),(1156,1261038134985170951),(1157,2287643984011888607240),(1158,2629913),(1159,959382182505652377),(1161,1022420481855627428),(1162,1022418282630906004),(1163,139103053717710),(1164,968391031027835033),(1165,122060220833942),(1166,8744680027829260558468),(1167,1017921279804940452),(1168,139104932921440),(1169,100066162040855),(1170,1135011021691650204),(1171,828761849185075333),(1172,1076461478293684399),(1173,77380661434328480975610037),(1174,828762948898250902),(1175,9664077865),(1176,77681785940469776760602760),(1177,69824827088921),(1178,954848893111279751),(1179,1121500773102297223),(1180,1139534415078768788),(1181,959382179284066437),(1182,1135017067729715261),(1183,109959283810345),(1184,1153061709319749822),(1186,1787959290313760772),(1187,1720444883154198590),(1188,138003139313814),(1191,968373436358566035),(1192,572010485097603134),(1193,1396149973036507155),(1194,13208337187766832390185),(1195,1585336894333083733),(1196,9445881522746920779935),(1197,1585320401255964703),(1198,1261054626988498963),(1199,990909029164556421),(1200,7674777890300112208007),(1201,1148557009912176828),(1202,1148536116574019785),(1203,1139527817807634633),(1204,572010484359102495),(1205,1823973793681547270),(1206,66527433293872),(1207,1261048030589820950),(1210,968387732626989206),(1211,210015244132399),(1212,74960337607122626161082516),(1213,3542180230654153293840),(1214,3320778767723590647824),(1215,9445881522747390484639),(1216,1585320400316342301),(1217,2515249074903823188992562502352900),(1218,626472924070980610593578713256),(1220,8781695141208057897161),(1221,990910129817288852),(1222,99135754491495030974652441),(1223,1720568580225638479),(1224,175930384293947),(1225,990910129817165981),(1226,175930249535519),(1227,10920940888539839766533),(1228,13909313446075121041416),(1230,8117535783463230546077),(1231,1396146123605008409),(1232,76170591758968490734878868),(1233,194065480204296),(1234,222105241526313),(1235,968389382095954055),(1236,25703202876),(1237,999917329072046230),(1238,227057674731575),(1239,2693494877130267500564),(1240,34088887443478),(1243,238052790689814),(1244,69825498415135),(1245,1824027674583752780),(1246,1265545583842869270),(1247,1783495277937418316),(1248,1148557009912430780),(1249,1148557009912316094),(1250,999917328869679127),(1251,1044959373129588869),(1252,1040449725516660871),(1253,981902929958609095),(1254,8560257638483815964807),(1255,8560221605838304977032),(1256,70126220951332925597876358),(1257,3800308532600855928854),(1258,959382182505652371),(1260,9445881521098660233422),(1261,1144052860663341242),(1262,1040453574142902404),(1263,572017632325533727),(1264,7895918079571503816727),(1265,139654017458350),(1266,170427993546777),(1267,122060220809287),(1269,140202431144134),(1270,1076486768202145926),(1272,1585320401457192977),(1273,139104932864184),(1274,544975689837912084),(1275,999917328870596761),(1276,6789217058628868120709),(1277,1860043277261791305),(1279,69521167673658758919274630),(1280,1035946125218201747),(1281,828749752879423623),(1282,828750302635262087),(1285,136905037242564),(1286,824246153117843588),(1288,118211795796118),(1289,120960574890132),(1290,1044959371854258309),(1291,136905171460193),(1294,120960709206212),(1295,120960574963913),(1298,968391031162069127),(1300,137454457340082),(1301,120960574963845),(1302,7268863942938726662278),(1303,314466089565865014876189204505),(1304,17181909193),(1305,1040433780786299047),(1306,990909029500035205),(1307,1148557009174118590),(1309,8560239617486827618436),(1311,9335178530960543547549),(1313,118211594543254),(1315,140754200355017),(1316,117112082899092),(1317,1148544913002610895),(1318,175926021529617),(1319,210015244632119),(1320,17181909223),(1321,122060220809351),(1322,122060220833927),(1323,76775349875234927529214087),(1324,9445872500154972758173),(1325,140754200404165),(1327,16711614633),(1328,118211795820692),(1329,1139528917520589001),(1330,1139527817807241369),(1331,1139528917520195737),(1332,138003609215111),(1333,8302034753246612496544),(1334,990909029500231833),(1335,16913375373),(1336,117111478493331),(1337,222105442885678),(1338,1139534415481462938),(1342,1153060607123661005),(1343,140754199945369),(1344,138554371571901),(1345,122060489285767),(1346,136904701313193),(1347,1067470223434088596),(1348,990910129816969369),(1349,1044952225498603718),(1350,9445881521098123239623),(1352,69521425950599287018160262),(1353,990910129817165977),(1354,120960709206217),(1355,122060489285782),(1356,140204713124024),(1359,127007888842916),(1360,7859141737249454194841),(1361,136902688039065),(1362,1153060607123431581),(1363,8707881124070914588813),(1366,100617462030484),(1367,139654017433777),(1368,959366236768223379),(1369,123709689569481),(1374,9445872513898734149806),(1376,837771247731761301),(1378,105015642783903),(1381,69824827326495),(1382,1139534964834541732),(1383,544992731194376212),(1384,1265568125979009046),(1385,1261030437329993745),(1386,950360688592978068),(1387,1139538264241643693),(1388,1116994424628510761),(1389,8560307180278673342613),(1390,9371990951566763212966),(1393,1139547610023387289),(1394,139104932921569),(1396,175930383761439),(1398,1139534415213011092),(1400,1148557008368713906),(1401,1540282755445891091),(1403,990909030104211590),(1404,79171347423305),(1407,109957673000977),(1409,1261055726500126728),(1411,16711606441),(1412,126452360929359),(1413,14093884489946423287870),(1414,1044962121438535813),(1416,824258249356419222),(1417,999917329071923353),(1418,67103316016415098771914884),(1419,222105442828317),(1420,103915929854108),(1422,8560329705974398263431),(1424,136904701288601),(1426,170978085101599),(1427,990909029500002437),(1428,1071984270166999175),(1430,1396172513494884393),(1432,8486502191235465855176),(1433,1139534415213011140),(1434,1139534415213011077),(1436,224854221955118),(1438,4612091385279905505326),(1440,140754199961753),(1442,1035941177416278183),(1443,4685896380920115945497),(1444,1261038133911388179),(1445,1720444883556900943),(1446,2140043011473245519876),(1451,1585320400853270605),(1453,222109872152620),(1454,4685909896117984157740),(1455,7268845915344198598789),(1462,1139511323186667673),(1463,8560329705973257527431),(1470,716156463525970052),(1472,222105577119788),(1473,828750302635261975),(1476,75564874335436931207626906),(1480,810742502202318983),(1484,1139538264241578153),(1485,99517816225964),(1486,38387195238940657974698025),(1489,8560307180278673342596),(1492,136901546721376),(1496,70126184003803232857030790),(1497,76170886942901916948562052),(1500,140204713124041),(1502,9187302795410767290504),(1505,1153061709319626942),(1506,1153060609606656157),(1509,860291444757594268),(1510,5132024102214232180264296217116804),(1511,5132024102214232180264296217116819),(1513,139104932913377),(1514,1148545463831945391)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608213,get4 s2608213 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608213 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3c15280c71419 0x97c05e8ac5033e 0x7dc0e287550e4a 0x7ec37b804f1606) (w 0x1af4307862d00d6 0x6ac0de81c10afe 0x1cc03389790f4e 0x40ba84750afa)) (q (w 0x1cda033c0270276 0x19c054815313ea 0x77c22640678eca 0x100c200800b10b6) (w 0x2c34276893902e6 0x81a035c0d50a66 0x85c11087c50482 0x3437e407383b2))) (q (q (w 0x21ba028c2d900a2 0x1443cb830d00ca 0x2a028c75505b2 0x196131826100e6) (w 0x2ab4138805102dd 0x4ec038806b08ea 0x40dc818b00ca 0x19c2998b0d1732)) (q (w 0x15ba028c02709da 0x6e403284fb0b3e 0x19627685331732 0xa407a86490f2d) (w 0x5ec3aa80a90a66 0x1c4028841500ca 0x13b40c58b99161a 0x9c03380010a66)))) (q (q (q (w 0x2acc1b483888053 0x284c36680c90016 0x40e0813b08ea 0xa454f83430a62) (w 0x17ac31d4001804e 0x27ec302402784b2 0x146183882e8053 0x4fc02ec05d16f9)) (q (w 0x66c5018863028a 0x19e06e892680cb 0x24ac33f84f31381 0xffc219406b8d22) (w 0x1ce2bc879480e3 0x53c20b407b87aa 0x97c15040bd883e 0x146c01b81e8818f))) (q (q (w 0x5a40aa413b8a3a 0x16b40c2809d0596 0xe641cd83fa829f 0x2a5a0a9c469143e) (w 0x13942c58a75029e 0x10040a9414f88d2 0x1df20aac77302a7 0x13840aa80e1029e)) (q (w 0x55623484e5033e 0xe641cd8a3107f5 0x13940cf84e102aa 0x43b8415588d2) (w 0x61454b415d81c2 0x5540ae876d14ea 0x5520aec46909ca 0x67c0a9815d0ae6))))) (q (q (q (q (w 0x54e23484e509c2 0x1dea0aac29b0a39 0x59a0a7c0e1029e 0x100449c84510596) (w 0x16b43b884690b16 0x54c23484e50b16 0x27141c2414f829e 0x1aec307866b025a)) (q (w 0xd7c21941538d7a 0x28cc291415d895a 0xf2c1ce416789da 0x5be53e83fa82d3) (w 0x268a0a7c4a7029d 0x111c2664175809e 0x103a0bbc439086e 0x183c05c812f001e))) (q (q (w 0x3e34b88050d3e 0x146a0a5c46f0295 0x26c20c2c55706d6 0x15e43cc418b861a) (w 0x13b4297851a8323 0x18c5be86d48327 0x17436d406980d2 0x4fc50280690e36)) (q (w 0x24540b8405d828a 0x115c1ca40698382 0x746119828c8357 0x13f20e9c2e31371) (w 0x27ec34a41d78a5e 0x48e04a812283b3 0x22aa0f0c49d0f3d 0x4b409780e30152)))) (q (q (q (w 0x2cc568812883df 0x12fc25c839c83e3 0x7ee2e9855e83ef 0x14420ffc47914d5) (w 0x279a0e6c1cd06b2 0x28dc2ef42078912 0xc542db420b8b9e 0x8ce23b841e844b)) (q (w 0x1e8428e82e51185 0x163c4ec42358a5e 0x90623384e4847b 0x158212dc4771325) (w 0x98628f851b048e 0x2a12132c53513a1 0x24a40b3426f856a 0x87610e891e84e3))) (q (q (w 0x20625a819d0101 0x294a13bc4ad14a5 0x113c1ce4291894e 0xab6276836b0ade) (w 0x70407b8a8112f1 0x13fa15fc4ed155a 0x6220fac27903ea 0x19e2165cab10806)) (q (w 0x229c44742d38b1e 0x42b886fa85ab 0xb86069841a85af 0x106a056c0ad0bc9) (w 0x296c3ec430389ea 0x117c26c4309883e 0x844af431587c2 0x21841a18a3a8043)))))) (q (q (q (q (q (w 0xcf625d8a96863b 0x34c00a89310041 0xd6e260885a86b3 0x203c233815d0739) (w 0xf4442d435d87fe 0xffc4ee84370886 0x146c1eb843286bf 0xf4c1eb843886c3)) (q (w 0xe16027815286ff 0x2082019c03313a1 0x100c4ea438786d6 0xe7e4b588fa871b) (w 0x75a1e0c4a7152d 0x12ec42d41d789da 0xb861a282e0878f 0x1062119c0cf0465))) (q (q (w 0xdda1f1c4030192 0x18e002806309de 0x28ac20d84df16bd 0x106400b86c487cf) (w 0x11dc1198a05028a 0xc0c55041a38346 0x4fc502800b013e 0x107a119c41909be)) (q (w 0x2a8450284f509be 0x8cc2b684030016 0xd6456a83e68467 0x18da119c5870466) (w 0x121a1acc23b1376 0x2a2a1f3c3970736 0x1b344e543e98a72 0xffc53183430866)))) (q (q (q (w 0x5d60ba84d687d7 0x8f21fdc04d10e5 0xf2c21c423d8736 0x12b439d84e1026a) (w 0x2161268084826b 0x10da207c04f1119 0x298c48d84bb1396 0x1942211c11d07fe)) (q (w 0x24042424425935a 0x1406f442787ca 0x10a62498b4681bf 0x26421a84490add) (w 0x27c2b74099812a 0x106420d844506be 0xd7e27683ff0132 0xdd221ec7a509b1))) (q (q (w 0x212223c9eb1506 0xfc2f3408587b2 0x1e426c4449808a 0xf2c3e687b680f3) (w 0x272c1c4444b879e 0x135a226ca630686 0xdfc1ed44698936 0x14e029807687b7)) (q (w 0x1de24b83df09a5 0x11c627685331639 0x11e613381170541 0x1a62242c0d31275) (w 0x10dc21a83510912 0x12761a686a88917 0x246a24fc0d90fa5 0x180a250ca5510ee))))) (q (q (q (q (w 0x131e18684bb8936 0x29a264c4730739 0x2406f40a782a2 0x105c04b845081bf) (w 0x54610d8334812f 0x86e2bf89b70d79 0x262a228c9bf096d 0x92c44244cd869a)) (q (w 0x133e2c485cd157a 0xffc51584a10d01 0x12661ef849889a7 0x1d2272c30d1499) (w 0x1d6045808d0342 0x2e62046c24b0ac1 0x2b2277c4ed0a66 0x87c11f40ad816e))) (q (q (w 0x14b42bf423f8592 0xefe55383be89eb 0x13de2f586a70a85 0x1532283c36916dd) (w 0x13e40de841d0772 0xd0c54f84030192 0x13b42838a150016 0x19fc2b987988a13)) (q (w 0x13b40de84fb045a 0x142629885090eea 0xa64190808d0a39 0x144612f83f30502) (w 0x97c140829b0be1 0x6f42848ba28a43 0x92c152450989da 0x150e0f188cd0497)))) (q (q (q (w 0xa941e982c90a21 0x84c12f84ed0a3e 0x26c20384030aca 0xa6414045118142) (w 0x153214cc25f0592 0xb2627e84fb076a 0xfcc3d482f104f2 0x100c2b2821309da)) (q (w 0x14721f9c0a1080e 0x26c1f982990a22 0x231c56e429989da 0x13b412f82990ade) (w 0xb221f9c213042a 0x148404a87a904fa 0x163416682d107e6 0x84c14c856f0312))) (q (q (w 0x1e4a0c4c25f09da 0x19fc06485090ae2 0x2b5c27d822d050a 0x13b40f18217037a) (w 0xa660c4800704be 0xa942b785c70119 0xf4c12f80950136 0x13b414c851d0a3e)) (q (w 0x13ec1168284812b 0x162c1ce409b837a 0x15dc3b942c99142 0x23d43cc43f38ae2) (w 0xb244ed8af707e6 0x45c05083730ade 0x2f5449485430556 0xf4c04a809b042e))))))) (q (q (q (q (q (q (w 0x62414c851f0a3a 0x25612f84ed0012 0xd41b785430ac1 0x97c0f3851f0a3a) (w 0x28604a800b09da 0x22440f186211199 0x70450a8adb050a 0x97c27680a1000a)) (q (w 0x153417882168143 0x2b6c1a5809b050a 0x70450a84fd09f6 0x147446681e70016) (w 0x62604a825f09da 0xc8405288911711 0x28457885890ab2 0x62412f84ed15ae))) (q (q (w 0x1b5c283834e8143 0x153444784fb0382 0x231c2b7840b0732 0x28404a825f09da) (w 0x2b6c283800a8533 0x6f404d84fd003e 0xb2604a825f09da 0x13b40f388c30a3d)) (q (w 0xa6404a800b0312 0xd2c2a642998592 0xa640e084fd09f6 0x28616480a109da) (w 0xd40058a1506e5 0x78c2ad85430a3e 0x25412f84ed0142 0x7040c740a18312)))) (q (q (q (w 0x14740f381898016 0x63e050809509da 0x6f404d841509f9 0x230c2e383210ade) (w 0x147c01a8543054a 0x97c276818903ce 0x2860c780a1012a 0x63e27680950311)) (q (w 0x13c296899909e9 0xfce1b88b6e8533 0xa1427d82f10a99 0x2c00f86d70696) (w 0x146427e401f89da 0x78c1648217003e 0x63c04a825f0a3e 0x7e27680a107e6))) (q (q (w 0x10142b7859f0a99 0x2b6c1a58285073a 0x2c0e084fd09f6 0x63c04a825f0592) (w 0xdac1b284ed07e6 0x1e5200fc0a1003e 0xc842c940958ae2 0xe6416885490a8a)) (q (w 0x63e20288b88143 0x1dc2164c52f0f25 0x9fe00f852f04fe 0x2b1415280350405) (w 0x80e12f81c1037a 0x9fc168c0010129 0x1dec00f852f0f26 0x11141dc839c86cb))))) (q (q (q (q (w 0x562205c4cd01ee 0x107427f847f0406 0xab422783490142 0x45c55882cb054a) (w 0x21642b7840b0016 0xd941b8836b07fe 0x97c276851504fe 0x56642e80a1803e)) (q (w 0xa142ce83b91501 0x80e26681c101ee 0xa941eb85c50119 0x47c0f3843b0a46) (w 0x80e06e8202855b 0xab410181590015 0x97c27683ff0ade 0xbdc14241598142))) (q (q (w 0x78c1254203837a 0x28412f821702ce 0x92e04a879283c7 0x92a037c06f0e6d) (w 0x97c16581e30406 0x13b4064801f0a5e 0x1be32c806e855b 0x1bc35e857f0f25)) (q (w 0xb2e16b86f080df 0x9c61668271042d 0x28412f883111da 0xb5e27687d50192) (w 0x162c1b2cacd0739 0xf5c4ed83e287af 0x148c10b87f30ab6 0xb3415680a10536)))) (q (q (q (w 0xb5c13c84ed0faa 0x69c26e815a87af 0x21c1a489e3079e 0x87c11581f50116) (w 0x100c1eb821105ea 0x1c036809d0faa 0xb5c14d8523010a 0x1bc00480a109da)) (q (w 0x14cc15681030226 0x7c29285310a5e 0x1b61818284800f 0x7c201825f000e) (w 0xb6403640078192 0x7c201825f000e 0x16443f940078192 0x164c1cd856080df))) (q (q (w 0x2142c786f2810b 0x3dc00581e70a46 0xa1417a822d03ea 0x13b41088213037a) (w 0x21600380a104be 0x97c2b789db0831 0xb34036409d89da 0x28400f806f013a)) (q (w 0x1be276825f0ade 0x59c16685190509 0x214037851303ce 0x15bc00380a1003e) (w 0x1072037c4ed04be 0x156c42d839d08fa 0x16341018167042e 0x15bc050806f0b16)))))) (q (q (q (q (q (w 0xa02037c4ed04be 0x15bc03788ed04e2 0x1be050825f09da 0xbfc540847f083d) (w 0x216c13c84ff06ca 0x11f42d740858802 0x1dfc49986fa813b 0x27439281038ae2)) (q (w 0x2c08c839d0592 0xa140e084f30f2e 0x24a42ad82a9010a 0x59c0f182170ab2) (w 0x28400f825f09da 0x10042b2800702b2 0x15c4394406f80de 0x1cda042c71f0002))) (q (q (w 0x13fa041c77b0106 0x183c041409d950e 0x1494165857f0d7a 0x56400f85330a62) (w 0x7c1648159010a 0xd24276809c8107 0x97c083800b0382 0x6f4167409d800e)) (q (w 0x41c086808282b7 0x148c2b08321054a 0xe5c050825f03ce 0xd240ad806f042a) (w 0x2b1404e410d89da 0x43400584830106 0x13b41a4815b000e 0x41c13d81568107)))) (q (q (q (w 0x15842c88321053a 0x2760f3825f042a 0x2b3c37381030df9 0x1c9c499879a8207) (w 0x2b34081877d0df2 0x38c08c892904fa 0x2743f981e3042e 0x36c00581e70a46)) (q (w 0x20c05480dd01aa 0x7c297852504be 0xe5c00381590142 0x13b41a4815b0732) (w 0xe74169808c8107 0x1f842db8796811b 0x1e4c04ec57f0d6a 0x97c180808d0aae))) (q (q (w 0x148c2a780830a4a 0x14bc05084ed03ce 0xc4c042408d803e 0x153c3c98797013a) (w 0x28427685230a4a 0x41c00f852f02b2 0x21612f81e7011a 0x2362ab82d30739)) (q (w 0x2840f38523010a 0x216276825f0106 0xa142a382f100dd 0x120c0e080f7057e) (w 0x20c042800b01ba 0x7c297825f09da 0x15cc3b84007800e 0x23b43598330803f))))) (q (q (q (q (w 0x35c005406f84be 0x38439a4083818a 0x1c13f40858e66 0x27642d84f8800f) (w 0xefa050c57b0ee1 0xeec1de83b70762 0x27448e81d6818b 0x35e29784ed10b6)) (q (w 0x40e1de83b71415 0x41e46182150b25 0x179a086c5d70f55 0x2c3208cc2310dd6) (w 0x9a405341578a66 0x5662ec86d0814f 0x1a20adc5d909e1 0x1014148406981ba))) (q (q (w 0x69e25f844a82cf 0x1aa0f1c46d0cb5 0xdac1b0406b8ba6 0x7d6276823483cf) (w 0x1a3210fc25710e1 0xc640e8422b8746 0x8b6174825483a3 0x2ba11ac2111249)) (q (w 0x956097812d01e2 0x125c4df83950892 0x9e61f08b5684e3 0xfc2f780af1691) (w 0x13f201fc255008a 0x223a12ac531068e 0x9fe276841f0772 0x8ca148c5770eb9)))) (q (q (q (w 0x1da414882b701aa 0xadc2c287410bb2 0x12bc52942338e82 0xc344d48a4e855b) (w 0x10cc1f88374856f 0x15941cb84e114d2 0xb2653f8744857f 0x13a2120c4ab0481)) (q (w 0x175c51842cb834e 0xb3e186868e859b 0x287a169c3b91415 0xb0216bc40108ce) (w 0xbd6302860f0d3e 0x27441cb80051765 0x274217fc4ed04c2 0x95c439431986e6))) (q (q (w 0x163c25e85cc8663 0x12142b688ea86c3 0xe8e1318a2886cb 0x22ea1d8c33d1341) (w 0x30612f80d10182 0x17b44b580e7159d 0x183c118865911f6 0x962068c57f0d7a)) (q (w 0x25ac31d83c90082 0x74458b85eb0bda 0x39c32c85fb1146 0x1af416e82e701e2) (w 0x3442bf800d0436 0x2672006c21b01e2 0x13c2f440418902 0x86e2bb879481a3)))))))) (q (q (q (q (q (q (q (w 0x139212cc3130975 0xb02173c6cf0cb2 0xb0632886570d36 0xcca173c2e70c85) (w 0x28c2b743b7861a 0xfc1ca40a3814a 0xf7c1a98698814b 0xeee40485d086a7)) (q (w 0x4bc09680eb015d 0x25741ca86710892 0xef61ef84d6815f 0x256c13c8499015d) (w 0x153c0e283ba815f 0xe721ddc50b0a1e 0x1ba13bc16704ee 0x43c4e443d78552))) (q (q (w 0x4ce099836487e3 0xd9612f82a91541 0x2a202c4b90479 0x12e454b440b9026) (w 0x111651686a8883b 0x3b418d849b0d25 0xdc016838a8897 0xb401582a2889f)) (q (w 0x12ae2bc8744890b 0x75c27d83490a99 0x282a25dc52f09da 0x2a7c1a1827d04fe) (w 0x272213fc6b10a5e 0x215a25ec3710066 0x17d2266c5610422 0x12aa26ec23b14e6)))) (q (q (q (w 0xd3416944ab800e 0x14bc27689c71132 0x12ae255879485a7 0x215a278c4091451) (w 0x15dc3b844f38a9a 0x142614d837e8a0f 0x1d543b8800711c5 0x1f544e3800a8a1f)) (q (w 0x84442b85990b42 0xfcc1ff81e70ac2 0x14bc0038b070b02 0x6b43bd451189da) (w 0x1442289c0070956 0x143c42a85130ffe 0x12ac29784ed0196 0x101c51440cb8eaa))) (q (q (w 0x13b41f986d704ce 0x1cc3a2450f8a5e 0x53e2ec814e8a23 0x282c2a2839d0f0a) (w 0x10e2255c4ab06d6 0x294435885c10536 0x13b4297851b0a3e 0x98428486b08a27)) (q (w 0x12ac28f851b0a26 0x13ca255c52f09da 0x1e040c788c30422 0x1e841b58431073a) (w 0x294435882970536 0x554003852f09da 0x13b4433834b0d62 0x176a0aac4ab0a5e))))) (q (q (q (q (w 0xe7214bc18f0782 0x17643c2429b8696 0x215c10985930697 0xd3c20383b50ade) (w 0xa5c42d829b0016 0xfcc52886b1052a 0x26240aa84ab000e 0x146c1b586b90a3a)) (q (w 0x230a14ac4ed0a5e 0x143c10889490b7a 0x14bc27684fb10ae 0x230a14bca51000e) (w 0xb9427982610422 0xa5c1da87850bb2 0x55414a8a5106fe 0x1c29784ed0956))) (q (q (w 0x14420aac7550196 0xa5652880070bb2 0xa543bc81ad0bb5 0x1c297885514a2) (w 0x1ffc2eb8684852b 0x1c3a2852f052a 0x17643bc429594a2 0x84c2c941ad835a)) (q (w 0x3843bc42139452 0x32c0aa8294852f 0x32e3aa8b070eaa 0xca08ccaf30231) (w 0x12b41c384390ad2 0x9b415d415586d6 0xd3e070821a852b 0x18e20d1c0cf0345)))) (q (q (q (w 0x38438442e985d2 0x1204340436b8e0e 0x5d410385fc86ff 0x5d6027848b01c6) (w 0x91c01689e30721 0x32c14487a104ca 0x2c843a2420789da 0x98c0648284848f)) (q (w 0x107c06e82ba84cb 0x129c42d4391964e 0x122e5be813e87e7 0x129e54282b90ded) (w 0x9a62c682691451 0x1dba255c10f0015 0x230c1034297852e 0x13b406582890276))) (q (q (w 0x158409d44f38a5e 0x2f4c03945098422 0x12ac4ee450f8f0a 0x1bdc28782468957) (w 0x30c1f8800a8a1f 0x30e1ff86811456 0x27721f8c4450e89 0x25d2222c4ab020a)) (q (w 0x264005410b8216 0x271c25e81e710b6 0xa241ff8a1d0d02 0x14bc27684a70196) (w 0x91e2bc82468133 0x1e02029c19b00a5 0x122a255c5591736 0x122e0cd8a0313f2)))))) (q (q (q (q (q (w 0x1bda25ec7df0a0d 0x1ffc3ca4247848e 0x2412288c52f048e 0x24bc0458075044e) (w 0x42c3bd4075849e 0x277c39286c70926 0x2744016800500ea 0x1cdc276852f0f42)) (q (w 0xf641e983cf0f2a 0x91c25382890a9e 0x14443cb80cb061a 0x285c1cb86f70a1e) (w 0xee444040758a1e 0x216c04e83ff0b42 0x13b428784d10132 0x133204cca510a5e))) (q (q (w 0x2641ce87750a8a 0x144412384a70c62 0x14bc27680750dee 0x1b7204cc50f142e) (w 0x1c7432c805309ca 0x282c28b86cf0756 0x1db404285451616 0x1e5c18682470f2a)) (q (w 0x285c2a786f70a22 0x13b429783190a1e 0x32c1448075094e 0x18c406b40538206) (w 0xc64002839d00a6 0x129c06582890132 0x14bc27680750dee 0x13b431884cc80a7)))) (q (q (q (w 0x18c447140758a5e 0x14e029852f0dee 0xf4c1ce88a10bb5 0x13b450b8a51040e) (w 0x14d428784d1094e 0x223a029c51100a6 0x2661cc8343130a 0x132c432892f0d8d)) (q (w 0x9ac04f8ac10912 0xc342688a291096 0x21446f854f0f2e 0x32c144858b0146) (w 0x291c1cd80750b42 0x2643ca84f3042a 0x14c276852f0c62 0x129c37b8511048e))) (q (q (w 0x1c72042c50f142e 0x21c0e9819b0af6 0x6c0bc83fd06d6 0x9541a3801d00c6) (w 0x21420487ad0016 0x2abc05185a1049a 0x162c03a814d09e6 0xda43a280990f2a)) (q (w 0xa2452382070c62 0x32c12384a709a2 0xe6c37b85110f2e 0x14bc27680530732) (w 0x28a200dc50f142e 0x1584200821504d6 0x32c144858b179a 0x14bc27683990736))))) (q (q (q (q (w 0x134452886310bb6 0x143c50b86f70a22 0x6c18c80050012 0x14c1cd84ed0a5e) (w 0x6e0658289094e 0x8540618bcf04d5 0x1d40c785610b42 0x14c1cc839b0a22)) (q (w 0x21042878a1709da 0x18c425380cb0512 0x1bdc00d8a510a5e 0x13442888a510bb6) (w 0x174c267401b8a1e 0x32c1448840803b 0x98c278405384de 0x156c1ce800b0b16))) (q (q (w 0x285427988a10ffa 0x1ffc13784ed142e 0x176402982970a6a 0x141c3ca4053948e) (w 0x64a029c74500a6 0x278203ac535040e 0x1aac145408581ea 0x2160428087861a)) (q (w 0x62204cc2eb056d 0x27e20185690a6a 0x28e1b48221071d 0x14d42b48411013e) (w 0xd0c42c841a813f 0x9fa04fc09f06d2 0x9bc03a8a470ba6 0x1d63a28053013e)))) (q (q (q (w 0x146a04fc3450721 0x107c2b484010d96 0x9f454f40c38832 0xfa429a85870186) (w 0x1d41f1809f1002 0xa2429a858700a6 0x14e3a2826f0196 0xf8c00580dd0e61)) (q (w 0x13ec2cc85da80eb 0x9d413e87811452 0x13b42c385810832 0x15b420a816a813f) (w 0x107c13e81d68187 0xbc406185ae81af 0x26c04682170bb6 0x15b406b84150692))) (q (q (w 0x1e840f2809f0aca 0x161c2c084ed0326 0x35a081c0750a5e 0xdbc20086b110b6) (w 0x1472085c0750206 0x42c276852f013e 0x1d603a8103006e 0x84420c827d0975)) (q (w 0xdc42d81f50802 0xf8c276818906de 0x14bc57286b101ae 0x9d410984ba806f) (w 0x27e358841904fa 0x21a04cc0990e11 0x21e327809901ea 0x21c0cc81a50109))))))) (q (q (q (q (q (q (w 0x15b420a809b04ba 0x153c0e284e3013e 0x295c1cd887f079e 0xdc13081930f42) (w 0x2b9417287950f2e 0x35c1a488a50442 0x13b429781890d62 0x9bc1f1801b0196)) (q (w 0x276a01bc74500ea 0x98c09d8a29042a 0x32c144800b0b96 0x21a03ac52f09da) (w 0x88400d80cb04ba 0x14bc2768b290a9e 0x8bc0448084810f 0xcbc04381bd09f6))) (q (q (w 0x7d41ec8033038a 0x21fc594822106de 0x104442d838700ea 0x13b429782d3111e) (w 0x175c26d84df0f2e 0x9bc00d80cb0512 0x1e5423b847308ce 0x1e1403aca5108ea)) (q (w 0x10441398a28810b 0x166c2d08a0b09f6 0x272043c52f09da 0x12ac04684010772) (w 0x22627681bd04e6 0x3d409686c30b2d 0x1c3c3bd804f05d6 0x6c06587650f2a)))) (q (q (q (w 0x114c04484fb0a82 0x285c043852f09da 0xffc1d1800a8113 0x17042de808914aa) (w 0x176c1f38085142e 0x294404382d300ea 0xdc358826f0e6e 0x216a042c74500a6)) (q (w 0x294444785db0b56 0x1b2043c4ed0a5e 0x1b62e487cd0ace 0x1204237847f010d) (w 0x1d1401b8075010a 0xd3c3bd403780a6 0x10e203ac0370ee2 0xa6c0eb40338066))) (q (q (w 0x10744ee80858382 0x2261488768810f 0xe02043c5ab010d 0x4b4305866915f2) (w 0x5c04788ff0f0a 0x48453782230672 0x98c27d81d70016 0x10c42558781037a)) (q (w 0x21c1a8837101c6 0x1ae41fc85c10066 0x6c09285d70b56 0x1604065828904de) (w 0x4ea00bc4ed0112 0x101c51485bf020e 0x2140058b1504c6 0xa240aa85810782))))) (q (q (q (q (w 0x13b4452826f0196 0x164c10a813a8067 0x98c1cc8a29020e 0xbfc276800b1766) (w 0x1532043c0cb0512 0x21427d83990a12 0xcc21880870382 0x176c17f8155114a)) (q (w 0x32c14484ed002e 0x14bc03a858104de 0x5e3a28053006e 0x9c41ca83df0ff5) (w 0xd62019c951007e 0x8942dd833504a6 0x181430687e10cae 0x39c0194075861a))) (q (q (w 0xce186807512de 0xccc11d82250e71 0x103c32c87e1066a 0x9e419d869f0d2a) (w 0x285c2a787710066 0xdc3b285950036 0x1e5c065830d00a6 0x1e1429780170ffe)) (q (w 0x14bc00b85810bb2 0x5e3a2826f0e6e 0x3f2019caff0dc1 0x5a01bcb1701e2) (w 0x110c1ce40538af6 0x16242e989630b5a 0x7f45c881e880eb 0xa241e9855b0f42)))) (q (q (q (w 0x21600b826d0196 0x21e200858b1451 0x9ac04388e90139 0x2262018268810f) (w 0x126c18d82fb08d1 0x2c1af885a811b 0x11c40ab808f943a 0x1ac40f382bb122e)) (q (w 0x6b41ff84ed0a5e 0x494065828914a2 0x26600b826d0036 0x228404286cd0739) (w 0x14bc2768a9f0686 0x21a042c4ef0d62 0x15841b982150012 0x2a043c4ed04c2))) (q (q (w 0x2b7410b81df0112 0x32c14480870ab6 0x14bc276801704da 0x216042815709de) (w 0x79c2388917011d 0xaec0ab808507fe 0x13b429786b1142e 0xa2404c8a510ba6)) (q (w 0x9b400d81250196 0x1cc0298771002e 0x2a344ec4017802e 0x14e15a87448037) (w 0x21620381150869 0xf6a043c5d914b1 0xc72044c9cb0982 0x1eb43188bb1000a)))))) (q (q (q (q (q (w 0x29c41a18539002e 0x11b404b8418800b 0x12a411e408f8b16 0x216c50e4097802e) (w 0x221204dc9170133 0x27625f87b707a6 0x2f204fc7cb0e89 0x96c3a240bd8686)) (q (w 0x35e06d87448197 0x1d12066c0cd0e89 0x12e422340db9206 0x98c3a241038736) (w 0x42e1588906820f 0x1d1208ac0b30431 0xa0c3a241218366 0x5363d487448277))) (q (q (w 0x1d120aac2810e89 0x3543a241578556 0x5ae142874481ab 0x1d120bcc2870e89) (w 0x9ec3a240c98192 0x37606e8744831f 0x1d120c9c2b30e89 0xa9c3a241ad836e)) (q (w 0x6de15487448367 0xbf20e2c25f0e89 0x6e43a241d784da 0x6f60de87448373) (w 0xaf20e0c1c10e89 0x9b40e141df84da 0x79617c87448387 0x1d120f3c2f70e89)))) (q (q (q (w 0x19fc3a241e991ae 0x7f6455874483eb 0x1d12103c2ef0e89 0x243c3a242138c62) (w 0x88648c87448433 0x1d12111c8910e89 0x249c3a24227925a 0x91e4898744847b)) (q (w 0x1d12126c64d0e89 0x1c443a24255929e 0x97e49b874484b7 0x1d12130ca6d0e89) (w 0x1fa43a242638c96 0x9ae44d874484d3 0x1d12137ca930e89 0x21643a24271954a))) (q (q (w 0x9d6588874484e7 0x2c6213dc4830e89 0x2db43a2427d84da 0xa06456874484ff) (w 0x1d120bdc17b0e89 0x14343a2428391de 0xa1e2828744850b 0x2f2a148ca150e89)) (q (w 0x3dc3a2429784da 0x7be0f7874481ef 0x1d12034c0690e89 0x1eac3a2406b80d6) (w 0xa9e13688d88537 0x1d12154c38d0e89 0x1bc3a2410d821a 0x6260c4874480df))))) (q (q (q (q (w 0xefa062c26d0189 0x80c3a242ab84da 0x20e04187448407 0x1d1206fc26d01bd) (w 0x1c3a2406780ce 0x31e0638744800f 0x1d12020c0410e89 0xd943a240c18182)) (q (w 0xad647e87448567 0x1d1215bc3d70e89 0x4cc3a2426584ca 0xaee24587448267) (w 0x1d12061c0c30e89 0x18043a2406d80da 0x2f613680bc857b 0xa84472820103d5))) (q (q (w 0x1fbc14042018286 0x9542054207840e 0x6242b4886084db 0xe241c9802f04e6) (w 0xb7c17442818552 0xae0158a1085a7 0xffc4b242e58716 0x5360db814c85d3)) (q (w 0x462069c0d30e61 0x194432a87b90c12 0xccc2178b5a8233 0x124c33786710232) (w 0x23e208cc46108b2 0x189c37585e712d6 0x8ec118830716b6 0xb0417a8333085e)))) (q (q (q (w 0x23e208cc4930232 0x15d40c840ab8156 0xb061ae8a948463 0x216a177c0e10f29) (w 0xffc5998a430782 0xb2e25782ca85e3 0x14217ac2e31361 0x146199823b085e)) (q (w 0x8a17bc5a70a99 0x8e0df84ff045e 0xe4c0dfc5390a6d 0x8be53887ad0686) (w 0x70407b82f702d5 0x2c5098023045e 0x15b41cb836310c6 0x29c43d6838b0ad2))) (q (q (w 0x11f412540238686 0x10041ce853904c2 0x1eb41a183930046 0x22743c340f794e2) (w 0x19443dc85790efe 0xca418087970666 0x19dc0ef81a9054a 0x13fc0e1821d0116)) (q (w 0x11cc1dc813d0282 0x15b4209847f08fa 0x113c03183510a72 0xffc1bb8031006a) (w 0xd0c1c583930a62 0xe7407b80c50f5a 0x15a453884010046 0x1514118403180fe))))))))) (q (q (q (q (q (q (q (q (w 0xe7407b80310556 0x1fc1c985390046 0x1eb420085690686 0xeb4243402394e2) (w 0x2f429c81908063 0x10040118ab30062 0x6d41d7854c806b 0x15a41a1807d100e)) (q (w 0x140c840638046 0x18c1ff8035019e 0xebc0b440358aea 0xd0c29e8807071e) (w 0x29c43d684010ad2 0x22840b440638046 0xd40df8569071e 0x100401187ad0686))) (q (q (w 0xb443bd402394e2 0x8c06a80050f26 0xe72002c3ff00c6 0xb5c2398ab312c2) (w 0x2c02c8a1f0686 0x8e00282e114e2 0x86201ac3ed12c1 0x18e1a180050aea)) (q (w 0x64203eca310321 0x177c03e407b80f6 0xf2c48b807b116e 0x18c1a180230432) (w 0x642011c005143e 0x14e43c9407b922e 0x18c02c8023071e 0x141708a710016)))) (q (q (q (w 0xd8c03d40238686 0x8c1c9838b0a72 0x29c4005805900c6 0x287c17083430432) (w 0x15401a4005800a 0x9a4064800a8047 0x55c035403594c2 0x16624d831680ab)) (q (w 0x26a031ca43122d 0x3ec17a406b813a 0x6f40fa407b8616 0x55c1138223042e) (w 0x21340b3837480fb 0x22e0a886b680ff 0x10cc27082bf02d1 0xe6c03f40bd8aca))) (q (q (w 0x12d4273407f802e 0x3de07a82ce818b 0x3540108851056d 0x9f42d640218566) (w 0x1cda09ec5890abe 0xc6c3e14151963a 0x17b426e416781da 0x5ec39b4169848a)) (q (w 0x646026833082f7 0x6f607380f10bc1 0x2de05b80430c7d 0x2604022894508a1) (w 0x183434d812f0252 0xe745e281d6837f 0xd84108821500ea 0x5c0fd8bc31386))))) (q (q (q (q (w 0x48a03ac5d30b12 0x97c06d800b0226 0x5fe0bf85b88247 0x5520dcc1b90e6d) (w 0x44413a41558ada 0xbc0aa843683af 0x1cda017c10f0282 0x54005410f94be)) (q (w 0x1cda00aca05028a 0x724465405780ae 0x5c0828a008283 0x5561048736820b) (w 0xffc531808f1395 0x94c31c408f86ce 0x2ce41998337060e 0x2cd43b041df8476))) (q (q (w 0x294c219800b011e 0x175c04b408f87fe 0x7d6260836c812f 0x4ca0fdc0171661) (w 0x67c0624133826e 0x4de00b89d8818b 0xd4a060c1b70181 0x5c105419f8922)) (q (w 0x82602a8286836f 0x1cda0cbc197040d 0x48439b42078572 0x82e29d87368243) (w 0x1cda108c53f0e6d 0x14f439b42158a66 0x87615787368433 0x1cda030c0610e6d)))) (q (q (q (w 0x6b439b405b80b6 0x6ce0d98736835b 0x1cda0eac1d50e6d 0x6d439b41dd83ba) (w 0x6ee0dd8736836b 0x1cda0edc1db0e6d 0x14c39b41938326 0x816102873680a7)) (q (w 0x70a0f5c1ed03d5 0x7b412e41c383da 0x7b60f68294845f 0x70a118c457091d) (w 0x70e27c84fd0452 0x161a114c2070b0d 0x25dc013424580a6 0xcac2ac81b6804f))) (q (q (w 0x92e38086ee836f 0x161212ec4670739 0x10dc5a282a30b86 0x5c08889f70562) (w 0x6340f542619486 0xa7c10583270b86 0xac45a088550542 0x8a20c6c0170222)) (q (w 0x14c08742298416 0x100c085800a821f 0xffc035410b8ada 0x9d6350895480d7) (w 0x5c213ec9ff1421 0x5c610a84ed0376 0x912015c3670055 0xd3411041bb8422)))))) (q (q (q (q (q (w 0xacc0858302848b 0x2a143c2b501aa 0x161a14ac8bb144a 0xa9610e82a18422) (w 0x2a0e1c5690385 0x3661bf82c301b2 0x7aa13ec3ff04f9 0x45c23c829f0486)) (q (w 0x9ec143411784ce 0xa1e3de8b2c84cf 0xa32135c1b904d5 0x812146c2531702) (w 0x16da14fc29d047e 0x105a155c3110aa6 0x70e29c83430386 0xabe25782ad1521))) (q (q (w 0xffc03885cf07a6 0x292412e42b3895e 0xe7212ec2730832 0x13ea15bc241096a) (w 0x2a15cc547036a 0x7a202bc05700c2 0x6b409d40618242 0x76c08f80c683d3)) (q (w 0x79c030411f8366 0x27b421940618366 0x17342e7856514d2 0x27c0ea822283cf) (w 0x1acc1908867053a 0x1860e281b300c2 0x27e0a2810100ad 0x38c21c835104e9)))) (q (q (q (w 0xa4c00883048203 0x7242bf86bd0bf6 0x91e1238ada8023 0x4629481010021) (w 0x6f4093861d0361 0x4440a64101932e 0x53614684c4824f 0x3542d2802f07e1)) (q (w 0x177c2ba819304de 0x252017c01f0afa 0x9bc1d9839d013a 0x40c1ff85750442) (w 0xfaa017c02f003e 0xba04eca6303ee 0xe72017c01f000a 0x52c51f83b50aba))) (q (q (w 0x10406b81e5032e 0xf1425240418b12 0x1b84020870f1302 0x54c229843f0096) (w 0x10842d984d700f2 0x1ad4350801f07fe 0x22fc2bf86bb0d36 0x26aa020c7250f16)) (q (w 0x1e61a8837b119e 0x17442a780410a16 0x183c00f85890602 0x27943c586b50d42) (w 0x22fc2bf86bd0bf6 0x12e025863c8083 0xf241c180390005 0x3c421d83510096))))) (q (q (q (q (w 0x22c0e5828f01c6 0x1044a986b7066a 0xffc20686f70f16 0x177c3aa8575003e) (w 0x1af42fd86590afa 0x1aec33586b50d42 0x1d9445f802f0afe 0x1bdc4f287248007)) (q (w 0x1d5400184c30073 0xbc2bf86bd0bf6 0x1bda001c785117e 0x72c58b4041805e) (w 0x1adc19a81cd01fa 0xc042a7870f12a6 0x7c4a0888504e2 0x1af430785fb0cb2))) (q (q (w 0x2542bf86b50d42 0x1d5401c84c30aea 0x17ec00180410f16 0x22fc017857f0d7a) (w 0x16c1c540038eca 0x20f401888350016 0xffc13484170552 0x10142ba839d067e)) (q (w 0xc174809d0bbe 0x182001c01f0afa 0xe00180950aea 0x54c04880790025) (w 0xffc206812d0792 0x19ac35e860f003e 0x6cc0f440138d76 0x252017c867038a)))) (q (q (q (w 0xabc03883d310d2 0x10600f83ff0006 0x10400f82c10005 0x292c48b8a2a8007) (w 0x10637b83ff088a 0x12e04a801f0006 0x17ec09280390ea9 0xe6025857f0d7a)) (q (w 0x29c1328121042d 0x5c4005404b8192 0x46c111804b00c3 0xc1ff8039036e) (w 0xe604a801f0aea 0x31c00580dd005d 0x7740d9811f08f2 0xab41c3825c805f))) (q (q (w 0x544005404b87fe 0x216c2c78a29020e 0x6e4276818509fa 0x12c01c852502e2) (w 0xffc0018575005e 0x6b44334003803e 0x714139806f0276 0x1e2a017c11f0366)) (q (w 0x13d435a87550022 0x463ca85890006 0xe600f80410f29 0x27d4484839f0025) (w 0x1af430786590a5a 0x1d54001804f09ea 0x1d942ba80110072 0x80c19083ba8023))))))) (q (q (q (q (q (q (w 0x4b4054807901c6 0x1e543c589f5070a 0x1af435a860f0d42 0x1bdc027800709ea) (w 0x71400f8b1307fe 0x443b280030a5a 0x294c01a40038aea 0x15d400f83ff0006)) (q (w 0xc3c16940038ae2 0x19bc4d2896d066a 0x8c44ca8499072a 0xc5435e86590a5a) (w 0x4627a86bb0d36 0x2a4009c85b1315 0x3b418587c10252 0x12fc25c839d08fa))) (q (q (w 0x130c392801f0006 0x9bc3aa86f70006 0x12fc25c839d08fa 0x15d43ca801f0006) (w 0x15c400f8575005e 0xffc06a8a488073 0x4600887248083 0x2a43ca847d0025)) (q (w 0x10437b89f50022 0xe74261801f0aea 0xe400184bf0972 0x4600184af0f0a) (w 0x9cc41a803105c9 0x2924154841701ae 0x4e1348a63067e 0x15d400980110ec9)))) (q (q (q (w 0xe74257801f07fe 0xe00184bf0972 0x60c0c08093028d 0x4e08e86e68023) (w 0x12341f081df0729 0x232400c882e8063 0x182434d80ae8033 0x4a01cc6550cae)) (q (w 0x186c00840138222 0x6436386cf046e 0x1fea008c20d0aa6 0x6624b83df0aa2) (w 0x12e34f86a50789 0x2d2a03cc9bd0251 0x125c26b86950fc2 0x273c1ce408b87be))) (q (q (w 0x2f140fb40919396 0x1e5c46d8589012b 0xd6a04ec4d30b2a 0x1d540b38725113e) (w 0x1bdc1058587043a 0x2874269809d14ce 0x284053c6810152 0x1d92057c4530f26)) (q (w 0x6fc32b40fd952a 0x152c14b411f876e 0x1fd42e981f7027a 0x48600b87ed003a) (w 0xa9c06f8a9504f9 0xb8c21283b681bf 0x28ac11480de825b 0x5c05083ff0d02))))) (q (q (q (q (w 0x2be22980af0f26 0x160a0a3c21509f5 0x2bc039414b8416 0x54e56288b4815f) (w 0x25a20b3c4c1078d 0x11941ef8673134a 0xe9c33340f981f2 0x5a207cc0f90456)) (q (w 0x3940b4c6590c1e 0x251c0bf86cf01d6 0xb6c00c80f90882 0x14ac02789b90626) (w 0x174c04a40e58936 0x1e2a04ac589003a 0x3e63c980eb802e 0xe7204ac0950eed))) (q (q (w 0x22644f83410112 0x1c9204ac09d0129 0x3f4072809d82ce 0x134c50e8a670dee) (w 0x114c3ca809502be 0x74c04e40958ee2 0x1e5c2698a1d0e1e 0x1e543b884530242)) (q (w 0x1e4c2bc80af012a 0x15b4130409581f2 0x2765518111031a 0x37a04ac57b0129) (w 0x5c1ff86811456 0x26c1e88a24815f 0x16042c281e303da 0x134c340849f0696)))) (q (q (q (w 0x2a243b8409b8ee2 0x82c490409b8136 0x26e04a84530136 0x13840d380bd026d) (w 0x25e2eb8097095e 0x26e2bd809b00e5 0x2600b8009022d 0x2f61f783f50739)) (q (w 0x1dc204bc017012d 0x7540a940af815e 0x37e3e882a30572 0x26c229857b015d) (w 0x4d40a780988137 0x1dc404cc9f30bb2 0xfca057c78500e6 0x2ba072ca1d095a))) (q (q (w 0x254229809b0af6 0x46c03040958f26 0x26045ae406187fe 0x1a7c08a833309aa) (w 0x183430788430cae 0x9a04dc2e30c0e 0x4541998337060e 0x185c3f086410ca6)) (q (w 0x24c0b286150c32 0x4bc012804501fe 0xb8c0e9809b0252 0x1362012c0b3084e) (w 0x195c4df869b07c2 0x26c419988bd128a 0x245c4354027861a 0x1161ff8a43067a)))))) (q (q (q (q (q (w 0x50c09f80bf00ad 0x2be0e481308137 0x2fe0e3897703f1 0x4bc1ef890d0061) (w 0x82c2c0403181a2 0x1e4c24080a681fb 0xb8c08f8024814f 0x25421080a70e1e)) (q (w 0x2a405d8680804b 0x1e5c0508025014f 0x942ed80fc804b 0x9637b84d10f26) (w 0x943c985d301f9 0x7d4005402580e6 0x1ae2e9806a8177 0xffc027803102e9))) (q (q (w 0x1aa018c0a70f2e 0x1bb401880a78206 0x1bdc03980a1002e 0x1d943c98095004a) (w 0x11d407284a0804b 0xffc3c28939166a 0x12b426480e48063 0x940188072812b)) (q (w 0x8a43c940258142 0x26208ac02501ff 0xb8c1db409988ea 0x1c3c53380a0822f) (w 0x21b43de8651022e 0x1e2c2bc81c90f2a 0x74c3924117802e 0x2994022811b8e1e)))) (q (q (q (w 0x1dc45a085db07fe 0x45c3aa81110af6 0x282022c7970f0a 0x1e4c01280730132) (w 0x4543c98025008a 0x40c03580a0808b 0x12f4392406b802e 0x1ac3ca878b015e)) (q (w 0x11404e8755002e 0x9608a8793004a 0x11344e583cd00e1 0xd0c54a86cd122e) (w 0x222022c3ff12ce 0xd04048406b81c6 0x26602287e68123 0x112057c0450c89))) (q (q (w 0x15e43ca87930422 0x22da022c0a1004a 0x36408d411183da 0x941ff89a70846) (w 0x11408880a100e6 0x176a022c793004a 0x134451885390132 0x1163c98025008a)) (q (w 0x14e451885d9015d 0x1e4c012804500e6 0x28c42e98072808b 0x1163c98025008a) (w 0x9402280050141 0x1162768146804b 0x4bc22481d9096d 0x3a405984930052))))) (q (q (q (q (w 0x11c068402983e2 0x11e1f0822b072a 0x11c0f081690d15 0xd5c3d8869901d2) (w 0x67c1aa82ef0926 0x2d32023c04f0a56 0x124c0964099860e 0x14ac1aa81408143)) (q (w 0x34607a81f0815f 0x3663c180f70ea1 0x1bdc3b2802901d5 0x943bd870f0f2e) (w 0x27c2014c7850f26 0x1c940cd86e103b2 0x1c3c0e984930f16 0x94014877b0f0a))) (q (q (w 0x1e5c3b28793002e 0xec019869881d3 0x21545de80650a4a 0x1c9405087550562) (w 0x74c3c588f70ee2 0x3843c980170926 0x1c3c3cb80250ef6 0xa43c280730eca)) (q (w 0x3443aa402981d2 0x5c3c586f70143 0x34601287930ef6 0xca409e8bc3122d) (w 0x7c4077872501d3 0x3443c586f70ee2 0x38401485d3002e 0x1c3c01287930ef6)))) (q (q (q (w 0x270c24487c681a3 0x2cc07a87c30602 0x12544bf871a81d7 0x3a412540f78912) (w 0x3ac3a680f70e8e 0x34437787050eba 0x38401485d3002e 0x3463c980250ef6)) (q (w 0x1d4180881b0665 0xb8c03d82070e4a 0xa407c87551532 0x1e4c012877b01a2) (w 0x174c0688b410e1e 0x1cc3c287930052 0x1ce012877a8053 0x2da068c4930f2d))) (q (q (w 0x4b43aa40b7835e 0x34603980d10f2e 0x1e4c070cbb90f29 0x1e4a068c02901a2) (w 0x3cc04c40e9854a 0x1d1c05588bd101a 0x2dc3cb84930232 0x1bd204cc2e301d2)) (q (w 0x1437b40b7800a 0xbbc04c877101d3 0xa4068879301c2 0x1fdc3aa402980e6) (w 0xa2039c78b0f2e 0xa63c2870f0af2 0x2662758473056d 0x1e2c3bd80a10ec9)))))))) (q (q (q (q (q (q (q (w 0x2863c98017004a 0x23ca068c21d13e5 0x11d449781e3018a 0x1dc406889af0b02) (w 0xb8c3ca82ef0bb2 0x7c407787250166 0x1d943c980170f16 0x2842bc80250ef6)) (q (w 0x26427440a18052 0x5bc0ce8241017a 0x4e439284eb0e76 0x11d44f9815900f6) (w 0x176457187710eaa 0x15e43c9879505de 0x94050877b0dee 0x21e43ca407b8052))) (q (q (w 0x15e403d87930052 0x1ee1a787708053 0xe72014c0290e1d 0x26a011c6cd0046) (w 0x70a04cc195013e 0x34c085409b946a 0x1f3c0548308813f 0x1e5c46d801d0912)) (q (w 0x1e2c34480f5003b 0x1e541778771002e 0x1a8c30f81ce8143 0xd5c1be8687015a) (w 0x1ebc3d885f90856 0x52a056c7650926 0x5c3c580ad11b6 0x2843aa82a5043a)))) (q (q (q (w 0xbbc3b887950902 0x24142b182f2815b 0x37c5628325036a 0x3bc392821d0416) (w 0xa9447b80ad01c6 0x2843aa80170f16 0xa417787710902 0x943bd87850f2a)) (q (w 0x26c3b240ad8f26 0x5c3c5815f008e 0xbbc3b887950902 0x1e54240801d008f) (w 0x1dec01482ef0ee2 0x2b43c280250f26 0x1e5c1948074803b 0x740778725008e))) (q (q (w 0x1e140508755015a 0xbbc3b887950902 0xa401287930ef6 0x68401988a8803b) (w 0x15c15081450e4a 0xce06782070132 0x11e5ce80050ec9 0x1d5202bc0cf013d)) (q (w 0x236c0198057008e 0x33c1618a650612 0x1dc4240801d0dee 0x5c3c587850f2a) (w 0x1e4c3bd82ef0052 0x1cec479401d804a 0x11ec0ad81e302da 0x1e540ac8ae50bb2))))) (q (q (q (q (w 0x1dec177801d0ee2 0x15e40148793004a 0x2514308401d8aea 0x38c1a88a10804b) (w 0x2a419c812b0532 0xa60278aed1666 0xce59a886705e1 0x11e3bc80030f11)) (q (w 0x19ba02bc449096d 0x260417689bb077a 0x26613b800a80eb 0x26e3bd80030f2d) (w 0x27e3af80030ed5 0x24e2050c45f0355 0x142056c1730c56 0x290a028c075162e))) (q (q (w 0x9bc1228917109e 0x2ce00e879507fe 0x2f600e81e5147d 0x7405e81e50185) (w 0x1e54000877a817b 0x1d92062c0b30187 0x7413340cf8ff2 0x5c067875501a3)) (q (w 0x33e07f80050f26 0x1e4c1ea8a990f2d 0x33e00e877b019e 0x1e6c37284b30f19) (w 0x1c9c28b80fb0616 0x1d9c05e87570102 0x1f5c069825b0042 0x56405681731272)))) (q (q (q (w 0x3fc067878508ea 0x743bd800501aa 0x163ca80b3018a 0x7441478953006d) (w 0x19642fd860f1146 0xc342bf86b70d7a 0xd9c02d838e8043 0x741a180350432)) (q (w 0x16e00286f6806f 0x41c132859f1451 0x13f40b380610103 0x149445f84ed008a) (w 0x9c438d8705001a 0x15f43b085dd0896 0x27c00183ff0372 0xde00e80370002))) (q (q (w 0x11d406480e5011d 0x7401b84d115da 0x222a01bc05b0f2a 0x15f426880618bba) (w 0x9c4385408f803a 0x1c3a056c01d0bba 0x8404780ad0196 0x23e00e80030afa)) (q (w 0x622040c01d0101 0x13b4022808102a2 0xffc0dc85250a4e 0x23c04d4045803a) (w 0xdc3ca80450002 0x74017403780b6 0xbe06180370eaa 0x3456c82850e09)))))) (q (q (q (q (q (w 0x3600e82890afa 0x8c0fa8ad30da9 0xd0c01a80a9122e 0x745308a63152a) (w 0x8c006809e8047 0x1af42fd860f13ca 0x28a006c0010afe 0x1e2c1a1803509da)) (q (w 0x742928529127e 0x1e54002805b001a 0x269c3aa400d805e 0x1d9400e83ff006a) (w 0x2d6c35b400d801a 0x1a6c03a842f162e 0x1af432c823b0d76 0x15f4030852d0afe))) (q (q (w 0x26c00e84d10006 0xbc00687950002 0x2b64142870a8007 0xa24296857d0042) (w 0x1af43078029003a 0x1e54002852d0afe 0xc017800d00b6 0x1d5401987848043)) (q (w 0x863ca80030042 0xc0108029008d 0x16c2bf86bd0c1e 0x1e54000800d0a5a) (w 0x43a000c0c3005e 0xac1c74003803a 0xd0c01a83670a72 0x2414a400d803a)))) (q (q (q (w 0x8e00187928043 0x8a014c0dd0939 0x5c053402b8002 0x2604028402f801a) (w 0x1a7c02580bf05da 0x183c3f086290cae 0x14ac302860b0c1a 0x600087928067)) (q (w 0x1a0201ac00d0ec9 0x25bc05480e300c6 0x1e5c3c58033025e 0x93401a804f0e1e) (w 0x7400b802f07fe 0x1e5402d80010062 0x63c0ad402b8056 0xbe00e815913e6))) (q (q (w 0xa7a018c01d0375 0x9ac09182230486 0x14c0dc81c502f6 0x1d3201ac01d0416) (w 0x5c3b187610d12 0x1ec434a8056806f 0x1d5421680f50f72 0x1e2c24980ab06aa)) (q (w 0xd401b80d90e1e 0x82c14280690062 0x16c00b800500a6 0x4017802b0ef6) (w 0x1d52002c01d0f2a 0xc600e8689056a 0x1e2c01885390ec9 0xc60178785002e))))) (q (q (q (q (w 0xa14387803303dd 0x1ecc3aa872502ae 0x1e2c00e804f0d7e 0x140188785002e) (w 0xbc015877b00b6 0x1e5a002c7950002 0xbe3b285390ffe 0x14c10588490f2d)) (q (w 0x1d52018c01d0d7e 0xbc018879700aa 0x1dec3ca805b000a 0x1600e80010056) (w 0x1e2a015c3230411 0x60008017000a 0x2002c2eb0fed 0x95c057402f8ae2))) (q (q (w 0x4ea018c3e5009a 0xa201ac1070192 0xc5459e4029803a 0x1a7c15589470666) (w 0x183430787e10cae 0x9a01bc08b0c0a 0x2c944cf40278162 0xd600e8034808b)) (q (w 0x11e48d83c10129 0x242c09786250201 0x13c0e4852b006e 0x121201bc01d061a) (w 0x6cc1028155047e 0xb4a026c01d03b6 0x28416f86130022 0x9644dc845f08ae)))) (q (q (q (w 0x1e4a008c49b0626 0x176c164402f805e 0x2952028c01d0dfa 0x414020800b03ee) (w 0x2642ed4057803a 0x1bdc16481050082 0xa400085950b66 0x74017800d07fe)) (q (w 0x14402b86f68083 0x3401480010b2a 0x1bda020c02f0082 0x25452a800b020a) (w 0xa4006804100fe 0x20f2020c02f0ef6 0xffc15e82550176 0x24f43fb4051803a))) (q (q (w 0x7240c3871b00a2 0x15e2ca87630ec2 0x14422982590e45 0x16e00e83ff057a) (w 0x1e3c08f8463004d 0x165401b805b0e1a 0x1c2c0288720804f 0x1e0c0e480050dc6)) (q (w 0x9e02b804f004e 0x57c02880110e31 0x38c05483b08023 0xcc38c896f025e) (w 0x443ac87031372 0x1d343a8808b009e 0x5c2ca80270ea6 0xa4001800d07fe))))))) (q (q (q (w 0x1c3a008c001005e 0x38c3aa818b05d6 0x400880cb008e 0x12844d04011803a) (w 0x40c39284c300a2 0xffc00b87970d92 0x16543b2804f0392 0x9e00b878b0eaa)) (q (w 0x1c3c39282eb0089 0xde00e81c90196 0xcb40368235118d 0x175c15985810036) (w 0x1c41e980170196 0x1e4200dc01d03f6 0x21400d875b006e 0x25452a84a10016))) (q (q (w 0xa4008802700fe 0x42ca800d0006 0xba006c02f002e 0x343bd40118006) (w 0x1b4c02e400d8082 0x2e7412486ef07aa 0x1a4a00dc01d0392 0x1b7c1ea81a11706)) (w 0x57c06b801b0dea 0x124c173830d002e 0x7432186cf0bf6 0x37))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1745020),(1,2039848),(2,4686036001304187576349),(3,15503646772),(4,9187446923794593243177),(6,14295679062),(7,1589821251701121029),(8,1744936),(9,968374535332282392),(10,6789145001034830217362),(11,2040039),(12,4685936918815461417022),(13,41376542017274555088413171389034733592),(14,53),(15,1736825),(16,616559127186065401566869880873),(17,983080),(18,1274548932793524228),(21,77078356174452272745668660),(23,2031829),(24,31133418915280304348667921),(25,695760689273622647452553420808),(26,117110337732755),(28,11843246591219530457113),(31,15090697706924220538905),(37,1945612220541706319),(38,8560140531147125874728),(41,136901613223976),(42,1148557009911996468),(44,1720444883153936415),(47,62871559003799854209179781),(50,959367886371233937),(51,959367887646138420),(53,76472491095887937220517911),(55,828762946817654836),(57,1144040761403605033),(58,14943448036599069745181),(59,12987079838376689000521),(60,2287643984011888607252),(61,1736791),(62,9335173999871111905332),(65,86321663098932),(67,9335174021314205966493),(68,76472491095887937220558993),(70,572010484359159839),(72,626467785619688868159794847880),(75,1148554809278431447),(77,8456708182),(78,1148554808607039641),(82,693273625967052098187840380953),(90,85772108210197),(91,1035945025773289496),(96,896316941429547060),(99,828762947891413044),(102,86321931657268),(104,136903493345433),(106,117108257234996),(109,1121500773102043188),(116,14295834648),(126,17181909032),(130,1121514518138265747),(132,8302034753246343700625),(134,1148554809278128180),(147,968378385771470900),(153,7859002109165579575348),(166,122113315093430844766101542),(171,136901614297140),(174,1013428127752904905),(177,29319587378408007435190284),(181,846774597487591476),(187,76775054655261157344133270),(188,846777896022474804),(189,103366374359080),(200,3837251564191997018129),(209,1013427026496037017),(220,11073388584),(224,11074052148),(226,12282388532),(235,968374536943902772),(240,12618144960200965808201),(243,77380661330763833568460990),(245,1035923583015108649),(247,84631596599089313817501704),(254,6789226065278165745716),(255,8302034745000006516893),(256,4726370945686250496046484801396886),(261,16712015912),(263,37478951172067865758367772),(265,136904768167988),(269,2064469),(271,279245718563242001),(274,1720444884026351671),(275,828762948495392820),(278,175930249420817),(279,97318457409577),(281,9187491968584946090036),(284,1648378493358686257),(285,175930383654953),(286,828760197904244788),(291,574468258676400430279296196660),(300,69825498677279),(303,1121500773101920308),(305,828762948361232436),(310,68010010358585532997468212),(316,1585320400853246025),(317,100615582687284),(319,1139511321576022068),(320,8560248631284561641524),(321,9334881253798960111668),(323,1860043275114045481),(325,279253416688271382),(326,14906365357681660993574),(328,1044959371853865012),(333,140754199961652),(341,210015244574767),(349,6789117975588439728180),(354,1396149423549374502),(356,140754199715892),(357,9445881507353758130336),(358,140204444491977),(362,1135034664614502596),(363,123709756711113),(375,8322211925),(468,126034501605920164077404172),(475,175930383761463),(481,1612345848116158543),(490,136901614051380),(509,31434764813864688064708625),(532,4685909891718998056985),(535,175924880678941),(542,3579082725447514112020),(554,1837521980522930254),(565,123709890871453),(593,4685864846374794895368),(611,572010485164466207),(635,558506281070346284),(643,1736829),(758,222652312633348),(761,1878051627853185044),(765,3547447),(772,3449113),(774,3514649),(801,1720444883154165815),(807,4422080338314117699579800034803847),(812,3547457),(820,3481929),(823,222657145061452),(845,3514721),(848,3383655),(863,3800421132487614603289),(867,572017632124321840),(868,247718872306884616),(881,4685720713594532995080),(886,126457259827241),(895,247718871904206868),(935,139650795937950),(967,1135033560404377661),(985,31133418915280303409061913),(988,3383639),(989,31133308234815862091358230),(990,3383607),(991,2547993),(1005,3579051193653321211926),(1008,3383679),(1010,87421443301508),(1025,9408668240540568117398),(1033,1013428127148531847),(1034,210015244501047),(1038,69822679744550),(1047,3320765255823988736044),(1064,100615582834820),(1066,136904768413849),(1072,117112082866324),(1075,118209782145156),(1081,3837202016899514548232),(1084,139104932864201),(1089,175930383663135),(1091,176480139534374),(1092,279245718563225617),(1094,3579051193653321211912),(1103,1139531116677685405),(1105,175930383720496),(1115,16711753912),(1133,141303955308668),(1136,11437553313091718209561),(1147,117661166788679),(1149,1819630175009447965),(1157,2287643984011888607240),(1169,100066162040855),(1175,9664077865),(1178,954848893111279751),(1186,1787959290313760772),(1192,572010485097603134),(1195,1585336894333083733),(1196,9445881522746920779935),(1213,3542180230654153293840),(1214,3320778767723590647824),(1217,2515249074903823188992562502352900),(1222,99135754491495030974652441),(1223,1720568580225638479),(1224,175930384293947),(1231,1396146123605008409),(1234,222105241526313),(1245,1824027674583752780),(1247,1783495277937418316),(1254,8560257638483815964807),(1257,3800308532600855928854),(1273,139104932864184),(1303,314466089565865014876189204505),(1304,17181909193),(1344,138554371571901),(1356,140204713124024),(1369,123709689569481),(1378,105015642783903),(1381,69824827326495),(1396,175930383761439),(1412,126452360929359),(1486,38387195238940657974698025),(1492,136901546721376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2608213 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x165ce80050e09 0x6c002878f076d 0x165432186cf0cb2 0x40748005802e) (w 0xb5c559401b805e 0xbc1a185390502 0x24bc1fd4027803a 0x2b2c39280650dc2)) (q (w 0xf540d1870f05d6 0x9c37686f70466 0x5c0e4801b0f0a 0x4008800d005e) (w 0x1f9200dc01d061a 0x67409f81450266 0x68c3c78acb0e46 0x1406a878507aa))) (q (q (w 0x165400d80b70dea 0x3401780170002 0x1e12002c01d0022 0x1afc00dc765004e) (w 0xbc00b878b0852 0x440068005061a 0x1c9424a87ba800b 0x7437082bb1246)) (q (w 0x7401880d507aa 0x3407487650dee 0x2ea2013c011005e 0x1bdc00e802f07aa) (w 0x5c3c58005004e 0x114c21e4005805e 0x15a443084170152 0x14e414083dd05aa)))) (q (q (q (w 0xbc00085950686 0x1afc07a8765003a 0x6c0068011000a 0x4400680050d7e) (w 0x1d5401780170f16 0x3645b802e800b 0x5ec01a804d0015 0x55c0e280670372)) (q (w 0xbc105801d005e 0x6e12f800a8023 0x740ab81c50041 0x19c008877b0043) (w 0x140178157038a 0x44c00d4027803a 0x55c0e283291006 0x1ecc392401b803a))) (q (q (w 0x1d9437b801b0f16 0x5c2ca829b0bb6 0x134400881c500ce 0x3440ab800d004e) (w 0x740008005005e 0x25ec116882e8037 0xe0c4c883c30742 0x195c0f082ab131a)) (q (w 0x1ee435087e10cd2 0x7bc302860b0c1a 0x4343cb84a30e4a 0x1d943c288f7009e) (w 0x1bb40ab86f70f16 0x344000801d002e 0x44010800d0036 0x140ab81c500ce))))) (q (q (q (q (w 0x600e8027005e 0x363c98005803e 0x17ca008c07511f5 0x4433786970676) (w 0xc344a8845d11f6 0x7e05488870037 0x58419d83e10751 0xb7433784f70d2e)) (q (w 0x10bc008823b0036 0x254422e83b711f6 0x263c11c4011861a 0x269414682250392) (w 0x29200dc6af1146 0x195c00d402192ae 0x181430687bd0fc2 0x1dc13c80211376))) (q (q (w 0x10c012401b89aa 0x28bc16380930292 0xe840b1888d0fb6 0x136424b897d074a) (w 0x254422e84c709aa 0x1bda012c30d1112 0x7410580278426 0x7429c80268053)) (q (w 0xbe0008770804f 0xa0c06681a10029 0x7c15d4015803a 0x117412c80190e4a) (w 0x64437080150e1e 0x4140e48797061a 0x1d9437683d51532 0x1e5400b86f70f16)))) (q (q (q (w 0xbbc3bd80270052 0x1d5400e800d005e 0x260a00ac0010a0e 0xf40f985fb0096) (w 0xb641238178803f 0xfc3df828c804f 0xa622d84550cde 0x7cc2fd804b12f9)) (q (w 0x1b8c470828b043e 0xc340e480ed011a 0x1e403586e08063 0x2c2436340359112) (w 0x2244c189bf125e 0x5c07180f1128a 0x7418688b700a6 0xa4c00f828a806f))) (q (q (w 0xd405c80371216 0x116c38780310e4a 0x14c0e4879508ba 0x1e2c1868951116e) (w 0x28c446d8379002e 0x43b882ef0ef6 0x10bc0a6401f803a 0x3c32c85fb0bda)) (q (w 0x3c438780250d3e 0xc3437f803501ce 0x43b884c70e4a 0x24bc40e400f86f2) (w 0x14c48580e30112 0x9600e830d116e 0xec02480910dc1 0x3c05a889f004a)))))) (q (q (q (q (q (w 0x72400f84c70e4a 0x22dc518805311b6 0x4943ca82ef0ef6 0x5c3c580010ee2) (w 0x1dc42bb801d0a72 0x9e4010400f8002 0x195432b86090d36 0x7c0138332803f)) (q (w 0x3f446d830d0032 0x40dc80530416 0x17ec1624021803a 0x44199869f041e) (w 0x94c014801f0036 0x21cc4a8801904a2 0x740e4804f061a 0x2564261802a8023))) (q (q (w 0x1c9400888db0f2e 0x1bb402781c90d92 0x1d9400b878b0042 0xbbc3bd8795001e) (w 0x15dc00e80010ee2 0x1dc400680150eaa 0x740b5400f8002 0x5600e81c48023)) (q (w 0x36a00cc01d0381 0x740fe401b803a 0x8600e8226803f 0x83a012c01d0479) (w 0x741314027803a 0xae00e82c88053 0x9fa018c01d04f5 0x741484035803a)))) (q (q (q (w 0xee00e8054806f 0x1a01ec01d00dd 0x740634007803a 0x10600e80c0807f) (w 0xf52021c01d02ad 0x740414045803a 0x12600e826c808f 0x14a025c01d00f9)) (q (w 0x740eb404d803a 0x7600e812680a3 0x15cc3c9804513e5 0x1e5400787850dee) (w 0x1160178577005e 0x1812007c00f0f09 0x5742354053850e 0x2c24484070212))) (q (q (w 0xfdc02f89cd102a 0x93c49786cf034a 0x3b44cf89d30bf6 0x4202ac1c9061a) (w 0xdc280856b1502 0x7fc0238019068e 0x12c440981990092 0x1ca008c0550e4a)) (q (w 0x1e54008870f05d6 0x22dc43c8539009a 0x3c02280050f26 0x8a008c5030b66) (w 0x14c0974019800a 0x86a011c125016a 0x143c98023010e 0x13c37187250962))))) (q (q (q (q (w 0x443b280190392 0x1140008771001e 0x5c0064005861a 0x1c92002c0050f16) (w 0x11ac16581990d92 0x13c18081c90046 0xc0f387650f16 0x175c25782cd002e)) (q (w 0x26c3cb8793012e 0x3c0228421000a 0x1ea001c0010ee2 0xc002c77b0002) (w 0x219c01e40038eaa 0x3e0018015004a 0x193a008c577005d 0xe5c1cd822f079a))) (q (q (w 0x1d3c21c802d0352 0x2c100803f02ee 0xd400e80510082 0x3c018885510a2) (w 0x1c00a803b0dee 0x6400180430012 0x2742ed802a8013 0x5f400486f70017)) (q (w 0x12a00ac00d0006 0xc00d8009063e 0x24d40148ac48013 0x2c00180010dce) (w 0xfc01081eb0012 0x54009801b007a 0x340218019000e 0x16401340098006)))) (q (q (q (w 0x181401982530fc2 0x4bc11d8ae91106 0x2a402780390f2e 0x1e1400787650076) (w 0x22dc003878b0f2a 0xbc00680030086 0xbc2bb80190012 0x7ac01489348017)) (q (w 0x6c01f8021158a 0x1c000811d003e 0x1c9400180430032 0x3400481250016) (w 0x27cc00887948003 0x3400080030086 0xa 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h32 h44 h56 h58 h64 h108 h114 h120 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2608213 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1025,(R u121 Z2096 121),Z3417⟩,⟨Z344,(R Z1337 u122 122),Z2374,Z3710⟩,⟨Z539,Z1553,(R (R u114 Z2593 114) u122 122),Z3943⟩,⟨(R Z748 u16 16),(R Z1840 u44 44),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4132⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1105 85),Z2170,Z3501⟩,⟨(R u65 Z447 65),(R Z1391 u123 123),Z2399,Z3784⟩,⟨Z559,Z1592,(R Z2645 u123 123),Z3972⟩,⟨Z814,(R u37 Z1906 37),Z3198,Z814⟩⟩,⟨⟨Z152,(R u85 Z1159 85),(R u37 Z2285 37),Z3566⟩,⟨Z488,(R Z1446 u96 96),Z2426,Z3868⟩,⟨(R Z615 u108 108),(R u114 Z1750 114),Z2753,Z4038⟩,⟨(R u114 Z929 114),(R u37 Z1959 37),Z3245,(R u114 Z929 114)⟩⟩,⟨⟨Z181,(R u121 Z1268 121),Z2344,Z3645⟩,⟨Z507,(R u32 Z1511 32),(R Z2482 u108 108),(R (R Z3914 u56 56) u120 120)⟩,⟨Z688,Z1797,(R (R Z2856 u117 117) u120 120),Z4105⟩,⟨Z979,Z2022,Z3317,Z979⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1039,(R u121 Z2109 121),Z3434⟩,⟨Z401,Z1341,Z2382,Z3722⟩,⟨Z544,(R u32 Z1558 32),Z2613,Z3951⟩,⟨Z771,(R Z1865 u108 108),(R u121 Z3132 121),Z4140⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1109 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3512⟩,⟨Z459,Z1423,Z2411,Z3820⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1598,Z2656,Z3979⟩,⟨(R Z827 u96 96),Z1931,(R Z3205 u122 122),(R Z827 u96 96)⟩⟩,⟨⟨Z158,(R u85 Z1169 85),(R u101 Z2316 101),Z3578⟩,⟨Z495,(R u85 Z1475 85),Z2430,Z3881⟩,⟨(R Z644 u5 5),(R u114 Z1755 114),(R u114 Z2798 114),Z4048⟩,⟨Z945,(R u37 Z1972 37),(R Z3258 u123 123),Z945⟩⟩,⟨⟨Z185,(R u121 Z1280 121),Z2358,Z3656⟩,⟨Z516,(R u32 Z1515 32),(R Z2486 u108 108),Z3922⟩,⟨Z700,Z1801,(R u121 Z2942 121),Z4112⟩,⟨(R Z983 u81 81),(R Z2035 u56 56),Z3322,(R Z983 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1060 85),Z2148,Z3445⟩,⟨(R u1 Z408 1),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2387,Z3752⟩,⟨Z548,(R u32 Z1562 32),(R Z2619 u59 59),Z3959⟩,⟨Z775,(R Z1869 u108 108),(R u121 Z3144 121),Z4153⟩⟩,⟨⟨(R u65 Z127 65),Z1129,Z2211,Z3519⟩,⟨Z470,Z1430,Z2415,Z3830⟩,⟨Z594,(R Z1603 u96 96),(R u114 Z2676 114),Z4022⟩,⟨(R (R Z908 u17 17) u50 50),(R u101 Z1935 101),(R Z3210 u122 122),(R (R Z908 u17 17) u50 50)⟩⟩,⟨⟨Z164,(R u32 Z1187 32),Z2325,Z3614⟩,⟨Z499,(R u85 Z1488 85),Z2435,Z3895⟩,⟨Z656,Z1765,Z2823,Z4056⟩,⟨(R Z959 u17 17),(R u101 Z1995 101),(R Z3263 u123 123),(R Z959 u17 17)⟩⟩,⟨⟨Z287,(R (R Z1309 u25 25) u28 28),Z2365,Z3665⟩,⟨Z520,Z1533,(R u114 Z2579 114),Z3930⟩,⟨Z713,Z1811,(R u58 (R u57 Z2947 57) 58),(R (R Z4120 u56 56) u120 120)⟩,⟨Z996,Z2048,Z3328,Z996⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u21 Z1077 21),(R (R Z2166 u108 108) u122 122),Z3454⟩,⟨(R u65 Z440 65),Z1372,Z2391,Z3760⟩,⟨Z555,Z1571,Z2639,Z3965⟩,⟨Z807,(R u101 Z1891 101),Z3186,Z4165⟩⟩,⟨⟨Z139,(R u21 Z1133 21),(R (R Z2221 u108 108) u123 123),Z3525⟩,⟨Z474,Z1440,Z2420,Z3861⟩,⟨Z603,Z1712,(R u114 Z2687 114),Z4031⟩,⟨(R u114 Z924 114),(R u101 Z1939 101),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u114 Z924 114)⟩⟩,⟨⟨Z176,(R Z1205 u56 56),Z2333,Z3619⟩,⟨Z503,Z1500,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3902⟩,⟨(R Z668 u69 69),Z1775,Z2850,Z4063⟩,⟨Z969,(R u101 Z2000 101),Z3302,Z969⟩⟩,⟨⟨Z333,Z1325,Z2370,Z3672⟩,⟨Z530,Z1545,(R (R u114 Z2588 114) u122 122),Z3937⟩,⟨Z722,Z1818,(R u58 (R u57 Z2953 57) 58),Z4124⟩,⟨(R Z1014 u28 28),(R Z2058 u120 120),Z3337,(R Z1014 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1036,(R u121 Z2100 121),Z3427⟩,⟨Z346,(R Z1338 u122 122),Z2375,Z3716⟩,⟨Z541,(R u32 Z1554 32),Z2594,Z3945⟩,⟨(R Z749 u16 16),(R Z1842 u44 44),(R (R Z3100 u122 122) u123 123),Z4134⟩⟩,⟨⟨Z87,(R u85 Z1106 85),Z2188,Z3505⟩,⟨(R u65 Z449 65),(R Z1392 u123 123),Z2401,Z3789⟩,⟨Z560,Z1595,(R Z2646 u123 123),Z3974⟩,⟨Z816,(R u37 Z1907 37),Z3199,Z816⟩⟩,⟨⟨Z155,(R u85 Z1166 85),(R u101 Z2304 101),Z3572⟩,⟨Z489,Z1447,Z2427,Z3874⟩,⟨(R Z616 u108 108),(R u114 Z1752 114),(R (R (R Z2775 u50 50) u53 53) u56 56),Z4041⟩,⟨(R Z930 u81 81),(R u37 Z1961 37),Z3247,(R Z930 u81 81)⟩⟩,⟨⟨Z182,(R u121 Z1271 121),Z2345,Z3649⟩,⟨Z512,(R u32 Z1512 32),(R Z2483 u108 108),Z3916⟩,⟨(R Z693 u16 16),Z1798,(R u121 Z2939 121),Z4107⟩,⟨Z980,Z2026,Z3318,Z980⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1041,(R Z2112 u97 97),Z3436⟩,⟨Z402,(R (R Z1362 u25 25) u28 28),Z2383,Z3724⟩,⟨Z545,(R u32 Z1559 32),(R (R Z2615 u49 49) u59 59),Z3952⟩,⟨Z772,(R Z1866 u108 108),(R u121 Z3137 121),(R (R Z4150 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1110 85),(R (R Z2195 u44 44) u59 59),Z3514⟩,⟨Z460,Z1424,Z2412,Z3821⟩,⟨(R (R Z589 u28 28) u44 44),Z1599,Z2657,Z3980⟩,⟨Z883,(R u101 Z1932 101),(R Z3206 u122 122),Z883⟩⟩,⟨⟨Z159,(R u85 Z1170 85),(R u101 Z2317 101),Z3579⟩,⟨Z496,(R u85 Z1481 85),Z2431,Z3883⟩,⟨Z645,(R u114 Z1757 114),Z2799,Z4049⟩,⟨Z954,(R u101 Z1985 101),(R Z3259 u123 123),Z954⟩⟩,⟨⟨Z187,(R Z1282 u81 81),Z2359,Z3658⟩,⟨Z517,(R u32 Z1516 32),(R Z2487 u108 108),Z3923⟩,⟨Z707,Z1808,(R u121 Z2943 121),Z4113⟩,⟨(R Z985 u81 81),Z2042,Z3323,(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1062 85),Z2150,Z3449⟩,⟨(R u1 Z417 1),(R (R Z1366 u28 28) u59 59),Z2388,Z3756⟩,⟨Z550,(R u32 Z1563 32),Z2627,Z3960⟩,⟨Z776,(R Z1870 u108 108),(R Z3155 u117 117),(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1130 21),(R (R Z2217 u108 108) u123 123),Z3521⟩,⟨Z471,Z1434,Z2416,Z3854⟩,⟨Z596,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u114 Z2677 114),Z4023⟩,⟨Z920,(R u101 Z1936 101),Z3211,Z920⟩⟩,⟨⟨Z172,(R u32 Z1193 32),Z2329,Z3615⟩,⟨Z500,(R u85 Z1490 85),(R (R Z2456 u44 44) u64 64),Z3896⟩,⟨Z660,Z1770,Z2824,Z4058⟩,⟨(R Z962 u17 17),(R u101 Z1996 101),Z3291,(R Z962 u17 17)⟩⟩,⟨⟨Z288,Z1316,Z2366,Z3666⟩,⟨Z521,Z1536,(R u114 Z2580 114),Z3931⟩,⟨Z715,(R Z1813 u97 97),(R u58 (R u57 Z2949 57) 58),Z4121⟩,⟨Z1008,Z2050,Z3331,Z1008⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u21 Z1078 21),(R (R Z2167 u108 108) u122 122),Z3467⟩,⟨(R u65 Z441 65),Z1375,Z2392,Z3762⟩,⟨Z556,Z1572,(R Z2641 u123 123),Z3969⟩,⟨Z808,(R u101 Z1895 101),Z3187,Z4166⟩⟩,⟨⟨Z141,(R u21 Z1142 21),(R Z2222 u123 123),Z3545⟩,⟨Z475,(R Z1441 u96 96),Z2421,Z3863⟩,⟨Z612,Z1723,(R u114 Z2688 114),Z4032⟩,⟨(R u114 Z925 114),(R u101 Z1940 101),(R (R Z3236 u59 59) u64 64),(R u114 Z925 114)⟩⟩,⟨⟨Z177,Z1214,Z2340,Z3620⟩,⟨Z504,(R u32 Z1501 32),Z2475,Z3906⟩,⟨(R Z669 u69 69),Z1785,Z2851,Z4064⟩,⟨Z970,Z2009,(R (R Z3314 u96 96) u120 120),Z970⟩⟩,⟨⟨Z334,Z1326,Z2371,Z3689⟩,⟨Z531,Z1546,(R (R u114 Z2589 114) u122 122),Z3938⟩,⟨Z723,Z1825,(R u58 (R u57 Z2956 57) 58),(R (R Z4129 u56 56) u120 120)⟩,⟨(R Z1015 u28 28),(R Z2060 u120 120),Z3339,(R Z1015 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1037,(R u121 Z2102 121),Z3432⟩,⟨(R Z352 u69 69),(R Z1339 u122 122),Z2377,Z3719⟩,⟨Z542,(R u32 Z1556 32),Z2600,Z3949⟩,⟨Z751,(R Z1843 u44 44),(R (R (R Z3101 u108 108) u122 122) u123 123),(R (R Z4137 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1107 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3508⟩,⟨(R u65 Z450 65),(R Z1393 u123 123),Z2408,Z3792⟩,⟨Z565,Z1596,Z2647,(R (R Z3977 u56 56) u120 120)⟩,⟨Z818,(R u37 Z1909 37),Z3200,Z818⟩⟩,⟨⟨Z156,(R u85 Z1167 85),(R u101 Z2310 101),Z3575⟩,⟨Z491,(R u21 Z1449 21),Z2428,Z3875⟩,⟨(R Z617 u108 108),Z1753,(R u114 Z2796 114),(R (R Z4046 u56 56) u120 120)⟩,⟨Z936,(R u37 Z1969 37),Z3251,Z936⟩⟩,⟨⟨Z183,(R u121 Z1274 121),Z2354,Z3651⟩,⟨Z513,(R u32 Z1513 32),(R Z2484 u108 108),Z3918⟩,⟨(R Z694 u16 16),Z1799,(R u121 Z2940 121),(R (R Z4110 u56 56) u120 120)⟩,⟨Z981,Z2029,Z3319,Z981⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1044 21),Z2117,Z3437⟩,⟨Z404,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2385,Z3746⟩,⟨Z546,(R u32 Z1560 32),(R (R Z2616 u49 49) u59 59),Z3954⟩,⟨Z773,Z1867,(R u121 Z3138 121),Z4151⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1111 85),(R (R Z2196 u41 41) u59 59),Z3515⟩,⟨Z462,Z1428,Z2413,Z3823⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z1600 u96 96),Z2667,Z4017⟩,⟨Z894,(R u101 Z1933 101),(R Z3207 u122 122),Z894⟩⟩,⟨⟨Z160,(R u85 Z1171 85),(R u101 Z2320 101),Z3602⟩,⟨Z497,(R u85 Z1482 85),Z2432,Z3885⟩,⟨Z647,(R u114 Z1758 114),(R (R Z2803 u117 117) u120 120),Z4053⟩,⟨Z956,(R u101 Z1986 101),(R Z3260 u123 123),Z956⟩⟩,⟨⟨Z191,Z1288,Z2361,Z3661⟩,⟨Z518,Z1525,(R u121 (R u114 Z2516 114) 121),Z3924⟩,⟨Z709,Z1809,(R u121 Z2944 121),Z4114⟩,⟨Z989,Z2044,Z3325,Z989⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1066 85),Z2152,Z3451⟩,⟨(R u65 Z434 65),Z1369,Z2389,Z3758⟩,⟨Z551,Z1566,Z2630,Z3963⟩,⟨Z804,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3158,(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1131 21),(R (R Z2219 u108 108) u123 123),Z3522⟩,⟨Z472,Z1435,Z2417,Z3858⟩,⟨Z597,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2681,Z4024⟩,⟨(R u114 Z922 114),(R u101 Z1937 101),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u114 Z922 114)⟩⟩,⟨⟨Z174,(R u32 Z1196 32),Z2330,Z3616⟩,⟨Z501,(R u85 Z1493 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3897⟩,⟨(R Z665 u69 69),Z1773,(R (R Z2829 u53 53) u56 56),(R (R Z4061 u56 56) u120 120)⟩,⟨Z967,(R u101 Z1997 101),Z3293,Z967⟩⟩,⟨⟨(R Z298 u69 69),Z1317,Z2367,Z3668⟩,⟨Z522,Z1543,(R u114 Z2583 114),Z3933⟩,⟨Z719,(R Z1814 u97 97),(R u58 (R u57 Z2950 57) 58),Z4122⟩,⟨(R Z1010 u28 28),Z2052,Z3333,(R Z1010 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u85 Z1103 85),(R Z2168 u122 122),Z3488⟩,⟨(R u65 Z443 65),(R Z1389 u123 123),Z2394,Z3763⟩,⟨Z557,Z1573,(R Z2642 u123 123),Z3970⟩,⟨Z810,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3192,Z810⟩⟩,⟨⟨Z149,(R u85 Z1156 85),Z2276,Z3546⟩,⟨Z484,(R Z1442 u96 96),Z2424,Z3864⟩,⟨(R Z613 u108 108),(R (R Z1737 u33 33) u50 50),(R u114 Z2689 114),Z4033⟩,⟨(R u114 Z927 114),(R u101 Z1941 101),Z3239,(R u114 Z927 114)⟩⟩,⟨⟨Z178,(R (R Z1230 u96 96) u120 120),Z2342,Z3635⟩,⟨Z505,(R u32 Z1503 32),Z2476,Z3907⟩,⟨(R Z670 u69 69),(R Z1788 u33 33),Z2852,Z4103⟩,⟨Z971,Z2011,(R (R Z3315 u96 96) u120 120),Z971⟩⟩,⟨⟨Z335,Z1328,Z2372,Z3690⟩,⟨Z532,(R Z1547 u96 96),(R (R u114 Z2591 114) u122 122),Z3939⟩,⟨Z724,Z1837,Z3052,Z4130⟩,⟨Z1017,(R Z2061 u120 120),Z3341,Z1017⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1038,(R u121 Z2106 121),Z3433⟩,⟨Z400,(R Z1340 u122 122),Z2379,Z3721⟩,⟨Z543,(R u32 Z1557 32),Z2604,Z3950⟩,⟨Z755,(R Z1844 u44 44),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4139⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1108 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3510⟩,⟨Z455,Z1422,Z2409,Z3810⟩,⟨Z567,Z1597,Z2655,Z3978⟩,⟨(R Z826 u96 96),(R u37 Z1910 37),Z3204,(R Z826 u96 96)⟩⟩,⟨⟨Z157,(R u85 Z1168 85),(R u101 Z2313 101),Z3577⟩,⟨Z492,(R u21 Z1455 21),Z2429,Z3880⟩,⟨(R Z643 u5 5),(R u114 Z1754 114),(R u114 Z2797 114),Z4047⟩,⟨Z943,(R u37 Z1970 37),Z3252,Z943⟩⟩,⟨⟨Z184,(R u121 Z1277 121),Z2356,Z3654⟩,⟨Z515,(R u32 Z1514 32),Z2485,Z3919⟩,⟨Z698,Z1800,(R u121 Z2941 121),Z4111⟩,⟨Z982,(R Z2034 u56 56),Z3321,Z982⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2139 u41 41) u44 44),Z3439⟩,⟨Z405,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2386,Z3747⟩,⟨Z547,(R u32 Z1561 32),(R (R Z2618 u49 49) u59 59),(R (R Z3957 u56 56) u120 120)⟩,⟨Z774,(R Z1868 u108 108),(R u121 Z3143 121),Z4152⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1112 85),Z2207,Z3517⟩,⟨Z463,Z1429,Z2414,Z3824⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z1601 u96 96),(R u114 Z2675 114),Z4018⟩,⟨Z897,(R u101 Z1934 101),(R Z3209 u122 122),Z897⟩⟩,⟨⟨Z161,Z1182,(R u101 Z2322 101),Z3613⟩,⟨Z498,(R u85 Z1487 85),Z2433,Z3886⟩,⟨Z648,(R Z1760 u97 97),Z2806,Z4054⟩,⟨(R Z957 u17 17),(R u101 Z1987 101),(R Z3262 u123 123),(R Z957 u17 17)⟩⟩,⟨⟨Z284,Z1305,Z2362,Z3663⟩,⟨Z519,Z1532,(R u114 Z2573 114),Z3928⟩,⟨Z712,Z1810,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4115⟩,⟨Z995,Z2046,Z3327,Z995⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2164 u108 108) u122 122),Z3452⟩,⟨(R u65 Z437 65),Z1370,Z2390,Z3759⟩,⟨Z554,Z1569,Z2636,Z3964⟩,⟨Z805,(R u101 Z1889 101),(R (R Z3182 u61 61) u64 64),(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1132 21),(R (R Z2220 u108 108) u123 123),Z3524⟩,⟨Z473,Z1436,Z2418,Z3860⟩,⟨Z599,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2682,(R (R Z4030 u56 56) u120 120)⟩,⟨Z923,(R u101 Z1938 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z923⟩⟩,⟨⟨Z175,(R u32 Z1199 32),Z2332,Z3618⟩,⟨Z502,Z1496,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3900⟩,⟨(R Z666 u69 69),Z1774,Z2849,Z4062⟩,⟨Z968,(R u101 Z1998 101),Z3296,Z968⟩⟩,⟨⟨Z331,Z1322,Z2368,Z3670⟩,⟨Z525,Z1544,(R u114 Z2586 114),(R (R Z3936 u56 56) u120 120)⟩,⟨Z720,(R Z1817 u97 97),(R u58 (R u57 Z2952 57) 58),Z4123⟩,⟨(R Z1013 u28 28),Z2055,Z3335,(R Z1013 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u85 Z1104 85),(R (R Z2169 u108 108) u122 122),Z3500⟩,⟨(R u65 Z446 65),(R Z1390 u123 123),Z2395,Z3764⟩,⟨Z558,Z1591,(R Z2644 u123 123),Z3971⟩,⟨Z812,Z1905,Z3193,Z812⟩⟩,⟨⟨Z150,(R u85 Z1157 85),(R u37 Z2278 37),Z3564⟩,⟨Z486,(R Z1445 u96 96),Z2425,Z3866⟩,⟨(R Z614 u108 108),Z1749,Z2693,Z4034⟩,⟨(R u114 Z928 114),Z1957,Z3240,(R u114 Z928 114)⟩⟩,⟨⟨Z180,(R u121 Z1265 121),Z2343,Z3641⟩,⟨Z506,(R u32 Z1504 32),Z2477,Z3911⟩,⟨Z671,Z1796,(R (R Z2855 u117 117) u120 120),Z4104⟩,⟨Z972,Z2016,(R (R Z3316 u96 96) u120 120),Z972⟩⟩,⟨⟨Z343,(R Z1336 u122 122),Z2373,Z3708⟩,⟨Z538,(R Z1550 u96 96),(R (R u114 Z2592 114) u122 122),Z3940⟩,⟨(R Z747 u16 16),(R Z1839 u44 44),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4131⟩,⟨Z1020,(R u121 Z2093 121),Z3352,Z1020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
