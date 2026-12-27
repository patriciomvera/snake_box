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
private def s2610125 : Store4 := (node (node (node (node (node (lf 286725) (lf 4228259887) (lf 53332690034775) (lf 3359103)) (node (lf 918828892453707908) (lf 8389107771) (lf 2072813) (lf 10604036126)) (node (lf 84022336846697872777953286) (lf 954875284410613892) (lf 141304359002337) (lf 123157516910646)) (node (lf 8191210140627843104910) (lf 14430150867) (lf 3440961) (lf 17046683755))) (node (node (lf 2483134469) (lf 3288702993) (lf 123710025162959) (lf 9664659472)) (node (lf 7674638256168252833928) (lf 1135011022429913260) (lf 140203773255855) (lf 1335368)) (node (lf 118209782210711) (lf 1477224663142137864) (lf 3482023) (lf 1597542)) (node (lf 319523) (lf 52232641372183) (lf 3195211) (lf 319523))) (node (node (lf 2617434119) (lf 103915996881045) (lf 53332690051153) (lf 10201382936)) (node (lf 46732801155093) (lf 69823216607263) (lf 1024053) (lf 12080021544)) (node (lf 828750302635262088) (lf 13758931085) (lf 3522841) (lf 16912449608)) (node (lf 100067236438178) (lf 14967070931) (lf 3342685) (lf 100067236438178))) (node (node (lf 22541666164741) (lf 855785096552431766) (lf 15906414757) (lf 10469818396)) (node (lf 117108525670533) (lf 21475328048) (lf 1139548160517701820) (lf 13087703092)) (node (lf 103914654638235) (lf 16040845519) (lf 3162411) (lf 139652339056726)) (node (lf 1925307) (lf 139103322218715) (lf 3285391) (lf 1925307)))) (node (node (node (lf 1335429) (lf 7449600047) (lf 69825498701911) (lf 3539327)) (node (lf 113810124972175) (lf 4094009373) (lf 16980484269) (lf 138549069316126)) (node (lf 118207768879251) (lf 56630687899719) (lf 3162371) (lf 12214796342)) (node (lf 88521357631633) (lf 14430134419) (lf 3547567) (lf 139654889193596))) (node (node (lf 9463472261) (lf 11879686289) (lf 123710025097375) (lf 86871619387416)) (node (lf 10134659219) (lf 4228341791) (lf 1153052362329948336) (lf 14362632278)) (node (lf 13745439023113) (lf 1695939) (lf 3326217) (lf 1597560)) (node (lf 1859747) (lf 1540282755446259734) (lf 3342667) (lf 1859747))) (node (node (lf 11208302727) (lf 846776247694688404) (lf 193520556802128) (lf 138548666662936)) (node (lf 86321931657363) (lf 105015642808479) (lf 16980599003) (lf 589864)) (node (lf 87421711769747) (lf 5436465223) (lf 3522845) (lf 14227914836)) (node (lf 1333091880732508168) (lf 53332555817045) (lf 3408225) (lf 1333091880732508168))) (node (node (lf 40134926016521) (lf 12416630936) (lf 196819964190758) (lf 139648446742556)) (node (lf 1237015) (lf 1614019) (lf 210015244632158) (lf 123157382692916)) (node (lf 121508719730829) (lf 53331750412361) (lf 3326251) (lf 15033368672)) (node (lf 4094042157) (lf 123709890928845) (lf 3252619) (lf 4094042157)))) (node (node (node (lf 1597575) (lf 11745419407) (lf 69825498701855) (lf 10939924496)) (node (lf 113811198828687) (lf 103916399665309) (lf 69826438291535) (lf 12080021539)) (node (lf 100615582834823) (lf 98531217785703672605851654) (lf 3252619) (lf 1597512)) (node (lf 123705863954577) (lf 117112149942421) (lf 3342661) (lf 123705863954577))) (node (node (lf 11074117765) (lf 12148170899) (lf 140202699612319) (lf 98966247473176)) (node (lf 29138736029715) (lf 8523341879) (lf 1859795) (lf 1335403)) (node (lf 88520954929301) (lf 5436448837) (lf 3211543) (lf 17047249022)) (node (lf 12148056197) (lf 122060220809366) (lf 3391829) (lf 12148056197))) (node (node (lf 13355901063) (lf 170428463505446) (lf 1013431976714698912) (lf 10469310492)) (node (lf 117110136283283) (lf 860289795624386718) (lf 2072701) (lf 835624)) (node (lf 120407194820755) (lf 7449862223) (lf 3326245) (lf 138552693194836)) (node (lf 10994736881380318609442) (lf 68725987057749) (lf 3539297) (lf 10994736881380318609442))) (node (node (lf 84122371432581) (lf 4094124059) (lf 893035) (lf 98966650126366)) (node (lf 17044108140551) (lf 1613893) (lf 141304358756543) (lf 12080578612)) (node (lf 1302559) (lf 53331750363153) (lf 3359031) (lf 1925222)) (node (lf 12684992677) (lf 123709890863261) (lf 3473785) (lf 12684992677)))) (node (node (node (lf 872488965) (lf 8781505959783715618958) (lf 105785658223678075989245982) (lf 116557896908816)) (node (lf 7674566190327676371080) (lf 139100905971885) (lf 13503584176538449985582) (lf 1597475)) (node (lf 118208171532435) (lf 44535120453641) (lf 3326211) (lf 14362894422)) (node (lf 1008894837821505688) (lf 117112082825364) (lf 3457353) (lf 1008894837821505688))) (node (node (lf 13221798021) (lf 33538661720085) (lf 140202699514015) (lf 10201137176)) (node (lf 29139004497941) (lf 69823216705591) (lf 1024121) (lf 16912449571)) (node (lf 6789122479188201341064) (lf 7315497029) (lf 3408153) (lf 835656)) (node (lf 56628540153895) (lf 6376104027) (lf 3490135) (lf 56628540153895))) (node (node (lf 22541666164743) (lf 101717107859607) (lf 1153045214430625952) (lf 10469572636)) (node (lf 99516071190661) (lf 175926021685296) (lf 139104127525053) (lf 16912449576)) (node (lf 33537050976269) (lf 14027448463) (lf 3424553) (lf 14362173526)) (node (lf 1433763) (lf 68725987057693) (lf 3178861) (lf 1433763))) (node (node (lf 86321394720901) (lf 9224227824150620029082) (lf 1925347) (lf 10603790366)) (node (lf 47830433718279) (lf 11953868503918561476612) (lf 1153061709118423230) (lf 13087719478)) (node (lf 10551960982613777367054) (lf 14027448465) (lf 3522871) (lf 983147)) (node (lf 15906218125) (lf 139103053717661) (lf 3219847) (lf 15906218125))))) (node (node (node (node (lf 286727) (lf 3288719375) (lf 69825498701915) (lf 3383707)) (node (lf 87420906365063) (lf 4094074925) (lf 1941709) (lf 10604077086)) (node (lf 84023517546408279781031942) (lf 1630279) (lf 17249067233) (lf 12214648886)) (node (lf 8191210140627843072142) (lf 14698586323) (lf 3473729) (lf 17047576702))) (node (node (lf 2483200005) (lf 3288670225) (lf 140202833862871) (lf 138548129792016)) (node (lf 1204243) (lf 1135011022429847708) (lf 1144045712696787118) (lf 14227767331)) (node (lf 118209782145159) (lf 12175328519692063703106) (lf 3514795) (lf 1925187)) (node (lf 1351843) (lf 188022797295686) (lf 3244363) (lf 1351843))) (node (node (lf 4764917767) (lf 846777897163571364) (lf 1585320401457348688) (lf 10201423896)) (node (lf 29139004465157) (lf 105015911309471) (lf 696373) (lf 12214255656)) (node (lf 1269787) (lf 15906611405) (lf 3293467) (lf 17046683720)) (node (lf 95668720124038) (lf 14967070875) (lf 3211615) (lf 95668720124038))) (node (node (lf 40133852209157) (lf 855784546461073558) (lf 129757540286628) (lf 15771861020)) (node (lf 117110136348821) (lf 1597507) (lf 1153060608667254972) (lf 12080185396)) (node (lf 103914386186381) (lf 14966972559) (lf 3244331) (lf 15033221216)) (node (lf 1053944579064430754) (lf 139103053766869) (lf 3309935) (lf 1053944579064430754)))) (node (node (node (lf 1597573) (lf 11879702695) (lf 53332690001951) (lf 83572547584016)) (node (lf 113811198713999) (lf 8389107757) (lf 16980484301) (lf 139648580960286)) (node (lf 87421443301511) (lf 47833655336967) (lf 3187075) (lf 138550679928886)) (node (lf 123705863954589) (lf 1744981) (lf 3178821) (lf 123705863954589))) (node (node (lf 10000343173) (lf 97318457409680) (lf 140202833862815) (lf 10200834072)) (node (lf 7748434236364146507923) (lf 8523341883) (lf 2056419) (lf 15033720928)) (node (lf 153933305790484) (lf 1794255) (lf 3457297) (lf 16912449603)) (node (lf 1351717) (lf 1540282755446259734) (lf 3391821) (lf 1351717))) (node (node (lf 13355786375) (lf 846777897163456660) (lf 123710025212065) (lf 139648178307096)) (node (lf 99516071190675) (lf 140200551833775) (lf 16980598971) (lf 14227767336)) (node (lf 102815008792731) (lf 7449747535) (lf 3522847) (lf 14227955796)) (node (lf 1333091880732491784) (lf 68725987057755) (lf 3440993) (lf 1333091880732491784))) (node (node (lf 40134926082057) (lf 12416614552) (lf 196819494158374) (lf 10603487262)) (node (lf 17044108140563) (lf 1630403) (lf 210015244632126) (lf 12080431156)) (node (lf 8117288054694580748428) (lf 53331750412305) (lf 3178801) (lf 138553498501216)) (node (lf 7315267629) (lf 139103322218709) (lf 3375481) (lf 7315267629)))) (node (node (node (lf 1335443) (lf 16040452263) (lf 69825364451415) (lf 9664004112)) (node (lf 10035389073414974177288) (lf 139100906021045) (lf 69826438291503) (lf 12080930868)) (node (lf 118207768879239) (lf 118211393151111) (lf 3260675) (lf 14227767363)) (node (lf 88521223381137) (lf 121510330671253) (lf 3227975) (lf 88521223381137))) (node (node (lf 13221601413) (lf 12550856883) (lf 140202699579599) (lf 100065759117336)) (node (lf 46730922074131) (lf 4228243487) (lf 1859763) (lf 1925283)) (node (lf 101715631349911) (lf 6241787981) (lf 3277079) (lf 14227767368)) (node (lf 810742502000967812) (lf 118211594469526) (lf 3359063) (lf 810742502000967812))) (node (node (lf 13356032135) (lf 170428463505430) (lf 1153045214564941984) (lf 98966515908636)) (node (lf 86321931657349) (lf 1144019321196298414) (lf 1711436585126035516) (lf 876584)) (node (lf 120409073901723) (lf 14027448519) (lf 3211559) (lf 139652204838996)) (node (lf 1433773) (lf 53332555767837) (lf 3359079) (lf 1433773))) (node (node (lf 83572078723204) (lf 12819341499) (lf 909419) (lf 100066161770526)) (node (lf 30238650343447) (lf 46734412161093) (lf 140203773386943) (lf 138550545711156)) (node (lf 52228882882575) (lf 12396576851988690042896) (lf 3424567) (lf 983142)) (node (lf 11611185293) (lf 139103322218653) (lf 3506553) (lf 11611185293)))) (node (node (node (lf 1409359877) (lf 1450033) (lf 123710025195735) (lf 117657408552976)) (node (lf 7674638247921714299016) (lf 139100905971869) (lf 17114718415) (lf 1335363)) (node (lf 118209782145171) (lf 1477224663142154308) (lf 3350935) (lf 15033172035)) (node (lf 1008894837687255184) (lf 990909030104334484) (lf 3490121) (lf 1008894837687255184))) (node (node (lf 7231862348606289805445) (lf 1387141674136010772) (lf 9371954918371161194702) (lf 116558433779736)) (node (lf 46731190542357) (lf 69823216705567) (lf 991317) (lf 16912769148)) (node (lf 720660063086346376) (lf 100344827939109294114897932) (lf 3424537) (lf 876616)) (node (lf 56627600613383) (lf 6241869851) (lf 3539287) (lf 56627600613383))) (node (node (lf 40133852209159) (lf 855785096552530086) (lf 1941701) (lf 116558702215196)) (node (lf 117108257235077) (lf 21475344444) (lf 1153060609606910172) (lf 17046683688)) (node (lf 51131384569869) (lf 14966972615) (lf 3457321) (lf 15772336214)) (node (lf 1532079) (lf 68725718491165) (lf 3309933) (lf 1532079))) (node (node (lf 112709673787525) (lf 1548349) (lf 2056427) (lf 116558836432926)) (node (lf 47832447000599) (lf 14295867589) (lf 1153061708313116862) (lf 12214403126)) (node (lf 7010483411371519295630) (lf 15101206733) (lf 3277117) (lf 1925240)) (node (lf 8707709976289488437388) (lf 139103053652125) (lf 3375485) (lf 8707709976289488437388))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449485359) (lf 53332690034719) (lf 3441023)) (node (lf 96216999387271) (lf 4094074909) (lf 1941677) (lf 15771877406)) (node (lf 87421443301523) (lf 47834058006599) (lf 17249050849) (lf 12214689846)) (node (lf 8191210140077751713934) (lf 14295916691) (lf 3506497) (lf 16912449656))) (node (node (lf 4630683653) (lf 11215841098488869093392) (lf 123710025162911) (lf 139647641436176)) (node (lf 1543675923) (lf 1564735) (lf 2105553) (lf 14228414548)) (node (lf 6715326495144419672198) (lf 1695949) (lf 3547567) (lf 1597547)) (node (lf 1368227) (lf 188022797295638) (lf 3260747) (lf 1368227))) (node (node (lf 9597689991) (lf 846777897163571348) (lf 193520556818524) (lf 15771828248)) (node (lf 46731190509573) (lf 140200551866551) (lf 3080313) (lf 548904)) (node (lf 10404369013426366930962) (lf 8707854109071898083468) (lf 3326235) (lf 117661971955796)) (node (lf 1333091880732508196) (lf 9224371956933029675162) (lf 3318163) (lf 1333091880732508196))) (node (node (lf 22541666230281) (lf 101717107974297) (lf 61029808136231) (lf 10469965852)) (node (lf 117110136283269) (lf 565315) (lf 2089087) (lf 116560312827956)) (node (lf 103914654638229) (lf 8781650092566125265038) (lf 3260715) (lf 15033262176)) (node (lf 1417261) (lf 121510733455517) (lf 3342703) (lf 1417261)))) (node (node (node (lf 1204359) (lf 12819243183) (lf 69825498701903) (lf 85771570872336)) (node (lf 96217938911367) (lf 8389107741) (lf 16980484269) (lf 327715)) (node (lf 100615985504407) (lf 56629748359175) (lf 3195139) (lf 139650191573046)) (node (lf 88521357598865) (lf 51132995510293) (lf 3227973) (lf 88521357598865))) (node (node (lf 11074084997) (lf 12282405043) (lf 140202699612375) (lf 10939990040)) (node (lf 1220629) (lf 4228309039) (lf 2056403) (lf 835619)) (node (lf 153933305790472) (lf 1794243) (lf 3522833) (lf 16913031292)) (node (lf 10773132750418740527108) (lf 122609976631447) (lf 3178833) (lf 10773132750418740527108))) (node (node (lf 11208351879) (lf 1499191) (lf 141302345474209) (lf 86871887822876)) (node (lf 99516339626131) (lf 140200551833759) (lf 17114816731) (lf 14362001448)) (node (lf 120407194837147) (lf 6375989319) (lf 3178789) (lf 15772319828)) (node (lf 385069) (lf 53332555816989) (lf 3490145) (lf 385069))) (node (node (lf 79791760533807327459983364) (lf 1531963) (lf 1612349146650951718) (lf 10940039198)) (node (lf 30238247673875) (lf 1728707) (lf 210015244501054) (lf 12080472116)) (node (lf 8117414157133615939732) (lf 53331750395977) (lf 3391797) (lf 139653010145376)) (node (lf 4094009381) (lf 123709890928797) (lf 3424633) (lf 4094009381)))) (node (node (node (lf 1597587) (lf 12819226767) (lf 69825364418639) (lf 13087408144)) (node (lf 10035389090457605734408) (lf 139100906021021) (lf 69826438094895) (lf 12214255651)) (node (lf 118209782161559) (lf 117661570228418) (lf 3293443) (lf 14228676692)) (node (lf 123705863938201) (lf 120960574963908) (lf 3375433) (lf 123705863938201))) (node (node (lf 11074183301) (lf 12282388627) (lf 122609976598687) (lf 10201096216)) (node (lf 46731190509587) (lf 8523341871) (lf 1728691) (lf 983075)) (node (lf 101715094462601) (lf 7315529805) (lf 3293463) (lf 14362001480)) (node (lf 1368103) (lf 122060220711062) (lf 3424599) (lf 1368103))) (node (node (lf 7305658333200028598407) (lf 170427993604118) (lf 9445746397716005126304) (lf 100066027552796)) (node (lf 99516339658901) (lf 1144019321196232862) (lf 141304224768189) (lf 1925160)) (node (lf 981886983818403986) (lf 14966989007) (lf 3375401) (lf 123159664394326)) (node (lf 1417379) (lf 68725987057741) (lf 3457383) (lf 1417379))) (node (node (lf 83572548509830) (lf 12685107355) (lf 1941739) (lf 10603749406)) (node (lf 47830836387863) (lf 42336097181701) (lf 1153061709118554334) (lf 139650057355316)) (node (lf 10551960982613777399830) (lf 12396644407632502292496) (lf 3473719) (lf 16912449638)) (node (lf 12684992653) (lf 139103053717709) (lf 3539321) (lf 12684992653)))) (node (node (node (lf 4630585349) (lf 3288719401) (lf 140202833862875) (lf 123154966773776)) (node (lf 7674638256168252850316) (lf 139100905906333) (lf 17114718383) (lf 1597603)) (node (lf 100615985488007) (lf 1477220814650114056) (lf 3416479) (lf 15033983072)) (node (lf 1335331) (lf 120960574849172) (lf 3539273) (lf 1335331))) (node (node (lf 1105927) (lf 103916265447589) (lf 8265145767599913156766) (lf 117657945423896)) (node (lf 29138736029701) (lf 69823216672815) (lf 991285) (lf 17046683683)) (node (lf 828750302635278484) (lf 14832771277) (lf 3473689) (lf 1925192)) (node (lf 88858040197222780681601030) (lf 14967087323) (lf 3277149) (lf 88858040197222780681601030))) (node (node (lf 40134925950983) (lf 855785096552530070) (lf 1941669) (lf 117658213859356)) (node (lf 117110136316053) (lf 175926021685296) (lf 1153060609606910140) (lf 100067638165556)) (node (lf 10478020865789331144716) (lf 16040714439) (lf 3506473) (lf 14362280022)) (node (lf 1925295) (lf 105181121517887267174711324) (lf 3211631) (lf 1925295))) (node (node (lf 95118293082253) (lf 4094124085) (lf 1639378441399517228) (lf 117658348077086)) (node (lf 47832447049751) (lf 117111747289221) (lf 1148555359906676926) (lf 116560447045686)) (node (lf 8191075032088930599054) (lf 14027432081) (lf 3350935) (lf 16912449643)) (node (lf 1433647) (lf 9298167940976811278492) (lf 3391869) (lf 1433647))))) (node (node (node (node (lf 1106053) (lf 7449468967) (lf 53332690001999) (lf 3506559)) (node (lf 96217938927759) (lf 8389107765) (lf 16980484301) (lf 10604183582)) (node (lf 100615582834835) (lf 56630151028807) (lf 141304291885280) (lf 15772074038)) (node (lf 88521357631641) (lf 14698602707) (lf 3522881) (lf 17046683768))) (node (node (lf 4630814725) (lf 11879702673) (lf 140202833862863) (lf 85772107743256)) (node (lf 1812127763) (lf 4228341815) (lf 2105521) (lf 14362001443)) (node (lf 1253401) (lf 1679555) (lf 3383707) (lf 983107)) (node (lf 1466531) (lf 188022327394326) (lf 3293515) (lf 1466531))) (node (node (lf 10134560903) (lf 828761849185206420) (lf 193520556818512) (lf 10201530392)) (node (lf 83418980840616371454885892) (lf 140200551866527) (lf 17114833147) (lf 1597480)) (node (lf 10404369013426501148690) (lf 1695823) (lf 3391773) (lf 123159530176596)) (node (lf 1333088032240467976) (lf 1810525) (lf 3375457) (lf 1333088032240467976))) (node (node (lf 40133852274697) (lf 12416630964) (lf 196819964190790) (lf 138548935098396)) (node (lf 6641530511650192507012) (lf 581699) (lf 69826438225983) (lf 117659824472116)) (node (lf 121508719763613) (lf 1712209) (lf 3309867) (lf 15772418144)) (node (lf 3288703013) (lf 139103053766813) (lf 3482023) (lf 3288703013)))) (node (node (node (lf 1335431) (lf 12819226791) (lf 53332689936415) (lf 86871082516496)) (node (lf 113810124955783) (lf 95509714816837451367415836) (lf 1957999) (lf 1335336)) (node (lf 118208171548823) (lf 56630687948871) (lf 3227907) (lf 589891)) (node (lf 123705863954585) (lf 1531274456545656852) (lf 3293509) (lf 123705863954585))) (node (node (lf 13221568645) (lf 12550840499) (lf 122610245099679) (lf 10200875032)) (node (lf 15944596496403) (lf 4228309023) (lf 2056371) (lf 1335398)) (node (lf 153933305774088) (lf 1053962173398220994) (lf 3277077) (lf 17046683715)) (node (lf 12148121765) (lf 122060220809414) (lf 3293521) (lf 12148121765))) (node (node (lf 13355835527) (lf 34638307581975) (lf 1153045214564942032) (lf 10940022812)) (node (lf 117108525670547) (lf 140200551768223) (lf 17114816699) (lf 15033172008)) (node (lf 102815008776339) (lf 7449731143) (lf 3309861) (lf 14228062292)) (node (lf 385059) (lf 53332555767885) (lf 3514795) (lf 385059))) (node (node (lf 84122371432583) (lf 4228358203) (lf 1925227) (lf 10603528222)) (node (lf 47830433718291) (lf 1859779) (lf 1720444884026638398) (lf 15772057652)) (node (lf 8117414157133615890572) (lf 53331750395921) (lf 3522869) (lf 876646)) (node (lf 12685025453) (lf 139103322218701) (lf 3449251) (lf 12685025453)))) (node (node (node (lf 873787397950718084) (lf 16040583343) (lf 69825364418591) (lf 9664266256)) (node (lf 6493974569610265067656) (lf 103915996946589) (lf 13503516619794991923246) (lf 12215148598)) (node (lf 100615985488019) (lf 113263053914246) (lf 3318163) (lf 14362001475)) (node (lf 123705863905425) (lf 120960574963860) (lf 3424585) (lf 123705863905425))) (node (node (lf 13221666949) (lf 1482805) (lf 140202699579551) (lf 13087473688)) (node (lf 15944596496389) (lf 8523341855) (lf 137454121795762) (lf 1335416)) (node (lf 101715631349909) (lf 6241755205) (lf 3375385) (lf 15033172040)) (node (lf 56628003282983) (lf 999917328870719638) (lf 3473751) (lf 56628003282983))) (node (node (lf 1122313) (lf 1396149973036613654) (lf 1153045214564843680) (lf 13087506460)) (node (lf 117108525703317) (lf 175926021685296) (lf 141304224522429) (lf 983080)) (node (lf 1286173) (lf 16040730831) (lf 3408169) (lf 14362132566)) (node (lf 1532077) (lf 53332555702301) (lf 3539303) (lf 1532077))) (node (node (lf 83572548509828) (lf 12819325083) (lf 1958123) (lf 13087522846)) (node (lf 30238247673863) (lf 46734143692805) (lf 1153061709118554302) (lf 12214362166)) (node (lf 10551960982613777399822) (lf 15101206735) (lf 3506487) (lf 17046683750)) (node (lf 15906349229) (lf 121510330736797) (lf 3187075) (lf 15906349229)))) (node (node (node (lf 1409392645) (lf 3288703017) (lf 123710025195679) (lf 15771762704)) (node (lf 7674638256168252850312) (lf 851282596235411612) (lf 16040714415) (lf 589859)) (node (lf 118208171532423) (lf 1477224663142154248) (lf 3449251) (lf 835651)) (node (lf 303139) (lf 1761367) (lf 3162443) (lf 303139))) (node (node (lf 1543577607) (lf 101716973625493) (lf 1843297) (lf 123155503644696)) (node (lf 46730922074117) (lf 69823216672799) (lf 1024085) (lf 17046986878)) (node (lf 828746454143238280) (lf 14832738501) (lf 3490073) (lf 983112)) (node (lf 100617059360903) (lf 14832853147) (lf 3293533) (lf 100617059360903))) (node (node (lf 13745036271621) (lf 828762948696850582) (lf 1613989) (lf 123155772080156)) (node (lf 99516339626117) (lf 21475344432) (lf 1153060609606779068) (lf 12080144436)) (node (lf 88521223397525) (lf 13893165199) (lf 3522857) (lf 138552827412566)) (node (lf 1532067) (lf 123709890978005) (lf 3244399) (lf 1532067))) (node (node (lf 112710479126669) (lf 4094124061) (lf 1639370194860736556) (lf 123155906297886)) (node (lf 47832446984199) (lf 14295801989) (lf 17249067261) (lf 117659958689846)) (node (lf 8191210140627843104918) (lf 15101206673) (lf 3375425) (lf 16913358972)) (node (lf 3288719399) (lf 1826911) (lf 3416479) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe8a3c5c2af05b5 0xeb421e478d8612 0xeb625a83c104c6 0x14ec1e0c5ef0b95) (w 0x9723c7c445087b 0x16cc1d44791845a 0x1e4e09685370a4e 0x102c1d447958816)) (q (w 0x1e5e30185b28753 0x16dc29085d508d5 0x1e6630185708a43 0x17fc2fe479b8a6e) (w 0x1e7625684f48bfb 0x13243cfc48109b5 0x1e8e3cb85368f43 0x181427647a5874a))) (q (q (w 0xe5a28fc5b50a3e 0x1ea626d87a7895a 0x136a3d5c0fd04a5 0x43c1d847ad898e) (w 0x1ec630186008f5f 0x1ece082810b002d 0x3f420b851f0749 0xea607a83a88a3f)) (q (w 0x1d423dac4810de5 0x17fc2a347b78902 0x1ee606e83968a8f 0x1b6c36c84810f59) (w 0x1ef62fc85a08f77 0x171a3dfc4c709bd 0x1f0e30087c18c06 0xb3412e47c5888e)))) (q (q (q (w 0x1f262ff85b08f8f 0xe8c3e0c7c10b65 0x17362e785cc8f97 0x131c26e47cd8b0a) (w 0x1f4615884ec8f9f 0x1efa3e9c6030afd 0x14c408047d58a02 0x14c63cc857e8203)) (q (w 0x196a3ebc18702f5 0x5f23ecc65301ba 0x15c412847db830e 0x1f7e24084e28fbb) (w 0x137228bc5170a69 0x3743a94535895e 0x17142d347e18dea 0x1f8e0e883230ace))) (q (q (w 0x3443f2c2310489 0x74428d85688fcf 0x1fa61c083968ad3 0xb7a3f5c29b09bd) (w 0x10dc3d747ed854a 0x35406b86e48f5f 0xfe41cb47d98fb2 0x15b62ff856c8fdf)) (q (w 0x1ca635b8729002d 0xfec3f8c48709c5 0x1fd614d82448fe7 0x18023fbc2c503c5) (w 0x17bc2f646018fa6 0x174a3e9c5810bdb 0xfbc22745d38c06 0x159e2b381d08ff3))))) (q (q (q (q (w 0x1fee0c7842b08ad 0x5a1dfc3bf08a5 0x424336c66d0cee 0x19f233bc10f0226) (w 0x19dc35487190f66 0x1ece11687f48cef 0xe623fac53105b5 0x149c3ee47fd85fe)) (q (w 0x1ffe17d83948fbb 0xb6a400c2b104a1 0x1fd412848038afe 0x17bc2c047f58562) (w 0xf0c21d48058ab2 0x148c2dc83a2900f 0xac420482510aee 0x202e14682e09013))) (q (q (w 0x1814406c5ef0b69 0x204615b82de901f 0x149e29385b30745 0x172c2cbc5ef0b2d) (w 0x111c409c31f0b67 0x205e26384f4902b 0x18142b9c5ef0ae5 0x182a40cc4ed04a2)) (q (w 0xa640f1460b80d2 0x20762f785589037 0x91a40dc2931035 0x10241d1481f845a) (w 0x5341f383c49043 0x209615882de9047 0x78a413c27b0489 0x13b214ac295053a)))) (q (q (q (w 0xadc20884470f86 0x146628d85189053 0x78a28dc2310155 0x91c12282c303e2) (w 0x16e2415c22d0f22 0x1024222482d8b9e 0x1f9606687e4905f 0x16e4291857704a1)) (q (w 0x20ce3e682da9063 0x1f2c2224835888a 0x20de3e084448f97 0x15dc29185b9074d) (w 0x133c0f1452384ae 0x1e5607a87948b73 0x15742cdc5cf0b35 0x150241cc1c9063e))) (q (q (w 0x3a409645418a4a 0x20f61b384489077 0x143e288850f0009 0x5fa288c78f025d) (w 0x194096478f8296 0x21062b485e4907f 0x1562421c22d0485 0x14942af43c18782)) (q (w 0x157e29285788ab3 0x742292c5250add 0x1ac18e45638ac6 0x15e62d183228adf) (w 0x168e14b829103c5 0x10c41e2c14d0789 0x15cc4004845899a 0x7c412245738b02)))))) (q (q (q (q (q (w 0x16662f38598908f 0x1f40fd48498a7a 0x212e13d87f483f7 0x147628e85b1071d) (w 0x16c603580670c25 0x4b2426c0f304ad 0x213e12b879b8f36 0x12428c7c90a71)) (q (w 0x156a284c50b0a12 0x156e29e850b8bce 0x11123d1c7a3074d 0x11ec2dc485387a6) (w 0x215607b812c8b73 0x160429dc5ef0a75 0x2166157825690af 0x20de20488371041))) (q (q (w 0x19ca42dc4c709ed 0xaac420467381ea 0x13a42768209092e 0x2176031812e9083) (w 0x4b242fc3810761 0x218603582e110ae 0x5b2431c0bd025d 0x1f404e48658292)) (q (w 0x21a61ff83b090cf 0x272424c8490259 0xbfc1ce486b8452 0x1b3420486da90db) (w 0x21c60a480aa90df 0x1f342244873819e 0x15c4301855490eb 0x147e15f851e8ae3)))) (q (q (q (w 0x13b2301c14d02d9 0x16d44104877856e 0x170a2dac6050bde 0x106620c83230f7a) (w 0xb8213ac2750541 0x7c415142a18446 0x17be1c083988b87 0x21323dec41710ed)) (q (w 0xac43cdc0f30f36 0x21de2ad812e909b 0x27a43cc06b0391 0x46c394487b810e) (w 0x1ac032861690fb 0x220621584f890ff 0x220e028805304bd 0x1f8a442c1f302dd))) (q (q (w 0x91a443c4910926 0x222606c8141005a 0x115a2eac5e70ba9 0x108422b488b86ee) (w 0x9cc2e1488d86ee 0x92a2e1c247048a 0xc0c235488f81aa 0x224e0a582789123)) (q (w 0x92a44ac80f0749 0x1d42015c02b005a 0x226625c88978976 0xe6244dc48109b9) (w 0x12cc123489d81ba 0x22861c0889c913f 0xc8228cc5190009 0xc2429148a380d2))))) (q (q (q (q (w 0x229e0438182914b 0x70a454c27305a9 0x96e27b825b093a 0xa8a3fbc2cb0fed) (w 0x6c412348ab83b6 0x1e44107825e915b 0x1804277420f845a 0x132c10781e28c03)) (q (w 0x1e4410788a8915f 0x211e42382469153 0x161a226c44d0281 0x182416e85878b12) (w 0x22c63fb879085bb 0x11aa459c03102dd 0x22543de48b58612 0x20ac4544895882e))) (q (q (w 0x20ae1168245041e 0xe62454c3eb072d 0xb743de48b7805e 0x152e2c4854a85bb) (w 0x16e245cc7d305bd 0x22ee27d84f9093a 0x1f1e116810d0f8d 0x136c45ec4ab08c5)) (q (w 0x78c16384f8917f 0x6940e048c18b72 0x128e23b84a28383 0xc5a18ac2eb0629) (w 0xba4180431785d6 0x70e0d281c28603 0x1f1a0d9c1a30365 0x11c423f47c784ca)))) (q (q (q (w 0x11f6238847c88ff 0xbe20dec1a10379 0xb9c18842f985ca 0x126623984988623) (w 0x6b224bc473092d 0x3f442c41ad833e 0x221e239888690b3 0x1228ac5150009)) (q (w 0x144c002450d8a1a 0x144e2b081d0800b 0xc8a0e8c56503a1 0x168419145618b3e) (w 0x167e2d283228acb 0xc8a2d0c5a70645 0x16ac19d43238b52 0x179c295433b8bfe))) (q (q (w 0x14fe2e7853e8a57 0x14b22a4c5890a91 0x17dc289452d8b12 0x15862fb85608a27) (w 0x1592286c5f90a19 0x17a42c645658bf2 0x16362f485928b13 0x742002c5e10009)) (q (w 0x17842cf41d18bc2 0x150e2e285428b27 0x16ba2c7c5c50b1d 0x17142df459f8b8a) (w 0x14562e285148b4b 0x15422d0c5c50b41 0x15f42a245518afa 0x14a62be85288a8b))))))) (q (q (q (q (q (q (w 0x5a194c329002d 0xba400b42ed85da 0x15f634c801685d3 0x5a2d3c725002d) (w 0xbac00b42e385c6 0xbbe177801685d7 0x5a193c327002d 0x1b1c00b432d865a)) (q (w 0x16ae38880168b53 0x5a2d7c715002d 0x1cc400b45bf8e5a 0x173e38c80168b8b) (w 0x5a2f0c6f9002d 0x18dc00b45e78e42 0x17de38e80168bd3 0x5a2fcc6e1002d))) (q (q (w 0x195c00b45ff8c2a 0x5600a832e802f 0xcba30ac69d065d 0x44197400b8016) (w 0xcbe35986148023 0x169a0cec19d0af9 0x1a6c171457d8d62 0xbbe0d482ee85c7)) (q (w 0x16aa2d3c68f0b51 0x1a942d745a98d42 0x16be35d85be8b57 0x173a2dfc6bf0b89) (w 0x1a5c2f045c58d52 0x178635785e68b9f 0x17da2f3c62d0bd1 0x1a4c2fc45e98d56)))) (q (q (q (w 0x17e630885fe8bef 0xb5a00bc64f002d 0x17fe15787ab0a62 0x2c00880150e51) (w 0x41c17446118ef6 0x41c39446158222 0xabc3d546378222 0x211c15182448c9f)) (q (w 0x972267c4af099e 0x1f4c16d46578fee 0x13e410b82d08d2f 0x113a34cc4c7102e) (w 0xe14174469d86ee 0x1abe1ce87b90d43 0x11122ffc2850bfd 0xbc41cd46b3878e))) (q (q (w 0x4bc428838e8d8f 0x13e2370c3d30176 0x3b428746f9898e 0x1c560dc84688e23) (w 0x138238cc40309d9 0x12b41d9471d895e 0x1c9605b812e8e43 0x224a396c4050889)) (q (w 0x93c0e44731845e 0x67c0e2424f825a 0xe1c41147ab8342 0x2aa3e9c4c9085e) (w 0x52411883890232 0x150412740cd819a 0x14299424f8ab2 0x1f0c22245338206))))) (q (q (q (q (w 0xf2420187190f87 0x214607682529047 0xf24461c4030889 0x231e21b86f8918b) (w 0x4aa464c3c90e59 0x1842465c0b301d6 0x132c26f48cd885a 0xa3c0e8857a919f)) (q (w 0x16002852e83a3 0x202147c3cd1185 0x38c1cb452f8682 0x11aa461c3f90af7) (w 0x10bc30848d18372 0x161c40848d3886a 0x235620884470ba2 0xb8246bc0af0a29))) (q (q (w 0x236626285f50b0e 0x1e0c00580110b7d 0xaee15d84ec91b7 0x237602c80f10259) (w 0x4b2388c0f70e21 0x152c0ba48df80d6 0x1ec427641758c12 0x238e21a83b491c3)) (q (w 0x46608c811f0e51 0x13aa43ec12310f9 0x13ba472c201040a 0x4ba100c201040a) (w 0x8b413448e7815a 0x16b2474c24b0492 0x23ae1b985ad8ac2 0x1be2476c4ff102d)))) (q (q (q (w 0x13fc37c48ef859a 0x11dc109881a91e3 0x167c1b941a5834a 0x1600280c686e7) (w 0x4ba063c04308d5 0x119a2cfc061017e 0x31a1a8c34d06a2 0x15042fa40c78082)) (q (w 0x23d603581c691e7 0xf7247bc3690af1 0x143c2de80b3015e 0x137a47cc5790b26) (w 0x13a247dc249095e 0xaac27648fd88e6 0x23ce47984c491ff 0xc7a480c3810735))) (q (q (w 0xd2c274490380d6 0x15ea482c40d088e 0x294002457b8702 0x241e01c82e8800b) (w 0xb6a484c06b025d 0x2152485c2810552 0x8c0e3485580b2 0x142c2f884c4921b)) (q (w 0x243e2cd85f28be3 0x24461c080e30735 0x98a483c1a3120d 0xcfc1fe49138242) (w 0x126c40b49158732 0x246624487ce922f 0xde404e491b8532 0x13fc3df491d8112)))))) (q (q (q (q (q (w 0x3a40da82628f7f 0x16842ed847e923f 0x224e26588928bb7 0x159a490c43d0259) (w 0x246a491c21d043e 0x442e2492589fe 0x249e3ad80150016 0x16ce22385b30641)) (q (w 0x722470c8e10afd 0x13e2494c2df100a 0x131c27f891b0fee 0x24b62c382da9257) (w 0x1122497c381076d 0x238416d48139026 0x150447389009263 0x111c2d985d105e2))) (q (q (w 0x24ce47f87e291cf 0x13ba49ac857025d 0x180416f49378f62 0xfec1f386108c03) (w 0x24ee26584e09273 0x71a49ec8e105bd 0x1e64129493f8372 0xff40c480989283)) (q (w 0x250e195808906f2 0x13b24a2c4cb09b9 0x85c46047c38f86 0x230648d86f9102e) (w 0x78c40d848909b9 0x232c2cf850e9237 0xbc418e459f91ba 0x251e158825291bb)))) (q (q (q (w 0x175a4a4c41109d9 0x157c128494b8abe 0x103420185a0929b 0x10342018578929f) (w 0x1f763ee855492a3 0x236a4a9c80505ad 0x171a46dc783002a 0x10dc33d4937926e)) (q (w 0xabc3cd49558ea6 0x255e3e684448f37 0x156e0e4855b0259 0xeda4acc3d90889) (w 0x111a4adc0e90606 0x5a21ec12f087a 0x15fa4aec0e301ca 0x34417549419282))) (q (q (w 0x2576068895c92bf 0xe621e0c3c10391 0x6e4494496181a2 0x259603f816e92c7) (w 0x259e24383f50f59 0x25a611380870139 0x25ae24e82cf09ed 0x206a4b6c5411075)) (q (w 0xadc300496f841e 0xe4c12449718822 0x25ce079867c8727 0xda418d834d088d) (w 0x3cc157825292eb 0xd461a8844692ef 0x25e61a5834908cd 0xa404e435186a2))))) (q (q (q (q (w 0x884170497b813e 0x25f620784468443 0xf7c054800b05d5 0x1441ca839907d2) (w 0x26062e685f292ff 0x111a23fc5d908fd 0xa4040498386e2 0x136a014c09d013e)) (q (w 0xb5412e49858a0a 0x26261f5839c930f 0x4fa4c5c04b062d 0xe92024c25f0092) (w 0xec23e0c4450f82 0x1e5c3c6498d822a 0x26461ad8316931f 0x11e09e80470281))) (q (q (w 0x111a4c9c07d0141 0x4742d349958816 0xe041d94997822e 0x266e1b384a89333) (w 0x14624cec1b504c1 0xc8c1d280ef01f2 0x26861c08394933f 0x22b24d1c3eb09c5)) (q (w 0x48c4cc49a581be 0xf2c20087c09333 0x26a60d08250934f 0xe5a4d5c0fb074d) (w 0x241a4d6c395006e 0x26be12582450462 0x214a2ffc2230bfd 0x127427d49b18812)))) (q (q (q (w 0x3f420587c09367 0x17b62f684c4936b 0x11524dbc5050f3d 0x9224dcc50506fe) (w 0x17ac26249bb8362 0x26fe0488182937b 0x4ea3d7c3810f5d 0xc72069c0d300e2)) (q (w 0x109c27d49c1921e 0xb9c18e49c38936 0xb9c46849c585ca 0x271448784c4938f) (w 0xbfc1cd490f80d6 0x26fe21489be938b 0x272624d843909f5 0x25aa4e5c3f909c1))) (q (q (w 0xd6c1d9496b898e 0xfbc3f849cd8762 0xe5c19f83988fe3 0x245648a8396939f) (w 0xb7a4e8c94105b5 0x15fc3c549d38446 0x275e2cc831c93ab 0xe724ecc2b109d5)) (q (w 0x1441d849db87d2 0xc4c1da49dd875e 0xe044ee49df823e 0x278e2af894693c3) (w 0xeda404c1b91011 0x35c3f749e58626 0x12b44ee47ef8702 0xefe1e183be93cf)))))))) (q (q (q (q (q (q (q (w 0x12a21e1c4811289 0xd5c27d4945841a 0x174c235435786aa 0x1f163e284ee93d3) (w 0x27ae1be807f0141 0x226a4f6c29b0fbd 0x25aa4f7c4c70536 0x13fc460496b89fe)) (q (w 0x17ac2e989c69183 0x1bdc26286c50e3e 0xc5c1d746f78e4e 0xd5e1ab84a8938f) (w 0x1fa24f8c4bd0e4d 0xe1c1d849f381ba 0x9944f886de93eb 0x27de14282da93e3))) (q (q (w 0x912024c1110091 0x1b7c11680dd12de 0x1c4c25c84bd0e56 0x1bdc391869b0976) (w 0x8b4456469b8e4e 0x12f438986df01b6 0x41c17186f70976 0x1c9c37b869b0222)) (q (w 0x1f7a34dc6f713e2 0x13fc26d496f8a0a 0x72a4f8c4c70902 0xfac1ca49f98446) (w 0x27f606e824693f7 0x98a48bc427122d 0x243c31a49ff859a 0x542d5490f8d36)))) (q (q (q (w 0x28063a680110016 0x168c398c2c70e61 0x8a411381e30b72 0x32c06c85aa9407) (w 0x78c14a893a940b 0x9de13b81549277 0x216a503c5011101 0x9cc0f14a098fee)) (q (w 0x137c26d81f71417 0x5f613b817c941b 0xe9213bc4090749 0x20b607e8577105a) (w 0x15fc507c7b10f79 0x67406c88ac9423 0x6761168111020e 0x284e03583090f29))) (q (q (w 0x22d250ac4110889 0x68447a48b58342 0x12e435a48f5833e 0x37425d86a2942f) (w 0x3d444a46a38d6a 0x2866479812a912b 0x23d22c6c58d0bbd 0x209c16d48f58be2)) (q (w 0x8b43c882a50d46 0x1ad426285f50b0e 0x676132819d04ca 0x1a7a351c40909d1) (w 0x1ad40ce862b11ea 0x194097419d8d1a 0x15c62b8880080cb 0x27ca34fc4870f9d))))) (q (q (q (q (w 0x1754234482787d6 0x12d412348f58aea 0x28763cc89bc9437 0x1af250fc1a104aa) (w 0x26a415288c71002 0x19ac26285f50abe 0x287c07d80f30d4e 0x18ac0ce86950342)) (q (w 0x14a4036462b8d6a 0x1eac24c82230bca 0x11a4235830f038e 0x15642e986ad116a) (w 0x1a9c26285f50bd6 0xabc35e866b118e 0x28744d48801054a 0x68431581270d1a))) (q (q (w 0x73c0cf80030002 0x60ce86950d6a 0x1ad2001c367088d 0x20043cc85eb098a) (w 0x1af40ce86950342 0x13ea000c00109fe 0x285c35c406d87fe 0xdc422440018002)) (q (w 0x67e1aa8458833b 0xf720d0c2b705b5 0x12f435a41cf8666 0x11a602b81c6861f) (w 0x115a24cc48909c5 0x22a222bc19706fe 0x127442d45298702 0x418786908c57)))) (q (q (q (w 0xc3e34d86348003 0x27ba31ac0dd1409 0xf8c3d0466b89fe 0x133e26384ce8d1b) (w 0x250a348c0dd0d5d 0x1c03b4695864a 0xf3c191407580ea 0x2dc46b40778792)) (q (w 0xfcc4f643c98002 0x38c3d387ea8d37 0x182c31c46a787f2 0x1640e3460b90fe) (w 0x6e412a46ad8376 0x13241f387ea8d5f 0xc2407783a68d6b 0x1af63d2812a8d73))) (q (q (w 0x12da3d0c5270bd5 0xa6427147a5898e 0x3bc1d247ab8912 0x44c08485be90ff) (w 0x231e18483a6916b 0xeda46bc0e512bd 0x79c0d64943870e 0x1044205876092bf)) (q (w 0x19f4204868a9353 0x67c229468b9352 0xdec1f88454833f 0x8540fa8a0a87e3) (w 0x5fc3ed816b02da 0xafc07e8256842b 0x1f6e20984e8857f 0xe6a4d4c50111dd)))))) (q (q (q (q (q (w 0x3d409649ed8962 0x111c199844493df 0x21060008840940b 0x1422443c001110d) (w 0x428645098002 0x146600085188a1b 0x1452287c0010a1d 0x42b345158002)) (q (w 0x15a600085688acf 0x144a2b1c0010ac5 0x429945138002 0x24ce00089328a67) (w 0x248a3f1c0010fc5 0x40e849238002 0x167e000859e83a3 0x1247cc00111f1))) (q (q (w 0x438840058002 0x6000899e8e23 0x25224cfc3690fc5 0x164c2de4949856e) (w 0x177a0e7c1cf0b27 0xd3c18584970a1e 0x188a2dec78d1042 0x18222efc74106e2)) (q (w 0x24b615b8949125a 0x5400580110bd1 0x146419149498ece 0xb8415389229417) (w 0x46c1d84a1785b6 0x12bc26d4a1d8712 0x7e40fb816e943f 0x7e6132820e83ef)))) (q (q (q (w 0xed2510c11510bd 0xc141d14a23862e 0x14340804a25882a 0x74c0ed829e8203) (w 0x14361028496853f 0x289e06c82651159 0xe6a514c2f31415 0x11ec26e4a2b81ca)) (q (w 0x12d444e44dd88ea 0x3740238245135e 0x148e07e8522945b 0x1d32517c1b904a1) (w 0xfac3d64a318976 0x28ce0dc81c88f5b 0x11e423d8381096d 0x272c3314479845a))) (q (q (w 0xde01b8300946b 0x136a51bc4bb0ef5 0x1dfa51cc47508f6 0x12f43774a3b8972) (w 0x22e645c84c4947b 0x17d22f8c5f10395 0xe044fd4a3f929a 0xfac1c089ac9483)) (q (w 0x1e0c21b84fc9487 0xa9415782b10d0a 0x15a2522c47708f6 0x24a2523c27d0506) (w 0x6e44004a4980d6 0x1f8a525c5f50abe 0x293e1408a4d8516 0x6ec05280230a65))))) (q (q (q (q (w 0x7240e5812d025e 0x28f2528c06b1466 0x10243c64a3d845a 0x161c10d87ec94a7) (w 0x13da3f6c4c50bea 0x1dec3f6847708f6 0xb3444047ed894e 0x295607a87929103)) (q (w 0x1e0c158821b1171 0x72a52bc77b0fda 0x262c09d4a5980d6 0x11e43a6498b8766) (w 0x1c1c25e84bb0dde 0x1cf252bc77b14ae 0x28ea52dc0e9118e 0xa9416c827b09ba))) (q (q (w 0x1dc410d8a5b04c6 0x1e5c2fa8587094e 0x295c3ad84c50bd6 0x292c26242d98ef6) (w 0xb6438386d509bb 0x1fb43c1877b0ee2 0x292c51e870685b3 0x1dec3b886d5098a)) (q (w 0xb6616c87ed0f06 0x70c0e080531331 0x27a20e0c2d903ba 0x1dc418482d9036a) (w 0x1cf40e0875b137a 0xb6602983168383 0xb820e0c1c11461 0x7043bd47ed8472)))) (q (q (q (w 0x266606e82448383 0x8ea4f4c797118d 0x20343c64a3d8356 0x181620486a30c0a) (w 0xb82351c95705c1 0xac44b14957926a 0x292e40281ca92c7 0x13c18b4a5785c2)) (q (w 0x296e01a81b2809f 0x1c6252ec0ed0255 0x12e43bd4a5f854a 0x103424884e894c3) (w 0x2996012800494c7 0xdd2533c3031205 0x45c43943758b5a 0x28d22d6c385046a))) (q (q (w 0xaac16d827b04fe 0x1122439c47508f6 0x28d61b68321066e 0x10444a7892314a1) (w 0x40a391c72308de 0x248c158830d0a2e 0x68417082db063a 0x13841cd827b05e2)) (q (w 0x21cc3918445078e 0x1d6c51b874d0702 0x11d4237847b14a6 0x15642c384ff0f06) (w 0x29405685eb0f2e 0x17d42a0812d025e 0x17cc2cd85cd146a 0x1cf436a806b098a))))))) (q (q (q (q (q (q (w 0x14143b386450ef6 0x40e3b88a610efe 0xad411c815903a1 0x72c04a826f03da) (w 0x14b417082df025e 0x17d42c385410ab2 0x88c3bd846f098a 0x1e0c3d68a308473)) (q (w 0xdfc30f860b0472 0x1b54530877f0ef6 0x11dc08184a906ce 0x8e632281c108ea) (w 0x173422483c709b5 0x8e43b384c50be6 0x11ec08184a906ce 0x1dec0e0847508ee))) (q (q (w 0x13aa081ca610efe 0x1ac19042398556 0x3bc07c85188643 0x145e25e877a88df) (w 0x112230fc3eb1471 0xa9416d43cf879e 0xad415585668c8b 0x26f23d6c94f0e47)) (q (w 0x187c51848738ba6 0x12e43bf877b0a0a 0x1dc230fc7670ef6 0x187c3c184090f1a) (w 0x13142f5873d0f2e 0xd2c3f1473d8ef6 0xd9c1e384488697 0x11ec27f84a909b6)))) (q (q (q (w 0x1cf40e0847508ee 0x1dec26285f30b9a 0x7063bd8a3b0c3e 0x1312036c2a500d9) (w 0x1ecc3bf44758d2e 0x1cf60dc87708d2f 0x198c1e880d50d2d 0x9943a68853088a)) (q (w 0x11e630f810308f2 0x11e4383873d0da9 0x17cc2e681c10eb6 0x29142fa855f04a2) (w 0x17cc2e684790e0e 0x13140e0875b0dde 0x13f223cc5170ef6 0x11e41ff847708f6))) (q (q (w 0x28dc42f874c88ef 0x11e41ff81c10eb6 0x104423b878288f7 0x7840ee868505a2) (w 0x43c08a84790c3e 0x40c0e0875b08f6 0x70621589a88207 0x13a20eec5010df1)) (q (w 0x1a6a0f0c3a3069e 0x257c0e444778a0a 0x7b40e54479838e 0x11ee49182d683db) (w 0x145e06a82650f65 0x187e17b83051415 0x2432331c103115d 0x8c0e546858036))))) (q (q (q (q (w 0x994385401b8036 0x20c02a40238c92 0x1a6e13784ec8d2f 0x1b5615482b30ac5) (w 0x1bca377c27f05b5 0x22fa383c6f513e2 0x12043ef827b147a 0xbcc185861e8e7b)) (q (w 0xc2c02e831c8c3f 0x1d6e0dc846c8e9b 0x41c3b3c1110b5d 0x22b442381a31162) (w 0x1e24011822d103e 0x40c37986490e16 0x78e08181e28ee3 0x168a14ac1030529))) (q (q (w 0x40c3fb45a38206 0x1dfe081881a8ef7 0x22c23c1c1031055 0x40c32b47b38206) (w 0x2e081800a8caf 0x52008c1030021 0x40c49540158206 0x206e08188c08fef)) (q (w 0x25fa415c1031235 0x40c50648ad8206 0x22c60818a08915f 0x24ea460c1031405) (w 0x40c10a490d8206 0x85608285ae8207 0x17da48dc99d038d 0xab42b3492b8016)))) (q (q (q (w 0x25fe00a85ae9277 0x24ae00a80111255 0x26760d381a3048d 0x26a600580150b4d) (w 0x1dfc4d9c2cf1365 0x280e16781e2937b 0x42c047817d0305 0x2c008897e811f)) (q (w 0x9f4141856682fb 0x282624e877e92ff 0x18360c3818d0c19 0x183432681930c1d) (w 0x13fc4de87be8c1b 0xb2e16588ae8c1f 0x5b403e814b03c5 0x78a506c29502de))) (q (q (w 0x40a161c2c90586 0x1d9c38541038292 0x26a600889a88ecf 0x28a2081c1050205) (w 0x4742f44a2985ee 0x2fc28c4a31822e 0x4c0814a378166 0x14141bb84548207)) (q (w 0xb0c3c781e29473 0x4340c7813c8f1f 0x47408b87289477 0x199405d8646822f) (w 0x19a405d864a947b 0x291631b87b28177 0x16e60f185b90e61 0x1842398c5211355)))))) (q (q (q (q (q (w 0x10a451c49ab8852 0x294621886109473 0x78a447c29b111d 0x131c5034a53891a) (w 0x128625084fc940f 0xc7a27ec3c713e1 0x27a429b4a618b32 0x1074213861093d3)) (q (w 0x294621c8a5094d3 0x28a210ac10b0429 0x220c1754a29882a 0x275e18489d69107) (w 0x1b52535c3770c21 0xb2413146d58a1e 0x29be1bd845894db 0x5aa49ac93505b5))) (q (q (w 0xfbc3084a71829a 0xa9c49d4a7387c2 0x29d61b8831e9277 0x1be2451c3711145) (w 0x29de26384f706c2 0x184253cc08d03c5 0x3f43434a7b877a 0x29fe07a868694fb)) (q (w 0x16a212ac8f504a9 0x23d600a800b0022 0x21ea540c2c703c5 0x130c378487b844e) (w 0xa7424e88b09507 0x11a409c429d852a 0x105c41682be88d3 0x126c53d84f8857f)))) (q (q (q (w 0x122424388b10ef6 0x131c35b87cf09be 0x2944477482d89fe 0x280e1638a0294f7) (w 0x1f52404c3091011 0x3e451447d587e6 0xe9e30f83a70746 0x1f8a30fc2c30305)) (q (w 0x132c5294a2983fa 0x16602c812c94a7 0x138a21ec06b0879 0xa5614a84df14a6) (w 0x118a26fc06b12ad 0xfcc14a495783e2 0x17602e81c894a7 0x14ba542c06f0e51))) (q (q (w 0x10b44a1452f8066 0x289e1168a269287 0x206a48bc501122d 0xc3c080481b886e) (w 0x16e62d185b88203 0x23a14ec4ff0539 0x26743c1408f801a 0x210647e8840950f)) (q (w 0xe5a3f2c29b0fc9 0x38c1fc8245096a 0xcac0474a898536 0x3260648102811f) (w 0x148a081c2c71055 0x19c09742c7855e 0x2a2e25782628a47 0xa524d5c41f1355))))) (q (q (q (q (w 0x1e343b942959366 0x4bc29b8797151b 0x191c204873f00d6 0x1e42547c7870ed2) (w 0x3a43d884ed054a 0xf4c4d887c10b8e 0x2a0c13285170cca 0x1b5a548c7870812)) (q (w 0x1c243b48a91151e 0x191c48486d6951f 0x1ae41d3831c9523 0x104c3b9806b0612) (w 0x14f43cb8599151a 0x1de436b8a910a6e 0x191c39f87870e4e 0x90c0d78662874f))) (q (q (w 0x1dfa548c22d1136 0x289c31b8a9103f2 0x1adc28283a704ca 0xe9e54787091506) (w 0x1e3e16188a70f1d 0x11aa2c6c58d092d 0x229e0dc82511296 0xac436b87730612)) (q (w 0xe9e39f8787074e 0x1adc4168a091161 0x183a416c92509fe 0x14843c6460f8856) (w 0x1c243b983090372 0x148654183a7105a 0xb1c34389bd1135 0xffc3b983090372)))) (q (q (q (w 0x131c35b873f0a42 0xe9c416870909fe 0x1fd21d3c6d71506 0x1a6c0e845218372) (w 0x11bc1b480768d37 0x171c0968447088a 0x2a342dd87970a82 0x191c05f873f00d6)) (q (w 0x1b5c3938779074e 0xaec23d494b8812 0x10c0808515056e 0x20dc3e085870f62) (w 0xf4c13d85d10b8e 0x91406280b51362 0x99428b822d0cca 0x1de41d380ad049a))) (q (q (w 0x2d609384090e4e 0x31613f892305bd 0x1cfc080c8090ee5 0x2a0c05a870908f7) (w 0x1b5c3b487871296 0x10e416784a0816b 0xb1c4b58686859f 0x1dcc0dc873f0612)) (q (w 0x20b444d87090efe 0xb1e35b84c709fe 0x8b451388471489 0x1b5a250c6b704ca) (w 0x2d605a8a83058e 0xb1e0dc83090e61 0x222a398c1b91149 0x1f061f78a731356))))))))) (q (q (q (q (q (q (q (q (w 0x1164229837b1355 0x11523e0c18f0f82 0x60a22ac18b1356 0xb0c4d58091022e) (w 0x9a444a86870316 0x6c424582450c22 0x23ec27184af0f0e 0xa6c3f586b50faa)) (q (w 0xfcc52986f103a6 0x2b43238a3d0182 0x30635b80b5074e 0xfce06087c10169) (w 0x126c254820d09f5 0x29cc3bf842706ee 0x120435b89f10f9e 0x29cc1bb84a88917))) (q (q (w 0x198c16b89b70436 0x211c122863704f6 0x1adc132822d144e 0x6e415f46b58902) (w 0x119c24786b50e12 0x16ec2db85870baa 0x1cfc3b983090f1a 0x122c3c38417056e)) (q (w 0x1b5c05a83a7015a 0x2a0c1f986870182 0x2d625d80b50a0a 0x3063bf88cf03c5) (w 0x21c215fc0ef0d79 0x1c8c16d43a7870a 0xf8c1fa89a887e7 0xd601a839c8917)))) (q (q (q (w 0x1ac2dbc8f3025d 0x1ad625e86dc8bab 0x248a35ec3191041 0x12f431847c184fa) (w 0x141427f876c8fab 0x10a404481828fd7 0xf841f78a00905b 0x60c1aa809e906f)) (q (w 0xfd430848718112 0xda4000488b87c6 0x233e50881a0914b 0x19a2479ca610a79) (w 0xf1c1fc865f105e 0x58e0b18096905f 0x23ee13f82890acd 0x21924a5c0cf0bed))) (q (q (w 0x79c1704865819e 0x222a0f3c2830476 0x6444dc496b94ee 0x1fb63f681ca9363) (w 0xcbc008801505d1 0xe8a4dcc2ff05f6 0xc2c3c942e785ce 0xad42de430b80b6)) (q (w 0xda400087db0e32 0x3e402c45bd8812 0xc2e07c830a80b3 0xfe426483830789) (w 0x26f653584548fb7 0xb6c504c2ab1245 0xe0c4dc4a1185c2 0x1b1e363831c948b))))) (q (q (q (q (w 0x19ca3f9c29d0fe5 0x15643f6467381f6 0xfd449547ed8b0e 0x6245064a5387c6) (w 0x111c14788f6941b 0x12f439448f7940a 0xbb417489fa94c3 0x440058015065e)) (q (w 0x11640cf868d06f6 0x12a20cfc50507d6 0x60a346c62506f2 0x21c438817b100e) (w 0xe4e1c98462900f 0x1cfa438c7990c9d 0x12a24fdc62100ce 0x7be1aa848903de))) (q (q (w 0xb460e981d705a1 0xc7a1aac8f3025d 0x2b439e48499092 0xd84254473d8736) (w 0x118c52d839a86c3 0x22c40f7881691e7 0x1ac4f741ef8936 0x27c425e86f493df)) (q (w 0x14c45174a5b87d6 0x10e621c89b28a63 0x88c25483790c39 0x25b42ce461d8436) (w 0xc24134831d1516 0x83422f8777048e 0xddc24f84a90416 0x192c1cd82f11372)))) (q (q (q (w 0x25b625687430f72 0x14f43bb82f113ad 0x2b4120812f117e 0x1d0c060806b12da) (w 0x13443dd86bf0c96 0x120450f89f10f56 0x12b43dc896f0992 0x1ba24b6c3eb0f3e)) (q (w 0xfd44a449d7897a 0x2e42914a8387c6 0x2a3619782ec8a47 0x2952060c7ab0181) (w 0x10e45404a55882e 0x16844914a819392 0x74c1138028951f 0x285e47d8a169523))) (q (q (w 0x2a4e1b683d70891 0xab454ac21d05bd 0x1a44fc4a17942e 0x1bbe15586ee93f3) (w 0x131c4e484390205 0xd3c2c683108207 0x9444108465040e 0x9dc15880ff09de)) (q (w 0xa2411040ff8812 0x88648288eb0fc6 0x3fa13bc87113a9 0x3fe3cc87970f62) (w 0x111c502828f0441 0x17d42f985870b9a 0x88620487b111fe 0xa2188c2b51529)))))) (q (q (q (q (q (w 0xe6a1a7c09d03ea 0x1a32120c8bf0482 0x127c46c821b0446 0x1afc06082411372) (w 0x120426887bb0dea 0x1e7c26484ad13e2 0x12a22c6c7df04f6 0x17cc10d85cd0006)) (q (w 0x123c001c4c511b2 0x13142f587b109d2 0x10243ef827b0902 0xd5a2c6c4bd0b1a) (w 0x236423a821b054a 0x120437a892b0936 0x1b4001435784f6 0xcbc3bf849d08ea))) (q (q (w 0xe13d848111b6 0x127c24d86bf0efd 0x173441e84a880db 0x131446c85f30436) (w 0xd5c001806d0d1b 0xfd41f183c70902 0xe2c684bd04f6 0x10043f1836d0e85)) (q (w 0x9fc2e684450892 0x131434685f30512 0x7f424f872f0f02 0xe4c1a381af03c6) (w 0x1afc33488db0dea 0xf0c3e784ab095e 0xf1c24080031136 0x16341fa83e307f2)))) (q (q (q (w 0x17b42e54003897a 0x10241abc44500db 0xe2c683c70006 0x9ec08182770cfd) (w 0x275c35581ef0e02 0x12044f887cf1506 0x89c0f141038006 0x161c30e82e08b1b)) (q (w 0x1a3624f84c50bea 0x1ba43bf82411372 0x1e7c25684c9097a 0xc36786ab0902) (w 0x1a343bf479f84f6 0x9ec3cf8a8313ae 0xc36786ab0902 0x1c0451882628d1b))) (q (q (w 0x6d416f82a50562 0x18743de81c50cfe 0x127c2c385590f62 0x13140f185f50bd6) (w 0xe4c0d581b1035e 0x12bc54184bd0dd2 0x226c1e187df0956 0x1b3c081876d0d1a)) (q (w 0xe24080030d56 0x952081c3090f41 0x24142d042558372 0x1ec42e68a05051e) (w 0x87c39185eb0be6 0x102446c8475098a 0x99408687828727 0x1c94000461d81ba))))) (q (q (q (q (w 0x80416f40018d7a 0x24140008221056a 0x21bc1478a05088e 0x1b141cf84ff0db6) (w 0x17d42a085870da6 0x17342f587b10f2e 0x640ae40018be6 0x15242a080b7025e)) (q (w 0x8862c983dc8033 0x11ba2a4c06f0271 0x184392459380c2 0x18603088628d1b) (w 0x17ac35ec7b11209 0x1e02392c5f30b9a 0x21c548478391fa 0xc4414789328f3f))) (q (q (w 0xa242c387b10b9a 0x17d42f585f30e4a 0xe4e20484c50726 0x111c48283490b69) (w 0x1ec40f043498812 0x10241a485c70f2e 0x6c10f884083c3 0x7842ea85bd0f1a)) (q (w 0x111c3d885f50ab2 0xe9407785f30b9a 0x13142f587970812 0xa2410f82e08037) (w 0x13a4104849683c3 0xd26284858a8413 0xe961c9898f0eed 0x1e5c24bc78d0da1)))) (q (q (q (w 0x27c43c183a50bd6 0x49c18785eb0f62 0x13142f985cd1526 0x187425e8706874b) (w 0x1afc2d08a170e1a 0x27c4437868b0f02 0xe9420484070802 0x17d42c3839f09a2)) (q (w 0x17345498127061e 0x11d21d2c4c50be6 0x4340c182a5018a 0x2240c68a170e1a) (w 0x1e0446d86250b42 0x100427f886f0d16 0xdc41b483ff0812 0xf8c1fa8449088a))) (q (q (w 0xe7c54983a5078e 0x17d42c3843f0006 0xc3c26285f30b9a 0xf3422240c5824e) (w 0x13fc3a143a58802 0x1734502839309d3 0x16d639d84c50be6 0x1b242da840909d1)) (q (w 0xc3c21f8003018a 0x13fc00140c5824e 0x7b446c44e9887e 0x1b443bb8841043e) (w 0xda41d1878d0632 0x1ec43cb85f50ab2 0x17cc2e684470bd6 0x12f437141ed898a))))))) (q (q (q (q (q (q (w 0x196407f86fb0a2e 0x13142f581ed0e86 0x16fa07fc4e9018a 0x21c4bd809f00de) (w 0xdc43128a0d044e 0x7b60c386bf06ce 0xcdc18d83090eed 0x3240f684490442)) (q (w 0x1e040c383f901ae 0x100434587430cd2 0x3fc1ff8409080e 0x2d41cf84d109d2) (w 0x13142f985cd0b36 0x3160628127061e 0x16d2000c0010c5d 0xe4c325868d114a))) (q (q (w 0x150427f87830002 0x111c1d287b10bea 0xb9c2f985cd140a 0xc26285eb0f2e) (w 0x4b2064c0c5087e 0x1ac346832308de 0x1cbc32587811526 0x150427f80010e86)) (q (w 0x17cc2e683a50bea 0xc06484070812 0x626280c5087e 0x3263cb84970d91) (w 0x1e5c31c878d0c81 0x1e3400d877681ff 0x17cc2e682e7140a 0x17ac3cb87b10f06)))) (q (q (q (w 0x12b44e5401b898a 0x12f4371829b1186 0x120407f801b0cb2 0x32427f84c50bd6) (w 0x4062843f0006 0x21ba00dc4c50bd6 0x10fc001839f09fe 0x23741ce40c98036)) (q (w 0x175409680ad0742 0x17d42a0874300d6 0x192c26285f30b36 0x13fc33483f90812) (w 0x400d80c90812 0x621f8003018a 0x23e200dc227100d 0x13ba062c3cd07ae))) (q (q (w 0x7417c40c98582 0x146207fc31f0636 0x13120f6c0bd0162 0x13fc14a41038206) (w 0xb0627e8444852b 0xbba173c8710bd5 0xf8c0f780150022 0x13fc4f887cf12ce)) (q (w 0x13743f542ef8902 0xac423a43938e02 0xc1c986ce8743 0xe821c9c0010ec6) (w 0x120428289a304f6 0xe8e1c98a5b0d6a 0x18cc24bc3090add 0xe8436187030df6))))) (q (q (q (q (w 0xbc426285f30b36 0xe8c4b687b90482 0x268c4c2827b095a 0x12041c983eb0a0a) (w 0xe8e00089d68727 0xc27f86ab0c39 0x2b42ea44e98002 0x3e43468a0a89fb)) (q (w 0x28943c688c70826 0xbc427e839d105e 0x1ae4481831d0662 0x19fc274863f00d6) (w 0x1e5c507859b0b9a 0x17d42f585f30a82 0x1c6c39b84c50612 0x1fac27f86cf0eca))) (q (q (w 0xe1d180010006 0x11d417083c91411 0x17d42a08587025e 0xc3b143a3898a) (w 0x261a000c3930002 0xa7c26581370262 0x26dc4f88a1f0f52 0x1ea2001c48112de)) (q (w 0x3744fe898908c2 0x8b428283eb04ca 0x63c0ca80028263 0xe28283eb033e) (w 0x28e403381910c25 0x1cf417889b9063a 0x18bc360866f0612 0x12b428286d10d92)))) (q (q (q (w 0x4de1f589b70992 0x185a14fc1910c15 0x28e40c882e10446 0xbc44dc84970cf2) (w 0x26dc264896f04f6 0x255c47944e987d6 0xe8c0c5866089fb 0x1a04035874d1472)) (q (w 0x13a438f876f0e72 0x1f5427e82f11372 0x12b426487bd026e 0x26dc52d827b0956) (w 0x1ec42cd848112de 0x17ac2f985870a4a 0xe4c00184c50bea 0x12a2001c00107d6))) (q (q (w 0xb0c545849f0416 0x1a3c33789970182 0xa7c18e41378f56 0x190431483091472) (w 0x1d341d1429f8c72 0x1dbc39c866100d6 0x4dc14f84e90e3e 0xbc417f89b906ee)) (q (w 0x12b426482410f7a 0x25bc4db896d04f6 0x161c3d8859b0902 0x13142fa85eb0be6) (w 0xe4c00186a70262 0x6000850507d6 0xbe4001c46f0b21 0x23ea098c68d025a)))))) (q (q (q (q (q (w 0xe0c42241378792 0xe4e25e87e0853f 0xe8e0df811d04c5 0x1452237c0250639) (w 0x922255c3c910ba 0xbfc231446188c2 0x263c29b44e98362 0x149615587e289fb)) (q (w 0x15be36d82b10d85 0x1d2a2dac4bf0e95 0x12e43be45bd8976 0x185e42f85bc8c17) (w 0x2a305c60b0ef1 0x1fdc1778433085a 0x8b43d284ff12ce 0x12f43a586ed0702))) (q (q (w 0x1c143bc86b10976 0xbbe3ac87810c16 0x2362312c381075d 0xfac2de46a78446) (w 0xddc282844f0ef2 0xbfc2be444f8c16 0x217c31289e1115a 0x28742da86b10702)) (q (w 0x113c38287590efa 0x15f452185bc889f 0x1d6430b81230236 0x113e3bc844f0e0a) (w 0x12ec3a589b91481 0x108420d860b0ef2 0x1dba227c759089e 0x4841db830308ce)))) (q (q (q (w 0x1e0c1ff84110d06 0x13142f585d30f62 0x1de425d874b0702 0x1d94272875908e6) (w 0xbbe38282ef089e 0x1142227c2b709dd 0x26da2dac41f07be 0xc7a2dec3e10992)) (q (w 0x15042cd812d12b6 0x12da305c5f50be6 0x98a25bc1a70352 0x2d4373405380a6) (w 0x2d42d546178dca 0x3c35486838002 0x12a2358c0130012 0x2d4500435d86ba))) (q (q (w 0x741c746b5924e 0x17442a080bf025e 0xa7a00ec5c90f92 0x46c174429f87ca) (w 0xa2c52b438f8246 0x13043c246bf843e 0x77621181dc8e07 0x2aa382c3cb0645)) (q (w 0x2ae1c482350236 0xeba11ac1ff04a1 0x5fa1d7c2eb05da 0xb4c0aa832f086a) (w 0x12ec2d587af07c6 0x77c0ec81d50546 0x756087833f05d2 0xa6c0ecc4b90b5d))))) (q (q (q (q (w 0xabc23a41d583aa 0x63435385f883bf 0x16aa0eac27b03aa 0x7544f9833f8976) (w 0x171413d81df0cda 0x1bf20eac5cf0b4e 0x9122e7c6ff016a 0x8dc13d828d0fb2)) (q (w 0x19b6142892c8bf3 0x88c03489530395 0x1c6e1b888148e0f 0x4b238fc98f0b8d) (w 0x1e32392c0e913d2 0x27a4095473d8826 0x43a3474d8172 0x10b44954765816a))) (q (q (w 0x430b476f8866 0xe0425b46178dce 0x1e8625d86a48f07 0x1e9634184b90d75) (w 0x1e843c1c4c70f05 0x4c00787a48f43 0xeca3d2c6b70012 0xe0408a8a211322)) (q (w 0x92413281d48767 0x1a4c31a89fd113a 0x69c2d58381097a 0x2400985c50346) (w 0x13fc44d41d5801e 0x12042314635898e 0x7520d4c1a90346 0x18b435b87a50976)))) (q (q (q (w 0x18b61a9831683ab 0x1e96349895d0491 0xe7215cc2b909d5 0x108c42f47a987da) (w 0xa1c14687a48f57 0x68c00781a704f6 0x114e1ef84528347 0x4844ff47a58836)) (q (w 0x15ee1f6857a8f5f 0x1ca23ddc1210f1d 0x12e439447c98976 0x16ae3e485aa8fab) (w 0xf1c1ec895d0735 0x76634181d88f93 0x7dc23181f11109 0x10a40c7808e83e3))) (q (q (w 0x7de21089dc811f 0x1e12214c41b13b9 0x1d3c3f0c0b5097e 0x20be06d83988fd7) (w 0x20f608381110b89 0x912420c45f0731 0x1682257c4af09aa 0xf5422444d5880e)) (q (w 0xe401a484586da 0x2841ac8096806b 0xd6621789f48073 0x21761b888750541) (w 0x36c016844d0069 0x113625c8788805b 0x1b6c3a185d50f0d 0x1e1c1c9864b015a)))))))) (q (q (q (q (q (q (q (w 0xe4c1c088408727 0x1ac49f43938ea6 0x18c051850e9083 0x104096486380b6) (w 0x1ac305404180b6 0xfdc1f2800a90df 0x22161f48a6e90eb 0x285a452c38512c1)) (q (w 0xf2449148ad8792 0x1d84000844c917f 0xe4e3c387530726 0x5ae0b5827502dd) (w 0x27d20b7c33105f1 0x10bc4dc42758836 0x11361f283968663 0xe5a3d4c0d70f51))) (q (q (w 0x1a82463c38501a2 0x11c0a08397005e 0x11e0ca83ed0f52 0x185c350c4b90de5) (w 0xff23d4c39f0c2f 0xe5a46dc3250656 0xe2c1e383d90fb2 0x237617d89da8fb3)) (q (w 0x17de08981090bed 0x39a475c3f50729 0x48442f4007800e 0x23ce181894281cf) (w 0xec247ec2010fc5 0x9ec0d048ff8ede 0x11143ec86f309c2 0x17d42f985870b9a)))) (q (q (q (w 0x1abc36e47d9898a 0xed434980e9071e 0x157c2cd831d0606 0xbc426285f50be6) (w 0x4841db46af80d6 0x18c02d850e9207 0x1b60368448927f 0x20be17f8381105d)) (q (w 0x17c049801f025d 0x24e2c480fe803f 0x24aa07fc411089d 0x111a227c42f086a) (w 0x10cc47645898822 0x82427649438936 0x1eee0c487ba8413 0x110e20683690885))) (q (q (w 0x23f24a9c50f11ed 0x7a43d882bb0e32 0x24f426284750bd6 0x1bb436f8411056e) (w 0x16241b48411140a 0x22de06d88b68b13 0x17da47ec2ff0bdd 0x10143f145f7905e)) (q (w 0x1bcc4dc88ea905f 0x23fc4e6842d0972 0x23ae2fb83810762 0x26e426487b50fb1) (w 0x12e43798a53072a 0x106c22786e90ce2 0xbec47586f507fe 0x1bcc52983951372))))) (q (q (q (q (w 0x1b023dac3810972 0x21cc375846b0372 0x28841da86dd0606 0xe044e685f70f6a) (w 0xdc403645f78bee 0x17de2fb86f08dbb 0xbaa3dac0e11295 0x18944f0885f0152)) (q (w 0x1f0e20887c285d7 0xf1c1ff83570de1 0x10841f4892a86af 0xe5c1de83570dd2) (w 0x1abc36043578702 0x18c417f86eb0dc6 0xe641ab86f10bee 0xfd435043578702))) (q (q (w 0xe043ff46af8de2 0xf941e246af8d5e 0xed44f383131256 0x1624338844f023e) (w 0xd5c1c087b50dc6 0x13142f985cd0d5e 0x3400343c58de2 0x2864074885e800f)) (q (w 0xd5c37880ad0c62 0x18c4a9400d8bee 0x113c33880eb0dc6 0x4bc01f800d07fe) (w 0x17341e286531432 0x13142fa85f30a82 0x17dc31886ed0dbe 0x1abc1ab80ad0de2)))) (q (q (q (w 0x106c210892a807f 0x1abc01f86e9001a 0xfe1f28a70801b 0x17d21abc1e905bd) (w 0x23da1e2c4c513c6 0xbfc480444f92a2 0xf1c3ff876e8b13 0x17de00686f50702)) (q (w 0xb7c17082b31499 0x13fc4b346319216 0x22bc10b88168ca7 0x1fa210bc4c709f2) (w 0x17dc1c089ad05d6 0x25f2175c693078e 0x13fc10b45f786d2 0xcc1a083008ce3))) (q (q (w 0xd0644a87448067 0x11f2357c4b90ea1 0x1dc223ec5130bb2 0x1e643d8864f0f7a) (w 0x1ec1a245d98afe 0x3c436a42fd85fa 0xb84096821f01d6 0x11d42fa85870a82)) (q (w 0x12fc3a7464f898a 0x1b5625c875e8d83 0x131236fc4bb0f0d 0x1b62371c06b1382) (w 0xa6412446eb8972 0x195c54346ed835e 0x1d0232bc22d108e 0x12ec365476f8972)))))) (q (q (q (q (q (w 0x1ed625d86f08ee3 0x1ef63a780b50eb9 0x98c130822d04d5 0xf7c1f489a884c3) (w 0x1f66111880a84d7 0x143a30ec7c70c39 0x15223e3c68d00b2 0x1e842e245498216)) (q (w 0x3c00480130d06 0x1a940d182da8d07 0x13142fa85870976 0x68e15286830d76) (w 0x111422383cb133d 0x140410b46a5940a 0xf7c1f486108a03 0x6060a581808f43))) (q (q (w 0x20da3f0c4bb0fc1 0x45441e47e987d6 0x39e21280e68fff 0x2462405c1911059) (w 0xe1c214481789fe 0x7be27f81ee8853 0x1e3a23ec47108f9 0x267432b478f8312)) (q (w 0x90612084e28caf 0x8d20e7c333039d 0x27344c54235857a 0xcce035864e857b) (w 0x22ea098c2e50261 0x68c3bd42e58ef6 0x193e0e988aa8347 0x28da3fdc5030ff5)))) (q (q (q (w 0x20b6097812d01ee 0x29721e7c36d079d 0x18c02d8519146e 0x9bc129482d905a) (w 0x20de21189dc84df 0x1d2241ec5051345 0x1dca439c0b50002 0x436548ab8976)) (q (w 0x5bc18e48af8db2 0xefc0be416f863e 0x140c0bf89c9110a 0x114a1dfc42b031e) (w 0xd240b7441f883e 0x12ec47e87508693 0x63c0a044538f0a 0x23ae0d886f29177))) (q (q (w 0xa84311818d0281 0x1b64475824b04f6 0x36411b85f50b0e 0x188c13d82a081b3) (w 0x1b6406c80710056 0x1af2015c5f50b0e 0x36629b85410ba2 0x13e2475c2231251)) (q (w 0x1d9a218c4cd0862 0x12d444444f9820e 0x222610a8767916e 0x1a2227cc4f90e15) (w 0x85427c827b03be 0x1f843a8813d145a 0x1bc2d748b78f0a 0x4242d748ff80e2))))) (q (q (q (q (w 0x13143c249198226 0xabc12b87990bd6 0xb9e17384c49257 0x3a449581b90ee9) (w 0x13e436c82150d12 0x229422f82489257 0x65c09d88ff0462 0x1e2c4e9827b0c46)) (q (w 0x1b643a882af0bb2 0x49c01187e1046e 0x1e7c169880a8f17 0x146c46e817d029e) (w 0x23fc3fd85b5070a 0x63c09d826506fe 0xac41df8788829f 0xfb446342d3854a))) (q (q (w 0x63c09d88ff029e 0x16044e9414f81ba 0xb4c0a786230bda 0x1e1436c81270046) (w 0x88c5198774829f 0x1b64093802300d2 0x1d0426285f50ab2 0x251c3c442d38f0a)) (q (w 0xb4c311837f0ff6 0x3a426285f50abe 0x1e140938023029e 0xe0c1ef87b8829f) (w 0xefe06e88dc85a7 0x1a2431182af0e0d 0x23c3a081970e16 0x9ec36c88b70092)))) (q (q (q (w 0x26640d58035120e 0x5f435d804713fa 0xe7446382d3077e 0x1d7c3dc84b501ba) (w 0x24ac3c5404993e6 0x27cc3af80dd07bf 0x1dac024814f0d12 0x12606e839d05fe)) (q (w 0x8aa28fc51f0f11 0x1e743fe420d841a 0x147c28184270936 0x116c254422b8d12) (w 0x1e741688399041a 0x109c24d845709f6 0xf7a106c3770a06 0xefc0be80dd0456))) (q (q (w 0x1a24093802305a6 0x2462115c76b029e 0x229c18183b508a6 0x1d7c21082d18eea) (w 0x1b6434482af0456 0x3740938023029e 0x1dac16983bf02fa 0x374126820c829f)) (q (w 0x5c416983bf02fa 0x27f4016825a82fb 0x8b427c81110b86 0x1aec0be870b0cae) (w 0x1241f680dd099e 0x4f2016c14f0ed6 0x3740c788bb1112 0x1a22088c14f0ed6))))))) (q (q (q (q (q (q (w 0x1d7a016c111005a 0x5043b38919116e 0x53c0a0c0dd027a 0x2884168870a829f) (w 0xadc4e985d90ebe 0x53c0cb844b0c46 0x49c36c802d0f12 0x1243b580dd046e)) (q (w 0x9ba016c1110d12 0x10143f183b101d2 0x11144ba836d07fe 0xe041e382f10892) (w 0x87c10e89f31142 0x77c17382df0ebe 0x8c395877d055e 0x17d42af8587024e))) (q (q (w 0x13142f985cd0b36 0x5043c2802d0db2 0x44617f82148093 0x4441cc84b51375) (w 0x124344821501ba 0x1ec1fe41118e82 0xe7401d838302d2 0xa8431182ff0732)) (q (w 0x854088827b047a 0x161c21f80dd026a 0xb436c84c50bea 0x12434481410f0a) (w 0x52448a403b8e82 0x1ee1c2851b02a2 0xd341dc815b0441 0xc7c2248095146a)))) (q (q (q (w 0x177c11182a1088e 0x15c03d88ff0c46 0x124344803b0276 0x161c296859b0b9a) (w 0x1d0426285f50be6 0x3741c5872b0efa 0x1e1401686d9087e 0xf1c43484448077)) (q (w 0x17cc4f983810b9a 0x1e1417384c50ebe 0x195a024c689005a 0x49c024870b0046) (w 0x289c27c402381ba 0x26ba024c0230e16 0xb6c450811304f6 0x37417389410ebe))) (q (q (w 0x1a243c282af01d2 0x12401d80230266 0x1e1401584c48047 0xec0118133042a) (w 0xee41eb84d48057 0x17cc2e6806d088e 0xe943f14049898a 0xab4024836f06d6)) (q (w 0x161c2e689d3142e 0xa2413f85f50be6 0x1df43c288d9098a 0x88c333802d0e56) (w 0x63431181870db2 0x1c2a024c03b0046 0x8c35d80490c3a 0xe041ac89148093))))) (q (q (q (q (w 0x61c01580490ebe 0x10fc06e803b0046 0x10244c74023805a 0xb601188968057) (w 0x1e1201dc18d0a91 0x3b450c402d805a 0x161c50b85150792 0x13142fa85410d1a)) (q (w 0x16dc02f82248093 0x144c28a83c90ad6 0x157c412823511f6 0xa2407b80ed0b0e) (w 0xe841e285f504fe 0xf1407b8049098a 0x2442024c24d0dee 0x1a2c222405f87f2))) (q (q (w 0x256035851080f7 0x4460958593025d 0x1f0a099c2290b19 0xac416d4135856e) (w 0x53e41683228283 0x5461b483051029 0x21aa0adc4010f95 0x3c451b416980fa)) (q (w 0x15e449f812f025a 0x111a0bec8cb0646 0x17dc0be420d86d2 0x1ab20bec8c9079e) (w 0x3430b41ad835a 0x363da86e50de2 0x173422282eb0c2d 0x85637884c50be6)))) (q (q (q (w 0x1bcc338894314a5 0x1bd434986e70972 0x1bc410a83ff001a 0x1ea43da86e50dd2) (w 0xfac28042158de2 0x7fc102846c844b 0x108c11286a0840b 0x1bd43da86e50d26)) (q (w 0x185c3788215001a 0xbcc190400d8de2 0xab4289421586da 0x13e1af804e844b) (w 0x8ae51387ff0f21 0x281422381e90695 0x3fc10087190576 0x161c3d885cd0342))) (q (q (w 0x24f42fa85eb0be6 0x7dc00840ff856e 0x28d422741e98852 0x13142f9859b0b9a) (w 0x150438888de83ef 0x13142ea85f5016e 0x1fe20fbc06b03ee 0x99432b42018a0a)) (q (w 0x96e1f28602847b 0x9be1be84870689 0x27f2168c4331199 0x1d42173c22d04ca) (w 0x240a175c75f0fc2 0xd8c0bd431f886a 0x12ec3a9434b82fe 0xd8e415800c869b)))))) (q (q (q (q (q (w 0x2160df80850431 0x1d1a10cc02d0c91 0x21cc3ab436b8976 0xe863b2875486df) (w 0xed6188897f1421 0x16721dcc87f0f8d 0xefe03488a30fda 0x15a2023c0d7008d)) (q (w 0x1bc17643c58516 0x26e2069c13b01a6 0x7ac170413b8836 0x14fc2fe858509a6) (w 0x238a0f5c28b0a72 0xe0c226428b821e 0xf7e07d89728793 0x11821fec00b1519))) (q (q (w 0x19721c8c4b50722 0x441fe4401851a 0x23ec07b84aa87fb 0x10a62c38644884f) (w 0x892225c9370889 0x4cc4bd4225854e 0x184c2d88a74889b 0x116e21689a888a7)) (q (w 0x9ae13589b90729 0x22ba230c7c90019 0x133e25c846d8976 0x321ccc4ad0731) (w 0x13561348a89097a 0x1eec2d381d70899 0x75e34785ad0312 0xb6c16f820511f5)))) (q (q (q (w 0x5bc4318154840b 0x70c0a1801903b6 0xad4130818511f6 0x15e42c58205054a) (w 0x2a4c14785610b42 0xcac09386d30d8a 0x174c2fa8587068e 0x17cc2e6859b0bd6)) (q (w 0x75c32886d1098a 0xc4c1a9835f08a6 0x166c09089030606 0xe2c21a84c50be6) (w 0x12c31640198702 0x13c03e8867012e 0x50e20880fe812f 0x19c20aac8750b11))) (q (q (w 0x5f4365868f07f2 0x17d42a085f30b9a 0x1b1436981430db6 0x194c22d41d7898a) (w 0x76e34789430ce2 0x1b3422283c70dd6 0x17ac3cb83030752 0x17cc2e6817d0d96)) (q (w 0x50c36d85f50a82 0xc4e36286d3098a 0x19442a98a930ac9 0x10410381d7037a) (w 0x25dc23584670db2 0xc4c1ff84050972 0xc0c36986c50bee 0x17d42a0855f0da2))))) (q (q (q (q (w 0x17cc2e685eb0ba6 0x139c1024041898a 0x6f654985a10832 0xe040de88c30ca1) (w 0x3436588af0d9a 0x12f425d846706a2 0x161c18186d30d8a 0x17342f585d30bea)) (q (w 0x100c36c84c50be6 0x12f4006881b0db6 0x10433786d10d1e 0x6f623686cd0db2) (w 0x3a4130801905b1 0x286436d82a50ade 0x168447c81db040a 0x1b1442983cd0d96))) (q (q (w 0x1b4418181270da6 0x17ac2e985f50b0e 0x1b3436c80410cde 0x11141e38a0508da) (w 0x17340de844706d2 0x16c03184c50be6 0xa941ad818083af 0x4cc03f82df1352)) (q (w 0x1f4c04f80990436 0x15c0eb86510312 0x17d42c3804f0d1e 0x19bc181859b08a6) (w 0x11b436686d90082 0x17340de844706ce 0x1b2a020c4c50be6 0xbc4056838d1202)))) (q (q (q (w 0xf1c020831d025e 0x11b436681bd088a 0x166c2fa85410606 0x12e426285f30b9a) (w 0x2663b886d68083 0x320c0c8a90dd5 0x38c00641bd8af6 0x75e1bd820081c7)) (q (w 0x80624e894509ed 0x8320adc3cb02b5 0x17340ce4207880e 0x35606a800c84c3) (w 0xb660d082b711c1 0x57e0c2815f0305 0x320c2c4351351 0x263c40142318462))) (q (q (w 0x1df4000874a8627 0x79e05c81e6863b 0x3214bc2970019 0x91c00642438486) (w 0xcae3c8800c848f 0x32122c2450019 0x92400640dd81ba 0x92e125800c8493)) (q (w 0x3206fc0df0019 0x34400640cb8196 0x396072800c81a3 0x3211fc23f0019) (w 0x8b4006426584ca 0x8be117800c845b 0x32148c2910019 0x6bc00642938526)))))))))) (q (q (q (q (q (w 0x6c60d8800c835f 0x6ca133c23704cd 0xa6c00641b3846e 0xa6614c800c8537) (w 0x321adc8430019 0x2274006435f8b46 0xea6450800c871b 0x3220cc8470019)) (q (w 0x2a1c00644538efe 0x119e3d9800c88b7 0x32107c20f0019 0x334006446b913e) (w 0x11b6348800c819b 0x32273c7f70019 0x206c00644f7924a 0x13ee488800c89f3))) (q (q (w 0x32280c8e90019 0x269400641a5834a 0x144e413800c8a23 0x3228dc66b0019) (w 0x27cc006451f903e 0x1526460800c8a5b 0x3223bc4770019 0x28ac006455391ae)) (q (w 0x7e60fc800c8ac3 0x322b5ca270019 0x145c006456f8cc6 0x15ee2dc800c8a2f) (w 0x322c6c88f0019 0x183c00645939512 0x16d63f2800c8b47 0x32250c4a10019)))) (q (q (q (w 0x13a400642418482 0x306060800c89d3 0x322dcc5f90019 0x8dc0b545c39332) (w 0x12be257800c82d7 0x322ecc7e70019 0x1bb400645df8cae 0x1e11b80068bdb)) (q (w 0x3211bc2d30019 0x8c006402d805a 0x17e02f800c8047 0x32169ca1b0019) (w 0xb9c006422b8456 0x86610c800c85cf 0x3211ec23d0019 0x11940b7400d8722))) (q (q (w 0x405a867a8723 0x1d3c05a875688cb 0x8bc14882488bf3 0x2a44ee83ae8523) (w 0x108c1c08a431152 0x242439f40a98f56 0xf1614083c4875f 0x21b2195c2650655)) (q (w 0x14ec1dc40db81b6 0xee62bf85810f2e 0xa3c301ca051265 0x150406c87b10ba2) (w 0x36618881e10a6e 0x1e1215fc0af057d 0x17443c389590582 0xee43e3854101b2))))) (q (q (q (q (w 0x36615f87270ef2 0x19ea160c18b07e1 0xac41578753140e 0x10b427a43b9854a) (w 0x120441e43f1899a 0x183e5028578899b 0x1a243af80e70e15 0x26e2073c7510ed6)) (q (w 0xe0452089cd04ea 0x18760dc8a3e8c2f 0x11664468a7308b1 0x1682322c28513a1) (w 0x1124222836d080a 0xc440f08524880b 0x354122452585b6 0xbfc2b046578536))) (q (q (w 0xe9e11883a68cc7 0x19ae3ae85930da9 0x11d437f82a50455 0x17c2115c75d03be) (w 0x1cd430d822300d2 0x6ac0d885c50076 0x1d7406e824b0bb2 0xa841118a4a8bb3)) (q (w 0x4fc0c680570c36 0x176413d80dd027a 0x19f40d581b10cee 0xf1c36e8754827f) (w 0x186c09e8397031e 0x19f433b85c50076 0x1b5201dc75d0e6a 0xbfc274856109b2)))) (q (q (q (w 0xb4c12382310076 0x1d742ec813f08d6 0xee366867d01ba 0x4fe13d813d8456) (w 0xd1c26289810809 0x22a41f187551372 0x197420088fb0ebe 0xe5c1e387170eb2)) (q (w 0x37439a875d071a 0x78c0fe813d0cd6 0x9140d784b5045e 0x37401d813f0496) (w 0x12ec3a2403b8d52 0xee3ae803b027b 0x9ec20086350ebd 0x8ae26786cc827f))) (w 0x1bfa122c4b90ed5 0xff2169c67307be 0x1c1c3850706 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139102516093015),(1,11990775497364351410180),(2,207993875794555024665588318212),(3,702645114753835061),(5,119860593524869),(6,8744716073670656098356),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,292678230446306774033379800857112767430681),(13,42207532655818064186526380050776989832),(14,1589821251701121029),(15,84634842762101855451463685),(17,1135024214354395188),(20,515044718053547161499015979150),(21,15237582618668124790857),(22,138548733771828),(25,14228693133),(26,120960574595205),(27,116561924366485),(28,7637744768020833730696),(29,963871485595402292),(31,66196547657539709675143308),(32,7342349130222526595097),(35,8301994201055870820505),(36,4686017988554945437721),(39,1630351),(41,7342659925882862485639),(44,1261055727171215367),(46,10920801280799883444231),(47,9335020892328060756020),(48,1261037035473543173),(50,1261030437329993745),(54,66526963794000),(58,10201727113),(59,123314344747336099095494722),(61,12987651859855224610908),(66,71938096854073946101915783),(71,8301967165713808564359),(73,119997989039210653320552518),(74,29319919527911915526496276),(75,7342596869989313257617),(76,1736744),(84,9408979012007084335266),(85,968374535534575763),(90,16979255381),(93,9371648634557662142485),(96,9445872497402972487732),(98,168797668231353639991157475904853425307652),(99,196819493773319),(100,14093884489946221633567),(101,84122639949876),(102,968361341596360756),(104,117107988783156),(105,4279989567306056674019465418129553),(106,86321931657268),(108,982960662546272113641279168537),(109,120960574496901),(110,117108257234996),(111,86321663090740),(113,117108525670452),(114,117107988668468),(115,76166901860644766840438814),(127,113945944449108415066161183),(128,38387822428239164099452969),(129,544992186069606473),(136,123622995624126564679229460),(139,824246153117728888),(140,968361341193584760),(152,5679290115979549802650395551670280),(153,102266460979345),(154,69825498677279),(155,262463237855234218180017823750),(157,8302039254097997709509),(158,117661972242518),(159,1148535563193335869),(160,175930383761463),(161,13909417047010304344095),(167,46525130010744942251767835077227503641),(168,3579091736498683846664),(170,7933059331675972075653),(173,563003285842878534),(175,67102393467518591308046478),(177,467994533489602041545992814728),(180,7674624745370176069774),(181,623988277066311086771828523061),(183,99143871076901861686575108),(186,14130629332913430413334),(190,7140101458947501073167453675315225),(192,8301994215348582162472),(194,8228229759804418285608),(206,1585320401322975249),(207,139103322153120),(208,175930383761439),(209,1148522920622260345),(210,1139542110049198132),(212,16980148387),(214,6004316230795595622210219781709828),(215,11611185204),(216,11074052148),(217,94569074032693),(222,1013428127953821748),(224,1148557008301383839),(225,11678310534),(231,2515281262251981731508037960089628),(232,307041168527758110209454997532),(234,1335320),(235,139103322226893),(236,657599221734514775),(237,9408979009258305265704),(238,1148557008301646014),(239,66524480462879),(240,175924880678941),(241,102266259734690),(243,11807303344999421419545),(244,1013428127752880263),(245,154489773064237),(246,15089733919008555704326),(247,9408979002109734609058),(248,68312426258419626032734356),(251,21103948867120188807617410311779491865),(252,824254949345116212),(253,71333560125763489279221905),(256,9445881521099062771887),(258,1000363762409836416793789841437),(259,1585320400987480137),(260,14094960859603549274190),(262,1585320401457242185),(263,828762948495392820),(266,99135496259598196402364441),(267,9445881522747390787746),(268,138546787024920),(272,2515281262251981731506388558430236),(274,1751958533391704108),(277,14362288168),(278,12282388532),(279,12550823988),(280,12013690932),(282,1396185707164606511),(283,1013430326977044532),(284,210015244632123),(286,824242854515867700),(287,101715899752500),(288,633901773380059437864664465460),(289,846777896962129972),(290,138553498476640),(291,828760198978109492),(292,846774597487591476),(293,846777896022474804),(295,130868544510761266101559304),(298,495452587550908438),(301,66196547783641049131622548),(304,1932097572630503441),(306,101717107744820),(307,12416630837),(309,8302016735000147902504),(311,9335043405928150999180),(314,123709756727446),(315,47832782790687),(325,968387732626989209),(327,1585336894333083677),(328,842263300809064500),(329,139100906020916),(330,77078356052853981348880541),(331,103915459944500),(332,139100905906228),(333,139100905775156),(334,9408978992213727133853),(335,1148538315798208669),(336,175925887311889),(348,1720444884026351671),(349,1720444882952609823),(350,7933045795588054106260),(351,423386195674996755),(352,9445746397714998091933),(353,860288145685758111),(355,3800421132487614603289),(357,633902378470293655521213210786),(359,1148555357825917087),(360,1148540514956050552),(361,963870386418819095),(364,69825297088543),(366,4685864841978694729759),(369,80273342496835),(370,9445881505702342918306),(371,959367336950964276),(372,887298196832829572),(373,138552828133500),(374,950348591616016516),(375,7181353014),(380,1459212463857246212),(382,71334740884036637108084869),(384,116561924366468),(389,423386198627786759),(391,548888),(392,175930383654953),(393,3800452665382795722812),(394,14362984647),(395,13826056326),(398,558512881428783188),(399,7933045821429597528223),(400,12101424440460393652249),(401,15053020595190753755202),(403,923326993851793540),(404,932334193106534532),(405,855784544783220788),(406,986377388634980484),(407,119860593524899),(408,8228216247906159075487),(409,2454434027395512070339127830323204),(413,126034501605920164077404172),(415,954843394345042041),(416,7896161296493316399129),(420,6652838345989826892325654798319620),(421,7637807818416556556438),(422,139652204839033),(423,515044718533180521813973803150),(424,1612482187558133839),(426,2951807853050911162376),(427,175926021693485),(428,120410952949910),(429,846777897297674292),(430,9445795929614452318384),(431,851275997957562420),(432,9445795937860856701104),(433,77380587633839737316589620),(437,123159530381408),(439,139102583201894),(441,14942227534160608165904),(442,262472305868950137102397882384),(449,117112150016204),(454,959382182505422900),(455,7932987261437885997188),(456,6653432568694696727400480310886404),(457,139649050722388),(460,138003005079700),(464,1139533865389334624),(465,7010587004609718640775),(466,1585320401255981085),(467,64381166666242057993084980),(468,968391031027605556),(470,554664542999747723825853546654),(471,1261073869113073684),(473,968391030155190406),(474,14906410433264178602025),(476,9335065927767061684279),(479,240182433026567651508648845329),(480,1589797059492626440),(481,140754468438203),(482,1842040974185308206),(484,120410818715796),(487,1585320400853246025),(504,1153061708313092311),(505,14906410433264178659372),(524,828760199582089268),(527,9445746396066267529375),(531,381133864703174556804201245064295560175634),(532,29059702844),(536,1153061707037786271),(540,1153061706232357023),(542,29319919473868719998050324),(545,12987079838376689000521),(549,4685968444013859799102),(550,62871005538427247334113413),(551,8032705751221024314995693410861085),(553,1139514621251829812),(554,633893310308972276954982228088),(555,1153045214564393105),(556,77380587521265691832615032),(557,9371774752391269875764),(560,527425932572828993108897931316),(562,1139497575264215070),(563,77075810226505035684167732),(564,6004048852978029629322582087221284),(566,66498779121447266145042484),(567,12101392913610580230149),(570,8120680508),(571,139103321694260),(572,89471283784231328468238340),(573,4686013480009663438889),(574,558506281070346284),(575,213312571277356),(581,1139532216055480360),(587,99135717629532080812924953),(588,1153060607593250989),(592,9408663720446252744756),(593,139654017433774),(597,1002816059322052934992117514246),(599,9482766002593492795444),(603,16778936483),(614,139103322153148),(615,8120885288),(618,9335011868083758497913),(622,572023680042197033),(623,2693494877130267500564),(627,9408979010355668992052),(635,140204712501300),(636,9408979006505968984116),(637,8117535783463230349364),(638,1265568126448885833),(640,846766900100890676),(644,1751936540138848260),(645,3481897),(646,1648378493358686257),(647,1787965337157812228),(648,828760198508224564),(649,9335065929424986906676),(650,1823994134176776196),(651,1139511321576022068),(652,1842008532686258180),(653,140204712370228),(654,1878051627853185044),(655,828762947757178932),(656,572013781551865897),(657,10330505473189151449105),(658,53171695959886790715772456505453125661),(659,227055460081734),(660,1139534415213011092),(661,3481873),(662,990910129816936500),(663,108313439338637),(664,1445712109395959849),(665,212945636025492529259076435972),(666,1153060608666992819),(669,3449113),(671,3514649),(672,3547417),(673,3318043),(674,3350811),(675,3416349),(676,77075551877505264414498868),(677,3547423),(680,3350821),(681,7859209280796557885492),(684,3547433),(685,1771072099553237975048),(687,3547447),(689,1783483730447679532),(690,14499618272979467206722),(691,1819512527466643500),(692,1842030525603495980),(693,100615582687284),(694,3416373),(695,626473526762809309505466318900),(696,163286000001062),(697,176480139534374),(700,14610298737421724516418),(701,77075441242078467832651828),(702,80273342496875),(707,3547457),(708,990910129816895621),(710,9334881253798960111668),(711,3318085),(713,1139527816062410804),(715,3449161),(716,3481929),(717,3514697),(719,119996218156275477900419097),(720,14942340130748496445506),(721,77078356066364780230991924),(722,3318109),(723,80273342496808),(724,80273342496840),(725,116558031536260),(726,959367336615452819),(727,1134987379439861884),(728,79169736351753),(729,3579091732649990455304),(730,1139511871331786804),(731,66522131365896),(732,55617155432282650738925620),(734,16980386011),(735,1143994578694602878),(737,7859159753297231028276),(738,963850593599782998),(742,3514721),(743,1139528367697477686),(745,3383655),(746,544975689837912084),(749,32947139699609123953328172),(751,828762946817654836),(752,80273342496870),(755,684627416702812184),(756,1008886589873487968),(758,1139508573870653492),(759,118211795779732),(763,1585320400450560031),(764,1139528367696969830),(766,3416445),(767,26296165957179614920155153),(768,572017632124321840),(769,520009945263137000742454331033440418644012),(770,4685968447312595968073),(773,933473892937211090795355119624),(774,725163654659670032),(775,980554900497293909560847351874),(776,119860593524856),(778,7268841412844082880644),(779,1139534415213011094),(782,1697913688528707625),(783,549700692145365843807275499662),(786,122060220833990),(789,1153061709319487663),(790,14027382918),(792,6490680590218210865775342847918111),(794,17114833084),(795,824242854582845560),(802,279253417023741974),(807,138551150108828),(809,140204712829133),(811,9334881261495541506100),(817,990909030103818292),(822,572010482547023901),(824,1148557008100360354),(833,140204712419449),(834,1333088032240345093),(838,1261030437598470149),(842,623989487800123290906336002184),(843,59847953106111429574983815),(844,77380661434346623051677854),(845,63473212971790566438557358302467293212),(846,1153045214564942031),(847,1153061709319610556),(849,436900847075950640),(850,58488567378209363114513462012817031212),(851,66524480348177),(854,10920936384940078211079),(855,138552693170260),(856,139102583545977),(857,193528878342238),(858,9335034403677772824780),(860,12618036865012607426579),(862,1860180168674123855),(863,562974695184695304),(864,14228103288),(867,812155164550547077629211099144),(879,17046683733),(880,3579051193653321211912),(881,4464440867097980248089),(887,175930383753245),(891,1491011),(892,1153061709319749822),(897,16912416821),(898,1010196854899879905402200621122),(904,14647012062339038109700),(906,1612349146650828841),(908,1720444883154198590),(909,3579091728801498013704),(910,1139540462862303411),(911,1589827299619561545),(912,138003139313814),(913,1819524075560099884),(914,5571380628855558709256),(916,80273342496888),(918,1585320401323122719),(920,31133049917342388060495894),(926,12618144960200965808201),(934,31133049917337438513209366),(941,13208364209364596613161),(951,16912425032),(957,1148522920622260386),(961,1148557007630540963),(966,1540287703718486089),(967,549700692145365843257385468049),(969,3468379737509561810952),(970,3579060201952221798408),(971,3383639),(972,3383607),(973,247718872306884616),(975,62871669679760696973426833),(976,1013431426489106552),(977,154487222747158),(978,9445746396066402181280),(979,138003474981012),(981,1148541614467752086),(982,314468810091802611547632033836),(983,9408807852129016660127),(984,3383679),(987,130306355986516),(989,549710363957796167558068674705),(990,139102583947384),(991,140204712886460),(992,14905446626656480796713),(994,4685968444013859700798),(995,983009019209995691254937231378),(997,436900847076171846),(998,2892097),(999,1153061709319864508),(1000,210015244501047),(1001,1139531116677685405),(1002,80273342496893),(1003,57429843203460139597349006),(1004,1441220602986995729),(1005,9335052420825128099997),(1006,163281637924902),(1007,140754468700348),(1008,712789),(1009,262470492037476332793191841836),(1012,1139534415615606868),(1013,14228062295),(1015,1139528917520195737),(1016,1153060607928934588),(1017,77380661434337277001351325),(1018,69823015346214),(1021,1148541613997547673),(1023,824242854582845526),(1024,170432825581606),(1026,2629929),(1027,345764107516461582118808967110381446242440),(1028,38387195238940657974698025),(1029,8301967182756440096913),(1030,3449175),(1031,3137879),(1032,175930383663135),(1033,3579082725450735730696),(1034,3579091732649990471688),(1035,140204712624301),(1036,572008833883758630),(1038,3449129),(1040,1540300898059345990),(1041,572010485097603134),(1042,175930383720496),(1044,69825498578975),(1047,17614238573113873849913672600012554271),(1048,188570405363750),(1049,23689936956),(1050,436900847075967036),(1051,1148541614467727495),(1052,24181209932205710035435528),(1053,153941761531912),(1055,1261030437330010129),(1056,89464311009554755215458329),(1058,1585335794821341257),(1060,2951807853050911178760),(1061,103912372101158),(1062,4685720713594532995080),(1063,2287643984011888607240),(1064,1396149973036507155),(1066,1261038134985170951),(1067,2629913),(1068,1396163716931960863),(1069,1153061709319880894),(1070,3579082721601572380689),(1071,122060220833942),(1072,2693494877130267500566),(1074,66498779238544706425299091),(1079,933473892937211090795355250713),(1080,227054990057503),(1081,139096341921879),(1083,163279154610184),(1084,10920801280799883444249),(1085,7674633752569565028488),(1086,968374535333118072),(1088,9445881521098324369567),(1089,60150848751903525773131908),(1090,1153045213960839328),(1091,314470321470415540720478142508),(1093,1139532216055480440),(1094,1153045214095073440),(1096,196825936879654),(1097,76471568700152851159310493),(1098,69824827088921),(1100,16913170553),(1101,140754468946108),(1105,12101501001654058950673),(1107,463909248687333417),(1108,1139534415078768788),(1109,835669),(1110,6490633536406168386434417777876998),(1112,77380661434355418943291554),(1113,66497856797758229383905413),(1114,9371914347487110922366),(1116,8120680496),(1118,138004548583588),(1119,2150098843603495085129571208699910),(1122,1585336894333083733),(1127,69824827326495),(1128,1612345296145539113),(1129,1004420928095117432),(1130,572010484359102495),(1132,8120664112),(1133,1135030266232430748),(1134,123709353992340),(1135,1261048030589820950),(1138,210015244132399),(1139,4462662491399139192998255449546760),(1141,279245719435616264),(1142,140204713033950),(1143,9445881522747390484639),(1144,140204712902846),(1145,1148538315932352583),(1146,119860593524808),(1147,8032705751221024315005589015511069),(1149,1819512527667970077),(1150,118211795386501),(1152,990910129817288852),(1153,8191322758108935544991),(1154,1720568580225638479),(1155,108312969494662),(1157,175930249535519),(1158,76473265944715673285705885),(1159,66525352976425),(1161,7932955736241568268447),(1163,140204712927439),(1165,732917934022602877949127720968),(1166,7637744768021773295756),(1167,855784546460033047),(1168,194065480204296),(1169,1819512527466668073),(1171,981902380337037398),(1172,279249567927812104),(1174,69825498415135),(1175,999917329072046230),(1176,69825297104956),(1178,279256163923689480),(1180,1139532215585316984),(1181,1819512527802261548),(1183,14647043593583743614985),(1185,140204712845519),(1187,170432825581590),(1188,1008926177124515936),(1190,238048428613670),(1191,122408425186410819356295234),(1192,119688342092277903713206338),(1194,8228216247351033626654),(1196,1585335794821480477),(1199,1315079681783144452),(1201,4685936895723636596744),(1202,66498484090639526938181777),(1204,7674633752569565028492),(1205,77380661434346075107868792),(1207,139103322210492),(1208,572017632325533727),(1212,196819494248527),(1213,7674638256168252850309),(1217,1585320401457192977),(1220,1139534415078654100),(1222,999917328870596761),(1223,1860043277261791305),(1225,62870636653085369849487496),(1226,1585320400987488287),(1229,1153052362329686097),(1232,120960709206212),(1235,563003285842878486),(1237,1013432525396369528),(1240,9335065933273747415185),(1241,1153061707238989983),(1242,436899747228737567),(1243,139104999973084),(1244,119861063303365),(1246,633893310309017312951255933048),(1247,68009715161149554038136982),(1249,1153061707440578750),(1250,990909030103941253),(1251,999917328870785158),(1252,1153061706232479903),(1253,9335178530960543547549),(1254,118211594543254),(1255,117112082899092),(1256,34088887443478),(1257,175926021529617),(1260,210015244632119),(1262,122060220809351),(1263,999917328669073543),(1266,8191322758109539254407),(1267,138003609215111),(1269,7563957791726800871560),(1270,1022438075987951764),(1271,10330568534579856269337),(1272,17114833116),(1275,175926021627933),(1276,1333105624627838993),(1277,79172890468361),(1281,1148522919883980959),(1282,193520556818509),(1286,626464157218677831915835392145),(1287,227057674674207),(1289,31133418915280303409061913),(1290,1585336894333091871),(1291,14906410421715883859997),(1292,66522131382292),(1296,999917329071923353),(1297,999917328601890950),(1300,433311053604868139712348897324),(1303,1396172513494884393),(1306,12987985061900783788040),(1307,15089819494548301324294),(1309,8301863596116719902868),(1310,702645112807268373),(1312,1139534415213011140),(1313,1139534415213011077),(1314,117112150016197),(1315,1842030525804879918),(1316,2693503884329522348057),(1319,309517049676330112222436499502),(1320,1148540514217484408),(1322,4685864846374794895368),(1324,10920801280799883427865),(1327,1720480069539602523),(1328,80273342496821),(1329,1720444883556900943),(1330,207994783005536658841307095046),(1331,12101960372664676982809),(1332,1148541615004549240),(1333,1013429776953213048),(1334,6752310067929776644246),(1339,1153061709319626942),(1340,6862963503626974257287),(1341,77380661434336727245512824),(1342,711634717661126679),(1343,711634717660880919),(1344,9445881497455267430559),(1346,5645361291824506896504),(1351,262470492037476332793191866409),(1353,1585320400316342301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610125,get4 s2610125 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610125 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a1c2c3a10489 0x2bc088405180a2 0x8411d40538f8e 0x862a3856d02ba) (w 0x44626384f10595 0x12f425c85130045 0x4ac05681808047 0x13142fa854101d2)) (q (w 0x217c1c080230c5e 0x108420d826a8047 0x270a011c3810046 0x8c115415d8a06) (w 0x6060d782488047 0x8ae2a480791239 0xaea0c2c42f0309 0xfdc4b2423b8822))) (q (q (w 0x1b641fc81da84d7 0xaee26786cd0972 0x1b641fc80e10b11 0xb2e26786cd0972) (w 0x25a424382291219 0x111c03f8367013a 0x10448183ff030a 0x16b40c485a70106)) (q (w 0x17cc0a185cd0cde 0xe04362868f0da6 0xaec36d83f90d92 0x1b643f7862f0596) (w 0x1b3c26786cd0972 0x135215dc4c50046 0x1b3425c86d90fde 0xffc30542cb899e)))) (q (q (q (w 0x17cc2e683979306 0x1fbc31785b10702 0x133c36684b90db2 0xb2c15d861306e2) (w 0x131401186cf0d92 0x76c4a1848a8577 0x1b6426786cd03b7 0xffc47b42cb8972)) (q (w 0x19bc0968903127e 0x50c36185410b9a 0x12402085f50be6 0xf7e36286d3098a) (w 0x4a429980430d8d 0x2b405b80af07be 0x6424585f30b36 0xaec32880490d86))) (q (q (w 0x19bc26786cd0702 0xb2c36d84c50286 0x8c36786c90da6 0x10e25c86d90d8a) (w 0x1c8c26581e503c5 0x1b44229820509c2 0x16842d38697037e 0x28c1b4831905fa)) (q (w 0x14cc223837d090e 0x16c402d83ff030a 0x48450c805700c6 0x10c0978a931206) (w 0x19bc00c828f0916 0x161c2a085d30b9a 0x17ac2f981430d86 0x131402480410bea))))) (q (q (q (q (w 0x1b4c25e82cb0db6 0x1b341c086c50d1e 0x1b2425c86d9099e 0xaec32880230d9e) (w 0x14b44e6848a8033 0x43c25c86d90702 0x1b4c26281430cde 0x18bc36280230d9e)) (q (w 0x12f426786cd0032 0x640ed86da8033 0x12e436c84cf0d9a 0xabc07e86448033) (w 0x26400c86d68047 0x10601980a08033 0x10e03781130271 0x184202dc35708e9))) (q (q (w 0x22c0f140998836 0x15fa014c3250052 0xc243ad40a390e2 0xdfc254848f06de) (w 0x88c3db86190a0a 0x174c00084d10436 0x43e05a84c50bd6 0xb7c05a80010771)) (q (w 0x13142fa8587021e 0x185411e410f8032 0xb9c06e8035073a 0x27c427f896a806b) (w 0x18428a83b4830b 0x556070815483b7 0x24e2bc83750125 0xfca0f2c4bb0c75)))) (q (q (q (w 0x6fc536420591f6 0x17dc417423d8246 0x1a447542bb8d4a 0x3b407b85088597) (w 0x1d4c05a876085cf 0xbf625d86fc816b 0x21021abc6af0e9d 0x113a1dac06b10ee)) (q (w 0x4ac54980630e22 0x4ae29f85cd025e 0x11d20bac17509d9 0x1a9c30d43b9856e) (w 0x9ec1dc867d0322 0xfac4f887df0ec2 0x4f43ae43df8a0a 0x621fec19f07e7))) (q (q (w 0xff409e875d07be 0x99437f413d8eba 0x6ac12143df8076 0x7e608a81f887fb) (w 0x42608481130e51 0x21ec2a489930af5 0x1d1c205867a8227 0x10160dc88388803)) (q (w 0x42227c4850951 0x119a235c3f507c6 0x15a2233c11504ca 0xb6c17082ab043e) (w 0x249a245c311148e 0x191a1a1c3bd0686 0x12e410c44cf8972 0x6ac161891a89ab)))))) (q (q (q (q (q (w 0x1066116851f0832 0x1da222dc26508b5 0x20c0bd44d98976 0x13a62ea867882f7) (w 0x2cc29988df0cf1 0x17a059c675017e 0x1ab4059867b08be 0x6414d85010356)) (q (w 0x17d42ac8541015a 0x49c232867d098a 0x31c29940b38d0e 0x1a34057867911be) (w 0x15042e980b30c9a 0x131434085f50bd6 0x642328675049a 0x1a1c00c84e90d0e))) (q (q (w 0x405a40b38d12 0x121c35a40bf912a 0x139c3e78a77077a 0x13dc0d187bf09fe) (w 0x31e3588001017e 0x139c3e78a770685 0x1ac40d187bf09fe 0x4d409e83a08687)) (q (w 0x1d8424084e3078e 0x104407f84c4877b 0x1d841de85050742 0x13dc1a140ff8e2e) (w 0x93406382ef01fe 0x68c27f862a818f 0x2fc1dc876081ff 0x9ec14c845301fe)))) (q (q (q (w 0xcca05fc6b1018e 0x1d0c063c5d5016e 0x9ec126839f05de 0xee414d86690e5e) (w 0xcce13d80bf0032 0x69422983ad096d 0x23c442d80ff03ba 0x250c26381a309fe)) (q (w 0x3fe05f82990666 0x5f405683930a01 0x71a0d2c7430baa 0x15640d5812d123e) (w 0x2b42fa85010a82 0x1cdc03585d5098a 0x77600c8127045a 0x692199c90f0e1d))) (q (q (w 0x15042e683330286 0x49c26285f50be6 0xe7c17781dd0032 0x2fe05f8635049a) (w 0x2fa0d2c59f0ac5 0x1fc205fc0b301fe 0x42e740ff8a0a 0x12ec38441dd8dfe)) (q (w 0xeb645e84e08687 0xcbe20d8421065d 0xcbc37183030c49 0x75400c82f105f6) (w 0xcfc2d4872905d2 0x76435b432f8e52 0x766174832f0b8a 0xa6c00b828f0a49))))) (q (q (q (q (w 0x17341248a3504f6 0xc1c05685870b36 0x1b8c2ea85f50be6 0x1e0c03585bf098a) (w 0x1ac40ea85e10032 0x16a425c84bd0d76 0x7642f487290b56 0xbc448382e9034e)) (q (w 0x6a400bc2e30afa 0x29841c641a78b5e 0x6a60d382ed002e 0xc9c2d780010c21) (w 0x7560d38329065a 0x2b400c85d511e9 0xc9c19683290bde 0x69c0d485e70e52))) (q (q (w 0x5e0ea85c5002e 0x277a0d3c7e10639 0xdbc2fc41a9886a 0x766004844c83ab) (w 0x176a171c2870b71 0x101c0a842e988e2 0x86061802082a3 0x8aa061c19301a5)) (q (w 0x88c1df40d38012 0x5e00b85aa8457 0x24ba176c3cb0e59 0x1f5400b4307886e) (w 0x8b413285c2802f 0x1754532812c863b 0x166035813100b2 0x262098c4c30e9d)))) (q (q (q (w 0x13fc3f940998842 0x1d14212867a864f 0xcb604181c28653 0x72c0dd80270691) (w 0x203440e86b910f2 0x165c24b806b0612 0x72e53f8792804f 0x272197c3ff0856)) (q (w 0x6ca022c0a1008a 0x118c1a281f30062 0x1cca018c37b0906 0x41400b409d8002) (w 0xbec1ce41058216 0x174c468410b87ee 0x7ce17f83a88367 0x5240a58a79002d))) (q (q (w 0x28ba0a4c17f0306 0xe7c1c2433f8f32 0x24ec12843458ed2 0x124c2754251843e) (w 0xd4c1ae42b5856a 0xd4e1b083b68693 0x250c4a4865306d5 0x954380435d8742)) (q (w 0x10b41f882e5091e 0x13dc1d086ab06ba 0x68c05f42558ec6 0x13dc12a80f30e02) (w 0xe8435584f90cfe 0xcf410040bf8ed6 0x121c34f84db08a6 0x9cc1e140f3898e))))))) (q (q (q (q (q (q (w 0x252421686990df2 0x2fc31f846701e6 0x250c35584f909ee 0x2fe25e876b0742) (w 0x68e4dc83f71201 0x1c52100c34906a5 0x5a12ac5eb0ba6 0x2e0058011002a)) (q (w 0x1a72008c3ef07c2 0x126417240158842 0x108c41b89c684e7 0x3742588030867b) (w 0xc64dc88dd072a 0xcb21a9c8850015 0x1e941a94087810e 0x32c2ef432d911a))) (q (q (w 0xd143aa40cb820e 0xd4e5238322820f 0x2a1aec0971405 0x3cc005436193d6) (w 0x85c48b801086f7 0x574218800a842f 0x22400543858a06 0x108c2818216871b)) (q (w 0x10b41f38272842f 0x250c193829d0016 0x3c00b427389fe 0x2a004c0130012) (w 0x250c27f80f307e2 0x140c48b837a801f 0x22e43e084748027 0x1760dd805c864f)))) (q (q (q (w 0x9221bdc2110385 0x60206fc0df1166 0x12340fd4181852e 0xaea0fdc29b035e) (w 0x153423c4297908a 0xaee34282e70252 0xcaa026c04d06f5 0x13fc3b542e7822a)) (q (w 0x127422940bf817e 0x27da007c635001e 0x139c478865b054a 0x1bf444c800904e6) (w 0x13142fa85870976 0x13fc25e80f284e7 0x12e425d80090ea2 0x9cc219842d0016))) (q (q (w 0x23b4247825481e7 0x95600c84c51132 0x9544aa82af0c39 0x6425d84e5098a) (w 0x3ce25d874901e6 0x2814193897906e5 0xa944ca878d13a6 0x139c37c867b0802)) (q (w 0x1d2c00484ff11de 0x12ec3a287490e8e 0x174c3cb85f50b0e 0x13142f985cd0bd6) (w 0x1bf444c801901e6 0x4cc4cd42558976 0x122433d8619132a 0x13cc3bd82cd13a6))))) (q (q (q (q (w 0x13fc00482a5058a 0x127435980c084e7 0x13fc139885b097a 0x161c25d80090ea2) (w 0x13142f985cd0bea 0x95425c83ff0032 0x12ec3a287470dfa 0x54c005425581e6)) (q (w 0x2a0411782790d3e 0x13dc1b184531406 0x131c27f89b3097a 0x954438867b0012) (w 0x3cc3a284c50bd6 0x1c41b042558976 0x95444c427381a6 0xffc4c7873284ab))) (q (q (w 0x1d1426285eb04aa 0x3ce25d874901e6 0x2264009841d09cd 0x1bf40798009097a) (w 0x2a043f440138976 0x1d1442c867b0b46 0x6e425e84f7042e 0x157c28180190012)) (q (w 0x1d2425d87510bea 0x4c26280f30976 0x47c4f240138972 0xc6441d892e81e7) (w 0x57c00342178606 0x57e1f1800a800f 0x95632989430ce2 0x11ba13cc0130d06)))) (q (q (q (w 0x16dc3058005042e 0x4c1c0838b025a 0x17cc2cd85f50a82 0x91613c8244800b) (w 0x1204bc0971205 0x161c2ea8855115a 0x1ac26285f50a82 0x8643be870b0032)) (q (w 0x1bdc25e801304aa 0x9543a040058012 0x160048013000a 0x154402e895f0d59) (w 0xbe42c585910a12 0x85c05286e3004a 0xdb42a08559025a 0x1dd42ea886f0bea))) (q (q (w 0x864395806b098a 0x4c1c0838b04aa 0x1d0202ec0090032 0x12f4002805d09ce) (w 0x60a002c4b90012 0x1761c083b7009e 0x34e0c480d302a9 0x47c1db835d00b9)) (q (w 0x15240c480d3002e 0x17600480cd0702 0x236416f82b30789 0x17dc19185a11246) (w 0x17d42c382ed1216 0x13142f985cd108a 0x16002824481a7 0xbc4371852909a9)))))) (q (q (q (q (q (w 0x20dc2a983030bde 0x1425e83810c4a 0x47e00480130032 0x1dba054c0090151) (w 0x4c00280a9023e 0x2a64dc8900800b 0x273a08fc19313d5 0x34a0aac38101ba)) (q (w 0x18a400c8643061e 0x12f410c843702aa 0x10cc216800b0ca6 0x2a2069c013000a) (w 0x175422280ad078e 0x34c26285f30b9a 0x10b421983ff0026 0x2fa069c019000a))) (q (q (w 0x108c06980190972 0x194c3a040bf800a 0xf1c27d865912b2 0x13142f985cd088a) (w 0x12f44dc800b07fe 0x10cc009842d017e 0x108c05f8737000a 0x29c0a24005800a)) (q (w 0x27a053c17902ee 0x27e0c489eb071a 0x2fe23989d905dd 0x187a069c3790015) (w 0xde40448169086a 0x51600481890242 0x100c1b6848b0645 0x221c06487e282ef)))) (q (q (q (w 0x5e60a5834a8193 0x161429d85cd02f9 0x7fc4a6417d8b02 0x125427786010c12) (w 0x29a10bc2b1081a 0x180430482030a96 0x29e0e684930192 0x10341b484910f89)) (q (w 0x17442eb83508193 0x19c432982d0839b 0x291c41942038012 0xda410b85c1088e) (w 0xac411083dd081a 0x27ec1b888e6842f 0x298a122c73f0c42 0x103422385c70f62))) (q (q (w 0x4ac2c2427986d2 0xbec46942c58282 0x78c119825c85f3 0x5a119c0090586) (w 0x2c4299803d0b12 0x18446f812f015a 0x1ac393839f0a76 0xc6621a833080c3)) (q (w 0xda42d2892311a9 0x172a193c22107ba 0xda42d6844700c2 0x1de410b82210e12) (w 0x1e1c332838b0e4e 0x6426087850406 0x80a10bc687078e 0xcae2608785078e))))) (q (q (q (q (w 0xc9c0e783370b65 0x161c2a081da864f 0x182407880eb0663 0xc9c1dd871902ea) (w 0x24b415b827d0192 0xc6413740eb80d6 0x3ac34388d300fe 0xffc1018787048a)) (q (w 0xe2c3938779078e 0x1cfc33284c10f0a 0x3aa137c7730032 0x12c03940eb8822) (w 0xde424f809f06ca 0x2a42c482270122 0x12e00487d3141a 0x20c00387b114bd))) (q (q (w 0x4bc08c80170a6e 0x49c05680e1019e 0x10f41b68216800f 0x91402580ad000e) (w 0x19943c28127078e 0x1e1c075868700d6 0x1dcc39f826f0656 0x13043bc87270716)) (q (w 0x12c31040078032 0x150409780ad0456 0x88419b83210b3a 0x1c2018441081a) (w 0xcac3c380eb0d0e 0xf1c39f806b04de 0x1e1439387790032 0x19941c581270982)))) (q (q (q (w 0x73429240078ee6 0x150410185850f0e 0x1cfc035812f0a7e 0x2e43b987270ef2) (w 0x1c1eb83cd050a 0x13043c28019078e 0x148438440078262 0x19b43438319131a)) (q (w 0xa141c082030f0e 0x1dcc3c287ef0cca 0xf1c3a78381072a 0x1c32384c10032) (w 0x1c1c58130800f 0x19442b82a0800f 0x10bc04b87ba8097 0x1960048189070e))) (q (q (w 0x2464d084210275 0x133428281650659 0x1c3b4874f0a52 0x215c1d740978e06) (w 0x130c04b409f85be 0x1e1c16c8686812f 0xa141ff8423084a 0x5400540a98cca)) (q (w 0x5628281d70b7a 0x1da404b80a90e06 0x1d3a003c3c7000e 0x26420d84210062) (w 0x1c6a018c4c3002a 0x25e39f862113f6 0x18e17b80630dc1 0x2661fb83e50015)))))))) (q (q (q (q (q (q (q (w 0x80a054c91d0c21 0x1eb2067c9431116 0x79c16d84451526 0x15042b685850ba2) (w 0x38614285390a7e 0x1e1422283ff04a9 0x1c2a084c10ba2 0xdb41a940eb8012)) (q (w 0x2094224844303fe 0x1744400871905b6 0x15043cc87b10b0a 0x4ee15885370a7e) (w 0x25442e6836d0891 0xb6c41a87110b0a 0x28320b2c2b113a2 0x1884201836d1452))) (q (q (w 0x67422284490886 0x75e00487270ef2 0x1c0c0ffc3f90405 0x3843c342038f0e) (w 0x1cfc035812f01d6 0x643938779000e 0x199432380b90ed2 0xda40bb878681c3)) (q (w 0x17443c2844903fe 0x14fc2a084c10b0a 0x1cfc0358095025e 0x191c3938779000e) (w 0x3ae07080190ed2 0x75a10bc9211429 0xa0c13e85850b9a 0x4ec0b2885503b6)))) (q (q (q (w 0x4ee39f87270ef2 0x1114224844302ed 0x16b403085810b96 0xfe43c3813b0e12) (w 0x1c9c3bc800703fe 0x2a030c1710e7e 0x184381413b8346 0x1744078833080c3)) (q (w 0x1a1c1018a15042e 0x1c39f806b00c2 0x2f405887270ef2 0x191c07080eb015a) (w 0x2a003c0190ed2 0x4c2030c14506b2 0x1341314007800e 0x1360278903096a))) (q (q (w 0xd7a058c00903c5 0x243bd40bd8012 0x3ae004845281c3 0x22c20b2c00906c5) (w 0x242a441778012 0x75e004890c8347 0x15ba0edc0090aa5 0x2416141e38012)) (q (w 0x80e004857a83ff 0xa72110c0090f1d 0x24506422b8012 0x7be00481ee848b) (w 0xe3a060c0090181 0x2433842558012 0x9f600482e484df 0x4ca141c0091105))))) (q (q (q (q (w 0x2406141338012 0xa76004846c8187 0x442023c009008d 0x2401441118012) (w 0xa5600482948053 0x2a02089c0090225 0x2401a42c38012 0xb660048418806b)) (q (w 0x3a0a4c0090291 0x24400a40098012 0x1c098800f87d6 0x1340c140078e06) (w 0xc61f58030802b 0x33c00c85210f0d 0x199414284c10f0a 0xc400342e58262))) (q (q (w 0xb943b940318e06 0x19b417c868685cb 0x33c2358787072a 0x273438183810cca) (w 0xecc51081150702 0x1da41728709000e 0xc609880310262 0x1c3a787ef0e05)) (q (w 0x30a003c4c30062 0x52018c2bd0712 0x23940e440158242 0xfa400540c3836e) (w 0x882048c4210122 0x19621780650452 0x21e12c80870305 0xd2c042814b0161)))) (q (q (q (w 0x5a44bd81170e52 0x1152067c3790112 0x23da08bc32506ee 0x13f4097893f0e3e) (w 0x1d3407780b90812 0x13fc3298a7a8307 0x1c9c3de81830f0e 0x1d3407d87090ef2)) (q (w 0x1c3ae86470e7e 0x294414a41838e06 0xc8c0f68094836f 0x16ea0f6c36d039e) (w 0x3bc0f6873d0662 0x10241858793102a 0x1ac0a883090fc2 0x8ae11587be83db))) (q (q (w 0x19941fc81ed0f0e 0xb1c34387090306 0x1e143de87731426 0x1cfc3ae87790e4e) (w 0x643b48647000e 0x7b617f83988307 0x820c1c4c10305 0xaac2a18515028e)) (q (w 0x79c3c387230826 0x1c242b685850382 0x3e407785390a7e 0x1d34291893501f6) (w 0x1de439382850172 0x5c43ae87730e7e 0xffc4d8862113f6 0x60c00387bd07d6)))))) (q (q (q (q (q (w 0xb044de40218c8e 0xfac01086650fb6 0x60c28280070f7a 0x27c43c3402187fe) (w 0xfac0108687082e 0x1d743c281830f7a 0x149c29b4021800e 0x26ac3ed861081f7)) (q (w 0x2e407d812e828f 0x191c003875d0cca 0x45c44281468173 0x72c28283eb0316) (w 0x8400c806b0172 0x1e143de87730612 0x191c003873f0eba 0x26fa010c4c10306))) (q (q (w 0x215c41f40b98592 0xc2440a40fb8542 0x1cfc0808018822f 0x1c3c3875d0203) (w 0x60e2048312828f 0x45e0348371022d 0x1c3ae802b0e7d 0x81c191402b8f0e)) (q (w 0x171c2458a93051e 0x1f3415041c18afe 0x177410441cb9306 0x2a4c14782070aca) (w 0x79e0e087b10812 0x102410483051041 0x1e5c3d8848b0bca 0xac0f385d10b0e)))) (q (q (q (w 0x6439387790382 0x1c3ae87870e7e 0x1c60388a848057 0x2a20e0c6950131) (w 0xfc0b5822913d6 0x6a054c02101ae 0xfe4122401b8592 0x10fc0e080a882d7)) (q (w 0x20c0a587d68153 0x1f439481ff0162 0x6c0b580a900f2 0x1d3c06b85ad00e2) (w 0x1884306810d0fc2 0x8449681cb0d0e 0x51c38487870812 0x10fc003875d0e7e))) (q (q (w 0x6e01586650032 0x2a61b8822311a9 0x1c409982c9100d 0x21940b6814b02d6) (w 0x35c1fc810d030e 0x203c38c40d78f7a 0x1ec4ca81cf0e7a 0xadc50780c90b8e)) (q (w 0x45c31080d70d0e 0xa1c3c287e10ee6 0xac332801b04f6 0x1de4393873f0032) (w 0x1e1c204843f0042 0x51c38480070eba 0x272421485d08037 0x9bc1e3888b033a))))) (q (q (q (q (w 0xd3c40b402b89fe 0x20d415289c880f7 0x294413783c71116 0x35e38184ff0ca6) (w 0xde4044822900f5 0x1884445818d0586 0x13fc329802b04de 0x841ff87030e9e)) (q (w 0x1f8414281570036 0x35c003875d0e7e 0x1d7400d87e10e9e 0x1f2a015c285000e) (w 0x126c445407b87b2 0x13fc263826f09ea 0x126c40b817681af 0x13fc4f8888b03de))) (q (q (w 0x4441e38834828f 0x1e140c280d7054a 0x1c243f0874f0982 0xac343840b0046) (w 0x1c3ae801b050a 0x6dc13b86868047 0xfe432987bf04f6 0x1994381875d0f7a)) (q (w 0x1c24003801b0046 0x1c0c1fc822a8057 0xac01186650036 0x107c535401b8262) (w 0x63c28187fb110a 0xae18484048047 0x65c34385ff0c41 0x84003875d031e)))) (q (q (q (w 0x35e00c801b0ed2 0x35c088c19f0e05 0x35e00d87690cca 0x1c2406b8267008d) (w 0x1fac010801b0ed2 0xb72023c0070eba 0x188414282b70446 0x1d740c781970d0e)) (q (w 0x1da400c8021000e 0x4443a740d78036 0x6c3b481118fc2 0x1e1c06b80070eba) (w 0x4443ae40d78cca 0x4c60a387bc8223 0x140c4428a6908ad 0x4c4381416b832e))) (q (q (w 0x11e003804701ae 0x11c00381950221 0x1e010801b0ed2 0x204a00dc53105b5) (w 0x1602010c3d506da 0x1e8c4f74027804e 0x12f4003404781ea 0x35e1b78774800f)) (q (w 0x11cc17789d90f01 0x4a4001816e81eb 0x290c12a86168007 0xdc41cb41119482) (w 0x1e24002875e8253 0x173403381288263 0xc340b740678be6 0x158c2c78515127e))))))) (q (q (q (q (q (q (w 0x13142f9859b0ace 0x5be0ee870a8253 0x16820bbc4250029 0x2a4c147894f041a) (w 0xc6c19c84d2830b 0x57a0cfc36d07aa 0x7fc489415f87ea 0x69618881a4836f)) (q (w 0x1cca0e0c1a705dd 0x1d620e7c7350fc2 0x4c05a41a7834e 0x1ccc08886fa816b) (w 0x27604e87348223 0x77639a80050e85 0x79e33480050cb9 0x1c12104c0130ea5))) (q (q (w 0x4c1a6420d87aa 0x41c09e875e8457 0x132c0df82d4848b 0x1c74270825f04ba) (w 0x262452288a884ab 0x7fc0bc80b084b3 0x5a6044837902d2 0x5e612d826b0015)) (q (w 0x1e40ff817b002d 0x16b40a6803f00fa 0x8844f681f0807f 0xfc04c843b1372) (w 0x195426e8660807f 0x19e4208881880f3 0x6e445383030516 0x57c37d87390562)))) (q (q (q (w 0x1f6003802d0a5a 0x5360c288fb0a49 0x173418880bf051e 0x17cc1b685870f62) (w 0x131403685f50bd6 0x49c187807900fa 0xd1c1e387ef073e 0x1c016852d02be)) (q (w 0x1b445a89cc80db 0xb4296815f0702 0x7cc00c8007000a 0x13743b1406d800e) (w 0x144c03687010eda 0x1c0168019000a 0x1e608a845a80db 0x1c06e800500da))) (q (q (w 0x1b408489cc80db 0xe0429681f302be 0x35a036c007005a 0xec132816f09ba) (w 0x1b401680010032 0x10e433e407d800e 0x27c40ef80eb02be 0x146c27f813f0c6a)) (q (w 0x9940b7807d0ec2 0x1b401680010076 0xa6c4e5403b800e 0xa6c006407d800e) (w 0xb62006c00700fa 0x263c09c855500ae 0x60c15b8687031a 0x18842b5863704ca))))) (q (q (q (q (w 0x1c2048773022e 0x1c2418e827b00af 0x6406e873f0202 0x10e43434101800e) (w 0x3ac1e3815f136a 0x13fc31a89f10e12 0x40406e87870942 0x1dca080c75d000e)) (q (w 0x1a1c07e82af0e62 0x1cfc0068709011e 0x1e9c06d829d006a 0xfac12c89891152) (w 0x37400c8101020e 0x1b401d80070eba 0x1dd2006c007005a 0x156412581ab1082))) (q (q (w 0x2b423a85f504f6 0x642ea8269098a 0x34324824d0562 0xb600387410262) (w 0x4840a280650275 0x14cc2a781ac806b 0x199c34681e1030a 0x188c09680a5006a)) (q (w 0x15042ac85cd0166 0x50c03380ad0b0e 0x1ac2ea85f50be6 0x1c2c3ba8019098a) (w 0x19243be872b005a 0x1d7c1c08131001a 0x162016c0070e82 0x6403586e3146a)))) (q (q (q (w 0x17cc2a0859b0b9a 0x35c18484c50bea 0x1924395838b0e82 0x1c016839f001a) (w 0x94c4288426805b 0x157c2a08825046a 0x131423a85f50b0e 0x2bc094403b8562)) (q (w 0x239413f868d0baa 0x68402d87750032 0x15043d882b71022 0x17d42f580e70b0e) (w 0x199c3a084c50076 0xe2c3af8131037a 0x343be872b0c92 0xb6003802d0ed6))) (q (q (w 0xc2409680250005 0x150403584970baa 0x13142f9859b0bea 0x35c00c87410007) (w 0x19241c5802d073e 0x18e2012c72b001a 0x164c32c402d801a 0x1cec126804904d2)) (q (w 0xb40028743000e 0x66a016c025001a 0x334105852f0136 0x18b400b80730386) (w 0x240c00a804d00a2 0x4841c082ff0632 0x1c11681b703fe 0x57c448831e8093)))))) (q (q (q (q (q (w 0x6dc0da80491202 0x174c11683810bda 0x16600384c50bd6 0x5c1c0831913b9) (w 0x16e00380d101ca 0x39400b81a902bd 0x78a032c00701a2 0xeb427081af047e)) (q (w 0x8f4075805b00ca 0x16406880e5002e 0x12040a180b30242 0x40ee870f0382) (w 0x1bec11687390e6e 0x18e41c58111098a 0x1c012802d001a 0x192c26e8640805b))) (q (q (w 0x784102405b800a 0x1640718627030a 0xc3c0a183110c52 0x10fc002864b0c86) (w 0x17cc2e685f50b0e 0x16c3198641098a 0x640168025000e 0x3c31f405b801a)) (q (w 0x16e012800d00b6 0x164c15d81b90cc1 0x9a42ea88df03ee 0x15041998001017e) (w 0x17ac3d885f50ab2 0x19e003824d098a 0xccc2ea82bb11bd 0x13142fa85590a82)))) (q (q (q (w 0x1ddc0dc806d800e 0x164059406780ce 0x2b4012843f001a 0x64016805b0baa) (w 0x1c8c23a4059800e 0xccc0c281e111f6 0x161c18885f30b9a 0x1952047c4c50bea)) (q (w 0x35e00382690b26 0x17b4330804900bd 0x35c11680b300b2 0x50c2ea80ad011e) (w 0x70421f84c50666 0x14016805b00ce 0x1c00680250032 0xa6c06381e68167))) (q (q (w 0x1754056824904f6 0x1c343bb822d00b2 0x19c0e080b30726 0x94000800d0716) (w 0xb402d8333000a 0x197a02cc0070032 0xccc01d82690b26 0x92201dc007049a)) (q (w 0x17e14d805f08be 0x1bbc0944067800e 0x19c32f868d03c2 0x175409680ad014a) (w 0x161c199806b0716 0x1db426285f50a82 0x8b40078763000a 0xad401d8701000e))))) (q (q (q (q (w 0x34007876d0ec6 0x17ac3d8805901ea 0x64016805b098a 0x160128001000a) (w 0x3e1fc87a700f9 0x23c2ea865d015a 0x431e80190002 0xe2c04e8481034e)) (q (w 0xb60068005004a 0x237c0f782c305a5 0x13fc31a84f702be 0x1504016876113e2) (w 0xe2c04e84c50bea 0x4002863d0032 0xb6003800d004a 0x14016813d0ea9))) (q (q (w 0x1e14000c0250002 0x40068646800b 0xb607288fc804b 0x34439482fb03d1) (w 0x1da42948a431482 0xed409b87f48077 0x258c10e824b0356 0xac40dc884f01ee)) (q (w 0xff202cc00700d6 0x2b403283b50e3a 0xaea02cc00700b2 0x9ec1628141100a) (w 0x164c343866500b2 0xac4134884d109e 0x1de4006824d0372 0x1204012806b0e4e)))) (q (q (q (w 0x143b980090f0e 0x1c00c80010e7e 0x14071805e80b3 0x402c8709045a) (w 0xd9c014405b800e 0xbec41486110266 0x138448084c90996 0x1c00487870902)) (q (w 0x124c07881368053 0x112c41a8217012a 0x2a43108029078e 0x1a1c0cc8411056e) (w 0x1ac3938779001a 0x1cfc012843f0032 0x19943b980090f0e 0x1c2411685ed00b6))) (q (q (w 0x1c002800100b2 0x66c113809a8053 0x13431680730386 0x20418f80f3002a) (w 0xe6c1fa815f11a6 0xa402481b703fe 0x9242f681b110fa 0x1421f8381001a)) (q (w 0x402c8709045a 0x53200ac00700b6 0x734061828f1526 0x1ec428585850ba2) (w 0x14dc29e853f0a82 0x20d406480c48053 0x13620882b701e2 0x57c26b8349063d))))))))) (q (q (q (q (q (q (q (q (w 0x1240db839b0416 0x9ec075804d0d0e 0x237c05685ed002a 0x1994014868d025e) (w 0x164384822d00b6 0x120400487870ee6 0x1de40028381001a 0x10fc00c806b0e4e)) (q (w 0x1c000873f004a 0x141c080010076 0x38c0074005800e 0x1c8c498400f800e) (w 0xc4409784ab026e 0x17442c3854103c2 0xc2c06c82bf11ee 0x1ac39387790812))) (q (q (w 0x961638772802b 0x543c381470e12 0x1cfc240800f0cca 0x143ae800d0c8e) (w 0x3e00c80010f0a 0x86c3b9802705c1 0x26e41bb849f0952 0x9ec25684c90482)) (q (w 0x14144b789b70182 0x1cfc393838b0902 0x143ae800d0c8e 0x3c3b483eb0032) (w 0x600380010f0a 0x1600382930785 0xe0429689cd0131 0xa34290400d800e)))) (q (q (q (w 0x3c0068664801f 0x40f981090ee6 0x3600084b9000e 0x1d7201dc4b90001) (w 0x400c800d0972 0x1360078664801b 0x11ea02cc007074d 0xeaa02dc0010972)) (q (w 0x11441ff89ab14fa 0x20c4026819507da 0xac43b983090372 0x8dc00583770e7e) (w 0x237401d8001000e 0x1c02d834501ba 0x42678019001a 0x44c08f80d28017))) (q (q (w 0x41402c801700de 0x61c06e81a304e6 0xec2006c007053e 0x5540f982d10212) (w 0x136003875d0702 0x242c1038a8f05bd 0x269c2bf85c7140a 0x1bdc08388710816)) (q (w 0xabc07e839f049a 0x274c0b5862080b7 0x16c3c382af0146 0x16e00087790e7e) (w 0xdc403482230055 0x17e18481b28057 0x16540f0819f0fc5 0xa9c02f857f0bf6))))) (q (q (q (q (w 0x56c203801b055a 0x34332828d00f6 0x1bdc184802b0c42 0x1dcc3c38779049a) (w 0x16c343873f0002 0x1a1c011839f020e 0xec3c3804d00b6 0x191a005c00b0032)) (q (w 0x91a005c00b0076 0xb2006c23101a2 0x2114527401b800e 0x174415a871905b6) (w 0x14fc2a087b10b0a 0x32011c2790a6e 0x9d4048400d800e 0x15c415d402b90be))) (q (q (w 0x6e4011884f025e 0xac4035824d0dee 0x1de40008773000e 0xec0de87690e7e) (w 0x8e003800b0032 0x3a42ce8a67076d 0x88c2ad8a49049e 0x10dc02e862106e2)) (q (w 0x1ac0dc879b0d0e 0x1da41c080190e7e 0x8c3c3800b037a 0xec3b980070076) (w 0x285a011c03b0cca 0x1bdc2bf85370956 0x6cc07b80ed049a 0xb607483070606)))) (q (q (q (w 0x894269884508fd 0x15040f585fd0ba2 0xb4096884f0a72 0x3c3cd87870d0e) (w 0x1cfc0358779051a 0x8c00081b907b2 0x1dcc00c803b0016 0x32016c03b0eba)) (q (w 0x142c42081ab04d2 0x57415282570aea 0x4940dc8127049a 0x20dc19e80e90232) (w 0x400787870f56 0x640058127049a 0x6c01183810e7e 0xec3ae802d0ed2))) (q (q (w 0x2c012803b0ee6 0x2e01d873f0032 0x3600383df0c79 0x3e00380dd00f1) (w 0x6c08d8123002d 0x8b41d140238056 0x1d402a4025800e 0x6fc046831502f2)) (q (w 0x5b40a580b10172 0x4740c583ed01c6 0x15c39f402b800e 0xc7413d87870032) (w 0x374250800f0eba 0x1c01d800b0e12 0xb451d8106805b 0x9ec13288cf0d0e)))))) (q (q (q (q (q (w 0x3c3ae8787063a 0x2c38480dd0942 0x3e003803b0c8e 0x8f4310846110b9) (w 0x24b434380350092 0xa4412480b104f6 0xe0400c81270e7e 0x40118769001e)) (q (w 0xec384822d0302 0xb600380e30016 0xa042a280a70789 0x24b41ea83cb041a) (w 0x13620882b7026a 0x27e41e382610ab9 0xd402486211202 0xb40d5804d0d0e))) (q (q (w 0x1de433280e30302 0x64093822d0e4e 0x439f877304f2 0x2c38480230ed2) (w 0xb6003803b001e 0x8a422782010945 0x8b40e181b7090a 0x1174254404d800e)) (q (w 0x89c0db82490426 0xd9c02681d30c9e 0x3a401e830d1026 0x188405680af0a66) (w 0x4bc34688df0d0e 0xf64014892d10ba 0x141c0168157051a 0x1c9c3bc84d109ca)))) (q (q (q (w 0x1cfc00c806b045a 0x1da400783810ee6 0x2c384875d0046 0xb600380010076) (w 0x14ec295801f0a31 0x83405280f102e6 0x12c2c08583081e 0xa840e5885d01f6)) (q (w 0x22c0ec401f86e2 0x162404c816706f2 0x58a025c00701c6 0x98c055821102c2) (w 0x12c43e872900e6 0x7c3108133010a 0x924058827b093a 0x1c9c3bc80010522))) (q (q (w 0x1da400c81270e7e 0x604070800f0046 0xec38480e3045a 0x18c200fc0070016) (w 0xbb42fb890b151e 0x166c2e68583146a 0x6d40e3855d0a16 0x6ac0d8887d04c6)) (q (w 0x1ac3938779003e 0x1da4007873f0032 0x60407080010046 0xec38480e3045a) (w 0x204a00fc0070016 0xc0c028846106e2 0xd418380490c42 0x38400f86870242))))) (q (q (q (q (w 0x49c11680e30302 0xe0439f801900d6 0x1c240118769001e 0x1c000803b0016) (w 0x25445f86a2803f 0x144136892f07fe 0xf411680e10546 0x184201ac0070246)) (q (w 0xde41be881311e6 0x8a40fa804506ce 0x1c9c3bc8123006a 0x2174310866500d6) (w 0xf62e88296806b 0x21842a081eb043a 0x98c13680e911be 0x8b426880e10546))) (q (q (w 0xc941a74045800e 0xedc511804f0c5a 0x98c152883507fe 0x21f2025c007045a) (w 0x114114804b0036 0x134432780350386 0x18841c087270ef2 0x199414683d910ba)) (q (w 0x1da400c873f0002 0x8c00f81710332 0x49c005803b0e12 0xaa401e401b801e) (w 0x24d42a081eb0566 0xd61ec828d025e 0x2b4116801b0491 0x1da400f8665006a)))) (q (q (q (w 0x1ac00587090046 0x1c9c39f800f0032 0x1c000803b0ef2 0xbb42fb82e88037) (w 0x166c2e684d3146a 0x71c2ab855d0bfa 0x38443e8263036a 0x6ac0d781b10d7e)) (q (w 0x1ac11687270036 0xa34007873f0032 0x400f866507b2 0x2c38480230ed2) (w 0x240200dc0070076 0x70c46d81d30092 0xc1c028831703b6 0x134409082cd0f5e))) (q (q (w 0x3c093822d0002 0x2c01d87090046 0x6c3434023800e 0xb43c3801f0046) (w 0x33a00dc03b0eba 0xfc0ff8169044e 0x624071818100b2 0x25c247866501d2)) (q (w 0x102430280150f26 0x10fc1cf822d09ca 0x1dcc18487950d0e 0x1ac00d800b0e12) (w 0xec007873f0032 0x7b43944015800e 0x80c3088025059e 0x60408583c90b5a))))))) (q (q (q (q (q (q (w 0x1c24166822d01c6 0x7e003800b0076 0x7ac2fe82e909a5 0xa341ec80530a72) (w 0x543c3801f0cca 0xc8c2bc87950d0e 0x1c9c184802102b6 0x1dcc00081510ef2)) (q (w 0x6c007801900d6 0x1ca200ac03b0e7e 0xfb4116802b01be 0x7e003818b0b5a) (w 0x26fc0a483830cc5 0x38c46e818b07da 0x7c05e8725000e 0x60446e81ff1356))) (q (q (w 0x49c3b9822d01c6 0xe7c39f801900d6 0x2c384800f0036 0x1c01d80150ed2) (w 0x860a98610803f 0x8e11180270fb1 0x6440bf880b0041 0xcd426940219356)) (q (w 0x104c1ba85fd07b6 0x1e4c4248539082a 0x840584025825a 0x2714039402183fe) (w 0x22405087a10706 0x9241a781f50106 0x1e7c01081af0452 0xec384822d11ba)))) (q (q (q (w 0xdfc00781270016 0x125a010c0070322 0x1cf44bc809305ea 0x1e5c2e985990a2a) (w 0x14dc29e82ab1246 0x4bc49a84df06aa 0x3bc07c8021015a 0x8c310802501d2)) (q (w 0x1a1c00f8665051a 0x1de4000838b14aa 0x3c00c806b0e4e 0x1dcc39f801b0612) (w 0x601d80150ed2 0xe1200fc309008d 0x220416688bd05f6 0x6bc242801f0d0e))) (q (q (w 0x1e1c197850304fa 0x3c00c806b0002 0x1dcc39f801b0612 0x543b4800b0e12) (w 0x191a000c0070076 0x12fc10c400b83ca 0x444c400f8e9e 0x1d4c26e8748802b)) (q (w 0x86400a86c08037 0x6a00ac0070002 0x61450b401f8002 0xbf425d801e8043) (w 0x64c01c401f8002 0x1664451802f0c42 0x15d417880330602 0x118c25383fb1272))))) (q (q (q (q (w 0x12cc29a871d1002 0x120406a829b0492 0x8e00380010e7e 0x1c409984a50081) (w 0x8c4117853508c6 0x1c24080010966 0x1724179851c804b 0xf4c50b80210b42)) (q (w 0x15cc013c2b11046 0x94124402b815a 0x634015884b000e 0x4d434382cb0c42) (w 0x8c33283d30192 0x43a782b10ef2 0xc2011c73f0372 0x6c4084823f0326))) (q (q (w 0xb2c31086f70046 0xac439f87730372 0x9600387090f0e 0x564179836d0675) (w 0x9fc2d0847d0b92 0x7840108311004e 0x208c1e98141142e 0x61412840218562)) (q (w 0x1e6440e85cd038a 0x842bf85810b0a 0x6ac01286650192 0x1cfc3b981b90046) (w 0x1de438487870562 0x54268801f0e9e 0x5600c86f70002 0x1a411183c10339)))) (q (q (q (w 0x4c004800e803f 0x560038001002a 0x400984bb0035 0x3c00dc00105fa) (w 0x3e00380010032 0x7c31081930085 0x5c1e387730372 0x195c2da81b10e3a)) (q (w 0x1cfc06a858d0536 0x11a2012c0070902 0x4242c0818d103a 0x8401586870c42) (w 0x4d400f81ab0362 0x1de40dc80230192 0x1e1c15884d10e7e 0x43a783d30012))) (q (q (w 0x1dcc00380250cca 0x5400d8709001e 0x41f980190dee 0x21ca005c0010016) (w 0x12e417581cf1012 0x417e839f0002 0x3c05a8898801f 0x2c000839f0032)) (q (w 0x2e00580010fd6 0x3e05685d50e65 0x1d240dc806d0e65 0x5600580010032) (w 0xae40dc89050a19 0x2fc412892304a2 0x12ec00a401b8bc6 0x53a00ac00105fa)))))) (q (q (q (q (q (w 0x1ec434d401f918a 0x14dc10f893507fe 0xebc04f806b13ce 0x5c0eb81fd0e7e) (w 0x90c28880ad035e 0x138438e82b1095e 0xa6c2da878709c6 0x1e143ae80090902)) (q (w 0x1d3c1e383d10fc2 0x1c0ab87790002 0x400a86c08043 0x1ec42c2801a8047) (w 0x253c29b853f0f32 0x111422183cf003e 0x1f4410a89508037 0x165c42888550a1e))) (q (q (w 0x742af85410f62 0x6c2e885c70b96 0x243c382b10e7e 0x8c3f087850eba) (w 0x43a782690042 0x1bdc38480190ef2 0x1c00a800b024e 0x158c38889468037)) (q (w 0xa2413f882511ca 0xb142c285770c0e 0x1de439f80630256 0x1d7200ec0010e9e) (w 0x1d3c3f087850012 0x12fc00fc0070002 0x43a7801d0f0e 0x1bdc00d8665147a)))) (q (q (q (w 0x43a7800b024e 0x62005c0150e12 0x1d24000820909ba 0x92200ac0010e9e) (w 0x1c116401b800e 0x8600381ae803b 0xa6a011c0070361 0x1c14c4025800e)) (q (w 0xae003835a804f 0x83a016c00701d5 0x1c066402f800e 0xce00381648063) (w 0x11da01ac00703a1 0x1c2b54039800e 0xf600381e28077 0x11e201fc0070a2d))) (q (q (w 0x1c2f64041800e 0x11600382188087 0x7e2023c00704c9 0x1c0654049800e) (w 0x2600380088097 0xb9a026c00703f5 0xdfc22c4007800e 0x722027c505032e)) (q (w 0x188411180690fba 0x136425d873f009e 0x1f8412281b90562 0x64022800b002a) (w 0x13c25d8646809f 0x2436f404f802a 0x11400587e1048a 0x5425f804f002a))))) (q (q (q (q (w 0xdaa00ac0151156 0x2c3b480010016 0xebc19f85368017 0x1d3c3c28039147a) (w 0xac4093800109ba 0x12ec0008748808b 0x1160228773008a 0xe405d85d503b9)) (q (w 0x400981310412 0x7c3c34013824e 0x4e1cf80450026 0x5400580190972) (w 0x6400980010d82 0x1cca009c0150016 0x409e810f0976 0x4c00580011132))) (q (q (w 0x563de82ea8017 0x4360401f8002 0x2e009800b003e 0x400583430df9) (w 0x14640dd80408017 0x12fc00a40138aa2 0x7e25d875c802b 0x1d3a020c00107e5)) (q (w 0x8ac00a40458412 0x9541e38134802b 0xac01082330cf6 0x12c0248017005a) (w 0xe7c01d80470ffe 0x43a387530016 0x74007801a809f 0x431d800b0032)))) (q (q (q (w 0x71c0358732801f 0x6ac01081b7036a 0x2c0008019003a 0x196c047873280a3) (w 0x19ec028800f004a 0x13142fa81430ab2 0xbbc3a3804f0c76 0x1d4c389824d073e)) (q (w 0x2c00080190012 0xa0c3908032801f 0x11c3ff804b0092 0x2c1cf801d0076) (w 0x8e201dc505000a 0x4a42c881c70722 0xc440f080130356 0x15643d8859b0036))) (q (q (w 0x2b405b80af0b0e 0x17542fa85eb0be6 0x74399806b098a 0x1c4c126839f05de) (w 0x1d2400c80090ea6 0x18ec01c865b0016 0x4e000800f0076 0x18640178191010d)) (q (w 0xca41508121036e 0xa9415b85870cf6 0xb426284750bea 0x3c009827b004e) (w 0x2c1cf8019003a 0x1d4400487530f6e 0x3e000874f0002 0x3c268800106ad)))))))) (q (q (q (q (q (w 0x1a1a009c4bb001f 0xac01081ff026a 0x124332802d07a6 0x3c023803f000e) (w 0x183a003c7690016 0x124429d85cd0b3e 0x20444b885810b0a 0xb615b88230822)) (q (w 0x5c11e88930161 0xeba00bc01d0062 0x1dc2a080f1146e 0x9c409a860902ea) (w 0x5f416d84110476 0xbe15b87270e7e 0xbc0d280290069 0x32418882db043e))) (q (q (w 0x1c9c15b817d005a 0x75a016c73f00d6 0xdf41fd807f12d2 0x12040308189009a) (w 0xeba017c00b0242 0x1c9c51e86650052 0xa6323873f00d6 0x86c111802f0c41)) (q (w 0x10c0db402f8032 0x24a404f81b5015a 0x2c39f806b003a 0x8c00b40318032) (w 0xebc05680430036 0x6d443c855d0a7e 0xbc01882a51226 0xb43438029004a)))) (q (q (q (w 0xbbc00c801d0e7e 0x2c3b9824d073e 0x1e1400386470ed2 0x1e1a003c013001e) (w 0x2600987850012 0x7fc0bb4007800e 0x12b41bb8200802f 0x14144b7889b0022)) (q (w 0xadc27540118902 0x18841bf84a9091e 0x1204282821b0446 0x28f41d785370f62) (w 0x3c01d86470072 0xdc45e40238032 0x3fc44d801b004b 0xb5c52c827b0356))) (q (q (w 0x7400082b70046 0x142c39f84810a0a 0xebc29f85850a7a 0xec3238039147a) (w 0x6e00c800b001e 0x18840138191002d 0x6410d82230022 0x92008c00b0242)) (q (w 0x9c021803301fe 0x6d40d581b703a6 0x1a1c008887914b2 0xebc29e850b0036) (w 0x28f400286470e7e 0xe428284810076 0x7400080130f0a 0x64003800f0016))))) (q (q (q (w 0x1e00784bf0012 0x11420b81030e65 0xbac3f081d50f7a 0x934003800d0002) (w 0xb8c46740098016 0x431d8045008e 0x934003800d003a 0x3400487e10016)) (q (w 0x26005824d000e 0x241a08007003d 0x2444a8001000e 0x2400a80448013) (w 0x102004c0070002 0xe943014007800e 0x363d884090d7a 0x26dc01980b90fd1))) (q (q (w 0x1628280050016 0xf401080270055 0x343a3818f000a 0x161c2e6831103c2) (w 0x13142fa85eb0be6 0x1d2c003803f0cb6 0x19ec08680470032 0x226400580010012)) (w 0x43a7863b008a 0x1600387e1061e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,213),(1,299612622557028914557601783833),(2,24),(3,86),(12,40),(1008,712789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610125 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (w 0x1d2438980030e65 0x1400380010e9e 0x387e10032 0x0)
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h56 h58 h64 h108 h114 h116 h120 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u114 Z2674 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2684 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2685 114) 116) 120)
  have u84 := (R u120 (R u116 (R u114 Z2686 114) 116) 120)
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
  have good : Claims4 f s2610125 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1131 21),Z2383,Z3880⟩,⟨(R Z298 u69 69),(R u32 Z1504 32),(R u120 (R u114 Z2790 114) 120),(R Z3974 u115 115)⟩,⟨Z533,(R Z1760 u100 100),Z3293,Z4056⟩,⟨Z774,(R u121 Z2093 121),Z3616,Z4160⟩⟩,⟨⟨(R u1 Z41 1),(R u32 Z1196 32),Z2413,(R Z3915 u124 124)⟩,⟨Z405,(R Z1548 u96 96),Z2852,(R Z3994 u100 100)⟩,⟨Z557,(R (R Z1844 u44 44) u52 52),Z3335,(R Z4090 u115 115)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2188,Z3663,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1331,Z2437,(R Z3933 u115 115)⟩,⟨Z475,Z1573,(R u58 (R u57 Z2953 57) 58),(R Z4017 u84 84)⟩,⟨(R Z617 u108 108),(R u101 Z1938 101),Z3439,(R Z4112 u100 100)⟩,⟨(R (R Z984 u84 84) u115 115),(R u101 Z2313 101),Z3749,(R (R Z984 u84 84) u115 115)⟩⟩,⟨⟨Z155,(R Z1392 u123 123),(R u114 Z2586 114),(R Z3954 u115 115)⟩,⟨Z503,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z3209 u122 122),Z4037⟩,⟨Z700,(R u101 Z1998 101),Z3517,Z4132⟩,⟨(R u85 Z1073 85),Z2358,Z3823,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1144 21),Z2388,Z3886⟩,⟨Z335,(R u32 Z1514 32),(R u120 Z2794 120),Z3979⟩,⟨Z542,Z1773,Z3317,(R Z4062 u124 124)⟩,⟨Z805,(R u121 Z2106 121),Z3620,Z4167⟩⟩,⟨⟨(R u65 Z62 65),(R u120 Z1224 120),Z2417,Z3919⟩,⟨(R u65 Z434 65),(R u32 Z1556 32),(R u120 Z2909 120),Z3998⟩,⟨Z567,(R u101 Z1894 101),Z3359,(R Z4098 u124 124)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z2195 u44 44) u59 59),Z3670,(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1339 u122 122),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3938⟩,⟨Z486,Z1596,(R u121 Z3137 121),(R (R Z4022 u84 84) u100 100)⟩,⟨Z645,(R u37 Z1959 37),Z3458,(R Z4117 u115 115)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2330,Z3759,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z160,(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3960⟩,⟨Z512,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4041⟩,⟨Z717,Z2016,Z3525,(R Z4138 u124 124)⟩,⟨(R u21 Z1078 21),Z2366,Z3854,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1167 85),Z2392,Z3899⟩,⟨Z346,Z1532,Z2823,Z3983⟩,⟨Z546,Z1788,Z3322,(R Z4080 u100 100)⟩,⟨Z812,Z2152,Z3641,Z812⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1271 121),Z2424,Z3923⟩,⟨Z462,(R u32 Z1560 32),(R u121 Z2942 121),Z4007⟩,⟨Z592,(R u37 Z1906 37),Z3424,Z4102⟩,⟨(R u114 Z929 114),(R (R Z2219 u108 108) u123 123),Z3708,(R u114 Z929 114)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2483 u108 108),(R Z3943 u84 84)⟩,⟨Z495,(R Z1600 u96 96),Z3158,(R (R Z4027 u84 84) u115 115)⟩,⟨Z657,(R u37 Z1972 37),Z3496,Z4122⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2341,Z3764,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z178,(R u21 Z1455 21),(R u37 (R u21 Z2710 21) 37),Z3964⟩,⟨Z517,Z1712,Z3247,(R Z4047 u124 124)⟩,⟨Z724,Z2029,Z3572,(R Z4149 u115 115)⟩,⟨(R u85 Z1107 85),Z2370,Z3862,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1180,Z2408,Z3907⟩,⟨Z401,Z1544,(R Z2830 u56 56),Z3990⟩,⟨Z551,Z1825,Z3327,Z4084⟩,⟨(R Z826 u96 96),(R (R Z2167 u108 108) u122 122),Z3656,(R Z826 u96 96)⟩⟩,⟨⟨(R u65 Z71 65),Z1305,Z2428,(R Z3928 u100 100)⟩,⟨Z471,Z1566,(R u58 (R u57 Z2947 57) 58),Z4013⟩,⟨Z612,(R u37 Z1911 37),Z3433,(R (R Z4107 u100 100) u115 115)⟩,⟨Z945,(R u37 Z2278 37),Z3722,Z945⟩⟩,⟨⟨Z149,Z1375,(R Z2487 u108 108),(R Z3949 u100 100)⟩,⟨Z499,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3204,(R Z4032 u84 84)⟩,⟨Z688,(R u101 Z1988 101),Z3510,Z4127⟩,⟨(R u85 Z1065 85),Z2345,Z3810,(R u85 Z1065 85)⟩⟩,⟨⟨Z284,Z1496,(R u101 (R u85 Z2745 85) 101),(R Z3969 u100 100)⟩,⟨Z521,(R Z1737 u50 50),(R Z3260 u123 123),Z4052⟩,⟨(R Z749 u16 16),(R u120 Z2047 120),Z3579,(R Z4156 u124 124)⟩,⟨(R u85 Z1112 85),Z2374,Z3868,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u21 Z1132 21),Z2385,Z3881⟩,⟨Z331,(R u32 Z1511 32),(R u120 (R u114 Z2791 114) 120),Z3975⟩,⟨Z538,Z1765,(R u120 Z3298 120),(R Z4058 u115 115)⟩,⟨Z775,(R u121 Z2096 121),Z3617,Z4161⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1199 32),Z2414,Z3916⟩,⟨Z406,(R Z1550 u96 96),(R Z2858 u115 115),Z3995⟩,⟨Z558,(R u37 (R Z1888 u5 5) 37),Z3337,Z4092⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3665,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1336 u122 122),(R (R Z2456 u44 44) u64 64),Z3934⟩,⟨Z476,Z1591,(R u58 (R u57 Z2956 57) 58),(R Z4018 u84 84)⟩,⟨Z618,(R u101 Z1939 101),Z3447,(R Z4113 u100 100)⟩,⟨(R (R Z985 u84 84) u115 115),(R u101 Z2317 101),Z3752,(R (R Z985 u84 84) u115 115)⟩⟩,⟨⟨Z156,(R Z1393 u123 123),(R (R u114 Z2592 114) u122 122),Z3956⟩,⟨Z504,Z1659,(R Z3210 u122 122),(R Z4038 u100 100)⟩,⟨Z705,(R u101 Z1999 101),Z3521,(R Z4134 u115 115)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2361,Z3824,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1156 85),Z2389,Z3895⟩,⟨Z336,(R u32 Z1515 32),(R u114 Z2796 114),Z3980⟩,⟨Z543,Z1774,Z3318,Z4063⟩,⟨Z807,Z2117,Z3632,Z807⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1229 u84 84) u96 96),Z2418,Z3920⟩,⟨Z455,(R u32 Z1557 32),(R u121 Z2939 121),Z4000⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 Z1895 101),Z3395,Z4099⟩,⟨Z883,(R (R Z2196 u41 41) u59 59),Z3672,Z883⟩⟩,⟨⟨(R u65 Z118 65),(R Z1340 u122 122),Z2465,Z3939⟩,⟨Z488,Z1597,(R u121 Z3138 121),(R Z4023 u84 84)⟩,⟨Z647,(R u37 Z1961 37),Z3467,Z4118⟩,⟨(R (R Z1015 u28 28) u52 52),Z2332,Z3760,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z161,(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3961⟩,⟨Z513,(R u101 (R u65 Z1698 65) 101),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4043 u115 115)⟩,⟨Z719,Z2020,Z3545,Z4139⟩,⟨(R u21 Z1080 21),Z2367,Z3858,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1168 85),Z2394,(R Z3900 u84 84)⟩,⟨(R Z375 u16 16),Z1533,Z2824,Z3984⟩,⟨Z547,Z1809,Z3323,Z4081⟩,⟨Z814,Z2161,Z3645,Z814⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1274 121),Z2425,Z3924⟩,⟨Z463,(R u32 Z1561 32),(R u121 Z2943 121),Z4008⟩,⟨Z597,(R u37 Z1907 37),Z3427,(R Z4103 u100 100)⟩,⟨(R Z930 u84 84),(R (R Z2220 u108 108) u123 123),Z3716,(R Z930 u84 84)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2484 u108 108),Z3944⟩,⟨Z496,(R Z1601 u96 96),(R (R Z3182 u61 61) u64 64),(R Z4028 u84 84)⟩,⟨Z660,(R u101 Z1985 101),Z3500,Z4123⟩,⟨(R u85 Z1060 85),Z2342,Z3784,(R u85 Z1060 85)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R u85 Z1475 85),(R u37 (R u21 Z2716 21) 37),Z3965⟩,⟨Z518,Z1723,Z3257,Z4048⟩,⟨Z742,(R Z2034 u56 56),Z3575,(R (R Z4151 u115 115) u124 124)⟩,⟨(R u85 Z1108 85),Z2371,Z3863,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1182,Z2409,Z3908⟩,⟨Z402,Z1545,(R u120 Z2840 120),Z3991⟩,⟨Z554,(R (R Z1839 u44 44) u52 52),Z3328,Z4085⟩,⟨(R Z829 u96 96),(R Z2168 u122 122),Z3658,(R Z829 u96 96)⟩⟩,⟨⟨Z87,(R (R Z1309 u25 25) u28 28),Z2429,Z3929⟩,⟨Z472,Z1569,(R u58 (R u57 Z2949 57) 58),Z4014⟩,⟨(R Z613 u108 108),Z1931,Z3434,(R Z4108 u100 100)⟩,⟨Z946,(R u37 Z2285 37),Z3724,Z946⟩⟩,⟨⟨Z150,(R Z1389 u123 123),(R u116 (R u114 Z2579 114) 116),Z3950⟩,⟨Z500,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z3205 u122 122),(R Z4033 u84 84)⟩,⟨Z691,(R u101 Z1995 101),Z3512,Z4128⟩,⟨(R u85 Z1066 85),Z2349,Z3816,(R u85 Z1066 85)⟩⟩,⟨⟨Z286,Z1500,(R u101 (R u85 Z2746 85) 101),Z3970⟩,⟨Z522,(R u114 Z1755 114),(R Z3262 u123 123),(R Z4053 u100 100)⟩,⟨Z771,(R u120 Z2051 120),Z3602,(R Z4157 u124 124)⟩,⟨Z1128,Z2375,Z3873,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1133 21),Z2386,Z3883⟩,⟨Z332,(R u32 Z1512 32),(R u120 (R u114 Z2792 114) 120),Z3976⟩,⟨Z539,Z1770,(R u120 Z3304 120),Z4059⟩,⟨Z776,(R u121 Z2100 121),Z3618,(R Z4165 u124 124)⟩⟩,⟨⟨(R u1 Z44 1),(R Z1205 u56 56),Z2415,Z3917⟩,⟨(R u1 Z408 1),Z1553,(R u120 (R u116 Z2902 116) 120),Z3996⟩,⟨Z559,(R u101 Z1889 101),Z3339,Z4093⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3666,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1337 u122 122),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3935⟩,⟨Z477,Z1592,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R Z4020 u84 84)⟩,⟨(R Z643 u5 5),Z1957,Z3449,Z4114⟩,⟨(R (R Z1011 u28 28) u52 52),Z2325,Z3756,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z158,Z1423,Z2613,(R Z3958 u124 124)⟩,⟨Z505,(R u37 (R u1 Z1666 1) 37),Z3211,Z4039⟩,⟨Z709,Z2009,Z3522,Z4135⟩,⟨Z1076,Z2362,Z3825,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1157 85),Z2390,Z3896⟩,⟨Z343,(R u32 Z1516 32),(R u114 Z2797 114),(R Z3981 u84 84)⟩,⟨Z544,Z1775,Z3319,Z4064⟩,⟨Z808,Z2135,Z3635,Z808⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1265 121),Z2420,Z3921⟩,⟨Z459,(R u32 Z1558 32),(R u121 Z2940 121),(R Z4003 u115 115)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 Z1898 101),Z3399,Z4100⟩,⟨(R Z908 u50 50),Z2209,Z3689,(R Z908 u50 50)⟩⟩,⟨⟨(R u65 Z126 65),Z1341,Z2477,Z3940⟩,⟨Z491,Z1598,(R u121 Z3143 121),(R Z4024 u84 84)⟩,⟨Z648,(R u37 Z1969 37),Z3488,Z4119⟩,⟨(R u21 Z1044 21),Z2333,Z3762,(R u21 Z1044 21)⟩⟩,⟨⟨Z163,Z1447,(R (R Z2619 u52 52) u59 59),Z3962⟩,⟨Z515,(R u101 (R u65 Z1703 65) 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4044⟩,⟨Z720,Z2022,Z3564,Z4140⟩,⟨(R u21 Z1081 21),Z2368,Z3860,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1169 85),Z2399,Z3905⟩,⟨(R Z379 u16 16),Z1536,Z2826,Z3985⟩,⟨Z548,(R (R Z1812 u100 100) u115 115),Z3325,Z4082⟩,⟨Z816,(R (R Z2164 u108 108) u122 122),Z3652,Z816⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1277 121),Z2426,Z3926⟩,⟨Z466,(R u32 Z1562 32),(R u121 Z2944 121),(R Z4011 u124 124)⟩,⟨Z599,(R u37 Z1908 37),Z3428,(R Z4104 u100 100)⟩,⟨Z936,(R (R Z2221 u108 108) u123 123),Z3719,Z936⟩⟩,⟨⟨Z139,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2485,Z3945⟩,⟨Z497,(R Z1603 u96 96),Z3188,(R Z4029 u84 84)⟩,⟨(R Z669 u69 69),(R u101 Z1986 101),Z3508,Z4124⟩,⟨(R u85 Z1061 85),Z2343,Z3789,(R u85 Z1061 85)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R u85 Z1481 85),(R u101 (R u85 Z2736 85) 101),Z3967⟩,⟨Z519,Z1725,(R Z3258 u123 123),Z4049⟩,⟨(R Z747 u16 16),(R Z2035 u56 56),Z3577,(R Z4152 u115 115)⟩,⟨(R u85 Z1110 85),Z2372,Z3864,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1187 32),Z2411,Z3909⟩,⟨Z403,Z1546,(R u120 Z2841 120),Z3992⟩,⟨Z555,(R (R Z1842 u44 44) u52 52),Z3331,Z4086⟩,⟨Z830,(R (R Z2169 u108 108) u122 122),Z3660,Z830⟩⟩,⟨⟨Z88,Z1325,Z2430,Z3930⟩,⟨Z473,Z1571,(R u58 (R u57 Z2950 57) 58),Z4015⟩,⟨(R Z614 u108 108),(R u101 Z1933 101),Z3436,(R Z4109 u100 100)⟩,⟨Z957,(R u101 Z2304 101),Z3746,Z957⟩⟩,⟨⟨Z151,(R Z1390 u123 123),(R u116 (R u114 Z2580 114) 116),Z3951⟩,⟨Z501,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z3206 u122 122),Z4034⟩,⟨(R Z692 u16 16),(R u101 Z1996 101),Z3514,(R Z4130 u124 124)⟩,⟨(R u85 Z1068 85),Z2354,Z3820,(R u85 Z1068 85)⟩⟩,⟨⟨Z287,(R u32 Z1501 32),(R (R Z2775 u50 50) u56 56),Z3971⟩,⟨Z531,Z1756,(R Z3263 u123 123),Z4054⟩,⟨Z772,(R u120 Z2053 120),Z3613,Z4158⟩,⟨Z1129,Z2379,Z3874,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1142 21),Z2387,Z3885⟩,⟨Z334,(R u32 Z1513 32),(R u120 Z2793 120),(R Z3978 u124 124)⟩,⟨Z541,Z1771,(R (R Z3313 u96 96) u124 124),Z4060⟩,⟨Z804,(R u121 Z2102 121),Z3619,(R Z4166 u124 124)⟩⟩,⟨⟨(R u1 Z45 1),(R u120 Z1218 120),Z2416,Z3918⟩,⟨(R u1 Z417 1),(R u32 Z1554 32),(R u120 (R u116 Z2903 116) 120),Z3997⟩,⟨Z565,(R u101 Z1890 101),Z3341,(R Z4097 u124 124)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3668,(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1338 u122 122),(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z3937 u124 124)⟩,⟨Z484,Z1595,(R u121 Z3132 121),(R Z4021 u84 84)⟩,⟨(R Z644 u5 5),Z1958,Z3452,Z4115⟩,⟨(R (R Z1013 u28 28) u52 52),Z2329,Z3758,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z159,(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3959⟩,⟨Z506,(R u37 (R u1 Z1672 1) 37),Z3231,Z4040⟩,⟨Z713,Z2011,Z3524,Z4136⟩,⟨(R u21 Z1077 21),Z2365,Z3830,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1166 85),Z2391,Z3897⟩,⟨Z344,Z1525,Z2806,(R Z3982 u84 84)⟩,⟨Z545,Z1782,Z3321,(R Z4079 u100 100)⟩,⟨Z810,(R (R Z2139 u41 41) u44 44),Z3639,Z810⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1268 121),Z2421,(R Z3922 u84 84)⟩,⟨Z460,(R u32 Z1559 32),(R u121 Z2941 121),(R Z4004 u115 115)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 (R Z1904 u69 69) 101),Z3417,Z4101⟩,⟨(R u114 Z927 114),(R (R Z2217 u108 108) u123 123),Z3694,(R u114 Z927 114)⟩⟩,⟨⟨(R u65 Z127 65),Z1358,(R Z2482 u108 108),Z3942⟩,⟨Z492,Z1599,(R u121 Z3144 121),(R Z4025 u84 84)⟩,⟨Z656,(R u37 Z1970 37),Z3495,(R Z4121 u124 124)⟩,⟨(R u21 Z1049 21),Z2340,Z3763,(R u21 Z1049 21)⟩⟩,⟨⟨Z172,(R u21 Z1449 21),Z2700,(R Z3963 u84 84)⟩,⟨Z516,(R u101 (R u65 Z1704 65) 101),(R (R Z3236 u59 59) u64 64),Z4045⟩,⟨Z723,Z2026,Z3570,(R Z4148 u115 115)⟩,⟨(R u85 Z1104 85),Z2369,Z3861,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1170 85),Z2401,(R Z3906 u100 100)⟩,⟨Z400,Z1543,(R Z2829 u56 56),Z3986⟩,⟨Z550,(R (R Z1814 u100 100) u115 115),Z3326,Z4083⟩,⟨Z821,(R (R Z2166 u108 108) u122 122),Z3654,Z821⟩⟩,⟨⟨(R u65 Z70 65),Z1288,Z2427,Z3927⟩,⟨Z470,(R u32 Z1563 32),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4012 u124 124)⟩,⟨Z603,(R u37 Z1910 37),Z3432,(R Z4105 u100 100)⟩,⟨Z943,(R Z2222 u123 123),Z3721,Z943⟩⟩,⟨⟨Z141,(R (R Z1366 u28 28) u59 59),(R Z2486 u108 108),Z3948⟩,⟨Z498,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z3200,(R (R Z4031 u84 84) u124 124)⟩,⟨Z671,(R u101 Z1987 101),Z3509,(R Z4126 u115 115)⟩,⟨(R u85 Z1062 85),Z2344,Z3792,(R u85 Z1062 85)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R u85 Z1487 85),(R u101 (R u85 Z2742 85) 101),Z3968⟩,⟨Z520,Z1727,(R Z3259 u123 123),Z4051⟩,⟨(R Z748 u16 16),(R u120 Z2045 120),Z3578,(R Z4153 u115 115)⟩,⟨(R u85 Z1111 85),Z2373,Z3866,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u32 Z1193 32),Z2412,Z3913⟩,⟨Z404,(R Z1547 u96 96),(R u120 Z2842 120),(R Z3993 u100 100)⟩,⟨Z556,(R (R Z1843 u44 44) u52 52),Z3333,(R Z4089 u115 115)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2170,Z3661,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1328,Z2435,Z3931⟩,⟨Z474,Z1572,(R u58 (R u57 Z2952 57) 58),Z4016⟩,⟨(R Z615 u108 108),(R u101 Z1936 101),Z3437,(R (R Z4111 u100 100) u124 124)⟩,⟨Z979,(R u101 Z2311 101),Z3747,Z979⟩⟩,⟨⟨Z152,(R Z1391 u123 123),(R u116 (R u114 Z2583 114) 116),Z3952⟩,⟨Z502,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z3207 u122 122),Z4036⟩,⟨Z698,(R u101 Z1997 101),Z3515,Z4131⟩,⟨(R u85 Z1069 85),Z2356,Z3821,(R u85 Z1069 85)⟩⟩,⟨⟨Z288,(R u32 Z1503 32),(R (R Z2776 u50 50) u56 56),Z3972⟩,⟨Z532,(R u114 Z1758 114),(R u120 Z3292 120),Z4055⟩,⟨Z773,(R u120 Z2057 120),Z3614,Z4159⟩,⟨(R u21 Z1130 21),Z2382,Z3875,(R u21 Z1130 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
